//! Layer 1 HAL — Low-level x86-64 CPU registers, MSRs, serial, reboot, and halt (zero SSE/AVX).
//!
//! Only `kernel_hal` may execute `unsafe` hardware instructions or inline assembly (Rule E8).

use core::arch::asm;
use core::ptr;
use core::sync::atomic::{AtomicBool, AtomicU8, Ordering};

use boot_guards::{
    check_platform_assurance, compute_spec_ctrl_mask, compute_t8_control_regs,
    ARCH_CAP_IBRS_ALL, ARCH_CAP_PBRSB_NO, ARCH_CAP_SSB_NO, CPUID_7_0_EDX_ARCH_CAP,
    CPUID_7_0_EDX_HYBRID, CPUID_7_0_EDX_IBRS_IBPB, CPUID_7_0_EDX_SSBD,
    CPUID_7_2_EDX_BHI_CTRL, CPUID_7_2_EDX_RRSBA_CTRL, CR4_PGE, EFER_NXE, EFER_SCE,
    INTEL_CORE_TYPE_PCORE, SPEC_CTRL_BHI_DIS_S, SPEC_CTRL_RRSBA_DIS_S, SPEC_CTRL_SSBD,
};
use validator::{compute_xcr0_avx2, XSAVE_MIN_AREA_BYTES};

use crate::types::{CpuFeatures, SpecCtrlReport, T8SealReport, TscTicks};

pub(crate) static mut IS_HYPERVISOR_GLOBAL: bool = false;
pub(crate) static mut HAS_IBRS_IBPB_GLOBAL: bool = false;
static mut SMRR_BASE_GLOBAL: u64 = 0;
static mut SMRR_END_GLOBAL: u64 = 0;
static mut SERIAL_DEAD: bool = false;

// Boot publishes this copy once. A fault before initialization (including
// during the write) must never dereference a partial framebuffer descriptor.
static DISPLAY_STATE: AtomicU8 = AtomicU8::new(0);
static mut FATAL_DISPLAY: Option<(crate::types::GopInfo, u64, bool)> = None;

pub(crate) unsafe fn arm_fatal_display(g: crate::types::GopInfo, hz: u64, hypervisor: bool) {
    if DISPLAY_STATE.compare_exchange(0, 1, Ordering::Acquire, Ordering::Relaxed).is_ok() {
        ptr::write(ptr::addr_of_mut!(FATAL_DISPLAY), Some((g, hz, hypervisor)));
        DISPLAY_STATE.store(2, Ordering::Release);
    }
}

pub(crate) unsafe fn smrr_range() -> Option<(u64, u64)> {
    let base = ptr::read_volatile(ptr::addr_of!(SMRR_BASE_GLOBAL));
    let end = ptr::read_volatile(ptr::addr_of!(SMRR_END_GLOBAL));
    if base != 0 && end > base {
        Some((base, end))
    } else {
        None
    }
}

/// Safe serial logging helpers exposed to `#![forbid(unsafe_code)]` `kernel_core`.
pub fn log_str(s: &str) {
    unsafe { serial_str(s); }
}

pub fn log_dec(v: u64) {
    unsafe { serial_dec(v); }
}

pub fn log_hex(v: u64) {
    unsafe { serial_hex(v); }
}

pub fn log_init() {
    unsafe { serial_init(); }
}

pub fn halt_with_fatal(msg: &str) -> ! {
    unsafe { fatal_halt(msg) }
}

pub fn panic_halt() -> ! {
    crate::secret::hal_scrub_all_secret_cells();
    crate::secret::hal_run_fatal_scrub_hook();
    unsafe {
        fatal_halt("\nPANIC: kernel panic reached, halting\n");
    }
}

pub fn shutdown_or_halt() -> ! {
    crate::secret::hal_scrub_all_secret_cells();
    crate::secret::hal_run_fatal_scrub_hook();
    unsafe {
        maybe_qemu_shutdown();
        halt_forever();
    }
}

/// Cleanly exits an interactive session: QEMU ACPI/ISA shutdown under hypervisor, or full
/// `0xCF9` hardware cold reset (`FULL_RST | SYS_RST | RST_CPU`) back to BIOS/Windows on bare metal.
#[inline(never)]
pub fn cold_reboot_or_shutdown() -> ! {
    crate::secret::hal_scrub_all_secret_cells();
    crate::secret::hal_run_fatal_scrub_hook();
    unsafe {
        if ptr::read_volatile(ptr::addr_of!(IS_HYPERVISOR_GLOBAL)) {
            maybe_qemu_shutdown();
            halt_forever();
        }
        bare_metal_reboot_cf9();
    }
}

pub fn hold_and_cold_reboot(tsc_hz: u64) -> ! {
    unsafe {
        let hold_ticks = (tsc_hz.wrapping_mul(9)) / 2;
        let hold_start = rdtsc();
        while rdtsc().wrapping_sub(hold_start) < hold_ticks {
            cpu_pause();
        }
        bare_metal_reboot_cf9();
    }
}

pub fn rdtsc_now() -> TscTicks {
    TscTicks::from_raw(unsafe { rdtsc() })
}

pub fn rdtsc_serialized() -> TscTicks {
    // The existing instruction wrappers are nomem. Keep memory work inside
    // its sampling window even when the wrappers are inlined.
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    let _ = cpuid(0, 0);
    let ticks = rdtsc_now();
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    ticks
}

/// Cache capacities reported by this logical CPU, in KiB (0 = unavailable).
/// Intel SDM 093 Vol. 1 Table 21-14, CPUID.04H. A VM reports its guest model.
pub fn cache_sizes_kib() -> (u64, u64) {
    let (mut l1d, mut l2) = (0, 0);
    if cpuid(0, 0).0 >= 4 {
        for subleaf in 0..16 {
            let (a, b, c, _) = cpuid(4, subleaf);
            let target = match (a & 31, (a >> 5) & 7) {
                (0, _) => break,
                (1, 1) => &mut l1d,
                (3, 2) => &mut l2,
                _ => continue,
            };
            // All four fields are encoded minus one. Widen before adding.
            let ways = (b >> 22) as u64 + 1;
            let partitions = ((b >> 12) & 1023) as u64 + 1;
            let line = (b & 4095) as u64 + 1;
            let sets = c as u64 + 1;
            let bytes = ways.saturating_mul(partitions).saturating_mul(line).saturating_mul(sets);
            if bytes % 1024 == 0 {
                *target = bytes / 1024;
            }
        }
    }
    (l1d, l2)
}

pub fn has_ibpb() -> bool {
    unsafe { ptr::read_volatile(ptr::addr_of!(HAS_IBRS_IBPB_GLOBAL)) }
}

pub fn read_smi_count(is_hypervisor: bool) -> u64 {
    if is_hypervisor {
        0
    } else {
        unsafe { rdmsr(0x34) }
    }
}

pub fn pause_spin() {
    unsafe { cpu_pause(); }
}

pub fn store_fence() {
    unsafe { sfence(); }
}

#[inline(never)]
pub(crate) fn probe_cpu_features() -> CpuFeatures {
    let (max_leaf, _, _, _) = cpuid(0, 0);
    let (_, _, ecx1, _) = cpuid(1, 0);
    let (has_smep, has_smap, has_umip, has_md_clear, has_ibrs_ibpb) = if max_leaf >= 7 {
        let (_, ebx7, ecx7, edx7) = cpuid(7, 0);
        (
            ((ebx7 >> 7) & 1) != 0,
            ((ebx7 >> 20) & 1) != 0,
            ((ecx7 >> 2) & 1) != 0,
            ((edx7 >> 10) & 1) != 0,
            ((edx7 >> 26) & 1) != 0,
        )
    } else {
        (false, false, false, false, false)
    };
    let (max_ext, _, _, _) = cpuid(0x8000_0000, 0);
    let is_hypervisor = ((ecx1 >> 31) & 1) != 0;
    unsafe {
        ptr::write_volatile(ptr::addr_of_mut!(IS_HYPERVISOR_GLOBAL), is_hypervisor);
        ptr::write_volatile(ptr::addr_of_mut!(HAS_IBRS_IBPB_GLOBAL), has_ibrs_ibpb);
    }
    let has_tsc_deadline = ((ecx1 >> 24) & 1) != 0;
    let has_inv_tsc = if max_ext >= 0x8000_0007 {
        ((cpuid(0x8000_0007, 0).3 >> 8) & 1) != 0
    } else {
        false
    };
    let mut crystal_tsc_hz = 0u64;
    if max_leaf >= 0x15 {
        let (a15, b15, c15, _) = cpuid(0x15, 0);
        if a15 != 0 && b15 != 0 && c15 != 0 {
            crystal_tsc_hz = ((c15 as u64).wrapping_mul(b15 as u64)) / (a15 as u64);
        }
    }
    CpuFeatures {
        has_smep,
        has_smap,
        has_umip,
        has_md_clear,
        has_ibrs_ibpb,
        is_hypervisor,
        has_tsc_deadline,
        has_inv_tsc,
        crystal_tsc_hz,
    }
}

pub(crate) unsafe fn apply_pre_cr3_minimal_bits() {
    let cr4 = read_cr4();
    let efer = rdmsr(0xC000_0080);
    write_cr4(cr4 & !CR4_PGE);
    wrmsr(0xC000_0080, (efer & !EFER_SCE) | EFER_NXE);
}

pub(crate) unsafe fn apply_t8_and_spec_ctrl(features: &CpuFeatures) -> (T8SealReport, SpecCtrlReport) {
    let (t8_cr0, t8_cr4, t8_efer) = match compute_t8_control_regs(
        read_cr0(),
        read_cr4(),
        rdmsr(0xC000_0080),
        features.has_smep,
        features.has_smap,
        features.has_umip,
        false,
    ) {
        Ok(regs) => regs,
        Err(_) => fatal_halt("FATAL: compute_t8_control_regs rejected post-CR3 regs\n"),
    };
    write_cr0(t8_cr0);
    write_cr4(t8_cr4);
    wrmsr(0xC000_0080, t8_efer);
    let rb_cr0 = read_cr0();
    let rb_cr4 = read_cr4();
    let rb_efer = rdmsr(0xC000_0080);
    if rb_cr0 != t8_cr0 || rb_cr4 != t8_cr4 || rb_efer != t8_efer {
        fatal_halt("FATAL: T8 control-reg readback mismatch\n");
    }

    // H8: Seal IA32_SYSENTER_CS/ESP/EIP = 0 and SYSCALL MSRs (STAR/LSTAR/CSTAR/FMASK) = 0
    if (cpuid(1, 0).3 & (1u32 << 11)) != 0 {
        wrmsr(0x174, 0);
        wrmsr(0x175, 0);
        wrmsr(0x176, 0);
    }
    wrmsr(0xC000_0081, 0);
    wrmsr(0xC000_0082, 0);
    wrmsr(0xC000_0083, 0);
    wrmsr(0xC000_0084, 0);

    // Gate 9 MVP + H4: Microcode handshake (Intel SDM Vol. 3A §9.11.7), SMRR/FeatureControl
    // capture, Verus-proved IA32_SPEC_CTRL (IBRS + SSBD + RRSBA_DIS_S[bit 6] + BHI_DIS_S[bit 10]),
    // readback verification, and initial IBPB flush.
    let (cpu_sig, ucode_rev, feature_ctrl_locked, smrr_valid) = if !features.is_hypervisor {
        // Intel SDM Vol. 3A §9.11.7: write 0 to IA32_BIOS_SIGN_ID (0x8B), execute CPUID(1,0),
        // then read upper 32 bits of MSR 0x8B for the active microcode update signature.
        wrmsr(0x8B, 0);
        let (sig, _, ecx1, _) = cpuid(1, 0);
        let rev = (rdmsr(0x8B) >> 32) as u32;
        let has_vmx_or_smx = (ecx1 & ((1u32 << 5) | (1u32 << 6))) != 0;
        let fc_locked = if has_vmx_or_smx {
            (rdmsr(0x3A) & 1u64) != 0
        } else {
            false
        };
        let mut smrr_ok = false;
        let mtrrcap = rdmsr(0xFE);
        if (mtrrcap & (1u64 << 11)) != 0 {
            let smrr_base_msr = rdmsr(0x1F2);
            let smrr_mask_msr = rdmsr(0x1F3);
            // Intel SDM Vol. 3A §11.11.2.4 & Vol. 4 Table 2-2: IA32_SMRR_PHYSBASE (0x1F2) and
            // IA32_SMRR_PHYSMASK (0x1F3) define PhysBase/PhysMask strictly in bits [31:12] (32-bit).
            if (smrr_mask_msr & (1u64 << 11)) != 0 {
                let sbase = smrr_base_msr & 0xFFFF_F000u64;
                let smask = smrr_mask_msr & 0xFFFF_F000u64;
                let ssize = (!smask & 0xFFFF_F000u64).wrapping_add(0x1000u64);
                if sbase != 0
                    && ssize >= 0x1000
                    && ssize.is_power_of_two()
                    && (sbase & (ssize - 1)) == 0
                {
                    if let Some(send) = sbase.checked_add(ssize) {
                        if send <= (1u64 << 32) {
                            ptr::write_volatile(ptr::addr_of_mut!(SMRR_BASE_GLOBAL), sbase);
                            ptr::write_volatile(ptr::addr_of_mut!(SMRR_END_GLOBAL), send);
                            smrr_ok = true;
                        }
                    }
                }
            }
        }
        (sig, rev, fc_locked, smrr_ok)
    } else {
        (cpuid(1, 0).0, 0u32, false, false)
    };

    let max_leaf = cpuid(0, 0).0;
    let cp7_0 = if max_leaf >= 7 { cpuid(7, 0) } else { (0, 0, 0, 0) };
    let cp7_0_edx = cp7_0.3;
    let cp7_2_edx = if max_leaf >= 7 && cp7_0.0 >= 2 { cpuid(7, 2).3 } else { 0u32 };
    let has_ibrs_ibpb = (cp7_0_edx & CPUID_7_0_EDX_IBRS_IBPB) != 0;
    let has_arch_cap = (cp7_0_edx & CPUID_7_0_EDX_ARCH_CAP) != 0;
    let arch_cap = if has_arch_cap { rdmsr(0x10A) } else { 0u64 };
    let has_ibrs_all = has_arch_cap && ((arch_cap & ARCH_CAP_IBRS_ALL) != 0);
    let has_pbrsb_no = has_arch_cap && ((arch_cap & ARCH_CAP_PBRSB_NO) != 0);
    let has_ssb_no = has_arch_cap && ((arch_cap & ARCH_CAP_SSB_NO) != 0);
    let has_ssbd = (cp7_0_edx & CPUID_7_0_EDX_SSBD) != 0;
    let has_rrsba_ctrl = (cp7_2_edx & CPUID_7_2_EDX_RRSBA_CTRL) != 0;
    let has_bhi_ctrl = (cp7_2_edx & CPUID_7_2_EDX_BHI_CTRL) != 0;
    let is_hybrid = (cp7_0_edx & CPUID_7_0_EDX_HYBRID) != 0;
    let bsp_core_type = if max_leaf >= 0x1A { (cpuid(0x1A, 0).0 >> 24) & 0xFF } else { 0 };
    let bsp_is_pcore = !is_hybrid || bsp_core_type == INTEL_CORE_TYPE_PCORE;

    let assurance = check_platform_assurance(
        cpu_sig,
        ucode_rev,
        arch_cap,
        has_arch_cap,
        cp7_0_edx,
        cp7_2_edx,
        bsp_core_type,
        smrr_valid,
        features.is_hypervisor,
    );
    if !assurance.mandatory_ok {
        fatal_halt("FATAL: Gate 9 platform assurance failed (eIBRS / MD_CLEAR / P-core / RFDS / BHI / ucode / SMRR)\n");
    }

    ptr::write_volatile(ptr::addr_of_mut!(HAS_IBRS_IBPB_GLOBAL), has_ibrs_ibpb);
    let spec_ctrl_val = compute_spec_ctrl_mask(
        has_ibrs_ibpb,
        has_rrsba_ctrl,
        has_bhi_ctrl,
        has_ssbd,
        has_ssb_no,
    );
    if has_ibrs_ibpb {
        wrmsr(0x48, spec_ctrl_val);
        let rb_spec_ctrl = rdmsr(0x48);
        if rb_spec_ctrl != spec_ctrl_val {
            fatal_halt("FATAL: IA32_SPEC_CTRL (MSR 0x48) readback mismatch\n");
        }
        wrmsr(0x49, 1); // Initial IBPB flush
    }

    (
        T8SealReport {
            cr0: rb_cr0,
            cr4: rb_cr4,
            efer: rb_efer,
        },
        SpecCtrlReport {
            spec_ctrl_val,
            has_ibrs_ibpb,
            has_ibrs_all,
            has_pbrsb_no,
            bsp_core_type,
            is_hybrid,
            bsp_is_pcore,
            cpu_sig,
            ucode_rev,
            ucode_bpi_ok: assurance.ucode_bpi_ok,
            rfds_no: assurance.rfds_no,
            rfds_clear: assurance.rfds_clear,
            rfds_ecore_ok: assurance.rfds_ecore_ok,
            ssbd_on: (spec_ctrl_val & SPEC_CTRL_SSBD) != 0,
            rrsba_dis_s_on: (spec_ctrl_val & SPEC_CTRL_RRSBA_DIS_S) != 0,
            bhi_dis_s_on: (spec_ctrl_val & SPEC_CTRL_BHI_DIS_S) != 0,
            feature_ctrl_locked,
            smrr_valid,
            gate9_mandatory_ok: assurance.mandatory_ok,
        },
    )
}

pub(crate) unsafe fn enable_avx2_xcr0(features: &CpuFeatures) -> (u64, u32) {
    let max_leaf = cpuid(0, 0).0;
    if max_leaf < 0xD {
        fatal_halt("FATAL: CPUID max_leaf < 0xD; cannot probe AVX2/XSAVE\n");
    }
    let c1 = cpuid(1, 0);
    let c7 = cpuid(7, 0);
    let has_xsave = (c1.2 & (1u32 << 26)) != 0;
    let has_avx = (c1.2 & (1u32 << 28)) != 0;
    let has_avx2 = (c7.1 & (1u32 << 5)) != 0;
    if !has_xsave || !has_avx || !has_avx2 {
        fatal_halt("FATAL: CPU lacks mandatory XSAVE/AVX/AVX2 for Slice 6 Phase 2\n");
    }
    let cd = cpuid(0xD, 0);
    let supported_xcr0 = ((cd.3 as u64) << 32) | (cd.0 as u64);
    let target_xcr0 = match compute_xcr0_avx2(supported_xcr0) {
        Some(v) => v,
        None => fatal_halt("FATAL: compute_xcr0_avx2 rejected CPUID.0xD.0 mask\n"),
    };
    let (avx_cr0, avx_cr4, avx_efer) = match compute_t8_control_regs(
        read_cr0(),
        read_cr4(),
        rdmsr(0xC000_0080),
        features.has_smep,
        features.has_smap,
        features.has_umip,
        true,
    ) {
        Ok(regs) => regs,
        Err(_) => fatal_halt("FATAL: compute_t8_control_regs(allow_avx2=true) rejected\n"),
    };
    write_cr0(avx_cr0);
    write_cr4(avx_cr4);
    wrmsr(0xC000_0080, avx_efer);
    if read_cr0() != avx_cr0 || read_cr4() != avx_cr4 || rdmsr(0xC000_0080) != avx_efer {
        fatal_halt("FATAL: AVX2 T8 CR0/CR4/EFER readback mismatch\n");
    }
    write_xcr0(0, target_xcr0);
    let c1_after = cpuid(1, 0);
    let cd_active = cpuid(0xD, 0);
    if (c1_after.2 & (1u32 << 27)) == 0 || (cd_active.1 as usize) != XSAVE_MIN_AREA_BYTES {
        fatal_halt("FATAL: OSXSAVE inactive or XSAVE active area size != 832 bytes\n");
    }
    (target_xcr0, cd_active.1)
}

pub(crate) unsafe fn maybe_qemu_shutdown() {
    if ptr::read_volatile(ptr::addr_of!(IS_HYPERVISOR_GLOBAL)) {
        outw(0x604, 0x2000);
    }
}

// Both entries are terminal. Never release this latch, including during
// serial output, the framebuffer stores, the optical hold or reset.
static HALT_IN_PROGRESS: AtomicBool = AtomicBool::new(false);

#[inline(always)]
unsafe fn enter_fatal() {
    if HALT_IN_PROGRESS.swap(true, Ordering::AcqRel) {
        if ptr::read_volatile(ptr::addr_of!(IS_HYPERVISOR_GLOBAL)) {
            halt_forever();
        }
        bare_metal_reboot_cf9();
    }
}

// Keep the painter and its locals off the IST and nested paths. Require
// the exact live kernel root even if the KPTI stub already switched CR3.
#[inline(never)]
unsafe fn try_fatal_display(msg: &str, allow_hypervisor: bool) {
    if crate::nvme::live() || DISPLAY_STATE.load(Ordering::Acquire) != 2 {
        return;
    }
    let kernel = ptr::read_volatile(ptr::addr_of!(crate::kpti::KPTI_GDT_PAGE.kernel_cr3));
    if kernel == 0 || read_cr3() != kernel {
        return;
    }
    if let Some((g, hz, hv)) = ptr::read_volatile(ptr::addr_of!(FATAL_DISPLAY)) {
        if (!hv || allow_hypervisor) && hz > 0 && hz <= u64::MAX / 9
            && crate::ring3::paint_fatal_bar(g, msg)
        {
            hold_and_cold_reboot(hz);
        }
    }
}

// Only the separate QEMU write-protection probe exercises the optical
// hold under a hypervisor. Ordinary planted faults keep their QMP shutdown.
const QEMU_CRIMSON_TEST: bool = cfg!(all(plant_wp_fault, qemu_crimson_test));

#[no_mangle]
pub unsafe extern "efiapi" fn kernel_exception_halt(vec: u64, err: u64, rip: u64, cr2: u64) -> ! {
    crate::secret::hal_scrub_all_secret_cells();
    crate::secret::hal_run_fatal_scrub_hook();
    crate::nvme::emergency_shutdown_nvme_if_live();
    crate::kbd::emergency_restore_if_active();
    enter_fatal();
    asm!("cli", options(nomem, nostack));
    serial_str("\nFATAL EXCEPTION vec=");
    serial_dec(vec);
    serial_str(" err=");
    serial_hex(err);
    serial_str(" rip=");
    serial_hex(rip);
    serial_str(" cr2=");
    serial_hex(cr2);
    serial_str("\n");
    if !QEMU_CRIMSON_TEST {
        maybe_qemu_shutdown();
        if ptr::read_volatile(ptr::addr_of!(IS_HYPERVISOR_GLOBAL)) {
            halt_forever();
        }
    }
    // NMI, double fault and machine check use one-page IST stacks.
    if !matches!(vec, 2 | 8 | 18) {
        try_fatal_display("FATAL: kernel exception\n", QEMU_CRIMSON_TEST);
    }
    bare_metal_reboot_cf9();
}

// ---------------------------------------------------------------------------
// Low-Level CPU / Port-I/O / Serial Helpers (Zero SSE/AVX)
// ---------------------------------------------------------------------------
pub(crate) unsafe fn halt_forever() -> ! {
    loop {
        asm!("cli", "hlt", options(nomem, nostack));
    }
}

#[inline(always)]
pub(crate) unsafe fn outb(port: u16, val: u8) {
    asm!("out dx, al", in("dx") port, in("al") val, options(nomem, nostack, preserves_flags));
}

#[inline(always)]
pub(crate) unsafe fn outw(port: u16, val: u16) {
    asm!("out dx, ax", in("dx") port, in("ax") val, options(nomem, nostack, preserves_flags));
}

#[inline(always)]
pub(crate) unsafe fn inb(port: u16) -> u8 {
    let val: u8;
    asm!("in al, dx", in("dx") port, out("al") val, options(nomem, nostack, preserves_flags));
    val
}

#[inline(always)]
pub(crate) fn cpuid(leaf: u32, subleaf: u32) -> (u32, u32, u32, u32) {
    let (eax, ebx, ecx, edx): (u32, u32, u32, u32);
    unsafe {
        asm!(
            "mov rsi, rbx",
            "cpuid",
            "xchg rsi, rbx",
            inout("eax") leaf => eax,
            inout("ecx") subleaf => ecx,
            out("rsi") ebx,
            lateout("edx") edx,
            options(nomem, nostack, preserves_flags),
        );
    }
    (eax, ebx, ecx, edx)
}

#[inline(never)]
pub(crate) unsafe fn fatal_halt(msg: &str) -> ! {
    crate::secret::hal_scrub_all_secret_cells();
    crate::secret::hal_run_fatal_scrub_hook();
    crate::nvme::emergency_shutdown_nvme_if_live();
    crate::kbd::emergency_restore_if_active();
    enter_fatal();
    serial_str(msg);
    maybe_qemu_shutdown();
    try_fatal_display(msg, false);
    if ptr::read_volatile(ptr::addr_of!(IS_HYPERVISOR_GLOBAL)) {
        halt_forever();
    }
    bare_metal_reboot_cf9();
}

pub(crate) unsafe fn bare_metal_reboot_cf9() -> ! {
    crate::secret::hal_scrub_all_secret_cells();
    crate::secret::hal_run_fatal_scrub_hook();
    crate::nvme::emergency_shutdown_nvme_if_live();
    crate::kbd::emergency_restore_if_active();
    // Latch FULL_RST (bit 3) + SYS_RST (bit 1) before rising RST_CPU (bit 2) so PCIe
    // endpoints (e.g., Intel AX211 after BME/MSI-X teardown) receive a full cold reset.
    let v = inb(0xCF9) & !0x0Eu8;
    outb(0xCF9, v | 0x0Au8);
    let mut d = 0u32;
    while d < 10_000 {
        cpu_pause();
        d = d.wrapping_add(1);
    }
    outb(0xCF9, v | 0x0Eu8);
    // Fallback if 0xCF9 is locked: keyboard controller reset pulse.
    let mut w = 0u32;
    while w < 100_000 {
        cpu_pause();
        w = w.wrapping_add(1);
    }
    outb(0x64, 0xFE);
    halt_forever();
}

#[inline(always)]
pub(crate) unsafe fn read_cs() -> u16 {
    let v: u16;
    asm!("mov {:x}, cs", out(reg) v, options(nomem, nostack, preserves_flags));
    v
}

#[inline(always)]
pub(crate) unsafe fn read_cr0() -> u64 {
    let v: u64;
    asm!("mov {}, cr0", out(reg) v, options(nomem, nostack, preserves_flags));
    v
}

#[inline(always)]
pub(crate) unsafe fn write_cr0(v: u64) {
    asm!("mov cr0, {}", in(reg) v, options(nostack));
}

#[inline(always)]
pub(crate) unsafe fn read_cr3() -> u64 {
    let v: u64;
    asm!("mov {}, cr3", out(reg) v, options(nomem, nostack, preserves_flags));
    v
}

#[inline(always)]
pub(crate) unsafe fn write_cr3(v: u64) {
    asm!("mov cr3, {}", in(reg) v, options(nostack));
}

#[inline(always)]
pub(crate) unsafe fn read_rsp() -> u64 {
    let v: u64;
    asm!("mov {}, rsp", out(reg) v, options(nomem, nostack, preserves_flags));
    v
}

#[inline(always)]
pub(crate) unsafe fn read_cr4() -> u64 {
    let v: u64;
    asm!("mov {}, cr4", out(reg) v, options(nomem, nostack, preserves_flags));
    v
}

#[inline(always)]
pub(crate) unsafe fn write_cr4(v: u64) {
    asm!("mov cr4, {}", in(reg) v, options(nostack));
}

#[inline(never)]
pub(crate) unsafe fn write_xcr0(xcr: u32, val: u64) {
    let lo = val as u32;
    let hi = (val >> 32) as u32;
    asm!("xsetbv", in("ecx") xcr, in("eax") lo, in("edx") hi, options(nostack));
}

#[inline(always)]
pub(crate) unsafe fn invlpg(va: u64) {
    asm!("invlpg [{}]", in(reg) va, options(nostack, preserves_flags));
}

#[inline(always)]
pub(crate) unsafe fn wbinvd() {
    asm!("wbinvd", options(nostack, preserves_flags));
}

#[inline(always)]
pub(crate) unsafe fn rdmsr(msr: u32) -> u64 {
    let (lo, hi): (u32, u32);
    asm!("rdmsr", in("ecx") msr, out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags));
    ((hi as u64) << 32) | (lo as u64)
}

#[inline(always)]
pub(crate) unsafe fn wrmsr(msr: u32, val: u64) {
    asm!(
        "wrmsr",
        in("ecx") msr,
        in("eax") val as u32,
        in("edx") (val >> 32) as u32,
        options(nostack, preserves_flags)
    );
}

#[inline(always)]
pub(crate) unsafe fn rdtsc() -> u64 {
    let (lo, hi): (u32, u32);
    asm!("rdtsc", out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags));
    ((hi as u64) << 32) | (lo as u64)
}

#[inline(always)]
pub(crate) unsafe fn mfence() {
    asm!("mfence", options(nostack, preserves_flags));
}

#[inline(always)]
pub(crate) unsafe fn sfence() {
    asm!("sfence", options(nostack, preserves_flags));
}
#[inline(never)]
pub(crate) unsafe fn verw_mds_clear() {
    let sel = (core::ptr::addr_of!(crate::kpti::KPTI_GDT_PAGE) as *const u8).add(0x188);
    asm!("verw word ptr [{}]", in(reg) sel, options(nostack, preserves_flags));
}
pub(crate) unsafe fn clear_debug_regs() {
    asm!("mov dr7, {}; mov dr6, {}", in(reg) 0x400u64, in(reg) 0xFFFF_0FF0u64, options(nostack, preserves_flags));
}
#[inline(always)]
pub(crate) unsafe fn cpu_pause() {
    asm!("pause", options(nomem, nostack));
}
#[inline(always)]
pub(crate) unsafe fn drain_irr_pulse() {
    asm!("sti", "nop", "cli", options(nostack));
}
#[inline(always)]
pub(crate) unsafe fn clflush_line(addr: u64) {
    asm!("clflush [{}]", in(reg) addr, options(nostack, preserves_flags));
}
pub(crate) unsafe fn clflush_range(start: u64, len: usize) {
    if len == 0 {
        return;
    }
    let mut off = 0usize;
    while off < len {
        clflush_line(start.wrapping_add(off as u64));
        off = off.wrapping_add(64);
    }
    clflush_line(start.wrapping_add((len - 1) as u64));
    mfence();
}

/// Safe wrapper over `clflush_range` for `#![forbid(unsafe_code)]` Layer-2 `kernel_prod_core` (`+0` asm).
#[inline(never)]
pub fn clflush_slice(buf: &[u8]) {
    if !buf.is_empty() {
        unsafe {
            clflush_range(buf.as_ptr() as u64, buf.len());
        }
    }
}

#[inline(never)]
unsafe fn sample_cpu_rng_256(use_rdseed: bool, out: *mut u8) -> bool {
    let mut prev = 0u64;
    let mut w = 0usize;
    while w < 4 {
        let mut tries = 0u32;
        let mut got = false;
        while tries < 32 {
            let val: u64;
            let ok: u8;
            if use_rdseed {
                asm!("rdseed {}", "setc {}", out(reg) val, out(reg_byte) ok, options(nomem, nostack));
            } else {
                asm!("rdrand {}", "setc {}", out(reg) val, out(reg_byte) ok, options(nomem, nostack));
            }
            if ok != 0 && val != 0 && val != u64::MAX && (w == 0 || val != prev) {
                prev = val;
                let dst = out.add(w * 8) as *mut u64;
                ptr::write_unaligned(dst, ptr::read_unaligned(dst) ^ val);
                got = true;
                break;
            }
            cpu_pause();
            tries = tries.wrapping_add(1);
        }
        if !got {
            return false;
        }
        w = core::hint::black_box(w.wrapping_add(1));
    }
    true
}

/// Collects up to 256 bits of CPU DRNG hardware entropy (XOR-mixing BOTH `RDSEED` and `RDRAND`
/// when supported, with Zen 2/5 erratum + NIST SP 800-90B repetition-count checks, honestly
/// accounting at most `256` bits total per NIST SP 800-90C).
#[inline(never)]
pub fn hw_entropy_256(out: &mut [u8; 32]) -> u16 {
    let p = out.as_mut_ptr();
    crate::secret::hal_explicit_zero(p, 32);
    let max_leaf = cpuid(0, 0).0;
    let mut ok = false;
    unsafe {
        if max_leaf >= 7 && ((cpuid(7, 0).1 >> 18) & 1) != 0 && sample_cpu_rng_256(true, p) {
            ok = true;
        }
        if max_leaf >= 1 && ((cpuid(1, 0).2 >> 30) & 1) != 0 && sample_cpu_rng_256(false, p) {
            ok = true;
        }
    }
    if ok { 256 } else { 0 }
}



const COM1: u16 = 0x3F8;

pub(crate) unsafe fn serial_init() {
    outb(COM1 + 1, 0x00);
    outb(COM1 + 3, 0x80);
    outb(COM1 + 0, 0x01); // 115200 baud
    outb(COM1 + 1, 0x00);
    outb(COM1 + 3, 0x03); // 8N1
    outb(COM1 + 2, 0xC7);
    outb(COM1 + 4, 0x0B);
    outb(COM1 + 7, 0x5a);
    let first = inb(COM1 + 7);
    outb(COM1 + 7, 0xa5);
    let second = inb(COM1 + 7);
    let status = inb(COM1 + 5);
    let dead = first != 0x5a || second != 0xa5 || status == 0xff;
    ptr::write_volatile(ptr::addr_of_mut!(SERIAL_DEAD), dead);
    if !serial_dead() { serial_str("SERIAL_PROBE: OK\n"); }
}

pub fn serial_dead() -> bool {
    unsafe { ptr::read_volatile(ptr::addr_of!(SERIAL_DEAD)) }
}

/// IA32_APERF and IA32_MPERF. Never probe the MSRs by faulting.
pub fn perf_counters() -> Option<(u64, u64)> {
    if cpuid(0, 0).0 < 6 || cpuid(6, 0).2 & 1 == 0 {
        return None;
    }
    Some(unsafe { (rdmsr(0xe8), rdmsr(0xe7)) })
}

#[inline(never)]
pub(crate) unsafe fn serial_byte(b: u8) {
    if ptr::read_volatile(ptr::addr_of!(SERIAL_DEAD)) {
        return;
    }
    let mut tries = 0u32;
    while (inb(COM1 + 5) & 0x20) == 0 {
        tries = tries.wrapping_add(1);
        if tries >= 200_000 {
            ptr::write_volatile(ptr::addr_of_mut!(SERIAL_DEAD), true);
            return;
        }
    }
    outb(COM1, b);
}

#[inline(never)]
pub(crate) unsafe fn serial_str(s: &str) {
    let p = s.as_ptr();
    let len = s.len();
    let mut i = 0usize;
    while i < len {
        let b = *p.add(i);
        if b == b'\n' {
            serial_byte(b'\r');
        }
        serial_byte(b);
        i = i.wrapping_add(1);
    }
}

#[inline(never)]
pub(crate) unsafe fn serial_dec(mut v: u64) {
    if v == 0 {
        serial_byte(b'0');
        return;
    }
    let mut buf = [0u8; 20];
    let bp = buf.as_mut_ptr();
    let mut i = 20usize;
    while v > 0 && i > 0 {
        i = i.wrapping_sub(1);
        *bp.add(i) = b'0'.wrapping_add((v % 10) as u8);
        v /= 10;
    }
    let mut k = i;
    while k < 20 {
        serial_byte(*bp.add(k));
        k = k.wrapping_add(1);
    }
}

#[inline(never)]
pub(crate) unsafe fn serial_hex(mut v: u64) {
    const DIG: &[u8; 16] = b"0123456789abcdef";
    serial_str("0x");
    if v == 0 {
        serial_byte(b'0');
        return;
    }
    let mut buf = [0u8; 16];
    let bp = buf.as_mut_ptr();
    let dp = DIG.as_ptr();
    let mut i = 16usize;
    while v > 0 && i > 0 {
        i = i.wrapping_sub(1);
        *bp.add(i) = *dp.add((v & 0xF) as usize);
        v >>= 4;
    }
    let mut k = i;
    while k < 16 {
        serial_byte(*bp.add(k));
        k = k.wrapping_add(1);
    }
}

