//! Layer 1 HAL — Low-level x86-64 CPU registers, MSRs, serial, reboot, and halt (zero SSE/AVX).
//!
//! Only `kernel_hal` may execute `unsafe` hardware instructions or inline assembly (Rule E8).

use core::arch::asm;
use core::ptr;

use boot_guards::{compute_t8_control_regs, CR4_PGE, EFER_NXE, EFER_SCE};
use validator::{compute_xcr0_avx2, XSAVE_MIN_AREA_BYTES};

use crate::types::{CpuFeatures, SpecCtrlReport, T8SealReport, TscTicks};

pub(crate) static mut IS_HYPERVISOR_GLOBAL: bool = false;
pub(crate) static mut HAS_IBRS_IBPB_GLOBAL: bool = false;
static mut SERIAL_DEAD: bool = false;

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
    unsafe {
        serial_str("\nPANIC: kernel panic reached, halting\n");
        maybe_qemu_shutdown();
        halt_forever();
    }
}

pub fn shutdown_or_halt() -> ! {
    unsafe {
        maybe_qemu_shutdown();
        halt_forever();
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

    // H4: Speculation controls (IBRS + RRSBA_DIS_S + BHI_DIS_S + initial IBPB)
    let max_leaf = cpuid(0, 0).0;
    let cp7_0 = if max_leaf >= 7 { cpuid(7, 0) } else { (0, 0, 0, 0) };
    let has_ibrs_ibpb = (cp7_0.3 & (1u32 << 26)) != 0;
    let has_arch_cap = (cp7_0.3 & (1u32 << 29)) != 0;
    let arch_cap = if has_arch_cap { rdmsr(0x10A) } else { 0u64 };
    let has_ibrs_all = has_arch_cap && ((arch_cap & (1u64 << 1)) != 0);
    let has_pbrsb_no = has_arch_cap && ((arch_cap & (1u64 << 24)) != 0);
    if !features.is_hypervisor && (!has_ibrs_ibpb || !has_ibrs_all) {
        fatal_halt("FATAL: bare-metal CPU lacks persistent eIBRS (IBRS_IBPB=0 or IA32_ARCH_CAPABILITIES.IBRS_ALL=0)\n");
    }
    ptr::write_volatile(ptr::addr_of_mut!(HAS_IBRS_IBPB_GLOBAL), has_ibrs_ibpb);
    let mut spec_ctrl_val = 0u64;
    if has_ibrs_ibpb {
        spec_ctrl_val |= 1u64 << 0; // IBRS / eIBRS
        if cp7_0.0 >= 2 {
            let cp7_2 = cpuid(7, 2);
            if (cp7_2.3 & (1u32 << 2)) != 0 {
                spec_ctrl_val |= 1u64 << 5; // RRSBA_DIS_S
            }
            if (cp7_2.3 & (1u32 << 4)) != 0 {
                spec_ctrl_val |= 1u64 << 10; // BHI_DIS_S
            }
        }
        wrmsr(0x48, spec_ctrl_val);
        wrmsr(0x49, 1); // Initial IBPB flush
    }
    let cp7_0_edx = cp7_0.3;
    let is_hybrid = (cp7_0_edx & (1u32 << 15)) != 0;
    let bsp_core_type = if max_leaf >= 0x1A { (cpuid(0x1A, 0).0 >> 24) & 0xFF } else { 0 };
    let bsp_is_pcore = !is_hybrid || bsp_core_type == 0x40;
    if is_hybrid && !features.is_hypervisor && bsp_core_type != 0x40 {
        fatal_halt("FATAL: hybrid Intel CPU booted BSP on non-P-core (expected CPUID.0x1A == 0x40)\n");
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

#[no_mangle]
pub unsafe extern "efiapi" fn kernel_exception_halt(vec: u64, err: u64, rip: u64, cr2: u64) -> ! {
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
    maybe_qemu_shutdown();
    halt_forever();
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
    serial_str(msg);
    maybe_qemu_shutdown();
    halt_forever();
}

pub(crate) unsafe fn bare_metal_reboot_cf9() -> ! {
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
    asm!("mov cr0, {}", in(reg) v, options(nomem, nostack));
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
    asm!("mov cr4, {}", in(reg) v, options(nomem, nostack));
}

#[inline(never)]
pub(crate) unsafe fn write_xcr0(xcr: u32, val: u64) {
    let lo = val as u32;
    let hi = (val >> 32) as u32;
    asm!("xsetbv", in("ecx") xcr, in("eax") lo, in("edx") hi, options(nomem, nostack));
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
        options(nomem, nostack, preserves_flags)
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
pub(crate) unsafe fn clear_debug_regs() {
    asm!("mov dr7, {}; mov dr6, {}", in(reg) 0x400u64, in(reg) 0xFFFF_0FF0u64, options(nostack, preserves_flags));
}
#[inline(always)]
pub(crate) unsafe fn cpu_pause() {
    asm!("pause", options(nomem, nostack));
}
#[inline(always)]
pub(crate) unsafe fn drain_irr_pulse() {
    asm!("sti", "nop", "cli", options(nomem, nostack));
}
#[inline(always)]
pub(crate) unsafe fn clflush_line(addr: u64) {
    asm!("clflush [{}]", in(reg) addr, options(nostack, preserves_flags));
}
pub(crate) unsafe fn clflush_range(start: u64, len: usize) {
    let mut off = 0usize;
    while off < len {
        clflush_line(start.wrapping_add(off as u64));
        off = off.wrapping_add(64);
    }
    mfence();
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
    ptr::write_volatile(ptr::addr_of_mut!(SERIAL_DEAD), false);
}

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

