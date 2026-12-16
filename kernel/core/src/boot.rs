//! Layer 2 Core — Explicit Gregory 6.1 top-to-bottom boot sequence over affine HAL typestates.
//!
//! Every phase consumes the previous linear token so no phase can be skipped or reordered:
//! `UefiBoot -> ExitedBoot -> CpuSealed -> PagingSealed -> KStackSealed -> VtdLocked -> PciSealed -> TimerReady -> KptiDomainsBuilt -> KernelRuntime`.

use kernel_hal::cpu::{halt_with_fatal, hold_and_cold_reboot, rdtsc_now, log_dec, log_hex, log_init, log_str, shutdown_or_halt};
use kernel_hal::types::{BootMode, KStackReport, KStackSealed, UefiBoot};
use slots::{expected_smoke_checksum, smoke_block_byte};

use crate::beat::{
    run_60hz_and_144hz_beats, run_live_quarantine_self_test, run_sched_self_test,
    run_two_domain_scheduled_beats,
};
use crate::selftest::{run_hostile_ring3_suite, run_option_a_self_test, run_slice6_phase2};

pub fn run_kernel(uefi: UefiBoot) -> ! {
    log_init();
    log_str("\n=== CreateOS v2 M2b Hardware-Wall + 60 Hz Heartbeat ===\n");

    // Step 1: Collect UEFI/GOP/ACPI/PE W^X + ExitBootServices (IF=0)
    let exited = uefi.collect_and_exit();
    {
        let info = exited.info();
        log_str("UEFI_INFO: img=");
        log_hex(info.image_base.raw());
        log_str(" size=");
        log_hex(info.image_size);
        log_str(" fb=");
        log_hex(info.gop.fb_base.raw());
        log_str(" fb_sz=");
        log_hex(info.gop.fb_size);
        log_str(" res=");
        log_dec(info.gop.h_res as u64);
        log_str("x");
        log_dec(info.gop.v_res as u64);
        log_str(" ecam=");
        log_hex(info.ecam_base.raw());
        log_str(" dmar0=");
        log_hex(info.dmar0_base.raw());
        log_str(" dmar1=");
        log_hex(info.dmar1_base.raw());
        log_str(" hv=");
        log_dec(info.features.is_hypervisor as u64);
        log_str("\nEXIT_BOOT_SERVICES: OK (IF=0)\n");
    }

    // Step 2: Verus boot_guards + SMEP/SMAP/UMIP + .kpti bounds + sealed GDT/TSS/IDT
    let (cpu_sealed, gdt_rep) = exited.seal_cpu_and_gdt();
    log_str("GDT_SEALED: OK limit=55 old_cs=");
    log_hex(gdt_rep.old_cs as u64);
    log_str(" alias_slot=");
    log_dec(gdt_rep.alias_slot as u64);
    log_str(" new_cs=");
    log_hex(gdt_rep.new_cs as u64);
    log_str("\n");

    // Step 3: PAT1=WC + 4-level kernel page tables + cap_pt audit + T8 pin + IA32_SPEC_CTRL
    let pe_secs = cpu_sealed.info().pe_sections;
    let feat = cpu_sealed.info().features;
    let (paging_sealed, pg_rep, t8_rep, spec_rep) = cpu_sealed.seal_paging_and_t8();
    log_str("M2B_PAGING_PAT: OK pat=");
    log_hex(pg_rep.pat_msr);
    log_str(" cr0_wp=");
    log_dec(pg_rep.cr0_wp);
    log_str(" audited_leaves=");
    log_dec(pg_rep.audited_leaves);
    log_str(" split_pts=");
    log_dec(pg_rep.split_pts);
    log_str(" pe_secs=");
    log_dec(pe_secs);
    log_str("\nCAP_PT_AUDIT: OK critical_pages=");
    log_dec(pg_rep.cap_audited);
    log_str("\nCPU_T8_SEAL: OK cr0=");
    log_hex(t8_rep.cr0);
    log_str(" cr4=");
    log_hex(t8_rep.cr4);
    log_str(" efer=");
    log_hex(t8_rep.efer);
    log_str(" smep=");
    log_dec(feat.has_smep as u64);
    log_str(" smap=");
    log_dec(feat.has_smap as u64);
    log_str(" umip=");
    log_dec(feat.has_umip as u64);
    log_str("\nSPEC_CTRL_SEAL: OK spec_ctrl=");
    log_hex(spec_rep.spec_ctrl_val);
    log_str(" ibrs_ibpb=");
    log_dec(spec_rep.has_ibrs_ibpb as u64);
    log_str(" ibrs_all=");
    log_dec(spec_rep.has_ibrs_all as u64);
    log_str(" pbrsb_no=");
    log_dec(spec_rep.has_pbrsb_no as u64);
    log_str(" core_type=");
    log_hex(spec_rep.bsp_core_type as u64);
    log_str(" hybrid=");
    log_dec(spec_rep.is_hybrid as u64);
    log_str(" pcore_ok=");
    log_dec(spec_rep.bsp_is_pcore as u64);
    log_str(" sig=");
    log_hex(spec_rep.cpu_sig as u64);
    log_str(" ucode=");
    log_hex(spec_rep.ucode_rev as u64);
    log_str(" bpi_ok=");
    log_dec(spec_rep.ucode_bpi_ok as u64);
    log_str(" rfds_no=");
    log_dec(spec_rep.rfds_no as u64);
    log_str(" rfds_clr=");
    log_dec(spec_rep.rfds_clear as u64);
    log_str(" rrsba_s=");
    log_dec(spec_rep.rrsba_dis_s_on as u64);
    log_str(" bhi_s=");
    log_dec(spec_rep.bhi_dis_s_on as u64);
    log_str(" ssbd=");
    log_dec(spec_rep.ssbd_on as u64);
    log_str(" smrr=");
    log_dec(spec_rep.smrr_valid as u64);
    log_str(" fc_lock=");
    log_dec(spec_rep.feature_ctrl_locked as u64);
    log_str(" g9=");
    log_dec(spec_rep.gate9_mandatory_ok as u64);
    log_str("\n");

    // Step 3b: Permanently switch RSP off UEFI stack onto KSTACK_GUARDED.stack (above P=0 guard page)
    paging_sealed.enter_guarded_kstack(run_on_guarded_kstack)
}

fn run_on_guarded_kstack(kstack_sealed: KStackSealed, ks_rep: KStackReport) -> ! {
    if kstack_sealed.boot_mode() == BootMode::Session {
        run_session_on_kstack(kstack_sealed, ks_rep)
    }
    run_verify_on_kstack(kstack_sealed, ks_rep)
}

#[inline(never)]
fn prepare_session_runtime(kstack_sealed: KStackSealed, ks_rep: KStackReport) -> kernel_hal::types::KernelRuntime {
    let (mut rt, _dom1_slot, dom2_cap, _timer_rep, _beat_rate, _smoke_count, _expected_sum, _v1_ud2_block, _sentinel) =
        seal_hardware_walls(kstack_sealed, ks_rep);
    // Seal AVX2 XCR0 + S_RO clean XSAVE page AND permanently consume `dom2_cap` (sealing
    // `DOM2_CODE_PAGE` S_RO with a 2-byte `ud2`-only trap) for 100% hardware-wall parity!
    let _avx = rt.enable_avx2_and_seal_xsave();
    const DOM2_TRAP_ONLY: [u8; 2] = [0x0F, 0x0B];
    if rt.transition_dom2_to_verified_consumer(dom2_cap, &DOM2_TRAP_ONLY, 16).is_err() {
        halt_with_fatal("FATAL: Mode::Session DOM2 S_RO seal failed\n");
    }
    rt
}

#[inline(never)]
fn run_session_on_kstack(kstack_sealed: KStackSealed, ks_rep: KStackReport) -> ! {
    log_str("BOOT_MODE: session\n");
    let mut rt = prepare_session_runtime(kstack_sealed, ks_rep);
    kernel_hal::paging::kstack_paint();
    let _reboot = crate::console::run_session(&mut rt);
    finish_session_boot(&mut rt)
}

#[inline(never)]
fn run_verify_on_kstack(kstack_sealed: KStackSealed, ks_rep: KStackReport) -> ! {
    log_str("BOOT_MODE: verify\n");
    let (mut rt, hostile) = prepare_runtime(kstack_sealed, ks_rep);
    let ticks = rt.timer_report().beat_ticks;
    crate::beat_v1::run_step9_v1_ring3_suite(&mut rt, ticks);
    let bars = crate::beat_v1l::run(&mut rt, ticks);
    rt.nvme_stage12();
    let soldiers = crate::beat_v1l::run_step12_soldiers_10k(&mut rt, ticks);
    let reboot = crate::console::run(&mut rt);
    finish_boot(&mut rt, hostile, &bars, soldiers, reboot)
}

#[inline(never)]
fn finish_session_boot(rt: &mut kernel_hal::types::KernelRuntime) -> ! {
    let final_sweep = rt.audit_final_kernel_cr3();
    log_str("KERNEL_PT_SWEEP_FINAL: OK leaves_2m=");
    log_dec(final_sweep.leaves_2m);
    log_str(" leaves_4k=");
    log_dec(final_sweep.leaves_4k);
    log_str(" exec_4k=");
    log_dec(final_sweep.exec_4k);
    log_str(" va_eq_pa=1 vtd_ro=");
    log_dec(rt.vtd_report().vtd_ro_pages as u64);
    log_str(" xsave_ro=1 kpt_upper_ro=");
    log_dec(final_sweep.kpt_upper_ro);
    log_str("\n=== CREATEOS STEP18 SESSION COMPLETE ===\n");
    if rt.info().features.is_hypervisor {
        shutdown_or_halt();
    }
    hold_and_cold_reboot(rt.timer_report().tsc_hz);
}

// Steps 4-8 hardware security walls — shared 100% identically by BOTH `Mode::Session` and `Mode::Verify`!
#[inline(never)]
fn seal_hardware_walls(kstack_sealed: KStackSealed, ks_rep: KStackReport) -> (
    kernel_hal::types::KernelRuntime,
    kernel_hal::types::ValidatedDom1Slot,
    kernel_hal::types::Dom2SelfTestCap,
    kernel_hal::types::TimerInitReport,
    boot_guards::Rate,
    u64,
    u64,
    [u8; 35],
    u64,
) {
    log_str("KSTACK_SWITCH: OK rsp=");
    log_hex(ks_rep.rsp);
    log_str(" base=");
    log_hex(ks_rep.stack_base);
    log_str(" top=");
    log_hex(ks_rep.stack_top);
    log_str(" guard_unmapped=");
    log_dec(ks_rep.guard_unmapped as u64);
    log_str("\n");

    // Step 4: Intel VT-d deny-all DMA + empty IRE=1 + DMAR MMIO unmap (BEFORE PCIe/ECAM sweep!)
    let (vtd_locked, vtd_rep) = kstack_sealed.seal_vtd_and_unmap_dmar();
    log_str("VTD_SEAL: OK units=");
    log_dec(vtd_rep.units as u64);
    log_str(" tes_mask=");
    log_hex(vtd_rep.tes_mask as u64);
    log_str(" deny_all_mask=");
    log_hex(vtd_rep.deny_all_mask as u64);
    log_str(" ires_mask=");
    log_hex(vtd_rep.ires_mask as u64);
    log_str(" igpu_bios_te=");
    log_dec(vtd_rep.igpu_bios_te as u64);
    log_str(" clflush=");
    log_dec(vtd_rep.clflush as u64);
    log_str("\nNVME_VTD: units=");
    log_dec(vtd_rep.nvme_slpt_units as u64);
    log_str("\nVTD_IGPU_SLPT: OK bdf=00:02.0 levels=");
    log_dec(vtd_rep.igpu_slpt.agaw_levels as u64);
    log_str(" fb_2m=");
    log_dec(vtd_rep.igpu_slpt.fb_2m_pages as u64);
    log_str(" rmrr=");
    log_dec(vtd_rep.igpu_slpt.rmrr_ranges as u64);
    log_str(" fb_ro=1 rmrr_rw=1 disjoint=1 hw=");
    log_dec(vtd_rep.igpu_slpt.installed_on_hw as u64);
    log_str(" fsts_clean=");
    log_dec(vtd_rep.igpu_slpt.fsts_clean as u64);
    log_str(" fsts=");
    log_hex(vtd_rep.igpu_slpt.fsts_raw as u64);
    log_str("\nDMAR_UNMAPPED: OK\n");

    // Step 5: 256-bus PCIe BME/MSI/MSI-X/NVMe seal + 256 MiB ECAM unmap + 39 upper KPT S_RO + CR3 sweep
    let (pci_sealed, pci_stats, upper_ro, pt_sweep) = vtd_locked.seal_pci_and_unmap_ecam();
    log_str("PCI_SEAL: OK funcs=");
    log_dec(pci_stats.total_funcs as u64);
    log_str(" bme_off=");
    log_dec(pci_stats.bme_cleared as u64);
    log_str(" msi_off=");
    log_dec(pci_stats.msi_cleared as u64);
    log_str(" msix_off=");
    log_dec(pci_stats.msix_cleared as u64);
    log_str(" nvme_off=");
    log_dec(pci_stats.nvme_quiesced as u64);
    log_str(" ats_off=");
    log_dec(pci_stats.ats_cleared as u64);
    log_str(" pri_off=");
    log_dec(pci_stats.pri_cleared as u64);
    log_str(" pasid_off=");
    log_dec(pci_stats.pasid_cleared as u64);
    log_str(" acs=");
    log_dec(pci_stats.acs_caps as u64);
    log_str("\nECAM_UNMAPPED: OK\nKPT_UPPER_RO: OK pages=");
    log_dec(upper_ro);
    log_str("\nKERNEL_PT_SWEEP: OK leaves_2m=");
    log_dec(pt_sweep.leaves_2m);
    log_str(" leaves_4k=");
    log_dec(pt_sweep.leaves_4k);
    log_str(" exec_4k=");
    log_dec(pt_sweep.exec_4k);
    log_str(" user=0 wx_violations=0 kpt_upper_ro=");
    log_dec(pt_sweep.kpt_upper_ro);
    log_str("\n");

    // Step 6: Legacy 8259/IOAPIC mask + LAPIC timer calibration
    let (timer_ready, timer_rep, beat_rate) = pci_sealed.init_apic_and_timer();
    log_str("APIC_INIT: OK base=");
    log_hex(timer_rep.apic_phys_base);
    log_str(" ioapic_masked=");
    log_dec(timer_rep.ioapic_masked as u64);
    log_str(" beat_ticks=");
    log_dec(timer_rep.beat_ticks);
    log_str("\nBEAT_RATE: 60/1 base_ticks=");
    log_dec(timer_rep.beat_ticks);
    log_str(" rem=");
    log_dec(timer_rep.beat_rem);
    log_str("\n");

    // Step 7: Build & audit KPTI domains (yields linear KptiDomainsBuilt)
    let (domains_built, dom_rep) = timer_ready.build_kpti_domains();
    log_str("KPTI_DOMAINS: OK dom1_cr3=");
    log_hex(dom_rep.dom1_cr3.raw());
    log_str(" dom2_cr3=");
    log_hex(dom_rep.dom2_cr3.raw());
    log_str(" audited=");
    log_dec(dom_rep.audited_entries);
    log_str(" verw=");
    log_dec(dom_rep.do_verw);
    log_str("\n");

    // Step 7b: Phase 3 Track 2 — Verus FIPS 180-4 SHA-256 NIST test-vector verification
    if !sha256::verify_nist_sha256_vectors() {
        halt_with_fatal("FATAL: Verus FIPS 180-4 SHA-256 NIST self-test failed\n");
    }
    let h_empty = sha256::sha256_bytes(&[]);
    let h_abc = sha256::sha256_bytes(b"abc");
    let h_two = sha256::sha256_bytes(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq");
    if h_empty.words[0] != 0xe3b0c442 || h_abc.words[0] != 0xba7816bf || h_two.words[0] != 0x248d6a61 {
        halt_with_fatal("FATAL: SHA-256 NIST prefix digest mismatch\n");
    }
    log_str("SHA256_NIST: OK empty=e3b0c442 abc=ba7816bf two_block=248d6a61\n");

    // Step 8: Unified ud2-only V1 admission via Verus LiveSwapSlot + post-seal validate_block
    let mut v1_ud2_block = [0u8; 35];
    let mut i = 0usize;
    while i < 33 {
        v1_ud2_block[i] = match smoke_block_byte(i) {
            Some(b) => b,
            None => halt_with_fatal("FATAL: smoke_block_byte out of range\n"),
        };
        i += 1;
    }
    v1_ud2_block[33] = 0x0F; // ud2
    v1_ud2_block[34] = 0x0B;

    let smoke_count: u64 = 64;
    let expected_sum = match expected_smoke_checksum(smoke_count) {
        Some(v) => v,
        None => halt_with_fatal("FATAL: expected_smoke_checksum failed\n"),
    };
    let (mut rt, dom1_slot, dom2_cap, v1_rep) =
        match domains_built.admit_initial_dom1(&v1_ud2_block, 128) {
            Ok(quad) => quad,
            Err(_) => halt_with_fatal("FATAL: LiveSwapSlot rejected valid ud2 V1 block\n"),
        };
    let sentinel: u64 = 0xDEAD_BEEF_CAFE_BABE;
    rt.init_dom1_sentinels(sentinel, 0x5A5A_1234_ABCD_EF01);

    log_str("BLOCK_ADMIT: OK len=");
    log_dec(v1_rep.byte_len as u64);
    log_str(" phase=RX exit=ud2 expected_sum=");
    log_dec(expected_sum);
    log_str(" sha256_w0=");
    log_hex(dom1_slot.active_sha256().words[0] as u64);
    log_str("\n");

    (rt, dom1_slot, dom2_cap, timer_rep, beat_rate, smoke_count, expected_sum, v1_ud2_block, sentinel)
}

// Release all the boot and quarantine temporaries before interpreter recursion.
#[inline(never)]
fn prepare_runtime(kstack_sealed: KStackSealed, ks_rep: KStackReport)
    -> (kernel_hal::types::KernelRuntime, crate::selftest::HostileSuiteReport) {
    let (mut rt, mut dom1_slot, mut dom2_cap, timer_rep, beat_rate, smoke_count, expected_sum, v1_ud2_block, sentinel) =
        seal_hardware_walls(kstack_sealed, ks_rep);
    // Step 9: Isolated Ring-3 hostile sandbox verification (25/25)
    let hostile = run_hostile_ring3_suite(&mut rt, &mut dom2_cap);

    // Step 10: Unified ud2-only 60 Hz (15 beats) + 144 Hz (5 beats) + Gregory RDTSC cycle trap
    run_60hz_and_144hz_beats(&mut rt, &dom1_slot, beat_rate, smoke_count, expected_sum, sentinel);

    // Step 11: Option-A SMI blame + n=3 quarantine self-test
    run_option_a_self_test(timer_rep.beat_ticks);

    // Step 12: Slice 6 Phase 2 (KEdit atomic live swap + AVX2 XRSTOR zero-leak + FTZ+DAZ compute)
    run_slice6_phase2(&mut rt, &mut dom1_slot, &mut dom2_cap, expected_sum);

    // Step 12b: Slice 7 Verus BeatScheduler self-test + one-shot transition of DOM2 from hostile
    // probe sandbox into a LiveSwapSlot-admitted ud2-only Consumer over cap_pt U_RO shared COL_A!
    run_sched_self_test(timer_rep.beat_ticks);
    // Verified ud2-only Consumer block (32 bytes, 11 insns):
    //   rcx = USER_RO_COL_VA (DOM1 COL_A_PAGE via U_RO), rdx = USER_COL_VA (DOM2_COL_PAGE via U_RW)
    //   for i in 0..64: v = 2 * col_a[i]; dom2_col[i] = v; rax += v; ud2
    const DOM2_CONSUMER_BLOCK: [u8; 32] = [
        0x31, 0xC0,                   // xor eax, eax
        0x4D, 0x31, 0xC0,             // xor r8, r8
        0x49, 0x83, 0xF8, 0x40,       // cmp r8, 64
        0x73, 0x13,                   // jae +19 (-> offset 30: ud2)
        0x4E, 0x8B, 0x0C, 0xC1,       // mov r9, [rcx + r8*8]
        0x4D, 0x01, 0xC9,             // add r9, r9
        0x4E, 0x89, 0x0C, 0xC2,       // mov [rdx + r8*8], r9
        0x4C, 0x01, 0xC8,             // add rax, r9
        0x49, 0xFF, 0xC0,             // inc r8
        0xEB, 0xE7,                   // jmp -25 (-> offset 5: cmp)
        0x0F, 0x0B,                   // ud2
    ];
    // Permanently consumes `dom2_cap` (revoking all hostile probe authority forever)!
    let (dom2_slot, d2_rep) = match rt.transition_dom2_to_verified_consumer(dom2_cap, &DOM2_CONSUMER_BLOCK, 128) {
        Ok(pair) => pair,
        Err(_) => halt_with_fatal("FATAL: LiveSwapSlot rejected DOM2 verified consumer block\n"),
    };
    log_str("DOM2_CONSUMER_ADMIT: OK len=");
    log_dec(d2_rep.byte_len as u64);
    log_str(" phase=RX exit=ud2 shared_ro_cap_pt=1 sha256_w0=");
    log_hex(dom2_slot.active_sha256().words[0] as u64);
    log_str("\n");
    run_two_domain_scheduled_beats(
        &mut rt,
        &mut dom1_slot,
        &dom2_slot,
        &v1_ud2_block,
        timer_rep.beat_ticks,
        smoke_count,
        expected_sum,
    );
    run_live_quarantine_self_test(
        &mut rt,
        &mut dom1_slot,
        &dom2_slot,
        &v1_ud2_block,
        timer_rep.beat_ticks,
        smoke_count,
        expected_sum,
    );

    (rt, hostile)
}

#[inline(never)]
fn finish_boot(rt: &mut kernel_hal::types::KernelRuntime, hostile: crate::selftest::HostileSuiteReport,
    bars: &crate::beat_v1l::Bars, soldiers: (u64,u64,u64,u16), reboot: bool) -> ! {
    // Final post-Step-12 exhaustive 4-level Kernel CR3 sweep (VA==PA identity, zero W^X aliasing,
    // ECAM/DMAR/IOAPIC P=0, GDT/IDT/XSAVE/all VT-d pages S_RO)!
    let final_sweep = rt.audit_final_kernel_cr3();
    log_str("KERNEL_PT_SWEEP_FINAL: OK leaves_2m=");
    log_dec(final_sweep.leaves_2m);
    log_str(" leaves_4k=");
    log_dec(final_sweep.leaves_4k);
    log_str(" exec_4k=");
    log_dec(final_sweep.exec_4k);
    log_str(" va_eq_pa=1 vtd_ro=");
    log_dec(rt.vtd_report().vtd_ro_pages as u64);
    log_str(" xsave_ro=1 kpt_upper_ro=");
    log_dec(final_sweep.kpt_upper_ro);
    log_str("\n");

    log_str("SPURIOUS_IRQS: ");
    log_dec(rt.spurious_irq_count());
    log_str("\n=== SLICE6 VALIDATOR KEDIT AVX2 KERNEL COMPLETE ===\n");

    if reboot {
        if rt.info().features.is_hypervisor { shutdown_or_halt(); }
        hold_and_cold_reboot(rt.timer_report().tsc_hz);
    }
    let third = media_rows(rt, soldiers);
    // Step 13: Bare-metal optical telemetry bar + clean CF9 cold reboot (or QEMU shutdown)
    if !rt.info().features.is_hypervisor {
        let f = rt.info().features;
        let vtd_r = *rt.vtd_report();
        let pci_s = *rt.pci_stats();
        let b0: u8 = 0xFF;
        let b1: u8 = hostile.passed as u8;
        let b2: u8 = 15;
        let b3: u8 = 5;
        let b4: u8 = (((vtd_r.units & 0xF) << 4)
            | ((vtd_r.deny_all_mask & 3) << 2)
            | (vtd_r.ires_mask & 3)) as u8;
        let b5: u8 = (f.has_smep as u8)
            | ((f.has_smap as u8) << 1)
            | ((f.has_umip as u8) << 2)
            | ((f.has_md_clear as u8) << 3)
            | ((hostile.flag_scrub_ok as u8) << 4)
            | ((hostile.torn_col_ok as u8) << 5)
            | (((rt.spec_report().bsp_is_pcore && vtd_r.igpu_slpt.installed_on_hw && vtd_r.igpu_slpt.fsts_clean) as u8) << 6)
            | (((pci_s.nvme_quiesced > 0) as u8) << 7);
        let b6: u8 = b0 ^ b1 ^ b2 ^ b3 ^ b4 ^ b5;
        let payload: [u8; 7] = [b0, b1, b2, b3, b4, b5, b6];
        rt.paint_optical_bar(&payload);
        let hold = rt.timer_report().tsc_hz.saturating_mul(5);
        let rotation = rdtsc_now().raw();
        for phase in 0..5u8 {
            match phase % 3 {
                0 => rt.paint_optical_rows(bars),
                1 => crate::beat_v1l::apps::paint(rt),
                _ => rt.paint_optical_rows(&third),
            }
            let deadline = hold.saturating_mul(phase as u64 + 1);
            while rdtsc_now().raw().wrapping_sub(rotation) < deadline {
                core::hint::spin_loop();
            }
        }
        rt.paint_optical_rows(&third);
        hold_and_cold_reboot(rt.timer_report().tsc_hz);
    }

    shutdown_or_halt();
}

// Payloads are little endian. Clamped u32 timings, exact low 64 SMART bits.
#[inline(never)]
fn media_rows(
    rt: &kernel_hal::types::KernelRuntime,
    soldiers: (u64, u64, u64, u16),
) -> crate::beat_v1l::Bars {
    const STEP12_TAGS: [u8; 7] = [0x90, 0x93, 0x95, 0x96, 0x99, 0x9a, 0x9c];
    let m = rt.media_report();
    let (work, total, hwm, fold) = soldiers;
    let v = rt.vtd_report();
    let wo = v.nvme_slpt_units == 1 && v.vtd_ro_pages == 20;
    let mut mask = 0u32;
    for (i, b) in [
        m.mib > 0,
        wo,
        m.identified,
        m.manifest_ok,
        m.kat,
        m.complete,
        m.shutdown_ok,
        true,
        hwm > 0 && hwm <= 8600,
        m.rejected == 0 && m.frames > 0,
    ]
    .iter()
    .enumerate()
    {
        mask |= (*b as u32) << i;
    }
    // Reaching here means all three soldier reference checks succeeded.
    let mut rows = [[0u8; 14]; 7];
    let layouts = [
        [
            (m.mib, 2),
            (m.base >> 21, 2),
            (m.zero_us, 4),
            (m.bdf as u64, 2),
            (m.lba as u64, 2),
        ],
        [
            (m.mdts_kib as u64, 2),
            (v.vtd_ro_pages as u64, 1),
            (wo as u64, 1),
            (m.nvme_mbps, 4),
            (m.sha_mbps, 4),
        ],
        [(work, 4), (total - work, 4), (total, 4), (0, 0), (0, 0)],
        [
            (m.frames as u64, 2),
            (m.decode_us, 4),
            (m.sha_us, 4),
            (fold as u64, 2),
            (0, 0),
        ],
        [
            (m.blit_us, 4),
            (m.frame_max_us, 4),
            (rt.info().gop.pixel_format as u64, 1),
            (m.shutdown_ok as u64, 1),
            (m.rejected as u64, 2),
        ],
        [(m.unsafe_shdn, 8), (mask as u64, 4), (0, 0), (0, 0), (0, 0)],
        [(m.pwr_cyc, 8), (hwm, 2), (1, 1), (0, 1), (0, 0)],
    ];
    for (i, row) in rows.iter_mut().enumerate() {
        row[0] = STEP12_TAGS[i];
        let mut j = 1;
        for (val, len) in layouts[i] {
            let n = if len == 8 {
                val
            } else {
                val.min((1u64 << (len * 8)) - 1)
            };
            for k in 0..len {
                row[j] = (n >> (k * 8)) as u8;
                j += 1;
            }
        }
        row[13] = crate::beat_v1l::crc8(row.get(..13).unwrap());
        log_str("STEP12_OPTICAL:");
        for b in row {
            log_str(" ");
            log_dec(*b as u64);
        }
        log_str("\n");
    }
    rows
}
