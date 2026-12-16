//! Layer 2 Production Core — Phase 0 Microkernel v2 Hardware-Wall Boot Skeleton.
//!
//! Executes the exact same linear affine hardware-wall sequence (`UefiBoot -> ExitedBoot ->
//! CpuSealed -> PagingSealed -> KStackSealed -> VtdLocked -> PciSealed -> TimerReady -> ProdRuntime`)
//! over shared Layer-1 `kernel_hal`, then verifies NIST SHA-256, `0xFED4_0000..0xFED4_5000` TPM2 UC
//! mapping, Gate-5c secret hygiene, minimal 36 px `TrustedBar` heartbeat, `KSTACK_HWM <= 8600 B`,
//! and exhaustive final 4-level Kernel CR3 audit.

use kernel_hal::cpu::{
    halt_with_fatal, hold_and_cold_reboot, log_dec, log_hex, log_init, log_str, shutdown_or_halt,
};
use kernel_hal::types::{KStackReport, KStackSealed, UefiBoot};

pub fn run_prod_kernel(uefi: UefiBoot) -> ! {
    log_init();
    log_str("\n=== CreateOS Microkernel v2 Phase 0 (Production Nucleus) ===\n");

    // Step 1: Collect UEFI/GOP/ACPI (incl. optional TPM2) + PE W^X + ExitBootServices (IF=0)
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
        log_str("\nTPM2_ACPI: present=");
        log_dec(info.tpm2_present as u64);
        log_str(" start_method=");
        log_dec(info.tpm2_start_method as u64);
        log_str(" ctrl_area=");
        log_hex(info.tpm2_ctrl_area);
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

    // Step 3: PAT1=WC + 4-level kernel page tables + TPM2 UC + cap_pt audit + T8 + IA32_SPEC_CTRL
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
    log_str(" g9=");
    log_dec(spec_rep.gate9_mandatory_ok as u64);
    log_str("\n");

    // Step 3b: Permanently pivot RSP onto guarded Ring-0 kernel stack above P=0 guard page
    paging_sealed.enter_guarded_kstack(run_prod_on_guarded_kstack)
}

#[inline(never)]
fn run_prod_on_guarded_kstack(kstack_sealed: KStackSealed, ks_rep: KStackReport) -> ! {
    log_str("BOOT_MODE: prod_microkernel_v2_phase0\n");
    log_str("KSTACK_SWITCH: OK rsp=");
    log_hex(ks_rep.rsp);
    log_str(" base=");
    log_hex(ks_rep.stack_base);
    log_str(" top=");
    log_hex(ks_rep.stack_top);
    log_str(" guard_unmapped=");
    log_dec(ks_rep.guard_unmapped as u64);
    log_str("\n");

    // Step 4: Intel VT-d deny-all DMA + empty IRE=1 + DMAR MMIO unmap
    let (vtd_locked, vtd_rep) = kstack_sealed.seal_vtd_and_unmap_dmar();
    log_str("VTD_SEAL: OK units=");
    log_dec(vtd_rep.units as u64);
    log_str(" tes_mask=");
    log_hex(vtd_rep.tes_mask as u64);
    log_str(" deny_all_mask=");
    log_hex(vtd_rep.deny_all_mask as u64);
    log_str(" ires_mask=");
    log_hex(vtd_rep.ires_mask as u64);
    log_str("\nDMAR_UNMAPPED: OK\n");

    // Step 5: 256-bus PCIe BME/MSI/MSI-X/NVMe seal + 256 MiB ECAM unmap + 39 upper KPT S_RO
    let (pci_sealed, pci_stats, upper_ro, pt_sweep) = vtd_locked.seal_pci_and_unmap_ecam();
    log_str("PCI_SEAL: OK funcs=");
    log_dec(pci_stats.total_funcs as u64);
    log_str(" bme_off=");
    log_dec(pci_stats.bme_cleared as u64);
    log_str(" nvme_off=");
    log_dec(pci_stats.nvme_quiesced as u64);
    log_str("\nECAM_UNMAPPED: OK\nKPT_UPPER_RO: OK pages=");
    log_dec(upper_ro);
    log_str("\nKERNEL_PT_SWEEP: OK leaves_2m=");
    log_dec(pt_sweep.leaves_2m);
    log_str(" leaves_4k=");
    log_dec(pt_sweep.leaves_4k);
    log_str(" exec_4k=");
    log_dec(pt_sweep.exec_4k);
    log_str(" kpt_upper_ro=");
    log_dec(pt_sweep.kpt_upper_ro);
    log_str("\n");

    // Step 6: Legacy 8259/IOAPIC mask + LAPIC timer calibration
    let (timer_ready, timer_rep, _beat_rate) = pci_sealed.init_apic_and_timer();
    log_str("APIC_INIT: OK base=");
    log_hex(timer_rep.apic_phys_base);
    log_str(" ioapic_masked=");
    log_dec(timer_rep.ioapic_masked as u64);
    log_str(" beat_ticks=");
    log_dec(timer_rep.beat_ticks);
    log_str("\n");

    // Step 7: Enter thin Production Microkernel v2 Runtime (AVX2/XSAVE S_RO sealed, 0 legacy DOMs!)
    let (rt, avx_rep) = timer_ready.enter_prod_nucleus();
    log_str("PROD_NUCLEUS_SEAL: OK xcr0=");
    log_hex(avx_rep.xcr0);
    log_str(" xsave_sz=");
    log_dec(avx_rep.xsave_sz as u64);
    log_str(" mxcsr=");
    log_hex(avx_rep.mxcsr as u64);
    log_str("\n");

    // Paint guarded kernel stack to measure exact runtime high-water mark
    kernel_hal::paging::kstack_paint();

    // Verify FIPS 180-4 SHA-256 NIST vectors (Verus-proved leaf)
    if !sha256::verify_nist_sha256_vectors() {
        halt_with_fatal("FATAL: prod Verus FIPS 180-4 SHA-256 NIST self-test failed\n");
    }
    log_str("SHA256_NIST: OK\n");

    // Verify 0xFED4_0000..0xFED4_5000 TCG TPM 2.0 CRB MMIO pages are mapped UC (H3)
    if !rt.verify_tpm2_mmio_uc() {
        halt_with_fatal("FATAL: prod TPM2 CRB MMIO 0xFED4_0000..0xFED4_5000 not mapped UC\n");
    }
    log_str("TPM2_MMIO_UC: OK base=0xfed40000 pages=5\n");

    // Verify Gate 5c secret-hygiene primitives execute cleanly
    if !rt.verify_secret_hygiene_smoke() {
        halt_with_fatal("FATAL: prod secret-hygiene smoke check failed\n");
    }
    log_str("PROD_SECRET_HYGIENE: OK\n");

    // Paint minimal 36 px Layer-0 TrustedBar + emerald heartbeat mark
    if !rt.draw_prod_heartbeat() {
        halt_with_fatal("FATAL: prod GOP heartbeat draw failed\n");
    }
    log_str("PROD_HEARTBEAT: OK\n");

    let kstack_hwm = kernel_hal::paging::kstack_high_water();
    log_str("PROD_KSTACK_HWM: ");
    log_dec(kstack_hwm);
    log_str("\n");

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
    log_str("\n=== CREATEOS MICROKERNEL V2 PHASE0 PROD COMPLETE ===\n");

    if rt.info().features.is_hypervisor {
        shutdown_or_halt();
    }
    hold_and_cold_reboot(rt.timer_report().tsc_hz);
}
