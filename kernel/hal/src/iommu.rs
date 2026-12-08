//! Layer 1 HAL — Intel VT-d deny-all DMA + empty Interrupt Remapping (IRE=1, CFI=0) + DMAR unmap.

use core::ptr;

use vtd::{
    audit_deny_all_root_entry, audit_empty_irte, audit_vtd_sealed_status, encode_ccmd_global_inv,
    encode_deny_all_root_entry, encode_empty_irte, encode_iotlb_global_inv, encode_iqa_4k,
    encode_irta_256_xapic, encode_qi_iec_global, encode_qi_wait, encode_rtaddr_legacy,
    gcmd_base_from_gsts, gcmd_disable_ire, gcmd_disable_qie, gcmd_enable_ir_deny_compat,
    gcmd_enable_qie, gcmd_enable_te, select_agaw_levels, VtdCaps, VTD_FECTL_IM, VTD_FSTS_CLEAR_ALL,
    VTD_GCMD_CFI, VTD_GCMD_IRE, VTD_GCMD_QIE, VTD_GCMD_SIRTP, VTD_GCMD_SRTP, VTD_GCMD_TE,
    VTD_GCMD_WBF, VTD_REG_CAP, VTD_REG_CCMD, VTD_REG_ECAP, VTD_REG_FECTL, VTD_REG_FSTS,
    VTD_REG_GCMD, VTD_REG_GSTS, VTD_REG_IQA, VTD_REG_IQH, VTD_REG_IQT, VTD_REG_IRTA,
    VTD_REG_RTADDR,
};

use ptable::{encode_leaf_4k, MemType, PageRights};
use crate::cpu::{clflush_line, clflush_range, cpu_pause, fatal_halt, mfence, read_cr3, write_cr3};
use crate::kpti::Page4K;
use crate::memset;
use crate::paging::set_4k_pte_and_invlpg;
use crate::uefi::AcpiInfo;

pub(crate) static mut VTD_ROOT_TABLE: Page4K = Page4K([0; 4096]);
pub(crate) static mut VTD_IRT_TABLE: Page4K = Page4K([0; 4096]);
pub(crate) static mut VTD_IQ0_PAGE: Page4K = Page4K([0; 4096]);
pub(crate) static mut VTD_IQ1_PAGE: Page4K = Page4K([0; 4096]);
pub(crate) static mut VTD_QI_STATUS: Page4K = Page4K([0; 4096]);
pub(crate) static mut BLOCK_CODE_PAGE: Page4K = Page4K([0u8; 4096]);

#[inline(always)]
unsafe fn vtd_r32(base: u64, off: u64) -> u32 {
    ptr::read_volatile(base.wrapping_add(off) as *const u32)
}
#[inline(always)]
unsafe fn vtd_w32(base: u64, off: u64, val: u32) {
    ptr::write_volatile(base.wrapping_add(off) as *mut u32, val);
}
#[inline(always)]
unsafe fn vtd_r64(base: u64, off: u64) -> u64 {
    ptr::read_volatile(base.wrapping_add(off) as *const u64)
}
#[inline(always)]
unsafe fn vtd_w64(base: u64, off: u64, val: u64) {
    ptr::write_volatile(base.wrapping_add(off) as *mut u64, val);
}

#[inline(never)]
unsafe fn vtd_wait_gsts(base: u64, mask: u32, expect_set: bool) {
    let mut spin = 0u32;
    while spin < 5_000_000 {
        let g = vtd_r32(base, VTD_REG_GSTS);
        if ((g & mask) != 0) == expect_set {
            return;
        }
        cpu_pause();
        spin = spin.wrapping_add(1);
    }
    fatal_halt("FATAL: Intel VT-d GSTS handshake timeout\n");
}

#[inline(never)]
unsafe fn seal_one_vtd_unit(
    base: u64,
    incl_all: bool,
    is_igpu_only_scope: bool,
    iq_page: *mut Page4K,
    root_pa: u64,
    irt_pa: u64,
    status_pa: u64,
    is_hypervisor: bool,
) -> (bool, bool, bool, bool, bool) {
    let cap = vtd_r64(base, VTD_REG_CAP);
    let ecap = vtd_r64(base, VTD_REG_ECAP);
    let caps = VtdCaps::from_raw(cap, ecap);
    if select_agaw_levels(caps.sagaw).is_none() {
        fatal_halt("FATAL: Intel VT-d unit has unsupported SAGAW\n");
    }
    // Fail-closed: require QI + Interrupt Remapping on every DRHD unit! (M8)
    if !caps.supports_empty_ir() {
        fatal_halt("FATAL: Intel VT-d unit lacks mandatory QI/IR support for fail-closed seal\n");
    }

    // Mask VT-d fault MSI, clear all fault recording registers, and clear sticky fault bits (H3)
    vtd_w32(base, VTD_REG_FECTL, VTD_FECTL_IM);
    let nfr = ((cap >> 40) & 0xFF) + 1;
    if caps.fro_off.wrapping_add(nfr.wrapping_mul(16)) > 4096 {
        fatal_halt("FATAL: Intel VT-d FRO/NFR registers exceed 4 KiB UC MMIO page\n");
    }
    let mut fi = 0u64;
    while fi < nfr {
        let rec_off = caps.fro_off.wrapping_add(fi.wrapping_mul(16));
        vtd_w64(base, rec_off.wrapping_add(8), 1u64 << 63);
        fi = fi.wrapping_add(1);
    }
    vtd_w32(base, VTD_REG_FSTS, VTD_FSTS_CLEAR_ALL);

    let init_gsts = vtd_r32(base, VTD_REG_GSTS);
    let bios_igpu_protected =
        !is_hypervisor && !incl_all && is_igpu_only_scope && ((init_gsts & VTD_GCMD_TE) != 0);

    // H3: Cleanly tear down any firmware-left IRE and QIE BEFORE register-based CCMD/IOTLB!
    if (init_gsts & VTD_GCMD_IRE) != 0 {
        vtd_w32(base, VTD_REG_GCMD, gcmd_disable_ire(init_gsts));
        vtd_wait_gsts(base, VTD_GCMD_IRE, false);
    }
    let g_pre = vtd_r32(base, VTD_REG_GSTS);
    if (g_pre & VTD_GCMD_QIE) != 0 {
        let mut dq = 0u32;
        while vtd_r64(base, VTD_REG_IQH) != vtd_r64(base, VTD_REG_IQT) {
            cpu_pause();
            dq = dq.wrapping_add(1);
            if dq > 5_000_000 {
                fatal_halt("FATAL: Intel VT-d firmware QI drain timeout before QIE disable\n");
            }
        }
        let g_q = vtd_r32(base, VTD_REG_GSTS);
        vtd_w32(base, VTD_REG_GCMD, gcmd_disable_qie(g_q));
        vtd_wait_gsts(base, VTD_GCMD_QIE, false);
    }

    // 1) DMA Translation Seal: install Verus-proved Deny-All Legacy Root Table (`P=0` all 256 buses)
    //    On bare-metal dedicated iGPU DRHD (`incl_all=0`) with BIOS `TES=1` already active, preserve
    //    BIOS iGPU scanout table so the 144 Hz GOP framebuffer remains live and report honestly via
    //    `deny_all_mask` vs `igpu_bios_te`!
    if !bios_igpu_protected {
        if caps.has_rwbf {
            let g = vtd_r32(base, VTD_REG_GSTS);
            vtd_w32(base, VTD_REG_GCMD, gcmd_base_from_gsts(g) | VTD_GCMD_WBF);
            vtd_wait_gsts(base, VTD_GCMD_WBF, false);
        }
        let rtaddr = match encode_rtaddr_legacy(root_pa) {
            Some(v) => v,
            None => fatal_halt("FATAL: vtd::encode_rtaddr_legacy rejected root PA\n"),
        };
        vtd_w64(base, VTD_REG_RTADDR, rtaddr);
        let g0 = vtd_r32(base, VTD_REG_GSTS);
        vtd_w32(base, VTD_REG_GCMD, gcmd_base_from_gsts(g0) | VTD_GCMD_SRTP);
        vtd_wait_gsts(base, VTD_GCMD_SRTP, true);
        if vtd_r64(base, VTD_REG_RTADDR) != rtaddr {
            fatal_halt("FATAL: Intel VT-d RTADDR readback mismatch (addr or TTM bits)\n");
        }

        // Global Context-Cache Invalidation (QIE is guaranteed 0 per H3!)
        vtd_w64(base, VTD_REG_CCMD, encode_ccmd_global_inv());
        let mut s_cc = 0u32;
        while (vtd_r64(base, VTD_REG_CCMD) & (1u64 << 63)) != 0 {
            cpu_pause();
            s_cc = s_cc.wrapping_add(1);
            if s_cc > 5_000_000 {
                fatal_halt("FATAL: Intel VT-d CCMD global invalidate timeout\n");
            }
        }

        // Global IOTLB Invalidation (fail-closed 4 KiB UC MMIO bounds check, Neon L1)
        let iotlb_reg = caps.iro_off.wrapping_add(8);
        if iotlb_reg.wrapping_add(8) > 4096 {
            fatal_halt("FATAL: Intel VT-d IRO IOTLB register exceeds 4 KiB UC MMIO page\n");
        }
        vtd_w64(base, iotlb_reg, encode_iotlb_global_inv());
        let mut s_io = 0u32;
        while (vtd_r64(base, iotlb_reg) & (1u64 << 63)) != 0 {
            cpu_pause();
            s_io = s_io.wrapping_add(1);
            if s_io > 5_000_000 {
                fatal_halt("FATAL: Intel VT-d IOTLB global invalidate timeout\n");
            }
        }

        let g1 = vtd_r32(base, VTD_REG_GSTS);
        if (g1 & VTD_GCMD_TE) == 0 {
            vtd_w32(base, VTD_REG_GCMD, gcmd_enable_te(g1));
            vtd_wait_gsts(base, VTD_GCMD_TE, true);
        }
    }

    // 2) Queued Invalidation + Empty Interrupt Remapping Seal (`IRE=1, CFI=0`, all 256 IRTEs `P=0`!)
    let iq_pa = iq_page as u64;
    memset((*iq_page).0.as_mut_ptr(), 0, 4096);
    if caps.requires_clflush() {
        clflush_range(iq_pa, 4096);
    }
    let iqa = match encode_iqa_4k(iq_pa) {
        Some(v) => v,
        None => fatal_halt("FATAL: vtd::encode_iqa_4k rejected IQ PA\n"),
    };
    vtd_w64(base, VTD_REG_IQT, 0);
    vtd_w64(base, VTD_REG_IQA, iqa);
    let g2 = vtd_r32(base, VTD_REG_GSTS);
    vtd_w32(base, VTD_REG_GCMD, gcmd_enable_qie(g2));
    vtd_wait_gsts(base, VTD_GCMD_QIE, true);

    let irta = match encode_irta_256_xapic(irt_pa) {
        Some(v) => v,
        None => fatal_halt("FATAL: vtd::encode_irta_256_xapic rejected IRT PA\n"),
    };
    vtd_w64(base, VTD_REG_IRTA, irta);
    let g3 = vtd_r32(base, VTD_REG_GSTS);
    vtd_w32(base, VTD_REG_GCMD, gcmd_base_from_gsts(g3) | VTD_GCMD_SIRTP);
    vtd_wait_gsts(base, VTD_GCMD_SIRTP, true);
    if (vtd_r64(base, VTD_REG_IRTA) & !0xFFFu64) != irt_pa {
        fatal_halt("FATAL: Intel VT-d IRTA readback mismatch\n");
    }

    // Submit Global IEC Invalidate (slot 0) + Wait Descriptor (slot 1)
    let status_ptr = status_pa as *mut u32;
    ptr::write_volatile(status_ptr, 0);
    if caps.requires_clflush() {
        clflush_range(status_pa, 64);
    }
    let (iec_lo, iec_hi) = encode_qi_iec_global();
    let (iwt_lo, iwt_hi) = match encode_qi_wait(status_pa, 0x1234_5678) {
        Some(v) => v,
        None => fatal_halt("FATAL: vtd::encode_qi_wait rejected status PA\n"),
    };
    let iq_u64 = (*iq_page).0.as_mut_ptr() as *mut u64;
    ptr::write_volatile(iq_u64.add(0), iec_lo);
    ptr::write_volatile(iq_u64.add(1), iec_hi);
    ptr::write_volatile(iq_u64.add(2), iwt_lo);
    ptr::write_volatile(iq_u64.add(3), iwt_hi);
    if caps.requires_clflush() {
        clflush_range(iq_pa, 64);
    } else {
        mfence();
    }
    vtd_w64(base, VTD_REG_IQT, 32);

    let mut sw = 0u32;
    while sw < 5_000_000 {
        if (vtd_r32(base, VTD_REG_FSTS) & 0x70) != 0 {
            fatal_halt("FATAL: Intel VT-d QI error bit set in FSTS (IQE/ICE/ITE)\n");
        }
        if caps.requires_clflush() {
            clflush_line(status_pa);
            mfence();
        }
        if vtd_r64(base, VTD_REG_IQH) == 32 && ptr::read_volatile(status_ptr) == 0x1234_5678 {
            break;
        }
        cpu_pause();
        sw = sw.wrapping_add(1);
    }
    if vtd_r64(base, VTD_REG_IQH) != 32 || ptr::read_volatile(status_ptr) != 0x1234_5678 {
        fatal_halt("FATAL: Intel VT-d Queued Invalidation IEC/IWT fence timeout\n");
    }

    // Enable Interrupt Remapping with CFI=0 (blocks ALL compatibility-format unremapped MSIs!)
    let g4 = vtd_r32(base, VTD_REG_GSTS);
    vtd_w32(base, VTD_REG_GCMD, gcmd_enable_ir_deny_compat(g4));
    vtd_wait_gsts(base, VTD_GCMD_IRE, true);

    let final_gsts = vtd_r32(base, VTD_REG_GSTS);
    if !audit_vtd_sealed_status(final_gsts, true) {
        fatal_halt("FATAL: vtd::audit_vtd_sealed_status rejected post-seal GSTS\n");
    }
    let te_ok = (final_gsts & VTD_GCMD_TE) != 0;
    let deny_all_ok = te_ok && !bios_igpu_protected;
    let ir_ok = (final_gsts & VTD_GCMD_IRE) != 0 && (final_gsts & VTD_GCMD_CFI) == 0;
    (te_ok, deny_all_ok, ir_ok, bios_igpu_protected, caps.requires_clflush())
}

#[inline(never)]
pub(crate) unsafe fn seal_intel_vtd_and_unmap_dmar(acpi: &AcpiInfo, is_hypervisor: bool) -> (u32, u32, u32, u32, u32, bool) {
    let root_pa = ptr::addr_of_mut!(VTD_ROOT_TABLE) as u64;
    let irt_pa = ptr::addr_of_mut!(VTD_IRT_TABLE) as u64;
    let status_pa = ptr::addr_of_mut!(VTD_QI_STATUS) as u64;

    // Construct and exhaustively audit all 256 Deny-All Root Entries + all 256 Empty IRTEs via Verus!
    let (rlo, rhi) = encode_deny_all_root_entry();
    let (ilo, ihi) = encode_empty_irte();
    let r_ptr = (*ptr::addr_of_mut!(VTD_ROOT_TABLE)).0.as_mut_ptr() as *mut u64;
    let i_ptr = (*ptr::addr_of_mut!(VTD_IRT_TABLE)).0.as_mut_ptr() as *mut u64;
    let mut k = 0usize;
    while k < 256 {
        ptr::write_volatile(r_ptr.add(k * 2), rlo);
        ptr::write_volatile(r_ptr.add(k * 2 + 1), rhi);
        ptr::write_volatile(i_ptr.add(k * 2), ilo);
        ptr::write_volatile(i_ptr.add(k * 2 + 1), ihi);
        if !audit_deny_all_root_entry(
            ptr::read_volatile(r_ptr.add(k * 2)),
            ptr::read_volatile(r_ptr.add(k * 2 + 1)),
        ) || !audit_empty_irte(
            ptr::read_volatile(i_ptr.add(k * 2)),
            ptr::read_volatile(i_ptr.add(k * 2 + 1)),
        ) {
            fatal_halt("FATAL: Verus VT-d root/IRT deny-all table audit failed\n");
        }
        k = k.wrapping_add(1);
    }
    clflush_range(root_pa, 4096);
    clflush_range(irt_pa, 4096);

    let mut units = 0u32;
    let mut tes_mask = 0u32;
    let mut deny_all_mask = 0u32;
    let mut ires_mask = 0u32;
    let mut igpu_bios_te = 0u32;
    let mut used_clflush = false;

    if acpi.dmar0_base != 0 {
        let (te, da, ir, igpu_te, clf) = seal_one_vtd_unit(
            acpi.dmar0_base,
            acpi.dmar0_incl_all,
            acpi.dmar0_igpu_only_scope,
            ptr::addr_of_mut!(VTD_IQ0_PAGE),
            root_pa,
            irt_pa,
            status_pa,
            is_hypervisor,
        );
        units = units.wrapping_add(1);
        if te { tes_mask |= 1; }
        if da { deny_all_mask |= 1; }
        if ir { ires_mask |= 1; }
        if igpu_te { igpu_bios_te = igpu_bios_te.wrapping_add(1); }
        if clf { used_clflush = true; }
    }
    if acpi.dmar1_base != 0 {
        let (te, da, ir, igpu_te, clf) = seal_one_vtd_unit(
            acpi.dmar1_base,
            acpi.dmar1_incl_all,
            acpi.dmar1_igpu_only_scope,
            ptr::addr_of_mut!(VTD_IQ1_PAGE),
            root_pa,
            irt_pa,
            status_pa,
            is_hypervisor,
        );
        units = units.wrapping_add(1);
        if te { tes_mask |= 2; }
        if da { deny_all_mask |= 2; }
        if ir { ires_mask |= 2; }
        if igpu_te { igpu_bios_te = igpu_bios_te.wrapping_add(1); }
        if clf { used_clflush = true; }
    }
    if units == 0
        || acpi.dmar_total_drhds != units
        || igpu_bios_te > 1
        || deny_all_mask == 0
        || deny_all_mask.count_ones().wrapping_add(igpu_bios_te) != units
    {
        fatal_halt("FATAL: unsealed, missing, or non-deny-all ACPI DMAR DRHD units\n");
    }

    // Seal VTD_ROOT_TABLE and VTD_IRT_TABLE as S_RO (ReadOnly, XD=1) in Kernel PML4!
    let ro_vtd_pages = [root_pa, irt_pa];
    let mut vp = 0usize;
    while vp < 2 {
        let pa = *ro_vtd_pages.as_ptr().add(vp);
        let ro_pte = match encode_leaf_4k(pa, PageRights::ReadOnly, MemType::Wb) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_leaf_4k(VT-d table S_RO) failed\n"),
        };
        if !set_4k_pte_and_invlpg(pa, ro_pte) {
            fatal_halt("FATAL: failed to seal VT-d table S_RO\n");
        }
        vp = vp.wrapping_add(1);
    }

    // Post-Seal DMAR MMIO Unmap (T9): unmap dmar0_base & dmar1_base (P=0) so Ring 0 cannot disable VT-d!
    if acpi.dmar0_base != 0 {
        if !set_4k_pte_and_invlpg(acpi.dmar0_base & !0xFFFu64, 0) {
            fatal_halt("FATAL: failed to unmap DMAR0 MMIO page\n");
        }
    }
    if acpi.dmar1_base != 0 {
        if !set_4k_pte_and_invlpg(acpi.dmar1_base & !0xFFFu64, 0) {
            fatal_halt("FATAL: failed to unmap DMAR1 MMIO page\n");
        }
    }
    write_cr3(read_cr3());
    (units, tes_mask, deny_all_mask, ires_mask, igpu_bios_te, used_clflush)
}

