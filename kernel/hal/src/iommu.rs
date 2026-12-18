//! Layer 1 HAL — Intel VT-d deny-all DMA + empty Interrupt Remapping (IRE=1, CFI=0) + DMAR unmap.

use core::ptr;

use vtd::{
    VTD_IGPU_DEVFN,
    VTD_IGPU_DOMAIN_ID, VTD_PAGE_SIZE_2M, encode_ccmd_global_inv, encode_iotlb_global_inv,
    encode_qi_iec_global, VTD_FECTL_IM, VTD_FSTS_CLEAR_ALL,
    VTD_GCMD_CFI, VTD_GCMD_IRE, VTD_GCMD_QIE, VTD_GCMD_SIRTP, VTD_GCMD_SRTP, VTD_GCMD_TE,
    VTD_GCMD_WBF, VTD_REG_CAP, VTD_REG_CCMD, VTD_REG_ECAP, VTD_REG_FECTL, VTD_REG_FSTS,
    VTD_REG_GCMD, VTD_REG_GSTS, VTD_REG_IQA, VTD_REG_IQH, VTD_REG_IQT, VTD_REG_IRTA,
    VTD_REG_RTADDR,
};

use boot_parse_v2::{check_igpu_range_disjoint_pure, BootExclusionSet};
use hw_seal_v2::{
    admit_dmar_topology_pure, align_2m_range_checked_pure, compute_nvme_slpt_plan_pure,
    decide_nvme_drhd_target_pure, is_nvme_l1_wo_slot_pure, select_igpu_drhd_base_pure,
    validate_igpu_rmrr_2m_pure, vtd_aligned_4k_or_tag_pure, vtd_caps_parse_pure,
    vtd_context_entry_pure, vtd_gsts_sealed_ok_pure, vtd_nvme_l1_leaf_pure, vtd_qi_wait_desc_pure,
    vtd_requester_pair_audit_pure,
};
use crate::cpu::{clflush_line, clflush_range, cpu_pause, fatal_halt, mfence, rdtsc, read_cr3, write_cr3};
use crate::kpti::Page4K;
use crate::memset;
use crate::paging::set_4k_pte_and_invlpg;
use crate::pci::early_clear_pci_bme_with_readback;
use crate::uefi::{AcpiInfo, PeLayout};

pub(crate) static mut VTD_ROOT_TABLE: Page4K = Page4K([0; 4096]);
pub(crate) static mut VTD_IRT_TABLE: Page4K = Page4K([0; 4096]);
pub(crate) static mut VTD_IQ0_PAGE: Page4K = Page4K([0; 4096]);
pub(crate) static mut VTD_IQ1_PAGE: Page4K = Page4K([0; 4096]);
pub(crate) static mut VTD_QI_STATUS: Page4K = Page4K([0; 4096]);

// Cut 3: Static 4 KiB-aligned kernel-owned Intel VT-d tables for iGPU {00:02.0}
//   - Bus 0 -> VTD_IGPU_CTX; Buses 1..255 = 0 (deny-all)
//   - DevFn 0x10 ({00:02.0}) -> SLPT (strictly R=1, W=0 read-only GOP/RMRR); other 255 devfns = 0
//   - Supports up to 4 distinct 1 GiB aligned SLPT L2 directories (covering GOP FB + ACPI RMRR)
static mut VTD_IGPU_ROOT: Page4K = Page4K([0; 4096]);
static mut VTD_IGPU_CTX: Page4K = Page4K([0; 4096]);
static mut VTD_IGPU_SLPT_L4: Page4K = Page4K([0; 4096]);
static mut VTD_IGPU_SLPT_L3: Page4K = Page4K([0; 4096]);
static mut VTD_IGPU_SLPT_L2: [Page4K; 4] = [
    Page4K([0; 4096]),
    Page4K([0; 4096]),
    Page4K([0; 4096]),
    Page4K([0; 4096]),
];

#[derive(Copy, Clone)]
pub struct IgpuSlptReport {
    pub agaw_levels: u8,
    pub fb_2m_pages: u32,
    pub rmrr_ranges: u32,
    pub installed_on_hw: bool,
    pub fsts_clean: bool,
    pub fsts_raw: u32,
}

/// Returns all 13 kernel-owned VT-d pages (deny-all root, IRT, iGPU root/ctx/SLPT, IQ0/IQ1/status)
/// that must be sealed `S_RO` (ReadOnly, XD=1) in Kernel CR3 after VT-d lock.
const BASE_PAGES: usize = 13;
const WITH_NVME: usize = BASE_PAGES + 7;
pub(crate) fn vtd_ro_count() -> usize {
    if crate::nvme::device().is_some() { WITH_NVME } else { BASE_PAGES }
}

static mut VTD_NVME_ROOT: Page4K = Page4K([0;4096]);
static mut VTD_NVME_CTX: Page4K = Page4K([0;4096]);
static mut SLPT_L4: Page4K = Page4K([0;4096]);
static mut SLPT_L3: Page4K = Page4K([0;4096]);
static mut SLPT_L2: [Page4K;2] = [Page4K([0;4096]),Page4K([0;4096])];
static mut SLPT_L1: Page4K = Page4K([0;4096]);

static mut VTD_RO_ADDRS_CACHE: [u64; WITH_NVME] = [0; WITH_NVME];

#[inline(never)]
pub(crate) unsafe fn vtd_ro_page_addrs() -> &'static [u64; WITH_NVME] {
    let dst = ptr::addr_of_mut!(VTD_RO_ADDRS_CACHE);
    let p = (*dst).as_mut_ptr();
    if *p == 0 {
        let l2_base = ptr::addr_of!(VTD_IGPU_SLPT_L2) as u64;
        let sl2_base = ptr::addr_of!(SLPT_L2) as u64;
        *p.add(0) = ptr::addr_of!(VTD_ROOT_TABLE) as u64;
        *p.add(1) = ptr::addr_of!(VTD_IRT_TABLE) as u64;
        *p.add(2) = ptr::addr_of!(VTD_IGPU_ROOT) as u64;
        *p.add(3) = ptr::addr_of!(VTD_IGPU_CTX) as u64;
        *p.add(4) = ptr::addr_of!(VTD_IGPU_SLPT_L4) as u64;
        *p.add(5) = ptr::addr_of!(VTD_IGPU_SLPT_L3) as u64;
        *p.add(6) = l2_base;
        *p.add(7) = l2_base.wrapping_add(4096);
        *p.add(8) = l2_base.wrapping_add(8192);
        *p.add(9) = l2_base.wrapping_add(12288);
        *p.add(10) = ptr::addr_of!(VTD_IQ0_PAGE) as u64;
        *p.add(11) = ptr::addr_of!(VTD_IQ1_PAGE) as u64;
        *p.add(12) = ptr::addr_of!(VTD_QI_STATUS) as u64;
        *p.add(13) = ptr::addr_of!(VTD_NVME_ROOT) as u64;
        *p.add(14) = ptr::addr_of!(VTD_NVME_CTX) as u64;
        *p.add(15) = ptr::addr_of!(SLPT_L4) as u64;
        *p.add(16) = ptr::addr_of!(SLPT_L3) as u64;
        *p.add(17) = sl2_base;
        *p.add(18) = sl2_base.wrapping_add(4096);
        *p.add(19) = ptr::addr_of!(SLPT_L1) as u64;
    }
    &*dst
}

#[inline(never)]
unsafe fn vtd_encode_slpt_link_or_halt(pa: u64, writable: bool) -> u64 {
    match hw_seal_v2::vtd_slpt_link_pure(pa, writable) {
        Some(v) => v,
        None => fatal_halt("FATAL: vtd::encode_slpt_link failed\n"),
    }
}

#[inline(never)]
unsafe fn vtd_encode_and_audit_2m_leaf(cur: u64, writable: bool) -> u64 {
    match hw_seal_v2::vtd_slpt_leaf_2m_pure(cur, writable) {
        Some(v) => v,
        None => fatal_halt("FATAL: vtd::encode_slpt_leaf_2m failed\n"),
    }
}

#[inline(never)]
unsafe fn map_igpu_slpt_range(
    base: u64,
    end_excl: u64,
    writable: bool,
    stack_lo: u64,
    stack_hi: u64,
    l2_used: &mut usize,
    l2_gib: &mut [u64; 4],
    mapped_2m: &mut u32,
) {
    let pe = crate::types::boot_pe();
    let l3_ptr = (*ptr::addr_of_mut!(VTD_IGPU_SLPT_L3)).0.as_mut_ptr() as *mut u64;
    if base >= end_excl {
        return;
    }
    let (mut cur, lim) = match align_2m_range_checked_pure(base, end_excl) {
        Some(r) => r,
        None => fatal_halt("FATAL: iGPU VT-d SLPT range overflow\n"),
    };
    while cur < lim {
        if !hw_seal_v2::vtd_is_2m_disjoint_pure(cur, pe.image_base, pe.image_end)
            || !hw_seal_v2::vtd_is_2m_disjoint_pure(cur, stack_lo, stack_hi)
        {
            fatal_halt("FATAL: iGPU VT-d SLPT range overlaps kernel PE or boot stack\n");
        }
        let gib = cur >> 30;
        if gib >= 512 {
            fatal_halt("FATAL: iGPU VT-d SLPT address exceeds 512 GiB (39-bit HAW)\n");
        }
        let mut slot = 4usize;
        let mut s = 0usize;
        while s < *l2_used {
            if *l2_gib.as_ptr().add(s) == gib {
                slot = s;
                break;
            }
            s = s.wrapping_add(1);
        }
        if slot == 4 {
            if *l2_used >= 4 {
                fatal_halt("FATAL: iGPU VT-d SLPT exceeded 4 GiB directory slots\n");
            }
            slot = *l2_used;
            *l2_gib.as_mut_ptr().add(slot) = gib;
            *l2_used = slot.wrapping_add(1);
            let l2_pa = (ptr::addr_of_mut!(VTD_IGPU_SLPT_L2) as *mut Page4K).add(slot) as u64;
            ptr::write_volatile(l3_ptr.add(gib as usize), vtd_encode_slpt_link_or_halt(l2_pa, writable));
        } else if writable {
            let l2_pa = (ptr::addr_of_mut!(VTD_IGPU_SLPT_L2) as *mut Page4K).add(slot) as u64;
            ptr::write_volatile(l3_ptr.add(gib as usize), vtd_encode_slpt_link_or_halt(l2_pa, true));
        }
        let l2_ptr = (*(ptr::addr_of_mut!(VTD_IGPU_SLPT_L2) as *mut Page4K).add(slot)).0.as_mut_ptr() as *mut u64;
        let pd_idx = ((cur >> 21) & 0x1FF) as usize;
        let prev = ptr::read_volatile(l2_ptr.add(pd_idx));
        if prev == 0 || (writable && (prev & 2) == 0) {
            let leaf = vtd_encode_and_audit_2m_leaf(cur, writable);
            ptr::write_volatile(l2_ptr.add(pd_idx), leaf);
            if ptr::read_volatile(l2_ptr.add(pd_idx)) != leaf {
                fatal_halt("FATAL: vtd::audit_slpt_leaf_2m readback mismatch\n");
            }
            if prev == 0 {
                *mapped_2m = mapped_2m.wrapping_add(1);
            }
        }
        cur = cur.wrapping_add(VTD_PAGE_SIZE_2M);
    }
}

/// Builds and exhaustively audits our kernel-owned VT-d Root/Context/SLPT hierarchy confining
/// iGPU `{00:02.0}` exclusively to Read-Only (`R=1, W=0`) GOP framebuffer + Read-Write (`R=1, W=1`)
/// ACPI DMAR RMRR stolen memory (DSM/GSM), strictly disjoint from kernel PE image and live stack.
/// Fail-closed exclusion check for any iGPU VT-d SLPT range `[lo, hi)` (GOP framebuffer or ACPI RMRR):
/// refuses overlap with SMRR/SMRAM, the full 1 MiB x86 MSI interrupt aperture `[0xFEE0_0000, 0xFEF0_0000)`,
/// the live relocated LAPIC page `[apic_phys_base & !0xFFF, +0x1000)`, HPET/TPM/Intel TXT MMIO
/// `[0xFED0_0000, 0xFED5_0000)`, IOAPIC, PCIe ECAM, and DMAR0/DMAR1 MMIO registers.
#[inline(never)]
unsafe fn check_igpu_range_exclusions(lo: u64, hi: u64, apic_phys_base: u64) {
    let acpi = crate::types::boot_acpi();
    let (smrr_base, smrr_end) = crate::cpu::smrr_range().unwrap_or((0, 0));
    let ex = BootExclusionSet {
        pe_start: 0,
        pe_end: 0,
        fb_base: 0,
        fb_size: 0,
        lapic_base: apic_phys_base,
        ioapic_base: acpi.ioapic_base,
        ecam_base: acpi.ecam_base,
        dmar0_base: acpi.dmar0_base,
        dmar1_base: acpi.dmar1_base,
        smrr_base,
        smrr_end,
        pool_base: 0,
        pool_end: 0,
    };
    if !check_igpu_range_disjoint_pure(lo, hi, &ex) {
        fatal_halt("FATAL: iGPU VT-d SLPT range overlaps forbidden platform MMIO/SMRR aperture\n");
    }
}

#[inline(never)]
unsafe fn build_and_audit_igpu_slpt(
    apic_phys_base: u64,
    agaw_levels: u8,
) -> (u64, IgpuSlptReport) {
    let info = crate::types::boot_info();
    let acpi = crate::types::boot_acpi();
    let fb_base = info.gop.fb_base.raw();
    let fb_size = info.gop.fb_size;
    let stack_probe: u64 = 0;
    let rsp_approx = ptr::addr_of!(stack_probe) as u64;
    let stack_lo = rsp_approx.saturating_sub(0x10000) & !0xFFFu64;
    let stack_hi = rsp_approx.saturating_add(0x10000) & !0xFFFu64;

    let igpu_pages = &vtd_ro_page_addrs()[2..10];
    let root_pa = *igpu_pages.as_ptr().add(0);
    let ctx_pa = *igpu_pages.as_ptr().add(1);
    let l4_pa = *igpu_pages.as_ptr().add(2);
    let l3_pa = *igpu_pages.as_ptr().add(3);
    vtd_zero_pages(igpu_pages);

    let l4_ptr = (*ptr::addr_of_mut!(VTD_IGPU_SLPT_L4)).0.as_mut_ptr() as *mut u64;
    let l3_ptr = (*ptr::addr_of_mut!(VTD_IGPU_SLPT_L3)).0.as_mut_ptr() as *mut u64;
    let slpt_root_pa = if agaw_levels == 4 {
        ptr::write_volatile(l4_ptr.add(0), vtd_encode_slpt_link_or_halt(l3_pa, acpi.igpu_rmrr_count > 0));
        l4_pa
    } else {
        l3_pa
    };

    let mut l2_used = 0usize;
    let mut l2_gib = [u64::MAX; 4];
    let mut fb_2m_pages = 0u32;

    if fb_base != 0 && fb_size != 0 {
        let fb_end = match fb_base.checked_add(fb_size) {
            Some(v) => v,
            None => fatal_halt("FATAL: GOP framebuffer range overflow\n"),
        };
        let (fb_lo, fb_hi) = match align_2m_range_checked_pure(fb_base, fb_end) {
            Some(r) => r,
            None => fatal_halt("FATAL: GOP framebuffer 2 MiB align overflow\n"),
        };
        check_igpu_range_exclusions(fb_lo, fb_hi, apic_phys_base);
        map_igpu_slpt_range(
            fb_base, fb_end, false, stack_lo, stack_hi,
            &mut l2_used, &mut l2_gib, &mut fb_2m_pages,
        );
    }
    let mut r_idx = 0usize;
    while r_idx < acpi.igpu_rmrr_count {
        let rb_raw = *acpi.igpu_rmrr_base.as_ptr().add(r_idx);
        let rl_raw = *acpi.igpu_rmrr_limit.as_ptr().add(r_idx);
        let (rb, r_end) = match validate_igpu_rmrr_2m_pure(rb_raw, rl_raw) {
            Some(r) => r,
            None => fatal_halt("FATAL: ACPI DMAR iGPU RMRR invalid or not 2 MiB aligned\n"),
        };
        if !crate::uefi::is_uefi_reserved_range(rb, r_end) {
            fatal_halt("FATAL: ACPI DMAR iGPU RMRR overlaps non-EfiReservedMemoryType RAM\n");
        }
        check_igpu_range_exclusions(rb, r_end, apic_phys_base);
        map_igpu_slpt_range(
            rb, r_end, true, stack_lo, stack_hi,
            &mut l2_used, &mut l2_gib, &mut fb_2m_pages,
        );
        r_idx = r_idx.wrapping_add(1);
    }

    let r0_lo = match vtd_aligned_4k_or_tag_pure(ctx_pa, 1) {
        Some(v) => v,
        None => fatal_halt("FATAL: vtd::encode_root_entry_present failed\n"),
    };
    let (c_lo, c_hi) = match vtd_context_entry_pure(slpt_root_pa, VTD_IGPU_DOMAIN_ID, agaw_levels) {
        Some(v) => v,
        None => fatal_halt("FATAL: vtd::encode_igpu_context_entry failed\n"),
    };
    let root_u64 = (*ptr::addr_of_mut!(VTD_IGPU_ROOT)).0.as_mut_ptr() as *mut u64;
    let ctx_u64 = (*ptr::addr_of_mut!(VTD_IGPU_CTX)).0.as_mut_ptr() as *mut u64;
    ptr::write_volatile(root_u64.add(0), r0_lo);
    ptr::write_volatile(root_u64.add(1), 0);
    ptr::write_volatile(ctx_u64.add(VTD_IGPU_DEVFN * 2), c_lo);
    ptr::write_volatile(ctx_u64.add(VTD_IGPU_DEVFN * 2 + 1), c_hi);

    let mut k = 0usize;
    while k < 256 {
        let rl = ptr::read_volatile(root_u64.add(k << 1));
        let rh = ptr::read_volatile(root_u64.add((k << 1) | 1));
        let cl = ptr::read_volatile(ctx_u64.add(k << 1));
        let ch = ptr::read_volatile(ctx_u64.add((k << 1) | 1));
        if !vtd_requester_pair_audit_pure(
            k as u8, 0, VTD_IGPU_DEVFN as u8, rl, rh, cl, ch,
            ctx_pa, slpt_root_pa, VTD_IGPU_DOMAIN_ID, agaw_levels,
        ) {
            fatal_halt("FATAL: Verus iGPU root/context audit failed\n");
        }
        k = k.wrapping_add(1);
    }

    vtd_clflush_pages(igpu_pages);

    (
        root_pa,
        IgpuSlptReport {
            agaw_levels,
            fb_2m_pages,
            rmrr_ranges: acpi.igpu_rmrr_count as u32,
            installed_on_hw: false,
            fsts_clean: true,
            fsts_raw: 0,
        },
    )
}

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
unsafe fn vtd_zero_pages(addrs: &[u64]) {
    let mut i = 0usize;
    while i < addrs.len() {
        memset(addrs[i] as *mut u8, 0, 4096);
        i += 1;
    }
}

#[inline(never)]
unsafe fn vtd_clflush_pages(addrs: &[u64]) {
    let mut i = 0usize;
    while i < addrs.len() {
        clflush_range(addrs[i], 4096);
        i += 1;
    }
}

#[inline(never)]
unsafe fn vtd_wait_bit63_clear(base: u64, reg: u64, msg: &str) {
    let mut s = 0u32;
    while (vtd_r64(base, reg) & (1u64 << 63)) != 0 {
        cpu_pause();
        s = s.wrapping_add(1);
        if s > 5_000_000 {
            fatal_halt(msg);
        }
    }
}

#[inline(never)]
unsafe fn vtd_gcmd_bit_wait(base: u64, bit: u32, expect_set: bool) {
    let g = vtd_r32(base, VTD_REG_GSTS);
    vtd_w32(base, VTD_REG_GCMD, hw_seal_v2::vtd_gcmd_op_pure(g, hw_seal_v2::VTD_GCMD_OP_BASE) | bit);
    vtd_wait_gsts(base, bit, expect_set);
}

#[inline(never)]
unsafe fn vtd_gcmd_op_wait(base: u64, op: u8, mask: u32, expect_set: bool) {
    let g = vtd_r32(base, VTD_REG_GSTS);
    vtd_w32(base, VTD_REG_GCMD, hw_seal_v2::vtd_gcmd_op_pure(g, op));
    vtd_wait_gsts(base, mask, expect_set);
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
    flags: u8,
    iq_page: *mut Page4K,
    nvme_root_pa: u64,
) -> (bool, bool, bool, bool, bool) {
    let incl_all = (flags & 1) != 0;
    let is_igpu_only_scope = (flags & 2) != 0;
    let is_hypervisor = crate::types::boot_info().features.is_hypervisor;
    let deny_root_pa = ptr::addr_of!(VTD_ROOT_TABLE) as u64;
    let igpu_root_pa = ptr::addr_of!(VTD_IGPU_ROOT) as u64;
    let irt_pa = ptr::addr_of!(VTD_IRT_TABLE) as u64;
    let status_pa = ptr::addr_of!(VTD_QI_STATUS) as u64;
    let caps = vtd_caps_parse_pure(vtd_r64(base, VTD_REG_CAP), vtd_r64(base, VTD_REG_ECAP));
    if caps.agaw_levels == 0 || !caps.supports_empty_ir || !caps.mmio_bounds_ok {
        fatal_halt("FATAL: Intel VT-d unit failed SAGAW/QI/IR/MMIO capability check\n");
    }

    // Mask VT-d fault MSI, clear all fault recording registers, and clear sticky fault bits (H3)
    vtd_w32(base, VTD_REG_FECTL, VTD_FECTL_IM);
    let mut fi = 0u64;
    while fi < caps.nfr {
        let rec_off = caps.fro_off.wrapping_add(fi << 4);
        vtd_w64(base, rec_off.wrapping_add(8), 1u64 << 63);
        fi = fi.wrapping_add(1);
    }
    vtd_w32(base, VTD_REG_FSTS, VTD_FSTS_CLEAR_ALL);

    let init_gsts = vtd_r32(base, VTD_REG_GSTS);
    let use_kernel_igpu_slpt = !is_hypervisor && !incl_all && is_igpu_only_scope;
    if use_kernel_igpu_slpt && !caps.supports_2m_sl {
        fatal_halt("FATAL: iGPU VT-d DRHD lacks mandatory CAP.SLLPS[0] 2 MiB superpage support\n");
    }
    if (init_gsts & VTD_GCMD_TE) != 0 && ((vtd_r64(base, VTD_REG_RTADDR) >> 10) & 0x3) != 0 {
        fatal_halt("FATAL: Intel VT-d BIOS booted non-Legacy RTADDR.TTM under TES=1\n");
    }
    let active_root_pa = if use_kernel_igpu_slpt { igpu_root_pa }
        else if nvme_root_pa != 0 { nvme_root_pa } else { deny_root_pa };

    // H3: Cleanly tear down any firmware-left IRE and QIE BEFORE register-based CCMD/IOTLB!
    if (init_gsts & VTD_GCMD_IRE) != 0 {
        vtd_gcmd_op_wait(base, hw_seal_v2::VTD_GCMD_OP_DISABLE_IRE, VTD_GCMD_IRE, false);
    }
    if (vtd_r32(base, VTD_REG_GSTS) & VTD_GCMD_QIE) != 0 {
        let mut dq = 0u32;
        while vtd_r64(base, VTD_REG_IQH) != vtd_r64(base, VTD_REG_IQT) {
            cpu_pause();
            dq = dq.wrapping_add(1);
            if dq > 5_000_000 {
                fatal_halt("FATAL: Intel VT-d firmware QI drain timeout before QIE disable\n");
            }
        }
        vtd_gcmd_op_wait(base, hw_seal_v2::VTD_GCMD_OP_DISABLE_QIE, VTD_GCMD_QIE, false);
    }

    // 1) DMA Translation Seal
    {
        if caps.has_rwbf {
            vtd_gcmd_bit_wait(base, VTD_GCMD_WBF, false);
        }
        let rtaddr = match vtd_aligned_4k_or_tag_pure(active_root_pa, 0) {
            Some(v) => v,
            None => fatal_halt("FATAL: vtd::encode_rtaddr_legacy rejected root PA\n"),
        };
        vtd_w64(base, VTD_REG_RTADDR, rtaddr);
        vtd_gcmd_bit_wait(base, VTD_GCMD_SRTP, true);
        if vtd_r64(base, VTD_REG_RTADDR) != rtaddr {
            fatal_halt("FATAL: Intel VT-d RTADDR readback mismatch (addr or TTM bits)\n");
        }
        vtd_w64(base, VTD_REG_CCMD, encode_ccmd_global_inv());
        vtd_wait_bit63_clear(base, VTD_REG_CCMD, "FATAL: Intel VT-d CCMD global invalidate timeout\n");

        let iotlb_reg = caps.iro_off.wrapping_add(8);
        vtd_w64(base, iotlb_reg, encode_iotlb_global_inv());
        vtd_wait_bit63_clear(base, iotlb_reg, "FATAL: Intel VT-d IOTLB global invalidate timeout\n");

        if (vtd_r32(base, VTD_REG_GSTS) & VTD_GCMD_TE) == 0 {
            vtd_gcmd_op_wait(base, hw_seal_v2::VTD_GCMD_OP_ENABLE_TE, VTD_GCMD_TE, true);
        }
    }

    // 2) Queued Invalidation + Empty Interrupt Remapping Seal
    let iq_pa = iq_page as u64;
    vtd_zero_pages(&[iq_pa]);
    if caps.requires_clflush {
        vtd_clflush_pages(&[iq_pa]);
    }
    let iqa = match vtd_aligned_4k_or_tag_pure(iq_pa, 0) {
        Some(v) => v,
        None => fatal_halt("FATAL: vtd::encode_iqa_4k rejected IQ PA\n"),
    };
    vtd_w64(base, VTD_REG_IQT, 0);
    vtd_w64(base, VTD_REG_IQA, iqa);
    vtd_gcmd_op_wait(base, hw_seal_v2::VTD_GCMD_OP_ENABLE_QIE, VTD_GCMD_QIE, true);

    let irta = match vtd_aligned_4k_or_tag_pure(irt_pa, 7) {
        Some(v) => v,
        None => fatal_halt("FATAL: vtd::encode_irta_256_xapic rejected IRT PA\n"),
    };
    vtd_w64(base, VTD_REG_IRTA, irta);
    vtd_gcmd_bit_wait(base, VTD_GCMD_SIRTP, true);
    if (vtd_r64(base, VTD_REG_IRTA) & !0xFFFu64) != irt_pa {
        fatal_halt("FATAL: Intel VT-d IRTA readback mismatch\n");
    }

    // Submit Global IEC Invalidate (slot 0) + Wait Descriptor (slot 1)
    let status_ptr = status_pa as *mut u32;
    ptr::write_volatile(status_ptr, 0);
    if caps.requires_clflush {
        clflush_range(status_pa, 64);
    }
    let (iec_lo, iec_hi) = encode_qi_iec_global();
    let (iwt_lo, iwt_hi) = match vtd_qi_wait_desc_pure(status_pa, 0x1234_5678) {
        Some(v) => v,
        None => fatal_halt("FATAL: vtd::encode_qi_wait rejected status PA\n"),
    };
    let iq_u64 = (*iq_page).0.as_mut_ptr() as *mut u64;
    ptr::write_volatile(iq_u64.add(0), iec_lo);
    ptr::write_volatile(iq_u64.add(1), iec_hi);
    ptr::write_volatile(iq_u64.add(2), iwt_lo);
    ptr::write_volatile(iq_u64.add(3), iwt_hi);
    if caps.requires_clflush {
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
        if caps.requires_clflush {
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
    vtd_gcmd_op_wait(base, hw_seal_v2::VTD_GCMD_OP_ENABLE_IR_DENY_COMPAT, VTD_GCMD_IRE, true);

    let final_gsts = vtd_r32(base, VTD_REG_GSTS);
    if !vtd_gsts_sealed_ok_pure(final_gsts) {
        fatal_halt("FATAL: vtd::audit_vtd_sealed_status rejected post-seal GSTS\n");
    }
    let te_ok = (final_gsts & VTD_GCMD_TE) != 0;
    let deny_all_ok = te_ok && !use_kernel_igpu_slpt && nvme_root_pa == 0;
    let ir_ok = (final_gsts & VTD_GCMD_IRE) != 0 && (final_gsts & VTD_GCMD_CFI) == 0;
    (te_ok, deny_all_ok, ir_ok, use_kernel_igpu_slpt, caps.requires_clflush)
}

#[inline(never)]
pub(crate) unsafe fn seal_intel_vtd_and_unmap_dmar_into(
    apic_phys_base: u64,
    pool: &mut cap_pt::PtPool,
    allow_nvme: bool,
    asymmetric_nvme_rw: bool,
    out: &mut crate::types::VtdSealReport,
) {
    let info = crate::types::boot_info();
    let acpi = crate::types::boot_acpi();
    let fb_base = info.gop.fb_base.raw();
    let fb_size = info.gop.fb_size;
    let is_hypervisor = info.features.is_hypervisor;
    // Daybreak #3 Finding #1 (1/2): Early pre-VT-d BME-clear + posted-write readback fence
    // + exhaustive ECAM requester-vs-DMAR-device-scope audit BEFORE reprogramming VT-d!
    let (_early_bme_cleared, dmar0_explicit_all_ecam, candidate) =
        early_clear_pci_bme_with_readback(apic_phys_base, pool, allow_nvme);

    if !acpi.has_dmar
        || !admit_dmar_topology_pure(
            acpi.dmar_total_drhds,
            acpi.dmar0_base, acpi.dmar0_seg, acpi.dmar0_incl_all, acpi.dmar0_igpu_only_scope,
            dmar0_explicit_all_ecam,
            acpi.dmar1_base, acpi.dmar1_seg, acpi.dmar1_incl_all, acpi.dmar1_igpu_only_scope,
            acpi.ecam_seg, is_hypervisor,
        )
    {
        fatal_halt("FATAL: Verus vtd::admit_dmar_topology rejected incomplete/uncovered DMAR topology\n");
    }

    let root_pa = ptr::addr_of_mut!(VTD_ROOT_TABLE) as u64;
    let irt_pa = ptr::addr_of_mut!(VTD_IRT_TABLE) as u64;
    let status_pa = ptr::addr_of_mut!(VTD_QI_STATUS) as u64;

    vtd_zero_pages(&[root_pa, irt_pa]);
    let r_ptr = (*ptr::addr_of_mut!(VTD_ROOT_TABLE)).0.as_mut_ptr() as *const u64;
    let i_ptr = (*ptr::addr_of_mut!(VTD_IRT_TABLE)).0.as_mut_ptr() as *const u64;
    let mut k = 0usize;
    while k < 512 {
        if ptr::read_volatile(r_ptr.add(k)) != 0 || ptr::read_volatile(i_ptr.add(k)) != 0 {
            fatal_halt("FATAL: Verus VT-d root/IRT deny-all table audit failed\n");
        }
        k = k.wrapping_add(1);
    }
    vtd_clflush_pages(&[root_pa, irt_pa]);

    let igpu_drhd_base = select_igpu_drhd_base_pure(
        acpi.dmar0_base, acpi.dmar0_incl_all, acpi.dmar0_igpu_only_scope,
        acpi.dmar1_base, acpi.dmar1_incl_all, acpi.dmar1_igpu_only_scope,
    );
    let igpu_agaw_levels = if igpu_drhd_base != 0 {
        let lv = vtd_caps_parse_pure(vtd_r64(igpu_drhd_base, VTD_REG_CAP), vtd_r64(igpu_drhd_base, VTD_REG_ECAP)).agaw_levels;
        if lv == 0 { fatal_halt("FATAL: iGPU DRHD unsupported SAGAW\n"); }
        lv
    } else {
        4u8
    };
    let (_igpu_root_pa, mut igpu_rep) =
        build_and_audit_igpu_slpt(apic_phys_base, igpu_agaw_levels);

    let mut nvme_root = 0;
    if let Some(dev) = candidate {
        if let Some(target) = decide_nvme_drhd_target_pure(
            is_hypervisor, acpi.dmar0_base, acpi.dmar0_incl_all, dmar0_explicit_all_ecam,
            acpi.dmar0_igpu_only_scope, acpi.dmar1_base, acpi.dmar1_incl_all,
        ) {
            let caps = vtd_caps_parse_pure(vtd_r64(target, VTD_REG_CAP), vtd_r64(target, VTD_REG_ECAP));
            if caps.supports_2m_sl && caps.agaw_levels != 0 {
                if let Some(root) = nvme_tables(dev.id, caps.agaw_levels, asymmetric_nvme_rw) {
                    nvme_root = root;
                    crate::nvme::install_device(dev);
                }
            }
        }
    }
    let nvme_slpt_units = u32::from(nvme_root != 0);
    let nvme_mask = nvme_slpt_units << (if is_hypervisor { 0 } else { 1 });
    let (units, tes_mask, deny_all_mask, ires_mask, igpu_kernel_slpt_units, used_clflush) =
        seal_vtd_drhds(nvme_root, nvme_mask);
    if igpu_kernel_slpt_units != 0 {
        igpu_rep.installed_on_hw = true;
    }
    let vtd_summary = pci_seal_v2::VtdSealSummary {
        is_hypervisor,
        dmar0_present: acpi.dmar0_base != 0,
        dmar0_incl_all: acpi.dmar0_incl_all,
        dmar1_present: acpi.dmar1_base != 0,
        dmar1_incl_all: acpi.dmar1_incl_all,
        dmar_total_drhds: acpi.dmar_total_drhds,
        units,
        tes_mask,
        deny_all_mask,
        nvme_mask,
        igpu_kernel_slpt_units,
        nvme_slpt_units,
    };
    if !pci_seal_v2::validate_vtd_seal_summary_pure(vtd_summary) {
        fatal_halt("FATAL: unsealed, missing, or non-kernel-owned ACPI DMAR DRHD units\n");
    }

    // Post-install DRHD#0 iGPU DMA fault verification BEFORE unmapping DMAR0 (Neon BLOCKER-1):
    // Clear sticky FSTS, touch a pixel on GOP FB, wait >1 frame (~10 ms at 2.9 GHz), and read FSTS!
    if !is_hypervisor && igpu_rep.installed_on_hw && igpu_drhd_base != 0 {
        vtd_w32(igpu_drhd_base, VTD_REG_FSTS, VTD_FSTS_CLEAR_ALL);
        if fb_base != 0 && fb_size >= 4 {
            ptr::write_volatile(fb_base as *mut u32, 0x0022_88EEu32);
            mfence();
        }
        let t_start = rdtsc();
        while rdtsc().wrapping_sub(t_start) < 30_000_000 {
            cpu_pause();
        }
        let post_fsts = vtd_r32(igpu_drhd_base, VTD_REG_FSTS);
        igpu_rep.fsts_raw = post_fsts;
        igpu_rep.fsts_clean = (post_fsts & VTD_FSTS_CLEAR_ALL) == 0;
        if !igpu_rep.fsts_clean {
            fatal_halt("FATAL: Intel VT-d iGPU SLPT recorded active DMA fault in FSTS\n");
        }
    }

    vtd_seal_ro_and_unmap_dmar(acpi.dmar0_base, acpi.dmar1_base);
    *out = crate::types::VtdSealReport {
        units,
        tes_mask,
        deny_all_mask,
        nvme_slpt_units: crate::nvme::device().is_some() as u32,
        vtd_ro_pages: vtd_ro_count(),
        ires_mask,
        igpu_bios_te: 0,
        clflush: used_clflush,
        igpu_slpt: igpu_rep,
    };
}

#[inline(never)]
unsafe fn seal_vtd_drhds(
    nvme_root: u64,
    nvme_mask: u32,
) -> (u32, u32, u32, u32, u32, bool) {
    let acpi = crate::types::boot_acpi();
    let drhds: [(u64, u8, *mut Page4K, u32); 2] = [
        (
            acpi.dmar0_base,
            u8::from(acpi.dmar0_incl_all) | (u8::from(acpi.dmar0_igpu_only_scope) << 1),
            ptr::addr_of_mut!(VTD_IQ0_PAGE),
            1u32,
        ),
        (
            acpi.dmar1_base,
            u8::from(acpi.dmar1_incl_all) | (u8::from(acpi.dmar1_igpu_only_scope) << 1),
            ptr::addr_of_mut!(VTD_IQ1_PAGE),
            2u32,
        ),
    ];
    let (mut units, mut tes_mask, mut deny_all_mask, mut ires_mask, mut igpu_units, mut used_clflush) =
        (0u32, 0u32, 0u32, 0u32, 0u32, false);
    let mut idx = 0usize;
    while idx < 2 {
        let (base, flags, iq_page, bit) = *drhds.as_ptr().add(idx);
        if base != 0 {
            let (te, da, ir, igpu_slpt, clf) = seal_one_vtd_unit(
                base, flags, iq_page,
                if (nvme_mask & bit) != 0 { nvme_root } else { 0 },
            );
            units = units.wrapping_add(1);
            if te { tes_mask |= bit; }
            if da { deny_all_mask |= bit; }
            if ir { ires_mask |= bit; }
            if igpu_slpt { igpu_units = igpu_units.wrapping_add(1); }
            if clf { used_clflush = true; }
        }
        idx = idx.wrapping_add(1);
    }
    (units, tes_mask, deny_all_mask, ires_mask, igpu_units, used_clflush)
}

#[inline(never)]
unsafe fn vtd_seal_ro_and_unmap_dmar(dmar0: u64, dmar1: u64) {
    let ro_vtd_pages = vtd_ro_page_addrs();
    let mut vp = 0usize;
    let cnt = vtd_ro_count();
    while vp < cnt {
        let pa = *ro_vtd_pages.as_ptr().add(vp);
        let ro_pte = match hw_seal_v2::pt_encode_leaf_pure(pa, false, hw_seal_v2::PTE_RIGHT_RO, hw_seal_v2::MEMTYPE_WB) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_leaf_4k(VT-d table S_RO) failed\n"),
        };
        if !set_4k_pte_and_invlpg(pa, ro_pte) {
            fatal_halt("FATAL: failed to seal VT-d table S_RO\n");
        }
        vp = vp.wrapping_add(1);
    }
    if dmar0 != 0 && !set_4k_pte_and_invlpg(dmar0 & !0xFFFu64, 0) {
        fatal_halt("FATAL: failed to unmap DMAR MMIO page\n");
    }
    if dmar1 != 0 && !set_4k_pte_and_invlpg(dmar1 & !0xFFFu64, 0) {
        fatal_halt("FATAL: failed to unmap DMAR MMIO page\n");
    }
    write_cr3(read_cr3());
}

static NVME_BANK_COUNT: u64 = 2;


// Construct while bus mastering is disabled, then independently reread every
// word. The tree may straddle a GiB boundary even on the small QEMU profile.
#[inline(never)]
unsafe fn nvme_tables(id: vtd_nvme::NvmeBdf, levels: u8, asymmetric_rw: bool) -> Option<u64> {
    let pages = vtd_ro_page_addrs();
    let pp = pages.as_ptr();
    let root = *pp.add(BASE_PAGES);
    let ctx = *pp.add(BASE_PAGES + 1);
    let l4 = *pp.add(BASE_PAGES + 2);
    let l3 = *pp.add(BASE_PAGES + 3);
    let l2 = *pp.add(BASE_PAGES + 4);
    let l1 = *pp.add(BASE_PAGES + 6);
    vtd_zero_pages(&pages[BASE_PAGES..]);
    let (base, n) = crate::types::nvme_layout();
    let plan = compute_nvme_slpt_plan_pure(base, n, levels, asymmetric_rw)?;
    let start_g = plan.start_g;
    let stop_g = plan.stop_g;
    let top = if levels == 4 { l4 } else { l3 };
    let r0 = vtd_aligned_4k_or_tag_pure(ctx, 1)?;
    let c = vtd_context_entry_pure(top, vtd_nvme::VTD_NVME_DOMAIN_ID, levels)?;
    let set = |pa: u64, i: u64, v: u64| ptr::write_volatile((pa.wrapping_add(i << 3)) as *mut u64, v);
    let get = |pa: u64, i: u64| ptr::read_volatile((pa.wrapping_add(i << 3)) as *const u64);
    let bus = id.bus() as u64;
    let df = id.devfn() as u64;
    set(root, bus << 1, r0); set(root, (bus << 1) | 1, 0);
    set(ctx, df << 1, c.0); set(ctx, (df << 1) | 1, c.1);
    if levels == 4 { set(l4, 0, hw_seal_v2::vtd_nvme_slpt_link_pure(l3)?); }
    let mut g = start_g;
    while g <= stop_g {
        set(l3, g, hw_seal_v2::vtd_nvme_slpt_link_pure(l2.wrapping_add(g.wrapping_sub(start_g) << 12))?);
        g = g.wrapping_add(1);
    }
    set(l2, plan.base_pd_idx, hw_seal_v2::vtd_nvme_slpt_link_pure(l1)?);
    let mut j = 0u64;
    while j < 21 {
        let slot = base.wrapping_add(j << 12);
        set(l1, j, vtd_nvme_l1_leaf_pure(slot, is_nvme_l1_wo_slot_pure(j))?);
        j = j.wrapping_add(1);
    }
    let mut s = 1usize;
    while s <= n {
        let slot = base.wrapping_add((s as u64) << 21);
        let leaf = hw_seal_v2::vtd_nvme_slpt_leaf_2m_pure(base, n, slot, asymmetric_rw)?;
        set(l2.wrapping_add(((slot >> 30).wrapping_sub(start_g)) << 12), (slot >> 21) & 511, leaf);
        s = s.wrapping_add(1);
    }
    let mut k = 0u64;
    while k < 256 {
        let rl = get(root, k << 1); let rh = get(root, (k << 1) | 1);
        let cl = get(ctx, k << 1); let ch = get(ctx, (k << 1) | 1);
        if !vtd_requester_pair_audit_pure(
            k as u8, id.bus(), id.devfn(), rl, rh, cl, ch,
            ctx, top, vtd_nvme::VTD_NVME_DOMAIN_ID, levels,
        ) { return None; }
        k = k.wrapping_add(1);
    }
    let mut m = 0u64;
    while m < 512 {
        let w4 = get(l4, m);
        if m == 0 && levels == 4 {
            if !hw_seal_v2::vtd_nvme_audit_link_pure(w4, l3) { return None; }
        } else if w4 != 0 { return None; }
        let w3 = get(l3, m);
        if start_g <= m && m <= stop_g {
            if !hw_seal_v2::vtd_nvme_audit_link_pure(w3, l2.wrapping_add(m.wrapping_sub(start_g) << 12)) { return None; }
        } else if w3 != 0 { return None; }
        let n_banks = ptr::read_volatile(ptr::addr_of!(NVME_BANK_COUNT));
        let mut bank = 0u64;
        while bank < n_banks {
            let slot = ((start_g.wrapping_add(bank)) << 30) | (m << 21);
            let w2 = get(l2.wrapping_add(bank << 12), m);
            if slot == base {
                if !hw_seal_v2::vtd_nvme_audit_link_pure(w2, l1) { return None; }
            } else if !hw_seal_v2::vtd_nvme_audit_leaf_pure(base, n, slot, true, w2, asymmetric_rw) { return None; }
            bank = bank.wrapping_add(1);
        }
        if !hw_seal_v2::vtd_nvme_audit_leaf_pure(base, n, base.wrapping_add(m << 12), false, get(l1, m), false) { return None; }
        m = m.wrapping_add(1);
    }
    vtd_clflush_pages(&pages[BASE_PAGES..]);
    mfence();
    Some(root)
}
