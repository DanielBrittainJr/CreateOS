//! Layer 1 HAL — Intel VT-d deny-all DMA + empty Interrupt Remapping (IRE=1, CFI=0) + DMAR unmap.

use core::ptr;

use vtd::{
    admit_dmar_topology, DmarDrhdDesc,
    audit_igpu_context_entry, audit_root_entry_present, audit_slpt_leaf_2m_ro,
    audit_slpt_leaf_2m_rw, encode_igpu_context_entry, encode_root_entry_present,
    encode_slpt_leaf_2m_ro, encode_slpt_leaf_2m_rw, encode_slpt_link_ro, encode_slpt_link_rw,
    is_2m_disjoint_from_range, VTD_IGPU_DEVFN, VTD_IGPU_DOMAIN_ID, VTD_PAGE_SIZE_2M,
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

pub(crate) unsafe fn vtd_ro_page_addrs() -> [u64; WITH_NVME] {
    let l2_base = ptr::addr_of!(VTD_IGPU_SLPT_L2) as *const Page4K;
    [
        ptr::addr_of!(VTD_ROOT_TABLE) as u64,
        ptr::addr_of!(VTD_IRT_TABLE) as u64,
        ptr::addr_of!(VTD_IGPU_ROOT) as u64,
        ptr::addr_of!(VTD_IGPU_CTX) as u64,
        ptr::addr_of!(VTD_IGPU_SLPT_L4) as u64,
        ptr::addr_of!(VTD_IGPU_SLPT_L3) as u64,
        l2_base.add(0) as u64,
        l2_base.add(1) as u64,
        l2_base.add(2) as u64,
        l2_base.add(3) as u64,
        ptr::addr_of!(VTD_IQ0_PAGE) as u64,
        ptr::addr_of!(VTD_IQ1_PAGE) as u64,
        ptr::addr_of!(VTD_QI_STATUS) as u64,
        ptr::addr_of!(VTD_NVME_ROOT) as u64,
        ptr::addr_of!(VTD_NVME_CTX) as u64,
        ptr::addr_of!(SLPT_L4) as u64,
        ptr::addr_of!(SLPT_L3) as u64,
        ptr::addr_of!(SLPT_L2) as u64,
        ptr::addr_of!(SLPT_L2) as u64 + 4096,
        ptr::addr_of!(SLPT_L1) as u64,
    ]
}

#[inline(never)]
unsafe fn map_igpu_slpt_range(
    base: u64,
    end_excl: u64,
    writable: bool,
    pe: &PeLayout,
    stack_lo: u64,
    stack_hi: u64,
    l3_ptr: *mut u64,
    l2_used: &mut usize,
    l2_gib: &mut [u64; 4],
    mapped_2m: &mut u32,
) {
    if base >= end_excl {
        return;
    }
    let mut cur = base & !(VTD_PAGE_SIZE_2M - 1);
    let lim = match end_excl.checked_add(VTD_PAGE_SIZE_2M - 1) {
        Some(v) => v & !(VTD_PAGE_SIZE_2M - 1),
        None => fatal_halt("FATAL: iGPU VT-d SLPT end_excl overflow\n"),
    };
    while cur < lim {
        if !is_2m_disjoint_from_range(cur, pe.image_base, pe.image_end) {
            fatal_halt("FATAL: iGPU VT-d SLPT range overlaps kernel PE image\n");
        }
        if !is_2m_disjoint_from_range(cur, stack_lo, stack_hi) {
            fatal_halt("FATAL: iGPU VT-d SLPT range overlaps live UEFI boot stack\n");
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
            let link = if writable {
                match encode_slpt_link_rw(l2_pa) {
                    Some(v) => v,
                    None => fatal_halt("FATAL: vtd::encode_slpt_link_rw(L3->L2) failed\n"),
                }
            } else {
                match encode_slpt_link_ro(l2_pa) {
                    Some(v) => v,
                    None => fatal_halt("FATAL: vtd::encode_slpt_link_ro(L3->L2) failed\n"),
                }
            };
            ptr::write_volatile(l3_ptr.add(gib as usize), link);
        } else if writable {
            // Upgrade an existing L3->L2 link to R|W if an RMRR shares a 1 GiB slot with RO pages.
            let l2_pa = (ptr::addr_of_mut!(VTD_IGPU_SLPT_L2) as *mut Page4K).add(slot) as u64;
            let link = match encode_slpt_link_rw(l2_pa) {
                Some(v) => v,
                None => fatal_halt("FATAL: vtd::encode_slpt_link_rw(L3->L2 upgrade) failed\n"),
            };
            ptr::write_volatile(l3_ptr.add(gib as usize), link);
        }
        let l2_ptr = (*(ptr::addr_of_mut!(VTD_IGPU_SLPT_L2) as *mut Page4K).add(slot)).0.as_mut_ptr() as *mut u64;
        let pd_idx = ((cur >> 21) & 0x1FF) as usize;
        let leaf = if writable {
            match encode_slpt_leaf_2m_rw(cur) {
                Some(v) => v,
                None => fatal_halt("FATAL: vtd::encode_slpt_leaf_2m_rw failed\n"),
            }
        } else {
            match encode_slpt_leaf_2m_ro(cur) {
                Some(v) => v,
                None => fatal_halt("FATAL: vtd::encode_slpt_leaf_2m_ro failed\n"),
            }
        };
        let prev = ptr::read_volatile(l2_ptr.add(pd_idx));
        if prev == 0 || (writable && (prev & 2) == 0) {
            ptr::write_volatile(l2_ptr.add(pd_idx), leaf);
            let rb = ptr::read_volatile(l2_ptr.add(pd_idx));
            let audit_ok = if writable {
                audit_slpt_leaf_2m_rw(rb, cur)
            } else {
                audit_slpt_leaf_2m_ro(rb, cur)
            };
            if !audit_ok {
                fatal_halt("FATAL: vtd::audit_slpt_leaf_2m rejected SLPT leaf\n");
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
unsafe fn check_igpu_range_exclusions(
    lo: u64,
    hi: u64,
    apic_phys_base: u64,
    acpi: &AcpiInfo,
) {
    let overlaps = |b0: u64, b1: u64| -> bool { lo < b1 && b0 < hi };
    if let Some((smrr_b, smrr_e)) = crate::cpu::smrr_range() {
        if overlaps(smrr_b, smrr_e) {
            fatal_halt("FATAL: iGPU VT-d SLPT range overlaps SMRR/SMRAM\n");
        }
    }
    if overlaps(0xFEE0_0000u64, 0xFEF0_0000u64) {
        fatal_halt("FATAL: iGPU VT-d SLPT range overlaps x86 1 MiB MSI/LAPIC aperture\n");
    }
    if apic_phys_base != 0 {
        let la = apic_phys_base & !0xFFFu64;
        let la_end = match la.checked_add(0x1000) {
            Some(v) => v,
            None => fatal_halt("FATAL: LAPIC phys_base overflow\n"),
        };
        if overlaps(la, la_end) {
            fatal_halt("FATAL: iGPU VT-d SLPT range overlaps live relocated LAPIC MMIO\n");
        }
    }
    if overlaps(0xFED0_0000u64, 0xFED5_0000u64) {
        fatal_halt("FATAL: iGPU VT-d SLPT range overlaps HPET/TPM/TXT MMIO aperture\n");
    }
    if acpi.ioapic_base != 0 {
        let ioa = acpi.ioapic_base & !0xFFFu64;
        if let Some(ioa_end) = ioa.checked_add(0x1000) {
            if overlaps(ioa, ioa_end) {
                fatal_halt("FATAL: iGPU VT-d SLPT range overlaps IOAPIC MMIO\n");
            }
        }
    }
    if acpi.ecam_base != 0 {
        let ecam_end = match acpi.ecam_base.checked_add(ptable::ECAM_SIZE_256M) {
            Some(v) => v,
            None => fatal_halt("FATAL: ECAM base overflow\n"),
        };
        if overlaps(acpi.ecam_base, ecam_end) {
            fatal_halt("FATAL: iGPU VT-d SLPT range overlaps PCIe ECAM\n");
        }
    }
    if acpi.dmar0_base != 0 {
        let d0 = acpi.dmar0_base & !0xFFFu64;
        if let Some(d0_end) = d0.checked_add(0x1000) {
            if overlaps(d0, d0_end) {
                fatal_halt("FATAL: iGPU VT-d SLPT range overlaps DMAR0 MMIO\n");
            }
        }
    }
    if acpi.dmar1_base != 0 {
        let d1 = acpi.dmar1_base & !0xFFFu64;
        if let Some(d1_end) = d1.checked_add(0x1000) {
            if overlaps(d1, d1_end) {
                fatal_halt("FATAL: iGPU VT-d SLPT range overlaps DMAR1 MMIO\n");
            }
        }
    }
}

#[inline(never)]
unsafe fn build_and_audit_igpu_slpt(
    fb_base: u64,
    fb_size: u64,
    apic_phys_base: u64,
    acpi: &AcpiInfo,
    pe: &PeLayout,
    agaw_levels: u8,
) -> (u64, IgpuSlptReport) {
    let stack_probe: u64 = 0;
    let rsp_approx = ptr::addr_of!(stack_probe) as u64;
    let stack_lo = rsp_approx.saturating_sub(0x10000) & !0xFFFu64;
    let stack_hi = rsp_approx.saturating_add(0x10000) & !0xFFFu64;

    let root_pa = ptr::addr_of_mut!(VTD_IGPU_ROOT) as u64;
    let ctx_pa = ptr::addr_of_mut!(VTD_IGPU_CTX) as u64;
    let l4_pa = ptr::addr_of_mut!(VTD_IGPU_SLPT_L4) as u64;
    let l3_pa = ptr::addr_of_mut!(VTD_IGPU_SLPT_L3) as u64;

    memset(root_pa as *mut u8, 0, 4096);
    memset(ctx_pa as *mut u8, 0, 4096);
    memset(l4_pa as *mut u8, 0, 4096);
    memset(l3_pa as *mut u8, 0, 4096);
    let mut z = 0usize;
    while z < 4 {
        memset((ptr::addr_of_mut!(VTD_IGPU_SLPT_L2) as *mut Page4K).add(z) as *mut u8, 0, 4096);
        z = z.wrapping_add(1);
    }

    let l4_ptr = (*ptr::addr_of_mut!(VTD_IGPU_SLPT_L4)).0.as_mut_ptr() as *mut u64;
    let l3_ptr = (*ptr::addr_of_mut!(VTD_IGPU_SLPT_L3)).0.as_mut_ptr() as *mut u64;
    let slpt_root_pa = if agaw_levels == 4 {
        let l4_link = if acpi.igpu_rmrr_count > 0 {
            match encode_slpt_link_rw(l3_pa) {
                Some(v) => v,
                None => fatal_halt("FATAL: vtd::encode_slpt_link_rw(L4->L3) failed\n"),
            }
        } else {
            match encode_slpt_link_ro(l3_pa) {
                Some(v) => v,
                None => fatal_halt("FATAL: vtd::encode_slpt_link_ro(L4->L3) failed\n"),
            }
        };
        ptr::write_volatile(l4_ptr.add(0), l4_link);
        l4_pa
    } else {
        l3_pa
    };

    let mut l2_used = 0usize;
    let mut l2_gib = [u64::MAX; 4];
    let mut fb_2m_pages = 0u32;

    // GOP framebuffer: strictly Read-Only (R=1, W=0), checked against SMRR and critical MMIO apertures.
    if fb_base != 0 && fb_size != 0 {
        let fb_end = match fb_base.checked_add(fb_size) {
            Some(v) => v,
            None => fatal_halt("FATAL: GOP framebuffer range overflow\n"),
        };
        let fb_lo = fb_base & !(VTD_PAGE_SIZE_2M - 1);
        let fb_hi = match fb_end.checked_add(VTD_PAGE_SIZE_2M - 1) {
            Some(v) => v & !(VTD_PAGE_SIZE_2M - 1),
            None => fatal_halt("FATAL: GOP framebuffer 2 MiB align overflow\n"),
        };
        check_igpu_range_exclusions(fb_lo, fb_hi, apic_phys_base, acpi);
        map_igpu_slpt_range(
            fb_base,
            fb_end,
            false,
            pe,
            stack_lo,
            stack_hi,
            l3_ptr,
            &mut l2_used,
            &mut l2_gib,
            &mut fb_2m_pages,
        );
    }
    // ACPI DMAR RMRR stolen VRAM (e.g. 0x7000_0000..=0x743F_FFFF): Read-Write (R=1, W=1) per Intel VT-d spec.
    // NEON-3: Fail-closed unless RMRR is strictly 2 MiB-aligned (zero adjacent-RAM over-mapping)
    // AND 100% backed by UEFI `EfiReservedMemoryType` (type 0) in `MMAP_BUF`!
    let mut r_idx = 0usize;
    while r_idx < acpi.igpu_rmrr_count {
        let rb = *acpi.igpu_rmrr_base.as_ptr().add(r_idx);
        let rl = *acpi.igpu_rmrr_limit.as_ptr().add(r_idx);
        let r_end = match rl.checked_add(1) {
            Some(v) if v > rb => v,
            _ => fatal_halt("FATAL: ACPI DMAR iGPU RMRR range invalid/overflow\n"),
        };
        if (rb & (VTD_PAGE_SIZE_2M - 1)) != 0 || (r_end & (VTD_PAGE_SIZE_2M - 1)) != 0 {
            fatal_halt("FATAL: ACPI DMAR iGPU RMRR not 2 MiB aligned; refusing over-map into host RAM\n");
        }
        if !crate::uefi::is_uefi_reserved_range(rb, r_end) {
            fatal_halt("FATAL: ACPI DMAR iGPU RMRR overlaps non-EfiReservedMemoryType RAM\n");
        }
        // Exclude SMRR (SMRAM/TSEG is also UEFI type 0!), 1 MiB MSI aperture, relocated LAPIC, HPET/TPM/TXT, IOAPIC, ECAM, DMAR.
        check_igpu_range_exclusions(rb, r_end, apic_phys_base, acpi);
        map_igpu_slpt_range(
            rb,
            r_end,
            true,
            pe,
            stack_lo,
            stack_hi,
            l3_ptr,
            &mut l2_used,
            &mut l2_gib,
            &mut fb_2m_pages,
        );
        r_idx = r_idx.wrapping_add(1);
    }

    // Install Bus 0 -> VTD_IGPU_CTX and DevFn 0x10 ({00:02.0}) -> SLPT root
    let (r0_lo, r0_hi) = match encode_root_entry_present(ctx_pa) {
        Some(v) => v,
        None => fatal_halt("FATAL: vtd::encode_root_entry_present failed
"),
    };
    let (c_lo, c_hi) = match encode_igpu_context_entry(slpt_root_pa, VTD_IGPU_DOMAIN_ID, agaw_levels) {
        Some(v) => v,
        None => fatal_halt("FATAL: vtd::encode_igpu_context_entry failed
"),
    };
    let root_u64 = (*ptr::addr_of_mut!(VTD_IGPU_ROOT)).0.as_mut_ptr() as *mut u64;
    let ctx_u64 = (*ptr::addr_of_mut!(VTD_IGPU_CTX)).0.as_mut_ptr() as *mut u64;
    ptr::write_volatile(root_u64.add(0), r0_lo);
    ptr::write_volatile(root_u64.add(1), r0_hi);
    ptr::write_volatile(ctx_u64.add(VTD_IGPU_DEVFN * 2), c_lo);
    ptr::write_volatile(ctx_u64.add(VTD_IGPU_DEVFN * 2 + 1), c_hi);

    // Exhaustive Verus audit of ALL 256 root entries + ALL 256 context entries!
    let mut k = 0usize;
    while k < 256 {
        let rl = ptr::read_volatile(root_u64.add(k * 2));
        let rh = ptr::read_volatile(root_u64.add(k * 2 + 1));
        if k == 0 {
            if !audit_root_entry_present(rl, rh, ctx_pa) {
                fatal_halt("FATAL: Verus iGPU root[0] audit failed
");
            }
        } else if !audit_deny_all_root_entry(rl, rh) {
            fatal_halt("FATAL: Verus iGPU root[1..255] deny-all audit failed
");
        }
        let cl = ptr::read_volatile(ctx_u64.add(k * 2));
        let ch = ptr::read_volatile(ctx_u64.add(k * 2 + 1));
        if k == VTD_IGPU_DEVFN {
            if !audit_igpu_context_entry(cl, ch, slpt_root_pa, VTD_IGPU_DOMAIN_ID, agaw_levels) {
                fatal_halt("FATAL: Verus iGPU context[00:02.0] audit failed
");
            }
        } else if !audit_deny_all_root_entry(cl, ch) {
            fatal_halt("FATAL: Verus iGPU non-00:02.0 context deny-all audit failed
");
        }
        k = k.wrapping_add(1);
    }

    // Flush all 8 kernel-owned iGPU VT-d pages to RAM for non-coherent IOMMU page walks!
    clflush_range(root_pa, 4096);
    clflush_range(ctx_pa, 4096);
    clflush_range(l4_pa, 4096);
    clflush_range(l3_pa, 4096);
    let mut f = 0usize;
    while f < 4 {
        clflush_range((ptr::addr_of!(VTD_IGPU_SLPT_L2) as *const Page4K).add(f) as u64, 4096);
        f = f.wrapping_add(1);
    }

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
    deny_root_pa: u64,
    igpu_root_pa: u64,
    nvme_root_pa: u64,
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
    let use_kernel_igpu_slpt = !is_hypervisor && !incl_all && is_igpu_only_scope;
    if use_kernel_igpu_slpt && !caps.supports_2m_sl {
        fatal_halt("FATAL: iGPU VT-d DRHD lacks mandatory CAP.SLLPS[0] 2 MiB superpage support\n");
    }
    // NEON-3 (Intel VT-d §10.4.4): Changing RTADDR.TTM while TES=1 is illegal regardless of CAP.ESRTPS!
    if (init_gsts & VTD_GCMD_TE) != 0 {
        let old_ttm = (vtd_r64(base, VTD_REG_RTADDR) >> 10) & 0x3;
        if old_ttm != 0 {
            fatal_halt("FATAL: Intel VT-d BIOS booted non-Legacy RTADDR.TTM under TES=1\n");
        }
    }
    let active_root_pa = if use_kernel_igpu_slpt { igpu_root_pa }
        else if nvme_root_pa != 0 { nvme_root_pa } else { deny_root_pa };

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

    // 1) DMA Translation Seal (Cut 3: 100% kernel-owned — ZERO opaque BIOS tables left alive!):
    //    - Dedicated iGPU DRHD (`incl_all=0`, `{00:02.0}`): installs Verus-proved Read-Only iGPU SLPT!
    //    - All other DRHDs (`incl_all=1`): installs Verus-proved Deny-All Legacy Root Table (`P=0`)!
    {
        if caps.has_rwbf {
            let g = vtd_r32(base, VTD_REG_GSTS);
            vtd_w32(base, VTD_REG_GCMD, gcmd_base_from_gsts(g) | VTD_GCMD_WBF);
            vtd_wait_gsts(base, VTD_GCMD_WBF, false);
        }
        let rtaddr = match encode_rtaddr_legacy(active_root_pa) {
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
    let deny_all_ok = te_ok && !use_kernel_igpu_slpt && nvme_root_pa == 0;
    let ir_ok = (final_gsts & VTD_GCMD_IRE) != 0 && (final_gsts & VTD_GCMD_CFI) == 0;
    (te_ok, deny_all_ok, ir_ok, use_kernel_igpu_slpt, caps.requires_clflush())
}

#[inline(never)]
pub(crate) unsafe fn seal_intel_vtd_and_unmap_dmar(
    acpi: &AcpiInfo,
    pe: &PeLayout,
    fb_base: u64,
    fb_size: u64,
    apic_phys_base: u64,
    pool: &mut cap_pt::PtPool,
    crystal_hz: u64,
    is_hypervisor: bool,
    allow_nvme: bool,
) -> (u32, u32, u32, u32, u32, bool, IgpuSlptReport) {
    seal_intel_vtd_and_unmap_dmar_impl(
        acpi, pe, fb_base, fb_size, apic_phys_base, pool, crystal_hz, is_hypervisor, allow_nvme, false,
    )
}

#[inline(never)]
pub(crate) unsafe fn seal_intel_vtd_and_unmap_dmar_prod_rw(
    acpi: &AcpiInfo,
    pe: &PeLayout,
    fb_base: u64,
    fb_size: u64,
    apic_phys_base: u64,
    pool: &mut cap_pt::PtPool,
    crystal_hz: u64,
    is_hypervisor: bool,
    allow_nvme: bool,
) -> (u32, u32, u32, u32, u32, bool, IgpuSlptReport) {
    seal_intel_vtd_and_unmap_dmar_impl(
        acpi, pe, fb_base, fb_size, apic_phys_base, pool, crystal_hz, is_hypervisor, allow_nvme, true,
    )
}

#[inline(never)]
unsafe fn seal_intel_vtd_and_unmap_dmar_impl(
    acpi: &AcpiInfo,
    pe: &PeLayout,
    fb_base: u64,
    fb_size: u64,
    apic_phys_base: u64,
    pool: &mut cap_pt::PtPool,
    crystal_hz: u64,
    is_hypervisor: bool,
    allow_nvme: bool,
    asymmetric_nvme_rw: bool,
) -> (u32, u32, u32, u32, u32, bool, IgpuSlptReport) {
    // Daybreak #3 Finding #1 (1/2): Early pre-VT-d BME-clear + posted-write readback fence
    // + exhaustive ECAM requester-vs-DMAR-device-scope audit BEFORE reprogramming VT-d!
    let (_early_bme_cleared, dmar0_explicit_all_ecam, candidate) = early_clear_pci_bme_with_readback(
        acpi.ecam_base,
        acpi.ecam_end_bus,
        is_hypervisor,
        acpi.dmar0_bus0_scope_mask,
        fb_base, fb_size, apic_phys_base, acpi, pe, pool, crystal_hz, allow_nvme,
    );

    // Daybreak #3 Finding #1 (2/2): Fail-closed Verus-proved DMAR requester-coverage admission!
    // Proves EVERY segment-0 DMA requester is strictly covered before programming VT-d.
    let d0_desc = DmarDrhdDesc {
        reg_base: acpi.dmar0_base,
        seg: acpi.dmar0_seg,
        incl_all: acpi.dmar0_incl_all,
        igpu_only_scope: acpi.dmar0_igpu_only_scope,
        explicit_scope_covers_all_ecam: dmar0_explicit_all_ecam,
    };
    let d1_desc = DmarDrhdDesc {
        reg_base: acpi.dmar1_base,
        seg: acpi.dmar1_seg,
        incl_all: acpi.dmar1_incl_all,
        igpu_only_scope: acpi.dmar1_igpu_only_scope,
        explicit_scope_covers_all_ecam: false,
    };
    if !acpi.has_dmar
        || !admit_dmar_topology(
            acpi.dmar_total_drhds,
            d0_desc,
            d1_desc,
            acpi.ecam_seg,
            is_hypervisor,
        )
    {
        crate::cpu::log_str("DMAR_REJECT: has="); crate::cpu::log_dec(acpi.has_dmar as u64);
        crate::cpu::log_str(" n="); crate::cpu::log_dec(acpi.dmar_total_drhds as u64);
        crate::cpu::log_str(" d0="); crate::cpu::log_hex(acpi.dmar0_base);
        crate::cpu::log_str(" s0="); crate::cpu::log_dec(acpi.dmar0_seg as u64);
        crate::cpu::log_str(" all0="); crate::cpu::log_dec(acpi.dmar0_incl_all as u64);
        crate::cpu::log_str(" exp0="); crate::cpu::log_dec(dmar0_explicit_all_ecam as u64);
        crate::cpu::log_str(" igpu0="); crate::cpu::log_dec(acpi.dmar0_igpu_only_scope as u64);
        crate::cpu::log_str(" d1="); crate::cpu::log_hex(acpi.dmar1_base);
        crate::cpu::log_str(" eseg="); crate::cpu::log_dec(acpi.ecam_seg as u64);
        crate::cpu::log_str(" hv="); crate::cpu::log_dec(is_hypervisor as u64);
        crate::cpu::log_str("\n");
        fatal_halt("FATAL: Verus vtd::admit_dmar_topology rejected incomplete/uncovered DMAR topology\n");
    }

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

    // Select AGAW levels from whichever DRHD owns the iGPU scope (DRHD#0 or DRHD#1; fallback DRHD#0)
    let igpu_drhd_base = if acpi.dmar0_base != 0 && !acpi.dmar0_incl_all && acpi.dmar0_igpu_only_scope {
        acpi.dmar0_base
    } else if acpi.dmar1_base != 0 && !acpi.dmar1_incl_all && acpi.dmar1_igpu_only_scope {
        acpi.dmar1_base
    } else {
        acpi.dmar0_base
    };
    let igpu_agaw_levels = if igpu_drhd_base != 0 {
        let cap_i = vtd_r64(igpu_drhd_base, VTD_REG_CAP);
        let ecap_i = vtd_r64(igpu_drhd_base, VTD_REG_ECAP);
        match select_agaw_levels(VtdCaps::from_raw(cap_i, ecap_i).sagaw) {
            Some(lv) => lv,
            None => fatal_halt("FATAL: iGPU DRHD unsupported SAGAW\n"),
        }
    } else {
        4u8
    };
    let (igpu_root_pa, mut igpu_rep) =
        build_and_audit_igpu_slpt(fb_base, fb_size, apic_phys_base, acpi, pe, igpu_agaw_levels);

    let target = if is_hypervisor { acpi.dmar0_base } else { acpi.dmar1_base };
    let mut nvme_root = 0;
    if let Some(dev) = candidate {
        let covered = if is_hypervisor { acpi.dmar0_incl_all || dmar0_explicit_all_ecam }
                      else { acpi.dmar1_incl_all && acpi.dmar0_igpu_only_scope };
        if target != 0 && covered {
            let caps = VtdCaps::from_raw(vtd_r64(target,VTD_REG_CAP),vtd_r64(target,VTD_REG_ECAP));
            if caps.supports_2m_sl {
                if let Some(levels) = select_agaw_levels(caps.sagaw) {
                    if let Some(root) = nvme_tables(dev.id, levels, asymmetric_nvme_rw) {
                        nvme_root = root;
                        crate::nvme::install_device(dev);
                    }
                }
            }
        }
    }
    let nvme_slpt_units = u32::from(nvme_root != 0);
    let nvme_mask = nvme_slpt_units << (if is_hypervisor {0} else {1});
    let mut units = 0u32;
    let mut tes_mask = 0u32;
    let mut deny_all_mask = 0u32;
    let mut ires_mask = 0u32;
    let mut igpu_kernel_slpt_units = 0u32;
    let mut used_clflush = false;

    if acpi.dmar0_base != 0 {
        let (te, da, ir, igpu_slpt, clf) = seal_one_vtd_unit(
            acpi.dmar0_base,
            acpi.dmar0_incl_all,
            acpi.dmar0_igpu_only_scope,
            ptr::addr_of_mut!(VTD_IQ0_PAGE),
            root_pa,
            igpu_root_pa,
            if nvme_mask & 1 != 0 { nvme_root } else { 0 },
            irt_pa,
            status_pa,
            is_hypervisor,
        );
        units = units.wrapping_add(1);
        if te { tes_mask |= 1; }
        if da { deny_all_mask |= 1; }
        if ir { ires_mask |= 1; }
        if igpu_slpt {
            igpu_kernel_slpt_units = igpu_kernel_slpt_units.wrapping_add(1);
            igpu_rep.installed_on_hw = true;
        }
        if clf { used_clflush = true; }
    }
    if acpi.dmar1_base != 0 {
        let (te, da, ir, igpu_slpt, clf) = seal_one_vtd_unit(
            acpi.dmar1_base,
            acpi.dmar1_incl_all,
            acpi.dmar1_igpu_only_scope,
            ptr::addr_of_mut!(VTD_IQ1_PAGE),
            root_pa,
            igpu_root_pa,
            if nvme_mask & 2 != 0 { nvme_root } else { 0 },
            irt_pa,
            status_pa,
            is_hypervisor,
        );
        units = units.wrapping_add(1);
        if te { tes_mask |= 2; }
        if da { deny_all_mask |= 2; }
        if ir { ires_mask |= 2; }
        if igpu_slpt {
            igpu_kernel_slpt_units = igpu_kernel_slpt_units.wrapping_add(1);
            igpu_rep.installed_on_hw = true;
        }
        if clf { used_clflush = true; }
    }
    let expected_deny_mask: u32 = if is_hypervisor {
        (if acpi.dmar0_base != 0 { 1 } else { 0 }) | (if acpi.dmar1_base != 0 { 2 } else { 0 })
    } else {
        (if acpi.dmar0_base != 0 && acpi.dmar0_incl_all { 1 } else { 0 })
            | (if acpi.dmar1_base != 0 && acpi.dmar1_incl_all { 2 } else { 0 })
    };
    if units == 0
        || acpi.dmar_total_drhds != units
        || igpu_kernel_slpt_units > 1
        || nvme_slpt_units > 1
        || (deny_all_mask | nvme_mask) != expected_deny_mask
        || deny_all_mask & nvme_mask != 0
        || tes_mask & nvme_mask != nvme_mask
        || (!is_hypervisor && igpu_kernel_slpt_units != 1)
        || deny_all_mask.count_ones() + igpu_kernel_slpt_units + nvme_slpt_units != units
    {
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

    // Seal the base pages plus the complete NVMe tree when installed.
    let ro_vtd_pages = vtd_ro_page_addrs();
    let mut vp = 0usize;
    while vp < vtd_ro_count() {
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
    (units, tes_mask, deny_all_mask, ires_mask, 0u32, used_clflush, igpu_rep)
}


// Construct while bus mastering is disabled, then independently reread every
// word. The tree may straddle a GiB boundary even on the small QEMU profile.
#[inline(never)]
unsafe fn nvme_tables(id: vtd_nvme::NvmeBdf, levels: u8, asymmetric_rw: bool) -> Option<u64> {
    let pages = vtd_ro_page_addrs();
    let root = pages[BASE_PAGES];
    let ctx = pages[BASE_PAGES+1];
    let l4 = pages[BASE_PAGES+2];
    let l3 = pages[BASE_PAGES+3];
    let l2 = pages[BASE_PAGES+4];
    let l1 = pages[BASE_PAGES+6];
    for &pa in &pages[BASE_PAGES..] { memset(pa as *mut u8,0,4096); }
    let (base,n) = crate::types::nvme_layout();
    if asymmetric_rw && n < 2 {
        return None;
    }
    let last = base+n as u64*0x200000;
    let start_g = base>>30;
    let stop_g = last>>30;
    let top = if levels==4 {l4} else {l3};
    let r = encode_root_entry_present(ctx)?;
    let c = vtd_nvme::encode_nvme_context_entry(top,levels)?;
    let set = |pa:u64,i:u64,v:u64| ptr::write_volatile((pa+i*8) as *mut u64,v);
    let get = |pa:u64,i:u64| ptr::read_volatile((pa+i*8) as *const u64);
    let bus=id.bus() as u64;
    let df=id.devfn() as u64;
    set(root,2*bus,r.0); set(root,2*bus+1,r.1);
    set(ctx,2*df,c.0); set(ctx,2*df+1,c.1);
    if levels==4 { set(l4,0,vtd_nvme::encode_slpt_link_rw(l3)?); }
    for g in start_g..=stop_g {
        set(l3,g,vtd_nvme::encode_slpt_link_rw(l2+(g-start_g)*4096)?);
    }
    set(l2,(base>>21)&511,vtd_nvme::encode_slpt_link_rw(l1)?);
    for j in 0..21 {
        let slot = base+j*4096;
        let w = match j {
            1|3|20 => vtd_nvme::encode_slpt_leaf_4k_wo(slot)?,
            _ => vtd_nvme::encode_slpt_leaf_4k_ro(slot)?,
        };
        set(l1,j,w);
    }
    for j in 1..=n {
        let slot = base+j as u64*0x200000;
        let leaf = if asymmetric_rw {
            vtd_nvme_rw::encode_leaf_rw(base, n, slot, true)?
        } else {
            vtd_nvme::encode_slpt_leaf_2m_wo(slot)?
        };
        set(l2+((slot>>30)-start_g)*4096,(slot>>21)&511,leaf);
    }
    for j in 0..256 {
        let r=(get(root,j*2),get(root,j*2+1));
        let c=(get(ctx,j*2),get(ctx,j*2+1));
        if !vtd_nvme::audit_requester_pair(j as u8,id,r,c,ctx,top,levels) {return None;}
    }
    for j in 0..512 {
        let w = get(l4,j);
        if j==0 && levels==4 {
            if !vtd_nvme::audit_slpt_link_rw(w,l3) {return None;}
        } else if w!=0 {return None;}
        let w = get(l3,j);
        if start_g<=j && j<=stop_g {
            if !vtd_nvme::audit_slpt_link_rw(w,l2+(j-start_g)*4096) {return None;}
        } else if w!=0 {return None;}
        for bank in 0..2 {
            let slot = ((start_g+bank)<<30) | (j<<21);
            let w = get(l2+bank*4096,j);
            if slot==base {
                if !vtd_nvme::audit_slpt_link_rw(w,l1) {return None;}
            } else if asymmetric_rw {
                if !vtd_nvme_rw::audit_leaf_rw(base, n, slot, true, w) {return None;}
            } else if !vtd_nvme::audit_leaf(base,n,slot,true,w) {return None;}
        }
        if !vtd_nvme::audit_leaf(base,n,base+j*4096,false,get(l1,j)) {return None;}
    }
    for &pa in &pages[BASE_PAGES..] { clflush_range(pa,4096); }
    mfence();
    Some(root)
}
