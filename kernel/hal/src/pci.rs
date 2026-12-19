//! Layer 1 HAL — 256-bus PCIe BME/MSI/MSI-X/NVMe quiesce + post-seal 256 MiB ECAM unmap.

use core::ptr;

use boot_parse_v2::{validate_nvme_bar0_pure, BootExclusionSet};
use cap_pt::PtPool;
use pci_seal_v2::{
    apply_clear_mask_u16, classify_pci_func_pure, compute_bme_quarantine_cmd,
    compute_nvme_early_cmd, compute_nvme_forward_cmd, needs_bme_quarantine_write,
    verify_bridge_parent_pure, verify_cmd_readback_pure, PCIE_EXT_ATS, PCIE_EXT_PASID,
    PCIE_EXT_PRI, PCI_CAP_MAX_HOPS, PCI_CAP_MSI, PCI_CAP_MSIX, PCI_CAP_PCIE, PCI_CMD_BME,
};
use ptable::{pd_index, pdpt_index, ECAM_SIZE_256M, PAGE_SIZE_2M};

use crate::cpu::{
    fatal_halt, log_str, read_cr3, write_cr3, IS_HYPERVISOR_GLOBAL,
};
use crate::kpti::PageTable;
use crate::paging::{set_4k_pte_and_invlpg, split_range_to_4k, LOW_GIB_COUNT, PD_LOW};
use crate::uefi::{is_uefi_mmio_safe_range, AcpiInfo, PeLayout};

static mut NVME_MULTI_DISK: bool = false;

pub fn nvme_multi_disk() -> bool {
    unsafe { ptr::read_volatile(ptr::addr_of!(NVME_MULTI_DISK)) }
}

#[inline(never)]
unsafe fn nvme_pick_ok(count: u32, nb: u8, nd: u8, nf: u8) -> bool {
    ptr::write_volatile(ptr::addr_of_mut!(NVME_MULTI_DISK), count >= 2);
    match crate::uefi::vault_bdf_hint() {
        Some(h) => h == (nb, nd, nf),
        None => count == 1,
    }
}

#[inline(never)]
unsafe fn validate_nvme_bar0(cfg: u64, lapic_base: u64) -> Option<u64> {
    let info = crate::types::boot_info();
    let acpi = crate::types::boot_acpi();
    let pe = crate::types::boot_pe();
    let bar0_lo = ptr::read_volatile((cfg.wrapping_add(0x10)) as *const u32);
    let bar_type = (bar0_lo >> 1) & 3;
    let bar0_hi = if bar_type == 2 {
        ptr::read_volatile((cfg.wrapping_add(0x14)) as *const u32)
    } else {
        0u32
    };
    let (pool, n) = crate::types::nvme_layout_outlined();
    let pool_end = pool.wrapping_add(if n == 4 { 32 << 20 } else { 128 << 20 });
    let ex = BootExclusionSet {
        pe_start: pe.image_base,
        pe_end: pe.image_end,
        fb_base: info.gop.fb_base.raw(),
        fb_size: info.gop.fb_size,
        lapic_base,
        ioapic_base: acpi.ioapic_base,
        ecam_base: acpi.ecam_base,
        dmar0_base: acpi.dmar0_base,
        dmar1_base: acpi.dmar1_base,
        smrr_base: 0,
        smrr_end: 0,
        pool_base: pool,
        pool_end,
    };
    let max_mapped = (LOW_GIB_COUNT as u64) << 30;
    let raw_bar = validate_nvme_bar0_pure(bar0_lo, bar0_hi, max_mapped, &ex)?;
    if !is_uefi_mmio_safe_range(raw_bar, boot_parse_v2::NVME_BAR_WIN) {
        return None;
    }
    Some(raw_bar)
}

// Type 0 and Type 1 share Interrupt Pin at 0x3d. Always request INTx disable,
// but a function with no pin can read bit 10 back as zero.
#[inline(never)]
unsafe fn command_matches(cfg: u64, rb: u16, mask: u16, expected: u16) -> bool {
    let intx_pin = ptr::read_volatile(cfg.wrapping_add(0x3d) as *const u8);
    verify_cmd_readback_pure(rb, intx_pin, mask, expected)
}

/// Early pre-VT-d PCIe Bus-Master-Enable (BME) clearing + posted-write readback fence
/// (Daybreak #3 Finding #1). Runs BEFORE VT-d reprogramming so no non-iGPU PCIe requester can
/// issue in-flight DMA before or during VT-d root-table installation.
///
/// Exempts ONLY:
///   - `{00:00.0}` Host Bridge
///   - `{00:1F.0}` LPC/ISA Bridge (class `0x0601`)
///   - `{00:02.0}` Intel iGPU on bare metal (`!is_hypervisor`), which is confined by the
///     Verus-proved Read-Only GOP-FB + RMRR SLPT in Step 4 and then cleared in Step 5.
#[inline(never)]
unsafe fn pci_quarantine_bme(cfg: u64, cmd: u16, fatal_msg: &str) -> bool {
    if !needs_bme_quarantine_write(cmd) {
        return false;
    }
    ptr::write_volatile((cfg.wrapping_add(4)) as *mut u16, compute_bme_quarantine_cmd(cmd));
    let rb = ptr::read_volatile((cfg.wrapping_add(4)) as *const u16);
    if !command_matches(cfg, rb, PCI_CMD_BME, 0) {
        fatal_halt(fatal_msg);
    }
    (cmd & PCI_CMD_BME) != 0
}

static NVME_BAR_PAGES: u64 = 4;

#[inline(never)]
unsafe fn pci_set_nvme_bar_ptes(bar: u64, map_uc: bool) {
    let n = ptr::read_volatile(ptr::addr_of!(NVME_BAR_PAGES));
    let mut j = 0u64;
    while j < n {
        let pa = bar.wrapping_add(j << 12);
        let pte = if map_uc {
            match hw_seal_v2::pt_encode_leaf_pure(pa, false, hw_seal_v2::PTE_RIGHT_RW, hw_seal_v2::MEMTYPE_UC) {
                Some(v) => v,
                None => fatal_halt("FATAL: NVMe BAR PTE encode\n"),
            }
        } else {
            0u64
        };
        set_4k_pte_and_invlpg(pa, pte);
        j = j.wrapping_add(1);
    }
}

#[inline(never)]
unsafe fn pci_walk_caps(cfg: u64, selected: bool, endpoint: bool, stats: &mut PciSealStats) -> bool {
    let mut ready = true;
    let mut has_pcie_cap = false;
    let status = ptr::read_volatile((cfg.wrapping_add(0x06)) as *const u16);
    if (status & 0x0010) != 0 {
        let mut cap_off = (ptr::read_volatile((cfg.wrapping_add(0x34)) as *const u8) & 0xFC) as u64;
        let mut hops = 0u32;
        while cap_off >= 0x40 && cap_off < 0xFC && hops < PCI_CAP_MAX_HOPS {
            let cap_id = ptr::read_volatile((cfg.wrapping_add(cap_off)) as *const u8);
            let next_off = (ptr::read_volatile((cfg.wrapping_add(cap_off.wrapping_add(1))) as *const u8) & 0xFC) as u64;
            let reg_val = if cap_id == PCI_CAP_MSI || cap_id == PCI_CAP_MSIX || cap_id == PCI_CAP_PCIE {
                ptr::read_volatile((cfg.wrapping_add(cap_off.wrapping_add(2))) as *const u16)
            } else {
                0u16
            };
            let step = hw_seal_v2::pci_legacy_cap_step_pure(cap_off, cap_id, next_off, reg_val, endpoint);
            if step.need_write {
                ptr::write_volatile((cfg.wrapping_add(cap_off.wrapping_add(2))) as *mut u16, step.new_val);
                if step.is_msi { stats.msi_cleared = stats.msi_cleared.wrapping_add(1); }
                else if step.is_msix { stats.msix_cleared = stats.msix_cleared.wrapping_add(1); }
            }
            if step.verify_mask != 0
                && (ptr::read_volatile((cfg.wrapping_add(cap_off.wrapping_add(2))) as *const u16) & step.verify_mask) != 0
            {
                ready = false;
            }
            if step.is_pcie {
                has_pcie_cap = true;
                if selected {
                    if !step.pcie_off_ok {
                        ready = false;
                        break;
                    }
                    ready &= clear_checked(cfg.wrapping_add(cap_off.wrapping_add(8)), step.devctl_mask);
                    if step.is_root_port {
                        ready &= clear_checked(cfg.wrapping_add(cap_off.wrapping_add(0x1c)), 7);
                    }
                }
            }
            if step.self_loop {
                ready = false;
                break;
            }
            cap_off = next_off;
            hops = hops.wrapping_add(1);
        }
        if cap_off != 0 {
            ready = false;
        }
    }
    if selected && !has_pcie_cap {
        ready = false;
    }
    if has_pcie_cap {
        let mut ext_off = 0x100u64;
        let mut ext_hops = 0u32;
        while ext_off >= 0x100 && ext_off <= 0xFF8 && (ext_off & 3) == 0 && ext_hops < PCI_CAP_MAX_HOPS {
            let ext_hdr = ptr::read_volatile((cfg.wrapping_add(ext_off)) as *const u32);
            let info = hw_seal_v2::pci_ext_cap_step_pure(ext_off, ext_hdr, ext_hops);
            if !info.valid_hdr || info.end_of_list {
                break;
            }
            if info.is_acs {
                stats.acs_caps = stats.acs_caps.wrapping_add(1);
            } else if info.clear_mask != 0 {
                let reg_p = (cfg.wrapping_add(ext_off.wrapping_add(info.reg_ofs))) as *mut u16;
                let ctrl = ptr::read_volatile(reg_p);
                if (ctrl & info.clear_mask) != 0 {
                    ptr::write_volatile(reg_p, apply_clear_mask_u16(ctrl, info.clear_mask));
                    if info.ext_id == PCIE_EXT_ATS { stats.ats_cleared = stats.ats_cleared.wrapping_add(1); }
                    else if info.ext_id == PCIE_EXT_PRI { stats.pri_cleared = stats.pri_cleared.wrapping_add(1); }
                    else if info.ext_id == PCIE_EXT_PASID { stats.pasid_cleared = stats.pasid_cleared.wrapping_add(1); }
                }
                if (ptr::read_volatile(reg_p) & info.clear_mask) != 0 {
                    ready = false;
                }
            }
            if info.self_loop {
                ready = false;
            }
            if info.next_ext == 0 || info.self_loop {
                break;
            }
            ext_off = info.next_ext;
            ext_hops = ext_hops.wrapping_add(1);
        }
        if ext_hops >= PCI_CAP_MAX_HOPS || ext_off < 0x100 || ext_off > 0xff8 {
            ready = false;
        }
    }
    ready
}

#[inline(never)]
pub(crate) unsafe fn early_clear_pci_bme_with_readback(
    lapic: u64,
    pool: &mut PtPool,
    allow_nvme: bool,
) -> (u32, bool, Option<crate::nvme::Device>) {
    let info = crate::types::boot_info();
    let acpi = crate::types::boot_acpi();
    let ecam_base = acpi.ecam_base;
    let is_hypervisor = info.features.is_hypervisor;
    let fb_base = info.gop.fb_base.raw();
    let crystal_hz = info.features.crystal_tsc_hz;
    if ecam_base == 0 || ecam_base >= ((LOW_GIB_COUNT as u64) << 30) {
        if !is_hypervisor {
            fatal_halt("FATAL: early pre-VT-d BME pass missing mapped bare-metal ECAM\n");
        }
        return (0, false, None);
    }
    let mut count = 0u32;
    let mut cleared = 0u32;
    let mut present_count = 0u32;
    let mut all_covered_by_dmar0_scope = true;
    let mut nvmes: [(u8, u8, u8, u64); 4] = [(0, 0, 0, 0); 4];
    let max_bus = acpi.ecam_end_bus as u64;
    let m = &acpi.dmar0_bus0_scope_mask;
    let mut bus = 0u64;
    while bus <= max_bus {
        let mut df = 0u64;
        while df < 256 {
            let Some(cfg) = hw_seal_v2::pci_ecam_cfg_addr_pure(ecam_base, bus, df) else {
                df = df.wrapping_add(1);
                continue;
            };
            if (ptr::read_volatile(cfg as *const u32) & 0xFFFF) == 0xFFFF {
                df = df.wrapping_add(1);
                continue;
            }
            present_count = present_count.wrapping_add(1);
            let dev = (df >> 3) as u8;
            let func = (df & 7) as u8;
            let hdr_type = ptr::read_volatile((cfg.wrapping_add(0x0E)) as *const u8);
            let class_rev = ptr::read_volatile((cfg.wrapping_add(0x08)) as *const u32);
            let cls = classify_pci_func_pure(bus as u8, dev, func, hdr_type, class_rev, is_hypervisor);
            if cls.is_nvme_ep {
                if (count as usize) < 4 {
                    *nvmes.as_mut_ptr().add(count as usize) = (bus as u8, dev, func, cfg);
                }
                count = count.wrapping_add(1);
            }
            let in_dmar0_scope = hw_seal_v2::vtd_dmar_bus0_scope_contains_pure(
                m[0], m[1], m[2], m[3], bus as u8, dev, func,
            );
            if !in_dmar0_scope || cls.is_pcie_bridge {
                all_covered_by_dmar0_scope = false;
            }
            if !cls.early_bme_exempt {
                let cmd = ptr::read_volatile((cfg.wrapping_add(0x04)) as *const u16);
                if pci_quarantine_bme(cfg, cmd, "FATAL: PCIe device refused early CMD.BME clear before VT-d seal\n") {
                    cleared = cleared.wrapping_add(1);
                }
            }
            df = df.wrapping_add(1);
        }
        bus = bus.wrapping_add(1);
    }
    let mut candidate = None;
    let n_rec = if (count as usize) <= 4 { count as usize } else { 4 };
    let mut ni = 0usize;
    while ni < n_rec {
        let (nb, nd, nf, cfg) = *nvmes.as_ptr().add(ni);
        if let Some(id) = vtd_nvme::NvmeBdf::new(nb, nd, nf) {
            if let Some(bar) = validate_nvme_bar0(cfg, lapic) {
                let dev = crate::nvme::Device { id, bar, cfg };
                let cmd = (cfg.wrapping_add(4)) as *mut u16;
                if command_matches(cfg, ptr::read_volatile(cmd), 0x0004, 0)
                    && split_range_to_4k(bar, 0x4000, pdpt_index(fb_base), lapic, pool)
                {
                    pci_set_nvme_bar_ptes(bar, true);
                    ptr::write_volatile(cmd, compute_nvme_early_cmd(ptr::read_volatile(cmd)));
                    let quiet = command_matches(cfg, ptr::read_volatile(cmd), 0x0107, 0x0002)
                        && crate::nvme::quiesce(dev, crystal_hz, is_hypervisor);
                    if allow_nvme && quiet && acpi.ecam_seg == 0 && nvme_pick_ok(count, nb, nd, nf) {
                        candidate = Some(dev);
                    } else if !crate::nvme::live() {
                        pci_set_nvme_bar_ptes(bar, false);
                    }
                }
            } else {
                log_str("NVME_BAR_REJECT\n");
            }
        }
        ni = ni.wrapping_add(1);
    }
    (cleared, present_count > 0 && all_covered_by_dmar0_scope, candidate)
}

#[derive(Copy, Clone)]
pub struct PciSealStats {
    pub total_funcs: u32,
    pub bme_cleared: u32,
    pub msi_cleared: u32,
    pub msix_cleared: u32,
    pub nvme_quiesced: u32,
    pub ats_cleared: u32,
    pub pri_cleared: u32,
    pub pasid_cleared: u32,
    pub acs_caps: u32,
}

/// Complete capability quarantine and enable only the verified NVMe
/// forwarding path. Remove the entire ECAM window before returning.
#[inline(never)]
pub(crate) unsafe fn seal_pci_and_unmap_ecam(lapic_base: u64) -> PciSealStats {
    let acpi = crate::types::boot_acpi();
    let ecam_base = acpi.ecam_base;
    let mut path = [0u64; 32];
    let path_len = crate::nvme::device().and_then(|d| parents(ecam_base, d, &mut path));
    let mut ready = path_len.is_some();
    let mut checked = 0usize;
    let mut stats = PciSealStats {
        total_funcs: 0,
        bme_cleared: 0,
        msi_cleared: 0,
        msix_cleared: 0,
        nvme_quiesced: 0,
        ats_cleared: 0,
        pri_cleared: 0,
        pasid_cleared: 0,
        acs_caps: 0,
    };
    if ecam_base == 0 || ecam_base >= ((LOW_GIB_COUNT as u64) << 30) {
        if !ptr::read_volatile(ptr::addr_of!(IS_HYPERVISOR_GLOBAL)) {
            fatal_halt("FATAL: bare-metal PCIe ECAM missing or unmapped!\n");
        }
        return stats;
    }

    let max_bus = acpi.ecam_end_bus as u64;
    let plen = path_len.unwrap_or(0);
    let mut bus = 0u64;
    while bus <= max_bus {
        let mut df = 0u64;
        while df < 256 {
            let Some(cfg) = hw_seal_v2::pci_ecam_cfg_addr_pure(ecam_base, bus, df) else {
                df = df.wrapping_add(1);
                continue;
            };
            if (ptr::read_volatile(cfg as *const u32) & 0xFFFF) == 0xFFFF {
                df = df.wrapping_add(1);
                continue;
            }
            stats.total_funcs = stats.total_funcs.wrapping_add(1);
            let hdr_type = ptr::read_volatile((cfg.wrapping_add(0x0E)) as *const u8);
            let class_rev = ptr::read_volatile((cfg.wrapping_add(0x08)) as *const u32);
            let cls = classify_pci_func_pure(bus as u8, (df >> 3) as u8, (df & 7) as u8, hdr_type, class_rev, true);
            let cmd = ptr::read_volatile((cfg.wrapping_add(4)) as *const u16);
            if cls.is_nvme_ep && crate::nvme::device().is_some_and(|d| d.cfg == cfg) {
                stats.nvme_quiesced = stats.nvme_quiesced.wrapping_add(1);
            }
            if !cls.final_bme_exempt && pci_quarantine_bme(cfg, cmd, "FATAL: PCI command quarantine readback\n") {
                stats.bme_cleared = stats.bme_cleared.wrapping_add(1);
            }
            let mut selected = false;
            let mut pi = 0usize;
            while pi < plen {
                if *path.as_ptr().add(pi) == cfg { selected = true; break; }
                pi = pi.wrapping_add(1);
            }
            let endpoint = selected && *path.as_ptr() == cfg;
            if selected {
                if endpoint {
                    ready &= cls.is_nvme_ep
                        && crate::nvme::device().is_some_and(|d| {
                            validate_nvme_bar0(cfg, lapic_base) == Some(d.bar)
                        });
                }
                checked = checked.wrapping_add(1);
                ready &= clear_checked(cfg.wrapping_add(4), 0x0100);
                if !endpoint {
                    ready &= clear_checked(cfg.wrapping_add(0x3e), 2);
                }
            }
            ready &= pci_walk_caps(cfg, selected, endpoint, &mut stats);
            df = df.wrapping_add(1);
        }
        bus = bus.wrapping_add(1);
    }

    // Restore forwarding from the root down to the sole eligible endpoint.
    if let Some(n) = path_len {
        ready &= checked == n;
        if ready {
            let mut idx = n;
            while idx > 0 {
                idx = idx.wrapping_sub(1);
                let cfg = *path.as_ptr().add(idx);
                let cmd = (cfg.wrapping_add(4)) as *mut u16;
                ptr::write_volatile(cmd, compute_nvme_forward_cmd(ptr::read_volatile(cmd)));
                let rb = ptr::read_volatile(cmd);
                if !command_matches(cfg, rb, 0x0107, 0x0006) {
                    ready = false;
                    break;
                }
            }
        }
        if !ready {
            let mut idx = 0usize;
            while idx < n {
                let cfg = *path.as_ptr().add(idx);
                let cmd = (cfg.wrapping_add(4)) as *mut u16;
                ptr::write_volatile(cmd, ptr::read_volatile(cmd) & !4);
                if (ptr::read_volatile(cmd) & 4) != 0 {
                    fatal_halt("FATAL: bus master quarantine\n");
                }
                idx = idx.wrapping_add(1);
            }
        }
        crate::nvme::set_ready(ready);
    }
    // Remove all 128 ECAM PDEs.
    let mut pa = ecam_base & !(PAGE_SIZE_2M.wrapping_sub(1));
    let end = ecam_base.wrapping_add(ECAM_SIZE_256M);
    while pa < end {
        let gi = pdpt_index(pa);
        let di = pd_index(pa);
        if gi < LOW_GIB_COUNT {
            let pd = (ptr::addr_of_mut!(PD_LOW) as *mut PageTable).add(gi);
            ptr::write_volatile((*pd).0.as_mut_ptr().add(di), 0u64);
        }
        pa = pa.wrapping_add(PAGE_SIZE_2M);
    }
    write_cr3(read_cr3()); // Full TLB flush (CR4.PGE=0)
    if stats.total_funcs == 0 && !ptr::read_volatile(ptr::addr_of!(IS_HYPERVISOR_GLOBAL)) {
        fatal_halt("FATAL: bare-metal PCIe ECAM sweep saw 0 functions!\n");
    }
    stats
}

#[inline(never)]
unsafe fn clear_checked(addr: u64, mask: u16) -> bool {
    let p = addr as *mut u16;
    ptr::write_volatile(p, apply_clear_mask_u16(ptr::read_volatile(p), mask));
    (ptr::read_volatile(p) & mask) == 0
}

// Walk unique immediate parents. Overlapping forwarding ranges alone
// do not prove that a bridge is an ancestor of this endpoint.
#[inline(never)]
unsafe fn parents(ecam: u64, d: crate::nvme::Device, path: &mut [u64; 32]) -> Option<usize> {
    *path.as_mut_ptr() = d.cfg;
    let target = d.id.bus();
    let mut child = target;
    let mut len = 1usize;
    while child != 0 {
        if len >= 32 {
            return None;
        }
        let mut parent = None;
        let mut bus = 0u8;
        while bus < child {
            let mut df = 0u64;
            while df < 256 {
                let cfg = ecam.wrapping_add((bus as u64) << 20).wrapping_add(df << 12);
                let vid = ptr::read_volatile(cfg as *const u16);
                let hdr = ptr::read_volatile((cfg.wrapping_add(14)) as *const u8);
                let cls = ptr::read_volatile((cfg.wrapping_add(10)) as *const u16);
                if vid != 0xffff && (hdr & 127) == 1 && cls == 0x0604 {
                    let buses = ptr::read_volatile((cfg.wrapping_add(0x18)) as *const u32);
                    if ((buses >> 8) & 0xFF) as u8 == child {
                        if !verify_bridge_parent_pure(vid, hdr, cls, buses, bus, child, target)
                            || parent.is_some()
                        {
                            return None;
                        }
                        parent = Some((cfg, bus));
                    }
                }
                df = df.wrapping_add(1);
            }
            bus = bus.wrapping_add(1);
        }
        let (cfg, bus) = parent?;
        *path.as_mut_ptr().add(len) = cfg;
        len = len.wrapping_add(1);
        child = bus;
    }
    Some(len)
}
