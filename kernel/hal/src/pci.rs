//! Layer 1 HAL — 256-bus PCIe BME/MSI/MSI-X/NVMe quiesce + post-seal 256 MiB ECAM unmap.

use core::ptr;

use boot_parse_v2::{validate_nvme_bar0_pure, BootExclusionSet};
use cap_pt::PtPool;
use pci_seal_v2::{
    apply_clear_mask_u16, classify_pci_func_pure, compute_bme_quarantine_cmd,
    compute_nvme_early_cmd, compute_nvme_forward_cmd, decode_ext_cap_hdr_pure,
    legacy_cap_quarantine_pure, needs_bme_quarantine_write, pcie_cap_devctl_mask_pure,
    pcie_cap_is_root_port_pure, verify_bridge_parent_pure, verify_cmd_readback_pure,
    PCIE_EXT_ATS, PCIE_EXT_PASID, PCIE_EXT_PRI, PCI_CAP_MAX_HOPS, PCI_CAP_MSI, PCI_CAP_MSIX,
    PCI_CAP_PCIE, PCI_CMD_BME,
};
use ptable::{
    encode_leaf_4k, pd_index, pdpt_index, MemType, PageRights, ECAM_SIZE_256M, PAGE_SIZE_2M,
};
use vtd::dmar_bus0_scope_contains;

use crate::cpu::{
    fatal_halt, log_dec, log_hex, log_str, read_cr3, write_cr3, IS_HYPERVISOR_GLOBAL,
};
use crate::kpti::PageTable;
use crate::paging::{set_4k_pte_and_invlpg, split_range_to_4k, LOW_GIB_COUNT, PD_LOW};
use crate::uefi::{is_uefi_mmio_safe_range, AcpiInfo, PeLayout};

#[inline(never)]
unsafe fn validate_nvme_bar0(
    cfg: u64,
    fb_base: u64,
    fb_size: u64,
    lapic_base: u64,
    ecam_base: u64,
    acpi: &AcpiInfo,
    pe: &PeLayout,
) -> Option<u64> {
    let bar0_lo = ptr::read_volatile((cfg.wrapping_add(0x10)) as *const u32);
    let bar_type = (bar0_lo >> 1) & 3;
    let bar0_hi = if bar_type == 2 {
        ptr::read_volatile((cfg.wrapping_add(0x14)) as *const u32)
    } else {
        0u32
    };
    let (pool, n) = crate::types::nvme_layout();
    let pool_end = pool + if n == 4 { 32 << 20 } else { 128 << 20 };
    let ex = BootExclusionSet {
        pe_start: pe.image_base,
        pe_end: pe.image_end,
        fb_base,
        fb_size,
        lapic_base,
        ioapic_base: acpi.ioapic_base,
        ecam_base,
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
pub(crate) unsafe fn early_clear_pci_bme_with_readback(
    ecam_base: u64,
    ecam_end_bus: u8,
    is_hypervisor: bool,
    dmar0_bus0_scope_mask: [u64; 4],
    fb_base: u64,
    fb_size: u64,
    lapic: u64,
    acpi: &AcpiInfo,
    pe: &PeLayout,
    pool: &mut PtPool,
    crystal_hz: u64,
    allow_nvme: bool,
) -> (u32, bool, Option<crate::nvme::Device>) {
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
    let max_bus = ecam_end_bus as u64;
    let mut bus = 0u64;
    while bus <= max_bus {
        let mut dev = 0u64;
        while dev < 32 {
            let mut func = 0u64;
            while func < 8 {
                let cfg = ecam_base
                    .wrapping_add(bus << 20)
                    .wrapping_add(dev << 15)
                    .wrapping_add(func << 12);
                let vid_did = ptr::read_volatile(cfg as *const u32);
                if (vid_did & 0xFFFF) == 0xFFFF {
                    func = func.wrapping_add(1);
                    continue;
                }
                present_count = present_count.wrapping_add(1);
                let hdr_type = ptr::read_volatile((cfg.wrapping_add(0x0E)) as *const u8);
                let class_rev = ptr::read_volatile((cfg.wrapping_add(0x08)) as *const u32);
                let cls = classify_pci_func_pure(
                    bus as u8, dev as u8, func as u8, hdr_type, class_rev, is_hypervisor,
                );
                if cls.is_nvme_ep {
                    count += 1;
                }
                let in_dmar0_scope = dmar_bus0_scope_contains(
                    dmar0_bus0_scope_mask[0],
                    dmar0_bus0_scope_mask[1],
                    dmar0_bus0_scope_mask[2],
                    dmar0_bus0_scope_mask[3],
                    bus as u8,
                    dev as u8,
                    func as u8,
                );
                if !in_dmar0_scope || cls.is_pcie_bridge {
                    all_covered_by_dmar0_scope = false;
                }
                if !cls.early_bme_exempt {
                    let cmd = ptr::read_volatile((cfg.wrapping_add(0x04)) as *const u16);
                    if needs_bme_quarantine_write(cmd) {
                        ptr::write_volatile((cfg.wrapping_add(0x04)) as *mut u16, compute_bme_quarantine_cmd(cmd));
                        // Mandatory posted-write flush readback: guarantees config write reached endpoint
                        let rb = ptr::read_volatile((cfg.wrapping_add(0x04)) as *const u16);
                        if !command_matches(cfg, rb, PCI_CMD_BME, 0) {
                            fatal_halt(
                                "FATAL: PCIe device refused early CMD.BME clear before VT-d seal\n",
                            );
                        }
                        if (cmd & PCI_CMD_BME) != 0 {
                            cleared = cleared.wrapping_add(1);
                        }
                    }
                }
                func = func.wrapping_add(1);
            }
            dev = dev.wrapping_add(1);
        }
        bus = bus.wrapping_add(1);
    }
    // Complete the BME sweep before touching any device register.
    let mut candidate = None;
    if count != 0 {
        let mut seen = 0;
        for bus in 0..=max_bus {
            for df in 0..256u64 {
                let cfg = ecam_base + (bus << 20) + (df << 12);
                if ptr::read_volatile(cfg as *const u16) == 0xffff
                    || ptr::read_volatile((cfg + 8) as *const u32) >> 8 != 0x010802
                    || ptr::read_volatile((cfg + 14) as *const u8) & 127 != 0
                {
                    continue;
                }
                seen += 1;
                let Some(id) = vtd_nvme::NvmeBdf::new(bus as u8, (df >> 3) as u8, (df & 7) as u8)
                else {
                    continue;
                };
                let Some(bar) =
                    validate_nvme_bar0(cfg, fb_base, fb_size, lapic, ecam_base, acpi, pe)
                else {
                    log_str("NVME_BAR_REJECT\n");
                    continue;
                };
                let dev = crate::nvme::Device { id, bar, cfg };
                let cmd = (cfg + 4) as *mut u16;
                if !command_matches(cfg, ptr::read_volatile(cmd), 0x0004, 0) {
                    continue;
                }
                if !split_range_to_4k(
                    bar,
                    0x4000,
                    pdpt_index(fb_base),
                    fb_base,
                    fb_size,
                    lapic,
                    acpi.ioapic_base,
                    ecam_base,
                    acpi.dmar0_base,
                    acpi.dmar1_base,
                    pe,
                    pool,
                ) {
                    continue;
                }
                for j in 0..4 {
                    let pa = bar + j * 4096;
                    set_4k_pte_and_invlpg(
                        pa,
                        encode_leaf_4k(pa, PageRights::ReadWrite, MemType::Uc).unwrap(),
                    );
                }
                ptr::write_volatile(cmd, compute_nvme_early_cmd(ptr::read_volatile(cmd)));
                let quiet = command_matches(cfg, ptr::read_volatile(cmd), 0x0107, 0x0002)
                    && crate::nvme::quiesce(dev, crystal_hz, is_hypervisor);
                log_str("NVME_EARLY: cfg=");
                log_hex(cfg);
                log_str(" bar=");
                log_hex(bar);
                log_str(" quiet=");
                log_dec(quiet as u64);
                log_str(" cmd=");
                log_hex(ptr::read_volatile(cmd) as u64);
                log_str("\n");
                if allow_nvme && count == 1 && quiet && acpi.ecam_seg == 0 {
                    candidate = Some(dev);
                } else if !crate::nvme::live() {
                    for j in 0..4 {
                        set_4k_pte_and_invlpg(bar + j * 4096, 0);
                    }
                }
            }
        }
        if seen != 1 || count != 1 {
            candidate = None;
        }
    }
    (
        cleared,
        present_count > 0 && all_covered_by_dmar0_scope,
        candidate,
    )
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
pub(crate) unsafe fn seal_pci_and_unmap_ecam(
    ecam_base: u64,
    fb_base: u64,
    fb_size: u64,
    lapic_base: u64,
    acpi: &AcpiInfo,
    pe: &PeLayout,
) -> PciSealStats {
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
    let mut bus = 0u64;
    while bus <= max_bus {
        let mut dev = 0u64;
        while dev < 32 {
            let mut func = 0u64;
            while func < 8 {
                let cfg = ecam_base
                    .wrapping_add(bus << 20)
                    .wrapping_add(dev << 15)
                    .wrapping_add(func << 12);
                let vid_did = ptr::read_volatile(cfg as *const u32);
                if (vid_did & 0xFFFF) == 0xFFFF {
                    func = func.wrapping_add(1);
                    continue;
                }
                stats.total_funcs = stats.total_funcs.wrapping_add(1);
                let hdr_type = ptr::read_volatile((cfg.wrapping_add(0x0E)) as *const u8);
                let class_rev = ptr::read_volatile((cfg.wrapping_add(0x08)) as *const u32);
                let cls = classify_pci_func_pure(
                    bus as u8, dev as u8, func as u8, hdr_type, class_rev, true,
                );
                let cmd = ptr::read_volatile((cfg + 4) as *const u16);
                if cls.is_nvme_ep {
                    stats.nvme_quiesced +=
                        u32::from(crate::nvme::device().is_some_and(|d| d.cfg == cfg));
                }
                if !cls.final_bme_exempt && needs_bme_quarantine_write(cmd) {
                    ptr::write_volatile((cfg.wrapping_add(0x04)) as *mut u16, compute_bme_quarantine_cmd(cmd));
                    let rb = ptr::read_volatile((cfg + 4) as *const u16);
                    if !command_matches(cfg, rb, PCI_CMD_BME, 0) {
                        fatal_halt("FATAL: PCI command quarantine readback\n");
                    }
                    if (cmd & PCI_CMD_BME) != 0 {
                        stats.bme_cleared = stats.bme_cleared.wrapping_add(1);
                    }
                }

                // 3) Walk PCI Capability List (bounded <= 48 hops): disable MSI (0x05) & MSI-X (0x11)
                //    and detect PCIe Capability (0x10) for Extended Capability hygiene.
                let selected = path.iter().take(path_len.unwrap_or(0)).any(|&p| p == cfg);
                let endpoint = selected && path[0] == cfg;
                if selected {
                    if endpoint {
                        ready &= cls.is_nvme_ep
                            && crate::nvme::device().is_some_and(|d| {
                                validate_nvme_bar0(
                                    cfg, fb_base, fb_size, lapic_base, ecam_base, acpi, pe,
                                ) == Some(d.bar)
                            });
                    }
                    checked += 1;
                    ready &= clear_checked(cfg + 4, 0x0100, "cmd");
                    if !endpoint {
                        ready &= clear_checked(cfg + 0x3e, 2, "bridge");
                    }
                }
                let mut has_pcie_cap = false;
                let status = ptr::read_volatile((cfg.wrapping_add(0x06)) as *const u16);
                if (status & 0x0010) != 0 {
                    let mut cap_off =
                        (ptr::read_volatile((cfg.wrapping_add(0x34)) as *const u8) & 0xFC) as u64;
                    let mut hops = 0u32;
                    while cap_off >= 0x40 && cap_off < 0xFC && hops < PCI_CAP_MAX_HOPS {
                        let cap_id = ptr::read_volatile((cfg.wrapping_add(cap_off)) as *const u8);
                        let next_off = (ptr::read_volatile(
                            (cfg.wrapping_add(cap_off.wrapping_add(1))) as *const u8,
                        ) & 0xFC) as u64;
                        let reg_val = if cap_id == PCI_CAP_MSI || cap_id == PCI_CAP_MSIX || cap_id == PCI_CAP_PCIE {
                            ptr::read_volatile((cfg.wrapping_add(cap_off.wrapping_add(2))) as *const u16)
                        } else {
                            0u16
                        };
                        let act = legacy_cap_quarantine_pure(cap_id, reg_val);
                        if act.need_write {
                            ptr::write_volatile(
                                (cfg.wrapping_add(cap_off.wrapping_add(2))) as *mut u16,
                                act.new_val,
                            );
                            if act.is_msi {
                                stats.msi_cleared = stats.msi_cleared.wrapping_add(1);
                            } else if act.is_msix {
                                stats.msix_cleared = stats.msix_cleared.wrapping_add(1);
                            }
                        }
                        if act.verify_mask != 0
                            && (ptr::read_volatile((cfg + cap_off + 2) as *const u16) & act.verify_mask) != 0
                        {
                            ready = false;
                        }
                        if act.is_pcie {
                            has_pcie_cap = true;
                            if selected {
                                if cap_off > 0xd4 {
                                    ready = false;
                                    break;
                                }
                                ready &= clear_checked(
                                    cfg + cap_off + 8,
                                    pcie_cap_devctl_mask_pure(endpoint),
                                    "devctl",
                                );
                                if pcie_cap_is_root_port_pure(reg_val, endpoint) {
                                    ready &= clear_checked(cfg + cap_off + 0x1c, 7, "rootctl");
                                }
                            }
                        }
                        if next_off == cap_off {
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

                // 3b) Walk PCIe Extended Capabilities (0x100..0xFFC, bounded <= 48 hops):
                //     Disable ATS (0x000F), PRI (0x0013), and PASID (0x001B) Enable bits, and count ACS (0x000D).
                if selected && !has_pcie_cap {
                    ready = false;
                }
                if has_pcie_cap {
                    let mut ext_off = 0x100u64;
                    let mut ext_hops = 0u32;
                    while ext_off >= 0x100
                        && ext_off <= 0xFF8
                        && (ext_off & 3) == 0
                        && ext_hops < PCI_CAP_MAX_HOPS
                    {
                        let ext_hdr = ptr::read_volatile((cfg.wrapping_add(ext_off)) as *const u32);
                        let info = decode_ext_cap_hdr_pure(ext_off, ext_hdr, ext_hops);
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
                                if info.ext_id == PCIE_EXT_ATS {
                                    stats.ats_cleared = stats.ats_cleared.wrapping_add(1);
                                } else if info.ext_id == PCIE_EXT_PRI {
                                    stats.pri_cleared = stats.pri_cleared.wrapping_add(1);
                                } else if info.ext_id == PCIE_EXT_PASID {
                                    stats.pasid_cleared = stats.pasid_cleared.wrapping_add(1);
                                }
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

                func = func.wrapping_add(1);
            }
            dev = dev.wrapping_add(1);
        }
        bus = bus.wrapping_add(1);
    }

    // Restore forwarding from the root down to the sole eligible endpoint.
    if let Some(n) = path_len {
        ready &= checked == n;
        if ready {
            for &cfg in path.iter().take(n).rev() {
                let cmd = (cfg + 4) as *mut u16;
                ptr::write_volatile(cmd, compute_nvme_forward_cmd(ptr::read_volatile(cmd)));
                let rb = ptr::read_volatile(cmd);
                log_str("NVME_PCI: cfg=");
                log_hex(cfg);
                log_str(" cmd=");
                log_hex(rb as u64);
                log_str("\n");
                if !command_matches(cfg, rb, 0x0107, 0x0006) {
                    ready = false;
                    break;
                }
            }
        }
        if !ready {
            for &cfg in path.iter().take(n) {
                let cmd = (cfg + 4) as *mut u16;
                ptr::write_volatile(cmd, ptr::read_volatile(cmd) & !4);
                if ptr::read_volatile(cmd) & 4 != 0 {
                    fatal_halt("FATAL: bus master quarantine\n");
                }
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
unsafe fn clear_checked(addr: u64, mask: u16, label: &str) -> bool {
    let p = addr as *mut u16;
    ptr::write_volatile(p, apply_clear_mask_u16(ptr::read_volatile(p), mask));
    let rb = ptr::read_volatile(p);
    log_str("NVME_CTL: ");
    log_str(label);
    log_str("=");
    log_hex(rb as u64);
    log_str("\n");
    rb & mask == 0
}

// Walk unique immediate parents. Overlapping forwarding ranges alone
// do not prove that a bridge is an ancestor of this endpoint.
#[inline(never)]
unsafe fn parents(ecam: u64, d: crate::nvme::Device, path: &mut [u64; 32]) -> Option<usize> {
    path[0] = d.cfg;
    let target = d.id.bus();
    let mut child = target;
    let mut len = 1;
    while child != 0 {
        if len == path.len() {
            return None;
        }
        let mut parent = None;
        for bus in 0..child {
            for df in 0..256u64 {
                let cfg = ecam + ((bus as u64) << 20) + (df << 12);
                let vid = ptr::read_volatile(cfg as *const u16);
                let hdr = ptr::read_volatile((cfg + 14) as *const u8);
                let cls = ptr::read_volatile((cfg + 10) as *const u16);
                if vid == 0xffff || hdr & 127 != 1 || cls != 0x0604 {
                    continue;
                }
                let buses = ptr::read_volatile((cfg + 0x18) as *const u32);
                if ((buses >> 8) & 0xFF) as u8 != child {
                    continue;
                }
                if !verify_bridge_parent_pure(vid, hdr, cls, buses, bus, child, target)
                    || parent.is_some()
                {
                    return None;
                }
                parent = Some((cfg, bus));
            }
        }
        let (cfg, bus) = parent?;
        path[len] = cfg;
        len += 1;
        child = bus;
    }
    Some(len)
}
