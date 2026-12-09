//! Layer 1 HAL — 256-bus PCIe BME/MSI/MSI-X/NVMe quiesce + post-seal 256 MiB ECAM unmap.

use core::ptr;

use cap_pt::PtPool;
use ptable::{encode_leaf_4k, pd_index, pdpt_index, MemType, PageRights, ECAM_SIZE_256M, PAGE_SIZE_2M, PAGE_SIZE_4K};
use vtd::dmar_bus0_scope_contains;

use crate::cpu::{cpu_pause, fatal_halt, rdtsc, read_cr3, write_cr3, IS_HYPERVISOR_GLOBAL};
use crate::kpti::PageTable;
use crate::paging::{set_4k_pte_and_invlpg, split_range_to_4k, LOW_GIB_COUNT, PD_LOW};
use crate::uefi::{is_uefi_mmio_safe_range, AcpiInfo, PeLayout};

#[inline(always)]
fn ranges_overlap(a0: u64, a1: u64, b0: u64, b1: u64) -> bool {
    a0 < b1 && b0 < a1
}

/// Validates an NVMe controller BAR0 register value fail-closed BEFORE mapping/writing UC MMIO:
/// - Memory BAR (`bar0_lo & 1 == 0`) with valid type `0` (32-bit) or `2` (64-bit)
/// - 4 KiB aligned (`raw_bar & 0xFFF == 0`), `>= 1 MiB` (excludes ISA/VGA/BIOS/null hole)
/// - 16 KiB NVMe MMIO window `[raw_bar, raw_bar + 0x4000)` does not overflow and fits `< LOW_GIB_COUNT GiB`
/// - Strictly disjoint from PE image, GOP framebuffer, LAPIC, IOAPIC, ECAM (256 MiB), and DMAR0/DMAR1
/// - Passes fail-closed UEFI memory-map check (unlisted MMIO hole or `EfiMemoryMappedIO` type 11 ONLY).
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
    if (bar0_lo & 1) != 0 {
        return None; // I/O space BAR, invalid for NVMe
    }
    let bar_type = (bar0_lo >> 1) & 3;
    let bar0_hi = match bar_type {
        0 => 0u32,
        2 => ptr::read_volatile((cfg.wrapping_add(0x14)) as *const u32),
        _ => return None, // Reserved PCI BAR type (1 or 3)
    };
    let raw_bar = ((bar0_hi as u64) << 32) | ((bar0_lo & !0xFu32) as u64);
    if (raw_bar & 0xFFF) != 0 || raw_bar < 0x10_0000 {
        return None;
    }
    const NVME_MMIO_MIN_WINDOW: u64 = 0x4000;
    let bar_end = raw_bar.checked_add(NVME_MMIO_MIN_WINDOW)?;
    let max_mapped = (LOW_GIB_COUNT as u64) << 30;
    if bar_end > max_mapped {
        return None;
    }
    if ranges_overlap(raw_bar, bar_end, pe.image_base, pe.image_end) {
        return None;
    }
    if fb_base != 0 && fb_size != 0 {
        let fb_end = fb_base.saturating_add(fb_size);
        if ranges_overlap(raw_bar, bar_end, fb_base, fb_end) {
            return None;
        }
    }
    if lapic_base != 0 {
        let la = lapic_base & !0xFFFu64;
        if ranges_overlap(raw_bar, bar_end, la, la.saturating_add(PAGE_SIZE_4K)) {
            return None;
        }
    }
    if acpi.ioapic_base != 0 {
        let ioa = acpi.ioapic_base & !0xFFFu64;
        if ranges_overlap(raw_bar, bar_end, ioa, ioa.saturating_add(PAGE_SIZE_4K)) {
            return None;
        }
    }
    if ecam_base != 0 {
        let ecam_end = ecam_base.saturating_add(ECAM_SIZE_256M);
        if ranges_overlap(raw_bar, bar_end, ecam_base, ecam_end) {
            return None;
        }
    }
    if acpi.dmar0_base != 0 {
        let d0 = acpi.dmar0_base & !0xFFFu64;
        if ranges_overlap(raw_bar, bar_end, d0, d0.saturating_add(PAGE_SIZE_4K)) {
            return None;
        }
    }
    if acpi.dmar1_base != 0 {
        let d1 = acpi.dmar1_base & !0xFFFu64;
        if ranges_overlap(raw_bar, bar_end, d1, d1.saturating_add(PAGE_SIZE_4K)) {
            return None;
        }
    }
    if !is_uefi_mmio_safe_range(raw_bar, NVME_MMIO_MIN_WINDOW) {
        return None;
    }
    Some(raw_bar)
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
) -> (u32, bool) {
    if ecam_base == 0 || ecam_base >= ((LOW_GIB_COUNT as u64) << 30) {
        if !is_hypervisor {
            fatal_halt("FATAL: early pre-VT-d BME pass missing mapped bare-metal ECAM\n");
        }
        return (0, false);
    }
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
                    if func == 0 {
                        break;
                    }
                    func = func.wrapping_add(1);
                    continue;
                }
                present_count = present_count.wrapping_add(1);
                let hdr_type = ptr::read_volatile((cfg.wrapping_add(0x0E)) as *const u8);
                let class_rev = ptr::read_volatile((cfg.wrapping_add(0x08)) as *const u32);
                let cls16 = (class_rev >> 16) & 0xFFFF;
                let in_dmar0_scope = dmar_bus0_scope_contains(
                    dmar0_bus0_scope_mask[0],
                    dmar0_bus0_scope_mask[1],
                    dmar0_bus0_scope_mask[2],
                    dmar0_bus0_scope_mask[3],
                    bus as u8,
                    dev as u8,
                    func as u8,
                );
                if !in_dmar0_scope || cls16 == 0x0604 {
                    all_covered_by_dmar0_scope = false;
                }
                let is_host_or_lpc = bus == 0
                    && ((dev == 0 && func == 0) || (dev == 0x1F && func == 0 && cls16 == 0x0601));
                let is_bare_metal_igpu = !is_hypervisor && bus == 0 && dev == 2 && func == 0;
                if !is_host_or_lpc && !is_bare_metal_igpu {
                    let cmd = ptr::read_volatile((cfg.wrapping_add(0x04)) as *const u16);
                    if (cmd & 0x0004) != 0 || (cmd & 0x0400) == 0 {
                        let new_cmd = (cmd & !0x0004u16) | 0x0400u16;
                        ptr::write_volatile((cfg.wrapping_add(0x04)) as *mut u16, new_cmd);
                        // Mandatory posted-write flush readback: guarantees config write reached endpoint
                        let rb = ptr::read_volatile((cfg.wrapping_add(0x04)) as *const u16);
                        if (rb & 0x0004) != 0 {
                            fatal_halt("FATAL: PCIe device refused early CMD.BME clear before VT-d seal\n");
                        }
                        if (cmd & 0x0004) != 0 {
                            cleared = cleared.wrapping_add(1);
                        }
                    }
                }
                if func == 0 && (hdr_type & 0x80) == 0 {
                    break;
                }
                func = func.wrapping_add(1);
            }
            dev = dev.wrapping_add(1);
        }
        bus = bus.wrapping_add(1);
    }
    (cleared, present_count > 0 && all_covered_by_dmar0_scope)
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

/// Full 256-bus PCIe seal: quiesces NVMe (`CC.EN=0`), clears `CMD.BME` and sets `INTX_DIS`
/// on all non-Host/LPC functions (preserving `CMD.MEM`/`CMD.IO`), disables MSI & MSI-X
/// across all capability lists, then unmaps the entire 256 MiB ECAM window (`P=0`) + TLB flush.
#[inline(never)]
pub(crate) unsafe fn seal_pci_and_unmap_ecam(
    ecam_base: u64,
    fb_gi: usize,
    fb_base: u64,
    fb_size: u64,
    lapic_base: u64,
    acpi: &AcpiInfo,
    pe: &PeLayout,
    pool: &mut PtPool,
) -> PciSealStats {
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
                    if func == 0 {
                        break;
                    }
                    func = func.wrapping_add(1);
                    continue;
                }
                stats.total_funcs = stats.total_funcs.wrapping_add(1);
                let hdr_type = ptr::read_volatile((cfg.wrapping_add(0x0E)) as *const u8);
                let class_rev = ptr::read_volatile((cfg.wrapping_add(0x08)) as *const u32);
                let cls16 = (class_rev >> 16) & 0xFFFF;
                let prog_if = (class_rev >> 8) & 0xFF;
                let cmd = ptr::read_volatile((cfg.wrapping_add(0x04)) as *const u16);

                // 1) NVMe controller quiesce (class 0x0108, prog_if 0x02): validate BAR0 fail-closed
                //    against UEFI memory map & reserved windows before clearing CC.EN -> poll CSTS.RDY==0.
                if cls16 == 0x0108 && prog_if == 0x02 && (cmd & 0x0002) != 0 {
                    if let Some(nvme_bar) = validate_nvme_bar0(cfg, fb_base, fb_size, lapic_base, ecam_base, acpi, pe) {
                        if split_range_to_4k(
                            nvme_bar,
                            PAGE_SIZE_4K,
                            fb_gi,
                            fb_base,
                            fb_size,
                            lapic_base,
                            acpi.ioapic_base,
                            acpi.ecam_base,
                            acpi.dmar0_base,
                            acpi.dmar1_base,
                            pe,
                            pool,
                        ) {
                            if let Some(uc_pte) = encode_leaf_4k(nvme_bar, PageRights::ReadWrite, MemType::Uc) {
                                set_4k_pte_and_invlpg(nvme_bar, uc_pte);
                                let cap_lo = ptr::read_volatile((nvme_bar.wrapping_add(0x00)) as *const u32);
                                let to_units = ((cap_lo >> 24) & 0xFF) as u64;
                                // NEON-4: Calibrate bounded wait from NVMe CAP.TO (500ms units, clamped 1..=6 -> ~0.5s..3s @ ~3GHz)
                                let to_clamped = if to_units == 0 { 1 } else if to_units > 6 { 6 } else { to_units };
                                let max_tsc = to_clamped.wrapping_mul(1_500_000_000u64);
                                let cc = ptr::read_volatile((nvme_bar.wrapping_add(0x14)) as *const u32);
                                if (cc & 1) != 0 {
                                    ptr::write_volatile((nvme_bar.wrapping_add(0x14)) as *mut u32, cc & !1u32);
                                    let t0 = rdtsc();
                                    let mut ready_cleared = false;
                                    while rdtsc().wrapping_sub(t0) < max_tsc {
                                        let csts = ptr::read_volatile((nvme_bar.wrapping_add(0x1C)) as *const u32);
                                        if (csts & 1) == 0 {
                                            ready_cleared = true;
                                            break;
                                        }
                                        cpu_pause();
                                    }
                                    if ready_cleared {
                                        stats.nvme_quiesced = stats.nvme_quiesced.wrapping_add(1);
                                    }
                                }
                                // Post-quiesce: unmap NVMe BAR0 page (P=0)
                                set_4k_pte_and_invlpg(nvme_bar, 0);
                            }
                        }
                    }
                }

                // 2) NEON-4: Pin Host/LPC exemption strictly to Bus 0 ({00:00.0} / {00:1F.0}),
                //    and unconditionally set INTX_DIS (bit 10) while clearing CMD.BME (bit 2).
                let is_host_or_lpc = bus == 0
                    && ((dev == 0 && func == 0) || (dev == 0x1F && func == 0 && cls16 == 0x0601));
                if !is_host_or_lpc {
                    let had_bme = (cmd & 0x0004) != 0;
                    let need_intx_dis = (cmd & 0x0400) == 0;
                    if had_bme || need_intx_dis {
                        let new_cmd = (cmd & !0x0004u16) | 0x0400u16;
                        ptr::write_volatile((cfg.wrapping_add(0x04)) as *mut u16, new_cmd);
                        if had_bme {
                            stats.bme_cleared = stats.bme_cleared.wrapping_add(1);
                        }
                    }
                }

                // 3) Walk PCI Capability List (bounded <= 48 hops): disable MSI (0x05) & MSI-X (0x11)
                //    and detect PCIe Capability (0x10) for Extended Capability hygiene.
                let mut has_pcie_cap = false;
                let status = ptr::read_volatile((cfg.wrapping_add(0x06)) as *const u16);
                if (status & 0x0010) != 0 {
                    let mut cap_off = (ptr::read_volatile((cfg.wrapping_add(0x34)) as *const u8) & 0xFC) as u64;
                    let mut hops = 0u32;
                    while cap_off >= 0x40 && cap_off < 0xFC && hops < 48 {
                        let cap_id = ptr::read_volatile((cfg.wrapping_add(cap_off)) as *const u8);
                        let next_off = (ptr::read_volatile((cfg.wrapping_add(cap_off.wrapping_add(1))) as *const u8) & 0xFC) as u64;
                        if cap_id == 0x05 {
                            let mc = ptr::read_volatile((cfg.wrapping_add(cap_off.wrapping_add(2))) as *const u16);
                            if (mc & 0x0001) != 0 {
                                ptr::write_volatile((cfg.wrapping_add(cap_off.wrapping_add(2))) as *mut u16, mc & !0x0001u16);
                                stats.msi_cleared = stats.msi_cleared.wrapping_add(1);
                            }
                        } else if cap_id == 0x11 {
                            let mc = ptr::read_volatile((cfg.wrapping_add(cap_off.wrapping_add(2))) as *const u16);
                            if (mc & 0x8000) != 0 {
                                ptr::write_volatile(
                                    (cfg.wrapping_add(cap_off.wrapping_add(2))) as *mut u16,
                                    (mc & !0x8000u16) | 0x4000u16,
                                );
                                stats.msix_cleared = stats.msix_cleared.wrapping_add(1);
                            }
                        } else if cap_id == 0x10 {
                            has_pcie_cap = true;
                        }
                        if next_off == cap_off {
                            break;
                        }
                        cap_off = next_off;
                        hops = hops.wrapping_add(1);
                    }
                }

                // 3b) Walk PCIe Extended Capabilities (0x100..0xFFC, bounded <= 48 hops):
                //     Disable ATS (0x000F), PRI (0x0013), and PASID (0x001B) Enable bits, and count ACS (0x000D).
                if has_pcie_cap {
                    let mut ext_off = 0x100u64;
                    let mut ext_hops = 0u32;
                    while ext_off >= 0x100 && ext_off <= 0xFF8 && (ext_off & 3) == 0 && ext_hops < 48 {
                        let ext_hdr = ptr::read_volatile((cfg.wrapping_add(ext_off)) as *const u32);
                        if ext_hdr == 0 || ext_hdr == 0xFFFF_FFFF {
                            break;
                        }
                        let ext_id = (ext_hdr & 0xFFFF) as u16;
                        let next_ext = ((ext_hdr >> 20) & 0xFFC) as u64;
                        if ext_id == 0x000D {
                            stats.acs_caps = stats.acs_caps.wrapping_add(1);
                        } else if ext_id == 0x000F {
                            // ATS Control (+0x06) bit 15 = Enable
                            let ctrl = ptr::read_volatile((cfg.wrapping_add(ext_off.wrapping_add(6))) as *const u16);
                            if (ctrl & 0x8000) != 0 {
                                ptr::write_volatile((cfg.wrapping_add(ext_off.wrapping_add(6))) as *mut u16, ctrl & !0x8000u16);
                                stats.ats_cleared = stats.ats_cleared.wrapping_add(1);
                            }
                        } else if ext_id == 0x0013 {
                            // PRI Control (+0x04) bit 0 = Enable
                            let ctrl = ptr::read_volatile((cfg.wrapping_add(ext_off.wrapping_add(4))) as *const u16);
                            if (ctrl & 0x0001) != 0 {
                                ptr::write_volatile((cfg.wrapping_add(ext_off.wrapping_add(4))) as *mut u16, ctrl & !0x0001u16);
                                stats.pri_cleared = stats.pri_cleared.wrapping_add(1);
                            }
                        } else if ext_id == 0x001B {
                            // PASID Control (+0x06) bit 0 = PASID Enable
                            let ctrl = ptr::read_volatile((cfg.wrapping_add(ext_off.wrapping_add(6))) as *const u16);
                            if (ctrl & 0x0001) != 0 {
                                ptr::write_volatile((cfg.wrapping_add(ext_off.wrapping_add(6))) as *mut u16, ctrl & !0x0001u16);
                                stats.pasid_cleared = stats.pasid_cleared.wrapping_add(1);
                            }
                        }
                        if next_ext == 0 || next_ext == ext_off {
                            break;
                        }
                        ext_off = next_ext;
                        ext_hops = ext_hops.wrapping_add(1);
                    }
                }

                if func == 0 && (hdr_type & 0x80) == 0 {
                    break;
                }
                func = func.wrapping_add(1);
            }
            dev = dev.wrapping_add(1);
        }
        bus = bus.wrapping_add(1);
    }

    // 4) Post-Seal ECAM Unmap: clear all 128 2 MiB PDEs covering [ecam_base, ecam_base + 256 MiB)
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
