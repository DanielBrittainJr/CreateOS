//! Layer 1 HAL — 256-bus PCIe BME/MSI/MSI-X/NVMe quiesce + post-seal 256 MiB ECAM unmap.

use core::ptr;

use cap_pt::PtPool;
use ptable::{encode_leaf_4k, pd_index, pdpt_index, MemType, PageRights, ECAM_SIZE_256M, PAGE_SIZE_2M, PAGE_SIZE_4K};

use crate::cpu::{cpu_pause, fatal_halt, read_cr3, write_cr3, IS_HYPERVISOR_GLOBAL};
use crate::kpti::PageTable;
use crate::paging::{set_4k_pte_and_invlpg, split_range_to_4k, LOW_GIB_COUNT, PD_LOW};
use crate::uefi::{AcpiInfo, PeLayout};

#[derive(Copy, Clone)]
pub struct PciSealStats {
    pub total_funcs: u32,
    pub bme_cleared: u32,
    pub msi_cleared: u32,
    pub msix_cleared: u32,
    pub nvme_quiesced: u32,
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

                // 1) NVMe controller quiesce (class 0x0108, prog_if 0x02): clear CC.EN -> poll CSTS.RDY==0
                if cls16 == 0x0108 && prog_if == 0x02 && (cmd & 0x0002) != 0 {
                    let bar0_lo = ptr::read_volatile((cfg.wrapping_add(0x10)) as *const u32);
                    let is_64 = ((bar0_lo >> 1) & 3) == 2;
                    let bar0_hi = if is_64 {
                        ptr::read_volatile((cfg.wrapping_add(0x14)) as *const u32)
                    } else {
                        0
                    };
                    let nvme_bar = (((bar0_hi as u64) << 32) | ((bar0_lo & !0xFu32) as u64)) & !0xFFFu64;
                    if nvme_bar != 0 && nvme_bar < ((LOW_GIB_COUNT as u64) << 30) {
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
                                let cc = ptr::read_volatile((nvme_bar.wrapping_add(0x14)) as *const u32);
                                if (cc & 1) != 0 {
                                    ptr::write_volatile((nvme_bar.wrapping_add(0x14)) as *mut u32, cc & !1u32);
                                    let mut spins = 0u32;
                                    while spins < 500_000 {
                                        let csts = ptr::read_volatile((nvme_bar.wrapping_add(0x1C)) as *const u32);
                                        if (csts & 1) == 0 {
                                            break;
                                        }
                                        cpu_pause();
                                        spins = spins.wrapping_add(1);
                                    }
                                    stats.nvme_quiesced = stats.nvme_quiesced.wrapping_add(1);
                                }
                                // Post-quiesce: unmap NVMe BAR0 page (P=0)
                                set_4k_pte_and_invlpg(nvme_bar, 0);
                            }
                        }
                    }
                }

                // 2) Clear CMD.BME (bit 2) & disable legacy INTx (bit 10) on all devices
                //    except Host Bridge (0x0600) and LPC/eSPI Bridge (0x0601).
                let is_host_or_lpc = (bus == 0 && dev == 0 && func == 0) || cls16 == 0x0600 || cls16 == 0x0601;
                if !is_host_or_lpc && (cmd & 0x0004) != 0 {
                    let new_cmd = (cmd & !0x0004u16) | 0x0400u16;
                    ptr::write_volatile((cfg.wrapping_add(0x04)) as *mut u16, new_cmd);
                    stats.bme_cleared = stats.bme_cleared.wrapping_add(1);
                }

                // 3) Walk PCI Capability List (bounded <= 48 hops): disable MSI (0x05) & MSI-X (0x11)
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
                        }
                        if next_off == cap_off {
                            break;
                        }
                        cap_off = next_off;
                        hops = hops.wrapping_add(1);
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
