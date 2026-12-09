//! Layer 1 HAL — UEFI boot-services handoff, ACPI/DMAR/MCFG/MADT parsing, and PE W^X layout.
//!
//! Consumes raw UEFI handles exactly once (`UefiBoot -> ExitedBoot`) with `IF=0` on exit.

use core::arch::asm;
use core::ffi::c_void;
use core::mem::offset_of;
use core::ptr;
use core::sync::atomic::{AtomicBool, Ordering};

use ptable::PageRights;

use crate::cpu::{fatal_halt, probe_cpu_features};
use crate::types::{BootInfo, ExitedBoot, GopInfo, PhysAddr, UefiBoot};

static mut MMAP_BUF: [u8; 65536] = [0u8; 65536];
static mut MMAP_SIZE_SAVED: usize = 0;
static mut MMAP_DESC_SIZE_SAVED: usize = 0;
static BOOT_ACQUIRED: AtomicBool = AtomicBool::new(false);

#[repr(C)]
struct UefiMemoryDescriptor {
    ty: u32,
    _pad: u32,
    phys_start: u64,
    virt_start: u64,
    num_pages: u64,
    attr: u64,
}

const _: () = assert!(core::mem::size_of::<UefiMemoryDescriptor>() == 40);

/// Fail-closed UEFI memory-map check for PCIe BAR MMIO ranges `[start, start + size)`.
/// Allows ONLY ranges that overlap zero UEFI descriptors (unlisted PCI MMIO hole) or strictly
/// `EfiMemoryMappedIO` (type 11). Rejects `EfiReservedMemoryType` (type 0 — SMRAM/TSEG/stolen RAM)
/// and ALL RAM, ACPI, runtime, and firmware descriptor types.
#[inline(never)]
pub(crate) unsafe fn is_uefi_mmio_safe_range(start: u64, size: u64) -> bool {
    if size == 0 {
        return false;
    }
    let end = match start.checked_add(size) {
        Some(v) => v,
        None => return false,
    };
    let map_size = ptr::read_volatile(ptr::addr_of!(MMAP_SIZE_SAVED));
    let desc_size = ptr::read_volatile(ptr::addr_of!(MMAP_DESC_SIZE_SAVED));
    let min_desc = core::mem::size_of::<UefiMemoryDescriptor>();
    if map_size == 0 || map_size > 65536 || desc_size < min_desc || desc_size > map_size {
        return false;
    }
    let base = ptr::addr_of!(MMAP_BUF) as *const u8;
    let mut off = 0usize;
    while let Some(next_off) = off.checked_add(desc_size) {
        if next_off > map_size {
            break;
        }
        let d = ptr::read_unaligned(base.add(off) as *const UefiMemoryDescriptor);
        let d_bytes = match d.num_pages.checked_mul(4096) {
            Some(v) => v,
            None => return false,
        };
        if d_bytes != 0 {
            let d_end = match d.phys_start.checked_add(d_bytes) {
                Some(v) => v,
                None => return false,
            };
            if start < d_end && d.phys_start < end {
                // Only EfiMemoryMappedIO (11) is permitted for a PCIe MMIO BAR overlap.
                if d.ty != 11 {
                    return false;
                }
            }
        }
        off = next_off;
    }
    true
}

/// Fail-closed UEFI memory-map check for ACPI DMAR iGPU RMRR ranges `[start, end)` (NEON-3).
/// Requires `[start, end)` to be 100% covered by `EfiReservedMemoryType` (type 0) with zero gaps
/// and zero overlap with any non-reserved memory descriptor (`EfiConventionalMemory`, etc.).
#[inline(never)]
pub(crate) unsafe fn is_uefi_reserved_range(start: u64, end: u64) -> bool {
    if end <= start {
        return false;
    }
    let map_size = ptr::read_volatile(ptr::addr_of!(MMAP_SIZE_SAVED));
    let desc_size = ptr::read_volatile(ptr::addr_of!(MMAP_DESC_SIZE_SAVED));
    let min_desc = core::mem::size_of::<UefiMemoryDescriptor>();
    if map_size == 0 || map_size > 65536 || desc_size < min_desc || desc_size > map_size {
        return false;
    }
    let base = ptr::addr_of!(MMAP_BUF) as *const u8;
    // Pass 1 (NEON-10): validate all descriptor arithmetic and reject ANY overlapping non-reserved descriptor.
    let mut off = 0usize;
    while let Some(next_off) = off.checked_add(desc_size) {
        if next_off > map_size {
            break;
        }
        let d = ptr::read_unaligned(base.add(off) as *const UefiMemoryDescriptor);
        let d_bytes = match d.num_pages.checked_mul(4096) {
            Some(v) => v,
            None => return false,
        };
        if d_bytes != 0 {
            let d_end = match d.phys_start.checked_add(d_bytes) {
                Some(v) => v,
                None => return false,
            };
            if start < d_end && d.phys_start < end && d.ty != 0 {
                return false;
            }
        }
        off = next_off;
    }
    // Pass 2 (NEON-10): monotonic cursor from `start` to `end` — immune to duplicate/overlapping descriptors.
    let mut cur = start;
    while cur < end {
        let mut best = cur;
        let mut scan = 0usize;
        while let Some(next_scan) = scan.checked_add(desc_size) {
            if next_scan > map_size {
                break;
            }
            let d = ptr::read_unaligned(base.add(scan) as *const UefiMemoryDescriptor);
            if d.ty == 0 && d.num_pages != 0 {
                if let Some(d_bytes) = d.num_pages.checked_mul(4096) {
                    if let Some(d_end) = d.phys_start.checked_add(d_bytes) {
                        if d.phys_start <= cur && d_end > cur {
                            let reach = if d_end < end { d_end } else { end };
                            if reach > best {
                                best = reach;
                            }
                        }
                    }
                }
            }
            scan = next_scan;
        }
        if best <= cur {
            return false;
        }
        cur = best;
    }
    cur == end
}

/// Called ONLY ONCE from the tiny UEFI entry stub in `kernel/src/main.rs`.
pub unsafe fn acquire_boot(image_handle: *mut c_void, st_raw: *mut c_void) -> UefiBoot {
    if BOOT_ACQUIRED.swap(true, Ordering::SeqCst) {
        fatal_halt("FATAL: acquire_boot() called more than once\n");
    }
    UefiBoot::from_raw(image_handle, st_raw)
}

pub(crate) unsafe fn collect_and_exit_boot(
    image_handle: *mut c_void,
    st_raw: *mut c_void,
) -> ExitedBoot {
    let st = &*(st_raw as *const SystemTable);
    let bs = &*st.boot_services;
    let _ = (bs.set_watchdog_timer)(0, 0, 0, ptr::null());

    let mut loaded_raw: *mut c_void = ptr::null_mut();
    let mut image_base = 0u64;
    let mut image_size = 0u64;
    if (bs.handle_protocol)(image_handle, &LOADED_IMAGE_GUID, &mut loaded_raw) == 0
        && !loaded_raw.is_null()
    {
        let li = &*(loaded_raw as *const LoadedImage);
        image_base = li.image_base as u64;
        image_size = li.image_size;
    }

    let mut gop_raw: *mut c_void = ptr::null_mut();
    let mut fb_base = 0u64;
    let mut fb_size = 0u64;
    let mut h_res = 0u32;
    let mut v_res = 0u32;
    let mut ppsl = 0u32;
    if (bs.locate_protocol)(&GOP_GUID, ptr::null_mut(), &mut gop_raw) == 0 && !gop_raw.is_null() {
        let gop = &*(gop_raw as *const Gop);
        let mode = &*gop.mode;
        let info = &*mode.info;
        fb_base = mode.fb_base;
        fb_size = mode.fb_size as u64;
        h_res = info.h_res;
        v_res = info.v_res;
        ppsl = info.ppsl;
    }

    let acpi = find_acpi_info(st);
    let features = probe_cpu_features();

    let pe_layout = match parse_pe_layout(image_base, image_size) {
        Some(l) => l,
        None => fatal_halt("FATAL: PE layout parse failed or W+X section detected\n"),
    };

    let mut exited = false;
    let mut attempt = 0usize;
    while attempt < 4 {
        let mut map_size = 65536usize;
        let mut map_key = 0usize;
        let mut desc_size = 0usize;
        let mut desc_ver = 0u32;
        let gst = (bs.get_memory_map)(
            &mut map_size,
            ptr::addr_of_mut!(MMAP_BUF) as *mut u8,
            &mut map_key,
            &mut desc_size,
            &mut desc_ver,
        );
        if gst == 0 && (bs.exit_boot_services)(image_handle, map_key) == 0 {
            ptr::write_volatile(ptr::addr_of_mut!(MMAP_SIZE_SAVED), map_size);
            ptr::write_volatile(ptr::addr_of_mut!(MMAP_DESC_SIZE_SAVED), desc_size);
            exited = true;
            break;
        }
        attempt = attempt.wrapping_add(1);
    }
    if !exited {
        fatal_halt("FATAL: ExitBootServices failed\n");
    }
    asm!("cli", options(nomem, nostack));

    let boot_info = BootInfo {
        image_base: PhysAddr::new(image_base),
        image_size,
        gop: GopInfo {
            fb_base: PhysAddr::new(fb_base),
            fb_size,
            h_res,
            v_res,
            ppsl,
        },
        ecam_base: PhysAddr::new(acpi.ecam_base),
        dmar0_base: PhysAddr::new(acpi.dmar0_base),
        dmar1_base: PhysAddr::new(acpi.dmar1_base),
        pe_sections: pe_layout.count as u64,
        features,
    };

    ExitedBoot::new(boot_info, acpi, pe_layout)
}

#[repr(C)]
#[derive(Copy, Clone)]
struct Guid {
    d1: u32,
    d2: u16,
    d3: u16,
    d4: [u8; 8],
}

unsafe fn guid_eq(a: &Guid, b: &Guid) -> bool {
    if a.d1 != b.d1 || a.d2 != b.d2 || a.d3 != b.d3 {
        return false;
    }
    let mut i = 0usize;
    while i < 8 {
        if *a.d4.as_ptr().add(i) != *b.d4.as_ptr().add(i) {
            return false;
        }
        i = i.wrapping_add(1);
    }
    true
}

const GOP_GUID: Guid = Guid {
    d1: 0x9042a9de,
    d2: 0x23dc,
    d3: 0x4a38,
    d4: [0x96, 0xfb, 0x7a, 0xde, 0xd0, 0x80, 0x51, 0x6a],
};
const ACPI_20_GUID: Guid = Guid {
    d1: 0x8868e871,
    d2: 0xe4f1,
    d3: 0x11d3,
    d4: [0xbc, 0x22, 0x00, 0x80, 0xc7, 0x3c, 0x88, 0x81],
};
const LOADED_IMAGE_GUID: Guid = Guid {
    d1: 0x5b1b31a1,
    d2: 0x9562,
    d3: 0x11d2,
    d4: [0x8e, 0x3f, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b],
};

#[repr(C)]
struct TableHeader {
    signature: u64,
    revision: u32,
    header_size: u32,
    crc32: u32,
    reserved: u32,
}

#[repr(C)]
struct ConfigurationTable {
    vendor_guid: Guid,
    vendor_table: *const c_void,
}

#[repr(C)]
struct BootServices {
    hdr: TableHeader,
    _f0_3: [*const c_void; 4],
    get_memory_map: extern "efiapi" fn(*mut usize, *mut u8, *mut usize, *mut usize, *mut u32) -> usize,
    _f5_15: [*const c_void; 11],
    handle_protocol: extern "efiapi" fn(*mut c_void, *const Guid, *mut *mut c_void) -> usize,
    _f17_25: [*const c_void; 9],
    exit_boot_services: extern "efiapi" fn(*mut c_void, usize) -> usize,
    _f27_28: [*const c_void; 2],
    set_watchdog_timer: extern "efiapi" fn(usize, u64, usize, *const u16) -> usize,
    _f30_36: [*const c_void; 7],
    locate_protocol: extern "efiapi" fn(*const Guid, *mut c_void, *mut *mut c_void) -> usize,
}

#[repr(C)]
struct LoadedImage {
    revision: u32,
    _pad0: u32,
    parent_handle: *mut c_void,
    system_table: *const SystemTable,
    device_handle: *mut c_void,
    file_path: *const c_void,
    reserved: *mut c_void,
    load_options_size: u32,
    _pad1: u32,
    load_options: *mut c_void,
    image_base: *mut c_void,
    image_size: u64,
}

#[repr(C)]
pub(crate) struct SystemTable {
    hdr: TableHeader,
    _fw_vendor: *const u16,
    _fw_rev: u32,
    _pad: u32,
    _con_in_h: *mut c_void,
    _con_in: *mut c_void,
    _con_out_h: *mut c_void,
    _con_out: *mut c_void,
    _std_err_h: *mut c_void,
    _std_err: *mut c_void,
    _rt: *const c_void,
    boot_services: *const BootServices,
    number_of_table_entries: usize,
    configuration_table: *const ConfigurationTable,
}

const _: () = assert!(offset_of!(SystemTable, boot_services) == 96);
const _: () = assert!(offset_of!(BootServices, get_memory_map) == 24 + 4 * 8);
const _: () = assert!(offset_of!(BootServices, handle_protocol) == 24 + 16 * 8);
const _: () = assert!(offset_of!(BootServices, exit_boot_services) == 24 + 26 * 8);
const _: () = assert!(offset_of!(BootServices, set_watchdog_timer) == 24 + 29 * 8);
const _: () = assert!(offset_of!(BootServices, locate_protocol) == 24 + 37 * 8);
const _: () = assert!(offset_of!(LoadedImage, image_base) == 64);
const _: () = assert!(offset_of!(LoadedImage, image_size) == 72);

#[repr(C)]
struct GopModeInfo {
    version: u32,
    h_res: u32,
    v_res: u32,
    pixel_format: u32,
    _mask: [u32; 4],
    ppsl: u32,
}

#[repr(C)]
struct GopMode {
    max_mode: u32,
    mode: u32,
    info: *const GopModeInfo,
    size_of_info: usize,
    fb_base: u64,
    fb_size: usize,
}

#[repr(C)]
struct Gop {
    _q: *const c_void,
    _s: *const c_void,
    _b: *const c_void,
    mode: *const GopMode,
}

unsafe fn r_u8(p: *const u8, off: usize) -> u8 {
    ptr::read_unaligned(p.add(off))
}
unsafe fn r_u16(p: *const u8, off: usize) -> u16 {
    ptr::read_unaligned(p.add(off) as *const u16)
}
unsafe fn r_u32(p: *const u8, off: usize) -> u32 {
    ptr::read_unaligned(p.add(off) as *const u32)
}
unsafe fn r_u64(p: *const u8, off: usize) -> u64 {
    ptr::read_unaligned(p.add(off) as *const u64)
}

pub(crate) struct AcpiInfo {
    pub(crate) ioapic_base: u64,
    pub(crate) ecam_base: u64,
    pub(crate) ecam_end_bus: u8,
    pub(crate) dmar0_base: u64,
    pub(crate) dmar1_base: u64,
    pub(crate) dmar0_incl_all: bool,
    pub(crate) dmar1_incl_all: bool,
    pub(crate) dmar0_igpu_only_scope: bool,
    pub(crate) dmar1_igpu_only_scope: bool,
    pub(crate) dmar_total_drhds: u32,
    pub(crate) has_pcat_pic: bool,
    pub(crate) has_dmar: bool,
    pub(crate) has_mcfg: bool,
    pub(crate) igpu_rmrr_base: [u64; 4],
    pub(crate) igpu_rmrr_limit: [u64; 4],
    pub(crate) igpu_rmrr_count: usize,
}

#[inline(never)]
pub(crate) unsafe fn find_acpi_info(st: &SystemTable) -> AcpiInfo {
    let mut info = AcpiInfo {
        ioapic_base: 0,
        ecam_base: 0,
        ecam_end_bus: 255,
        dmar0_base: 0,
        dmar1_base: 0,
        dmar0_incl_all: false,
        dmar1_incl_all: false,
        dmar0_igpu_only_scope: false,
        dmar1_igpu_only_scope: false,
        dmar_total_drhds: 0,
        has_pcat_pic: true,
        has_dmar: false,
        has_mcfg: false,
        igpu_rmrr_base: [0; 4],
        igpu_rmrr_limit: [0; 4],
        igpu_rmrr_count: 0,
    };
    let mut rsdp: *const u8 = ptr::null();
    let mut i = 0usize;
    while i < st.number_of_table_entries {
        let e = &*st.configuration_table.add(i);
        if guid_eq(&e.vendor_guid, &ACPI_20_GUID) {
            rsdp = e.vendor_table as *const u8;
            break;
        }
        i = i.wrapping_add(1);
    }
    if rsdp.is_null() {
        return info;
    }
    // NEON-3: Verify ACPI RSDP v1 (20B) + v2 (36B) and XSDT checksums before trusting pointers!
    let acpi_checksum_ok = |ptr_base: *const u8, byte_len: usize| -> bool {
        let mut sum: u8 = 0;
        let mut ci = 0usize;
        while ci < byte_len {
            sum = sum.wrapping_add(r_u8(ptr_base, ci));
            ci = ci.wrapping_add(1);
        }
        sum == 0
    };
    if !acpi_checksum_ok(rsdp, 20) {
        fatal_halt("FATAL: ACPI RSDP v1 checksum invalid\n");
    }
    let rsdp_rev = r_u8(rsdp, 15);
    if rsdp_rev >= 2 {
        let rsdp_len = r_u32(rsdp, 20) as usize;
        if rsdp_len < 36 || rsdp_len > 256 || !acpi_checksum_ok(rsdp, rsdp_len) {
            fatal_halt("FATAL: ACPI RSDP v2 checksum/length invalid\n");
        }
    }
    let xsdt_addr = r_u64(rsdp, 24);
    if xsdt_addr == 0 {
        return info;
    }
    let xsdt = xsdt_addr as *const u8;
    let len = r_u32(xsdt, 4) as usize;
    if len < 36 || len > 65536 || !acpi_checksum_ok(xsdt, len) {
        fatal_halt("FATAL: ACPI XSDT checksum/length invalid\n");
    }
    let cnt = len.wrapping_sub(36) >> 3;
    let mut idx = 0usize;
    while idx < cnt {
        let taddr = r_u64(xsdt, 36usize.wrapping_add(idx << 3));
        idx = idx.wrapping_add(1);
        if taddr == 0 {
            continue;
        }
        let tbl = taddr as *const u8;
        let tlen = r_u32(tbl, 4) as usize;
        if tlen < 36 {
            continue;
        }
        let s0 = r_u8(tbl, 0);
        let s1 = r_u8(tbl, 1);
        let s2 = r_u8(tbl, 2);
        let s3 = r_u8(tbl, 3);
        if s0 == b'D' && s1 == b'M' && s2 == b'A' && s3 == b'R' {
            if tlen > 65536 || !acpi_checksum_ok(tbl, tlen) {
                fatal_halt("FATAL: ACPI DMAR table checksum invalid\n");
            }
            info.has_dmar = true;
            // Parse DMAR DRHD (type == 0) register bases starting at offset 48
            let mut off = 48usize;
            while off.wrapping_add(4) <= tlen {
                let stype = r_u16(tbl, off);
                let slen = r_u16(tbl, off.wrapping_add(2)) as usize;
                if slen < 4 || off.wrapping_add(slen) > tlen {
                    break;
                }
                if stype == 0 && slen >= 16 {
                    info.dmar_total_drhds = info.dmar_total_drhds.wrapping_add(1);
                    let dflags = r_u8(tbl, off.wrapping_add(4));
                    let reg_base = r_u64(tbl, off.wrapping_add(8));
                    // Check whether DRHD device scope is strictly a single PCI Endpoint at 00:02.0 (Intel iGPU).
                    let seg_num = r_u16(tbl, off.wrapping_add(6));
                    let is_igpu_only = (dflags & 1) == 0
                        && seg_num == 0
                        && slen == 24
                        && r_u8(tbl, off.wrapping_add(16)) == 1
                        && r_u8(tbl, off.wrapping_add(17)) == 8
                        && r_u8(tbl, off.wrapping_add(21)) == 0
                        && r_u8(tbl, off.wrapping_add(22)) == 2
                        && r_u8(tbl, off.wrapping_add(23)) == 0;
                    if info.dmar0_base == 0 {
                        info.dmar0_base = reg_base;
                        info.dmar0_incl_all = (dflags & 1) != 0;
                        info.dmar0_igpu_only_scope = is_igpu_only;
                    } else if info.dmar1_base == 0 {
                        info.dmar1_base = reg_base;
                        info.dmar1_incl_all = (dflags & 1) != 0;
                        info.dmar1_igpu_only_scope = is_igpu_only;
                    }
                } else if stype == 1 && slen >= 24 {
                    // ACPI DMAR RMRR (type 1): collect reserved memory ranges scoped to iGPU {00:02.0}
                    let seg_num = r_u16(tbl, off.wrapping_add(6));
                    let r_base = r_u64(tbl, off.wrapping_add(8));
                    let r_limit = r_u64(tbl, off.wrapping_add(16));
                    if seg_num == 0 && r_base <= r_limit {
                        let mut ds = off.wrapping_add(24);
                        let end = off.wrapping_add(slen);
                        let mut matches_igpu = false;
                        while ds.wrapping_add(8) <= end {
                            let dtype = r_u8(tbl, ds);
                            let dlen = r_u8(tbl, ds.wrapping_add(1)) as usize;
                            if dlen < 8 || ds.wrapping_add(dlen) > end {
                                break;
                            }
                            if dtype == 1
                                && dlen == 8
                                && r_u8(tbl, ds.wrapping_add(5)) == 0
                                && r_u8(tbl, ds.wrapping_add(6)) == 2
                                && r_u8(tbl, ds.wrapping_add(7)) == 0
                            {
                                matches_igpu = true;
                                break;
                            }
                            ds = ds.wrapping_add(dlen);
                        }
                        if matches_igpu {
                            let k = info.igpu_rmrr_count;
                            if k >= 4 {
                                fatal_halt("FATAL: ACPI DMAR declared >4 iGPU RMRR ranges\n");
                            }
                            *info.igpu_rmrr_base.as_mut_ptr().add(k) = r_base;
                            *info.igpu_rmrr_limit.as_mut_ptr().add(k) = r_limit;
                            info.igpu_rmrr_count = k.wrapping_add(1);
                        }
                    }
                }
                off = off.wrapping_add(slen);
            }
        } else if s0 == b'M' && s1 == b'C' && s2 == b'F' && s3 == b'G' {
            if tlen > 65536 || !acpi_checksum_ok(tbl, tlen) {
                fatal_halt("FATAL: ACPI MCFG table checksum invalid\n");
            }
            info.has_mcfg = true;
            let n_allocs = tlen.saturating_sub(44) / 16;
            if n_allocs > 1 {
                fatal_halt("FATAL: ACPI MCFG declared >1 PCIe ECAM segment; refusing unsealed segment\n");
            }
            if tlen >= 60 {
                info.ecam_base = r_u64(tbl, 44);
                info.ecam_end_bus = ptr::read_unaligned(tbl.add(55));
            }
        } else if s0 == b'A' && s1 == b'P' && s2 == b'I' && s3 == b'C' {
            if tlen > 65536 || !acpi_checksum_ok(tbl, tlen) {
                fatal_halt("FATAL: ACPI MADT table checksum invalid\n");
            }
            info.has_pcat_pic = (r_u32(tbl, 40) & 1) != 0;
            let mut off = 44usize;
            let mut ioapic_seen = 0usize;
            while off.wrapping_add(2) <= tlen {
                let et = r_u8(tbl, off);
                let el = r_u8(tbl, off.wrapping_add(1)) as usize;
                if el < 2 || off.wrapping_add(el) > tlen {
                    break;
                }
                if et == 1 && el >= 12 {
                    let base_addr = r_u32(tbl, off.wrapping_add(4)) as u64;
                    if ioapic_seen == 0 {
                        info.ioapic_base = base_addr;
                    } else if base_addr != info.ioapic_base {
                        fatal_halt("FATAL: ACPI MADT declared >1 IOAPIC; refusing unsealed secondary IOAPIC\n");
                    }
                    ioapic_seen = ioapic_seen.wrapping_add(1);
                }
                off = off.wrapping_add(el);
            }
        }
    }
    info
}


#[derive(Copy, Clone)]
pub(crate) struct PeSection {
    pub(crate) start: u64,
    pub(crate) end: u64,
    pub(crate) rights: PageRights,
}

const MAX_PE_SECTIONS: usize = 16;

pub(crate) struct PeLayout {
    pub(crate) image_base: u64,
    pub(crate) image_end: u64,
    pub(crate) sections: [PeSection; MAX_PE_SECTIONS],
    pub(crate) count: usize,
}

#[inline(never)]
pub(crate) unsafe fn parse_pe_layout(image_base: u64, image_size: u64) -> Option<PeLayout> {
    if image_base == 0 || (image_base & 0xFFF) != 0 || image_size < 0x1000 {
        return None;
    }
    let p = image_base as *const u8;
    if r_u16(p, 0) != 0x5A4D {
        return None; // Missing "MZ"
    }
    let pe_off = r_u32(p, 0x3C) as usize;
    if pe_off.wrapping_add(24) > image_size as usize {
        return None;
    }
    if r_u32(p, pe_off) != 0x0000_4550 {
        return None; // Missing "PE\0\0"
    }
    let num_sec = r_u16(p, pe_off.wrapping_add(6)) as usize;
    let opt_hdr_size = r_u16(p, pe_off.wrapping_add(20)) as usize;
    let sec_table_off = pe_off.wrapping_add(24).wrapping_add(opt_hdr_size);
    if num_sec == 0 || num_sec > MAX_PE_SECTIONS {
        return None;
    }

    let mut layout = PeLayout {
        image_base,
        image_end: (image_base.wrapping_add(image_size).wrapping_add(0xFFF)) & !0xFFFu64,
        sections: [PeSection {
            start: 0,
            end: 0,
            rights: PageRights::ReadOnly,
        }; MAX_PE_SECTIONS],
        count: 0,
    };

    let mut i = 0usize;
    while i < num_sec {
        let off = sec_table_off.wrapping_add(i.wrapping_mul(40));
        if off.wrapping_add(40) > image_size as usize {
            return None;
        }
        let virt_size = r_u32(p, off.wrapping_add(8)) as u64;
        let virt_addr = r_u32(p, off.wrapping_add(12)) as u64;
        let raw_size = r_u32(p, off.wrapping_add(16)) as u64;
        let chars = r_u32(p, off.wrapping_add(36));
        let span = if virt_size > raw_size { virt_size } else { raw_size };
        let raw_start = image_base.checked_add(virt_addr)?;
        let raw_end = raw_start.checked_add(span)?;
        let start = raw_start & !0xFFFu64;
        let end = raw_end.checked_add(0xFFF)? & !0xFFFu64;
        // NEON-8: Reject out-of-bounds or inverted PE sections and any page overlap between sections!
        if start < layout.image_base || end < start || end > layout.image_end {
            return None;
        }
        let mut prev_i = 0usize;
        while prev_i < layout.count {
            let prev = &*layout.sections.as_ptr().add(prev_i);
            if start < prev.end && prev.start < end {
                return None;
            }
            prev_i = prev_i.wrapping_add(1);
        }

        let is_exec = (chars & 0x2000_0000) != 0;
        let is_write = (chars & 0x8000_0000) != 0;
        if is_exec && is_write {
            return None; // Refuse any W+X PE section!
        }
        let rights = if is_exec {
            PageRights::ReadExec
        } else if is_write {
            PageRights::ReadWrite
        } else {
            PageRights::ReadOnly
        };

        *layout.sections.as_mut_ptr().add(layout.count) = PeSection { start, end, rights };
        layout.count = layout.count.wrapping_add(1);
        i = i.wrapping_add(1);
    }
    Some(layout)
}

pub(crate) unsafe fn pe_page_rights(layout: &PeLayout, phys_4k: u64) -> Option<PageRights> {
    if phys_4k < layout.image_base || phys_4k >= layout.image_end {
        return None;
    }
    let mut i = 0usize;
    while i < layout.count {
        let s = &*layout.sections.as_ptr().add(i);
        if phys_4k >= s.start && phys_4k < s.end {
            return Some(s.rights);
        }
        i = i.wrapping_add(1);
    }
    Some(PageRights::ReadOnly) // PE headers page
}
