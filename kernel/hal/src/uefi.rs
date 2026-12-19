//! Layer 1 HAL — UEFI boot-services handoff, ACPI/DMAR/MCFG/MADT parsing, and PE W^X layout.
//!
//! Consumes raw UEFI handles exactly once (`UefiBoot -> ExitedBoot`) with `IF=0` on exit.

use core::arch::asm;
use core::ffi::c_void;
use core::mem::offset_of;
use core::ptr;
use core::sync::atomic::{AtomicBool, Ordering};

use boot_parse_v2::{
    acpi_checksum_valid, parse_dmar_table_into,
    parse_madt_table, parse_mcfg_table, parse_pe32plus_layout_into, parse_tpm2_acpi_table,
    pe_page_rights_pure, validate_rsdp_v2, DmarParsed, PeLayoutParsed, PE_RIGHT_RO, PE_RIGHT_RW,
    PE_RIGHT_RX,
};
use ptable::PageRights;

use crate::cpu::{fatal_halt, probe_cpu_features};
use crate::types::{BootInfo, BootMode, ExitedBoot, GopInfo, PhysAddr, UefiBoot};

static mut MMAP_BUF: [u8; 65536] = [0u8; 65536];
static mut MMAP_SIZE_SAVED: usize = 0;
static mut MMAP_DESC_SIZE_SAVED: usize = 0;
static mut STEP12_CFG_STAGE: [u8; 64] = [0u8; 64];
static mut VAULT_BDF_HINT: u32 = 0;

pub(crate) fn vault_bdf_hint() -> Option<(u8, u8, u8)> {
    let v = unsafe { ptr::read_volatile(ptr::addr_of!(VAULT_BDF_HINT)) };
    if (v & 0x0100_0000) != 0 {
        Some((((v >> 16) & 0xFF) as u8, ((v >> 8) & 0xFF) as u8, (v & 0xFF) as u8))
    } else {
        None
    }
}

/// Reads optional untrusted 3-byte binary `\EFI\BOOT\vault_bdf.cfg` (`[bus, dev, func]`).
#[inline(never)]
unsafe fn read_vault_bdf_hint(root: *mut File) -> u32 {
    let f = open_esp_ascii(root, b"\\EFI\\BOOT\\vault_bdf.cfg");
    if f.is_null() {
        return 0;
    }
    let mut b = [0u8; 4];
    let mut n = 4usize;
    let ok = ((*f).read)(f, &mut n, b.as_mut_ptr()) == 0;
    let closed = ((*f).close)(f) == 0;
    if ok && closed && n == 3 && b[1] < 32 && b[2] < 8 {
        0x0100_0000u32 | ((b[0] as u32) << 16) | ((b[1] as u32) << 8) | (b[2] as u32)
    } else {
        0
    }
}
static BOOT_ACQUIRED: AtomicBool = AtomicBool::new(false);

// Snapshot once before ExitBootServices. Keep the optional bytes out of
// the BootInfo copied through each boot stage on the guarded stack.
static STEP12_CFG: crate::KCell<[u8; 64]> = crate::KCell::new();

pub(crate) fn step12_cfg() -> Option<[u8; 64]> {
    STEP12_CFG.with_outlined(|cfg| *cfg)
}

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
#[inline(always)]
unsafe fn read_mmap_desc(base: *const u8, off: usize) -> (u32, u64, u64) {
    let p = base.add(off);
    (
        ptr::read_unaligned(p as *const u32),
        ptr::read_unaligned(p.add(8) as *const u64),
        ptr::read_unaligned(p.add(24) as *const u64),
    )
}

#[inline(never)]
unsafe fn mmap_only_type(start: u64, end: u64, ty: u32, require_exact_end: bool) -> Option<(usize, usize)> {
    let map_size = ptr::read_volatile(ptr::addr_of!(MMAP_SIZE_SAVED));
    let desc_size = ptr::read_volatile(ptr::addr_of!(MMAP_DESC_SIZE_SAVED));
    if map_size == 0 || map_size > 65536 || desc_size < 40 || desc_size > map_size {
        return None;
    }
    let base = ptr::addr_of!(MMAP_BUF) as *const u8;
    let mut off = 0usize;
    while off.wrapping_add(desc_size) <= map_size {
        let (d_ty, d_start, d_pages) = read_mmap_desc(base, off);
        let d_end = hw_seal_v2::uefi_desc_end_checked_pure(d_start, d_pages)?;
        if d_pages != 0 && start < d_end && d_start < end && d_ty != ty {
            return None;
        }
        off = off.wrapping_add(desc_size);
    }
    if require_exact_end && off != map_size {
        return None;
    }
    Some((map_size, desc_size))
}

#[inline(never)]
pub(crate) unsafe fn is_uefi_mmio_safe_range(start: u64, size: u64) -> bool {
    if size == 0 {
        return false;
    }
    let Some(end) = start.checked_add(size) else {
        return false;
    };
    mmap_only_type(start, end, 11, false).is_some()
}

/// Fail-closed UEFI memory-map check for ACPI DMAR iGPU RMRR ranges `[start, end)` (NEON-3).
/// Requires `[start, end)` to be 100% covered by `EfiReservedMemoryType` (type 0) with zero gaps
/// and zero overlap with any non-reserved memory descriptor (`EfiConventionalMemory`, etc.).
#[inline(never)]
pub(crate) unsafe fn is_uefi_reserved_range(start: u64, end: u64) -> bool {
    covered_by(start, end, 0)
}

pub(crate) unsafe fn is_uefi_conventional_range(start: u64, end: u64) -> bool {
    covered_by(start, end, 7)
}

// Limit the descending search to RAM. Only covered_by can authorize a run.
#[inline(never)]
pub(crate) unsafe fn conventional_ceiling(limit: u64) -> u64 {
    let n = ptr::read_volatile(ptr::addr_of!(MMAP_SIZE_SAVED));
    let stride = ptr::read_volatile(ptr::addr_of!(MMAP_DESC_SIZE_SAVED));
    if n == 0 || n > 65536 || stride < 40 || stride > n {
        return 0;
    }
    let map = ptr::addr_of!(MMAP_BUF).cast::<u8>();
    let mut high = 0u64;
    let mut off = 0usize;
    while off.wrapping_add(stride) <= n {
        let (d_ty, d_start, d_pages) = read_mmap_desc(map, off);
        if d_ty == 7 && d_start < limit && d_pages != 0 {
            let Some(end) = hw_seal_v2::uefi_desc_end_checked_pure(d_start, d_pages) else {
                return 0;
            };
            high = high.max(end.min(limit));
        }
        off = off.wrapping_add(stride);
    }
    if off != n { 0 } else { high }
}

#[inline(never)]
unsafe fn covered_by(start: u64, end: u64, ty: u32) -> bool {
    if end <= start {
        return false;
    }
    let Some((map_size, desc_size)) = mmap_only_type(start, end, ty, true) else {
        return false;
    };
    let base = ptr::addr_of!(MMAP_BUF) as *const u8;
    let mut cur = start;
    while cur < end {
        let mut best = cur;
        let mut scan = 0usize;
        while scan < map_size {
            let (d_ty, d_start, d_pages) = read_mmap_desc(base, scan);
            if d_ty == ty && d_pages != 0 {
                if let Some(d_end) = hw_seal_v2::uefi_desc_end_checked_pure(d_start, d_pages) {
                    best = hw_seal_v2::uefi_cover_advance_pure(cur, end, best, d_start, d_end, d_ty, ty);
                }
            }
            scan = scan.wrapping_add(desc_size);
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

    let mut has_step12 = false;
    let mut boot_override = BootModeOverride::Auto;
    let mut loaded_raw: *mut c_void = ptr::null_mut();
    let mut image_base = 0u64;
    let mut image_size = 0u64;
    if (bs.handle_protocol)(image_handle, &LOADED_IMAGE_GUID, &mut loaded_raw) == 0
        && !loaded_raw.is_null()
    {
        let li = &*(loaded_raw as *const LoadedImage);
        image_base = li.image_base as u64;
        image_size = li.image_size;
        crate::cpu::log_str("UEFI_LOADED_DEVICE: ");
        crate::cpu::log_hex(li.device_handle as u64);
        crate::cpu::log_str("\n");
        let (ok, ov) = boot_cfg(bs, li);
        has_step12 = ok;
        boot_override = ov;
    }
    STEP12_CFG.with_outlined(|cfg| *cfg = if has_step12 { Some(STEP12_CFG_STAGE) } else { None });

    let mut gop_raw: *mut c_void = ptr::null_mut();
    let mut fb_base = 0u64;
    let mut fb_size = 0u64;
    let mut h_res = 0u32;
    let mut v_res = 0u32;
    let mut ppsl = 0u32;
    let mut pixel_format = u32::MAX;
    if (bs.locate_protocol)(&GOP_GUID, ptr::null_mut(), &mut gop_raw) == 0 && !gop_raw.is_null() {
        let gop = &*(gop_raw as *const Gop);
        let mode = &*gop.mode;
        let info = &*mode.info;
        fb_base = mode.fb_base;
        fb_size = mode.fb_size as u64;
        h_res = info.h_res;
        v_res = info.v_res;
        ppsl = info.ppsl;
        pixel_format = info.pixel_format;
    }

    let mut rng_raw: *mut c_void = ptr::null_mut();
    let mut rng_slot = core::mem::MaybeUninit::<[u8; 32]>::uninit();
    let rng_seed = &mut *rng_slot.as_mut_ptr();
    crate::memset(rng_seed.as_mut_ptr(), 0, 32);
    let mut rng_ok = false;
    if (bs.locate_protocol)(&EFI_RNG_PROTOCOL_GUID, ptr::null_mut(), &mut rng_raw) == 0
        && !rng_raw.is_null()
    {
        let rng = &*(rng_raw as *const EfiRngProtocol);
        if (rng.get_rng)(rng_raw as *mut EfiRngProtocol, ptr::null(), 32, rng_seed.as_mut_ptr()) == 0
        {
            let mut nz = 0u8;
            let mut ri = 0usize;
            while ri < 32 {
                nz |= *rng_seed.as_ptr().add(ri);
                ri = core::hint::black_box(ri.wrapping_add(1));
            }
            rng_ok = nz != 0;
        }
    }
    crate::secret::store_boot_rng_seed(&rng_seed, rng_ok);
    crate::secret::hal_explicit_zero(rng_seed.as_mut_ptr(), 32);

    let acpi = crate::types::init_boot_acpi_slot();
    find_acpi_info_into(st, acpi);
    let features = probe_cpu_features();

    let pe_layout = crate::types::init_boot_pe_slot();
    if !parse_pe_layout_into(image_base, image_size, pe_layout) {
        fatal_halt("FATAL: PE layout parse failed or W+X section detected\n");
    }

    let mut boot_wall_sec = 0u32;
    let mut boot_wall_valid = false;
    if !st._rt.is_null() {
        let rt_svcs = &*(st._rt as *const RuntimeServices);
        if rt_svcs.hdr.signature == u64::from_le_bytes(*b"RUNTSERV")
            && rt_svcs.hdr.header_size >= 32
            && (rt_svcs.get_time as usize) != 0
        {
            let mut et = EfiTime {
                year: 0, month: 0, day: 0, hour: 0, minute: 0, second: 0,
                _pad1: 0, nanosecond: 0, timezone: 0, daylight: 0, _pad2: 0,
            };
            if (rt_svcs.get_time)(&mut et, ptr::null_mut()) == 0
                && et.hour < 24 && et.minute < 60 && et.second < 60
            {
                boot_wall_sec = (et.hour as u32)
                    .wrapping_mul(3600)
                    .wrapping_add((et.minute as u32).wrapping_mul(60))
                    .wrapping_add(et.second as u32);
                boot_wall_valid = true;
            }
        }
    }

    static EBS_MAX_ATTEMPTS: usize = 4;
    let max_att = ptr::read_volatile(ptr::addr_of!(EBS_MAX_ATTEMPTS));
    let mut exited = false;
    let mut attempt = 0usize;
    while attempt < max_att {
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
    let exit_boot_tsc = crate::cpu::rdtsc_now().raw();
    let boot_mode = match boot_override {
        BootModeOverride::Session => BootMode::Session,
        BootModeOverride::Verify => BootMode::Verify,
        BootModeOverride::Auto => {
            if features.is_hypervisor {
                BootMode::Verify
            } else {
                BootMode::Session
            }
        }
    };

    let bi = crate::types::init_boot_info_slot();
    ptr::write(ptr::addr_of_mut!((*bi).image_base), PhysAddr::new(image_base));
    ptr::write(ptr::addr_of_mut!((*bi).image_size), image_size);
    ptr::write(ptr::addr_of_mut!((*bi).gop.fb_base), PhysAddr::new(fb_base));
    ptr::write(ptr::addr_of_mut!((*bi).gop.fb_size), fb_size);
    ptr::write(ptr::addr_of_mut!((*bi).gop.h_res), h_res);
    ptr::write(ptr::addr_of_mut!((*bi).gop.v_res), v_res);
    ptr::write(ptr::addr_of_mut!((*bi).gop.ppsl), ppsl);
    ptr::write(ptr::addr_of_mut!((*bi).gop.pixel_format), pixel_format);
    ptr::write(ptr::addr_of_mut!((*bi).ecam_base), PhysAddr::new(acpi.ecam_base));
    ptr::write(ptr::addr_of_mut!((*bi).dmar0_base), PhysAddr::new(acpi.dmar0_base));
    ptr::write(ptr::addr_of_mut!((*bi).dmar1_base), PhysAddr::new(acpi.dmar1_base));
    ptr::write(ptr::addr_of_mut!((*bi).pe_sections), pe_layout.count as u64);
    ptr::write(ptr::addr_of_mut!((*bi).features), features);
    ptr::write(ptr::addr_of_mut!((*bi).boot_mode), boot_mode);
    ptr::write(ptr::addr_of_mut!((*bi).exit_boot_tsc), exit_boot_tsc);
    ptr::write(ptr::addr_of_mut!((*bi).tpm2_present), acpi.has_tpm2);
    ptr::write(ptr::addr_of_mut!((*bi).tpm2_start_method), acpi.tpm2_start_method);
    ptr::write(ptr::addr_of_mut!((*bi).tpm2_ctrl_area), acpi.tpm2_ctrl_area);
    ptr::write(ptr::addr_of_mut!((*bi).boot_wall_sec), boot_wall_sec);
    ptr::write(ptr::addr_of_mut!((*bi).boot_wall_valid), boot_wall_valid);

    ExitedBoot::from_initialized_slot()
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
    a.d1 == b.d1 && a.d2 == b.d2 && a.d3 == b.d3 && a.d4 == b.d4
}

// UEFI 2.10 sections 13.4 and 13.5. Only the prefixes we call.
const SIMPLE_FILE_SYSTEM_GUID: Guid = Guid {
    d1: 0x964e5b22,
    d2: 0x6459,
    d3: 0x11d2,
    d4: [0x8e, 0x39, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b],
};

#[repr(C)]
struct FileSystem {
    revision: u64,
    open_volume: extern "efiapi" fn(*mut FileSystem, *mut *mut File) -> usize,
}
#[repr(C)]
struct File {
    revision: u64,
    open: extern "efiapi" fn(*mut File, *mut *mut File, *const u16, u64, u64) -> usize,
    close: extern "efiapi" fn(*mut File) -> usize,
    _delete: *const c_void,
    read: extern "efiapi" fn(*mut File, *mut usize, *mut u8) -> usize,
}
const _: () = assert!(offset_of!(File, read) == 32 && offset_of!(LoadedImage, device_handle) == 24);

#[derive(Copy, Clone, PartialEq, Eq)]
enum BootModeOverride {
    Auto,
    Session,
    Verify,
}

#[inline(never)]
unsafe fn open_esp_ascii(root: *mut File, ascii: &[u8]) -> *mut File {
    let mut path_slot = core::mem::MaybeUninit::<[u16; 32]>::uninit();
    let path = path_slot.as_mut_ptr() as *mut u16;
    crate::memset(path as *mut u8, 0, 64);
    let n = ascii.len().min(31);
    let mut i = 0usize;
    while i < n {
        *path.add(i) = *ascii.as_ptr().add(i) as u16;
        i = core::hint::black_box(i.wrapping_add(1));
    }
    let mut file = ptr::null_mut();
    if ((*root).open)(root, &mut file, path, 1, 0) == 0 {
        file
    } else {
        ptr::null_mut()
    }
}

#[inline(never)]
unsafe fn esp_file_exists(root: *mut File, ascii: &[u8]) -> bool {
    let f = open_esp_ascii(root, ascii);
    if f.is_null() {
        return false;
    }
    let _ = ((*f).close)(f);
    true
}

#[inline(never)]
unsafe fn boot_cfg(bs: &BootServices, li: &LoadedImage) -> (bool, BootModeOverride) {
    let mut raw = ptr::null_mut();
    if li.device_handle.is_null()
        || (bs.handle_protocol)(li.device_handle, &SIMPLE_FILE_SYSTEM_GUID, &mut raw) != 0
        || raw.is_null()
    {
        return (false, BootModeOverride::Auto);
    }
    let fs = raw as *mut FileSystem;
    crate::cpu::log_str("UEFI_SFS_OPEN_VOLUME: ");
    crate::cpu::log_hex(li.device_handle as u64);
    crate::cpu::log_str("\n");
    let mut root = ptr::null_mut();
    if ((*fs).open_volume)(fs, &mut root) != 0 || root.is_null() {
        return (false, BootModeOverride::Auto);
    }
    let file = open_esp_ascii(root, b"\\EFI\\BOOT\\step12.cfg");
    let mut has_cfg = false;
    if !file.is_null() {
        let out_ptr = ptr::addr_of_mut!(STEP12_CFG_STAGE) as *mut u8;
        crate::memset(out_ptr, 0, 64);
        let mut n = 64usize;
        let mut extra = 1usize;
        let mut tail = 0u8;
        let read = (*file).read;
        let ok = read(file, &mut n, out_ptr) == 0;
        let exact = ok && n == 64 && read(file, &mut extra, &mut tail) == 0 && extra == 0;
        let closed = ((*file).close)(file) == 0;
        if closed && ok {
            if !exact {
                crate::memset(out_ptr, 0, 64);
            }
            has_cfg = true;
        }
    }
    // Optional Step 18 boot mode marker (`\EFI\BOOT\session.cfg` or `\EFI\BOOT\verify.cfg`).
    let mode_ov = if esp_file_exists(root, b"\\EFI\\BOOT\\session.cfg") {
        BootModeOverride::Session
    } else if esp_file_exists(root, b"\\EFI\\BOOT\\verify.cfg") {
        BootModeOverride::Verify
    } else {
        BootModeOverride::Auto
    };
    ptr::write_volatile(ptr::addr_of_mut!(VAULT_BDF_HINT), read_vault_bdf_hint(root));
    if ((*root).close)(root) != 0 {
        return (false, BootModeOverride::Auto);
    }
    crate::cpu::log_str("UEFI_SFS_CLOSED\n");
    (has_cfg, mode_ov)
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
const EFI_RNG_PROTOCOL_GUID: Guid = Guid {
    d1: 0x3152bca5,
    d2: 0xeade,
    d3: 0x433d,
    d4: [0x86, 0x2e, 0xc0, 0x1c, 0xdc, 0x29, 0x1f, 0x44],
};

#[repr(C)]
struct EfiRngProtocol {
    _get_info: *const c_void,
    get_rng: extern "efiapi" fn(*mut EfiRngProtocol, *const Guid, usize, *mut u8) -> usize,
}
const _: () = assert!(offset_of!(EfiRngProtocol, get_rng) == 8);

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
struct EfiTime {
    year: u16,
    month: u8,
    day: u8,
    hour: u8,
    minute: u8,
    second: u8,
    _pad1: u8,
    nanosecond: u32,
    timezone: i16,
    daylight: u8,
    _pad2: u8,
}

#[repr(C)]
struct RuntimeServices {
    hdr: TableHeader,
    get_time: extern "efiapi" fn(*mut EfiTime, *mut c_void) -> usize,
}

const _: () = assert!(offset_of!(RuntimeServices, get_time) == 24);
const _: () = assert!(core::mem::size_of::<EfiTime>() == 16);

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

unsafe fn r_u32(p: *const u8, off: usize) -> u32 {
    ptr::read_unaligned(p.add(off) as *const u32)
}

pub(crate) struct AcpiInfo {
    pub(crate) ioapic_base: u64,
    pub(crate) ecam_base: u64,
    pub(crate) ecam_seg: u16,
    pub(crate) ecam_start_bus: u8,
    pub(crate) ecam_end_bus: u8,
    pub(crate) dmar0_base: u64,
    pub(crate) dmar1_base: u64,
    pub(crate) dmar0_seg: u16,
    pub(crate) dmar1_seg: u16,
    pub(crate) dmar0_incl_all: bool,
    pub(crate) dmar1_incl_all: bool,
    pub(crate) dmar0_igpu_only_scope: bool,
    pub(crate) dmar1_igpu_only_scope: bool,
    pub(crate) dmar_total_drhds: u32,
    pub(crate) dmar0_bus0_scope_mask: [u64; 4],
    pub(crate) has_pcat_pic: bool,
    pub(crate) has_dmar: bool,
    pub(crate) has_mcfg: bool,
    pub(crate) rmrr: [huge_pool::PhysRange; huge_pool::MAX_EXCLUSIONS],
    pub(crate) rmrr_count: usize,
    pub(crate) igpu_rmrr_base: [u64; 4],
    pub(crate) igpu_rmrr_limit: [u64; 4],
    pub(crate) igpu_rmrr_count: usize,
    pub(crate) has_tpm2: bool,
    pub(crate) tpm2_start_method: u32,
    pub(crate) tpm2_ctrl_area: u64,
}

static mut DMAR_PARSE_SCRATCH: DmarParsed = DmarParsed {
    total_drhds: 0,
    drhd0: boot_parse_v2::DmarDrhdParsed {
        reg_base: 0,
        seg_num: 0,
        incl_all: false,
        igpu_only_scope: false,
        bus0_scope_mask: [0u64; 4],
    },
    drhd1: boot_parse_v2::DmarDrhdParsed {
        reg_base: 0,
        seg_num: 0,
        incl_all: false,
        igpu_only_scope: false,
        bus0_scope_mask: [0u64; 4],
    },
    rmrr_count: 0,
    rmrr_base: [0u64; boot_parse_v2::MAX_RMRR_EXCLUSIONS],
    rmrr_len: [0u64; boot_parse_v2::MAX_RMRR_EXCLUSIONS],
    igpu_rmrr_count: 0,
    igpu_rmrr_base: [0u64; boot_parse_v2::MAX_IGPU_RMRR],
    igpu_rmrr_limit: [0u64; boot_parse_v2::MAX_IGPU_RMRR],
};

impl AcpiInfo {
    pub(crate) const fn empty() -> Self {
        Self {
            ioapic_base: 0,
            ecam_base: 0,
            ecam_seg: 0,
            ecam_start_bus: 0,
            ecam_end_bus: 255,
            dmar0_base: 0,
            dmar1_base: 0,
            dmar0_seg: 0,
            dmar1_seg: 0,
            dmar0_incl_all: false,
            dmar1_incl_all: false,
            dmar0_igpu_only_scope: false,
            dmar1_igpu_only_scope: false,
            dmar_total_drhds: 0,
            dmar0_bus0_scope_mask: [0u64; 4],
            has_pcat_pic: true,
            has_dmar: false,
            has_mcfg: false,
            rmrr: [huge_pool::PhysRange { base: 0, len: 0 }; huge_pool::MAX_EXCLUSIONS],
            rmrr_count: 0,
            igpu_rmrr_base: [0; 4],
            igpu_rmrr_limit: [0; 4],
            igpu_rmrr_count: 0,
            has_tpm2: false,
            tpm2_start_method: 0,
            tpm2_ctrl_area: 0,
        }
    }
}

#[inline(never)]
pub(crate) unsafe fn find_acpi_info_into(st: &SystemTable, info: &mut AcpiInfo) {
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
        return;
    }
    let rsdp_len_raw = r_u32(rsdp, 20) as usize;
    if rsdp_len_raw < 36 || rsdp_len_raw > 256 {
        fatal_halt("FATAL: ACPI RSDP invalid\n");
    }
    let rsdp_slice = core::slice::from_raw_parts(rsdp, rsdp_len_raw);
    let Some(xsdt_addr) = validate_rsdp_v2(rsdp_slice) else {
        fatal_halt("FATAL: ACPI RSDP invalid\n");
    };
    let xsdt = xsdt_addr as *const u8;
    let len = r_u32(xsdt, 4) as usize;
    if len < 36 || len > 65536 {
        fatal_halt("FATAL: ACPI XSDT invalid\n");
    }
    let xsdt_slice = core::slice::from_raw_parts(xsdt, len);
    if !acpi_checksum_valid(xsdt_slice, len) {
        fatal_halt("FATAL: ACPI XSDT invalid\n");
    }
    let cnt = len.wrapping_sub(36) >> 3;
    let mut dmar_tables_seen = 0u32;
    let mut mcfg_tables_seen = 0u32;
    let mut madt_tables_seen = 0u32;
    let mut idx = 0usize;
    while idx < cnt {
        let Some(taddr) = boot_parse_v2::read_u64_le_checked(xsdt_slice, 36usize.wrapping_add(idx << 3)) else {
            break;
        };
        idx = idx.wrapping_add(1);
        if taddr == 0 {
            continue;
        }
        let tbl = taddr as *const u8;
        let tlen = r_u32(tbl, 4) as usize;
        if tlen < 36 || tlen > 65536 {
            continue;
        }
        let sig = r_u32(tbl, 0);
        let s = core::slice::from_raw_parts(tbl, tlen);
        if sig == u32::from_le_bytes(*b"DMAR") {
            dmar_tables_seen = dmar_tables_seen.wrapping_add(1);
            if dmar_tables_seen > 1 {
                fatal_halt("FATAL: ACPI duplicate table\n");
            }
            let dmar = &mut *ptr::addr_of_mut!(DMAR_PARSE_SCRATCH);
            if !parse_dmar_table_into(s, dmar) {
                fatal_halt("FATAL: ACPI table invalid\n");
            }
            info.has_dmar = true;
            info.dmar_total_drhds = dmar.total_drhds;
            info.dmar0_base = dmar.drhd0.reg_base;
            info.dmar0_seg = dmar.drhd0.seg_num;
            info.dmar0_incl_all = dmar.drhd0.incl_all;
            info.dmar0_igpu_only_scope = dmar.drhd0.igpu_only_scope;
            info.dmar0_bus0_scope_mask = dmar.drhd0.bus0_scope_mask;
            info.dmar1_base = dmar.drhd1.reg_base;
            info.dmar1_seg = dmar.drhd1.seg_num;
            info.dmar1_incl_all = dmar.drhd1.incl_all;
            info.dmar1_igpu_only_scope = dmar.drhd1.igpu_only_scope;
            let rcnt = dmar.rmrr_count.min(info.rmrr.len()).min(dmar.rmrr_base.len());
            info.rmrr_count = rcnt;
            let mut ri = 0usize;
            while ri < rcnt {
                *info.rmrr.as_mut_ptr().add(ri) = huge_pool::PhysRange {
                    base: *dmar.rmrr_base.as_ptr().add(ri),
                    len: *dmar.rmrr_len.as_ptr().add(ri),
                };
                ri = core::hint::black_box(ri.wrapping_add(1));
            }
            info.igpu_rmrr_count = dmar.igpu_rmrr_count;
            crate::memcpy(info.igpu_rmrr_base.as_mut_ptr() as *mut u8, dmar.igpu_rmrr_base.as_ptr() as *const u8, 32);
            crate::memcpy(info.igpu_rmrr_limit.as_mut_ptr() as *mut u8, dmar.igpu_rmrr_limit.as_ptr() as *const u8, 32);
            crate::memset(dmar as *mut DmarParsed as *mut u8, 0, core::mem::size_of::<DmarParsed>());
        } else if sig == u32::from_le_bytes(*b"MCFG") {
            mcfg_tables_seen = mcfg_tables_seen.wrapping_add(1);
            if mcfg_tables_seen > 1 {
                fatal_halt("FATAL: ACPI duplicate table\n");
            }
            let Some(mcfg) = parse_mcfg_table(s) else {
                fatal_halt("FATAL: ACPI table invalid\n");
            };
            info.has_mcfg = true;
            if mcfg.has_alloc {
                info.ecam_base = mcfg.ecam_base;
                info.ecam_seg = mcfg.ecam_seg;
                info.ecam_start_bus = mcfg.start_bus;
                info.ecam_end_bus = mcfg.end_bus;
            }
        } else if sig == u32::from_le_bytes(*b"APIC") {
            madt_tables_seen = madt_tables_seen.wrapping_add(1);
            if madt_tables_seen > 1 {
                fatal_halt("FATAL: ACPI duplicate table\n");
            }
            let Some(madt) = parse_madt_table(s) else {
                fatal_halt("FATAL: ACPI table invalid\n");
            };
            info.has_pcat_pic = madt.has_pcat_pic;
            info.ioapic_base = madt.ioapic_base;
        } else if sig == u32::from_le_bytes(*b"TPM2") {
            if !info.has_tpm2 {
                if let Some(tpm) = parse_tpm2_acpi_table(s) {
                    info.has_tpm2 = true;
                    info.tpm2_ctrl_area = tpm.ctrl_area;
                    info.tpm2_start_method = tpm.start_method;
                }
            }
        }
    }
}

pub(crate) struct PeLayout {
    pub(crate) image_base: u64,
    pub(crate) image_end: u64,
    pub(crate) parsed: PeLayoutParsed,
    pub(crate) count: usize,
}

impl PeLayout {
    pub(crate) const fn empty() -> Self {
        Self {
            image_base: 0,
            image_end: 0,
            parsed: PeLayoutParsed {
                image_base: 0,
                image_end: 0,
                count: 0,
                sections: [boot_parse_v2::PeSecEntry { start: 0, end: 0, rights: PE_RIGHT_RO }; boot_parse_v2::MAX_PE_SECTIONS],
            },
            count: 0,
        }
    }
}

#[inline(never)]
pub(crate) unsafe fn parse_pe_layout_into(image_base: u64, image_size: u64, out: &mut PeLayout) -> bool {
    if image_base == 0 || (image_base & 0xFFF) != 0 || image_size < 0x1000 || image_size > (64 << 20) {
        return false;
    }
    let img = core::slice::from_raw_parts(image_base as *const u8, image_size as usize);
    crate::memset(&mut out.parsed as *mut PeLayoutParsed as *mut u8, 0, core::mem::size_of::<PeLayoutParsed>());
    if !parse_pe32plus_layout_into(img, image_base, &mut out.parsed) {
        return false;
    }
    out.image_base = out.parsed.image_base;
    out.image_end = out.parsed.image_end;
    out.count = out.parsed.count;
    true
}

pub(crate) unsafe fn pe_page_rights(layout: &PeLayout, phys_4k: u64) -> Option<PageRights> {
    match pe_page_rights_pure(&layout.parsed, phys_4k)? {
        PE_RIGHT_RX => Some(PageRights::ReadExec),
        PE_RIGHT_RW => Some(PageRights::ReadWrite),
        PE_RIGHT_RO => Some(PageRights::ReadOnly),
        _ => None,
    }
}
