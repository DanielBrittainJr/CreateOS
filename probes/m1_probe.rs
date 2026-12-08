//! CreateOS v2 — M1 Read-Only Bare-Metal UEFI Hardware Probe (Unattended File-Log + Auto-Reboot)
//!
//! Strictly READ-ONLY to hardware state: never calls ExitBootServices, never writes CR0/CR3/CR4/MSRs/PCI/APIC.
//! Prints directly to UEFI SimpleTextOutput (laptop screen; OVMF mirrors to COM1),
//! writes the full report to `\m1-probe-out.txt` on the boot volume, and cleanly resets back to Windows.
//! Zero SSE/AVX/x87 ops in the entire PE/COFF .efi binary (verified by m0_gate.py check-efi).

#![no_std]
#![no_main]

use core::arch::asm;
use core::ffi::c_void;
use core::mem::offset_of;
use core::ptr;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {
        unsafe { asm!("hlt", options(nomem, nostack, preserves_flags)) };
    }
}

#[no_mangle]
pub static _fltused: i32 = 0;

#[allow(suspicious_runtime_symbol_definitions)]
#[no_mangle]
pub unsafe extern "C" fn memset(dst: *mut u8, val: i32, n: usize) -> *mut u8 {
    let mut i = 0usize;
    while i < n {
        ptr::write_volatile(dst.add(i), val as u8);
        i = i.wrapping_add(1);
    }
    dst
}

#[allow(suspicious_runtime_symbol_definitions)]
#[no_mangle]
pub unsafe extern "C" fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8 {
    let mut i = 0usize;
    while i < n {
        ptr::write_volatile(dst.add(i), ptr::read(src.add(i)));
        i = i.wrapping_add(1);
    }
    dst
}

#[allow(suspicious_runtime_symbol_definitions)]
#[no_mangle]
pub unsafe extern "C" fn memcmp(a: *const u8, b: *const u8, n: usize) -> i32 {
    let mut i = 0usize;
    while i < n {
        let x = ptr::read(a.add(i));
        let y = ptr::read(b.add(i));
        if x != y {
            return (x as i32) - (y as i32);
        }
        i = i.wrapping_add(1);
    }
    0
}

// ---------------------------------------------------------------------------
// Static .bss buffers (keeps stack frames tiny, well under M0 4096 B gate)
// ---------------------------------------------------------------------------
const LOG_CAP: usize = 16384;
static mut LOG_BUF: [u8; LOG_CAP] = [0u8; LOG_CAP];
static mut LOG_LEN: usize = 0;

const MMAP_CAP: usize = 65536;
static mut MMAP_BUF: [u8; MMAP_CAP] = [0u8; MMAP_CAP];

static mut SMI_GAPS: [u64; 16] = [0u64; 16];

// ---------------------------------------------------------------------------
// Minimal UEFI x86_64 Structures (verified against UEFI 2.10 Spec & clocks.rs)
// ---------------------------------------------------------------------------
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
    let pa = a.d4.as_ptr();
    let pb = b.d4.as_ptr();
    let mut i = 0usize;
    while i < 8 {
        if *pa.add(i) != *pb.add(i) {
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
const ACPI_10_GUID: Guid = Guid {
    d1: 0xeb9d2d30,
    d2: 0x2d88,
    d3: 0x11d3,
    d4: [0x9a, 0x16, 0x00, 0x90, 0x27, 0x3f, 0xc1, 0x4d],
};
const LOADED_IMAGE_GUID: Guid = Guid {
    d1: 0x5b1b31a1,
    d2: 0x9562,
    d3: 0x11d2,
    d4: [0x8e, 0x3f, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b],
};
const SIMPLE_FS_GUID: Guid = Guid {
    d1: 0x964e5b22,
    d2: 0x6459,
    d3: 0x11d2,
    d4: [0x8e, 0x39, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b],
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
struct SimpleTextOutput {
    reset: extern "efiapi" fn(*mut SimpleTextOutput, u8) -> usize,
    output_string: extern "efiapi" fn(*mut SimpleTextOutput, *const u16) -> usize,
    test_string: *const c_void,
    query_mode: *const c_void,
    set_mode: *const c_void,
    set_attribute: *const c_void,
    clear_screen: extern "efiapi" fn(*mut SimpleTextOutput) -> usize,
}

#[repr(C)]
struct ConfigurationTable {
    vendor_guid: Guid,
    vendor_table: *const c_void,
}

#[repr(C)]
struct RuntimeServices {
    hdr: TableHeader,
    _f0_9: [*const c_void; 10],
    reset_system: extern "efiapi" fn(u32, usize, usize, *const c_void),
}

#[repr(C)]
struct BootServices {
    hdr: TableHeader,
    _f0_3: [*const c_void; 4],
    get_memory_map: extern "efiapi" fn(*mut usize, *mut u8, *mut usize, *mut usize, *mut u32) -> usize,
    _f5_8: [*const c_void; 4],
    wait_for_event: extern "efiapi" fn(usize, *const *mut c_void, *mut usize) -> usize,
    _f10_15: [*const c_void; 6],
    handle_protocol: extern "efiapi" fn(*mut c_void, *const Guid, *mut *mut c_void) -> usize,
    _f17_27: [*const c_void; 11],
    stall: extern "efiapi" fn(usize) -> usize,
    set_watchdog_timer: extern "efiapi" fn(usize, u64, usize, *const u16) -> usize,
    _f30_36: [*const c_void; 7],
    locate_protocol: extern "efiapi" fn(*const Guid, *mut c_void, *mut *mut c_void) -> usize,
}

#[repr(C)]
struct SystemTable {
    hdr: TableHeader,
    firmware_vendor: *const u16,
    firmware_revision: u32,
    _pad: u32,
    console_in_handle: *mut c_void,
    con_in: *mut c_void,
    console_out_handle: *mut c_void,
    con_out: *mut SimpleTextOutput,
    std_err_handle: *mut c_void,
    std_err: *mut SimpleTextOutput,
    runtime_services: *const RuntimeServices,
    boot_services: *const BootServices,
    number_of_table_entries: usize,
    configuration_table: *const ConfigurationTable,
}

const _: () = assert!(offset_of!(SystemTable, con_out) == 64);
const _: () = assert!(offset_of!(SystemTable, runtime_services) == 88);
const _: () = assert!(offset_of!(SystemTable, boot_services) == 96);
const _: () = assert!(offset_of!(SystemTable, number_of_table_entries) == 104);
const _: () = assert!(offset_of!(SystemTable, configuration_table) == 112);
const _: () = assert!(offset_of!(RuntimeServices, reset_system) == 24 + 10 * 8);
const _: () = assert!(offset_of!(BootServices, get_memory_map) == 24 + 4 * 8);
const _: () = assert!(offset_of!(BootServices, wait_for_event) == 24 + 9 * 8);
const _: () = assert!(offset_of!(BootServices, handle_protocol) == 24 + 16 * 8);
const _: () = assert!(offset_of!(BootServices, stall) == 24 + 28 * 8);
const _: () = assert!(offset_of!(BootServices, set_watchdog_timer) == 24 + 29 * 8);
const _: () = assert!(offset_of!(BootServices, locate_protocol) == 24 + 37 * 8);

const RESET_COLD: u32 = 0;
const RESET_SHUTDOWN: u32 = 2;

const FILE_MODE_READ: u64 = 1;
const FILE_MODE_WRITE: u64 = 2;
const FILE_MODE_CREATE: u64 = 0x8000_0000_0000_0000;

#[repr(C)]
struct LoadedImageProtocol {
    revision: u32,
    _pad: u32,
    parent_handle: *mut c_void,
    system_table: *mut c_void,
    device_handle: *mut c_void,
}
const _: () = assert!(offset_of!(LoadedImageProtocol, device_handle) == 24);

#[repr(C)]
struct SimpleFileSystemProtocol {
    revision: u64,
    open_volume: extern "efiapi" fn(*mut SimpleFileSystemProtocol, *mut *mut FileProtocol) -> usize,
}

#[repr(C)]
struct FileProtocol {
    revision: u64,
    open: extern "efiapi" fn(*mut FileProtocol, *mut *mut FileProtocol, *const u16, u64, u64) -> usize,
    close: extern "efiapi" fn(*mut FileProtocol) -> usize,
    delete: extern "efiapi" fn(*mut FileProtocol) -> usize,
    read: extern "efiapi" fn(*mut FileProtocol, *mut usize, *mut u8) -> usize,
    write: extern "efiapi" fn(*mut FileProtocol, *mut usize, *const u8) -> usize,
    _get_pos: *const c_void,
    _set_pos: *const c_void,
    _get_info: *const c_void,
    _set_info: *const c_void,
    flush: extern "efiapi" fn(*mut FileProtocol) -> usize,
}
const _: () = assert!(offset_of!(FileProtocol, open) == 8);
const _: () = assert!(offset_of!(FileProtocol, close) == 16);
const _: () = assert!(offset_of!(FileProtocol, delete) == 24);
const _: () = assert!(offset_of!(FileProtocol, read) == 32);
const _: () = assert!(offset_of!(FileProtocol, write) == 40);
const _: () = assert!(offset_of!(FileProtocol, flush) == 80);

#[repr(C)]
struct GopModeInfo {
    version: u32,
    h_res: u32,
    v_res: u32,
    pixel_format: u32,
    _pixel_mask: [u32; 4],
    pixels_per_scan_line: u32,
}

#[repr(C)]
struct GopMode {
    max_mode: u32,
    mode: u32,
    info: *const GopModeInfo,
    size_of_info: usize,
    frame_buffer_base: u64,
    frame_buffer_size: usize,
}

#[repr(C)]
struct GraphicsOutputProtocol {
    _query_mode: *const c_void,
    _set_mode: *const c_void,
    _blt: *const c_void,
    mode: *const GopMode,
}

const fn wide<const N: usize>(text: &[u8; N]) -> [u16; N] {
    let mut made = [0u16; N];
    let mut n = 0;
    while n < N {
        made[n] = text[n] as u16;
        n += 1;
    }
    made
}

static OUT_FILE_NAME: [u16; 17] = wide(b"m1-probe-out.txt\0");

// ---------------------------------------------------------------------------
// Zero-Panic, Zero-SSE Console + Static Log Mirror
// ---------------------------------------------------------------------------
struct Console {
    con_out: *mut SimpleTextOutput,
}

impl Console {
    unsafe fn bytes_ptr(&mut self, data: *const u8, len: usize) {
        let log_base = ptr::addr_of_mut!(LOG_BUF) as *mut u8;
        let mut l_len = ptr::read(ptr::addr_of!(LOG_LEN));

        let mut buf = [0u16; 128];
        let bp = buf.as_mut_ptr();
        let mut idx = 0usize;
        let mut k = 0usize;
        while k < len {
            let b = *data.add(k);
            k = k.wrapping_add(1);
            if l_len < LOG_CAP {
                *log_base.add(l_len) = b;
                l_len = l_len.wrapping_add(1);
            }
            if b == b'\n' {
                if idx >= 125 {
                    *bp.add(idx) = 0;
                    ((*self.con_out).output_string)(self.con_out, bp);
                    idx = 0;
                }
                *bp.add(idx) = b'\r' as u16;
                idx = idx.wrapping_add(1);
                *bp.add(idx) = b'\n' as u16;
                idx = idx.wrapping_add(1);
            } else {
                if idx >= 126 {
                    *bp.add(idx) = 0;
                    ((*self.con_out).output_string)(self.con_out, bp);
                    idx = 0;
                }
                *bp.add(idx) = b as u16;
                idx = idx.wrapping_add(1);
            }
        }
        ptr::write(ptr::addr_of_mut!(LOG_LEN), l_len);
        if idx > 0 {
            *bp.add(idx) = 0;
            ((*self.con_out).output_string)(self.con_out, bp);
        }
    }

    unsafe fn s(&mut self, text: &str) {
        self.bytes_ptr(text.as_ptr(), text.len());
    }

    unsafe fn nl(&mut self) {
        self.s("\n");
    }

    unsafe fn dec(&mut self, mut v: u64) {
        if v == 0 {
            self.s("0");
            return;
        }
        let mut tmp = [0u8; 20];
        let tp = tmp.as_mut_ptr();
        let mut i = 20usize;
        while v > 0 && i > 0 {
            i = i.wrapping_sub(1);
            *tp.add(i) = b'0'.wrapping_add((v % 10) as u8);
            v /= 10;
        }
        self.bytes_ptr(tp.add(i), 20usize.wrapping_sub(i));
    }

    unsafe fn hex(&mut self, v: u64) {
        const DIG: &[u8; 16] = b"0123456789abcdef";
        self.s("0x");
        if v == 0 {
            self.s("0");
            return;
        }
        let mut tmp = [0u8; 16];
        let tp = tmp.as_mut_ptr();
        let dp = DIG.as_ptr();
        let mut i = 16usize;
        let mut x = v;
        while x > 0 && i > 0 {
            i = i.wrapping_sub(1);
            *tp.add(i) = *dp.add((x & 0xF) as usize);
            x >>= 4;
        }
        self.bytes_ptr(tp.add(i), 16usize.wrapping_sub(i));
    }

    unsafe fn hex2(&mut self, v: u8) {
        const DIG: &[u8; 16] = b"0123456789abcdef";
        let dp = DIG.as_ptr();
        let out = [*dp.add((v >> 4) as usize), *dp.add((v & 0xF) as usize)];
        self.bytes_ptr(out.as_ptr(), 2);
    }

    unsafe fn kv_dec(&mut self, k: &str, v: u64) {
        self.s(k);
        self.dec(v);
    }

    unsafe fn kv_hex(&mut self, k: &str, v: u64) {
        self.s(k);
        self.hex(v);
    }
}

// ---------------------------------------------------------------------------
// Read-Only x86-64 Hardware Probes
// ---------------------------------------------------------------------------
#[inline(never)]
fn cpuid(leaf: u32, subleaf: u32) -> (u32, u32, u32, u32) {
    let eax: u32;
    let ebx: u32;
    let ecx: u32;
    let edx: u32;
    unsafe {
        asm!(
            "push rbx",
            "cpuid",
            "mov {ebx_out:e}, ebx",
            "pop rbx",
            inout("eax") leaf => eax,
            inout("ecx") subleaf => ecx,
            ebx_out = out(reg) ebx,
            lateout("edx") edx,
            options(nomem, preserves_flags),
        );
    }
    (eax, ebx, ecx, edx)
}

#[inline(always)]
unsafe fn read_cr0() -> u64 {
    let v: u64;
    asm!("mov {}, cr0", out(reg) v, options(nomem, nostack, preserves_flags));
    v
}

#[inline(always)]
unsafe fn read_cr3() -> u64 {
    let v: u64;
    asm!("mov {}, cr3", out(reg) v, options(nomem, nostack, preserves_flags));
    v
}

#[inline(always)]
unsafe fn read_cr4() -> u64 {
    let v: u64;
    asm!("mov {}, cr4", out(reg) v, options(nomem, nostack, preserves_flags));
    v
}

#[inline(always)]
unsafe fn read_rflags() -> u64 {
    let v: u64;
    asm!("pushfq", "pop {}", out(reg) v, options(nomem, preserves_flags));
    v
}

#[repr(C, packed)]
struct DescTablePtr {
    limit: u16,
    base: u64,
}

#[inline(always)]
unsafe fn read_gdtr() -> (u64, u16) {
    let mut d = DescTablePtr { limit: 0, base: 0 };
    asm!("sgdt [{}]", in(reg) &mut d, options(nostack, preserves_flags));
    (d.base, d.limit)
}

#[inline(always)]
unsafe fn read_idtr() -> (u64, u16) {
    let mut d = DescTablePtr { limit: 0, base: 0 };
    asm!("sidt [{}]", in(reg) &mut d, options(nostack, preserves_flags));
    (d.base, d.limit)
}

#[inline(always)]
unsafe fn rdmsr(msr: u32) -> u64 {
    let lo: u32;
    let hi: u32;
    asm!("rdmsr", in("ecx") msr, out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags));
    ((hi as u64) << 32) | (lo as u64)
}

#[inline(always)]
unsafe fn rdtsc() -> u64 {
    let lo: u32;
    let hi: u32;
    asm!("rdtsc", out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags));
    ((hi as u64) << 32) | (lo as u64)
}

fn pat_name(v: u8) -> &'static str {
    match v {
        0 => "UC",
        1 => "WC",
        4 => "WT",
        5 => "WP",
        6 => "WB",
        7 => "UC-",
        _ => "?",
    }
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

fn sig_eq(a: [u8; 4], b: &[u8; 4]) -> bool {
    a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3]
}

// ---------------------------------------------------------------------------
// UEFI Boot Volume File Write (MSI-proven sequence from clocks.rs)
// ---------------------------------------------------------------------------
#[inline(never)]
unsafe fn write_log_to_boot_vol(image_handle: *mut c_void, bs: &BootServices) -> (u64, usize, usize) {
    let mut loaded_raw: *mut c_void = ptr::null_mut();
    if (bs.handle_protocol)(image_handle, &LOADED_IMAGE_GUID, &mut loaded_raw) != 0
        || loaded_raw.is_null()
    {
        return (1, 0, 0);
    }
    let loaded = &*(loaded_raw as *const LoadedImageProtocol);
    let mut fs_raw: *mut c_void = ptr::null_mut();
    if (bs.handle_protocol)(loaded.device_handle, &SIMPLE_FS_GUID, &mut fs_raw) != 0
        || fs_raw.is_null()
    {
        return (2, 0, 0);
    }
    let fs = &mut *(fs_raw as *mut SimpleFileSystemProtocol);
    let mut root: *mut FileProtocol = ptr::null_mut();
    if (fs.open_volume)(fs, &mut root) != 0 || root.is_null() {
        return (3, 0, 0);
    }

    let mut old: *mut FileProtocol = ptr::null_mut();
    if ((*root).open)(
        root,
        &mut old,
        OUT_FILE_NAME.as_ptr(),
        FILE_MODE_READ | FILE_MODE_WRITE,
        0,
    ) == 0
        && !old.is_null()
    {
        let _ = ((*old).delete)(old);
    }

    let mut file: *mut FileProtocol = ptr::null_mut();
    if ((*root).open)(
        root,
        &mut file,
        OUT_FILE_NAME.as_ptr(),
        FILE_MODE_CREATE | FILE_MODE_READ | FILE_MODE_WRITE,
        0,
    ) != 0
        || file.is_null()
    {
        let _ = ((*root).close)(root);
        return (4, 0, 0);
    }

    let total = ptr::read(ptr::addr_of!(LOG_LEN));
    let mut to_write = total;
    let wst = ((*file).write)(file, &mut to_write, ptr::addr_of!(LOG_BUF) as *const u8);
    let _ = ((*file).flush)(file);
    let _ = ((*file).close)(file);

    let mut readback = 0usize;
    let mut verify: *mut FileProtocol = ptr::null_mut();
    if ((*root).open)(root, &mut verify, OUT_FILE_NAME.as_ptr(), FILE_MODE_READ, 0) == 0
        && !verify.is_null()
    {
        let mut rbuf = [0u8; 256];
        loop {
            let mut chunk = 256usize;
            if ((*verify).read)(verify, &mut chunk, rbuf.as_mut_ptr()) != 0 || chunk == 0 {
                break;
            }
            readback = readback.wrapping_add(chunk);
        }
        let _ = ((*verify).close)(verify);
    }

    let _ = ((*root).close)(root);
    let code = if wst == 0 && to_write == total { 0 } else { 5 };
    (code, to_write, readback)
}

// ---------------------------------------------------------------------------
// UEFI Memory Map Summary (Read-Only)
// ---------------------------------------------------------------------------
#[inline(never)]
unsafe fn probe_memory_map(out: &mut Console, bs: &BootServices) {
    let mut map_size = MMAP_CAP;
    let mut map_key = 0usize;
    let mut desc_size = 0usize;
    let mut desc_ver = 0u32;
    let buf = ptr::addr_of_mut!(MMAP_BUF) as *mut u8;
    let st = (bs.get_memory_map)(&mut map_size, buf, &mut map_key, &mut desc_size, &mut desc_ver);
    if st != 0 || desc_size < 40 {
        out.kv_hex("MMAP: err=", st as u64);
        out.kv_dec(" needed=", map_size as u64);
        out.kv_dec(" dsz=", desc_size as u64);
        out.nl();
        return;
    }
    let count = map_size / desc_size;
    let mut type_cnt = [0u32; 16];
    let mut type_pgs = [0u64; 16];
    let mut unknown_cnt = 0u64;
    let mut max_end = 0u64;
    let mut max_conv_base = 0u64;
    let mut max_conv_pgs = 0u64;

    let tc_p = type_cnt.as_mut_ptr();
    let tp_p = type_pgs.as_mut_ptr();

    let mut i = 0usize;
    while i < count {
        let off = i.wrapping_mul(desc_size);
        let mtype = r_u32(buf, off) as usize;
        let phys = r_u64(buf, off.wrapping_add(8));
        let pgs = r_u64(buf, off.wrapping_add(24));
        let end = phys.wrapping_add(pgs.wrapping_shl(12));
        if end > max_end {
            max_end = end;
        }
        if mtype < 16 {
            *tc_p.add(mtype) = (*tc_p.add(mtype)).wrapping_add(1);
            *tp_p.add(mtype) = (*tp_p.add(mtype)).wrapping_add(pgs);
        } else {
            unknown_cnt = unknown_cnt.wrapping_add(1);
        }
        if mtype == 7 && pgs > max_conv_pgs {
            max_conv_pgs = pgs;
            max_conv_base = phys;
        }
        i = i.wrapping_add(1);
    }

    out.kv_dec("MMAP: entries=", count as u64);
    out.kv_dec(" dsz=", desc_size as u64);
    out.kv_dec(" ver=", desc_ver as u64);
    out.kv_hex(" max_end=", max_end);
    out.kv_dec(" unk=", unknown_cnt);
    out.nl();
    out.kv_hex("  MAX_CONV_RAM: base=", max_conv_base);
    out.kv_dec(" pages=", max_conv_pgs);
    out.kv_dec(" mib=", max_conv_pgs >> 8);
    out.nl();

    out.s("  TYPES(t:cnt/pgs):");
    let mut t = 0usize;
    while t < 16 {
        let c = *tc_p.add(t);
        if c > 0 {
            out.s(" ");
            out.dec(t as u64);
            out.s(":");
            out.dec(c as u64);
            out.s("/");
            out.dec(*tp_p.add(t));
        }
        t = t.wrapping_add(1);
    }
    out.nl();
}

// ---------------------------------------------------------------------------
// ACPI Table Summary (MCFG / MADT / DMAR)
// ---------------------------------------------------------------------------
#[inline(never)]
unsafe fn probe_acpi(out: &mut Console, st: &SystemTable) {
    let mut rsdp: *const u8 = ptr::null();
    let mut acpi_ver = 0u64;
    let mut i = 0usize;
    while i < st.number_of_table_entries {
        let entry = &*st.configuration_table.add(i);
        if guid_eq(&entry.vendor_guid, &ACPI_20_GUID) {
            rsdp = entry.vendor_table as *const u8;
            acpi_ver = 2;
            break;
        }
        if guid_eq(&entry.vendor_guid, &ACPI_10_GUID) && rsdp.is_null() {
            rsdp = entry.vendor_table as *const u8;
            acpi_ver = 1;
        }
        i = i.wrapping_add(1);
    }
    if rsdp.is_null() {
        out.s("ACPI: RSDP NOT FOUND\n");
        return;
    }
    let rev = r_u8(rsdp, 15) as u64;
    let xsdt_addr = if rev >= 2 { r_u64(rsdp, 24) } else { 0 };
    let rsdt_addr = r_u32(rsdp, 16) as u64;
    out.kv_dec("ACPI: RSDP v", acpi_ver);
    out.kv_dec(" rev=", rev);
    out.kv_hex(" rsdt=", rsdt_addr);
    out.kv_hex(" xsdt=", xsdt_addr);
    out.nl();

    let (use_xsdt, sdt_ptr) = if xsdt_addr != 0 {
        (true, xsdt_addr as *const u8)
    } else if rsdt_addr != 0 {
        (false, rsdt_addr as *const u8)
    } else {
        out.s("ACPI: no RSDT/XSDT\n");
        return;
    };

    let sdt_len = r_u32(sdt_ptr, 4) as usize;
    if sdt_len < 36 {
        out.s("ACPI: invalid SDT\n");
        return;
    }
    let count = if use_xsdt {
        sdt_len.wrapping_sub(36) >> 3
    } else {
        sdt_len.wrapping_sub(36) >> 2
    };
    out.s(if use_xsdt { "ACPI: XSDT entries=" } else { "ACPI: RSDT entries=" });
    out.dec(count as u64);
    out.nl();

    let mut found_mcfg = false;
    let mut found_dmar = false;
    let mut found_madt = false;

    let mut idx = 0usize;
    while idx < count {
        let tbl_addr = if use_xsdt {
            r_u64(sdt_ptr, 36usize.wrapping_add(idx << 3))
        } else {
            r_u32(sdt_ptr, 36usize.wrapping_add(idx << 2)) as u64
        };
        idx = idx.wrapping_add(1);
        if tbl_addr == 0 {
            continue;
        }
        let tbl = tbl_addr as *const u8;
        let sig = [r_u8(tbl, 0), r_u8(tbl, 1), r_u8(tbl, 2), r_u8(tbl, 3)];
        let len = r_u32(tbl, 4) as usize;
        if len < 36 {
            continue;
        }
        if sig_eq(sig, b"MCFG") {
            found_mcfg = true;
            let entries = if len >= 44 { len.wrapping_sub(44) >> 4 } else { 0 };
            out.kv_dec("MCFG: entries=", entries as u64);
            out.nl();
            let mut e = 0usize;
            while e < entries {
                let off = 44usize.wrapping_add(e << 4);
                let base = r_u64(tbl, off);
                let seg = r_u16(tbl, off.wrapping_add(8)) as u64;
                let b0 = r_u8(tbl, off.wrapping_add(10)) as u64;
                let b1 = r_u8(tbl, off.wrapping_add(11)) as u64;
                out.kv_dec("  ECAM[", e as u64);
                out.kv_hex("]: base=", base);
                out.kv_dec(" seg=", seg);
                out.kv_dec(" bus=", b0);
                out.kv_dec("..", b1);
                out.nl();
                e = e.wrapping_add(1);
            }
        } else if sig_eq(sig, b"APIC") {
            found_madt = true;
            let lapic_addr = r_u32(tbl, 36) as u64;
            let madt_flags = r_u32(tbl, 40) as u64;
            let mut off = 44usize;
            let mut enabled_lapics = 0u64;
            let mut enabled_x2apics = 0u64;
            let mut ioapics = 0u64;
            while off.wrapping_add(2) <= len {
                let etype = r_u8(tbl, off);
                let elen = r_u8(tbl, off.wrapping_add(1)) as usize;
                if elen < 2 || off.wrapping_add(elen) > len {
                    break;
                }
                if etype == 0 && elen >= 8 {
                    if (r_u32(tbl, off.wrapping_add(4)) & 1) != 0 {
                        enabled_lapics = enabled_lapics.wrapping_add(1);
                    }
                } else if etype == 1 && elen >= 12 {
                    ioapics = ioapics.wrapping_add(1);
                } else if etype == 9 && elen >= 16 {
                    if (r_u32(tbl, off.wrapping_add(8)) & 1) != 0 {
                        enabled_x2apics = enabled_x2apics.wrapping_add(1);
                    }
                }
                off = off.wrapping_add(elen);
            }
            out.kv_hex("MADT: lapic=", lapic_addr);
            out.kv_hex(" flags=", madt_flags);
            out.kv_dec(" lapics=", enabled_lapics);
            out.kv_dec(" x2apics=", enabled_x2apics);
            out.kv_dec(" ioapics=", ioapics);
            out.nl();
        } else if sig_eq(sig, b"DMAR") {
            found_dmar = true;
            let haw = (r_u8(tbl, 36) as u64).wrapping_add(1);
            let dflags = r_u8(tbl, 37) as u64;
            out.kv_dec("DMAR (VT-d): PRESENT haw=", haw);
            out.kv_hex("b flags=", dflags);
            out.kv_dec(" len=", len as u64);
            out.nl();
            let mut off = 48usize;
            while off.wrapping_add(4) <= len {
                let rtype = r_u16(tbl, off);
                let rlen = r_u16(tbl, off.wrapping_add(2)) as usize;
                if rlen < 4 || off.wrapping_add(rlen) > len {
                    break;
                }
                if rtype == 0 && rlen >= 16 {
                    let drhd_flags = r_u8(tbl, off.wrapping_add(4)) as u64;
                    let seg = r_u16(tbl, off.wrapping_add(6)) as u64;
                    let reg_base = r_u64(tbl, off.wrapping_add(8));
                    out.kv_dec("  DRHD: seg=", seg);
                    out.kv_hex(" flags=", drhd_flags);
                    out.kv_dec(" all_pci=", drhd_flags & 1);
                    out.kv_hex(" reg_base=", reg_base);
                    out.nl();
                } else if rtype == 1 && rlen >= 24 {
                    let seg = r_u16(tbl, off.wrapping_add(6)) as u64;
                    let base = r_u64(tbl, off.wrapping_add(8));
                    let limit = r_u64(tbl, off.wrapping_add(16));
                    out.kv_dec("  RMRR: seg=", seg);
                    out.kv_hex(" ", base);
                    out.kv_hex("..=", limit);
                    out.s(" devs=[");
                    let end = off.wrapping_add(rlen);
                    let mut doff = off.wrapping_add(24);
                    let mut first = true;
                    while doff.wrapping_add(6) <= end {
                        let dtype = r_u8(tbl, doff) as u64;
                        let dlen = r_u8(tbl, doff.wrapping_add(1)) as usize;
                        if dlen < 6 || doff.wrapping_add(dlen) > end {
                            break;
                        }
                        let bus = r_u8(tbl, doff.wrapping_add(5));
                        if dlen >= 8 {
                            let dev = r_u8(tbl, doff.wrapping_add(6));
                            let fun = r_u8(tbl, doff.wrapping_add(7)) as u64;
                            if !first {
                                out.s(", ");
                            }
                            out.kv_dec("t", dtype);
                            out.s(":");
                            out.hex2(bus);
                            out.s(":");
                            out.hex2(dev);
                            out.s(".");
                            out.dec(fun);
                            first = false;
                        }
                        doff = doff.wrapping_add(dlen);
                    }
                    out.s("]\n");
                }
                off = off.wrapping_add(rlen);
            }
        }
    }
    if !found_mcfg {
        out.s("MCFG: NOT FOUND\n");
    }
    if !found_madt {
        out.s("MADT: NOT FOUND\n");
    }
    if !found_dmar {
        out.s("DMAR (VT-d): NOT PRESENT\n");
    }
}

// ---------------------------------------------------------------------------
// Bare-Metal SMI Rate & Pause Duration Probe (100% Read-Only)
// ---------------------------------------------------------------------------
#[inline(never)]
unsafe fn probe_smi(out: &mut Console, bs: &BootServices, tsc_hz: u64) {
    let s0 = rdmsr(0x34);
    let t0 = rdtsc();
    out.kv_dec("SMI_START: count=", s0);
    out.kv_dec(" tsc=", t0);
    out.nl();

    // Window 1: 3 seconds of UEFI Stall(1_000_000) to measure baseline SMI rate
    let mut prev_s = s0;
    let mut prev_t = t0;
    let mut sec = 1u64;
    while sec <= 3 {
        let _ = (bs.stall)(1_000_000);
        let cur_t = rdtsc();
        let cur_s = rdmsr(0x34);
        out.kv_dec("SMI_STALL_S", sec);
        out.kv_dec(": tsc_dt=", cur_t.wrapping_sub(prev_t));
        out.kv_dec(" smi_now=", cur_s);
        out.kv_dec(" smi_delta=", cur_s.wrapping_sub(prev_s));
        out.nl();
        prev_t = cur_t;
        prev_s = cur_s;
        sec = sec.wrapping_add(1);
    }

    // Window 2: 2 seconds of pure RDTSC spin watching for SMI jumps & worst-case pauses
    let spin_start_t = rdtsc();
    let spin_start_s = rdmsr(0x34);
    let spin_dur = tsc_hz.wrapping_mul(2);
    let thr_10us = tsc_hz / 100_000;
    let thr_100us = tsc_hz / 10_000;
    let thr_1ms = tsc_hz / 1_000;

    let mut last_t = spin_start_t;
    let mut last_s = spin_start_s;
    let mut max_gap = 0u64;
    let mut max_smi_gap = 0u64;
    let mut gt_10us = 0u64;
    let mut gt_100us = 0u64;
    let mut gt_1ms = 0u64;
    let mut smi_gap_cnt = 0usize;
    let mut iters = 0u64;
    let gaps_ptr = ptr::addr_of_mut!(SMI_GAPS) as *mut u64;

    loop {
        let now_t = rdtsc();
        let dt = now_t.wrapping_sub(last_t);
        last_t = now_t;

        if dt > max_gap {
            max_gap = dt;
        }
        if dt > thr_10us {
            gt_10us = gt_10us.wrapping_add(1);
        }
        if dt > thr_100us {
            gt_100us = gt_100us.wrapping_add(1);
        }
        if dt > thr_1ms {
            gt_1ms = gt_1ms.wrapping_add(1);
        }

        iters = iters.wrapping_add(1);
        if dt > thr_10us || (iters & 0xFFF) == 0 {
            let now_s = rdmsr(0x34);
            if now_s != last_s {
                if dt > max_smi_gap {
                    max_smi_gap = dt;
                }
                if smi_gap_cnt < 16 {
                    *gaps_ptr.add(smi_gap_cnt) = dt;
                    smi_gap_cnt = smi_gap_cnt.wrapping_add(1);
                }
                last_s = now_s;
            }
        }

        if now_t.wrapping_sub(spin_start_t) >= spin_dur {
            break;
        }
    }

    let spin_end_t = rdtsc();
    let spin_end_s = rdmsr(0x34);
    out.kv_dec("SMI_SPIN_2S: elapsed_tsc=", spin_end_t.wrapping_sub(spin_start_t));
    out.kv_dec(" smi_delta=", spin_end_s.wrapping_sub(spin_start_s));
    out.kv_dec(" max_gap_tsc=", max_gap);
    out.kv_dec(" max_smi_gap_tsc=", max_smi_gap);
    out.kv_dec(" gt10u=", gt_10us);
    out.kv_dec(" gt100u=", gt_100us);
    out.kv_dec(" gt1m=", gt_1ms);
    out.nl();

    if smi_gap_cnt > 0 {
        out.s("SMI_GAP_SAMPLES_TSC:");
        let mut g = 0usize;
        while g < smi_gap_cnt {
            out.s(" ");
            out.dec(*gaps_ptr.add(g));
            g = g.wrapping_add(1);
        }
        out.nl();
    }
}

#[no_mangle]
pub extern "efiapi" fn efi_main(image_handle: *mut c_void, st_raw: *mut c_void) -> usize {
    unsafe {
        let st = &*(st_raw as *const SystemTable);
        let bs = &*st.boot_services;
        let rt = &*st.runtime_services;
        let _ = (bs.set_watchdog_timer)(0, 0, 0, ptr::null());

        let (max_leaf, b0, c0, d0) = cpuid(0, 0);
        let (eax1, ebx1, ecx1, _edx1) = cpuid(1, 0);
        let hypervisor = ((ecx1 >> 31) & 1) != 0;

        let mut out = Console { con_out: st.con_out };
        if !hypervisor {
            let _ = ((*st.con_out).clear_screen)(st.con_out);
        }

        out.s("=== CreateOS v2 M1 Bare-Metal Probe v2 (READ-ONLY) ===\n");

        let mut vendor = [0u8; 12];
        let vp = vendor.as_mut_ptr();
        let mut k = 0usize;
        while k < 4 {
            let sh = k << 3;
            *vp.add(k) = ((b0 >> sh) & 0xFF) as u8;
            *vp.add(k.wrapping_add(4)) = ((d0 >> sh) & 0xFF) as u8;
            *vp.add(k.wrapping_add(8)) = ((c0 >> sh) & 0xFF) as u8;
            k = k.wrapping_add(1);
        }
        let is_intel = vendor[0] == b'G'
            && vendor[1] == b'e'
            && vendor[2] == b'n'
            && vendor[3] == b'u'
            && vendor[7] == b'I'
            && vendor[8] == b'n'
            && vendor[9] == b't'
            && vendor[10] == b'e'
            && vendor[11] == b'l';
        let stepping = (eax1 & 0xF) as u64;
        let base_model = ((eax1 >> 4) & 0xF) as u64;
        let base_family = ((eax1 >> 8) & 0xF) as u64;
        let ext_model = ((eax1 >> 16) & 0xF) as u64;
        let ext_family = ((eax1 >> 20) & 0xFF) as u64;
        let family = if base_family == 0xF {
            base_family.wrapping_add(ext_family)
        } else {
            base_family
        };
        let model = if base_family == 6 || base_family == 0xF {
            (ext_model << 4) | base_model
        } else {
            base_model
        };
        let bsp_apic_id = ((ebx1 >> 24) & 0xFF) as u64;

        out.s("CPU: ");
        out.bytes_ptr(vendor.as_ptr(), 12);
        out.kv_hex(" fam=", family);
        out.kv_hex(" mod=", model);
        out.kv_dec(" step=", stepping);
        out.kv_hex(" max_leaf=", max_leaf as u64);
        out.kv_dec(" hv=", hypervisor as u64);
        out.kv_dec(" bsp_apic=", bsp_apic_id);
        out.nl();

        let tsc_deadline = ((ecx1 >> 24) & 1) as u64;
        let x2apic_cap = ((ecx1 >> 21) & 1) as u64;
        let (max_ext, _, _, _) = cpuid(0x8000_0000, 0);
        let inv_tsc = if max_ext >= 0x8000_0007 {
            ((cpuid(0x8000_0007, 0).3 >> 8) & 1) as u64
        } else {
            0
        };
        let (avx2, rdt_a, hybrid_flag) = if max_leaf >= 7 {
            let (_, b7, _, d7) = cpuid(7, 0);
            ((((b7 >> 5) & 1) as u64), (((b7 >> 15) & 1) as u64), (((d7 >> 15) & 1) as u64))
        } else {
            (0, 0, 0)
        };
        out.kv_dec("CAPS: inv_tsc=", inv_tsc);
        out.kv_dec(" tsc_deadline=", tsc_deadline);
        out.kv_dec(" x2apic=", x2apic_cap);
        out.kv_dec(" avx2=", avx2);
        out.kv_dec(" rdt_a_cat=", rdt_a);
        out.kv_dec(" hybrid=", hybrid_flag);
        out.nl();

        if max_leaf >= 0x1A {
            let (a1a, _, _, _) = cpuid(0x1A, 0);
            let ctype = ((a1a >> 24) & 0xFF) as u64;
            let cname = match ctype {
                0x40 => "P-core",
                0x20 => "E-core",
                0 => "non-hybrid",
                _ => "other",
            };
            out.kv_hex("HYBRID_BSP: leaf1A=", a1a as u64);
            out.kv_hex(" type=", ctype);
            out.s(" (");
            out.s(cname);
            out.s(")\n");
        }

        let mut tsc_hz = 2_918_400_000u64;
        if max_leaf >= 0x15 {
            let (a15, b15, c15, _) = cpuid(0x15, 0);
            out.kv_dec("TSC_LEAF15: denom=", a15 as u64);
            out.kv_dec(" numer=", b15 as u64);
            out.kv_dec(" crystal_hz=", c15 as u64);
            out.nl();
            if a15 != 0 && b15 != 0 && c15 != 0 {
                tsc_hz = ((c15 as u64).wrapping_mul(b15 as u64)) / (a15 as u64);
            }
        }
        if max_leaf >= 0x16 {
            let (a16, b16, c16, _) = cpuid(0x16, 0);
            out.kv_dec("CPU_LEAF16: base_mhz=", (a16 & 0xFFFF) as u64);
            out.kv_dec(" max_mhz=", (b16 & 0xFFFF) as u64);
            out.kv_dec(" bus_mhz=", (c16 & 0xFFFF) as u64);
            out.nl();
        }

        let cr0 = read_cr0();
        let cr3 = read_cr3();
        let cr4 = read_cr4();
        let rflags = read_rflags();
        let (gdtr_base, gdtr_lim) = read_gdtr();
        let (idtr_base, idtr_lim) = read_idtr();
        let efer = rdmsr(0xC000_0080);
        let pat = rdmsr(0x277);
        let apic_base = rdmsr(0x1B);

        out.kv_hex("CR0=", cr0);
        out.kv_dec(" (PE=", cr0 & 1);
        out.kv_dec(" MP=", (cr0 >> 1) & 1);
        out.kv_dec(" EM=", (cr0 >> 2) & 1);
        out.kv_dec(" TS=", (cr0 >> 3) & 1);
        out.kv_dec(" WP=", (cr0 >> 16) & 1);
        out.kv_dec(" PG=", (cr0 >> 31) & 1);
        out.s(")\n");

        out.kv_hex("CR3=", cr3);
        out.kv_hex(" RFLAGS=", rflags);
        out.kv_dec(" (IF=", (rflags >> 9) & 1);
        out.s(")\n");

        out.kv_hex("CR4=", cr4);
        out.kv_dec(" (PGE=", (cr4 >> 7) & 1);
        out.kv_dec(" OSFXSR=", (cr4 >> 9) & 1);
        out.kv_dec(" OSXMM=", (cr4 >> 10) & 1);
        out.kv_dec(" LA57=", (cr4 >> 12) & 1);
        out.kv_dec(" OSXSAVE=", (cr4 >> 18) & 1);
        out.kv_dec(" SMEP=", (cr4 >> 20) & 1);
        out.kv_dec(" SMAP=", (cr4 >> 21) & 1);
        out.kv_dec(" CET=", (cr4 >> 23) & 1);
        out.kv_dec(" PKS=", (cr4 >> 24) & 1);
        out.kv_dec(" FRED=", (cr4 >> 32) & 1);
        out.s(")\n");

        out.kv_hex("EFER=", efer);
        out.kv_dec(" (SCE=", efer & 1);
        out.kv_dec(" LME=", (efer >> 8) & 1);
        out.kv_dec(" LMA=", (efer >> 10) & 1);
        out.kv_dec(" NXE=", (efer >> 11) & 1);
        out.s(")\n");

        out.kv_hex("GDTR: base=", gdtr_base);
        out.kv_hex(" lim=", gdtr_lim as u64);
        out.kv_hex(" IDTR: base=", idtr_base);
        out.kv_hex(" lim=", idtr_lim as u64);
        out.nl();

        out.kv_hex("PAT=", pat);
        out.s(" [");
        let mut p_idx = 0usize;
        while p_idx < 8 {
            if p_idx > 0 {
                out.s(" ");
            }
            out.dec(p_idx as u64);
            out.s(":");
            out.s(pat_name(((pat >> (p_idx << 3)) & 0xFF) as u8));
            p_idx = p_idx.wrapping_add(1);
        }
        out.s("]\n");

        let apic_phys = apic_base & 0xFFFF_FFFF_FFFF_F000;
        let apic_x2 = (apic_base >> 10) & 1;
        let apic_en = (apic_base >> 11) & 1;
        out.kv_hex("APIC_BASE=", apic_base);
        out.kv_hex(" (base=", apic_phys);
        out.kv_dec(" BSP=", (apic_base >> 8) & 1);
        out.kv_dec(" x2APIC=", apic_x2);
        out.kv_dec(" EN=", apic_en);
        out.s(")\n");

        if apic_en == 1 && apic_x2 == 0 && apic_phys != 0 {
            let svr = ptr::read_volatile((apic_phys.wrapping_add(0xF0)) as *const u32) as u64;
            let lvt_t = ptr::read_volatile((apic_phys.wrapping_add(0x320)) as *const u32) as u64;
            let init_c = ptr::read_volatile((apic_phys.wrapping_add(0x380)) as *const u32) as u64;
            let div_c = ptr::read_volatile((apic_phys.wrapping_add(0x3E0)) as *const u32) as u64;
            out.kv_hex("LAPIC_RO: svr=", svr);
            out.kv_hex(" lvt_timer=", lvt_t);
            out.kv_hex(" init_cnt=", init_c);
            out.kv_hex(" div_cfg=", div_c);
            out.nl();
        }

        let mut gop_raw: *mut c_void = ptr::null_mut();
        let gop_st = (bs.locate_protocol)(&GOP_GUID, ptr::null_mut(), &mut gop_raw);
        if gop_st == 0 && !gop_raw.is_null() {
            let gop = &*(gop_raw as *const GraphicsOutputProtocol);
            let mode = &*gop.mode;
            let info = &*mode.info;
            out.kv_hex("GOP: fb=", mode.frame_buffer_base);
            out.kv_hex(" size=", mode.frame_buffer_size as u64);
            out.kv_dec(" ", info.h_res as u64);
            out.kv_dec("x", info.v_res as u64);
            out.kv_dec(" ppsl=", info.pixels_per_scan_line as u64);
            out.kv_dec(" fmt=", info.pixel_format as u64);
            out.kv_dec(" mode=", mode.mode as u64);
            out.kv_dec("/", mode.max_mode as u64);
            out.nl();
        } else {
            out.kv_hex("GOP: status=", gop_st as u64);
            out.nl();
        }

        probe_memory_map(&mut out, bs);
        probe_acpi(&mut out, st);

        if is_intel && !hypervisor && family == 6 {
            probe_smi(&mut out, bs, tsc_hz);
        } else {
            out.s("SMI_PROBE: skipped (hypervisor or non-Intel-fam6)\n");
        }

        out.s("=== M1 PROBE COMPLETE ===\n");

        let (fcode, fwritten, freadback) = write_log_to_boot_vol(image_handle, bs);
        out.kv_dec("FILE_WRITE: code=", fcode);
        out.kv_dec(" written=", fwritten as u64);
        out.kv_dec(" readback=", freadback as u64);
        out.nl();

        if hypervisor {
            out.s("VM: shutting down via ResetSystem(RESET_SHUTDOWN)\n");
            (rt.reset_system)(RESET_SHUTDOWN, 0, 0, ptr::null());
        } else {
            out.s("BARE METAL: rebooting back to Windows in 4s...\n");
            let mut s = 0usize;
            while s < 4 {
                let _ = (bs.stall)(1_000_000);
                s = s.wrapping_add(1);
            }
            (rt.reset_system)(RESET_COLD, 0, 0, ptr::null());
        }
    }
    0
}
