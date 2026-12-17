//! CreateOS v2 — M1b Read-Only Bare-Metal Security Hardware Probe
//!
//! Strictly READ-ONLY to hardware state (never calls ExitBootServices, never writes CR0/CR3/CR4/MSRs/PCI/APIC).
//! Writes complete report to `\m1b-probe-out.txt` on the boot volume + UEFI console / QEMU serial,
//! then cleanly shuts down (VM) or cold-reboots back to Windows (bare metal).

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

#[no_mangle]
pub extern "C" fn __CxxFrameHandler3() -> ! {
    loop {
        unsafe { asm!("hlt", options(nomem, nostack, preserves_flags)) };
    }
}

#[allow(suspicious_runtime_symbol_definitions)]
#[no_mangle]
pub unsafe extern "C" fn memcmp(s1: *const u8, s2: *const u8, n: usize) -> i32 {
    let mut i = 0usize;
    while i < n {
        let a = *s1.add(i);
        let b = *s2.add(i);
        if a != b {
            return (a as i32) - (b as i32);
        }
        i = i.wrapping_add(1);
    }
    0
}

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

const LOG_CAP: usize = 32768;
static mut LOG_BUF: [u8; LOG_CAP] = [0u8; LOG_CAP];
static mut LOG_LEN: usize = 0;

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

const ACPI_20_GUID: Guid = Guid {
    d1: 0x8868e871, d2: 0xe4f1, d3: 0x11d3,
    d4: [0xbc, 0x22, 0x00, 0x80, 0xc7, 0x3c, 0x88, 0x81],
};
const ACPI_10_GUID: Guid = Guid {
    d1: 0xeb9d2d30, d2: 0x2d88, d3: 0x11d3,
    d4: [0x9a, 0x16, 0x00, 0x90, 0x27, 0x3f, 0xc1, 0x4d],
};
const LOADED_IMAGE_GUID: Guid = Guid {
    d1: 0x5b1b31a1, d2: 0x9562, d3: 0x11d2,
    d4: [0x8e, 0x3f, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b],
};
const SIMPLE_FS_GUID: Guid = Guid {
    d1: 0x964e5b22, d2: 0x6459, d3: 0x11d2,
    d4: [0x8e, 0x39, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b],
};
const GOP_GUID: Guid = Guid {
    d1: 0x9042a9de, d2: 0x23dc, d3: 0x4a38,
    d4: [0x96, 0xfb, 0x7a, 0xde, 0xd0, 0x80, 0x51, 0x6a],
};
const EDID_ACTIVE_GUID: Guid = Guid {
    d1: 0xbd8c1056, d2: 0x9f36, d3: 0x44ec,
    d4: [0x92, 0xa8, 0xa6, 0x33, 0x7f, 0x81, 0x79, 0x86],
};
const EDID_DISCOVERED_GUID: Guid = Guid {
    d1: 0x1c0c34f6, d2: 0xd380, d3: 0x41fa,
    d4: [0xa0, 0x49, 0x8a, 0xd0, 0x6c, 0x1a, 0x66, 0xaa],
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
pub struct SystemTable {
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

#[repr(C)]
struct LoadedImageProtocol {
    revision: u32,
    _pad: u32,
    parent_handle: *mut c_void,
    system_table: *mut c_void,
    device_handle: *mut c_void,
}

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

#[repr(C)]
struct EdidProtocol {
    size_of_edid: u32,
    _pad: u32,
    edid: *const u8,
}

const _: () = assert!(offset_of!(SystemTable, boot_services) == 96);
const _: () = assert!(offset_of!(BootServices, locate_protocol) == 24 + 37 * 8);

const RESET_COLD: u32 = 0;
const RESET_SHUTDOWN: u32 = 2;
const FILE_MODE_READ: u64 = 1;
const FILE_MODE_WRITE: u64 = 2;
const FILE_MODE_CREATE: u64 = 0x8000_0000_0000_0000;

// `\m1b-probe-out.txt\0` in UTF-16LE
const OUT_FILE_NAME: [u16; 19] = [
    b'\\' as u16, b'm' as u16, b'1' as u16, b'b' as u16, b'-' as u16, b'p' as u16,
    b'r' as u16, b'o' as u16, b'b' as u16, b'e' as u16, b'-' as u16, b'o' as u16,
    b'u' as u16, b't' as u16, b'.' as u16, b't' as u16, b'x' as u16, b't' as u16, 0,
];

// ---------------------------------------------------------------------------
// Output helper (logs to static buffer + UEFI console)
// ---------------------------------------------------------------------------
struct Out {
    con: *mut SimpleTextOutput,
}

impl Out {
    unsafe fn put_byte(&mut self, b: u8) {
        let len = ptr::read(ptr::addr_of!(LOG_LEN));
        if len < LOG_CAP {
            ptr::write((ptr::addr_of_mut!(LOG_BUF) as *mut u8).add(len), b);
            ptr::write(ptr::addr_of_mut!(LOG_LEN), len.wrapping_add(1));
        }
        if !self.con.is_null() {
            if b == b'\n' {
                let crlf: [u16; 3] = [b'\r' as u16, b'\n' as u16, 0];
                let _ = ((*self.con).output_string)(self.con, crlf.as_ptr());
            } else {
                let u: [u16; 2] = [b as u16, 0];
                let _ = ((*self.con).output_string)(self.con, u.as_ptr());
            }
        }
    }

    unsafe fn s(&mut self, msg: &str) {
        let bytes = msg.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            self.put_byte(*bytes.as_ptr().add(i));
            i = i.wrapping_add(1);
        }
    }

    unsafe fn nl(&mut self) {
        self.put_byte(b'\n');
    }

    unsafe fn hex(&mut self, v: u64) {
        const H: &[u8; 16] = b"0123456789abcdef";
        self.s("0x");
        let mut started = false;
        let mut shift = 60i32;
        while shift >= 0 {
            let d = ((v >> (shift as u32)) & 0xF) as usize;
            if d != 0 || started || shift == 0 {
                self.put_byte(*H.as_ptr().add(d & 0xF));
                started = true;
            }
            shift = shift.wrapping_sub(4);
        }
    }

    unsafe fn hex16(&mut self, v: u64) {
        const H: &[u8; 16] = b"0123456789abcdef";
        self.s("0x");
        let mut shift = 60i32;
        while shift >= 0 {
            let d = ((v >> (shift as u32)) & 0xF) as usize;
            self.put_byte(*H.as_ptr().add(d & 0xF));
            shift = shift.wrapping_sub(4);
        }
    }

    unsafe fn dec(&mut self, mut v: u64) {
        if v == 0 {
            self.put_byte(b'0');
            return;
        }
        let mut buf = [0u8; 20];
        let mut i = 0usize;
        while v > 0 && i < 20 {
            *buf.as_mut_ptr().add(i) = b'0'.wrapping_add((v % 10) as u8);
            v /= 10;
            i = i.wrapping_add(1);
        }
        while i > 0 {
            i = i.wrapping_sub(1);
            self.put_byte(*buf.as_ptr().add(i));
        }
    }

    unsafe fn kv_hex(&mut self, k: &str, v: u64) {
        self.s(k);
        self.hex(v);
    }

    unsafe fn kv_dec(&mut self, k: &str, v: u64) {
        self.s(k);
        self.dec(v);
    }
}

// ---------------------------------------------------------------------------
// Low-level read-only CPU / MSR helpers
// ---------------------------------------------------------------------------
#[inline(always)]
unsafe fn cpuid(leaf: u32, subleaf: u32) -> (u32, u32, u32, u32) {
    let eax: u32;
    let ebx_out: u64;
    let ecx: u32;
    let edx: u32;
    asm!(
        "mov rsi, rbx",
        "cpuid",
        "xchg rsi, rbx",
        inout("eax") leaf => eax,
        inout("ecx") subleaf => ecx,
        out("rsi") ebx_out,
        lateout("edx") edx,
        options(nomem, nostack, preserves_flags)
    );
    (eax, ebx_out as u32, ecx, edx)
}

#[inline(always)]
unsafe fn rdmsr(msr: u32) -> u64 {
    let lo: u32;
    let hi: u32;
    asm!("rdmsr", in("ecx") msr, out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags));
    ((hi as u64) << 32) | (lo as u64)
}

#[repr(C, packed)]
struct DescPtr {
    limit: u16,
    base: u64,
}

unsafe fn probe_selectors_and_gdt(out: &mut Out) {
    let (cr0, cr3, cr4, rflags): (u64, u64, u64, u64);
    asm!("mov {}, cr0", out(reg) cr0, options(nomem, nostack, preserves_flags));
    asm!("mov {}, cr3", out(reg) cr3, options(nomem, nostack, preserves_flags));
    asm!("mov {}, cr4", out(reg) cr4, options(nomem, nostack, preserves_flags));
    asm!("pushfq; pop {}", out(reg) rflags, options(nomem));
    out.kv_hex("CTRL_REGS: cr0=", cr0);
    out.kv_hex(" cr3=", cr3);
    out.kv_hex(" cr4=", cr4);
    out.kv_hex(" rflags=", rflags);
    out.nl();

    let (cs, ds, es, fs, gs, ss, tr, ldtr): (u16, u16, u16, u16, u16, u16, u16, u16);
    let mut gdtr = DescPtr { limit: 0, base: 0 };
    let mut idtr = DescPtr { limit: 0, base: 0 };
    asm!("mov {0:x}, cs", out(reg) cs, options(nomem, nostack, preserves_flags));
    asm!("mov {0:x}, ds", out(reg) ds, options(nomem, nostack, preserves_flags));
    asm!("mov {0:x}, es", out(reg) es, options(nomem, nostack, preserves_flags));
    asm!("mov {0:x}, fs", out(reg) fs, options(nomem, nostack, preserves_flags));
    asm!("mov {0:x}, gs", out(reg) gs, options(nomem, nostack, preserves_flags));
    asm!("mov {0:x}, ss", out(reg) ss, options(nomem, nostack, preserves_flags));
    asm!("str {0:x}", out(reg) tr, options(nomem, nostack, preserves_flags));
    asm!("sldt {0:x}", out(reg) ldtr, options(nomem, nostack, preserves_flags));
    asm!("sgdt [{}]", in(reg) &mut gdtr, options(nostack, preserves_flags));
    asm!("sidt [{}]", in(reg) &mut idtr, options(nostack, preserves_flags));

    out.kv_hex("UEFI_SELS: cs=", cs as u64);
    out.kv_hex(" ds=", ds as u64);
    out.kv_hex(" es=", es as u64);
    out.kv_hex(" fs=", fs as u64);
    out.kv_hex(" gs=", gs as u64);
    out.kv_hex(" ss=", ss as u64);
    out.kv_hex(" tr=", tr as u64);
    out.kv_hex(" ldtr=", ldtr as u64);
    out.nl();

    let gbase = ptr::read_unaligned(ptr::addr_of!(gdtr.base));
    let glim = ptr::read_unaligned(ptr::addr_of!(gdtr.limit));
    let ibase = ptr::read_unaligned(ptr::addr_of!(idtr.base));
    let ilim = ptr::read_unaligned(ptr::addr_of!(idtr.limit));
    out.kv_hex("GDTR: base=", gbase);
    out.kv_hex(" lim=", glim as u64);
    out.kv_hex(" IDTR: base=", ibase);
    out.kv_hex(" lim=", ilim as u64);
    out.nl();

    let count = ((glim as usize).wrapping_add(1) / 8).min(12);
    let mut i = 0usize;
    while i < count {
        let entry = ptr::read_volatile((gbase as *const u64).add(i));
        out.kv_dec("  GDT[", i as u64);
        out.kv_hex("] sel=", (i.wrapping_mul(8)) as u64);
        out.s(" raw=");
        out.hex16(entry);
        out.nl();
        i = i.wrapping_add(1);
    }
}

unsafe fn probe_cpuid_and_msrs(out: &mut Out) -> bool {
    let (max_leaf, v_b, v_c, v_d) = cpuid(0, 0);
    let is_intel = v_b == 0x756e_6547 && v_d == 0x4965_6e69 && v_c == 0x6c65_746e;
    let (l1_a, _, l1_c, l1_d) = cpuid(1, 0);
    let has_msr = ((l1_d >> 5) & 1) != 0;
    let has_apic = ((l1_d >> 9) & 1) != 0;
    let has_sep = ((l1_d >> 11) & 1) != 0;
    let has_mtrr = ((l1_d >> 12) & 1) != 0;
    let hypervisor = ((l1_c >> 31) & 1) != 0;

    out.kv_hex("CPUID_01: eax=", l1_a as u64);
    out.kv_hex(" ecx=", l1_c as u64);
    out.kv_hex(" edx=", l1_d as u64);
    out.kv_dec(" hv=", hypervisor as u64);
    out.kv_dec(" pcid=", ((l1_c >> 17) & 1) as u64);
    out.kv_dec(" tsc_dl=", ((l1_c >> 24) & 1) as u64);
    out.kv_dec(" xsave=", ((l1_c >> 26) & 1) as u64);
    out.kv_dec(" osxsave=", ((l1_c >> 27) & 1) as u64);
    out.kv_dec(" avx=", ((l1_c >> 28) & 1) as u64);
    out.nl();

    let mut has_arch_cap = false;
    let mut has_ibrs_ibpb = false;

    if max_leaf >= 7 {
        let (l7_max, l7_b, l7_c, l7_d) = cpuid(7, 0);
        let has_md_clear = ((l7_d >> 10) & 1) != 0;
        has_ibrs_ibpb = ((l7_d >> 26) & 1) != 0;
        has_arch_cap = ((l7_d >> 29) & 1) != 0;
        out.kv_dec("CPUID_07_0: max_sub=", l7_max as u64);
        out.kv_hex(" ebx=", l7_b as u64);
        out.kv_hex(" ecx=", l7_c as u64);
        out.kv_hex(" edx=", l7_d as u64);
        out.nl();
        out.kv_dec("  SEC_FEATS: fsgsbase=", (l7_b & 1) as u64);
        out.kv_dec(" avx2=", ((l7_b >> 5) & 1) as u64);
        out.kv_dec(" smep=", ((l7_b >> 7) & 1) as u64);
        out.kv_dec(" invpcid=", ((l7_b >> 10) & 1) as u64);
        out.kv_dec(" smap=", ((l7_b >> 20) & 1) as u64);
        out.kv_dec(" umip=", ((l7_c >> 2) & 1) as u64);
        out.kv_dec(" pku=", ((l7_c >> 3) & 1) as u64);
        out.kv_dec(" cet_ss=", ((l7_c >> 7) & 1) as u64);
        out.kv_dec(" la57=", ((l7_c >> 16) & 1) as u64);
        out.kv_dec(" md_clear=", has_md_clear as u64);
        out.kv_dec(" ibrs_ibpb=", has_ibrs_ibpb as u64);
        out.kv_dec(" stibp=", ((l7_d >> 27) & 1) as u64);
        out.kv_dec(" l1d_flush=", ((l7_d >> 28) & 1) as u64);
        out.kv_dec(" arch_cap=", has_arch_cap as u64);
        out.kv_dec(" core_cap=", ((l7_d >> 30) & 1) as u64);
        out.kv_dec(" ssbd=", ((l7_d >> 31) & 1) as u64);
        out.nl();

        if l7_max >= 2 {
            let (_, _, _, l72_d) = cpuid(7, 2);
            out.kv_hex("CPUID_07_2: edx=", l72_d as u64);
            out.kv_dec(" psfd=", (l72_d & 1) as u64);
            out.kv_dec(" ipred_ctrl=", ((l72_d >> 1) & 1) as u64);
            out.kv_dec(" rrsba_ctrl=", ((l72_d >> 2) & 1) as u64);
            out.kv_dec(" bhi_ctrl=", ((l72_d >> 4) & 1) as u64);
            out.kv_dec(" mcdt_no=", ((l72_d >> 5) & 1) as u64);
            out.nl();
        }
    }

    if max_leaf >= 0xD {
        let (xd0_a, xd0_b, xd0_c, xd0_d) = cpuid(0xD, 0);
        let (xd1_a, xd1_b, _, _) = cpuid(0xD, 1);
        let xcr0_mask = ((xd0_d as u64) << 32) | (xd0_a as u64);
        out.kv_hex("CPUID_0D: xcr0_mask=", xcr0_mask);
        out.kv_dec(" cur_sz=", xd0_b as u64);
        out.kv_dec(" max_sz=", xd0_c as u64);
        out.kv_hex(" sub1_eax=", xd1_a as u64);
        out.kv_dec(" sub1_sz=", xd1_b as u64);
        out.nl();
    }

    let (ext_max, _, _, _) = cpuid(0x8000_0000, 0);
    let has_lm = if ext_max >= 0x8000_0001 {
        let (_, _, _, e1_d) = cpuid(0x8000_0001, 0);
        ((e1_d >> 29) & 1) != 0
    } else {
        false
    };
    if ext_max >= 0x8000_0008 {
        let (a8, _, _, _) = cpuid(0x8000_0008, 0);
        out.kv_dec("CPUID_80000008: phys_bits=", (a8 & 0xFF) as u64);
        out.kv_dec(" virt_bits=", ((a8 >> 8) & 0xFF) as u64);
        out.nl();
    }

    // Read-only MSRs strictly guarded by CPUID feature bits.
    let apic_base = if has_msr && has_apic { rdmsr(0x1B) } else { 0 };
    let efer = if has_msr && has_lm { rdmsr(0xC000_0080) } else { 0 };
    let sysenter_cs = if has_msr && has_sep { rdmsr(0x174) } else { 0 };
    let mtrrcap = if has_msr && has_mtrr { rdmsr(0xFE) } else { 0 };
    let mtrr_def = if has_msr && has_mtrr { rdmsr(0x2FF) } else { 0 };
    let ucode = if has_msr && is_intel { rdmsr(0x8B) >> 32 } else { 0 };

    out.kv_hex("MSR_APIC_BASE=", apic_base);
    out.kv_dec(" x2apic=", (apic_base >> 10) & 1);
    out.kv_hex(" EFER=", efer);
    out.kv_hex(" SYSENTER_CS=", sysenter_cs);
    out.kv_hex(" UCODE_REV=", ucode);
    out.nl();

    out.kv_hex("MSR_MTRRCAP=", mtrrcap);
    out.kv_dec(" vcnt=", mtrrcap & 0xFF);
    out.kv_dec(" wc=", (mtrrcap >> 10) & 1);
    out.kv_hex(" MTRR_DEF=", mtrr_def);
    out.nl();

    if has_msr && has_arch_cap {
        let ac = rdmsr(0x10A);
        out.kv_hex("MSR_ARCH_CAP=", ac);
        out.kv_dec(" rdcl_no=", ac & 1);
        out.kv_dec(" ibrs_all=", (ac >> 1) & 1);
        out.kv_dec(" rsba=", (ac >> 2) & 1);
        out.kv_dec(" skip_l1dfl=", (ac >> 3) & 1);
        out.kv_dec(" ssb_no=", (ac >> 4) & 1);
        out.kv_dec(" mds_no=", (ac >> 5) & 1);
        out.kv_dec(" pschange_mc_no=", (ac >> 6) & 1);
        out.kv_dec(" taa_no=", (ac >> 8) & 1);
        out.kv_dec(" pbrsb_no=", (ac >> 24) & 1);
        out.nl();
    } else {
        out.s("MSR_ARCH_CAP=NOT_SUPPORTED\n");
    }

    if has_msr && has_ibrs_ibpb {
        let sc = rdmsr(0x48);
        out.kv_hex("MSR_SPEC_CTRL=", sc);
        out.nl();
    }

    if !hypervisor && has_msr && is_intel {
        let misc = rdmsr(0x1A0);
        let smi0 = rdmsr(0x34);
        out.kv_hex("MSR_MISC_ENABLE=", misc);
        out.kv_dec(" MSR_SMI_COUNT=", smi0);
        out.nl();
    }

    hypervisor
}

unsafe fn sig_eq(p: *const u8, sig: &[u8; 4]) -> bool {
    *p == sig[0] && *p.add(1) == sig[1] && *p.add(2) == sig[2] && *p.add(3) == sig[3]
}

unsafe fn find_acpi_table(st: &SystemTable, target: &[u8; 4]) -> Option<*const u8> {
    let mut rsdp: *const u8 = ptr::null();
    let mut i = 0usize;
    while i < st.number_of_table_entries {
        let ct = &*st.configuration_table.add(i);
        if guid_eq(&ct.vendor_guid, &ACPI_20_GUID) {
            rsdp = ct.vendor_table as *const u8;
            break;
        }
        if rsdp.is_null() && guid_eq(&ct.vendor_guid, &ACPI_10_GUID) {
            rsdp = ct.vendor_table as *const u8;
        }
        i = i.wrapping_add(1);
    }
    if rsdp.is_null() {
        return None;
    }
    let rev = *rsdp.add(15);
    if rev >= 2 {
        let xsdt = ptr::read_unaligned(rsdp.add(24) as *const u64) as *const u8;
        if !xsdt.is_null() {
            let len = ptr::read_unaligned(xsdt.add(4) as *const u32) as usize;
            let n = len.saturating_sub(36) / 8;
            let mut k = 0usize;
            while k < n {
                let tbl = ptr::read_unaligned(xsdt.add(36usize.wrapping_add(k.wrapping_mul(8))) as *const u64) as *const u8;
                if !tbl.is_null() && sig_eq(tbl, target) {
                    return Some(tbl);
                }
                k = k.wrapping_add(1);
            }
        }
    }
    let rsdt = ptr::read_unaligned(rsdp.add(16) as *const u32) as usize as *const u8;
    if !rsdt.is_null() {
        let len = ptr::read_unaligned(rsdt.add(4) as *const u32) as usize;
        let n = len.saturating_sub(36) / 4;
        let mut k = 0usize;
        while k < n {
            let tbl = ptr::read_unaligned(rsdt.add(36usize.wrapping_add(k.wrapping_mul(4))) as *const u32) as usize as *const u8;
            if !tbl.is_null() && sig_eq(tbl, target) {
                return Some(tbl);
            }
            k = k.wrapping_add(1);
        }
    }
    None
}

unsafe fn probe_dmar_hw(out: &mut Out, st: &SystemTable) {
    let dmar = match find_acpi_table(st, b"DMAR") {
        Some(p) => p,
        None => {
            out.s("DMAR_HW: NOT_PRESENT\n");
            return;
        }
    };
    let total_len = ptr::read_unaligned(dmar.add(4) as *const u32) as usize;
    let haw = (*dmar.add(36) as u64).wrapping_add(1);
    let flags = *dmar.add(37) as u64;
    out.kv_dec("DMAR_HW: len=", total_len as u64);
    out.kv_dec(" haw=", haw);
    out.kv_hex(" flags=", flags);
    out.nl();

    let mut off = 48usize;
    let mut drhd_idx = 0u64;
    while total_len.saturating_sub(off) >= 4 {
        let rtype = ptr::read_unaligned(dmar.add(off) as *const u16);
        let rlen = ptr::read_unaligned(dmar.add(off.wrapping_add(2)) as *const u16) as usize;
        if rlen < 4 || rlen > total_len.saturating_sub(off) {
            break;
        }
        if rtype == 0 && rlen >= 16 {
            let dflags = *dmar.add(off.wrapping_add(4)) as u64;
            let seg = ptr::read_unaligned(dmar.add(off.wrapping_add(6)) as *const u16) as u64;
            let base = ptr::read_unaligned(dmar.add(off.wrapping_add(8)) as *const u64);
            let ver = ptr::read_volatile(base as *const u32) as u64;
            let cap = ptr::read_volatile((base.wrapping_add(0x08)) as *const u64);
            let ecap = ptr::read_volatile((base.wrapping_add(0x10)) as *const u64);
            let gsts = ptr::read_volatile((base.wrapping_add(0x1C)) as *const u32) as u64;
            let rtaddr = ptr::read_volatile((base.wrapping_add(0x20)) as *const u64);
            let fsts = ptr::read_volatile((base.wrapping_add(0x34)) as *const u32) as u64;
            let irta = ptr::read_volatile((base.wrapping_add(0xB8)) as *const u64);

            out.kv_dec("  DRHD#", drhd_idx);
            out.kv_hex(" base=", base);
            out.kv_dec(" incl_all=", dflags & 1);
            out.kv_dec(" seg=", seg);
            out.kv_hex(" ver=", ver);
            out.nl();
            out.s("    cap="); out.hex16(cap);
            out.kv_hex(" sagaw=", (cap >> 8) & 0x1F);
            out.kv_dec(" mgaw=", ((cap >> 16) & 0x3F).wrapping_add(1));
            out.kv_dec(" nfr=", ((cap >> 40) & 0xFF).wrapping_add(1));
            out.kv_dec(" fro=", ((cap >> 24) & 0x3FF).wrapping_mul(16));
            out.kv_dec(" zlr=", (cap >> 22) & 1);
            out.kv_hex(" sllps=", (cap >> 34) & 0xF);
            out.nl();
            out.s("    ecap="); out.hex16(ecap);
            out.kv_dec(" c=", ecap & 1);
            out.kv_dec(" qi=", (ecap >> 1) & 1);
            out.kv_dec(" ir=", (ecap >> 3) & 1);
            out.kv_dec(" eim=", (ecap >> 4) & 1);
            out.kv_dec(" pt=", (ecap >> 6) & 1);
            out.kv_dec(" iro=", ((ecap >> 8) & 0x3FF).wrapping_mul(16));
            out.nl();
            out.kv_hex("    gsts=", gsts);
            out.kv_dec(" tes=", (gsts >> 31) & 1);
            out.kv_dec(" ires=", (gsts >> 25) & 1);
            out.kv_dec(" qies=", (gsts >> 26) & 1);
            out.kv_hex(" rtaddr=", rtaddr);
            out.kv_hex(" fsts=", fsts);
            out.kv_hex(" irta=", irta);
            out.nl();
            drhd_idx = drhd_idx.wrapping_add(1);
        }
        off = off.wrapping_add(rlen);
    }
}

unsafe fn probe_pci_256_bme(out: &mut Out, st: &SystemTable) {
    let mcfg = match find_acpi_table(st, b"MCFG") {
        Some(p) => p,
        None => {
            out.s("PCI_ECAM: MCFG_NOT_PRESENT\n");
            return;
        }
    };
    let len = ptr::read_unaligned(mcfg.add(4) as *const u32) as usize;
    if len < 60 {
        out.s("PCI_ECAM: MCFG_TOO_SHORT\n");
        return;
    }
    let ecam_base = ptr::read_unaligned(mcfg.add(44) as *const u64);
    let bus_start = *mcfg.add(54) as u32;
    let bus_end = *mcfg.add(55) as u32;
    out.kv_hex("PCI_ECAM: base=", ecam_base);
    out.kv_dec(" bus=", bus_start as u64);
    out.kv_dec("..", bus_end as u64);
    out.nl();

    let mut total_fn = 0u64;
    let mut bme_on = 0u64;
    let mut bus = bus_start;
    while bus <= bus_end {
        let mut dev = 0u32;
        while dev < 32 {
            let mut func = 0u32;
            let mut max_fn = 1u32;
            while func < max_fn {
                let cfg = ecam_base
                    .wrapping_add((bus as u64) << 20)
                    .wrapping_add((dev as u64) << 15)
                    .wrapping_add((func as u64) << 12);
                let vid_did = ptr::read_volatile(cfg as *const u32);
                let vid = vid_did & 0xFFFF;
                if vid != 0xFFFF && vid != 0 {
                    let did = (vid_did >> 16) & 0xFFFF;
                    let cmd_sts = ptr::read_volatile((cfg.wrapping_add(0x04)) as *const u32);
                    let cmd = cmd_sts & 0xFFFF;
                    let sts = (cmd_sts >> 16) & 0xFFFF;
                    let class_rev = ptr::read_volatile((cfg.wrapping_add(0x08)) as *const u32);
                    let hdr = (ptr::read_volatile((cfg.wrapping_add(0x0C)) as *const u32) >> 16) & 0xFF;
                    if func == 0 && (hdr & 0x80) != 0 {
                        max_fn = 8;
                    }
                    let bme = (cmd >> 2) & 1;
                    if bme != 0 {
                        bme_on = bme_on.wrapping_add(1);
                    }
                    total_fn = total_fn.wrapping_add(1);

                    // Walk PCI capability list for MSI (0x05) & MSI-X (0x11)
                    let mut msi_en = 0u64;
                    let mut msix_en = 0u64;
                    if (sts & (1 << 4)) != 0 {
                        let mut cap_ptr = (ptr::read_volatile((cfg.wrapping_add(0x34)) as *const u32) & 0xFC) as u64;
                        let mut steps = 0usize;
                        while cap_ptr >= 0x40 && cap_ptr < 0x100 && steps < 48 {
                            let cap_hdr = ptr::read_volatile((cfg.wrapping_add(cap_ptr)) as *const u32);
                            let cid = cap_hdr & 0xFF;
                            let next = ((cap_hdr >> 8) & 0xFC) as u64;
                            if cid == 0x05 {
                                let mctl = (cap_hdr >> 16) & 0xFFFF;
                                msi_en = if (mctl & 1) != 0 { 2 } else { 1 }; // 1=present, 2=enabled
                            } else if cid == 0x11 {
                                let mxctl = (cap_hdr >> 16) & 0xFFFF;
                                msix_en = if (mxctl & (1 << 15)) != 0 { 2 } else { 1 };
                            }
                            if next == cap_ptr {
                                break;
                            }
                            cap_ptr = next;
                            steps = steps.wrapping_add(1);
                        }
                    }

                    out.s("  PCI ");
                    out.dec(bus as u64); out.s(":"); out.dec(dev as u64); out.s("."); out.dec(func as u64);
                    out.kv_hex(" vid=", vid as u64);
                    out.kv_hex(" did=", did as u64);
                    out.kv_hex(" cls=", (class_rev >> 16) as u64);
                    out.kv_hex(" hdr=", (hdr & 0x7F) as u64);
                    out.kv_hex(" cmd=", cmd as u64);
                    out.kv_dec(" bme=", bme as u64);
                    out.kv_dec(" msi=", msi_en);
                    out.kv_dec(" msix=", msix_en);
                    out.nl();
                } else if func == 0 {
                    break;
                }
                func = func.wrapping_add(1);
            }
            dev = dev.wrapping_add(1);
        }
        bus = bus.wrapping_add(1);
    }
    out.kv_dec("PCI_SUMMARY: total_fn=", total_fn);
    out.kv_dec(" bme_enabled=", bme_on);
    out.nl();
}

unsafe fn probe_gop(out: &mut Out, bs: &BootServices) {
    let mut raw: *mut c_void = ptr::null_mut();
    if (bs.locate_protocol)(&GOP_GUID, ptr::null_mut(), &mut raw) != 0 || raw.is_null() {
        out.s("GOP: NOT_PRESENT\n");
        return;
    }
    let gop = &*(raw as *const Gop);
    let mode = &*gop.mode;
    let info = &*mode.info;
    out.kv_dec("GOP: res=", info.h_res as u64);
    out.kv_dec("x", info.v_res as u64);
    out.kv_dec(" ppsl=", info.ppsl as u64);
    out.kv_dec(" fmt=", info.pixel_format as u64);
    out.kv_hex(" fb_base=", mode.fb_base);
    out.kv_hex(" fb_size=", mode.fb_size as u64);
    out.nl();
}

unsafe fn probe_edid(out: &mut Out, bs: &BootServices) {
    let mut raw: *mut c_void = ptr::null_mut();
    let mut tag = "ACTIVE";
    let st = (bs.locate_protocol)(&EDID_ACTIVE_GUID, ptr::null_mut(), &mut raw);
    if st != 0 || raw.is_null() {
        tag = "DISCOVERED";
        let st2 = (bs.locate_protocol)(&EDID_DISCOVERED_GUID, ptr::null_mut(), &mut raw);
        if st2 != 0 || raw.is_null() {
            out.s("EDID: NOT_PRESENT\n");
            return;
        }
    }
    let ep = &*(raw as *const EdidProtocol);
    out.s("EDID("); out.s(tag); out.kv_dec("): size=", ep.size_of_edid as u64);
    if ep.size_of_edid >= 128 && !ep.edid.is_null() {
        // Preferred Detailed Timing Descriptor at offset 54 (18 bytes)
        let d = ep.edid.add(54);
        let pix_clk_10khz = (*d as u64) | ((*d.add(1) as u64) << 8);
        let h_active = (*d.add(2) as u64) | (((*d.add(4) as u64) & 0xF0) << 4);
        let h_blank = (*d.add(3) as u64) | (((*d.add(4) as u64) & 0x0F) << 8);
        let v_active = (*d.add(5) as u64) | (((*d.add(7) as u64) & 0xF0) << 4);
        let v_blank = (*d.add(6) as u64) | (((*d.add(7) as u64) & 0x0F) << 8);
        let h_total = h_active.wrapping_add(h_blank);
        let v_total = v_active.wrapping_add(v_blank);
        let pclk_hz = pix_clk_10khz.wrapping_mul(10_000);
        let denom = h_total.wrapping_mul(v_total);
        let hz_x100 = if denom > 0 { pclk_hz.wrapping_mul(100) / denom } else { 0 };
        out.kv_dec(" res=", h_active); out.kv_dec("x", v_active);
        out.kv_dec(" pclk_hz=", pclk_hz);
        out.kv_dec(" htot=", h_total); out.kv_dec(" vtot=", v_total);
        out.kv_dec(" nominal_hz_x100=", hz_x100);
    }
    out.nl();
}

unsafe fn write_log_to_boot_vol(image_handle: *mut c_void, bs: &BootServices) -> (u64, usize, usize) {
    let mut loaded_raw: *mut c_void = ptr::null_mut();
    if (bs.handle_protocol)(image_handle, &LOADED_IMAGE_GUID, &mut loaded_raw) != 0 || loaded_raw.is_null() {
        return (1, 0, 0);
    }
    let loaded = &*(loaded_raw as *const LoadedImageProtocol);
    let mut fs_raw: *mut c_void = ptr::null_mut();
    if (bs.handle_protocol)(loaded.device_handle, &SIMPLE_FS_GUID, &mut fs_raw) != 0 || fs_raw.is_null() {
        return (2, 0, 0);
    }
    let fs = &mut *(fs_raw as *mut SimpleFileSystemProtocol);
    let mut root: *mut FileProtocol = ptr::null_mut();
    if (fs.open_volume)(fs, &mut root) != 0 || root.is_null() {
        return (3, 0, 0);
    }

    let mut old: *mut FileProtocol = ptr::null_mut();
    if ((*root).open)(root, &mut old, OUT_FILE_NAME.as_ptr(), FILE_MODE_READ | FILE_MODE_WRITE, 0) == 0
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

#[no_mangle]
pub extern "efiapi" fn efi_main(image_handle: *mut c_void, st_ptr: *const SystemTable) -> usize {
    unsafe {
        let st = &*st_ptr;
        let bs = &*st.boot_services;
        let rt = &*st.runtime_services;
        let _ = (bs.set_watchdog_timer)(0, 0, 0, ptr::null());

        let mut out = Out { con: st.con_out };
        out.s("=== CREATEOS v2 M1B SECURITY HARDWARE PROBE ===\n");
        probe_selectors_and_gdt(&mut out);
        let hypervisor = probe_cpuid_and_msrs(&mut out);
        probe_dmar_hw(&mut out, st);
        probe_pci_256_bme(&mut out, st);
        probe_gop(&mut out, bs);
        probe_edid(&mut out, bs);
        out.s("=== M1B SECURITY PROBE COMPLETE ===\n");

        let (fcode, fw, fr) = write_log_to_boot_vol(image_handle, bs);
        out.kv_dec("FILE_WRITE: code=", fcode);
        out.kv_dec(" written=", fw as u64);
        out.kv_dec(" readback=", fr as u64);
        out.nl();

        if hypervisor {
            (rt.reset_system)(RESET_SHUTDOWN, 0, 0, ptr::null());
        } else {
            let mut s = 0usize;
            while s < 3 {
                let _ = (bs.stall)(1_000_000);
                s = s.wrapping_add(1);
            }
            (rt.reset_system)(RESET_COLD, 0, 0, ptr::null());
        }
    }
    0
}
