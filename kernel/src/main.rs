//! CreateOS v2 — M2a Thin Bootable 60 Hz Heartbeat Kernel (L0 Hardware Edge)
//!
//! Links directly against the Verus-proved `boot_guards` crate (`verified/boot_guards.rs`).
//! Sequence verified against JOINT-FINAL-RECOMMENDATIONS-2026-12-07.md §3.1:
//!   1. UEFI handoff (GOP, ACPI MADT/MCFG/DMAR, CPUID, GetMemoryMap, ExitBootServices, cli)
//!   2. Verus-proved CPU safety guards + CR0/CR4/EFER enforcement + MXCSR=0x9FC0 (FTZ+DAZ+masked)
//!   3. Verus-proved GDT (with temporary UEFI CS alias) + 64-bit TSS (IST1..IST3) + retfq + 256-vec IDT
//!   4. Legacy 8259 PIC + IOAPIC + ALL LAPIC LVT masking + dynamic IA32_APIC_BASE (xAPIC/x2APIC)
//!   5. Race-free disarm -> drain -> arm -> monotonic TSC-compare 60 Hz beat loop (15 beats)
//!   6. Live Option-A overrun/SMI/quarantine verification using Verus-proved `BlockHealth`

#![no_std]
#![no_main]

extern crate boot_guards;

use boot_guards::{
    beat_target_tsc, beat_ticks_60hz, check_boot_cpu_guards, compute_m2a_control_regs,
    encode_gdt_code64, encode_gdt_data64, encode_idt_interrupt_gate, encode_lapic_svr,
    encode_lvt_masked, encode_lvt_oneshot, encode_lvt_tsc_deadline, encode_tss_desc,
    gdt_uefi_cs_alias_slot, parse_apic_base, BeatOutcome, BlockHealth, BootGuardErr,
    MonotonicClock, TimerMode, GDT_KERNEL_CS, GDT_MAX_SLOTS, GDT_TSS_SEL, MXCSR_CREATEOS_V2,
    VEC_BEAT_TIMER, VEC_SPURIOUS,
};
use core::arch::{asm, global_asm};
use core::ffi::c_void;
use core::mem::offset_of;
use core::ptr;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    unsafe {
        serial_str("\nPANIC: kernel panic reached, halting\n");
        halt_forever();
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
// Static Hardware Tables & ISR Shared State (.bss — keeps stack frames tiny)
// ---------------------------------------------------------------------------
#[repr(C, align(16))]
struct AlignedGdt([u64; GDT_MAX_SLOTS]);

#[repr(C, align(16))]
struct AlignedIdt([(u64, u64); 256]);

#[repr(C, align(16))]
struct IstStack([u8; 16384]);

#[repr(C, packed(4))]
struct Tss64 {
    _rsv0: u32,
    rsp: [u64; 3],
    _rsv1: u64,
    ist: [u64; 7],
    _rsv2: u64,
    _rsv3: u16,
    iomap_base: u16,
}
const _: () = assert!(core::mem::size_of::<Tss64>() == 104);

#[repr(C, packed)]
struct DescTablePtr {
    limit: u16,
    base: u64,
}

static mut GDT: AlignedGdt = AlignedGdt([0u64; GDT_MAX_SLOTS]);
static mut IDT: AlignedIdt = AlignedIdt([(0u64, 0u64); 256]);
static mut TSS: Tss64 = Tss64 {
    _rsv0: 0,
    rsp: [0; 3],
    _rsv1: 0,
    ist: [0; 7],
    _rsv2: 0,
    _rsv3: 0,
    iomap_base: 104,
};
static mut IST1_STACK: IstStack = IstStack([0u8; 16384]); // #DF (Double Fault)
static mut IST2_STACK: IstStack = IstStack([0u8; 16384]); // #NMI
static mut IST3_STACK: IstStack = IstStack([0u8; 16384]); // #MC (Machine Check)

static mut MMAP_BUF: [u8; 65536] = [0u8; 65536];

#[no_mangle]
pub static mut BEAT_FIRED: u64 = 0;
#[no_mangle]
pub static mut BEAT_IRQ_COUNT: u64 = 0;
#[no_mangle]
pub static mut SPURIOUS_IRQ_COUNT: u64 = 0;
#[no_mangle]
pub static mut APIC_PHYS_BASE: u64 = 0xFEE0_0000;
#[no_mangle]
pub static mut APIC_IS_X2: u32 = 0;

static mut SERIAL_DEAD: bool = false;

// ---------------------------------------------------------------------------
// Minimal L0 Assembly Stubs (Win64 ABI 16B-aligned + 32B shadow space)
// ---------------------------------------------------------------------------
global_asm!(
    r#"
.global l0_reload_gdt_and_tss
l0_reload_gdt_and_tss:
    lgdt [rcx]
    push 0x08
    lea rax, [rip + 2f]
    push rax
    retfq
2:
    mov ax, 0x10
    mov ds, ax
    mov es, ax
    mov ss, ax
    xor eax, eax
    mov fs, ax
    mov gs, ax
    ltr dx
    ret

.global isr_beat_timer
isr_beat_timer:
    push rax
    push rcx
    push rdx
    mov qword ptr [rip + BEAT_FIRED], 1
    inc qword ptr [rip + BEAT_IRQ_COUNT]
    mov eax, dword ptr [rip + APIC_IS_X2]
    test eax, eax
    jnz 1f
    mov rax, qword ptr [rip + APIC_PHYS_BASE]
    mov dword ptr [rax + 0xB0], 0
    jmp 2f
1:
    mov ecx, 0x80B
    xor eax, eax
    xor edx, edx
    wrmsr
2:
    pop rdx
    pop rcx
    pop rax
    iretq

.global isr_spurious
isr_spurious:
    inc qword ptr [rip + SPURIOUS_IRQ_COUNT]
    iretq

.global isr_unexpected
isr_unexpected:
    push 0
    push 0xFE
    jmp exc_common

.macro EXC_NOERR num
.global isr_exc_\num
isr_exc_\num:
    push 0
    push \num
    jmp exc_common
.endm

.macro EXC_ERR num
.global isr_exc_\num
isr_exc_\num:
    push \num
    jmp exc_common
.endm

EXC_NOERR 0
EXC_NOERR 1
EXC_NOERR 2
EXC_NOERR 3
EXC_NOERR 4
EXC_NOERR 5
EXC_NOERR 6
EXC_NOERR 7
EXC_ERR   8
EXC_NOERR 9
EXC_ERR   10
EXC_ERR   11
EXC_ERR   12
EXC_ERR   13
EXC_ERR   14
EXC_NOERR 15
EXC_NOERR 16
EXC_ERR   17
EXC_NOERR 18
EXC_NOERR 19
EXC_NOERR 20
EXC_ERR   21
EXC_NOERR 22
EXC_NOERR 23
EXC_NOERR 24
EXC_NOERR 25
EXC_NOERR 26
EXC_NOERR 27
EXC_NOERR 28
EXC_ERR   29
EXC_ERR   30
EXC_NOERR 31

exc_common:
    mov rcx, [rsp]
    mov rdx, [rsp + 8]
    mov r8,  [rsp + 16]
    mov r9,  cr2
    and rsp, -16
    sub rsp, 32
    call kernel_exception_halt
"#
);

extern "efiapi" {
    fn l0_reload_gdt_and_tss(gdtr: *const DescTablePtr, tss_sel: u16);
    fn isr_beat_timer();
    fn isr_spurious();
    fn isr_unexpected();
    fn isr_exc_0();
    fn isr_exc_1();
    fn isr_exc_2();
    fn isr_exc_3();
    fn isr_exc_4();
    fn isr_exc_5();
    fn isr_exc_6();
    fn isr_exc_7();
    fn isr_exc_8();
    fn isr_exc_9();
    fn isr_exc_10();
    fn isr_exc_11();
    fn isr_exc_12();
    fn isr_exc_13();
    fn isr_exc_14();
    fn isr_exc_15();
    fn isr_exc_16();
    fn isr_exc_17();
    fn isr_exc_18();
    fn isr_exc_19();
    fn isr_exc_20();
    fn isr_exc_21();
    fn isr_exc_22();
    fn isr_exc_23();
    fn isr_exc_24();
    fn isr_exc_25();
    fn isr_exc_26();
    fn isr_exc_27();
    fn isr_exc_28();
    fn isr_exc_29();
    fn isr_exc_30();
    fn isr_exc_31();
}

#[no_mangle]
pub unsafe extern "efiapi" fn kernel_exception_halt(vec: u64, err: u64, rip: u64, cr2: u64) -> ! {
    asm!("cli", options(nomem, nostack));
    serial_str("\nFATAL EXCEPTION vec=");
    serial_dec(vec);
    serial_str(" err=");
    serial_hex(err);
    serial_str(" rip=");
    serial_hex(rip);
    serial_str(" cr2=");
    serial_hex(cr2);
    serial_str("\n");
    halt_forever();
}

// ---------------------------------------------------------------------------
// Low-Level Register, Port I/O & Serial Helpers (Zero SSE/Panic)
// ---------------------------------------------------------------------------
#[inline(always)]
unsafe fn halt_forever() -> ! {
    loop {
        asm!("cli", "hlt", options(nomem, nostack));
    }
}

#[inline(always)]
unsafe fn outb(port: u16, val: u8) {
    asm!("out dx, al", in("dx") port, in("al") val, options(nomem, nostack, preserves_flags));
}

#[inline(always)]
unsafe fn outw(port: u16, val: u16) {
    asm!("out dx, ax", in("dx") port, in("ax") val, options(nomem, nostack, preserves_flags));
}

#[inline(always)]
unsafe fn inb(port: u16) -> u8 {
    let v: u8;
    asm!("in al, dx", in("dx") port, out("al") v, options(nomem, nostack, preserves_flags));
    v
}

#[inline(never)]
fn cpuid(leaf: u32, subleaf: u32) -> (u32, u32, u32, u32) {
    let (eax, ebx, ecx, edx): (u32, u32, u32, u32);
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
unsafe fn read_cs() -> u16 {
    let v: u16;
    asm!("mov {:x}, cs", out(reg) v, options(nomem, nostack, preserves_flags));
    v
}

#[inline(always)]
unsafe fn read_cr0() -> u64 {
    let v: u64;
    asm!("mov {}, cr0", out(reg) v, options(nomem, nostack, preserves_flags));
    v
}

#[inline(always)]
unsafe fn write_cr0(v: u64) {
    asm!("mov cr0, {}", in(reg) v, options(nomem, nostack));
}

#[inline(always)]
unsafe fn read_cr4() -> u64 {
    let v: u64;
    asm!("mov {}, cr4", out(reg) v, options(nomem, nostack, preserves_flags));
    v
}

#[inline(always)]
unsafe fn write_cr4(v: u64) {
    asm!("mov cr4, {}", in(reg) v, options(nomem, nostack));
}

#[inline(always)]
unsafe fn rdmsr(msr: u32) -> u64 {
    let (lo, hi): (u32, u32);
    asm!("rdmsr", in("ecx") msr, out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags));
    ((hi as u64) << 32) | (lo as u64)
}

#[inline(always)]
unsafe fn wrmsr(msr: u32, val: u64) {
    asm!(
        "wrmsr",
        in("ecx") msr,
        in("eax") val as u32,
        in("edx") (val >> 32) as u32,
        options(nomem, nostack, preserves_flags)
    );
}

#[inline(always)]
unsafe fn rdtsc() -> u64 {
    let (lo, hi): (u32, u32);
    asm!("rdtsc", out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags));
    ((hi as u64) << 32) | (lo as u64)
}

#[inline(always)]
unsafe fn mfence() {
    asm!("mfence", options(nostack, preserves_flags));
}

/// Explicitly audited single `ldmxcsr` instruction (zero XMM/YMM/ZMM registers used).
#[inline(never)]
unsafe fn l0_set_mxcsr(val: u32) {
    let v = val;
    asm!("ldmxcsr [{}]", in(reg) &v, options(nostack, preserves_flags));
}

const COM1: u16 = 0x3F8;

unsafe fn serial_init() {
    outb(COM1 + 1, 0x00);
    outb(COM1 + 3, 0x80);
    outb(COM1 + 0, 0x01); // 115200 baud
    outb(COM1 + 1, 0x00);
    outb(COM1 + 3, 0x03); // 8N1
    outb(COM1 + 2, 0xC7);
    outb(COM1 + 4, 0x0B);
    ptr::write_volatile(ptr::addr_of_mut!(SERIAL_DEAD), false);
}

unsafe fn serial_byte(b: u8) {
    if ptr::read_volatile(ptr::addr_of!(SERIAL_DEAD)) {
        return;
    }
    let mut tries = 0u32;
    while (inb(COM1 + 5) & 0x20) == 0 {
        tries = tries.wrapping_add(1);
        if tries >= 200_000 {
            ptr::write_volatile(ptr::addr_of_mut!(SERIAL_DEAD), true);
            return;
        }
    }
    outb(COM1, b);
}

unsafe fn serial_str(s: &str) {
    let p = s.as_ptr();
    let len = s.len();
    let mut i = 0usize;
    while i < len {
        let b = *p.add(i);
        if b == b'\n' {
            serial_byte(b'\r');
        }
        serial_byte(b);
        i = i.wrapping_add(1);
    }
}

unsafe fn serial_dec(mut v: u64) {
    if v == 0 {
        serial_byte(b'0');
        return;
    }
    let mut buf = [0u8; 20];
    let bp = buf.as_mut_ptr();
    let mut i = 20usize;
    while v > 0 && i > 0 {
        i = i.wrapping_sub(1);
        *bp.add(i) = b'0'.wrapping_add((v % 10) as u8);
        v /= 10;
    }
    let mut k = i;
    while k < 20 {
        serial_byte(*bp.add(k));
        k = k.wrapping_add(1);
    }
}

unsafe fn serial_hex(mut v: u64) {
    const DIG: &[u8; 16] = b"0123456789abcdef";
    serial_str("0x");
    if v == 0 {
        serial_byte(b'0');
        return;
    }
    let mut buf = [0u8; 16];
    let bp = buf.as_mut_ptr();
    let dp = DIG.as_ptr();
    let mut i = 16usize;
    while v > 0 && i > 0 {
        i = i.wrapping_sub(1);
        *bp.add(i) = *dp.add((v & 0xF) as usize);
        v >>= 4;
    }
    let mut k = i;
    while k < 16 {
        serial_byte(*bp.add(k));
        k = k.wrapping_add(1);
    }
}

// ---------------------------------------------------------------------------
// Minimal UEFI Handoff & ACPI MADT Parsing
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
    _f5_25: [*const c_void; 21],
    exit_boot_services: extern "efiapi" fn(*mut c_void, usize) -> usize,
    _f27_28: [*const c_void; 2],
    set_watchdog_timer: extern "efiapi" fn(usize, u64, usize, *const u16) -> usize,
    _f30_36: [*const c_void; 7],
    locate_protocol: extern "efiapi" fn(*const Guid, *mut c_void, *mut *mut c_void) -> usize,
}

#[repr(C)]
struct SystemTable {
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
const _: () = assert!(offset_of!(BootServices, exit_boot_services) == 24 + 26 * 8);
const _: () = assert!(offset_of!(BootServices, set_watchdog_timer) == 24 + 29 * 8);
const _: () = assert!(offset_of!(BootServices, locate_protocol) == 24 + 37 * 8);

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
unsafe fn r_u32(p: *const u8, off: usize) -> u32 {
    ptr::read_unaligned(p.add(off) as *const u32)
}
unsafe fn r_u64(p: *const u8, off: usize) -> u64 {
    ptr::read_unaligned(p.add(off) as *const u64)
}

struct AcpiInfo {
    ioapic_base: u64,
    has_pcat_pic: bool,
    has_dmar: bool,
    has_mcfg: bool,
}

#[inline(never)]
unsafe fn find_acpi_info(st: &SystemTable) -> AcpiInfo {
    let mut info = AcpiInfo {
        ioapic_base: 0,
        has_pcat_pic: true,
        has_dmar: false,
        has_mcfg: false,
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
    let xsdt_addr = r_u64(rsdp, 24);
    if xsdt_addr == 0 {
        return info;
    }
    let xsdt = xsdt_addr as *const u8;
    let len = r_u32(xsdt, 4) as usize;
    if len < 36 {
        return info;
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
            info.has_dmar = true;
        } else if s0 == b'M' && s1 == b'C' && s2 == b'F' && s3 == b'G' {
            info.has_mcfg = true;
        } else if s0 == b'A' && s1 == b'P' && s2 == b'I' && s3 == b'C' {
            info.has_pcat_pic = (r_u32(tbl, 40) & 1) != 0;
            let mut off = 44usize;
            while off.wrapping_add(2) <= tlen {
                let et = r_u8(tbl, off);
                let el = r_u8(tbl, off.wrapping_add(1)) as usize;
                if el < 2 || off.wrapping_add(el) > tlen {
                    break;
                }
                if et == 1 && el >= 12 && info.ioapic_base == 0 {
                    info.ioapic_base = r_u32(tbl, off.wrapping_add(4)) as u64;
                }
                off = off.wrapping_add(el);
            }
        }
    }
    info
}

// ---------------------------------------------------------------------------
// Dynamic LAPIC (xAPIC MMIO & x2APIC MSR) + IOAPIC + PIC Masking
// ---------------------------------------------------------------------------
unsafe fn lapic_read(reg_off: u32) -> u32 {
    if ptr::read_volatile(ptr::addr_of!(APIC_IS_X2)) != 0 {
        rdmsr(0x800u32.wrapping_add(reg_off >> 4)) as u32
    } else {
        let base = ptr::read_volatile(ptr::addr_of!(APIC_PHYS_BASE));
        ptr::read_volatile((base.wrapping_add(reg_off as u64)) as *const u32)
    }
}

unsafe fn lapic_write(reg_off: u32, val: u32) {
    if ptr::read_volatile(ptr::addr_of!(APIC_IS_X2)) != 0 {
        wrmsr(0x800u32.wrapping_add(reg_off >> 4), val as u64);
    } else {
        let base = ptr::read_volatile(ptr::addr_of!(APIC_PHYS_BASE));
        ptr::write_volatile((base.wrapping_add(reg_off as u64)) as *mut u32, val);
    }
}

unsafe fn mask_8259_pic() {
    outb(0xA1, 0xFF);
    outb(0x21, 0xFF);
}

unsafe fn mask_ioapic(ioapic_base: u64) -> u32 {
    if ioapic_base == 0 {
        return 0;
    }
    let regsel = ioapic_base as *mut u32;
    let iowin = (ioapic_base.wrapping_add(0x10)) as *mut u32;
    ptr::write_volatile(regsel, 0x01);
    let ver = ptr::read_volatile(iowin);
    let max_redir = (ver >> 16) & 0xFF;
    let mut i = 0u32;
    while i <= max_redir {
        let reg_lo = 0x10u32.wrapping_add(i << 1);
        ptr::write_volatile(regsel, reg_lo);
        let cur = ptr::read_volatile(iowin);
        ptr::write_volatile(iowin, cur | (1u32 << 16));
        i = i.wrapping_add(1);
    }
    max_redir.wrapping_add(1)
}

/// Calibrates `(tsc_hz, lapic_timer_hz)` over a 10 ms PIT ch2 window (used only on QEMU TCG
/// when CPUID Leaf 0x15 is absent).
#[inline(never)]
unsafe fn calibrate_pit_10ms() -> (u64, u64) {
    lapic_write(0x3E0, 0x3);
    lapic_write(0x320, encode_lvt_masked(VEC_BEAT_TIMER));

    let p61 = (inb(0x61) & 0xFC) | 0x01; // gate=1, speaker=0
    outb(0x61, p61 & 0xFE);              // gate=0 first
    outb(0x43, 0xB0);                    // ch2, lobyte/hibyte, mode 0
    outb(0x42, (11932u16 & 0xFF) as u8);
    outb(0x42, (11932u16 >> 8) as u8);

    lapic_write(0x380, 0xFFFF_FFFF);
    let t0 = rdtsc();
    outb(0x61, p61);                     // gate=1 starts countdown

    let mut guard = 0u64;
    while (inb(0x61) & 0x20) == 0 && guard < 50_000_000 {
        guard = guard.wrapping_add(1);
    }
    let t1 = rdtsc();
    let cur_cnt = lapic_read(0x390);
    lapic_write(0x380, 0);

    let tsc_10ms = t1.wrapping_sub(t0);
    let apic_10ms = 0xFFFF_FFFFu32.wrapping_sub(cur_cnt) as u64;
    let tsc_hz = if tsc_10ms >= 1000 { tsc_10ms.wrapping_mul(100) } else { 1_000_000_000 };
    let apic_hz = if apic_10ms >= 100 { apic_10ms.wrapping_mul(100) } else { 10_000_000 };
    (tsc_hz, apic_hz)
}

// ---------------------------------------------------------------------------
// Proved GDT / 64-bit TSS / 256-Vector IDT Setup
// ---------------------------------------------------------------------------
#[inline(never)]
unsafe fn setup_gdt_tss_idt() -> (u16, usize) {
    let uefi_cs = read_cs();
    let gdt_ptr = ptr::addr_of_mut!(GDT.0) as *mut u64;
    let mut k = 0usize;
    while k < GDT_MAX_SLOTS {
        *gdt_ptr.add(k) = 0;
        k = k.wrapping_add(1);
    }

    let code64 = encode_gdt_code64();
    let data64 = encode_gdt_data64();
    *gdt_ptr.add(1) = code64;
    *gdt_ptr.add(2) = data64;

    let ist1_top = (ptr::addr_of!(IST1_STACK.0) as u64).wrapping_add(16384);
    let ist2_top = (ptr::addr_of!(IST2_STACK.0) as u64).wrapping_add(16384);
    let ist3_top = (ptr::addr_of!(IST3_STACK.0) as u64).wrapping_add(16384);
    let tss_p = ptr::addr_of_mut!(TSS);
    ptr::write_unaligned(ptr::addr_of_mut!((*tss_p).ist[0]), ist1_top);
    ptr::write_unaligned(ptr::addr_of_mut!((*tss_p).ist[1]), ist2_top);
    ptr::write_unaligned(ptr::addr_of_mut!((*tss_p).ist[2]), ist3_top);
    ptr::write_unaligned(ptr::addr_of_mut!((*tss_p).iomap_base), 104);

    let (tss_lo, tss_hi) = encode_tss_desc(tss_p as u64, 103);
    *gdt_ptr.add(3) = tss_lo;
    *gdt_ptr.add(4) = tss_hi;

    let alias = gdt_uefi_cs_alias_slot(uefi_cs);
    let mut alias_idx = 0usize;
    if let Some(slot) = alias {
        *gdt_ptr.add(slot) = code64;
        alias_idx = slot;
    }

    let gdtr = DescTablePtr {
        limit: ((GDT_MAX_SLOTS * 8) - 1) as u16,
        base: gdt_ptr as u64,
    };
    l0_reload_gdt_and_tss(&gdtr, GDT_TSS_SEL);

    if alias_idx >= 5 {
        *gdt_ptr.add(alias_idx) = 0;
    }

    let idt_ptr = ptr::addr_of_mut!(IDT.0) as *mut (u64, u64);
    let unexp_gate = encode_idt_interrupt_gate(isr_unexpected as *const () as usize as u64, GDT_KERNEL_CS, 0);
    let mut v = 0usize;
    while v < 256 {
        *idt_ptr.add(v) = unexp_gate;
        v = v.wrapping_add(1);
    }

    let exc_fns: [u64; 32] = [
        isr_exc_0 as *const () as usize as u64,  isr_exc_1 as *const () as usize as u64,  isr_exc_2 as *const () as usize as u64,  isr_exc_3 as *const () as usize as u64,
        isr_exc_4 as *const () as usize as u64,  isr_exc_5 as *const () as usize as u64,  isr_exc_6 as *const () as usize as u64,  isr_exc_7 as *const () as usize as u64,
        isr_exc_8 as *const () as usize as u64,  isr_exc_9 as *const () as usize as u64,  isr_exc_10 as *const () as usize as u64, isr_exc_11 as *const () as usize as u64,
        isr_exc_12 as *const () as usize as u64, isr_exc_13 as *const () as usize as u64, isr_exc_14 as *const () as usize as u64, isr_exc_15 as *const () as usize as u64,
        isr_exc_16 as *const () as usize as u64, isr_exc_17 as *const () as usize as u64, isr_exc_18 as *const () as usize as u64, isr_exc_19 as *const () as usize as u64,
        isr_exc_20 as *const () as usize as u64, isr_exc_21 as *const () as usize as u64, isr_exc_22 as *const () as usize as u64, isr_exc_23 as *const () as usize as u64,
        isr_exc_24 as *const () as usize as u64, isr_exc_25 as *const () as usize as u64, isr_exc_26 as *const () as usize as u64, isr_exc_27 as *const () as usize as u64,
        isr_exc_28 as *const () as usize as u64, isr_exc_29 as *const () as usize as u64, isr_exc_30 as *const () as usize as u64, isr_exc_31 as *const () as usize as u64,
    ];
    let ep = exc_fns.as_ptr();
    let mut e = 0usize;
    while e < 32 {
        let ist = match e {
            8 => 1u8,  // #DF -> IST1
            2 => 2u8,  // #NMI -> IST2
            18 => 3u8, // #MC -> IST3
            _ => 0u8,
        };
        *idt_ptr.add(e) = encode_idt_interrupt_gate(*ep.add(e), GDT_KERNEL_CS, ist);
        e = e.wrapping_add(1);
    }

    *idt_ptr.add(VEC_BEAT_TIMER as usize) =
        encode_idt_interrupt_gate(isr_beat_timer as *const () as usize as u64, GDT_KERNEL_CS, 0);
    *idt_ptr.add(VEC_SPURIOUS as usize) =
        encode_idt_interrupt_gate(isr_spurious as *const () as usize as u64, GDT_KERNEL_CS, 0);

    let idtr = DescTablePtr {
        limit: (256 * 16 - 1) as u16,
        base: idt_ptr as u64,
    };
    asm!("lidt [{}]", in(reg) &idtr, options(nostack, preserves_flags));
    (uefi_cs, alias_idx)
}

// ---------------------------------------------------------------------------
// Entry Point: M2a Bootable 60 Hz Heartbeat Kernel
// ---------------------------------------------------------------------------
#[no_mangle]
pub extern "efiapi" fn efi_main(image_handle: *mut c_void, st_raw: *mut c_void) -> usize {
    unsafe {
        serial_init();
        serial_str("\n=== CreateOS v2 M2a Bootable 60 Hz Heartbeat ===\n");

        let st = &*(st_raw as *const SystemTable);
        let bs = &*st.boot_services;
        let _ = (bs.set_watchdog_timer)(0, 0, 0, ptr::null());

        // 1. Collect GOP & ACPI before ExitBootServices
        let mut gop_raw: *mut c_void = ptr::null_mut();
        let mut fb_base = 0u64;
        let mut h_res = 0u32;
        let mut v_res = 0u32;
        if (bs.locate_protocol)(&GOP_GUID, ptr::null_mut(), &mut gop_raw) == 0 && !gop_raw.is_null() {
            let gop = &*(gop_raw as *const Gop);
            let mode = &*gop.mode;
            let info = &*mode.info;
            fb_base = mode.fb_base;
            h_res = info.h_res;
            v_res = info.v_res;
        }
        let acpi = find_acpi_info(st);

        let (max_leaf, _, _, _) = cpuid(0, 0);
        let (_, _, ecx1, _) = cpuid(1, 0);
        let (max_ext, _, _, _) = cpuid(0x8000_0000, 0);
        let is_hypervisor = ((ecx1 >> 31) & 1) != 0;
        let has_tsc_deadline = ((ecx1 >> 24) & 1) != 0;
        let has_inv_tsc = if max_ext >= 0x8000_0007 {
            ((cpuid(0x8000_0007, 0).3 >> 8) & 1) != 0
        } else {
            false
        };
        let mut crystal_tsc_hz = 0u64;
        if max_leaf >= 0x15 {
            let (a15, b15, c15, _) = cpuid(0x15, 0);
            if a15 != 0 && b15 != 0 && c15 != 0 {
                crystal_tsc_hz = ((c15 as u64).wrapping_mul(b15 as u64)) / (a15 as u64);
            }
        }

        serial_str("UEFI_INFO: fb=");
        serial_hex(fb_base);
        serial_str(" res=");
        serial_dec(h_res as u64);
        serial_str("x");
        serial_dec(v_res as u64);
        serial_str(" ioapic=");
        serial_hex(acpi.ioapic_base);
        serial_str(" dmar=");
        serial_dec(acpi.has_dmar as u64);
        serial_str(" mcfg=");
        serial_dec(acpi.has_mcfg as u64);
        serial_str(" hv=");
        serial_dec(is_hypervisor as u64);
        serial_str("\n");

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
                exited = true;
                break;
            }
            attempt = attempt.wrapping_add(1);
        }
        if !exited {
            serial_str("FATAL: ExitBootServices failed\n");
            halt_forever();
        }
        asm!("cli", options(nomem, nostack));
        serial_str("EXIT_BOOT_SERVICES: OK (IF=0)\n");

        // 2. Verus-proved CPU Safety Guards + Control Registers + MXCSR=0x9FC0 (FTZ+DAZ)
        let cr0 = read_cr0();
        let cr4 = read_cr4();
        let efer = rdmsr(0xC000_0080);
        let timer_mode = match check_boot_cpu_guards(
            cr0,
            cr4,
            efer,
            has_inv_tsc,
            has_tsc_deadline,
            is_hypervisor,
        ) {
            Ok(m) => m,
            Err(err) => {
                let code = match err {
                    BootGuardErr::Cr0NotPagedOrProtected => 1,
                    BootGuardErr::Cr4UnsupportedLA57 => 2,
                    BootGuardErr::Cr4UnsupportedCET => 3,
                    BootGuardErr::Cr4UnsupportedPKS => 4,
                    BootGuardErr::Cr4UnsupportedFRED => 5,
                    BootGuardErr::EferNotLongMode => 6,
                    BootGuardErr::MissingInvariantTscOnBareMetal => 7,
                    BootGuardErr::MissingTscDeadlineOnBareMetal => 8,
                };
                serial_str("FATAL: Verus boot_guards rejected CPU err=");
                serial_dec(code);
                serial_str("\n");
                halt_forever();
            }
        };
        let (new_cr0, new_cr4, new_efer) = compute_m2a_control_regs(cr0, cr4, efer);
        write_cr0(new_cr0);
        write_cr4(new_cr4);
        wrmsr(0xC000_0080, new_efer);
        l0_set_mxcsr(MXCSR_CREATEOS_V2);

        serial_str("CPU_GUARDS: OK cr0=");
        serial_hex(new_cr0);
        serial_str(" cr4=");
        serial_hex(new_cr4);
        serial_str(" efer=");
        serial_hex(new_efer);
        serial_str(" mxcsr=");
        serial_hex(MXCSR_CREATEOS_V2 as u64);
        serial_str(" timer=");
        serial_str(if timer_mode == TimerMode::TscDeadline { "TSC_DEADLINE" } else { "LAPIC_ONESHOT_VM" });
        serial_str("\n");

        // 3. Verus-proved GDT + 64-bit TSS (IST1..IST3) + 256-vector IDT
        let (old_cs, alias_slot) = setup_gdt_tss_idt();
        serial_str("GDT_TSS_IDT: OK old_cs=");
        serial_hex(old_cs as u64);
        serial_str(" alias_slot=");
        serial_dec(alias_slot as u64);
        serial_str(" new_cs=");
        serial_hex(read_cs() as u64);
        serial_str("\n");

        // 4. Mask Legacy 8259 PIC + IOAPIC + ALL LAPIC LVTs + Dynamic APIC Base
        if acpi.has_pcat_pic {
            mask_8259_pic();
        }
        let ioapic_masked = mask_ioapic(acpi.ioapic_base);

        let apic_info = parse_apic_base(rdmsr(0x1B));
        if !apic_info.is_enabled {
            serial_str("FATAL: LAPIC not enabled\n");
            halt_forever();
        }
        ptr::write_volatile(ptr::addr_of_mut!(APIC_PHYS_BASE), apic_info.phys_base);
        ptr::write_volatile(ptr::addr_of_mut!(APIC_IS_X2), apic_info.is_x2apic as u32);

        let masked_lvt = encode_lvt_masked(0xFE);
        let lapic_ver = lapic_read(0x30);
        let max_lvt = (lapic_ver >> 16) & 0xFF;
        lapic_write(0x320, masked_lvt); // LVT Timer
        lapic_write(0x330, masked_lvt); // LVT Thermal
        lapic_write(0x340, masked_lvt); // LVT PerfMon
        lapic_write(0x350, masked_lvt); // LVT LINT0
        lapic_write(0x360, masked_lvt); // LVT LINT1
        lapic_write(0x370, masked_lvt); // LVT Error
        if max_lvt >= 6 {
            lapic_write(0x2F0, masked_lvt); // LVT CMCI
        }
        lapic_write(0x0F0, encode_lapic_svr(VEC_SPURIOUS));

        let (tsc_hz, lapic_hz) = if crystal_tsc_hz >= 60 {
            (crystal_tsc_hz, 0u64)
        } else {
            calibrate_pit_10ms()
        };
        let beat_ticks = beat_ticks_60hz(tsc_hz);

        if timer_mode == TimerMode::TscDeadline {
            lapic_write(0x320, encode_lvt_tsc_deadline(VEC_BEAT_TIMER));
            if !apic_info.is_x2apic {
                mfence();
            }
            wrmsr(0x6E0, 0);
        } else {
            lapic_write(0x3E0, 0x3); // divide by 16
            lapic_write(0x320, encode_lvt_oneshot(VEC_BEAT_TIMER));
            lapic_write(0x380, 0);
        }

        // Race-free stale IRR drain
        asm!("sti", "nop", "cli", options(nomem, nostack));
        ptr::write_volatile(ptr::addr_of_mut!(BEAT_FIRED), 0);
        ptr::write_volatile(ptr::addr_of_mut!(BEAT_IRQ_COUNT), 0);

        serial_str("APIC_INIT: OK base=");
        serial_hex(apic_info.phys_base);
        serial_str(" x2=");
        serial_dec(apic_info.is_x2apic as u64);
        serial_str(" ioapic_masked=");
        serial_dec(ioapic_masked as u64);
        serial_str(" tsc_hz=");
        serial_dec(tsc_hz);
        serial_str(" beat_ticks=");
        serial_dec(beat_ticks);
        serial_str("\n");

        // 5. Drift-Free 60 Hz Beat Loop (15 beats)
        let t0 = rdtsc();
        let mut clock = MonotonicClock::new(t0);
        let mut health = BlockHealth::new();
        let mut beat = 1u64;
        while beat <= 15 {
            let target = match beat_target_tsc(t0, beat, beat_ticks) {
                Some(t) => t,
                None => halt_forever(),
            };

            if timer_mode == TimerMode::TscDeadline {
                wrmsr(0x6E0, 0);
                if !apic_info.is_x2apic {
                    mfence();
                }
            } else {
                lapic_write(0x380, 0);
            }
            asm!("sti", "nop", "cli", options(nomem, nostack));
            ptr::write_volatile(ptr::addr_of_mut!(BEAT_FIRED), 0);

            let now_pre = clock.observe(rdtsc());
            if now_pre < target {
                if timer_mode == TimerMode::TscDeadline {
                    if !apic_info.is_x2apic {
                        mfence();
                    }
                    wrmsr(0x6E0, target);
                } else {
                    let rem_tsc = target.wrapping_sub(now_pre);
                    let mut apic_cnt = if tsc_hz > 0 { (rem_tsc.wrapping_mul(lapic_hz)) / tsc_hz } else { 1 };
                    if apic_cnt == 0 {
                        apic_cnt = 1;
                    }
                    if apic_cnt > 0xFFFF_FFFF {
                        apic_cnt = 0xFFFF_FFFF;
                    }
                    lapic_write(0x380, apic_cnt as u32);
                }

                while ptr::read_volatile(ptr::addr_of!(BEAT_FIRED)) == 0 {
                    asm!("sti", "hlt", "cli", options(nomem, nostack));
                }
                while clock.observe(rdtsc()) < target {
                    asm!("pause", options(nomem, nostack));
                }
            }

            let wake_tsc = clock.observe(rdtsc());
            let jitter = wake_tsc.wrapping_sub(target);
            let outcome = health.record_outcome(jitter, beat_ticks, 0);
            let irqs = ptr::read_volatile(ptr::addr_of!(BEAT_IRQ_COUNT));

            serial_str("BEAT ");
            serial_dec(beat);
            serial_str(": target=");
            serial_dec(target);
            serial_str(" wake=");
            serial_dec(wake_tsc);
            serial_str(" jitter_tsc=");
            serial_dec(jitter);
            serial_str(" irqs=");
            serial_dec(irqs);
            serial_str(" ok=");
            serial_dec((outcome == BeatOutcome::OnTime) as u64);
            serial_str("\n");

            beat = beat.wrapping_add(1);
        }

        // 6. Live Option-A SMI blame + n=3 Quarantine verification
        let mut test_blk = BlockHealth::new();
        let r1 = test_blk.record_outcome(beat_ticks.wrapping_add(100), beat_ticks, 1);
        let r2 = test_blk.record_outcome(beat_ticks.wrapping_add(100), beat_ticks, 0);
        let r3 = test_blk.record_outcome(beat_ticks.wrapping_add(100), beat_ticks, 0);
        let r4 = test_blk.record_outcome(beat_ticks.wrapping_add(100), beat_ticks, 1);
        let still_ok = test_blk.is_admissible();
        let r5 = test_blk.record_outcome(beat_ticks.wrapping_add(100), beat_ticks, 0);
        let now_blocked = !test_blk.is_admissible();

        if r1 == BeatOutcome::MachineSmiShed
            && r2 == BeatOutcome::BlockOverrunShed
            && r3 == BeatOutcome::BlockOverrunShed
            && r4 == BeatOutcome::MachineSmiShed
            && still_ok
            && r5 == BeatOutcome::BlockQuarantined
            && now_blocked
        {
            serial_str("OPTION_A_CHECK: PASS (SMI blame + n=3 quarantine verified live)\n");
        } else {
            serial_str("OPTION_A_CHECK: FAIL\n");
            halt_forever();
        }

        serial_str("SPURIOUS_IRQS: ");
        serial_dec(ptr::read_volatile(ptr::addr_of!(SPURIOUS_IRQ_COUNT)));
        serial_str("\n=== M2A HEARTBEAT COMPLETE ===\n");

        if is_hypervisor {
            outw(0x604, 0x2000);
        }
        halt_forever();
    }
}
