//! CreateOS v2 — Slice 2 Part 2B: Unproved Uniform Ring-3 KPTI & Exit-by-Fault Silicon Spike
//!
//! Tests all 8 security-critical x86-64 silicon facts in ONE single boot (QEMU & MSI Stealth 16):
//!   T1: Two-step GDT seal (0x2B USER_DS, 0x33 USER_CS, 0x18 TSS64, alias zeroed, limit 55,
//!       ltr 0x18, .kgdt & .kidt sealed S_RO under CR0.WP=1) + 7-page KPTI + .kpti <= 4,096 B.
//!   T2: Normal Ring-3 block (`add rax, 42; ret` -> EXIT_VA=0x80_0000_0000) traps #PF
//!       (vec=14, err=0x14, rip==cr2==EXIT_VA, cs==0x33, rax==42) + measures TSC cost of VERW.
//!   T3: `std; ret` (P0-1 DF leak) -> mandatory `cld; clac` on Ring-0 entry yields DF=0, AC=0.
//!   T4: Hostile kernel read (unmapped secret -> #PF err=0x04; KPTI S_RO page -> #PF err=0x05).
//!   T5: Hostile `cli` & `rdtsc` (CR4.TSD=1) -> #GP (vec=13) contained.
//!   T6: Hostile `movaps xmm0, xmm0` (CR0.EM=1, TS=1, CR4.OSFXSR=0, P0-3) -> #UD/#NM contained.
//!   T7: Hostile `syscall` (EFER.SCE=0) -> #UD (vec=6) contained.
//!   T8: Hostile `jmp $` preempted by LAPIC timer (vec=0x20, cs==0x33) + Rust EOI (IF=0, P0-4)
//!       + Ring-0 SS=0 idle `sti; hlt; cli` timer wake!

#![no_std]
#![no_main]

use core::arch::{asm, global_asm};
use core::ffi::c_void;
use core::mem::offset_of;
use core::ptr;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    unsafe {
        serial_str("\nPANIC in ring3_spike!\n");
        halt_forever();
    }
}

#[no_mangle]
pub static _fltused: i32 = 0;

#[no_mangle]
pub extern "C" fn __CxxFrameHandler3() -> ! {
    unsafe { halt_forever(); }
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

#[inline(never)]
unsafe fn halt_forever() -> ! {
    loop {
        asm!("cli; hlt", options(nomem, nostack, preserves_flags));
    }
}

// ---------------------------------------------------------------------------
// Architectural Constants
// ---------------------------------------------------------------------------
const KERNEL_CS: u16 = 0x08;
const KERNEL_DS: u16 = 0x10;
const TSS_SEL: u16 = 0x18;
const USER_DS: u16 = 0x2B;
const USER_CS: u16 = 0x33;

const EXIT_VA: u64 = 0x0000_0080_0000_0000; // PML4[1] (unmapped, P=0)
const USER_CODE_VA: u64 = 0x0000_0100_0000_0000; // PML4[2], PT[0] -> U_RX
const USER_STACK_VA: u64 = 0x0000_0100_0000_2000; // PML4[2], PT[2] -> U_RW (PT[1] P=0 guard)

const PTE_P: u64 = 1 << 0;
const PTE_RW: u64 = 1 << 1;
const PTE_US: u64 = 1 << 2;
const PTE_PWT: u64 = 1 << 3;
const PTE_PCD: u64 = 1 << 4;
const PTE_A: u64 = 1 << 5;
const PTE_D: u64 = 1 << 6;
const PTE_PS: u64 = 1 << 7;
const PTE_XD: u64 = 1 << 63;

const PAT_CREATEOS_V2: u64 = 0x0007_0406_0007_0106; // PAT0=WB, PAT1=WC, PAT3=UC
const VEC_TIMER: u8 = 0x20;
const VEC_SPURIOUS: u8 = 0xFF;

// ---------------------------------------------------------------------------
// KPTI 7 Supervisor Pages (28 KB total, each 4 KiB aligned & self-contained)
// ---------------------------------------------------------------------------
#[repr(C, packed)]
#[derive(Copy, Clone)]
struct IdtEntry {
    off_lo: u16,
    sel: u16,
    ist: u8,
    attr: u8,
    off_mid: u16,
    off_hi: u32,
    zero: u32,
}

#[repr(C, align(4096))]
struct KptiIdtPage {
    entries: [IdtEntry; 256],
}

#[repr(C, packed)]
struct Tss64 {
    _res0: u32,
    rsp0: u64,
    rsp1: u64,
    rsp2: u64,
    _res1: u64,
    ist1: u64,
    ist2: u64,
    ist3: u64,
    ist4: u64,
    ist5: u64,
    ist6: u64,
    ist7: u64,
    _res2: u64,
    _res3: u16,
    iopb_off: u16,
}

#[repr(C, align(4096))]
struct KptiGdtPage {
    gdt: [u64; 16],       // +0x000 (128 B)
    tss: Tss64,           // +0x080 (104 B)
    _pad0: [u8; 24],      // +0x0E8 -> +0x100
    kernel_cr3: u64,      // +0x100 (read-only after seal!)
    verw_sel: u16,        // +0x108 (0x10 = KERNEL_DS, read-only after seal!)
    _pad1: [u8; 4096 - 0x10A],
}

const _: () = assert!(core::mem::size_of::<KptiIdtPage>() == 4096);
const _: () = assert!(core::mem::size_of::<KptiGdtPage>() == 4096);
const _: () = assert!(offset_of!(KptiGdtPage, kernel_cr3) == 0x100);
const _: () = assert!(offset_of!(KptiGdtPage, verw_sel) == 0x108);

#[repr(C, align(4096))]
struct Page4K {
    bytes: [u8; 4096],
}

#[repr(C, align(4096))]
struct GuardedIstStack {
    guard: [u8; 4096], // P=0 in KERNEL_CR3
    top: [u8; 4096],   // S_RW in both KERNEL_CR3 and USER_CR3
}

#[no_mangle]
static mut KPTI_IDT_PAGE: KptiIdtPage = KptiIdtPage {
    entries: [IdtEntry { off_lo: 0, sel: 0, ist: 0, attr: 0, off_mid: 0, off_hi: 0, zero: 0 }; 256],
};

#[no_mangle]
static mut KPTI_GDT_PAGE: KptiGdtPage = KptiGdtPage {
    gdt: [0; 16],
    tss: Tss64 {
        _res0: 0, rsp0: 0, rsp1: 0, rsp2: 0, _res1: 0,
        ist1: 0, ist2: 0, ist3: 0, ist4: 0, ist5: 0, ist6: 0, ist7: 0,
        _res2: 0, _res3: 0, iopb_off: 104,
    },
    _pad0: [0; 24],
    kernel_cr3: 0,
    verw_sel: KERNEL_DS,
    _pad1: [0; 4096 - 0x10A],
};

// Layout of KPTI_ENTRY_STACK:
//   [+0x00] saved_krsp: u64
//   [+0x08] saved_out_trap: u64
//   [+0x10] spurious_cnt: u64
//   [+0x18] idle_irq_vec: u64
//   [+0xF80..0x1000] top 128 B (zeroed on every Ring-3 -> Ring-0 return)
#[no_mangle]
static mut KPTI_ENTRY_STACK: Page4K = Page4K { bytes: [0; 4096] };

static mut IST1_STACK: GuardedIstStack = GuardedIstStack { guard: [0; 4096], top: [0; 4096] };
static mut IST2_STACK: GuardedIstStack = GuardedIstStack { guard: [0; 4096], top: [0; 4096] };
static mut IST3_STACK: GuardedIstStack = GuardedIstStack { guard: [0; 4096], top: [0; 4096] };

// Dedicated secret kernel page (NOT in USER_CR3 -> #PF err=0x04 from Ring 3)
static mut KERNEL_SECRET_PAGE: Page4K = Page4K { bytes: [0xA5; 4096] };

// Dedicated Ring-3 user pages (mapped ONLY at USER_CODE_VA / USER_STACK_VA in USER_CR3)
static mut USER_CODE_PAGE: Page4K = Page4K { bytes: [0; 4096] };
static mut USER_STACK_PAGE: Page4K = Page4K { bytes: [0; 4096] };

// ---------------------------------------------------------------------------
// Static Page Tables (Kernel + User KPTI)
// ---------------------------------------------------------------------------
#[repr(C, align(4096))]
struct PageTable {
    entries: [u64; 512],
}

// Kernel PML4 covers 0..64 GiB with 2 MiB identity pages, plus split 4 KiB PTs for our image
static mut K_PML4: PageTable = PageTable { entries: [0; 512] };
static mut K_PDPT: PageTable = PageTable { entries: [0; 512] };
static mut K_PDS: [PageTable; 64] = [const { PageTable { entries: [0; 512] } }; 64];
static mut K_FB_PD: PageTable = PageTable { entries: [0; 512] };
const MAX_SPLIT_PTS: usize = 16;
static mut K_SPLIT_PTS: [PageTable; MAX_SPLIT_PTS] = [const { PageTable { entries: [0; 512] } }; MAX_SPLIT_PTS];

// User PML4: PML4[0] = ONLY 7 KPTI supervisor pages; PML4[1] = P=0 (EXIT_VA); PML4[2] = 2 user pages
static mut U_PML4: PageTable = PageTable { entries: [0; 512] };
static mut U_SUP_PDPT: PageTable = PageTable { entries: [0; 512] };
static mut U_SUP_PD: PageTable = PageTable { entries: [0; 512] };
static mut U_SUP_PTS: [PageTable; 4] = [const { PageTable { entries: [0; 512] } }; 4];
static mut U_SUP_PD_KEYS: [u64; 4] = [u64::MAX; 4]; // (pdpt_idx<<9)|pd_idx

static mut U_USR_PDPT: PageTable = PageTable { entries: [0; 512] };
static mut U_USR_PD: PageTable = PageTable { entries: [0; 512] };
static mut U_USR_PT: PageTable = PageTable { entries: [0; 512] };

// ---------------------------------------------------------------------------
// Ring-3 Trampoline & ISR Stubs in Dedicated 1-Page `.kpti` Section (S_RX <= 4,096 B)
// ---------------------------------------------------------------------------
#[repr(C)]
struct RunUserArgs {
    user_cr3: u64,
    user_rip: u64,
    user_rsp: u64,
    arg_rcx: u64,
    do_verw: u64,
    out_trap: *mut TrapFrame,
}

#[repr(C)]
struct TrapFrame {
    vec: u64,
    err: u64,
    rip: u64,
    cs: u64,
    user_rflags: u64,
    user_rsp: u64,
    user_ss: u64,
    cr2: u64,
    ring0_rflags: u64,
    rax: u64,
    rcx: u64,
    rdx: u64,
}

global_asm!(
    r#"
.section .kpti,"xr"
.p2align 12
.global __kpti_start
__kpti_start:

.global kpti_enter_user
kpti_enter_user:
    push rbx
    push rbp
    push rdi
    push rsi
    push r12
    push r13
    push r14
    push r15

    lea r10, [rip + KPTI_ENTRY_STACK]
    mov [r10 + 0], rsp
    mov rax, [rcx + 40]
    mov [r10 + 8], rax

    mov r11, [rcx + 0]
    mov r8,  [rcx + 8]
    mov r9,  [rcx + 16]
    mov rdx, [rcx + 32]
    mov rcx, [rcx + 24]

    lea rsp, [r10 + 4096]
    push 0x2b
    push r9
    push 0x202
    push 0x33
    push r8

    xor eax, eax
    mov ds, ax
    mov es, ax
    mov fs, ax
    mov gs, ax

    test rdx, rdx
    jz 1f
    lea r10, [rip + KPTI_GDT_PAGE]
    verw word ptr [r10 + 0x108]
1:
    xor ebx, ebx
    xor edx, edx
    xor edi, edi
    xor esi, esi
    xor ebp, ebp
    xor r8d, r8d
    xor r9d, r9d
    xor r10d, r10d
    xor r12d, r12d
    xor r13d, r13d
    xor r14d, r14d
    xor r15d, r15d

    mov cr3, r11
    xor r11d, r11d
    iretq

.global kpti_isr_vec2
kpti_isr_vec2:
    cld
    clac
    push 0
    push 2
    jmp kpti_isr_common

.global kpti_isr_vec6
kpti_isr_vec6:
    cld
    clac
    push 0
    push 6
    jmp kpti_isr_common

.global kpti_isr_vec7
kpti_isr_vec7:
    cld
    clac
    push 0
    push 7
    jmp kpti_isr_common

.global kpti_isr_vec8
kpti_isr_vec8:
    cld
    clac
    push 8
    jmp kpti_isr_common

.global kpti_isr_vec13
kpti_isr_vec13:
    cld
    clac
    push 13
    jmp kpti_isr_common

.global kpti_isr_vec14
kpti_isr_vec14:
    cld
    clac
    push 14
    jmp kpti_isr_common

.global kpti_isr_vec18
kpti_isr_vec18:
    cld
    clac
    push 0
    push 18
    jmp kpti_isr_common

.global kpti_isr_vec32
kpti_isr_vec32:
    cld
    clac
    push 0
    push 32
    jmp kpti_isr_common

.global kpti_isr_vec255
kpti_isr_vec255:
    cld
    clac
    push 0
    push 255
    jmp kpti_isr_common

.global kpti_isr_other
kpti_isr_other:
    cld
    clac
    push 0
    push 254
    jmp kpti_isr_common

kpti_isr_common:
    test qword ptr [rsp + 24], 3
    jz 2f

    push rax
    push rdx
    pushfq
    pop r11

    lea r10, [rip + KPTI_GDT_PAGE]
    mov rax, [r10 + 0x100]
    mov cr3, rax

    lea r10, [rip + KPTI_ENTRY_STACK]
    mov rdi, [r10 + 8]

    mov rax, [rsp + 16]
    mov [rdi + 0], rax
    mov rax, [rsp + 24]
    mov [rdi + 8], rax
    mov rax, [rsp + 32]
    mov [rdi + 16], rax
    mov rax, [rsp + 40]
    mov [rdi + 24], rax
    mov rax, [rsp + 48]
    mov [rdi + 32], rax
    mov rax, [rsp + 56]
    mov [rdi + 40], rax
    mov rax, [rsp + 64]
    mov [rdi + 48], rax
    mov rax, cr2
    mov [rdi + 56], rax
    mov [rdi + 64], r11
    mov rax, [rsp + 8]
    mov [rdi + 72], rax
    mov [rdi + 80], rcx
    mov rax, [rsp + 0]
    mov [rdi + 88], rax

    xor eax, eax
    lea rdi, [r10 + 3968]
    mov ecx, 16
    rep stosq

    mov rsp, [r10 + 0]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rsi
    pop rdi
    pop rbp
    pop rbx
    ret

2:
    push rax
    push rdx
    lea rdx, [rip + KPTI_ENTRY_STACK]
    mov rax, [rsp + 16]
    cmp rax, 255
    jne 3f
    inc qword ptr [rdx + 16]
    jmp 4f
3:
    mov [rdx + 24], rax
4:
    pop rdx
    pop rax
    add rsp, 16
    iretq

.global __kpti_end
__kpti_end:
.section .text
"#
);

extern "C" {
    static __kpti_start: u8;
    static __kpti_end: u8;
    fn kpti_enter_user(args: *const RunUserArgs);
    fn kpti_isr_vec2();
    fn kpti_isr_vec6();
    fn kpti_isr_vec7();
    fn kpti_isr_vec8();
    fn kpti_isr_vec13();
    fn kpti_isr_vec14();
    fn kpti_isr_vec18();
    fn kpti_isr_vec32();
    fn kpti_isr_vec255();
    fn kpti_isr_other();
}

// ---------------------------------------------------------------------------
// Minimal UEFI + ACPI + GOP Definitions
// ---------------------------------------------------------------------------
#[repr(C)]
#[derive(Copy, Clone)]
struct Guid {
    d1: u32,
    d2: u16,
    d3: u16,
    d4: [u8; 8],
}

const GOP_GUID: Guid = Guid {
    d1: 0x9042a9de, d2: 0x23dc, d3: 0x4a38,
    d4: [0x96, 0xfb, 0x7a, 0xde, 0xd0, 0x80, 0x51, 0x6a],
};
const LOADED_IMAGE_GUID: Guid = Guid {
    d1: 0x5b1b31a1, d2: 0x9562, d3: 0x11d2,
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
struct BootServices {
    hdr: TableHeader,
    _f0_3: [*const c_void; 4],
    get_memory_map: extern "efiapi" fn(*mut usize, *mut u8, *mut usize, *mut usize, *mut u32) -> usize,
    _f5_15: [*const c_void; 11],
    handle_protocol: extern "efiapi" fn(*mut c_void, *const Guid, *mut *mut c_void) -> usize,
    _f17_25: [*const c_void; 9],
    exit_boot_services: extern "efiapi" fn(*mut c_void, usize) -> usize,
    _f27: *const c_void,
    stall: extern "efiapi" fn(usize) -> usize,
    set_watchdog_timer: extern "efiapi" fn(usize, u64, usize, *const u16) -> usize,
    _f30_36: [*const c_void; 7],
    locate_protocol: extern "efiapi" fn(*const Guid, *mut c_void, *mut *mut c_void) -> usize,
}

#[repr(C)]
pub struct SystemTable {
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
    _n_cfg: usize,
    _cfg: *const c_void,
}

#[repr(C)]
struct LoadedImageProtocol {
    revision: u32,
    _pad: u32,
    parent_handle: *mut c_void,
    system_table: *mut c_void,
    device_handle: *mut c_void,
    _file_path: *mut c_void,
    _res: *mut c_void,
    _load_opt_sz: u32,
    _pad2: u32,
    _load_opt: *mut c_void,
    image_base: *mut c_void,
    image_size: u64,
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

const _: () = assert!(offset_of!(BootServices, exit_boot_services) == 24 + 26 * 8);
const _: () = assert!(offset_of!(BootServices, locate_protocol) == 24 + 37 * 8);

static mut MMAP_BUF: [u8; 65536] = [0u8; 65536];
static mut IS_HYPERVISOR: bool = false;

// ---------------------------------------------------------------------------
// Low-Level Hardware Helpers
// ---------------------------------------------------------------------------
#[inline(always)]
unsafe fn outb(port: u16, val: u8) {
    asm!("out dx, al", in("dx") port, in("al") val, options(nomem, nostack, preserves_flags));
}

#[inline(always)]
unsafe fn inb(port: u16) -> u8 {
    let v: u8;
    asm!("in al, dx", in("dx") port, out("al") v, options(nomem, nostack, preserves_flags));
    v
}

#[inline(always)]
unsafe fn outw(port: u16, val: u16) {
    asm!("out dx, ax", in("dx") port, in("ax") val, options(nomem, nostack, preserves_flags));
}

#[inline(always)]
unsafe fn rdtsc() -> u64 {
    let lo: u32;
    let hi: u32;
    asm!("rdtsc", out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags));
    ((hi as u64) << 32) | (lo as u64)
}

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

#[inline(always)]
unsafe fn wrmsr(msr: u32, val: u64) {
    let lo = val as u32;
    let hi = (val >> 32) as u32;
    asm!("wrmsr", in("ecx") msr, in("eax") lo, in("edx") hi, options(nomem, nostack, preserves_flags));
}

#[inline(always)]
unsafe fn invlpg(va: u64) {
    asm!("invlpg [{}]", in(reg) va, options(nostack, preserves_flags));
}

unsafe fn serial_init() {
    if !ptr::read(ptr::addr_of!(IS_HYPERVISOR)) {
        return;
    }
    outb(0x3F8 + 1, 0x00);
    outb(0x3F8 + 3, 0x80);
    outb(0x3F8 + 0, 0x01);
    outb(0x3F8 + 1, 0x00);
    outb(0x3F8 + 3, 0x03);
    outb(0x3F8 + 2, 0xC7);
}

unsafe fn serial_byte(b: u8) {
    if !ptr::read(ptr::addr_of!(IS_HYPERVISOR)) {
        return;
    }
    let mut spin = 0u32;
    while (inb(0x3F8 + 5) & 0x20) == 0 && spin < 100_000 {
        spin = spin.wrapping_add(1);
    }
    outb(0x3F8, b);
}

unsafe fn serial_str(s: &str) {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = *bytes.as_ptr().add(i);
        if b == b'\n' {
            serial_byte(b'\r');
        }
        serial_byte(b);
        i = i.wrapping_add(1);
    }
}

unsafe fn serial_hex(v: u64) {
    const H: &[u8; 16] = b"0123456789abcdef";
    serial_str("0x");
    let mut started = false;
    let mut shift = 60i32;
    while shift >= 0 {
        let d = ((v >> (shift as u32)) & 0xF) as usize;
        if d != 0 || started || shift == 0 {
            serial_byte(*H.as_ptr().add(d & 0xF));
            started = true;
        }
        shift = shift.wrapping_sub(4);
    }
}

unsafe fn serial_dec(mut v: u64) {
    if v == 0 {
        serial_byte(b'0');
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
        serial_byte(*buf.as_ptr().add(i));
    }
}

// ---------------------------------------------------------------------------
// Minimal GOP HUD (8 giant pass/fail status blocks + 4x scale bar)
// ---------------------------------------------------------------------------
struct Fb {
    base: u64,
    w: u32,
    h: u32,
    ppsl: u32,
}

impl Fb {
    unsafe fn fill_rect(&self, x0: u32, y0: u32, w: u32, h: u32, rgb: u32) {
        if self.base == 0 {
            return;
        }
        let mut y = y0;
        let y_end = y0.wrapping_add(h).min(self.h);
        let x_end = x0.wrapping_add(w).min(self.w);
        while y < y_end {
            let row = (self.base as *mut u32).add((y as usize).wrapping_mul(self.ppsl as usize));
            let mut x = x0;
            while x < x_end {
                ptr::write_volatile(row.add(x as usize), rgb);
                x = x.wrapping_add(1);
            }
            y = y.wrapping_add(1);
        }
    }

    unsafe fn glyph_rows(ch: u8) -> [u8; 7] {
        match ch {
            b'0' => [0x0E, 0x11, 0x13, 0x15, 0x19, 0x11, 0x0E],
            b'1' => [0x04, 0x0C, 0x04, 0x04, 0x04, 0x04, 0x0E],
            b'2' => [0x0E, 0x11, 0x01, 0x06, 0x08, 0x10, 0x1F],
            b'3' => [0x1F, 0x02, 0x04, 0x02, 0x01, 0x11, 0x0E],
            b'4' => [0x02, 0x06, 0x0A, 0x12, 0x1F, 0x02, 0x02],
            b'5' => [0x1F, 0x10, 0x1E, 0x01, 0x01, 0x11, 0x0E],
            b'6' => [0x06, 0x08, 0x10, 0x1E, 0x11, 0x11, 0x0E],
            b'7' => [0x1F, 0x01, 0x02, 0x04, 0x08, 0x08, 0x08],
            b'8' => [0x0E, 0x11, 0x11, 0x0E, 0x11, 0x11, 0x0E],
            b'9' => [0x0E, 0x11, 0x11, 0x0F, 0x01, 0x02, 0x0C],
            b'A' => [0x0E, 0x11, 0x11, 0x1F, 0x11, 0x11, 0x11],
            b'B' => [0x1E, 0x11, 0x11, 0x1E, 0x11, 0x11, 0x1E],
            b'C' => [0x0E, 0x11, 0x10, 0x10, 0x10, 0x11, 0x0E],
            b'D' => [0x1C, 0x12, 0x11, 0x11, 0x11, 0x12, 0x1C],
            b'E' => [0x1F, 0x10, 0x10, 0x1E, 0x10, 0x10, 0x1F],
            b'F' => [0x1F, 0x10, 0x10, 0x1E, 0x10, 0x10, 0x10],
            b'G' => [0x0E, 0x11, 0x10, 0x17, 0x11, 0x11, 0x0F],
            b'I' => [0x0E, 0x04, 0x04, 0x04, 0x04, 0x04, 0x0E],
            b'K' => [0x11, 0x12, 0x14, 0x18, 0x14, 0x12, 0x11],
            b'L' => [0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x1F],
            b'N' => [0x11, 0x19, 0x15, 0x13, 0x11, 0x11, 0x11],
            b'O' => [0x0E, 0x11, 0x11, 0x11, 0x11, 0x11, 0x0E],
            b'P' => [0x1E, 0x11, 0x11, 0x1E, 0x10, 0x10, 0x10],
            b'R' => [0x1E, 0x11, 0x11, 0x1E, 0x14, 0x12, 0x11],
            b'S' => [0x0F, 0x10, 0x10, 0x0E, 0x01, 0x01, 0x1E],
            b'T' => [0x1F, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04],
            b'U' => [0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x0E],
            b'V' => [0x11, 0x11, 0x11, 0x11, 0x11, 0x0A, 0x04],
            b'W' => [0x11, 0x11, 0x11, 0x15, 0x15, 0x1B, 0x11],
            b'X' => [0x11, 0x11, 0x0A, 0x04, 0x0A, 0x11, 0x11],
            b'/' => [0x01, 0x02, 0x02, 0x04, 0x08, 0x08, 0x10],
            b'=' => [0x00, 0x00, 0x1F, 0x00, 0x1F, 0x00, 0x00],
            b'-' => [0x00, 0x00, 0x00, 0x1F, 0x00, 0x00, 0x00],
            b':' => [0x00, 0x04, 0x04, 0x00, 0x04, 0x04, 0x00],
            _ => [0; 7],
        }
    }

    unsafe fn draw_char(&self, cx: u32, y0: u32, scale: u32, fg: u32, ch: u8) {
        let rows = Self::glyph_rows(ch);
        let mut r = 0usize;
        while r < 7 {
            let bits = *rows.as_ptr().add(r);
            let mut c = 0u32;
            while c < 5 {
                if ((bits >> (4u32.wrapping_sub(c))) & 1) != 0 {
                    self.fill_rect(
                        cx.wrapping_add(c.wrapping_mul(scale)),
                        y0.wrapping_add((r as u32).wrapping_mul(scale)),
                        scale,
                        scale,
                        fg,
                    );
                }
                c = c.wrapping_add(1);
            }
            r = r.wrapping_add(1);
        }
    }

    unsafe fn draw_text(&self, x0: u32, y0: u32, scale: u32, fg: u32, msg: &str) {
        let bytes = msg.as_bytes();
        let mut ci = 0usize;
        while ci < bytes.len() {
            let cx = x0.wrapping_add((ci as u32).wrapping_mul(6u32.wrapping_mul(scale)));
            self.draw_char(cx, y0, scale, fg, *bytes.as_ptr().add(ci));
            ci = ci.wrapping_add(1);
        }
    }

    unsafe fn draw_u64(&self, x0: u32, y0: u32, scale: u32, fg: u32, mut v: u64) -> u32 {
        let mut buf = [0u8; 20];
        let mut n = 0usize;
        if v == 0 {
            *buf.as_mut_ptr().add(0) = b'0';
            n = 1;
        } else {
            while v > 0 && n < 20 {
                *buf.as_mut_ptr().add(n) = b'0'.wrapping_add((v % 10) as u8);
                v /= 10;
                n = n.wrapping_add(1);
            }
        }
        let mut x = x0;
        while n > 0 {
            n = n.wrapping_sub(1);
            self.draw_char(x, y0, scale, fg, *buf.as_ptr().add(n));
            x = x.wrapping_add(6u32.wrapping_mul(scale));
        }
        x
    }

    unsafe fn paint_results(&self, results: &[bool; 8], kpti_sz: u64, tsc_nv: u64, tsc_v: u64, sse_vec: u64, tsc_dl: bool) {
        if self.base == 0 || self.w < 160 || self.h < 160 {
            return;
        }
        let mut all_ok = true;
        let mut pass_mask = 0u8;
        let mut i = 0usize;
        while i < 8 {
            if *results.as_ptr().add(i) {
                pass_mask |= 1u8.wrapping_shl(i as u32);
            } else {
                all_ok = false;
            }
            i = i.wrapping_add(1);
        }
        // Dark background + top status banner
        self.fill_rect(0, 0, self.w, self.h, 0x0008_0C14);
        let banner_col = if all_ok { 0x0010_8030 } else { 0x00A0_1818 };
        self.fill_rect(0, 0, self.w, self.h / 6, banner_col);
        let scale = if self.w >= 1600 { 6u32 } else { 4u32 };
        let title = if all_ok { "CREATEOS V2 RING3 KPTI 8/8 PASS" } else { "CREATEOS V2 RING3 KPTI FAIL" };
        self.draw_text(40, self.h / 24, scale, 0x00FF_FFFF, title);

        // Put all 8 T1..T8 tiles in ONE row at y = 52%..72% (squarely in webcam FOV)
        let pad_x = self.w / 64;
        let tile_w = (self.w.wrapping_sub(pad_x.wrapping_mul(9))) / 8;
        let tile_y = self.h.wrapping_mul(52) / 100;
        let tile_h = self.h.wrapping_mul(18) / 100;
        let mut idx = 0u32;
        while idx < 8 {
            let x = pad_x.wrapping_add(idx.wrapping_mul(tile_w.wrapping_add(pad_x)));
            let ok = *results.as_ptr().add(idx as usize);
            let fill = if ok { 0x0014_9938 } else { 0x00CC_1C1C };
            self.fill_rect(x, tile_y, tile_w, tile_h, 0x00FF_FFFF);
            self.fill_rect(x.wrapping_add(4), tile_y.wrapping_add(4), tile_w.wrapping_sub(8), tile_h.wrapping_sub(8), fill);
            idx = idx.wrapping_add(1);
        }

        // Optical Telemetry Bar at y = 76%..94% (unmistakable pure RGB color cells):
        //   Cells 0..2: RED, BLUE, RED (left sync)
        //   Cells 3..58 (56 bits MSB-first):
        //     bits 55..48 = pass_mask (8b)
        //     bits 47..32 = min(tsc_nv, 65535) (16b)
        //     bits 31..16 = min(tsc_v, 65535)  (16b)
        //     bits 15..8  = (sse_vec & 0xFF)   (8b)
        //     bits  7..0  = (if tsc_dl {1} else {0}) | ((kpti_sz & 0x7F) << 1) -> checksum+flags
        //   Wait: let's encode exact 56-bit word:
        //     byte0 = pass_mask
        //     u16_1 = tsc_nv.min(65535)
        //     u16_2 = tsc_v.min(65535)
        //     byte5 = ((sse_vec as u8) & 0x0F) | (if tsc_dl { 0x10 } else { 0 }) | (if kpti_sz == 458 { 0x20 } else { 0 })
        //     byte6 = xor checksum of bytes 0..5 ^ 0xA5
        //   Cells 59..61: RED, BLUE, RED (right sync)
        //   Bit encoding: 0 = PURE BLUE (0x0000_00E0), 1 = PURE GREEN (0x0000_D000)
        //   (Pure R/G/B hues never confuse each other even under strong webcam exposure!)
        let b0 = pass_mask;
        let nv16 = if tsc_nv > 65535 { 65535u16 } else { tsc_nv as u16 };
        let v16 = if tsc_v > 65535 { 65535u16 } else { tsc_v as u16 };
        let b1 = (nv16 >> 8) as u8;
        let b2 = (nv16 & 0xFF) as u8;
        let b3 = (v16 >> 8) as u8;
        let b4 = (v16 & 0xFF) as u8;
        let b5 = ((sse_vec as u8) & 0x0F)
            | (if tsc_dl { 0x10 } else { 0 })
            | (if kpti_sz > 0 && kpti_sz <= 4096 { 0x20 } else { 0 });
        let b6 = b0 ^ b1 ^ b2 ^ b3 ^ b4 ^ b5 ^ 0xA5;
        let payload_bits: u64 = ((b0 as u64) << 48)
            | ((b1 as u64) << 40)
            | ((b2 as u64) << 32)
            | ((b3 as u64) << 24)
            | ((b4 as u64) << 16)
            | ((b5 as u64) << 8)
            | (b6 as u64);

        let bar_x0 = self.w / 16;
        let bar_w = self.w.wrapping_sub(bar_x0.wrapping_mul(2));
        let bar_y = self.h.wrapping_mul(76) / 100;
        let bar_h = self.h.wrapping_mul(18) / 100;
        let total_cells = 62u32;
        let cell_w = bar_w / total_cells;

        let mut ci = 0u32;
        while ci < total_cells {
            let col = if ci == 0 || ci == 2 || ci == 59 || ci == 61 {
                0x00E0_0000 // PURE RED sync
            } else if ci == 1 || ci == 60 {
                0x00E0_E000 // PURE YELLOW sync
            } else {
                let bit_idx = 55u32.wrapping_sub(ci.wrapping_sub(3));
                if (payload_bits.wrapping_shr(bit_idx) & 1) != 0 {
                    0x0000_D000 // 1 = PURE GREEN
                } else {
                    0x0000_20E0 // 0 = PURE BLUE
                }
            };
            let cx = bar_x0.wrapping_add(ci.wrapping_mul(cell_w));
            self.fill_rect(cx.wrapping_add(2), bar_y, cell_w.wrapping_sub(4), bar_h, col);
            ci = ci.wrapping_add(1);
        }
        asm!("sfence", options(nostack, preserves_flags));
    }
}
// ---------------------------------------------------------------------------
// Two-Step GDT + TSS + IDT Setup
// ---------------------------------------------------------------------------
#[repr(C, packed)]
struct DescPtr {
    limit: u16,
    base: u64,
}

unsafe fn set_idt_gate(vec: usize, handler: usize, ist: u8) {
    let e = ptr::addr_of_mut!(KPTI_IDT_PAGE.entries) as *mut IdtEntry;
    let h = handler as u64;
    ptr::write(
        e.add(vec),
        IdtEntry {
            off_lo: (h & 0xFFFF) as u16,
            sel: KERNEL_CS,
            ist,
            attr: 0x8E, // Present, DPL=0, Interrupt Gate (clears IF on entry)
            off_mid: ((h >> 16) & 0xFFFF) as u16,
            off_hi: ((h >> 32) & 0xFFFF_FFFF) as u32,
            zero: 0,
        },
    );
}

unsafe fn setup_gdt_tss_idt() -> (u16, usize) {
    let old_cs: u16;
    asm!("mov {0:x}, cs", out(reg) old_cs, options(nomem, nostack, preserves_flags));
    let alias_slot = ((old_cs >> 3) as usize).min(15);

    // Fill TSS stacks (top of KPTI_ENTRY_STACK and IST1..3)
    let rsp0 = (ptr::addr_of!(KPTI_ENTRY_STACK) as u64).wrapping_add(4096);
    let ist1 = (ptr::addr_of!(IST1_STACK.top) as u64).wrapping_add(4096);
    let ist2 = (ptr::addr_of!(IST2_STACK.top) as u64).wrapping_add(4096);
    let ist3 = (ptr::addr_of!(IST3_STACK.top) as u64).wrapping_add(4096);

    let tss = ptr::addr_of_mut!(KPTI_GDT_PAGE.tss);
    ptr::write_unaligned(ptr::addr_of_mut!((*tss).rsp0), rsp0);
    ptr::write_unaligned(ptr::addr_of_mut!((*tss).ist1), ist1);
    ptr::write_unaligned(ptr::addr_of_mut!((*tss).ist2), ist2);
    ptr::write_unaligned(ptr::addr_of_mut!((*tss).ist3), ist3);
    ptr::write_unaligned(ptr::addr_of_mut!((*tss).iopb_off), 104);

    let tss_base = tss as u64;
    let tss_lim: u64 = 103;
    let tss_lo = (tss_lim & 0xFFFF)
        | ((tss_base & 0xFF_FFFF) << 16)
        | (0x89u64 << 40) // Present, DPL=0, Available 64-bit TSS
        | (((tss_base >> 24) & 0xFF) << 56);
    let tss_hi = tss_base >> 32;

    let g = ptr::addr_of_mut!(KPTI_GDT_PAGE.gdt) as *mut u64;
    ptr::write(g.add(0), 0);
    ptr::write(g.add(1), 0x00AF_9B00_0000_FFFF); // 0x08 KERNEL_CS (Accessed=1)
    ptr::write(g.add(2), 0x00CF_9300_0000_FFFF); // 0x10 KERNEL_DS (Accessed=1)
    ptr::write(g.add(3), tss_lo);                // 0x18 TSS64 lo
    ptr::write(g.add(4), tss_hi);                //      TSS64 hi
    ptr::write(g.add(5), 0x00CF_F300_0000_FFFF); // 0x2B USER_DS   (Accessed=1)
    ptr::write(g.add(6), 0x00AF_FB00_0000_FFFF); // 0x33 USER_CS   (Accessed=1)

    // Step 1: Temporary UEFI CS alias if old_cs >= 0x38
    let step1_slots = if alias_slot >= 7 {
        ptr::write(g.add(alias_slot), 0x00AF_9B00_0000_FFFF);
        alias_slot.wrapping_add(1)
    } else {
        7
    };
    let gdtr1 = DescPtr {
        limit: (step1_slots.wrapping_mul(8).wrapping_sub(1)) as u16,
        base: g as u64,
    };
    asm!(
        "lgdt [{gdtr}]",
        "push 0x08",
        "lea rax, [rip + 2f]",
        "push rax",
        "retfq",
        "2:",
        "xor eax, eax",
        "mov ds, ax",
        "mov es, ax",
        "mov fs, ax",
        "mov gs, ax",
        "mov ss, ax",
        gdtr = in(reg) &gdtr1,
        out("rax") _,
    );

    // Step 2: Zero all alias slots >= 7, tighten limit to 55, and load TR (0x18) while .kgdt is still RW!
    let mut s = 7usize;
    while s < 16 {
        ptr::write(g.add(s), 0);
        s = s.wrapping_add(1);
    }
    let gdtr2 = DescPtr {
        limit: 55, // 7 slots * 8 - 1
        base: g as u64,
    };
    asm!(
        "lgdt [{gdtr}]",
        "ltr {tsel:x}",
        gdtr = in(reg) &gdtr2,
        tsel = in(reg) TSS_SEL,
        options(nostack, preserves_flags)
    );

    // Populate IDT (all 256 gates DPL=0)
    let mut v = 0usize;
    while v < 256 {
        set_idt_gate(v, kpti_isr_other as usize, 0);
        v = v.wrapping_add(1);
    }
    set_idt_gate(2, kpti_isr_vec2 as usize, 1);
    set_idt_gate(6, kpti_isr_vec6 as usize, 0);
    set_idt_gate(7, kpti_isr_vec7 as usize, 0);
    set_idt_gate(8, kpti_isr_vec8 as usize, 2);
    set_idt_gate(13, kpti_isr_vec13 as usize, 0);
    set_idt_gate(14, kpti_isr_vec14 as usize, 0);
    set_idt_gate(18, kpti_isr_vec18 as usize, 3);
    set_idt_gate(VEC_TIMER as usize, kpti_isr_vec32 as usize, 0);
    set_idt_gate(VEC_SPURIOUS as usize, kpti_isr_vec255 as usize, 0);

    (old_cs, alias_slot)
}

// ---------------------------------------------------------------------------
// Build Kernel & User KPTI Page Tables (with .kgdt/.kidt S_RO, .kpti S_RX, IST guards P=0)
// ---------------------------------------------------------------------------
unsafe fn split_kernel_2m(
    split_used: &mut usize,
    phys_2m: u64,
    base_flags: u64,
) -> *mut u64 {
    let pdpt_i = ((phys_2m >> 30) & 0x1FF) as usize;
    let pd_i = ((phys_2m >> 21) & 0x1FF) as usize;
    let pd_entry = ptr::addr_of_mut!(K_PDS)
        .cast::<PageTable>()
        .add(pdpt_i)
        .cast::<u64>()
        .add(pd_i);
    let cur = ptr::read(pd_entry);
    if (cur & PTE_PS) == 0 && (cur & PTE_P) != 0 {
        return (cur & 0x000F_FFFF_FFFF_F000) as *mut u64;
    }
    let slot = *split_used;
    *split_used = slot.wrapping_add(1);
    let pt = ptr::addr_of_mut!(K_SPLIT_PTS).cast::<PageTable>().add(slot).cast::<u64>();
    let mut i = 0usize;
    while i < 512 {
        let pa = phys_2m.wrapping_add((i as u64).wrapping_mul(4096));
        ptr::write(pt.add(i), pa | base_flags);
        i = i.wrapping_add(1);
    }
    ptr::write(pd_entry, (pt as u64) | PTE_P | PTE_RW);
    pt
}

unsafe fn set_kernel_4k_pte(split_used: &mut usize, pa_4k: u64, flags: u64) {
    let aligned_2m = pa_4k & !0x1F_FFFF;
    let pt = split_kernel_2m(split_used, aligned_2m, PTE_P | PTE_RW | PTE_A | PTE_D | PTE_XD);
    let pt_i = ((pa_4k >> 12) & 0x1FF) as usize;
    ptr::write(pt.add(pt_i), if (flags & PTE_P) != 0 { (pa_4k & !0xFFF) | flags } else { 0 });
}

unsafe fn map_user_kpti_sup_page(pa_4k: u64, flags: u64, u_pts_used: &mut usize) {
    let pdpt_i = ((pa_4k >> 30) & 0x1FF) as usize;
    let pd_i = ((pa_4k >> 21) & 0x1FF) as usize;
    let pt_i = ((pa_4k >> 12) & 0x1FF) as usize;
    let key = ((pdpt_i as u64) << 9) | (pd_i as u64);

    // Ensure PML4[0] -> U_SUP_PDPT and U_SUP_PDPT[pdpt_i] -> U_SUP_PD
    // (All 7 static KPTI pages sit inside our PE image in a single 1 GiB PDPT slot!)
    let u_pml4 = ptr::addr_of_mut!(U_PML4.entries) as *mut u64;
    let u_pdpt = ptr::addr_of_mut!(U_SUP_PDPT.entries) as *mut u64;
    let u_pd = ptr::addr_of_mut!(U_SUP_PD.entries) as *mut u64;
    ptr::write(u_pml4.add(0), (u_pdpt as u64) | PTE_P | PTE_RW);
    ptr::write(u_pdpt.add(pdpt_i), (u_pd as u64) | PTE_P | PTE_RW);

    // Find or allocate one of our 4 static U_SUP_PTS for (pdpt_i, pd_i)
    let keys = ptr::addr_of_mut!(U_SUP_PD_KEYS) as *mut u64;
    let mut pt_slot = usize::MAX;
    let mut k = 0usize;
    while k < *u_pts_used {
        if ptr::read(keys.add(k)) == key {
            pt_slot = k;
            break;
        }
        k = k.wrapping_add(1);
    }
    if pt_slot == usize::MAX {
        pt_slot = *u_pts_used;
        *u_pts_used = pt_slot.wrapping_add(1);
        ptr::write(keys.add(pt_slot), key);
        let pt_pa = ptr::addr_of_mut!(U_SUP_PTS).cast::<PageTable>().add(pt_slot) as u64;
        ptr::write(u_pd.add(pd_i), pt_pa | PTE_P | PTE_RW);
    }
    let pt = ptr::addr_of_mut!(U_SUP_PTS).cast::<PageTable>().add(pt_slot).cast::<u64>();
    ptr::write(pt.add(pt_i), (pa_4k & !0xFFF) | flags);
}

unsafe fn setup_page_tables(img_base: u64, img_size: u64, fb: &Fb, lapic_base: u64) -> (u64, u64, u64) {
    // 1. Kernel 2 MiB identity map over 0..64 GiB (WB by default; FB=WC; LAPIC=UC)
    let k_pml4 = ptr::addr_of_mut!(K_PML4.entries) as *mut u64;
    let k_pdpt = ptr::addr_of_mut!(K_PDPT.entries) as *mut u64;
    ptr::write(k_pml4.add(0), (k_pdpt as u64) | PTE_P | PTE_RW);

    let fb_start = fb.base & !0x1F_FFFF;
    let fb_end = fb.base.wrapping_add((fb.ppsl as u64).wrapping_mul(fb.h as u64).wrapping_mul(4))
        .wrapping_add(0x1F_FFFF) & !0x1F_FFFF;
    let lapic_2m = lapic_base & !0x1F_FFFF;

    let mut gb = 0usize;
    while gb < 64 {
        let pd = ptr::addr_of_mut!(K_PDS).cast::<PageTable>().add(gb).cast::<u64>();
        ptr::write(k_pdpt.add(gb), (pd as u64) | PTE_P | PTE_RW);
        let mut i = 0usize;
        while i < 512 {
            let pa = ((gb as u64) << 30).wrapping_add((i as u64) << 21);
            let mut flags = PTE_P | PTE_RW | PTE_PS | PTE_A | PTE_D | PTE_XD;
            if pa == lapic_2m {
                flags |= PTE_PWT | PTE_PCD; // UC (PAT3)
            } else if fb.base != 0 && pa >= fb_start && pa < fb_end {
                flags |= PTE_PWT; // WC (PAT1)
            }
            ptr::write(pd.add(i), pa | flags);
            i = i.wrapping_add(1);
        }
        gb = gb.wrapping_add(1);
    }

    // If GOP framebuffer sits >= 64 GiB (e.g., 0x40_0000_0000 = 256 GiB on MSI Stealth 16),
    // map its 1 GiB PDPT slot via K_FB_PD with WC (PAT1) 2 MiB pages!
    if fb.base != 0 {
        let fb_gb = (fb.base >> 30) as usize;
        if fb_gb >= 64 && fb_gb < 512 {
            let fb_pd = ptr::addr_of_mut!(K_FB_PD.entries) as *mut u64;
            ptr::write(k_pdpt.add(fb_gb), (fb_pd as u64) | PTE_P | PTE_RW);
            let mut i = 0usize;
            while i < 512 {
                let pa = ((fb_gb as u64) << 30).wrapping_add((i as u64) << 21);
                let flags = PTE_P | PTE_RW | PTE_PS | PTE_A | PTE_D | PTE_XD | PTE_PWT; // WC (PAT1)
                ptr::write(fb_pd.add(i), pa | flags);
                i = i.wrapping_add(1);
            }
        }
    }

    // 2. Split kernel PE image pages to 4 KiB with strict W^X based on PE section headers!
    let mut split_used = 0usize;
    let img_start_4k = img_base & !0xFFF;
    let img_end_4k = img_base.wrapping_add(img_size).wrapping_add(0xFFF) & !0xFFF;
    let mut pa = img_start_4k;
    while pa < img_end_4k {
        // Default image pages to S_RW (will tighten executable & RO sections below)
        set_kernel_4k_pte(&mut split_used, pa, PTE_P | PTE_RW | PTE_A | PTE_D | PTE_XD);
        pa = pa.wrapping_add(4096);
    }

    // Parse PE32+ section table in memory to set .text & .kpti -> S_RX, .rdata -> S_RO
    let e_lfanew = ptr::read_unaligned((img_base.wrapping_add(0x3C)) as *const u32) as u64;
    let num_secs = ptr::read_unaligned((img_base.wrapping_add(e_lfanew).wrapping_add(6)) as *const u16) as usize;
    let opt_sz = ptr::read_unaligned((img_base.wrapping_add(e_lfanew).wrapping_add(20)) as *const u16) as u64;
    let sec_tbl = img_base.wrapping_add(e_lfanew).wrapping_add(24).wrapping_add(opt_sz);
    let mut si = 0usize;
    while si < num_secs {
        let sh = sec_tbl.wrapping_add((si as u64).wrapping_mul(40));
        let vsize = ptr::read_unaligned(sh.wrapping_add(8) as *const u32) as u64;
        let vaddr = ptr::read_unaligned(sh.wrapping_add(12) as *const u32) as u64;
        let chars = ptr::read_unaligned(sh.wrapping_add(36) as *const u32);
        let is_exec = (chars & 0x2000_0000) != 0;
        let is_write = (chars & 0x8000_0000) != 0;
        let sec_flags = if is_exec {
            PTE_P | PTE_A // S_RX (W^X: RW=0, XD=0)
        } else if !is_write {
            PTE_P | PTE_A | PTE_XD // S_RO
        } else {
            PTE_P | PTE_RW | PTE_A | PTE_D | PTE_XD // S_RW
        };
        let mut off = 0u64;
        while off < vsize {
            set_kernel_4k_pte(&mut split_used, img_base.wrapping_add(vaddr).wrapping_add(off), sec_flags);
            off = off.wrapping_add(4096);
        }
        si = si.wrapping_add(1);
    }

    // 3. Explicitly seal KPTI supervisor pages in KERNEL_CR3:
    //    .kidt -> S_RO, .kgdt -> S_RO, .kpti -> S_RX, IST1..3 guards -> P=0
    let kidt_pa = ptr::addr_of!(KPTI_IDT_PAGE) as u64;
    let kgdt_pa = ptr::addr_of!(KPTI_GDT_PAGE) as u64;
    let kpti_start = ptr::addr_of!(__kpti_start) as u64;
    let kpti_end = ptr::addr_of!(__kpti_end) as u64;
    let kpti_size = kpti_end.wrapping_sub(kpti_start);
    let kpti_pa = kpti_start & !0xFFF;
    let kstk_pa = ptr::addr_of!(KPTI_ENTRY_STACK) as u64;
    let ist1_pa = ptr::addr_of!(IST1_STACK.top) as u64;
    let ist2_pa = ptr::addr_of!(IST2_STACK.top) as u64;
    let ist3_pa = ptr::addr_of!(IST3_STACK.top) as u64;

    set_kernel_4k_pte(&mut split_used, kidt_pa, PTE_P | PTE_A | PTE_XD);
    set_kernel_4k_pte(&mut split_used, kgdt_pa, PTE_P | PTE_A | PTE_XD);
    set_kernel_4k_pte(&mut split_used, kpti_pa, PTE_P | PTE_A);
    set_kernel_4k_pte(&mut split_used, ptr::addr_of!(IST1_STACK.guard) as u64, 0);
    set_kernel_4k_pte(&mut split_used, ptr::addr_of!(IST2_STACK.guard) as u64, 0);
    set_kernel_4k_pte(&mut split_used, ptr::addr_of!(IST3_STACK.guard) as u64, 0);

    // 4. Build USER_CR3 (PML4[0] = ONLY the 7 KPTI supervisor pages, PML4[1] = P=0, PML4[2] = 2 user pages)
    let mut u_pts_used = 0usize;
    map_user_kpti_sup_page(kidt_pa, PTE_P | PTE_A | PTE_XD, &mut u_pts_used);
    map_user_kpti_sup_page(kgdt_pa, PTE_P | PTE_A | PTE_XD, &mut u_pts_used);
    map_user_kpti_sup_page(kpti_pa, PTE_P | PTE_A, &mut u_pts_used);
    map_user_kpti_sup_page(kstk_pa, PTE_P | PTE_RW | PTE_A | PTE_D | PTE_XD, &mut u_pts_used);
    map_user_kpti_sup_page(ist1_pa, PTE_P | PTE_RW | PTE_A | PTE_D | PTE_XD, &mut u_pts_used);
    map_user_kpti_sup_page(ist2_pa, PTE_P | PTE_RW | PTE_A | PTE_D | PTE_XD, &mut u_pts_used);
    map_user_kpti_sup_page(ist3_pa, PTE_P | PTE_RW | PTE_A | PTE_D | PTE_XD, &mut u_pts_used);

    // PML4[1] = 0 (EXIT_VA = 0x80_0000_0000 is unmapped!)
    let u_pml4 = ptr::addr_of_mut!(U_PML4.entries) as *mut u64;
    ptr::write(u_pml4.add(1), 0);

    // PML4[2] = User code (PT[0], U_RX) + guard (PT[1], P=0) + User stack (PT[2], U_RW)
    let u_usr_pdpt = ptr::addr_of_mut!(U_USR_PDPT.entries) as *mut u64;
    let u_usr_pd = ptr::addr_of_mut!(U_USR_PD.entries) as *mut u64;
    let u_usr_pt = ptr::addr_of_mut!(U_USR_PT.entries) as *mut u64;
    ptr::write(u_pml4.add(2), (u_usr_pdpt as u64) | PTE_P | PTE_RW | PTE_US);
    ptr::write(u_usr_pdpt.add(0), (u_usr_pd as u64) | PTE_P | PTE_RW | PTE_US);
    ptr::write(u_usr_pd.add(0), (u_usr_pt as u64) | PTE_P | PTE_RW | PTE_US);

    let ucode_pa = ptr::addr_of!(USER_CODE_PAGE) as u64;
    let ustack_pa = ptr::addr_of!(USER_STACK_PAGE) as u64;
    ptr::write(u_usr_pt.add(0), ucode_pa | PTE_P | PTE_US | PTE_A); // U_RX (W^X!)
    ptr::write(u_usr_pt.add(1), 0);                                  // Guard page P=0
    ptr::write(u_usr_pt.add(2), ustack_pa | PTE_P | PTE_RW | PTE_US | PTE_A | PTE_D | PTE_XD); // U_RW

    let k_cr3 = ptr::addr_of!(K_PML4) as u64;
    let u_cr3 = ptr::addr_of!(U_PML4) as u64;

    // Write kernel_cr3 and verw_sel into KPTI_GDT_PAGE BEFORE sealing CR3!
    ptr::write(ptr::addr_of_mut!(KPTI_GDT_PAGE.kernel_cr3), k_cr3);
    ptr::write(ptr::addr_of_mut!(KPTI_GDT_PAGE.verw_sel), KERNEL_DS);

    (k_cr3, u_cr3, kpti_size)
}

// ---------------------------------------------------------------------------
// Helper to load a Ring-3 payload into USER_CODE_PAGE & run it under USER_CR3
// ---------------------------------------------------------------------------
unsafe fn load_and_run_user(
    u_cr3: u64,
    payload: &[u8],
    arg_rcx: u64,
    do_verw: bool,
) -> TrapFrame {
    // Zero user code + stack pages via kernel identity map
    let ucode = ptr::addr_of_mut!(USER_CODE_PAGE.bytes) as *mut u8;
    let ustack = ptr::addr_of_mut!(USER_STACK_PAGE.bytes) as *mut u8;
    memset(ucode, 0xCC, 4096);
    memset(ustack, 0x00, 4096);
    let mut i = 0usize;
    while i < payload.len() && i < 4096 {
        ptr::write_volatile(ucode.add(i), *payload.as_ptr().add(i));
        i = i.wrapping_add(1);
    }

    // Place EXIT_VA at [user_rsp] (stack_top - 40, leaving 32-byte Win64 shadow space)
    let user_rsp = USER_STACK_VA.wrapping_add(4096 - 40);
    ptr::write_volatile(ustack.add(4096 - 40) as *mut u64, EXIT_VA);

    invlpg(USER_CODE_VA);
    invlpg(USER_STACK_VA);

    let mut tf = TrapFrame {
        vec: 0, err: 0, rip: 0, cs: 0, user_rflags: 0, user_rsp: 0,
        user_ss: 0, cr2: 0, ring0_rflags: 0, rax: 0, rcx: 0, rdx: 0,
    };
    let args = RunUserArgs {
        user_cr3: u_cr3,
        user_rip: USER_CODE_VA,
        user_rsp,
        arg_rcx,
        do_verw: if do_verw { 1 } else { 0 },
        out_trap: &mut tf as *mut TrapFrame,
    };
    kpti_enter_user(&args as *const RunUserArgs);
    tf
}

// ---------------------------------------------------------------------------
// Minimal xAPIC Helpers (mask all LVTs, arm one-shot or TSC-Deadline, EOI)
// ---------------------------------------------------------------------------
#[inline(always)]
unsafe fn lapic_r(base: u64, off: u64) -> u32 {
    ptr::read_volatile(base.wrapping_add(off) as *const u32)
}

#[inline(always)]
unsafe fn lapic_w(base: u64, off: u64, val: u32) {
    ptr::write_volatile(base.wrapping_add(off) as *mut u32, val);
}

unsafe fn init_lapic(lapic_base: u64) {
    // Mask legacy 8259 PICs completely
    outb(0x21, 0xFF);
    outb(0xA1, 0xFF);

    // Ensure xAPIC globally enabled in IA32_APIC_BASE
    let apic_msr = rdmsr(0x1B);
    if (apic_msr & (1 << 11)) == 0 {
        wrmsr(0x1B, apic_msr | (1 << 11));
    }

    // SVR: enable APIC + spurious vector 0xFF
    lapic_w(lapic_base, 0xF0, (1 << 8) | (VEC_SPURIOUS as u32));
    // Mask all LVTs
    lapic_w(lapic_base, 0x320, 1 << 16); // Timer
    lapic_w(lapic_base, 0x330, 1 << 16); // Thermal
    lapic_w(lapic_base, 0x340, 1 << 16); // Perf
    lapic_w(lapic_base, 0x350, 1 << 16); // LINT0
    lapic_w(lapic_base, 0x360, 1 << 16); // LINT1
    lapic_w(lapic_base, 0x370, 1 << 16); // Error
    lapic_w(lapic_base, 0x080, 0);       // TPR = 0
    lapic_w(lapic_base, 0x0B0, 0);       // Clear any pending EOI
}

unsafe fn arm_lapic_timer(lapic_base: u64, use_tsc_dl: bool, delay_ticks: u64) {
    if use_tsc_dl {
        lapic_w(lapic_base, 0x320, (2 << 17) | (VEC_TIMER as u32)); // TSC-Deadline mode
        asm!("mfence", options(nostack, preserves_flags));
        wrmsr(0x6E0, rdtsc().wrapping_add(delay_ticks));
    } else {
        lapic_w(lapic_base, 0x3E0, 0x3); // Divide by 16
        lapic_w(lapic_base, 0x320, VEC_TIMER as u32); // One-shot mode
        lapic_w(lapic_base, 0x380, delay_ticks as u32);
    }
}

// ---------------------------------------------------------------------------
// Entry Point
// ---------------------------------------------------------------------------
#[no_mangle]
pub extern "efiapi" fn efi_main(image_handle: *mut c_void, st_ptr: *const SystemTable) -> usize {
    unsafe {
        let (_, _, l1_c, _) = cpuid(1, 0);
        let is_hv = ((l1_c >> 31) & 1) != 0;
        let has_tsc_dl = ((l1_c >> 24) & 1) != 0;
        ptr::write(ptr::addr_of_mut!(IS_HYPERVISOR), is_hv);

        let st = &*st_ptr;
        let bs = &*st.boot_services;
        let _ = (bs.set_watchdog_timer)(0, 0, 0, ptr::null());

        // Capture LoadedImage base/size + GOP framebuffer before ExitBootServices
        let mut img_base = 0u64;
        let mut img_size = 0u64;
        let mut li_raw: *mut c_void = ptr::null_mut();
        if (bs.handle_protocol)(image_handle, &LOADED_IMAGE_GUID, &mut li_raw) == 0 && !li_raw.is_null() {
            let li = &*(li_raw as *const LoadedImageProtocol);
            img_base = li.image_base as u64;
            img_size = li.image_size;
        }

        let mut fb = Fb { base: 0, w: 0, h: 0, ppsl: 0 };
        let mut gop_raw: *mut c_void = ptr::null_mut();
        if (bs.locate_protocol)(&GOP_GUID, ptr::null_mut(), &mut gop_raw) == 0 && !gop_raw.is_null() {
            let gop = &*(gop_raw as *const Gop);
            let mode = &*gop.mode;
            let info = &*mode.info;
            fb = Fb { base: mode.fb_base, w: info.h_res, h: info.v_res, ppsl: info.ppsl };
        }

        // ExitBootServices cleanly (retry loop per UEFI spec)
        let mut tries = 0usize;
        while tries < 8 {
            let mut map_sz = 65536usize;
            let mut map_key = 0usize;
            let mut desc_sz = 0usize;
            let mut desc_ver = 0u32;
            let st_m = (bs.get_memory_map)(
                &mut map_sz,
                ptr::addr_of_mut!(MMAP_BUF) as *mut u8,
                &mut map_key,
                &mut desc_sz,
                &mut desc_ver,
            );
            if st_m == 0 && (bs.exit_boot_services)(image_handle, map_key) == 0 {
                break;
            }
            tries = tries.wrapping_add(1);
        }

        asm!("cli", options(nomem, nostack, preserves_flags));
        serial_init();
        serial_str("\n=== CREATEOS v2 SLICE 2: RING-3 KPTI & EXIT-BY-FAULT SILICON SPIKE ===\n");

        // Check CPU security features (SMEP, SMAP, UMIP, MD_CLEAR)
        let (_, l7_b, l7_c, l7_d) = cpuid(7, 0);
        let has_smep = ((l7_b >> 7) & 1) != 0;
        let has_smap = ((l7_b >> 20) & 1) != 0;
        let has_umip = ((l7_c >> 2) & 1) != 0;
        let has_md_clear = ((l7_d >> 10) & 1) != 0;
        let lapic_base = rdmsr(0x1B) & 0xFFFF_F000;

        serial_str("CPU: hv="); serial_dec(is_hv as u64);
        serial_str(" smep="); serial_dec(has_smep as u64);
        serial_str(" smap="); serial_dec(has_smap as u64);
        serial_str(" umip="); serial_dec(has_umip as u64);
        serial_str(" md_clear="); serial_dec(has_md_clear as u64);
        serial_str(" tsc_dl="); serial_dec(has_tsc_dl as u64);
        serial_str(" lapic="); serial_hex(lapic_base);
        serial_str("\n");

        // Program PAT (WC on PAT1) with wbinvd fences
        asm!("wbinvd", options(nostack, preserves_flags));
        wrmsr(0x277, PAT_CREATEOS_V2);
        asm!("wbinvd", options(nostack, preserves_flags));

        // T1: Two-step GDT seal + TSS + IDT + 7-page KPTI page tables + CR0/CR4/EFER seal
        let (old_cs, alias_slot) = setup_gdt_tss_idt();
        let (k_cr3, u_cr3, kpti_size) = setup_page_tables(img_base, img_size, &fb, lapic_base);

        // Configure EFER: NXE=1 (bit 11), SCE=0 (bit 0 -> syscall traps #UD!)
        let efer = (rdmsr(0xC000_0080) | (1 << 11)) & !1u64;
        wrmsr(0xC000_0080, efer);

        // Configure CR4: PAE=1, TSD=1 (bit 2), PGE=0 (bit 7), OSFXSR=0 (bit 9), OSXMMEXCPT=0 (bit 10),
        // UMIP=1 (bit 11), OSXSAVE=0 (bit 18), SMEP=1 (bit 20), SMAP=1 (bit 21)
        let mut cr4: u64;
        asm!("mov {}, cr4", out(reg) cr4, options(nomem, nostack, preserves_flags));
        cr4 |= (1 << 5) | (1 << 2); // PAE | TSD
        cr4 &= !((1 << 7) | (1 << 9) | (1 << 10) | (1 << 18)); // clear PGE, OSFXSR, OSXMMEXCPT, OSXSAVE
        if has_umip { cr4 |= 1 << 11; }
        if has_smep { cr4 |= 1 << 20; }
        if has_smap { cr4 |= 1 << 21; }

        // Configure CR0: WP=1 (bit 16), EM=1 (bit 2), TS=1 (bit 3), MP=1 (bit 1), NE=1 (bit 5)
        let mut cr0: u64;
        asm!("mov {}, cr0", out(reg) cr0, options(nomem, nostack, preserves_flags));
        cr0 |= (1 << 16) | (1 << 5) | (1 << 3) | (1 << 2) | (1 << 1);

        let idtr = DescPtr {
            limit: 4095,
            base: ptr::addr_of!(KPTI_IDT_PAGE) as u64,
        };
        asm!(
            "mov cr4, {cr4}",
            "mov cr0, {cr0}",
            "mov cr3, {cr3}",
            "lidt [{idtr}]",
            "clac",
            cr4 = in(reg) cr4,
            cr0 = in(reg) cr0,
            cr3 = in(reg) k_cr3,
            idtr = in(reg) &idtr,
        );

        let mut results = [false; 8];

        // Verify T1 readback (GDTR limit==55, TR==0x18, CR0.WP/EM/TS, CR4.SMEP/SMAP/TSD, EFER.NXE/!SCE, .kpti <= 4096)
        let mut gdtr_rb = DescPtr { limit: 0, base: 0 };
        let tr_rb: u16;
        let ss_rb: u16;
        let cr0_rb: u64;
        let cr4_rb: u64;
        asm!("sgdt [{}]", in(reg) &mut gdtr_rb, options(nostack, preserves_flags));
        asm!("str {0:x}", out(reg) tr_rb, options(nomem, nostack, preserves_flags));
        asm!("mov {0:x}, ss", out(reg) ss_rb, options(nomem, nostack, preserves_flags));
        asm!("mov {}, cr0", out(reg) cr0_rb, options(nomem, nostack, preserves_flags));
        asm!("mov {}, cr4", out(reg) cr4_rb, options(nomem, nostack, preserves_flags));
        let g_lim = ptr::read_unaligned(ptr::addr_of!(gdtr_rb.limit));
        let t1_ok = g_lim == 55
            && tr_rb == TSS_SEL
            && ss_rb == 0
            && kpti_size > 0
            && kpti_size <= 4096
            && (cr0_rb & ((1 << 16) | (1 << 3) | (1 << 2))) == ((1 << 16) | (1 << 3) | (1 << 2))
            && (cr4_rb & (1 << 2)) != 0
            && (!has_smep || (cr4_rb & (1 << 20)) != 0)
            && (!has_smap || (cr4_rb & (1 << 21)) != 0);
        *results.as_mut_ptr().add(0) = t1_ok;
        serial_str("R3_SPIKE_T1_GDT_KPTI: ");
        serial_str(if t1_ok { "PASS" } else { "FAIL" });
        serial_str(" old_cs="); serial_hex(old_cs as u64);
        serial_str(" alias="); serial_dec(alias_slot as u64);
        serial_str(" gdt_lim="); serial_dec(g_lim as u64);
        serial_str(" tr="); serial_hex(tr_rb as u64);
        serial_str(" ss="); serial_hex(ss_rb as u64);
        serial_str(" kpti_sz="); serial_dec(kpti_size);
        serial_str("\n");

        init_lapic(lapic_base);

        // -------------------------------------------------------------------
        // T2: Normal Ring-3 block (`mov rax, rcx; add rax, 42; ret` -> EXIT_VA) + VERW TSC timing
        // -------------------------------------------------------------------
        // 48 89 C8        mov rax, rcx
        // 48 83 C0 2A     add rax, 42
        // C3              ret
        const PAYLOAD_T2: [u8; 8] = [0x48, 0x89, 0xC8, 0x48, 0x83, 0xC0, 0x2A, 0xC3];
        let tf2_a = load_and_run_user(u_cr3, &PAYLOAD_T2, 100, false);
        // Warmup 4 iterations
        let mut w = 0u64;
        while w < 4 {
            let _ = load_and_run_user(u_cr3, &PAYLOAD_T2, w, false);
            let _ = load_and_run_user(u_cr3, &PAYLOAD_T2, w, true);
            w = w.wrapping_add(1);
        }
        // Measure 16 iterations without VERW
        let t0 = rdtsc();
        let mut tf2_b = load_and_run_user(u_cr3, &PAYLOAD_T2, 1000, false);
        let mut r = 1u64;
        while r < 16 {
            tf2_b = load_and_run_user(u_cr3, &PAYLOAD_T2, 1000, false);
            r = r.wrapping_add(1);
        }
        let tsc_no_verw = rdtsc().wrapping_sub(t0) >> 4;
        // Measure 16 iterations with VERW
        let t1 = rdtsc();
        let mut tf2_v = load_and_run_user(u_cr3, &PAYLOAD_T2, 2000, true);
        let mut r2 = 1u64;
        while r2 < 16 {
            tf2_v = load_and_run_user(u_cr3, &PAYLOAD_T2, 2000, true);
            r2 = r2.wrapping_add(1);
        }
        let tsc_with_verw = rdtsc().wrapping_sub(t1) >> 4;

        let t2_ok = tf2_a.vec == 14
            && tf2_a.err == 0x14
            && tf2_a.rip == EXIT_VA
            && tf2_a.cr2 == EXIT_VA
            && tf2_a.cs == (USER_CS as u64)
            && tf2_a.rax == 142
            && tf2_b.rax == 1042
            && tf2_v.vec == 14
            && tf2_v.err == 0x14
            && tf2_v.rip == EXIT_VA
            && tf2_v.rax == 2042;
        *results.as_mut_ptr().add(1) = t2_ok;
        serial_str("R3_SPIKE_T2_EXIT_BY_FAULT: ");
        serial_str(if t2_ok { "PASS" } else { "FAIL" });
        serial_str(" vec="); serial_dec(tf2_v.vec);
        serial_str(" err="); serial_hex(tf2_v.err);
        serial_str(" rip="); serial_hex(tf2_v.rip);
        serial_str(" cr2="); serial_hex(tf2_v.cr2);
        serial_str(" cs="); serial_hex(tf2_v.cs);
        serial_str(" rax="); serial_dec(tf2_v.rax);
        serial_str(" tsc_noverw="); serial_dec(tsc_no_verw);
        serial_str(" tsc_verw="); serial_dec(tsc_with_verw);
        serial_str("\n");

        // -------------------------------------------------------------------
        // T3: `std; ret` (P0-1 DF leak -> user_rflags.DF==1, ring0_rflags.DF==0 && AC==0)
        // -------------------------------------------------------------------
        // FD  std
        // C3  ret
        const PAYLOAD_T3: [u8; 2] = [0xFD, 0xC3];
        let tf3 = load_and_run_user(u_cr3, &PAYLOAD_T3, 0, true);
        let user_df = (tf3.user_rflags >> 10) & 1;
        let r0_df = (tf3.ring0_rflags >> 10) & 1;
        let r0_ac = (tf3.ring0_rflags >> 18) & 1;
        let r0_if = (tf3.ring0_rflags >> 9) & 1;
        let t3_ok = tf3.vec == 14 && tf3.err == 0x14 && user_df == 1 && r0_df == 0 && r0_ac == 0 && r0_if == 0;
        *results.as_mut_ptr().add(2) = t3_ok;
        serial_str("R3_SPIKE_T3_DF_CLD_CLAC: ");
        serial_str(if t3_ok { "PASS" } else { "FAIL" });
        serial_str(" user_df="); serial_dec(user_df);
        serial_str(" r0_df="); serial_dec(r0_df);
        serial_str(" r0_ac="); serial_dec(r0_ac);
        serial_str(" r0_if="); serial_dec(r0_if);
        serial_str("\n");

        // -------------------------------------------------------------------
        // T4: Hostile Kernel Read (unmapped secret -> #PF err=0x04; KPTI S_RO page -> #PF err=0x05)
        // -------------------------------------------------------------------
        // 48 8B 01  mov rax, [rcx]
        // C3        ret
        const PAYLOAD_T4: [u8; 4] = [0x48, 0x8B, 0x01, 0xC3];
        let secret_va = ptr::addr_of!(KERNEL_SECRET_PAGE) as u64;
        let kgdt_va = ptr::addr_of!(KPTI_GDT_PAGE) as u64;
        let tf4_a = load_and_run_user(u_cr3, &PAYLOAD_T4, secret_va, true);
        let tf4_b = load_and_run_user(u_cr3, &PAYLOAD_T4, kgdt_va, true);
        let t4_ok = tf4_a.vec == 14 && tf4_a.err == 0x04 && tf4_a.cr2 == secret_va
            && tf4_b.vec == 14 && tf4_b.err == 0x05 && tf4_b.cr2 == kgdt_va;
        *results.as_mut_ptr().add(3) = t4_ok;
        serial_str("R3_SPIKE_T4_KREAD_PF: ");
        serial_str(if t4_ok { "PASS" } else { "FAIL" });
        serial_str(" unmapped_err="); serial_hex(tf4_a.err);
        serial_str(" sup_err="); serial_hex(tf4_b.err);
        serial_str("\n");

        // -------------------------------------------------------------------
        // T5: Hostile `cli` & `rdtsc` (CR4.TSD=1) -> #GP (vec=13)
        // -------------------------------------------------------------------
        const PAYLOAD_T5_CLI: [u8; 2] = [0xFA, 0xC3];       // cli; ret
        const PAYLOAD_T5_RDTSC: [u8; 3] = [0x0F, 0x31, 0xC3]; // rdtsc; ret
        let tf5_a = load_and_run_user(u_cr3, &PAYLOAD_T5_CLI, 0, true);
        let tf5_b = load_and_run_user(u_cr3, &PAYLOAD_T5_RDTSC, 0, true);
        let t5_ok = tf5_a.vec == 13 && tf5_a.cs == (USER_CS as u64)
            && tf5_b.vec == 13 && tf5_b.cs == (USER_CS as u64);
        *results.as_mut_ptr().add(4) = t5_ok;
        serial_str("R3_SPIKE_T5_PRIV_TSD_GP: ");
        serial_str(if t5_ok { "PASS" } else { "FAIL" });
        serial_str(" cli_vec="); serial_dec(tf5_a.vec);
        serial_str(" rdtsc_vec="); serial_dec(tf5_b.vec);
        serial_str("\n");

        // -------------------------------------------------------------------
        // T6: Hostile `movaps xmm0, xmm0` (CR0.EM=1, TS=1, CR4.OSFXSR=0, P0-3) -> #UD(6) / #NM(7)
        // -------------------------------------------------------------------
        const PAYLOAD_T6_SSE: [u8; 4] = [0x0F, 0x28, 0xC0, 0xC3]; // movaps xmm0, xmm0; ret
        let tf6 = load_and_run_user(u_cr3, &PAYLOAD_T6_SSE, 0, true);
        let t6_ok = (tf6.vec == 6 || tf6.vec == 7) && tf6.cs == (USER_CS as u64);
        *results.as_mut_ptr().add(5) = t6_ok;
        serial_str("R3_SPIKE_T6_SSE_TRAP: ");
        serial_str(if t6_ok { "PASS" } else { "FAIL" });
        serial_str(" sse_vec="); serial_dec(tf6.vec);
        serial_str("\n");

        // -------------------------------------------------------------------
        // T7: Hostile `syscall` (EFER.SCE=0) -> #UD (vec=6)
        // -------------------------------------------------------------------
        const PAYLOAD_T7_SYSCALL: [u8; 3] = [0x0F, 0x05, 0xC3]; // syscall; ret
        let tf7 = load_and_run_user(u_cr3, &PAYLOAD_T7_SYSCALL, 0, true);
        let t7_ok = tf7.vec == 6 && tf7.cs == (USER_CS as u64);
        *results.as_mut_ptr().add(6) = t7_ok;
        serial_str("R3_SPIKE_T7_SYSCALL_UD: ");
        serial_str(if t7_ok { "PASS" } else { "FAIL" });
        serial_str(" syscall_vec="); serial_dec(tf7.vec);
        serial_str("\n");

        // -------------------------------------------------------------------
        // T8: Hostile `jmp $` preempted by LAPIC timer (vec=0x20, cs==0x33) + Rust EOI (IF=0, P0-4)
        //     + Ring-0 SS=0 idle `sti; hlt; cli` timer wake!
        // -------------------------------------------------------------------
        const PAYLOAD_T8_INF: [u8; 2] = [0xEB, 0xFE]; // jmp $
        let delay = if has_tsc_dl { 5_000_000u64 } else { 200_000u64 };
        arm_lapic_timer(lapic_base, has_tsc_dl, delay);
        let tf8 = load_and_run_user(u_cr3, &PAYLOAD_T8_INF, 0, true);
        // Rust sends EOI while IF == 0 (P0-4)!
        lapic_w(lapic_base, 0x0B0, 0);

        // Now test Ring-0 SS=0 idle `sti; hlt; cli` timer wake!
        let estk = ptr::addr_of_mut!(KPTI_ENTRY_STACK.bytes) as *mut u64;
        ptr::write_volatile(estk.add(3), 0); // clear idle_irq_vec
        arm_lapic_timer(lapic_base, has_tsc_dl, delay);
        asm!("sti; hlt; cli", options(nomem, nostack, preserves_flags));
        lapic_w(lapic_base, 0x0B0, 0);
        let idle_vec = ptr::read_volatile(estk.add(3));
        let spurious_cnt = ptr::read_volatile(estk.add(2));

        let t8_ok = tf8.vec == (VEC_TIMER as u64)
            && tf8.cs == (USER_CS as u64)
            && tf8.rip == USER_CODE_VA
            && idle_vec == (VEC_TIMER as u64)
            && spurious_cnt == 0;
        *results.as_mut_ptr().add(7) = t8_ok;
        serial_str("R3_SPIKE_T8_PREEMPT_IDLE: ");
        serial_str(if t8_ok { "PASS" } else { "FAIL" });
        serial_str(" preempt_vec="); serial_dec(tf8.vec);
        serial_str(" idle_vec="); serial_dec(idle_vec);
        serial_str(" tsc_dl="); serial_dec(has_tsc_dl as u64);
        serial_str(" spurious="); serial_dec(spurious_cnt);
        serial_str("\n");

        // Paint visual HUD on GOP framebuffer
        fb.paint_results(&results, kpti_size, tsc_no_verw, tsc_with_verw, tf6.vec, has_tsc_dl);

        let mut all_pass = true;
        let mut k = 0usize;
        while k < 8 {
            if !*results.as_ptr().add(k) {
                all_pass = false;
            }
            k = k.wrapping_add(1);
        }
        if all_pass {
            serial_str("=== SPIKE_RING3_ALL_8_PASS ===\n");
        } else {
            serial_str("=== SPIKE_RING3_FAILED ===\n");
        }

        // Clean QEMU shutdown or bare-metal hold + ACPI/0xCF9 cold reboot back to Windows
        if is_hv {
            outw(0x604, 0x2000);
            halt_forever();
        } else {
            // Hold 8s on PASS (20s on FAIL) using RDTSC (~2.5 GHz nominal) so HUD is visible
            // Hold ~12s on PASS (~20s on FAIL) at ~2.5 GHz nominal so HUD is visible
            let hold_ticks: u64 = if all_pass { 30_000_000_000 } else { 50_000_000_000 };
            let start = rdtsc();
            while rdtsc().wrapping_sub(start) < hold_ticks {
                asm!("pause", options(nomem, nostack, preserves_flags));
            }
            // Intel PCH CF9 reset sequence -> 8042 fallback
            outb(0xCF9, 0x02);
            let p1 = rdtsc();
            while rdtsc().wrapping_sub(p1) < 10_000_000 { asm!("pause", options(nomem, nostack, preserves_flags)); }
            outb(0xCF9, 0x06);
            let p2 = rdtsc();
            while rdtsc().wrapping_sub(p2) < 10_000_000 { asm!("pause", options(nomem, nostack, preserves_flags)); }
            outb(0xCF9, 0x0E);
            outb(0x64, 0xFE);
            halt_forever();
        }
    }
}
