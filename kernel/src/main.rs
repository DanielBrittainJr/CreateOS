//! CreateOS v2 — M2b Hardware-Wall + 60 Hz Heartbeat Bare-Metal Kernel.
//!
//! Directly links Verus-proved `#![no_std]` crates:
//!   - `boot_guards` (67 verified, 0 errors): CPU guards, GDT/TSS/IDT encoders, APIC/LVT,
//!     drift-free 60 Hz clock, Option-A SMI blame + n=3 quarantine.
//!   - `ptable` (57 verified, 0 errors): PAT1=WC, W^X 4-level page-table encoders,
//!     per-owner column isolation, runtime leaf auditor, MMIO/GOP memtype classification.
//!   - `slots` (7 verified, 0 errors): M2b 34-byte smoke-block admitter + checksum proof.
//!
//! M2b Hardware-Wall proof chain:
//!   1. Program `IA32_PAT = PAT_CREATEOS_V2` (`PAT0=WB, PAT1=WC, PAT3=UC`) with `wbinvd` fences.
//!   2. Build static 4-level identity page tables (`< 512 GiB`) with PE section W^X on the kernel
//!      image itself, `WC` on GOP framebuffer, `UC` on LAPIC/IOAPIC/DMAR/ECAM MMIO, `P=0` guard
//!      pages below IST1..3 stacks, and 4 KiB pages for `BLOCK_CODE_PAGE`, `COL_A`, `COL_B`.
//!   3. Audit every populated leaf with Verus-proved `ptable::audit_leaf_entry` before `CR3` load.
//!   4. Clear `CR4.PGE`, load `CR3`, assert `CR0.WP == 1` & `EFER.NXE == 1` via readback.
//!   5. Admit smoke block (`slots::admit_smoke_block`), load under `BlockPhase::Loading` (`RW,XD`),
//!      flip to `BlockPhase::Executing` (`RX,R/W=0`) + `INVLPG`, isolate `COL_B` (`P=0`) while
//!      Caller A executes under `IF=0`, verify checksum == 16800 & `COL_B` untouched, paint
//!      60 Hz heartbeat pixels into `WC`-mapped GOP framebuffer.
//!   6. Negative planted-fault builds (`--cfg plant_wp_fault`, `--cfg plant_col_isolation_fault`)
//!      prove hardware `#PF` traps on both W^X write violation (`err=0x3`) and cross-caller
//!      column read violation (`err=0x0`).

#![no_std]
#![no_main]

extern crate boot_guards;
extern crate cap_pt;
extern crate ptable;
extern crate slots;

use boot_guards::{
    check_boot_cpu_guards, compute_t8_control_regs, encode_gdt_code64, encode_gdt_data64,
    encode_gdt_user_code64, encode_gdt_user_data64, encode_idt_interrupt_gate, encode_lapic_svr,
    encode_lvt_masked, encode_lvt_oneshot, encode_lvt_tsc_deadline, encode_tss_desc,
    gdt_uefi_cs_alias_slot, parse_apic_base, BeatClock, BeatOutcome, BlockHealth, BootGuardErr,
    MonotonicClock, Rate, TimerMode, CR4_PGE, EFER_NXE, EFER_SCE, GDT_KERNEL_CS, GDT_MAX_SLOTS,
    GDT_SEALED_LIMIT, GDT_TSS_SEL, VEC_BEAT_TIMER, VEC_SPURIOUS,
};
use cap_pt::{audit_pte_for_view, FrameType, PtPool, RegionList, View};
use core::arch::{asm, global_asm};
use core::ffi::c_void;
use core::mem::offset_of;
use core::ptr;
use ptable::{
    audit_leaf_entry, classify_page_memtype, encode_block_code_pte, encode_column_pte_for_caller,
    encode_leaf_2m, encode_leaf_4k, encode_table_link, pd_index, pdpt_index, pml4_index, pt_index,
    BlockPhase, MemType, PageRights, ECAM_SIZE_256M, MAX_PHYS_ADDR, PAGE_SIZE_2M, PAGE_SIZE_4K,
    PAT_CREATEOS_V2, PTE_P, PTE_PS, PHYS_ADDR_MASK_4K,
};
use slots::{admit_smoke_block, expected_smoke_checksum, smoke_block_byte, SMOKE_BLOCK_SIZE};

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    unsafe {
        serial_str("\nPANIC: kernel panic reached, halting\n");
        maybe_qemu_shutdown();
        halt_forever();
    }
}

#[no_mangle]
pub static _fltused: i32 = 0;

/// Unreachable MSVC unwind personality stub (satisfied during archive scan before /OPT:REF
/// strips dead Verus spec-fn stubs; panic=abort means unwinding is impossible).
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
// Static Hardware Tables, Page Tables & Hardware-Wall Pages (.bss)
// ---------------------------------------------------------------------------
#[repr(C, align(4096))]
struct AlignedGdt {
    entries: [u64; GDT_MAX_SLOTS],
    _pad: [u8; 4096 - GDT_MAX_SLOTS * 8],
}

#[repr(C)]
#[derive(Copy, Clone)]
struct IdtEntry {
    lo: u64,
    hi: u64,
}

#[repr(C, align(4096))]
struct AlignedIdt([IdtEntry; 256]);

#[repr(C, align(4096))]
struct PageTable([u64; 512]);

#[repr(C, align(4096))]
struct Page4K([u8; 4096]);

#[repr(C, align(4096))]
struct GuardedIstStack {
    guard: [u8; 4096],
    stack: [u8; 16384],
}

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

const LOW_GIB_COUNT: usize = 36; // Covers 0..36 GiB (QEMU 256M + Laptop 34.2 GiB RAM + low MMIO)
const PT_POOL_COUNT: usize = 32; // Split 2 MiB -> 4 KiB tables (kernel, MMIO, GOP boundaries)

static mut GDT: AlignedGdt = AlignedGdt {
    entries: [0u64; GDT_MAX_SLOTS],
    _pad: [0u8; 4096 - GDT_MAX_SLOTS * 8],
};
static mut IDT: AlignedIdt = AlignedIdt([IdtEntry { lo: 0, hi: 0 }; 256]);
static mut TSS: Tss64 = Tss64 {
    _rsv0: 0,
    rsp: [0; 3],
    _rsv1: 0,
    ist: [0; 7],
    _rsv2: 0,
    _rsv3: 0,
    iomap_base: 104,
};

static mut KSTACK_GUARDED: GuardedIstStack = GuardedIstStack {
    guard: [0u8; 4096],
    stack: [0u8; 16384],
};
static mut IST1_GUARDED: GuardedIstStack = GuardedIstStack {
    guard: [0u8; 4096],
    stack: [0u8; 16384],
};
static mut IST2_GUARDED: GuardedIstStack = GuardedIstStack {
    guard: [0u8; 4096],
    stack: [0u8; 16384],
};
static mut IST3_GUARDED: GuardedIstStack = GuardedIstStack {
    guard: [0u8; 4096],
    stack: [0u8; 16384],
};

// Static 4-level page tables (identity-mapped VA == PA < 512 GiB)
static mut PML4: PageTable = PageTable([0u64; 512]);
static mut PDPT: PageTable = PageTable([0u64; 512]);
static mut PD_LOW: [PageTable; LOW_GIB_COUNT] = [const { PageTable([0u64; 512]) }; LOW_GIB_COUNT];
static mut PD_FB: PageTable = PageTable([0u64; 512]);
static mut PT_POOL: [PageTable; PT_POOL_COUNT] = [const { PageTable([0u64; 512]) }; PT_POOL_COUNT];
static mut PT_POOL_USED: usize = 0;

// M2b Hardware-Wall dedicated 4 KiB pages
static mut BLOCK_CODE_PAGE: Page4K = Page4K([0u8; 4096]);
static mut COL_A_PAGE: Page4K = Page4K([0u8; 4096]);
static mut COL_B_PAGE: Page4K = Page4K([0u8; 4096]);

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
#[no_mangle]
pub static mut DRAINING_IRR: u32 = 0;
#[no_mangle]
pub static mut DRAINED_IRQ_COUNT: u64 = 0;

static mut IS_HYPERVISOR_GLOBAL: bool = false;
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
lapic_eoi_iret:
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
    cmp dword ptr [rip + DRAINING_IRR], 0
    je 3f
    push rax
    push rcx
    push rdx
    inc qword ptr [rip + DRAINED_IRQ_COUNT]
    jmp lapic_eoi_iret
3:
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

unsafe fn maybe_qemu_shutdown() {
    if ptr::read_volatile(ptr::addr_of!(IS_HYPERVISOR_GLOBAL)) {
        outw(0x604, 0x2000);
    }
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
    maybe_qemu_shutdown();
    halt_forever();
}

// ---------------------------------------------------------------------------
// Low-Level CPU / Port-I/O / Serial Helpers (Zero SSE/AVX)
// ---------------------------------------------------------------------------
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
    let val: u8;
    asm!("in al, dx", in("dx") port, out("al") val, options(nomem, nostack, preserves_flags));
    val
}

#[inline(always)]
fn cpuid(leaf: u32, subleaf: u32) -> (u32, u32, u32, u32) {
    let (eax, ebx, ecx, edx): (u32, u32, u32, u32);
    unsafe {
        asm!(
            "mov rsi, rbx",
            "cpuid",
            "xchg rsi, rbx",
            inout("eax") leaf => eax,
            inout("ecx") subleaf => ecx,
            out("rsi") ebx,
            lateout("edx") edx,
            options(nomem, nostack, preserves_flags),
        );
    }
    (eax, ebx, ecx, edx)
}

#[inline(never)]
unsafe fn fatal_halt(msg: &str) -> ! {
    serial_str(msg);
    maybe_qemu_shutdown();
    halt_forever();
}

unsafe fn bare_metal_reboot_cf9() -> ! {
    outb(0xCF9, 0x02);
    outb(0xCF9, 0x06);
    outb(0xCF9, 0x0E);
    halt_forever();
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
unsafe fn read_cr3() -> u64 {
    let v: u64;
    asm!("mov {}, cr3", out(reg) v, options(nomem, nostack, preserves_flags));
    v
}

#[inline(always)]
unsafe fn write_cr3(v: u64) {
    asm!("mov cr3, {}", in(reg) v, options(nostack));
}

#[inline(always)]
unsafe fn read_rsp() -> u64 {
    let v: u64;
    asm!("mov {}, rsp", out(reg) v, options(nomem, nostack, preserves_flags));
    v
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
unsafe fn invlpg(va: u64) {
    asm!("invlpg [{}]", in(reg) va, options(nostack, preserves_flags));
}

#[inline(always)]
unsafe fn wbinvd() {
    asm!("wbinvd", options(nostack, preserves_flags));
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

#[inline(always)]
unsafe fn sfence() {
    asm!("sfence", options(nostack, preserves_flags));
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
// Minimal UEFI Handoff, LoadedImage & ACPI (MADT/MCFG/DMAR) Parsing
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

struct AcpiInfo {
    ioapic_base: u64,
    ecam_base: u64,
    dmar0_base: u64,
    dmar1_base: u64,
    has_pcat_pic: bool,
    has_dmar: bool,
    has_mcfg: bool,
}

#[inline(never)]
unsafe fn find_acpi_info(st: &SystemTable) -> AcpiInfo {
    let mut info = AcpiInfo {
        ioapic_base: 0,
        ecam_base: 0,
        dmar0_base: 0,
        dmar1_base: 0,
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
            // Parse DMAR DRHD (type == 0) register bases starting at offset 48
            let mut off = 48usize;
            while off.wrapping_add(4) <= tlen {
                let stype = r_u16(tbl, off);
                let slen = r_u16(tbl, off.wrapping_add(2)) as usize;
                if slen < 4 || off.wrapping_add(slen) > tlen {
                    break;
                }
                if stype == 0 && slen >= 16 {
                    let reg_base = r_u64(tbl, off.wrapping_add(8));
                    if info.dmar0_base == 0 {
                        info.dmar0_base = reg_base;
                    } else if info.dmar1_base == 0 {
                        info.dmar1_base = reg_base;
                    }
                }
                off = off.wrapping_add(slen);
            }
        } else if s0 == b'M' && s1 == b'C' && s2 == b'F' && s3 == b'G' {
            info.has_mcfg = true;
            if tlen >= 60 {
                info.ecam_base = r_u64(tbl, 44);
            }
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
// M2b Verus-Proved 4-Level Page-Table Builder, PAT1=WC & Hardware-Wall Engine
// ---------------------------------------------------------------------------
#[derive(Copy, Clone)]
struct PeSection {
    start: u64,
    end: u64,
    rights: PageRights,
}

const MAX_PE_SECTIONS: usize = 16;

struct PeLayout {
    image_base: u64,
    image_end: u64,
    sections: [PeSection; MAX_PE_SECTIONS],
    count: usize,
}

#[inline(never)]
unsafe fn parse_pe_layout(image_base: u64, image_size: u64) -> Option<PeLayout> {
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
        let start = image_base.wrapping_add(virt_addr) & !0xFFFu64;
        let end = image_base
            .wrapping_add(virt_addr)
            .wrapping_add(span)
            .wrapping_add(0xFFF)
            & !0xFFFu64;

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

unsafe fn pe_page_rights(layout: &PeLayout, phys_4k: u64) -> Option<PageRights> {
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

unsafe fn get_pd_for_gib(gi: usize, fb_gi: usize) -> Option<*mut PageTable> {
    if gi < LOW_GIB_COUNT {
        Some((ptr::addr_of_mut!(PD_LOW) as *mut PageTable).add(gi))
    } else if gi == fb_gi {
        Some(ptr::addr_of_mut!(PD_FB))
    } else {
        None
    }
}

/// Ensures the 2 MiB PDE covering `phys_4k` is split into a 4 KiB PT, returning the PT pointer.
#[inline(never)]
unsafe fn ensure_split_pt(
    phys_4k: u64,
    fb_gi: usize,
    fb_base: u64,
    fb_size: u64,
    lapic_base: u64,
    ioapic_base: u64,
    ecam_base: u64,
    dmar0_base: u64,
    dmar1_base: u64,
    pe: &PeLayout,
    pool: &mut PtPool,
) -> Option<*mut PageTable> {
    if phys_4k >= MAX_PHYS_ADDR {
        return None;
    }
    let gi = pdpt_index(phys_4k);
    let di = pd_index(phys_4k);
    let pd = get_pd_for_gib(gi, fb_gi)?;
    let pde_ptr = (*pd).0.as_mut_ptr().add(di);
    let cur = *pde_ptr;

    if (cur & PTE_P) != 0 && (cur & PTE_PS) == 0 {
        return Some((cur & PHYS_ADDR_MASK_4K) as *mut PageTable);
    }

    let slot = pool.alloc()?;
    if slot >= PT_POOL_COUNT {
        return None;
    }
    ptr::write_volatile(ptr::addr_of_mut!(PT_POOL_USED), pool.used());
    let pt = (ptr::addr_of_mut!(PT_POOL) as *mut PageTable).add(slot);
    let base_2m = phys_4k & !(PAGE_SIZE_2M.wrapping_sub(1));

    let mut ti = 0usize;
    while ti < 512 {
        let page_pa = base_2m.wrapping_add((ti as u64).wrapping_mul(PAGE_SIZE_4K));
        let mt = classify_page_memtype(
            page_pa,
            fb_base,
            fb_size,
            lapic_base,
            ioapic_base,
            ecam_base,
            dmar0_base,
            dmar1_base,
        );
        let rights = if mt == MemType::Wb {
            match pe_page_rights(pe, page_pa) {
                Some(r) => r,
                None => PageRights::ReadWrite,
            }
        } else {
            PageRights::ReadWrite
        };
        let pte = match encode_leaf_4k(page_pa, rights, mt) {
            Some(v) => v,
            None => return None,
        };
        *(*pt).0.as_mut_ptr().add(ti) = pte;
        ti = ti.wrapping_add(1);
    }

    let link = match encode_table_link(pt as u64) {
        Some(v) => v,
        None => return None,
    };
    *pde_ptr = link;
    Some(pt)
}

unsafe fn split_range_to_4k(
    start: u64,
    size: u64,
    fb_gi: usize,
    fb_base: u64,
    fb_size: u64,
    lapic_base: u64,
    ioapic_base: u64,
    ecam_base: u64,
    dmar0_base: u64,
    dmar1_base: u64,
    pe: &PeLayout,
    pool: &mut PtPool,
) -> bool {
    if start == 0 || size == 0 {
        return true;
    }
    let end = match start.checked_add(size) {
        Some(e) => e,
        None => return false,
    };
    let mut cur = start & !(PAGE_SIZE_2M.wrapping_sub(1));
    while cur < end {
        if ensure_split_pt(
            cur,
            fb_gi,
            fb_base,
            fb_size,
            lapic_base,
            ioapic_base,
            ecam_base,
            dmar0_base,
            dmar1_base,
            pe,
            pool,
        )
        .is_none()
        {
            return false;
        }
        cur = match cur.checked_add(PAGE_SIZE_2M) {
            Some(n) => n,
            None => break,
        };
    }
    true
}

/// Looks up the live 4 KiB PTE pointer for `va` (returns None if not mapped via a 4 KiB PT).
unsafe fn lookup_pte_4k(va: u64) -> Option<*mut u64> {
    if va >= MAX_PHYS_ADDR {
        return None;
    }
    let pml4e = *(*ptr::addr_of!(PML4)).0.as_ptr().add(pml4_index(va));
    if (pml4e & PTE_P) == 0 {
        return None;
    }
    let pdpt = (pml4e & PHYS_ADDR_MASK_4K) as *const PageTable;
    let pdpte = *(*pdpt).0.as_ptr().add(pdpt_index(va));
    if (pdpte & PTE_P) == 0 || (pdpte & PTE_PS) != 0 {
        return None;
    }
    let pd = (pdpte & PHYS_ADDR_MASK_4K) as *const PageTable;
    let pde = *(*pd).0.as_ptr().add(pd_index(va));
    if (pde & PTE_P) == 0 || (pde & PTE_PS) != 0 {
        return None;
    }
    let pt = (pde & PHYS_ADDR_MASK_4K) as *mut PageTable;
    Some((*pt).0.as_mut_ptr().add(pt_index(va)))
}

unsafe fn set_4k_pte_and_invlpg(va: u64, new_pte: u64) -> bool {
    match lookup_pte_4k(va) {
        Some(ptr_pte) => {
            ptr::write_volatile(ptr_pte, new_pte);
            invlpg(va);
            true
        }
        None => false,
    }
}

/// Programs `IA32_PAT = PAT_CREATEOS_V2`, builds static 4-level page tables, audits EVERY leaf
/// with Verus-proved `ptable::audit_leaf_entry`, clears `CR4.PGE`, loads `CR3`, and locks `CR0.WP=1`.
#[inline(never)]
unsafe fn audit_cap_pt_critical_pages(lapic_base: u64) -> u64 {
    let mut rl = RegionList::new();
    let gdt_pfn = (ptr::addr_of!(GDT) as u64) >> 12;
    let idt_pfn = (ptr::addr_of!(IDT) as u64) >> 12;
    let kstack_g = (ptr::addr_of!(KSTACK_GUARDED.guard) as u64) >> 12;
    let ist1_g = (ptr::addr_of!(IST1_GUARDED.guard) as u64) >> 12;
    let ist2_g = (ptr::addr_of!(IST2_GUARDED.guard) as u64) >> 12;
    let ist3_g = (ptr::addr_of!(IST3_GUARDED.guard) as u64) >> 12;
    let lapic_pfn = (lapic_base & !0xFFFu64) >> 12;

    if !rl.add_region(gdt_pfn, gdt_pfn.wrapping_add(1), FrameType::KRo)
        || !rl.add_region(idt_pfn, idt_pfn.wrapping_add(1), FrameType::KRo)
        || !rl.add_region(lapic_pfn, lapic_pfn.wrapping_add(1), FrameType::Mmio)
    {
        fatal_halt("FATAL: cap_pt RegionList insert failed\n");
    }

    let check_pfns: [u64; 7] = [gdt_pfn, idt_pfn, kstack_g, ist1_g, ist2_g, ist3_g, lapic_pfn];
    let mut i = 0usize;
    while i < 7 {
        let pfn = *check_pfns.as_ptr().add(i);
        let pte = match lookup_pte_4k(pfn << 12) {
            Some(p) => ptr::read_volatile(p),
            None => fatal_halt("FATAL: cap_pt critical page missing 4K PTE\n"),
        };
        if !audit_pte_for_view(&rl, View::Kernel, pfn, pte) {
            fatal_halt("FATAL: cap_pt::audit_pte_for_view rejected critical kernel PTE\n");
        }
        i = i.wrapping_add(1);
    }
    7
}

#[inline(never)]
unsafe fn setup_m2b_paging_and_pat(
    pe: &PeLayout,
    fb_base: u64,
    fb_size: u64,
    lapic_base: u64,
    acpi: &AcpiInfo,
    pool: &mut PtPool,
) -> (u64, u64, u64) {
    // 1. Program IA32_PAT (PAT0=WB, PAT1=WC, PAT3=UC) per Intel SDM Vol 3A §12.12.4:
    //    IF=0, wbinvd -> CR0.CD=1,NW=0 -> wbinvd -> flush TLBs -> wrmsr(PAT) -> wbinvd -> flush TLBs -> CR0.CD=0,NW=0
    let cr0_saved = read_cr0();
    let cr4_no_pge_pre = read_cr4() & !(1u64 << 7);
    write_cr4(cr4_no_pge_pre);
    let cur_cr3 = read_cr3();
    wbinvd();
    write_cr0((cr0_saved | (1u64 << 30)) & !(1u64 << 29));
    wbinvd();
    write_cr3(cur_cr3);
    wrmsr(0x277, PAT_CREATEOS_V2);
    wbinvd();
    write_cr3(cur_cr3);
    write_cr0(cr0_saved & !((1u64 << 30) | (1u64 << 29)));
    wbinvd();
    let pat_rb = rdmsr(0x277);
    if pat_rb != PAT_CREATEOS_V2 {
        serial_str("FATAL: IA32_PAT readback mismatch got=");
        serial_hex(pat_rb);
        serial_str("\n");
        maybe_qemu_shutdown();
        halt_forever();
    }

    // 2. Wire PML4[0] -> PDPT, PDPT[0..36] -> PD_LOW[0..36], and optional PDPT[fb_gi] -> PD_FB
    let pml4_ptr = ptr::addr_of_mut!(PML4);
    let pdpt_ptr = ptr::addr_of_mut!(PDPT);
    let fb_gi = if fb_base != 0 && fb_size != 0 && fb_base < MAX_PHYS_ADDR {
        pdpt_index(fb_base)
    } else {
        usize::MAX
    };

    *(*pml4_ptr).0.as_mut_ptr().add(0) = match encode_table_link(pdpt_ptr as u64) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_table_link(PDPT) failed\n"),
    };

    // Populate 0..36 GiB with 2 MiB leaves (WB for RAM, UC for full 2 MiB ECAM chunks, WC for full 2 MiB FB chunks)
    let mut gi = 0usize;
    while gi < LOW_GIB_COUNT {
        let pd = (ptr::addr_of_mut!(PD_LOW) as *mut PageTable).add(gi);
        *(*pdpt_ptr).0.as_mut_ptr().add(gi) = match encode_table_link(pd as u64) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_table_link(PD_LOW) failed\n"),
        };
        let mut di = 0usize;
        while di < 512 {
            let pa_2m = ((gi as u64) << 30).wrapping_add((di as u64) << 21);
            let mt = if acpi.ecam_base != 0
                && pa_2m >= acpi.ecam_base
                && pa_2m < acpi.ecam_base.wrapping_add(ECAM_SIZE_256M)
            {
                MemType::Uc
            } else if fb_base != 0
                && fb_size != 0
                && pa_2m >= fb_base
                && pa_2m.wrapping_add(PAGE_SIZE_2M) <= fb_base.wrapping_add(fb_size)
            {
                MemType::Wc
            } else {
                MemType::Wb
            };
            *(*pd).0.as_mut_ptr().add(di) = match encode_leaf_2m(pa_2m, PageRights::ReadWrite, mt) {
                Some(v) => v,
                None => fatal_halt("FATAL: encode_leaf_2m(PD_LOW) failed\n"),
            };
            di = di.wrapping_add(1);
        }
        gi = gi.wrapping_add(1);
    }

    // If GOP framebuffer sits >= 36 GiB (e.g., MSI Stealth 16 at 256 GiB = 0x40_0000_0000), map its 1 GiB slot!
    if fb_gi != usize::MAX && fb_gi >= LOW_GIB_COUNT && fb_gi < 512 {
        let pd_fb = ptr::addr_of_mut!(PD_FB);
        *(*pdpt_ptr).0.as_mut_ptr().add(fb_gi) = match encode_table_link(pd_fb as u64) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_table_link(PD_FB) failed\n"),
        };
        let mut di = 0usize;
        while di < 512 {
            let pa_2m = ((fb_gi as u64) << 30).wrapping_add((di as u64) << 21);
            let e = if pa_2m >= fb_base
                && pa_2m.wrapping_add(PAGE_SIZE_2M) <= fb_base.wrapping_add(fb_size)
            {
                match encode_leaf_2m(pa_2m, PageRights::ReadWrite, MemType::Wc) {
                    Some(v) => v,
                    None => fatal_halt("FATAL: encode_leaf_2m(PD_FB WC) failed\n"),
                }
            } else {
                match encode_leaf_2m(pa_2m, PageRights::Unmapped, MemType::Wb) {
                    Some(v) => v,
                    None => fatal_halt("FATAL: encode_leaf_2m(PD_FB 0) failed\n"),
                }
            };
            *(*pd_fb).0.as_mut_ptr().add(di) = e;
            di = di.wrapping_add(1);
        }
    }

    // 3. Split fine-grained regions into 4 KiB PTs:
    //    - Our kernel PE image (enforces true RX on .text, RO on .rdata/.pdata, RW on .data/.bss)
    //    - MMIO pages (LAPIC, IOAPIC, DMAR0, DMAR1) -> UC
    //    - GOP framebuffer start & end boundary 2 MiB regions -> exact WC 4 KiB pages
    if !split_range_to_4k(
        pe.image_base,
        pe.image_end.wrapping_sub(pe.image_base),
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
        serial_str("FATAL: failed to split kernel PE image into 4 KiB PTs\n");
        maybe_qemu_shutdown();
        halt_forever();
    }

    let mmio_pages = [lapic_base, acpi.ioapic_base, acpi.dmar0_base, acpi.dmar1_base];
    let mut mi = 0usize;
    while mi < 4 {
        let mpa = *mmio_pages.as_ptr().add(mi);
        if mpa != 0 {
            if !split_range_to_4k(
                mpa & !0xFFFu64,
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
                serial_str("FATAL: failed to split MMIO page into 4 KiB PT\n");
                maybe_qemu_shutdown();
                halt_forever();
            }
        }
        mi = mi.wrapping_add(1);
    }

    if fb_base != 0 && fb_size != 0 && fb_base < MAX_PHYS_ADDR {
        let fb_end = fb_base.wrapping_add(fb_size);
        let start_unaligned = (fb_base & (PAGE_SIZE_2M - 1)) != 0 || fb_size < PAGE_SIZE_2M;
        let end_unaligned = (fb_end & (PAGE_SIZE_2M - 1)) != 0;
        if start_unaligned {
            if !split_range_to_4k(
                fb_base,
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
                serial_str("FATAL: failed to split GOP start boundary\n");
                maybe_qemu_shutdown();
                halt_forever();
            }
        }
        if end_unaligned {
            let last_page = fb_end.wrapping_sub(1) & !0xFFFu64;
            if !split_range_to_4k(
                last_page,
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
                serial_str("FATAL: failed to split GOP end boundary\n");
                maybe_qemu_shutdown();
                halt_forever();
            }
        }
    }

    // 4. Unmap the 4 KiB guard pages directly below KSTACK + IST1..3 stacks (P=0!)
    let stack_guards = [
        ptr::addr_of!(KSTACK_GUARDED.guard) as u64,
        ptr::addr_of!(IST1_GUARDED.guard) as u64,
        ptr::addr_of!(IST2_GUARDED.guard) as u64,
        ptr::addr_of!(IST3_GUARDED.guard) as u64,
    ];
    let mut ig = 0usize;
    while ig < 4 {
        let gva = *stack_guards.as_ptr().add(ig);
        let unmapped = match encode_leaf_4k(gva, PageRights::Unmapped, MemType::Wb) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_leaf_4k(guard) failed\n"),
        };
        match lookup_pte_4k(gva) {
            Some(p) => ptr::write_volatile(p, unmapped),
            None => fatal_halt("FATAL: stack guard page missing 4 KiB PTE\n"),
        }
        ig = ig.wrapping_add(1);
    }

    // 4b. Seal dedicated 4 KiB GDT and IDT pages as S_RO (Read-Only, XD=1)!
    let ro_tables = [ptr::addr_of!(GDT) as u64, ptr::addr_of!(IDT) as u64];
    let mut rt = 0usize;
    while rt < 2 {
        let tva = *ro_tables.as_ptr().add(rt);
        let ro_pte = match encode_leaf_4k(tva, PageRights::ReadOnly, MemType::Wb) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_leaf_4k(GDT/IDT S_RO) failed\n"),
        };
        match lookup_pte_4k(tva) {
            Some(p) => ptr::write_volatile(p, ro_pte),
            None => fatal_halt("FATAL: GDT/IDT page missing 4 KiB PTE\n"),
        }
        rt = rt.wrapping_add(1);
    }

    // 4c. Cross-audit critical sealed pages against Verus-proved cap_pt::RegionList!
    let cap_audited = audit_cap_pt_critical_pages(lapic_base);

    // Verify dedicated Hardware-Wall pages each have 4 KiB PTEs
    let block_phys = ptr::addr_of!(BLOCK_CODE_PAGE) as u64;
    let col_a_phys = ptr::addr_of!(COL_A_PAGE) as u64;
    let col_b_phys = ptr::addr_of!(COL_B_PAGE) as u64;
    if lookup_pte_4k(block_phys).is_none()
        || lookup_pte_4k(col_a_phys).is_none()
        || lookup_pte_4k(col_b_phys).is_none()
    {
        serial_str("FATAL: Hardware-Wall 4 KiB pages missing 4 KiB PTEs\n");
        maybe_qemu_shutdown();
        halt_forever();
    }

    // 5. Full Pre-CR3 Verus-Proved Audit of EVERY leaf entry (2 MiB + 4 KiB)
    let mut audited_leaves = 0u64;
    let mut g = 0usize;
    while g < 512 {
        let pdpte = *(*pdpt_ptr).0.as_ptr().add(g);
        if (pdpte & PTE_P) != 0 {
            let pd = (pdpte & PHYS_ADDR_MASK_4K) as *const PageTable;
            let mut d = 0usize;
            while d < 512 {
                let pde = *(*pd).0.as_ptr().add(d);
                if (pde & PTE_P) != 0 {
                    let base_2m = ((g as u64) << 30).wrapping_add((d as u64) << 21);
                    if (pde & PTE_PS) != 0 {
                        if !audit_leaf_entry(base_2m, true, pde) {
                            serial_str("FATAL: 2M leaf failed Verus audit_leaf_entry\n");
                            maybe_qemu_shutdown();
                            halt_forever();
                        }
                        audited_leaves = audited_leaves.wrapping_add(1);
                    } else {
                        let pt = (pde & PHYS_ADDR_MASK_4K) as *const PageTable;
                        let mut t = 0usize;
                        while t < 512 {
                            let pte = *(*pt).0.as_ptr().add(t);
                            let expected_4k = base_2m.wrapping_add((t as u64) << 12);
                            if !audit_leaf_entry(expected_4k, false, pte) {
                                serial_str("FATAL: 4K leaf failed Verus audit_leaf_entry\n");
                                maybe_qemu_shutdown();
                                halt_forever();
                            }
                            audited_leaves = audited_leaves.wrapping_add(1);
                            t = t.wrapping_add(1);
                        }
                    }
                }
                d = d.wrapping_add(1);
            }
        }
        g = g.wrapping_add(1);
    }

    // 6. Verify active stack is inside 0..LOW_GIB_COUNT before CR3 switch (L6)
    let cur_rsp = read_rsp();
    if cur_rsp >= ((LOW_GIB_COUNT as u64) << 30) {
        serial_str("FATAL: UEFI stack above static 0..36 GiB identity map rsp=");
        serial_hex(cur_rsp);
        serial_str("\n");
        maybe_qemu_shutdown();
        halt_forever();
    }
    // Clear CR4.PGE -> Load CR3 -> Lock & Verify CR0.WP=1 and EFER.NXE=1
    let cr4_no_pge = read_cr4() & !(1u64 << 7);
    write_cr4(cr4_no_pge);
    let pml4_phys = pml4_ptr as u64;
    write_cr3(pml4_phys);
    let cr0_wp = read_cr0() | (1u64 << 16);
    write_cr0(cr0_wp);
    let cr0_rb = read_cr0();
    let efer_rb = rdmsr(0xC000_0080);
    if (cr0_rb & (1u64 << 16)) == 0 || (efer_rb & (1u64 << 11)) == 0 {
        serial_str("FATAL: CR0.WP or EFER.NXE not locked after CR3 switch\n");
        maybe_qemu_shutdown();
        halt_forever();
    }

    (audited_leaves, ptr::read_volatile(ptr::addr_of!(PT_POOL_USED)) as u64, cap_audited)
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

unsafe fn calibrate_pit_10ms() -> (u64, u64) {
    let spk = inb(0x61);
    outb(0x61, (spk & 0xFD) | 0x01);
    outb(0x43, 0xB0);
    outb(0x42, (11932u16 & 0xFF) as u8);
    outb(0x42, (11932u16 >> 8) as u8);

    lapic_write(0x3E0, 0x3); // divide by 16
    lapic_write(0x320, encode_lvt_masked(0xFE));
    lapic_write(0x380, 0xFFFF_FFFF);
    let t0 = rdtsc();
    while (inb(0x61) & 0x20) == 0 {
        asm!("pause", options(nomem, nostack));
    }
    let t1 = rdtsc();
    let apic_rem = lapic_read(0x390);
    lapic_write(0x380, 0);

    let tsc_delta = t1.wrapping_sub(t0);
    let apic_delta = 0xFFFF_FFFFu32.wrapping_sub(apic_rem) as u64;
    let tsc_hz = if tsc_delta > 0 { tsc_delta.wrapping_mul(100) } else { 1_000_000_000 };
    let apic_hz = if apic_delta > 0 { apic_delta.wrapping_mul(100) } else { 62_500_000 };
    (tsc_hz, apic_hz)
}

// ---------------------------------------------------------------------------
// GDT + 64-bit TSS (IST1..3 with Guarded Stacks) + 256-Vector IDT Setup
// ---------------------------------------------------------------------------
#[inline(never)]
unsafe fn setup_gdt_tss_idt() -> (u16, usize) {
    let uefi_cs = read_cs();
    let alias_idx = match gdt_uefi_cs_alias_slot(uefi_cs) { Some(v) => v, None => 0 };

    let gdt_ptr = (*ptr::addr_of_mut!(GDT)).entries.as_mut_ptr();
    let mut i = 0usize;
    while i < GDT_MAX_SLOTS {
        *gdt_ptr.add(i) = 0;
        i = i.wrapping_add(1);
    }

    let code64 = encode_gdt_code64();
    let data64 = encode_gdt_data64();
    let udata64 = encode_gdt_user_data64();
    let ucode64 = encode_gdt_user_code64();
    *gdt_ptr.add(1) = code64;  // 0x08 Ring-0 Code (Accessed=1)
    *gdt_ptr.add(2) = data64;  // 0x10 Ring-0 Data (Accessed=1)
    *gdt_ptr.add(5) = udata64; // 0x2B Ring-3 Data (Accessed=1)
    *gdt_ptr.add(6) = ucode64; // 0x33 Ring-3 Code (Accessed=1)

    let tss_ptr = ptr::addr_of_mut!(TSS);
    let kstack_top = (ptr::addr_of!(KSTACK_GUARDED.stack) as u64).wrapping_add(16384);
    let ist1_top = (ptr::addr_of!(IST1_GUARDED.stack) as u64).wrapping_add(16384);
    let ist2_top = (ptr::addr_of!(IST2_GUARDED.stack) as u64).wrapping_add(16384);
    let ist3_top = (ptr::addr_of!(IST3_GUARDED.stack) as u64).wrapping_add(16384);
    (*tss_ptr).rsp[0] = kstack_top;
    (*tss_ptr).ist[0] = ist1_top;
    (*tss_ptr).ist[1] = ist2_top;
    (*tss_ptr).ist[2] = ist3_top;
    (*tss_ptr).iomap_base = 104;

    let (tss_lo, tss_hi) = match encode_tss_desc(tss_ptr as u64, 103) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_tss_desc failed\n"),
    };
    *gdt_ptr.add(3) = tss_lo; // 0x18
    *gdt_ptr.add(4) = tss_hi;

    if alias_idx != 0 && alias_idx < GDT_MAX_SLOTS {
        *gdt_ptr.add(alias_idx) = code64;
    }

    // Step 1: load extended GDT (including UEFI CS alias), retfq to 0x08, load TSS (marks busy)
    let gdtr_boot = DescTablePtr {
        limit: ((GDT_MAX_SLOTS * 8) - 1) as u16,
        base: gdt_ptr as u64,
    };
    l0_reload_gdt_and_tss(&gdtr_boot, GDT_TSS_SEL);

    // Step 2: zero UEFI alias slot and seal GDT to exact 7-slot limit (55 bytes)!
    if alias_idx != 0 && alias_idx < GDT_MAX_SLOTS {
        ptr::write_volatile(gdt_ptr.add(alias_idx), 0);
    }
    let gdtr_sealed = DescTablePtr {
        limit: GDT_SEALED_LIMIT,
        base: gdt_ptr as u64,
    };
    asm!("lgdt [{}]", in(reg) &gdtr_sealed, options(nostack, preserves_flags));

    let idt_ptr = (*ptr::addr_of_mut!(IDT)).0.as_mut_ptr();
    let (ulo, uhi) = match encode_idt_interrupt_gate(
        isr_unexpected as *const () as usize as u64,
        GDT_KERNEL_CS,
        0,
    ) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_idt_interrupt_gate(unexp) failed\n"),
    };
    let unexp_gate = IdtEntry { lo: ulo, hi: uhi };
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
        let (elo, ehi) = match encode_idt_interrupt_gate(*ep.add(e), GDT_KERNEL_CS, ist) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_idt_interrupt_gate(exc) failed\n"),
        };
        *idt_ptr.add(e) = IdtEntry { lo: elo, hi: ehi };
        e = e.wrapping_add(1);
    }

    let (blo, bhi) = match encode_idt_interrupt_gate(isr_beat_timer as *const () as usize as u64, GDT_KERNEL_CS, 0) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_idt_interrupt_gate(beat) failed\n"),
    };
    *idt_ptr.add(VEC_BEAT_TIMER as usize) = IdtEntry { lo: blo, hi: bhi };
    let (slo, shi) = match encode_idt_interrupt_gate(isr_spurious as *const () as usize as u64, GDT_KERNEL_CS, 0) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_idt_interrupt_gate(spurious) failed\n"),
    };
    *idt_ptr.add(VEC_SPURIOUS as usize) = IdtEntry { lo: slo, hi: shi };

    let idtr = DescTablePtr {
        limit: (256 * 16 - 1) as u16,
        base: idt_ptr as u64,
    };
    asm!("lidt [{}]", in(reg) &idtr, options(nostack, preserves_flags));
    (uefi_cs, alias_idx)
}

/// Paints a small 60 Hz heartbeat bar into the WC-mapped GOP framebuffer.
unsafe fn paint_gop_heartbeat(fb_base: u64, ppsl: u32, h_res: u32, v_res: u32, beat: u64) {
    if fb_base == 0 || fb_base >= MAX_PHYS_ADDR || h_res < 32 || v_res < 32 || ppsl < h_res {
        return;
    }
    let fb = fb_base as *mut u32;
    let color: u32 = if (beat & 1) == 0 { 0x0020_D080 } else { 0x0030_90FF };
    let bar_w = if h_res > 64 { 64u32 } else { h_res };
    let mut y = 8u32;
    while y < 24 {
        let row = (y as usize).wrapping_mul(ppsl as usize);
        let mut x = 8u32;
        while x < bar_w {
            ptr::write_volatile(fb.add(row.wrapping_add(x as usize)), color);
            x = x.wrapping_add(1);
        }
        y = y.wrapping_add(1);
    }
}

#[derive(Copy, Clone)]
struct PciSealStats {
    total_funcs: u32,
    bme_cleared: u32,
    msi_cleared: u32,
    msix_cleared: u32,
    nvme_quiesced: u32,
}

/// Full 256-bus PCIe seal: quiesces NVMe (`CC.EN=0`), clears `CMD.BME` and sets `INTX_DIS`
/// on all non-Host/LPC functions (preserving `CMD.MEM`/`CMD.IO`), disables MSI & MSI-X
/// across all capability lists, then unmaps the entire 256 MiB ECAM window (`P=0`) + TLB flush.
#[inline(never)]
unsafe fn seal_pci_and_unmap_ecam(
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
        return stats;
    }

    let mut bus = 0u64;
    while bus < 256 {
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
                                        asm!("pause", options(nomem, nostack));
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
    stats
}

/// Paints a 62-cell optical telemetry bar (6 sync cells W,B,W,B,W,B + 56 payload bits)
/// onto the WC-mapped GOP framebuffer for exact bit-accurate bare-metal webcam verification.
#[inline(never)]
unsafe fn paint_optical_telemetry_bar(
    fb_base: u64,
    ppsl: u32,
    h_res: u32,
    v_res: u32,
    payload: &[u8; 7],
) {
    if fb_base == 0 || fb_base >= MAX_PHYS_ADDR || h_res < 640 || v_res < 360 || ppsl < h_res {
        return;
    }
    let fb = fb_base as *mut u32;
    let bg_color: u32 = if payload[0] == 0xFF { 0x000A_4A24 } else { 0x006A_1010 };
    let mut y = 0u32;
    while y < v_res {
        let row = (y as usize).wrapping_mul(ppsl as usize);
        let mut x = 0u32;
        while x < h_res {
            ptr::write_volatile(fb.add(row.wrapping_add(x as usize)), bg_color);
            x = x.wrapping_add(1);
        }
        y = y.wrapping_add(1);
    }

    let margin_x = h_res / 10;
    let bar_w = h_res.wrapping_sub(margin_x.wrapping_mul(2));
    let cell_w = bar_w / 62;
    let y0 = v_res / 3;
    let y1 = (v_res.wrapping_mul(2)) / 3;
    let mut cell = 0u32;
    while cell < 62 {
        let bit_on = if cell < 6 {
            (cell & 1) == 0
        } else {
            let bit_idx = (cell.wrapping_sub(6)) as usize;
            let byte_i = bit_idx >> 3;
            let bit_i = 7usize.wrapping_sub(bit_idx & 7);
            ((*payload.as_ptr().add(byte_i) >> bit_i) & 1) != 0
        };
        let col: u32 = if bit_on { 0x00FF_FFFF } else { 0x0000_0000 };
        let x0 = margin_x.wrapping_add(cell.wrapping_mul(cell_w));
        let x1 = x0.wrapping_add(cell_w);
        let mut yy = y0;
        while yy < y1 {
            let row = (yy as usize).wrapping_mul(ppsl as usize);
            let mut xx = x0;
            while xx < x1 {
                ptr::write_volatile(fb.add(row.wrapping_add(xx as usize)), col);
                xx = xx.wrapping_add(1);
            }
            yy = yy.wrapping_add(1);
        }
        cell = cell.wrapping_add(1);
    }
    sfence();
}

// ---------------------------------------------------------------------------
// Entry Point: Slice 3 Sealed Minimal Kernel (Verus + Gate 8 + T8 + PCI Seal)
// ---------------------------------------------------------------------------
#[no_mangle]
pub extern "efiapi" fn efi_main(image_handle: *mut c_void, st_raw: *mut c_void) -> usize {
    unsafe {
        serial_init();
        serial_str("\n=== CreateOS v2 M2b Hardware-Wall + 60 Hz Heartbeat ===\n");

        let st = &*(st_raw as *const SystemTable);
        let bs = &*st.boot_services;
        let _ = (bs.set_watchdog_timer)(0, 0, 0, ptr::null());

        // 1. Collect LoadedImage (for PE W^X), GOP & ACPI before ExitBootServices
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
        if (bs.locate_protocol)(&GOP_GUID, ptr::null_mut(), &mut gop_raw) == 0 && !gop_raw.is_null()
        {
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

        let (max_leaf, _, _, _) = cpuid(0, 0);
        let (_, _, ecx1, _) = cpuid(1, 0);
        let (has_smep, has_smap, has_umip) = if max_leaf >= 7 {
            let (_, ebx7, ecx7, _) = cpuid(7, 0);
            (((ebx7 >> 7) & 1) != 0, ((ebx7 >> 20) & 1) != 0, ((ecx7 >> 2) & 1) != 0)
        } else {
            (false, false, false)
        };
        let (max_ext, _, _, _) = cpuid(0x8000_0000, 0);
        let is_hypervisor = ((ecx1 >> 31) & 1) != 0;
        ptr::write_volatile(ptr::addr_of_mut!(IS_HYPERVISOR_GLOBAL), is_hypervisor);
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

        serial_str("UEFI_INFO: img=");
        serial_hex(image_base);
        serial_str(" size=");
        serial_hex(image_size);
        serial_str(" fb=");
        serial_hex(fb_base);
        serial_str(" fb_sz=");
        serial_hex(fb_size);
        serial_str(" res=");
        serial_dec(h_res as u64);
        serial_str("x");
        serial_dec(v_res as u64);
        serial_str(" ecam=");
        serial_hex(acpi.ecam_base);
        serial_str(" dmar0=");
        serial_hex(acpi.dmar0_base);
        serial_str(" dmar1=");
        serial_hex(acpi.dmar1_base);
        serial_str(" hv=");
        serial_dec(is_hypervisor as u64);
        serial_str("\n");

        let pe_layout = match parse_pe_layout(image_base, image_size) {
            Some(l) => l,
            None => {
                serial_str("FATAL: PE layout parse failed or W+X section detected\n");
                maybe_qemu_shutdown();
                halt_forever();
            }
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
                exited = true;
                break;
            }
            attempt = attempt.wrapping_add(1);
        }
        if !exited {
            serial_str("FATAL: ExitBootServices failed\n");
            maybe_qemu_shutdown();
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
                    BootGuardErr::Cr4UnsupportedPCIDE => 9,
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
                maybe_qemu_shutdown();
                halt_forever();
            }
        };
        // Pre-CR3 minimal safe bits: enable NXE, disable SYSCALL/SYSRET, clear PGE
        write_cr4(cr4 & !CR4_PGE);
        wrmsr(0xC000_0080, (efer & !EFER_SCE) | EFER_NXE);

        // 3. Verus-proved Two-Step Sealed GDT (0x2B/0x33, alias zeroed, limit=55) + TSS + 256-vector IDT
        let (old_cs, alias_slot) = setup_gdt_tss_idt();
        serial_str("GDT_SEALED: OK limit=55 old_cs=");
        serial_hex(old_cs as u64);
        serial_str(" alias_slot=");
        serial_dec(alias_slot as u64);
        serial_str(" new_cs=");
        serial_hex(read_cs() as u64);
        serial_str("\n");

        // 4. Dynamic APIC Base + Verus-Proved PAT1=WC & 4-Level Page Tables + cap_pt Audit + CR3 + CR0.WP=1
        let apic_info = parse_apic_base(rdmsr(0x1B));
        if !apic_info.is_enabled {
            fatal_halt("FATAL: LAPIC not enabled\n");
        }
        ptr::write_volatile(ptr::addr_of_mut!(APIC_PHYS_BASE), apic_info.phys_base);
        ptr::write_volatile(ptr::addr_of_mut!(APIC_IS_X2), apic_info.is_x2apic as u32);

        let mut pt_pool = PtPool::new(PT_POOL_COUNT);
        let (audited_leaves, pt_used, cap_audited) = setup_m2b_paging_and_pat(
            &pe_layout,
            fb_base,
            fb_size,
            apic_info.phys_base,
            &acpi,
            &mut pt_pool,
        );
        serial_str("M2B_PAGING_PAT: OK pat=");
        serial_hex(rdmsr(0x277));
        serial_str(" cr0_wp=");
        serial_dec(((read_cr0() >> 16) & 1) as u64);
        serial_str(" audited_leaves=");
        serial_dec(audited_leaves);
        serial_str(" split_pts=");
        serial_dec(pt_used);
        serial_str(" pe_secs=");
        serial_dec(pe_layout.count as u64);
        serial_str("\nCAP_PT_AUDIT: OK critical_pages=");
        serial_dec(cap_audited);
        serial_str("\n");

        // 4b. Apply Whole-Register T8 Control-Reg Pin NOW (after our own U/S=0 CR3 is active!)
        let (t8_cr0, t8_cr4, t8_efer) = match compute_t8_control_regs(
            read_cr0(),
            read_cr4(),
            rdmsr(0xC000_0080),
            has_smep,
            has_smap,
            has_umip,
            false,
        ) {
            Ok(regs) => regs,
            Err(_) => fatal_halt("FATAL: compute_t8_control_regs rejected post-CR3 regs\n"),
        };
        write_cr0(t8_cr0);
        write_cr4(t8_cr4);
        wrmsr(0xC000_0080, t8_efer);
        let rb_cr0 = read_cr0();
        let rb_cr4 = read_cr4();
        let rb_efer = rdmsr(0xC000_0080);
        if rb_cr0 != t8_cr0 || rb_cr4 != t8_cr4 || rb_efer != t8_efer {
            fatal_halt("FATAL: T8 control-reg readback mismatch\n");
        }
        serial_str("CPU_T8_SEAL: OK cr0=");
        serial_hex(rb_cr0);
        serial_str(" cr4=");
        serial_hex(rb_cr4);
        serial_str(" efer=");
        serial_hex(rb_efer);
        serial_str(" smep=");
        serial_dec(has_smep as u64);
        serial_str(" smap=");
        serial_dec(has_smap as u64);
        serial_str(" umip=");
        serial_dec(has_umip as u64);
        serial_str("\n");

        // Negative Planted-Fault Test #4: prove sealed S_RO GDT traps illegal Ring-0 write!
        #[cfg(plant_gdt_ro_fault)]
        {
            serial_str("PLANT_GDT_RO_FAULT: attempting illegal write to sealed S_RO GDT...\n");
            ptr::write_volatile(ptr::addr_of!(GDT) as *mut u64, 0xDEAD_BEEF);
            serial_str("PLANT_GDT_RO_FAULT: UNEXPECTED_SURVIVAL\n");
            maybe_qemu_shutdown();
            halt_forever();
        }

        // 4c. 256-Bus PCIe BME=0 + MSI=0 + MSI-X=0 Sweep + NVMe CC.EN=0 + Post-Seal ECAM Unmap!
        let fb_gi_seal = if fb_base != 0 && fb_size != 0 && fb_base < MAX_PHYS_ADDR {
            pdpt_index(fb_base)
        } else {
            usize::MAX
        };
        let pci_stats = seal_pci_and_unmap_ecam(
            acpi.ecam_base,
            fb_gi_seal,
            fb_base,
            fb_size,
            apic_info.phys_base,
            &acpi,
            &pe_layout,
            &mut pt_pool,
        );
        serial_str("PCI_SEAL: OK funcs=");
        serial_dec(pci_stats.total_funcs as u64);
        serial_str(" bme_off=");
        serial_dec(pci_stats.bme_cleared as u64);
        serial_str(" msi_off=");
        serial_dec(pci_stats.msi_cleared as u64);
        serial_str(" msix_off=");
        serial_dec(pci_stats.msix_cleared as u64);
        serial_str(" nvme_off=");
        serial_dec(pci_stats.nvme_quiesced as u64);
        serial_str("\nECAM_UNMAPPED: OK\n");

        // Negative Planted-Fault Test #3: prove post-seal ECAM read traps #PF err=0x0!
        #[cfg(plant_ecam_fault)]
        {
            serial_str("PLANT_ECAM_FAULT: attempting post-seal ECAM read...\n");
            let _leak = ptr::read_volatile(acpi.ecam_base as *const u32);
            serial_str("PLANT_ECAM_FAULT: UNEXPECTED_SURVIVAL\n");
            maybe_qemu_shutdown();
            halt_forever();
        }

        // 5. Mask Legacy 8259 PIC + IOAPIC + ALL LAPIC LVTs (now under our own UC MMIO mappings!)
        if acpi.has_pcat_pic {
            mask_8259_pic();
        }
        let ioapic_masked = mask_ioapic(acpi.ioapic_base);

        let masked_lvt = encode_lvt_masked(0xFE);
        let lapic_ver = lapic_read(0x30);
        let max_lvt = (lapic_ver >> 16) & 0xFF;
        lapic_write(0x320, masked_lvt);
        lapic_write(0x330, masked_lvt);
        lapic_write(0x340, masked_lvt);
        lapic_write(0x350, masked_lvt);
        lapic_write(0x360, masked_lvt);
        lapic_write(0x370, masked_lvt);
        if max_lvt >= 6 {
            lapic_write(0x2F0, masked_lvt);
        }
        lapic_write(0x080, 0); // TPR = 0 (accept all priorities)
        lapic_write(0x280, 0); // Clear ESR (write twice per Intel SDM)
        lapic_write(0x280, 0);
        let svr = match encode_lapic_svr(VEC_SPURIOUS) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_lapic_svr failed\n"),
        };
        lapic_write(0x0F0, svr);

        let (tsc_hz, lapic_hz) = if crystal_tsc_hz >= 60 {
            (crystal_tsc_hz, 0u64)
        } else {
            calibrate_pit_10ms()
        };
        let beat_rate = match Rate::new(60, 1, tsc_hz) {
            Ok(r) => r,
            Err(_) => fatal_halt("FATAL: Rate::new(60, 1, tsc_hz) failed\n"),
        };
        let beat_ticks = beat_rate.base_ticks();

        if timer_mode == TimerMode::TscDeadline {
            let lvt = match encode_lvt_tsc_deadline(VEC_BEAT_TIMER) {
                Some(v) => v,
                None => fatal_halt("FATAL: encode_lvt_tsc_deadline failed\n"),
            };
            lapic_write(0x320, lvt);
            if !apic_info.is_x2apic {
                mfence();
            }
            wrmsr(0x6E0, 0);
        } else {
            let lvt = match encode_lvt_oneshot(VEC_BEAT_TIMER) {
                Some(v) => v,
                None => fatal_halt("FATAL: encode_lvt_oneshot failed\n"),
            };
            lapic_write(0x3E0, 0x3);
            lapic_write(0x320, lvt);
            lapic_write(0x380, 0);
        }
        ptr::write_volatile(ptr::addr_of_mut!(DRAINING_IRR), 1);
        asm!("sti", "nop", "cli", options(nomem, nostack));
        ptr::write_volatile(ptr::addr_of_mut!(DRAINING_IRR), 0);
        ptr::write_volatile(ptr::addr_of_mut!(BEAT_FIRED), 0);
        ptr::write_volatile(ptr::addr_of_mut!(BEAT_IRQ_COUNT), 0);

        serial_str("APIC_INIT: OK base=");
        serial_hex(apic_info.phys_base);
        serial_str(" ioapic_masked=");
        serial_dec(ioapic_masked as u64);
        serial_str(" beat_ticks=");
        serial_dec(beat_ticks);
        serial_str("\nBEAT_RATE: 60/1 base_ticks=");
        serial_dec(beat_ticks);
        serial_str(" rem=");
        serial_dec(beat_rate.remainder());
        serial_str("\n");

        // 6. Admit & Load M2b Smoke Block via Verus-Proved slots.rs + W^X Transition (RW,XD -> RX)
        let mut candidate = [0u8; SMOKE_BLOCK_SIZE];
        let mut bi = 0usize;
        while bi < SMOKE_BLOCK_SIZE {
            *candidate.as_mut_ptr().add(bi) = match smoke_block_byte(bi) {
                Some(b) => b,
                None => fatal_halt("FATAL: smoke_block_byte out of range\n"),
            };
            bi = bi.wrapping_add(1);
        }
        let smoke_count: u64 = 64;
        if !admit_smoke_block(&candidate, smoke_count) {
            serial_str("FATAL: slots::admit_smoke_block rejected smoke block\n");
            maybe_qemu_shutdown();
            halt_forever();
        }
        // Negative check (M2): flipping 1 byte MUST be rejected by Verus-proved admit_smoke_block
        let mut bad_candidate = candidate;
        bad_candidate[0] ^= 0xFF;
        if admit_smoke_block(&bad_candidate, smoke_count) {
            serial_str("FATAL: slots::admit_smoke_block failed to reject tampered block!\n");
            maybe_qemu_shutdown();
            halt_forever();
        }

        let block_phys = ptr::addr_of_mut!(BLOCK_CODE_PAGE) as u64;
        let col_a_phys = ptr::addr_of_mut!(COL_A_PAGE) as u64;
        let col_b_phys = ptr::addr_of_mut!(COL_B_PAGE) as u64;

        // Phase A: Loading (RW, XD=1)
        let loading_pte = match encode_block_code_pte(block_phys, BlockPhase::Loading) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_block_code_pte(Loading) failed\n"),
        };
        if !set_4k_pte_and_invlpg(block_phys, loading_pte) {
            fatal_halt("FATAL: failed to set BlockPhase::Loading PTE\n");
        }
        // Fill page with INT3 (0xCC) trap bytes, then copy exact 34 admitted bytes
        let mut zi = 0usize;
        while zi < 4096 {
            ptr::write_volatile((block_phys as *mut u8).add(zi), 0xCC);
            zi = zi.wrapping_add(1);
        }
        let mut ci = 0usize;
        while ci < SMOKE_BLOCK_SIZE {
            ptr::write_volatile((block_phys as *mut u8).add(ci), *candidate.as_ptr().add(ci));
            ci = ci.wrapping_add(1);
        }

        // Phase B: Executing (RX, R/W=0, XD=0) + INVLPG + MFENCE
        let exec_pte = match encode_block_code_pte(block_phys, BlockPhase::Executing) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_block_code_pte(Executing) failed\n"),
        };
        if !set_4k_pte_and_invlpg(block_phys, exec_pte) {
            fatal_halt("FATAL: failed to set BlockPhase::Executing PTE\n");
        }
        mfence();
        let _ = cpuid(0, 0); // Serializing instruction after code-page RX transition

        // Negative Planted-Fault Test #1: prove CR0.WP=1 + W^X traps ring-0 write to RX code page!
        #[cfg(plant_wp_fault)]
        {
            serial_str("PLANT_WP_FAULT: attempting illegal ring-0 write to RX BLOCK_CODE_PAGE...\n");
            ptr::write_volatile(block_phys as *mut u8, 0x90);
            serial_str("PLANT_WP_FAULT: UNEXPECTED_SURVIVAL\n");
            maybe_qemu_shutdown();
            halt_forever();
        }

        // Seed COL_B (Owner 2) with sentinel before entering beat loop
        let sentinel: u64 = 0xDEAD_BEEF_CAFE_BABE;
        ptr::write_volatile(col_b_phys as *mut u64, sentinel);
        let expected_sum = match expected_smoke_checksum(smoke_count) {
            Some(v) => v,
            None => fatal_halt("FATAL: expected_smoke_checksum failed\n"),
        };
        let block_fn: extern "efiapi" fn(*mut u64, u64) -> u64 =
            core::mem::transmute(block_phys as usize);

        serial_str("BLOCK_ADMIT: OK len=");
        serial_dec(SMOKE_BLOCK_SIZE as u64);
        serial_str(" phase=RX expected_sum=");
        serial_dec(expected_sum);
        serial_str("\n");

        // 7. Rate-Agnostic Rational 60/1 Hz Beat Loop (15 beats) with Live Hardware-Wall Isolation
        let t0 = rdtsc();
        let mut clock = MonotonicClock::new(t0);
        let mut beat_clock = BeatClock::new(beat_rate, t0);
        let mut health = BlockHealth::new();
        let mut beat = 1u64;
        while beat <= 15 {
            let target = match beat_clock.step() {
                Some(t) => t,
                None => fatal_halt("FATAL: BeatClock::step overflow\n"),
            };

            if timer_mode == TimerMode::TscDeadline {
                wrmsr(0x6E0, 0);
                if !apic_info.is_x2apic {
                    mfence();
                }
            } else {
                lapic_write(0x380, 0);
            }
            ptr::write_volatile(ptr::addr_of_mut!(DRAINING_IRR), 1);
            asm!("sti", "nop", "cli", options(nomem, nostack));
            ptr::write_volatile(ptr::addr_of_mut!(DRAINING_IRR), 0);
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
                    let mut apic_cnt = if tsc_hz > 0 {
                        (rem_tsc.wrapping_mul(lapic_hz)) / tsc_hz
                    } else {
                        1
                    };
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

            // IF=0 strictly inside beat work!
            let smi_before = if !is_hypervisor { rdmsr(0x34) } else { 0 };
            let wake_tsc = clock.observe(rdtsc());

            let mut sum = 0u64;
            if health.is_admissible() {
                // Hardware-Wall per-caller isolation: Caller 1 active -> COL_A=RW, COL_B=Unmapped(P=0)
                let pte_a = match encode_column_pte_for_caller(col_a_phys, 1, 1, true) {
                    Some(v) => v,
                    None => fatal_halt("FATAL: encode_column_pte(A) failed\n"),
                };
                let pte_b_unmapped = match encode_column_pte_for_caller(col_b_phys, 2, 1, true) {
                    Some(v) => v,
                    None => fatal_halt("FATAL: encode_column_pte(B=0) failed\n"),
                };
                set_4k_pte_and_invlpg(col_a_phys, pte_a);
                set_4k_pte_and_invlpg(col_b_phys, pte_b_unmapped);

                // Negative Planted-Fault Test #2: prove unmapped COL_B traps cross-caller access!
                #[cfg(plant_col_isolation_fault)]
                {
                    serial_str("PLANT_COL_ISOLATION_FAULT: attempting cross-caller read of unmapped COL_B...\n");
                    let _leak = ptr::read_volatile(col_b_phys as *const u64);
                    serial_str("PLANT_COL_ISOLATION_FAULT: UNEXPECTED_SURVIVAL\n");
                    maybe_qemu_shutdown();
                    halt_forever();
                }

                // Execute Verus-admitted RX block on Caller 1's exclusive COL_A page
                sum = block_fn(col_a_phys as *mut u64, smoke_count);
                let col0 = ptr::read_volatile(col_a_phys as *const u64);
                let col63 = ptr::read_volatile((col_a_phys as *const u64).add(63));

                // Remap COL_B read-only for Owner 2 and prove sentinel is untouched
                let pte_b_ro = match encode_column_pte_for_caller(col_b_phys, 2, 2, false) {
                    Some(v) => v,
                    None => fatal_halt("FATAL: encode_column_pte(B=RO) failed\n"),
                };
                set_4k_pte_and_invlpg(col_b_phys, pte_b_ro);
                let b_val = ptr::read_volatile(col_b_phys as *const u64);

                if sum != expected_sum || col0 != 42 || col63 != 483 || b_val != sentinel {
                    serial_str("FATAL: Hardware-Wall smoke block output/isolation mismatch!\n");
                    maybe_qemu_shutdown();
                    halt_forever();
                }
            }

            // Paint 60 Hz heartbeat bar into WC-mapped GOP framebuffer + sfence (L3)
            paint_gop_heartbeat(fb_base, ppsl, h_res, v_res, beat);
            sfence();

            let done_tsc = clock.observe(rdtsc());
            let smi_after = if !is_hypervisor { rdmsr(0x34) } else { 0 };
            let smi_delta = smi_after.wrapping_sub(smi_before);
            let work_ticks = done_tsc.wrapping_sub(wake_tsc);
            let outcome = if health.is_admissible() {
                health.record_outcome(work_ticks, beat_ticks, smi_delta)
            } else {
                BeatOutcome::BlockQuarantined
            };
            let irqs = ptr::read_volatile(ptr::addr_of!(BEAT_IRQ_COUNT));

            serial_str("BEAT ");
            serial_dec(beat);
            serial_str(": sum=");
            serial_dec(sum);
            serial_str(" colB_ok=1 work_tsc=");
            serial_dec(work_ticks);
            serial_str(" irqs=");
            serial_dec(irqs);
            serial_str(" ok=");
            serial_dec((outcome == BeatOutcome::OnTime) as u64);
            serial_str("\n");

            beat = beat.wrapping_add(1);
        }

        // 8. Live Option-A SMI blame + n=3 Quarantine check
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
            serial_str("OPTION_A_CHECK: PASS (SMI blame + n=3 quarantine state-machine self-test)\n");
        } else {
            serial_str("OPTION_A_CHECK: FAIL\n");
            maybe_qemu_shutdown();
            halt_forever();
        }

        serial_str("SPURIOUS_IRQS: ");
        serial_dec(ptr::read_volatile(ptr::addr_of!(SPURIOUS_IRQ_COUNT)));
        serial_str("\n=== SLICE3 SEALED KERNEL COMPLETE ===\n");

        if !is_hypervisor {
            // Paint 62-cell optical telemetry bar on GOP framebuffer, hold 4.5s for webcam, then clean 0xCF9 reboot
            let b0: u8 = 0xFF; // All 8 Slice 3 milestones passed!
            let b1: u8 = pci_stats.bme_cleared as u8;
            let b2: u8 = ((pci_stats.msi_cleared & 0x0F) | ((pci_stats.msix_cleared & 0x0F) << 4)) as u8;
            let b3: u8 = pci_stats.nvme_quiesced as u8;
            let b4: u8 = pci_stats.total_funcs as u8;
            let b5: u8 = (has_smep as u8)
                | ((has_smap as u8) << 1)
                | ((has_umip as u8) << 2)
                | (((timer_mode == TimerMode::TscDeadline) as u8) << 3)
                | ((cap_audited as u8) << 4);
            let b6: u8 = b0 ^ b1 ^ b2 ^ b3 ^ b4 ^ b5;
            let payload: [u8; 7] = [b0, b1, b2, b3, b4, b5, b6];
            paint_optical_telemetry_bar(fb_base, ppsl, h_res, v_res, &payload);
            let hold_ticks = (tsc_hz.wrapping_mul(9)) / 2;
            let hold_start = rdtsc();
            while rdtsc().wrapping_sub(hold_start) < hold_ticks {
                asm!("pause", options(nomem, nostack));
            }
            bare_metal_reboot_cf9();
        }

        maybe_qemu_shutdown();
        halt_forever();
    }
}
