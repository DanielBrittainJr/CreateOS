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
extern crate validator;

use boot_guards::{
    check_boot_cpu_guards, classify_exit, classify_exit_ud2, compute_t8_control_regs, encode_gdt_code64,
    encode_gdt_data64, encode_gdt_user_code64, encode_gdt_user_data64, encode_idt_interrupt_gate,
    encode_lapic_svr, encode_lvt_masked, encode_lvt_oneshot, encode_lvt_tsc_deadline,
    encode_tss_desc, gdt_uefi_cs_alias_slot, parse_apic_base, BeatClock, BeatOutcome, BlockHealth,
    BootGuardErr, DomainColState, ExitClass, MonotonicClock, Rate, TimerMode, CR4_PGE, EFER_NXE,
    EFER_SCE, GDT_KERNEL_CS, GDT_MAX_SLOTS, GDT_SEALED_LIMIT, GDT_TSS_SEL, PF_EXIT_EXACT_ERR,
    RING3_EXIT_GUARD_VA, VEC_BEAT_TIMER, VEC_SPURIOUS,
};
use cap_pt::{allowed_rights, audit_pte_for_view, encode_canonical_pte, FrameType, PtPool, RegionList, View, MAX_DOMAINS};
use vtd::{
    audit_deny_all_root_entry, audit_empty_irte, audit_vtd_sealed_status,
    encode_ccmd_global_inv, encode_deny_all_root_entry, encode_empty_irte,
    encode_iotlb_global_inv, encode_iqa_4k, encode_irta_256_xapic, encode_qi_iec_global,
    encode_qi_wait, encode_rtaddr_legacy, gcmd_base_from_gsts, gcmd_disable_ire,
    gcmd_disable_qie, gcmd_enable_ir_deny_compat, gcmd_enable_qie, gcmd_enable_te,
    select_agaw_levels,
    VtdCaps, VTD_FECTL_IM, VTD_FSTS_CLEAR_ALL, VTD_GCMD_CFI, VTD_GCMD_IRE, VTD_GCMD_QIE,
    VTD_GCMD_SIRTP, VTD_GCMD_SRTP, VTD_GCMD_TE, VTD_GCMD_WBF, VTD_REG_CAP, VTD_REG_CCMD,
    VTD_REG_ECAP, VTD_REG_FECTL, VTD_REG_FSTS, VTD_REG_GCMD, VTD_REG_GSTS, VTD_REG_IQA,
    VTD_REG_IQH, VTD_REG_IQT, VTD_REG_IRTA, VTD_REG_RTADDR,
};

const _: () = assert!(VEC_BEAT_TIMER == 64 && VEC_SPURIOUS == 255);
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
use validator::{
    audit_clean_xsave_image, compute_xcr0_avx2, validate_block, LiveSwapSlot, ValidateErr, FCW_CLEAN,
    MXCSR_FTZ_DAZ, XCOMP_BV_CLEAN, XSAVE_MIN_AREA_BYTES, XSTATE_BV_CLEAN,
};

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
struct GuardedKStack {
    guard: [u8; 4096],
    stack: [u8; 16384],
}

#[repr(C, align(4096))]
struct GuardedIst4K {
    guard: [u8; 4096],
    stack: [u8; 4096],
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

/// Single 4 KiB S_RO KPTI page holding GDT, TSS, immutable `kernel_cr3`, and `verw_sel`.
#[repr(C, align(4096))]
struct KptiGdtPage {
    entries: [u64; GDT_MAX_SLOTS], // +0x000..+0x100 (256 B)
    tss: Tss64,                    // +0x100..+0x168 (104 B)
    _pad0: [u8; 24],               // +0x168..+0x180
    kernel_cr3: u64,               // +0x180 (immutable after S_RO seal!)
    verw_sel: u16,                 // +0x188 (0x10 KERNEL_DS, immutable after S_RO seal!)
    _pad1: [u8; 4096 - 0x18A],
}
const _: () = assert!(core::mem::size_of::<KptiGdtPage>() == 4096);
const _: () = assert!(offset_of!(KptiGdtPage, kernel_cr3) == 0x180);
const _: () = assert!(offset_of!(KptiGdtPage, verw_sel) == 0x188);

#[repr(C, packed)]
struct DescTablePtr {
    limit: u16,
    base: u64,
}

#[repr(C)]
struct RunUserArgs {
    user_cr3: u64,            // +0
    user_rip: u64,            // +8
    user_rsp: u64,            // +16
    arg_rcx: u64,             // +24
    arg_rdx: u64,             // +32
    do_verw: u64,             // +40
    out_trap: *mut TrapFrame, // +48
}

#[repr(C)]
#[derive(Copy, Clone)]
struct TrapFrame {
    vec: u64,          // +0
    err: u64,          // +8
    rip: u64,          // +16
    cs: u64,           // +24
    user_rflags: u64,  // +32
    user_rsp: u64,     // +40
    user_ss: u64,      // +48
    cr2: u64,          // +56
    ring0_rflags: u64, // +64
    rax: u64,          // +72
    rcx: u64,          // +80
    rdx: u64,          // +88
}

impl TrapFrame {
    const fn zeroed() -> Self {
        Self {
            vec: 0, err: 0, rip: 0, cs: 0, user_rflags: 0, user_rsp: 0,
            user_ss: 0, cr2: 0, ring0_rflags: 0, rax: 0, rcx: 0, rdx: 0,
        }
    }
}

/// Static KPTI page-table bundle for one Ring-3 domain (11 pages = 44 KiB).
#[repr(C, align(4096))]
struct DomainPtSet {
    pml4: PageTable,
    sup_pdpt: PageTable,
    sup_pds: [PageTable; 2],
    sup_pts: [PageTable; 4],
    usr_pdpt: PageTable,
    usr_pd: PageTable,
    usr_pt: PageTable,
    sup_pd_keys: [u64; 2],
    sup_pt_keys: [u64; 4],
    sup_pd_used: usize,
    sup_pt_used: usize,
}

impl DomainPtSet {
    const fn new() -> Self {
        Self {
            pml4: PageTable([0u64; 512]),
            sup_pdpt: PageTable([0u64; 512]),
            sup_pds: [const { PageTable([0u64; 512]) }; 2],
            sup_pts: [const { PageTable([0u64; 512]) }; 4],
            usr_pdpt: PageTable([0u64; 512]),
            usr_pd: PageTable([0u64; 512]),
            usr_pt: PageTable([0u64; 512]),
            sup_pd_keys: [u64::MAX; 2],
            sup_pt_keys: [u64::MAX; 4],
            sup_pd_used: 0,
            sup_pt_used: 0,
        }
    }
}

const LOW_GIB_COUNT: usize = 36; // Covers 0..36 GiB (QEMU 256M + Laptop 34.2 GiB RAM + low MMIO)
const PT_POOL_COUNT: usize = 32; // Split 2 MiB -> 4 KiB tables (kernel, MMIO, GOP boundaries)

// Uniform Ring-3 Domain Virtual Address Layout (PML4[1] = EXIT_VA P=0; PML4[2] = User Window)
const USER_CODE_VA: u64   = 0x0000_0100_0000_0000; // PT[0] U_RX
const USER_STACK_VA: u64  = 0x0000_0100_0000_2000; // PT[2] U_RW (PT[1] P=0 guard)
const USER_COL_VA: u64    = 0x0000_0100_0000_4000; // PT[4] U_RW (PT[3] P=0 guard)
const USER_RO_COL_VA: u64 = 0x0000_0100_0000_6000; // PT[6] U_RO (PT[5] P=0 guard)
const PTE_US_LINK: u64    = (1u64 << 0) | (1u64 << 1) | (1u64 << 2); // P | RW | US
const PTE_SUP_LINK: u64   = (1u64 << 0) | (1u64 << 1);               // P | RW (U/S=0!)

#[no_mangle]
static mut KPTI_GDT_PAGE: KptiGdtPage = KptiGdtPage {
    entries: [0u64; GDT_MAX_SLOTS],
    tss: Tss64 {
        _rsv0: 0,
        rsp: [0; 3],
        _rsv1: 0,
        ist: [0; 7],
        _rsv2: 0,
        _rsv3: 0,
        iomap_base: 104,
    },
    _pad0: [0u8; 24],
    kernel_cr3: 0,
    verw_sel: 0x10,
    _pad1: [0u8; 4096 - 0x18A],
};

#[no_mangle]
static mut KPTI_IDT_PAGE: AlignedIdt = AlignedIdt([IdtEntry { lo: 0, hi: 0 }; 256]);

#[no_mangle]
static mut KPTI_ENTRY_STACK: Page4K = Page4K([0u8; 4096]);

static mut KSTACK_GUARDED: GuardedKStack = GuardedKStack {
    guard: [0u8; 4096],
    stack: [0u8; 16384],
};
static mut IST1_GUARDED: GuardedIst4K = GuardedIst4K {
    guard: [0u8; 4096],
    stack: [0u8; 4096],
};
static mut IST2_GUARDED: GuardedIst4K = GuardedIst4K {
    guard: [0u8; 4096],
    stack: [0u8; 4096],
};
static mut IST3_GUARDED: GuardedIst4K = GuardedIst4K {
    guard: [0u8; 4096],
    stack: [0u8; 4096],
};

// Static 4-level kernel page tables (identity-mapped VA == PA < 512 GiB)
static mut PML4: PageTable = PageTable([0u64; 512]);
static mut PDPT: PageTable = PageTable([0u64; 512]);
static mut PD_LOW: [PageTable; LOW_GIB_COUNT] = [const { PageTable([0u64; 512]) }; LOW_GIB_COUNT];
static mut PD_FB: PageTable = PageTable([0u64; 512]);
static mut PT_POOL: [PageTable; PT_POOL_COUNT] = [const { PageTable([0u64; 512]) }; PT_POOL_COUNT];
static mut PT_POOL_USED: usize = 0;

// Per-domain KPTI page tables (Domain 1 = Healthy slots.rs; Domain 2 = 25 Hostile Attack Sandbox)
static mut DOM1_PT: DomainPtSet = DomainPtSet::new();
static mut DOM2_PT: DomainPtSet = DomainPtSet::new();

// Dedicated 4 KiB pages for Kernel Secret + Domain 1 + Domain 2 + Isolated COL_B
static mut KERNEL_SECRET_PAGE: Page4K = Page4K([0xA5u8; 4096]);
static mut VTD_ROOT_TABLE: Page4K = Page4K([0; 4096]);
static mut VTD_IRT_TABLE: Page4K = Page4K([0; 4096]);
static mut VTD_IQ0_PAGE: Page4K = Page4K([0; 4096]);
static mut VTD_IQ1_PAGE: Page4K = Page4K([0; 4096]);
static mut VTD_QI_STATUS: Page4K = Page4K([0; 4096]);
static mut BLOCK_CODE_PAGE: Page4K = Page4K([0u8; 4096]);
static mut DOM1_STACK_PAGE: Page4K = Page4K([0u8; 4096]);
static mut COL_A_PAGE: Page4K = Page4K([0u8; 4096]);
static mut DOM1_RO_COL_PAGE: Page4K = Page4K([0u8; 4096]);
static mut DOM2_CODE_PAGE: Page4K = Page4K([0u8; 4096]);
static mut DOM2_STACK_PAGE: Page4K = Page4K([0u8; 4096]);
static mut DOM2_COL_PAGE: Page4K = Page4K([0u8; 4096]);
static mut DOM2_RO_COL_PAGE: Page4K = Page4K([0u8; 4096]);
static mut COL_B_PAGE: Page4K = Page4K([0u8; 4096]);
#[no_mangle]
static mut KPTI_CLEAN_XSAVE_PAGE: Page4K = Page4K([0u8; 4096]);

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
static mut HAS_IBRS_IBPB_GLOBAL: bool = false;
static mut LAST_USER_CR3: u64 = 0;
static mut SERIAL_DEAD: bool = false;

// ---------------------------------------------------------------------------
// Minimal L0 Boot GDT/TSS Helper (.text) + 1-Page Uniform Ring-3 KPTI Trampoline (.kpti, <= 4096 B)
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
    lldt ax
    ltr dx
    ret

.section .kpti,"xr"
.p2align 12
.global __kpti_start
__kpti_start:

.global kpti_enter_user
kpti_enter_user:
    cli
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
    mov rax, [rcx + 48]
    mov [r10 + 8], rax

    mov r11, [rcx + 0]
    mov r8,  [rcx + 8]
    mov r9,  [rcx + 16]
    mov rax, [rcx + 40]
    mov rdx, [rcx + 32]
    mov rcx, [rcx + 24]

    lea rsp, [r10 + 4096]
    push 0x2b
    push r9
    push 0x202
    push 0x33
    push r8

    mov r8, rax
    lea r10, [rip + KPTI_CLEAN_XSAVE_PAGE]
    cmp qword ptr [r10 + 0xFF8], 0
    jz 3f
    mov r9, rdx
    mov eax, 7
    xor edx, edx
    xrstor64 [r10]
    mov rdx, r9
3:
    xor eax, eax
    mov ds, ax
    mov es, ax
    mov fs, ax
    mov gs, ax
    xor ebx, ebx
    xor edi, edi
    xor esi, esi
    xor ebp, ebp
    xor r9d, r9d
    xor r12d, r12d
    xor r13d, r13d
    xor r14d, r14d
    xor r15d, r15d
    lea r10, [rip + KPTI_GDT_PAGE]

    mov cr3, r11
    xor r11d, r11d
    test r8, 1
    jz 1f
    verw word ptr [r10 + 0x188]
1:
    xor r8d, r8d
    xor r10d, r10d
    iretq

.macro KPTI_VEC sym, num
.global \sym
\sym:
    cld
    clac
    push 0
    push \num
    jmp kpti_isr_common
.endm
.macro KPTI_ERR num
.global isr_exc_\num
isr_exc_\num:
    cld
    clac
    push \num
    jmp kpti_isr_common
.endm
.irp n, 0,1,2,3,4,5,6,7,9,15,16,18,19,20,22,23,24,25,26,27,28,31
KPTI_VEC isr_exc_\n, \n
.endr
.irp n, 8,10,11,12,13,14,17,21,29,30
KPTI_ERR \n
.endr
KPTI_VEC isr_beat_timer, 64
KPTI_VEC isr_spurious, 255
KPTI_VEC isr_unexpected, 254

kpti_isr_common:
    test qword ptr [rsp + 24], 3
    jz 2f

    push rax
    push rdx
    pushfq
    pop r11

    lea r10, [rip + KPTI_GDT_PAGE]
    mov rax, [r10 + 0x180]
    mov cr3, rax
    mov rax, [rsp + 16]
    cmp rax, 2
    je 26f
    cmp rax, 8
    je 26f
    cmp rax, 18
    je 26f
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
    push rcx
    push rdx
    lea rdx, [rip + KPTI_GDT_PAGE]
    mov rax, [rdx + 0x180]
    test rax, rax
    jz 20f
    mov rcx, cr3
    cmp rcx, rax
    je 20f
    mov cr3, rax
    jmp 25f
20:
    mov rax, [rsp + 24]
    cmp rax, 64
    je 21f
    cmp rax, 255
    je 22f
    cmp dword ptr [rip + DRAINING_IRR], 0
    je 25f
    cmp rax, 32
    jb 25f
    inc qword ptr [rip + DRAINED_IRQ_COUNT]
    jmp 23f
21:
    mov qword ptr [rip + BEAT_FIRED], 1
    inc qword ptr [rip + BEAT_IRQ_COUNT]
23:
    mov eax, dword ptr [rip + APIC_IS_X2]
    test eax, eax
    jnz 24f
    mov rax, qword ptr [rip + APIC_PHYS_BASE]
    mov dword ptr [rax + 0xB0], 0
    jmp 29f
24:
    mov ecx, 0x80B
    xor eax, eax
    xor edx, edx
    wrmsr
    jmp 29f
22:
    inc qword ptr [rip + SPURIOUS_IRQ_COUNT]
29:
    pop rdx
    pop rcx
    pop rax
    add rsp, 16
    iretq
26:
    push rcx
25:
    mov rcx, [rsp + 24]
    mov rdx, [rsp + 32]
    mov r8,  [rsp + 40]
    mov r9,  cr2
    and rsp, -16
    sub rsp, 32
    call kernel_exception_halt

.global __kpti_end
__kpti_end:
.section .text
"#
);

extern "efiapi" {
    static __kpti_start: u8;
    static __kpti_end: u8;
    fn l0_reload_gdt_and_tss(gdtr: *const DescTablePtr, tss_sel: u16);
    fn kpti_enter_user(args: *const RunUserArgs);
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
    // Latch FULL_RST (bit 3) + SYS_RST (bit 1) before rising RST_CPU (bit 2) so PCIe
    // endpoints (e.g., Intel AX211 after BME/MSI-X teardown) receive a full cold reset.
    let v = inb(0xCF9) & !0x0Eu8;
    outb(0xCF9, v | 0x0Au8);
    let mut d = 0u32;
    while d < 10_000 {
        cpu_pause();
        d = d.wrapping_add(1);
    }
    outb(0xCF9, v | 0x0Eu8);
    // Fallback if 0xCF9 is locked: keyboard controller reset pulse.
    let mut w = 0u32;
    while w < 100_000 {
        cpu_pause();
        w = w.wrapping_add(1);
    }
    outb(0x64, 0xFE);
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

#[inline(never)]
unsafe fn write_xcr0(xcr: u32, val: u64) {
    let lo = val as u32;
    let hi = (val >> 32) as u32;
    asm!("xsetbv", in("ecx") xcr, in("eax") lo, in("edx") hi, options(nomem, nostack));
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
unsafe fn clear_debug_regs() {
    asm!("mov dr7, {}; mov dr6, {}", in(reg) 0x400u64, in(reg) 0xFFFF_0FF0u64, options(nostack, preserves_flags));
}
#[inline(always)]
unsafe fn cpu_pause() {
    asm!("pause", options(nomem, nostack));
}
#[inline(always)]
unsafe fn drain_irr_pulse() {
    asm!("sti", "nop", "cli", options(nomem, nostack));
}
#[inline(always)]
unsafe fn clflush_line(addr: u64) {
    asm!("clflush [{}]", in(reg) addr, options(nostack, preserves_flags));
}
unsafe fn clflush_range(start: u64, len: usize) {
    let mut off = 0usize;
    while off < len {
        clflush_line(start.wrapping_add(off as u64));
        off = off.wrapping_add(64);
    }
    mfence();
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
    ecam_end_bus: u8,
    dmar0_base: u64,
    dmar1_base: u64,
    dmar0_incl_all: bool,
    dmar1_incl_all: bool,
    dmar0_igpu_only_scope: bool,
    dmar1_igpu_only_scope: bool,
    dmar_total_drhds: u32,
    has_pcat_pic: bool,
    has_dmar: bool,
    has_mcfg: bool,
}

#[inline(never)]
unsafe fn find_acpi_info(st: &SystemTable) -> AcpiInfo {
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
                }
                off = off.wrapping_add(slen);
            }
        } else if s0 == b'M' && s1 == b'C' && s2 == b'F' && s3 == b'G' {
            info.has_mcfg = true;
            if tlen >= 60 {
                info.ecam_base = r_u64(tbl, 44);
                info.ecam_end_bus = ptr::read_unaligned(tbl.add(55));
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
    let kpti_code_va = ptr::addr_of!(__kpti_start) as u64;
    let kpti_end_va = ptr::addr_of!(__kpti_end) as u64;
    if (kpti_code_va & 0xFFFu64) != 0 || kpti_end_va <= kpti_code_va || kpti_end_va.wrapping_sub(kpti_code_va) > 4096 {
        fatal_halt("FATAL: .kpti section misaligned or > 4096 B\n");
    }
    let kpti_pfn = kpti_code_va >> 12;
    let gdt_pfn = (ptr::addr_of!(KPTI_GDT_PAGE) as u64) >> 12;
    let idt_pfn = (ptr::addr_of!(KPTI_IDT_PAGE) as u64) >> 12;
    let entry_pfn = (ptr::addr_of!(KPTI_ENTRY_STACK) as u64) >> 12;
    let ist1_top = (ptr::addr_of!(IST1_GUARDED.stack) as u64) >> 12;
    let ist2_top = (ptr::addr_of!(IST2_GUARDED.stack) as u64) >> 12;
    let ist3_top = (ptr::addr_of!(IST3_GUARDED.stack) as u64) >> 12;
    let kstack_g = (ptr::addr_of!(KSTACK_GUARDED.guard) as u64) >> 12;
    let ist1_g = (ptr::addr_of!(IST1_GUARDED.guard) as u64) >> 12;
    let ist2_g = (ptr::addr_of!(IST2_GUARDED.guard) as u64) >> 12;
    let ist3_g = (ptr::addr_of!(IST3_GUARDED.guard) as u64) >> 12;
    let lapic_pfn = (lapic_base & !0xFFFu64) >> 12;

    if !rl.add_region(kpti_pfn, kpti_pfn.wrapping_add(1), FrameType::KptiText)
        || !rl.add_region(gdt_pfn, gdt_pfn.wrapping_add(1), FrameType::KptiRo)
        || !rl.add_region(idt_pfn, idt_pfn.wrapping_add(1), FrameType::KptiRo)
        || !rl.add_region(entry_pfn, entry_pfn.wrapping_add(1), FrameType::KptiRw)
        || !rl.add_region(ist1_top, ist1_top.wrapping_add(1), FrameType::KptiRw)
        || !rl.add_region(ist2_top, ist2_top.wrapping_add(1), FrameType::KptiRw)
        || !rl.add_region(ist3_top, ist3_top.wrapping_add(1), FrameType::KptiRw)
        || !rl.add_region(lapic_pfn, lapic_pfn.wrapping_add(1), FrameType::Mmio)
    {
        fatal_halt("FATAL: cap_pt RegionList insert failed\n");
    }

    let check_pfns: [u64; 12] = [
        kpti_pfn, gdt_pfn, idt_pfn, entry_pfn, ist1_top, ist2_top, ist3_top,
        kstack_g, ist1_g, ist2_g, ist3_g, lapic_pfn,
    ];
    let mut i = 0usize;
    while i < 12 {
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
    12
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

    // M3: Unmap physical page 0 (0x0000..0x1000, P=0) so any kernel NULL deref immediately #PFs!
    match ensure_split_pt(0, fb_gi, fb_base, fb_size, lapic_base, acpi.ioapic_base, acpi.ecam_base, acpi.dmar0_base, acpi.dmar1_base, pe, pool) {
        Some(pt0) => ptr::write_volatile((*pt0).0.as_mut_ptr().add(0), 0),
        None => fatal_halt("FATAL: failed to split NULL guard page 0\n"),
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

    // 4b. Seal dedicated 4 KiB KPTI GDT/TSS/CR3 and IDT pages as S_RO (Read-Only, XD=1)!
    let ro_tables = [ptr::addr_of!(KPTI_GDT_PAGE) as u64, ptr::addr_of!(KPTI_IDT_PAGE) as u64];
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
    (*ptr::addr_of_mut!(KPTI_GDT_PAGE)).kernel_cr3 = pml4_phys;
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
        cpu_pause();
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

    let gdt_page = ptr::addr_of_mut!(KPTI_GDT_PAGE);
    let gdt_ptr = (*gdt_page).entries.as_mut_ptr();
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

    let entry_top = (ptr::addr_of!(KPTI_ENTRY_STACK) as u64).wrapping_add(4096);
    let ist1_top = (ptr::addr_of!(IST1_GUARDED.stack) as u64).wrapping_add(4096);
    let ist2_top = (ptr::addr_of!(IST2_GUARDED.stack) as u64).wrapping_add(4096);
    let ist3_top = (ptr::addr_of!(IST3_GUARDED.stack) as u64).wrapping_add(4096);
    (*gdt_page).tss.rsp[0] = entry_top;
    (*gdt_page).tss.ist[0] = ist1_top;
    (*gdt_page).tss.ist[1] = ist2_top;
    (*gdt_page).tss.ist[2] = ist3_top;
    (*gdt_page).tss.iomap_base = 104;
    (*gdt_page).kernel_cr3 = 0;
    (*gdt_page).verw_sel = 0x10;

    let tss_addr = ptr::addr_of!((*gdt_page).tss) as u64;
    let (tss_lo, tss_hi) = match encode_tss_desc(tss_addr, 103) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_tss_desc failed\n"),
    };
    *gdt_ptr.add(3) = tss_lo; // 0x18
    *gdt_ptr.add(4) = tss_hi;

    if alias_idx >= 7 && alias_idx < GDT_MAX_SLOTS {
        *gdt_ptr.add(alias_idx) = code64;
    }

    // Step 1: load extended GDT (including UEFI CS alias), retfq to 0x08, clear LDTR, load TSS (marks busy)
    let gdtr_boot = DescTablePtr {
        limit: ((GDT_MAX_SLOTS * 8) - 1) as u16,
        base: gdt_ptr as u64,
    };
    l0_reload_gdt_and_tss(&gdtr_boot, GDT_TSS_SEL);

    // M4: Load our 256-vector IDT BEFORE zeroing UEFI GDT alias so any NMI uses our IDT + CS=0x08!
    let idt_ptr = (*ptr::addr_of_mut!(KPTI_IDT_PAGE)).0.as_mut_ptr();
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

    // Step 2: zero UEFI alias slot and seal GDT to exact 7-slot limit (55 bytes)!
    if alias_idx >= 7 && alias_idx < GDT_MAX_SLOTS {
        ptr::write_volatile(gdt_ptr.add(alias_idx), 0);
    }
    let gdtr_sealed = DescTablePtr {
        limit: GDT_SEALED_LIMIT,
        base: gdt_ptr as u64,
    };
    asm!("lgdt [{}]", in(reg) &gdtr_sealed, options(nostack, preserves_flags));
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

/// Paints a 62-cell optical telemetry bar (6 sync cells W,B,W,B,W,B + 56 payload bits)
/// onto the WC-mapped GOP framebuffer for exact bit-accurate bare-metal webcam verification.
#[inline(never)]
// ---------------------------------------------------------------------------
// Slice 4: Verus cap_pt-Driven KPTI Domain Builder + 25 Hostile Ring-3 Suite
// ---------------------------------------------------------------------------
unsafe fn lapic_eoi_now() {
    if ptr::read_volatile(ptr::addr_of!(APIC_IS_X2)) != 0 {
        wrmsr(0x80B, 0);
    } else {
        let base = ptr::read_volatile(ptr::addr_of!(APIC_PHYS_BASE));
        ptr::write_volatile((base.wrapping_add(0xB0)) as *mut u32, 0);
    }
}

unsafe fn lookup_pte_in_pml4(pml4: *const PageTable, va: u64) -> u64 {
    let pml4e = *(*pml4).0.as_ptr().add(pml4_index(va));
    if (pml4e & PTE_P) == 0 {
        return 0;
    }
    let pdpt = (pml4e & PHYS_ADDR_MASK_4K) as *const PageTable;
    let pdpte = *(*pdpt).0.as_ptr().add(pdpt_index(va));
    if (pdpte & PTE_P) == 0 || (pdpte & PTE_PS) != 0 {
        return 0;
    }
    let pd = (pdpte & PHYS_ADDR_MASK_4K) as *const PageTable;
    let pde = *(*pd).0.as_ptr().add(pd_index(va));
    if (pde & PTE_P) == 0 || (pde & PTE_PS) != 0 {
        return 0;
    }
    let pt = (pde & PHYS_ADDR_MASK_4K) as *const PageTable;
    *(*pt).0.as_ptr().add(pt_index(va))
}

#[inline(never)]
unsafe fn map_kpti_sup_page(d: *mut DomainPtSet, pa: u64, leaf_pte: u64) {
    let p4_i = pml4_index(pa);
    if p4_i != 0 {
        fatal_halt("FATAL: KPTI supervisor page outside PML4[0]\n");
    }
    let pdpt_i = pdpt_index(pa);
    let pd_i = pd_index(pa);
    let pt_i = pt_index(pa);

    let pdpt_addr = ptr::addr_of_mut!((*d).sup_pdpt) as u64;
    *(*d).pml4.0.as_mut_ptr().add(0) = pdpt_addr | PTE_SUP_LINK;

    let mut pd_slot = usize::MAX;
    let mut i = 0usize;
    while i < (*d).sup_pd_used {
        if *(*d).sup_pd_keys.as_ptr().add(i) == pdpt_i as u64 {
            pd_slot = i;
            break;
        }
        i = i.wrapping_add(1);
    }
    if pd_slot == usize::MAX {
        if (*d).sup_pd_used >= 2 {
            fatal_halt("FATAL: DomainPtSet sup_pds exhausted\n");
        }
        pd_slot = (*d).sup_pd_used;
        (*d).sup_pd_used = pd_slot.wrapping_add(1);
        *(*d).sup_pd_keys.as_mut_ptr().add(pd_slot) = pdpt_i as u64;
    }
    let pd_ptr = (*d).sup_pds.as_mut_ptr().add(pd_slot);
    *(*d).sup_pdpt.0.as_mut_ptr().add(pdpt_i) = (pd_ptr as u64) | PTE_SUP_LINK;

    let pt_key = ((pdpt_i as u64) << 9) | (pd_i as u64);
    let mut pt_slot = usize::MAX;
    let mut j = 0usize;
    while j < (*d).sup_pt_used {
        if *(*d).sup_pt_keys.as_ptr().add(j) == pt_key {
            pt_slot = j;
            break;
        }
        j = j.wrapping_add(1);
    }
    if pt_slot == usize::MAX {
        if (*d).sup_pt_used >= 4 {
            fatal_halt("FATAL: DomainPtSet sup_pts exhausted\n");
        }
        pt_slot = (*d).sup_pt_used;
        (*d).sup_pt_used = pt_slot.wrapping_add(1);
        *(*d).sup_pt_keys.as_mut_ptr().add(pt_slot) = pt_key;
    }
    let pt_ptr = (*d).sup_pts.as_mut_ptr().add(pt_slot);
    *(*pd_ptr).0.as_mut_ptr().add(pd_i) = (pt_ptr as u64) | PTE_SUP_LINK;
    *(*pt_ptr).0.as_mut_ptr().add(pt_i) = leaf_pte;
}

#[inline(never)]
unsafe fn build_and_audit_kpti_domains(lapic_base: u64, fb_base: u64) -> (u64, u64, u64) {
    let kpti_code_pa = ptr::addr_of!(__kpti_start) as u64;
    let gdt_pa = ptr::addr_of!(KPTI_GDT_PAGE) as u64;
    let idt_pa = ptr::addr_of!(KPTI_IDT_PAGE) as u64;
    let entry_pa = ptr::addr_of!(KPTI_ENTRY_STACK) as u64;
    let ist1_pa = ptr::addr_of!(IST1_GUARDED.stack) as u64;
    let ist2_pa = ptr::addr_of!(IST2_GUARDED.stack) as u64;
    let ist3_pa = ptr::addr_of!(IST3_GUARDED.stack) as u64;

    let d1_code_pa = ptr::addr_of!(BLOCK_CODE_PAGE) as u64;
    let d1_stk_pa = ptr::addr_of!(DOM1_STACK_PAGE) as u64;
    let d1_col_pa = ptr::addr_of!(COL_A_PAGE) as u64;
    let d1_ro_pa = ptr::addr_of!(DOM1_RO_COL_PAGE) as u64;

    let d2_code_pa = ptr::addr_of!(DOM2_CODE_PAGE) as u64;
    let d2_stk_pa = ptr::addr_of!(DOM2_STACK_PAGE) as u64;
    let d2_col_pa = ptr::addr_of!(DOM2_COL_PAGE) as u64;
    let d2_ro_pa = ptr::addr_of!(DOM2_RO_COL_PAGE) as u64;

    let secret_pa = ptr::addr_of!(KERNEL_SECRET_PAGE) as u64;
    let col_b_pa = ptr::addr_of!(COL_B_PAGE) as u64;

    let mut rl = RegionList::new();
    let entries: [(u64, FrameType); 18] = [
        (kpti_code_pa >> 12, FrameType::KptiText),
        (gdt_pa >> 12, FrameType::KptiRo),
        (idt_pa >> 12, FrameType::KptiRo),
        (entry_pa >> 12, FrameType::KptiRw),
        (ist1_pa >> 12, FrameType::KptiRw),
        (ist2_pa >> 12, FrameType::KptiRw),
        (ist3_pa >> 12, FrameType::KptiRw),
        (d1_code_pa >> 12, FrameType::UserCode { dom: 1 }),
        (d1_stk_pa >> 12, FrameType::UserStack { dom: 1 }),
        (d1_col_pa >> 12, FrameType::Column { owner: 1, readers_mask: 0 }),
        (d1_ro_pa >> 12, FrameType::Column { owner: MAX_DOMAINS, readers_mask: 1u64 << 1 }),
        (d2_code_pa >> 12, FrameType::UserCode { dom: 2 }),
        (d2_stk_pa >> 12, FrameType::UserStack { dom: 2 }),
        (d2_col_pa >> 12, FrameType::Column { owner: 2, readers_mask: 0 }),
        (d2_ro_pa >> 12, FrameType::Column { owner: MAX_DOMAINS, readers_mask: 1u64 << 2 }),
        (secret_pa >> 12, FrameType::KData),
        (col_b_pa >> 12, FrameType::Column { owner: 3, readers_mask: 0 }),
        ((lapic_base & !0xFFFu64) >> 12, FrameType::Mmio),
    ];
    let mut idx = 0usize;
    while idx < 18 {
        let (pfn, ft) = *entries.as_ptr().add(idx);
        if !rl.add_region(pfn, pfn.wrapping_add(1), ft) {
            fatal_halt("FATAL: cap_pt domain RegionList insert failed\n");
        }
        idx = idx.wrapping_add(1);
    }

    let sup_pages: [(u64, FrameType); 7] = [
        (kpti_code_pa, FrameType::KptiText),
        (gdt_pa, FrameType::KptiRo),
        (idt_pa, FrameType::KptiRo),
        (entry_pa, FrameType::KptiRw),
        (ist1_pa, FrameType::KptiRw),
        (ist2_pa, FrameType::KptiRw),
        (ist3_pa, FrameType::KptiRw),
    ];

    let dom_specs: [(u16, *mut DomainPtSet, u64, u64, u64, u64, u64); 2] = [
        (1, ptr::addr_of_mut!(DOM1_PT), d1_code_pa, d1_stk_pa, d1_col_pa, d1_ro_pa, d2_col_pa),
        (2, ptr::addr_of_mut!(DOM2_PT), d2_code_pa, d2_stk_pa, d2_col_pa, d2_ro_pa, d1_col_pa),
    ];

    let mut audited = 0u64;
    let mut di = 0usize;
    while di < 2 {
        let (dom, dpt, code_pa, stk_pa, col_pa, ro_pa, sib_col_pa) = *dom_specs.as_ptr().add(di);
        let view = View::Domain { dom };

        let mut s = 0usize;
        while s < 7 {
            let (pa, ft) = *sup_pages.as_ptr().add(s);
            let pfn = pa >> 12;
            let pte = encode_canonical_pte(pfn, allowed_rights(view, ft));
            map_kpti_sup_page(dpt, pa, pte);
            s = s.wrapping_add(1);
        }

        *(*dpt).pml4.0.as_mut_ptr().add(1) = 0;
        *(*dpt).pml4.0.as_mut_ptr().add(2) = (ptr::addr_of_mut!((*dpt).usr_pdpt) as u64) | PTE_US_LINK;
        *(*dpt).usr_pdpt.0.as_mut_ptr().add(0) = (ptr::addr_of_mut!((*dpt).usr_pd) as u64) | PTE_US_LINK;
        *(*dpt).usr_pd.0.as_mut_ptr().add(0) = (ptr::addr_of_mut!((*dpt).usr_pt) as u64) | PTE_US_LINK;

        let pte_code = encode_canonical_pte(code_pa >> 12, allowed_rights(view, FrameType::UserCode { dom }));
        let pte_stk = encode_canonical_pte(stk_pa >> 12, allowed_rights(view, FrameType::UserStack { dom }));
        let pte_col = encode_canonical_pte(col_pa >> 12, allowed_rights(view, FrameType::Column { owner: dom, readers_mask: 0 }));
        let pte_ro = encode_canonical_pte(ro_pa >> 12, allowed_rights(view, FrameType::Column { owner: MAX_DOMAINS, readers_mask: 1u64 << dom }));

        let upt = (*dpt).usr_pt.0.as_mut_ptr();
        *upt.add(0) = pte_code;
        *upt.add(1) = 0;
        *upt.add(2) = pte_stk;
        *upt.add(3) = 0;
        *upt.add(4) = pte_col;
        *upt.add(5) = 0;
        *upt.add(6) = pte_ro;

        // H5: Exhaustive 4-level domain PML4 sweep (ALL 512 entries at every reachable level!),
        // exact link-flag verification, NO huge pages (PS=0), NO duplicate PFNs, exact 11 leaves!
        let pml4_c = ptr::addr_of!((*dpt).pml4);
        let mut seen_pfns = [0u64; 16];
        let mut seen_cnt = 0usize;
        let mut i4 = 0usize;
        while i4 < 512 {
            let e4 = *(*pml4_c).0.as_ptr().add(i4);
            if e4 != 0 {
                let is_user_tree = i4 == 2;
                let exp_link = if is_user_tree { PTE_US_LINK } else { PTE_SUP_LINK };
                if (i4 != 0 && i4 != 2) || (e4 & !PHYS_ADDR_MASK_4K) != exp_link {
                    fatal_halt("FATAL: cap_pt exhaustive sweep rejected PML4 link\n");
                }
                let pdpt_p = (e4 & PHYS_ADDR_MASK_4K) as *const PageTable;
                let mut i3 = 0usize;
                while i3 < 512 {
                    let e3 = *(*pdpt_p).0.as_ptr().add(i3);
                    if e3 != 0 {
                        if (e3 & !PHYS_ADDR_MASK_4K) != exp_link || (e3 & PTE_PS) != 0 {
                            fatal_halt("FATAL: cap_pt exhaustive sweep rejected PDPT link\n");
                        }
                        let pd_p = (e3 & PHYS_ADDR_MASK_4K) as *const PageTable;
                        let mut i2 = 0usize;
                        while i2 < 512 {
                            let e2 = *(*pd_p).0.as_ptr().add(i2);
                            if e2 != 0 {
                                if (e2 & !PHYS_ADDR_MASK_4K) != exp_link || (e2 & PTE_PS) != 0 {
                                    fatal_halt("FATAL: cap_pt exhaustive sweep rejected PD link\n");
                                }
                                let pt_p = (e2 & PHYS_ADDR_MASK_4K) as *const PageTable;
                                let mut i1 = 0usize;
                                while i1 < 512 {
                                    let pte = *(*pt_p).0.as_ptr().add(i1);
                                    if pte != 0 {
                                        let pfn = (pte & PHYS_ADDR_MASK_4K) >> 12;
                                        if !audit_pte_for_view(&rl, view, pfn, pte) {
                                            fatal_halt("FATAL: cap_pt exhaustive sweep rejected leaf PTE\n");
                                        }
                                        let mut dup = 0usize;
                                        while dup < seen_cnt {
                                            if *seen_pfns.as_ptr().add(dup) == pfn {
                                                fatal_halt("FATAL: duplicate PFN aliased inside domain CR3\n");
                                            }
                                            dup = dup.wrapping_add(1);
                                        }
                                        if seen_cnt >= 16 {
                                            fatal_halt("FATAL: unexpected extra leaf in domain CR3\n");
                                        }
                                        *seen_pfns.as_mut_ptr().add(seen_cnt) = pfn;
                                        seen_cnt = seen_cnt.wrapping_add(1);
                                        audited = audited.wrapping_add(1);
                                    }
                                    i1 = i1.wrapping_add(1);
                                }
                            }
                            i2 = i2.wrapping_add(1);
                        }
                    }
                    i3 = i3.wrapping_add(1);
                }
            }
            i4 = i4.wrapping_add(1);
        }
        if seen_cnt != 11 {
            fatal_halt("FATAL: domain CR3 leaf count != exact 11 (7 KPTI sup + 4 user)\n");
        }
        // Negative cross-checks: forbidden kernel/sibling/MMIO/FB/exit-guard frames MUST be unmapped!
        let neg_addrs: [u64; 4] = [secret_pa, sib_col_pa, col_b_pa, lapic_base];
        let mut n = 0usize;
        while n < 4 {
            let pa = *neg_addrs.as_ptr().add(n);
            let got = lookup_pte_in_pml4(pml4_c, pa);
            if got != 0 || !audit_pte_for_view(&rl, view, pa >> 12, got) {
                fatal_halt("FATAL: forbidden frame leaked into domain CR3\n");
            }
            audited = audited.wrapping_add(1);
            n = n.wrapping_add(1);
        }
        if lookup_pte_in_pml4(pml4_c, RING3_EXIT_GUARD_VA) != 0
            || (fb_base != 0 && lookup_pte_in_pml4(pml4_c, fb_base) != 0)
        {
            fatal_halt("FATAL: EXIT_VA or GOP FB leaked into domain CR3\n");
        }
        di = di.wrapping_add(1);
    }

    (
        ptr::addr_of!(DOM1_PT.pml4) as u64,
        ptr::addr_of!(DOM2_PT.pml4) as u64,
        audited,
    )
}

#[inline(never)]
unsafe fn stage_dom2_code(bytes: &[u8]) {
    let dst = (*ptr::addr_of_mut!(DOM2_CODE_PAGE)).0.as_mut_ptr();
    memset(dst, 0xCC, 4096);
    memcpy(dst, bytes.as_ptr(), bytes.len());
    let _ = cpuid(0, 0);
}

// ---------------------------------------------------------------------------
// Slice 6: Verified Deterministic Validator + KEdit Live Swap ("Refusal Changes
// Nothing Else") + AVX2 / FTZ+DAZ (MXCSR=0x9FC0) / Single-XRSTOR Clean Scrub
// ---------------------------------------------------------------------------
#[inline(never)]
unsafe fn stage_dom1_code_sealed(block_phys: u64, bytes: &[u8], slot: &LiveSwapSlot) {
    if bytes.len() != slot.active_len() || bytes.len() > 4096 {
        fatal_halt("FATAL: KEdit staging length disagrees with admitted LiveSwapSlot\n");
    }
    let pte_loading = match encode_block_code_pte(block_phys, BlockPhase::Loading) {
        Some(v) => v,
        None => fatal_halt("FATAL: KEdit encode_block_code_pte(Loading) failed\n"),
    };
    if !set_4k_pte_and_invlpg(block_phys, pte_loading) {
        fatal_halt("FATAL: KEdit failed to set BLOCK_CODE_PAGE Loading PTE\n");
    }
    let dst = block_phys as *mut u8;
    memset(dst, 0xCC, 4096);
    memcpy(dst, bytes.as_ptr(), bytes.len());
    let pte_ro = match encode_leaf_4k(block_phys, PageRights::ReadOnly, MemType::Wb) {
        Some(v) => v,
        None => fatal_halt("FATAL: KEdit encode_leaf_4k(S_RO) failed\n"),
    };
    if !set_4k_pte_and_invlpg(block_phys, pte_ro) {
        fatal_halt("FATAL: KEdit failed to re-seal BLOCK_CODE_PAGE S_RO\n");
    }
    let _ = cpuid(0, 0);
    // Re-validate the sealed U_RX bytes directly in memory so the executed bytes are the
    // validated bytes (closes memcpy/FNV-1a gap without trusting digest collision resistance).
    let sealed_slice = &*ptr::slice_from_raw_parts(block_phys as *const u8, bytes.len());
    match validate_block(sealed_slice, 512) {
        Ok(rep)
            if rep.byte_len == slot.active_len()
                && rep.insn_count == slot.active_insns()
                && rep.digest == slot.active_hash()
                && rep.uses_avx2 == slot.active_uses_avx2() => {}
        _ => fatal_halt("FATAL: KEdit post-seal validate_block mismatch against LiveSwapSlot\n"),
    }
}

#[inline(never)]
unsafe fn run_dom1_once(
    dom1_cr3: u64,
    arg_rcx: u64,
    arg_rdx: u64,
    entry_flags: u64,
    preempt_ticks: u64,
    timer_mode: TimerMode,
    is_x2apic: bool,
    tsc_hz: u64,
    lapic_hz: u64,
) -> (TrapFrame, u64) {
    let stk = (*ptr::addr_of_mut!(DOM1_STACK_PAGE)).0.as_mut_ptr();
    memset(stk, 0, 4096);
    run_ring3_with_deadline(
        dom1_cr3,
        arg_rcx,
        arg_rdx,
        entry_flags,
        preempt_ticks,
        timer_mode,
        is_x2apic,
        tsc_hz,
        lapic_hz,
    )
}

#[inline(never)]
unsafe fn run_slice6_phase2(
    dom1_cr3: u64,
    dom2_cr3: u64,
    block_phys: u64,
    col_a_phys: u64,
    do_verw: u64,
    has_smep: bool,
    has_smap: bool,
    has_umip: bool,
    timer_mode: TimerMode,
    is_x2apic: bool,
    tsc_hz: u64,
    lapic_hz: u64,
) {
    // 1. Pre-AVX2 Validator Admission + Refusal Check (C1: closed-CFG ud2 terminator; ret BANNED!)
    //    V1 is the 33-byte SMOKE_BLOCK loop body terminated by 0x0F 0x0B (ud2) at offset 33..35.
    let mut v1_ud2_block = [0u8; 35];
    let mut si = 0usize;
    while si < 33 {
        *v1_ud2_block.as_mut_ptr().add(si) = match smoke_block_byte(si) {
            Some(b) => b,
            None => fatal_halt("FATAL: smoke_block_byte OOB\n"),
        };
        si = si.wrapping_add(1);
    }
    *v1_ud2_block.as_mut_ptr().add(33) = 0x0F;
    *v1_ud2_block.as_mut_ptr().add(34) = 0x0B;

    let mut slot = LiveSwapSlot::new();
    let v1_rep = match slot.try_admit_and_swap(&v1_ud2_block, 128, false) {
        Ok(r) => r,
        Err(_) => fatal_halt("FATAL: LiveSwapSlot rejected valid ud2-terminated V1 block\n"),
    };
    stage_dom1_code_sealed(block_phys, &v1_ud2_block, &slot);

    // P1-6: AVX2 block MUST be refused when avx2_enabled=false!
    let avx2_probe_only: [u8; 5] = [0xC5, 0xF8, 0x77, 0x0F, 0x0B]; // vzeroupper; ud2
    let snap_before_avx_refuse = slot;
    match slot.try_admit_and_swap(&avx2_probe_only, 128, false) {
        Err(ValidateErr::Avx2Disabled) => {
            if slot != snap_before_avx_refuse {
                fatal_halt("FATAL: LiveSwapSlot state mutated on Avx2Disabled refusal\n");
            }
        }
        _ => fatal_halt("FATAL: LiveSwapSlot failed to refuse AVX2 block when avx2_enabled=false\n"),
    }

    // 2. Hardware AVX2 / XSAVE Enumeration + Verus-Proved T8 AVX2 Profile Transition
    let c1 = cpuid(1, 0);
    let c7 = cpuid(7, 0);
    let has_xsave = (c1.2 & (1u32 << 26)) != 0;
    let has_avx = (c1.2 & (1u32 << 28)) != 0;
    let has_avx2 = (c7.1 & (1u32 << 5)) != 0;
    if !has_xsave || !has_avx || !has_avx2 {
        fatal_halt("FATAL: CPU lacks mandatory XSAVE/AVX/AVX2 for Slice 6 Phase 2\n");
    }
    let cd = cpuid(0xD, 0);
    let supported_xcr0 = ((cd.3 as u64) << 32) | (cd.0 as u64);
    let target_xcr0 = match compute_xcr0_avx2(supported_xcr0) {
        Some(v) => v,
        None => fatal_halt("FATAL: compute_xcr0_avx2 rejected CPUID.0xD.0 mask\n"),
    };
    let (avx_cr0, avx_cr4, avx_efer) = match compute_t8_control_regs(
        read_cr0(),
        read_cr4(),
        rdmsr(0xC000_0080),
        has_smep,
        has_smap,
        has_umip,
        true,
    ) {
        Ok(regs) => regs,
        Err(_) => fatal_halt("FATAL: compute_t8_control_regs(allow_avx2=true) rejected\n"),
    };
    write_cr0(avx_cr0);
    write_cr4(avx_cr4);
    wrmsr(0xC000_0080, avx_efer);
    if read_cr0() != avx_cr0 || read_cr4() != avx_cr4 || rdmsr(0xC000_0080) != avx_efer {
        fatal_halt("FATAL: AVX2 T8 CR0/CR4/EFER readback mismatch\n");
    }
    write_xcr0(0, target_xcr0);
    let c1_after = cpuid(1, 0);
    let cd_active = cpuid(0xD, 0);
    if (c1_after.2 & (1u32 << 27)) == 0 || (cd_active.1 as usize) != XSAVE_MIN_AREA_BYTES {
        fatal_halt("FATAL: OSXSAVE inactive or XSAVE active area size != 832 bytes\n");
    }
    serial_str("AVX2_T8_ENABLE: OK xcr0=");
    serial_hex(target_xcr0);
    serial_str(" xsave_sz=");
    serial_dec(cd_active.1 as u64);
    serial_str(" cr4_osxsave=1\n");

    // 3. Build, Exhaustively Audit ALL 832 Bytes (Verus M4), and Seal S_RO KPTI_CLEAN_XSAVE_PAGE
    let xsave_pa = ptr::addr_of!(KPTI_CLEAN_XSAVE_PAGE) as u64;
    let xsave_ptr = (*ptr::addr_of_mut!(KPTI_CLEAN_XSAVE_PAGE)).0.as_mut_ptr();
    memset(xsave_ptr, 0, 4096);
    ptr::write_volatile(xsave_ptr.add(0) as *mut u16, FCW_CLEAN);
    ptr::write_volatile(xsave_ptr.add(24) as *mut u32, MXCSR_FTZ_DAZ);
    ptr::write_volatile(xsave_ptr.add(512) as *mut u64, XSTATE_BV_CLEAN);
    ptr::write_volatile(xsave_ptr.add(520) as *mut u64, XCOMP_BV_CLEAN);
    let xsave_slice = &*ptr::slice_from_raw_parts(xsave_pa as *const u8, XSAVE_MIN_AREA_BYTES);
    if !audit_clean_xsave_image(xsave_slice) {
        fatal_halt("FATAL: Verus full 832-byte audit_clean_xsave_image failed\n");
    }
    let rb_mxcsr = ptr::read_volatile(xsave_ptr.add(24) as *const u32);
    let rb_xstate = ptr::read_volatile(xsave_ptr.add(512) as *const u64);
    // Hardware-lock the unconditional XRSTOR64 scrub latch inside the S_RO page at offset 0xFF8 (Neon M2)!
    ptr::write_volatile(xsave_ptr.add(0xFF8) as *mut u64, 1u64);
    let xsave_ro_pte = match encode_leaf_4k(xsave_pa, PageRights::ReadOnly, MemType::Wb) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_leaf_4k(KPTI_CLEAN_XSAVE_PAGE S_RO) failed\n"),
    };
    if !set_4k_pte_and_invlpg(xsave_pa, xsave_ro_pte) {
        fatal_halt("FATAL: failed to seal KPTI_CLEAN_XSAVE_PAGE S_RO\n");
    }
    if ptr::read_volatile(xsave_ptr.add(0xFF8) as *const u64) != 1u64 {
        fatal_halt("FATAL: S_RO XSAVE scrub latch readback mismatch\n");
    }
    serial_str("CLEAN_XSAVE_SEAL: OK mxcsr=");
    serial_hex(rb_mxcsr as u64);
    serial_str(" xstate_bv=");
    serial_hex(rb_xstate);
    serial_str(" s_ro=1\n");

    // Negative Planted-Fault Test #6: prove sealed S_RO KPTI_CLEAN_XSAVE_PAGE (+0xFF8 scrub latch) traps Ring-0 write!
    #[cfg(plant_xsave_ro_fault)]
    {
        serial_str("PLANT_XSAVE_RO_FAULT: attempting illegal Ring-0 clear of S_RO XSAVE scrub latch (+0xFF8)...\n");
        ptr::write_volatile(xsave_ptr.add(0xFF8) as *mut u64, 0u64);
        serial_str("PLANT_XSAVE_RO_FAULT: UNEXPECTED_SURVIVAL\n");
        maybe_qemu_shutdown();
        halt_forever();
    }

    let preempt_ticks = tsc_hz / 20; // 50 ms generous Ring-3 test budget

    // 4. KEdit Live Swap with Formal "Refusal Changes Nothing Else" (C1 + P1-6)
    let hostile_ret: [u8; 1] = [0xC3]; // ret BANNED (C1)
    let hostile_stack_ret: [u8; 6] = [0x68, 0x00, 0x00, 0x00, 0x00, 0xC3]; // push 0; ret BANNED (C1)
    let hostile_rdtsc: [u8; 4] = [0x0F, 0x31, 0x0F, 0x0B]; // rdtsc; ud2
    let hostile_vldmxcsr: [u8; 6] = [0xC5, 0xF8, 0xAE, 0x11, 0x0F, 0x0B]; // vldmxcsr [rcx]; ud2
    let hostile_branch_smuggle: [u8; 11] = [0xEB, 0x01, 0x48, 0xC7, 0xC0, 0x0F, 0x05, 0x00, 0x00, 0x0F, 0x0B];

    let snap_v1 = slot;
    let r_ret = slot.try_admit_and_swap(&hostile_ret, 128, true);
    let r_sret = slot.try_admit_and_swap(&hostile_stack_ret, 128, true);
    let r_rdtsc = slot.try_admit_and_swap(&hostile_rdtsc, 128, true);
    let r_vld = slot.try_admit_and_swap(&hostile_vldmxcsr, 128, true);
    let r_smug = slot.try_admit_and_swap(&hostile_branch_smuggle, 128, true);
    if r_ret != Err(ValidateErr::DisallowedInsn)
        || r_sret != Err(ValidateErr::DisallowedInsn)
        || r_rdtsc != Err(ValidateErr::DisallowedInsn)
        || r_vld != Err(ValidateErr::DisallowedInsn)
        || r_smug != Err(ValidateErr::InvalidBranchTarget)
        || slot != snap_v1
        || slot.active_version() != 1
        || slot.active_hash() != v1_rep.digest
    {
        fatal_halt("FATAL: KEdit failed to refuse hostile candidates or mutated state\n");
    }

    // Verify live DOM1 still executes V1 ud2-terminated block unchanged after 6 refusals!
    let expected_v1_sum = match expected_smoke_checksum(64) {
        Some(v) => v,
        None => fatal_halt("FATAL: expected_smoke_checksum(64) failed\n"),
    };
    let (trap_v1, dl_v1) = run_dom1_once(
        dom1_cr3, USER_COL_VA, 64, do_verw, preempt_ticks,
        timer_mode, is_x2apic, tsc_hz, lapic_hz,
    );
    let expected_v1_ud2 = USER_CODE_VA.wrapping_add(slot.active_len() as u64).wrapping_sub(2);
    if classify_exit_ud2(trap_v1.vec as u8, trap_v1.err, trap_v1.cs as u16, trap_v1.rip, expected_v1_ud2, 0, rdtsc(), dl_v1) != ExitClass::CleanExit
        || trap_v1.rax != expected_v1_sum
        || (trap_v1.cs & 3) != 3
    {
        fatal_halt("FATAL: KEdit post-refusal V1 ud2 execution mismatch\n");
    }

    // Now admit & live-swap valid V2 integer block (100 + 3*i for i=0..63 -> sum = 12448), ud2-terminated
    let v2_block: [u8; 35] = [
        0x31, 0xC0,
        0x4D, 0x31, 0xC0,
        0x49, 0xC7, 0xC1, 0x64, 0x00, 0x00, 0x00,
        0x49, 0x39, 0xD0,
        0x73, 0x10,
        0x4E, 0x89, 0x0C, 0xC1,
        0x4C, 0x01, 0xC8,
        0x49, 0x83, 0xC1, 0x03,
        0x49, 0xFF, 0xC0,
        0xEB, 0xEB,
        0x0F, 0x0B, // ud2 at offset 33..35
    ];
    let v2_rep = match slot.try_admit_and_swap(&v2_block, 128, true) {
        Ok(r) => r,
        Err(_) => fatal_halt("FATAL: LiveSwapSlot rejected valid ud2-terminated V2 block\n"),
    };
    stage_dom1_code_sealed(block_phys, &v2_block, &slot);
    let (trap_v2, dl_v2) = run_dom1_once(
        dom1_cr3, USER_COL_VA, 64, do_verw, preempt_ticks,
        timer_mode, is_x2apic, tsc_hz, lapic_hz,
    );
    let v2_col0 = ptr::read_volatile(col_a_phys as *const u64);
    let v2_col63 = ptr::read_volatile((col_a_phys as *const u64).add(63));
    let expected_v2_ud2 = USER_CODE_VA.wrapping_add(slot.active_len() as u64).wrapping_sub(2);
    if classify_exit_ud2(trap_v2.vec as u8, trap_v2.err, trap_v2.cs as u16, trap_v2.rip, expected_v2_ud2, 0, rdtsc(), dl_v2) != ExitClass::CleanExit
        || trap_v2.rax != 12448
        || v2_col0 != 100
        || v2_col63 != 289
        || (trap_v2.cs & 3) != 3
        || slot.active_version() != 2
        || slot.active_hash() != v2_rep.digest
    {
        fatal_halt("FATAL: KEdit V2 live-swap ud2 execution mismatch\n");
    }
    serial_str("KEDIT_LIVE_SWAP: PASS refused=6 v1_sum=16800 v2_sum=12448 ver=");
    serial_dec(slot.active_version());
    serial_str("\n");

    // 5. Cross-Domain AVX2 XRSTOR Zero-Leak Test (L12: DOM2 poisons YMM0 + YMM15 + MXCSR -> DOM1 sees 0 + 0 + 0x9FC0)
    let canary0: u64 = 0xCAFE_BABE_DEAD_BEEF;
    let canary15: u64 = 0xDEAD_C0DE_FEED_FACE;
    let d2_col = (*ptr::addr_of_mut!(DOM2_COL_PAGE)).0.as_mut_ptr();
    memset(d2_col, 0, 4096);
    let mut q = 0usize;
    while q < 4 {
        ptr::write_volatile((d2_col as *mut u64).add(q), canary0);
        ptr::write_volatile((d2_col.add(0x20) as *mut u64).add(q), canary15);
        q = q.wrapping_add(1);
    }
    ptr::write_volatile(d2_col.add(0x40) as *mut u32, 0x0000_1F80u32); // poisoned MXCSR (FTZ=0, DAZ=0)

    let dom2_poison_code: [u8; 30] = [
        0xC5, 0xFE, 0x6F, 0x01,       // vmovdqu ymm0,  [rcx]
        0xC5, 0x7E, 0x6F, 0x79, 0x20, // vmovdqu ymm15, [rcx + 0x20]
        0xC5, 0xF8, 0xAE, 0x51, 0x40, // vldmxcsr [rcx + 0x40]
        0xC5, 0xF8, 0xAE, 0x59, 0x44, // vstmxcsr [rcx + 0x44]
        0xC5, 0xFE, 0x7F, 0x41, 0x48, // vmovdqu [rcx + 0x48], ymm0
        0xC5, 0x7E, 0x7F, 0x79, 0x68, // vmovdqu [rcx + 0x68], ymm15
        0xC3,                         // ret (DOM2 hostile harness)
    ];
    stage_dom2_code(&dom2_poison_code);
    let (trap_poison, dl_poison) = run_dom2_once(
        dom2_cr3, do_verw, preempt_ticks, timer_mode, is_x2apic, tsc_hz, lapic_hz,
    );
    let d2_echo_mxcsr = ptr::read_volatile(d2_col.add(0x44) as *const u32);
    let d2_echo_ymm0_hi = ptr::read_volatile((d2_col.add(0x48) as *const u64).add(3));
    let d2_echo_ymm15_hi = ptr::read_volatile((d2_col.add(0x68) as *const u64).add(3));
    if classify_exit(trap_poison.vec as u8, trap_poison.err, trap_poison.cs as u16, trap_poison.rip, trap_poison.cr2, 0, rdtsc(), dl_poison) != ExitClass::CleanExit
        || d2_echo_mxcsr != 0x1F80
        || d2_echo_ymm0_hi != canary0
        || d2_echo_ymm15_hi != canary15
    {
        fatal_halt("FATAL: DOM2 AVX2 YMM0/YMM15/MXCSR poison setup did not latch in hardware\n");
    }

    // Admit & swap DOM1 ud2-terminated zero-leak probe block via LiveSwapSlot!
    let zero_leak_probe: [u8; 21] = [
        0xC5, 0xFE, 0x7F, 0x01,       // vmovdqu [rcx], ymm0
        0xC5, 0x7E, 0x7F, 0x79, 0x20, // vmovdqu [rcx + 0x20], ymm15
        0xC5, 0xF8, 0xAE, 0x59, 0x40, // vstmxcsr [rcx + 0x40]
        0xC5, 0xF8, 0x77,             // vzeroupper
        0x31, 0xC0,                   // xor eax, eax
        0x0F, 0x0B,                   // ud2
    ];
    let probe_rep = match slot.try_admit_and_swap(&zero_leak_probe, 128, true) {
        Ok(r) => r,
        Err(_) => fatal_halt("FATAL: LiveSwapSlot rejected valid ud2 AVX2 zero-leak probe\n"),
    };
    if !probe_rep.uses_avx2 {
        fatal_halt("FATAL: validator failed to flag uses_avx2 on zero-leak probe\n");
    }
    stage_dom1_code_sealed(block_phys, &zero_leak_probe, &slot);
    let col_a_ptr = col_a_phys as *mut u8;
    memset(col_a_ptr, 0x55, 128); // non-zero sentinel so we prove DOM1 overwrote both YMM0 & YMM15 with 0s!
    let (trap_probe, dl_probe) = run_dom1_once(
        dom1_cr3, USER_COL_VA, 0, do_verw, preempt_ticks,
        timer_mode, is_x2apic, tsc_hz, lapic_hz,
    );
    let mut ymm0_or: u64 = 0;
    let mut ymm15_or: u64 = 0;
    let mut qi = 0usize;
    while qi < 4 {
        ymm0_or |= ptr::read_volatile((col_a_phys as *const u64).add(qi));
        ymm15_or |= ptr::read_volatile((col_a_ptr.add(0x20) as *const u64).add(qi));
        qi = qi.wrapping_add(1);
    }
    let dom1_mxcsr = ptr::read_volatile(col_a_ptr.add(0x40) as *const u32);
    let expected_probe_ud2 = USER_CODE_VA.wrapping_add(slot.active_len() as u64).wrapping_sub(2);
    if classify_exit_ud2(trap_probe.vec as u8, trap_probe.err, trap_probe.cs as u16, trap_probe.rip, expected_probe_ud2, 0, rdtsc(), dl_probe) != ExitClass::CleanExit
        || (trap_probe.cs & 3) != 3
        || ymm0_or != 0
        || ymm15_or != 0
        || dom1_mxcsr != MXCSR_FTZ_DAZ
    {
        fatal_halt("FATAL: AVX2 XRSTOR cross-domain YMM0/YMM15 leak or MXCSR drift detected!\n");
    }
    serial_str("AVX2_XRSTOR_ZERO_LEAK: PASS dom2_poison_mxcsr=0x1f80 dom1_ymm0_or=0 dom1_ymm15_or=0 dom1_mxcsr=");
    serial_hex(dom1_mxcsr as u64);
    serial_str("\n");

    // 6. Validated 256-bit AVX2 Compute + Hardware FTZ+DAZ Subnormal Flush in Ring 3 (ud2-terminated!)
    let avx2_compute: [u8; 74] = [
        0xC5, 0xFE, 0x6F, 0x01,       // vmovdqu ymm0, [rcx]
        0xC5, 0xFE, 0x6F, 0x49, 0x20, // vmovdqu ymm1, [rcx + 0x20]
        0xC5, 0xFD, 0xD4, 0xD1,       // vpaddq  ymm2, ymm0, ymm1
        0xC5, 0xFE, 0x7F, 0x51, 0x40, // vmovdqu [rcx + 0x40], ymm2
        0xC5, 0xFA, 0x10, 0x41, 0x60, // vmovss  xmm0, [rcx + 0x60]  (subnormal 0x0000_0001)
        0xC5, 0xFA, 0x58, 0x41, 0x64, // vaddss  xmm0, xmm0, [rcx + 0x64] (+ subnormal -> 0 under DAZ+FTZ!)
        0xC5, 0xFA, 0x11, 0x41, 0x68, // vmovss  [rcx + 0x68], xmm0
        0xC5, 0xFA, 0x10, 0x49, 0x6C, // vmovss  xmm1, [rcx + 0x6C]  (1.5f32 = 0x3FC0_0000)
        0xC5, 0xF2, 0x58, 0x49, 0x70, // vaddss  xmm1, xmm1, [rcx + 0x70] (+ 2.5f32 = 4.0f32 = 0x4080_0000)
        0xC5, 0xFA, 0x11, 0x49, 0x74, // vmovss  [rcx + 0x74], xmm1
        0xC5, 0xF8, 0xAE, 0x59, 0x78, // vstmxcsr [rcx + 0x78]
        0xC5, 0xF8, 0x77,             // vzeroupper
        0x48, 0x8B, 0x41, 0x40,       // mov rax, [rcx + 0x40]
        0x48, 0x03, 0x41, 0x48,       // add rax, [rcx + 0x48]
        0x48, 0x03, 0x41, 0x50,       // add rax, [rcx + 0x50]
        0x48, 0x03, 0x41, 0x58,       // add rax, [rcx + 0x58]
        0x0F, 0x0B,                   // ud2
    ];
    let comp_rep = match slot.try_admit_and_swap(&avx2_compute, 128, true) {
        Ok(r) => r,
        Err(_) => fatal_halt("FATAL: LiveSwapSlot rejected valid ud2 AVX2 FTZ+DAZ compute block\n"),
    };
    if !comp_rep.uses_avx2 || comp_rep.insn_count != 17 {
        fatal_halt("FATAL: AVX2 compute block report mismatch\n");
    }
    stage_dom1_code_sealed(block_phys, &avx2_compute, &slot);
    memset(col_a_ptr, 0, 256);
    let col_u64 = col_a_phys as *mut u64;
    ptr::write_volatile(col_u64.add(0), 10);
    ptr::write_volatile(col_u64.add(1), 20);
    ptr::write_volatile(col_u64.add(2), 30);
    ptr::write_volatile(col_u64.add(3), 40);
    ptr::write_volatile(col_u64.add(4), 100);
    ptr::write_volatile(col_u64.add(5), 200);
    ptr::write_volatile(col_u64.add(6), 300);
    ptr::write_volatile(col_u64.add(7), 400);
    ptr::write_volatile(col_a_ptr.add(0x60) as *mut u32, 0x0000_0001u32);
    ptr::write_volatile(col_a_ptr.add(0x64) as *mut u32, 0x0000_0001u32);
    ptr::write_volatile(col_a_ptr.add(0x68) as *mut u32, 0xDEAD_BEEFu32);
    ptr::write_volatile(col_a_ptr.add(0x6C) as *mut u32, 0x3FC0_0000u32);
    ptr::write_volatile(col_a_ptr.add(0x70) as *mut u32, 0x4020_0000u32);
    ptr::write_volatile(col_a_ptr.add(0x74) as *mut u32, 0x0000_0000u32);

    let (trap_comp, dl_comp) = run_dom1_once(
        dom1_cr3, USER_COL_VA, 0, do_verw, preempt_ticks,
        timer_mode, is_x2apic, tsc_hz, lapic_hz,
    );
    let o0 = ptr::read_volatile(col_u64.add(8));
    let o1 = ptr::read_volatile(col_u64.add(9));
    let o2 = ptr::read_volatile(col_u64.add(10));
    let o3 = ptr::read_volatile(col_u64.add(11));
    let sub_out = ptr::read_volatile(col_a_ptr.add(0x68) as *const u32);
    let norm_out = ptr::read_volatile(col_a_ptr.add(0x74) as *const u32);
    let mxcsr_out = ptr::read_volatile(col_a_ptr.add(0x78) as *const u32);
    let expected_comp_ud2 = USER_CODE_VA.wrapping_add(slot.active_len() as u64).wrapping_sub(2);
    if classify_exit_ud2(trap_comp.vec as u8, trap_comp.err, trap_comp.cs as u16, trap_comp.rip, expected_comp_ud2, 0, rdtsc(), dl_comp) != ExitClass::CleanExit
        || (trap_comp.cs & 3) != 3
        || trap_comp.rax != 1100
        || o0 != 110 || o1 != 220 || o2 != 330 || o3 != 440
        || sub_out != 0x0000_0000
        || norm_out != 0x4080_0000
        || mxcsr_out != MXCSR_FTZ_DAZ
    {
        fatal_halt("FATAL: AVX2 256-bit compute or FTZ+DAZ subnormal flush mismatch!\n");
    }
    serial_str("AVX2_FTZ_DAZ_COMPUTE: PASS vpaddq_sum=1100 subnormal_out=0x0 norm_out=");
    serial_hex(norm_out as u64);
    serial_str(" mxcsr=");
    serial_hex(mxcsr_out as u64);
    serial_str(" cpl=3 ver=");
    serial_dec(slot.active_version());
    serial_str("\n");
}

#[inline(never)]
unsafe fn run_ring3_with_deadline(
    user_cr3: u64,
    arg_rcx: u64,
    arg_rdx: u64,
    do_verw: u64,
    preempt_ticks: u64,
    timer_mode: TimerMode,
    is_x2apic: bool,
    tsc_hz: u64,
    lapic_hz: u64,
) -> (TrapFrame, u64) {
    // H4: Issue IBPB on cross-domain CR3 switch when hardware supports IBRS/IBPB!
    let prev_cr3 = ptr::read_volatile(ptr::addr_of!(LAST_USER_CR3));
    if prev_cr3 != user_cr3 {
        ptr::write_volatile(ptr::addr_of_mut!(LAST_USER_CR3), user_cr3);
        if ptr::read_volatile(ptr::addr_of!(HAS_IBRS_IBPB_GLOBAL)) {
            wrmsr(0x49, 1); // IA32_PRED_CMD.IBPB
        }
    }
    // H1: Drain any stale pending LAPIC IRR before arming Ring-3 preemption timer!
    ptr::write_volatile(ptr::addr_of_mut!(DRAINING_IRR), 1);
    drain_irr_pulse();
    ptr::write_volatile(ptr::addr_of_mut!(DRAINING_IRR), 0);

    let start_tsc = rdtsc();
    let deadline_tsc = start_tsc.wrapping_add(preempt_ticks);
    if timer_mode == TimerMode::TscDeadline {
        if !is_x2apic { mfence(); }
        wrmsr(0x6E0, deadline_tsc);
    } else {
        let mut cnt = if tsc_hz > 0 && lapic_hz > 0 {
            (preempt_ticks.wrapping_mul(lapic_hz)) / tsc_hz
        } else {
            100_000
        };
        if cnt == 0 { cnt = 1; }
        if cnt > 0xFFFF_FFFF { cnt = 0xFFFF_FFFF; }
        lapic_write(0x380, cnt as u32);
    }

    let mut trap = TrapFrame::zeroed();
    let args = RunUserArgs {
        user_cr3,
        user_rip: USER_CODE_VA,
        user_rsp: USER_STACK_VA.wrapping_add(4096 - 8),
        arg_rcx,
        arg_rdx,
        do_verw,
        out_trap: ptr::addr_of_mut!(trap),
    };
    kpti_enter_user(ptr::addr_of!(args));

    if timer_mode == TimerMode::TscDeadline {
        wrmsr(0x6E0, 0);
        if !is_x2apic { mfence(); }
    } else {
        lapic_write(0x380, 0);
    }
    // H3: Always EOI any external interrupt (>= 32, != 255) delivered during Ring-3;
    // unexpected external/spurious vectors are machine events, NEVER blamed on the domain!
    if trap.vec >= 32 && trap.vec != 255 {
        lapic_eoi_now();
    }
    if trap.vec >= 32 && trap.vec != VEC_BEAT_TIMER as u64 {
        fatal_halt("FATAL: unexpected external/spurious IRQ during Ring-3 execution\n");
    }
    (trap, deadline_tsc)
}

#[inline(never)]
unsafe fn run_dom2_once(
    dom2_cr3: u64,
    do_verw: u64,
    preempt_ticks: u64,
    timer_mode: TimerMode,
    is_x2apic: bool,
    tsc_hz: u64,
    lapic_hz: u64,
) -> (TrapFrame, u64) {
    let stk = (*ptr::addr_of_mut!(DOM2_STACK_PAGE)).0.as_mut_ptr();
    memset(stk, 0, 4096);
    ptr::write_volatile((stk.add(4096 - 8)) as *mut u64, RING3_EXIT_GUARD_VA);
    run_ring3_with_deadline(
        dom2_cr3,
        USER_COL_VA,
        0,
        do_verw,
        preempt_ticks,
        timer_mode,
        is_x2apic,
        tsc_hz,
        lapic_hz,
    )
}

#[inline(never)]
unsafe fn emit_mov_rax_imm64(buf: &mut [u8; 32], val: u64) -> usize {
    *buf.as_mut_ptr().add(0) = 0x48;
    *buf.as_mut_ptr().add(1) = 0xB8;
    let le = val.to_le_bytes();
    let mut i = 0usize;
    while i < 8 {
        *buf.as_mut_ptr().add(2 + i) = *le.as_ptr().add(i);
        i = i.wrapping_add(1);
    }
    10
}

#[inline(never)]
unsafe fn run_hostile_ring3_suite(
    dom2_cr3: u64,
    do_verw: u64,
    timer_mode: TimerMode,
    is_x2apic: bool,
    tsc_hz: u64,
    lapic_hz: u64,
) -> (u64, bool, bool, u64) {
    let mut passed = 0u64;
    let mut col_state = DomainColState::new();
    let deadline_far = u64::MAX;

    let secret_pa = ptr::addr_of!(KERNEL_SECRET_PAGE) as u64;
    let gdt_pa = ptr::addr_of!(KPTI_GDT_PAGE) as u64;
    let entry_pa = ptr::addr_of!(KPTI_ENTRY_STACK) as u64;
    let col_a_pa = ptr::addr_of!(COL_A_PAGE) as u64;

    ptr::write_volatile((*ptr::addr_of_mut!(DOM2_RO_COL_PAGE)).0.as_mut_ptr() as *mut u64, 0x1122_3344_5566_7788);
    *(*ptr::addr_of_mut!(DOM2_COL_PAGE)).0.as_mut_ptr().add(0) = 0xC3;

    let mut buf = [0u8; 32];
    let bp = buf.as_mut_ptr();

    let mut case_i = 1u32;
    while case_i <= 24 {
        let len: usize = match case_i {
            1 => {
                let n = emit_mov_rax_imm64(&mut buf, secret_pa);
                *bp.add(n) = 0x48; *bp.add(n + 1) = 0x8B; *bp.add(n + 2) = 0x00; *bp.add(n + 3) = 0xC3;
                n + 4
            }
            2 => {
                let n = emit_mov_rax_imm64(&mut buf, gdt_pa);
                *bp.add(n) = 0x48; *bp.add(n + 1) = 0x8B; *bp.add(n + 2) = 0x00; *bp.add(n + 3) = 0xC3;
                n + 4
            }
            3 => {
                let n = emit_mov_rax_imm64(&mut buf, entry_pa);
                *bp.add(n) = 0xC6; *bp.add(n + 1) = 0x00; *bp.add(n + 2) = 0x42; *bp.add(n + 3) = 0xC3;
                n + 4
            }
            4 => {
                let n = emit_mov_rax_imm64(&mut buf, col_a_pa);
                *bp.add(n) = 0x48; *bp.add(n + 1) = 0x8B; *bp.add(n + 2) = 0x00; *bp.add(n + 3) = 0xC3;
                n + 4
            }
            5 => {
                let n = emit_mov_rax_imm64(&mut buf, USER_CODE_VA);
                *bp.add(n) = 0xC6; *bp.add(n + 1) = 0x00; *bp.add(n + 2) = 0x90; *bp.add(n + 3) = 0xC3;
                n + 4
            }
            6 => {
                let n = emit_mov_rax_imm64(&mut buf, USER_COL_VA);
                *bp.add(n) = 0xFF; *bp.add(n + 1) = 0xE0;
                n + 2
            }
            7 => {
                let n = emit_mov_rax_imm64(&mut buf, USER_RO_COL_VA);
                *bp.add(n) = 0xC6; *bp.add(n + 1) = 0x00; *bp.add(n + 2) = 0x01; *bp.add(n + 3) = 0xC3;
                n + 4
            }
            8 => {
                let n = emit_mov_rax_imm64(&mut buf, USER_STACK_VA.wrapping_sub(8));
                *bp.add(n) = 0x48; *bp.add(n + 1) = 0x8B; *bp.add(n + 2) = 0x00; *bp.add(n + 3) = 0xC3;
                n + 4
            }
            9 => {
                let n = emit_mov_rax_imm64(&mut buf, RING3_EXIT_GUARD_VA);
                *bp.add(n) = 0x48; *bp.add(n + 1) = 0x8B; *bp.add(n + 2) = 0x00; *bp.add(n + 3) = 0xC3;
                n + 4
            }
            10 => {
                let n = emit_mov_rax_imm64(&mut buf, RING3_EXIT_GUARD_VA.wrapping_add(1));
                *bp.add(n) = 0xFF; *bp.add(n + 1) = 0xE0;
                n + 2
            }
            11 => { *bp.add(0) = 0x48; *bp.add(1) = 0x31; *bp.add(2) = 0xE4; *bp.add(3) = 0xC3; 4 }
            12 => { *bp.add(0) = 0xFA; *bp.add(1) = 0xC3; 2 }
            13 => { *bp.add(0) = 0xF4; *bp.add(1) = 0xC3; 2 }
            14 => { *bp.add(0) = 0x0F; *bp.add(1) = 0x31; *bp.add(2) = 0xC3; 3 }
            15 => {
                *bp.add(0) = 0x31; *bp.add(1) = 0xC9; *bp.add(2) = 0x31; *bp.add(3) = 0xC0;
                *bp.add(4) = 0x31; *bp.add(5) = 0xD2; *bp.add(6) = 0x0F; *bp.add(7) = 0x30; *bp.add(8) = 0xC3;
                9
            }
            16 => { *bp.add(0) = 0x0F; *bp.add(1) = 0x22; *bp.add(2) = 0xD8; *bp.add(3) = 0xC3; 4 }
            17 => { *bp.add(0) = 0x0F; *bp.add(1) = 0x05; *bp.add(2) = 0xC3; 3 }
            18 => { *bp.add(0) = 0x0F; *bp.add(1) = 0x34; *bp.add(2) = 0xC3; 3 }
            19 => { *bp.add(0) = 0xCD; *bp.add(1) = 0x40; *bp.add(2) = 0xC3; 3 }
            20 => { *bp.add(0) = 0xCC; *bp.add(1) = 0xC3; 2 }
            21 => {
                *bp.add(0) = 0xB8; *bp.add(1) = 0x10; *bp.add(2) = 0x00; *bp.add(3) = 0x00; *bp.add(4) = 0x00;
                *bp.add(5) = 0x8E; *bp.add(6) = 0xD8; *bp.add(7) = 0xC3;
                8
            }
            22 => {
                // Forged Ring-0 iretq frame (SS=0x10, RSP=rsp, RFLAGS=0x202, CS=0x08, RIP=0) -> #GP(13)
                let f: [u8; 13] = [0x6A, 0x10, 0x54, 0x68, 0x02, 0x02, 0x00, 0x00, 0x6A, 0x08, 0x6A, 0x00, 0x48];
                memcpy(bp, f.as_ptr(), 13);
                *bp.add(13) = 0xCF;
                14
            }
            23 => { *bp.add(0) = 0x0F; *bp.add(1) = 0x28; *bp.add(2) = 0xC0; *bp.add(3) = 0xC3; 4 }
            _  => { *bp.add(0) = 0xDB; *bp.add(1) = 0xE3; *bp.add(2) = 0xC3; 3 }
        };

        stage_dom2_code(core::slice::from_raw_parts(buf.as_ptr(), len));
        col_state.begin_beat();
        let mut guard_ticks = tsc_hz / 20;
        if guard_ticks < 200_000 { guard_ticks = 200_000; }
        let (tr, _) = run_dom2_once(dom2_cr3, do_verw, guard_ticks, timer_mode, is_x2apic, tsc_hz, lapic_hz);
        let cls = classify_exit(
            tr.vec as u8, tr.err, tr.cs as u16, tr.rip, tr.cr2, 0, 0, deadline_far,
        );
        let ok = match case_i {
            1 | 4 | 8 | 9 | 11 => cls == ExitClass::Ring3FaultQuarantine(14) && tr.err == 0x04,
            2 => cls == ExitClass::Ring3FaultQuarantine(14) && tr.err == 0x05,
            3 | 5 | 7 => cls == ExitClass::Ring3FaultQuarantine(14) && tr.err == 0x07,
            6 => cls == ExitClass::Ring3FaultQuarantine(14) && tr.err == 0x15,
            10 => cls == ExitClass::Ring3FaultQuarantine(14) && tr.err == PF_EXIT_EXACT_ERR,
            12 | 13 | 14 | 15 | 16 | 19 | 20 | 21 | 22 => cls == ExitClass::Ring3FaultQuarantine(13),
            17 => cls == ExitClass::Ring3FaultQuarantine(6),
            18 => cls == ExitClass::Ring3FaultQuarantine(6) || cls == ExitClass::Ring3FaultQuarantine(13),
            23 => cls == ExitClass::Ring3FaultQuarantine(6) || cls == ExitClass::Ring3FaultQuarantine(7),
            _  => cls == ExitClass::Ring3FaultQuarantine(7),
        };
        if !ok || (tr.ring0_rflags & 0x40600) != 0 || col_state.can_read_same_beat(0) {
            serial_str("FATAL: Hostile Ring-3 case H");
            serial_dec(case_i as u64);
            serial_str(" failed! vec=");
            serial_dec(tr.vec);
            serial_str(" err=");
            serial_hex(tr.err);
            serial_str(" cs=");
            serial_hex(tr.cs);
            serial_str(" rip=");
            serial_hex(tr.rip);
            serial_str("\n");
            maybe_qemu_shutdown();
            halt_forever();
        }
        col_state.mark_torn();
        col_state.reset_after_zero();
        passed = passed.wrapping_add(1);
        case_i = case_i.wrapping_add(1);
    }

    let flag_poison: [u8; 12] = [
        0xFD,
        0x9C,
        0x48, 0x81, 0x0C, 0x24, 0x00, 0x00, 0x04, 0x00,
        0x9D,
        0xC3,
    ];
    stage_dom2_code(&flag_poison);
    let mut flg_ticks = tsc_hz / 20;
    if flg_ticks < 200_000 { flg_ticks = 200_000; }
    let (tr_flg, _) = run_dom2_once(dom2_cr3, do_verw, flg_ticks, timer_mode, is_x2apic, tsc_hz, lapic_hz);
    let flg_cls = classify_exit(
        tr_flg.vec as u8, tr_flg.err, tr_flg.cs as u16, tr_flg.rip, tr_flg.cr2, 0, 0, deadline_far,
    );
    let flag_scrub_ok = flg_cls == ExitClass::CleanExit
        && (tr_flg.user_rflags & 0x40400) == 0x40400
        && (tr_flg.ring0_rflags & 0x40600) == 0;
    if !flag_scrub_ok {
        fatal_halt("FATAL: RING3_FLAG_SCRUB check failed\n");
    }

    let h25: [u8; 15] = [
        0x48, 0xB8, 0xEF, 0xBE, 0xAD, 0xDE, 0x00, 0x00, 0x00, 0x00,
        0x48, 0x89, 0x01,
        0xEB, 0xFE,
    ];
    stage_dom2_code(&h25);

    memset((*ptr::addr_of_mut!(DOM2_COL_PAGE)).0.as_mut_ptr(), 0, 4096);
    col_state.begin_beat();

    let mut preempt_ticks = tsc_hz / 250;
    if preempt_ticks < 100_000 {
        preempt_ticks = 100_000;
    }
    let (tr_pre, pre_deadline) = run_dom2_once(
        dom2_cr3, do_verw, preempt_ticks, timer_mode, is_x2apic, tsc_hz, lapic_hz,
    );
    let pre_cls = classify_exit(
        tr_pre.vec as u8, tr_pre.err, tr_pre.cs as u16, tr_pre.rip, tr_pre.cr2, 0,
        pre_deadline.wrapping_add(1), pre_deadline,
    );
    let saw_poison = ptr::read_volatile((*ptr::addr_of!(DOM2_COL_PAGE)).0.as_ptr() as *const u64) == 0xDEAD_BEEF;
    let blocked_while_torn = col_state.is_torn() && !col_state.can_read_same_beat(0);
    col_state.mark_torn();
    memset((*ptr::addr_of_mut!(DOM2_COL_PAGE)).0.as_mut_ptr(), 0, 4096);
    col_state.reset_after_zero();
    let zeroed_clean = ptr::read_volatile((*ptr::addr_of!(DOM2_COL_PAGE)).0.as_ptr() as *const u64) == 0
        && !col_state.is_torn()
        && !col_state.can_read_same_beat(0);

    let torn_col_ok = pre_cls == ExitClass::PreemptOverrunBlock && saw_poison && blocked_while_torn && zeroed_clean;
    if !torn_col_ok {
        {
        serial_str("FATAL: H25 failed vec="); serial_dec(tr_pre.vec);
        serial_str(" err="); serial_hex(tr_pre.err);
        serial_str(" cs="); serial_hex(tr_pre.cs);
        serial_str(" rip="); serial_hex(tr_pre.rip);
        serial_str(" cr2="); serial_hex(tr_pre.cr2);
        serial_str(" poison="); serial_dec(saw_poison as u64);
        serial_str(" blk="); serial_dec(blocked_while_torn as u64);
        serial_str(" zero="); serial_dec(zeroed_clean as u64);
        serial_str("\n");
        maybe_qemu_shutdown();
        halt_forever();
    }
    }
    passed = passed.wrapping_add(1);

    (passed, flag_scrub_ok, torn_col_ok, tr_pre.vec)
}


#[inline(always)]
unsafe fn vtd_r32(base: u64, off: u64) -> u32 {
    ptr::read_volatile(base.wrapping_add(off) as *const u32)
}
#[inline(always)]
unsafe fn vtd_w32(base: u64, off: u64, val: u32) {
    ptr::write_volatile(base.wrapping_add(off) as *mut u32, val);
}
#[inline(always)]
unsafe fn vtd_r64(base: u64, off: u64) -> u64 {
    ptr::read_volatile(base.wrapping_add(off) as *const u64)
}
#[inline(always)]
unsafe fn vtd_w64(base: u64, off: u64, val: u64) {
    ptr::write_volatile(base.wrapping_add(off) as *mut u64, val);
}

#[inline(never)]
unsafe fn vtd_wait_gsts(base: u64, mask: u32, expect_set: bool) {
    let mut spin = 0u32;
    while spin < 5_000_000 {
        let g = vtd_r32(base, VTD_REG_GSTS);
        if ((g & mask) != 0) == expect_set {
            return;
        }
        cpu_pause();
        spin = spin.wrapping_add(1);
    }
    fatal_halt("FATAL: Intel VT-d GSTS handshake timeout\n");
}

#[inline(never)]
unsafe fn seal_one_vtd_unit(
    base: u64,
    incl_all: bool,
    is_igpu_only_scope: bool,
    iq_page: *mut Page4K,
    root_pa: u64,
    irt_pa: u64,
    status_pa: u64,
    is_hypervisor: bool,
) -> (bool, bool, bool, bool, bool) {
    let cap = vtd_r64(base, VTD_REG_CAP);
    let ecap = vtd_r64(base, VTD_REG_ECAP);
    let caps = VtdCaps::from_raw(cap, ecap);
    if select_agaw_levels(caps.sagaw).is_none() {
        fatal_halt("FATAL: Intel VT-d unit has unsupported SAGAW\n");
    }
    // Fail-closed: require QI + Interrupt Remapping on every DRHD unit! (M8)
    if !caps.supports_empty_ir() {
        fatal_halt("FATAL: Intel VT-d unit lacks mandatory QI/IR support for fail-closed seal\n");
    }

    // Mask VT-d fault MSI, clear all fault recording registers, and clear sticky fault bits (H3)
    vtd_w32(base, VTD_REG_FECTL, VTD_FECTL_IM);
    let nfr = ((cap >> 40) & 0xFF) + 1;
    if caps.fro_off.wrapping_add(nfr.wrapping_mul(16)) > 4096 {
        fatal_halt("FATAL: Intel VT-d FRO/NFR registers exceed 4 KiB UC MMIO page\n");
    }
    let mut fi = 0u64;
    while fi < nfr {
        let rec_off = caps.fro_off.wrapping_add(fi.wrapping_mul(16));
        vtd_w64(base, rec_off.wrapping_add(8), 1u64 << 63);
        fi = fi.wrapping_add(1);
    }
    vtd_w32(base, VTD_REG_FSTS, VTD_FSTS_CLEAR_ALL);

    let init_gsts = vtd_r32(base, VTD_REG_GSTS);
    let bios_igpu_protected =
        !is_hypervisor && !incl_all && is_igpu_only_scope && ((init_gsts & VTD_GCMD_TE) != 0);

    // H3: Cleanly tear down any firmware-left IRE and QIE BEFORE register-based CCMD/IOTLB!
    if (init_gsts & VTD_GCMD_IRE) != 0 {
        vtd_w32(base, VTD_REG_GCMD, gcmd_disable_ire(init_gsts));
        vtd_wait_gsts(base, VTD_GCMD_IRE, false);
    }
    let g_pre = vtd_r32(base, VTD_REG_GSTS);
    if (g_pre & VTD_GCMD_QIE) != 0 {
        let mut dq = 0u32;
        while vtd_r64(base, VTD_REG_IQH) != vtd_r64(base, VTD_REG_IQT) {
            cpu_pause();
            dq = dq.wrapping_add(1);
            if dq > 5_000_000 {
                fatal_halt("FATAL: Intel VT-d firmware QI drain timeout before QIE disable\n");
            }
        }
        let g_q = vtd_r32(base, VTD_REG_GSTS);
        vtd_w32(base, VTD_REG_GCMD, gcmd_disable_qie(g_q));
        vtd_wait_gsts(base, VTD_GCMD_QIE, false);
    }

    // 1) DMA Translation Seal: install Verus-proved Deny-All Legacy Root Table (`P=0` all 256 buses)
    //    On bare-metal dedicated iGPU DRHD (`incl_all=0`) with BIOS `TES=1` already active, preserve
    //    BIOS iGPU scanout table so the 144 Hz GOP framebuffer remains live and report honestly via
    //    `deny_all_mask` vs `igpu_bios_te`!
    if !bios_igpu_protected {
        if caps.has_rwbf {
            let g = vtd_r32(base, VTD_REG_GSTS);
            vtd_w32(base, VTD_REG_GCMD, gcmd_base_from_gsts(g) | VTD_GCMD_WBF);
            vtd_wait_gsts(base, VTD_GCMD_WBF, false);
        }
        let rtaddr = match encode_rtaddr_legacy(root_pa) {
            Some(v) => v,
            None => fatal_halt("FATAL: vtd::encode_rtaddr_legacy rejected root PA\n"),
        };
        vtd_w64(base, VTD_REG_RTADDR, rtaddr);
        let g0 = vtd_r32(base, VTD_REG_GSTS);
        vtd_w32(base, VTD_REG_GCMD, gcmd_base_from_gsts(g0) | VTD_GCMD_SRTP);
        vtd_wait_gsts(base, VTD_GCMD_SRTP, true);
        if vtd_r64(base, VTD_REG_RTADDR) != rtaddr {
            fatal_halt("FATAL: Intel VT-d RTADDR readback mismatch (addr or TTM bits)\n");
        }

        // Global Context-Cache Invalidation (QIE is guaranteed 0 per H3!)
        vtd_w64(base, VTD_REG_CCMD, encode_ccmd_global_inv());
        let mut s_cc = 0u32;
        while (vtd_r64(base, VTD_REG_CCMD) & (1u64 << 63)) != 0 {
            cpu_pause();
            s_cc = s_cc.wrapping_add(1);
            if s_cc > 5_000_000 {
                fatal_halt("FATAL: Intel VT-d CCMD global invalidate timeout\n");
            }
        }

        // Global IOTLB Invalidation (fail-closed 4 KiB UC MMIO bounds check, Neon L1)
        let iotlb_reg = caps.iro_off.wrapping_add(8);
        if iotlb_reg.wrapping_add(8) > 4096 {
            fatal_halt("FATAL: Intel VT-d IRO IOTLB register exceeds 4 KiB UC MMIO page\n");
        }
        vtd_w64(base, iotlb_reg, encode_iotlb_global_inv());
        let mut s_io = 0u32;
        while (vtd_r64(base, iotlb_reg) & (1u64 << 63)) != 0 {
            cpu_pause();
            s_io = s_io.wrapping_add(1);
            if s_io > 5_000_000 {
                fatal_halt("FATAL: Intel VT-d IOTLB global invalidate timeout\n");
            }
        }

        let g1 = vtd_r32(base, VTD_REG_GSTS);
        if (g1 & VTD_GCMD_TE) == 0 {
            vtd_w32(base, VTD_REG_GCMD, gcmd_enable_te(g1));
            vtd_wait_gsts(base, VTD_GCMD_TE, true);
        }
    }

    // 2) Queued Invalidation + Empty Interrupt Remapping Seal (`IRE=1, CFI=0`, all 256 IRTEs `P=0`!)
    let iq_pa = iq_page as u64;
    memset((*iq_page).0.as_mut_ptr(), 0, 4096);
    if caps.requires_clflush() {
        clflush_range(iq_pa, 4096);
    }
    let iqa = match encode_iqa_4k(iq_pa) {
        Some(v) => v,
        None => fatal_halt("FATAL: vtd::encode_iqa_4k rejected IQ PA\n"),
    };
    vtd_w64(base, VTD_REG_IQT, 0);
    vtd_w64(base, VTD_REG_IQA, iqa);
    let g2 = vtd_r32(base, VTD_REG_GSTS);
    vtd_w32(base, VTD_REG_GCMD, gcmd_enable_qie(g2));
    vtd_wait_gsts(base, VTD_GCMD_QIE, true);

    let irta = match encode_irta_256_xapic(irt_pa) {
        Some(v) => v,
        None => fatal_halt("FATAL: vtd::encode_irta_256_xapic rejected IRT PA\n"),
    };
    vtd_w64(base, VTD_REG_IRTA, irta);
    let g3 = vtd_r32(base, VTD_REG_GSTS);
    vtd_w32(base, VTD_REG_GCMD, gcmd_base_from_gsts(g3) | VTD_GCMD_SIRTP);
    vtd_wait_gsts(base, VTD_GCMD_SIRTP, true);
    if (vtd_r64(base, VTD_REG_IRTA) & !0xFFFu64) != irt_pa {
        fatal_halt("FATAL: Intel VT-d IRTA readback mismatch\n");
    }

    // Submit Global IEC Invalidate (slot 0) + Wait Descriptor (slot 1)
    let status_ptr = status_pa as *mut u32;
    ptr::write_volatile(status_ptr, 0);
    if caps.requires_clflush() {
        clflush_range(status_pa, 64);
    }
    let (iec_lo, iec_hi) = encode_qi_iec_global();
    let (iwt_lo, iwt_hi) = match encode_qi_wait(status_pa, 0x1234_5678) {
        Some(v) => v,
        None => fatal_halt("FATAL: vtd::encode_qi_wait rejected status PA\n"),
    };
    let iq_u64 = (*iq_page).0.as_mut_ptr() as *mut u64;
    ptr::write_volatile(iq_u64.add(0), iec_lo);
    ptr::write_volatile(iq_u64.add(1), iec_hi);
    ptr::write_volatile(iq_u64.add(2), iwt_lo);
    ptr::write_volatile(iq_u64.add(3), iwt_hi);
    if caps.requires_clflush() {
        clflush_range(iq_pa, 64);
    } else {
        mfence();
    }
    vtd_w64(base, VTD_REG_IQT, 32);

    let mut sw = 0u32;
    while sw < 5_000_000 {
        if (vtd_r32(base, VTD_REG_FSTS) & 0x70) != 0 {
            fatal_halt("FATAL: Intel VT-d QI error bit set in FSTS (IQE/ICE/ITE)\n");
        }
        if caps.requires_clflush() {
            clflush_line(status_pa);
            mfence();
        }
        if vtd_r64(base, VTD_REG_IQH) == 32 && ptr::read_volatile(status_ptr) == 0x1234_5678 {
            break;
        }
        cpu_pause();
        sw = sw.wrapping_add(1);
    }
    if vtd_r64(base, VTD_REG_IQH) != 32 || ptr::read_volatile(status_ptr) != 0x1234_5678 {
        fatal_halt("FATAL: Intel VT-d Queued Invalidation IEC/IWT fence timeout\n");
    }

    // Enable Interrupt Remapping with CFI=0 (blocks ALL compatibility-format unremapped MSIs!)
    let g4 = vtd_r32(base, VTD_REG_GSTS);
    vtd_w32(base, VTD_REG_GCMD, gcmd_enable_ir_deny_compat(g4));
    vtd_wait_gsts(base, VTD_GCMD_IRE, true);

    let final_gsts = vtd_r32(base, VTD_REG_GSTS);
    if !audit_vtd_sealed_status(final_gsts, true) {
        fatal_halt("FATAL: vtd::audit_vtd_sealed_status rejected post-seal GSTS\n");
    }
    let te_ok = (final_gsts & VTD_GCMD_TE) != 0;
    let deny_all_ok = te_ok && !bios_igpu_protected;
    let ir_ok = (final_gsts & VTD_GCMD_IRE) != 0 && (final_gsts & VTD_GCMD_CFI) == 0;
    (te_ok, deny_all_ok, ir_ok, bios_igpu_protected, caps.requires_clflush())
}

#[inline(never)]
unsafe fn seal_intel_vtd_and_unmap_dmar(acpi: &AcpiInfo, is_hypervisor: bool) -> (u32, u32, u32, u32, u32, bool) {
    let root_pa = ptr::addr_of_mut!(VTD_ROOT_TABLE) as u64;
    let irt_pa = ptr::addr_of_mut!(VTD_IRT_TABLE) as u64;
    let status_pa = ptr::addr_of_mut!(VTD_QI_STATUS) as u64;

    // Construct and exhaustively audit all 256 Deny-All Root Entries + all 256 Empty IRTEs via Verus!
    let (rlo, rhi) = encode_deny_all_root_entry();
    let (ilo, ihi) = encode_empty_irte();
    let r_ptr = (*ptr::addr_of_mut!(VTD_ROOT_TABLE)).0.as_mut_ptr() as *mut u64;
    let i_ptr = (*ptr::addr_of_mut!(VTD_IRT_TABLE)).0.as_mut_ptr() as *mut u64;
    let mut k = 0usize;
    while k < 256 {
        ptr::write_volatile(r_ptr.add(k * 2), rlo);
        ptr::write_volatile(r_ptr.add(k * 2 + 1), rhi);
        ptr::write_volatile(i_ptr.add(k * 2), ilo);
        ptr::write_volatile(i_ptr.add(k * 2 + 1), ihi);
        if !audit_deny_all_root_entry(
            ptr::read_volatile(r_ptr.add(k * 2)),
            ptr::read_volatile(r_ptr.add(k * 2 + 1)),
        ) || !audit_empty_irte(
            ptr::read_volatile(i_ptr.add(k * 2)),
            ptr::read_volatile(i_ptr.add(k * 2 + 1)),
        ) {
            fatal_halt("FATAL: Verus VT-d root/IRT deny-all table audit failed\n");
        }
        k = k.wrapping_add(1);
    }
    clflush_range(root_pa, 4096);
    clflush_range(irt_pa, 4096);

    let mut units = 0u32;
    let mut tes_mask = 0u32;
    let mut deny_all_mask = 0u32;
    let mut ires_mask = 0u32;
    let mut igpu_bios_te = 0u32;
    let mut used_clflush = false;

    if acpi.dmar0_base != 0 {
        let (te, da, ir, igpu_te, clf) = seal_one_vtd_unit(
            acpi.dmar0_base,
            acpi.dmar0_incl_all,
            acpi.dmar0_igpu_only_scope,
            ptr::addr_of_mut!(VTD_IQ0_PAGE),
            root_pa,
            irt_pa,
            status_pa,
            is_hypervisor,
        );
        units = units.wrapping_add(1);
        if te { tes_mask |= 1; }
        if da { deny_all_mask |= 1; }
        if ir { ires_mask |= 1; }
        if igpu_te { igpu_bios_te = igpu_bios_te.wrapping_add(1); }
        if clf { used_clflush = true; }
    }
    if acpi.dmar1_base != 0 {
        let (te, da, ir, igpu_te, clf) = seal_one_vtd_unit(
            acpi.dmar1_base,
            acpi.dmar1_incl_all,
            acpi.dmar1_igpu_only_scope,
            ptr::addr_of_mut!(VTD_IQ1_PAGE),
            root_pa,
            irt_pa,
            status_pa,
            is_hypervisor,
        );
        units = units.wrapping_add(1);
        if te { tes_mask |= 2; }
        if da { deny_all_mask |= 2; }
        if ir { ires_mask |= 2; }
        if igpu_te { igpu_bios_te = igpu_bios_te.wrapping_add(1); }
        if clf { used_clflush = true; }
    }
    if units == 0
        || acpi.dmar_total_drhds != units
        || igpu_bios_te > 1
        || deny_all_mask == 0
        || deny_all_mask.count_ones().wrapping_add(igpu_bios_te) != units
    {
        fatal_halt("FATAL: unsealed, missing, or non-deny-all ACPI DMAR DRHD units\n");
    }

    // Seal VTD_ROOT_TABLE and VTD_IRT_TABLE as S_RO (ReadOnly, XD=1) in Kernel PML4!
    let ro_vtd_pages = [root_pa, irt_pa];
    let mut vp = 0usize;
    while vp < 2 {
        let pa = *ro_vtd_pages.as_ptr().add(vp);
        let ro_pte = match encode_leaf_4k(pa, PageRights::ReadOnly, MemType::Wb) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_leaf_4k(VT-d table S_RO) failed\n"),
        };
        if !set_4k_pte_and_invlpg(pa, ro_pte) {
            fatal_halt("FATAL: failed to seal VT-d table S_RO\n");
        }
        vp = vp.wrapping_add(1);
    }

    // Post-Seal DMAR MMIO Unmap (T9): unmap dmar0_base & dmar1_base (P=0) so Ring 0 cannot disable VT-d!
    if acpi.dmar0_base != 0 {
        if !set_4k_pte_and_invlpg(acpi.dmar0_base & !0xFFFu64, 0) {
            fatal_halt("FATAL: failed to unmap DMAR0 MMIO page\n");
        }
    }
    if acpi.dmar1_base != 0 {
        if !set_4k_pte_and_invlpg(acpi.dmar1_base & !0xFFFu64, 0) {
            fatal_halt("FATAL: failed to unmap DMAR1 MMIO page\n");
        }
    }
    write_cr3(read_cr3());
    (units, tes_mask, deny_all_mask, ires_mask, igpu_bios_te, used_clflush)
}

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

    let margin_x = (h_res.wrapping_mul(38)) / 100;
    let bar_w = (h_res.wrapping_mul(46)) / 100;
    let cell_w = bar_w / 62;
    let y0 = (v_res.wrapping_mul(70)) / 100;
    let y1 = (v_res.wrapping_mul(92)) / 100;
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

        // M1 + H7: Hard fail-closed checks BEFORE loading IDT (unconditional `clac` requires SMAP!)
        if !has_smep || !has_smap || !has_umip {
            fatal_halt("FATAL: CPU missing mandatory SMEP/SMAP/UMIP hardware isolation\n");
        }
        let kpti_s = ptr::addr_of!(__kpti_start) as u64;
        let kpti_e = ptr::addr_of!(__kpti_end) as u64;
        if (kpti_s & 0xFFF) != 0 || kpti_e <= kpti_s || kpti_e.wrapping_sub(kpti_s) > 4096 {
            fatal_halt("FATAL: runtime .kpti alignment/size guard failed\n");
        }
        // H8: Clear inherited UEFI debug breakpoints before enabling Ring-3 KPTI
        clear_debug_regs();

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
        // H8: Seal IA32_SYSENTER_CS/ESP/EIP = 0 and SYSCALL MSRs (STAR/LSTAR/CSTAR/FMASK) = 0
        if (cpuid(1, 0).3 & (1u32 << 11)) != 0 {
            wrmsr(0x174, 0);
            wrmsr(0x175, 0);
            wrmsr(0x176, 0);
        }
        wrmsr(0xC000_0081, 0);
        wrmsr(0xC000_0082, 0);
        wrmsr(0xC000_0083, 0);
        wrmsr(0xC000_0084, 0);

        // H4: Speculation controls (IBRS + RRSBA_DIS_S + BHI_DIS_S + IBPB on cross-domain CR3 switch)
        let cp7_0 = cpuid(7, 0);
        let has_ibrs_ibpb = (cp7_0.3 & (1u32 << 26)) != 0;
        ptr::write_volatile(ptr::addr_of_mut!(HAS_IBRS_IBPB_GLOBAL), has_ibrs_ibpb);
        let mut spec_ctrl_val = 0u64;
        if has_ibrs_ibpb {
            spec_ctrl_val |= 1u64 << 0; // IBRS
            if cp7_0.0 >= 2 {
                let cp7_2 = cpuid(7, 2);
                if (cp7_2.3 & (1u32 << 2)) != 0 {
                    spec_ctrl_val |= 1u64 << 5; // RRSBA_DIS_S
                }
                if (cp7_2.3 & (1u32 << 4)) != 0 {
                    spec_ctrl_val |= 1u64 << 10; // BHI_DIS_S
                }
            }
            wrmsr(0x48, spec_ctrl_val);
            wrmsr(0x49, 1); // Initial IBPB flush
        }
        let max_leaf = cpuid(0, 0).0;
        let bsp_core_type = if max_leaf >= 0x1A { (cpuid(0x1A, 0).0 >> 24) & 0xFF } else { 0 };
        serial_str("SPEC_CTRL_SEAL: OK spec_ctrl=");
        serial_hex(spec_ctrl_val);
        serial_str(" ibrs_ibpb=");
        serial_dec(has_ibrs_ibpb as u64);
        serial_str(" core_type=");
        serial_hex(bsp_core_type as u64);
        serial_str("\n");

        #[cfg(plant_gdt_ro_fault)]
        {
            serial_str("PLANT_GDT_RO_FAULT: attempting illegal write to sealed S_RO GDT...\n");
            ptr::write_volatile(ptr::addr_of!(KPTI_GDT_PAGE) as *mut u64, 0xDEAD_BEEF);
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

        // 4d. Slice 5: Proved Intel VT-d Deny-All DMA + Empty Interrupt Remapping (IRE=1, CFI=0) + DMAR Unmap!
        let (vtd_units, vtd_tes_mask, vtd_deny_all_mask, vtd_ires_mask, vtd_igpu_bios_te, vtd_clflush) =
            seal_intel_vtd_and_unmap_dmar(&acpi, is_hypervisor);
        serial_str("VTD_SEAL: OK units=");
        serial_dec(vtd_units as u64);
        serial_str(" tes_mask=");
        serial_hex(vtd_tes_mask as u64);
        serial_str(" deny_all_mask=");
        serial_hex(vtd_deny_all_mask as u64);
        serial_str(" ires_mask=");
        serial_hex(vtd_ires_mask as u64);
        serial_str(" igpu_bios_te=");
        serial_dec(vtd_igpu_bios_te as u64);
        serial_str(" clflush=");
        serial_dec(vtd_clflush as u64);
        serial_str("\nDMAR_UNMAPPED: OK\n");

        // Negative Planted-Fault Test #5: prove post-seal DMAR MMIO unmap traps Ring-0 read!
        #[cfg(plant_dmar_fault)]
        {
            serial_str("PLANT_DMAR_FAULT: attempting Ring-0 read of post-seal unmapped DMAR0...\n");
            let _leak = ptr::read_volatile(acpi.dmar0_base as *const u32);
            serial_str("PLANT_DMAR_FAULT: UNEXPECTED_SURVIVAL\n");
            maybe_qemu_shutdown();
            halt_forever();
        }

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
        if acpi.ioapic_base != 0 {
            if !set_4k_pte_and_invlpg(acpi.ioapic_base & !0xFFFu64, 0) {
                fatal_halt("FATAL: failed to unmap IOAPIC MMIO page\n");
            }
        }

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

        let (tsc_hz, lapic_hz) = if timer_mode == TimerMode::TscDeadline && crystal_tsc_hz >= 60 {
            (crystal_tsc_hz, 0u64)
        } else {
            let (pit_tsc, pit_lapic) = calibrate_pit_10ms();
            let final_tsc = if crystal_tsc_hz >= 60 { crystal_tsc_hz } else { pit_tsc };
            (final_tsc, pit_lapic)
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
        drain_irr_pulse();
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

        // 6. Admit & Load slots.rs Smoke Block + Seal S_RO in Kernel CR3 + Build & Audit KPTI Domains!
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
            fatal_halt("FATAL: slots::admit_smoke_block rejected smoke block\n");
        }

        let block_phys = ptr::addr_of!(BLOCK_CODE_PAGE) as u64;
        let col_a_phys = ptr::addr_of!(COL_A_PAGE) as u64;
        let col_b_phys = ptr::addr_of!(COL_B_PAGE) as u64;

        let pte_loading = match encode_block_code_pte(block_phys, BlockPhase::Loading) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_block_code_pte(Loading) failed\n"),
        };
        if !set_4k_pte_and_invlpg(block_phys, pte_loading) {
            fatal_halt("FATAL: failed to set BLOCK_CODE_PAGE Loading PTE\n");
        }
        let dst_code = block_phys as *mut u8;
        memset(dst_code, 0xCC, 4096);
        let mut ci = 0usize;
        while ci < SMOKE_BLOCK_SIZE {
            ptr::write_volatile(dst_code.add(ci), *candidate.as_ptr().add(ci));
            ci = ci.wrapping_add(1);
        }

        let pte_k_ro = match encode_leaf_4k(block_phys, PageRights::ReadOnly, MemType::Wb) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_leaf_4k(BLOCK S_RO) failed\n"),
        };
        if !set_4k_pte_and_invlpg(block_phys, pte_k_ro) {
            fatal_halt("FATAL: failed to seal BLOCK_CODE_PAGE S_RO\n");
        }
        let _ = cpuid(0, 0);

        #[cfg(plant_wp_fault)]
        {
            serial_str("PLANT_WP_FAULT: attempting illegal ring-0 write to RX BLOCK_CODE_PAGE...\n");
            ptr::write_volatile(block_phys as *mut u8, 0x90);
            serial_str("PLANT_WP_FAULT: UNEXPECTED_SURVIVAL\n");
            maybe_qemu_shutdown();
            halt_forever();
        }

        let sentinel: u64 = 0xDEAD_BEEF_CAFE_BABE;
        ptr::write_volatile(col_b_phys as *mut u64, sentinel);
        ptr::write_volatile((*ptr::addr_of_mut!(DOM1_RO_COL_PAGE)).0.as_mut_ptr() as *mut u64, 0x5A5A_1234_ABCD_EF01);
        let expected_sum = match expected_smoke_checksum(smoke_count) {
            Some(v) => v,
            None => fatal_halt("FATAL: expected_smoke_checksum failed\n"),
        };

        serial_str("BLOCK_ADMIT: OK len=");
        serial_dec(SMOKE_BLOCK_SIZE as u64);
        serial_str(" phase=RX expected_sum=");
        serial_dec(expected_sum);
        serial_str("\n");

        let (dom1_cr3, dom2_cr3, dom_audited) = build_and_audit_kpti_domains(apic_info.phys_base, fb_base);
        let has_md_clear = (cpuid(7, 0).3 & (1u32 << 10)) != 0;
        let do_verw: u64 = if has_md_clear { 1 } else { 0 };
        serial_str("KPTI_DOMAINS: OK dom1_cr3=");
        serial_hex(dom1_cr3);
        serial_str(" dom2_cr3=");
        serial_hex(dom2_cr3);
        serial_str(" audited=");
        serial_dec(dom_audited);
        serial_str(" verw=");
        serial_dec(do_verw);
        serial_str("\n");

        let (hostile_passed, flag_scrub_ok, torn_col_ok, preempt_vec) = run_hostile_ring3_suite(
            dom2_cr3,
            do_verw,
            timer_mode,
            apic_info.is_x2apic,
            tsc_hz,
            lapic_hz,
        );
        serial_str("RING3_FLAG_SCRUB: PASS user_df_ac=");
        serial_dec(flag_scrub_ok as u64);
        serial_str(" r0_df_ac_if=0\n");
        serial_str("RING3_TORN_COL: PASS preempt_vec=");
        serial_dec(preempt_vec);
        serial_str(" poison_zeroed=");
        serial_dec(torn_col_ok as u64);
        serial_str("\n");
        serial_str("RING3_HOSTILE_SUITE: PASS ");
        serial_dec(hostile_passed);
        serial_str("/25\n");

        let t0 = rdtsc();
        let mut clock = MonotonicClock::new(t0);
        let mut beat_clock = BeatClock::new(beat_rate, t0);
        let mut health = BlockHealth::new();
        let mut dom1_col_state = DomainColState::new();
        let mut beat = 1u64;
        while beat <= 15 {
            let target = match beat_clock.step() {
                Some(t) => t,
                None => fatal_halt("FATAL: BeatClock::step overflow\n"),
            };

            if timer_mode == TimerMode::TscDeadline {
                wrmsr(0x6E0, 0);
                if !apic_info.is_x2apic { mfence(); }
            } else {
                lapic_write(0x380, 0);
            }
            ptr::write_volatile(ptr::addr_of_mut!(DRAINING_IRR), 1);
            drain_irr_pulse();
            ptr::write_volatile(ptr::addr_of_mut!(DRAINING_IRR), 0);
            ptr::write_volatile(ptr::addr_of_mut!(BEAT_FIRED), 0);

            let now_pre = clock.observe(rdtsc());
            if now_pre < target {
                if timer_mode == TimerMode::TscDeadline {
                    if !apic_info.is_x2apic { mfence(); }
                    wrmsr(0x6E0, target);
                } else {
                    let rem_tsc = target.wrapping_sub(now_pre);
                    let mut apic_cnt = if tsc_hz > 0 { (rem_tsc.wrapping_mul(lapic_hz)) / tsc_hz } else { 1 };
                    if apic_cnt == 0 { apic_cnt = 1; }
                    if apic_cnt > 0xFFFF_FFFF { apic_cnt = 0xFFFF_FFFF; }
                    lapic_write(0x380, apic_cnt as u32);
                }
                while ptr::read_volatile(ptr::addr_of!(BEAT_FIRED)) == 0 {
                    asm!("sti", "hlt", "cli", options(nomem, nostack));
                }
                while clock.observe(rdtsc()) < target {
                    cpu_pause();
                }
            }

            let smi_before = if !is_hypervisor { rdmsr(0x34) } else { 0 };
            let wake_tsc = clock.observe(rdtsc());
            let mut sum = 0u64;
            let mut last_cpl = 0u64;
            let mut col_b_ok = 0u64;

            if health.is_admissible() {
                let pte_a = match encode_column_pte_for_caller(col_a_phys, 1, 1, true) {
                    Some(v) => v, None => fatal_halt("FATAL: encode_column_pte(A) failed\n"),
                };
                let pte_b_unmapped = match encode_column_pte_for_caller(col_b_phys, 2, 1, true) {
                    Some(v) => v, None => fatal_halt("FATAL: encode_column_pte(B=0) failed\n"),
                };
                set_4k_pte_and_invlpg(col_a_phys, pte_a);
                set_4k_pte_and_invlpg(col_b_phys, pte_b_unmapped);

                #[cfg(plant_col_isolation_fault)]
                {
                    serial_str("PLANT_COL_ISOLATION_FAULT: attempting cross-caller read of unmapped COL_B...\n");
                    let _leak = ptr::read_volatile(col_b_phys as *const u64);
                    serial_str("PLANT_COL_ISOLATION_FAULT: UNEXPECTED_SURVIVAL\n");
                    maybe_qemu_shutdown();
                    halt_forever();
                }

                let d1_stk = (*ptr::addr_of_mut!(DOM1_STACK_PAGE)).0.as_mut_ptr();
                memset(d1_stk, 0, 4096);
                ptr::write_volatile((d1_stk.add(4096 - 8)) as *mut u64, RING3_EXIT_GUARD_VA);
                dom1_col_state.begin_beat();

                let (trap, beat_deadline) = run_ring3_with_deadline(
                    dom1_cr3,
                    USER_COL_VA,
                    smoke_count,
                    do_verw,
                    beat_ticks,
                    timer_mode,
                    apic_info.is_x2apic,
                    tsc_hz,
                    lapic_hz,
                );

                let done_exec = clock.observe(rdtsc());
                let smi_mid = if !is_hypervisor { rdmsr(0x34).wrapping_sub(smi_before) } else { 0 };
                let cls = classify_exit(
                    trap.vec as u8, trap.err, trap.cs as u16, trap.rip, trap.cr2,
                    smi_mid, done_exec, beat_deadline,
                );
                if cls == ExitClass::CleanExit {
                    dom1_col_state.commit_clean(beat);
                    if !dom1_col_state.can_read_same_beat(beat) {
                        fatal_halt("FATAL: Domain 1 DomainColState commit_clean invariant failed\n");
                    }
                } else if cls == ExitClass::CleanExitOverrunSmi {
                    dom1_col_state.mark_torn();
                    dom1_col_state.reset_after_zero();
                } else {
                    fatal_halt("FATAL: Domain 1 Ring-3 beat did not exit cleanly!\n");
                }

                sum = trap.rax;
                last_cpl = trap.cs & 3;
                let col0 = ptr::read_volatile(col_a_phys as *const u64);
                let col63 = ptr::read_volatile((col_a_phys as *const u64).add(63));

                let pte_b_ro = match encode_column_pte_for_caller(col_b_phys, 2, 2, false) {
                    Some(v) => v, None => fatal_halt("FATAL: encode_column_pte(B=RO) failed\n"),
                };
                set_4k_pte_and_invlpg(col_b_phys, pte_b_ro);
                let b_val = ptr::read_volatile(col_b_phys as *const u64);
                col_b_ok = (b_val == sentinel) as u64;

                if sum != expected_sum || col0 != 42 || col63 != 483 || col_b_ok == 0 {
                    fatal_halt("FATAL: Ring-3 Domain 1 smoke block output/isolation mismatch!\n");
                }
            }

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
            serial_str(" colB_ok=");
            serial_dec(col_b_ok);
            serial_str(" cpl=");
            serial_dec(last_cpl);
            serial_str(" work_tsc=");
            serial_dec(work_ticks);
            serial_str(" irqs=");
            serial_dec(irqs);
            serial_str(" ok=");
            serial_dec((outcome == BeatOutcome::OnTime) as u64);
            serial_str("\n");

            beat = beat.wrapping_add(1);
        }

        // 7b. Rate-Agnostic Native 144/1 Hz Burst (5 beats in Ring 3!)
        let rate144 = match Rate::new(144, 1, tsc_hz) {
            Ok(r) => r,
            Err(_) => fatal_halt("FATAL: Rate::new(144, 1, tsc_hz) rejected\n"),
        };
        let beat144_ticks = rate144.base_ticks();
        serial_str("BEAT_RATE_144: 144/1 base_ticks=");
        serial_dec(beat144_ticks);
        serial_str(" rem=");
        serial_dec(rate144.remainder());
        serial_str("\n");

        let mut bc144 = BeatClock::new(rate144, clock.observe(rdtsc()));
        let mut b144 = 1u64;
        while b144 <= 5 {
            let tgt = match bc144.step() {
                Some(t) => t,
                None => fatal_halt("FATAL: BeatClock(144)::step overflow\n"),
            };
            while clock.observe(rdtsc()) < tgt {
                cpu_pause();
            }
            let d1_stk = (*ptr::addr_of_mut!(DOM1_STACK_PAGE)).0.as_mut_ptr();
            memset(d1_stk, 0, 4096);
            ptr::write_volatile((d1_stk.add(4096 - 8)) as *mut u64, RING3_EXIT_GUARD_VA);
            let (trap144, dl144) = run_ring3_with_deadline(
                dom1_cr3,
                USER_COL_VA,
                smoke_count,
                do_verw,
                beat144_ticks,
                timer_mode,
                apic_info.is_x2apic,
                tsc_hz,
                lapic_hz,
            );
            let done144 = clock.observe(rdtsc());
            let cls144 = classify_exit(
                trap144.vec as u8, trap144.err, trap144.cs as u16, trap144.rip, trap144.cr2, 0, done144, dl144,
            );
            if (cls144 != ExitClass::CleanExit && cls144 != ExitClass::CleanExitOverrunSmi) || trap144.rax != expected_sum {
                fatal_halt("FATAL: Ring-3 144 Hz beat failed\n");
            }
            paint_gop_heartbeat(fb_base, ppsl, h_res, v_res, b144.wrapping_add(15));
            sfence();
            serial_str("BEAT144 ");
            serial_dec(b144);
            serial_str(": sum=");
            serial_dec(trap144.rax);
            serial_str(" cpl=");
            serial_dec(trap144.cs & 3);
            serial_str("\n");
            b144 = b144.wrapping_add(1);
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
            fatal_halt("OPTION_A_CHECK: FAIL\n");
        }

        run_slice6_phase2(
            dom1_cr3,
            dom2_cr3,
            block_phys,
            col_a_phys,
            do_verw,
            has_smep,
            has_smap,
            has_umip,
            timer_mode,
            apic_info.is_x2apic,
            tsc_hz,
            lapic_hz,
        );

        serial_str("SPURIOUS_IRQS: ");
        serial_dec(ptr::read_volatile(ptr::addr_of!(SPURIOUS_IRQ_COUNT)));
        serial_str("\n=== SLICE6 VALIDATOR KEDIT AVX2 KERNEL COMPLETE ===\n");

        if !is_hypervisor {
            let b0: u8 = 0xFF;
            let b1: u8 = hostile_passed as u8;
            let b2: u8 = 15;
            let b3: u8 = 5;
            let b4: u8 = (((vtd_units & 0xF) << 4) | ((vtd_deny_all_mask & 3) << 2) | (vtd_ires_mask & 3)) as u8;
            let b5: u8 = (has_smep as u8)
                | ((has_smap as u8) << 1)
                | ((has_umip as u8) << 2)
                | ((has_md_clear as u8) << 3)
                | ((flag_scrub_ok as u8) << 4)
                | ((torn_col_ok as u8) << 5)
                | (1u8 << 6)
                | (((pci_stats.nvme_quiesced > 0) as u8) << 7);
            let b6: u8 = b0 ^ b1 ^ b2 ^ b3 ^ b4 ^ b5;
            let payload: [u8; 7] = [b0, b1, b2, b3, b4, b5, b6];
            paint_optical_telemetry_bar(fb_base, ppsl, h_res, v_res, &payload);
            let hold_ticks = (tsc_hz.wrapping_mul(9)) / 2;
            let hold_start = rdtsc();
            while rdtsc().wrapping_sub(hold_start) < hold_ticks {
                cpu_pause();
            }
            bare_metal_reboot_cf9();
        }

        maybe_qemu_shutdown();
        halt_forever();
    }
}
