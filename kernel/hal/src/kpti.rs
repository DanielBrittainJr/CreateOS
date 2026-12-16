//! Layer 1 HAL — `.kpti` assembly trampoline (<= 4096 B), sealed GDT/TSS/IDT, and clean XSAVE page.
//!
//! All Ring-0/Ring-3 transitions pass through the single-page `.kpti` trampoline with unconditional
//! `cld`, `clac`, CR3 swap, `verw` MDS scrub, and S_RO `xrstor64` AVX2 state reset.

use core::arch::{asm, global_asm};
use core::mem::offset_of;
use core::ptr;

use boot_guards::{
    encode_gdt_code64, encode_gdt_data64, encode_gdt_user_code64, encode_gdt_user_data64,
    encode_idt_interrupt_gate, encode_tss_desc, gdt_uefi_cs_alias_slot, GDT_KERNEL_CS,
    GDT_MAX_SLOTS, GDT_SEALED_LIMIT, GDT_TSS_SEL, VEC_BEAT_TIMER, VEC_SPURIOUS,
};
use ptable::{encode_leaf_4k, MemType, PageRights};
use validator::{
    audit_clean_xsave_image, FCW_CLEAN, MXCSR_FTZ_DAZ, XCOMP_BV_CLEAN, XSAVE_MIN_AREA_BYTES,
    XSTATE_BV_CLEAN,
};

use crate::cpu::{fatal_halt, read_cs};
use crate::memset;
use crate::paging::set_4k_pte_and_invlpg;

#[no_mangle]
pub(crate) static mut KPTI_CLEAN_XSAVE_PAGE: Page4K = Page4K([0u8; 4096]);

/// Switches the live Ring-0 stack pointer (`RSP`) permanently onto `KSTACK_GUARDED.stack`
/// (above the unmapped `P=0` `KSTACK_GUARDED.guard` page), clears `RBP`, establishes the
/// Win64 32-byte shadow space + `RSP % 16 == 8` entry alignment via `call`, and never returns.
pub(crate) unsafe fn jump_to_guarded_kstack(entry: extern "efiapi" fn() -> !) -> ! {
    let top = (ptr::addr_of!(KSTACK_GUARDED.stack) as u64).wrapping_add(16384);
    asm!(
        "mov rsp, {top}",
        "xor rbp, rbp",
        "sub rsp, 32",
        "call {entry}",
        top = in(reg) top,
        entry = in(reg) entry as usize as u64,
        options(noreturn),
    );
}

pub(crate) unsafe fn verify_kpti_section_bounds() {
    let kpti_s = ptr::addr_of!(__kpti_start) as u64;
    let kpti_e = ptr::addr_of!(__kpti_end) as u64;
    if (kpti_s & 0xFFF) != 0 || kpti_e <= kpti_s || kpti_e.wrapping_sub(kpti_s) > 4096 {
        fatal_halt("FATAL: runtime .kpti alignment/size guard failed\n");
    }
}

pub(crate) unsafe fn build_and_seal_clean_xsave_page() -> (u32, u64) {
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
    (rb_mxcsr, rb_xstate)
}

#[repr(C)]
#[derive(Copy, Clone)]
pub(crate) struct IdtEntry {
    lo: u64,
    hi: u64,
}

#[repr(C, align(4096))]
pub(crate) struct AlignedIdt(pub(crate) [IdtEntry; 256]);

#[repr(C, align(4096))]
pub(crate) struct PageTable(pub(crate) [u64; 512]);

#[repr(C, align(4096))]
pub(crate) struct Page4K(pub(crate) [u8; 4096]);

#[repr(C, align(4096))]
pub(crate) struct GuardedKStack {
    pub(crate) guard: [u8; 4096],
    pub(crate) stack: [u8; 16384],
}

#[repr(C, align(4096))]
pub(crate) struct GuardedIst4K {
    pub(crate) guard: [u8; 4096],
    pub(crate) stack: [u8; 4096],
}

#[repr(C, packed(4))]
pub(crate) struct Tss64 {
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
pub(crate) struct KptiGdtPage {
    pub(crate) entries: [u64; GDT_MAX_SLOTS], // +0x000..+0x100 (256 B)
    pub(crate) tss: Tss64,                    // +0x100..+0x168 (104 B)
    _pad0: [u8; 24],               // +0x168..+0x180
    pub(crate) kernel_cr3: u64,               // +0x180 (immutable after S_RO seal!)
    pub(crate) verw_sel: u16,                 // +0x188 (0x10 KERNEL_DS, immutable after S_RO seal!)
    _pad1: [u8; 4096 - 0x18A],
}
const _: () = assert!(core::mem::size_of::<KptiGdtPage>() == 4096);
const _: () = assert!(offset_of!(KptiGdtPage, kernel_cr3) == 0x180);
const _: () = assert!(offset_of!(KptiGdtPage, verw_sel) == 0x188);

#[repr(C, packed)]
pub(crate) struct DescTablePtr {
    limit: u16,
    base: u64,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub(crate) struct ProdUserContext {
    pub(crate) user_cr3: u64, // +0
    pub(crate) rip: u64,      // +8
    pub(crate) rsp: u64,      // +16
    pub(crate) rflags: u64,   // +24
    pub(crate) xsave_pa: u64, // +32
    pub(crate) do_verw: u64,  // +40
    pub(crate) rax: u64,      // +48
    pub(crate) rbx: u64,      // +56
    pub(crate) rcx: u64,      // +64
    pub(crate) rdx: u64,      // +72
    pub(crate) rsi: u64,      // +80
    pub(crate) rdi: u64,      // +88
    pub(crate) rbp: u64,      // +96
    pub(crate) r8: u64,       // +104
    pub(crate) r9: u64,       // +112
    pub(crate) r10: u64,      // +120
    pub(crate) r11: u64,      // +128
    pub(crate) r12: u64,      // +136
    pub(crate) r13: u64,      // +144
    pub(crate) r14: u64,      // +152
    pub(crate) r15: u64,      // +160
    pub(crate) trap_vec: u64, // +168
    pub(crate) trap_err: u64, // +176
    pub(crate) trap_cr2: u64, // +184
    pub(crate) trap_cs: u64,  // +192
    pub(crate) trap_ss: u64,  // +200
}
const _: () = assert!(core::mem::size_of::<ProdUserContext>() == 208);
const _: () = assert!(offset_of!(ProdUserContext, user_cr3) == 0);
const _: () = assert!(offset_of!(ProdUserContext, rip) == 8);
const _: () = assert!(offset_of!(ProdUserContext, rsp) == 16);
const _: () = assert!(offset_of!(ProdUserContext, rflags) == 24);
const _: () = assert!(offset_of!(ProdUserContext, xsave_pa) == 32);
const _: () = assert!(offset_of!(ProdUserContext, do_verw) == 40);
const _: () = assert!(offset_of!(ProdUserContext, rax) == 48);
const _: () = assert!(offset_of!(ProdUserContext, r15) == 160);
const _: () = assert!(offset_of!(ProdUserContext, trap_vec) == 168);
const _: () = assert!(offset_of!(ProdUserContext, trap_ss) == 200);

impl ProdUserContext {
    pub(crate) const fn zeroed() -> Self {
        Self {
            user_cr3: 0, rip: 0, rsp: 0, rflags: 0x202, xsave_pa: 0, do_verw: 0,
            rax: 0, rbx: 0, rcx: 0, rdx: 0, rsi: 0, rdi: 0, rbp: 0,
            r8: 0, r9: 0, r10: 0, r11: 0, r12: 0, r13: 0, r14: 0, r15: 0,
            trap_vec: 0, trap_err: 0, trap_cr2: 0, trap_cs: 0, trap_ss: 0,
        }
    }
}

pub(crate) const VEC_PROD_SYSCALL: u8 = 0x80;

#[repr(C)]
pub(crate) struct RunUserArgs {
    pub(crate) user_cr3: u64,            // +0
    pub(crate) user_rip: u64,            // +8
    pub(crate) user_rsp: u64,            // +16
    pub(crate) arg_rcx: u64,             // +24
    pub(crate) arg_rdx: u64,             // +32
    pub(crate) do_verw: u64,             // +40
    pub(crate) out_trap: *mut TrapFrame, // +48
}

#[repr(C)]
#[derive(Copy, Clone)]
pub(crate) struct TrapFrame {
    pub(crate) vec: u64,          // +0
    pub(crate) err: u64,          // +8
    pub(crate) rip: u64,          // +16
    pub(crate) cs: u64,           // +24
    pub(crate) user_rflags: u64,  // +32
    pub(crate) user_rsp: u64,     // +40
    pub(crate) user_ss: u64,      // +48
    pub(crate) cr2: u64,          // +56
    pub(crate) ring0_rflags: u64, // +64
    pub(crate) rax: u64,          // +72
    pub(crate) rcx: u64,          // +80
    pub(crate) rdx: u64,          // +88
}

impl TrapFrame {
    pub(crate) const fn zeroed() -> Self {
        Self {
            vec: 0, err: 0, rip: 0, cs: 0, user_rflags: 0, user_rsp: 0,
            user_ss: 0, cr2: 0, ring0_rflags: 0, rax: 0, rcx: 0, rdx: 0,
        }
    }
}


#[no_mangle]
pub(crate) static mut KPTI_GDT_PAGE: KptiGdtPage = KptiGdtPage {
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
pub(crate) static mut KPTI_IDT_PAGE: AlignedIdt = AlignedIdt([IdtEntry { lo: 0, hi: 0 }; 256]);

#[no_mangle]
pub(crate) static mut KPTI_ENTRY_STACK: Page4K = Page4K([0u8; 4096]);

pub(crate) static mut KSTACK_GUARDED: GuardedKStack = GuardedKStack {
    guard: [0u8; 4096],
    stack: [0u8; 16384],
};
pub(crate) static mut IST1_GUARDED: GuardedIst4K = GuardedIst4K {
    guard: [0u8; 4096],
    stack: [0u8; 4096],
};
pub(crate) static mut IST2_GUARDED: GuardedIst4K = GuardedIst4K {
    guard: [0u8; 4096],
    stack: [0u8; 4096],
};
pub(crate) static mut IST3_GUARDED: GuardedIst4K = GuardedIst4K {
    guard: [0u8; 4096],
    stack: [0u8; 4096],
};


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

kpti_do_xrstor:
    mov eax, 7
    xor edx, edx
    xrstor64 [r10]
    ret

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
    mov qword ptr [r10 + 24], 0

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
    call kpti_do_xrstor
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

.global kpti_prod_run_user
kpti_prod_run_user:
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
    mov [r10 + 8], rcx
    mov qword ptr [r10 + 24], 1

    lea rsp, [r10 + 4096]
    push 0x2b
    push qword ptr [rcx + 16]
    mov rax, [rcx + 24]
    and eax, 0x0CD5
    or  eax, 0x202
    push rax
    push 0x33
    push qword ptr [rcx + 8]

    mov r10, [rcx + 32]
    call kpti_do_xrstor

    xor eax, eax
    mov ds, ax
    mov es, ax
    mov fs, ax
    mov gs, ax

    mov rbx, [rcx + 56]
    mov rdx, [rcx + 72]
    mov rsi, [rcx + 80]
    mov rdi, [rcx + 88]
    mov rbp, [rcx + 96]
    mov r8,  [rcx + 104]
    mov r9,  [rcx + 112]
    mov r12, [rcx + 136]
    mov r13, [rcx + 144]
    mov r14, [rcx + 152]
    mov r15, [rcx + 160]

    push qword ptr [rcx + 48]
    push qword ptr [rcx + 64]
    mov r10, [rcx + 120]
    mov r11, [rcx + 128]
    mov rax, [rcx + 0]
    test qword ptr [rcx + 40], 1
    jz 4f
    mov cr3, rax
    pop rcx
    pop rax
    verw word ptr [rip + KPTI_GDT_PAGE + 0x188]
    iretq
4:
    mov cr3, rax
    pop rcx
    pop rax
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
KPTI_VEC isr_prod_syscall, 128
KPTI_VEC isr_unexpected, 254

.global isr_spurious
isr_spurious:
    cld
    clac
    inc qword ptr [rip + KPTI_ENTRY_STACK + 16]
    test qword ptr [rsp + 8], 3
    jz 1f
    verw word ptr [rip + KPTI_GDT_PAGE + 0x188]
1:
    iretq

kpti_isr_common:
    test qword ptr [rsp + 24], 3
    jz 2f

    push rax
    push rdx
    push r10
    push r11
    pushfq
    pop r11

    lea r10, [rip + KPTI_GDT_PAGE]
    mov rax, [r10 + 0x180]
    mov cr3, rax
    mov rax, [rsp + 32]
    cmp rax, 2
    je 26f
    cmp rax, 8
    je 26f
    cmp rax, 18
    je 26f
    lea r10, [rip + KPTI_ENTRY_STACK]
    cmp qword ptr [r10 + 24], 0
    jnz 30f

    mov rdi, [r10 + 8]
    mov rax, [rsp + 32]
    mov [rdi + 0], rax
    mov rax, [rsp + 40]
    mov [rdi + 8], rax
    mov rax, [rsp + 48]
    mov [rdi + 16], rax
    mov rax, [rsp + 56]
    mov [rdi + 24], rax
    mov rax, [rsp + 64]
    mov [rdi + 32], rax
    mov rax, [rsp + 72]
    mov [rdi + 40], rax
    mov rax, [rsp + 80]
    mov [rdi + 48], rax
    mov rax, cr2
    mov [rdi + 56], rax
    mov [rdi + 64], r11
    mov rax, [rsp + 24]
    mov [rdi + 72], rax
    mov [rdi + 80], rcx
    mov rax, [rsp + 16]
    mov [rdi + 88], rax
    jmp 31f

30:
    mov r11, [r10 + 8]
    mov [r11 + 56],  rbx
    mov [r11 + 64],  rcx
    mov [r11 + 80],  rsi
    mov [r11 + 88],  rdi
    mov [r11 + 96],  rbp
    mov [r11 + 104], r8
    mov [r11 + 112], r9
    mov [r11 + 136], r12
    mov [r11 + 144], r13
    mov [r11 + 152], r14
    mov [r11 + 160], r15
    mov rax, [rsp + 24]
    mov [r11 + 48], rax
    mov rax, [rsp + 16]
    mov [r11 + 72], rax
    mov rax, [rsp + 8]
    mov [r11 + 120], rax
    mov rax, [rsp + 0]
    mov [r11 + 128], rax
    mov rax, [rsp + 32]
    mov [r11 + 168], rax
    mov rax, [rsp + 40]
    mov [r11 + 176], rax
    mov rax, [rsp + 48]
    mov [r11 + 8], rax
    mov rax, [rsp + 56]
    mov [r11 + 192], rax
    mov rax, [rsp + 64]
    mov [r11 + 24], rax
    mov rax, [rsp + 72]
    mov [r11 + 16], rax
    mov rax, [rsp + 80]
    mov [r11 + 200], rax
    mov rax, cr2
    mov [r11 + 184], rax

    mov r10, [r11 + 32]
    mov eax, 7
    xor edx, edx
    xsave64 [r10]
    lea r10, [rip + KPTI_CLEAN_XSAVE_PAGE]
    call kpti_do_xrstor
    lea r10, [rip + KPTI_ENTRY_STACK]

31:
    xor eax, eax
    lea rdi, [r10 + 3968]
    mov ecx, 16
    rep stosq

    mov rsp, [r10 + 0]
    mov qword ptr [r10 + 0], 0
    mov qword ptr [r10 + 8], 0
    mov qword ptr [r10 + 24], 0

    xor edx, edx
    xor r8d, r8d
    xor r9d, r9d
    xor r10d, r10d
    xor r11d, r11d

    mov ecx, 16
91:
    call 92f
93:
    pause
    lfence
    jmp 93b
92:
    call 94f
95:
    pause
    lfence
    jmp 95b
94:
    add rsp, 16
    dec ecx
    jnz 91b
    lfence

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
29:
    pop rdx
    pop rcx
    pop rax
    add rsp, 16
    iretq
26:
    add rsp, 8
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
    pub(crate) static __kpti_start: u8;
    pub(crate) static __kpti_end: u8;
    fn l0_reload_gdt_and_tss(gdtr: *const DescTablePtr, tss_sel: u16);
    pub(crate) fn kpti_enter_user(args: *const RunUserArgs);
    pub(crate) fn kpti_prod_run_user(ctx: *mut ProdUserContext);
    fn isr_beat_timer();
    fn isr_prod_syscall();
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


// ---------------------------------------------------------------------------
// GDT + 64-bit TSS (IST1..3 with Guarded Stacks) + 256-Vector IDT Setup
// ---------------------------------------------------------------------------
#[inline(never)]
pub(crate) unsafe fn setup_gdt_tss_idt() -> (u16, usize) {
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
    // Vector 0x80 (128): SOLE DPL=3 Interrupt Gate (clears IF atomically) for Microkernel v2 syscalls.
    let (sylo, syhi) = match encode_idt_interrupt_gate(
        isr_prod_syscall as *const () as usize as u64,
        GDT_KERNEL_CS,
        0,
    ) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_idt_interrupt_gate(prod_syscall) failed\n"),
    };
    *idt_ptr.add(VEC_PROD_SYSCALL as usize) = IdtEntry {
        lo: sylo | (3u64 << 45), // DPL=3, P=1, Type=0xE (64-bit Interrupt Gate)
        hi: syhi,
    };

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
