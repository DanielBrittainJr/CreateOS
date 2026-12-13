// V7 EL0 runtime: enter user code, take lower-EL AArch64 sync/IRQ exceptions, dispatch syscalls,
// and unwind to the EL1 caller on SYS_EXIT or on any other exception. Single core.
//
// Public API:
//   pub unsafe fn run(entry: usize, sp: usize, arg: u64) -> UserOutcome
//   pub enum UserOutcome { Exited(u64), Faulted { ec, iss, esr, elr, far } }
//   pub fn irq_count() -> u64         lower-EL IRQ entries since boot
// Global symbols for the vector table (integrator patches the branches):
//   VBAR_EL1 + 0x400: b _user_sync   (lower EL, AArch64, synchronous)
//   VBAR_EL1 + 0x480: b _user_irq    (lower EL, AArch64, IRQ)
// Calls out to: crate::service(n, arg) -> u64 for syscalls 1, 2, 3, 5; crate::exit_stamp(code)
// on SYS_EXIT; extern "C" rust_irq_handler() -> u64 on IRQ (nonzero => set I in the saved SPSR so
// EL0 resumes with IRQs masked, avoiding an interrupt storm).
//
// Syscall ABI: `svc #0` only; number in x8, one argument in x0, result in x0; x1..x30, SP_EL0 and
// PSTATE (NZCV etc.) are restored exactly as saved. Unknown numbers return -ENOSYS (-38).
// Strict: only ESR == 0x5600_0000 (EC 0x15, IL=1, ISS 0, ISS2 0) is a syscall; `svc #n` with n != 0
// and every other exception (aborts, undefined, sysreg traps, alignment, ...) is a fault: ESR,
// EC, ISS, ELR and FAR are recorded and control unwinds to the caller of `run`. No panic/reboot.
// FAR is reported only for ECs where it is valid (aborts, PC alignment, watchpoints), else 0.
//
// EL1 state discipline:
//   * el0_enter reads DAIF, masks DAIF *first*, then pushes x18..x30 + DAIF on SP_EL1 and records
//     that SP in a static. It requires SPSel == 1 (kernel on SP_EL1) and a 16-byte aligned SP,
//     otherwise it refuses (run returns Faulted with esr == 0, which no real exception produces
//     because real AArch64 exceptions set IL).
//   * Before ERET to EL0: SP_EL0 = user sp, ELR = entry, SPSR = 0 (EL0t, flags clear, DAIF clear),
//     TPIDR_EL0 = TPIDRRO_EL0 = 0, x0 = arg, x1..x30 = 0, CLREX. No kernel values reach EL0.
//   * Exception entry masks DAIF in hardware; the full user frame (x0..x30, SP_EL0, ELR, SPSR) is
//     saved on SP_EL1 before any Rust runs. IRQs stay masked during dispatch unless the service
//     itself enables them (wait); DAIF is masked again before the frame is reloaded.
//   * Every return to EL0 reloads all GPRs from the saved frame (only x0 changed by a syscall),
//     executes CLREX and ERET, followed by DSB NSH; ISB as a straight-line-speculation barrier.
//   * Unwind restores the saved SP, x18..x30 and finally the original DAIF, then returns 0.
// Not reentrant: one `run` at a time (single core, called from kernel thread context only).
// Caller duties: FIQ/SError at +0x500/+0x580 and AArch32 vectors stay with the kernel's handler;
// CPACR_EL1.FPEN should trap EL0 FP/SIMD (kernel is softfloat, FP regs are not context-switched).

#![allow(dead_code)]

pub const SYS_CLOCK: u64 = 1;
pub const SYS_PRESENT: u64 = 2;
pub const SYS_WAIT_VBLANK: u64 = 3;
pub const SYS_EXIT: u64 = 4;
pub const SYS_PING: u64 = 5;
pub const ENOSYS: u64 = (-38i64) as u64;
/// The only accepted syscall ESR: EC 0x15 (SVC from AArch64), IL = 1, ISS = imm16 = 0.
pub const ESR_SVC0: u64 = (0x15 << 26) | (1 << 25);
pub const EC_SVC64: u64 = 0x15;

/// Saved user context, exactly as laid out by the assembly (offsets are checked in tests).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    pub x: [u64; 31],
    pub sp: u64,
    pub elr: u64,
    pub spsr: u64,
}
pub const FRAME_SIZE: usize = 272;
pub const FRAME_SP: usize = 248;
pub const FRAME_ELR: usize = 256;
pub const FRAME_SPSR: usize = 264;
const _: () = assert!(core::mem::size_of::<Frame>() == FRAME_SIZE);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UserOutcome {
    Exited(u64),
    Faulted {
        ec: u64,
        iss: u64,
        esr: u64,
        elr: u64,
        far: u64,
    },
}

/// Launch refused (SPSel != 1, misaligned SP, or not running on AArch64).
fn refused(entry: usize) -> UserOutcome {
    UserOutcome::Faulted {
        ec: 0,
        iss: 0,
        esr: 0,
        elr: entry as u64,
        far: 0,
    }
}

fn far_valid(ec: u64) -> bool {
    matches!(ec, 0x20 | 0x21 | 0x22 | 0x24 | 0x25 | 0x34 | 0x35)
}

fn fault(f: &Frame, esr: u64, far: u64) -> UserOutcome {
    let ec = (esr >> 26) & 0x3f;
    UserOutcome::Faulted {
        ec,
        iss: esr & 0x1ff_ffff,
        esr,
        elr: f.elr,
        far: if far_valid(ec) { far } else { 0 },
    }
}

/// Pure dispatcher for a lower-EL synchronous exception. Returns None to resume EL0 with the
/// (possibly updated) frame, or Some(outcome) to unwind. `svc` is called for 1, 2, 3, 5 and
/// `stamp` for SYS_EXIT; neither is called for anything else.
pub fn dispatch<S: FnMut(u64, u64) -> u64, E: FnMut(u64)>(
    f: &mut Frame,
    esr: u64,
    far: u64,
    mut svc: S,
    mut stamp: E,
) -> Option<UserOutcome> {
    // The saved SPSR must describe AArch64 EL0t; anything else is never resumed.
    if esr != ESR_SVC0 || f.spsr & 0x1f != 0 {
        return Some(fault(f, esr, far));
    }
    let (n, arg) = (f.x[8], f.x[0]);
    match n {
        SYS_CLOCK | SYS_PRESENT | SYS_WAIT_VBLANK | SYS_PING => {
            f.x[0] = svc(n, arg);
            None
        }
        SYS_EXIT => {
            stamp(arg);
            Some(UserOutcome::Exited(arg))
        }
        _ => {
            f.x[0] = ENOSYS;
            None
        }
    }
}

// ------------------------------------------------------------- shared state

static mut OUTCOME: Option<UserOutcome> = None;
static IRQS: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// Lower-EL (EL0) IRQ entries counted since boot.
pub fn irq_count() -> u64 {
    IRQS.load(core::sync::atomic::Ordering::Relaxed)
}

/// IRQ accounting and storm guard: count the entry, run the handler, and if it returns nonzero
/// set PSTATE.I in the saved SPSR so EL0 resumes with IRQs masked.
pub fn irq_entry<H: FnOnce() -> u64>(f: &mut Frame, handler: H) {
    use core::sync::atomic::Ordering::Relaxed;
    // single core, IRQs masked: plain load/store, no exclusives needed
    IRQS.store(IRQS.load(Relaxed).wrapping_add(1), Relaxed);
    if handler() != 0 {
        f.spsr |= 0x80;
    }
}

fn put_outcome(o: Option<UserOutcome>) {
    unsafe { core::ptr::write_volatile(core::ptr::addr_of_mut!(OUTCOME), o) }
}

fn take_outcome() -> Option<UserOutcome> {
    unsafe {
        let o = core::ptr::read_volatile(core::ptr::addr_of!(OUTCOME));
        core::ptr::write_volatile(core::ptr::addr_of_mut!(OUTCOME), None);
        o
    }
}

/// Sync entry used by the assembly: returns 0 to resume EL0, 1 to unwind (outcome stored).
pub fn sync_entry(f: &mut Frame, esr: u64, far: u64) -> u64 {
    let svc = |n: u64, a: u64| crate::service(n, a);
    let stamp = |c: u64| {
        let _ = crate::exit_stamp(c);
    };
    // Generic closures (no `dyn` vtables: no absolute pointers in rodata).
    match dispatch(f, esr, far, svc, stamp) {
        None => 0,
        Some(o) => {
            put_outcome(Some(o));
            1
        }
    }
}

/// Enter EL0 at `entry` with SP_EL0 = `sp` and x0 = `arg`; returns when the program calls
/// SYS_EXIT or takes any exception other than an accepted syscall/IRQ.
///
/// # Safety
/// EL1 only, MMU on with the V7 tables, VBAR_EL1 +0x400/+0x480 branching to _user_sync/_user_irq,
/// `entry`/`sp` inside the EL0 mappings, not reentrant.
pub unsafe fn run(entry: usize, sp: usize, arg: u64) -> UserOutcome {
    put_outcome(None);
    #[cfg(target_arch = "aarch64")]
    {
        if hw::el0_enter(entry, sp, arg) != 0 {
            return refused(entry);
        }
        core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
        take_outcome().unwrap_or_else(|| refused(entry))
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        let _ = (sp, arg);
        refused(entry)
    }
}

#[cfg(target_arch = "aarch64")]
mod hw {
    use super::*;

    extern "C" {
        pub fn el0_enter(entry: usize, sp: usize, arg: u64) -> u64;
        fn rust_irq_handler() -> u64;
    }

    #[no_mangle]
    unsafe extern "C" fn _user_rt_sync(f: *mut Frame, esr: u64, far: u64) -> u64 {
        sync_entry(&mut *f, esr, far)
    }

    #[no_mangle]
    unsafe extern "C" fn _user_rt_irq(f: *mut Frame) {
        irq_entry(&mut *f, || rust_irq_handler());
    }

    // Frame: x0..x29 at 0..240, x30 at 240, SP_EL0 at 248, ELR at 256, SPSR at 264 (272 bytes).
    // EL1 save area (112 bytes): x18..x29 at 0..96, x30 at 96, DAIF at 104.
    core::arch::global_asm!(
        r#"
.macro USER_RT_SAVE
    sub sp, sp, #272
    stp x0, x1, [sp, #0]
    stp x2, x3, [sp, #16]
    stp x4, x5, [sp, #32]
    stp x6, x7, [sp, #48]
    stp x8, x9, [sp, #64]
    stp x10, x11, [sp, #80]
    stp x12, x13, [sp, #96]
    stp x14, x15, [sp, #112]
    stp x16, x17, [sp, #128]
    stp x18, x19, [sp, #144]
    stp x20, x21, [sp, #160]
    stp x22, x23, [sp, #176]
    stp x24, x25, [sp, #192]
    stp x26, x27, [sp, #208]
    stp x28, x29, [sp, #224]
    mrs x9, sp_el0
    stp x30, x9, [sp, #240]
    mrs x10, elr_el1
    mrs x11, spsr_el1
    stp x10, x11, [sp, #256]
.endm

.section .bss.user_rt, "aw", %nobits
.balign 16
_user_rt_ksp:
    .skip 16

.section .text.user_rt, "ax"
.balign 4
.global el0_enter
.type el0_enter, %function
el0_enter:
    mrs x9, daif
    msr daifset, #0xf
    mrs x10, spsel
    cbz x10, 9f
    mov x10, sp
    tst x10, #15
    b.ne 9f
    sub sp, sp, #112
    stp x18, x19, [sp, #0]
    stp x20, x21, [sp, #16]
    stp x22, x23, [sp, #32]
    stp x24, x25, [sp, #48]
    stp x26, x27, [sp, #64]
    stp x28, x29, [sp, #80]
    stp x30, x9, [sp, #96]
    mov x10, sp
    adrp x11, _user_rt_ksp
    add x11, x11, :lo12:_user_rt_ksp
    str x10, [x11]
    msr sp_el0, x1
    msr elr_el1, x0
    msr spsr_el1, xzr
    msr tpidr_el0, xzr
    msr tpidrro_el0, xzr
    mov x0, x2
    mov x1, xzr
    mov x2, xzr
    mov x3, xzr
    mov x4, xzr
    mov x5, xzr
    mov x6, xzr
    mov x7, xzr
    mov x8, xzr
    mov x9, xzr
    mov x10, xzr
    mov x11, xzr
    mov x12, xzr
    mov x13, xzr
    mov x14, xzr
    mov x15, xzr
    mov x16, xzr
    mov x17, xzr
    mov x18, xzr
    mov x19, xzr
    mov x20, xzr
    mov x21, xzr
    mov x22, xzr
    mov x23, xzr
    mov x24, xzr
    mov x25, xzr
    mov x26, xzr
    mov x27, xzr
    mov x28, xzr
    mov x29, xzr
    mov x30, xzr
    clrex
    eret
    dsb nsh
    isb
9:
    msr daif, x9
    mov x0, #1
    ret
.size el0_enter, . - el0_enter

.balign 4
.global _user_sync
.type _user_sync, %function
_user_sync:
    USER_RT_SAVE
    mov x0, sp
    mrs x1, esr_el1
    mrs x2, far_el1
    bl _user_rt_sync
    msr daifset, #0xf
    cbnz x0, _user_rt_unwind
    b _user_rt_return
.size _user_sync, . - _user_sync

.balign 4
.global _user_irq
.type _user_irq, %function
_user_irq:
    USER_RT_SAVE
    mov x0, sp
    bl _user_rt_irq
    msr daifset, #0xf
    b _user_rt_return
.size _user_irq, . - _user_irq

.balign 4
_user_rt_return:
    ldp x10, x11, [sp, #256]
    msr elr_el1, x10
    msr spsr_el1, x11
    ldp x30, x9, [sp, #240]
    msr sp_el0, x9
    ldp x0, x1, [sp, #0]
    ldp x2, x3, [sp, #16]
    ldp x4, x5, [sp, #32]
    ldp x6, x7, [sp, #48]
    ldp x8, x9, [sp, #64]
    ldp x10, x11, [sp, #80]
    ldp x12, x13, [sp, #96]
    ldp x14, x15, [sp, #112]
    ldp x16, x17, [sp, #128]
    ldp x18, x19, [sp, #144]
    ldp x20, x21, [sp, #160]
    ldp x22, x23, [sp, #176]
    ldp x24, x25, [sp, #192]
    ldp x26, x27, [sp, #208]
    ldp x28, x29, [sp, #224]
    add sp, sp, #272
    clrex
    eret
    dsb nsh
    isb

.balign 4
_user_rt_unwind:
    adrp x9, _user_rt_ksp
    add x9, x9, :lo12:_user_rt_ksp
    ldr x10, [x9]
    str xzr, [x9]
    mov sp, x10
    ldp x18, x19, [sp, #0]
    ldp x20, x21, [sp, #16]
    ldp x22, x23, [sp, #32]
    ldp x24, x25, [sp, #48]
    ldp x26, x27, [sp, #64]
    ldp x28, x29, [sp, #80]
    ldp x30, x9, [sp, #96]
    add sp, sp, #112
    msr sp_el0, xzr
    msr tpidr_el0, xzr
    msr tpidrro_el0, xzr
    clrex
    mov x0, xzr
    msr daif, x9
    ret
"#
    );
}
