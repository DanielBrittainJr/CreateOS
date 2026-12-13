// V8 EL0 runtime: per-CPU single-task entry (any core) and the CPU0 two-process scheduler.
//
// Public API:
//   pub unsafe fn run(entry: usize, sp: usize, arg: u64) -> UserOutcome     any core, one task
//   pub unsafe fn pair(a, spa, b, spb, deadline) -> (exit A, exit B, roundtrips, preempts)  CPU0
//   pub enum UserOutcome { Exited(u64), Faulted { ec, iss, esr, elr, far } }
//   pub fn irq_count() -> u64          lower-EL IRQ entries on this CPU
//   #[no_mangle] PER_CPU: [PerCpu; 8]  4096-byte aligned, all-zero BSS; byte 0..8 = saved kernel SP
// Global symbols for the vector table (integrator patches the branches):
//   VBAR_EL1 + 0x400: b _user_sync   (lower EL, AArch64, synchronous)
//   VBAR_EL1 + 0x480: b _user_irq    (lower EL, AArch64, IRQ)
// Calls out to: crate::slot(), crate::service(n, arg) (run: syscalls 1, 6, 7, 8),
// crate::switch_root(asid) (pair switches), crate::read_cntpct_el0(), crate::irq::count(),
// extern "C" rust_irq_handler() -> u64 (nonzero => saved SPSR gets PSTATE.I, storm guard).
// The integrator installs TPIDR_EL1 = &PER_CPU[slot] before any Rust runs on each core.
//
// Syscall ABI: `svc #0` only; x8 number, x0 argument/result; x1..x30, SP_EL0 and PSTATE are
// restored exactly. Unknown numbers return -ENOSYS. Only ESR == 0x5600_0000 is a syscall; every
// other exception is a fault (run: unwinds with Faulted; pair: that task ends with exit u64::MAX).
//
// EL1 state discipline (as V7, but per CPU):
//   * el0_enter masks DAIF first, refuses unless SPSel == 1, TPIDR_EL1 != 0, this CPU's saved
//     SP slot is 0 (no nesting) and SP is 16-byte aligned; then pushes x18..x30 + DAIF and stores
//     that SP at [TPIDR_EL1]. Entry: SP_EL0 = sp, ELR = entry, SPSR = 0, TPIDR(RO)_EL0 = 0,
//     x0 = arg, x1..x30 = 0, CLREX, ERET.
//   * Exceptions save the full user frame (x0..x30, SP_EL0, ELR, SPSR) on SP_EL1 before Rust;
//     DAIF is masked again after Rust; every return reloads the whole frame, CLREX, ERET.
//   * Pair switch: Rust replaces the live frame with the other task's saved context (stored copy
//     zeroed), swaps TPIDR_EL0 and calls crate::switch_root(asid) before the frame is reloaded.
//   * Unwind reloads the saved SP from [TPIDR_EL1], clears it, restores x18..x30 and DAIF last.
// All mutable runtime state is in this CPU's PER_CPU entry; no Rust reference to it is held
// across EL0 execution (raw pointers only). EL0 never writes shared kernel state.
// Caller duties: FIQ/SError and AArch32 vectors stay with the kernel; CPACR_EL1 traps FP/SIMD.

#![allow(dead_code)]

use crate::sched::{Sched, Step, FAILED};

pub const SYS_CLOCK: u64 = 1;
pub const SYS_EXIT: u64 = 4;
pub const SYS_IPC_SEND: u64 = 6;
pub const SYS_IPC_RECV: u64 = 7;
pub const SYS_WHOAMI: u64 = 8;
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

pub const MODE_IDLE: u64 = 0;
pub const MODE_RUN: u64 = 1;
pub const MODE_PAIR: u64 = 2;

/// One core's runtime state. All-zero = idle, so PER_CPU lives in BSS.
#[repr(C, align(4096))]
pub struct PerCpu {
    /// Saved kernel SP while EL0 runs (asm: [TPIDR_EL1, #0]); 0 = not in EL0.
    pub ksp: u64,
    pub irqs: u64,
    pub mode: u64,
    /// run() outcome: 0 none, 1 exited (out[0] = code), 2 faulted (ec, iss, esr, elr, far).
    pub out_kind: u64,
    pub out: [u64; 5],
    pub sched: Sched,
}
const _: () = assert!(core::mem::size_of::<PerCpu>() == 4096);
const _: () = assert!(core::mem::align_of::<PerCpu>() == 4096);

impl PerCpu {
    pub const fn new() -> Self {
        PerCpu {
            ksp: 0,
            irqs: 0,
            mode: 0,
            out_kind: 0,
            out: [0; 5],
            sched: Sched::new(),
        }
    }
}

const PER_CPU_ZERO: PerCpu = PerCpu::new();
#[no_mangle]
pub static mut PER_CPU: [PerCpu; 8] = [PER_CPU_ZERO; 8];

/// This core's entry (crate::slot() decodes TPIDR_EL1; masked so it can never index outside).
fn cpu() -> *mut PerCpu {
    unsafe { (core::ptr::addr_of_mut!(PER_CPU) as *mut PerCpu).add(crate::slot() & 7) }
}

/// Launch refused (bad CPU state, nesting, misaligned SP, wrong core, or not AArch64).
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

/// Single-task dispatcher. None = resume EL0 with the (possibly updated) frame, Some = unwind.
/// `svc` is called for 1, 6, 7, 8 only.
pub fn dispatch<S: FnMut(u64, u64) -> u64>(
    f: &mut Frame,
    esr: u64,
    far: u64,
    mut svc: S,
) -> Option<UserOutcome> {
    // The saved SPSR must describe AArch64 EL0t; anything else is never resumed.
    if esr != ESR_SVC0 || f.spsr & 0x1f != 0 {
        return Some(fault(f, esr, far));
    }
    let (n, arg) = (f.x[8], f.x[0]);
    match n {
        SYS_CLOCK | SYS_IPC_SEND | SYS_IPC_RECV | SYS_WHOAMI | 9 | 10 => {
            f.x[0] = svc(n, arg);
            None
        }
        SYS_EXIT => Some(UserOutcome::Exited(arg)),
        _ => {
            f.x[0] = ENOSYS;
            None
        }
    }
}

/// Lower-EL (EL0) IRQ entries counted on this CPU.
pub fn irq_count() -> u64 {
    unsafe { core::ptr::read_volatile(core::ptr::addr_of!((*cpu()).irqs)) }
}

fn put_outcome(c: *mut PerCpu, o: UserOutcome) {
    let (k, v) = match o {
        UserOutcome::Exited(x) => (1, [x, 0, 0, 0, 0]),
        UserOutcome::Faulted {
            ec,
            iss,
            esr,
            elr,
            far,
        } => (2, [ec, iss, esr, elr, far]),
    };
    unsafe {
        (*c).out = v;
        (*c).out_kind = k;
    }
}

fn take_outcome(c: *mut PerCpu) -> Option<UserOutcome> {
    unsafe {
        let (k, v) = ((*c).out_kind, (*c).out);
        (*c).out_kind = 0;
        (*c).out = [0; 5];
        match k {
            1 => Some(UserOutcome::Exited(v[0])),
            2 => Some(UserOutcome::Faulted {
                ec: v[0],
                iss: v[1],
                esr: v[2],
                elr: v[3],
                far: v[4],
            }),
            _ => None,
        }
    }
}

// TPIDR_EL0 (EL0-writable, so it is per task in pair mode). Host: a plain cell for the tests.
#[cfg(target_arch = "aarch64")]
pub fn tpidr_el0() -> u64 {
    let v: u64;
    unsafe { core::arch::asm!("mrs {0}, tpidr_el0", out(reg) v, options(nomem, nostack)) };
    v
}
#[cfg(target_arch = "aarch64")]
pub fn set_tpidr_el0(v: u64) {
    unsafe { core::arch::asm!("msr tpidr_el0, {0}", in(reg) v, options(nomem, nostack)) };
}
#[cfg(not(target_arch = "aarch64"))]
pub static HOST_TPIDR_EL0: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
#[cfg(not(target_arch = "aarch64"))]
pub fn tpidr_el0() -> u64 {
    HOST_TPIDR_EL0.load(core::sync::atomic::Ordering::Relaxed)
}
#[cfg(not(target_arch = "aarch64"))]
pub fn set_tpidr_el0(v: u64) {
    HOST_TPIDR_EL0.store(v, core::sync::atomic::Ordering::Relaxed)
}

/// Carry out a scheduler decision; returns 0 = reload frame and ERET, 1 = unwind.
fn apply(step: Step, tp: u64) -> u64 {
    match step {
        Step::Resume => 0,
        Step::Switch { asid } => {
            set_tpidr_el0(tp);
            crate::switch_root(asid);
            0
        }
        Step::Done => 1,
    }
}

/// Sync entry used by the assembly: returns 0 to resume EL0, 1 to unwind.
pub fn sync_entry(f: &mut Frame, esr: u64, far: u64) -> u64 {
    let c = cpu();
    if unsafe { (*c).mode } == MODE_PAIR {
        let now = crate::read_cntpct_el0();
        let mut tp = tpidr_el0();
        let slot = crate::slot() as u64;
        let step = unsafe { (*c).sched.on_sync(f, &mut tp, esr, now, slot) };
        return apply(step, tp);
    }
    // Generic closure (no `dyn` vtables: no absolute pointers in rodata).
    match dispatch(f, esr, far, |n, a| crate::service(n, a)) {
        None => 0,
        Some(o) => {
            put_outcome(c, o);
            1
        }
    }
}

/// IRQ entry used by the assembly: count, run the platform handler (storm guard: nonzero sets
/// PSTATE.I in the saved SPSR), then in pair mode let the scheduler preempt on a new timer tick.
/// Returns 0 to resume (same or other task), 1 to unwind (pair deadline).
pub fn irq_entry<H: FnOnce() -> u64>(f: &mut Frame, handler: H) -> u64 {
    let c = cpu();
    unsafe { (*c).irqs = (*c).irqs.wrapping_add(1) };
    let before = crate::irq::count();
    if handler() != 0 {
        f.spsr |= 0x80;
    }
    if unsafe { (*c).mode } != MODE_PAIR {
        return 0;
    }
    let ticked = crate::irq::count() != before;
    let now = crate::read_cntpct_el0();
    let mut tp = tpidr_el0();
    let step = unsafe { (*c).sched.on_irq(f, &mut tp, ticked, now) };
    apply(step, tp)
}

/// Enter EL0 at `entry` with SP_EL0 = `sp`, x0 = `arg`, under the root the caller selected;
/// returns on SYS_EXIT or any exception other than an accepted syscall/IRQ.
///
/// # Safety
/// EL1 only, MMU on, TPIDR_EL1 = &PER_CPU[slot], VBAR_EL1 +0x400/+0x480 branching to
/// _user_sync/_user_irq, `entry`/`sp` inside the current root's EL0 mappings.
pub unsafe fn run(entry: usize, sp: usize, arg: u64) -> UserOutcome {
    let c = cpu();
    if (*c).mode != MODE_IDLE {
        return refused(entry);
    }
    (*c).out_kind = 0;
    (*c).mode = MODE_RUN;
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    #[cfg(target_arch = "aarch64")]
    let r = hw::el0_enter(entry, sp, arg);
    #[cfg(not(target_arch = "aarch64"))]
    let r = {
        let _ = (sp, arg);
        1u64
    };
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    (*c).mode = MODE_IDLE;
    let o = take_outcome(c);
    if r != 0 {
        return refused(entry);
    }
    o.unwrap_or_else(|| refused(entry))
}

/// CPU0 only: run process A (entry `a`, SP `spa`, caller already selected ASID 1) and process B
/// (`b`, `spb`, ASID 2) with timer preemption and kernel IPC until both exit or CNTPCT reaches
/// `deadline`. Returns (exit A, exit B, verified roundtrips, preempt switches). Tasks that faulted
/// or were still running at the deadline report u64::MAX; an IPC violation makes roundtrips
/// u64::MAX; a refused start (not CPU0, nested, bad CPU state) returns all u64::MAX.
/// The caller restores ASID 0 afterwards.
///
/// # Safety
/// As for `run`, plus: both images mapped as described in mmu.rs.
pub unsafe fn pair(
    a: usize,
    spa: usize,
    b: usize,
    spb: usize,
    deadline: u64,
) -> (u64, u64, u64, u64) {
    const ERR: (u64, u64, u64, u64) = (FAILED, FAILED, FAILED, FAILED);
    if crate::slot() != 0 {
        return ERR;
    }
    let c = cpu();
    if (*c).mode != MODE_IDLE {
        return ERR;
    }
    (*c).sched.start(b, spb, deadline);
    (*c).mode = MODE_PAIR;
    set_tpidr_el0(0);
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    #[cfg(target_arch = "aarch64")]
    let r = hw::el0_enter(a, spa, 0);
    #[cfg(not(target_arch = "aarch64"))]
    let r = {
        let _ = (a, spa);
        1u64
    };
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    (*c).mode = MODE_IDLE;
    let res = if r != 0 { ERR } else { (*c).sched.result() };
    (*c).sched = Sched::new(); // scrub saved contexts
    res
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
    unsafe extern "C" fn _user_rt_irq(f: *mut Frame) -> u64 {
        irq_entry(&mut *f, || rust_irq_handler())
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

.section .text.user_rt, "ax"
.balign 4
.global el0_enter
.type el0_enter, %function
el0_enter:
    mrs x9, daif
    msr daifset, #0xf
    mrs x10, spsel
    cbz x10, 9f
    mrs x11, tpidr_el1
    cbz x11, 9f
    ldr x12, [x11]
    cbnz x12, 9f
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
    cbnz x0, _user_rt_unwind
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
    mrs x9, tpidr_el1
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
