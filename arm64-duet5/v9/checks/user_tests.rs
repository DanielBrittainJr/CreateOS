// Host tests for src/user_rt.rs + src/sched.rs: single-task dispatcher, per-CPU state, IPC rules,
// scheduler switching, the sync/IRQ glue with mocked crate hooks, a simulated two-process run
// (programs keep all their state in registers, so a broken context switch breaks them), and
// static checks on the hand-written assembly. Run:
//   rustc --edition 2021 --test -O checks/user_tests.rs -o work/rt-user.exe ; work/rt-user.exe
#[path = "../src/sched.rs"]
mod sched;
#[path = "../src/user_rt.rs"]
mod user_rt;

use sched::*;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::SeqCst};
use std::sync::Mutex;
use user_rt::*;

// ---------------------------------------------------------------- crate hook mocks
static SLOT: AtomicUsize = AtomicUsize::new(0);
static NOW: AtomicU64 = AtomicU64::new(100);
static TICKS: AtomicU64 = AtomicU64::new(0);
static CALLS: Mutex<Vec<(u64, u64)>> = Mutex::new(Vec::new());
static ROOTS: Mutex<Vec<usize>> = Mutex::new(Vec::new());
static SERIAL: Mutex<()> = Mutex::new(());
pub fn slot() -> usize {
    SLOT.load(SeqCst)
}
pub fn service(n: u64, arg: u64) -> u64 {
    CALLS.lock().unwrap().push((n, arg));
    0xA000 + n * 0x100 + arg
}
pub fn switch_root(asid: usize) {
    ROOTS.lock().unwrap().push(asid);
}
pub fn read_cntpct_el0() -> u64 {
    NOW.load(SeqCst)
}
pub mod irq {
    pub fn count() -> u64 {
        super::TICKS.load(super::SeqCst)
    }
}

const SVC0: u64 = 0x5600_0000;
const A: usize = 0xA000;
const B: usize = 0xB000;
const SPA: usize = 0xA_F000;
const SPB: usize = 0xB_F000;

fn frame(n: u64, arg: u64) -> Frame {
    let mut x = [0u64; 31];
    for (i, r) in x.iter_mut().enumerate() {
        *r = 0x1111_0000_0000_0000 | (i as u64) << 8 | i as u64;
    }
    x[0] = arg;
    x[8] = n;
    Frame {
        x,
        sp: 0x4037_8000,
        elr: 0x4021_0044,
        spsr: 0x6000_0000, // EL0t, Z and C set: must survive unchanged
    }
}

fn lock() -> std::sync::MutexGuard<'static, ()> {
    let g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    SLOT.store(0, SeqCst);
    unsafe {
        let c = std::ptr::addr_of_mut!(PER_CPU) as *mut PerCpu;
        for i in 0..8 {
            *c.add(i) = PerCpu::new();
        }
    }
    ROOTS.lock().unwrap().clear();
    CALLS.lock().unwrap().clear();
    g
}
fn cpu0() -> *mut PerCpu {
    std::ptr::addr_of_mut!(PER_CPU) as *mut PerCpu
}

// ---------------------------------------------------------------- layout and constants

#[test]
fn layouts_and_constants() {
    assert_eq!(std::mem::size_of::<Frame>(), 272);
    assert_eq!(std::mem::offset_of!(Frame, sp), FRAME_SP);
    assert_eq!(std::mem::offset_of!(Frame, elr), FRAME_ELR);
    assert_eq!(std::mem::offset_of!(Frame, spsr), FRAME_SPSR);
    assert_eq!(ESR_SVC0, SVC0);
    assert_eq!(ENOSYS as i64, -38);
    assert_eq!((EAGAIN, SEQ_MAX), (u64::MAX, 360));
    assert_eq!(std::mem::size_of::<PerCpu>(), 4096);
    assert_eq!(std::mem::align_of::<PerCpu>(), 4096);
    assert_eq!(
        std::mem::offset_of!(PerCpu, ksp),
        0,
        "asm uses [TPIDR_EL1, #0]"
    );
    assert_eq!(
        std::mem::size_of_val(unsafe { &*std::ptr::addr_of!(PER_CPU) }),
        8 * 4096
    );
    // all-zero initial value (BSS)
    let z = PerCpu::new();
    let bytes: &[u8; 4096] = unsafe { &*(&z as *const PerCpu as *const [u8; 4096]) };
    assert!(bytes.iter().all(|&b| b == 0));
    let s = Sched::new();
    let sb: &[u8] = unsafe {
        std::slice::from_raw_parts(
            &s as *const Sched as *const u8,
            std::mem::size_of::<Sched>(),
        )
    };
    assert!(sb.iter().all(|&b| b == 0));
    // exact messages
    assert_eq!(msg(1), 0x1_0000_5a5b);
    assert_eq!(msg(64), (64 << 32) | (64 ^ 0x5a5a));
    assert_eq!(reply(1), 0x1_0000_5a5b ^ 0x55aa);
    for f in 1..=360u64 {
        assert_eq!(msg(f), (f << 32) | (f ^ 0x5a5a), "frame token = msg");
        assert!(msg(f) != 0 && msg(f) != u64::MAX && reply(f) != 0 && reply(f) != u64::MAX);
    }
}

// ---------------------------------------------------------------- single-task dispatcher

#[test]
fn single_services_delegated_only_x0_changes() {
    for n in [1u64, 6, 7, 8] {
        for arg in [0u64, 1, msg(3), u64::MAX] {
            let mut f = frame(n, arg);
            let before = f;
            let mut calls = Vec::new();
            let r = dispatch(&mut f, SVC0, 0xdead, |n, a| {
                calls.push((n, a));
                n * 1000 + a
            });
            assert_eq!(r, None);
            assert_eq!(calls, vec![(n, arg)]);
            assert_eq!(f.x[0], n.wrapping_mul(1000).wrapping_add(arg));
            assert_eq!(f.x[1..], before.x[1..]);
            assert_eq!((f.sp, f.elr, f.spsr), (before.sp, before.elr, before.spsr));
        }
    }
}

#[test]
fn single_exit_enosys_faults() {
    for code in [0u64, 0x11, 3, u64::MAX] {
        let mut f = frame(4, code);
        let before = f;
        assert_eq!(
            dispatch(&mut f, SVC0, 0, |_, _| panic!()),
            Some(UserOutcome::Exited(code))
        );
        assert_eq!(f, before);
    }
    for n in [0u64, 2, 3, 5, 11, 63, 1 << 32 | 1, 1 << 32 | 4, u64::MAX] {
        let mut f = frame(n, 7);
        let before = f;
        assert_eq!(dispatch(&mut f, SVC0, 0, |_, _| panic!("n={n:#x}")), None);
        assert_eq!(f.x[0], ENOSYS);
        assert_eq!(f.x[1..], before.x[1..]);
    }
    let cases: &[(u64, u64, u64)] = &[
        (0x5600_0001, 0x99, 0),
        (0x5600_ffff, 0x99, 0),
        (SVC0 | 1 << 32, 0x99, 0),
        (0x5400_0000, 0x99, 0),
        (0x9200_0047, 0x4020_0000, 0x4020_0000),
        (0x8200_000f, 0x4027_9000, 0x4027_9000),
        (0x6232_0c00, 0x1234, 0),
        (0xf200_0000, 0x77, 0),
    ];
    for &(esr, far, want) in cases {
        let mut f = frame(1, 3);
        let before = f;
        let r = dispatch(&mut f, esr, far, |_, _| panic!());
        assert_eq!(
            r,
            Some(UserOutcome::Faulted {
                ec: (esr >> 26) & 0x3f,
                iss: esr & 0x1ff_ffff,
                esr,
                elr: before.elr,
                far: want
            })
        );
        assert_eq!(f, before);
    }
    for spsr in [0x4u64, 0x5, 0x10, 0x1f] {
        let mut f = frame(1, 1);
        f.spsr = spsr;
        assert!(matches!(
            dispatch(&mut f, SVC0, 0, |_, _| panic!()),
            Some(UserOutcome::Faulted { ec: 0x15, .. })
        ));
    }
}

#[test]
fn single_glue_per_cpu() {
    let _g = lock();
    SLOT.store(5, SeqCst);
    let mut f = frame(8, 0);
    assert_eq!(sync_entry(&mut f, SVC0, 0), 0);
    assert_eq!(f.x[0], 0xA000 + 0x800);
    let mut f = frame(4, 0x22);
    assert_eq!(sync_entry(&mut f, SVC0, 0), 1);
    unsafe {
        let c = cpu0().add(5);
        assert_eq!(
            ((*c).out_kind, (*c).out[0]),
            (1, 0x22),
            "outcome kept in slot 5 only"
        );
        assert_eq!((*cpu0()).out_kind, 0);
        (*c).out_kind = 0;
    }
    // per-CPU IRQ counts and storm guard; no scheduling outside pair mode
    let before = irq_count();
    let mut f = frame(0, 0);
    let fb = f;
    assert_eq!(
        irq_entry(&mut f, || {
            TICKS.fetch_add(1, SeqCst);
            0
        }),
        0
    );
    assert_eq!(f, fb);
    assert_eq!(irq_entry(&mut f, || 1), 0);
    assert_eq!(f.spsr, fb.spsr | 0x80);
    assert_eq!(irq_count(), before + 2);
    SLOT.store(1, SeqCst);
    assert_eq!(irq_count(), 0, "other CPU unaffected");
    assert!(ROOTS.lock().unwrap().is_empty());
    // host run() never enters EL0 and reports a refused launch, leaving the CPU idle
    let r = unsafe { run(0x4021_0000, 0x4037_8000, 1) };
    assert_eq!(
        r,
        UserOutcome::Faulted {
            ec: 0,
            iss: 0,
            esr: 0,
            elr: 0x4021_0000,
            far: 0
        }
    );
    unsafe { assert_eq!((*cpu0().add(1)).mode, MODE_IDLE) };
    assert_eq!(*CALLS.lock().unwrap(), vec![(8, 0)]);
}

#[test]
fn pair_refusals() {
    let _g = lock();
    SLOT.store(3, SeqCst);
    assert_eq!(
        unsafe { pair(A, SPA, B, SPB, u64::MAX) },
        (u64::MAX, u64::MAX, u64::MAX, u64::MAX)
    );
    SLOT.store(0, SeqCst);
    unsafe { (*cpu0()).mode = MODE_RUN };
    assert_eq!(
        unsafe { pair(A, SPA, B, SPB, u64::MAX) }.0,
        u64::MAX,
        "nested refused"
    );
    unsafe { (*cpu0()).mode = MODE_IDLE };
    // host: el0_enter unavailable -> refused, state scrubbed and idle
    assert_eq!(
        unsafe { pair(A, SPA, B, SPB, u64::MAX) },
        (u64::MAX, u64::MAX, u64::MAX, u64::MAX)
    );
    unsafe {
        assert_eq!((*cpu0()).mode, MODE_IDLE);
        assert_eq!((*cpu0()).sched, Sched::new());
    }
}

// ---------------------------------------------------------------- IPC rules (pure)

fn fresh() -> Sched {
    let mut s = Sched::new();
    s.start(B, SPB, u64::MAX);
    s
}

#[test]
fn ipc_main_phase_lockstep() {
    let mut s = fresh();
    for i in 1..=64u64 {
        assert_eq!(s.recv(1), EAGAIN);
        assert_eq!(s.send(0, msg(i)), 0);
        assert_eq!(s.send(0, msg(i + 1)), EAGAIN, "slot full");
        assert_eq!(s.recv(0), EAGAIN);
        assert_eq!(s.recv(1), msg(i));
        assert_eq!(s.send(1, reply(i)), 0);
        assert_eq!(s.send(1, reply(i)), EINVAL, "no double reply");
        s.ipc.bad = 0;
        assert_eq!(s.recv(0), reply(i));
    }
    assert_eq!(
        s.ipc,
        Ipc {
            a_sent: 64,
            a_got: 64,
            b_got: 64,
            b_replied: 64,
            ..Default::default()
        }
    );
    s.t[0].exit = 0x11;
    s.t[1].exit = 0x22;
    s.preempts = 9;
    assert_eq!(s.result(), (0x11, 0x22, 64, 9));
}

#[test]
fn ipc_frame_phase_no_replies() {
    let mut s = fresh();
    for f in 1..=360u64 {
        assert_eq!(s.send(0, (f << 32) | (f ^ 0x5a5a)), 0);
        assert_eq!(s.recv(1), (f << 32) | (f ^ 0x5a5a));
    }
    assert_eq!(s.send(0, msg(361)), EINVAL, "beyond sequence");
    assert_eq!(s.result().2, u64::MAX);
    let mut s = fresh();
    for f in 1..=360u64 {
        s.send(0, msg(f));
        s.recv(1);
    }
    assert_eq!(
        (s.ipc.bad, s.result().2),
        (0, 0),
        "no A RECV, zero roundtrips"
    );
}

#[test]
fn ipc_negative_cases() {
    // each case starts fresh and must record a violation with EINVAL and change no slot
    let cases: Vec<(&str, Box<dyn Fn(&mut Sched) -> u64>)> = vec![
        ("A payload 0", Box::new(|s| s.send(0, 0))),
        ("A payload MAX", Box::new(|s| s.send(0, u64::MAX))),
        ("A skips seq", Box::new(|s| s.send(0, msg(2)))),
        ("A sends reply form", Box::new(|s| s.send(0, reply(1)))),
        (
            "A low bits not masked",
            Box::new(|s| s.send(0, msg(1) | 1 << 20)),
        ),
        (
            "A repeats seq",
            Box::new(|s| {
                s.send(0, msg(1));
                s.recv(1);
                s.send(0, msg(1))
            }),
        ),
        ("B replies before recv", Box::new(|s| s.send(1, reply(1)))),
        (
            "B sends request form",
            Box::new(|s| {
                s.send(0, msg(1));
                s.recv(1);
                s.send(1, msg(1))
            }),
        ),
        (
            "B wrong reply",
            Box::new(|s| {
                s.send(0, msg(1));
                s.recv(1);
                s.send(1, reply(2))
            }),
        ),
        (
            "B payload 0",
            Box::new(|s| {
                s.send(0, msg(1));
                s.recv(1);
                s.send(1, 0)
            }),
        ),
        (
            "B replies twice",
            Box::new(|s| {
                s.send(0, msg(1));
                s.recv(1);
                s.send(1, reply(1));
                s.recv(0);
                s.send(1, reply(1))
            }),
        ),
        (
            "B replies to old after next recv",
            Box::new(|s| {
                s.send(0, msg(1));
                s.recv(1);
                s.send(0, msg(2));
                s.recv(1);
                s.send(1, reply(1))
            }),
        ),
    ];
    for (name, f) in cases {
        let mut s = fresh();
        let r = f(&mut s);
        assert_eq!(r, EINVAL, "{name}");
        assert!(s.ipc.bad > 0, "{name}");
        assert_eq!(s.result().2, u64::MAX, "{name}");
    }
    // EAGAIN never changes state
    let mut s = fresh();
    let before = s;
    assert_eq!(s.recv(0), EAGAIN);
    assert_eq!(s.recv(1), EAGAIN);
    assert_eq!(s, before);
    s.send(0, msg(1));
    let before = s;
    assert_eq!(s.send(0, msg(2)), EAGAIN);
    assert_eq!(s, before);
    // B may skip a reply in the protocol, but then A's RECV is not verified (needs reply 1)
    let mut s = fresh();
    s.send(0, msg(1));
    s.recv(1);
    s.send(0, msg(2));
    s.recv(1);
    assert_eq!(s.send(1, reply(2)), EINVAL, "reply 1 still owed");
    // A RECV only verified against its outstanding request: forged slot content is refused
    let mut s = fresh();
    s.ipc.ba = reply(1);
    assert_eq!(s.recv(0), EINVAL, "reply without request");
    assert_eq!((s.ipc.a_got, s.ipc.ba), (0, 0));
}

// ---------------------------------------------------------------- scheduler (pure)

#[test]
fn scheduler_switching_rules() {
    let mut s = Sched::new();
    s.start(B, SPB, 1000);
    assert_eq!(
        s.t[1].f,
        Frame {
            x: [0; 31],
            sp: SPB as u64,
            elr: B as u64,
            spsr: 0
        }
    );
    let mut f = frame(0, 0);
    let fa = f;
    let mut tp = 0x7a;
    // IRQ without a new tick never switches
    assert_eq!(s.on_irq(&mut f, &mut tp, false, 10), Step::Resume);
    assert_eq!((f, tp, s.preempts), (fa, 0x7a, 0));
    // syscalls never switch, even EAGAIN polls
    f.x[8] = SYS_IPC_RECV;
    f.x[0] = 0;
    assert_eq!(s.on_sync(&mut f, &mut tp, SVC0, 11, 0), Step::Resume);
    assert_eq!(f.x[0], EAGAIN);
    assert_eq!(
        (&f.x[1..8], &f.x[9..]),
        (&fa.x[1..8], &fa.x[9..]),
        "only x0 changed (x8 set by test)"
    );
    assert_eq!((f.sp, f.elr, f.spsr), (fa.sp, fa.elr, fa.spsr));
    f.x[0] = fa.x[0];
    f.x[8] = fa.x[8];
    // new tick: full context exchange, TPIDR_EL0 swapped, stored copy scrubbed
    assert_eq!(
        s.on_irq(&mut f, &mut tp, true, 12),
        Step::Switch { asid: 2 }
    );
    assert_eq!(
        f,
        Frame {
            x: [0; 31],
            sp: SPB as u64,
            elr: B as u64,
            spsr: 0
        }
    );
    assert_eq!((tp, s.preempts, s.cur), (0, 1, 1));
    assert_eq!(s.t[0].f, fa);
    assert_eq!(s.t[0].tpidr, 0x7a);
    assert_eq!(
        s.t[1].f,
        Frame {
            x: [0; 31],
            sp: 0,
            elr: 0,
            spsr: 0
        }
    );
    f.x[5] = 0xbbbb;
    tp = 0xb7;
    assert_eq!(
        s.on_irq(&mut f, &mut tp, true, 13),
        Step::Switch { asid: 1 }
    );
    assert_eq!((f, tp), (fa, 0x7a));
    assert_eq!(s.t[1].f.x[5], 0xbbbb);
    assert_eq!(s.t[0].f.x, [0; 31], "no stale copy of the running task");
    // WHOAMI / CLOCK / unknown / bad args
    for (n, x0, want) in [
        (SYS_WHOAMI, 0, 0),
        (SYS_CLOCK, 0, 14),
        (2, 0, ENOSYS),
        (99, 0, ENOSYS),
    ] {
        f.x[8] = n;
        f.x[0] = x0;
        assert_eq!(s.on_sync(&mut f, &mut tp, SVC0, 14, 0), Step::Resume);
        assert_eq!(f.x[0], want, "n {n}");
    }
    for n in [SYS_WHOAMI, SYS_IPC_RECV] {
        f.x[8] = n;
        f.x[0] = 1;
        s.on_sync(&mut f, &mut tp, SVC0, 14, 0);
        assert_eq!(f.x[0], EINVAL);
    }
    // A exits: B dispatched immediately, not counted as preemption
    f.x[8] = SYS_EXIT;
    f.x[0] = 0x11;
    let p = s.preempts;
    assert_eq!(
        s.on_sync(&mut f, &mut tp, SVC0, 15, 0),
        Step::Switch { asid: 2 }
    );
    assert_eq!((s.preempts, s.t[0].exit, s.t[0].alive), (p, 0x11, 0));
    assert_eq!(f.x[5], 0xbbbb);
    assert_eq!(tp, 0xb7);
    // with only B alive, ticks no longer switch
    assert_eq!(s.on_irq(&mut f, &mut tp, true, 16), Step::Resume);
    // B faults: done
    assert_eq!(s.on_sync(&mut f, &mut tp, 0x9200_0047, 17, 0), Step::Done);
    assert_eq!(
        s.result(),
        (0x11, u64::MAX, u64::MAX, p),
        "bad args above counted as violations"
    );
    assert_eq!(s.t[1].esr, 0x9200_0047);
}

#[test]
fn scheduler_deadline_and_faults() {
    let mut s = Sched::new();
    s.start(B, SPB, 50);
    let mut f = frame(SYS_CLOCK, 0);
    let mut tp = 0;
    assert_eq!(s.on_sync(&mut f, &mut tp, SVC0, 50, 0), Step::Done);
    assert_eq!(s.result(), (u64::MAX, u64::MAX, 0, 0));
    let mut s = Sched::new();
    s.start(B, SPB, 50);
    assert_eq!(
        s.on_irq(&mut f, &mut tp, true, 60),
        Step::Done,
        "deadline wins over tick"
    );
    assert_eq!(s.preempts, 0);
    // A faults (svc #1): B runs, A reports MAX
    let mut s = Sched::new();
    s.start(B, SPB, 50);
    let mut f = frame(SYS_EXIT, 0);
    assert_eq!(
        s.on_sync(&mut f, &mut tp, 0x5600_0001, 1, 0),
        Step::Switch { asid: 2 }
    );
    assert_eq!((s.t[0].exit, s.t[0].esr), (u64::MAX, 0x5600_0001));
    // non-EL0 SPSR is a fault, never resumed
    let mut f = frame(SYS_EXIT, 0x22);
    f.spsr = 0x5;
    assert_eq!(s.on_sync(&mut f, &mut tp, SVC0, 2, 0), Step::Done);
    assert_eq!(s.result().1, u64::MAX);
}

// ---------------------------------------------------------------- glue + simulated EL0 pair

/// Process programs. All state lives in registers: x19 = sequence-1, x20 = phase, x21 = spin.
/// Returns Some((x8, x0)) to issue an SVC this step, None to spin.
fn step_prog(f: &mut Frame, frames: bool, evil: bool) -> Option<(u64, u64)> {
    let is_a = f.elr == A as u64;
    let i = f.x[19] + 1;
    if f.x[21] > 0 {
        f.x[21] -= 1; // bounded busy-loop between EAGAIN retries
        return None;
    }
    let _ = frames;
    let (n, x0) = match (is_a, f.x[20]) {
        (_, 9) => (SYS_EXIT, f.x[22]),
        (true, 0) => (SYS_IPC_SEND, msg(i)),
        (true, 1) => (SYS_IPC_RECV, 0),
        (false, 0) => (SYS_IPC_RECV, 0),
        (false, _) => (
            SYS_IPC_SEND,
            if evil && i == 7 {
                reply(i) ^ 1
            } else {
                reply(i)
            },
        ),
        _ => (SYS_EXIT, 0x8f),
    };
    f.x[8] = n;
    f.x[0] = x0;
    Some((n, x0))
}

/// Consume the SVC result (only reached when the same task resumes).
fn after_svc(f: &mut Frame, frames: bool) {
    let is_a = f.elr == A as u64;
    let i = f.x[19] + 1;
    let r = f.x[0];
    let limit = if frames { 360 } else { 64 };
    let done = |f: &mut Frame, code| {
        f.x[20] = 9;
        f.x[22] = code;
    };
    if r == EAGAIN {
        f.x[21] = 3;
        return;
    }
    match (is_a, f.x[20], frames) {
        (true, 0, _) if r == 0 => {
            if frames {
                f.x[19] += 1;
                if i == limit {
                    done(f, 0);
                }
            } else {
                f.x[20] = 1;
            }
        }
        (true, 1, _) if r == reply(i) => {
            f.x[19] += 1;
            f.x[20] = 0;
            if i == limit {
                done(f, 0x11);
            }
        }
        (false, 0, _) if r == msg(i) => {
            if frames {
                f.x[19] += 1;
                if i == limit {
                    done(f, 0);
                }
            } else {
                f.x[20] = 1;
            }
        }
        (false, 1, false) if r == 0 => {
            f.x[19] += 1;
            f.x[20] = 0;
            if i == limit {
                done(f, 0x22);
            }
        }
        (_, 9, _) => {}
        _ => done(f, if is_a { 0x81 } else { 0x82 }),
    }
}

/// Drive the real sync_entry/irq_entry glue with a timer tick every `period` steps.
fn simulate(frames: bool, evil: bool, period: u64, deadline: u64) -> ((u64, u64, u64, u64), u64) {
    unsafe {
        (*cpu0()).sched.start(B, SPB, deadline);
        (*cpu0()).mode = MODE_PAIR;
    }
    set_tpidr_el0(0);
    let mut f = Frame {
        x: [0; 31],
        sp: SPA as u64,
        elr: A as u64,
        spsr: 0,
    };
    let mut asid = 1usize;
    let mut steps = 0u64;
    let mut switches = 0;
    let res = loop {
        steps += 1;
        NOW.fetch_add(1, SeqCst);
        assert!(steps < 5_000_000, "simulation stuck");
        // EL0 writes its own TPIDR_EL0 every step; the kernel must keep it per task
        let mine = if f.elr == A as u64 { 0xAAAA } else { 0xBBBB };
        if tpidr_el0() != 0 {
            assert_eq!(tpidr_el0(), mine, "TPIDR_EL0 leaked across tasks");
        }
        set_tpidr_el0(mine);
        assert_eq!(
            asid,
            if f.elr == A as u64 { 1 } else { 2 },
            "root matches running task"
        );
        if steps % period == 0 {
            let r = irq_entry(&mut f, || {
                TICKS.fetch_add(1, SeqCst);
                0
            });
            if let Some(&a) = ROOTS.lock().unwrap().last() {
                if a != asid {
                    asid = a;
                    switches += 1;
                }
            }
            if r == 1 {
                break unsafe { (*cpu0()).sched.result() };
            }
            continue;
        }
        if let Some(_) = step_prog(&mut f, frames, evil) {
            let me = f.elr;
            let r = sync_entry(&mut f, SVC0, 0);
            if let Some(&a) = ROOTS.lock().unwrap().last() {
                asid = a;
            }
            if r == 1 {
                break unsafe { (*cpu0()).sched.result() };
            }
            if f.elr == me {
                after_svc(&mut f, frames);
            }
        }
    };
    unsafe {
        (*cpu0()).mode = MODE_IDLE;
    }
    (res, switches)
}

#[test]
fn simulated_pair_main_phase() {
    let _g = lock();
    for period in [7u64, 50, 333, 4096] {
        ROOTS.lock().unwrap().clear();
        let (r, sw) = simulate(false, false, period, u64::MAX);
        assert_eq!((r.0, r.1, r.2), (0x11, 0x22, 64), "period {period}");
        assert!(r.3 > 0 && r.3 == sw, "preempts {} switches {sw}", r.3);
    }
}

#[test]
fn simulated_pair_frame_phase() {
    let _g = lock();
    let (r, _) = simulate(true, false, 41, u64::MAX);
    assert_eq!(r, (0, 0, 0, r.3));
    assert!(r.3 > 0);
}

#[test]
fn simulated_pair_violation_and_deadline() {
    let _g = lock();
    // B corrupts reply 7: kernel refuses it (EINVAL), B exits 0x82, A waits until the deadline
    let start = NOW.load(SeqCst);
    let (r, _) = simulate(false, true, 41, start + 200_000);
    assert_eq!(r, (u64::MAX, 0x82, u64::MAX, r.3));
}

#[test]
fn simulated_pair_deadline() {
    let _g = lock();
    let start = NOW.load(SeqCst);
    let (r, _) = simulate(false, false, 41, start + 500);
    assert_eq!((r.0, r.1), (u64::MAX, u64::MAX));
    assert!(r.2 < 64);
}

// ---------------------------------------------------------- static checks on the assembly

fn asm_src() -> String {
    let s = include_str!("../src/user_rt.rs");
    s[s.find("global_asm!(").unwrap()..].to_string()
}

fn block<'a>(s: &'a str, label: &str) -> Vec<&'a str> {
    let mut out = Vec::new();
    let mut on = false;
    for l in s.lines().map(|l| l.trim()) {
        if !on {
            on = l == label || l == format!("{label}:");
            continue;
        }
        let is_label = l.ends_with(':') && l != "9:";
        if is_label || l.starts_with(".size") || l == ".endm" || l.starts_with("\"#") {
            break;
        }
        if !l.is_empty() && !l.starts_with(".balign") {
            out.push(l);
        }
    }
    assert!(on && !out.is_empty(), "{label}");
    out
}

#[test]
fn asm_entry_scrubs_masks_and_uses_per_cpu() {
    let s = asm_src();
    let b = block(&s, "el0_enter");
    assert_eq!(&b[..2], &["mrs x9, daif", "msr daifset, #0xf"]);
    let eret = b.iter().position(|l| *l == "eret").unwrap();
    let pre = &b[..eret];
    for r in 1..=30 {
        assert!(
            pre.contains(&format!("mov x{r}, xzr").as_str()),
            "x{r} not cleared"
        );
    }
    for l in [
        "mov x0, x2",
        "msr sp_el0, x1",
        "msr elr_el1, x0",
        "msr spsr_el1, xzr",
        "msr tpidr_el0, xzr",
        "msr tpidrro_el0, xzr",
    ] {
        assert!(pre.contains(&l), "missing {l}");
    }
    assert_eq!(pre[eret - 1], "clrex");
    let p = |l: &str| pre.iter().position(|x| *x == l).unwrap();
    assert!(p("msr elr_el1, x0") < p("mov x0, x2") && p("msr sp_el0, x1") < p("mov x1, xzr"));
    assert!(p("mov x0, x2") < p("mov x2, xzr"));
    // refusals before touching the stack: SPSel, TPIDR_EL1, nesting, alignment
    let sub = p("sub sp, sp, #112");
    for l in [
        "mrs x10, spsel",
        "mrs x11, tpidr_el1",
        "cbz x11, 9f",
        "ldr x12, [x11]",
        "cbnz x12, 9f",
        "tst x10, #15",
    ] {
        assert!(p(l) < sub, "{l}");
    }
    // saved SP goes to this CPU's PER_CPU slot only
    assert!(p("str x10, [x11]") > p("stp x30, x9, [sp, #96]"));
    assert_eq!(&b[eret + 1..eret + 3], &["dsb nsh", "isb"]);
}

#[test]
fn asm_every_eret_has_clrex_and_barrier() {
    let s = asm_src();
    let lines: Vec<&str> = s.lines().map(|l| l.trim()).collect();
    let n = lines
        .iter()
        .enumerate()
        .filter(|(i, l)| {
            if **l == "eret" {
                assert_eq!(lines[i - 1], "clrex");
                assert_eq!((lines[i + 1], lines[i + 2]), ("dsb nsh", "isb"));
                true
            } else {
                false
            }
        })
        .count();
    assert_eq!(n, 2);
}

#[test]
fn asm_save_restore_and_irq_unwind() {
    let s = asm_src();
    let save = block(&s, ".macro USER_RT_SAVE");
    let ret = block(&s, "_user_rt_return");
    let mut pairs = 0;
    for l in save.iter().filter(|l| l.starts_with("stp x")) {
        assert!(
            ret.contains(&l.replacen("stp", "ldp", 1).as_str()),
            "no restore for {l}"
        );
        pairs += 1;
    }
    assert_eq!(pairs, 17);
    assert_eq!(save[0], "sub sp, sp, #272");
    assert!(ret.contains(&"add sp, sp, #272"));
    let p = |l: &str| ret.iter().position(|x| *x == l).unwrap();
    assert!(p("msr elr_el1, x10") < p("ldp x10, x11, [sp, #80]"));
    assert!(p("msr sp_el0, x9") < p("ldp x8, x9, [sp, #64]"));
    for e in ["_user_sync", "_user_irq"] {
        let b = block(&s, e);
        let bl = b.iter().position(|l| l.starts_with("bl ")).unwrap();
        assert_eq!(b[0], "USER_RT_SAVE");
        assert_eq!(
            &b[bl + 1..],
            &[
                "msr daifset, #0xf",
                "cbnz x0, _user_rt_unwind",
                "b _user_rt_return"
            ],
            "{e}"
        );
    }
    let u = block(&s, "_user_rt_unwind");
    assert_eq!(
        &u[..4],
        &[
            "mrs x9, tpidr_el1",
            "ldr x10, [x9]",
            "str xzr, [x9]",
            "mov sp, x10"
        ]
    );
    assert_eq!(&u[u.len() - 3..], &["mov x0, xzr", "msr daif, x9", "ret"]);
    assert!(u.contains(&"ldp x30, x9, [sp, #96]") && u.contains(&"add sp, sp, #112"));
}

#[test]
fn asm_position_independent_no_globals() {
    let s = asm_src();
    let body = &s[..s.find("\"#").unwrap()];
    for bad in [
        "ldr x9, =",
        "=_",
        ".quad",
        ".xword",
        ".8byte",
        "movz",
        "movk",
        "blr",
        "br x",
        "adrp",
        ".bss",
        ".data",
    ] {
        assert!(!body.contains(bad), "found {bad}");
    }
    for g in [
        ".global el0_enter",
        ".global _user_sync",
        ".global _user_irq",
    ] {
        assert!(body.contains(g));
    }
    let src = include_str!("../src/user_rt.rs");
    assert!(!src.contains("exit_stamp("), "no V7 hook left");
    assert!(src.contains("#[no_mangle]\npub static mut PER_CPU"));
}
