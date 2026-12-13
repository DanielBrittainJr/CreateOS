// V8 CPU0 two-process scheduler and strict one-slot IPC. Pure logic: no asm, no crate hooks, so
// the host tests drive it directly. user_rt owns the glue (TTBR0 switch, TPIDR_EL0, per-CPU).
//
// Task 0 = process A (ASID 1), task 1 = process B (ASID 2). The running task's registers live in
// the exception frame on the kernel stack; the waiting task's registers live in `t[other].f`.
// A switch copies the live frame out, the other context in, and zeroes the stored copy, so only
// one copy of each context exists and nothing of the old task stays in the live frame.
//
// Switching rules: only a new timer tick (IRQ) while both tasks are alive preempts (counted).
// When the running task exits or faults the other one is dispatched at once (not counted).
// Every SVC and IRQ first checks the absolute CNTPCT deadline; on expiry all live tasks end with
// exit code u64::MAX.
//
// IPC (pair only): one slot A->B, one slot B->A. msg(n) = (n<<32) | ((n ^ 0x5a5a) & 0xffff),
// reply(n) = msg(n) ^ 0x55aa, n = 1..=SEQ_MAX.
//   A SEND p : p must be msg(a_sent+1)                       else EINVAL (+violation)
//              slot full -> EAGAIN (no state change), else store, a_sent += 1, return 0
//   B RECV 0 : slot empty -> EAGAIN, else take, b_got += 1, return msg(b_got)
//   B SEND p : must be reply(b_got) and b_replied+1 == b_got else EINVAL (+violation)
//              slot full -> EAGAIN, else store, b_replied = b_got, return 0
//   A RECV 0 : slot empty -> EAGAIN, else take; verified iff == reply(a_got+1) and a_got < a_sent
//              -> a_got += 1 (a verified roundtrip) and return it; else EINVAL (+violation)
//   RECV/WHOAMI with x0 != 0, payload 0 or u64::MAX -> EINVAL (+violation).
// Frame tokens (f<<32)|(f^0x5a5a) are msg(f) for f <= 360, so the frame phase (A sends, B only
// receives) uses the same rules.

#![allow(dead_code)]

use crate::user_rt::{
    Frame, ENOSYS, ESR_SVC0, SYS_CLOCK, SYS_EXIT, SYS_IPC_RECV, SYS_IPC_SEND, SYS_WHOAMI,
};

pub const EAGAIN: u64 = u64::MAX;
pub const EINVAL: u64 = (-22i64) as u64;
pub const SEQ_MAX: u64 = 360;
pub const FAILED: u64 = u64::MAX;

pub const fn msg(n: u64) -> u64 {
    (n << 32) | ((n ^ 0x5a5a) & 0xffff)
}
pub const fn reply(n: u64) -> u64 {
    msg(n) ^ 0x55aa
}

const ZERO_FRAME: Frame = Frame {
    x: [0; 31],
    sp: 0,
    elr: 0,
    spsr: 0,
};

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Task {
    pub f: Frame,
    pub tpidr: u64,
    pub alive: u64,
    pub exit: u64,
    pub esr: u64,
    pub elr: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Ipc {
    pub ab: u64,
    pub ba: u64,
    pub a_sent: u64,
    pub a_got: u64,
    pub b_got: u64,
    pub b_replied: u64,
    pub bad: u64,
}

/// All-zero is the idle state (so the per-CPU array stays in BSS).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sched {
    pub t: [Task; 2],
    pub cur: u64,
    pub ipc: Ipc,
    pub deadline: u64,
    pub preempts: u64,
    pub expired: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// Return to the same task (frame possibly updated in x0).
    Resume,
    /// The live frame now holds the other task: select `asid`, swap TPIDR_EL0, return to it.
    Switch { asid: usize },
    /// Both tasks finished (or deadline): unwind to pair()'s caller.
    Done,
}

impl Sched {
    pub const fn new() -> Self {
        const T: Task = Task {
            f: ZERO_FRAME,
            tpidr: 0,
            alive: 0,
            exit: 0,
            esr: 0,
            elr: 0,
        };
        Sched {
            t: [T; 2],
            cur: 0,
            ipc: Ipc {
                ab: 0,
                ba: 0,
                a_sent: 0,
                a_got: 0,
                b_got: 0,
                b_replied: 0,
                bad: 0,
            },
            deadline: 0,
            preempts: 0,
            expired: 0,
        }
    }

    /// Fresh pair: A runs first (entered directly by the caller with x0 = 0), B waits with an
    /// all-zero register file, SP_EL0 = spb, ELR = b, SPSR = EL0t with DAIF clear.
    pub fn start(&mut self, b: usize, spb: usize, deadline: u64) {
        *self = Sched::new();
        self.t[0].alive = 1;
        self.t[1].alive = 1;
        self.t[1].f.sp = spb as u64;
        self.t[1].f.elr = b as u64;
        self.deadline = deadline;
    }

    fn cur(&self) -> usize {
        (self.cur & 1) as usize
    }

    /// (exit A, exit B, verified roundtrips, preempt switches); roundtrips = MAX on violation.
    pub fn result(&self) -> (u64, u64, u64, u64) {
        let rt = if self.ipc.bad != 0 {
            FAILED
        } else {
            self.ipc.a_got
        };
        (self.t[0].exit, self.t[1].exit, rt, self.preempts)
    }

    fn expire(&mut self) -> Step {
        for t in self.t.iter_mut() {
            if t.alive != 0 {
                t.alive = 0;
                t.exit = FAILED;
            }
        }
        self.expired = 1;
        Step::Done
    }

    /// Put the other task into the live frame; `tp` is the live TPIDR_EL0 value.
    fn switch(&mut self, f: &mut Frame, tp: &mut u64) -> Step {
        let c = self.cur();
        let o = c ^ 1;
        self.t[c].f = *f;
        self.t[c].tpidr = *tp;
        *f = self.t[o].f;
        *tp = self.t[o].tpidr;
        self.t[o].f = ZERO_FRAME;
        self.t[o].tpidr = 0;
        self.cur = o as u64;
        Step::Switch { asid: o + 1 }
    }

    /// The running task has ended with `code`: dispatch the other or finish.
    fn end(&mut self, f: &mut Frame, tp: &mut u64, code: u64) -> Step {
        let c = self.cur();
        self.t[c].alive = 0;
        self.t[c].exit = code;
        *f = ZERO_FRAME;
        *tp = 0;
        if self.t[c ^ 1].alive != 0 {
            self.switch(f, tp)
        } else {
            Step::Done
        }
    }

    /// Lower-EL IRQ, after the platform handler ran. `ticked` = a new timer event was counted.
    pub fn on_irq(&mut self, f: &mut Frame, tp: &mut u64, ticked: bool, now: u64) -> Step {
        if now >= self.deadline {
            return self.expire();
        }
        if ticked && self.t[0].alive != 0 && self.t[1].alive != 0 {
            self.preempts += 1;
            return self.switch(f, tp);
        }
        Step::Resume
    }

    /// Lower-EL synchronous exception. `slot` answers SYS_WHOAMI.
    pub fn on_sync(&mut self, f: &mut Frame, tp: &mut u64, esr: u64, now: u64, slot: u64) -> Step {
        if now >= self.deadline {
            return self.expire();
        }
        let c = self.cur();
        if esr != ESR_SVC0 || f.spsr & 0x1f != 0 {
            self.t[c].esr = esr;
            self.t[c].elr = f.elr;
            return self.end(f, tp, FAILED);
        }
        let (n, arg) = (f.x[8], f.x[0]);
        f.x[0] = match n {
            SYS_CLOCK => now,
            SYS_EXIT => return self.end(f, tp, arg),
            SYS_IPC_SEND => self.send(c, arg),
            SYS_IPC_RECV if arg == 0 => self.recv(c),
            SYS_WHOAMI if arg == 0 => slot,
            SYS_IPC_RECV | SYS_WHOAMI => self.bad(),
            _ => ENOSYS,
        };
        Step::Resume
    }

    fn bad(&mut self) -> u64 {
        self.ipc.bad += 1;
        EINVAL
    }

    pub fn send(&mut self, task: usize, p: u64) -> u64 {
        let q = &mut self.ipc;
        if task == 0 {
            let n = q.a_sent + 1;
            if n > SEQ_MAX || p != msg(n) {
                return self.bad();
            }
            if q.ab != 0 {
                return EAGAIN;
            }
            q.ab = p;
            q.a_sent = n;
        } else {
            let n = q.b_got;
            if n == 0 || q.b_replied + 1 != n || p != reply(n) {
                return self.bad();
            }
            if q.ba != 0 {
                return EAGAIN;
            }
            q.ba = p;
            q.b_replied = n;
        }
        0
    }

    pub fn recv(&mut self, task: usize) -> u64 {
        let q = &mut self.ipc;
        if task == 0 {
            if q.ba == 0 {
                return EAGAIN;
            }
            let v = q.ba;
            q.ba = 0;
            let n = q.a_got + 1;
            if n > q.a_sent || v != reply(n) {
                return self.bad();
            }
            q.a_got = n;
            v
        } else {
            if q.ab == 0 {
                return EAGAIN;
            }
            let v = q.ab;
            q.ab = 0;
            let n = q.b_got + 1;
            if v != msg(n) {
                return self.bad();
            }
            q.b_got = n;
            v
        }
    }
}
