//! One producer (CPU0) and one selected receiver. Only a fresh SGI may release
//! remote work. The issuer owns request/token, the recipient owns ack and result.
use crate::{
    anim, arch, board, irq,
    pace::{Clock, Stream},
    program, read_cntfrq_el0, read_cntpct_el0 as now, smp,
    tasks::{self, entry},
    user_rt::{self, UserOutcome},
    LogBuf,
};
use core::{
    arch::asm,
    ptr::read_volatile,
    sync::atomic::{
        AtomicU64 as Atom,
        Ordering::{Acquire, Relaxed, Release},
    },
};
const FAIL: u64 = u64::MAX;
use crate::live::{self, payload, Call, COMMIT, CONTROL, WHO};
#[repr(C, align(128))]
struct Lane {
    identity: Atom,
    permission: Atom,
    result: Atom,
    ticket: Atom,
    ack: Atom,
    wakeups: Atom,
    start: Atom,
    end: Atom,
    lower: Atom,
}
impl Lane {
    const fn empty() -> Self {
        Self {
            identity: Atom::new(0),
            permission: Atom::new(0),
            result: Atom::new(0),
            ticket: Atom::new(0),
            ack: Atom::new(0),
            wakeups: Atom::new(0),
            start: Atom::new(0),
            end: Atom::new(0),
            lower: Atom::new(0),
        }
    }
}
static LANES: [Lane; 8] = [const { Lane::empty() }; 8];
static REQUEST: Atom = Atom::new(0);
static TOKEN: Atom = Atom::new(0);
static TARGET: Atom = Atom::new(0);
static RECEIVED: Atom = Atom::new(0);
static LIMIT: Atom = Atom::new(0);
fn relax() {
    unsafe { asm!("yield", options(nomem, nostack, preserves_flags)) }
}
fn wait(limit: u64, mut ready: impl FnMut() -> bool) -> bool {
    for _ in 0..5_000_000 {
        if ready() {
            return true;
        }
        if now() >= limit {
            return false;
        }
        relax();
    }
    false
}
// The two runnable IPC contexts use their own scheduler mailbox. These
// capabilities exist only while running the indicated one-shot entry.
pub fn service(n: u64, arg: u64) -> u64 {
    let i = crate::slot();
    let Some(s) = LANES.get(i) else { return FAIL };
    let permission = s.permission.load(Relaxed);
    let f = REQUEST.load(Acquire);
    let tag = arch::ttbr();
    let root = if tag == arch::tag(1) {
        1
    } else if tag == arch::tag(2) {
        2
    } else {
        0
    };
    let peer = TARGET.load(Acquire);
    let call = live::permit(i, root, permission, peer, f, n, arg);
    if call == Call::Deny {
        return FAIL;
    }
    s.permission.store(0, Relaxed);
    match call {
        Call::Identify => i as u64,
        Call::Begin => {
            if f != 0 {
                let limit = LIMIT.load(Acquire);
                // Both live calls have actually entered their user vectors before timing.
                // The IPC token is private to this request. Never spin for an absent peer.
                if root == 1 {
                    TOKEN.store(payload(f), Release);
                    if peer != 0 && !wait(limit, || RECEIVED.load(Acquire) == f) {
                        return FAIL;
                    }
                } else {
                    if !wait(limit, || TOKEN.load(Acquire) == payload(f)) {
                        return FAIL;
                    }
                    RECEIVED.store(f, Release);
                }
            }
            s.permission.store(COMMIT + permission, Relaxed);
            program::begin(root, arg)
        }
        Call::Commit => program::submit(root, arg),
        Call::Deny => FAIL,
    }
}
pub fn withhold(kind: u64) -> bool {
    if crate::slot() != 0 || REQUEST.load(Acquire) != 0 {
        return false;
    }
    LANES[0].permission.store(CONTROL, Relaxed);
    let result = tasks::invoke(1, entry!("user_a_anim_frame"), 1);
    matches!(result, UserOutcome::Exited(n) if n==kind)
        && LANES[0].permission.load(Relaxed) == 0
        && arch::ttbr() == arch::tag(0)
}
fn worker(slot: usize) {
    let s = &LANES[slot];
    let id = 1 + slot % 2;
    let pc = if id == 1 {
        entry!("user_a_worker")
    } else {
        entry!("user_smp_worker")
    };
    s.permission.store(WHO, Relaxed);
    let ok = matches!(tasks::invoke(id,pc,0),UserOutcome::Exited(n) if n==slot as u64)
        && s.permission.load(Relaxed) == 0
        && arch::ttbr() == arch::tag(0);
    s.identity.store(if ok { id as u64 } else { FAIL }, Release);
}
pub fn interrupt(slot: usize) {
    let f = REQUEST.load(Acquire);
    let s = &LANES[slot];
    if live::ticket(slot, TARGET.load(Acquire), f, s.ack.load(Acquire)) {
        s.wakeups.store(s.wakeups.load(Relaxed) + 1, Relaxed);
        s.ticket.store(f, Release);
    }
}
fn draw_b(slot: usize, f: u64) {
    let s = &LANES[slot];
    if !program::prepare(2, f, 0) {
        s.result.store(0, Relaxed);
        s.ack.store(f, Release);
        return;
    }
    s.permission.store(WHO + f, Relaxed);
    s.start.store(now(), Relaxed);
    let ok = matches!(
        tasks::invoke(2, entry!("user_b_anim_frame"), f),
        UserOutcome::Exited(0)
    ) && program::completed(2, 0)
        && RECEIVED.load(Acquire) == f
        && arch::ttbr() == arch::tag(0);
    s.end.store(now(), Relaxed);
    s.result.store(ok as u64, Relaxed);
    s.lower.store(user_rt::irq_count(), Relaxed);
    s.ack.store(f, Release);
}
pub fn poll(slot: usize) {
    let s = &LANES[slot];
    if s.identity.load(Relaxed) == 0 {
        worker(slot);
        return;
    }
    let f = s.ticket.load(Acquire);
    if f != 0 && f == s.ack.load(Relaxed) + 1 {
        draw_b(slot, f)
    } else {
        relax()
    }
}
pub fn clean_slot(slot: usize) {
    arch::clean_range(arch::cpu_ptr(slot), 4096);
    arch::clean_range(&LANES[slot] as *const Lane as usize, 128);
    if slot as u64 == TARGET.load(Acquire) {
        program::clean_b();
        arch::clean_range(arch::canvas(2), 0x80000);
    }
}
struct Source(bool);
impl Clock for Source {
    fn time(&self) -> u64 {
        now()
    }
    fn irqs(&self) -> u64 {
        irq::count()
    }
    fn edge(&self) -> u32 {
        if self.0 {
            0
        } else {
            unsafe { read_volatile(crate::screen::FRAME as *const u32) }
        }
    }
    fn line(&self) -> u32 {
        if self.0 {
            0
        } else {
            unsafe { read_volatile(crate::screen::LINE as *const u32) }
        }
    }
    fn relax(&mut self) {
        relax()
    }
}
pub struct Team {
    mask: u32,
    peer: usize,
    mpidr: u64,
    virt: bool,
    expected: usize,
    a: u64,
    b: u64,
    messages: u64,
    overlap: u64,
}
impl Team {
    pub fn new(mask: u32, t: board::Topology, virt: bool) -> Self {
        let peer = live::receiver(mask);
        Self {
            mask,
            peer,
            mpidr: t.ids[peer],
            virt,
            expected: t.n,
            a: 0,
            b: 0,
            messages: 0,
            overlap: 0,
        }
    }
    pub fn init(&mut self, log: &mut LogBuf) -> bool {
        worker(0);
        let mut pass = 0u32;
        let limit = now() + read_cntfrq_el0() / 4;
        for i in 0..self.expected {
            if self.mask & (1 << i) == 0 {
                continue;
            }
            let s = &LANES[i];
            let _ = wait(limit, || s.identity.load(Acquire) != 0);
            let status = s.identity.load(Acquire);
            smp::put(log, i, b"el0_asid", status);
            if status == 1 + (i % 2) as u64 {
                pass |= 1 << i
            }
        }
        log.value(b"smp_el0_mask", pass as u64);
        log.value(b"proc_b_cpu", self.peer as u64);
        let a = arch::canvas(1);
        let b = arch::canvas(2);
        if pass != self.mask
            || b - a != 0x8a000
            || a & 4095 != 0
            || b & 4095 != 0
            || anim::AX + 512 > anim::BX
            || anim::BX + 512 > 1920
            || anim::Y + 256 > 1080
            || anim::Y < 500
        {
            return false;
        }
        TARGET.store(self.peer as u64, Release);
        let fb = tasks::surface(self.virt) as *mut u32;
        // The proof routine gates entry here on the six enforced badge groups.
        unsafe { anim::chrome(fb, 63, pass.count_ones() as usize, self.expected) }
        crate::dsb_sy();
        let bg = unsafe { read_volatile(fb) };
        let expected = unsafe { read_volatile(fb.add(1)) };
        log.value(b"background", bg as u64);
        bg == expected
            && (0..300).any(|x| unsafe { read_volatile(fb.add((x + 250) * 1920 + 680)) != bg })
    }
    fn frame(&mut self, f: u64, limit: u64) -> bool {
        let receiver = &LANES[self.peer];
        if receiver.ack.load(Acquire) != f - 1 || RECEIVED.load(Acquire) != f - 1 {
            return false;
        }
        if !program::prepare(1, f, 0) {
            return false;
        }
        LIMIT.store(limit, Release);
        REQUEST.store(f, Release);
        if self.peer != 0 && !irq::send_sgi(self.mpidr, 1) {
            return false;
        }
        LANES[0].permission.store(f, Relaxed);
        let begin = now();
        let ok = matches!(
            tasks::invoke(1, entry!("user_a_anim_frame"), f),
            UserOutcome::Exited(0)
        ) && program::completed(1, 0)
            && TOKEN.load(Acquire) == payload(f)
            && arch::ttbr() == arch::tag(0);
        let end = now();
        if !ok {
            return false;
        }
        self.a += 1;
        // No started worker is reassigned to a different CPU on frame timeout.
        // With no secondary available, run both isolated tasks serially.
        if self.peer == 0 {
            draw_b(0, f)
        }
        if !wait(limit, || receiver.ack.load(Acquire) == f) || receiver.result.load(Relaxed) != 1 {
            return false;
        }
        self.b += 1;
        if begin < receiver.end.load(Relaxed) && receiver.start.load(Relaxed) < end {
            self.overlap += 1
        }
        if RECEIVED.load(Acquire) != f {
            return false;
        }
        self.messages += 1;
        true
    }
    pub fn run(&mut self, log: &mut LogBuf) -> bool {
        let mut clock = Source(self.virt);
        let hz = read_cntfrq_el0();
        let mut s = Stream::new(&clock, hz, self.virt);
        let a = arch::canvas(1) as *const u32;
        let b = arch::canvas(2) as *const u32;
        let fb = tasks::surface(self.virt) as *mut u32;
        for f in 1..=360 {
            if !s.wait(&mut clock, f) {
                break;
            }
            if !self.frame(f, s.stamp + hz / 20) || !s.may_present(f) {
                s.timeout = true;
                break;
            }
            let begin = now();
            let ok = unsafe { anim::present(fb, a, b, f) };
            crate::dsb_sy();
            let end = now();
            if !ok {
                s.timeout = true;
                break;
            }
            s.complete(&clock, begin, end);
        }
        // Never read a worker's mutable state after an incomplete dispatch.
        let mut valid = false;
        if s.n == 360 {
            let a_ok = program::report(1, log);
            let b_ok = program::report(2, log);
            valid = a_ok && b_ok;
            if valid {
                unsafe { anim::matched(fb) };
                crate::dsb_sy();
            }
        }
        if s.n != 360 {
            program::report_a_on_error(log);
        }
        let wakeups = LANES[self.peer].wakeups.load(Acquire);
        log.value(b"silver_el0_frames", self.a);
        log.value(b"gold_el0_frames", if self.peer == 6 { self.b } else { 0 });
        log.value(b"proc_b_frames", self.b);
        log.value(b"live_ipc_frames", self.messages);
        log.value(b"live_sgi_rx", wakeups);
        log.value(b"overlapping_calls", self.overlap);
        log.value(b"el0_irq_count", user_rt::irq_count());
        log.value(b"anim_frames", s.n);
        log.value(b"anim_missed_vblanks", s.missed);
        log.value(b"anim_late_draws", s.late);
        log.value(b"anim_end_line_max", s.line as u64);
        log.value(b"present_min_ticks", if s.n == 0 { 0 } else { s.min });
        log.value(b"present_max_ticks", s.max);
        log.value(b"present_total_ticks", s.total);
        log.value(b"anim_ticks", s.span);
        log.value(b"anim_irq_count", s.delivered);
        log.value(b"anim_timeout", s.timeout as u64);
        if s.lost {
            irq::heartbeat_timeout(log)
        }
        let ok = s.ok()
            && valid
            && self.messages == 360
            && (self.peer == 0 || (wakeups == 360 && self.overlap == 360));
        log.value(b"anim_ok", ok as u64);
        ok
    }
}
