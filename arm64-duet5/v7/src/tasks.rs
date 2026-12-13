//! CPU0-only experiment. No saved user pointer is ever dereferenced by a service.
use crate::{
    anim, arch, dsb_sy, irq,
    pace::{self, Clock, Stream},
    read_cntfrq_el0, read_cntpct_el0, screen,
    user_rt::{self, UserOutcome},
    LogBuf,
};
use core::{
    arch::asm,
    ptr::{addr_of_mut, read_volatile},
};
const MOCK: usize = 0x44000000;
const LEN: usize = 0x100000;

macro_rules! addr {
    ($name:literal)=>{{
        let p:usize;
        unsafe { asm!(concat!("adrp {0}, ",$name),concat!("add {0}, {0}, :lo12:",$name),out(reg) p,options(nostack,nomem,preserves_flags)); }
        p
    }}
}
fn now() -> u64 {
    let v;
    unsafe { asm!("isb","mrs {},cntpct_el0","isb",out(reg)v,options(nostack)) }
    v
}
struct Source(bool);
impl Clock for Source {
    fn time(&self) -> u64 {
        read_cntpct_el0()
    }
    fn irqs(&self) -> u64 {
        irq::count()
    }
    fn edge(&self) -> u32 {
        if self.0 {
            0
        } else {
            unsafe { read_volatile(screen::FRAME as *const u32) }
        }
    }
    fn line(&self) -> u32 {
        if self.0 {
            0
        } else {
            unsafe { read_volatile(screen::LINE as *const u32) }
        }
    }
    fn relax(&mut self) {
        unsafe { asm!("yield", options(nostack, nomem, preserves_flags)) }
    }
}
fn surface(virt: bool) -> usize {
    if virt {
        MOCK
    } else {
        screen::FB
    }
}
fn area() -> Option<usize> {
    let (sp, cv, end) = arch::user_area();
    (sp & 4095 == 0
        && sp.checked_add(65536) == Some(cv)
        && cv.checked_add(LEN) == Some(end)
        && anim::X <= 1920 - 1024
        && anim::Y >= 560
        && anim::Y <= 1080 - 256)
        .then_some(cv)
}
fn invoke(pc: usize, arg: u64) -> UserOutcome {
    let (bottom, top, _) = arch::user_area();
    // Disjoint guard and all writable memory are initialized before entering EL0.
    unsafe {
        core::ptr::write_bytes(bottom as *mut u8, 0, top - bottom);
        dsb_sy();
        user_rt::run(pc, top, arg)
    }
}
#[derive(Default)]
struct Ping {
    last: u64,
    min: u64,
    max: u64,
    total: u64,
    count: u64,
}
impl Ping {
    fn mark(&mut self, t: u64) {
        if self.last != 0 {
            let span = t.wrapping_sub(self.last);
            self.count += 1;
            self.min = if self.count == 1 {
                span
            } else {
                self.min.min(span)
            };
            self.max = self.max.max(span);
            self.total = self.total.saturating_add(span);
        }
        self.last = t;
    }
}
enum Phase {
    Idle,
    Pings(Ping),
    Movie {
        virt: bool,
        stream: Option<Stream>,
        first_wait: u64,
    },
}
// Only the synchronous exception handler can borrow PHASE while EL0 runs.
// Timer IRQs use independent atomics. No EL1 reference spans invoke().
static mut PHASE: Phase = Phase::Idle;
fn switch(next: Phase) -> Phase {
    unsafe { core::ptr::replace(addr_of_mut!(PHASE), next) }
}
pub fn exit_stamp(_: u64) {
    let t = now();
    if let Phase::Pings(p) = unsafe { &mut *addr_of_mut!(PHASE) } {
        p.mark(t)
    }
}
pub fn service(n: u64, arg: u64) -> u64 {
    let t = now();
    let bad = u64::MAX;
    match unsafe { &mut *addr_of_mut!(PHASE) } {
        Phase::Pings(p) if n == 5 && arg <= 64 && arg == p.count + 1 + (p.last != 0) as u64 => {
            p.mark(t);
            arg
        }
        Phase::Movie {
            virt,
            stream,
            first_wait,
        } => {
            let mut clock = Source(*virt);
            match n {
                1 => t,
                3 if (1..=360).contains(&arg) => {
                    let s = stream.get_or_insert_with(|| {
                        *first_wait = user_rt::irq_count();
                        Stream::new(&clock, read_cntfrq_el0(), *virt)
                    });
                    // Lower sync vector has already saved ELR/SPSR. Allow EL1h timer preemption
                    // across waits, then close this window before restoring the user frame.
                    unsafe { asm!("msr daifclr,#2", "isb", options(nostack)) }
                    let good = s.wait(&mut clock, arg);
                    unsafe { asm!("msr daifset,#2", "isb", options(nostack)) }
                    if good {
                        0
                    } else {
                        bad
                    }
                }
                2 => {
                    let Some(s) = stream else { return bad };
                    let Some(cv) = area() else { return bad };
                    if !s.may_present(arg) {
                        return bad;
                    }
                    // The user frame is saved. Permit timer service during the NC
                    // copy and readback just as during the preceding wait. EL0
                    // cannot change its canvas until this syscall completes.
                    unsafe { asm!("msr daifclr,#2", "isb", options(nostack)) }
                    let begin = now();
                    let ok = unsafe {
                        anim::present(surface(*virt) as *mut u32, cv as *const u32, arg - 1)
                    };
                    dsb_sy();
                    let end = now();
                    unsafe { asm!("msr daifset,#2", "isb", options(nostack)) }
                    if !ok {
                        return bad;
                    }
                    s.complete(&clock, begin, end);
                    0
                }
                _ => bad,
            }
        }
        _ => bad,
    }
}

fn exited(log: &mut LogBuf, o: UserOutcome) -> u64 {
    match o {
        UserOutcome::Exited(c) => c,
        UserOutcome::Faulted { esr, far, elr, .. } => {
            log.value(b"unexpected_user_esr", esr);
            log.value(b"unexpected_user_elr", elr);
            log.value(b"unexpected_user_far", far);
            u64::MAX
        }
    }
}
pub fn proof(log: &mut LogBuf, base: u64, virt: bool) -> bool {
    let Some(cv) = area() else { return false };
    // This mapping is not in BSS. Zero every byte before *any* user task has access.
    unsafe { core::ptr::write_bytes(cv as *mut u8, 0, LEN) };
    switch(Phase::Pings(Ping::default()));
    let code = exited(log, invoke(addr!("user_ping_main"), 0));
    let Phase::Pings(p) = switch(Phase::Idle) else {
        return false;
    };
    // 64 intervals between consecutive handler timestamps. The 65th timestamp
    // comes from EXIT, so all 64 intervals include a return to unprivileged code.
    let svc_ok = code == 0x5a && p.count == 64 && p.min > 0;
    log.value(b"svc_count", p.count);
    log.value(b"svc_min_ticks", p.min);
    log.value(b"svc_max_ticks", p.max);
    log.value(b"svc_total_ticks", p.total);
    log.value(b"svc_exit_code", code);
    log.value(b"svc_ok", svc_ok as u64);
    if !svc_ok {
        return false;
    }
    let entries = [
        addr!("rogue_kread"),
        addr!("rogue_mmio_fb"),
        addr!("rogue_wx_exec"),
        addr!("rogue_priv_sysreg"),
    ];
    let args = [base, surface(virt) as u64, cv as u64, 0];
    let names: [&[u8]; 4] = [
        b"rogue_kread",
        b"rogue_mmio_fb",
        b"rogue_wx_exec",
        b"rogue_priv_sysreg",
    ];
    let mut mask = 0u32;
    for i in 0..4 {
        log.push_bytes(b"probe=");
        log.push_bytes(names[i]);
        log.push_bytes(b"\n");
        let valid = match invoke(entries[i], args[i]) {
            UserOutcome::Faulted {
                ec,
                iss,
                esr,
                elr,
                far,
            } => {
                log.value(b"ec", ec);
                log.value(b"iss", iss);
                log.value(b"esr", esr);
                log.value(b"elr", elr);
                log.value(b"far", far);
                esr & (1 << 25) != 0
                    && (i == 2 || elr == entries[i] as u64)
                    && pace::expected(i, ec, iss, far, args[i], elr)
            }
            UserOutcome::Exited(_) => false,
        };
        if valid {
            mask |= 1 << i
        }
        log.value(b"contained", valid as u64);
    }
    log.value(b"faults_contained", mask.count_ones() as u64);
    log.value(b"isolation_mask", mask as u64);
    log.value(b"isolation_ok", (mask == 15) as u64);
    mask == 15
}
pub fn paint(log: &mut LogBuf, virt: bool) -> bool {
    // Reached only if all four measured containment bits were set.
    let fb = surface(virt) as *mut u32;
    unsafe { anim::chrome(fb, 15) }
    dsb_sy();
    let a = unsafe { read_volatile(fb) };
    let b = unsafe { read_volatile(fb.add(236 * 1920)) };
    let c = unsafe { read_volatile(fb.add(1920 * 1080 - 1)) };
    log.value(b"chrome_sample", a as u64);
    if a != anim::band(0) || b != anim::band(236) || c != anim::band(1079) {
        return false;
    }
    // Sample chrome independently of the render path, before panel power changes.
    for y in (320..880).step_by(13) {
        for x in (360..1560).step_by(23) {
            if unsafe { read_volatile(fb.add(y * 1920 + x)) } != anim::px(x, y, 15) {
                return false;
            }
        }
    }
    true
}
pub fn demo(log: &mut LogBuf, virt: bool) -> bool {
    let before = user_rt::irq_count();
    switch(Phase::Movie {
        virt,
        stream: None,
        first_wait: 0,
    });
    let code = exited(log, invoke(addr!("user_anim_main"), read_cntfrq_el0()));
    let lower = user_rt::irq_count().wrapping_sub(before);
    log.value(b"el0_app_exit", code);
    log.value(b"el0_irq_count", lower);
    let Phase::Movie {
        stream: Some(s),
        first_wait,
        ..
    } = switch(Phase::Idle)
    else {
        return false;
    };
    log.value(
        b"el0_stream_irqs",
        user_rt::irq_count().wrapping_sub(first_wait),
    );
    log.value(b"anim_frames", s.n);
    log.value(b"anim_missed_vblanks", s.missed);
    log.value(b"anim_late_draws", s.late);
    log.value(b"anim_end_line_max", s.line as u64);
    log.value(b"present_min_ticks", if s.n == 0 { 0 } else { s.min });
    log.value(b"present_max_ticks", s.max);
    log.value(b"present_total_ticks", s.total);
    log.value(b"anim_irq_count", s.delivered);
    log.value(b"anim_ticks", s.span);
    log.value(b"anim_timeout", s.timeout as u64);
    if s.lost {
        irq::heartbeat_timeout(log)
    }
    let ok = s.ok() && code == 0 && lower > 0 && user_rt::irq_count().wrapping_sub(first_wait) > 0;
    log.value(b"anim_ok", ok as u64);
    ok
}
