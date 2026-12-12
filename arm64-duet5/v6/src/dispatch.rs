//! One release-published command per frame, exactly one outstanding at a time.
//! CPU0 never repaints an active worker's band, even after a timeout.
use crate::{anim, read_cntpct_el0 as now, LogBuf};
use core::sync::atomic::{
    AtomicU32,
    Ordering::{Acquire, Relaxed, Release},
};
#[repr(C, align(128))]
struct Slot {
    ack: AtomicU32,
    draws: AtomicU32,
}
static FIN: [Slot; 8] = [const {
    Slot {
        ack: AtomicU32::new(0),
        draws: AtomicU32::new(0),
    }
}; 8];
static COMMAND: AtomicU32 = AtomicU32::new(0);
const ERROR: u32 = 1 << 31;
const MOCK: u32 = 1 << 26;
fn word(addr: usize, mask: u32, n: u32) -> Option<u32> {
    if mask & 1 == 0 || mask > 255 || n > 360 || !matches!(addr, anim::MOCK | anim::FB) {
        return None;
    }
    Some((mask << 16) | (if addr == anim::MOCK { MOCK } else { 0 }) | (n + 1))
}
fn execute(slot: usize, cmd: u32) -> bool {
    let mask = (cmd >> 16) & 255;
    let addr = if cmd & MOCK != 0 {
        anim::MOCK
    } else {
        anim::FB
    };
    let n = (cmd & 0xffff) - 1;
    let ok = unsafe {
        if n == 0 {
            anim::fill(addr, slot, mask)
        } else {
            anim::step(addr, n, slot, mask)
        }
    };
    let s = &FIN[slot];
    if ok && n != 0 {
        s.draws.store(s.draws.load(Relaxed) + 1, Relaxed)
    }
    s.ack.store(if ok { cmd } else { cmd | ERROR }, Release);
    ok
}
// Each secondary runs this on its own EL1 stack. Consumers acknowledge
// only after the renderer drains Normal-NC stores and checks its samples.
pub fn poll(slot: usize) {
    let cmd = COMMAND.load(Acquire);
    if slot >= 8 || slot == 0 || cmd & (1 << (16 + slot)) == 0 {
        return;
    }
    if FIN[slot].ack.load(Relaxed) & !ERROR != cmd {
        execute(slot, cmd);
    }
}
pub struct Team {
    pub addr: usize,
    pub mask: u32,
    pub frames: u32,
    budget: u64,
    failed: bool,
}
impl Team {
    pub fn new(addr: usize, mask: u32, hz: u64) -> Self {
        Self {
            addr,
            mask,
            frames: 0,
            budget: if addr == anim::MOCK { hz / 2 } else { hz / 20 },
            failed: false,
        }
    }
    fn fan_out(&mut self, n: u32) -> bool {
        if self.failed {
            return false;
        }
        self.failed = true;
        let Some(cmd) = word(self.addr, self.mask, n) else {
            return false;
        };
        let start = now();
        COMMAND.store(cmd, Release);
        if !execute(0, cmd) {
            return false;
        }
        for i in 1..8 {
            if self.mask & (1 << i) == 0 {
                continue;
            }
            loop {
                let ack = FIN[i].ack.load(Acquire);
                if ack == cmd {
                    break;
                }
                if ack & ERROR != 0 || now().wrapping_sub(start) > self.budget {
                    return false;
                }
                core::hint::spin_loop();
            }
        }
        self.failed = false;
        true
    }
    pub fn benchmark(&mut self, log: &mut LogBuf) -> bool {
        if COMMAND.load(Relaxed) != 0 || word(self.addr, self.mask, 0).is_none() {
            return false;
        }
        let a = now();
        let one = unsafe { anim::fill(self.addr, 0, 1) };
        let t = now().wrapping_sub(a);
        let verify_one = one && unsafe { anim::verify_fill(self.addr, 1) };
        log.value(b"fill_1core_ticks", t);
        log.value(b"fill_1core_verified", verify_one as u64);
        if !verify_one || t == 0 {
            return false;
        }
        let a = now();
        let all = self.fan_out(0);
        let t = now().wrapping_sub(a);
        let verify = all && unsafe { anim::verify_fill(self.addr, self.mask) };
        log.value(b"fill_smp_ticks", t);
        log.value(b"fill_smp_mask", self.mask as u64);
        log.value(b"fill_smp_verified", verify as u64);
        verify && t > 0
    }
    pub fn frame(&mut self, n: u32) -> bool {
        if n != self.frames + 1 || !self.fan_out(n) {
            return false;
        }
        self.frames = n;
        true
    }
    pub fn report(&self, log: &mut LogBuf) -> bool {
        let mut ok = !self.failed;
        let mut total = 0u64;
        for i in 0..8 {
            let n = FIN[i].draws.load(Acquire);
            ok &= n
                == if self.mask & (1 << i) != 0 {
                    self.frames
                } else {
                    0
                };
            total += n as u64;
            let mut label = *b"lane0_frames";
            label[4] += i as u8;
            log.value(&label, n as u64);
        }
        log.value(
            b"anim_smp_dispatches",
            if self.mask != 1 {
                self.frames as u64
            } else {
                0
            },
        );
        log.value(b"anim_lane_updates", total);
        log.value(b"anim_lanes_ok", ok as u64);
        ok
    }
}

#[cfg(target_arch = "aarch64")]
pub fn clean_slot(i: usize) {
    let p = core::ptr::addr_of!(FIN[i]) as usize;
    let ctr: usize;
    unsafe {
        core::arch::asm!("mrs {0},ctr_el0",out(reg)ctr, options(nostack));
    }
    let step = 4usize << ((ctr >> 16) & 15);
    let mut a = p;
    while a < p + 128 {
        unsafe {
            core::arch::asm!("dc civac, {0}",in(reg)a,options(nostack));
        }
        a += step;
    }
    unsafe {
        core::arch::asm!("dsb sy", options(nostack));
    }
}
