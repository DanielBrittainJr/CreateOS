//! EL1 GICv3 + EL1 physical timer (CNTP) periodic IRQ proof on CPU0, a CPU0 WFI sleep proof,
//! and per-core SGI 0/1 support for smp.rs. No heap.
//! Pure decisions below are host-tested (checks/irq_tests.rs); hardware access is aarch64 only.
//! Atomics use plain load/store only (no LDXR/STXR), so they are safe before the MMU is on.
//! Only CPU0's IRQ handler writes the timer stats; the CPU0 mainline writes them only while IRQs
//! are masked. Secondary cores never touch them (their IRQ path is per-slot, in smp.rs).
use core::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering::Relaxed};

pub const TICKS: u64 = 20; // proof length
pub const RATE_HZ: u64 = 100; // heartbeat rate
pub const PRIORITY: u8 = 0xa0;
pub const STRIDE: usize = 0x2_0000; // RD_base + SGI_base frames
pub const MAX_FRAMES: usize = 256;
pub const STORM: u64 = 32; // non-timer IRQs in a row before failing closed
pub const NOT_READ: u64 = u64::MAX; // diagnostics: register not accessed (not initialised)

// Failure codes logged as irq_fail.
pub const E_PARAM: u64 = 1;
pub const E_STATE: u64 = 2;
pub const E_CPU: u64 = 3;
pub const E_SRE: u64 = 4;
pub const E_GICD: u64 = 5;
pub const E_ARE: u64 = 6;
pub const E_GICR: u64 = 7;
pub const E_WAKE: u64 = 8;
pub const E_PPI: u64 = 9;
pub const E_TIMEOUT: u64 = 10;
pub const E_STATS: u64 = 11;

pub const CTLR_G1: u32 = 1 << 1; // DS=1: EnableGrp1; DS=0 Non-secure view: EnableGrp1A (Group 1 NS)
pub const CTLR_ARE: u32 = 1 << 4; // DS=1: ARE; DS=0 Non-secure view: ARE_NS
pub const CTLR_DS: u32 = 1 << 6; // reads 1 only with a single security state
pub const CTLR_RWP: u32 = 1 << 31;

/// MPIDR -> Aff3.Aff2.Aff1.Aff0 as in GICR_TYPER[63:32]. MT (bit 24) and U are ignored.
pub fn mpidr_aff(mpidr: u64) -> u32 {
    ((((mpidr >> 32) & 0xff) << 24) | (mpidr & 0xff_ffff)) as u32
}

/// Bounded GICR_TYPER walk. `typer(off)` reads RD_base+off+8. Returns (offset, TYPER).
pub fn find_redist(
    len: usize,
    aff: u32,
    mut typer: impl FnMut(usize) -> u64,
) -> Option<(usize, u64)> {
    let mut off = 0usize;
    let mut n = 0;
    while n < MAX_FRAMES && off.checked_add(STRIDE).map_or(false, |e| e <= len) {
        let t = typer(off);
        if (t >> 32) as u32 == aff {
            return Some((off, t));
        }
        if t & (1 << 4) != 0 {
            return None; // Last
        }
        off += if t & 2 != 0 { 2 * STRIDE } else { STRIDE }; // VLPIS adds two frames
        n += 1;
    }
    None
}

/// GICD/GICR_PIDR2.ArchRev must be GICv3 or GICv4 (also rejects RAZ and all-ones reads).
pub fn arch_rev_ok(pidr2: u32) -> bool {
    matches!((pidr2 >> 4) & 0xf, 3 | 4)
}

/// GICD_CTLR plan: (ARE write, Group1 enable write). None = unsafe live ARE change.
/// Bits 0/1 are the only enables visible in either view; bit 0 (Grp0 when DS=1) is never set.
pub fn ctlr_plan(c: u32) -> Option<(Option<u32>, Option<u32>)> {
    let mut cur = c & !CTLR_RWP;
    let are = if cur & CTLR_ARE == 0 {
        if cur & 3 != 0 {
            return None;
        }
        cur |= CTLR_ARE;
        Some(cur)
    } else {
        None
    };
    let en = if cur & CTLR_G1 == 0 {
        Some(cur | CTLR_G1)
    } else {
        None
    };
    Some((are, en))
}

/// IGROUPR0 is RAZ/WI to Non-secure accesses when DS=0; it can only be verified when DS=1.
pub fn group_readable(ctlr: u32) -> bool {
    ctlr & CTLR_DS != 0
}

/// Priority readback. Non-secure DS=0 view returns the written value; >= 4 bits implemented.
pub fn prio_ok(read: u8) -> bool {
    read & 0xf0 == PRIORITY & 0xf0
}

/// GICR_ICFGR1 with the PPI made level-sensitive.
pub fn icfgr_level(v: u32, intid: u32) -> u32 {
    v & !(3 << ((intid % 16) * 2))
}
pub fn is_level(v: u32, intid: u32) -> bool {
    v & (2 << ((intid % 16) * 2)) == 0
}

/// Drift-free next compare value. Returns (next, missed periods).
pub fn next_deadline(cval: u64, period: u64, now: u64) -> (u64, u64) {
    let next = cval.saturating_add(period);
    if next > now {
        return (next, 0);
    }
    let missed = (now - cval) / period;
    (
        cval.saturating_add((missed + 1).saturating_mul(period)),
        missed,
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Timer,
    Sgi0, // reply to CPU0
    Sgi1, // ping to a secondary
    Spurious,
    Other,
}
pub fn classify(iar: u64, timer: u32) -> Kind {
    let id = (iar & 0xff_ffff) as u32;
    // This experiment owns one standard PPI and SGIs 0/1. Never EOI a special
    // response or unsupported extended INTID as if it were one of those.
    if id >= 1020 {
        Kind::Spurious
    } else if id == timer {
        Kind::Timer
    } else if id == 0 {
        Kind::Sgi0
    } else if id == 1 {
        Kind::Sgi1
    } else {
        Kind::Other
    }
}

/// ICC_SGI1R_EL1 for one target: Aff3<<48 | Aff2<<32 | INTID<<24 | Aff1<<16 | 1<<Aff0 (RS=0).
/// `id` is MPIDR-layout affinity (MT/U ignored). Aff0 >= 16 or a non-SGI INTID is refused.
pub fn sgi1r(id: u64, intid: u32) -> Option<u64> {
    let aff0 = id & 0xff;
    if aff0 >= 16 || intid >= 16 {
        return None;
    }
    Some(
        ((id >> 32) & 0xff) << 48
            | ((id >> 16) & 0xff) << 32
            | (intid as u64) << 24
            | ((id >> 8) & 0xff) << 16
            | 1 << aff0,
    )
}

// ---- WFI sleep proof (pure parts) ----
pub const SLEEPS: usize = 5;
pub const WFI_CAP: u32 = 100_000; // early (spurious) WFI returns allowed per sleep
pub const W_STATE: u64 = 1; // not running / SMP started / bad hz
pub const W_ARM: u64 = 2; // timer or Group 1 not armed before sleeping
pub const W_EARLY: u64 = 3; // too many early returns before the deadline
pub const W_SERVICE: u64 = 4; // pending PPI not serviced after unmask
pub const W_STATS: u64 = 5; // latency/duration out of bounds

/// After one WFI return at `woke`: Some(true) deadline reached, None sleep again (spurious early
/// return), Some(false) give up (too many early returns: counter stuck or wake storm).
pub fn wfi_step(woke: u64, cval: u64, returns: u32) -> Option<bool> {
    if woke >= cval {
        Some(true)
    } else if returns >= WFI_CAP {
        Some(false)
    } else {
        None
    }
}

/// One sleep: lat = wake - deadline, dur = wake - start (deadline = start + period).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Sleep {
    pub lat: u64,
    pub dur: u64,
    pub returns: u64,
    pub serviced: bool,
}

/// Each sleep woke at/after its deadline, within one period of it, and the PPI was serviced.
pub fn sleep_verdict(s: &[Sleep; SLEEPS], period: u64) -> bool {
    period != 0
        && s.iter()
            .all(|x| x.serviced && x.returns >= 1 && x.lat <= period && x.dur == period + x.lat)
}

/// Interval stats fold; min 0 means unset.
pub fn fold(min: u64, max: u64, total: u64, d: u64) -> (u64, u64, u64) {
    (
        if min == 0 { d } else { min.min(d) },
        max.max(d),
        total.saturating_add(d),
    )
}

/// CNTFRQ in Hz -> period in counter ticks for RATE_HZ.
pub fn period_for(hz: u64) -> Option<u64> {
    (1_000_000..=1_000_000_000)
        .contains(&hz)
        .then(|| hz / RATE_HZ)
}
pub fn timeout_ticks(hz: u64) -> u64 {
    hz / 10 * 6 // 0.6 s
}

pub fn gic_ok(g: &crate::board::Gic) -> bool {
    g.d != 0
        && g.r != 0
        && g.d % 0x1_0000 == 0
        && g.r % 0x1_0000 == 0
        && g.len >= STRIDE
        && g.len % STRIDE == 0
        && (16..32).contains(&g.intid)
        && g.r.checked_add(g.len).is_some()
        && g.d.checked_add(0x1_0000).is_some()
        && (g.d + 0x1_0000 <= g.r || g.r + g.len <= g.d)
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Proof {
    pub count: u64,
    pub spurious: u64,
    pub unexpected: u64,
    pub min: u64,
    pub max: u64,
    pub total: u64,
    pub missed: u64,
    pub failed: bool,
}

/// Pass: no fail-closed event, >= TICKS timer IRQs, sane intervals averaging near one period.
pub fn verdict(p: &Proof, period: u64) -> bool {
    if p.failed
        || p.unexpected != 0
        || p.count < TICKS
        || p.min == 0
        || p.min > p.max
        || period == 0
    {
        return false;
    }
    let avg = p.total / (p.count - 1);
    avg >= period / 2 && avg <= period * 2
}

pub fn log_proof(
    log: &mut crate::LogBuf,
    g: &crate::board::Gic,
    rd: usize,
    aff: u32,
    p: &Proof,
    period: u64,
) {
    log.value(b"gicd_base", g.d as u64);
    log.value(b"gicr_base", g.r as u64);
    log.value(b"gicr_matched", rd as u64);
    log.value(b"gicr_aff", aff as u64);
    log.value(b"timer_intid", g.intid as u64);
    log.value(b"irq_period_ticks", period);
    log.value(b"irq_count", p.count);
    log.value(b"irq_spurious", p.spurious);
    log.value(b"irq_unexpected", p.unexpected);
    log.value(b"irq_missed", p.missed);
    log.value(b"irq_min_ticks", p.min);
    log.value(b"irq_max_ticks", p.max);
    log.value(b"irq_total_ticks", p.total);
    log.push_bytes(b"irq_ok=1\n");
}

/// Sleep proof success log. wfi_wakeups is logged here only (never by prove()).
pub fn log_sleep(log: &mut crate::LogBuf, s: &[Sleep; SLEEPS], period: u64) {
    let mut wakeups = 0;
    let mut max = 0;
    for (i, x) in s.iter().enumerate() {
        let mut k = *b"wfi_lat_0";
        k[8] = b'0' + i as u8;
        log.value(&k, x.lat);
        let mut k = *b"wfi_dur_0";
        k[8] = b'0' + i as u8;
        log.value(&k, x.dur);
        wakeups += x.returns;
        max = max.max(x.lat);
    }
    log.value(b"wfi_sleeps", SLEEPS as u64);
    log.value(b"wfi_period_ticks", period);
    log.value(b"wfi_lat_max", max);
    log.value(b"wfi_wakeups", wakeups);
    log.value(b"wfi_spurious", wakeups.saturating_sub(SLEEPS as u64));
    log.push_bytes(b"wfi_ok=1\n");
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Regs {
    pub gicd: u64,
    pub gicr: u64,
    pub intid: u64,
    pub gicd_ctlr: u64,
    pub gicr_waker: u64,
    pub gicr_typer: u64,
    pub icc_sre: u64,
    pub cntp_ctl: u64,
    pub count: u64,
    pub spurious: u64,
    pub unexpected: u64,
}

/// Failure head: irq_timeout=1 or irq_fail=<code>, then registers. Caller adds irq_ok=0.
pub fn log_diag(log: &mut crate::LogBuf, code: u64, r: &Regs) {
    if code == E_TIMEOUT {
        log.push_bytes(b"irq_timeout=1\n");
    } else {
        log.value(b"irq_fail", code);
    }
    log.value(b"gicd_base", r.gicd);
    log.value(b"gicr_base", r.gicr);
    log.value(b"timer_intid", r.intid);
    log.value(b"gicd_ctlr", r.gicd_ctlr);
    log.value(b"gicr_waker", r.gicr_waker);
    log.value(b"gicr_typer", r.gicr_typer);
    log.value(b"icc_sre", r.icc_sre);
    log.value(b"cntp_ctl", r.cntp_ctl);
    log.value(b"irq_count", r.count);
    log.value(b"irq_spurious", r.spurious);
    log.value(b"irq_unexpected", r.unexpected);
}

// ---- shared state ----
const S_IDLE: u32 = 0;
const S_SETUP: u32 = 1;
const S_RUNNING: u32 = 2;
const S_FAILED: u32 = 3;
const S_DOWN: u32 = 4;
// Progress flags: what shutdown/diagnostics may touch.
const F_CPU: u32 = 1; // GIC sysreg interface present; CNTP owned
const F_ICC: u32 = 2; // ICC_SRE_EL1.SRE == 1
const F_GICD: u32 = 4;
const F_GICR: u32 = 8;
const F_PPI: u32 = 16; // set only after this redistributor has woken
const F_SGI: u32 = 32; // CPU0 SGI 0/1 configured (shutdown disables them too)
const SGI_BITS: u32 = 3; // SGI 0 (reply to CPU0) and SGI 1 (ping)

static STATE: AtomicU32 = AtomicU32::new(S_IDLE);
static FLAGS: AtomicU32 = AtomicU32::new(0);
static IN_SHUTDOWN: AtomicU32 = AtomicU32::new(0);
static GICD: AtomicUsize = AtomicUsize::new(0);
static GICR: AtomicUsize = AtomicUsize::new(0);
static RD: AtomicUsize = AtomicUsize::new(0);
static TYPER: AtomicU64 = AtomicU64::new(NOT_READ);
static INTID: AtomicU32 = AtomicU32::new(0);
static EOIMODE: AtomicU32 = AtomicU32::new(0);
static HZ: AtomicU64 = AtomicU64::new(0);
static PERIOD: AtomicU64 = AtomicU64::new(0);
static CVAL: AtomicU64 = AtomicU64::new(0);
static LAST: AtomicU64 = AtomicU64::new(0);
static COUNT: AtomicU64 = AtomicU64::new(0);
static SPURIOUS: AtomicU64 = AtomicU64::new(0);
static UNEXPECTED: AtomicU64 = AtomicU64::new(0);
static STREAK: AtomicU64 = AtomicU64::new(0);
static MISSED: AtomicU64 = AtomicU64::new(0);
static MIN: AtomicU64 = AtomicU64::new(0);
static MAX: AtomicU64 = AtomicU64::new(0);
static TOTAL: AtomicU64 = AtomicU64::new(0);
static GLEN: AtomicUsize = AtomicUsize::new(0);
static DCTLR: AtomicU32 = AtomicU32::new(0); // GICD_CTLR after bring_up (read-only for others)
static SMP: AtomicU32 = AtomicU32::new(0); // set once smp::start begins: no more WFI proofs
static SLEPT: AtomicU32 = AtomicU32::new(0);

fn bump(a: &AtomicU64, n: u64) {
    a.store(a.load(Relaxed).wrapping_add(n), Relaxed)
}
fn flag(f: u32) {
    FLAGS.store(FLAGS.load(Relaxed) | f, Relaxed)
}

/// Timer IRQs handled since the last prove() started.
#[cfg(target_arch = "aarch64")]
pub fn final_stats(log: &mut crate::LogBuf) {
    log.value(b"irq_final_spurious", SPURIOUS.load(Relaxed));
    log.value(b"irq_final_unexpected", UNEXPECTED.load(Relaxed));
    log.value(b"irq_final_missed", MISSED.load(Relaxed));
}
pub fn count() -> u64 {
    COUNT.load(Relaxed)
}

#[cfg(target_arch = "aarch64")]
pub use hw::{
    cpu0_sgi, heartbeat_timeout, prove, secondary_gic, secondary_gic_off, send_sgi, shutdown,
    sleep_proof, smp_lock,
};

/// Heartbeat live (prove succeeded and nothing failed or shut down since).
pub fn running() -> bool {
    STATE.load(Relaxed) == S_RUNNING
}

#[cfg(target_arch = "aarch64")]
mod hw {
    use super::*;
    use core::arch::{asm, global_asm};
    use core::ptr::{read_volatile, write_volatile};

    // IRQ from current EL with SP_ELx (VBAR+0x280). Saves caller-saved GPRs, FP, LR, ELR, SPSR
    // on the interrupted EL1 stack (no red zone on AArch64; softfloat so no FP/SIMD state).
    // A non-zero return from rust_irq_handler resumes the interrupted code with PSTATE.I set.
    global_asm!(
        r#"
.section .text._vec_irq, "ax"
.global _vec_irq
.balign 4
_vec_irq:
    sub sp, sp, #192
    stp x0, x1, [sp, #0]
    stp x2, x3, [sp, #16]
    stp x4, x5, [sp, #32]
    stp x6, x7, [sp, #48]
    stp x8, x9, [sp, #64]
    stp x10, x11, [sp, #80]
    stp x12, x13, [sp, #96]
    stp x14, x15, [sp, #112]
    stp x16, x17, [sp, #128]
    stp x18, x29, [sp, #144]
    mrs x0, elr_el1
    stp x30, x0, [sp, #160]
    mrs x1, spsr_el1
    str x1, [sp, #176]
    bl rust_irq_handler
    ldr x1, [sp, #176]
    cbz x0, 1f
    orr x1, x1, #0x80
1:
    msr spsr_el1, x1
    ldp x30, x0, [sp, #160]
    msr elr_el1, x0
    ldp x18, x29, [sp, #144]
    ldp x16, x17, [sp, #128]
    ldp x14, x15, [sp, #112]
    ldp x12, x13, [sp, #96]
    ldp x10, x11, [sp, #80]
    ldp x8, x9, [sp, #64]
    ldp x6, x7, [sp, #48]
    ldp x4, x5, [sp, #32]
    ldp x2, x3, [sp, #16]
    ldp x0, x1, [sp, #0]
    add sp, sp, #192
    eret
"#
    );

    // ICC encodings (op0_op1_CRn_CRm_op2), avoiding assembler name support questions.
    macro_rules! rd {
        ($r:literal) => {{
            let v: u64;
            unsafe { asm!(concat!("mrs {0}, ", $r), out(reg) v, options(nostack, preserves_flags)) };
            v
        }};
    }
    macro_rules! wr {
        ($r:literal, $v:expr) => {{
            let v: u64 = $v;
            unsafe { asm!(concat!("msr ", $r, ", {0}"), in(reg) v, options(nostack, preserves_flags)) };
        }};
    }
    // ICC_PMR_EL1 s3_0_c4_c6_0, IAR1 c12_0, EOIR1 c12_1, HPPIR1 c12_2, BPR1 c12_3,
    // CTLR c12_4, SRE c12_5, IGRPEN1 c12_7, DIR c11_1.
    const GICD_PIDR2: usize = 0xffe8;
    const GICR_CTLR: usize = 0;
    const GICR_WAKER: usize = 0x14;
    const SGI: usize = 0x1_0000;
    const IGROUPR0: usize = 0x80;
    const ISENABLER0: usize = 0x100;
    const ICENABLER0: usize = 0x180;
    const ICPENDR0: usize = 0x280;
    const ICACTIVER0: usize = 0x380;
    const IPRIORITYR: usize = 0x400;
    const ICFGR1: usize = 0xc04;

    fn isb() {
        unsafe { asm!("isb", options(nostack, preserves_flags)) }
    }
    fn dsb() {
        unsafe { asm!("dsb sy", options(nostack, preserves_flags)) }
    }
    fn mask() {
        unsafe { asm!("msr daifset, #2", options(nostack, preserves_flags)) }
    }
    fn unmask() {
        unsafe { asm!("msr daifclr, #2", "isb", options(nostack, preserves_flags)) }
    }
    fn relax() {
        unsafe { asm!("yield", options(nostack, preserves_flags)) }
    }
    fn now() -> u64 {
        crate::read_cntpct_el0()
    }
    fn r32(a: usize) -> u32 {
        unsafe { read_volatile(a as *const u32) }
    }
    fn w32(a: usize, v: u32) {
        unsafe { write_volatile(a as *mut u32, v) }
    }
    /// Bounded wait: time limit plus an iteration cap in case the counter is stuck.
    fn wait(mut done: impl FnMut() -> bool) -> bool {
        let limit = HZ.load(Relaxed) / 20; // 50 ms
        let start = now();
        for _ in 0..2_000_000u32 {
            if done() {
                return true;
            }
            if now().wrapping_sub(start) > limit {
                break;
            }
            relax();
        }
        done()
    }
    fn timer_off() {
        wr!("cntp_ctl_el0", 0);
        isb();
    }
    fn eoi(iar: u64) {
        eoi_mode(iar, EOIMODE.load(Relaxed) != 0)
    }
    fn eoi_mode(iar: u64, split: bool) {
        wr!("s3_0_c12_c12_1", iar);
        if split {
            wr!("s3_0_c12_c11_1", iar); // split EOI: deactivate too
        }
    }
    fn fail_closed() {
        if STATE.load(Relaxed) == S_RUNNING {
            STATE.store(S_FAILED, Relaxed);
        }
        timer_off();
        if FLAGS.load(Relaxed) & F_ICC != 0 {
            wr!("s3_0_c12_c12_7", 0);
            isb();
        }
    }

    fn tick() -> bool {
        let t = now();
        let last = LAST.load(Relaxed);
        LAST.store(t, Relaxed);
        if last != 0 {
            let (a, b, c) = fold(
                MIN.load(Relaxed),
                MAX.load(Relaxed),
                TOTAL.load(Relaxed),
                t.wrapping_sub(last),
            );
            MIN.store(a, Relaxed);
            MAX.store(b, Relaxed);
            TOTAL.store(c, Relaxed);
        }
        let period = PERIOD.load(Relaxed);
        let mut cval = CVAL.load(Relaxed);
        for _ in 0..4 {
            let (next, missed) = next_deadline(cval, period, now());
            bump(&MISSED, missed);
            wr!("cntp_cval_el0", next);
            isb();
            cval = next;
            if rd!("cntp_ctl_el0") & 4 == 0 {
                CVAL.store(cval, Relaxed);
                bump(&COUNT, 1);
                return true;
            }
        }
        false // condition stays met: level would storm
    }

    /// Called from _vec_irq. Returns 1 to resume with IRQs masked (fail closed).
    #[no_mangle]
    extern "C" fn rust_irq_handler() -> u64 {
        let slot = rd!("tpidr_el1") as usize;
        if slot != 0 {
            return secondary_irq(slot);
        }
        if FLAGS.load(Relaxed) & F_ICC == 0 {
            return 1; // cannot acknowledge safely
        }
        let iar = rd!("s3_0_c12_c12_0");
        let running = STATE.load(Relaxed) == S_RUNNING;
        match classify(iar, INTID.load(Relaxed)) {
            Kind::Spurious => {
                bump(&SPURIOUS, 1);
                bump(&STREAK, 1);
            }
            Kind::Sgi0 if running && FLAGS.load(Relaxed) & F_SGI != 0 => {
                eoi(iar);
                crate::smp::cpu0_reply();
                STREAK.store(0, Relaxed);
            }
            Kind::Timer if running => {
                let ok = tick();
                eoi(iar);
                if !ok {
                    fail_closed();
                    return 1;
                }
                STREAK.store(0, Relaxed);
            }
            k => {
                if k == Kind::Timer {
                    timer_off();
                } else {
                    bump(&UNEXPECTED, 1);
                }
                eoi(iar);
                bump(&STREAK, 1);
            }
        }
        if !running || STREAK.load(Relaxed) > STORM {
            fail_closed();
            return 1;
        }
        0
    }

    /// Secondary cores: only SGI 1 is expected. Their own ICC_CTLR decides split EOI.
    /// Per-slot counters live in smp.rs; CPU0 timer stats are never touched here.
    fn secondary_irq(slot: usize) -> u64 {
        let iar = rd!("s3_0_c12_c12_0");
        let k = classify(iar, u32::MAX);
        if k != Kind::Spurious {
            eoi_mode(iar, (rd!("s3_0_c12_c12_4") >> 1) & 1 != 0);
        }
        if crate::smp::secondary_irq(slot, k) {
            return 0;
        }
        wr!("s3_0_c12_c12_7", 0); // storm or bad slot: Group 1 off on this core only
        isb();
        1
    }

    fn read_regs() -> Regs {
        let f = FLAGS.load(Relaxed);
        let rd = RD.load(Relaxed);
        Regs {
            gicd: GICD.load(Relaxed) as u64,
            gicr: GICR.load(Relaxed) as u64,
            intid: INTID.load(Relaxed) as u64,
            gicd_ctlr: if f & F_GICD != 0 {
                r32(GICD.load(Relaxed)) as u64
            } else {
                NOT_READ
            },
            gicr_waker: if f & F_GICR != 0 {
                r32(rd + GICR_WAKER) as u64
            } else {
                NOT_READ
            },
            gicr_typer: TYPER.load(Relaxed),
            icc_sre: if f & F_CPU != 0 {
                rd!("s3_0_c12_c12_5")
            } else {
                NOT_READ
            },
            cntp_ctl: if f & F_CPU != 0 {
                rd!("cntp_ctl_el0")
            } else {
                NOT_READ
            },
            count: COUNT.load(Relaxed),
            spurious: SPURIOUS.load(Relaxed),
            unexpected: UNEXPECTED.load(Relaxed),
        }
    }

    /// Keep the phase-one snapshot intact if the heartbeat later stops.
    pub fn heartbeat_timeout(log: &mut crate::LogBuf) {
        let r = read_regs();
        log.push_bytes(b"irq_timeout=1\n");
        log.value(b"timeout_gicd_ctlr", r.gicd_ctlr);
        log.value(b"timeout_gicr_waker", r.gicr_waker);
        log.value(b"timeout_gicr_typer", r.gicr_typer);
        log.value(b"timeout_icc_sre", r.icc_sre);
        log.value(b"timeout_cntp_ctl", r.cntp_ctl);
        log.value(b"timeout_irq_count", r.count);
    }

    /// Timeout diagnostics (prove calls this before shutdown).
    pub fn diagnostics(log: &mut crate::LogBuf) {
        log_diag(log, E_TIMEOUT, &read_regs());
        log.value(b"gicr_matched", RD.load(Relaxed) as u64);
        log.value(b"gicr_aff", TYPER.load(Relaxed) >> 32);
        log.value(b"irq_min_ticks", MIN.load(Relaxed));
        log.value(b"irq_max_ticks", MAX.load(Relaxed));
        log.value(b"irq_total_ticks", TOTAL.load(Relaxed));
    }

    /// Mask IRQs, stop the timer, disable Group 1 and the PPI. Safe at any stage and repeatable;
    /// touches only what prove() already validated. Re-entry (fault inside) only stops CNTP.
    pub fn shutdown() -> bool {
        let mut clean = true;
        mask();
        let f = FLAGS.load(Relaxed);
        if f & F_CPU != 0 {
            timer_off();
        }
        if IN_SHUTDOWN.load(Relaxed) != 0 {
            return false;
        }
        IN_SHUTDOWN.store(1, Relaxed);
        if f & F_ICC != 0 {
            wr!("s3_0_c12_c12_7", 0);
            isb();
        }
        if f & F_CPU != 0 {
            clean &= rd!("cntp_ctl_el0") & 1 == 0;
        }
        if f & F_ICC != 0 {
            clean &= rd!("s3_0_c12_c12_7") & 1 == 0;
        }
        if f & F_PPI != 0 {
            let sgi = RD.load(Relaxed) + SGI;
            let mut bit = 1u32 << INTID.load(Relaxed);
            if f & F_SGI != 0 {
                bit |= SGI_BITS;
            }
            w32(sgi + ICENABLER0, bit);
            let rd = RD.load(Relaxed);
            clean &= wait(|| r32(rd + GICR_CTLR) & 8 == 0);
            w32(sgi + ICPENDR0, bit);
            dsb();
            clean &= r32(sgi + ISENABLER0) & bit == 0;
        }
        dsb();
        isb();
        if STATE.load(Relaxed) != S_IDLE {
            STATE.store(S_DOWN, Relaxed);
        }
        IN_SHUTDOWN.store(0, Relaxed);
        clean
    }

    fn bring_up(g: &crate::board::Gic) -> Result<(usize, u32), u64> {
        if (rd!("id_aa64pfr0_el1") >> 24) & 0xf == 0 {
            return Err(E_CPU);
        }
        flag(F_CPU);
        timer_off();
        let sre = rd!("s3_0_c12_c12_5");
        wr!("s3_0_c12_c12_5", sre | 1);
        isb();
        if rd!("s3_0_c12_c12_5") & 1 == 0 {
            return Err(E_SRE);
        }
        flag(F_ICC);

        // Distributor: shared and possibly owned by firmware. Only ARE (if safe) and Group 1.
        if !arch_rev_ok(r32(g.d + GICD_PIDR2)) {
            return Err(E_GICD);
        }
        flag(F_GICD);
        let d = g.d;
        let rwp = || wait(|| r32(d) & CTLR_RWP == 0);
        if !rwp() {
            return Err(E_GICD);
        }
        let (are, en) = ctlr_plan(r32(d)).ok_or(E_ARE)?;
        if let Some(v) = are {
            w32(d, v);
            if !rwp() || r32(d) & CTLR_ARE == 0 {
                return Err(E_ARE);
            }
        }
        if let Some(v) = en {
            w32(d, v);
            if !rwp() {
                return Err(E_GICD);
            }
        }
        let ctlr = r32(d);
        if ctlr & (CTLR_ARE | CTLR_G1) != CTLR_ARE | CTLR_G1 {
            return Err(E_GICD);
        }
        DCTLR.store(ctlr, Relaxed);

        // Redistributor of this PE.
        let aff = mpidr_aff(rd!("mpidr_el1"));
        let (off, typer) = find_redist(g.len, aff, |o| unsafe {
            read_volatile((g.r + o + 8) as *const u64)
        })
        .ok_or(E_GICR)?;
        let rd = g.r + off;
        TYPER.store(typer, Relaxed);
        if !arch_rev_ok(r32(rd + GICD_PIDR2)) {
            return Err(E_GICR);
        }
        RD.store(rd, Relaxed);
        flag(F_GICR);
        let w = r32(rd + GICR_WAKER);
        if w & 2 != 0 {
            w32(rd + GICR_WAKER, w & !2);
        }
        if !wait(|| r32(rd + GICR_WAKER) & 4 == 0) {
            return Err(E_WAKE);
        }

        flag(F_PPI);
        // The timer PPI: disable, clear, Group 1 NS, priority, level, then enable last.
        let sgi = rd + SGI;
        let bit = 1u32 << g.intid;
        w32(sgi + ICENABLER0, bit);
        if !wait(|| r32(rd + GICR_CTLR) & 8 == 0) {
            return Err(E_PPI);
        }
        w32(sgi + ICPENDR0, bit);
        w32(sgi + ICACTIVER0, bit);
        w32(sgi + IGROUPR0, r32(sgi + IGROUPR0) | bit);
        if group_readable(ctlr) && r32(sgi + IGROUPR0) & bit == 0 {
            return Err(E_PPI);
        }
        let p = (sgi + IPRIORITYR + g.intid as usize) as *mut u8;
        unsafe { write_volatile(p, PRIORITY) };
        if !prio_ok(unsafe { read_volatile(p) }) {
            return Err(E_PPI);
        }
        w32(sgi + ICFGR1, icfgr_level(r32(sgi + ICFGR1), g.intid));
        if !is_level(r32(sgi + ICFGR1), g.intid) {
            return Err(E_PPI);
        }

        // CPU interface. EOImode is left as found and honoured in eoi().
        wr!("s3_0_c4_c6_0", 0xff);
        wr!("s3_0_c12_c12_3", 0);
        EOIMODE.store(((rd!("s3_0_c12_c12_4") >> 1) & 1) as u32, Relaxed);
        wr!("s3_0_c12_c12_7", 1);
        isb();
        if rd!("s3_0_c12_c12_7") & 1 == 0 || rd!("s3_0_c4_c6_0") & 0xf0 != 0xf0 {
            return Err(E_SRE);
        }
        w32(sgi + ISENABLER0, bit);
        dsb();
        Ok((rd, aff))
    }

    /// All platforms: unmasked bounded counter poll for the first TICKS (no WFI here).
    fn wait_poll(deadline: u64) {
        unmask();
        while COUNT.load(Relaxed) < TICKS && STATE.load(Relaxed) == S_RUNNING && now() < deadline {
            relax();
        }
        mask();
    }

    // ---- SGI 0/1 per core (Group 1 NS, PRIORITY, enabled). Only redistributor-local state. ----
    fn sgi_setup(rd: usize) -> bool {
        let sgi = rd + SGI;
        w32(sgi + ICENABLER0, SGI_BITS);
        if !wait(|| r32(rd + GICR_CTLR) & 8 == 0) {
            return false;
        }
        w32(sgi + ICPENDR0, SGI_BITS);
        w32(sgi + ICACTIVER0, SGI_BITS);
        w32(sgi + IGROUPR0, r32(sgi + IGROUPR0) | SGI_BITS);
        if group_readable(DCTLR.load(Relaxed)) && r32(sgi + IGROUPR0) & SGI_BITS != SGI_BITS {
            return false;
        }
        for i in 0..2 {
            let p = (sgi + IPRIORITYR + i) as *mut u8;
            unsafe { write_volatile(p, PRIORITY) };
            if !prio_ok(unsafe { read_volatile(p) }) {
                return false;
            }
        }
        w32(sgi + ISENABLER0, SGI_BITS);
        dsb();
        r32(sgi + ISENABLER0) & SGI_BITS == SGI_BITS
    }

    /// CPU0, heartbeat live: enable SGI 0/1 on CPU0's redistributor. Leaves IRQs unmasked.
    pub fn cpu0_sgi() -> bool {
        if rd!("tpidr_el1") != 0
            || STATE.load(Relaxed) != S_RUNNING
            || FLAGS.load(Relaxed) & F_PPI == 0
        {
            return false;
        }
        mask();
        flag(F_SGI); // before touching: shutdown() then also disables a partial setup
        let ok = sgi_setup(RD.load(Relaxed));
        unmask();
        ok
    }

    /// Secondary core, MMU on, IRQs masked. Touches only this PE's ICC registers and its own
    /// GICR (matched by full MPIDR affinity, MT ignored). Returns (RD_base, GICR_TYPER).
    pub fn secondary_gic(owned: &AtomicU64) -> Result<(usize, u64), u64> {
        let r = GICR.load(Relaxed);
        if STATE.load(Relaxed) != S_RUNNING || r == 0 {
            return Err(E_STATE);
        }
        if (rd!("id_aa64pfr0_el1") >> 24) & 0xf == 0 {
            return Err(E_CPU);
        }
        let sre = rd!("s3_0_c12_c12_5");
        wr!("s3_0_c12_c12_5", sre | 1);
        isb();
        if rd!("s3_0_c12_c12_5") & 1 == 0 {
            return Err(E_SRE);
        }
        let aff = mpidr_aff(rd!("mpidr_el1"));
        let (off, typer) = find_redist(GLEN.load(Relaxed), aff, |o| unsafe {
            read_volatile((r + o + 8) as *const u64)
        })
        .ok_or(E_GICR)?;
        let rd = r + off;
        if rd == RD.load(Relaxed) || !arch_rev_ok(r32(rd + GICD_PIDR2)) {
            return Err(E_GICR);
        }
        let w = r32(rd + GICR_WAKER);
        if w & 2 != 0 {
            w32(rd + GICR_WAKER, w & !2);
        }
        if !wait(|| r32(rd + GICR_WAKER) & 4 == 0) {
            return Err(E_WAKE);
        }
        // From this point any partial setup must be undone on this same PE.
        owned.store(rd as u64, Relaxed);
        if !sgi_setup(rd) {
            return Err(E_PPI);
        }
        wr!("s3_0_c4_c6_0", 0xff);
        wr!("s3_0_c12_c12_3", 0);
        wr!("s3_0_c12_c12_7", 1);
        isb();
        if rd!("s3_0_c12_c12_7") & 1 == 0 || rd!("s3_0_c4_c6_0") & 0xf0 != 0xf0 {
            return Err(E_SRE);
        }
        Ok((rd, typer))
    }

    /// Secondary teardown: IRQs masked, Group 1 off, SGI 0/1 disabled and cleared on this
    /// core's GICR (rd = 0: none matched). Never touches ICC if the sysreg interface is absent.
    pub fn secondary_gic_off(rd: usize) -> bool {
        mask();
        if (rd!("id_aa64pfr0_el1") >> 24) & 0xf == 0 || rd!("s3_0_c12_c12_5") & 1 == 0 {
            return rd == 0;
        }
        wr!("s3_0_c12_c12_7", 0);
        isb();
        let mut ok = rd!("s3_0_c12_c12_7") & 1 == 0;
        if rd != 0 {
            let sgi = rd + SGI;
            w32(sgi + ICENABLER0, SGI_BITS);
            ok &= wait(|| r32(rd + GICR_CTLR) & 8 == 0);
            w32(sgi + ICPENDR0, SGI_BITS);
            dsb();
            ok &= r32(sgi + ISENABLER0) & SGI_BITS == 0;
        }
        ok
    }

    /// DSB then ICC_SGI1R_EL1. False (nothing sent) if the target cannot be encoded.
    pub fn send_sgi(id: u64, intid: u32) -> bool {
        let Some(v) = sgi1r(id, intid) else {
            return false;
        };
        dsb();
        wr!("s3_0_c12_c11_5", v);
        isb();
        true
    }

    /// Called by smp::start: the WFI proof is no longer allowed.
    pub fn smp_lock() {
        SMP.store(1, Relaxed);
    }

    fn sleep_fail(log: &mut crate::LogBuf, code: u64, i: usize) -> bool {
        mask();
        log.value(b"wfi_fail", code);
        log.value(b"wfi_index", i as u64);
        log.value(b"wfi_cntp_ctl", rd!("cntp_ctl_el0"));
        log.value(b"wfi_irq_count", COUNT.load(Relaxed));
        shutdown(); // fail closed: heartbeat stopped, so smp::start refuses too
        log.push_bytes(b"wfi_ok=0\n");
        false
    }

    /// CPU0 only, after a successful prove() and before smp::start. SLEEPS real WFI sleeps of
    /// one heartbeat period each. I is masked across the WFI (a pending PPI still wakes it);
    /// early returns sleep again within WFI_CAP. Then I is unmasked so the PPI is handled, and
    /// the handler's COUNT advance is checked within a bounded time. Heartbeat stays live.
    /// Limitation: a WFI whose wake source never asserts cannot be bounded in software; the
    /// timer is checked armed (ENABLE=1, IMASK=0, Group 1 on) right before every sleep.
    pub fn sleep_proof(hz: u64, log: &mut crate::LogBuf) -> bool {
        let period = PERIOD.load(Relaxed);
        if STATE.load(Relaxed) != S_RUNNING
            || SMP.load(Relaxed) != 0
            || SLEPT.load(Relaxed) != 0
            || rd!("tpidr_el1") != 0
            || hz != HZ.load(Relaxed)
            || period == 0
        {
            log.value(b"wfi_fail", W_STATE); // report only, heartbeat untouched
            log.push_bytes(b"wfi_ok=0\n");
            return false;
        }
        SLEPT.store(1, Relaxed);
        let mut s = [Sleep::default(); SLEEPS];
        for i in 0..SLEEPS {
            mask();
            if STATE.load(Relaxed) != S_RUNNING
                || rd!("cntp_ctl_el0") & 3 != 1
                || rd!("s3_0_c12_c12_7") & 1 == 0
            {
                return sleep_fail(log, W_ARM, i);
            }
            let before = COUNT.load(Relaxed);
            let start = now();
            let cval = start + period;
            CVAL.store(cval, Relaxed); // drift tracker follows the new deadline
            wr!("cntp_cval_el0", cval);
            isb();
            let mut n = 0u32;
            let woke = loop {
                unsafe { asm!("dsb sy", "wfi", options(nostack, preserves_flags)) };
                let t = now();
                n += 1;
                match wfi_step(t, cval, n) {
                    None => continue,
                    Some(true) => break t,
                    Some(false) => return sleep_fail(log, W_EARLY, i),
                }
            };
            unmask(); // the pending timer PPI is taken here
            let limit = woke.saturating_add(period);
            let mut k = 0u32;
            while COUNT.load(Relaxed) == before && now() < limit && k < 2_000_000 {
                relax();
                k += 1;
            }
            mask();
            s[i] = Sleep {
                lat: woke - cval,
                dur: woke - start,
                returns: n as u64,
                serviced: COUNT.load(Relaxed) != before,
            };
            if !s[i].serviced {
                return sleep_fail(log, W_SERVICE, i);
            }
        }
        if !sleep_verdict(&s, period) {
            log.value(b"wfi_lat_0", s[0].lat);
            return sleep_fail(log, W_STATS, SLEEPS);
        }
        unmask(); // 100 Hz heartbeat continues
        log_sleep(log, &s, period);
        true
    }

    fn fail(log: &mut crate::LogBuf, code: u64) -> bool {
        if code == E_TIMEOUT {
            diagnostics(log);
        } else {
            log_diag(log, code, &read_regs());
        }
        shutdown();
        log.push_bytes(b"irq_ok=0\n");
        false
    }

    /// hz = CNTFRQ_EL0. Proves TICKS timer IRQs at RATE_HZ, then leaves the heartbeat running
    /// with IRQs unmasked until shutdown(). On any failure everything is shut down.
    pub fn prove(g: crate::board::Gic, hz: u64, log: &mut crate::LogBuf) -> bool {
        let st = STATE.load(Relaxed);
        if st != S_IDLE && st != S_DOWN {
            // Already set up or running: report only, leave the live heartbeat alone.
            log.value(b"irq_fail", E_STATE);
            log.push_bytes(b"irq_ok=0\n");
            return false;
        }
        mask();
        GICD.store(g.d, Relaxed);
        GICR.store(g.r, Relaxed);
        INTID.store(g.intid, Relaxed);
        let Some(period) = period_for(hz).filter(|_| gic_ok(&g)) else {
            return fail(log, E_PARAM);
        };
        for a in [
            &COUNT,
            &SPURIOUS,
            &UNEXPECTED,
            &STREAK,
            &MISSED,
            &MIN,
            &MAX,
            &TOTAL,
            &LAST,
        ] {
            a.store(0, Relaxed);
        }
        FLAGS.store(0, Relaxed);
        SLEPT.store(0, Relaxed);
        GLEN.store(g.len, Relaxed);
        TYPER.store(NOT_READ, Relaxed);
        HZ.store(hz, Relaxed);
        PERIOD.store(period, Relaxed);
        STATE.store(S_SETUP, Relaxed);
        let (rd, aff) = match bring_up(&g) {
            Ok(v) => v,
            Err(e) => return fail(log, e),
        };

        log.push_bytes(b"irq_wait=bounded_poll\n");
        let start = now();
        CVAL.store(start + period, Relaxed);
        STATE.store(S_RUNNING, Relaxed);
        wr!("cntp_cval_el0", start + period);
        wr!("cntp_ctl_el0", 1); // ENABLE, IMASK=0
        isb();
        let deadline = start + timeout_ticks(hz);
        wait_poll(deadline);
        // IRQs masked here: stable snapshot, no handler touches the log.
        log.value(b"irq_proof_ticks", now().wrapping_sub(start));
        let p = Proof {
            count: COUNT.load(Relaxed),
            spurious: SPURIOUS.load(Relaxed),
            unexpected: UNEXPECTED.load(Relaxed),
            min: MIN.load(Relaxed),
            max: MAX.load(Relaxed),
            total: TOTAL.load(Relaxed),
            missed: MISSED.load(Relaxed),
            failed: STATE.load(Relaxed) != S_RUNNING,
        };
        if p.count < TICKS && !p.failed {
            return fail(log, E_TIMEOUT);
        }
        if !verdict(&p, period) {
            return fail(log, E_STATS);
        }
        log_proof(log, &g, rd, aff, &p, period);
        let regs = read_regs();
        log.value(b"gicd_ctlr", regs.gicd_ctlr);
        log.value(b"gicr_waker", regs.gicr_waker);
        log.value(b"gicr_typer", regs.gicr_typer);
        log.value(b"icc_sre", regs.icc_sre);
        log.value(b"cntp_ctl", regs.cntp_ctl);
        unmask(); // heartbeat keeps counting until shutdown()
        true
    }
}
