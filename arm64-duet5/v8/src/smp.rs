//! PSCI SMP for up to 8 cores: serialized CPU_ON, SGI round-trip proof, bounded shutdown.
//! Only CPU0 logs. Each secondary writes only its own STAT/EXIT slot, its own stacks and its
//! own GICR (plus renderer work inside crate::dispatch::poll). Cross-core atomics use plain
//! load-acquire/store-release (no exclusives). Pure logic is host-tested (checks/smp_tests.rs).
use core::sync::atomic::{
    AtomicU64,
    Ordering::{Acquire, Relaxed, Release},
};

pub const MAX_CPUS: usize = 8;
pub const PINGS: u64 = 4; // SGI round trips per secondary
pub const STORM: u64 = 32; // non-ping IRQs in a row on a secondary before it masks Group 1
pub const SPIN_CAP: u32 = 50_000_000; // iteration cap for every wait (stuck counter)

// PSCI function IDs.
pub const PSCI_VERSION: u64 = 0x8400_0000;
pub const CPU_OFF: u64 = 0x8400_0002;
pub const CPU_ON: u64 = 0xc400_0003;
pub const AFFINITY_INFO: u64 = 0xc400_0004;
pub const AFF_OFF: i64 = 1;

// CPU0 view per core (cpuN_status).
pub const C_ONLINE: u64 = 1;
pub const C_REFUSED: u64 = 2; // CPU_ON returned an error
pub const C_TIMEOUT: u64 = 3; // never reported ready
pub const C_FAILED: u64 = 4; // secondary reported a failure (cpuN_err)
pub const C_SGI: u64 = 5; // SGI round trip failed

// Secondary-written state (cpuN_state).
pub const S_NONE: u64 = 0;
pub const S_ENTERED: u64 = 1;
pub const S_READY: u64 = 2;
pub const S_FAILED: u64 = 3;
pub const S_DOWN: u64 = 4;

// Secondary error codes (cpuN_err).
pub const X_MMU: u64 = 1; // arch::secondary_ok refused
pub const X_HANDOFF: u64 = 3;
pub const X_CPU: u64 = 2; // MPIDR is not the expected core
pub const X_GIC: u64 = 0x100; // + irq::E_* code
pub const X_FAULT: u64 = 0x200; // secondary_fault

// EXIT flag, written with MMU and caches off just before CPU_OFF.
pub const EXIT_CLEAN: u64 = 0xc1ea_0001;
pub const EXIT_DIRTY: u64 = 0xd127_0002; // orderly, but GIC teardown did not verify
pub const EXIT_FAULT: u64 = 0xfa17_0003;

// start() refusal codes (smp_fail).
pub const F_STATE: u64 = 1;
pub const F_TOPO: u64 = 2;
pub const F_PSCI: u64 = 3;
pub const F_MAP: u64 = 4;
pub const F_GIC: u64 = 5;

fn aff(x: u64) -> u32 {
    crate::irq::mpidr_aff(x)
}

/// PSCI >= 0.2 (CPU_ON/AFFINITY_INFO/CPU_OFF with standard IDs). Negative = NOT_SUPPORTED.
pub fn psci_ok(v: u64) -> bool {
    let v = v as u32;
    v & 0x8000_0000 == 0 && (v >> 16 >= 1 || v & 0xffff >= 2)
}
/// PSCI return values are int32 in w0.
pub fn psci_ret(x0: u64) -> i64 {
    x0 as u32 as i32 as i64
}
/// Raw PSCI affinity in MPIDR layout: no MT/U/RES bits, Aff0 encodable in an SGI target list.
pub fn id_ok(id: u64) -> bool {
    id & !0xff_00ff_ffff == 0 && id & 0xff < 16
}

pub fn topo_check(ids: &[u64; MAX_CPUS], n: usize, own_mpidr: u64) -> Result<(), u64> {
    if !(1..=MAX_CPUS).contains(&n) || !id_ok(ids[0]) || aff(ids[0]) != aff(own_mpidr) {
        return Err(F_TOPO);
    }
    for i in 1..n {
        if !id_ok(ids[i]) || (0..i).any(|j| aff(ids[j]) == aff(ids[i])) {
            return Err(F_TOPO);
        }
    }
    Ok(())
}

/// Per-core stacks below/at `top` (arch.rs layout): normal [top-64K, top) and fault
/// [top-0x15000, top-0x11000); the 4K guard between them is never touched.
pub fn stack_ranges(top: usize) -> [(usize, usize); 2] {
    [(top - 0x1_0000, top), (top - 0x1_5000, top - 0x1_1000)]
}
pub fn top_ok(top: u64) -> bool {
    top != 0 && top % 16 == 0 && top >= 0x1_5000
}
/// Entry must be 4-aligned code inside the image, below CPU0's stack.
pub fn entry_ok(entry: u64, base: u64, top0: u64) -> bool {
    entry != 0 && entry % 4 == 0 && entry >= base && entry < top0
}
pub fn elapsed(t0: u64, t: u64) -> u64 {
    t.wrapping_sub(t0)
}

/// "cpu<N>_<suffix>" into a stack buffer (no pointer tables in the image).
pub fn label(buf: &mut [u8; 40], slot: usize, suffix: &[u8]) -> usize {
    let n = suffix.len().min(34);
    buf[..3].copy_from_slice(b"cpu");
    buf[3] = b'0' + (slot % 10) as u8;
    buf[4] = b'_';
    buf[5..5 + n].copy_from_slice(&suffix[..n]);
    5 + n
}
pub fn put(log: &mut crate::LogBuf, slot: usize, suffix: &[u8], v: u64) {
    let mut b = [0u8; 40];
    let n = label(&mut b, slot, suffix);
    log.value(&b[..n], v);
}

/// CPU0 result for one secondary.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Core {
    pub psci: i64,
    pub status: u64,
    pub started: bool,
    pub pings: u64,
    pub rtt_min: u64,
    pub rtt_max: u64,
}

/// Snapshot of a secondary's own report.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Snap {
    pub state: u64,
    pub err: u64,
    pub midr: u64,
    pub mpidr: u64,
    pub el: u64,
    pub gicr: u64,
    pub mmu: u64,
    pub sgi_rx: u64,
}

pub fn log_core(log: &mut crate::LogBuf, slot: usize, c: &Core, s: &Snap) {
    put(log, slot, b"psci_on", c.psci as u64);
    put(log, slot, b"status", c.status);
    put(log, slot, b"state", s.state);
    put(log, slot, b"err", s.err);
    put(log, slot, b"midr_el1", s.midr);
    put(log, slot, b"mpidr_el1", s.mpidr);
    put(log, slot, b"entry_el", s.el);
    put(log, slot, b"gicr_matched", s.gicr);
    put(log, slot, b"mmu_ok", s.mmu);
    put(log, slot, b"sgi_rx", s.sgi_rx);
}

/// What CPU0 needs from the machine; the hardware version is below, a simulator in the tests.
pub trait Plat {
    fn now(&mut self) -> u64;
    fn cpu_on(&mut self, slot: usize) -> i64;
    fn state(&mut self, slot: usize) -> u64;
    fn send_ping(&mut self, slot: usize) -> bool;
    fn replies(&mut self) -> u64;
    fn sgi_rx(&mut self, slot: usize) -> u64;
    fn go(&mut self, slot: usize);
    fn stop(&mut self, slot: usize);
    fn off(&mut self, slot: usize) -> bool;
    fn relax(&mut self);
}

/// Bounded spin: true if done() holds before `limit` ticks (or SPIN_CAP iterations) pass.
pub fn spin<P: Plat>(p: &mut P, limit: u64, mut done: impl FnMut(&mut P) -> bool) -> bool {
    let t0 = p.now();
    for _ in 0..SPIN_CAP {
        if done(p) {
            return true;
        }
        if elapsed(t0, p.now()) > limit {
            break;
        }
        p.relax();
    }
    done(p)
}

/// One serialized bring-up: CPU_ON, wait ready (100 ms), PINGS SGI round trips (10 ms each),
/// then GO. Any failure after a successful CPU_ON sets that core's STOP flag (fallback).
pub fn bring_one<P: Plat>(p: &mut P, slot: usize, hz: u64) -> Core {
    let mut c = Core {
        psci: p.cpu_on(slot),
        ..Core::default()
    };
    if c.psci != 0 {
        c.status = C_REFUSED;
        return c;
    }
    c.started = true;
    let mut st = S_NONE;
    let came = spin(p, hz / 10, |p| {
        st = p.state(slot);
        st >= S_READY
    });
    if st != S_READY {
        p.stop(slot);
        c.status = if came { C_FAILED } else { C_TIMEOUT };
        return c;
    }
    for _ in 0..PINGS {
        let before = p.replies();
        let t0 = p.now();
        if !p.send_ping(slot) || !spin(p, hz / 100, |p| p.replies() != before) {
            p.stop(slot);
            c.status = C_SGI;
            return c;
        }
        let d = elapsed(t0, p.now());
        c.rtt_min = if c.pings == 0 { d } else { c.rtt_min.min(d) };
        c.rtt_max = c.rtt_max.max(d);
        c.pings += 1;
    }
    if p.sgi_rx(slot) != PINGS || p.state(slot) != S_READY {
        p.stop(slot);
        c.status = C_SGI;
        return c;
    }
    p.go(slot);
    c.status = C_ONLINE;
    c
}

/// Signal STOP to every started core, then poll AFFINITY_INFO until all report OFF or the
/// global 500 ms deadline passes. Returns the mask of cores seen OFF.
pub fn halt<P: Plat>(p: &mut P, started: u32, hz: u64) -> u32 {
    for s in 1..MAX_CPUS {
        if started & 1 << s != 0 {
            p.stop(s);
        }
    }
    let mut off = 0u32;
    spin(p, hz / 2, |p| {
        for s in 1..MAX_CPUS {
            if started & !off & 1 << s != 0 && p.off(s) {
                off |= 1 << s;
            }
        }
        off == started
    });
    off
}

// ---- shared state ----
#[repr(C, align(128))]
pub struct Cmd {
    id: AtomicU64,
    go: AtomicU64,
    stop: AtomicU64,
}
#[repr(C, align(128))]
pub struct Stat {
    state: AtomicU64,
    err: AtomicU64,
    midr: AtomicU64,
    mpidr: AtomicU64,
    el: AtomicU64,
    gicr: AtomicU64,
    mmu: AtomicU64,
    sgi_rx: AtomicU64,
    bad: AtomicU64,
    tear: AtomicU64,
}
#[repr(C, align(128))]
pub struct Exit {
    flag: AtomicU64,
    ret: AtomicU64,
}
const Z: AtomicU64 = AtomicU64::new(0);
const CMD0: Cmd = Cmd {
    id: Z,
    go: Z,
    stop: Z,
};
const STAT0: Stat = Stat {
    state: Z,
    err: Z,
    midr: Z,
    mpidr: Z,
    el: Z,
    gicr: Z,
    mmu: Z,
    sgi_rx: Z,
    bad: Z,
    tear: Z,
};
const EXIT0: Exit = Exit { flag: Z, ret: Z };
static CMD: [Cmd; MAX_CPUS] = [CMD0; MAX_CPUS]; // CPU0 writes
static STAT: [Stat; MAX_CPUS] = [STAT0; MAX_CPUS]; // slot N writes only STAT[N]
static EXIT: [Exit; MAX_CPUS] = [EXIT0; MAX_CPUS]; // slot N, MMU off, only EXIT[N]
static CPU0_ID: AtomicU64 = AtomicU64::new(0);
static HVC: AtomicU64 = AtomicU64::new(0);
static HZ: AtomicU64 = AtomicU64::new(0);
static REPLIES: AtomicU64 = AtomicU64::new(0); // CPU0 IRQ handler only
static PHASE: AtomicU64 = AtomicU64::new(0); // 0 idle, 1 started, 2 stopped
static STARTED: AtomicU64 = AtomicU64::new(0);

fn snap(slot: usize) -> Snap {
    let s = &STAT[slot];
    Snap {
        state: s.state.load(Acquire),
        err: s.err.load(Relaxed),
        midr: s.midr.load(Relaxed),
        mpidr: s.mpidr.load(Relaxed),
        el: s.el.load(Relaxed),
        gicr: s.gicr.load(Relaxed),
        mmu: s.mmu.load(Relaxed),
        sgi_rx: s.sgi_rx.load(Relaxed),
    }
}

/// CPU0 IRQ handler: one SGI 0 reply arrived.
pub fn cpu0_reply() {
    REPLIES.store(REPLIES.load(Relaxed).wrapping_add(1), Relaxed);
}

#[cfg(target_arch = "aarch64")]
pub use hw::{emergency_stop, secondary_fault, secondary_irq, start, stop};

#[cfg(target_arch = "aarch64")]
mod hw {
    use super::*;
    use crate::irq::Kind;
    use core::arch::{asm, global_asm};

    // Secondary entry from PSCI CPU_ON: x0 = context_id = slot 1..7. MMU/caches off.
    // Everything before MMU-on is position independent (BOOT_MAP via ADRP). Stack and fault
    // stack are invalidated (DC IVAC, guard skipped) before first use. x20 = entry EL.
    // BOOT_MAP words: [ttbr0, mair, tcr, vbar, load_base, stack_top0..stack_top7].
    global_asm!(
        r#"
.section .text._secondary_entry, "ax"
.global _secondary_entry
.balign 4
_secondary_entry:
    msr daifset, #0xf
    mov x19, x0
    sub x1, x19, #1
    cmp x1, #6
    b.hi 9f
    adrp x21, BOOT_MAP
    add x21, x21, :lo12:BOOT_MAP
    add x2, x21, #40
    ldr x22, [x2, x19, lsl #3]
    cbz x22, 9f
    tst x22, #15
    b.ne 9f
    ldr x3, [x21]
    cbz x3, 9f
    mrs x20, CurrentEL
    ubfx x20, x20, #2, #2
    cmp x20, #1
    b.eq 3f
    cmp x20, #2
    b.ne 9f
    mov x24,xzr
    mov x3, #(1 << 31)
    msr hcr_el2, x3
    isb
    mrs x3, id_aa64pfr0_el1
    ubfx x3, x3, #24, #4
    cbz x3, 2f
    mrs x3, S3_4_C12_C9_5
    orr x3, x3, #1
    orr x3, x3, #8
    msr S3_4_C12_C9_5, x3
    isb
    mrs x3, S3_4_C12_C9_5
    tbz x3, #0, 2f
    tbz x3, #3, 2f
    msr S3_4_C12_C11_0, xzr
    isb
    mrs x3,S3_4_C12_C11_0
    tbnz x3,#0,2f
    mov x24,#1
2:
    mov x3, #3
    msr cnthctl_el2, x3
    msr cntvoff_el2, xzr
    msr cptr_el2, xzr
    mrs x3, midr_el1
    msr vpidr_el2, x3
    mrs x3, mpidr_el1
    msr vmpidr_el2, x3
    movz x23, #0x0800
    movk x23, #0x30d0, lsl #16
    msr sctlr_el1, x23
    msr sp_el1,x22
    adrp x9, PER_CPU
    add x9, x9, :lo12:PER_CPU
    add x9, x9, x19, lsl #12
    msr tpidr_el1, x9
    ldr x3,[x21,#24]
    msr vbar_el1,x3
    mov x3, #0x3c5
    msr spsr_el2, x3
    adr x3, 4f
    msr elr_el2, x3
    isb
    eret
3:
    mov x24,#1
    mrs x23, sctlr_el1
    bic x23, x23, #1
    bic x23, x23, #4
    bic x23, x23, #0x1000
    msr sctlr_el1, x23
    isb
4:
    msr spsel, #1
    adrp x9, PER_CPU
    add x9, x9, :lo12:PER_CPU
    add x9, x9, x19, lsl #12
    msr tpidr_el1, x9
    msr cntkctl_el1,xzr
    msr cpacr_el1,xzr
    bic x23, x23, #0x200
    bic x23, x23, #0x8000
    bic x23, x23, #0x4000000
    mrs x9, ctr_el0
    ubfx x9, x9, #16, #4
    mov x10, #4
    lsl x9, x10, x9
    sub x10, x22, #0x10, lsl #12
5:
    dc ivac, x10
    add x10, x10, x9
    cmp x10, x22
    b.lo 5b
    sub x10, x22, #0x15, lsl #12
    sub x11, x22, #0x11, lsl #12
6:
    dc ivac, x10
    add x10, x10, x9
    cmp x10, x11
    b.lo 6b
    dsb sy
    ic iallu
    dsb sy
    isb
    ldr x3, [x21, #8]
    msr mair_el1, x3
    ldr x3, [x21, #16]
    msr tcr_el1, x3
    msr ttbr1_el1, xzr
    ldr x3, [x21]
    msr ttbr0_el1, x3
    ldr x3, [x21, #24]
    msr vbar_el1, x3
    isb
    tlbi vmalle1
    dsb sy
    isb
    orr x23, x23, #1
    orr x23, x23, #4
    orr x23, x23, #0x1000
    orr x23, x23, #0x80000
    msr sctlr_el1, x23
    isb
    mov sp, x22
    mov x0, x19
    mov x1, x20
    mov x2,x24
    bl smp_secondary_main
9:
    b 9b
"#
    );

    macro_rules! sysreg {
        ($r:literal) => {{
            let v: u64;
            unsafe { asm!(concat!("mrs {0}, ", $r), out(reg) v, options(nostack, preserves_flags)) };
            v
        }};
    }
    macro_rules! pc {
        ($s:literal) => {{
            let a: usize;
            unsafe {
                asm!(concat!("adrp {0}, ", $s), concat!("add {0}, {0}, :lo12:", $s),
                     out(reg) a, options(nomem, nostack, preserves_flags))
            };
            a
        }};
    }
    /// BOOT_MAP word i (read-only after arch publishes it).
    fn map(i: usize) -> u64 {
        let address = pc!("BOOT_MAP") as *const u64;
        unsafe { core::ptr::read_volatile(address.add(i)) }
    }
    fn relax() {
        unsafe { asm!("yield", options(nomem, nostack, preserves_flags)) }
    }
    fn mask_all() {
        unsafe { asm!("msr daifset, #0xf", options(nostack, preserves_flags)) }
    }
    fn park() -> ! {
        loop {
            relax();
        }
    }

    /// SMCCC call; x0-x17 treated as clobbered (SMCCC 1.0).
    fn call(f: u64, a: u64, b: u64, c: u64) -> u64 {
        let r: u64;
        macro_rules! go {
            ($i:literal) => {
                unsafe {
                    asm!($i, inlateout("x0") f => r, inlateout("x1") a => _,
                         inlateout("x2") b => _, inlateout("x3") c => _,
                         out("x4") _, out("x5") _, out("x6") _, out("x7") _, out("x8") _,
                         out("x9") _, out("x10") _, out("x11") _, out("x12") _, out("x13") _,
                         out("x14") _, out("x15") _, out("x16") _, out("x17") _, options(nostack))
                }
            };
        }
        if HVC.load(Relaxed) != 0 {
            go!("hvc #0")
        } else {
            go!("smc #0")
        }
        r
    }

    struct Hw {
        entry: u64,
    }
    impl Plat for Hw {
        fn now(&mut self) -> u64 {
            crate::read_cntpct_el0()
        }
        fn cpu_on(&mut self, slot: usize) -> i64 {
            psci_ret(call(
                CPU_ON,
                CMD[slot].id.load(Relaxed),
                self.entry,
                slot as u64,
            ))
        }
        fn state(&mut self, slot: usize) -> u64 {
            STAT[slot].state.load(Acquire)
        }
        fn send_ping(&mut self, slot: usize) -> bool {
            crate::irq::send_sgi(CMD[slot].id.load(Relaxed), 1)
        }
        fn replies(&mut self) -> u64 {
            REPLIES.load(Relaxed)
        }
        fn sgi_rx(&mut self, slot: usize) -> u64 {
            STAT[slot].sgi_rx.load(Acquire)
        }
        fn go(&mut self, slot: usize) {
            CMD[slot].go.store(1, Release)
        }
        fn stop(&mut self, slot: usize) {
            CMD[slot].stop.store(1, Release);
            unsafe { asm!("dsb sy", options(nostack, preserves_flags)) };
        }
        fn off(&mut self, slot: usize) -> bool {
            psci_ret(call(AFFINITY_INFO, CMD[slot].id.load(Relaxed), 0, 0)) == AFF_OFF
        }
        fn relax(&mut self) {
            relax()
        }
    }

    // ---- secondary side ----

    /// Secondary IRQ hook (from irq::rust_irq_handler, already acknowledged and EOIed).
    /// SGI 1: count it, then reply SGI 0 to CPU0. False = storm/bad slot: mask Group 1.
    pub fn secondary_irq(slot: usize, k: Kind) -> bool {
        if !(1..MAX_CPUS).contains(&slot) {
            return false;
        }
        let s = &STAT[slot];
        if k == Kind::Sgi1 {
            s.bad.store(0, Relaxed);
            s.sgi_rx.store(s.sgi_rx.load(Relaxed) + 1, Release);
            if CMD[slot].go.load(Acquire) != 0 {
                crate::dispatch::interrupt(slot);
                return true;
            }
            return crate::irq::send_sgi(CPU0_ID.load(Relaxed), 0);
        }
        let b = s.bad.load(Relaxed) + 1;
        s.bad.store(b, Relaxed);
        b <= STORM
    }

    #[no_mangle]
    extern "C" fn smp_secondary_main(slot: usize, el: u64, handoff: u64) -> ! {
        let s = &STAT[slot];
        s.el.store(el, Relaxed);
        s.midr.store(sysreg!("midr_el1"), Relaxed);
        let mpidr = sysreg!("mpidr_el1");
        s.mpidr.store(mpidr, Relaxed);
        s.state.store(S_ENTERED, Release);
        if handoff != 1 {
            teardown(slot, X_HANDOFF);
        }
        if map(4) == 0x80000000
            && sysreg!("midr_el1") != if slot < 6 { 0x51df805e } else { 0x51ff804f }
        {
            teardown(slot, X_CPU)
        }
        if !crate::arch::secondary_ok(slot) {
            teardown(slot, X_MMU);
        }
        s.mmu.store(1, Relaxed);
        if aff(mpidr) != aff(CMD[slot].id.load(Acquire)) {
            teardown(slot, X_CPU);
        }
        match crate::irq::secondary_gic(&s.gicr) {
            Ok((rd, _)) => s.gicr.store(rd as u64, Relaxed),
            Err(e) => teardown(slot, X_GIC + e),
        }
        s.state.store(S_READY, Release);
        unsafe { asm!("msr daifclr, #2", "isb", options(nostack, preserves_flags)) };
        let c = &CMD[slot];
        while c.stop.load(Acquire) == 0 {
            if c.go.load(Acquire) != 0 {
                crate::dispatch::poll(slot);
            } else {
                relax();
            }
        }
        teardown(slot, 0)
    }

    /// Called by _vec_common (on this core's fault stack) for a fault with TPIDR_EL1 != 0.
    #[no_mangle]
    pub extern "C" fn secondary_fault(slot: usize) -> ! {
        mask_all();
        if !(1..MAX_CPUS).contains(&slot) || sysreg!("sctlr_el1") & 1 == 0 {
            raw_off(); // MMU off: no coherent stores possible, just leave
        }
        if STAT[slot].tear.load(Relaxed) != 0 {
            raw_off(); // fault during teardown
        }
        teardown(slot, X_FAULT)
    }

    fn raw_off() -> ! {
        call(CPU_OFF, 0, 0, 0);
        park()
    }

    /// Mask, GIC off on this core, record, clean+invalidate own stacks and slot lines, MMU and
    /// caches off, EXIT flag (non-cacheable store), CPU_OFF. CPU0 confirms via AFFINITY_INFO.
    fn teardown(slot: usize, err: u64) -> ! {
        mask_all();
        let s = &STAT[slot];
        if s.tear.load(Relaxed) != 0 {
            raw_off();
        }
        s.tear.store(1, Relaxed);
        let gic = err == X_HANDOFF || crate::irq::secondary_gic_off(s.gicr.load(Relaxed) as usize);
        if err != 0 {
            s.err.store(err, Relaxed);
        }
        s.state
            .store(if err != 0 { S_FAILED } else { S_DOWN }, Release);
        let code = if err == X_FAULT {
            EXIT_FAULT
        } else if gic {
            EXIT_CLEAN
        } else {
            EXIT_DIRTY
        };
        crate::switch_root(0);
        crate::dispatch::clean_slot(slot);
        let [n, f] = stack_ranges(map(5 + slot) as usize);
        let stat = s as *const Stat as usize;
        let exit = &EXIT[slot] as *const Exit as usize;
        // No stack use from here on. Identity map: the same addresses are valid with M=0.
        unsafe {
            asm!(
                "dsb sy",
                "mrs x9, ctr_el0", "ubfx x9, x9, #16, #4", "mov x10, #4", "lsl x9, x10, x9",
                "mov x10, x20",
                "2: dc civac, x10", "add x10, x10, x9", "cmp x10, x21", "b.lo 2b",
                "mov x10, x22",
                "3: dc civac, x10", "add x10, x10, x9", "cmp x10, x23", "b.lo 3b",
                "mov x10, x24", "add x11, x24, #128",
                "4: dc civac, x10", "add x10, x10, x9", "cmp x10, x11", "b.lo 4b",
                "dc civac, x25",
                "dsb sy", "isb",
                "mrs x10, sctlr_el1",
                "bic x10, x10, #1", "bic x10, x10, #4", "bic x10, x10, #0x1000",
                "bic x10, x10, #0x80000",
                "msr sctlr_el1, x10", "isb",
                "tlbi vmalle1","dsb sy","isb","msr ttbr0_el1,xzr","isb",
                "ic iallu", "dsb sy", "isb",
                "str x26, [x25]", "dsb sy",
                "movz x0, #0x0002", "movk x0, #0x8400, lsl #16",
                "cbz x27, 5f", "hvc #0", "b 6f", "5: smc #0", "6:",
                "str x0, [x25, #8]", "dsb sy",
                "7: b 7b",
                in("x20") n.0, in("x21") n.1, in("x22") f.0, in("x23") f.1,
                in("x24") stat, in("x25") exit, in("x26") code, in("x27") HVC.load(Relaxed),
                options(noreturn, nostack)
            )
        }
    }

    // ---- CPU0 side ----

    fn refuse(log: &mut crate::LogBuf, code: u64) -> u32 {
        log.value(b"smp_fail", code);
        log.value(b"smp_online", 1);
        log.value(b"smp_online_mask", 1);
        1
    }

    /// CPU0 only, once, after MMU + W^X audit, irq::prove (before EL0 workers). Returns the
    /// ONLINE mask including CPU0 (1 if no secondary came online).
    pub fn start(
        g: crate::board::Gic,
        topo: crate::board::Topology,
        hz: u64,
        log: &mut crate::LogBuf,
    ) -> u32 {
        log.value(b"smp_expected", topo.n as u64);
        if PHASE.load(Relaxed) != 0 || crate::slot() != 0 {
            return refuse(log, F_STATE);
        }
        PHASE.store(1, Relaxed);

        if !crate::irq::running()
            || !crate::irq::gic_ok(&g)
            || crate::irq::period_for(hz).is_none()
            || sysreg!("sctlr_el1") & 5 != 5
        {
            return refuse(log, F_STATE);
        }
        if topo_check(&topo.ids, topo.n, sysreg!("mpidr_el1")).is_err() {
            return refuse(log, F_TOPO);
        }
        HVC.store(topo.hvc as u64, Relaxed);
        log.value(b"psci_conduit_hvc", topo.hvc as u64);
        let ver = call(PSCI_VERSION, 0, 0, 0);
        log.value(b"psci_version", ver);
        if !psci_ok(ver) {
            return refuse(log, F_PSCI);
        }
        let entry = pc!("_secondary_entry") as u64;
        if map(0) == 0
            || !entry_ok(entry, map(4), map(5))
            || !(1..topo.n).all(|s| top_ok(map(5 + s)))
        {
            return refuse(log, F_MAP);
        }
        if !crate::irq::cpu0_sgi() {
            return refuse(log, F_GIC);
        }
        CPU0_ID.store(topo.ids[0], Relaxed);
        HZ.store(hz, Relaxed);
        REPLIES.store(0, Relaxed);
        for s in 0..MAX_CPUS {
            CMD[s]
                .id
                .store(if s < topo.n { topo.ids[s] } else { 0 }, Relaxed);
            CMD[s].go.store(0, Relaxed);
            CMD[s].stop.store(0, Relaxed);
            for a in [&STAT[s].state, &STAT[s].err, &STAT[s].midr, &STAT[s].mpidr] {
                a.store(0, Relaxed);
            }
            for a in [&STAT[s].el, &STAT[s].gicr, &STAT[s].mmu, &STAT[s].sgi_rx] {
                a.store(0, Relaxed);
            }
            STAT[s].bad.store(0, Relaxed);
            STAT[s].tear.store(0, Relaxed);
            EXIT[s].flag.store(0, Relaxed);
            EXIT[s].ret.store(0, Relaxed);
        }
        crate::arch::publish(); // handoff, stacks, slots to PoC + DSB SY
        let mut p = Hw { entry };
        let (mut started, mut online) = (0u32, 1u32);
        let (mut trips, mut lo, mut hi) = (0u64, 0u64, 0u64);
        for s in 1..topo.n {
            // Published before CPU_ON so emergency_stop() covers a core in flight
            // (AFFINITY_INFO reports OFF for one that never started).
            STARTED.store((started | 1 << s) as u64, Release);
            let c = bring_one(&mut p, s, hz);
            if c.started {
                started |= 1 << s;
            }
            if c.status == C_ONLINE {
                online |= 1 << s;
            }
            if c.pings != 0 {
                lo = if trips == 0 {
                    c.rtt_min
                } else {
                    lo.min(c.rtt_min)
                };
                hi = hi.max(c.rtt_max);
                trips += c.pings;
            }
            log_core(log, s, &c, &snap(s));
        }
        STARTED.store(started as u64, Release);
        log.value(b"smp_online", online.count_ones() as u64);
        log.value(b"smp_online_mask", online as u64);
        log.value(b"smp_started_mask", started as u64);
        log.value(b"sgi_roundtrips", trips);
        log.value(b"sgi_min_ticks", lo);
        log.value(b"sgi_max_ticks", hi);
        online
    }

    /// CPU0's view of a secondary's EXIT line (written with caches off): drop any stale copy.
    fn exit_flag(slot: usize) -> (u64, u64) {
        let e = &EXIT[slot];
        unsafe {
            asm!("dc civac, {0}", "dsb sy", in(reg) e as *const Exit as usize, options(nostack))
        };
        (e.flag.load(Acquire), e.ret.load(Acquire))
    }

    /// Stop all started secondaries; OFF checked via AFFINITY_INFO, 500 ms global deadline.
    pub fn stop(log: &mut crate::LogBuf) -> bool {
        let started = if PHASE.load(Relaxed) == 0 {
            0
        } else {
            STARTED.load(Acquire) as u32
        };
        let off = halt(&mut Hw { entry: 0 }, started, HZ.load(Relaxed));
        PHASE.store(2, Relaxed);
        let mut clean = true;
        for s in 1..MAX_CPUS {
            if started & 1 << s != 0 {
                let (flag, ret) = exit_flag(s);
                put(log, s, b"exit_flag", flag);
                if ret != 0 {
                    put(log, s, b"cpu_off_ret", ret);
                }
                put(log, s, b"clean_exit", (flag == EXIT_CLEAN) as u64);
                put(log, s, b"state_final", STAT[s].state.load(Acquire));
                clean &= flag == EXIT_CLEAN && ret == 0;
            }
        }
        log.value(b"smp_off_mask", off as u64);
        log.value(b"smp_affinity_off", (off == started) as u64);
        log.value(b"smp_off_ok", (off == started && clean) as u64);
        off == started && clean
    }

    /// CPU0 fault path: no logging, bounded (500 ms). True if every started core is OFF.
    pub fn emergency_stop() -> bool {
        if PHASE.load(Relaxed) != 1 {
            return true;
        }
        let started = STARTED.load(Acquire) as u32;
        halt(&mut Hw { entry: 0 }, started, HZ.load(Relaxed)) == started
    }
}
