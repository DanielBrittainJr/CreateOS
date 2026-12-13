// Host tests for the pure logic in src/irq.rs. Run:
//   rustc --test --edition=2021 checks/irq_tests.rs -o work/irq-host.exe ; work/irq-host.exe
// Expected values are literal numbers from the GICv3 / Generic Timer register layouts.
#[allow(dead_code)]
#[path = "../src/irq.rs"]
mod irq;
use irq::*;

mod board {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct Gic {
        pub d: usize,
        pub r: usize,
        pub len: usize,
        pub intid: u32,
        pub qemu: bool,
    }
}
use board::Gic;

/// Same output format as main.rs LogBuf: value() is hex, push_bytes() is raw.
pub struct LogBuf(String);
impl LogBuf {
    fn value(&mut self, l: &[u8], v: u64) {
        self.0 += &format!("{}=0x{:016x}\n", std::str::from_utf8(l).unwrap(), v);
    }
    fn push_bytes(&mut self, s: &[u8]) {
        self.0 += std::str::from_utf8(s).unwrap();
    }
}
fn keys(s: &str) -> Vec<&str> {
    s.lines().map(|l| l.split('=').next().unwrap()).collect()
}

const QEMU: Gic = Gic {
    d: 0x0800_0000,
    r: 0x080a_0000,
    len: 0xf6_0000,
    intid: 30,
    qemu: true,
};
const HOMESTAR: Gic = Gic {
    d: 0x17a0_0000,
    r: 0x17a6_0000,
    len: 0x10_0000,
    intid: 18,
    qemu: false,
};

#[test]
fn affinity_from_mpidr() {
    assert_eq!(mpidr_aff(0x8000_0000), 0); // QEMU cpu0
    assert_eq!(mpidr_aff(0x8100_0000), 0); // MT=1 cpu0
    assert_eq!(mpidr_aff(0x8100_0100), 0x100); // MT=1, Aff1=1
    assert_eq!(mpidr_aff(0x0000_0012_c103_0405), 0x1203_0405); // Aff3 moved to [31:24], MT/U dropped
}

fn frames(n: usize, mine: usize, last: bool, vlpi: bool) -> impl Fn(usize) -> u64 {
    move |off| {
        let i = off / if vlpi { 0x40000 } else { 0x20000 };
        let aff = if i == mine {
            0x100u64
        } else {
            0x200 + i as u64
        };
        (aff << 32) | if last && i == n - 1 { 0x10 } else { 0 } | if vlpi { 2 } else { 0 }
    }
}

#[test]
fn redistributor_scan() {
    // QEMU region: 0xf60000 / 0x20000 = 123 frames.
    assert_eq!(
        find_redist(0xf6_0000, 0x100, frames(123, 0, true, false)).map(|r| r.0),
        Some(0)
    );
    assert_eq!(
        find_redist(0xf6_0000, 0x100, frames(123, 5, true, false)).map(|r| r.0),
        Some(0xa_0000)
    );
    let (off, t) = find_redist(0x10_0000, 0x100, frames(8, 7, true, false)).unwrap();
    assert_eq!((off, t >> 32, t & 0x10), (0xe_0000, 0x100, 0x10)); // match on the Last frame
                                                                   // GICv4 VLPI frames: stride 0x40000.
    assert_eq!(
        find_redist(0x10_0000, 0x100, frames(4, 2, true, true)).map(|r| r.0),
        Some(0x8_0000)
    );
}

#[test]
fn redistributor_scan_is_bounded() {
    let reads = std::cell::Cell::new(0);
    let f = frames(8, 99, true, false);
    // Last bit stops the walk before the region end.
    assert!(find_redist(0x20_0000, 0x100, |o| {
        reads.set(reads.get() + 1);
        f(o)
    })
    .is_none());
    assert_eq!(reads.get(), 8);
    // No Last bit: stops at len, never reads past it.
    reads.set(0);
    let g = frames(64, 99, false, false);
    assert!(find_redist(0x10_0000, 0x100, |o| {
        assert!(o + 0x20000 <= 0x10_0000);
        reads.set(reads.get() + 1);
        g(o)
    })
    .is_none());
    assert_eq!(reads.get(), 8);
    // Region smaller than one frame: no reads.
    assert!(find_redist(0x1_0000, 0, |_| panic!("read outside region")).is_none());
    // Huge region of RAZ-like non-matching frames: capped.
    reads.set(0);
    assert!(find_redist(usize::MAX / 2, 0x100, |_| {
        reads.set(reads.get() + 1);
        0xffff_ffff_0000_0000
    })
    .is_none());
    assert_eq!(reads.get(), MAX_FRAMES);
}

#[test]
fn pidr2_arch_rev() {
    assert!(arch_rev_ok(0x3b)); // QEMU GICv3
    assert!(arch_rev_ok(0x4b));
    assert!(!arch_rev_ok(0x2b)); // GICv2
    assert!(!arch_rev_ok(0)); // RAZ
    assert!(!arch_rev_ok(0xffff_ffff)); // bus junk
}

#[test]
fn distributor_ctlr_plans() {
    // Single security (DS=1), all off: set ARE first, then Group 1. Group 0 (bit 0) untouched.
    assert_eq!(ctlr_plan(0x40), Some((Some(0x50), Some(0x52))));
    // Already ARE + Group1: no writes.
    assert_eq!(ctlr_plan(0x52), Some((None, None)));
    assert_eq!(ctlr_plan(0x12), Some((None, None)));
    // DS=1 with Group 0 on: preserved, only Group 1 added.
    assert_eq!(ctlr_plan(0x51), Some((None, Some(0x53))));
    // DS=0 Non-secure view, ARE_NS=1, Grp1A off.
    assert_eq!(ctlr_plan(0x10), Some((None, Some(0x12))));
    // RWP is never written back.
    assert_eq!(ctlr_plan(0x8000_0010), Some((None, Some(0x12))));
    // ARE=0 while any group enabled: live ARE change is unsafe -> refuse.
    assert_eq!(ctlr_plan(0x02), None);
    assert_eq!(ctlr_plan(0x41), None);
    assert!(group_readable(0x52) && !group_readable(0x12));
}

#[test]
fn ppi_config_bits() {
    assert!(prio_ok(0xa0) && prio_ok(0xa8));
    assert!(!prio_ok(0) && !prio_ok(0xff) && !prio_ok(0x50));
    assert_eq!(icfgr_level(0xffff_ffff, 30), 0xcfff_ffff); // INTID 30 -> bits 29:28
    assert_eq!(icfgr_level(0xffff_ffff, 18), 0xffff_ffcf); // INTID 18 -> bits 5:4
    assert_eq!(icfgr_level(0x2000_0020, 30), 0x0000_0020); // other PPIs kept
    assert!(is_level(0xdfff_ffff, 30) && !is_level(0x2000_0000, 30));
}

#[test]
fn deadlines_are_drift_free() {
    assert_eq!(next_deadline(1000, 100, 1005), (1100, 0));
    assert_eq!(next_deadline(1000, 100, 1100), (1200, 1)); // exactly on next: skip it
    assert_eq!(next_deadline(1000, 100, 1350), (1400, 3));
    // Variable handler latency never shifts the grid.
    let (p, c0) = (625_000u64, 7_000_000u64);
    let mut c = c0;
    for k in 1..=50u64 {
        let (n, m) = next_deadline(c, p, c + (k * 7919) % (p / 2));
        assert_eq!((n, m), (c0 + k * p, 0));
        c = n;
    }
}

#[test]
fn ack_classes() {
    assert_eq!(classify(30, 30), Kind::Timer);
    assert_eq!(classify(18, 18), Kind::Timer);
    assert_eq!(classify(0xff00_001e, 30), Kind::Timer); // only INTID[23:0]
    for s in [1020, 1021, 1022, 1023, 1024, 0xffffff] {
        assert_eq!(classify(s, 30), Kind::Spurious);
    }
    assert_eq!(classify(27, 30), Kind::Other);
    assert_eq!(classify(33, 18), Kind::Other);
}

#[test]
fn stats_and_verdict() {
    let mut s = (0, 0, 0);
    for d in [100, 90, 110, 100] {
        s = fold(s.0, s.1, s.2, d);
    }
    assert_eq!(s, (90, 110, 400));
    let p = 1000;
    let good = Proof {
        count: 20,
        min: 900,
        max: 1100,
        total: 19 * 1000,
        ..Default::default()
    };
    assert!(verdict(&good, p));
    assert!(verdict(
        &Proof {
            count: 23,
            total: 22 * 1000,
            ..good
        },
        p
    ));
    assert!(!verdict(&Proof { count: 19, ..good }, p)); // too few
    assert!(!verdict(
        &Proof {
            failed: true,
            ..good
        },
        p
    )); // fail-closed event
    assert!(!verdict(&Proof { min: 0, ..good }, p));
    assert!(!verdict(&Proof { min: 2000, ..good }, p)); // min > max
    assert!(!verdict(
        &Proof {
            total: 19 * 400,
            ..good
        },
        p
    )); // storm-fast
    assert!(!verdict(
        &Proof {
            total: 19 * 2100,
            ..good
        },
        p
    )); // too slow
    assert!(!verdict(
        &Proof {
            unexpected: 1,
            ..good
        },
        p
    ));
    assert!(!verdict(&good, 0));
}

#[test]
fn params() {
    assert_eq!(period_for(62_500_000), Some(625_000)); // QEMU CNTFRQ
    assert_eq!(period_for(19_200_000), Some(192_000)); // Homestar CNTFRQ
    assert_eq!(period_for(100), None); // the rate is not the counter frequency
    assert_eq!(period_for(0), None);
    assert_eq!(timeout_ticks(19_200_000), 11_520_000); // 0.6 s
    assert!(timeout_ticks(62_500_000) >= TICKS * 625_000 * 2);
    assert!(gic_ok(&QEMU) && gic_ok(&HOMESTAR));
    assert!(!gic_ok(&Gic { intid: 15, ..QEMU })); // SGI
    assert!(!gic_ok(&Gic { intid: 32, ..QEMU })); // SPI
    assert!(!gic_ok(&Gic { d: 0, ..QEMU }));
    assert!(!gic_ok(&Gic {
        r: 0x080a_1000,
        ..QEMU
    }));
    assert!(!gic_ok(&Gic {
        len: 0x1_0000,
        ..QEMU
    }));
    assert!(!gic_ok(&Gic {
        len: 0x3_0000,
        ..QEMU
    }));
    assert!(!gic_ok(&Gic {
        d: 0x080b_0000,
        ..QEMU
    })); // GICD inside GICR region
    assert!(!gic_ok(&Gic {
        r: usize::MAX & !0xffff,
        ..QEMU
    }));
}

#[test]
fn success_log() {
    let mut l = LogBuf(String::new());
    let p = Proof {
        count: 20,
        spurious: 1,
        min: 624_000,
        max: 626_000,
        total: 19 * 625_000,
        wakeups: 20,
        ..Default::default()
    };
    log_proof(&mut l, &QEMU, 0x080a_0000, 0, &p, 625_000);
    let k = keys(&l.0);
    for want in [
        "gicd_base",
        "gicr_base",
        "gicr_matched",
        "gicr_aff",
        "timer_intid",
        "irq_count",
        "irq_spurious",
        "irq_min_ticks",
        "irq_max_ticks",
        "irq_total_ticks",
        "wfi_wakeups",
    ] {
        assert!(k.contains(&want), "missing {want}");
    }
    assert!(l.0.contains("gicd_base=0x0000000008000000\n"));
    assert!(l.0.contains("timer_intid=0x000000000000001e\n"));
    assert!(l.0.contains("irq_count=0x0000000000000014\n"));
    assert!(l.0.ends_with("irq_ok=1\n")); // decimal literal, last line
    assert!(!l.0.contains("irq_ok=0") && !l.0.contains("irq_timeout"));
}

#[test]
fn failure_logs() {
    let r = Regs {
        gicd: HOMESTAR.d as u64,
        gicr: HOMESTAR.r as u64,
        intid: 18,
        gicd_ctlr: 0x12,
        gicr_waker: 0,
        gicr_typer: 0x100_0000_0010,
        icc_sre: 7,
        cntp_ctl: 5,
        count: 3,
        spurious: 0,
        unexpected: 0,
    };
    let mut l = LogBuf(String::new());
    log_diag(&mut l, E_TIMEOUT, &r);
    l.push_bytes(b"irq_ok=0\n"); // as prove() does after shutdown
    assert!(l.0.starts_with("irq_timeout=1\n"));
    let k = keys(&l.0);
    for want in [
        "gicd_ctlr",
        "gicr_waker",
        "gicr_typer",
        "icc_sre",
        "cntp_ctl",
        "irq_count",
        "irq_ok",
    ] {
        assert!(k.contains(&want), "missing {want}");
    }
    assert!(
        l.0.contains("cntp_ctl=0x0000000000000005\n")
            && l.0.contains("irq_count=0x0000000000000003\n")
    );
    assert!(l.0.ends_with("irq_ok=0\n") && !l.0.contains("irq_ok=1"));

    // Non-timeout failure before the GIC was touched: code, and NOT_READ markers.
    let mut l = LogBuf(String::new());
    let n = Regs {
        gicd_ctlr: NOT_READ,
        gicr_waker: NOT_READ,
        gicr_typer: NOT_READ,
        icc_sre: NOT_READ,
        cntp_ctl: NOT_READ,
        ..r
    };
    log_diag(&mut l, E_CPU, &n);
    assert!(l.0.starts_with("irq_fail=0x0000000000000003\n") && !l.0.contains("irq_timeout"));
    assert!(l.0.contains("gicd_ctlr=0xffffffffffffffff\n"));
}

#[test]
fn count_starts_at_zero_on_host() {
    assert_eq!(count(), 0);
}
