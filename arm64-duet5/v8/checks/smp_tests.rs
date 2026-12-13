// Host tests for the pure logic in src/smp.rs (with src/irq.rs for affinity helpers). Run:
//   rustc --test --edition=2021 -O checks/smp_tests.rs -o work/smp-host.exe ; work/smp-host.exe
#![allow(dead_code, unused_imports)]
#[path = "../src/irq.rs"]
mod irq;
#[path = "../src/smp.rs"]
mod smp;
use smp::*;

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

/// Same output format as main.rs LogBuf.
pub struct LogBuf(String);
impl LogBuf {
    fn value(&mut self, l: &[u8], v: u64) {
        self.0 += &format!("{}=0x{:016x}\n", std::str::from_utf8(l).unwrap(), v);
    }
    fn push_bytes(&mut self, s: &[u8]) {
        self.0 += std::str::from_utf8(s).unwrap();
    }
}

const HZ: u64 = 19_200_000; // Homestar CNTFRQ
const HOMESTAR: [u64; 8] = [0x000, 0x100, 0x200, 0x300, 0x400, 0x500, 0x600, 0x700];
const QEMU: [u64; 8] = [0, 1, 2, 3, 4, 5, 6, 7];

#[test]
fn psci_values() {
    assert!(psci_ok(0x0001_0000)); // 1.0
    assert!(psci_ok(0x0001_0001)); // 1.1
    assert!(psci_ok(0x0000_0002)); // 0.2
    assert!(!psci_ok(0x0000_0001)); // 0.1: no standard IDs
    assert!(!psci_ok(0xffff_ffff)); // NOT_SUPPORTED (-1)
    assert!(!psci_ok(0xffff_ffff_ffff_ffff));
    assert_eq!(psci_ret(0), 0);
    assert_eq!(psci_ret(0xffff_fffc), -4); // ALREADY_ON in w0
    assert_eq!(psci_ret(0xffff_ffff_ffff_fffe), -2);
    assert_eq!(psci_ret(1), AFF_OFF);
    assert_eq!(
        (CPU_ON, AFFINITY_INFO, CPU_OFF, PSCI_VERSION),
        (0xc400_0003, 0xc400_0004, 0x8400_0002, 0x8400_0000)
    );
}

#[test]
fn topology_checks() {
    assert!(topo_check(&HOMESTAR, 8, 0x8000_0000).is_ok()); // CPU0 MPIDR (U=0, bit 31 RES1)
    assert!(topo_check(&HOMESTAR, 8, 0x8100_0000).is_ok()); // MT=1 ignored
    assert!(topo_check(&QEMU, 4, 0x8000_0000).is_ok());
    assert!(topo_check(&QEMU, 1, 0x8000_0000).is_ok()); // single core: nothing to start
    assert!(topo_check(&QEMU, 0, 0x8000_0000).is_err());
    assert!(topo_check(&QEMU, 9, 0x8000_0000).is_err());
    assert!(topo_check(&HOMESTAR, 8, 0x8000_0100).is_err()); // ids[0] is not this core
    let mut dup = QEMU;
    dup[5] = 2;
    assert!(topo_check(&dup, 8, 0x8000_0000).is_err());
    assert!(topo_check(&dup, 5, 0x8000_0000).is_ok()); // duplicate beyond n ignored
    let mut mt = HOMESTAR;
    mt[3] |= 1 << 24; // MPIDR MT bit is not a PSCI affinity
    assert!(topo_check(&mt, 8, 0x8000_0000).is_err());
    let mut wide = QEMU;
    wide[7] = 16; // Aff0 >= 16 cannot be an SGI target
    assert!(topo_check(&wide, 8, 0x8000_0000).is_err());
    assert!(id_ok(0xff_00ff_ff0f) && !id_ok(0x1_0000_0000_0000) && !id_ok(0x8000_0000));
}

#[test]
fn stacks_skip_the_guard() {
    // arch.rs: guard g; normal stack [g+4K, g+0x11000) with top = g+0x11000; fault stack
    // [g-16K, g); next core's guard at g+0x15000.
    let g = 0x4030_0000usize;
    let top = g + 0x11000;
    let [n, f] = stack_ranges(top);
    assert_eq!(n, (g + 0x1000, top));
    assert_eq!(f, (g - 0x4000, g));
    assert!(n.0 >= g + 4096 && f.1 <= g); // guard page never inside either range
    assert_eq!(n.1 - n.0, 0x1_0000);
    assert_eq!(f.1 - f.0, 0x4000);
    let next = g + 0x15000; // next core's guard: its fault stack ends exactly there
    let [_, f2] = stack_ranges(next + 0x11000);
    assert_eq!(f2, (top, next));
    assert!(top_ok(top as u64) && !top_ok(0) && !top_ok(top as u64 + 8) && !top_ok(0x1000));
}

#[test]
fn entry_validation() {
    let (base, top0) = (0x4020_0000, 0x4031_1000);
    assert!(entry_ok(0x4020_1234, base, top0));
    assert!(!entry_ok(0x4020_1236, base, top0)); // misaligned
    assert!(!entry_ok(0, base, top0));
    assert!(!entry_ok(0x4010_0000, base, top0)); // below image
    assert!(!entry_ok(top0, base, top0)); // stack, not code
}

#[test]
fn labels_and_core_log() {
    let mut b = [0u8; 40];
    let n = label(&mut b, 7, b"gicr_matched");
    assert_eq!(&b[..n], b"cpu7_gicr_matched");
    let n = label(&mut b, 1, &[b'x'; 60]);
    assert_eq!(n, 39); // truncated, never overflows
    let mut l = LogBuf(String::new());
    let c = Core {
        psci: -2,
        status: C_REFUSED,
        ..Core::default()
    };
    let s = Snap {
        midr: 0x51af_8014,
        mpidr: 0x8100_0300,
        el: 1,
        ..Snap::default()
    };
    log_core(&mut l, 3, &c, &s);
    for want in [
        "cpu3_psci_on=0xfffffffffffffffe",
        "cpu3_status=0x0000000000000002",
        "cpu3_midr_el1=0x0000000051af8014",
        "cpu3_mpidr_el1=0x0000000081000300",
        "cpu3_entry_el=0x0000000000000001",
        "cpu3_gicr_matched=",
        "cpu3_mmu_ok=",
        "cpu3_sgi_rx=",
        "cpu3_state=",
        "cpu3_err=",
    ] {
        assert!(l.0.contains(want), "missing {want}\n{}", l.0);
    }
}

// ---- simulated machine ----
#[derive(Default)]
struct Sim {
    t: u64,
    step: u64,
    on: [i64; 8],
    ready_at: [Option<u64>; 8], // None: never reports
    fails: [bool; 8],
    replies_ok: [bool; 8],
    rtt: u64,
    replies: u64,
    rx: [u64; 8],
    go: [bool; 8],
    stop: [Option<u64>; 8],
    off_delay: [Option<u64>; 8], // None: never OFF
    started_at: [Option<u64>; 8],
    order: Vec<usize>,
}
impl Sim {
    fn new(step: u64) -> Sim {
        let mut s = Sim {
            step,
            rtt: 1000,
            ..Sim::default()
        };
        for i in 0..8 {
            s.ready_at[i] = Some(50_000);
            s.replies_ok[i] = true;
            s.off_delay[i] = Some(10_000);
        }
        s
    }
}
impl Plat for Sim {
    fn now(&mut self) -> u64 {
        self.t += self.step;
        self.t
    }
    fn cpu_on(&mut self, slot: usize) -> i64 {
        self.order.push(slot);
        if self.on[slot] == 0 {
            self.started_at[slot] = Some(self.t);
        }
        self.on[slot]
    }
    fn state(&mut self, slot: usize) -> u64 {
        match (self.started_at[slot], self.ready_at[slot]) {
            (Some(s), Some(r)) if self.t >= s + r => {
                if self.fails[slot] {
                    S_FAILED
                } else if self.stop[slot].is_some() {
                    S_DOWN
                } else {
                    S_READY
                }
            }
            (Some(_), _) => S_ENTERED,
            _ => S_NONE,
        }
    }
    fn send_ping(&mut self, slot: usize) -> bool {
        if self.replies_ok[slot] {
            self.t += self.rtt;
            self.rx[slot] += 1;
            self.replies += 1;
        }
        true
    }
    fn replies(&mut self) -> u64 {
        self.replies
    }
    fn sgi_rx(&mut self, slot: usize) -> u64 {
        self.rx[slot]
    }
    fn go(&mut self, slot: usize) {
        assert!(self.stop[slot].is_none(), "GO after STOP");
        self.go[slot] = true;
    }
    fn stop(&mut self, slot: usize) {
        self.stop[slot].get_or_insert(self.t);
    }
    fn off(&mut self, slot: usize) -> bool {
        match (self.started_at[slot], self.stop[slot], self.off_delay[slot]) {
            (None, _, _) => true, // never powered on
            (Some(_), Some(s), Some(d)) => self.t >= s + d,
            _ => false,
        }
    }
    fn relax(&mut self) {}
}

#[test]
fn all_cores_online_in_order() {
    let mut p = Sim::new(100);
    let mut mask = 1u32;
    for s in 1..8 {
        let c = bring_one(&mut p, s, HZ);
        assert_eq!(c.status, C_ONLINE, "slot {s}");
        assert!(c.started && c.pings == PINGS);
        assert!(c.rtt_min >= 1000 && c.rtt_min <= c.rtt_max);
        mask |= 1 << s;
    }
    assert_eq!(mask, 0xff);
    assert_eq!(p.order, vec![1, 2, 3, 4, 5, 6, 7]); // serialized
    assert!(p.go[1..].iter().all(|g| *g) && p.stop.iter().all(|s| s.is_none()));
    assert_eq!(p.rx[1..], [PINGS; 7]);
}

#[test]
fn refusal_falls_back() {
    let mut p = Sim::new(100);
    p.on[2] = -4; // ALREADY_ON
    p.on[3] = -2; // INVALID_PARAMETERS
    let c = bring_one(&mut p, 2, HZ);
    assert_eq!((c.status, c.started, c.psci), (C_REFUSED, false, -4));
    assert!(p.stop[2].is_none() && !p.go[2]);
    assert_eq!(bring_one(&mut p, 3, HZ).status, C_REFUSED);
    assert_eq!(bring_one(&mut p, 4, HZ).status, C_ONLINE); // others continue
}

#[test]
fn delayed_core_times_out_and_is_stopped() {
    let mut p = Sim::new(100);
    p.ready_at[5] = None;
    let t0 = p.t;
    let c = bring_one(&mut p, 5, HZ);
    assert_eq!((c.status, c.started), (C_TIMEOUT, true));
    assert!(p.stop[5].is_some() && !p.go[5]); // if it comes up late it leaves at once
    let took = p.t - t0;
    assert!(took > HZ / 10 && took < HZ / 10 + 1000, "{took}");
    // Arrives after the deadline: still a timeout, never GO.
    let mut p = Sim::new(100);
    p.ready_at[1] = Some(HZ / 10 + 50_000);
    assert_eq!(bring_one(&mut p, 1, HZ).status, C_TIMEOUT);
    assert!(!p.go[1]);
}

#[test]
fn secondary_failure_and_sgi_failure() {
    let mut p = Sim::new(100);
    p.fails[3] = true;
    assert_eq!(bring_one(&mut p, 3, HZ).status, C_FAILED);
    assert!(p.stop[3].is_some());
    p.replies_ok[4] = false;
    let t0 = p.t;
    let c = bring_one(&mut p, 4, HZ);
    assert_eq!((c.status, c.pings), (C_SGI, 0));
    assert!(p.stop[4].is_some() && !p.go[4]);
    assert!(p.t - t0 < HZ / 10 + HZ / 100 + 2000); // ready wait + one 10 ms ping wait
}

#[test]
fn stuck_counter_is_bounded_by_iterations() {
    let mut p = Sim::new(0); // CNTPCT never moves
    p.ready_at[1] = None;
    let c = bring_one(&mut p, 1, HZ);
    assert_eq!(c.status, C_TIMEOUT);
    assert!(p.stop[1].is_some());
}

#[test]
fn halt_checks_off_with_global_deadline() {
    let mut p = Sim::new(100);
    for s in 1..8 {
        bring_one(&mut p, s, HZ);
    }
    let off = halt(&mut p, 0xfe, HZ);
    assert_eq!(off, 0xfe);
    assert!(p.stop[1..].iter().all(|s| s.is_some()));
    // One core never reaches OFF: excluded from the mask, global 500 ms bound.
    let mut p = Sim::new(100);
    for s in 1..4 {
        bring_one(&mut p, s, HZ);
    }
    p.off_delay[2] = None;
    let t0 = p.t;
    let off = halt(&mut p, 0b1110, HZ);
    assert_eq!(off, 0b1010);
    let took = p.t - t0;
    assert!(took > HZ / 2 && took < HZ / 2 + 10_000, "{took}");
    // Nothing started: immediate, no PSCI queries needed.
    let mut p = Sim::new(100);
    assert_eq!(halt(&mut p, 0, 0), 0);
    // STOP set on a core whose CPU_ON was still in flight (never powered): reported OFF.
    let mut p = Sim::new(100);
    assert_eq!(halt(&mut p, 0b100, HZ), 0b100);
}
