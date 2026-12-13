#[path = "../src/board.rs"]
mod board;
#[path = "../src/pace.rs"]
mod pace;
#[path = "../src/screen.rs"]
mod screen;
use screen::*;
use std::collections::BTreeMap;
fn tree() -> Vec<u8> {
    std::fs::read("out/fixture.dtb").unwrap()
}
#[test]
fn pinned_capture_and_fixture() {
    for b in [
        tree(),
        std::fs::read("../createos-duet5-arm64/duet5-live.dtb").unwrap(),
    ] {
        let a = board::inspect(&b).unwrap();
        assert_eq!(
            a.gic,
            Some(board::Gic {
                d: 0x17a00000,
                r: 0x17a60000,
                len: 0x100000,
                intid: 18,
                qemu: false
            })
        );
        assert!(a.nodes >= 980 && a.display());
    }
}
#[test]
fn reject_incomplete_tree() {
    let b = std::fs::read("out/homestar-r4.dtb").unwrap();
    assert!(!board::inspect(&b).unwrap().telemetry());
    let t = tree();
    for i in (0..t.len()).step_by(37) {
        assert!(board::inspect(&t[..i]).is_none());
    }
}
#[test]
fn reject_wrong_hardware() {
    for key in [
        b"samsung,atna33xc20" as &[u8],
        b"parade,ps8640",
        b"google,homestar",
        b"pp3300-dx-edp-regulator",
        b"board-id",
        b"sku-id",
        b"pmsg-size",
    ] {
        let mut t = tree();
        let mut hits = 0;
        while let Some(p) = t.windows(key.len()).position(|v| v == key) {
            t[p] = b'X';
            hits += 1;
        }
        assert!(hits > 0);
        assert!(!board::inspect(&t).unwrap().display());
    }
}
#[derive(Default)]
struct Model {
    now: u64,
    r: BTreeMap<usize, u32>,
    writes: Vec<(u64, usize, u32)>,
    paint_calls: usize,
    pixels_ok: bool,
    stuck: bool,
    checks: usize,
    stall: bool,
    metrics: Vec<u64>,
    drawn: u32,
    lost: bool,
    silent: bool,
    slow: bool,
}
impl Model {
    fn menu() -> Self {
        let mut m = Self {
            pixels_ok: true,
            ..Self::default()
        };
        for pin in [ENABLE, SUPPLY, BRIDGE_PWR, BRIDGE_PD_N, BRIDGE_RST_N] {
            m.r.insert(pin, 512);
            m.r.insert(pin + 4, if pin == ENABLE { 0 } else { 3 });
        }
        m.r.insert(PIPE, SIZE);
        m.r.insert(PIPE + 0x24, 7680);
        m.r.insert(SOURCE, FB as u32);
        m
    }
}
impl pace::Clock for Model {
    fn time(&self) -> u64 {
        self.now * 19200
    }
    fn edge(&self) -> u32 {
        if self.stall {
            0
        } else {
            (self.now * 60 / 1000) as u32
        }
    }
    fn irqs(&self) -> u64 {
        if self.silent {
            0
        } else {
            self.now / 10
        }
    }
    fn line(&self) -> u32 {
        self.r.get(&LINE).copied().unwrap_or(0)
    }
    fn relax(&mut self) {
        self.now += 1;
    }
}
impl Io for Model {
    fn read(&mut self, p: usize) -> u32 {
        if p == FRAME && !self.stall {
            return (self.now * 60 / 1000) as u32;
        }
        *self.r.get(&p).unwrap_or(&0)
    }
    fn write(&mut self, p: usize, v: u32) {
        self.writes.push((self.now, p, v));
        if !self.stuck || p != SUPPLY + 4 {
            self.r.insert(p, v);
        }
    }
    fn motion(&mut self) -> bool {
        let mut stream = pace::Stream::new(self, 19200000, false);
        for n in 1..=360 {
            if !stream.wait(self, n) {
                break;
            }
            assert!(stream.may_present(n));
            let a = self.stamp();
            self.now += if self.slow { 6 } else { 1 };
            let b = self.stamp();
            stream.complete(self, a, b);
        }
        self.metrics.extend([stream.n, stream.missed]);
        self.drawn = stream.n as u32;
        self.lost = stream.lost;
        stream.ok()
    }
    fn relax(&mut self) {
        self.now += 1
    }
    fn wait_ms(&mut self, ms: u64) {
        self.now += ms
    }
    fn stamp(&mut self) -> u64 {
        self.now * 19200
    }
    fn metric(&mut self, _: &[u8], v: u64) {
        self.metrics.push(v)
    }
    fn mark(&mut self, _: &[u8], _: u32) {}
    fn checkpoint(&mut self) {
        self.checks += 1
    }
    fn paint(&mut self) -> bool {
        self.paint_calls += 1;
        self.pixels_ok
    }
}
#[test]
fn no_writes_on_mismatch() {
    for (p, v) in [
        (SOURCE, 0),
        (SOURCE, 0x90000000),
        (PIPE, 0),
        (PIPE + 0x24, 8192),
        (ENABLE, 0),
        (ENABLE + 4, 2),
        (SUPPLY, 0),
        (SUPPLY + 4, 0),
        (BRIDGE_PWR + 4, 0),
        (BRIDGE_RST_N + 4, 0),
        (BRIDGE_PD_N + 4, 0),
        (TIMING, 1),
        (DSI, 1),
    ] {
        let mut m = Model::menu();
        m.r.insert(p, v);
        assert!(run(&mut m).starts_with(b"skip_"));
        assert_eq!(m.paint_calls, 0);
        assert!(m.writes.is_empty());
    }
    assert!(suitable_buffer(1920, 1080, 7680, 32, 0));
    assert!(!suitable_buffer(1920, 1080, 7680, 32, 0x90000000));
    assert!(!suitable_buffer(1920, 1080, 7680, 16, 0));
}
#[test]
fn stop_on_pixel_or_power_mismatch() {
    let mut m = Model::menu();
    m.pixels_ok = false;
    assert_eq!(run(&mut m), b"skip_readback");
    assert!(m.writes.is_empty());
    let mut m = Model::menu();
    m.stuck = true;
    assert_eq!(run(&mut m), b"skip_supply_readback");
    assert!(m.writes.iter().all(|(_, p, _)| *p == SUPPLY + 4));
}
#[test]
fn observe_panel_waits_and_stop() {
    let mut m = Model::menu();
    assert_eq!(run(&mut m), b"sequence_complete");
    let mut states = Vec::new();
    for (t, p, v) in m.writes {
        assert!([
            SUPPLY + 4,
            ENABLE + 4,
            COUNT_EN,
            DSI,
            INTF_FLUSH,
            FLUSH,
            TIMING
        ]
        .contains(&p));
        if p == SUPPLY + 4 || p == ENABLE + 4 {
            states.push((t, p, v));
        }
    }
    assert_eq!(
        states,
        [
            (180, SUPPLY + 4, 0),
            (730, SUPPLY + 4, 2),
            (1400, ENABLE + 4, 2),
            (8400, ENABLE + 4, 0),
            (8580, SUPPLY + 4, 0)
        ]
    );
    assert_eq!(m.drawn, 360);
    assert_eq!(&m.metrics[m.metrics.len() - 2..], &[408, 6800 * 19200]);
    assert!(m.now >= 9080 && m.checks >= 7 && m.paint_calls == 1);
}
#[test]
fn stalled_counter_still_shuts_down() {
    let mut m = Model::menu();
    m.stall = true;
    assert_eq!(run(&mut m), b"hold_rate_unconfirmed");
    assert_eq!(m.drawn, 0);
    assert_eq!(&m.metrics[m.metrics.len() - 2..], &[0, 6800 * 19200]);
    for a in [ENABLE + 4, SUPPLY + 4, DSI, TIMING, COUNT_EN] {
        assert_eq!(m.read(a), 0);
    }
}

#[test]
fn reject_missing_heartbeat_or_late_updates() {
    for silent in [true, false] {
        let mut m = Model::menu();
        m.silent = silent;
        m.slow = !silent;
        assert_eq!(run(&mut m), b"animation_unconfirmed");
        assert_eq!(m.lost, silent);
        assert_eq!(m.now, 9130);
        assert!(if silent { m.drawn <= 4 } else { m.drawn == 360 });
        for a in [ENABLE + 4, SUPPLY + 4, DSI, TIMING, COUNT_EN] {
            assert_eq!(m.read(a), 0);
        }
    }
}
#[test]
fn guarded_line_misses_are_not_success() {
    let mut m = Model::menu();
    m.r.insert(LINE, 401);
    assert_eq!(run(&mut m), b"animation_unconfirmed");
    assert_eq!(m.drawn, 0);
    assert!(m.metrics[1] >= 360);
    assert_eq!(m.read(SUPPLY + 4), 0);
}
fn corrupt(b: &[u8], words: &[u32], n: usize, value: u32) {
    let key: Vec<u8> = words.iter().flat_map(|v| v.to_be_bytes()).collect();
    let mut t = b.to_vec();
    let i = b.windows(key.len()).position(|v| v == key).unwrap() + 4 * n;
    t[i..i + 4].copy_from_slice(&value.to_be_bytes());
    assert!(board::inspect(&t).unwrap().gic.is_none());
}
#[test]
fn timer_and_controller_are_not_interchangeable() {
    let b = tree();
    let p = [1, 1, 8, 1, 2, 8, 1, 3, 8, 1, 0, 8];
    for (n, val) in [(3, 0), (4, 14), (4, 3), (5, 4)] {
        corrupt(&b, &p, n, val)
    }
    let g = [0, 0x17a00000, 0, 0x10000, 0, 0x17a60000, 0, 0x100000];
    for i in 0..8 {
        corrupt(&b, &g, i, 0x20000)
    }
    for file in ["out/virt.dtb", "out/virt-on.dtb"] {
        let q = std::fs::read(file).unwrap();
        assert_eq!(
            board::inspect(&q).unwrap().gic,
            Some(board::Gic {
                d: 0x08000000,
                r: 0x080a0000,
                len: 0xf60000,
                intid: 30,
                qemu: true
            })
        );
        corrupt(&q, &[1, 13, 4, 1, 14, 4, 1, 11, 4, 1, 10, 4], 4, 2);
    }
}
#[test]
fn present_only_after_corresponding_wait() {
    let mut c = Model::menu();
    let mut s = pace::Stream::new(&c, 19200000, false);
    assert!(!s.may_present(1) && !s.wait(&mut c, 2) && !s.wait(&mut c, u64::MAX));
    assert!(s.wait(&mut c, 1));
    assert!(!s.wait(&mut c, 1) && !s.may_present(2) && s.may_present(1));
    let b = c.stamp();
    s.complete(&c, b, b + 100);
    assert!(!s.may_present(1) && !s.wait(&mut c, 1));
}
#[test]
fn require_precise_fault_class_direction_and_address() {
    use pace::expected as f;
    assert!(f(0, 0x24, 15, 42, 42, 0));
    assert!(!f(0, 0x24, 7, 42, 42, 0)); // mapping absent
    assert!(!f(0, 0x24, 15, 41, 42, 0));
    assert!(!f(0, 0x24, 15 | 1024, 42, 42, 0));
    assert!(f(1, 0x24, 14 | 64, 42, 42, 0));
    assert!(!f(1, 0x24, 14, 42, 42, 0));
    assert!(f(2, 0x20, 15, 42, 42, 42));
    assert!(!f(2, 0x20, 15, 42, 42, 41));
    assert!(f(3, 0, 0, 0, 0, 42) && f(3, 0x18, 0, 0, 0, 42));
    assert!(!f(3, 0x24, 0, 0, 0, 42));
}
#[test]
fn preserve_homestar_cpu_identity_checks() {
    let dt = tree();
    let info = board::inspect(&dt).unwrap().topology.unwrap();
    assert_eq!(info.n, 8);
    assert!(!info.hvc);
    let mut bad = dt;
    let p = bad.windows(12).position(|w| w == b"qcom,kryo468").unwrap();
    bad[p] = b'?';
    assert!(board::inspect(&bad).unwrap().topology.is_none());
}
