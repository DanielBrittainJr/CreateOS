#[path = "../src/board.rs"]
mod board;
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
    retired: Option<(u64, usize)>,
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
    fn retire(&mut self) {
        assert!(self.retired.is_none());
        self.retired = Some((self.now, self.writes.len()));
    }
    fn draw(&mut self, n: u32) -> bool {
        assert_eq!(n, self.drawn + 1);
        self.drawn = n;
        self.now += if self.slow { 6 } else { 1 };
        true
    }
    fn relax(&mut self) {
        self.now += 1
    }
    fn interrupts(&mut self) -> u64 {
        if self.silent {
            0
        } else {
            self.now / 10
        }
    }
    fn irq_lost(&mut self) {
        self.lost = true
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
fn exact_cpu_reg_capacity_conduit() {
    for b in [
        tree(),
        std::fs::read("../createos-duet5-arm64/duet5-live.dtb").unwrap(),
    ] {
        let t = board::inspect(&b).unwrap().topology.unwrap();
        assert_eq!(t.ids, [0, 256, 512, 768, 1024, 1280, 1536, 1792]);
        assert_eq!(t.n, 8);
        assert!(!t.hvc)
    }
    for (name, n, hvc) in [
        ("virt", 4, true),
        ("virt-on", 4, false),
        ("virt8-on", 8, false),
    ] {
        let q = std::fs::read(format!("out/{name}.dtb")).unwrap();
        let t = board::inspect(&q).unwrap().topology.unwrap();
        assert_eq!(t.n, n);
        assert_eq!(t.hvc, hvc);
        for i in 0..n {
            assert_eq!(t.ids[i], i as u64)
        }
    }
}
#[test]
fn reject_forged_cpus() {
    let b = tree();
    for (needle, pos, byte) in [
        (b"cpu@700\0" as &[u8], 4, b'6'),
        (b"smc\0", 0, b'h'),
        (b"qcom,kryo468\0", 10, b'9'),
        (b"arm,psci-1.0\0", 9, b'2'),
    ] {
        let mut v = b.clone();
        let off = v.windows(needle.len()).position(|a| a == needle).unwrap();
        v[off + pos] = byte;
        assert!(board::inspect(&v).unwrap().topology.is_none());
    }
    for n in [1, 6, 7] {
        let mut v = b.clone();
        let name = format!("cpu@{n}00\0");
        let off = b.windows(8).position(|a| a == name.as_bytes()).unwrap();
        let r = (n * 256u64).to_be_bytes();
        let j = b[off..off + 144].windows(8).position(|a| a == r).unwrap();
        v[off + j + 6] = 0;
        assert!(board::inspect(&v).unwrap().topology.is_none());
        let mut v = b.clone();
        let cap = if n == 1 { 415u32 } else { 1024 };
        let j = b[off..off + 300]
            .windows(4)
            .enumerate()
            .find_map(|(i, a)| (i % 4 == 0 && a == cap.to_be_bytes()).then_some(i))
            .unwrap();
        v[off + j + 3] ^= 1;
        assert!(board::inspect(&v).unwrap().topology.is_none());
    }
}
#[test]
fn workers_retire_before_panel_shutdown_even_when_motion_stalls() {
    for (stall, silent) in [(true, false), (false, true), (false, false)] {
        let mut m = Model::menu();
        m.stall = stall;
        m.silent = silent;
        let _ = run(&mut m);
        let (ms, pos) = m.retired.unwrap();
        assert_eq!(ms, 8400);
        assert_eq!(m.writes[pos], (ms, ENABLE + 4, 0));
        assert_eq!(m.writes[pos - 1].1, ENABLE + 4);
        assert!(m.now - ms >= 730);
    }
    let mut m = Model::menu();
    m.stuck = true;
    assert_eq!(run(&mut m), b"skip_supply_readback");
    assert_eq!(m.retired, Some((1280, 2)));
    assert_eq!(m.writes[2], (1280, SUPPLY + 4, 0));
}
