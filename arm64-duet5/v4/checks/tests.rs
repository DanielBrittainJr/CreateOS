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
    assert_eq!(m.metrics, vec![408, 6800 * 19200]);
    assert!(m.now >= 9080 && m.checks >= 7 && m.paint_calls == 1);
}
#[test]
fn render_reference() {
    assert_eq!(pixel(0, 0), GREEN);
    assert_eq!(pixel(16, 400), WHITE);
    assert_eq!(pixel(210, 460), INK);
    let mut data = Vec::new();
    for y in 0..HEIGHT {
        for x in 0..WIDTH {
            let rgb = pixel(x, y).to_be_bytes();
            data.extend_from_slice(&rgb[1..]);
        }
    }
    assert_eq!(data.len(), 1920 * 1080 * 3);
    std::fs::write("out/reference.rgb", data).unwrap();
}
#[test]
fn stalled_counter_still_shuts_down() {
    let mut m = Model::menu();
    m.stall = true;
    assert_eq!(run(&mut m), b"hold_rate_unconfirmed");
    assert_eq!(m.metrics, vec![0, 6800 * 19200]);
    for a in [ENABLE + 4, SUPPLY + 4, DSI, TIMING, COUNT_EN] {
        assert_eq!(m.read(a), 0);
    }
}
#[test]
fn v4_glyph() {
    for (row, bits) in [2u32, 6, 10, 18, 31, 2, 2].iter().enumerate() {
        for x in 0..5 {
            assert_eq!(
                pixel(1620 + x * 24 + 12, 456 + row * 24 + 12),
                if bits & (16 >> x) != 0 { INK } else { WHITE }
            );
        }
    }
}
