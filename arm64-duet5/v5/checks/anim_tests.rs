#[path = "../src/anim.rs"]
#[allow(dead_code)]
mod anim;
use anim::*;

const PAD: usize = 4096;
const CANARY: u32 = 0xdead_beef;

struct Buf {
    v: Vec<u32>,
}
impl Buf {
    fn new() -> Buf {
        let b = Buf {
            v: vec![CANARY; W * H + 2 * PAD],
        };
        host::BASE.with(|c| c.set(b.base()));
        b
    }
    fn base(&self) -> usize {
        self.v.as_ptr() as usize + PAD * 4
    }
    fn px(&self) -> &[u32] {
        &self.v[PAD..PAD + W * H]
    }
    fn canaries(&self) -> bool {
        self.v[..PAD]
            .iter()
            .chain(&self.v[PAD + W * H..])
            .all(|&c| c == CANARY)
    }
}

fn reference(frame: u32) -> Vec<u32> {
    let mut r = Vec::with_capacity(W * H);
    for y in 0..H {
        for x in 0..W {
            r.push(pixel(x, y, frame));
        }
    }
    r
}

fn first_diff(a: &[u32], b: &[u32]) -> Option<(usize, usize)> {
    a.iter()
        .zip(b)
        .position(|(p, q)| p != q)
        .map(|i| (i % W, i / W))
}

fn export(path: &str, px: &[u32]) {
    let mut out = Vec::with_capacity(W * H * 3);
    for &c in px {
        out.extend_from_slice(&[(c >> 16) as u8, (c >> 8) as u8, c as u8]);
    }
    std::fs::create_dir_all("out").unwrap();
    std::fs::write(path, &out).unwrap();
    assert_eq!(std::fs::metadata(path).unwrap().len(), (W * H * 3) as u64);
}

#[test]
fn paint_and_360_steps_match_reference() {
    let mut b = Buf::new();
    assert!(unsafe { paint(b.base()) });
    assert!(b.canaries());
    let mut prev = reference(0);
    assert_eq!(first_diff(b.px(), &prev), None, "frame 0");
    for f in 1..=LAST {
        assert!(unsafe { step(b.base(), f) }, "step {f}");
        let want = reference(f);
        assert_eq!(first_diff(b.px(), &want), None, "frame {f}");
        // Every changed pixel lies inside the box rows or the 4 px bar slice.
        let (old, new) = (box_x(f - 1), box_x(f));
        let (lo, hi) = (old.min(new), old.max(new) + BOX);
        let bar = BAR_X0 + 4 * (f as usize - 1);
        for (i, (p, q)) in prev.iter().zip(&want).enumerate() {
            if p != q {
                let (x, y) = (i % W, i / W);
                assert!(y >= 400, "dirty above 400 at {x},{y} frame {f}");
                let in_box = (BOX_Y..BOX_Y + BOX).contains(&y) && (lo..hi).contains(&x);
                let in_bar = (BAR_Y0..BAR_Y1).contains(&y) && (bar..bar + 4).contains(&x);
                assert!(in_box || in_bar, "stray change {x},{y} frame {f}");
            }
        }
        if f == 180 {
            export("out/anim-preview.rgb", b.px());
        }
        if f == LAST {
            export("out/anim-final.rgb", b.px());
        }
        prev = want;
    }
    assert!(b.canaries());
    // Static art never changes.
    for y in (0..H).filter(|y| !(DIRTY_Y0..BAR_Y1).contains(y)) {
        for x in (0..W).step_by(7) {
            assert_eq!(pixel(x, y, 0), pixel(x, y, 360));
        }
    }
    let _ = &mut b;
}

#[test]
fn bad_frames_and_addresses_write_nothing() {
    let b = Buf::new();
    assert!(unsafe { paint(b.base()) });
    let snap = b.v.clone();
    for f in [0, LAST + 1, 1000, u32::MAX] {
        assert!(!unsafe { step(b.base(), f) });
    }
    for a in [
        0,
        4,
        b.base() + 4,
        b.base() - 4,
        b.base() + 2,
        FB + 4,
        MOCK - 4,
        usize::MAX & !3,
    ] {
        assert!(!unsafe { paint(a) });
        assert!(!unsafe { step(a, 1) });
    }
    // A second buffer takes over the host guard; the old one is now refused.
    let c = Buf::new();
    assert!(!unsafe { paint(b.base()) } && !unsafe { step(b.base(), 1) });
    assert!(b.v == snap);
    assert!(c.canaries() && c.px().iter().all(|&p| p == CANARY));
    assert_eq!(pixel(W, 0, 0), 0);
    assert_eq!(pixel(0, H, 0), 0);
    assert_eq!(pixel(5, 600, 9999), pixel(5, 600, LAST));
}

#[test]
fn smooth_motion_with_bounce() {
    assert_eq!(box_x(0), BOX_X0);
    assert_eq!(box_x(120), BOX_X0 + TRAVEL);
    assert_eq!(box_x(240), BOX_X0);
    assert_eq!(box_x(360), BOX_X0 + TRAVEL);
    assert_eq!(box_x(180), BOX_X0 + TRAVEL / 2);
    let mut dir = 1i64;
    let mut turns = vec![];
    for f in 1..=LAST {
        let d = box_x(f) as i64 - box_x(f - 1) as i64;
        assert!((11..=12).contains(&d.abs()), "jump {d} at {f}");
        if d.signum() != dir {
            turns.push(f - 1);
            dir = d.signum();
        }
        let x = box_x(f);
        assert!(x >= CH_X0 + 8 && x + BOX + 8 <= CH_X1);
    }
    assert_eq!(turns, vec![120, 240]);
}

#[test]
fn layout_title_and_bar() {
    // Title text "CREATEOS V5": ink letters, emerald V5, shadow, white band.
    assert_eq!(pixel(TX + S / 2, TY + 3 * S, 0), INK); // C left stroke
    assert_eq!(pixel(TX + 9 * 6 * S + S / 2, TY + S / 2, 0), V5INK); // V top-left
    assert_eq!(pixel(TX + 10 * 6 * S + S / 2, TY + S / 2, 0), V5INK); // 5 top bar
    assert_eq!(pixel(TX + 8 * 6 * S + 2 * S, TY + 3 * S, 0), WHITE); // space
    assert_eq!(
        pixel(TX + 4 * 6 * S + 2 * S + S + 4, TY + 7 * S + 4, 0),
        SHADOW
    ); // T stem shadow
    let ink = (0..W)
        .flat_map(|x| (TY..TY1).map(move |y| (x, y)))
        .filter(|&(x, y)| pixel(x, y, 0) == INK)
        .count();
    let cells: u32 = TEXT[..9].iter().flatten().map(|r| r.count_ones()).sum();
    assert_eq!(ink, cells as usize * S * S);
    for y in 0..H {
        assert!(pixel(0, y, 0) == band(y));
    }
    assert_eq!(pixel(960, 100, 0), DEEP);
    assert_eq!(pixel(960, 1000, 0), DEEP);
    assert_eq!(pixel(BAR_X0, BAR_Y0 + 10, 0), GROOVE);
    assert_eq!(pixel(BAR_X0, BAR_Y0 + 10, 1), FILL);
    assert_eq!(pixel(BAR_X1 - 1, BAR_Y0 + 10, 360), FILL);
    assert_eq!(pixel(BAR_X0 + 719, BAR_Y0 + 10, 180), FILL);
    assert_eq!(pixel(BAR_X0 + 720, BAR_Y0 + 10, 180), GROOVE);
    assert_eq!(pixel(box_x(180) + 48, BOX_Y + 48, 180), WHITE);
    assert_eq!(pixel(box_x(180) - 1, BOX_Y + 10, 180), CHANNEL);
    assert_eq!(pixel(box_x(180) - 1, GUIDE_Y0, 180), GUIDE);
    for k in 0..5 {
        assert_eq!(pixel(BAR_X0 + 360 * k, TICK_Y0, 0), INK);
    }
}
