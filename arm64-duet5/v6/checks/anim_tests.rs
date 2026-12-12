#[path = "../src/anim.rs"]
#[allow(dead_code)]
mod anim;
use anim::*;

const PAD: usize = 4096;
const CANARY: u32 = 0xdead_beef;
const FULL: u32 = 0xff;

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
    fn at(&self, x: usize, y: usize) -> u32 {
        self.v[PAD + y * W + x]
    }
    fn canaries(&self) -> bool {
        self.v[..PAD]
            .iter()
            .chain(&self.v[PAD + W * H..])
            .all(|&c| c == CANARY)
    }
}

fn reference(frame: u32, mask: u32) -> Vec<u32> {
    let mut r = Vec::with_capacity(W * H);
    for y in 0..H {
        for x in 0..W {
            r.push(pixel(x, y, frame, mask));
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

// ---- Independent geometry (literal numbers, not the module's constants) ----
fn top(s: usize) -> usize {
    500 + 40 * s
}
fn ix(f: u32, s: usize) -> usize {
    let t = (f.min(360) as usize + 15 * s) % 240;
    278 + 8 * t.min(240 - t)
}
fn online(s: usize, m: u32) -> bool {
    m >> s & 1 == 1
}
fn gold(s: usize) -> bool {
    s >= 6
}

fn masks_sample() -> Vec<u32> {
    vec![0x01, 0x03, 0x41, 0x81, 0xc1, 0x55, 0xa5, 0x7f, 0xbf, 0xff]
}

/// Run a whole animation for a mask, checking reference, bounds and canaries.
fn run_anim(mask: u32, strict_frames: &[u32], exports: bool) {
    let b = Buf::new();
    assert!(unsafe { paint(b.base(), mask) });
    assert!(b.canaries());
    let frame0 = reference(0, mask);
    assert_eq!(first_diff(b.px(), &frame0), None, "frame 0 mask {mask:#x}");
    for f in 1..=LAST {
        let strict = strict_frames.contains(&f);
        for s in 0..8 {
            if !online(s, mask) {
                continue;
            }
            let before = if strict { Some(b.px().to_vec()) } else { None };
            assert!(
                unsafe { step(b.base(), f, s, mask) },
                "step f{f} s{s} m{mask:#x}"
            );
            if let Some(before) = before {
                let (o, n) = (ix(f - 1, s), ix(f, s));
                let (lo, hi) = (o.min(n), o.max(n) + 56);
                let bar = 1330 + f as usize - 1;
                let mut changed = 0;
                for (i, (p, q)) in before.iter().zip(b.px()).enumerate() {
                    if p != q {
                        let (x, y) = (i % W, i / W);
                        let in_ind =
                            (top(s) + 10..top(s) + 30).contains(&y) && (lo..hi).contains(&x);
                        let in_bar = (top(s) + 12..top(s) + 28).contains(&y) && x == bar;
                        assert!(in_ind || in_bar, "stray {x},{y} f{f} s{s} m{mask:#x}");
                        changed += 1;
                    }
                }
                // Bar column always changes (groove -> fill); at least 16 px.
                assert!(changed >= 16, "too few changes f{f} s{s}");
            }
        }
        if strict || f == LAST || f % 45 == 0 {
            let want = reference(f, mask);
            assert_eq!(first_diff(b.px(), &want), None, "frame {f} mask {mask:#x}");
            // Offline lanes and all static art unchanged from frame 0.
            for y in 0..H {
                let lane = (500..820).contains(&y) && online((y - 500) / 40, mask);
                if !lane {
                    assert_eq!(
                        &b.px()[y * W..(y + 1) * W],
                        &frame0[y * W..(y + 1) * W],
                        "row {y} moved"
                    );
                }
            }
            if exports && f == 180 {
                export("out/anim-preview.rgb", b.px());
            }
            if exports && f == LAST {
                export("out/anim-final.rgb", b.px());
            }
        }
    }
    assert!(b.canaries());
}

#[test]
fn full_mask_animation_matches_reference() {
    run_anim(
        FULL,
        &[1, 2, 15, 105, 106, 120, 121, 180, 225, 240, 241, 360],
        true,
    );
}

#[test]
fn sparse_masks_animate_only_online_lanes() {
    for m in [0x01, 0x81, 0x41, 0xa5, 0x7f] {
        run_anim(m, &[1, 121, 241, 360], false);
    }
}

#[test]
fn every_valid_mask_paints_dim_offline() {
    for m in (1..=0xffu32).step_by(2) {
        let b = Buf::new();
        assert!(unsafe { paint(b.base(), m) }, "mask {m:#x}");
        assert!(b.canaries());
        for s in 0..8 {
            let t = top(s);
            let on = online(s, m);
            let (badge, chan) = match (on, gold(s)) {
                (false, _) => (0xa9b1b0, 0x9ba3a2),
                (true, false) => (0x075e5a, 0x062420),
                (true, true) => (0xd08a10, 0x241400),
            };
            assert_eq!(b.at(212, t + 20), badge, "badge s{s} m{m:#x}");
            assert_eq!(b.at(300, t + 8), chan, "chan s{s} m{m:#x}");
            // Indicator present only online (centre of box).
            let c = b.at(ix(0, s) + 28, t + 20);
            if on {
                assert_ne!(c, chan);
            } else {
                assert_eq!(c, 0x9ba3a2);
            }
            // Bar empty at frame 0.
            let g = match (on, gold(s)) {
                (false, _) => 0xc6cbcb,
                (true, false) => 0xc4d8d4,
                (true, true) => 0xeedcb8,
            };
            assert_eq!(b.at(1330, t + 20), g);
            assert_eq!(b.at(1689, t + 20), g);
        }
        if m.count_ones() % 3 == 0 {
            assert_eq!(first_diff(b.px(), &reference(0, m)), None, "mask {m:#x}");
        }
    }
}

#[test]
fn independent_colors_and_geometry() {
    let m = FULL;
    // Bands and white middle.
    assert_eq!(pixel(5, 0, 0, m), 0x032b2e);
    assert_eq!(pixel(5, 215, 0, m), 0x032b2e);
    assert_eq!(pixel(5, 216, 0, m), 0x075e5a);
    assert_eq!(pixel(5, 250, 0, m), 0x0a8f5f);
    assert_eq!(pixel(5, 268, 0, m), 0x29d39a);
    assert_eq!(pixel(5, 279, 0, m), 0x032b2e);
    assert_eq!(pixel(5, 280, 0, m), 0xffffff);
    assert_eq!(pixel(5, 879, 0, m), 0xffffff);
    assert_eq!(pixel(5, 880, 0, m), 0x032b2e);
    assert_eq!(pixel(5, 890, 0, m), 0x29d39a);
    assert_eq!(pixel(5, 900, 0, m), 0x0a8f5f);
    assert_eq!(pixel(5, 930, 0, m), 0x075e5a);
    assert_eq!(pixel(5, 1079, 0, m), 0x032b2e);
    // Title: everything non-white in rows 280..500 lies in x 440..1484, y 344..460 or rule.
    let (mut x0, mut x1, mut y0, mut y1) = (W, 0, H, 0);
    for y in 280..500 {
        for x in 0..W {
            if pixel(x, y, 0, m) != 0xffffff {
                x0 = x0.min(x);
                x1 = x1.max(x + 1);
                y0 = y0.min(y);
                y1 = y1.max(y + 1);
            }
        }
    }
    assert_eq!((x0, x1, y0, y1), (440, 1484, 344, 478));
    assert!(
        (x0 + x1) / 2 >= 958 && (x0 + x1) / 2 <= 962,
        "title centred"
    );
    for y in 460..474 {
        for x in 0..W {
            assert_eq!(pixel(x, y, 0, m), 0xffffff);
        }
    }
    assert_eq!(pixel(440, 476, 0, m), 0x0b6e63);
    assert_eq!(pixel(1479, 476, 0, m), 0x0b6e63);
    assert_eq!(pixel(1480, 476, 0, m), 0xffffff);
    assert_eq!(pixel(448, 344 + 3 * 16, 0, m), 0x061a17); // C left stroke
    assert_eq!(pixel(440 + 9 * 96 + 8, 344 + 8, 0, m), 0x067a52); // V top-left
    assert_eq!(pixel(440 + 10 * 96 + 8, 344 + 3 * 16 + 8, 0, m), 0x067a52); // 6 left stroke
    assert_eq!(pixel(440 + 10 * 96 + 72, 344 + 8, 0, m), 0xffffff); // 6 top right is open
    assert_eq!(pixel(440 + 8 * 96 + 40, 344 + 48, 0, m), 0xffffff); // space
    assert_eq!(
        pixel(440 + 4 * 96 + 2 * 16 + 16 + 2, 344 + 112 + 2, 0, m),
        0xa6e6cf
    ); // T stem shadow
    let ink = (440..1484)
        .flat_map(|x| (344..460).map(move |y| (x, y)))
        .filter(|&(x, y)| pixel(x, y, 0, m) == 0x061a17)
        .count();
    let cells: u32 = TEXT[..9].iter().flatten().map(|r| r.count_ones()).sum();
    assert_eq!(ink, cells as usize * 256);
    // Lanes: gaps, panel, digits, outline.
    for s in 0..8 {
        let t = top(s);
        let g = gold(s);
        for x in [0, 209, 1710, 1919] {
            assert_eq!(pixel(x, t + 20, 0, m), 0xffffff);
        }
        for ly in [0, 1, 38, 39] {
            assert_eq!(pixel(600, t + ly, 0, m), 0xffffff);
        }
        assert_eq!(
            pixel(1700, t + 20, 0, m),
            if g { 0xfbf0d8 } else { 0xe4f1ee }
        );
        assert_eq!(
            pixel(1328, t + 20, 0, m),
            if g { 0x5a3800 } else { 0x0b4a44 }
        );
        assert_eq!(
            pixel(1691, t + 10, 0, m),
            if g { 0x5a3800 } else { 0x0b4a44 }
        );
        assert_eq!(
            pixel(1300, t + 20, 0, m),
            if g { 0xfbf0d8 } else { 0xe4f1ee }
        );
        // Digit pixels equal glyph bits; independent table.
        let dg: [[u8; 7]; 8] = [
            [14, 17, 19, 21, 25, 17, 14],
            [4, 12, 4, 4, 4, 4, 14],
            [14, 17, 1, 2, 4, 8, 31],
            [31, 2, 4, 2, 1, 17, 14],
            [2, 6, 10, 18, 31, 2, 2],
            [31, 16, 30, 1, 1, 17, 14],
            [6, 8, 16, 30, 17, 17, 14],
            [31, 1, 2, 4, 8, 8, 8],
        ];
        let (dc, bc) = if g {
            (0x2a1600, 0xd08a10)
        } else {
            (0xffffff, 0x075e5a)
        };
        for cy in 0..7 {
            for cx in 0..5 {
                let on = dg[s][cy] & (16 >> cx) != 0;
                for (dx, dy) in [(0, 0), (3, 3), (1, 2)] {
                    let p = pixel(224 + 4 * cx + dx, t + 6 + 4 * cy + dy, 0, m);
                    assert_eq!(p, if on { dc } else { bc }, "digit {s} {cx},{cy}");
                }
            }
        }
        // Guide rows in channel.
        let x = if ix(0, s) > 400 { 300 } else { 1200 };
        assert_eq!(pixel(x, t + 19, 0, m), if g { 0x4a3008 } else { 0x0f4a40 });
        assert_eq!(pixel(x, t + 18, 0, m), if g { 0x241400 } else { 0x062420 });
    }
    // Indicator rings and phase colours (silver slot 0, gold slot 7).
    for (f, sc, gc) in [
        (1, 0x19c9b0, 0xe08a00),
        (121, 0x7fd8d0, 0xf0a818),
        (241, 0xb9c9cc, 0xffc840),
    ] {
        assert_eq!(pixel(ix(f, 0) + 3, top(0) + 20, f, m), sc);
        assert_eq!(pixel(ix(f, 7) + 3, top(7) + 20, f, m), gc);
        assert_eq!(pixel(ix(f, 0), top(0) + 10, f, m), 0xf0fffc);
        assert_eq!(pixel(ix(f, 7), top(7) + 10, f, m), 0xfff4d0);
    }
    assert_eq!(pixel(ix(360, 0) + 28, top(0) + 20, 360, m), 0xf4f8f9);
    assert_eq!(pixel(ix(360, 6) + 28, top(6) + 20, 360, m), 0xfff0c8);
    // Progress bar: one px per frame, three phase colours, highlight rows 12..15.
    assert_eq!(pixel(1330, top(0) + 20, 0, m), 0xc4d8d4);
    assert_eq!(pixel(1330, top(0) + 20, 1, m), 0x0a8f7f);
    assert_eq!(pixel(1330, top(0) + 13, 1, m), 0x2bd9c0);
    assert_eq!(pixel(1331, top(0) + 20, 1, m), 0xc4d8d4);
    assert_eq!(pixel(1330 + 179, top(3) + 20, 180, m), 0x2fb3a6);
    assert_eq!(pixel(1330 + 180, top(3) + 20, 180, m), 0xc4d8d4);
    assert_eq!(pixel(1689, top(6) + 20, 360, m), 0xf0aa20);
    assert_eq!(pixel(1689, top(6) + 14, 360, m), 0xffd870);
    assert_eq!(pixel(1330 + 119, top(7) + 20, 360, m), 0xb86a00);
    assert_eq!(pixel(1330 + 120, top(7) + 20, 360, m), 0xd88a00);
    // Clamp and out of range.
    assert_eq!(pixel(W, 0, 0, m), 0);
    assert_eq!(pixel(0, H, 0, m), 0);
    assert_eq!(pixel(1500, 600, 9999, m), pixel(1500, 600, 360, m));
}

#[test]
fn motion_bounces_and_stays_in_channel() {
    for s in 0..8 {
        assert_eq!(ind_x(0, s), ix(0, s));
        let mut turns = vec![];
        let mut dir = 0i64;
        for f in 1..=LAST {
            assert_eq!(ind_x(f, s), ix(f, s));
            let d = ix(f, s) as i64 - ix(f - 1, s) as i64;
            assert_eq!(d.abs(), 8, "slot {s} f{f}");
            if dir != 0 && d.signum() != dir {
                turns.push(f - 1);
            }
            dir = d.signum();
            assert!(ix(f, s) >= 278 && ix(f, s) + 56 <= 1294);
        }
        assert!(turns.len() >= 2, "slot {s} bounces {turns:?}");
    }
    // Lanes are out of step with each other.
    let xs: Vec<usize> = (0..8).map(|s| ix(100, s)).collect();
    let mut u = xs.clone();
    u.dedup();
    assert!(u.len() >= 7, "{xs:?}");
    assert_eq!(
        (
            phase(0),
            phase(1),
            phase(120),
            phase(121),
            phase(240),
            phase(241),
            phase(360)
        ),
        (0, 0, 0, 1, 1, 2, 2)
    );
}

#[test]
fn bad_inputs_write_nothing() {
    let b = Buf::new();
    assert!(unsafe { paint(b.base(), FULL) });
    let snap = b.v.clone();
    for f in [0, LAST + 1, 1000, u32::MAX] {
        assert!(!unsafe { step(b.base(), f, 0, FULL) });
    }
    for s in [8, 9, 64, usize::MAX] {
        assert!(!unsafe { step(b.base(), 1, s, FULL) });
        assert!(!unsafe { fill(b.base(), s, FULL) });
    }
    // Slot not online, CPU0 bit missing, wide masks.
    assert!(!unsafe { step(b.base(), 1, 3, 0x01) });
    assert!(!unsafe { fill(b.base(), 3, 0x81) });
    for m in [0, 0x02, 0xfe, 0x100, 0x1ff, u32::MAX] {
        assert!(!unsafe { paint(b.base(), m) }, "mask {m:#x}");
        assert!(!unsafe { step(b.base(), 1, 1, m) });
        assert!(!unsafe { fill(b.base(), 1, m) });
        assert!(!unsafe { verify_fill(b.base(), m) });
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
        assert!(!unsafe { paint(a, FULL) });
        assert!(!unsafe { step(a, 1, 0, FULL) });
        assert!(!unsafe { fill(a, 0, FULL) });
        assert!(!unsafe { verify_fill(a, FULL) });
    }
    let c = Buf::new();
    assert!(!unsafe { paint(b.base(), FULL) } && !unsafe { step(b.base(), 1, 0, FULL) });
    assert!(!unsafe { fill(b.base(), 0, FULL) });
    assert!(b.v == snap);
    assert!(c.canaries() && c.px().iter().all(|&p| p == CANARY));
}

fn want_fill(y: usize, m: u32) -> u32 {
    // Independent: rank of owner among set bits by equal split.
    let set: Vec<usize> = (0..8).filter(|&s| m >> s & 1 == 1).collect();
    let n = set.len();
    let k = (0..n)
        .find(|&k| y >= k * 1080 / n && y < (k + 1) * 1080 / n)
        .unwrap();
    let s = set[k] as u32;
    (m << 16) | ((0x20 + 0x1c * s) << 8) | 0x80
}

#[test]
fn fill_bands_disjoint_and_verified() {
    for m in masks_sample() {
        let b = Buf::new();
        assert!(!unsafe { verify_fill(b.base(), m) });
        let active: Vec<usize> = (0..8).filter(|&s| m >> s & 1 == 1).collect();
        let mut covered = vec![0u8; H];
        for &s in &active {
            let before = b.px().to_vec();
            assert!(unsafe { fill(b.base(), s, m) });
            // Only this slot's band changed; every pixel in it.
            for y in 0..H {
                let row = &b.px()[y * W..(y + 1) * W];
                let was = &before[y * W..(y + 1) * W];
                if row != was {
                    assert!(
                        row.iter().all(|&p| p == want_fill(y, m)),
                        "row {y} s{s} m{m:#x}"
                    );
                    covered[y] += 1;
                }
            }
            if s != *active.last().unwrap() {
                assert!(
                    !unsafe { verify_fill(b.base(), m) },
                    "partial passes m{m:#x}"
                );
            }
        }
        assert!(covered.iter().all(|&c| c == 1), "coverage m{m:#x}");
        assert!(unsafe { verify_fill(b.base(), m) });
        assert!(b.canaries());
        for y in 0..H {
            assert_eq!(b.at(0, y), want_fill(y, m));
            assert_eq!(b.at(W - 1, y), want_fill(y, m));
        }
        // Stale detection: a frame filled for one mask fails verification for others.
        for o in [0x01, 0xff, 0x81] {
            if o != m {
                assert!(
                    !unsafe { verify_fill(b.base(), o) },
                    "stale m{m:#x} vs {o:#x}"
                );
            }
        }
        // A single corrupted pixel is caught.
        let mut b = b;
        let i = PAD + 777 * W + 1234;
        b.v[i] ^= 1;
        assert!(!unsafe { verify_fill(b.base(), m) });
    }
    // Single fill (mask 1) covers the whole screen from CPU0.
    assert_eq!(fill_rows(0, 1), (0, 1080));
    assert_eq!(fill_rows(7, 0xff), (945, 1080));
    assert_eq!(fill_rows(7, 0x81), (540, 1080));
    assert_ne!(fill_color(0, 1), fill_color(0, 0xff));
}
