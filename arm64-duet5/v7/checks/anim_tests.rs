#[path = "../src/anim.rs"]
#[allow(dead_code)]
mod anim;
use anim::*;

const PAD: usize = 2048; // u64 words of canary on each side
const CANARY: u64 = 0xdead_beef_dead_beef;

struct Buf {
    v: Vec<u64>,
}
impl Buf {
    fn new() -> Buf {
        Buf {
            v: vec![CANARY; W * H / 2 + 2 * PAD],
        }
    }
    fn fb(&mut self) -> *mut u32 {
        unsafe { (self.v.as_mut_ptr().add(PAD)) as *mut u32 }
    }
    fn px(&self) -> Vec<u32> {
        let mut o = Vec::with_capacity(W * H);
        for &w in &self.v[PAD..PAD + W * H / 2] {
            o.push(w as u32);
            o.push((w >> 32) as u32);
        }
        o
    }
    fn canaries(&self) -> bool {
        self.v[..PAD]
            .iter()
            .chain(&self.v[PAD + W * H / 2..])
            .all(|&c| c == CANARY)
    }
}

fn painted(mask: u32) -> Buf {
    let mut b = Buf::new();
    unsafe { chrome(b.fb(), mask) };
    b
}

fn canvas_pattern(seed: u32) -> Vec<u64> {
    // u64 storage for 8-byte alignment; pixels deliberately non-opaque sometimes.
    let mut v = vec![0u64; CW * CH / 2];
    for (i, w) in v.iter_mut().enumerate() {
        let a = (i as u32).wrapping_mul(2654435761) ^ seed;
        let b = a.rotate_left(13).wrapping_add(seed);
        *w = (a as u64 & 0x00ff_ffff) | ((b as u64 | 0xff00_0000) << 32);
    }
    v
}

#[test]
fn geometry() {
    assert!(X + CW <= W && Y + CH <= H && Y >= 560);
    assert_eq!((X, Y), (448, 600));
    assert!(TY >= 320 && TY1 <= 440 && TX1 <= W);
    assert!(BY0 >= 440 && BY1 <= WY0 && BX1 <= W);
    assert!(WX0 < X - 1 && WX1 > X + CW + 1 && WY0 < Y - 1 && WY1 > Y + CH + 1);
    assert!(WX1 + DROP_D <= W && WY1 + DROP_D <= H);
    // Centred horizontally.
    assert_eq!(X + CW / 2, W / 2);
    assert_eq!(TX + (TX1 - SH - TX) / 2, W / 2);
    assert_eq!(BX0 + (BX1 - BX0) / 2, W / 2);
    assert_eq!(WX0 + (WX1 - WX0) / 2, W / 2);
    // Labels fit their badges.
    for l in LABELS {
        assert!(LBL_X + l.len() * 24 - 4 <= BW - 2);
    }
    assert!(WS_X > WT_X + WIN_TXT.len() * 12);
}

#[test]
fn chrome_matches_reference_and_canaries() {
    for mask in 0..16u32 {
        let b = painted(mask);
        assert!(b.canaries(), "mask {mask}");
        let p = b.px();
        for y in 0..H {
            for x in 0..W {
                let c = p[y * W + x];
                assert_eq!(c, px(x, y, mask), "mask {mask} at ({x},{y})");
                assert_eq!(c >> 24, 0xff, "opaque at ({x},{y})");
            }
        }
    }
}

#[test]
fn chrome_rejects_bad_pointer_and_ignores_high_mask() {
    unsafe { chrome(core::ptr::null_mut(), 0xf) };
    let mut b = Buf::new();
    unsafe { chrome((b.fb() as usize + 2) as *mut u32, 0xf) };
    assert!(b.v.iter().all(|&c| c == CANARY));
    assert_eq!(painted(0xffff_fff0).px(), painted(0).px());
    assert_eq!(painted(0xffff_ffff).px(), painted(0xf).px());
}

#[test]
fn hand_checked_pixels() {
    let p = painted(0xf).px();
    let at = |x: usize, y: usize| p[y * W + x];
    assert_eq!(at(0, 0), BG);
    assert_eq!(at(W - 1, H - 1), BG);
    assert_eq!(at(5, 236), MINT);
    assert_eq!(at(5, 233), STRIPE);
    // 'C' top bar starts at column 1, row 0.
    assert_eq!(at(TX + TS, TY), INK);
    assert_eq!(at(TX, TY), BG);
    assert_eq!(at(TX + TS + SH + 1, TY + 7 * TS + 1), SHADOW); // shadow under C bottom bar
                                                               // 'V' of V7 (index 9): column 0 lit at row 0.
    assert_eq!(at(TX + 9 * 96, TY), ACCENT);
    // Window frame, title bar, separator, panel, bezel, viewport, drop shadow.
    assert_eq!(at(WX0, WY0), FRAME_C);
    assert_eq!(at(WX0 + 3, 563), BAR_C);
    assert_eq!(at(700, 591), FRAME_C);
    assert_eq!(at(WX0 + 4, 595), PANEL);
    assert_eq!(at(X - 1, Y - 1), BEZEL);
    assert_eq!(at(X + CW, Y + CH), BEZEL);
    assert_eq!(at(X, Y), VOID);
    assert_eq!(at(X + CW - 1, Y + CH - 1), VOID);
    assert_eq!(at(WX1 + 3, WY1 + 3), DROP);
    assert_eq!(at(WX1 + 3, WY0 + 3), BG);
    assert_eq!(at(DOT_X, DOT_Y), MINT);
    // 'E' of window title: full top row.
    assert_eq!(at(WT_X, WT_Y), TITLE_TXT);
    // '1' of subtitle: row 0 column 2.
    assert_eq!(at(WS_X + 4, WT_Y), SUB_TXT);
}

#[test]
fn indicators_follow_mask_bits() {
    for mask in 0..16u32 {
        let p = painted(mask).px();
        for i in 0..4 {
            let on = (mask >> i) & 1 == 1;
            let bx = BX0 + BSTEP * i;
            let core = p[(BY0 + LAMP_Y + 12) * W + bx + LAMP_X + 12];
            let rim = p[(BY0 + LAMP_Y) * W + bx + LAMP_X];
            let border = p[BY0 * W + bx];
            let fill = p[(BY0 + 4) * W + bx + 4];
            assert_eq!(
                core,
                if on { 0xff2e_e87a } else { 0xff1a_262c },
                "mask {mask} badge {i}"
            );
            assert_eq!(rim, B_RIM[on as usize]);
            assert_eq!(border, B_BORDER[on as usize]);
            assert_eq!(fill, B_FILL[on as usize]);
            // Green means green channel dominant.
            let g = (core >> 8) & 0xff;
            assert_eq!(g > 0xc0 && g > (core >> 16) & 0xff && g > core & 0xff, on);
            // Each label has lit pixels of the right colour.
            let mut lit = 0;
            for y in BY0..BY1 {
                for x in bx..bx + BW {
                    if p[y * W + x] == B_TEXT[on as usize] {
                        lit += 1;
                    }
                }
            }
            assert!(lit > 100, "label {i} lit {lit}");
        }
    }
}

#[test]
fn present_copies_viewport_only() {
    let mut b = painted(0xb);
    let before = b.px();
    for (f, seed) in [(0u64, 1u32), (7, 99), (359, 12345)] {
        let c = canvas_pattern(seed);
        let ok = unsafe { present(b.fb(), c.as_ptr() as *const u32, f) };
        assert!(ok, "frame {f}");
        assert!(b.canaries());
        let p = b.px();
        let cv: Vec<u32> = c
            .iter()
            .flat_map(|&w| [w as u32, (w >> 32) as u32])
            .collect();
        for y in 0..H {
            for x in 0..W {
                let i = y * W + x;
                if (X..X + CW).contains(&x) && (Y..Y + CH).contains(&y) {
                    assert_eq!(p[i], cv[(y - Y) * CW + x - X] | 0xff00_0000, "({x},{y})");
                } else {
                    assert_eq!(p[i], before[i], "outside ({x},{y})");
                }
            }
        }
    }
}

#[test]
fn present_rejects_bad_args_without_writing() {
    let mut b = painted(0xf);
    let before = b.v.clone();
    let c = canvas_pattern(5);
    let cp = c.as_ptr() as *const u32;
    unsafe {
        assert!(!present(b.fb(), cp, 360));
        assert!(!present(b.fb(), cp, u64::MAX));
        assert!(!present(core::ptr::null_mut(), cp, 0));
        assert!(!present(b.fb(), core::ptr::null(), 0));
        assert!(!present((b.fb() as usize + 4) as *mut u32, cp, 0));
        assert!(!present(b.fb(), (cp as usize + 4) as *const u32, 0));
    }
    assert!(b.v == before);
}

#[test]
fn present_readback_detects_broken_bezel() {
    // A damaged bezel (e.g. something wrote outside its region) must fail the readback.
    let mut b = painted(0xf);
    let c = canvas_pattern(3);
    let fb = b.fb();
    unsafe {
        fb.add((Y + 5) * W + X - 1).write(0xff12_3456);
        assert!(!present(fb, c.as_ptr() as *const u32, 5));
        assert!(present(fb, c.as_ptr() as *const u32, 6));
    }
}

#[test]
fn export_reference() {
    let p = painted(0xf).px();
    let mut out = Vec::with_capacity(W * H * 3);
    for c in p {
        out.extend_from_slice(&[(c >> 16) as u8, (c >> 8) as u8, c as u8]);
    }
    std::fs::create_dir_all("work").unwrap();
    std::fs::write("work/anim-chrome.rgb", &out).unwrap();
    assert_eq!(
        std::fs::metadata("work/anim-chrome.rgb").unwrap().len(),
        (W * H * 3) as u64
    );
}
#[test]
fn rotating_readback_spans_reach_every_pixel_once() {
    let mut counts = vec![0u8; 1024 * 256];
    for frame in 0..256 {
        for k in 0..16 {
            let x = sample_col(frame, k);
            let row = (frame & 15) + 16 * k;
            assert!(x + 64 <= 1024);
            for j in x..x + 64 {
                counts[row * 1024 + j] += 1
            }
        }
    }
    assert!(counts.iter().all(|n| *n == 1));
}
#[test]
fn reject_alias_or_overflow_before_first_pixel() {
    let mut buf = vec![0u64; 1920 * 1080 / 2];
    let p = buf.as_mut_ptr() as *mut u32;
    let invalid = usize::MAX - 7;
    unsafe {
        assert!(!present(p, p, 0));
        assert!(!present(p, p.add(8192), 0));
        assert!(!present(p, invalid as *const u32, 0));
        assert!(!present(invalid as *mut u32, p, 0));
    }
    assert!(buf.iter().all(|&x| x == 0));
}
