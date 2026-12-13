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

fn painted(mask: u32, on: usize, ex: usize) -> Buf {
    let mut b = Buf::new();
    unsafe { chrome(b.fb(), mask, on, ex) };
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

fn words(c: &[u64]) -> Vec<u32> {
    c.iter()
        .flat_map(|&w| [w as u32, (w >> 32) as u32])
        .collect()
}

fn in_view(x: usize, y: usize) -> Option<(usize, usize)> {
    if !(Y..Y + CH).contains(&y) {
        return None;
    }
    if (AX..AX + CW).contains(&x) {
        Some((0, (y - Y) * CW + x - AX))
    } else if (BX..BX + CW).contains(&x) {
        Some((1, (y - Y) * CW + x - BX))
    } else {
        None
    }
}

#[test]
fn geometry() {
    assert_eq!((AX, BX, Y), (444, 964, 584));
    assert!(BX + CW <= W && Y + CH <= H && AX + CW < BX);
    // Header y 300..416, total window x 438..1482 y 550..870.
    assert_eq!(
        (TY, TY1, WX0, WX1, WY0, WY1),
        (300, 416, 438, 1482, 550, 870)
    );
    assert!(BY0 >= TY1 && BY1 <= WY0 && BX1 <= WX1 && BX0 >= WX0);
    assert!(AX - 1 > WX0 + 2 && BX + CW + 1 < WX1 - 2 && Y - 1 >= SEP_Y1);
    // Centred horizontally.
    assert_eq!(AX + (BX + CW - AX) / 2, W / 2);
    assert_eq!(TX + (TX1 - SH - TX) / 2, W / 2);
    assert_eq!(BX0 + (BX1 - BX0) / 2, W / 2);
    assert_eq!(WX0 + (WX1 - WX0) / 2, W / 2);
    // Labels fit their badges; pane labels sit over their panes; footer fits.
    assert_eq!((NB, MASK_ALL, BX1), (6, 63, WX1));
    assert!(BSTEP > BW);
    for l in NAMES {
        let n = l.iter().rposition(|&c| c != b' ').unwrap() + 1;
        assert!(LBL_X + n * 6 * LBL_S - LBL_S <= BW - 2);
    }
    assert_eq!(&NAMES[5], b"BEAT  ");
    assert!(PLA_X - PLAMP_D > DOT_X + 48 && PLA_X + PL_W < AX + CW);
    assert!(PLB_X - PLAMP_D > AX + CW && PLB_X + PL_W < BX + CW);
    assert!(ST_X + STATUS_N * 12 < PB_X0 && PB_X1 <= WX1 - 2 && PB_Y1 <= WY1 - 2);
    assert_eq!((MX0, MX1), (ST_X + 20 * 12, ST_X + 28 * 12 - 2));
    // Every character used by the chrome has a glyph (space is the only blank).
    let texts: [&[u8]; 5] = [TITLE, LBL_A, LBL_B, &STATUS, &MATCH];
    for t in texts
        .iter()
        .chain(NAMES.iter().map(|n| n as &[u8]).collect::<Vec<_>>().iter())
    {
        for &c in t.iter() {
            assert!(c == b' ' || glyph(c) != [0; 7], "glyph {}", c as char);
        }
    }
}

#[test]
fn chrome_matches_reference_and_canaries() {
    let cases = [(8, 8), (0, 8), (3, 8), (1, 0), (12, 9), (8, 100)];
    for mask in 0..64u32 {
        let (on, ex) = cases[mask as usize % cases.len()];
        let b = painted(mask, on, ex);
        assert!(b.canaries(), "mask {mask}");
        let p = b.px();
        for y in 0..H {
            for x in 0..W {
                let c = p[y * W + x];
                assert_eq!(c, px(x, y, mask, on, ex), "mask {mask} at ({x},{y})");
                assert_eq!(c >> 24, 0xff, "opaque at ({x},{y})");
            }
        }
    }
}

#[test]
fn chrome_writes_only_inside_bounds() {
    // Header y 300..416 and window/badges y 416..870 / x 438..1482; outside is background.
    let p = painted(0x3f, 8, 8).px();
    for y in 0..H {
        for x in 0..W {
            let inside = (TX..TX1).contains(&x) && (TY..TY1).contains(&y)
                || (WX0..WX1).contains(&x) && (TY1..WY1).contains(&y);
            if !inside {
                assert_eq!(p[y * W + x], band(y), "({x},{y})");
            }
        }
    }
}

#[test]
fn chrome_rejects_bad_pointer_and_ignores_high_mask() {
    unsafe { chrome(core::ptr::null_mut(), 0x3f, 8, 8) };
    let mut b = Buf::new();
    unsafe { chrome((b.fb() as usize + 2) as *mut u32, 0x3f, 8, 8) };
    unsafe { chrome((usize::MAX - 7) as *mut u32, 0x3f, 8, 8) };
    unsafe { matched(core::ptr::null_mut()) };
    unsafe { matched((b.fb() as usize + 2) as *mut u32) };
    unsafe { matched((usize::MAX - 7) as *mut u32) };
    assert!(b.v.iter().all(|&c| c == CANARY));
    assert_eq!(painted(0xffff_ffc0, 8, 8).px(), painted(0, 8, 8).px());
    assert_eq!(painted(0xffff_ffff, 8, 8).px(), painted(0x3f, 8, 8).px());
}

#[test]
fn hand_checked_pixels() {
    let p = painted(0x3f, 8, 8).px();
    let at = |x: usize, y: usize| p[y * W + x];
    assert_eq!(at(0, 0), BG);
    assert_eq!(at(W - 1, H - 1), BG);
    assert_eq!(at(5, 236), MINT);
    // 'C' top bar starts at column 1, row 0; 'V' of V9 is accent.
    assert_eq!(at(TX + TS, TY), INK);
    assert_eq!(at(TX, TY), BG);
    assert_eq!(at(TX + TS + SH + 1, TY + 7 * TS + 1), SHADOW);
    assert_eq!(at(TX + 9 * 96, TY), ACCENT);
    // '9' of V9 (index 10): row 3 column 1 lit.
    assert_eq!(at(TX + 10 * 96 + TS, TY + 3 * TS), ACCENT);
    // Window frame, title bar, separator, panel, bezels, viewports.
    assert_eq!(at(WX0, WY0), FRAME_C);
    assert_eq!(at(WX1 - 1, WY1 - 1), FRAME_C);
    assert_eq!(at(WX0 + 3, 553), BAR_C);
    assert_eq!(at(700, 579), FRAME_C);
    assert_eq!(at(WX0 + 3, 582), PANEL);
    assert_eq!(at(AX + CW + 4, Y + 10), PANEL);
    for x0 in [AX, BX] {
        assert_eq!(at(x0 - 1, Y - 1), BEZEL);
        assert_eq!(at(x0 + CW, Y + CH), BEZEL);
        assert_eq!(at(x0, Y), VOID);
        assert_eq!(at(x0 + CW - 1, Y + CH - 1), VOID);
    }
    assert_eq!(at(DOT_X, DOT_Y), MINT);
    // 'B' of each pane label: full left column; lamps in pane colours.
    assert_eq!(at(PLA_X, PL_Y), A_TXT);
    assert_eq!(at(PLB_X, PL_Y), B_TXT);
    assert_eq!(at(PLA_X - PLAMP_D + 2, PLAMP_Y + 2), A_TXT);
    assert_eq!(at(PLB_X - PLAMP_D + 2, PLAMP_Y + 2), B_TXT);
    // '_' (char 9) bottom row in the pane colour; '6' of Q16 (char 12) in the pane colour.
    assert_eq!(at(PLA_X + 9 * 12 + 4, PL_Y + 12), A_TXT);
    assert_eq!(at(PLB_X + 8 * 12 + 4, PL_Y + 12), B_TXT);
    assert_eq!(at(PLA_X + 12 * 12, PL_Y + 6), A_TXT);
    // Bullet centre (char 14, glyph col 2, row 3); 'A' of ASID (char 16) in title text.
    assert_eq!(at(PLA_X + 14 * 12 + 4, PL_Y + 6), SUB_TXT);
    assert_eq!(at(PLB_X + 14 * 12 + 4, PL_Y + 6), SUB_TXT);
    assert_eq!(at(PLA_X + 16 * 12, PL_Y + 6), TITLE_TXT);
    // Footer: divider, green lamp, '8' digit, accent bullets, full green bar.
    assert_eq!(at(AX, DIV_Y), BEZEL);
    assert_eq!(at(SL_X + 5, SL_Y + 5), OK_LAMP);
    assert_eq!(at(ST_X + 2, ST_Y), TITLE_TXT);
    assert_eq!(at(ST_X + 10 * 12 + 4, ST_Y + 6), ACCENT);
    assert_eq!(at(ST_X + 18 * 12 + 4, ST_Y + 6), ACCENT);
    // "PC CHECK" pending in amber: 'P' left column.
    assert_eq!(at(MX0, ST_Y), WARN_LAMP);
    // BEAT badge (bit 5) green.
    assert_eq!(
        at(BX0 + 5 * BSTEP + LAMP_X + 12, BY0 + LAMP_Y + 12),
        OK_LAMP
    );
    assert_eq!(at(PB_X0, PB_Y0), BEZEL);
    assert_eq!(at(PB_X0 + 5, PB_Y0 + 8), OK_LAMP);
    assert_eq!(at(PB_X1 - 5, PB_Y0 + 8), OK_LAMP);
}

#[test]
fn footer_follows_core_counts() {
    let lit = |p: &[u32], c: u32| {
        (PB_X0..PB_X1)
            .filter(|&x| p[(PB_Y0 + 8) * W + x] == c)
            .count()
    };
    let full = painted(0x3f, 8, 8).px();
    let three = painted(0x3f, 3, 8).px();
    let none = painted(0x3f, 0, 8).px();
    let n8 = lit(&full, OK_LAMP);
    let n3 = lit(&three, WARN_LAMP);
    assert!(n8 > 600, "{n8}");
    assert!(n3 * 8 > n8 * 3 - 40 && n3 * 8 < n8 * 3 + 40, "{n3} vs {n8}");
    assert_eq!(lit(&three, OK_LAMP), 0);
    assert_eq!(lit(&none, WARN_LAMP) + lit(&none, OK_LAMP), 0);
    // Eight segments separated by 7 notches.
    let row = &full[(PB_Y0 + 8) * W..];
    let segs = (PB_X0 + 2..PB_X1 - 2)
        .filter(|&x| row[x] == OK_LAMP && row[x - 1] != OK_LAMP)
        .count();
    assert_eq!(segs, 8);
    assert_eq!(three[(SL_Y + 5) * W + SL_X + 5], WARN_LAMP);
    assert_eq!(status_text(8, 8), *b"8/8 CORES * IR V1 * PC CHECK");
    assert_eq!(&status_text(3, 12)[..3], b"3/9");
    // The '8' digit differs from the '3' digit somewhere in its cell.
    assert!(
        (ST_Y..ST_Y + 14).any(|y| (ST_X..ST_X + 10).any(|x| full[y * W + x] != three[y * W + x]))
    );
}

#[test]
fn indicators_follow_mask_bits() {
    for mask in 0..64u32 {
        let p = painted(mask, 8, 8).px();
        for i in 0..NB {
            let on = (mask >> i) & 1 == 1;
            let bx = BX0 + BSTEP * i;
            let core = p[(BY0 + LAMP_Y + 12) * W + bx + LAMP_X + 12];
            assert_eq!(core, B_LAMP[on as usize], "mask {mask} badge {i}");
            assert_eq!(p[(BY0 + LAMP_Y) * W + bx + LAMP_X], B_RIM[on as usize]);
            assert_eq!(p[BY0 * W + bx], B_BORDER[on as usize]);
            assert_eq!(p[(BY0 + 4) * W + bx + 4], B_FILL[on as usize]);
            // Green means green channel dominant.
            let g = (core >> 8) & 0xff;
            assert_eq!(g > 0xc0 && g > (core >> 16) & 0xff && g > core & 0xff, on);
            let mut lit = 0;
            for y in BY0..BY1 {
                for x in bx..bx + BW {
                    if p[y * W + x] == B_TEXT[on as usize] {
                        lit += 1;
                    }
                }
            }
            assert!(lit > 80, "label {i} lit {lit}");
        }
    }
}

#[test]
fn present_copies_viewports_only() {
    let mut b = painted(0x3b, 8, 8);
    let before = b.px();
    for (f, seed) in [(1u64, 1u32), (7, 99), (360, 12345)] {
        let ca = canvas_pattern(seed);
        let cb = canvas_pattern(seed ^ 0x55aa);
        let ok = unsafe {
            present(
                b.fb(),
                ca.as_ptr() as *const u32,
                cb.as_ptr() as *const u32,
                f,
            )
        };
        assert!(ok, "frame {f}");
        assert!(b.canaries());
        let p = b.px();
        let (wa, wb) = (words(&ca), words(&cb));
        for y in 0..H {
            for x in 0..W {
                let i = y * W + x;
                match in_view(x, y) {
                    Some((0, j)) => assert_eq!(p[i], wa[j] | OPAQUE, "A ({x},{y})"),
                    Some((_, j)) => assert_eq!(p[i], wb[j] | OPAQUE, "B ({x},{y})"),
                    None => assert_eq!(p[i], before[i], "outside ({x},{y})"),
                }
            }
        }
    }
}

#[test]
fn present_rejects_bad_args_without_writing() {
    let mut b = painted(0x3f, 8, 8);
    let before = b.v.clone();
    let ca = canvas_pattern(5);
    let cb = canvas_pattern(6);
    let (pa, pb) = (ca.as_ptr() as *const u32, cb.as_ptr() as *const u32);
    let fb = b.fb();
    let hi = (usize::MAX - 7) as *const u32;
    unsafe {
        assert!(!present(fb, pa, pb, 0));
        assert!(!present(fb, pa, pb, 361));
        assert!(!present(fb, pa, pb, u64::MAX));
        assert!(!present(core::ptr::null_mut(), pa, pb, 1));
        assert!(!present(fb, core::ptr::null(), pb, 1));
        assert!(!present(fb, pa, core::ptr::null(), 1));
        assert!(!present((fb as usize + 4) as *mut u32, pa, pb, 1));
        assert!(!present(fb, (pa as usize + 4) as *const u32, pb, 1));
        assert!(!present(fb, pa, (pb as usize + 4) as *const u32, 1));
        assert!(!present(fb, pa, pa, 1)); // A and B alias
        assert!(!present(fb, pa, pa.add(CW * CH - 2), 1)); // A and B overlap
        assert!(!present(fb, fb, pb, 1)); // canvas inside framebuffer
        assert!(!present(fb, pa, fb.add(W * H - 2), 1)); // canvas overlaps fb tail
        assert!(!present(fb, hi, pb, 1));
        assert!(!present(fb, pa, hi, 1));
        assert!(!present(hi as *mut u32, pa, pb, 1));
    }
    assert!(b.v == before);
}

#[test]
fn present_readback_detects_broken_bezels() {
    // A damaged bezel (something wrote outside its region) must fail the readback.
    for x0 in [AX, BX] {
        let mut b = painted(0x3f, 8, 8);
        let ca = canvas_pattern(3);
        let cb = canvas_pattern(4);
        let fb = b.fb();
        let (pa, pb) = (ca.as_ptr() as *const u32, cb.as_ptr() as *const u32);
        unsafe {
            fb.add((Y + 5) * W + x0 - 1).write(0xff12_3456);
            assert!(!present(fb, pa, pb, 6)); // z=5 samples row 5
            assert!(present(fb, pa, pb, 7));
        }
    }
}

#[test]
fn rotating_readback_spans_reach_every_pixel_once() {
    let mut counts = vec![0u8; CW * CH];
    for z in 0..256 {
        for k in 0..16 {
            let x = sample_col(z, k);
            let row = (z & 15) + 16 * k;
            assert!(x + 32 <= CW);
            for j in x..x + 32 {
                counts[row * CW + j] += 1
            }
        }
    }
    assert!(counts.iter().all(|n| *n == 1));
}

#[test]
fn matched_repaints_only_the_footer_part() {
    for (mask, on, ex) in [(63u32, 8usize, 8usize), (0, 3, 8), (0x15, 1, 0)] {
        let mut b = painted(mask, on, ex);
        let before = b.px();
        unsafe { matched(b.fb()) };
        assert!(b.canaries());
        let p = b.px();
        let mut changed = 0;
        for y in 0..H {
            for x in 0..W {
                let i = y * W + x;
                assert_eq!(p[i], px_m(x, y, mask, on, ex, true), "({x},{y})");
                let part = (MX0..MX1).contains(&x) && (ST_Y..ST_Y + 14).contains(&y);
                if !part {
                    assert_eq!(p[i], before[i], "outside part ({x},{y})");
                }
                changed += (p[i] != before[i]) as usize;
            }
        }
        assert!(changed > 100, "{changed}");
        // Idempotent.
        let again = b.v.clone();
        unsafe { matched(b.fb()) };
        assert!(b.v == again);
    }
    // "PC=ARM64": '=' centre bar row 2 of char 2 is green; 'P' still at the same spot.
    let mut b = painted(63, 8, 8);
    unsafe { matched(b.fb()) };
    let p = b.px();
    assert_eq!(p[(ST_Y + 4) * W + MX0 + 2 * 12 + 4], MATCH_TXT);
    assert_eq!(p[ST_Y * W + MX0], MATCH_TXT);
    assert_eq!(p[(ST_Y + 6) * W + ST_X + 2], TITLE_TXT);
    assert!(!p[ST_Y * W..(ST_Y + 14) * W].contains(&WARN_LAMP));
}

#[test]
fn matched_survives_present() {
    // present() only writes the viewports, so the footer part stays after any frame.
    let mut b = painted(63, 8, 8);
    unsafe { matched(b.fb()) };
    let before = b.px();
    let ca = canvas_pattern(11);
    let cb = canvas_pattern(12);
    assert!(unsafe {
        present(
            b.fb(),
            ca.as_ptr() as *const u32,
            cb.as_ptr() as *const u32,
            360,
        )
    });
    let p = b.px();
    for y in ST_Y..ST_Y + 14 {
        for x in MX0..MX1 {
            assert_eq!(p[y * W + x], before[y * W + x]);
        }
    }
}

#[test]
fn export_reference() {
    // Final chrome: all six badges, 8/8 cores, after matched().
    let mut b = painted(63, 8, 8);
    unsafe { matched(b.fb()) };
    assert!(b.canaries());
    let p = b.px();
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
