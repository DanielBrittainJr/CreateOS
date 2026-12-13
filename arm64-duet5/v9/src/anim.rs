// CREATEOS V9 kernel compositor: static chrome plus 1:1 copies of two isolated EL0 canvases.
// Framebuffer: 1920x1080 XRGB8888, stride 1920 pixels. Every chrome store is opaque 0xffRRGGBB.
// No heap, no globals, no pointer tables (only inline byte arrays), no SIMD/FP.
//
// Geometry (half-open ranges):
//   Title "CREATEOS V9": 5x7 glyphs, scale 16, cell 96, ink x 440..1480 y 300..412,
//        shadow (+4,+4), so the header occupies x 440..1484, y 300..416.
//   Badges y 450..514, x 438+176*i .. +164, i = KMEM, FB/IO, W^X, SYSREG, XPROC, BEAT
//        (mask bit i, all six = 63).
//   Window x 438..1482, y 550..870 (2 px frame, title bar 552..578, separator 578..580).
//        Title bar: three dots, "BLACKHOLE_Q16 * ASID 1" over pane A,
//        "BOUNCING_BALL * ASID 2" over pane B ('*' is the centred bullet glyph).
//   Viewports 512x256 at (AX, Y) and (BX, Y), each with a 1 px bezel ring.
//   Footer: divider y 846, status lamp + "N/M CORES * IR V1 * PC CHECK", segmented core bar.
//        matched() later repaints only the last 8 cells (x 704..798, y 851..865) as
//        "PC=ARM64", after the integrator has verified the final PC match.
//   Only present() writes inside the two viewports after chrome().

pub const W: usize = 1920;
pub const H: usize = 1080;
pub const CW: usize = 512;
pub const CH: usize = 256;
pub const AX: usize = 444;
pub const BX: usize = 964;
pub const Y: usize = 584;
pub const FRAMES: u64 = 360;

pub(crate) const OPAQUE: u32 = 0xff00_0000;
pub(crate) const BG: u32 = 0xff04_0e14;
pub(crate) const STRIPE: u32 = 0xff0b_3440;
pub(crate) const MINT: u32 = 0xff1f_b89a;
pub(crate) const INK: u32 = 0xffe6_f4f8;
pub(crate) const ACCENT: u32 = 0xff34_e0c0;
pub(crate) const SHADOW: u32 = 0xff0b_3a48;
pub(crate) const FRAME_C: u32 = 0xff2a_7f96;
pub(crate) const BAR_C: u32 = 0xff0c_2c38;
pub(crate) const PANEL: u32 = 0xff06_141a;
pub(crate) const BEZEL: u32 = 0xff1b_4656;
pub(crate) const VOID: u32 = 0xff00_0000;
pub(crate) const TITLE_TXT: u32 = 0xffb8_dce6;
pub(crate) const SUB_TXT: u32 = 0xff5c_8a98;
pub(crate) const A_TXT: u32 = 0xff5c_e0ff;
pub(crate) const B_TXT: u32 = 0xffff_b84a;
pub(crate) const OK_LAMP: u32 = 0xff2e_e87a;
pub(crate) const WARN_LAMP: u32 = 0xffe0_a030;
pub(crate) const GROOVE: u32 = 0xff03_0b0f;
pub(crate) const DOT_C: [u32; 3] = [MINT, FRAME_C, BEZEL];

// Badge palette: [off, on].
pub(crate) const B_BORDER: [u32; 2] = [0xff23_323a, 0xff1f_9a5c];
pub(crate) const B_FILL: [u32; 2] = [0xff0a_161c, 0xff08_2618];
pub(crate) const B_RIM: [u32; 2] = [0xff3a_4a52, 0xff7d_ffb4];
pub(crate) const B_LAMP: [u32; 2] = [0xff1a_262c, OK_LAMP];
pub(crate) const B_TEXT: [u32; 2] = [0xff5c_6c74, 0xffe8_fff0];

// Title.
pub(crate) const TITLE: &[u8] = b"CREATEOS V9";
pub(crate) const TX: usize = 440;
pub(crate) const TY: usize = 300;
pub(crate) const TS: usize = 16;
pub(crate) const SH: usize = 4;
pub(crate) const TX1: usize = TX + TITLE.len() * 6 * TS - TS + SH;
pub(crate) const TY1: usize = TY + 7 * TS + SH;

// Badges.
pub(crate) const NB: usize = 6;
pub(crate) const MASK_ALL: u32 = (1 << NB) - 1;
pub(crate) const BX0: usize = 438;
pub(crate) const BSTEP: usize = 176;
pub(crate) const BW: usize = 164;
pub(crate) const BY0: usize = 450;
pub(crate) const BY1: usize = 514;
pub(crate) const BX1: usize = BX0 + (NB - 1) * BSTEP + BW;
pub(crate) const LAMP_X: usize = 14;
pub(crate) const LAMP_Y: usize = 20;
pub(crate) const LAMP: usize = 24;
pub(crate) const LBL_X: usize = 46;
pub(crate) const LBL_Y: usize = 22;
pub(crate) const LBL_S: usize = 3;
// Inline bytes: a static array of slices would store link-time pointers.
pub(crate) const NAMES: [[u8; 6]; NB] = [
    *b"KMEM  ", *b"FB/IO ", *b"W^X   ", *b"SYSREG", *b"XPROC ", *b"BEAT  ",
];

// Window.
pub(crate) const WX0: usize = 438;
pub(crate) const WX1: usize = 1482;
pub(crate) const WY0: usize = 550;
pub(crate) const WY1: usize = 870;
pub(crate) const BAR_Y1: usize = 578;
pub(crate) const SEP_Y1: usize = 580;
pub(crate) const DOT_X: usize = 450;
pub(crate) const DOT_Y: usize = 560;
pub(crate) const LBL_A: &[u8] = b"BLACKHOLE_Q16 * ASID 1";
pub(crate) const LBL_B: &[u8] = b"BOUNCING_BALL * ASID 2";
pub(crate) const PL_NAME: usize = 13; // characters drawn in the pane colour
pub(crate) const PL_DOT: usize = 14; // the bullet
pub(crate) const PL_W: usize = 22 * 12 - 2;
pub(crate) const PL_Y: usize = 558;
pub(crate) const PLA_X: usize = AX + CW / 2 - PL_W / 2;
pub(crate) const PLB_X: usize = BX + CW / 2 - PL_W / 2;
pub(crate) const PLAMP: usize = 10;
pub(crate) const PLAMP_Y: usize = 560;
pub(crate) const PLAMP_D: usize = 20; // lamp starts this far left of the label

// Footer.
pub(crate) const DIV_Y: usize = 846;
pub(crate) const SL_X: usize = 446;
pub(crate) const SL_Y: usize = 853;
pub(crate) const ST_X: usize = 464;
pub(crate) const ST_Y: usize = 851;
pub(crate) const STATUS_N: usize = 28;
pub(crate) const STATUS: [u8; STATUS_N] = *b"8/8 CORES * IR V1 * PC CHECK";
pub(crate) const MATCH: [u8; 8] = *b"PC=ARM64";
pub(crate) const PC_I: usize = 20; // first footer character replaced by matched()
pub(crate) const MX0: usize = ST_X + PC_I * 12;
pub(crate) const MX1: usize = MX0 + MATCH.len() * 12 - 2;
pub(crate) const MATCH_TXT: u32 = 0xff7d_ffb4;
pub(crate) const PB_X0: usize = 816;
pub(crate) const PB_X1: usize = BX + CW;
pub(crate) const PB_Y0: usize = 852;
pub(crate) const PB_Y1: usize = 864;
pub(crate) const MAX_CORES: usize = 64;

const _: () = assert!(
    TX1 == 1484
        && TY == 300
        && TY1 == 416
        && BY0 >= TY1
        && BY1 <= WY0
        && BX1 == WX1
        && WX0 + 6 == AX
        && AX + CW + 8 == BX
        && BX + CW + 6 == WX1
        && SEP_Y1 + 4 == Y
        && Y + CH < DIV_Y
        && PB_Y1 < WY1 - 2
        && ST_Y + 14 < WY1 - 2
        && ST_X + STATUS.len() * 12 < PB_X0
        && PC_I + MATCH.len() == STATUS_N
        && MX1 < PB_X0
        && LBL_X + 6 * 6 * LBL_S - LBL_S <= BW - 2
        && LBL_Y + 7 * LBL_S <= BY1 - BY0 - 2
        && LAMP_X + LAMP < LBL_X
        && (AX * 4) % 8 == 0
        && (BX * 4) % 8 == 0
        && (Y * W * 4) % 8 == 0
);

pub(crate) const fn glyph(c: u8) -> [u8; 7] {
    match c {
        b'A' => [14, 17, 17, 31, 17, 17, 17],
        b'B' => [30, 17, 17, 30, 17, 17, 30],
        b'C' => [14, 17, 16, 16, 16, 17, 14],
        b'D' => [30, 17, 17, 17, 17, 17, 30],
        b'E' => [31, 16, 16, 30, 16, 16, 31],
        b'F' => [31, 16, 16, 30, 16, 16, 16],
        b'G' => [14, 17, 16, 23, 17, 17, 15],
        b'H' => [17, 17, 17, 31, 17, 17, 17],
        b'I' => [14, 4, 4, 4, 4, 4, 14],
        b'K' => [17, 18, 20, 24, 20, 18, 17],
        b'L' => [16, 16, 16, 16, 16, 16, 31],
        b'M' => [17, 27, 21, 21, 17, 17, 17],
        b'N' => [17, 17, 25, 21, 19, 17, 17],
        b'O' => [14, 17, 17, 17, 17, 17, 14],
        b'P' => [30, 17, 17, 30, 16, 16, 16],
        b'Q' => [14, 17, 17, 17, 21, 18, 13],
        b'R' => [30, 17, 17, 30, 20, 18, 17],
        b'S' => [15, 16, 16, 14, 1, 1, 30],
        b'T' => [31, 4, 4, 4, 4, 4, 4],
        b'U' => [17, 17, 17, 17, 17, 17, 14],
        b'V' => [17, 17, 17, 17, 17, 10, 4],
        b'W' => [17, 17, 17, 21, 21, 21, 10],
        b'X' => [17, 17, 10, 4, 10, 17, 17],
        b'Y' => [17, 17, 10, 4, 4, 4, 4],
        b'/' => [1, 1, 2, 4, 8, 16, 16],
        b'^' => [4, 10, 17, 0, 0, 0, 0],
        b'*' => [0, 0, 14, 14, 14, 0, 0], // bullet
        b'_' => [0, 0, 0, 0, 0, 0, 31],
        b'=' => [0, 0, 31, 0, 31, 0, 0],
        b'0' => [14, 17, 19, 21, 25, 17, 14],
        b'1' => [4, 12, 4, 4, 4, 4, 14],
        b'2' => [14, 17, 1, 2, 4, 8, 31],
        b'3' => [31, 2, 4, 2, 1, 17, 14],
        b'4' => [2, 6, 10, 18, 31, 2, 2],
        b'5' => [31, 16, 30, 1, 1, 17, 14],
        b'6' => [6, 8, 16, 30, 17, 17, 14],
        b'7' => [31, 1, 2, 4, 8, 8, 8],
        b'8' => [14, 17, 17, 14, 17, 17, 14],
        b'9' => [14, 17, 17, 15, 1, 2, 12],
        _ => [0; 7],
    }
}

/// Index of the character whose lit glyph cell covers (x, y), for text at (x0, y0), scale s.
#[inline(always)]
pub(crate) fn text_hit(
    t: &[u8],
    x0: usize,
    y0: usize,
    s: usize,
    x: usize,
    y: usize,
) -> Option<usize> {
    if x < x0 || y < y0 {
        return None;
    }
    let (cx, cy) = ((x - x0) / s, (y - y0) / s);
    if cy >= 7 || cx >= t.len() * 6 || cx % 6 == 5 {
        return None;
    }
    let i = cx / 6;
    if glyph(t[i])[cy] & (16 >> (cx % 6)) != 0 {
        Some(i)
    } else {
        None
    }
}

#[inline(always)]
pub(crate) fn band(y: usize) -> u32 {
    match y {
        232..=235 | 238..=241 | 940..=943 | 946..=949 => STRIPE,
        236..=237 | 944..=945 => MINT,
        _ => BG,
    }
}

#[inline(always)]
fn inside(x: usize, y: usize, x0: usize, x1: usize, y0: usize, y1: usize) -> bool {
    x >= x0 && x < x1 && y >= y0 && y < y1
}

#[inline(always)]
pub(crate) fn badge_px(x: usize, y: usize, mask: u32) -> Option<u32> {
    if !inside(x, y, BX0, BX1, BY0, BY1) {
        return None;
    }
    let i = (x - BX0) / BSTEP;
    let bx = x - BX0 - i * BSTEP;
    if bx >= BW {
        return None;
    }
    let by = y - BY0;
    let on = ((mask >> i) & 1) as usize;
    if bx < 2 || bx >= BW - 2 || by < 2 || by >= BY1 - BY0 - 2 {
        return Some(B_BORDER[on]);
    }
    if inside(bx, by, LAMP_X, LAMP_X + LAMP, LAMP_Y, LAMP_Y + LAMP) {
        let (lx, ly) = (bx - LAMP_X, by - LAMP_Y);
        let rim = lx < 2 || ly < 2 || lx >= LAMP - 2 || ly >= LAMP - 2;
        return Some(if rim { B_RIM[on] } else { B_LAMP[on] });
    }
    if text_hit(&NAMES[i], LBL_X, LBL_Y, LBL_S, bx, by).is_some() {
        return Some(B_TEXT[on]);
    }
    Some(B_FILL[on])
}

/// Footer text with the live core counts (each clamped to one digit).
#[inline(always)]
pub(crate) fn status_text(online: usize, expected: usize) -> [u8; STATUS_N] {
    let mut t = STATUS;
    t[0] = b'0' + if online > 9 { 9 } else { online as u8 };
    t[2] = b'0' + if expected > 9 { 9 } else { expected as u8 };
    t
}

#[inline(always)]
pub(crate) fn all_online(online: usize, expected: usize) -> bool {
    expected > 0 && online == expected
}

/// Segmented core bar: one segment per expected core, lit for each online core.
#[inline(always)]
fn bar_px(x: usize, y: usize, online: usize, expected: usize) -> u32 {
    if x == PB_X0 || x == PB_X1 - 1 || y == PB_Y0 || y == PB_Y1 - 1 {
        return BEZEL;
    }
    if y == PB_Y0 + 1 || y == PB_Y1 - 2 || x == PB_X0 + 1 || x == PB_X1 - 2 {
        return GROOVE;
    }
    let e = if expected > MAX_CORES {
        MAX_CORES
    } else {
        expected
    };
    if e == 0 {
        return GROOVE;
    }
    let iw = PB_X1 - PB_X0 - 4;
    let xi = x - PB_X0 - 2;
    let seg = xi * e / iw;
    // Two-pixel notch at each segment start except the first.
    if seg > 0 && (xi - 1) * e / iw != seg || seg > 0 && (xi - 2) * e / iw != seg {
        return GROOVE;
    }
    let on = if online > e { e } else { online };
    if seg < on {
        let top = y < PB_Y0 + 5;
        match (all_online(online, expected), top) {
            (true, true) => 0xff7d_ffb4,
            (true, false) => OK_LAMP,
            (false, true) => 0xffff_d080,
            (false, false) => WARN_LAMP,
        }
    } else {
        0xff0e_2028
    }
}

#[inline(always)]
pub(crate) fn window_px(
    x: usize,
    y: usize,
    online: usize,
    expected: usize,
    matched: bool,
) -> Option<u32> {
    if inside(x, y, AX, AX + CW, Y, Y + CH) || inside(x, y, BX, BX + CW, Y, Y + CH) {
        return Some(VOID);
    }
    if inside(x, y, AX - 1, AX + CW + 1, Y - 1, Y + CH + 1)
        || inside(x, y, BX - 1, BX + CW + 1, Y - 1, Y + CH + 1)
    {
        return Some(BEZEL);
    }
    if !inside(x, y, WX0, WX1, WY0, WY1) {
        return None;
    }
    if x < WX0 + 2
        || x >= WX1 - 2
        || y < WY0 + 2
        || y >= WY1 - 2
        || inside(x, y, WX0, WX1, BAR_Y1, SEP_Y1)
    {
        return Some(FRAME_C);
    }
    if y < BAR_Y1 {
        let mut d = 0;
        while d < 3 {
            if inside(x, y, DOT_X + 16 * d, DOT_X + 16 * d + 10, DOT_Y, DOT_Y + 10) {
                return Some(DOT_C[d]);
            }
            d += 1;
        }
        if inside(
            x,
            y,
            PLA_X - PLAMP_D,
            PLA_X - PLAMP_D + PLAMP,
            PLAMP_Y,
            PLAMP_Y + PLAMP,
        ) {
            return Some(A_TXT);
        }
        if inside(
            x,
            y,
            PLB_X - PLAMP_D,
            PLB_X - PLAMP_D + PLAMP,
            PLAMP_Y,
            PLAMP_Y + PLAMP,
        ) {
            return Some(B_TXT);
        }
        let (hit, pane) = match text_hit(LBL_A, PLA_X, PL_Y, 2, x, y) {
            Some(i) => (Some(i), A_TXT),
            None => (text_hit(LBL_B, PLB_X, PL_Y, 2, x, y), B_TXT),
        };
        return Some(match hit {
            Some(i) if i < PL_NAME => pane,
            Some(PL_DOT) => SUB_TXT,
            Some(_) => TITLE_TXT,
            None => BAR_C,
        });
    }
    if y == DIV_Y && x >= AX && x < BX + CW {
        return Some(BEZEL);
    }
    if inside(x, y, SL_X, SL_X + PLAMP, SL_Y, SL_Y + PLAMP) {
        return Some(if all_online(online, expected) {
            OK_LAMP
        } else {
            WARN_LAMP
        });
    }
    if y >= ST_Y && y < ST_Y + 14 {
        if matched && x >= MX0 && x < MX1 {
            return Some(match_px(x, y));
        }
        let t = status_text(online, expected);
        match text_hit(&t, ST_X, ST_Y, 2, x, y) {
            Some(10) | Some(18) => return Some(ACCENT),
            Some(i) if i >= PC_I => return Some(WARN_LAMP),
            Some(_) => return Some(TITLE_TXT),
            None => {}
        }
    }
    if inside(x, y, PB_X0, PB_X1, PB_Y0, PB_Y1) {
        return Some(bar_px(x, y, online, expected));
    }
    Some(PANEL)
}

#[inline(always)]
pub(crate) fn title_px(x: usize, y: usize) -> Option<u32> {
    if !inside(x, y, TX, TX1, TY, TY1) {
        return None;
    }
    if let Some(i) = text_hit(TITLE, TX, TY, TS, x, y) {
        return Some(if i >= 9 { ACCENT } else { INK });
    }
    if x >= SH && y >= SH && text_hit(TITLE, TX, TY, TS, x - SH, y - SH).is_some() {
        return Some(SHADOW);
    }
    None
}

/// Pixel of the "PC=ARM64" footer part (x in MX0..MX1, y in ST_Y..ST_Y + 14).
#[inline(always)]
pub(crate) fn match_px(x: usize, y: usize) -> u32 {
    if text_hit(&MATCH, MX0, ST_Y, 2, x, y).is_some() {
        MATCH_TXT
    } else {
        PANEL
    }
}

/// Reference chrome colour for any pixel (viewports read as VOID) before matched().
pub(crate) fn px(x: usize, y: usize, mask: u32, online: usize, expected: usize) -> u32 {
    px_m(x, y, mask, online, expected, false)
}

/// Reference chrome colour; `matched` = after matched() repainted the footer part.
pub(crate) fn px_m(
    x: usize,
    y: usize,
    mask: u32,
    online: usize,
    expected: usize,
    matched: bool,
) -> u32 {
    if x >= W || y >= H {
        return 0;
    }
    if let Some(c) = window_px(x, y, online, expected, matched) {
        return c;
    }
    if let Some(c) = badge_px(x, y, mask & MASK_ALL) {
        return c;
    }
    if let Some(c) = title_px(x, y) {
        return c;
    }
    band(y)
}

#[inline(always)]
fn barrier() {
    #[cfg(target_arch = "aarch64")]
    unsafe {
        core::arch::asm!("dsb sy", options(nostack, preserves_flags))
    };
    #[cfg(not(target_arch = "aarch64"))]
    core::sync::atomic::fence(core::sync::atomic::Ordering::SeqCst);
}

#[inline(always)]
unsafe fn put(fb: *mut u32, x: usize, y: usize, c: u32) {
    fb.add(y * W + x).write_volatile(c);
}

/// Fill row y, pixels x0..x1, two pixels per store where aligned.
#[inline(always)]
unsafe fn span(fb: *mut u32, y: usize, x0: usize, x1: usize, c: u32) {
    let mut x = x0;
    if x < x1 && (fb as usize + (y * W + x) * 4) & 7 != 0 {
        put(fb, x, y, c);
        x += 1;
    }
    let pair = (c as u64) << 32 | c as u64;
    while x + 2 <= x1 {
        (fb.add(y * W + x) as *mut u64).write_volatile(pair);
        x += 2;
    }
    if x < x1 {
        put(fb, x, y, c);
    }
}

#[inline(always)]
unsafe fn detail(fb: *mut u32, y: usize, x0: usize, x1: usize, m: u32, on: usize, ex: usize) {
    let mut x = x0;
    while x < x1 {
        put(fb, x, y, px(x, y, m, on, ex));
        x += 1;
    }
}

/// Paint the full static chrome. mask bits 0..5 light KMEM, FB/IO, W^X, SYSREG, XPROC, BEAT
/// green; online/expected drive the footer digits, lamp and segmented core bar. The footer
/// ends in "PC CHECK" until matched(). Both viewports are cleared to opaque black.
/// Writes exactly W*H pixels at fb.
pub unsafe fn chrome(fb: *mut u32, mask: u32, online: usize, expected: usize) {
    if fb.is_null() || (fb as usize) & 3 != 0 || (fb as usize).checked_add(W * H * 4).is_none() {
        return;
    }
    let m = mask & MASK_ALL;
    let mut y = 0;
    while y < H {
        span(fb, y, 0, W, band(y));
        if y >= TY && y < TY1 {
            detail(fb, y, TX, TX1, m, online, expected);
        }
        if y >= BY0 && y < BY1 {
            detail(fb, y, BX0, BX1, m, online, expected);
        }
        if y >= WY0 && y < WY1 {
            if y >= Y && y < Y + CH {
                detail(fb, y, WX0, AX, m, online, expected);
                span(fb, y, AX, AX + CW, VOID);
                detail(fb, y, AX + CW, BX, m, online, expected);
                span(fb, y, BX, BX + CW, VOID);
                detail(fb, y, BX + CW, WX1, m, online, expected);
            } else {
                detail(fb, y, WX0, WX1, m, online, expected);
            }
        }
        y += 1;
    }
    barrier();
}

/// After the final verified PC match: repaint only the footer part x MX0..MX1, y ST_Y..+14
/// ("PC CHECK" -> "PC=ARM64"). Same pointer rules as chrome(); nothing else is written.
pub unsafe fn matched(fb: *mut u32) {
    if fb.is_null() || (fb as usize) & 3 != 0 || (fb as usize).checked_add(W * H * 4).is_none() {
        return;
    }
    let mut y = ST_Y;
    while y < ST_Y + 14 {
        let mut x = MX0;
        while x < MX1 {
            put(fb, x, y, match_px(x, y));
            x += 1;
        }
        y += 1;
    }
    barrier();
}

const CBYTES: usize = CW * CH * 4;

#[inline(always)]
fn disjoint(p: usize, pn: usize, q: usize, qn: usize) -> bool {
    // Callers have already proven p+pn and q+qn do not overflow.
    p + pn <= q || q + qn <= p
}

/// Copy one 512x256 canvas 1:1 (forced opaque) into the viewport at column x0.
#[inline(always)]
unsafe fn blit(fb: *mut u32, x0: usize, src: *const u32) {
    const O2: u64 = 0xff00_0000_ff00_0000;
    let mut r = 0;
    while r < CH {
        let d = fb.add((Y + r) * W + x0) as *mut u64;
        let s = src.add(r * CW) as *const u64;
        let mut i = 0;
        while i < CW / 2 {
            d.add(i).write_volatile(s.add(i).read_volatile() | O2);
            d.add(i + 1)
                .write_volatile(s.add(i + 1).read_volatile() | O2);
            d.add(i + 2)
                .write_volatile(s.add(i + 2).read_volatile() | O2);
            d.add(i + 3)
                .write_volatile(s.add(i + 3).read_volatile() | O2);
            i += 4;
        }
        r += 1;
    }
}

/// Rotating readback: 16 rows x 32 pixels of one viewport plus its bezel ring samples.
/// Over 256 consecutive frames every canvas pixel is checked exactly once.
#[inline(always)]
unsafe fn check(fb: *const u32, x0: usize, src: *const u32, z: usize) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < 16 {
        let r = (z & 15) + 16 * k;
        let d = fb.add((Y + r) * W + x0);
        let s = src.add(r * CW);
        let c0 = sample_col(z, k);
        let mut i = c0;
        while i < c0 + 32 {
            ok &= d.add(i).read_volatile() == s.add(i).read_volatile() | OPAQUE;
            i += 1;
        }
        ok &= fb.add((Y + r) * W + x0 - 1).read_volatile() == BEZEL;
        ok &= fb.add((Y + r) * W + x0 + CW).read_volatile() == BEZEL;
        let c = x0 + 32 * k + (z & 31);
        ok &= fb.add((Y - 1) * W + c).read_volatile() == BEZEL;
        ok &= fb.add((Y + CH) * W + c).read_volatile() == BEZEL;
        k += 1;
    }
    ok
}

/// Blit canvas A (PROC A, ASID 1) and canvas B (PROC B, ASID 2) into their viewports,
/// dsb sy, then verify rotating readback samples and bezels of both.
/// False (with nothing written) on null/misaligned/overflowing/overlapping pointers or
/// frame outside 1..=360; false after writing if any readback sample mismatches.
pub unsafe fn present(fb: *mut u32, a: *const u32, b: *const u32, frame: u64) -> bool {
    let (f, pa, pb) = (fb as usize, a as usize, b as usize);
    if f == 0 || pa == 0 || pb == 0 || (f | pa | pb) & 7 != 0 || frame == 0 || frame > FRAMES {
        return false;
    }
    if f.checked_add(W * H * 4).is_none()
        || pa.checked_add(CBYTES).is_none()
        || pb.checked_add(CBYTES).is_none()
    {
        return false;
    }
    if !disjoint(f, W * H * 4, pa, CBYTES)
        || !disjoint(f, W * H * 4, pb, CBYTES)
        || !disjoint(pa, CBYTES, pb, CBYTES)
    {
        return false;
    }
    blit(fb, AX, a);
    blit(fb, BX, b);
    barrier();
    let z = (frame - 1) as usize;
    let ok_a = check(fb, AX, a, z);
    let ok_b = check(fb, BX, b, z);
    ok_a & ok_b
}

#[inline(always)]
pub(crate) fn sample_col(zero_based: usize, group: usize) -> usize {
    (((zero_based >> 4) + group) & 15) * 32
}
