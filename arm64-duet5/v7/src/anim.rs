// CREATEOS V7 kernel compositor: static chrome plus a 1:1 copy of the isolated EL0 canvas.
// Framebuffer: 1920x1080 XRGB8888, stride 1920 pixels. Every chrome store is opaque 0xffRRGGBB.
// No heap, no globals, no pointer tables, no SIMD/FP.
//
// Geometry (half-open ranges):
//   Title "CREATEOS V7": 5x7 glyphs, scale 16, cell 96, x 440..1480, ink y 324..436,
//        shadow (+4,+4) so the title occupies y 324..440.
//   Badges y 464..528, x 464+256*i .. +224, i = KMEM, FB/IO, W^X, SYSREG (mask bit i).
//        2 px border, lamp 24x24 at (+16,+20) with 2 px rim, label scale 4 at (+56,+18).
//   Window x 438..1482, y 560..866, 2 px border, title bar y 562..590, separator 590..592,
//        panel 592..864, drop shadow offset (+8,+8), 1 px bezel ring around the viewport.
//   Viewport x X..X+1024, y Y..Y+256 (X=448, Y=600): only present() writes there after chrome.

pub const W: usize = 1920;
pub const H: usize = 1080;
pub const CW: usize = 1024;
pub const CH: usize = 256;
pub const X: usize = 448;
pub const Y: usize = 600;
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
pub(crate) const DROP: u32 = 0xff01_0507;
pub(crate) const BEZEL: u32 = 0xff1b_4656;
pub(crate) const VOID: u32 = 0xff00_0000;
pub(crate) const TITLE_TXT: u32 = 0xffb8_dce6;
pub(crate) const SUB_TXT: u32 = 0xff5c_8a98;
pub(crate) const DOT_C: [u32; 3] = [MINT, FRAME_C, BEZEL];

// Badge palette: [off, on].
pub(crate) const B_BORDER: [u32; 2] = [0xff23_323a, 0xff1f_9a5c];
pub(crate) const B_FILL: [u32; 2] = [0xff0a_161c, 0xff08_2618];
pub(crate) const B_RIM: [u32; 2] = [0xff3a_4a52, 0xff7d_ffb4];
pub(crate) const B_LAMP: [u32; 2] = [0xff1a_262c, 0xff2e_e87a];
pub(crate) const B_TEXT: [u32; 2] = [0xff5c_6c74, 0xffe8_fff0];

// Title.
pub(crate) const TITLE: &[u8] = b"CREATEOS V7";
pub(crate) const TX: usize = 440;
pub(crate) const TY: usize = 324;
pub(crate) const TS: usize = 16;
pub(crate) const SH: usize = 4;
pub(crate) const TX1: usize = TX + TITLE.len() * 6 * TS - TS + SH;
pub(crate) const TY1: usize = TY + 7 * TS + SH;

// Badges.
#[cfg(test)]
pub(crate) const LABELS: [&[u8]; 4] = [b"KMEM", b"FB/IO", b"W^X", b"SYSREG"];
pub(crate) const BX0: usize = 464;
pub(crate) const BSTEP: usize = 256;
pub(crate) const BW: usize = 224;
pub(crate) const BY0: usize = 464;
pub(crate) const BY1: usize = 528;
pub(crate) const BX1: usize = BX0 + 3 * BSTEP + BW;
pub(crate) const LAMP_X: usize = 16;
pub(crate) const LAMP_Y: usize = 20;
pub(crate) const LAMP: usize = 24;
pub(crate) const LBL_X: usize = 56;
pub(crate) const LBL_Y: usize = 18;

// Window.
pub(crate) const WX0: usize = 438;
pub(crate) const WX1: usize = 1482;
pub(crate) const WY0: usize = 560;
pub(crate) const WY1: usize = 866;
pub(crate) const DROP_D: usize = 8;
pub(crate) const BAR_Y1: usize = 590;
pub(crate) const SEP_Y1: usize = 592;
pub(crate) const WIN_TXT: &[u8] = b"EL0 CANVAS";
pub(crate) const WIN_SUB: &[u8] = b"1024X256 USER";
pub(crate) const WT_X: usize = 508;
pub(crate) const WT_Y: usize = 569;
pub(crate) const WS_X: usize = WX1 - 2 - 12 - (WIN_SUB.len() * 12 - 2);
pub(crate) const DOT_X: usize = 452;
pub(crate) const DOT_Y: usize = 571;

const _: () = assert!(
    TX1 == 1484
        && TY1 == 440
        && TY >= 320
        && BY0 >= TY1
        && BY1 <= WY0
        && BX1 <= W
        && WY0 >= 560
        && WX0 + 10 == X
        && X + CW + 10 == WX1
        && Y + CH + 10 == WY1
        && SEP_Y1 + 8 == Y
        && WX1 + DROP_D <= W
        && WY1 + DROP_D <= H
        && (X * 4) % 8 == 0
);

pub(crate) const fn glyph(c: u8) -> [u8; 7] {
    match c {
        b'A' => [14, 17, 17, 31, 17, 17, 17],
        b'B' => [30, 17, 17, 30, 17, 17, 30],
        b'C' => [14, 17, 16, 16, 16, 17, 14],
        b'E' => [31, 16, 16, 30, 16, 16, 31],
        b'F' => [31, 16, 16, 30, 16, 16, 16],
        b'G' => [14, 17, 16, 23, 17, 17, 15],
        b'I' => [14, 4, 4, 4, 4, 4, 14],
        b'K' => [17, 18, 20, 24, 20, 18, 17],
        b'L' => [16, 16, 16, 16, 16, 16, 31],
        b'M' => [17, 27, 21, 21, 17, 17, 17],
        b'N' => [17, 17, 25, 21, 19, 17, 17],
        b'O' => [14, 17, 17, 17, 17, 17, 14],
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
        b'0' => [14, 17, 19, 21, 25, 17, 14],
        b'1' => [4, 12, 4, 4, 4, 4, 14],
        b'2' => [14, 17, 1, 2, 4, 8, 31],
        b'4' => [2, 6, 10, 18, 31, 2, 2],
        b'5' => [31, 16, 30, 1, 1, 17, 14],
        b'6' => [6, 8, 16, 30, 17, 17, 14],
        b'7' => [31, 1, 2, 4, 8, 8, 8],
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
    // Keep the bytes inline. A static array of slices stores link-time pointers at base 0.
    const NAMES: [[u8; 6]; 4] = [*b"KMEM  ", *b"FB/IO ", *b"W^X   ", *b"SYSREG"];
    if text_hit(&NAMES[i], LBL_X, LBL_Y, 4, bx, by).is_some() {
        return Some(B_TEXT[on]);
    }
    Some(B_FILL[on])
}

#[inline(always)]
pub(crate) fn window_px(x: usize, y: usize) -> Option<u32> {
    if inside(x, y, X, X + CW, Y, Y + CH) {
        return Some(VOID);
    }
    if inside(x, y, X - 1, X + CW + 1, Y - 1, Y + CH + 1) {
        return Some(BEZEL);
    }
    if inside(x, y, WX0, WX1, WY0, WY1) {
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
            if text_hit(WIN_TXT, WT_X, WT_Y, 2, x, y).is_some() {
                return Some(TITLE_TXT);
            }
            if text_hit(WIN_SUB, WS_X, WT_Y, 2, x, y).is_some() {
                return Some(SUB_TXT);
            }
            return Some(BAR_C);
        }
        return Some(PANEL);
    }
    if inside(x, y, WX0 + DROP_D, WX1 + DROP_D, WY0 + DROP_D, WY1 + DROP_D) {
        return Some(DROP);
    }
    None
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

/// Reference chrome colour for any pixel (viewport reads as VOID).
pub(crate) fn px(x: usize, y: usize, mask: u32) -> u32 {
    if x >= W || y >= H {
        return 0;
    }
    if let Some(c) = window_px(x, y) {
        return c;
    }
    if let Some(c) = badge_px(x, y, mask & 0xf) {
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
unsafe fn detail(fb: *mut u32, y: usize, x0: usize, x1: usize, mask: u32) {
    let mut x = x0;
    while x < x1 {
        put(fb, x, y, px(x, y, mask));
        x += 1;
    }
}

/// Paint the full static chrome. mask bits 0..3 light KMEM, FB/IO, W^X, SYSREG green.
/// Viewport is cleared to opaque black. Writes exactly W*H pixels at fb.
pub unsafe fn chrome(fb: *mut u32, mask: u32) {
    if fb.is_null() || (fb as usize) & 3 != 0 {
        return;
    }
    let mask = mask & 0xf;
    let mut y = 0;
    while y < H {
        span(fb, y, 0, W, band(y));
        if y >= TY && y < TY1 {
            detail(fb, y, TX, TX1, mask);
        }
        if y >= BY0 && y < BY1 {
            detail(fb, y, BX0, BX1, mask);
        }
        if y >= WY0 && y < WY1 + DROP_D {
            if y >= Y && y < Y + CH {
                detail(fb, y, WX0, X, mask);
                span(fb, y, X, X + CW, VOID);
                detail(fb, y, X + CW, WX1 + DROP_D, mask);
            } else {
                detail(fb, y, WX0, WX1 + DROP_D, mask);
            }
        }
        y += 1;
    }
    barrier();
}

/// Copy the 1024x256 EL0 canvas 1:1 (forced opaque) into the viewport only, dsb sy,
/// Check a 64-pixel span in each of 16 rows. Rotate over the entire window
/// in 256 frames to bound the number of noncacheable bus reads per frame.
/// plus the bezel ring samples. False on null/misaligned pointers, frame >= 360 or mismatch.
pub unsafe fn present(fb: *mut u32, canvas: *const u32, frame: u64) -> bool {
    if fb.is_null()
        || canvas.is_null()
        || (fb as usize) & 7 != 0
        || (canvas as usize) & 7 != 0
        || frame >= FRAMES
    {
        return false;
    }
    let Some(fend) = (fb as usize).checked_add(W * H * 4) else {
        return false;
    };
    let Some(cend) = (canvas as usize).checked_add(CW * CH * 4) else {
        return false;
    };
    if (fb as usize) < cend && (canvas as usize) < fend {
        return false;
    }
    const O2: u64 = 0xff00_0000_ff00_0000;
    let mut r = 0;
    while r < CH {
        let d = fb.add((Y + r) * W + X) as *mut u64;
        let s = canvas.add(r * CW) as *const u64;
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
    barrier();
    let mut ok = true;
    let mut k = 0;
    while k < 16 {
        let r = (frame as usize & 15) + 16 * k;
        let d = fb.add((Y + r) * W + X);
        let s = canvas.add(r * CW);
        let offset = sample_col(frame as usize, k);
        let mut i = offset;
        while i < offset + 64 {
            ok &= d.add(i).read_volatile() == s.add(i).read_volatile() | OPAQUE;
            i += 1;
        }
        ok &= fb.add((Y + r) * W + X - 1).read_volatile() == BEZEL;
        ok &= fb.add((Y + r) * W + X + CW).read_volatile() == BEZEL;
        let c = X + 64 * k + (frame as usize & 63);
        ok &= fb.add((Y - 1) * W + c).read_volatile() == BEZEL;
        ok &= fb.add((Y + CH) * W + c).read_volatile() == BEZEL;
        k += 1;
    }
    ok
}
#[inline(always)]
pub(crate) fn sample_col(zero_based: usize, group: usize) -> usize {
    (((zero_based >> 4) + group) & 15) * 64
}
