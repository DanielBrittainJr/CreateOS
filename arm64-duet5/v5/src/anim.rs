// CREATEOS V5 OLED demo: static title art plus a bouncing box and a progress bar.
// XRGB8888, 1920x1080, stride 7680. No heap. All moving pixels sit in rows 536..744.
pub const FB: usize = 0xfd61_7000;
pub const MOCK: usize = 0x4400_0000;
pub const BYTES: usize = 8_294_400;
pub const W: usize = 1920;
pub const H: usize = 1080;
pub const LAST: u32 = 360;
const _: () = assert!(W * H * 4 == BYTES);

// Palette (0x00RRGGBB).
pub const DEEP: u32 = 0x0003_2b2e; // deep teal
pub const TEAL: u32 = 0x0007_5e5a;
pub const EMERALD: u32 = 0x000a_8f5f;
pub const MINT: u32 = 0x0029_d39a;
pub const WHITE: u32 = 0x00ff_ffff;
pub const INK: u32 = 0x0006_1a17;
pub const V5INK: u32 = 0x0006_7a52;
pub const SHADOW: u32 = 0x00a6_e6cf;
pub const RULE: u32 = 0x000b_6e63;
pub const CHANNEL: u32 = 0x0006_2420;
pub const GUIDE: u32 = 0x000f_4a40;
pub const GROOVE: u32 = 0x00d3_e9e3;
pub const FILL_HI: u32 = 0x002b_d99a;
pub const FILL: u32 = 0x000a_8f5f;

// Layout.
pub const WHITE_Y0: usize = 240;
pub const WHITE_Y1: usize = 840;
pub const S: usize = 20; // glyph pixel scale
pub const TX: usize = 310; // 11 cells * 6 * 20 - 20 = 1300 wide, centred
pub const TY: usize = 300;
pub const SH: usize = 8; // shadow offset
pub const TX1: usize = TX + 66 * S - S + SH;
pub const TY1: usize = TY + 7 * S + SH;
pub const RULE_Y0: usize = 488;
pub const RULE_Y1: usize = 492;
pub const CH_X0: usize = 232;
pub const CH_X1: usize = 1688;
pub const CH_Y0: usize = 536;
pub const CH_Y1: usize = 648;
pub const GUIDE_Y0: usize = 590;
pub const GUIDE_Y1: usize = 594;
pub const BOX: usize = 96;
pub const BOX_Y: usize = 544;
pub const BOX_X0: usize = 240;
pub const TRAVEL: usize = 1344; // box x runs 240..=1584
pub const BAR_X0: usize = 240;
pub const BAR_X1: usize = 1680; // 1440 px = 4 px per frame
pub const BAR_Y0: usize = 704;
pub const BAR_Y1: usize = 728;
pub const TICK_Y0: usize = 736;
pub const TICK_Y1: usize = 744;
pub const DIRTY_Y0: usize = BOX_Y;
const _: () = assert!(
    WHITE_Y0 == 240 && WHITE_Y1 == 840 && DIRTY_Y0 > 400 && BAR_X1 - BAR_X0 == 4 * LAST as usize
);

// 5x7 glyphs, bit 4 = left column.
const C: [u8; 7] = [14, 17, 16, 16, 16, 17, 14];
const R: [u8; 7] = [30, 17, 17, 30, 20, 18, 17];
const E: [u8; 7] = [31, 16, 16, 30, 16, 16, 31];
const A: [u8; 7] = [14, 17, 17, 31, 17, 17, 17];
const T: [u8; 7] = [31, 4, 4, 4, 4, 4, 4];
const O: [u8; 7] = [14, 17, 17, 17, 17, 17, 14];
const SS: [u8; 7] = [15, 16, 16, 14, 1, 1, 30];
const SP: [u8; 7] = [0; 7];
const V: [u8; 7] = [17, 17, 17, 17, 17, 10, 4];
const FIVE: [u8; 7] = [31, 16, 30, 1, 1, 17, 14];
pub const TEXT: [[u8; 7]; 11] = [C, R, E, A, T, E, O, SS, SP, V, FIVE];

#[inline(always)]
fn glyph(x: usize, y: usize) -> Option<usize> {
    if x < TX || y < TY {
        return None;
    }
    let (cx, cy) = ((x - TX) / S, (y - TY) / S);
    if cy >= 7 || cx >= 66 || cx % 6 == 5 {
        return None;
    }
    let ch = cx / 6;
    if TEXT[ch][cy] & (16 >> (cx % 6)) != 0 {
        Some(ch)
    } else {
        None
    }
}

#[inline(always)]
fn text(x: usize, y: usize) -> Option<u32> {
    if let Some(ch) = glyph(x, y) {
        return Some(if ch >= 9 { V5INK } else { INK });
    }
    if x >= SH && y >= SH && glyph(x - SH, y - SH).is_some() {
        return Some(SHADOW);
    }
    None
}

#[inline(always)]
pub fn band(y: usize) -> u32 {
    match y {
        0..=175 => DEEP,
        176..=199 => TEAL,
        200..=223 => EMERALD,
        224..=231 => MINT,
        232..=239 => DEEP,
        240..=839 => WHITE,
        840..=847 => DEEP,
        848..=855 => MINT,
        856..=879 => EMERALD,
        880..=903 => TEAL,
        _ => DEEP,
    }
}

#[inline(always)]
fn chan(y: usize) -> u32 {
    if (GUIDE_Y0..GUIDE_Y1).contains(&y) {
        GUIDE
    } else {
        CHANNEL
    }
}

#[inline(always)]
fn fill(y: usize) -> u32 {
    if y < BAR_Y0 + 4 {
        FILL_HI
    } else {
        FILL
    }
}

#[inline(always)]
fn tick(x: usize) -> bool {
    x + 2 >= BAR_X0 && (x + 2 - BAR_X0) % 360 < 4 && x < BAR_X1 + 2
}

/// Concentric glow: bright rim, saturated body, white core.
#[inline(always)]
pub fn box_px(lx: usize, ly: usize) -> u32 {
    let r = min(min(lx, BOX - 1 - lx), min(ly, BOX - 1 - ly));
    match r {
        0..=2 => 0x00d9_fff0,
        3..=9 => 0x0019_e3a0,
        10..=29 => 0x003f_f0b4,
        30..=39 => 0x009d_fbd6,
        _ => WHITE,
    }
}

#[inline(always)]
fn min(a: usize, b: usize) -> usize {
    if a < b {
        a
    } else {
        b
    }
}

/// Left edge of the box: triangle wave, 120 frames per leg, bounces at 120 and 240.
#[inline(always)]
pub fn box_x(frame: u32) -> usize {
    let f = if frame > LAST { LAST } else { frame } as usize;
    let t = f % 240;
    let t = if t > 120 { 240 - t } else { t };
    BOX_X0 + TRAVEL * t / 120
}

/// Exact reference colour for any frame 0..=360 (later frames clamp to 360).
pub fn pixel(x: usize, y: usize, frame: u32) -> u32 {
    if x >= W || y >= H {
        return 0;
    }
    let f = if frame > LAST { LAST } else { frame };
    if (TY..TY1).contains(&y) && (TX..TX1).contains(&x) {
        if let Some(c) = text(x, y) {
            return c;
        }
    }
    if (RULE_Y0..RULE_Y1).contains(&y) && (TX..TX + 1300).contains(&x) {
        return RULE;
    }
    if (CH_Y0..CH_Y1).contains(&y) && (CH_X0..CH_X1).contains(&x) {
        let bx = box_x(f);
        if (BOX_Y..BOX_Y + BOX).contains(&y) && (bx..bx + BOX).contains(&x) {
            return box_px(x - bx, y - BOX_Y);
        }
        return chan(y);
    }
    if (BAR_Y0..BAR_Y1).contains(&y) && (BAR_X0..BAR_X1).contains(&x) {
        return if x < BAR_X0 + 4 * f as usize {
            fill(y)
        } else {
            GROOVE
        };
    }
    if (TICK_Y0..TICK_Y1).contains(&y) && tick(x) {
        return INK;
    }
    band(y)
}

#[inline(always)]
fn allowed(addr: usize) -> bool {
    addr == FB || addr == MOCK || host::ok(addr)
}

#[cfg(test)]
pub mod host {
    std::thread_local! { pub static BASE: core::cell::Cell<usize> = core::cell::Cell::new(0); }
    pub fn ok(a: usize) -> bool {
        a != 0 && a % 4 == 0 && BASE.with(|b| b.get() == a)
    }
}
#[cfg(not(test))]
mod host {
    #[inline(always)]
    pub fn ok(_: usize) -> bool {
        false
    }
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
unsafe fn put(addr: usize, x: usize, y: usize, c: u32) {
    (addr as *mut u32).wrapping_add(y * W + x).write_volatile(c);
}

#[inline(always)]
unsafe fn get(addr: usize, x: usize, y: usize) -> u32 {
    (addr as *const u32).wrapping_add(y * W + x).read_volatile()
}

/// One colour across x0..x1 of row y (caller keeps bounds inside 1920x1080).
#[inline(always)]
unsafe fn span(addr: usize, y: usize, x0: usize, x1: usize, c: u32) {
    let mut p = (addr as *mut u32).wrapping_add(y * W + x0);
    let end = (addr as *mut u32).wrapping_add(y * W + x1);
    while p < end {
        p.write_volatile(c);
        p = p.wrapping_add(1);
    }
}

unsafe fn draw_box(addr: usize, bx: usize) {
    let mut ly = 0;
    while ly < BOX {
        let mut lx = 0;
        while lx < BOX {
            put(addr, bx + lx, BOX_Y + ly, box_px(lx, ly));
            lx += 1;
        }
        ly += 1;
    }
}

unsafe fn checked(addr: usize, frame: u32, pts: &[(usize, usize)]) -> bool {
    let mut ok = true;
    for &(x, y) in pts {
        ok &= get(addr, x, y) == pixel(x, y, frame);
    }
    ok
}

/// Full frame 0 into FB or MOCK. Returns false on a bad address or failed readback.
pub unsafe fn paint(addr: usize) -> bool {
    if !allowed(addr) {
        return false;
    }
    let mut y = 0;
    while y < H {
        span(addr, y, 0, W, band(y));
        if (TY..TY1).contains(&y) {
            let mut x = TX;
            while x < TX1 {
                if let Some(c) = text(x, y) {
                    put(addr, x, y, c);
                }
                x += 1;
            }
        }
        if (RULE_Y0..RULE_Y1).contains(&y) {
            span(addr, y, TX, TX + 1300, RULE);
        }
        if (CH_Y0..CH_Y1).contains(&y) {
            span(addr, y, CH_X0, CH_X1, chan(y));
        }
        if (BAR_Y0..BAR_Y1).contains(&y) {
            span(addr, y, BAR_X0, BAR_X1, GROOVE);
        }
        if (TICK_Y0..TICK_Y1).contains(&y) {
            let mut k = 0;
            while k <= 4 {
                let x = BAR_X0 + 360 * k;
                span(addr, y, x - 2, x + 2, INK);
                k += 1;
            }
        }
        y += 1;
    }
    draw_box(addr, box_x(0));
    barrier();
    checked(
        addr,
        0,
        &[
            (0, 0),
            (W - 1, H - 1),
            (960, 230),
            (TX + 2, TY + 2 * S),
            (TX + 8, TY + 8),
            (960, GUIDE_Y0),
            (box_x(0) + 48, BOX_Y + 48),
            (BAR_X0, BAR_Y0),
            (BAR_X1 - 1, BAR_Y1 - 1),
            (BAR_X1, TICK_Y0),
        ],
    )
}

/// Frame 1..=360: erase the part of the old box the new one does not cover,
/// redraw the box, extend the bar by 4 px. Returns false on bad input or readback.
pub unsafe fn step(addr: usize, frame: u32) -> bool {
    if !allowed(addr) || frame == 0 || frame > LAST {
        return false;
    }
    let (old, new) = (box_x(frame - 1), box_x(frame));
    let (e0, e1) = if new > old {
        (old, min(old + BOX, new))
    } else {
        (if new + BOX > old { new + BOX } else { old }, old + BOX)
    };
    let mut y = BOX_Y;
    while y < BOX_Y + BOX {
        span(addr, y, e0, e1, chan(y));
        y += 1;
    }
    draw_box(addr, new);
    let x0 = BAR_X0 + 4 * (frame as usize - 1);
    let mut y = BAR_Y0;
    while y < BAR_Y1 {
        span(addr, y, x0, x0 + 4, fill(y));
        y += 1;
    }
    barrier();
    checked(
        addr,
        frame,
        &[
            (new, BOX_Y),
            (new + BOX - 1, BOX_Y + BOX - 1),
            (new + 48, BOX_Y + 48),
            (if new > old { old } else { old + BOX - 1 }, BOX_Y + 48),
            (x0 + 3, BAR_Y1 - 1),
        ],
    )
}
