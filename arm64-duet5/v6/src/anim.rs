// CREATEOS V6 OLED demo: title art plus 8 per-core lanes (6 silver, 2 gold).
// XRGB8888, 1920x1080, stride 7680. No heap, no globals, no tables of pointers.
//
// Reference geometry (all ranges half-open, y0..y1):
//   Bands: 0..216 DEEP, 216..240 TEAL, 240..264 EMERALD, 264..272 MINT, 272..280 DEEP,
//          280..880 WHITE, 880..888 DEEP, 888..896 MINT, 896..920 EMERALD, 920..944 TEAL, 944.. DEEP.
//   Title "CREATEOS V6": 5x7 glyphs, scale 16, cell 96, x 440..1480, y 344..456;
//          INK (0x061a17), "V6" V6INK (0x067a52), shadow SHADOW (+4,+4). Rule y 474..478 x 440..1480.
//   Lane s (0..7): rows 500+40s .. 540+40s. ly = y - lane top. Gold = slots 6,7.
//          ly 0..2 and 38..40, or x outside 210..1710: WHITE.
//          Badge x 210..258: digit s, 5x7 scale 4 at x 224..244, ly 6..34.
//          Channel x 274..1298, ly 6..34; guide ly 19..21.
//          Indicator 56x20 at ly 10..30, x = 278 + 8*tri((f+15s)%240), tri(t)=min(t,240-t).
//            ring r=min dist to edge: r<2 rim, r<5 body[phase], else core[phase].
//          Bar outline x 1328..1692, ly 10..30; bar x 1330..1690, ly 12..28.
//            offset o filled when o < f; colour by o/120 (3 phases); ly<15 highlight.
//          phase(f) = 0 for f==0 else (f-1)/120.
//          Offline lanes: dim grey, no indicator, empty bar, never change.
//   fill(slot,mask): n=popcount(mask), k=popcount(mask below slot);
//          rows k*1080/n .. (k+1)*1080/n, full width, colour fill_color(slot,mask)
//          = (mask<<16) | ((0x20+0x1c*slot)<<8) | 0x80.
pub const FB: usize = 0xfd61_7000;
pub const MOCK: usize = 0x4400_0000;
pub const BYTES: usize = 8_294_400;
pub const W: usize = 1920;
pub const H: usize = 1080;
pub const LAST: u32 = 360;
pub const SLOTS: usize = 8;
pub const GOLD: u32 = 0xc0;
const _: () = assert!(W * H * 4 == BYTES);

// Palette (0x00RRGGBB).
pub const DEEP: u32 = 0x0003_2b2e;
pub const TEAL: u32 = 0x0007_5e5a;
pub const EMERALD: u32 = 0x000a_8f5f;
pub const MINT: u32 = 0x0029_d39a;
pub const WHITE: u32 = 0x00ff_ffff;
pub const INK: u32 = 0x0006_1a17;
pub const V6INK: u32 = 0x0006_7a52;
pub const SHADOW: u32 = 0x00a6_e6cf;
pub const RULE: u32 = 0x000b_6e63;

// Title layout.
pub const S: usize = 16;
pub const TX: usize = 440; // 11 cells * 96 - 16 = 1040 wide, centred
pub const TY: usize = 344;
pub const SH: usize = 4;
pub const TX1: usize = TX + 66 * S - S + SH;
pub const TY1: usize = TY + 7 * S + SH;
pub const RULE_Y0: usize = 474;
pub const RULE_Y1: usize = 478;

// Lane layout.
pub const LANE_Y0: usize = 500;
pub const LANE_H: usize = 40;
pub const LANE_Y1: usize = LANE_Y0 + SLOTS * LANE_H; // 820
pub const PX0: usize = 210;
pub const PX1: usize = 1710;
pub const BADGE_X1: usize = 258;
pub const DIG_X0: usize = 224;
pub const DIG_S: usize = 4;
pub const CH_X0: usize = 274;
pub const CH_X1: usize = 1298;
pub const IW: usize = 56;
pub const IH: usize = 20;
pub const IY: usize = 10;
pub const IX0: usize = 278;
pub const STEP_PX: usize = 8;
pub const OUT_X0: usize = 1328;
pub const OUT_X1: usize = 1692;
pub const BAR_X0: usize = 1330;
pub const BAR_X1: usize = 1690;
const _: () = assert!(
    LANE_Y1 == 820
        && TY1 == 460
        && TX1 == 1484
        && BAR_X1 - BAR_X0 == LAST as usize
        && IX0 + STEP_PX * 120 + IW + 4 == CH_X1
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
pub const DIGITS: [[u8; 7]; 8] = [
    [14, 17, 19, 21, 25, 17, 14],
    [4, 12, 4, 4, 4, 4, 14],
    [14, 17, 1, 2, 4, 8, 31],
    [31, 2, 4, 2, 1, 17, 14],
    [2, 6, 10, 18, 31, 2, 2],
    [31, 16, 30, 1, 1, 17, 14],
    [6, 8, 16, 30, 17, 17, 14],
    [31, 1, 2, 4, 8, 8, 8],
];
pub const TEXT: [[u8; 7]; 11] = [C, R, E, A, T, E, O, SS, SP, V, DIGITS[6]];

#[inline(always)]
fn min(a: usize, b: usize) -> usize {
    if a < b {
        a
    } else {
        b
    }
}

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
        return Some(if ch >= 9 { V6INK } else { INK });
    }
    if x >= SH && y >= SH && glyph(x - SH, y - SH).is_some() {
        return Some(SHADOW);
    }
    None
}

#[inline(always)]
pub fn band(y: usize) -> u32 {
    match y {
        0..=215 => DEEP,
        216..=239 => TEAL,
        240..=263 => EMERALD,
        264..=271 => MINT,
        272..=279 => DEEP,
        280..=879 => WHITE,
        880..=887 => DEEP,
        888..=895 => MINT,
        896..=919 => EMERALD,
        920..=943 => TEAL,
        _ => DEEP,
    }
}

// Lane palettes. k: 0 silver online, 1 gold online, 2 offline.
#[inline(always)]
pub fn kind(slot: usize, mask: u32) -> usize {
    if (mask >> slot) & 1 == 0 {
        2
    } else if (GOLD >> slot) & 1 != 0 {
        1
    } else {
        0
    }
}
#[inline(always)]
pub fn panel(k: usize) -> u32 {
    match k {
        0 => 0x00e4_f1ee,
        1 => 0x00fb_f0d8,
        _ => 0x00d5_d9d9,
    }
}
#[inline(always)]
pub fn badge(k: usize) -> u32 {
    match k {
        0 => 0x0007_5e5a,
        1 => 0x00d0_8a10,
        _ => 0x00a9_b1b0,
    }
}
#[inline(always)]
pub fn digit_c(k: usize) -> u32 {
    match k {
        0 => 0x00ff_ffff,
        1 => 0x002a_1600,
        _ => 0x00e9_ecec,
    }
}
#[inline(always)]
pub fn chan(k: usize, ly: usize) -> u32 {
    let guide = ly == 19 || ly == 20;
    match (k, guide) {
        (0, false) => 0x0006_2420,
        (0, true) => 0x000f_4a40,
        (1, false) => 0x0024_1400,
        (1, true) => 0x004a_3008,
        _ => 0x009b_a3a2,
    }
}
#[inline(always)]
pub fn outline(k: usize) -> u32 {
    match k {
        0 => 0x000b_4a44,
        1 => 0x005a_3800,
        _ => 0x008f_9796,
    }
}
#[inline(always)]
pub fn groove(k: usize) -> u32 {
    match k {
        0 => 0x00c4_d8d4,
        1 => 0x00ee_dcb8,
        _ => 0x00c6_cbcb,
    }
}
/// Bar fill colour for online kind k (0/1), phase p (0..2), highlight row.
#[inline(always)]
pub fn bar_c(k: usize, p: usize, hi: bool) -> u32 {
    match (k, p, hi) {
        (0, 0, false) => 0x000a_8f7f,
        (0, 0, true) => 0x002b_d9c0,
        (0, 1, false) => 0x002f_b3a6,
        (0, 1, true) => 0x006f_e0d6,
        (0, _, false) => 0x008f_a9ad,
        (0, _, true) => 0x00c8_dadc,
        (_, 0, false) => 0x00b8_6a00,
        (_, 0, true) => 0x00f0_a030,
        (_, 1, false) => 0x00d8_8a00,
        (_, 1, true) => 0x00ff_bf40,
        (_, _, false) => 0x00f0_aa20,
        (_, _, true) => 0x00ff_d870,
    }
}
/// Indicator ring colour: ring 0 rim, 1 body, 2 core.
#[inline(always)]
pub fn ind_c(k: usize, p: usize, ring: usize) -> u32 {
    match (k, ring, p) {
        (0, 0, _) => 0x00f0_fffc,
        (0, 1, 0) => 0x0019_c9b0,
        (0, 1, 1) => 0x007f_d8d0,
        (0, 1, _) => 0x00b9_c9cc,
        (0, _, 0) => 0x009f_f5e6,
        (0, _, 1) => 0x00e0_f7f4,
        (0, _, _) => 0x00f4_f8f9,
        (_, 0, _) => 0x00ff_f4d0,
        (_, 1, 0) => 0x00e0_8a00,
        (_, 1, 1) => 0x00f0_a818,
        (_, 1, _) => 0x00ff_c840,
        (_, _, 0) => 0x00ff_cf70,
        (_, _, 1) => 0x00ff_e09a,
        (_, _, _) => 0x00ff_f0c8,
    }
}

#[inline(always)]
pub fn phase(frame: u32) -> usize {
    let f = if frame > LAST { LAST } else { frame };
    if f == 0 {
        0
    } else {
        (f as usize - 1) / 120
    }
}

/// Indicator left edge for a slot: triangle wave, 8 px/frame, slot offset 15 frames.
#[inline(always)]
pub fn ind_x(frame: u32, slot: usize) -> usize {
    let f = if frame > LAST { LAST } else { frame } as usize;
    let t = (f + 15 * (slot & 7)) % 240;
    let t = if t > 120 { 240 - t } else { t };
    IX0 + STEP_PX * t
}

#[inline(always)]
fn ind_px(k: usize, p: usize, lx: usize, ly: usize) -> u32 {
    let r = min(min(lx, IW - 1 - lx), min(ly, IH - 1 - ly));
    ind_c(
        k,
        p,
        if r < 2 {
            0
        } else if r < 5 {
            1
        } else {
            2
        },
    )
}

#[inline(always)]
pub fn lane_top(slot: usize) -> usize {
    LANE_Y0 + LANE_H * slot
}

/// Lane pixel: slot s, absolute x, lane row ly (0..40), frame f, palette kind k.
#[inline(always)]
fn lane_px(s: usize, x: usize, ly: usize, f: u32, k: usize) -> u32 {
    if ly < 2 || ly >= 38 || x < PX0 || x >= PX1 {
        return WHITE;
    }
    if x < BADGE_X1 {
        if (6..34).contains(&ly) && (DIG_X0..DIG_X0 + 5 * DIG_S).contains(&x) {
            let (cx, cy) = ((x - DIG_X0) / DIG_S, (ly - 6) / DIG_S);
            if DIGITS[s & 7][cy] & (16 >> cx) != 0 {
                return digit_c(k);
            }
        }
        return badge(k);
    }
    if (CH_X0..CH_X1).contains(&x) && (6..34).contains(&ly) {
        if k < 2 {
            let ix = ind_x(f, s);
            if (ix..ix + IW).contains(&x) && (IY..IY + IH).contains(&ly) {
                return ind_px(k, phase(f), x - ix, ly - IY);
            }
        }
        return chan(k, ly);
    }
    if (OUT_X0..OUT_X1).contains(&x) && (10..30).contains(&ly) {
        if (BAR_X0..BAR_X1).contains(&x) && (12..28).contains(&ly) {
            let o = x - BAR_X0;
            return if k < 2 && o < f as usize {
                bar_c(k, o / 120, ly < 15)
            } else {
                groove(k)
            };
        }
        return outline(k);
    }
    panel(k)
}

#[inline(always)]
pub fn mask_ok(mask: u32) -> bool {
    mask & 1 == 1 && mask <= 0xff
}

#[inline(always)]
pub fn slot_ok(slot: usize, mask: u32) -> bool {
    mask_ok(mask) && slot < SLOTS && (mask >> slot) & 1 == 1
}

/// Exact reference colour for any frame 0..=360 (later frames clamp to 360).
pub fn pixel(x: usize, y: usize, frame: u32, mask: u32) -> u32 {
    if x >= W || y >= H {
        return 0;
    }
    let f = if frame > LAST { LAST } else { frame };
    if (LANE_Y0..LANE_Y1).contains(&y) {
        let s = (y - LANE_Y0) / LANE_H;
        return lane_px(s, x, y - lane_top(s), f, kind(s, mask));
    }
    if (TY..TY1).contains(&y) && (TX..TX1).contains(&x) {
        if let Some(c) = text(x, y) {
            return c;
        }
    }
    if (RULE_Y0..RULE_Y1).contains(&y) && (TX..TX + 1040).contains(&x) {
        return RULE;
    }
    band(y)
}

/// Fill colour: mask in red, slot in green.
#[inline(always)]
pub fn fill_color(slot: usize, mask: u32) -> u32 {
    ((mask & 0xff) << 16) | ((0x20 + 0x1c * (slot as u32 & 7)) << 8) | 0x80
}

/// Fill band rows for an active slot: equal split of 1080 rows by rank among set bits.
#[inline(always)]
pub fn fill_rows(slot: usize, mask: u32) -> (usize, usize) {
    let n = (mask & 0xff).count_ones() as usize;
    let k = (mask & ((1u32 << (slot & 7)) - 1)).count_ones() as usize;
    if n == 0 {
        return (0, 0);
    }
    (k * H / n, (k + 1) * H / n)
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

#[inline(always)]
unsafe fn span(addr: usize, y: usize, x0: usize, x1: usize, c: u32) {
    let mut p = (addr as *mut u32).wrapping_add(y * W + x0);
    let end = (addr as *mut u32).wrapping_add(y * W + x1);
    while p < end {
        p.write_volatile(c);
        p = p.wrapping_add(1);
    }
}

/// Readback of rect x0..x1, lane rows ly0..ly1 against the reference.
unsafe fn check_lane(
    addr: usize,
    s: usize,
    x0: usize,
    x1: usize,
    ly0: usize,
    ly1: usize,
    f: u32,
    k: usize,
) -> bool {
    let top = lane_top(s);
    let mut ok = true;
    let mut ly = ly0;
    while ly < ly1 {
        let mut x = x0;
        while x < x1 {
            ok &= get(addr, x, top + ly) == lane_px(s, x, ly, f, k);
            x += 1;
        }
        ly += 1;
    }
    ok
}

/// Full frame 0 into FB or MOCK; offline lanes dim. False on bad address/mask or readback.
pub unsafe fn paint(addr: usize, mask: u32) -> bool {
    if !allowed(addr) || !mask_ok(mask) {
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
            span(addr, y, TX, TX + 1040, RULE);
        }
        if (LANE_Y0..LANE_Y1).contains(&y) {
            let s = (y - LANE_Y0) / LANE_H;
            let (ly, k) = (y - lane_top(s), kind(s, mask));
            let mut x = PX0;
            while x < PX1 {
                put(addr, x, y, lane_px(s, x, ly, 0, k));
                x += 1;
            }
        }
        y += 1;
    }
    barrier();
    let mut ok = true;
    let pts = [
        (0, 0),
        (W - 1, H - 1),
        (960, 230),
        (TX + 2, TY + 2 * S),
        (TX + 6, TY + 6),
        (TX, RULE_Y0),
    ];
    let mut i = 0;
    while i < pts.len() {
        let (x, y) = pts[i];
        ok &= get(addr, x, y) == pixel(x, y, 0, mask);
        i += 1;
    }
    let mut s = 0;
    while s < SLOTS {
        let k = kind(s, mask);
        let ix = ind_x(0, s);
        ok &= check_lane(addr, s, PX0, PX0 + 2, 0, 40, 0, k);
        ok &= check_lane(addr, s, ix, ix + IW, IY, IY + IH, 0, k);
        ok &= check_lane(addr, s, DIG_X0, DIG_X0 + 20, 20, 21, 0, k);
        ok &= check_lane(addr, s, OUT_X0, OUT_X0 + 4, 10, 30, 0, k);
        ok &= check_lane(addr, s, PX1 - 1, PX1 + 1, 2, 38, 0, k);
        s += 1;
    }
    ok
}

/// Frame 1..=360 for one online slot: erase the trailing strip of the old indicator,
/// redraw the indicator, fill 1 bar column; then dsb sy and read back the dirty rect.
/// Writes only inside this slot's lane rows.
pub unsafe fn step(addr: usize, frame: u32, slot: usize, mask: u32) -> bool {
    if !allowed(addr) || !slot_ok(slot, mask) || frame == 0 || frame > LAST {
        return false;
    }
    let k = kind(slot, mask);
    let top = lane_top(slot);
    let p = phase(frame);
    let (old, new) = (ind_x(frame - 1, slot), ind_x(frame, slot));
    let (e0, e1) = if new > old {
        (old, min(old + IW, new))
    } else if new + IW > old {
        (new + IW, old + IW)
    } else {
        (old, old + IW)
    };
    let mut ly = IY;
    while ly < IY + IH {
        if e1 > e0 {
            span(addr, top + ly, e0, e1, chan(k, ly));
        }
        let mut lx = 0;
        while lx < IW {
            put(addr, new + lx, top + ly, ind_px(k, p, lx, ly - IY));
            lx += 1;
        }
        ly += 1;
    }
    let bx = BAR_X0 + frame as usize - 1;
    let mut ly = 12;
    while ly < 28 {
        put(
            addr,
            bx,
            top + ly,
            bar_c(k, (frame as usize - 1) / 120, ly < 15),
        );
        ly += 1;
    }
    barrier();
    let lo = if old < new { old } else { new };
    let hi = if old < new { new } else { old } + IW;
    check_lane(addr, slot, lo, hi, IY, IY + IH, frame, k)
        & check_lane(addr, slot, bx, bx + 1, 12, 28, frame, k)
}

/// Timed fill: writes only this active slot's disjoint full-width band, then dsb sy.
/// No readback here.
pub unsafe fn fill(addr: usize, slot: usize, mask: u32) -> bool {
    if !allowed(addr) || !slot_ok(slot, mask) {
        return false;
    }
    let (y0, y1) = fill_rows(slot, mask);
    let c = fill_color(slot, mask);
    let mut p = (addr as *mut u32).wrapping_add(y0 * W);
    let end = (addr as *mut u32).wrapping_add(y1 * W);
    while p < end {
        p.write_volatile(c);
        p = p.wrapping_add(1);
    }
    barrier();
    true
}

/// CPU0 after the timed window: every pixel must hold its owner's fill colour for this mask.
pub unsafe fn verify_fill(addr: usize, mask: u32) -> bool {
    if !allowed(addr) || !mask_ok(mask) {
        return false;
    }
    barrier();
    let mut ok = true;
    let mut s = 0;
    while s < SLOTS {
        if (mask >> s) & 1 == 1 {
            let (y0, y1) = fill_rows(s, mask);
            let c = fill_color(s, mask);
            let mut p = (addr as *const u32).wrapping_add(y0 * W);
            let end = (addr as *const u32).wrapping_add(y1 * W);
            while p < end {
                ok &= p.read_volatile() == c;
                p = p.wrapping_add(1);
            }
        }
        s += 1;
    }
    ok
}
