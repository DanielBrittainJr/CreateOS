//! CreateOS Step 16 — Honest 1x Bare-Metal Swiss Drafting-Table Studio (`#![forbid(unsafe_code)]`).
//!
//! Zero `unsafe`, zero floats, zero SIMD, zero heap allocation, stack frames <= 4,096 B.
//! Renders verbatim `CFNT_12X26_PAYLOAD` at native `1x` + `2:3` linear-light mini-glyphs (`8x17`)
//! band-by-band (`40` rows at a time) through `ConsoleMemory.band` directly into PAT1=WC GOP.
//!
//! Implements locked Phase 1A Board 03A (`D1 Workstation Dark`), Board 03B (`D1 Vellum Paper`,
//! OLED-safe APL <= 55%, BoW `k=208` stem shaping), Board 03C (`D2 3D Hybrid Studio`: `1/2` Editor
//! + `1/2` live pure-integer ray-shaded Black Hole & Planet 3D Viewport + user-invoked `Super+S`
//! Floating AI Clerk Scratchpad in machined double-hairline bezel), `Super+F` Direct Fullscreen,
//! and `Super+Shift+Esc` Kernel Trusted-Path X-Ray & Capability Audit Overlay backed by
//! Verus-proved `ui_view_proj` and `aux_ps2`.
#![forbid(unsafe_code)]

use crate::console_font::{CELL_H, CELL_W, CFNT_12X26_PAYLOAD};
use aux_ps2::AuxState;
use cfnt_cov::{blend_ch, fill_ramp, pack_rgb};
use kernel_hal::{
    cpu::{log_dec, log_str, pause_spin, rdtsc_serialized, store_fence},
    paging::kstack_high_water,
    types::{ConsoleMemory, KernelRuntime},
};
use ui_view_proj::{
    AuditKind, BootPolicyToken, CapTable, DeskId, Rect, ViewPlan, BOOT_POLICY_MAGIC,
    BOT_BAR_H, CAP_DIRECT_SCANOUT, CAP_FRAMELESS, CAP_GLOBAL_HOTKEY,
    CAP_PIXEL_CAPTURE, CAP_SESSION_PERSIST, CAP_WINDOW_GEOMETRY, TOP_BAR_H,
};

const MINI_W: usize = 8;
const MINI_H: usize = 17;

// Pure-integer 64-entry exp(-x^2) LUT scaled to 0..256 for x in [0.0, 3.0) (zero floats!).
const EXP_LUT: [u16; 64] = [
    256, 255, 254, 251, 247, 242, 236, 230, 222, 214, 205, 196, 186, 176, 166, 155,
    145, 134, 124, 114, 104,  95,  86,  77,  69,  62,  55,  48,  42,  37,  32,  28,
     24,  20,  17,  15,  12,  10,   9,   7,   6,   5,   4,   3,   3,   2,   2,   1,
      1,   1,   1,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
];

// Quarter-wave sine LUT (0..64 -> 0..256) for pure-integer swirl/banding/oscilloscope.
const SIN_Q: [i16; 65] = [
      0,   6,  13,  19,  25,  31,  38,  44,  50,  56,  62,  68,  74,  80,  86,  92,
     98, 104, 109, 115, 121, 126, 132, 137, 142, 147, 152, 157, 162, 167, 172, 177,
    181, 185, 190, 194, 198, 202, 206, 209, 213, 216, 220, 223, 226, 229, 231, 234,
    237, 239, 241, 243, 245, 247, 248, 250, 251, 252, 253, 254, 255, 255, 256, 256,
    256,
];

fn isin256(a: i32) -> i32 {
    let idx = (a & 255) as usize;
    if idx <= 64 {
        SIN_Q[idx] as i32
    } else if idx <= 128 {
        SIN_Q[128 - idx] as i32
    } else if idx <= 192 {
        -(SIN_Q[idx - 128] as i32)
    } else {
        -(SIN_Q[256 - idx] as i32)
    }
}

fn isqrt32(n: u32) -> u32 {
    if n == 0 {
        return 0;
    }
    let mut bit: u32 = 1u32 << 30;
    while bit > n {
        bit >>= 2;
    }
    let mut rem = n;
    let mut res = 0u32;
    while bit != 0 {
        let sum = res + bit;
        res >>= 1;
        if rem >= sum {
            rem -= sum;
            res += bit;
        }
        bit >>= 2;
    }
    res
}

#[inline(always)]
fn iclamp(v: i32, lo: i32, hi: i32) -> i32 {
    if v < lo { lo } else if v > hi { hi } else { v }
}

#[inline(always)]
fn iabs(v: i32) -> i32 {
    if v < 0 { 0i32.wrapping_sub(v) } else { v }
}

/// Signed divide by positive divisor without `i32::MIN / -1` panic stub.
#[inline(always)]
fn idiv_pos(num: i32, den: i32) -> i32 {
    if den <= 0 {
        return 0;
    }
    if num < 0 {
        let q = (0i64.wrapping_sub(num as i64) as u64) / (den as u64);
        0i32.wrapping_sub(q as i32)
    } else {
        ((num as u64) / (den as u64)) as i32
    }
}

/// Smooth linearly-interpolated pure-integer exp(-x^2) lookup (zero banding, zero floats!).
#[inline(always)]
fn exp_gauss(d_q8: i32) -> i32 {
    let ad = iabs(d_q8);
    let idx = (ad >> 4) as usize;
    if idx >= 63 {
        return 0;
    }
    let frac = ad & 15;
    let v0 = EXP_LUT[idx] as i32;
    let v1 = EXP_LUT[idx + 1] as i32;
    v0 + (((v1 - v0) * frac) >> 4)
}

#[derive(Copy, Clone)]
struct Palette {
    paper: bool,
    bow_k: u32,
    chassis: u32,
    bg: u32,
    well: u32,
    hdr_bg: u32,
    subhdr_bg: u32,
    sel_bg: u32,
    sel_code: u32,
    seam: u32,
    sub_seam: u32,
    seam_hi: u32,
    moat: u32,
    grat: u32,
    muted: u32,
    ink2: u32,
    ink: u32,
    focus: u32,
    gold: u32,
    gold_fill: u32,
    blue: u32,
    blue_fill: u32,
    red: u32,
    red_fill: u32,
}

const DARK_PAL: Palette = Palette {
    paper: false,
    bow_k: 0,
    chassis: 0x181D24,
    bg: 0x10141A,       // min_ch=16 OLED smear-safe!
    well: 0x101318,     // min_ch=16 OLED smear-safe!
    hdr_bg: 0x191F27,
    subhdr_bg: 0x141921,
    sel_bg: 0x222A34,
    sel_code: 0x1E2630,
    seam: 0x3C4754,     // Primary pane T/+ seam (survives 150-300 lux QD-OLED lift)
    sub_seam: 0x262E38, // Recessed interior rule (Neon-Display + Neon-Viz-2D: calmer hierarchy!)
    seam_hi: 0x586676,
    moat: 0x10141A,
    grat: 0x26303C,
    muted: 0xA8B2BE,    // APCA -59.3
    ink2: 0xBCC4CE,
    ink: 0xD4D0C4,      // APCA -77.4
    focus: 0xF6F3EA,    // APCA -99.3
    gold: 0xECBC48,     // APCA -69.6
    gold_fill: 0xCC9626,
    blue: 0x7CC2F6,     // APCA -65.0
    blue_fill: 0x2C6A9E,
    red: 0xFF967A,      // Neon-Display exact lock: APCA -60.24!
    red_fill: 0xBC422C,
};

const PAPER_PAL: Palette = Palette {
    paper: true,
    bow_k: 208,         // Neon-Typography + Neon-Display BoW stem shaping!
    chassis: 0xC6BFAE,
    bg: 0xCCC6B6,       // OLED-safe warm drafting vellum (APL ~51.7% <= 55%!)
    well: 0xD4CEBF,
    hdr_bg: 0xBCB5A4,
    subhdr_bg: 0xC4BDAC,
    sel_bg: 0xBCB092,
    sel_code: 0xC1B79C,
    seam: 0x3C3930,
    sub_seam: 0x9E9786, // Recessed paper interior divider (calmer hierarchy)
    seam_hi: 0x201E1A,
    moat: 0xB0A998,
    grat: 0xA09988,
    muted: 0x3A372F,    // APCA +64.5
    ink2: 0x2C2A23,
    ink: 0x181713,      // APCA +72.0
    focus: 0x080806,    // APCA +73.2
    gold: 0x522E00,     // APCA +64.4
    gold_fill: 0xC88E18,
    blue: 0x0A3254,     // APCA +66.4
    blue_fill: 0x184E78,
    red: 0x761006,      // APCA +61.9
    red_fill: 0xC0381C,
};

#[inline(always)]
fn pcol(rgb: u32, fmt: u32) -> u32 {
    pack_rgb(((rgb >> 16) & 255) as u8, ((rgb >> 8) & 255) as u8, (rgb & 255) as u8, fmt)
}

/// Verus-proved IEC 61966-2-1 linear-light per-pixel glyph blend (zero naive sRGB!).
#[inline(always)]
fn blend_px(dst: u32, fg_rgb: u32, cov: u8, fmt: u32) -> u32 {
    if cov == 0 {
        return dst;
    }
    if cov == 255 {
        return pcol(fg_rgb, fmt);
    }
    let (dr, dg, db) = if fmt == 1 {
        (((dst >> 16) & 255) as u8, ((dst >> 8) & 255) as u8, (dst & 255) as u8)
    } else {
        ((dst & 255) as u8, ((dst >> 8) & 255) as u8, ((dst >> 16) & 255) as u8)
    };
    let fr = ((fg_rgb >> 16) & 255) as u8;
    let fg = ((fg_rgb >> 8) & 255) as u8;
    let fb = (fg_rgb & 255) as u8;
    let r = blend_ch(dr, fr, cov);
    let g = blend_ch(dg, fg, cov);
    let b = blend_ch(db, fb, cov);
    pack_rgb(r, g, b, fmt)
}

#[inline(always)]
fn shape_cov(cov: u8, bow_k: u32) -> u8 {
    if bow_k == 0 || cov == 0 || cov == 255 {
        return cov;
    }
    let a = cov as u32;
    let boost = (a * (255 - a) * bow_k) / 65025;
    (a + boost).min(255) as u8
}

fn glyph_slice(b: u8) -> &'static [u8] {
    let idx = if (32..=126).contains(&b) {
        (b - 32) as usize
    } else {
        (b'?' - 32) as usize
    };
    let stride = CELL_W * CELL_H;
    &CFNT_12X26_PAYLOAD[idx * stride..(idx + 1) * stride]
}

struct Band<'a> {
    buf: &'a mut [u32],
    w: usize,
    y0: usize,
    y1: usize,
    fmt: u32,
    bow_k: u32,
}

impl Band<'_> {
    fn fill(&mut self, x0: usize, y0: usize, x1: usize, y1: usize, rgb: u32) {
        let cy0 = y0.max(self.y0);
        let cy1 = y1.min(self.y1);
        let cx0 = x0.min(self.w);
        let cx1 = x1.min(self.w);
        if cy0 >= cy1 || cx0 >= cx1 {
            return;
        }
        let px = pcol(rgb, self.fmt);
        for y in cy0..cy1 {
            let row = (y - self.y0) * self.w;
            self.buf[row + cx0..row + cx1].fill(px);
        }
    }

    fn hline(&mut self, x0: usize, x1: usize, y: usize, rgb: u32, t: usize) {
        self.fill(x0, y, x1, y + t, rgb);
    }

    fn vline(&mut self, x: usize, y0: usize, y1: usize, rgb: u32, t: usize) {
        self.fill(x, y0, x + t, y1, rgb);
    }

    fn outline(&mut self, x0: usize, y0: usize, x1: usize, y1: usize, rgb: u32, t: usize) {
        if x1 <= x0 + t || y1 <= y0 + t {
            return;
        }
        self.hline(x0, x1, y0, rgb, t);
        self.hline(x0, x1, y1 - t, rgb, t);
        self.vline(x0, y0, y1, rgb, t);
        self.vline(x1 - t, y0, y1, rgb, t);
    }

    fn put_px(&mut self, x: i32, y: i32, px: u32) {
        if x >= 0 && (x as usize) < self.w && y >= self.y0 as i32 && (y as usize) < self.y1 {
            self.buf[(y as usize - self.y0) * self.w + x as usize] = px;
        }
    }

    fn line_seg(&mut self, x0: i32, y0: i32, x1: i32, y1: i32, rgb: u32, thick: bool) {
        let min_y = y0.min(y1) - 1;
        let max_y = y0.max(y1) + 1;
        if max_y < self.y0 as i32 || min_y >= self.y1 as i32 {
            return;
        }
        let px = pcol(rgb, self.fmt);
        let dx = iabs(x1 - x0);
        let dy = 0i32.wrapping_sub(iabs(y1 - y0));
        let sx = if x0 < x1 { 1 } else { -1 };
        let sy = if y0 < y1 { 1 } else { -1 };
        let mut err = dx + dy;
        let (mut cx, mut cy) = (x0, y0);
        for _ in 0..1024 {
            self.put_px(cx, cy, px);
            if thick {
                self.put_px(cx, cy + 1, px);
            }
            if cx == x1 && cy == y1 {
                break;
            }
            let e2 = 2 * err;
            if e2 >= dy {
                err += dy;
                cx += sx;
            }
            if e2 <= dx {
                err += dx;
                cy += sy;
            }
        }
    }

    fn hatch(&mut self, x0: usize, y0: usize, x1: usize, y1: usize, rgb: u32) {
        let cy0 = y0.max(self.y0);
        let cy1 = y1.min(self.y1);
        if cy0 >= cy1 || x0 >= x1 {
            return;
        }
        let px = pcol(rgb, self.fmt);
        for y in cy0..cy1 {
            let row = (y - self.y0) * self.w;
            for x in x0..x1.min(self.w) {
                if ((x + y) & 15) == 0 {
                    self.buf[row + x] = px;
                }
            }
        }
    }

    /// Verbatim 1x `CFNT_12X26_PAYLOAD` glyph blitter over a precomputed linear-light ramp.
    fn text_12x26_ramp(&mut self, x: usize, y: usize, s: &[u8], max_x: usize, ramp: &[u32; 256]) -> usize {
        if y + CELL_H <= self.y0 || y >= self.y1 {
            return x + s.len() * CELL_W;
        }
        let gy_start = self.y0.saturating_sub(y);
        let gy_end = (self.y1 - y).min(CELL_H);
        let mut cx = x;
        for &b in s {
            if cx + CELL_W > max_x || cx + CELL_W > self.w {
                break;
            }
            if b != b' ' {
                let g = glyph_slice(b);
                for gy in gy_start..gy_end {
                    let dst_row = (y + gy - self.y0) * self.w + cx;
                    let src_row = gy * CELL_W;
                    for gx in 0..CELL_W {
                        let c = shape_cov(g[src_row + gx], self.bow_k);
                        if c != 0 {
                            self.buf[dst_row + gx] = ramp[c as usize];
                        }
                    }
                }
            }
            cx += CELL_W;
        }
        cx
    }

    /// Verbatim 1x `CFNT_12X26_PAYLOAD` alpha-blended onto arbitrary background (e.g. sel_code).
    fn text_12x26_blend(&mut self, x: usize, y: usize, s: &[u8], max_x: usize, fg_rgb: u32) -> usize {
        if y + CELL_H <= self.y0 || y >= self.y1 {
            return x + s.len() * CELL_W;
        }
        let gy_start = self.y0.saturating_sub(y);
        let gy_end = (self.y1 - y).min(CELL_H);
        let mut cx = x;
        for &b in s {
            if cx + CELL_W > max_x || cx + CELL_W > self.w {
                break;
            }
            if b != b' ' {
                let g = glyph_slice(b);
                for gy in gy_start..gy_end {
                    let dst_row = (y + gy - self.y0) * self.w + cx;
                    let src_row = gy * CELL_W;
                    for gx in 0..CELL_W {
                        let c = shape_cov(g[src_row + gx], self.bow_k);
                        if c != 0 {
                            let d = self.buf[dst_row + gx];
                            self.buf[dst_row + gx] = blend_px(d, fg_rgb, c, self.fmt);
                        }
                    }
                }
            }
            cx += CELL_W;
        }
        cx
    }

    /// Crisp 8x17 mini-glyph (`2:3` pure-integer box-filtered directly from `CFNT_12X26_PAYLOAD`).
    /// Zero extra ROM bytes, authentic JetBrains Mono geometry, blends cleanly on any surface!
    fn mini(&mut self, x: usize, y: usize, s: &[u8], max_x: usize, fg_rgb: u32) -> usize {
        if y + MINI_H <= self.y0 || y >= self.y1 {
            return x + s.len() * MINI_W;
        }
        let my_start = self.y0.saturating_sub(y);
        let my_end = (self.y1 - y).min(MINI_H);
        let mut cx = x;
        for &b in s {
            if cx + MINI_W > max_x || cx + MINI_W > self.w {
                break;
            }
            if b != b' ' {
                let g = glyph_slice(b);
                for my in my_start..my_end {
                    // Map my in 0..17 -> sy0..sy1 in 0..26 (scale 26/17 ~= 1.53)
                    let sy0 = (my * CELL_H) / MINI_H;
                    let sy1 = (((my + 1) * CELL_H) / MINI_H).max(sy0 + 1).min(CELL_H);
                    let dst_row = (y + my - self.y0) * self.w + cx;
                    for mx in 0..MINI_W {
                        let sx0 = (mx * CELL_W) / MINI_W;
                        let sx1 = (((mx + 1) * CELL_W) / MINI_W).max(sx0 + 1).min(CELL_W);
                        let mut sum: u32 = 0;
                        let mut cnt: u32 = 0;
                        let mut sy = sy0;
                        while sy < sy1 {
                            let mut sx = sx0;
                            while sx < sx1 {
                                sum += g[sy * CELL_W + sx] as u32;
                                cnt += 1;
                                sx += 1;
                            }
                            sy += 1;
                        }
                        let avg = (sum / cnt) as u8;
                        let c = shape_cov(avg, self.bow_k);
                        if c >= 8 {
                            let d = self.buf[dst_row + mx];
                            self.buf[dst_row + mx] = blend_px(d, fg_rgb, c, self.fmt);
                        }
                    }
                }
            }
            cx += MINI_W;
        }
        cx
    }

    fn mini_right(&mut self, right_x: usize, y: usize, s: &[u8], min_x: usize, fg_rgb: u32) {
        let tw = s.len() * MINI_W;
        let x = right_x.saturating_sub(tw);
        if x >= min_x {
            self.mini(x, y, s, right_x, fg_rgb);
        }
    }
}

struct NumBuf {
    data: [u8; 64],
    len: usize,
}
impl NumBuf {
    fn new() -> Self { Self { data: [0; 64], len: 0 } }
    fn s(&mut self, txt: &[u8]) {
        for &b in txt {
            if self.len < 64 { self.data[self.len] = b; self.len += 1; }
        }
    }
    fn u(&mut self, mut n: u64) {
        let start = self.len;
        loop {
            if self.len < 64 {
                self.data[self.len] = b'0' + (n % 10) as u8;
                self.len += 1;
            }
            n /= 10;
            if n == 0 { break; }
        }
        self.data[start..self.len].reverse();
    }
    fn hex4(&mut self, v: u16) {
        let d = b"0123456789ABCDEF";
        self.s(b"0x");
        for sh in [12u32, 8, 4, 0] {
            if self.len < 64 {
                self.data[self.len] = d[((v >> sh) & 15) as usize];
                self.len += 1;
            }
        }
    }
    fn as_bytes(&self) -> &[u8] { &self.data[..self.len] }
}

#[derive(Copy, Clone, PartialEq, Eq)]
enum ClerkState {
    Expanded,
    CompactPill,
    Hidden,
}

struct StudioState {
    desk: DeskId,
    paper: bool,
    clerk: ClerkState,
    direct_fullscreen: bool,
    live_src_mode: bool,
    msaa_ring: bool,
    ab_split: bool,
    beat_sel: usize,
    orbit_phase: u32,
    frames: u64,
    last_frame_us: u64,
    max_frame_us: u64,
    denied_count: u64,
    caps: CapTable,
    pointer: AuxState,
}

impl StudioState {
    #[inline(never)]
    fn new(start_desk: DeskId, start_paper: bool, sw: u16, sh: u16) -> Self {
        let mut caps = CapTable::new();
        // Mint boot-time sovereignty capabilities using verified BootPolicyToken (zero TCC nags).
        if let Some(tok) = BootPolicyToken::verify_boot_policy(BOOT_POLICY_MAGIC, true) {
            let _ = caps.grant_via_boot_policy(
                0,
                CAP_WINDOW_GEOMETRY | CAP_SESSION_PERSIST | CAP_GLOBAL_HOTKEY,
                &tok,
            );
            let _ = caps.grant_via_boot_policy(
                1,
                CAP_WINDOW_GEOMETRY | CAP_DIRECT_SCANOUT | CAP_FRAMELESS,
                &tok,
            );
            // AI Clerk (View #2): strictly CapLayoutControl ONLY (0 Focus, 0 PixelCapture)!
            let _ = caps.grant_clerk_layout_only(2, &tok);
        }
        Self {
            desk: start_desk,
            paper: start_paper,
            clerk: ClerkState::Expanded,
            direct_fullscreen: false,
            live_src_mode: false,
            msaa_ring: false,
            ab_split: false,
            beat_sel: 52, // Beat 0x41 default fault cursor!
            orbit_phase: 0,
            frames: 0,
            last_frame_us: 0,
            max_frame_us: 0,
            denied_count: 0,
            caps,
            pointer: AuxState::new(sw, sh),
        }
    }

    fn pal(&self) -> &'static Palette {
        if self.paper && self.desk == DeskId::D1Workstation {
            &PAPER_PAL
        } else {
            &DARK_PAL
        }
    }
}

#[inline(never)]
fn setup_studio_ramps(m: &mut ConsoleMemory, pal: &Palette, fmt: u32) {
    let pairs: [(u32, u32); 8] = [
        (pal.bg, pal.muted),  // 0: Tier 1 Muted
        (pal.bg, pal.ink),    // 1: Tier 2 Calm body
        (pal.bg, pal.focus),  // 2: Tier 3 Engelbart causal focus
        (pal.bg, pal.gold),   // 3: Gold State S_t
        (pal.bg, pal.blue),   // 4: Blue Input / Proof / Clerk
        (pal.bg, pal.red),    // 5: Vermilion Fault / Fence (#FF967A dark!)
        (pal.sel_code, pal.focus),
        (pal.sel_code, pal.gold),
    ];
    for (i, &(bg, fg)) in pairs.iter().enumerate() {
        fill_ramp(bg, fg, fmt, &mut m.body_ramps[i]);
    }
}

#[inline(never)]
fn draw_top_bar(b: &mut Band<'_>, st: &StudioState, pal: &Palette, sw: usize) {
    let h = TOP_BAR_H as usize;
    if b.y0 >= h {
        return;
    }
    b.fill(0, 0, sw, h, pal.hdr_bg);
    b.hline(0, sw, h - 1, pal.seam_hi, 1);

    // Brand mark (Byrne Gold Square + CREATEOS)
    b.fill(12, 11, 24, 23, pal.gold);
    b.mini(32, 9, b"CREATEOS", 160, pal.focus);
    b.vline(112, 6, h - 6, pal.seam, 1);

    // Real Multi-App OS Desk Tabs
    let desks: [(DeskId, &[u8]); 4] = [
        (DeskId::D1Workstation, b"D1 WORKSTATION"),
        (DeskId::D2Studio3D, b"D2 3D STUDIO"),
        (DeskId::D3WebDocs, b"D3 WEB/DOCS"),
        (DeskId::D4DisplayLab, b"D4 DISPLAY"),
    ];
    let mut tx = 122usize;
    for &(did, lbl) in &desks {
        let tw = lbl.len() * MINI_W + 20;
        let act = st.desk == did;
        if act {
            b.fill(tx, 1, tx + tw, h - 1, pal.bg);
            b.hline(tx, tx + tw, h - 3, pal.gold, 2);
            b.mini(tx + 10, 9, lbl, tx + tw, pal.focus);
        } else {
            b.mini(tx + 10, 9, lbl, tx + tw, pal.muted);
        }
        b.vline(tx + tw, 6, h - 6, pal.seam, 1);
        tx += tw + 1;
    }

    // Mode pill + User Sovereignty seal
    if sw >= 1200 {
        let mode_s: &[u8] = if st.desk == DeskId::D1Workstation { b"[BAY] TAPE FLOAT" } else { b"BAY [TAPE] FLOAT" };
        b.mini(tx + 10, 9, mode_s, tx + 160, pal.gold);
        let sov_col = if st.caps.xray_active() { pal.red } else { pal.blue };
        let sov_lbl: &[u8] = if st.caps.xray_active() { b"X-RAY TRUSTED" } else { b"USER SOV" };
        b.fill(tx + 152, 14, tx + 158, 20, sov_col);
        b.mini(tx + 164, 9, sov_lbl, tx + 300, sov_col);
    }

    // Right status strip
    let mut nb = NumBuf::new();
    nb.s(b"PROVEN 48 CRATES | 0 ASSUME | 0 GC | AUDIO OFF | ");
    nb.u(st.last_frame_us);
    nb.s(b"us");
    b.mini_right(sw - 12, 9, nb.as_bytes(), sw / 2, pal.ink2);
}

#[inline(never)]
fn draw_bot_bar(b: &mut Band<'_>, st: &StudioState, pal: &Palette, sw: usize, sh: usize) {
    let by0 = sh - BOT_BAR_H as usize;
    if b.y1 <= by0 {
        return;
    }
    b.fill(0, by0, sw, sh, pal.hdr_bg);
    b.hline(0, sw, by0, pal.seam_hi, 1);
    let left_s: &[u8] = if st.desk == DeskId::D1Workstation {
        b"[1] D1  [2] D2 3D  [P] PAPER  [E] LIVE SRC  [[/]] BEAT  [X] X-RAY  [Q] SHELL"
    } else {
        b"[1] D1  [2] D2 3D  [S] SCRATCH  [F] DIRECT FULL  [A/B] MSAA  [X] X-RAY  [Q] SHELL"
    };
    b.mini(12, by0 + 7, left_s, sw - 260, pal.ink2);

    let mut nb = NumBuf::new();
    nb.s(b"1x CFNT-COV8 | AUDIT ");
    nb.u(st.caps.audit_total());
    nb.s(b" | KSTACK ");
    nb.u(kstack_high_water());
    nb.s(b"B");
    b.mini_right(sw - 12, by0 + 7, nb.as_bytes(), sw / 2, pal.muted);
}

#[inline(never)]
fn draw_ssd_bar(
    b: &mut Band<'_>,
    r: Rect,
    title: &[u8],
    sub: &[u8],
    mark_col: u32,
    focused: bool,
    pal: &Palette,
) {
    let x0 = r.x as usize;
    let y0 = r.y as usize;
    let x1 = x0 + r.w as usize;
    let bar_h = 26usize;
    b.fill(x0, y0, x1, y0 + bar_h, pal.hdr_bg);
    b.hline(x0, x1, y0 + bar_h - 1, pal.seam, 1);
    if focused {
        b.hline(x0, x1, y0, pal.gold, 2);
    }
    b.fill(x0 + 8, y0 + 9, x0 + 16, y0 + 17, mark_col);
    b.mini(x0 + 22, y0 + 5, title, x1 - 80, if focused { pal.focus } else { pal.ink });
    b.mini_right(x1 - 8, y0 + 5, sub, x0 + 120, pal.muted);
}

// ============================================================================
// DESK D1: WORKSTATION (6-BAY VERIFIED SWISS DRAFTING TABLE — BOARD 03A / 03B)
// ============================================================================
#[inline(never)]
fn render_d1_band(
    b: &mut Band<'_>,
    plan: &ViewPlan,
    st: &StudioState,
    ramps: &[[u32; 256]; 8],
    lines: &[[u8; 192]; 128],
    lengths: &[u16; 128],
    pal: &Palette,
) {
    let b0 = plan.bay(0).unwrap_or_else(Rect::empty);
    let b1 = plan.bay(1).unwrap_or_else(Rect::empty);
    let b2 = plan.bay(2).unwrap_or_else(Rect::empty);
    let b3 = plan.bay(3).unwrap_or_else(Rect::empty);
    let b4 = plan.bay(4).unwrap_or_else(Rect::empty);
    let b5 = plan.bay(5).unwrap_or_else(Rect::empty);

    for r in [b0, b1, b2, b3, b4, b5] {
        b.fill(r.x as usize, r.y as usize, (r.x + r.w) as usize, (r.y + r.h) as usize, pal.bg);
        b.outline(r.x as usize, r.y as usize, (r.x + r.w) as usize, (r.y + r.h) as usize, pal.seam, 1);
    }

    // --- BAY 0: SYSTEM ATLAS (Cockburn Orientation Role: pure shape nodes + terse causal pins!) ---
    draw_ssd_bar(b, b0, b"SYSTEM ATLAS", b"7 MODULES", pal.muted, false, pal);
    let ax0 = b0.x as usize + 10;
    let ax1 = (b0.x + b0.w) as usize - 10;
    let ay0 = b0.y as usize + 34;
    let aw = ax1.saturating_sub(ax0);
    if aw > 120 {
        let mw = (aw - 12) / 3;
        for (i, name) in [b"01 boot ".as_slice(), b"03 input", b"04 fence"].iter().enumerate() {
            let mx = ax0 + i * (mw + 6);
            b.fill(mx, ay0, mx + mw, ay0 + 28, pal.well);
            b.outline(mx, ay0, mx + mw, ay0 + 28, pal.sub_seam, 1);
            b.mini(mx + 6, ay0 + 6, name, mx + mw - 4, pal.muted);
        }
        // Pure orientation card: structural causal badges without tiny duplicate code lines!
        let cy0 = ay0 + 38;
        let cy1 = ((b0.y + b0.h) as usize).saturating_sub(42);
        if cy1 > cy0 + 40 {
            b.fill(ax0, cy0, ax1, cy1, pal.well);
            b.outline(ax0, cy0, ax1, cy1, pal.seam_hi, 1);
            b.hline(ax0, ax1, cy0, pal.gold, 2);
            b.mini(ax0 + 8, cy0 + 6, b"02 beat_step.blang", ax1 - 76, pal.focus);
            b.mini_right(ax1 - 8, cy0 + 6, b"BEAT 0x41", ax0 + 140, pal.red);
            b.hline(ax0 + 4, ax1 - 4, cy0 + 26, pal.sub_seam, 1);
            b.fill(ax0 + 10, cy0 + 36, ax0 + 16, cy0 + 50, pal.blue);
            b.mini(ax0 + 24, cy0 + 35, b"L04 ^ ANTECEDENT (GUARD)", ax1 - 6, pal.blue);
            if cy1 > cy0 + 90 {
                b.fill(ax0 + 6, cy0 + 62, ax1 - 6, cy0 + 84, pal.sel_code);
                b.fill(ax0 + 10, cy0 + 66, ax0 + 16, cy0 + 80, pal.gold);
                b.mini(ax0 + 24, cy0 + 65, b"L17 > ACTIVE FENCE CHECK", ax1 - 8, pal.gold);
            }
            if cy1 > cy0 + 120 {
                b.fill(ax0 + 10, cy0 + 94, ax0 + 16, cy0 + 108, pal.red);
                b.mini(ax0 + 24, cy0 + 93, b"L18 v WITHHOLD (PAGE+8=1)", ax1 - 8, pal.red);
            }
        }
        let fy = ((b0.y + b0.h) as usize).saturating_sub(34);
        for (i, name) in [b"05 cfnt ".as_slice(), b"06 nvme ", b"07 vga144"].iter().enumerate() {
            let mx = ax0 + i * (mw + 6);
            b.fill(mx, fy, mx + mw, fy + 26, pal.well);
            b.outline(mx, fy, mx + mw, fy + 26, pal.sub_seam, 1);
            b.mini(mx + 6, fy + 5, name, mx + mw - 4, pal.muted);
        }
    }

    // --- BAY 1: OBLIGATIONS + 64 KiB MEMORY FENCE ---
    draw_ssd_bar(b, b1, b"OBLIGATIONS & FENCE", b"3 CAUSAL / 8", pal.muted, false, pal);
    let ox0 = b1.x as usize + 10;
    let ox1 = (b1.x + b1.w) as usize - 10;
    let mut oy = b1.y as usize + 34;
    let obls: [(&[u8], &[u8], u32, bool); 6] = [
        (b"! zero_oob_store", b"CAUSAL", pal.red, true),
        (b"# rollback_atomic", b"CAUSAL", pal.gold, true),
        (b"# framed_state_write", b"CAUSAL", pal.gold, true),
        (b"+ overflow_withhold", b"PASS", pal.muted, false),
        (b"+ input_bounds_16b", b"PASS", pal.muted, false),
        (b"+ pure_deterministic", b"PASS", pal.muted, false),
    ];
    for &(lbl, st_s, col, hi) in &obls {
        if oy + 22 > (b1.y + b1.h) as usize { break; }
        if hi {
            b.fill(b1.x as usize + 1, oy, (b1.x + b1.w) as usize - 1, oy + 22, pal.sel_bg);
            b.vline(b1.x as usize + 1, oy, oy + 22, col, 3);
        }
        b.mini(ox0, oy + 3, lbl, ox1 - 60, if hi { pal.focus } else { pal.muted });
        b.mini_right(ox1, oy + 3, st_s, ox0 + 120, col);
        oy += 24;
    }

    // 64 KiB Memory Fence Byrne Mineral Plate
    let my0 = oy + 14;
    let my1 = ((b1.y + b1.h) as usize).saturating_sub(14);
    if my1 > my0 + 160 {
        b.hline(b1.x as usize + 1, (b1.x + b1.w) as usize - 1, my0 - 6, pal.seam, 1);
        b.mini(ox0, my0, b"64 KiB MEMORY FENCE  (BEAT 0x41)", ox1, pal.gold);
        let px0 = ox0 + 42;
        let px1 = ox1 - 4;
        let py0 = my0 + 24;
        let ph = (my1 - py0).min(240);
        let sh = ph / 8;
        // Input Ring (Blue)
        b.fill(px0, py0, px1, py0 + sh, pal.blue_fill);
        b.mini(px0 + 6, py0 + 5, b"INPUT I_t = 0xE004!", px1 - 4, 0xF4F7FA);
        // State S_t Preserved (Byrne Ochre/Gold)
        let y_st = py0 + sh;
        b.fill(px0, y_st, px1, y_st + sh * 3, pal.gold_fill);
        b.mini(px0 + 6, y_st + 6, b"STATE S_t PRESERVED", px1 - 4, 0x16140E);
        b.mini(px0 + 6, y_st + 24, b"IMMUTABLE . 0x0555 LOCKED", px1 - 4, 0x30240C);
        // Staging S_{t+1} Withheld (Hatched)
        let y_nx = y_st + sh * 3;
        b.fill(px0, y_nx, px1, y_nx + sh * 3, pal.well);
        b.hatch(px0, y_nx, px1, y_nx + sh * 3, if pal.paper { 0xB0A280 } else { 0x2E281A });
        b.outline(px0, y_nx, px1, y_nx + sh * 3, pal.gold, 1);
        b.fill(px0 + 4, y_nx + 4, px1 - 4, y_nx + 40, pal.well);
        b.mini(px0 + 6, y_nx + 6, b"STAGING S_{t+1} WITHHELD", px1 - 6, pal.gold);
        b.mini(px0 + 6, y_nx + 22, b"DROPPED . NO PUBLISH", px1 - 6, pal.red);
        // Guard Fence Hit! (Vermilion)
        let y_g = y_nx + sh * 3;
        b.fill(px0, y_g, px1, py0 + ph, pal.red_fill);
        b.outline(px0, y_g, px1, py0 + ph, pal.red, 2);
        b.mini(px0 + 6, y_g + 5, b"GUARD FENCE . HIT 0xE004!", px1 - 4, 0xFCF8F4);
        b.outline(px0, py0, px1, py0 + ph, pal.seam_hi, 1);
        b.mini(ox0, py0 + 2, b"0000", px0 - 2, pal.muted);
        b.mini(ox0, y_st + 2, b"2000", px0 - 2, pal.muted);
        b.mini(ox0, y_nx + 2, b"8000", px0 - 2, pal.muted);
        b.mini(ox0, y_g + 2, b"E000", px0 - 2, pal.red);
    }

    // --- BAY 2: HONEST 1x CFNT-COV8 12x26 EDITOR (FOCUSED!) ---
    let ed_title: &[u8] = if st.live_src_mode { b"live_buffer.block (LIVE)" } else { b"beat_step.blang" };
    draw_ssd_bar(b, b2, ed_title, b"1x CFNT-COV8 12x26 . RAW LINE", pal.gold, true, pal);
    let ed_y0 = b2.y as usize + 26;
    let ed_y1 = ((b2.y + b2.h) as usize).saturating_sub(24);
    let gut_x = b2.x as usize + 46;
    let asm_x = if b2.w >= 720 { (b2.x + b2.w) as usize - 210 } else { (b2.x + b2.w) as usize - 140 };
    b.fill(b2.x as usize + 1, ed_y0, (b2.x + b2.w) as usize - 1, ed_y0 + 22, pal.subhdr_bg);
    b.hline(b2.x as usize, (b2.x + b2.w) as usize, ed_y0 + 22, pal.sub_seam, 1);
    b.vline(gut_x, ed_y0, ed_y1, pal.sub_seam, 1);
    b.vline(asm_x, ed_y0, ed_y1, pal.sub_seam, 1);
    b.mini(b2.x as usize + 12, ed_y0 + 3, b"LN", gut_x - 2, pal.muted);
    b.mini(gut_x + 10, ed_y0 + 3, b"1x BARE-METAL CFNT-COV8 12x26 . CAUSAL SLICE", asm_x - 4, pal.muted);
    b.mini(asm_x + 8, ed_y0 + 3, b"VERIFIED X86_64", (b2.x + b2.w) as usize - 4, pal.muted);

    let max_rows = ed_y1.saturating_sub(ed_y0 + 26) / CELL_H;
    if st.live_src_mode {
        for i in 0..max_rows.min(32) {
            let cy = ed_y0 + 26 + i * CELL_H;
            let len = (lengths[i] as usize).min(192);
            let mut nb = NumBuf::new();
            if i + 1 < 10 { nb.s(b"0"); }
            nb.u((i + 1) as u64);
            b.mini(b2.x as usize + 14, cy + 5, nb.as_bytes(), gut_x - 2, pal.muted);
            let ramp = if i == 0 { &ramps[2] } else { &ramps[1] };
            b.text_12x26_ramp(gut_x + 8, cy, &lines[i][..len], asm_x - 4, ramp);
        }
    } else {
        // Verbatim Board 03 causal beat code rendered in 100% honest 1x CFNT-COV8 12x26!
        let rows: [(u8, &[u8], &[u8], usize); 24] = [
            (0, b"// CreateOS beat - zero GC, atomic swap", b"; 29 B total", 0),
            (0, b"module beat_step @fence(0x0000..0xFFFF) {", b"", 0),
            (0, b"  const STATE_MASK: u32 = 0xFFFF;", b"", 0),
            (1, b"  const GUARD_BASE: u32 = 0xE000;", b"; ante L04", 4),
            (0, b"", b"", 0),
            (0, b"  spec fn F(s: u32, i: u32) -> u32 {", b"; math spec", 0),
            (0, b"    ((s * 3) + i) & STATE_MASK", b"", 0),
            (0, b"  }", b"", 0),
            (0, b"", b"", 0),
            (0, b"  pub beat fn step(s: u32, inp: u32) {", b"beat_step:", 0),
            (0, b"    requires s <= 0xFFFF && inp <= 0xFFFF", b"  ; edi=S_t", 0),
            (0, b"    ensures  ok => out == F(s, inp)", b"  ; esi=I_t", 0),
            (0, b"    ensures  err => withhold(s)", b"", 0),
            (0, b"    let scaled: u32 = (s * 3) + inp;", b"  lea eax,[rdi+rdi*2]", 0),
            (0, b"    let next_s: u32 = scaled & 0xFFFF;", b"  add eax, esi", 0),
            (0, b"    goal next_s <= 0xFFFF; // fuel=0", b"  and eax, 0xffff", 0),
            (2, b"    if stage_addr(next_s) >= GUARD_BASE {", b"  cmp eax, 0xe000", 3),
            (3, b"      return withhold(Fault::Fence);", b"  jae .withhold", 5),
            (0, b"    }", b"", 0),
            (0, b"    // Atomic swap into S_{t+1}", b"; atomic commit", 0),
            (0, b"    stage_write(next_s);", b"  mov [r12], eax", 0),
            (0, b"    assert(framed(next_s));", b"  xor edx, edx", 0),
            (0, b"    return Commit::ok(next_s);", b"  ret", 0),
            (3, b"  } // .withhold -> PAGE+8=1", b"  mov edx, 1 ; ret", 0),
        ];
        for (i, &(tier, code, asm, r_idx)) in rows.iter().take(max_rows).enumerate() {
            let cy = ed_y0 + 26 + i * CELL_H;
            if tier == 2 {
                b.fill(b2.x as usize + 1, cy, (b2.x + b2.w) as usize - 1, cy + CELL_H, pal.sel_code);
                b.vline(b2.x as usize + 1, cy, cy + CELL_H, pal.gold, 3);
                b.vline(gut_x, cy, cy + CELL_H, pal.seam, 1);
                b.vline(asm_x, cy, cy + CELL_H, pal.seam, 1);
            } else if tier == 1 {
                b.vline(b2.x as usize + 1, cy, cy + CELL_H, pal.blue, 3);
            } else if tier == 3 && !asm.is_empty() && asm.starts_with(b"  jae") {
                b.vline(b2.x as usize + 1, cy, cy + CELL_H, pal.red, 3);
            }
            let mut nb = NumBuf::new();
            if i + 1 < 10 { nb.s(b"0"); }
            nb.u((i + 1) as u64);
            let ln_c = if tier == 2 { pal.gold } else if tier > 0 { pal.focus } else { pal.muted };
            b.mini(b2.x as usize + 16, cy + 5, nb.as_bytes(), gut_x - 2, ln_c);
            if tier == 2 {
                b.text_12x26_blend(gut_x + 8, cy, code, asm_x - 4, pal.focus);
                // Crisp 2 px Gold vertical caret before `stage_addr` (zero collision!)
                let caret_x = gut_x + 8 + 7 * CELL_W - 2;
                b.fill(caret_x, cy + 3, caret_x + 2, cy + 23, pal.gold);
            } else {
                b.text_12x26_ramp(gut_x + 8, cy, code, asm_x - 4, &ramps[r_idx]);
            }
            if !asm.is_empty() {
                let ac = if tier == 2 { pal.gold } else if tier == 3 { pal.red } else if tier == 1 { pal.blue } else { pal.muted };
                b.mini(asm_x + 8, cy + 5, asm, (b2.x + b2.w) as usize - 6, ac);
            }
        }
    }
    b.fill(b2.x as usize + 1, ed_y1, (b2.x + b2.w) as usize - 1, (b2.y + b2.h) as usize - 1, pal.subhdr_bg);
    b.hline(b2.x as usize, (b2.x + b2.w) as usize, ed_y1, pal.seam, 1);
    b.mini(b2.x as usize + 10, ed_y1 + 4, b"PC BLAME: 0x0014..0x0019 -> NODE #17 (PROVED)", (b2.x + b2.w) as usize - 160, pal.ink2);
    b.mini_right((b2.x + b2.w) as usize - 10, ed_y1 + 4, b"UI PROJ: VERIFIED", b2.x as usize + 200, pal.blue);

    // --- BAY 3: SCRATCH BENCH + DOCKED CLERK ASK ---
    draw_ssd_bar(b, b3, b"SCRATCH BENCH . AUTO (<=50ms)", b"1-STROKE UNDO", pal.blue, false, pal);
    let sx0 = b3.x as usize + 12;
    let sx1 = (b3.x + b3.w) as usize - 10;
    let mut sy = b3.y as usize + 34;
    let scratch_rows: [(&[u8], &[u8], u32); 4] = [
        (b"AUTO ", b"compiled live x86_64 . 0 manual keys . S_t 0x0555 LOCKED", pal.gold),
        (b"QUERY", b"can_swap(L14, L15) -> BLOCKED: RAW hazard on scaled", pal.blue),
        (b"FAULT", b"Beat 0x0041 write 0xE004 blocked at HW fence -> WITHHELD", pal.red),
        (b"AUDIT", b"Indelible AuditLog monotonic in RAM ProtectedPool (0 Disk)", pal.gold),
    ];
    for &(tag, msg, col) in &scratch_rows {
        if sy + 24 > ((b3.y + b3.h) as usize).saturating_sub(54) { break; }
        b.mini(sx0, sy, tag, sx0 + 56, col);
        b.mini(sx0 + 58, sy, msg, sx1, if col == pal.red { pal.focus } else { pal.ink });
        sy += 24;
    }
    let cy_ask = ((b3.y + b3.h) as usize).saturating_sub(54);
    if cy_ask > b3.y as usize + 40 {
        b.fill(b3.x as usize + 1, cy_ask, (b3.x + b3.w) as usize - 1, (b3.y + b3.h) as usize - 1, pal.sel_bg);
        b.hline(b3.x as usize, (b3.x + b3.w) as usize, cy_ask, pal.blue, 2);
        b.vline(b3.x as usize + 1, cy_ask, (b3.y + b3.h) as usize - 1, pal.blue, 4);
        b.mini(sx0, cy_ask + 6, b"CLERK ASK . NODE #18 (OPEN)", sx1 - 150, pal.blue);
        b.mini_right(sx1, cy_ask + 6, b"DOCKED . NO FOCUS STEAL", sx0 + 180, pal.muted);
        b.mini(sx0, cy_ask + 28, b"[1] Clamp 0xDFFF   [2] Keep Withhold   [3] Trial A/B", sx1, pal.gold);
    }

    // --- BAY 4: BEAT OSCILLOSCOPE (PURE-INTEGER 64-BEAT WAVEFORM!) ---
    draw_ssd_bar(b, b4, b"BEAT OSCILLOSCOPE", b"[[/]] SCRUB BEAT", pal.gold, false, pal);
    let ox0 = b4.x as usize + 12;
    let oy0 = b4.y as usize + 34;
    let ox1 = (b4.x + b4.w) as usize - 12;
    let oy1 = ((b4.y + b4.h) as usize).saturating_sub(74);
    if oy1 > oy0 + 80 && ox1 > ox0 + 120 {
        b.fill(ox0, oy0, ox1, oy1, pal.well);
        b.outline(ox0, oy0, ox1, oy1, pal.seam_hi, 1);
        let gx0 = ox0 + 42;
        let gy0 = oy0 + 14;
        let gx1 = ox1 - 10;
        let gy1 = oy1 - 20;
        let gw = gx1 - gx0;
        let gh = gy1 - gy0;
        for i in 0..=4 {
            let vx = gx0 + (gw * i) / 4;
            b.vline(vx, gy0, gy1, pal.grat, 1);
            let hy = gy1 - (gh * i) / 4;
            b.hline(gx0, gx1, hy, pal.grat, 1);
        }
        b.mini(ox0 + 4, gy0 - 4, b"1000", gx0 - 2, pal.muted);
        b.mini(ox0 + 10, gy1 - 10, b"0us", gx0 - 2, pal.muted);

        // Selected beat vertical cursor
        let fx = gx0 + (gw * st.beat_sel) / 64;
        b.fill(fx.saturating_sub(4), gy0 + 1, (fx + 5).min(gx1), gy1, pal.sel_bg);
        b.vline(fx, gy0, gy1, pal.red, 2);

        // Plot 64 deterministic beats (TOTAL gold, RUN blue, BLIT muted)
        let mut prev_t = (gx0 as i32, gy1 as i32);
        let mut prev_r = (gx0 as i32, gy1 as i32);
        for k in 0..=64usize {
            let x = (gx0 + (gw * k) / 64) as i32;
            let (run_us, tot_us) = if k == 52 {
                (72i32, 112i32)
            } else {
                let jit = idiv_pos(isin256((k as i32) * 19), 28);
                (265 + jit, 339 + jit)
            };
            let yr = gy1 as i32 - idiv_pos(gh as i32 * run_us, 1000);
            let yt = gy1 as i32 - idiv_pos(gh as i32 * tot_us, 1000);
            if k > 0 {
                b.line_seg(prev_r.0, prev_r.1, x, yr, pal.blue, true);
                b.line_seg(prev_t.0, prev_t.1, x, yt, pal.gold, true);
            }
            prev_r = (x, yr);
            prev_t = (x, yt);
        }
        b.mini(gx0 + 6, gy0 + 2, b"TOT 339us  RUN 265us  BLIT 41us", gx1, pal.gold);
        let mut bl = NumBuf::new();
        bl.s(b"BEAT #");
        bl.u(st.beat_sel as u64);
        if st.beat_sel == 52 { bl.s(b" (0x41 WITHHELD)"); }
        b.mini_right(fx.saturating_sub(6).max(gx0 + 140), gy0 + 24, bl.as_bytes(), gx0 + 4, pal.red);

        // 144 Hz Frame Headroom bar
        let bar_y = oy1 + 10;
        b.fill(ox0, bar_y, ox1, bar_y + 18, pal.well);
        b.outline(ox0, bar_y, ox1, bar_y + 18, pal.seam, 1);
        b.fill(ox0 + 1, bar_y + 1, ox0 + 6, bar_y + 17, pal.red);
        b.fill(ox0 + 6, bar_y + 1, ox0 + 24, bar_y + 17, pal.blue);
        b.fill(ox0 + 24, bar_y + 1, ox0 + 30, bar_y + 17, pal.gold);
        b.mini_right(ox1 - 6, bar_y + 1, b"95.1% IDLE HEADROOM (6,605 us FREE)", ox0 + 36, pal.ink2);
        b.mini(ox0, bar_y + 26, b"COMPILE 33us | RUN 265us | BLIT 41us | 0x41 112us", ox1, pal.focus);
    }

    // --- BAY 5: ENGELBART WHY? TRAIL + BEAT LEDGER ---
    draw_ssd_bar(b, b5, b"[2] WHY? TRAIL & LEDGER", b"4 us CSR BFS", pal.blue, false, pal);
    let wx0 = b5.x as usize + 12;
    let wx1 = (b5.x + b5.w) as usize - 10;
    let mut wy = b5.y as usize + 34;

    // Contract strip S_t -> I_t -> F GATE -> S_t KEPT
    b.fill(b5.x as usize + 1, wy, (b5.x + b5.w) as usize - 1, wy + 34, pal.well);
    b.hline(b5.x as usize, (b5.x + b5.w) as usize, wy + 34, pal.seam, 1);
    b.mini(wx0, wy + 9, b"S_t 0x0555 -> I_t 0xE004! -> WITHHELD -> S_t KEPT", wx1, pal.gold);
    wy += 42;

    let trails: [(&[u8], &[u8], u32); 5] = [
        (b"^ ANTECEDENT [L04]", b"const GUARD_BASE = 0xE000 (KPTI unmapped)", pal.blue),
        (b"> TRIGGER    [L17]", b"stage_addr(next_s) >= GUARD_BASE", pal.gold),
        (b"v CONSEQUENT [L18]", b"return withhold(Fault::Fence) -> PAGE+8=1", pal.red),
        (b"* OBJECTION  [L18]", b"Confirm goal P; fuel=0 identical receipt", pal.gold),
        (b"# PROVENANCE [#41]", b"Indelible AuditLog + O(1) rollback intact", pal.blue),
    ];
    for &(head, desc, col) in &trails {
        if wy + 38 > ((b5.y + b5.h) as usize).saturating_sub(110) { break; }
        b.vline(wx0, wy, wy + 32, col, 3);
        b.mini(wx0 + 10, wy, head, wx1, col);
        b.mini(wx0 + 10, wy + 17, desc, wx1, pal.ink2);
        wy += 42;
    }

    // Beat publication ledger at bottom of Bay 5
    let ly0 = ((b5.y + b5.h) as usize).saturating_sub(112);
    if ly0 > wy + 4 {
        b.hline(b5.x as usize, (b5.x + b5.w) as usize, ly0, pal.seam, 1);
        b.fill(b5.x as usize + 1, ly0 + 1, (b5.x + b5.w) as usize - 1, ly0 + 22, pal.subhdr_bg);
        b.mini(wx0, ly0 + 3, b"BEAT     S_t      I_t      S_{t+1}    PUB", wx1, pal.muted);
        let ledger: [(&[u8], u32, bool); 4] = [
            (b"0x003F   0x0148   0x0001   0x03D9     COMMIT", pal.muted, false),
            (b"0x0040   0x03D9   0x0001   0x0555     COMMIT", pal.muted, false),
            (b"0x0041   0x0555   0xE004!  0x0555     WITHHELD", pal.red, true),
            (b"0x0042   0x0555   0x0001   0x1000     COMMIT", pal.gold, false),
        ];
        for (i, &(line, col, hi)) in ledger.iter().enumerate() {
            let ry = ly0 + 24 + i * 21;
            if ry + 18 > (b5.y + b5.h) as usize { break; }
            if hi {
                b.fill(b5.x as usize + 1, ry, (b5.x + b5.w) as usize - 1, ry + 20, pal.sel_bg);
                b.vline(b5.x as usize + 1, ry, ry + 20, pal.red, 3);
            }
            b.mini(wx0, ry + 2, line, wx1, col);
        }
    }
}

// ============================================================================
// DESK D2: 3D HYBRID STUDIO (BOARD 03C — PURE-INTEGER BLACK HOLE + PLANET!)
// ============================================================================
#[inline(never)]
fn render_blackhole_viewport_band(
    b: &mut Band<'_>,
    vp: Rect,
    phase: u32,
    msaa_ring: bool,
    ab_split: bool,
) {
    let vx0 = vp.x as usize;
    let vy0 = vp.y as usize;
    let vw = vp.w as usize;
    let vh = vp.h as usize;
    let cy0 = vy0.max(b.y0);
    let cy1 = (vy0 + vh).min(b.y1);
    if cy0 >= cy1 || vw == 0 || vh == 0 {
        return;
    }

    let min_dim = vw.min(vh) as i32;
    let scale = ((min_dim * 42) / 100).max(64);
    let cx = (vx0 as i32) + (vw as i32 * 56) / 100;
    let cy = (vy0 as i32) + (vh as i32 * 43) / 100;

    let px_c = (vx0 as i32) + (vw as i32 * 26) / 100;
    let py_c = (vy0 as i32) + (vh as i32 * 74) / 100;
    let pr = ((min_dim * 155) / 1000).max(24);
    let split_x = vx0 + vw / 2;

    let ph = (phase & 255) as i32;

    for y in cy0..cy1 {
        let row = (y - b.y0) * b.w;
        let dy_px = (y as i32) - cy;
        let dy = idiv_pos(dy_px * 256, scale);
        let pdy_px = (y as i32) - py_c;
        let pdy = idiv_pos(pdy_px * 256, pr);
        let pdy2 = pdy * pdy;

        for x in vx0..(vx0 + vw).min(b.w) {
            let dx_px = (x as i32) - cx;
            let dx = idiv_pos(dx_px * 256, scale);
            let r2 = (dx * dx + dy * dy) as u32;
            let r = isqrt32(r2) as i32;

            // Deep obsidian space base
            let bg_glow = exp_gauss(r >> 1);
            let mut cr = 10 + ((bg_glow * 7) >> 8);
            let mut cg = 13 + ((bg_glow * 9) >> 8);
            let mut cb = 19 + ((bg_glow * 14) >> 8);

            // Crisp deterministic pinpoint starfield outside event horizon
            if r > 130 {
                let h = ((x as u32).wrapping_mul(374761393))
                    ^ ((y as u32).wrapping_mul(668265263))
                    ^ 0x9E37_79B9;
                let h2 = h.wrapping_mul(2246822519) >> 16;
                if (h2 & 0x0FFF) == 0 {
                    let br = 110 + ((h2 >> 12) as i32 & 127);
                    cr = br;
                    cg = (br * 246) >> 8;
                    cb = if (h & 3) == 0 { br } else { (br * 218) >> 8 };
                }
            }

            // Tilted accretion plane (-12.5 deg: cos=250/256, sin=56/256)
            let rx_t = (dx * 250 - dy * 56) >> 8;
            let ry_t = (dx * 56 + dy * 250) >> 8;
            let ry_flat = ry_t * 4;
            let disk_r = isqrt32((rx_t * rx_t + ry_flat * ry_flat) as u32) as i32;

            // Relativistic Doppler beaming (left side hotter bright gold/white; right side deeper vermilion)
            let abs_rx = iabs(rx_t);
            let doppler = iclamp(256 - idiv_pos(rx_t * 108, abs_rx + 140), 115, 396);

            // Accretion disk band + subtle pure-integer orbital swirl
            let d_prof = exp_gauss((disk_r - 200) * 2);
            let y_prof = exp_gauss(ry_flat);
            let swirl = 200 + ((isin256((r * 2) + (rx_t >> 1) + ph) * 56) >> 8);
            let disk_i = if r > 86 {
                ((((d_prof * y_prof) >> 8) * swirl) >> 8) * doppler >> 8
            } else {
                0
            };

            // Gravitationally lensed Einstein halo + sharp photon ring (4x enhanced if promoted or right of A/B split!)
            let hi_ring = msaa_ring || (ab_split && x >= split_x);
            let ring_halo = (exp_gauss((r - 108) * 6) * doppler) >> 8;
            let sharp_gain = if hi_ring { 340 } else { 255 };
            let sharp_photon = (exp_gauss((r - 95) * 24) * sharp_gain * doppler) >> 16;

            let fire = ((disk_i * 245) >> 8) + ((ring_halo * 165) >> 8) + sharp_photon;
            let fire_c = fire.min(540);

            // Byrne Mineral Fire Ramp: Deep Vermilion -> Burnished Gold -> Alabaster core
            let fr = (fire_c * 228) >> 8;
            let fg = ((fire_c * fire_c) >> 10).min(224);
            let fb = ((fire_c * fire_c * fire_c) >> 19).min(185);
            cr = (cr + fr).min(252);
            cg = (cg + fg).min(244);
            cb = (cb + fb).min(228);

            // Razor-smooth Event Horizon shadow (`r < 92`), with smooth optical fade (zero equatorial notch!)
            let eh_r = 92;
            if r < eh_r + 4 {
                let sh_a = iclamp((eh_r + 4 - r) * 64, 0, 256);
                let inv = 256 - sh_a;
                cr = (cr * inv + 10 * sh_a) >> 8;
                cg = (cg * inv + 12 * sh_a) >> 8;
                cb = (cb * inv + 16 * sh_a) >> 8;
            }

            // Foreground Lit Rocky Planet (lower-left — Rembrandt golden rim from black hole!)
            let pdx_px = (x as i32) - px_c;
            let pdx = idiv_pos(pdx_px * 256, pr);
            let pr2 = pdx * pdx + pdy2;
            if pr2 <= 82_000 {
                let pr_d = isqrt32(pr2 as u32) as i32; // 256 = planet radius
                // Outer warm atmospheric limb glow (continuous across silhouette edge — zero dark gap!)
                if pr_d >= 248 {
                    let limb = exp_gauss((pr_d - 255) * 16);
                    let lit_side = iclamp(pdx - pdy + 110, 0, 256);
                    let atmo = (limb * lit_side) >> 8;
                    cr = (cr + ((atmo * 105) >> 8)).min(252);
                    cg = (cg + ((atmo * 82) >> 8)).min(244);
                    cb = (cb + ((atmo * 68) >> 8)).min(232);
                }
                if pr_d <= 258 {
                    let pz2 = (65536 - pr2).max(0) as u32;
                    let pz = isqrt32(pz2) as i32;
                    // Light vector pointing toward black hole accretion disk (upper-right!)
                    let ndotl = iclamp((pdx * 174 - pdy * 148 + pz * 115) >> 8, 0, 256);
                    let fres = 256 - pz;
                    let rim = (((fres * fres) >> 8) * (ndotl + 32).min(256)) >> 8;
                    let band_mod = 224 + ((isin256((pdy * 3) + (isin256(pdx) >> 4)) * 32) >> 8);
                    let p_r = (18 + (((ndotl * 194) >> 8) * band_mod >> 8) + ((rim * 140) >> 8)).min(250);
                    let p_g = (22 + (((ndotl * 158) >> 8) * band_mod >> 8) + ((rim * 112) >> 8)).min(238);
                    let p_b = (32 + (((ndotl * 116) >> 8) * band_mod >> 8) + ((rim * 86) >> 8)).min(220);

                    let pa = iclamp((258 - pr_d) * 52, 0, 256);
                    let inv = 256 - pa;
                    cr = (cr * inv + p_r * pa) >> 8;
                    cg = (cg * inv + p_g * pa) >> 8;
                    cb = (cb * inv + p_b * pa) >> 8;
                }
            }

            // Optional A/B split hairline
            if ab_split && x == split_x {
                cr = 236; cg = 188; cb = 72;
            }

            b.buf[row + x] = pack_rgb(cr as u8, cg as u8, cb as u8, b.fmt);
        }
    }
}

#[inline(never)]
fn render_d2_band(
    b: &mut Band<'_>,
    plan: &ViewPlan,
    st: &StudioState,
    ramps: &[[u32; 256]; 8],
    pal: &Palette,
) {
    if plan.is_direct_fullscreen() {
        let vp = plan.bay(0).unwrap_or_else(Rect::empty);
        render_blackhole_viewport_band(b, vp, st.orbit_phase, st.msaa_ring, st.ab_split);
        b.mini(18, 14, b"DIRECT FULLSCREEN (Super+F) . 0 FLOAT . 0 GC . [F] EXIT . [X] X-RAY", vp.w as usize - 16, pal.gold);
        return;
    }

    let b0 = plan.bay(0).unwrap_or_else(Rect::empty);
    let b1 = plan.bay(1).unwrap_or_else(Rect::empty);

    // --- LEFT 1/2 TAPE COL: blackhole_scene.blang (HONEST 1x CFNT-COV8 12x26!) ---
    b.fill(b0.x as usize, b0.y as usize, (b0.x + b0.w) as usize, (b0.y + b0.h) as usize, pal.bg);
    b.outline(b0.x as usize, b0.y as usize, (b0.x + b0.w) as usize, (b0.y + b0.h) as usize, pal.seam, 1);
    draw_ssd_bar(b, b0, b"blackhole_scene.blang", b"1/2 TAPE COL 1 . L12:C24", pal.gold, false, pal);

    let ed_y0 = b0.y as usize + 26;
    let ed_y1 = ((b0.y + b0.h) as usize).saturating_sub(26);
    let gut_x = b0.x as usize + 46;
    let asm_x = if b0.w >= 720 { (b0.x + b0.w) as usize - 196 } else { (b0.x + b0.w) as usize - 120 };
    b.fill(b0.x as usize + 1, ed_y0, (b0.x + b0.w) as usize - 1, ed_y0 + 22, pal.subhdr_bg);
    b.hline(b0.x as usize, (b0.x + b0.w) as usize, ed_y0 + 22, pal.sub_seam, 1);
    b.vline(gut_x, ed_y0, ed_y1, pal.sub_seam, 1);
    b.vline(asm_x, ed_y0, ed_y1, pal.sub_seam, 1);
    b.mini(b0.x as usize + 12, ed_y0 + 3, b"LN", gut_x - 2, pal.muted);
    b.mini(gut_x + 10, ed_y0 + 3, b"1x CFNT-COV8 12x26 . PURE-INT 144Hz ORBITAL BEAT", asm_x - 4, pal.muted);
    b.mini(asm_x + 8, ed_y0 + 3, b"VERIFIED X86_64", (b0.x + b0.w) as usize - 4, pal.muted);

    let scene: [(bool, &[u8], &[u8], usize); 21] = [
        (false, b"// CreateEngine 3D - zero-GC, zero-float Q8 ray beat", b"; 0 x87/SSE", 0),
        (false, b"module blackhole_scene @cap(DirectScanout) {", b"; 144 Hz lock", 4),
        (false, b"  const SCHWARZSCHILD_R: q8 = 92;   // 0.36", b"", 3),
        (false, b"  const PHOTON_RING_R:   q8 = 95;   // 0.371", b"", 3),
        (false, b"  const DISK_DOPPLER:    q8 = 108;  // 0.42", b"", 5),
        (false, b"", b"", 0),
        (false, b"  pub beat fn step_orbit(s: OrbitState, dt: u32) {", b"step_orbit:", 2),
        (false, b"    requires dt <= 6944 && s.r >= 115,", b"  ; 144Hz bound", 4),
        (false, b"    goal s.energy_drift <= 1;", b"  ; fuel=0 gate", 5),
        (false, b"", b"", 0),
        (false, b"    let r2  = dx * dx + dy * dy;", b"  imul eax, eax", 1),
        (true,  b"    let r   = isqrt32(r2);          // exact int", b"  bsr  ecx, eax", 3),
        (false, b"    let dop = doppler_q8(rx_t, DISK_DOPPLER);", b"  cdq ; idiv", 1),
        (false, b"    let ph  = exp_gauss((r - PHOTON_RING_R) * 22);", b"  movzx eax,lut", 1),
        (false, b"", b"", 0),
        (false, b"    // Publish atomic U_RO slab to 3D Viewport", b"; zero-copy U_RO", 0),
        (false, b"    stage_commit(OrbitState { r, dop, ph });", b"  mov [r12], eax", 3),
        (false, b"  }", b"  ret", 1),
        (false, b"", b"", 0),
        (false, b"  pub beat fn shade_disk(fire: i32) -> Rgb {", b"shade_disk:", 2),
        (false, b"    emit_linear_rgb(byrne_mineral_fire(fire));", b"  pack_rgb ; ret", 5),
    ];
    let max_rows = ed_y1.saturating_sub(ed_y0 + 26) / CELL_H;
    for (i, &(act, code, asm, r_idx)) in scene.iter().take(max_rows).enumerate() {
        let cy = ed_y0 + 26 + i * CELL_H;
        if act {
            b.fill(b0.x as usize + 1, cy, (b0.x + b0.w) as usize - 1, cy + CELL_H, pal.sel_code);
            b.vline(b0.x as usize + 1, cy, cy + CELL_H, pal.gold, 3);
            b.vline(gut_x, cy, cy + CELL_H, pal.seam, 1);
            b.vline(asm_x, cy, cy + CELL_H, pal.seam, 1);
        }
        let mut nb = NumBuf::new();
        if i + 1 < 10 { nb.s(b"0"); }
        nb.u((i + 1) as u64);
        b.mini(b0.x as usize + 14, cy + 5, nb.as_bytes(), gut_x - 2, if act { pal.gold } else { pal.muted });
        if act {
            b.text_12x26_blend(gut_x + 8, cy, code, asm_x - 4, pal.focus);
        } else {
            b.text_12x26_ramp(gut_x + 8, cy, code, asm_x - 4, &ramps[r_idx]);
        }
        if !asm.is_empty() {
            b.mini(asm_x + 8, cy + 5, asm, (b0.x + b0.w) as usize - 6, if act { pal.gold } else { pal.muted });
        }
    }
    b.fill(b0.x as usize + 1, ed_y1, (b0.x + b0.w) as usize - 1, (b0.y + b0.h) as usize - 1, pal.subhdr_bg);
    b.hline(b0.x as usize, (b0.x + b0.w) as usize, ed_y1, pal.seam, 1);
    let mut tb = NumBuf::new();
    tb.s(b"FRAME ");
    tb.u(st.frames);
    tb.s(b" | RENDER ");
    tb.u(st.last_frame_us);
    tb.s(b" us | PHASE ");
    tb.u(st.orbit_phase as u64);
    b.mini(b0.x as usize + 10, ed_y1 + 5, tb.as_bytes(), (b0.x + b0.w) as usize - 140, pal.ink2);
    b.mini_right((b0.x + b0.w) as usize - 10, ed_y1 + 5, b"0 FLOAT . PURE INT", b0.x as usize + 220, pal.gold);

    // --- RIGHT 1/2 TAPE COL: LIVE 3D BLACK HOLE & PLANET VIEWPORT (FOCUSED!) ---
    b.outline(b1.x as usize, b1.y as usize, (b1.x + b1.w) as usize, (b1.y + b1.h) as usize, pal.seam, 1);
    draw_ssd_bar(b, b1, b"CREATE-ENGINE 3D . BLACK HOLE SCENE", b"1/2 TAPE COL 2 . [F] DIRECT", pal.red, true, pal);
    let vp = Rect { x: b1.x + 1, y: b1.y + 26, w: b1.w.saturating_sub(2), h: b1.h.saturating_sub(27) };
    render_blackhole_viewport_band(b, vp, st.orbit_phase, st.msaa_ring, st.ab_split);

    // Subtle minimal corner HUD directly over deep space (zero ugly text boxes!)
    let mode_tag: &[u8] = if st.ab_split {
        b"LIVE A/B SPLIT (BASE | 4x RING) . 0 FLOAT . U_RO SLAB #04"
    } else if st.msaa_ring {
        b"4x PHOTON RING PROMOTED . PURE-INT RAY . U_RO SLAB #04"
    } else {
        b"BASELINE PHOTON RING . PURE-INT RAY . U_RO SLAB #04"
    };
    b.mini(vp.x as usize + 14, vp.y as usize + 10, mode_tag, (vp.x + vp.w) as usize - 14, pal.gold);
    b.mini_right((vp.x + vp.w) as usize - 14, vp.y as usize + 30, b"CAP: DirectScanout + Frameless READY", vp.x as usize + 14, pal.blue);
    b.mini_right((vp.x + vp.w) as usize - 14, (vp.y + vp.h) as usize - 24, b"RING-3 KPTI ISOLATED . ZERO AMBIENT INPUT", vp.x as usize + 14, pal.muted);

    // --- USER-INVOKED FLOATING `Super+S` AI CLERK SCRATCHPAD (3-STATE: EXPANDED / COMPACT PILL / HIDDEN!) ---
    if st.clerk == ClerkState::CompactPill {
        // Non-obstructing 2-line pill parked flush in lower-left of Editor (ZERO 3D viewport overlap!)
        let pw = 456usize.min((b0.w as usize).saturating_sub(24));
        let ph = 54usize;
        let px0 = b0.x as usize + 12;
        let py0 = ed_y1.saturating_sub(ph + 8);
        let px1 = px0 + pw;
        let py1 = py0 + ph;
        b.outline(px0.saturating_sub(2), py0.saturating_sub(2), px1 + 2, py1 + 2, pal.moat, 1);
        b.fill(px0, py0, px1, py1, pal.hdr_bg);
        b.outline(px0.saturating_sub(1), py0.saturating_sub(1), px1 + 1, py1 + 1, pal.seam_hi, 1);
        b.hline(px0, px1, py0, pal.blue, 2);
        b.mini(px0 + 10, py0 + 7, b"CLERK PILL . 4x RING +0.24ms (73.9% FREE . PROVEN)", px1 - 8, pal.blue);
        b.mini(px0 + 10, py0 + 29, b"[A] Promote  [B] Keep  [S] Hide/Expand  CapLayoutOnly", px1 - 8, pal.ink2);
    } else if let Some(ov) = plan.overlay() {
        let fx0 = ov.x as usize;
        let fy0 = ov.y as usize;
        let fx1 = fx0 + ov.w as usize;
        let fy1 = fy0 + ov.h as usize;
        // 1 px dark recessed contrast moat (#10141A — never #000000!) + 1 px crisp neutral rim (#586676)
        b.outline(fx0.saturating_sub(2), fy0.saturating_sub(2), fx1 + 2, fy1 + 2, pal.moat, 1);
        b.fill(fx0, fy0, fx1, fy1, pal.bg);
        b.outline(fx0.saturating_sub(1), fy0.saturating_sub(1), fx1 + 1, fy1 + 1, pal.seam_hi, 1);
        draw_ssd_bar(b, ov, b"AI CLERK SCRATCHPAD (Super+S)", b"FLOAT . CapLayoutOnly", pal.blue, true, pal);

        let mut sy = fy0 + 36;
        b.mini(fx0 + 14, sy, b"MIXED-INITIATIVE CLERK . BLACK HOLE PHOTON RING", fx1 - 12, pal.blue);
        sy += 24;
        b.mini(fx0 + 14, sy, b"Pure-integer Q8 orbital + ray beat verified (0 float, 0 GC).", fx1 - 12, pal.ink);
        sy += 22;
        b.mini(fx0 + 14, sy, b"Tested 4x photon-ring crispness pass in isolated SCRATCH slab:", fx1 - 12, pal.ink);
        sy += 22;
        b.mini(fx0 + 22, sy, b"# Cost: +0.24 ms est. | 73.9% of 144 Hz headroom kept.", fx1 - 12, pal.gold);
        sy += 22;
        b.mini(fx0 + 22, sy, b"o Proof: energy_drift <= 1 holds (fuel=0 goal pass).", fx1 - 12, pal.blue);
        sy += 22;
        let mut cb = NumBuf::new();
        cb.s(b"! Verus CapTable[2]=");
        cb.hex4(st.caps.caps_of(2));
        cb.s(b" (LayoutONLY . Focus=0 Pixel=0)");
        b.mini(fx0 + 22, sy, cb.as_bytes(), fx1 - 12, pal.red);

        // Comparison strip inside floating Scratchpad
        let cmp_y = sy + 28;
        if cmp_y + 56 < fy1 - 40 {
            b.hline(fx0 + 1, fx1 - 1, cmp_y, pal.seam, 1);
            b.fill(fx0 + 1, cmp_y + 1, fx1 - 1, cmp_y + 54, pal.well);
            let mid = fx0 + (fx1 - fx0) / 2;
            b.vline(mid, cmp_y + 1, cmp_y + 54, pal.seam, 1);
            b.mini(fx0 + 14, cmp_y + 8, b"TRIAL A . BASELINE", mid - 6, if !st.msaa_ring { pal.gold } else { pal.muted });
            b.mini(fx0 + 14, cmp_y + 28, b"1x RING . 77.4% FREE", mid - 6, pal.ink);
            b.mini(mid + 14, cmp_y + 8, b"TRIAL B . 4x PHOTON RING", fx1 - 8, if st.msaa_ring { pal.gold } else { pal.muted });
            b.mini(mid + 14, cmp_y + 28, b"4x RING . 73.9% FREE", fx1 - 8, pal.focus);
        }

        // Bottom 1-stroke decision bar
        let act_y = fy1 - 40;
        b.hline(fx0 + 1, fx1 - 1, act_y, pal.blue, 2);
        b.fill(fx0 + 1, act_y + 2, fx1 - 1, fy1 - 1, pal.sel_bg);
        b.mini(fx0 + 14, act_y + 12, b"[A] Promote 4x  [B] Baseline  [C] A/B Split", fx1 - 92, pal.gold);
        b.mini_right(fx1 - 12, act_y + 12, b"[S] Hide", fx0 + 12, pal.muted);
    }
}

// ============================================================================
// KERNEL TRUSTED-PATH X-RAY & CAPABILITY AUDIT OVERLAY (`Super+Shift+Esc` / `x`)
// ============================================================================
#[inline(never)]
fn render_xray_band(b: &mut Band<'_>, st: &StudioState, pal: &Palette, sw: usize, sh: usize) {
    let ow = 720usize.min(sw - 64);
    let oh = 360usize.min(sh - 120);
    let x0 = (sw - ow) / 2;
    let y0 = (sh - oh) / 2;
    let x1 = x0 + ow;
    let y1 = y0 + oh;
    if b.y1 <= y0.saturating_sub(2) || b.y0 >= y1 + 2 {
        return;
    }
    b.outline(x0.saturating_sub(2), y0.saturating_sub(2), x1 + 2, y1 + 2, pal.moat, 1);
    b.fill(x0, y0, x1, y1, pal.bg);
    b.outline(x0.saturating_sub(1), y0.saturating_sub(1), x1 + 1, y1 + 1, pal.red, 2);

    b.fill(x0, y0, x1, y0 + 28, pal.red_fill);
    b.mini(x0 + 12, y0 + 6, b"KERNEL TRUSTED PATH . X-RAY CAPABILITY AUDIT (VERUS PROVED)", x1 - 80, 0xFCF8F4);
    b.mini_right(x1 - 12, y0 + 6, b"[X] CLOSE", x0 + 200, 0xFCF8F4);

    let mut y = y0 + 40;
    b.mini(x0 + 16, y, b"SOLE CAPABILITY MINT NON-ESCALATION TABLE (ui_view_proj.rs):", x1 - 16, pal.gold);
    y += 24;
    let labels: [(usize, &[u8]); 3] = [
        (0, b"View #0 (D1 Workstation) : Geom + Persist + GlobalHotkey"),
        (1, b"View #1 (D2 3D Viewport) : Geom + DirectScanout + Frameless"),
        (2, b"View #2 (AI Clerk)       : CapLayoutControl ONLY (Focus=0 Pixel=0)"),
    ];
    for &(vid, desc) in &labels {
        let mut nb = NumBuf::new();
        nb.hex4(st.caps.caps_of(vid));
        nb.s(b"  ");
        b.mini(x0 + 20, y, nb.as_bytes(), x0 + 90, pal.blue);
        b.mini(x0 + 84, y, desc, x1 - 16, pal.ink);
        y += 22;
    }

    y += 8;
    b.hline(x0 + 12, x1 - 12, y, pal.seam, 1);
    y += 10;
    let mut hd = NumBuf::new();
    hd.s(b"INDELIBLE AUDITLOG (MONOTONIC TOTAL=");
    hd.u(st.caps.audit_total());
    hd.s(b"  DENIED ESCALATIONS=");
    hd.u(st.denied_count);
    hd.s(b"):");
    b.mini(x0 + 16, y, hd.as_bytes(), x1 - 16, pal.red);
    y += 24;

    let n = st.caps.audit_len();
    let start = n.saturating_sub(7);
    for idx in start..n {
        if let Some(e) = st.caps.audit_entry(idx) {
            if y + 20 > y1 - 36 { break; }
            let kstr: &[u8] = match e.kind {
                AuditKind::BootGrant => b"BOOT_GRANT     ",
                AuditKind::TrustedPathGrant => b"TRUSTED_GRANT  ",
                AuditKind::Revoke => b"REVOKE         ",
                AuditKind::DeniedEscalation => b"DENIED_ESCALAT ",
                AuditKind::XRayToggle => b"XRAY_TOGGLE    ",
                AuditKind::Empty => b"EMPTY          ",
            };
            let mut nb = NumBuf::new();
            nb.s(b"#");
            nb.u(e.seq);
            nb.s(b"  ");
            nb.s(kstr);
            nb.s(b" view=");
            nb.u(e.view_id as u64);
            nb.s(b"  ");
            nb.hex4(e.old_caps);
            nb.s(b" -> ");
            nb.hex4(e.new_caps);
            let col = if e.kind == AuditKind::DeniedEscalation { pal.red } else { pal.ink2 };
            b.mini(x0 + 20, y, nb.as_bytes(), x1 - 16, col);
            y += 20;
        }
    }
    b.mini(x0 + 16, y1 - 24, b"[T] Test Untrusted App Escalation (Proved Refusal -> AuditLog)   [X] Exit X-Ray", x1 - 16, pal.gold);
}

#[inline(never)]
fn render_full_frame(rt: &KernelRuntime, m: &mut ConsoleMemory, st: &mut StudioState, hz: u64) {
    let t0 = rdtsc_serialized().raw();
    let g = rt.info().gop;
    let sw = g.h_res as usize;
    let sh = g.v_res as usize;
    let fmt = g.pixel_format;

    let plan_opt = match st.desk {
        DeskId::D1Workstation => ViewPlan::build_d1_workstation(g.h_res as u16, g.v_res as u16),
        _ => ViewPlan::build_d2_studio_3d(
            g.h_res as u16,
            g.v_res as u16,
            st.clerk == ClerkState::Expanded,
            st.direct_fullscreen,
        ),
    };
    let Some(plan) = plan_opt else {
        return;
    };

    let pal = st.pal();
    setup_studio_ramps(m, pal, fmt);

    let mut y0 = 0usize;
    while y0 < sh {
        let y1 = (y0 + 40).min(sh);
        let bh = y1 - y0;
        {
            let mut b = Band {
                buf: &mut m.band[..bh * sw],
                w: sw,
                y0,
                y1,
                fmt,
                bow_k: pal.bow_k,
            };
            b.fill(0, y0, sw, y1, pal.chassis);
            if !plan.is_direct_fullscreen() {
                draw_top_bar(&mut b, st, pal, sw);
                draw_bot_bar(&mut b, st, pal, sw, sh);
            }
            match plan.desk() {
                DeskId::D1Workstation => render_d1_band(&mut b, &plan, st, &m.body_ramps, &m.lines, &m.lengths, pal),
                _ => render_d2_band(&mut b, &plan, st, &m.body_ramps, pal),
            }
            if st.caps.xray_active() {
                render_xray_band(&mut b, st, pal, sw, sh);
            }
        }
        let _ = rt.blit_band(&m.band[..bh * sw], y0 as u32, y1 as u32);
        y0 = y1;
    }
    store_fence();

    let elapsed_us = rdtsc_serialized()
        .raw()
        .wrapping_sub(t0)
        .saturating_mul(1_000_000)
        / hz.max(1);
    st.frames += 1;
    st.last_frame_us = elapsed_us;
    if elapsed_us > st.max_frame_us {
        st.max_frame_us = elapsed_us;
    }
}

fn log_state(tag: &str, st: &StudioState) {
    log_str(tag);
    log_str(" desk=");
    log_str(if st.desk == DeskId::D1Workstation { "d1" } else { "d2" });
    log_str(" paper=");
    log_dec(st.paper as u64);
    log_str(" scratch=");
    log_dec(match st.clerk { ClerkState::Hidden => 0, ClerkState::CompactPill => 1, ClerkState::Expanded => 2 });
    log_str(" full=");
    log_dec(st.direct_fullscreen as u64);
    log_str(" xray=");
    log_dec(st.caps.xray_active() as u64);
    log_str(" caps0=");
    log_dec(st.caps.caps_of(0) as u64);
    log_str(" caps_clerk=");
    log_dec(st.caps.caps_of(2) as u64);
    log_str(" audit=");
    log_dec(st.caps.audit_total());
    log_str(" denied=");
    log_dec(st.denied_count);
    log_str(" ptr=");
    log_dec(st.pointer.x() as u64);
    log_str("x");
    log_dec(st.pointer.y() as u64);
    log_str(" frame_us=");
    log_dec(st.last_frame_us);
    log_str(" kstack=");
    log_dec(kstack_high_water());
    log_str("\n");
}

/// Interactive bare-metal Step 16 Swiss Drafting-Table Studio loop.
/// Returns `true` if the user triggered Reboot (F12 / Ctrl+Alt+Del), `false` for clean console return.
#[inline(never)]
pub fn run_studio(
    rt: &mut KernelRuntime,
    m: &mut ConsoleMemory,
    hz: u64,
    hv: bool,
    start_desk: DeskId,
    start_paper: bool,
) -> bool {
    let g = rt.info().gop;
    if g.h_res < 800 || g.v_res < 600 || g.h_res > 3840 || g.v_res > 2160 {
        log_str("STEP16_STUDIO_SKIP dims\n");
        return false;
    }
    let mut st = StudioState::new(start_desk, start_paper, g.h_res as u16, g.v_res as u16);
    render_full_frame(rt, m, &mut st, hz);
    log_state("STEP16_STUDIO_READY", &st);

    let idle_limit = hz.saturating_mul(if hv { 30 } else { 300 });
    let period = (hz / 1_000_000) * kernel_hal::kbd::POLL_PERIOD_US;
    let mut last_activity = rdtsc_serialized().raw();
    let mut target = last_activity.saturating_add(period);
    let mut clock = boot_guards::MonotonicClock::new(last_activity);

    loop {
        if m.keys.reboot {
            log_state("STEP16_STUDIO_EXIT", &st);
            return true;
        }
        let mut dirty = false;
        while let Some((ev, _, _)) = m.keys.pop() {
            last_activity = rdtsc_serialized().raw();
            match ev.ascii {
                b'q' | 27 => {
                    if st.caps.xray_active() {
                        st.caps.set_xray(false);
                        dirty = true;
                    } else if st.direct_fullscreen {
                        st.direct_fullscreen = false;
                        dirty = true;
                    } else {
                        log_state("STEP16_STUDIO_EXIT", &st);
                        return false;
                    }
                }
                b'1' => {
                    st.desk = DeskId::D1Workstation;
                    st.direct_fullscreen = false;
                    dirty = true;
                }
                b'2' => {
                    st.desk = DeskId::D2Studio3D;
                    st.direct_fullscreen = false;
                    dirty = true;
                }
                b'p' | b'P' => {
                    st.paper = !st.paper;
                    dirty = true;
                }
                b's' | b'S' => {
                    st.clerk = match st.clerk {
                        ClerkState::Expanded => ClerkState::CompactPill,
                        ClerkState::CompactPill => ClerkState::Hidden,
                        ClerkState::Hidden => ClerkState::Expanded,
                    };
                    dirty = true;
                }
                b'f' | b'F' => {
                    if st.desk != DeskId::D1Workstation {
                        st.direct_fullscreen = !st.direct_fullscreen;
                        dirty = true;
                    }
                }
                b'e' | b'E' => {
                    st.live_src_mode = !st.live_src_mode;
                    dirty = true;
                }
                b'a' | b'A' => {
                    st.msaa_ring = true;
                    st.ab_split = false;
                    dirty = true;
                }
                b'b' | b'B' => {
                    st.msaa_ring = false;
                    st.ab_split = false;
                    dirty = true;
                }
                b'c' | b'C' => {
                    st.ab_split = !st.ab_split;
                    dirty = true;
                }
                b'[' => {
                    if st.desk == DeskId::D1Workstation {
                        st.beat_sel = st.beat_sel.saturating_sub(1);
                    } else {
                        st.orbit_phase = st.orbit_phase.wrapping_sub(16);
                    }
                    dirty = true;
                }
                b']' => {
                    if st.desk == DeskId::D1Workstation {
                        st.beat_sel = (st.beat_sel + 1).min(64);
                    } else {
                        st.orbit_phase = st.orbit_phase.wrapping_add(16);
                    }
                    dirty = true;
                }
                b'x' | b'X' => {
                    let next = !st.caps.xray_active();
                    st.caps.set_xray(next);
                    if next {
                        // Exercise proved untrusted app self-escalation refusal live in X-Ray mode!
                        if !st.caps.try_untrusted_request(2, CAP_PIXEL_CAPTURE) {
                            st.denied_count += 1;
                        }
                    }
                    dirty = true;
                }
                b't' | b'T' => {
                    if !st.caps.try_untrusted_request(2, CAP_PIXEL_CAPTURE) {
                        st.denied_count += 1;
                    }
                    dirty = true;
                }
                _ => {}
            }
        }
        if dirty {
            render_full_frame(rt, m, &mut st, hz);
            log_state("STEP16_STUDIO_STATE", &st);
        }
        let now = rdtsc_serialized().raw();
        if now.wrapping_sub(last_activity) >= idle_limit {
            log_state("STEP16_STUDIO_EXIT", &st);
            return false;
        }
        if now < target {
            rt.wait_for_beat_target(&mut clock, target);
        } else {
            pause_spin();
        }
        target = rdtsc_serialized().raw().saturating_add(period);
        if m.keys.poll() {
            last_activity = rdtsc_serialized().raw();
        }
    }
}
