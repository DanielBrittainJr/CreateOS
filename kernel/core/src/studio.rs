//! CreateOS Studio — Pure-Integer Frosted-Glass Compositor & Live IDE (`#![forbid(unsafe_code)]`).
//!
//! Zero `unsafe`, zero floats, zero SIMD, zero heap allocation, zero `static mut`, stack frames <= 4,096 B.
//! Implements the vaxry / Hyprland frosted-glass pipeline + Step 17 live interactive workstation:
//!   - Cached `xray` Dual-Kawase blur pyramid (`240x150` packed in upper `m.band`, 0 extra RAM)
//!   - Q8 `blurfinish` (contrast 0.89, brightness 0.82, luma-preserving vibrancy +24%)
//!   - Deterministic position-invariant etched-glass anti-banding grain (`noise`)
//!   - Exact pure-integer `rounding_power = 4` squircle (superellipse) anti-aliased corners
//!   - Grounded exponential drop shadows (`render_power = 3`, 21-byte LUT)
//!   - Subtle `1 px` top/left glass specular catchlight + warm amber-to-bronze active focus border
//!   - Fast clipped dirty-rectangle partial redraws (`rt.blit_rect`) skipping unchanged 3D pixels
//!   - Live Editor typing (`INSERT` / `NORMAL`, caret, split/join lines, syntax highlight, error gutter)
//!   - Live `F5` / `Ctrl+R` / click compile & Ring-3 execution streaming receipts into frosted Console
//!   - Verus-verified `aux_ps2` PS/2 touchpad/mouse pointer cursor + full click hit-testing
#![forbid(unsafe_code)]

use crate::console::{
    compile_and_run_studio, dark_cov, load_app_buffer, StudioRunSummary, APPS, BOOT, COMPILE_US,
    DIRTY, ERROR, LINES, LOADED,
};
use crate::studio_fonts::{
    PropFont, DIN13_REG, DIN15_REG, DIN15_SEMI, JBM17_BOLD, JBM17_REG, JBM_H, JBM_W,
};
use aux_ps2::{AuxAction, AuxState};
use cfnt_cov::{blend_ch, pack_rgb};
use kbd_ps2::{KeyEvent, DELETE, DOWN, END, HOME, LEFT, PAGE_DOWN, PAGE_UP, RIGHT, UP};
use kernel_hal::{
    cpu::{log_dec, log_str, pause_spin, rdtsc_serialized, store_fence},
    paging::kstack_high_water,
    types::{ConsoleMemory, KernelRuntime},
};
use ui_view_proj::{
    AuditKind, BootPolicyToken, CapTable, DeskId, ViewPlan, BOOT_POLICY_MAGIC, CAP_DIRECT_SCANOUT,
    CAP_FRAMELESS, CAP_GLOBAL_HOTKEY, CAP_PIXEL_CAPTURE, CAP_SESSION_PERSIST, CAP_WINDOW_GEOMETRY,
};

// Band buffer split inside `ConsoleMemory.band` (`[u32; 153_600]`):
//   - `0..117_600`       : active render band (up to 30 rows at 4K, 40 rows at 1920x1200)
//   - `117_600..153_600` : `240 x 150` cached `xray` Dual-Kawase blurred backdrop (`36_000` u32s)
const BAND_SPLIT: usize = 117_600;
const BLUR_W: usize = 240;
const BLUR_H: usize = 150;
const ROW_H: usize = 28;
const CURSOR_W: usize = 14;
const CURSOR_H: usize = 20;

// Pure-integer 64-entry exp(-x^2) LUT scaled to 0..256 for x in [0.0, 3.0) (zero floats).
const EXP_LUT: [u16; 64] = [
    256, 255, 254, 251, 247, 242, 236, 230, 222, 214, 205, 196, 186, 176, 166, 155,
    145, 134, 124, 114, 104,  95,  86,  77,  69,  62,  55,  48,  42,  37,  32,  28,
     24,  20,  17,  15,  12,  10,   9,   7,   6,   5,   4,   3,   3,   2,   2,   1,
      1,   1,   1,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
];

// Quarter-wave sine LUT (0..64 -> 0..256)
const SIN_Q: [i16; 65] = [
      0,   6,  13,  19,  25,  31,  38,  44,  50,  56,  62,  68,  74,  80,  86,  92,
     98, 104, 109, 115, 121, 126, 132, 137, 142, 147, 152, 157, 162, 167, 172, 177,
    181, 185, 190, 194, 198, 202, 206, 209, 213, 216, 220, 223, 226, 229, 231, 234,
    237, 239, 241, 243, 245, 247, 248, 250, 251, 252, 253, 254, 255, 255, 256, 256,
    256,
];

// Grounded exponential shadow falloff LUT: round((1 - d/20)^3 * 144) for d in 0..=20
const SHADOW_LUT: [u8; 21] = [
    144, 123, 105, 88, 74, 61, 49, 40, 31, 24, 18, 13, 9, 6, 4, 2, 1, 0, 0, 0, 0,
];

// Crisp classic 12x18 pointer cursor (hotspot at (0,0); '#' = dark outline, 'O' = ivory fill).
const CURSOR_ART: [&[u8; 12]; 18] = [
    b"#...........",
    b"##..........",
    b"#O#.........",
    b"#OO#........",
    b"#OOO#.......",
    b"#OOOO#......",
    b"#OOOOO#.....",
    b"#OOOOOO#....",
    b"#OOOOOOO#...",
    b"#OOOOOOOO#..",
    b"#OOOOOOOOO#.",
    b"#OOOOOO####.",
    b"#OOO#OO#....",
    b"#OO#.#OO#...",
    b"#O#..#OO#...",
    b"##....#OO#..",
    b"#.....#OO#..",
    b".......##...",
];

// Wallpaper-harmonized warm palette (zero cold blue-navy, zero neon cyan!)
const COL_IVORY: u32    = 0xE4E0D6;
const COL_IVORY_HI: u32 = 0xF6F3EC;
const COL_MUTED: u32    = 0x8E8880;
const COL_DIM: u32      = 0x625E58;
const COL_AMBER: u32    = 0xD89E60;
const COL_GOLD: u32     = 0xDAB06C;
const COL_SAGE: u32     = 0x8CB27E;
const COL_ERR: u32      = 0xCC6258;
const COL_ERR_BG: u32   = 0x3A1E1B;
const COL_RULE: u32     = 0x3A3632;
const COL_PILL_BG: u32  = 0x2E261F;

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

fn isqrt64(n: u64) -> u64 {
    if n == 0 {
        return 0;
    }
    let mut bit: u64 = 1u64 << 62;
    while bit > n {
        bit >>= 2;
    }
    let mut rem = n;
    let mut res = 0u64;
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

/// Smooth linearly-interpolated pure-integer exp(-x^2) lookup (`d_q8` in Q8, 256 = 1.0).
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

#[inline(always)]
fn pcol(rgb: u32, fmt: u32) -> u32 {
    pack_rgb(
        ((rgb >> 16) & 255) as u8,
        ((rgb >> 8) & 255) as u8,
        (rgb & 255) as u8,
        fmt,
    )
}

#[inline(always)]
fn unpack_rgb(px: u32, fmt: u32) -> (u8, u8, u8) {
    if fmt == 1 {
        (((px >> 16) & 255) as u8, ((px >> 8) & 255) as u8, (px & 255) as u8)
    } else {
        ((px & 255) as u8, ((px >> 8) & 255) as u8, ((px >> 16) & 255) as u8)
    }
}

/// Dark-mode optical stem-compensated glyph blend via Verus-proved `blend_ch`.
#[inline(always)]
fn blend_glyph_px(dst: u32, fg_rgb: u32, cov: u8, fmt: u32) -> u32 {
    if cov == 0 {
        return dst;
    }
    if cov == 255 {
        return pcol(fg_rgb, fmt);
    }
    let eff = dark_cov(cov);
    let (dr, dg, db) = unpack_rgb(dst, fmt);
    let fr = ((fg_rgb >> 16) & 255) as u8;
    let fg = ((fg_rgb >> 8) & 255) as u8;
    let fb = (fg_rgb & 255) as u8;
    pack_rgb(blend_ch(dr, fr, eff), blend_ch(dg, fg, eff), blend_ch(db, fb, eff), fmt)
}

#[inline(always)]
fn mix_rgb_px(dst: u32, fg_r: i32, fg_g: i32, fg_b: i32, alpha_256: i32, fmt: u32) -> u32 {
    if alpha_256 <= 0 {
        return dst;
    }
    if alpha_256 >= 256 {
        return pack_rgb(
            iclamp(fg_r, 0, 255) as u8,
            iclamp(fg_g, 0, 255) as u8,
            iclamp(fg_b, 0, 255) as u8,
            fmt,
        );
    }
    let (dr, dg, db) = unpack_rgb(dst, fmt);
    let inv = 256 - alpha_256;
    let r = ((dr as i32) * inv + fg_r * alpha_256) >> 8;
    let g = ((dg as i32) * inv + fg_g * alpha_256) >> 8;
    let b = ((db as i32) * inv + fg_b * alpha_256) >> 8;
    pack_rgb(
        iclamp(r, 0, 255) as u8,
        iclamp(g, 0, 255) as u8,
        iclamp(b, 0, 255) as u8,
        fmt,
    )
}

// ============================================================================
// SHARED WORKSPACE GEOMETRY & DIRTY RECTANGLE QUEUE
// ============================================================================
#[derive(Copy, Clone)]
struct RectBox {
    x0: usize,
    y0: usize,
    x1: usize,
    y1: usize,
}

impl RectBox {
    const fn new(x0: usize, y0: usize, x1: usize, y1: usize) -> Self {
        Self { x0, y0, x1, y1 }
    }
    fn contains(&self, x: usize, y: usize) -> bool {
        x >= self.x0 && x < self.x1 && y >= self.y0 && y < self.y1
    }
    fn empty(&self) -> bool {
        self.x0 >= self.x1 || self.y0 >= self.y1
    }
    fn clip(&self, sw: usize, sh: usize) -> Self {
        Self {
            x0: self.x0.min(sw),
            y0: self.y0.min(sh),
            x1: self.x1.min(sw),
            y1: self.y1.min(sh),
        }
    }
    fn overlaps_or_near(&self, o: &Self) -> bool {
        self.x0 <= o.x1 + 8 && o.x0 <= self.x1 + 8 && self.y0 <= o.y1 + 8 && o.y0 <= self.y1 + 8
    }
    fn union(&self, o: &Self) -> Self {
        Self {
            x0: self.x0.min(o.x0),
            y0: self.y0.min(o.y0),
            x1: self.x1.max(o.x1),
            y1: self.y1.max(o.y1),
        }
    }
}

struct DirtyQueue {
    full: bool,
    rects: [RectBox; 4],
    len: usize,
}

impl DirtyQueue {
    fn new() -> Self {
        Self {
            full: false,
            rects: [RectBox::new(0, 0, 0, 0); 4],
            len: 0,
        }
    }
    fn any(&self) -> bool {
        self.full || self.len > 0
    }
    fn mark_full(&mut self) {
        self.full = true;
        self.len = 0;
    }
    fn push(&mut self, r: RectBox, sw: usize, sh: usize) {
        if self.full {
            return;
        }
        let cr = r.clip(sw, sh);
        if cr.empty() {
            return;
        }
        for i in 0..self.len {
            if self.rects[i].overlaps_or_near(&cr) {
                self.rects[i] = self.rects[i].union(&cr);
                return;
            }
        }
        if self.len < self.rects.len() {
            self.rects[self.len] = cr;
            self.len += 1;
        } else {
            self.rects[0] = self.rects[0].union(&cr);
        }
    }
}

#[derive(Copy, Clone)]
struct StudioGeom {
    sw: usize,
    sh: usize,
    top_l: RectBox,
    top_c: RectBox,
    top_r: RectBox,
    ed: RectBox,
    vp: RectBox,
    con: RectBox,
    vp_pill: RectBox,
    f5_pill: RectBox,
    code_x0: usize,
    code_y0: usize,
    vis_rows: usize,
}

impl StudioGeom {
    fn compute(sw: usize, sh: usize) -> Self {
        let by0 = 14usize;
        let by1 = 50usize;
        let c_w = 380usize.min(sw / 3);
        let c_x0 = (sw - c_w) / 2;
        let r_x1 = sw - 18;
        let r_x0 = r_x1.saturating_sub(304);

        let y_top = 66usize;
        let y_bot = sh - 18;
        let split_x = (sw * 54) / 100;
        let vp_bot = y_top + ((y_bot - y_top) * 56) / 100;

        let ed = RectBox::new(18, y_top, split_x, y_bot);
        let vp = RectBox::new(split_x + 16, y_top, sw - 18, vp_bot);
        let con = RectBox::new(split_x + 16, vp_bot + 16, sw - 18, y_bot);

        let pill_w = 304usize.min(vp.x1.saturating_sub(vp.x0 + 28));
        let vp_pill = RectBox::new(vp.x1 - 14 - pill_w, vp.y0 + 14, vp.x1 - 14, vp.y0 + 46);
        let f5_pill = RectBox::new(ed.x1.saturating_sub(96), ed.y0 + 10, ed.x1 - 20, ed.y0 + 38);

        let code_y0 = ed.y0 + 62;
        let vis_rows = ed.y1.saturating_sub(code_y0 + 16) / ROW_H;

        Self {
            sw,
            sh,
            top_l: RectBox::new(18, by0, 248, by1),
            top_c: RectBox::new(c_x0, by0, c_x0 + c_w, by1),
            top_r: RectBox::new(r_x0, by0, r_x1, by1),
            ed,
            vp,
            con,
            vp_pill,
            f5_pill,
            code_x0: ed.x0 + 78,
            code_y0,
            vis_rows,
        }
    }

    fn editor_line_rect(&self, scroll_top: usize, line_idx: usize) -> RectBox {
        if line_idx < scroll_top {
            return RectBox::new(0, 0, 0, 0);
        }
        let r = line_idx - scroll_top;
        if r >= self.vis_rows {
            return RectBox::new(0, 0, 0, 0);
        }
        let ry = self.code_y0 + r * ROW_H;
        RectBox::new(
            self.ed.x0 + 14,
            ry.saturating_sub(4),
            self.ed.x1 - 14,
            (ry + ROW_H).min(self.ed.y1 - 14),
        )
    }

    fn editor_body_rect(&self) -> RectBox {
        RectBox::new(self.ed.x0 + 14, self.ed.y0 + 48, self.ed.x1 - 6, self.ed.y1 - 14)
    }

    fn editor_header_rect(&self) -> RectBox {
        RectBox::new(self.ed.x0 + 14, self.ed.y0 + 6, self.ed.x1 - 14, self.ed.y0 + 49)
    }

    fn console_inner_rect(&self) -> RectBox {
        RectBox::new(self.con.x0 + 14, self.con.y0 + 10, self.con.x1 - 14, self.con.y1 - 14)
    }

    fn cursor_rect(&self, x: u16, y: u16) -> RectBox {
        let px = x as usize;
        let py = y as usize;
        RectBox::new(px, py, (px + CURSOR_W).min(self.sw), (py + CURSOR_H).min(self.sh))
    }

    fn launcher_rect(&self) -> RectBox {
        let lw = 640usize.min(self.sw.saturating_sub(80));
        let lh = 496usize.min(self.sh.saturating_sub(96));
        let lx0 = (self.sw - lw) / 2;
        let ly0 = (self.sh - lh) / 2 - 12;
        RectBox::new(lx0, ly0, lx0 + lw, ly0 + lh)
    }

    fn perms_rect(&self) -> RectBox {
        let dw = 720usize.min(self.sw.saturating_sub(80));
        let dh = 396usize.min(self.sh.saturating_sub(120));
        let x0 = (self.sw - dw) / 2;
        let y0 = (self.sh - dh) / 2;
        RectBox::new(x0, y0, x0 + dw, y0 + dh)
    }
}

// ============================================================================
// SMOOTH Q10 PURE-INTEGER BLACK HOLE & PLANET BACKDROP + CACHED XRAY BLUR
// ============================================================================
#[derive(Copy, Clone)]
struct SceneCfg {
    cx: i32,
    cy: i32,
    scale: i32,
    px_c: i32,
    py_c: i32,
    pr: i32,
    dust_cx: i32,
    dust_cy: i32,
    dust_rx: i32,
    dust_ry: i32,
    phase: i32,
    hi_ring: bool,
    ab_split: bool,
    split_x: i32,
    stars: bool,
}

fn make_scene_cfg(
    vw: usize,
    vh: usize,
    workspace_mode: bool,
    phase: u32,
    hi_ring: bool,
    ab_split: bool,
    stars: bool,
) -> SceneCfg {
    let min_dim = vw.min(vh) as i32;
    let (cx_p, cy_p, px_p, py_p, sc_p, pr_p) = if workspace_mode {
        (77, 31, 63, 46, 37, 120)
    } else {
        (58, 45, 26, 73, 43, 145)
    };
    SceneCfg {
        cx: ((vw as i32) * cx_p) / 100,
        cy: ((vh as i32) * cy_p) / 100,
        scale: ((min_dim * sc_p) / 100).max(24),
        px_c: ((vw as i32) * px_p) / 100,
        py_c: ((vh as i32) * py_p) / 100,
        pr: ((min_dim * pr_p) / 1000).max(10),
        dust_cx: ((vw as i32) * 24) / 100,
        dust_cy: ((vh as i32) * 48) / 100,
        dust_rx: ((vw as i32) * 34) / 100,
        dust_ry: ((vh as i32) * 42) / 100,
        phase: (phase & 255) as i32,
        hi_ring,
        ab_split,
        split_x: (vw as i32) / 2,
        stars,
    }
}

/// Evaluate one smooth Q10-precision pure-integer Black Hole & Planet pixel `(r, g, b)`.
#[inline(always)]
fn eval_scene_rgb(x: i32, y: i32, c: &SceneCfg) -> (u8, u8, u8) {
    let dx10 = idiv_pos((x - c.cx) * 1024, c.scale);
    let dy10 = idiv_pos((y - c.cy) * 1024, c.scale);
    let r2_20 = (dx10 as i64) * (dx10 as i64) + (dy10 as i64) * (dy10 as i64);
    let r10 = isqrt64(r2_20 as u64) as i32;
    let r8 = r10 >> 2;
    let dx = dx10 >> 2;
    let dy = dy10 >> 2;

    let bg_glow = exp_gauss(r8 >> 1);
    let mut cr = 10 + ((bg_glow * 12) >> 8);
    let mut cg = 9 + ((bg_glow * 9) >> 8);
    let mut cb = 10 + ((bg_glow * 9) >> 8);

    if c.stars && r10 > 530 {
        let h = ((x as u32).wrapping_mul(374761393))
            ^ ((y as u32).wrapping_mul(668265263))
            ^ 0x9E37_79B9;
        let h2 = h.wrapping_mul(2246822519) >> 16;
        if (h2 & 0x0FFF) == 0 {
            let br = 96 + ((h2 >> 12) as i32 & 127);
            cr = br;
            cg = (br * 246) >> 8;
            cb = (br * 232) >> 8;
        }
    }

    let rx_t = (dx * 249 - dy * 58) >> 8;
    let ry_t = (dx * 58 + dy * 249) >> 8;
    let ry_flat = ry_t * 4;
    let disk_r = isqrt32((rx_t * rx_t + ry_flat * ry_flat) as u32) as i32;

    let abs_rx = iabs(rx_t);
    let doppler = iclamp(256 - idiv_pos(rx_t * 108, abs_rx + 140), 115, 396);

    let d_prof = exp_gauss(((disk_r - 210) * 19) / 10);
    let y_prof = exp_gauss(ry_flat);
    let swirl = 204 + ((isin256((r8 * 2) + (rx_t >> 1) + c.phase) * 52) >> 8);
    let inner_fade = iclamp((r10 - 352) * 7, 0, 256);
    let disk_i = ((((((d_prof * y_prof) >> 8) * swirl) >> 8) * doppler) >> 8) * inner_fade >> 8;

    let ddx = idiv_pos((x - c.dust_cx) * 256, c.dust_rx.max(1));
    let ddy = idiv_pos((y - c.dust_cy) * 256, c.dust_ry.max(1));
    let dr = isqrt32((ddx * ddx + ddy * ddy) as u32) as i32;
    let dust = (exp_gauss(dr) * 56) >> 8;

    let hi = c.hi_ring || (c.ab_split && x >= c.split_x);
    let ring_halo = (exp_gauss(((r10 - 426) * 3) >> 1) * doppler) >> 8;
    let sharp_gain = if hi { 348 } else { 270 };
    let sharp_photon = (exp_gauss((r10 - 377) * 8) * sharp_gain * doppler) >> 16;

    let fire = (((disk_i * 255) >> 8) + ((ring_halo * 168) >> 8) + sharp_photon + dust).min(540);
    let fr = (fire * 228) >> 8;
    let fg = ((fire * fire) >> 10).min(228);
    let fb = ((fire * fire * fire) >> 19).min(192);
    cr = (cr + fr).min(252);
    cg = (cg + fg).min(244);
    cb = (cb + fb).min(230);

    let eh_r10 = 366;
    if r10 < eh_r10 + 12 {
        let sh_a = iclamp((eh_r10 + 12 - r10) * 18, 0, 256);
        let inv = 256 - sh_a;
        cr = (cr * inv + 7 * sh_a) >> 8;
        cg = (cg * inv + 7 * sh_a) >> 8;
        cb = (cb * inv + 8 * sh_a) >> 8;
    }

    let pdx10 = idiv_pos((x - c.px_c) * 1024, c.pr);
    let pdy10 = idiv_pos((y - c.py_c) * 1024, c.pr);
    let pr2_20 = (pdx10 as i64) * (pdx10 as i64) + (pdy10 as i64) * (pdy10 as i64);
    if pr2_20 <= 1_300_000 {
        let pr10 = isqrt64(pr2_20 as u64) as i32;
        let pdx = pdx10 >> 2;
        let pdy = pdy10 >> 2;
        if pr10 >= 960 {
            let limb = exp_gauss((pr10 - 1024) * 4);
            let lit_side = iclamp(pdx - pdy + 110, 0, 256);
            let atmo = (limb * lit_side) >> 8;
            cr = (cr + ((atmo * 116) >> 8)).min(252);
            cg = (cg + ((atmo * 86) >> 8)).min(244);
            cb = (cb + ((atmo * 68) >> 8)).min(232);
        }
        if pr10 <= 1036 {
            let pr2_16 = ((pdx * pdx + pdy * pdy) as i32).min(65536);
            let pz = isqrt32((65536 - pr2_16).max(0) as u32) as i32;
            let ndotl = iclamp((pdx * 172 - pdy * 150 + pz * 115) >> 8, 0, 256);
            let fres = 256 - pz;
            let rim = (((fres * fres) >> 8) * (ndotl + 34).min(256)) >> 8;
            let band_mod = 222 + ((isin256((pdy * 3) + (isin256(pdx) >> 4)) * 34) >> 8);
            let p_r = (16 + (((ndotl * 198) >> 8) * band_mod >> 8) + ((rim * 144) >> 8)).min(248);
            let p_g = (17 + (((ndotl * 162) >> 8) * band_mod >> 8) + ((rim * 112) >> 8)).min(236);
            let p_b = (20 + (((ndotl * 124) >> 8) * band_mod >> 8) + ((rim * 84) >> 8)).min(218);

            let pa = iclamp((1036 - pr10) * 18, 0, 256);
            let inv = 256 - pa;
            cr = (cr * inv + p_r * pa) >> 8;
            cg = (cg * inv + p_g * pa) >> 8;
            cb = (cb * inv + p_b * pa) >> 8;
        }
    }

    if c.ab_split && x == c.split_x {
        return (216, 158, 96);
    }
    (cr as u8, cg as u8, cb as u8)
}

/// Build the cached `240 x 150` `xray` Dual-Kawase blurred + `blurfinish` backdrop (zero extra RAM!).
#[inline(never)]
fn rebuild_xray_blur(blur: &mut [u32], workspace_mode: bool, phase: u32, hi_ring: bool) {
    let cfg = make_scene_cfg(BLUR_W, BLUR_H, workspace_mode, phase, hi_ring, false, false);
    for y in 0..BLUR_H {
        let row = y * BLUR_W;
        for x in 0..BLUR_W {
            let (r, g, b) = eval_scene_rgb(x as i32, y as i32, &cfg);
            blur[row + x] = ((r as u32) << 16) | ((g as u32) << 8) | (b as u32);
        }
    }

    let mut tmp_row = [0u32; BLUR_W];
    let mut tmp_col = [0u32; BLUR_H];
    for pass in 0..3usize {
        let rad = if pass == 0 { 2usize } else if pass == 1 { 4usize } else { 6usize };
        for y in 0..BLUR_H {
            let row = y * BLUR_W;
            for x in 0..BLUR_W {
                let xm2 = x.saturating_sub(rad * 2);
                let xm1 = x.saturating_sub(rad);
                let xp1 = (x + rad).min(BLUR_W - 1);
                let xp2 = (x + rad * 2).min(BLUR_W - 1);
                let c0 = blur[row + xm2];
                let c1 = blur[row + xm1];
                let c2 = blur[row + x];
                let c3 = blur[row + xp1];
                let c4 = blur[row + xp2];
                let r = (((c0 >> 16) & 255) + 2 * ((c1 >> 16) & 255) + 2 * ((c2 >> 16) & 255) + 2 * ((c3 >> 16) & 255) + ((c4 >> 16) & 255) + 4) >> 3;
                let g = (((c0 >> 8) & 255) + 2 * ((c1 >> 8) & 255) + 2 * ((c2 >> 8) & 255) + 2 * ((c3 >> 8) & 255) + ((c4 >> 8) & 255) + 4) >> 3;
                let b = ((c0 & 255) + 2 * (c1 & 255) + 2 * (c2 & 255) + 2 * (c3 & 255) + (c4 & 255) + 4) >> 3;
                tmp_row[x] = (r << 16) | (g << 8) | b;
            }
            for x in 0..BLUR_W {
                blur[row + x] = tmp_row[x];
            }
        }
        for x in 0..BLUR_W {
            for y in 0..BLUR_H {
                let ym2 = y.saturating_sub(rad * 2);
                let ym1 = y.saturating_sub(rad);
                let yp1 = (y + rad).min(BLUR_H - 1);
                let yp2 = (y + rad * 2).min(BLUR_H - 1);
                let c0 = blur[ym2 * BLUR_W + x];
                let c1 = blur[ym1 * BLUR_W + x];
                let c2 = blur[y * BLUR_W + x];
                let c3 = blur[yp1 * BLUR_W + x];
                let c4 = blur[yp2 * BLUR_W + x];
                let r = (((c0 >> 16) & 255) + 2 * ((c1 >> 16) & 255) + 2 * ((c2 >> 16) & 255) + 2 * ((c3 >> 16) & 255) + ((c4 >> 16) & 255) + 4) >> 3;
                let g = (((c0 >> 8) & 255) + 2 * ((c1 >> 8) & 255) + 2 * ((c2 >> 8) & 255) + 2 * ((c3 >> 8) & 255) + ((c4 >> 8) & 255) + 4) >> 3;
                let b = ((c0 & 255) + 2 * (c1 & 255) + 2 * (c2 & 255) + 2 * (c3 & 255) + (c4 & 255) + 4) >> 3;
                tmp_col[y] = (r << 16) | (g << 8) | b;
            }
            for y in 0..BLUR_H {
                blur[y * BLUR_W + x] = tmp_col[y];
            }
        }
    }

    for p in blur.iter_mut().take(BLUR_W * BLUR_H) {
        let raw = *p;
        let mut r = ((raw >> 16) & 255) as i32;
        let mut g = ((raw >> 8) & 255) as i32;
        let mut b = (raw & 255) as i32;
        r = iclamp((((((r - 128) * 228) >> 8) + 128) * 210) >> 8, 0, 255);
        g = iclamp((((((g - 128) * 228) >> 8) + 128) * 210) >> 8, 0, 255);
        b = iclamp((((((b - 128) * 228) >> 8) + 128) * 210) >> 8, 0, 255);
        let luma = (77 * r + 150 * g + 29 * b) >> 8;
        r = iclamp(luma + (((r - luma) * 317) >> 8), 0, 255);
        g = iclamp(luma + (((g - luma) * 317) >> 8), 0, 255);
        b = iclamp(luma + (((b - luma) * 317) >> 8), 0, 255);
        *p = ((r as u32) << 16) | ((g as u32) << 8) | (b as u32);
    }
}

/// Pure-integer bilinear upsample from the `240 x 150` cached Dual-Kawase blur buffer.
#[inline(always)]
fn sample_blur(blur: &[u32], x: usize, y: usize, sw: usize, sh: usize) -> (i32, i32, i32) {
    let u = ((x * (BLUR_W - 1)) << 8) / sw.saturating_sub(1).max(1);
    let v = ((y * (BLUR_H - 1)) << 8) / sh.saturating_sub(1).max(1);
    let xi = (u >> 8).min(BLUR_W - 2);
    let yi = (v >> 8).min(BLUR_H - 2);
    let fx = (u & 255) as i32;
    let fy = (v & 255) as i32;
    let ifx = 256 - fx;
    let ify = 256 - fy;

    let r0 = yi * BLUR_W + xi;
    let r1 = (yi + 1) * BLUR_W + xi;
    let c00 = blur[r0];
    let c10 = blur[r0 + 1];
    let c01 = blur[r1];
    let c11 = blur[r1 + 1];

    let w00 = (ifx * ify) >> 8;
    let w10 = (fx * ify) >> 8;
    let w01 = (ifx * fy) >> 8;
    let w11 = (fx * fy) >> 8;

    let r = (((c00 >> 16) & 255) as i32 * w00
        + ((c10 >> 16) & 255) as i32 * w10
        + ((c01 >> 16) & 255) as i32 * w01
        + ((c11 >> 16) & 255) as i32 * w11) >> 8;
    let g = (((c00 >> 8) & 255) as i32 * w00
        + ((c10 >> 8) & 255) as i32 * w10
        + ((c01 >> 8) & 255) as i32 * w01
        + ((c11 >> 8) & 255) as i32 * w11) >> 8;
    let b = ((c00 & 255) as i32 * w00
        + (c10 & 255) as i32 * w10
        + (c01 & 255) as i32 * w01
        + (c11 & 255) as i32 * w11) >> 8;
    (r, g, b)
}

/// Exact pure-integer Hyprland `rounding_power = 4.0` superellipse signed distance in Q4 (16 = 1.0 px).
#[inline(always)]
fn squircle_sd_q4(x: i32, y: i32, x0: i32, y0: i32, x1: i32, y1: i32, r: i32) -> i32 {
    let dx_l = x0 - x;
    let dx_r = x - x1;
    let dy_t = y0 - y;
    let dy_b = y - y1;
    let dx = if dx_l > dx_r { dx_l } else { dx_r };
    let dy = if dy_t > dy_b { dy_t } else { dy_b };
    let qx = dx + r;
    let qy = dy + r;
    if qx > 0 && qy > 0 {
        let a = (qx as u64) * 16;
        let b = (qy as u64) * 16;
        let a2 = a * a;
        let b2 = b * b;
        let s4 = a2 * a2 + b2 * b2;
        let d_q4 = isqrt32(isqrt64(s4) as u32) as i32;
        d_q4 - r * 16
    } else {
        (if dx > dy { dx } else { dy }) * 16
    }
}

struct Band<'a> {
    buf: &'a mut [u32],
    blur: &'a [u32],
    sw: usize,
    sh: usize,
    x0: usize,
    x1: usize,
    y0: usize,
    y1: usize,
    fmt: u32,
}

impl Band<'_> {
    fn intersects(&self, x0: usize, y0: usize, x1: usize, y1: usize) -> bool {
        x0 < self.x1 && x1 > self.x0 && y0 < self.y1 && y1 > self.y0
    }

    fn fill(&mut self, x0: usize, y0: usize, x1: usize, y1: usize, rgb: u32) {
        let cy0 = y0.max(self.y0);
        let cy1 = y1.min(self.y1);
        let cx0 = x0.max(self.x0).min(self.sw);
        let cx1 = x1.min(self.x1).min(self.sw);
        if cy0 >= cy1 || cx0 >= cx1 {
            return;
        }
        let px = pcol(rgb, self.fmt);
        for y in cy0..cy1 {
            let row = (y - self.y0) * self.sw;
            self.buf[row + cx0..row + cx1].fill(px);
        }
    }

    fn hline(&mut self, x0: usize, x1: usize, y: usize, rgb: u32, t: usize) {
        self.fill(x0, y, x1, y + t, rgb);
    }

    fn vline(&mut self, x: usize, y0: usize, y1: usize, rgb: u32, t: usize) {
        self.fill(x, y0, x + t, y1, rgb);
    }

    fn fill_rounded(&mut self, x0: usize, y0: usize, x1: usize, y1: usize, r: i32, rgb: u32) {
        let cy0 = y0.max(self.y0);
        let cy1 = y1.min(self.y1);
        let cx0 = x0.max(self.x0).min(self.sw);
        let cx1 = x1.min(self.x1).min(self.sw);
        if cy0 >= cy1 || cx0 >= cx1 {
            return;
        }
        let fr = ((rgb >> 16) & 255) as i32;
        let fg = ((rgb >> 8) & 255) as i32;
        let fb = (rgb & 255) as i32;
        let solid = pcol(rgb, self.fmt);
        for y in cy0..cy1 {
            let row = (y - self.y0) * self.sw;
            let in_y_mid = (y as i32) >= (y0 as i32) + r && (y as i32) <= (y1 as i32) - r;
            if in_y_mid {
                self.buf[row + cx0..row + cx1].fill(solid);
            } else {
                for x in cx0..cx1 {
                    let sd = squircle_sd_q4(
                        x as i32,
                        y as i32,
                        x0 as i32,
                        y0 as i32,
                        x1 as i32 - 1,
                        y1 as i32 - 1,
                        r,
                    );
                    if sd <= -8 {
                        self.buf[row + x] = solid;
                    } else if sd < 8 {
                        let a = ((8 - sd) * 16).min(256);
                        self.buf[row + x] = mix_rgb_px(self.buf[row + x], fr, fg, fb, a, self.fmt);
                    }
                }
            }
        }
    }

    fn outline_rounded(&mut self, x0: usize, y0: usize, x1: usize, y1: usize, r: i32, rgb: u32) {
        let cy0 = y0.max(self.y0);
        let cy1 = y1.min(self.y1);
        let cx0 = x0.max(self.x0).min(self.sw);
        let cx1 = x1.min(self.x1).min(self.sw);
        if cy0 >= cy1 || cx0 >= cx1 {
            return;
        }
        let fr = ((rgb >> 16) & 255) as i32;
        let fg = ((rgb >> 8) & 255) as i32;
        let fb = (rgb & 255) as i32;
        for y in cy0..cy1 {
            let row = (y - self.y0) * self.sw;
            for x in cx0..cx1 {
                let sd = squircle_sd_q4(
                    x as i32,
                    y as i32,
                    x0 as i32,
                    y0 as i32,
                    x1 as i32 - 1,
                    y1 as i32 - 1,
                    r,
                );
                let ad = iabs(sd);
                if ad < 12 {
                    let a = ((12 - ad) * 20).min(220);
                    self.buf[row + x] = mix_rgb_px(self.buf[row + x], fr, fg, fb, a, self.fmt);
                }
            }
        }
    }

    fn dot(&mut self, cx: usize, cy: usize, r: i32, rgb: u32) {
        let x0 = cx.saturating_sub(r as usize + 1).max(self.x0);
        let x1 = (cx + r as usize + 2).min(self.x1);
        let y0 = cy.saturating_sub(r as usize + 1).max(self.y0);
        let y1 = (cy + r as usize + 2).min(self.y1);
        if y0 >= y1 || x0 >= x1 {
            return;
        }
        let fr = ((rgb >> 16) & 255) as i32;
        let fg = ((rgb >> 8) & 255) as i32;
        let fb = (rgb & 255) as i32;
        let r_q4 = r * 16;
        for y in y0..y1 {
            let row = (y - self.y0) * self.sw;
            let dy = (y as i32 - cy as i32) * 16;
            for x in x0..x1 {
                let dx = (x as i32 - cx as i32) * 16;
                let d = isqrt32((dx * dx + dy * dy) as u32) as i32;
                if d <= r_q4 - 8 {
                    self.buf[row + x] = pcol(rgb, self.fmt);
                } else if d < r_q4 + 8 {
                    let a = ((r_q4 + 8 - d) * 16).min(256);
                    self.buf[row + x] = mix_rgb_px(self.buf[row + x], fr, fg, fb, a, self.fmt);
                }
            }
        }
    }

    /// Composite a Hyprland-grade frosted glass squircle panel clipped to `self.x0..self.x1, self.y0..self.y1`.
    #[inline(never)]
    fn frosted_panel(
        &mut self,
        x0: usize,
        y0: usize,
        x1: usize,
        y1: usize,
        radius: i32,
        tint_alpha_256: i32,
        active_border: bool,
        clear_interior: bool,
        shadow_pad: usize,
    ) {
        let sx0 = x0.saturating_sub(shadow_pad).max(self.x0);
        let sy0 = y0.saturating_sub(shadow_pad).max(self.y0);
        let sx1 = (x1 + shadow_pad).min(self.x1);
        let sy1 = (y1 + shadow_pad + 6).min(self.y1);
        if sy0 >= sy1 || sx0 >= sx1 {
            return;
        }

        let ix0 = x0 as i32;
        let iy0 = y0 as i32;
        let ix1 = (x1 as i32) - 1;
        let iy1 = (y1 as i32) - 1;
        let pw = (x1.saturating_sub(x0)).max(1) as i32;
        let ph = (y1.saturating_sub(y0)).max(1) as i32;
        let tint_inv = 256 - tint_alpha_256;

        let tr = 21i32;
        let tg = 20i32;
        let tb = 19i32;

        for y in sy0..sy1 {
            let row = (y - self.y0) * self.sw;
            let iy = y as i32;
            let in_strict_y = iy >= iy0 + radius + 2 && iy <= iy1 - radius - 2;

            for x in sx0..sx1 {
                let ix = x as i32;

                if in_strict_y && ix >= ix0 + radius + 2 && ix <= ix1 - radius - 2 {
                    if !clear_interior {
                        let (br, bg, bb) = sample_blur(self.blur, x, y, self.sw, self.sh);
                        let h = ((x as u32).wrapping_mul(374761393)
                            ^ (y as u32).wrapping_mul(668265263))
                            >> 16;
                        let grain = ((h & 7) as i32) - 3;
                        let gr = iclamp(((br * tint_inv + tr * tint_alpha_256) >> 8) + grain, 0, 255);
                        let gg = iclamp(((bg * tint_inv + tg * tint_alpha_256) >> 8) + grain, 0, 255);
                        let gb = iclamp(((bb * tint_inv + tb * tint_alpha_256) >> 8) + grain, 0, 255);
                        self.buf[row + x] = pack_rgb(gr as u8, gg as u8, gb as u8, self.fmt);
                    }
                    continue;
                }

                let sd = squircle_sd_q4(ix, iy, ix0, iy0, ix1, iy1, radius);

                if sd > -8 && shadow_pad > 0 {
                    let sd_sh = squircle_sd_q4(ix, iy - 6, ix0, iy0, ix1, iy1, radius);
                    if sd_sh >= 0 {
                        let d_px = (sd_sh >> 4) as usize;
                        if d_px < SHADOW_LUT.len() {
                            let sh_a = SHADOW_LUT[d_px] as i32;
                            if sh_a > 0 {
                                let out_w = if sd >= 8 { 256 } else { (sd + 8) * 16 };
                                let eff_a = (sh_a * out_w) >> 8;
                                if eff_a > 0 {
                                    self.buf[row + x] =
                                        mix_rgb_px(self.buf[row + x], 0, 0, 0, eff_a, self.fmt);
                                }
                            }
                        }
                    }
                }

                if sd < 8 && !clear_interior {
                    let fill_a = if sd <= -8 { 256 } else { (8 - sd) * 16 };
                    let (br, bg, bb) = sample_blur(self.blur, x, y, self.sw, self.sh);
                    let h = ((x as u32).wrapping_mul(374761393)
                        ^ (y as u32).wrapping_mul(668265263))
                        >> 16;
                    let grain = ((h & 7) as i32) - 3;
                    let gr = iclamp(((br * tint_inv + tr * tint_alpha_256) >> 8) + grain, 0, 255);
                    let gg = iclamp(((bg * tint_inv + tg * tint_alpha_256) >> 8) + grain, 0, 255);
                    let gb = iclamp(((bb * tint_inv + tb * tint_alpha_256) >> 8) + grain, 0, 255);
                    if fill_a >= 256 {
                        self.buf[row + x] = pack_rgb(gr as u8, gg as u8, gb as u8, self.fmt);
                    } else {
                        self.buf[row + x] =
                            mix_rgb_px(self.buf[row + x], gr, gg, gb, fill_a, self.fmt);
                    }
                }

                if sd >= -34 && sd <= -10 {
                    let spec_w = 12 - iabs(sd + 22);
                    if spec_w > 0 && iy < iy0 + (ph / 2) {
                        let top_fade =
                            iclamp(256 - idiv_pos((iy - iy0) * 512, ph.max(1)), 0, 256);
                        let sa = (spec_w * top_fade) >> 7;
                        if sa > 0 {
                            self.buf[row + x] =
                                mix_rgb_px(self.buf[row + x], 255, 248, 236, sa, self.fmt);
                        }
                    }
                }

                let b_half = if active_border { 14 } else { 10 };
                let bd = iabs(sd + 4);
                if bd < b_half {
                    let ba = ((b_half - bd) * 256) / b_half;
                    if active_border {
                        let tx = iclamp(idiv_pos((ix - ix0) * 140, pw), 0, 140);
                        let ty = iclamp(idiv_pos((iy - iy0) * 116, ph), 0, 116);
                        let t = (tx + ty).min(256);
                        let inv = 256 - t;
                        let br = (212 * inv + 76 * t) >> 8;
                        let bg = (146 * inv + 56 * t) >> 8;
                        let bb = (84 * inv + 40 * t) >> 8;
                        self.buf[row + x] =
                            mix_rgb_px(self.buf[row + x], br, bg, bb, (ba * 218) >> 8, self.fmt);
                    } else {
                        self.buf[row + x] =
                            mix_rgb_px(self.buf[row + x], 96, 90, 82, (ba * 118) >> 8, self.fmt);
                    }
                }
            }
        }
    }

    /// Proportional DIN-1451 text blitter clipped to `self.x0..self.x1, self.y0..self.y1`.
    fn prop_text(
        &mut self,
        x: usize,
        y: usize,
        s: &[u8],
        max_x: usize,
        f: &PropFont,
        fg_rgb: u32,
    ) -> usize {
        let mut pen_x = x as i32;
        let max_i = max_x.min(self.sw) as i32;
        let clip_x0 = self.x0 as i32;
        let clip_x1 = (self.x1 as i32).min(max_i);
        let band_y0 = self.y0 as i32;
        let band_y1 = self.y1 as i32;

        for &ch in s {
            let idx = if (32..=126).contains(&ch) {
                (ch - 32) as usize
            } else {
                (b'?' - 32) as usize
            };
            let m = f.glyphs[idx];
            if pen_x + (m.adv as i32) > max_i {
                break;
            }
            if m.w > 0 && m.h > 0 {
                let gx0 = pen_x + (m.x0 as i32);
                let gx1 = gx0 + (m.w as i32);
                let gy0 = (y as i32) + (m.y0 as i32);
                let gy1 = gy0 + (m.h as i32);
                if gy1 > band_y0 && gy0 < band_y1 && gx1 > clip_x0 && gx0 < clip_x1 {
                    let row_start = (band_y0 - gy0).max(0) as usize;
                    let row_end = (band_y1 - gy0).min(m.h as i32) as usize;
                    let col_start = (clip_x0 - gx0).max(0) as usize;
                    let col_end = (clip_x1 - gx0).min(m.w as i32) as usize;
                    let off = m.off as usize;
                    let gw = m.w as usize;
                    for ry in row_start..row_end {
                        let dst_y = (gy0 + ry as i32 - band_y0) as usize;
                        let dst_row = dst_y * self.sw;
                        let src_row = off + ry * gw;
                        for rx in col_start..col_end {
                            let cov = f.atlas[src_row + rx];
                            if cov != 0 {
                                let p = dst_row + (gx0 + rx as i32) as usize;
                                self.buf[p] = blend_glyph_px(self.buf[p], fg_rgb, cov, self.fmt);
                            }
                        }
                    }
                }
            }
            pen_x += m.adv as i32;
        }
        pen_x.max(0) as usize
    }

    fn prop_width(s: &[u8], f: &PropFont) -> usize {
        let mut w = 0usize;
        for &ch in s {
            let idx = if (32..=126).contains(&ch) {
                (ch - 32) as usize
            } else {
                (b'?' - 32) as usize
            };
            w += f.glyphs[idx].adv as usize;
        }
        w
    }

    fn prop_right(
        &mut self,
        right_x: usize,
        y: usize,
        s: &[u8],
        min_x: usize,
        f: &PropFont,
        fg_rgb: u32,
    ) {
        let tw = Self::prop_width(s, f);
        let x = right_x.saturating_sub(tw);
        if x >= min_x {
            self.prop_text(x, y, s, right_x, f, fg_rgb);
        }
    }

    fn prop_center(&mut self, cx: usize, y: usize, s: &[u8], f: &PropFont, fg_rgb: u32) {
        let tw = Self::prop_width(s, f);
        let x = cx.saturating_sub(tw / 2);
        self.prop_text(x, y, s, self.sw, f, fg_rgb);
    }

    /// Crisp JetBrains Mono 17px (`10 x 22`) clipped to `self.x0..self.x1, self.y0..self.y1`.
    fn mono17(
        &mut self,
        x: usize,
        y: usize,
        s: &[u8],
        max_x: usize,
        bold: bool,
        fg_rgb: u32,
    ) -> usize {
        if y + JBM_H <= self.y0 || y >= self.y1 {
            return x + s.len() * JBM_W;
        }
        let gy_start = self.y0.saturating_sub(y);
        let gy_end = (self.y1 - y).min(JBM_H);
        let atlas: &[u8] = if bold { &JBM17_BOLD } else { &JBM17_REG };
        let stride = JBM_W * JBM_H;
        let mut cx = x;
        for &b in s {
            if cx + JBM_W > max_x || cx + JBM_W > self.sw {
                break;
            }
            if b != b' ' && cx + JBM_W > self.x0 && cx < self.x1 {
                let idx = if (32..=126).contains(&b) {
                    (b - 32) as usize
                } else {
                    (b'?' - 32) as usize
                };
                let g = &atlas[idx * stride..(idx + 1) * stride];
                let gx_start = self.x0.saturating_sub(cx);
                let gx_end = (self.x1 - cx).min(JBM_W);
                for gy in gy_start..gy_end {
                    let dst_row = (y + gy - self.y0) * self.sw + cx;
                    let src_row = gy * JBM_W;
                    for gx in gx_start..gx_end {
                        let cov = g[src_row + gx];
                        if cov != 0 {
                            self.buf[dst_row + gx] =
                                blend_glyph_px(self.buf[dst_row + gx], fg_rgb, cov, self.fmt);
                        }
                    }
                }
            }
            cx += JBM_W;
        }
        cx
    }

    /// Render the crisp `12x18` vector pointer cursor with soft 1px drop shadow inside the active band.
    fn draw_cursor(&mut self, px: usize, py: usize) {
        if !self.intersects(px, py, px + CURSOR_W, py + CURSOR_H) {
            return;
        }
        let outline = pcol(0x121110, self.fmt);
        let fill = pcol(COL_IVORY_HI, self.fmt);
        // Subtle 1px drop shadow at (+1, +2)
        for ry in 0..18usize {
            let sy = py + ry + 2;
            if sy < self.y0 || sy >= self.y1 {
                continue;
            }
            let row = (sy - self.y0) * self.sw;
            let line = CURSOR_ART[ry];
            for rx in 0..12usize {
                if line[rx] != b'.' {
                    let sx = px + rx + 1;
                    if sx >= self.x0 && sx < self.x1 {
                        self.buf[row + sx] = mix_rgb_px(self.buf[row + sx], 0, 0, 0, 96, self.fmt);
                    }
                }
            }
        }
        // Main crisp arrow
        for ry in 0..18usize {
            let sy = py + ry;
            if sy < self.y0 || sy >= self.y1 {
                continue;
            }
            let row = (sy - self.y0) * self.sw;
            let line = CURSOR_ART[ry];
            for rx in 0..12usize {
                let c = line[rx];
                if c == b'.' {
                    continue;
                }
                let sx = px + rx;
                if sx >= self.x0 && sx < self.x1 {
                    self.buf[row + sx] = if c == b'#' { outline } else { fill };
                }
            }
        }
    }
}

struct NumBuf {
    buf: [u8; 128],
    len: usize,
}

impl NumBuf {
    fn new() -> Self {
        Self { buf: [0; 128], len: 0 }
    }
    fn s(&mut self, b: &[u8]) {
        for &c in b {
            if self.len < self.buf.len() {
                self.buf[self.len] = c;
                self.len += 1;
            }
        }
    }
    fn u(&mut self, mut v: u64) {
        let mut tmp = [0u8; 24];
        let mut n = 0usize;
        if v == 0 {
            tmp[0] = b'0';
            n = 1;
        } else {
            while v > 0 && n < 24 {
                tmp[n] = b'0' + (v % 10) as u8;
                v /= 10;
                n += 1;
            }
        }
        for i in (0..n).rev() {
            if self.len < self.buf.len() {
                self.buf[self.len] = tmp[i];
                self.len += 1;
            }
        }
    }
    fn i(&mut self, v: i64) {
        if v < 0 {
            self.s(b"-");
        }
        self.u(v.unsigned_abs());
    }
    fn u_pad3(&mut self, v: u64) {
        if v < 10 {
            self.s(b"  ");
        } else if v < 100 {
            self.s(b" ");
        }
        self.u(v);
    }
    fn hex4(&mut self, v: u16) {
        let digits = b"0123456789abcdef";
        self.s(b"0x");
        for shift in [12u16, 8, 4, 0] {
            if self.len < self.buf.len() {
                self.buf[self.len] = digits[((v >> shift) & 15) as usize];
                self.len += 1;
            }
        }
    }
    fn hex8(&mut self, v: u64) {
        let digits = b"0123456789abcdef";
        for shift in [60u32, 56, 52, 48, 44, 40, 36, 32] {
            if self.len < self.buf.len() {
                self.buf[self.len] = digits[((v >> shift) & 15) as usize];
                self.len += 1;
            }
        }
    }
    fn as_bytes(&self) -> &[u8] {
        &self.buf[..self.len]
    }
}

fn is_keyword(tok: &[u8]) -> bool {
    matches!(
        tok,
        b"const" | b"table" | b"input" | b"output" | b"beat" | b"let"
            | b"for" | b"each" | b"in" | b"if" | b"else" | b"export"
    )
}

/// Restrained pre-2021 non-neon syntax renderer using JetBrains Mono 17px Regular + Bold!
fn draw_code_line_mono(b: &mut Band<'_>, x: usize, y: usize, line: &[u8], max_x: usize) {
    let mut i = 0usize;
    let n = line.len();
    let mut cx = x;
    while i < n && (line[i] == b' ' || line[i] == b'\t') {
        cx += JBM_W;
        i += 1;
    }
    if i + 1 < n && line[i] == b'/' && line[i + 1] == b'/' {
        b.mono17(cx, y, &line[i..n], max_x, false, COL_MUTED);
        return;
    }
    while i < n && cx + JBM_W <= max_x {
        let ch = line[i];
        if ch == b'/' && i + 1 < n && line[i + 1] == b'/' {
            b.mono17(cx, y, &line[i..n], max_x, false, COL_MUTED);
            return;
        }
        if ch.is_ascii_alphabetic() || ch == b'_' {
            let start = i;
            i += 1;
            while i < n && (line[i].is_ascii_alphanumeric() || line[i] == b'_') {
                i += 1;
            }
            let tok = &line[start..i];
            if is_keyword(tok) {
                cx = b.mono17(cx, y, tok, max_x, true, COL_IVORY_HI);
            } else {
                cx = b.mono17(cx, y, tok, max_x, false, COL_IVORY);
            }
        } else if ch.is_ascii_digit() {
            let start = i;
            i += 1;
            while i < n && (line[i].is_ascii_alphanumeric() || line[i] == b'_') {
                i += 1;
            }
            cx = b.mono17(cx, y, &line[start..i], max_x, false, COL_GOLD);
        } else {
            let start = i;
            i += 1;
            while i < n
                && !(line[i].is_ascii_alphanumeric() || line[i] == b'_' || line[i] == b'/')
            {
                i += 1;
            }
            cx = b.mono17(cx, y, &line[start..i], max_x, false, COL_IVORY);
        }
    }
}

enum StudioExit {
    Shell,
    Reboot,
    RunCurrent,
    Lock(auth_fsm::InputOrigin),
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum StudioSessionExit {
    Shell,
    Reboot,
    Lock(auth_fsm::InputOrigin),
}

fn init_caps() -> CapTable {
    let mut caps = CapTable::new();
    if let Some(boot) = BootPolicyToken::verify_boot_policy(BOOT_POLICY_MAGIC, true) {
        let _ = caps.grant_via_boot_policy(
            0,
            CAP_WINDOW_GEOMETRY | CAP_SESSION_PERSIST | CAP_GLOBAL_HOTKEY,
            &boot,
        );
        let _ = caps.grant_via_boot_policy(
            1,
            CAP_WINDOW_GEOMETRY | CAP_FRAMELESS | CAP_DIRECT_SCANOUT,
            &boot,
        );
        let _ = caps.grant_clerk_layout_only(2, &boot);
    }
    caps
}

struct StudioState {
    initialized: bool,
    pending_run_redraw: bool,
    pending_full_after_run: bool,
    want_run: bool,
    old_err_line: usize,
    desk: DeskId,
    direct_fullscreen: bool,
    launcher_open: bool,
    launcher_sel: usize,
    show_timing: bool,
    msaa_ring: bool,
    ab_split: bool,
    orbit_phase: u32,
    sel_line: usize,
    sel_col: usize,
    scroll_top: usize,
    edit_mode: bool,
    file_modified: bool,
    blur_valid: bool,
    blur_ws_mode: bool,
    blur_phase: u32,
    blur_hi: bool,
    frames: u64,
    last_frame_us: u64,
    last_partial_us: u64,
    last_was_partial: bool,
    denied_count: u64,
    clicks: u64,
    run_res: StudioRunSummary,
    pointer: AuxState,
}

impl StudioState {
    fn new(desk: DeskId, sw: u16, sh: u16) -> Self {
        Self {
            initialized: false,
            pending_run_redraw: false,
            pending_full_after_run: false,
            want_run: false,
            old_err_line: 0,
            desk,
            direct_fullscreen: false,
            launcher_open: false,
            launcher_sel: 0,
            show_timing: false,
            msaa_ring: true,
            ab_split: false,
            orbit_phase: 0,
            sel_line: 0,
            sel_col: 0,
            scroll_top: 0,
            edit_mode: false,
            file_modified: false,
            blur_valid: false,
            blur_ws_mode: true,
            blur_phase: 0,
            blur_hi: true,
            frames: 0,
            last_frame_us: 0,
            last_partial_us: 0,
            last_was_partial: false,
            denied_count: 0,
            clicks: 0,
            run_res: StudioRunSummary::empty(),
            pointer: AuxState::new(sw, sh),
        }
    }
}

fn current_program_name(loaded: u64) -> &'static [u8] {
    if loaded >= 1 && (loaded as usize) <= APPS.len() {
        APPS[(loaded as usize) - 1].0.as_bytes()
    } else {
        b"buffer"
    }
}

// Visible Editor tabs (shared by renderer AND mouse hit-test!)
const EDITOR_TABS: [(u64, usize, &[u8]); 4] = [
    (1, 0, b"hello.block"),
    (3, 2, b"engine.block"),
    (6, 5, b"soldiers.block"),
    (2, 1, b"sort.block"),
];

// ============================================================================
// DETACHED FLOATING TOP ISLANDS (Waybar / Quickshell Style — Zero Mac Chrome!)
// ============================================================================
#[inline(never)]
fn draw_floating_top_islands(
    b: &mut Band<'_>,
    g: &StudioGeom,
    st: &StudioState,
    loaded: u64,
    total_lines: usize,
) {
    if b.y0 >= g.top_l.y1 + 26 {
        return;
    }
    let l = g.top_l;
    let c = g.top_c;
    let r = g.top_r;

    b.frosted_panel(l.x0, l.y0, l.x1, l.y1, 10, 198, false, false, 14);
    b.frosted_panel(c.x0, c.y0, c.x1, c.y1, 10, 198, false, false, 14);
    b.frosted_panel(r.x0, r.y0, r.x1, r.y1, 10, 198, false, false, 14);

    // Left island: workspaces (`1 Code   2 3D   3 Shell`)
    let mut wx = l.x0 + 16;
    let ty = l.y0 + 9;
    let ws_items: [(bool, &[u8], &[u8]); 3] = [
        (st.desk == DeskId::D1Workstation, b"1", b"Code"),
        (st.desk != DeskId::D1Workstation, b"2", b"3D"),
        (false, b"3", b"Shell"),
    ];
    for &(act, num, lbl) in &ws_items {
        let nw = Band::prop_width(num, if act { &DIN15_SEMI } else { &DIN15_REG });
        let lw = Band::prop_width(lbl, if act { &DIN15_SEMI } else { &DIN15_REG });
        let total = nw + 8 + lw;
        if act {
            b.fill_rounded(
                wx.saturating_sub(8),
                l.y0 + 5,
                wx + total + 8,
                l.y1 - 5,
                6,
                COL_PILL_BG,
            );
            b.prop_text(wx, ty, num, l.x1, &DIN15_SEMI, COL_AMBER);
            b.prop_text(wx + nw + 8, ty, lbl, l.x1, &DIN15_SEMI, COL_IVORY_HI);
        } else {
            b.prop_text(wx, ty, num, l.x1, &DIN15_REG, COL_DIM);
            b.prop_text(wx + nw + 8, ty, lbl, l.x1, &DIN15_REG, COL_MUTED);
        }
        wx += total + 24;
    }

    // Center island: active file + modified indicator + live line:col
    let mut cb = NumBuf::new();
    if st.desk == DeskId::D1Workstation {
        cb.s(current_program_name(loaded));
        cb.s(b".block");
        if st.file_modified {
            cb.s(b"*");
        }
        cb.s(b"  -  Ln ");
        cb.u((st.sel_line + 1) as u64);
        cb.s(b":");
        cb.u((st.sel_col + 1) as u64);
        cb.s(b" / ");
        cb.u(total_lines.max(1) as u64);
    } else {
        cb.s(b"3D View  -  Black Hole");
    }
    b.prop_center(b.sw / 2, ty, cb.as_bytes(), &DIN15_REG, COL_IVORY);

    // Right island: honest status + Launcher hint + real timing (when enabled)
    let dot_col = if st.run_res.ran && !st.run_res.ok {
        COL_ERR
    } else if st.edit_mode {
        COL_AMBER
    } else {
        COL_SAGE
    };
    let status_lbl: &[u8] = if st.run_res.ran && !st.run_res.ok {
        b"Error"
    } else if st.edit_mode {
        b"Edit"
    } else {
        b"Ready"
    };
    b.dot(r.x0 + 18, r.y0 + 18, 4, dot_col);
    b.prop_text(r.x0 + 30, r.y0 + 10, status_lbl, r.x1, &DIN13_REG, COL_IVORY);
    b.vline(r.x0 + 82, r.y0 + 10, r.y1 - 10, 0x423E3A, 1);
    b.prop_text(r.x0 + 94, r.y0 + 10, b"Space  Launcher", r.x1, &DIN13_REG, COL_MUTED);
    b.vline(r.x1 - 74, r.y0 + 10, r.y1 - 10, 0x423E3A, 1);
    if st.show_timing && (st.last_partial_us > 0 || st.last_frame_us > 0) {
        let mut tb = NumBuf::new();
        let us_val = if st.last_was_partial {
            st.last_partial_us
        } else {
            st.last_frame_us
        };
        if us_val < 10_000 {
            tb.u(us_val);
            tb.s(b" us");
        } else {
            tb.u(us_val / 1000);
            tb.s(b" ms");
        }
        b.prop_right(r.x1 - 14, ty, tb.as_bytes(), r.x1 - 72, &DIN15_SEMI, COL_IVORY_HI);
    } else {
        b.prop_right(r.x1 - 14, ty, b"Esc", r.x1 - 70, &DIN15_REG, COL_MUTED);
    }
}

// ============================================================================
// WORKSPACE 1: FROSTED-GLASS TILING DESKTOP (Editor + Clear Black Hole + Console)
// ============================================================================
#[inline(never)]
fn render_workspace_band(
    b: &mut Band<'_>,
    g: &StudioGeom,
    st: &StudioState,
    xray_active: bool,
    scene: &SceneCfg,
    lines: &[[u8; 192]; 128],
    lengths: &[u16; 128],
    cc_state: &[u64],
) {
    let sw = b.sw;
    let ed = g.ed;
    let vp = g.vp;
    let con = g.con;

    // 1. Render full-res Black Hole & Planet ONLY inside the active dirty clip [b.x0..b.x1)
    //    AND skip pixels safely inside frosted Editor & Console interiors!
    for y in b.y0..b.y1 {
        let row = (y - b.y0) * sw;
        let in_ed_y = y >= ed.y0 + 14 && y + 14 <= ed.y1;
        let in_con_y = y >= con.y0 + 14 && y + 14 <= con.y1;
        for x in b.x0..b.x1 {
            if (in_ed_y && x >= ed.x0 + 14 && x + 14 <= ed.x1)
                || (in_con_y && x >= con.x0 + 14 && x + 14 <= con.x1)
            {
                continue;
            }
            let (r, gr, bl) = eval_scene_rgb(x as i32, y as i32, scene);
            b.buf[row + x] = pack_rgb(r, gr, bl, b.fmt);
        }
    }

    // 2. Floating top islands
    let loaded = cc_state[LOADED];
    let total_lines = (cc_state[LINES] as usize).max(1).min(128);
    draw_floating_top_islands(b, g, st, loaded, total_lines);

    // 3. Composite the 3 squircle windows (each early-returns if outside dirty clip!)
    b.frosted_panel(
        ed.x0,
        ed.y0,
        ed.x1,
        ed.y1,
        12,
        208,
        !st.launcher_open && !xray_active,
        false,
        20,
    );
    b.frosted_panel(vp.x0, vp.y0, vp.x1, vp.y1, 12, 0, false, true, 18);
    b.frosted_panel(con.x0, con.y0, con.x1, con.y1, 12, 202, false, false, 20);

    // Viewport top-right frosted caption pill
    if b.intersects(
        g.vp_pill.x0.saturating_sub(12),
        g.vp_pill.y0.saturating_sub(12),
        g.vp_pill.x1 + 12,
        g.vp_pill.y1 + 16,
    ) {
        let p = g.vp_pill;
        b.frosted_panel(p.x0, p.y0, p.x1, p.y1, 8, 186, false, false, 10);
        b.prop_text(p.x0 + 14, p.y0 + 7, b"Black Hole", vp.x1 - 20, &DIN15_SEMI, COL_IVORY_HI);
        let mut vp_s = NumBuf::new();
        let deg = ((st.orbit_phase & 255) * 360) / 256;
        vp_s.u(deg as u64);
        vp_s.s(b" deg  -  ");
        if st.ab_split {
            vp_s.s(b"Split");
        } else if st.msaa_ring {
            vp_s.s(b"4x");
        } else {
            vp_s.s(b"Std");
        }
        vp_s.s(b"  -  F Full");
        b.prop_right(vp.x1 - 26, p.y0 + 8, vp_s.as_bytes(), p.x0 + 96, &DIN13_REG, COL_MUTED);
    }

    // 4. Frosted Editor Content (skip wholly if dirty rect doesn't touch Editor!)
    if b.intersects(ed.x0, ed.y0, ed.x1, ed.y1) {
        if b.intersects(ed.x0, ed.y0, ed.x1, ed.y0 + 50) {
            let mut tx = ed.x0 + 22;
            let tabs_max_x = g.f5_pill.x0.saturating_sub(92);
            for &(id, _, lbl) in &EDITOR_TABS {
                let act = loaded == id;
                let f = if act { &DIN15_SEMI } else { &DIN15_REG };
                let tw = Band::prop_width(lbl, f);
                if tx + tw > tabs_max_x {
                    break;
                }
                b.prop_text(
                    tx,
                    ed.y0 + 15,
                    lbl,
                    tabs_max_x,
                    f,
                    if act { COL_IVORY_HI } else { COL_MUTED },
                );
                if act {
                    if st.file_modified {
                        b.dot(tx + tw + 7, ed.y0 + 23, 3, COL_AMBER);
                    }
                    b.hline(tx, tx + tw, ed.y0 + 41, COL_AMBER, 2);
                }
                tx += tw + 24;
            }

            // Mode badge (INSERT amber pill or subtle NORMAL label)
            if st.edit_mode {
                let ix0 = g.f5_pill.x0.saturating_sub(78);
                let ix1 = g.f5_pill.x0.saturating_sub(8);
                b.fill_rounded(ix0, ed.y0 + 10, ix1, ed.y0 + 38, 6, 0x45311E);
                b.outline_rounded(ix0, ed.y0 + 10, ix1, ed.y0 + 38, 6, COL_AMBER);
                b.prop_center((ix0 + ix1) / 2, ed.y0 + 16, b"INSERT", &DIN13_REG, COL_AMBER);
            } else {
                b.prop_right(
                    g.f5_pill.x0.saturating_sub(14),
                    ed.y0 + 16,
                    b"i Edit",
                    ed.x0 + 360,
                    &DIN13_REG,
                    COL_MUTED,
                );
            }

            // Clickable `F5 Run` pill
            let fp = g.f5_pill;
            b.fill_rounded(fp.x0, fp.y0, fp.x1, fp.y1, 6, COL_PILL_BG);
            b.outline_rounded(fp.x0, fp.y0, fp.x1, fp.y1, 6, 0x5A4836);
            b.prop_center((fp.x0 + fp.x1) / 2, fp.y0 + 6, b"F5 Run", &DIN13_REG, COL_AMBER);
            b.hline(ed.x0 + 16, ed.x1 - 16, ed.y0 + 47, COL_RULE, 1);
        }

        // Scrollbar thumb
        let track_h = ed.y1.saturating_sub(g.code_y0 + 16);
        if track_h > 40 && total_lines > 0 && b.x1 >= ed.x1 - 16 {
            let thumb_h =
                ((track_h * g.vis_rows.min(total_lines)) / total_lines).max(36).min(track_h);
            let max_scroll = total_lines.saturating_sub(g.vis_rows).max(1);
            let thumb_y =
                g.code_y0 + ((track_h - thumb_h) * st.scroll_top.min(max_scroll)) / max_scroll;
            b.fill_rounded(ed.x1 - 12, thumb_y, ed.x1 - 8, thumb_y + thumb_h, 2, 0x5C564E);
        }

        // Code lines (only loop rows intersecting [b.y0..b.y1)!)
        let err_line = cc_state[ERROR] as usize;
        for r in 0..g.vis_rows {
            let idx = st.scroll_top + r;
            if idx >= total_lines {
                break;
            }
            let ry = g.code_y0 + r * ROW_H;
            if ry + ROW_H <= b.y0 || ry.saturating_sub(4) >= b.y1 {
                continue;
            }
            let is_sel = idx == st.sel_line;
            let is_err = err_line > 0 && (idx + 1) == err_line;
            if is_err {
                b.fill_rounded(
                    ed.x0 + 14,
                    ry.saturating_sub(3),
                    ed.x1 - 22,
                    ry + ROW_H - 4,
                    5,
                    COL_ERR_BG,
                );
                b.fill_rounded(ed.x0 + 14, ry + 3, ed.x0 + 17, ry + ROW_H - 10, 1, COL_ERR);
            } else if is_sel {
                b.fill_rounded(
                    ed.x0 + 14,
                    ry.saturating_sub(3),
                    ed.x1 - 22,
                    ry + ROW_H - 4,
                    5,
                    if st.edit_mode { 0x312820 } else { 0x2C2621 },
                );
                b.fill_rounded(ed.x0 + 14, ry + 3, ed.x0 + 17, ry + ROW_H - 10, 1, COL_AMBER);
            }
            let mut ln = NumBuf::new();
            ln.u_pad3((idx + 1) as u64);
            let num_col = if is_err {
                COL_ERR
            } else if is_sel {
                COL_AMBER
            } else {
                COL_DIM
            };
            b.mono17(ed.x0 + 26, ry, ln.as_bytes(), ed.x0 + 68, false, num_col);
            let len = (lengths[idx] as usize).min(192);
            draw_code_line_mono(b, g.code_x0, ry, &lines[idx][..len], ed.x1 - 26);

            // Live insertion/selection caret on the active line
            if is_sel {
                let col_clamped = st.sel_col.min(len);
                let caret_x = g.code_x0 + col_clamped * JBM_W;
                if caret_x + 3 <= ed.x1 - 24 {
                    if st.edit_mode {
                        b.fill(caret_x, ry, caret_x + 2, ry + JBM_H, COL_AMBER);
                    } else {
                        b.fill(caret_x, ry + JBM_H - 2, caret_x + JBM_W, ry + JBM_H, COL_AMBER);
                    }
                }
            }
        }
    }

    // 5. Frosted Live Console Panel (skip wholly if dirty rect doesn't touch Console!)
    if b.intersects(con.x0, con.y0, con.x1, con.y1) {
        b.prop_text(con.x0 + 22, con.y0 + 14, b"Console", con.x1 - 120, &DIN15_SEMI, COL_IVORY);
        let (badge_txt, badge_col): (&[u8], u32) = if !st.run_res.ran {
            (b"createos$", COL_MUTED)
        } else if st.run_res.ok {
            (b"PASS", COL_SAGE)
        } else {
            (b"ERROR", COL_ERR)
        };
        b.prop_right(con.x1 - 22, con.y0 + 15, badge_txt, con.x0 + 120, &DIN13_REG, badge_col);
        b.hline(con.x0 + 16, con.x1 - 16, con.y0 + 43, COL_RULE, 1);

        let cy0 = con.y0 + 58;
        let cx = con.x0 + 22;
        let cmax = con.x1 - 22;

        if st.run_res.ran {
            // Live F5 compile + Ring-3 run receipt!
            let p0 = b.mono17(cx, cy0, b"createos$ ", cmax, false, COL_AMBER);
            let mut cmd = NumBuf::new();
            cmd.s(b"run ");
            cmd.s(current_program_name(loaded));
            cmd.s(b".block");
            if st.file_modified {
                cmd.s(b" (edited)");
            }
            b.mono17(p0, cy0, cmd.as_bytes(), cmax, false, COL_IVORY_HI);

            if st.run_res.ok && st.run_res.compile_only {
                let mut l1 = NumBuf::new();
                l1.s(b"COMPILED  compile ");
                l1.u(st.run_res.compile_us);
                l1.s(b" us  -  chunks ");
                l1.u(st.run_res.chunks as u64);
                l1.s(b"/8  -  insns ");
                l1.u(st.run_res.insns as u64);
                b.mono17(cx, cy0 + 34, l1.as_bytes(), cmax, false, COL_SAGE);
                b.mono17(cx, cy0 + 68, st.run_res.msg.as_bytes(), cmax, false, COL_IVORY);
            } else if st.run_res.ok {
                let mut l1 = NumBuf::new();
                l1.s(b"PASS  compile ");
                l1.u(st.run_res.compile_us);
                l1.s(b" us  -  run ");
                l1.u(st.run_res.run_us);
                l1.s(b" us  -  scalar ");
                l1.i(st.run_res.scalar);
                b.mono17(cx, cy0 + 34, l1.as_bytes(), cmax, true, COL_SAGE);

                let mut l2 = NumBuf::new();
                l2.s(b"out[0..");
                l2.u(st.run_res.out_len as u64);
                l2.s(b"] = [");
                for i in 0..(st.run_res.out_len as usize).min(8) {
                    if i > 0 {
                        l2.s(b", ");
                    }
                    l2.i(st.run_res.preview[i]);
                }
                l2.s(b"]");
                b.mono17(cx, cy0 + 70, l2.as_bytes(), cmax, false, COL_IVORY_HI);

                let mut l3 = NumBuf::new();
                l3.s(b"chunks ");
                l3.u(st.run_res.chunks as u64);
                l3.s(b"/8  -  insns ");
                l3.u(st.run_res.insns as u64);
                l3.s(b"  -  digest ");
                l3.hex8(st.run_res.digest);
                l3.s(b"  -  ref ");
                l3.s(st.run_res.ref_tag.as_bytes());
                b.mono17(cx, cy0 + 104, l3.as_bytes(), cmax, false, COL_MUTED);
            } else if st.run_res.err_line > 0 {
                let mut l1 = NumBuf::new();
                l1.s(b"Compile error  line ");
                l1.u(st.run_res.err_line as u64);
                l1.s(b"  col ");
                l1.u(st.run_res.err_col as u64);
                b.mono17(cx, cy0 + 34, l1.as_bytes(), cmax, true, COL_ERR);
                b.mono17(cx, cy0 + 68, st.run_res.msg.as_bytes(), cmax, false, COL_IVORY_HI);
                b.mono17(
                    cx,
                    cy0 + 104,
                    b"Previous Ring-3 slot untouched (0 installs).",
                    cmax,
                    false,
                    COL_MUTED,
                );
            } else {
                b.mono17(cx, cy0 + 34, b"Ring-3 execution stopped", cmax, true, COL_ERR);
                b.mono17(cx, cy0 + 68, st.run_res.msg.as_bytes(), cmax, false, COL_IVORY_HI);
            }

            let mut foot = NumBuf::new();
            foot.s(b"F5 Run  -  i Edit  -  Space Launcher");
            if st.pointer.packets_ok() > 0 {
                foot.s(b"  -  ptr ");
                foot.u(st.pointer.x() as u64);
                foot.s(b",");
                foot.u(st.pointer.y() as u64);
            }
            b.mono17(cx, cy0 + 160, foot.as_bytes(), cmax, false, COL_DIM);

            let p3 = b.mono17(cx, cy0 + 214, b"createos$ ", cmax, false, COL_AMBER);
            b.fill_rounded(p3, cy0 + 216, p3 + 9, cy0 + 234, 2, COL_AMBER);
        } else {
            // Honest boot self-test & loaded file state before first F5
            let boot_stage = cc_state[BOOT];
            let boot_compile = cc_state[BOOT + 1];
            let boot_run = cc_state[BOOT + 2];
            let boot_scalar = cc_state[BOOT + 3];
            let last_compile = cc_state[COMPILE_US];

            b.mono17(cx, cy0, b"CreateOS", cmax, true, COL_IVORY_HI);

            let mut st_line = NumBuf::new();
            if boot_stage == 0 {
                st_line.s(b"Self-test passed  -  compile ");
                st_line.u(if last_compile > 0 { last_compile } else { boot_compile });
                st_line.s(b" us  -  run ");
                st_line.u(boot_run);
                st_line.s(b" us  -  result ");
                st_line.u(boot_scalar);
                b.mono17(cx, cy0 + 30, st_line.as_bytes(), cmax, false, COL_SAGE);
            } else {
                b.mono17(cx, cy0 + 30, b"Self-test failed", cmax, false, COL_ERR);
            }

            let p1 = b.mono17(cx, cy0 + 78, b"createos$ ", cmax, false, COL_AMBER);
            b.mono17(p1, cy0 + 78, b"apps", cmax, false, COL_IVORY_HI);
            b.mono17(
                cx,
                cy0 + 108,
                b"hello (6)   sort (9)   engine (67)   fastcut (40)   search (57)",
                cmax,
                false,
                COL_MUTED,
            );
            b.mono17(cx, cy0 + 136, b"soldiers (91)", cmax, false, COL_MUTED);

            let p2 = b.mono17(cx, cy0 + 174, b"createos$ ", cmax, false, COL_AMBER);
            let mut ld = NumBuf::new();
            ld.s(b"load ");
            ld.s(current_program_name(loaded));
            b.mono17(p2, cy0 + 174, ld.as_bytes(), cmax, false, COL_IVORY_HI);

            let mut lmsg = NumBuf::new();
            lmsg.s(b"Loaded ");
            lmsg.s(current_program_name(loaded));
            lmsg.s(b".block (");
            lmsg.u(total_lines as u64);
            lmsg.s(b" lines)  -  press i to edit, F5 to run");
            b.mono17(cx, cy0 + 204, lmsg.as_bytes(), cmax, false, COL_MUTED);

            let p3 = b.mono17(cx, cy0 + 244, b"createos$ ", cmax, false, COL_AMBER);
            b.fill_rounded(p3, cy0 + 246, p3 + 9, cy0 + 264, 2, COL_AMBER);
        }
    }
}

// ============================================================================
// WORKSPACE 2: FULL BLACK HOLE & PLANET 3D VIEW (+ Optional Floating Islands)
// ============================================================================
#[inline(never)]
fn render_3d_scene_band(
    b: &mut Band<'_>,
    g: &StudioGeom,
    st: &StudioState,
    scene: &SceneCfg,
    loaded: u64,
    total_lines: usize,
) {
    let sw = b.sw;
    for y in b.y0..b.y1 {
        let row = (y - b.y0) * sw;
        for x in b.x0..b.x1 {
            let (r, gr, bl) = eval_scene_rgb(x as i32, y as i32, scene);
            b.buf[row + x] = pack_rgb(r, gr, bl, b.fmt);
        }
    }
    if !st.direct_fullscreen {
        draw_floating_top_islands(b, g, st, loaded, total_lines);
    }
}

// ============================================================================
// CENTERED FROSTED-GLASS COMMAND LAUNCHER (`Space` / `/` — rofi / Quickshell!)
// ============================================================================
const LAUNCH_ITEMS: [(&[u8], &[u8], &[u8]); 8] = [
    (b"Run current file",   b"Compile and run in Ring 3",     b"F5"),
    (b"hello.block",        b"Open in Editor  -  6 lines",    b""),
    (b"engine.block",       b"Open in Editor  -  67 lines",   b""),
    (b"soldiers.block",     b"Open in Editor  -  91 lines",   b""),
    (b"sort.block",         b"Open in Editor  -  9 lines",    b""),
    (b"Black Hole 3D View", b"Switch to fullscreen viewport", b"F"),
    (b"Window permissions", b"Inspect view capabilities",     b"X"),
    (b"Console",            b"Return to createos$ shell",     b"Esc"),
];

#[inline(never)]
fn render_launcher_band(b: &mut Band<'_>, g: &StudioGeom, st: &StudioState) {
    let lr = g.launcher_rect();
    if !b.intersects(
        lr.x0.saturating_sub(24),
        lr.y0.saturating_sub(24),
        lr.x1 + 24,
        lr.y1 + 28,
    ) {
        return;
    }

    b.frosted_panel(lr.x0, lr.y0, lr.x1, lr.y1, 14, 198, true, false, 20);

    b.mono17(lr.x0 + 26, lr.y0 + 18, b">", lr.x1 - 120, true, COL_AMBER);
    let sel_title = LAUNCH_ITEMS[st.launcher_sel % LAUNCH_ITEMS.len()].0;
    let end_x = b.prop_text(lr.x0 + 50, lr.y0 + 20, sel_title, lr.x1 - 120, &DIN15_SEMI, COL_IVORY_HI);
    b.fill(end_x + 3, lr.y0 + 20, end_x + 5, lr.y0 + 39, COL_AMBER);
    b.prop_right(lr.x1 - 24, lr.y0 + 21, b"Esc  Close", lr.x0 + 240, &DIN13_REG, COL_MUTED);
    b.hline(lr.x0 + 20, lr.x1 - 20, lr.y0 + 56, 0x403A34, 1);

    let mut iy = lr.y0 + 70;
    for (idx, &(title, sub, key)) in LAUNCH_ITEMS.iter().enumerate() {
        let act = idx == (st.launcher_sel % LAUNCH_ITEMS.len());
        if act {
            b.fill_rounded(lr.x0 + 16, iy - 4, lr.x1 - 16, iy + 42, 8, COL_PILL_BG);
            b.fill_rounded(lr.x0 + 16, iy + 6, lr.x0 + 19, iy + 32, 1, COL_AMBER);
        }
        b.prop_text(
            lr.x0 + 32,
            iy + 1,
            title,
            lr.x1 - 110,
            if act { &DIN15_SEMI } else { &DIN15_REG },
            if act { COL_IVORY_HI } else { COL_IVORY },
        );
        b.prop_text(lr.x0 + 32, iy + 21, sub, lr.x1 - 110, &DIN13_REG, COL_MUTED);
        if !key.is_empty() {
            let kw = Band::prop_width(key, &DIN13_REG);
            let kx0 = lr.x1 - 30 - kw - 16;
            b.fill_rounded(kx0, iy + 7, lr.x1 - 30, iy + 31, 5, 0x201D1A);
            b.outline_rounded(kx0, iy + 7, lr.x1 - 30, iy + 31, 5, 0x4A443E);
            b.prop_text(
                kx0 + 8,
                iy + 10,
                key,
                lr.x1 - 32,
                &DIN13_REG,
                if act { COL_AMBER } else { COL_MUTED },
            );
        }
        iy += 51;
    }
}

// ============================================================================
// ON-DEMAND FROSTED WINDOW PERMISSIONS SHEET (`X` key)
// ============================================================================
#[inline(never)]
fn render_permissions_band(b: &mut Band<'_>, g: &StudioGeom, st: &StudioState, caps: &CapTable) {
    let pr = g.perms_rect();
    if !b.intersects(
        pr.x0.saturating_sub(24),
        pr.y0.saturating_sub(24),
        pr.x1 + 24,
        pr.y1 + 28,
    ) {
        return;
    }

    b.frosted_panel(pr.x0, pr.y0, pr.x1, pr.y1, 14, 212, true, false, 20);
    b.prop_text(pr.x0 + 24, pr.y0 + 18, b"Window permissions", pr.x1 - 120, &DIN15_SEMI, COL_IVORY_HI);
    b.prop_right(pr.x1 - 24, pr.y0 + 19, b"X  Close", pr.x0 + 240, &DIN13_REG, COL_MUTED);
    b.hline(pr.x0 + 20, pr.x1 - 20, pr.y0 + 50, 0x403A34, 1);

    let mut y = pr.y0 + 66;
    let rows: [(&[u8], usize, &[u8]); 3] = [
        (b"Editor       ", 0, b"Geometry, Session, Hotkeys"),
        (b"3D View      ", 1, b"Geometry, Fullscreen"),
        (b"Layout helper", 2, b"Layout only (no focus or pixels)"),
    ];
    for &(name, vid, desc) in &rows {
        let mut nb = NumBuf::new();
        nb.s(name);
        nb.s(b"  ");
        nb.hex4(caps.caps_of(vid));
        nb.s(b"  ");
        nb.s(desc);
        b.mono17(pr.x0 + 24, y, nb.as_bytes(), pr.x1 - 24, false, COL_IVORY);
        y += 30;
    }

    y += 10;
    b.hline(pr.x0 + 20, pr.x1 - 20, y, 0x403A34, 1);
    y += 16;

    let mut hdr = NumBuf::new();
    hdr.s(b"Audit log (");
    hdr.u(caps.audit_total());
    hdr.s(b" events, ");
    hdr.u(st.denied_count);
    hdr.s(b" refused)");
    b.prop_text(pr.x0 + 24, y, hdr.as_bytes(), pr.x1 - 24, &DIN15_SEMI, COL_IVORY_HI);
    y += 32;

    let len = caps.audit_len();
    let start = len.saturating_sub(5);
    for idx in start..len {
        if let Some(e) = caps.audit_entry(idx) {
            let kstr: &[u8] = match e.kind {
                AuditKind::BootGrant => b"boot grant  ",
                AuditKind::TrustedPathGrant => b"user grant  ",
                AuditKind::Revoke => b"revoke      ",
                AuditKind::DeniedEscalation => b"refused     ",
                AuditKind::XRayToggle => b"inspect     ",
                AuditKind::Empty => b"empty       ",
            };
            let mut nb = NumBuf::new();
            nb.s(b"#");
            nb.u(e.seq);
            nb.s(b"  ");
            nb.s(kstr);
            nb.s(b" view ");
            nb.u(e.view_id as u64);
            nb.s(b"  ");
            nb.hex4(e.old_caps);
            nb.s(b" -> ");
            nb.hex4(e.new_caps);
            let col = if e.kind == AuditKind::DeniedEscalation {
                COL_ERR
            } else {
                COL_MUTED
            };
            b.mono17(pr.x0 + 24, y, nb.as_bytes(), pr.x1 - 24, false, col);
            y += 26;
        }
    }

    b.prop_text(
        pr.x0 + 24,
        pr.y1 - 34,
        b"T  Test refused request      X or Esc  Close",
        pr.x1 - 24,
        &DIN13_REG,
        COL_MUTED,
    );
}

// ============================================================================
// UNIFIED CLIPPED BAND COMPOSITOR (Full Frame OR Fast Dirty Rectangles!)
// ============================================================================
#[inline(never)]
fn render_dirty_queue(
    rt: &KernelRuntime,
    m: &mut ConsoleMemory,
    st: &mut StudioState,
    caps: &CapTable,
    dq: &DirtyQueue,
    hz: u64,
) {
    if !dq.any() {
        return;
    }
    let t0 = rdtsc_serialized().raw();
    let gop = rt.info().gop;
    let sw = gop.h_res as usize;
    let sh = gop.v_res as usize;
    let fmt = gop.pixel_format;

    let plan_opt = match st.desk {
        DeskId::D1Workstation => ViewPlan::build_d1_workstation(gop.h_res as u16, gop.v_res as u16),
        _ => ViewPlan::build_d2_studio_3d(
            gop.h_res as u16,
            gop.v_res as u16,
            false,
            st.direct_fullscreen,
        ),
    };
    let Some(plan) = plan_opt else {
        return;
    };

    let ws_mode = plan.desk() == DeskId::D1Workstation;
    let (band_slice, blur_slice) = m.band.split_at_mut(BAND_SPLIT);

    if !st.blur_valid
        || st.blur_ws_mode != ws_mode
        || st.blur_phase != st.orbit_phase
        || st.blur_hi != st.msaa_ring
    {
        rebuild_xray_blur(blur_slice, ws_mode, st.orbit_phase, st.msaa_ring);
        st.blur_valid = true;
        st.blur_ws_mode = ws_mode;
        st.blur_phase = st.orbit_phase;
        st.blur_hi = st.msaa_ring;
    }

    let geom = StudioGeom::compute(sw, sh);
    let scene = make_scene_cfg(sw, sh, ws_mode, st.orbit_phase, st.msaa_ring, st.ab_split, true);
    let loaded = m.cc.state[LOADED];
    let total_lines = (m.cc.state[LINES] as usize).max(1).min(128);
    if st.sel_line >= total_lines {
        st.sel_line = total_lines.saturating_sub(1);
    }
    let cur_len = (m.lengths[st.sel_line] as usize).min(192);
    if st.sel_col > cur_len {
        st.sel_col = cur_len;
    }

    let max_rows = (BAND_SPLIT / sw.max(1)).min(40).max(1);
    let px = st.pointer.x() as usize;
    let py = st.pointer.y() as usize;

    let full_arr = [RectBox::new(0, 0, sw, sh)];
    let rect_list: &[RectBox] = if dq.full {
        &full_arr
    } else {
        &dq.rects[..dq.len]
    };

    for rect in rect_list {
        let cr = rect.clip(sw, sh);
        if cr.empty() {
            continue;
        }
        let mut y0 = cr.y0;
        while y0 < cr.y1 {
            let y1 = (y0 + max_rows).min(cr.y1);
            let bh = y1 - y0;
            {
                let mut b = Band {
                    buf: &mut band_slice[..bh * sw],
                    blur: blur_slice,
                    sw,
                    sh,
                    x0: cr.x0,
                    x1: cr.x1,
                    y0,
                    y1,
                    fmt,
                };
                if ws_mode {
                    render_workspace_band(
                        &mut b,
                        &geom,
                        st,
                        caps.xray_active(),
                        &scene,
                        &m.lines,
                        &m.lengths,
                        &m.cc.state,
                    );
                } else {
                    render_3d_scene_band(&mut b, &geom, st, &scene, loaded, total_lines);
                }
                if st.launcher_open {
                    render_launcher_band(&mut b, &geom, st);
                }
                if caps.xray_active() {
                    render_permissions_band(&mut b, &geom, st, caps);
                }
                b.draw_cursor(px, py);
            }
            if cr.x0 == 0 && cr.x1 == sw {
                let _ = rt.shadow_write_band(&band_slice[..bh * sw], y0 as u32, y1 as u32);
            } else {
                let _ = rt.shadow_write_rect(
                    &band_slice[..bh * sw],
                    cr.x0 as u32,
                    y0 as u32,
                    cr.x1 as u32,
                    y1 as u32,
                );
            }
            y0 = y1;
        }
    }
    // Single uninterrupted PAT1=WC burst + sfence from WB ProtectedPool shadow slabs!
    if dq.full {
        let _ = rt.shadow_present_full();
    } else {
        for rect in rect_list {
            let cr = rect.clip(sw, sh);
            if !cr.empty() {
                let _ = rt.shadow_present_rect(
                    cr.x0 as u32,
                    cr.y0 as u32,
                    cr.x1 as u32,
                    cr.y1 as u32,
                );
            }
        }
    }
    let _ = store_fence;

    let elapsed_us = rdtsc_serialized()
        .raw()
        .wrapping_sub(t0)
        .saturating_mul(1_000_000)
        / hz.max(1);
    st.frames += 1;
    if dq.full {
        st.last_frame_us = elapsed_us;
        st.last_was_partial = false;
    } else {
        st.last_partial_us = elapsed_us;
        st.last_was_partial = true;
    }
}

// ============================================================================
// LIVE EDITOR OPERATIONS, `F5` RUN, LAUNCHER ACTIONS & MOUSE CLICK DISPATCH
// ============================================================================
fn ensure_line_visible(st: &mut StudioState, vis_rows: usize) -> bool {
    let old = st.scroll_top;
    if st.sel_line < st.scroll_top {
        st.scroll_top = st.sel_line;
    } else if vis_rows > 0 && st.sel_line >= st.scroll_top + vis_rows {
        st.scroll_top = st.sel_line + 1 - vis_rows;
    }
    st.scroll_top != old
}

fn mark_buffer_edited(m: &mut ConsoleMemory, st: &mut StudioState) {
    st.file_modified = true;
    m.cc.state[DIRTY] = 1;
    m.cc.state[ERROR] = 0;
}

fn request_run_current(m: &ConsoleMemory, st: &mut StudioState, need_full: bool) {
    st.old_err_line = m.cc.state[ERROR] as usize;
    st.pending_full_after_run = need_full || st.launcher_open || st.desk != DeskId::D1Workstation;
    st.launcher_open = false;
    st.want_run = true;
}

#[inline(never)]
fn apply_run_redraw(m: &ConsoleMemory, st: &mut StudioState, g: &StudioGeom, dq: &mut DirtyQueue) {
    let old_err = st.old_err_line;
    st.old_err_line = 0;
    if st.run_res.err_line > 0 {
        let target = (st.run_res.err_line as usize).saturating_sub(1);
        let total = (m.cc.state[LINES] as usize).max(1).min(128);
        st.sel_line = target.min(total - 1);
        st.sel_col = (st.run_res.err_col as usize).saturating_sub(1);
        if ensure_line_visible(st, g.vis_rows) {
            dq.push(g.editor_body_rect(), g.sw, g.sh);
        } else {
            dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
        }
    }
    if old_err > 0 {
        dq.push(g.editor_line_rect(st.scroll_top, old_err - 1), g.sw, g.sh);
    }
    if st.pending_full_after_run || st.desk != DeskId::D1Workstation {
        st.desk = DeskId::D1Workstation;
        st.direct_fullscreen = false;
        st.pending_full_after_run = false;
        dq.mark_full();
    } else {
        dq.push(g.console_inner_rect(), g.sw, g.sh);
        dq.push(g.top_r, g.sw, g.sh);
        dq.push(g.top_c, g.sw, g.sh);
    }
}

#[inline(never)]
fn load_file_in_studio(
    m: &mut ConsoleMemory,
    st: &mut StudioState,
    g: &StudioGeom,
    dq: &mut DirtyQueue,
    app_id: usize,
    start_line: usize,
) {
    let _ = load_app_buffer(m, app_id);
    let total = (m.cc.state[LINES] as usize).max(1).min(128);
    st.sel_line = start_line.min(total - 1);
    st.sel_col = 0;
    st.scroll_top = 0;
    st.edit_mode = false;
    st.file_modified = false;
    st.run_res = StudioRunSummary::empty();
    if st.desk != DeskId::D1Workstation || st.direct_fullscreen {
        st.desk = DeskId::D1Workstation;
        st.direct_fullscreen = false;
        dq.mark_full();
    } else {
        dq.push(g.editor_header_rect(), g.sw, g.sh);
        dq.push(g.editor_body_rect(), g.sw, g.sh);
        dq.push(g.console_inner_rect(), g.sw, g.sh);
        dq.push(g.top_c, g.sw, g.sh);
        dq.push(g.top_r, g.sw, g.sh);
    }
}

#[inline(never)]
fn execute_launcher_item(
    idx: usize,
    m: &mut ConsoleMemory,
    st: &mut StudioState,
    caps: &mut CapTable,
    g: &StudioGeom,
    dq: &mut DirtyQueue,
) -> bool {
    st.launcher_open = false;
    dq.mark_full();
    match idx % LAUNCH_ITEMS.len() {
        0 => {
            request_run_current(m, st, true);
            false
        }
        1 => {
            load_file_in_studio(m, st, g, dq, 0, 0);
            false
        }
        2 => {
            load_file_in_studio(m, st, g, dq, 2, 16);
            false
        }
        3 => {
            load_file_in_studio(m, st, g, dq, 5, 0);
            false
        }
        4 => {
            load_file_in_studio(m, st, g, dq, 1, 0);
            false
        }
        5 => {
            if matches!(m.auth.mode(), auth_fsm::AuthMode::Unlocked) {
                st.desk = DeskId::D2Studio3D;
                st.direct_fullscreen = true;
            }
            false
        }
        6 => {
            // Physical PS/2 SAS only — programmatic launcher cannot toggle Ring-0 X-Ray!
            false
        }
        _ => true,
    }
}

/// Handle a key in live `INSERT` mode inside the frosted Editor.
/// Uses tight single-line dirty rects whenever possible (`0` Black Hole pixels evaluated!).
#[inline(never)]
fn handle_insert_key(
    ev: KeyEvent,
    m: &mut ConsoleMemory,
    st: &mut StudioState,
    g: &StudioGeom,
    dq: &mut DirtyQueue,
) {
    // Ctrl+R compiles & runs directly even while typing!
    if (ev.mods & 12) != 0 && matches!(ev.ascii, b'r' | b'R') {
        request_run_current(m, st, false);
        return;
    }

    let total_lines = (m.cc.state[LINES] as usize).max(1).min(128);
    if st.sel_line >= total_lines {
        st.sel_line = total_lines - 1;
    }
    let line_len = (m.lengths[st.sel_line] as usize).min(192);
    if st.sel_col > line_len {
        st.sel_col = line_len;
    }

    if ev.ascii == 27 {
        st.edit_mode = false;
        dq.push(g.editor_header_rect(), g.sw, g.sh);
        dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
        dq.push(g.top_r, g.sw, g.sh);
        return;
    }

    if ev.extended {
        let old_line = st.sel_line;
        match ev.code {
            LEFT => {
                if st.sel_col > 0 {
                    st.sel_col -= 1;
                } else if st.sel_line > 0 {
                    st.sel_line -= 1;
                    st.sel_col = (m.lengths[st.sel_line] as usize).min(192);
                }
            }
            RIGHT => {
                if st.sel_col < line_len {
                    st.sel_col += 1;
                } else if st.sel_line + 1 < total_lines {
                    st.sel_line += 1;
                    st.sel_col = 0;
                }
            }
            UP => {
                st.sel_line = st.sel_line.saturating_sub(1);
                let nlen = (m.lengths[st.sel_line] as usize).min(192);
                st.sel_col = st.sel_col.min(nlen);
            }
            DOWN => {
                if st.sel_line + 1 < total_lines {
                    st.sel_line += 1;
                    let nlen = (m.lengths[st.sel_line] as usize).min(192);
                    st.sel_col = st.sel_col.min(nlen);
                }
            }
            HOME => st.sel_col = 0,
            END => st.sel_col = line_len,
            DELETE => {
                if st.sel_col < line_len {
                    for j in st.sel_col..(line_len - 1) {
                        m.lines[st.sel_line][j] = m.lines[st.sel_line][j + 1];
                    }
                    m.lengths[st.sel_line] = (line_len - 1) as u16;
                    mark_buffer_edited(m, st);
                    dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
                    dq.push(g.top_c, g.sw, g.sh);
                    return;
                } else if st.sel_line + 1 < total_lines {
                    let next_len = (m.lengths[st.sel_line + 1] as usize).min(192);
                    if line_len + next_len <= 192 {
                        for j in 0..next_len {
                            m.lines[st.sel_line][line_len + j] = m.lines[st.sel_line + 1][j];
                        }
                        m.lengths[st.sel_line] = (line_len + next_len) as u16;
                        for r in (st.sel_line + 1)..(total_lines - 1) {
                            m.lines[r] = m.lines[r + 1];
                            m.lengths[r] = m.lengths[r + 1];
                        }
                        m.lengths[total_lines - 1] = 0;
                        m.cc.state[LINES] = (total_lines - 1) as u64;
                        mark_buffer_edited(m, st);
                        dq.push(g.editor_body_rect(), g.sw, g.sh);
                        dq.push(g.top_c, g.sw, g.sh);
                        return;
                    }
                }
            }
            _ => return,
        }
        if ensure_line_visible(st, g.vis_rows) {
            dq.push(g.editor_body_rect(), g.sw, g.sh);
        } else {
            dq.push(g.editor_line_rect(st.scroll_top, old_line), g.sw, g.sh);
            if st.sel_line != old_line {
                dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
            }
        }
        dq.push(g.top_c, g.sw, g.sh);
        return;
    }

    match ev.ascii {
        8 => {
            // Backspace
            if st.sel_col > 0 {
                let del_at = st.sel_col - 1;
                for j in del_at..(line_len - 1) {
                    m.lines[st.sel_line][j] = m.lines[st.sel_line][j + 1];
                }
                m.lengths[st.sel_line] = (line_len - 1) as u16;
                st.sel_col = del_at;
                mark_buffer_edited(m, st);
                dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
                dq.push(g.top_c, g.sw, g.sh);
            } else if st.sel_line > 0 {
                let prev = st.sel_line - 1;
                let prev_len = (m.lengths[prev] as usize).min(192);
                if prev_len + line_len <= 192 {
                    for j in 0..line_len {
                        m.lines[prev][prev_len + j] = m.lines[st.sel_line][j];
                    }
                    m.lengths[prev] = (prev_len + line_len) as u16;
                    for r in st.sel_line..(total_lines - 1) {
                        m.lines[r] = m.lines[r + 1];
                        m.lengths[r] = m.lengths[r + 1];
                    }
                    m.lengths[total_lines - 1] = 0;
                    m.cc.state[LINES] = (total_lines - 1) as u64;
                    st.sel_line = prev;
                    st.sel_col = prev_len;
                    let _ = ensure_line_visible(st, g.vis_rows);
                    mark_buffer_edited(m, st);
                    dq.push(g.editor_body_rect(), g.sw, g.sh);
                    dq.push(g.top_c, g.sw, g.sh);
                }
            }
        }
        13 => {
            // Enter: split current line
            if total_lines < 128 {
                for r in (st.sel_line + 1..total_lines).rev() {
                    m.lines[r + 1] = m.lines[r];
                    m.lengths[r + 1] = m.lengths[r];
                }
                let tail_len = line_len.saturating_sub(st.sel_col);
                for j in 0..tail_len {
                    m.lines[st.sel_line + 1][j] = m.lines[st.sel_line][st.sel_col + j];
                }
                m.lengths[st.sel_line] = st.sel_col as u16;
                m.lengths[st.sel_line + 1] = tail_len as u16;
                m.cc.state[LINES] = (total_lines + 1) as u64;
                st.sel_line += 1;
                st.sel_col = 0;
                let _ = ensure_line_visible(st, g.vis_rows);
                mark_buffer_edited(m, st);
                dq.push(g.editor_body_rect(), g.sw, g.sh);
                dq.push(g.top_c, g.sw, g.sh);
            }
        }
        9 => {
            // Tab -> insert up to 4 spaces
            let add = (192usize.saturating_sub(line_len)).min(4);
            if add > 0 {
                for j in (st.sel_col..line_len).rev() {
                    m.lines[st.sel_line][j + add] = m.lines[st.sel_line][j];
                }
                for k in 0..add {
                    m.lines[st.sel_line][st.sel_col + k] = b' ';
                }
                m.lengths[st.sel_line] = (line_len + add) as u16;
                st.sel_col += add;
                mark_buffer_edited(m, st);
                dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
                dq.push(g.top_c, g.sw, g.sh);
            }
        }
        c if (32..=126).contains(&c) => {
            if line_len < 192 {
                for j in (st.sel_col..line_len).rev() {
                    m.lines[st.sel_line][j + 1] = m.lines[st.sel_line][j];
                }
                m.lines[st.sel_line][st.sel_col] = c;
                m.lengths[st.sel_line] = (line_len + 1) as u16;
                st.sel_col += 1;
                let first_mod = !st.file_modified;
                mark_buffer_edited(m, st);
                dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
                dq.push(g.top_c, g.sw, g.sh);
                if first_mod {
                    dq.push(g.editor_header_rect(), g.sw, g.sh);
                }
            }
        }
        _ => {}
    }
}

/// Handle a left mouse click at `(cx, cy)`. Returns `true` to exit Studio back to shell.
#[inline(never)]
fn handle_left_click(
    cx: usize,
    cy: usize,
    m: &mut ConsoleMemory,
    st: &mut StudioState,
    caps: &mut CapTable,
    g: &StudioGeom,
    dq: &mut DirtyQueue,
) -> bool {
    st.clicks += 1;

    // 1. Permissions sheet modal
    if caps.xray_active() {
        let pr = g.perms_rect();
        if !pr.contains(cx, cy) || (cx >= pr.x1.saturating_sub(110) && cy <= pr.y0 + 50) {
            let _ = m.auth.dismiss_xray();
            caps.set_xray(false);
            dq.mark_full();
        } else if cy >= pr.y1.saturating_sub(48) && cx <= pr.x0 + 260 {
            if !caps.try_untrusted_request(2, CAP_PIXEL_CAPTURE) {
                st.denied_count += 1;
            }
            dq.push(pr, g.sw, g.sh);
        }
        return false;
    }

    // 2. Launcher modal
    if st.launcher_open {
        let lr = g.launcher_rect();
        if !lr.contains(cx, cy) {
            st.launcher_open = false;
            dq.mark_full();
            return false;
        }
        let list_y0 = lr.y0 + 66;
        if cy >= list_y0 {
            let idx = (cy - list_y0) / 51;
            if idx < LAUNCH_ITEMS.len() {
                st.launcher_sel = idx;
                return execute_launcher_item(idx, m, st, caps, g, dq);
            }
        }
        return false;
    }

    // 3. Top floating islands (when not direct fullscreen)
    if !st.direct_fullscreen {
        if g.top_l.contains(cx, cy) {
            let rel = cx - g.top_l.x0;
            if rel < 82 {
                if st.desk != DeskId::D1Workstation {
                    st.desk = DeskId::D1Workstation;
                    dq.mark_full();
                }
            } else if rel < 154 {
                if st.desk != DeskId::D2Studio3D {
                    st.desk = DeskId::D2Studio3D;
                    st.edit_mode = false;
                    dq.mark_full();
                }
            } else {
                return true;
            }
            return false;
        }
        if g.top_r.contains(cx, cy) {
            if cx >= g.top_r.x1.saturating_sub(74) {
                return true;
            }
            if cx >= g.top_r.x0 + 82 {
                st.launcher_open = true;
                st.edit_mode = false;
                dq.mark_full();
            }
            return false;
        }
    }

    if st.desk != DeskId::D1Workstation {
        return false;
    }

    // 4. Editor `F5 Run` pill
    if g.f5_pill.contains(cx, cy) {
        request_run_current(m, st, false);
        return false;
    }

    // 5. Editor tabs
    if cy >= g.ed.y0 + 6 && cy <= g.ed.y0 + 46 && cx >= g.ed.x0 + 18 && cx < g.f5_pill.x0 {
        let loaded = m.cc.state[LOADED];
        let mut tx = g.ed.x0 + 22;
        let tabs_max_x = g.f5_pill.x0.saturating_sub(92);
        for &(id, app_id, lbl) in &EDITOR_TABS {
            let f = if loaded == id { &DIN15_SEMI } else { &DIN15_REG };
            let tw = Band::prop_width(lbl, f);
            if tx + tw > tabs_max_x {
                break;
            }
            if cx >= tx.saturating_sub(6) && cx <= tx + tw + 12 {
                load_file_in_studio(m, st, g, dq, app_id, if app_id == 2 { 16 } else { 0 });
                return false;
            }
            tx += tw + 24;
        }
        return false;
    }

    // 6. Editor code area: position caret and enter INSERT mode
    if cx >= g.ed.x0 + 14 && cx <= g.ed.x1 - 14 && cy >= g.code_y0 && cy <= g.ed.y1 - 14 {
        let total_lines = (m.cc.state[LINES] as usize).max(1).min(128);
        let r = (cy - g.code_y0) / ROW_H;
        let idx = (st.scroll_top + r).min(total_lines - 1);
        let len = (m.lengths[idx] as usize).min(192);
        let col = if cx <= g.code_x0 {
            0
        } else {
            ((cx - g.code_x0 + JBM_W / 2) / JBM_W).min(len)
        };
        let old_line = st.sel_line;
        let was_edit = st.edit_mode;
        st.sel_line = idx;
        st.sel_col = col;
        st.edit_mode = true;
        dq.push(g.editor_line_rect(st.scroll_top, old_line), g.sw, g.sh);
        dq.push(g.editor_line_rect(st.scroll_top, idx), g.sw, g.sh);
        dq.push(g.top_c, g.sw, g.sh);
        if !was_edit {
            dq.push(g.editor_header_rect(), g.sw, g.sh);
            dq.push(g.top_r, g.sw, g.sh);
        }
        return false;
    }

    // 7. 3D Viewport `F Full` pill
    if g.vp_pill.contains(cx, cy) {
        st.desk = DeskId::D2Studio3D;
        st.direct_fullscreen = true;
        st.edit_mode = false;
        dq.mark_full();
    }
    false
}

/// Handle a key in `NORMAL` / Launcher / Permissions mode. Returns `true` to exit Studio to shell.
#[inline(never)]
fn handle_normal_key(
    ev: KeyEvent,
    m: &mut ConsoleMemory,
    st: &mut StudioState,
    caps: &mut CapTable,
    g: &StudioGeom,
    dq: &mut DirtyQueue,
) -> bool {
    let total_lines = (m.cc.state[LINES] as usize).max(1).min(128);

    // Arrow/navigation keys in Normal / Launcher mode
    if ev.extended {
        match ev.code {
            UP => {
                if st.launcher_open {
                    st.launcher_sel = if st.launcher_sel == 0 {
                        LAUNCH_ITEMS.len() - 1
                    } else {
                        st.launcher_sel - 1
                    };
                    dq.push(g.launcher_rect(), g.sw, g.sh);
                } else if st.desk == DeskId::D1Workstation {
                    let old = st.sel_line;
                    st.sel_line = st.sel_line.saturating_sub(1);
                    let nlen = (m.lengths[st.sel_line] as usize).min(192);
                    st.sel_col = st.sel_col.min(nlen);
                    if ensure_line_visible(st, g.vis_rows) {
                        dq.push(g.editor_body_rect(), g.sw, g.sh);
                    } else {
                        dq.push(g.editor_line_rect(st.scroll_top, old), g.sw, g.sh);
                        dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
                    }
                    dq.push(g.top_c, g.sw, g.sh);
                }
            }
            DOWN => {
                if st.launcher_open {
                    st.launcher_sel = (st.launcher_sel + 1) % LAUNCH_ITEMS.len();
                    dq.push(g.launcher_rect(), g.sw, g.sh);
                } else if st.desk == DeskId::D1Workstation && st.sel_line + 1 < total_lines {
                    let old = st.sel_line;
                    st.sel_line += 1;
                    let nlen = (m.lengths[st.sel_line] as usize).min(192);
                    st.sel_col = st.sel_col.min(nlen);
                    if ensure_line_visible(st, g.vis_rows) {
                        dq.push(g.editor_body_rect(), g.sw, g.sh);
                    } else {
                        dq.push(g.editor_line_rect(st.scroll_top, old), g.sw, g.sh);
                        dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
                    }
                    dq.push(g.top_c, g.sw, g.sh);
                }
            }
            LEFT if st.desk == DeskId::D1Workstation && !st.launcher_open => {
                st.sel_col = st.sel_col.saturating_sub(1);
                dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
                dq.push(g.top_c, g.sw, g.sh);
            }
            RIGHT if st.desk == DeskId::D1Workstation && !st.launcher_open => {
                let len = (m.lengths[st.sel_line] as usize).min(192);
                if st.sel_col < len {
                    st.sel_col += 1;
                }
                dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
                dq.push(g.top_c, g.sw, g.sh);
            }
            HOME if st.desk == DeskId::D1Workstation && !st.launcher_open => {
                st.sel_col = 0;
                dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
                dq.push(g.top_c, g.sw, g.sh);
            }
            END if st.desk == DeskId::D1Workstation && !st.launcher_open => {
                st.sel_col = (m.lengths[st.sel_line] as usize).min(192);
                dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
                dq.push(g.top_c, g.sw, g.sh);
            }
            PAGE_UP if st.desk == DeskId::D1Workstation && !st.launcher_open => {
                st.sel_line = st.sel_line.saturating_sub(g.vis_rows.max(1));
                let _ = ensure_line_visible(st, g.vis_rows);
                dq.push(g.editor_body_rect(), g.sw, g.sh);
                dq.push(g.top_c, g.sw, g.sh);
            }
            PAGE_DOWN if st.desk == DeskId::D1Workstation && !st.launcher_open => {
                st.sel_line = (st.sel_line + g.vis_rows.max(1)).min(total_lines - 1);
                let _ = ensure_line_visible(st, g.vis_rows);
                dq.push(g.editor_body_rect(), g.sw, g.sh);
                dq.push(g.top_c, g.sw, g.sh);
            }
            _ => {}
        }
        return false;
    }

    match ev.ascii {
        b'q' | 27 => {
            if caps.xray_active() {
                let _ = m.auth.dismiss_xray();
                caps.set_xray(false);
                dq.mark_full();
            } else if st.launcher_open {
                st.launcher_open = false;
                dq.mark_full();
            } else if st.direct_fullscreen {
                st.direct_fullscreen = false;
                dq.mark_full();
            } else {
                return true;
            }
        }
        b' ' | b'/' => {
            st.launcher_open = !st.launcher_open;
            if st.launcher_open {
                caps.set_xray(false);
            }
            dq.mark_full();
        }
        13 if st.launcher_open => {
            return execute_launcher_item(st.launcher_sel, m, st, caps, g, dq);
        }
        b'i' | b'I' if st.desk == DeskId::D1Workstation && !st.launcher_open && !caps.xray_active() => {
            st.edit_mode = true;
            dq.push(g.editor_header_rect(), g.sw, g.sh);
            dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
            dq.push(g.top_r, g.sw, g.sh);
        }
        b'a' if st.desk == DeskId::D1Workstation && !st.launcher_open && !caps.xray_active() => {
            st.sel_col = (m.lengths[st.sel_line] as usize).min(192);
            st.edit_mode = true;
            dq.push(g.editor_header_rect(), g.sw, g.sh);
            dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
            dq.push(g.top_c, g.sw, g.sh);
            dq.push(g.top_r, g.sw, g.sh);
        }
        b'r' | b'R' if !st.launcher_open && !caps.xray_active() => {
            request_run_current(m, st, false);
        }
        b'1' => {
            st.desk = DeskId::D1Workstation;
            st.direct_fullscreen = false;
            st.launcher_open = false;
            dq.mark_full();
        }
        b'2' => {
            st.desk = DeskId::D2Studio3D;
            st.direct_fullscreen = false;
            st.launcher_open = false;
            dq.mark_full();
        }
        b'3' => return true,
        b'n' | b'N' if st.desk == DeskId::D1Workstation && !st.launcher_open => {
            let cur = m.cc.state[LOADED] as usize;
            let next = if cur == 0 || cur >= APPS.len() { 0 } else { cur };
            load_file_in_studio(m, st, g, dq, next, 0);
        }
        b's' | b'S' => {
            st.show_timing = !st.show_timing;
            dq.push(g.top_r, g.sw, g.sh);
        }
        b'f' | b'F' => {
            if st.desk == DeskId::D1Workstation {
                st.desk = DeskId::D2Studio3D;
                st.direct_fullscreen = true;
            } else {
                st.direct_fullscreen = !st.direct_fullscreen;
            }
            st.launcher_open = false;
            dq.mark_full();
        }
        b'a' | b'A' => {
            st.msaa_ring = true;
            st.ab_split = false;
            dq.mark_full();
        }
        b'b' | b'B' => {
            st.msaa_ring = false;
            st.ab_split = false;
            dq.mark_full();
        }
        b'c' | b'C' => {
            st.ab_split = !st.ab_split;
            dq.mark_full();
        }
        b'[' | b'k' | b'K' => {
            if st.launcher_open {
                st.launcher_sel = if st.launcher_sel == 0 {
                    LAUNCH_ITEMS.len() - 1
                } else {
                    st.launcher_sel - 1
                };
                dq.push(g.launcher_rect(), g.sw, g.sh);
            } else if st.desk == DeskId::D1Workstation {
                let old = st.sel_line;
                st.sel_line = st.sel_line.saturating_sub(1);
                let nlen = (m.lengths[st.sel_line] as usize).min(192);
                st.sel_col = st.sel_col.min(nlen);
                if ensure_line_visible(st, g.vis_rows) {
                    dq.push(g.editor_body_rect(), g.sw, g.sh);
                } else {
                    dq.push(g.editor_line_rect(st.scroll_top, old), g.sw, g.sh);
                    dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
                }
                dq.push(g.top_c, g.sw, g.sh);
            } else {
                st.orbit_phase = st.orbit_phase.wrapping_sub(16);
                dq.mark_full();
            }
        }
        b']' | b'j' | b'J' => {
            if st.launcher_open {
                st.launcher_sel = (st.launcher_sel + 1) % LAUNCH_ITEMS.len();
                dq.push(g.launcher_rect(), g.sw, g.sh);
            } else if st.desk == DeskId::D1Workstation {
                if st.sel_line + 1 < total_lines {
                    let old = st.sel_line;
                    st.sel_line += 1;
                    let nlen = (m.lengths[st.sel_line] as usize).min(192);
                    st.sel_col = st.sel_col.min(nlen);
                    if ensure_line_visible(st, g.vis_rows) {
                        dq.push(g.editor_body_rect(), g.sw, g.sh);
                    } else {
                        dq.push(g.editor_line_rect(st.scroll_top, old), g.sw, g.sh);
                        dq.push(g.editor_line_rect(st.scroll_top, st.sel_line), g.sw, g.sh);
                    }
                    dq.push(g.top_c, g.sw, g.sh);
                }
            } else {
                st.orbit_phase = st.orbit_phase.wrapping_add(16);
                dq.mark_full();
            }
        }
        b'x' | b'X' => {
            let next = !caps.xray_active();
            caps.set_xray(next);
            if next {
                st.launcher_open = false;
                if !caps.try_untrusted_request(2, CAP_PIXEL_CAPTURE) {
                    st.denied_count += 1;
                }
            }
            dq.mark_full();
        }
        b't' | b'T' => {
            if !caps.try_untrusted_request(2, CAP_PIXEL_CAPTURE) {
                st.denied_count += 1;
            }
            if caps.xray_active() {
                dq.push(g.perms_rect(), g.sw, g.sh);
            }
        }
        _ => {}
    }
    false
}

fn log_state(tag: &str, st: &StudioState, perms_open: bool) {
    log_str(tag);
    log_str(" desk=");
    log_str(if st.desk == DeskId::D1Workstation { "code" } else { "3d" });
    log_str(" edit=");
    log_dec(st.edit_mode as u64);
    log_str(" launch=");
    log_dec(st.launcher_open as u64);
    log_str(" full=");
    log_dec(st.direct_fullscreen as u64);
    log_str(" perms=");
    log_dec(perms_open as u64);
    log_str(" ln=");
    log_dec((st.sel_line + 1) as u64);
    log_str(":");
    log_dec((st.sel_col + 1) as u64);
    log_str(" ptr=");
    log_dec(st.pointer.x() as u64);
    log_str("x");
    log_dec(st.pointer.y() as u64);
    log_str(" pkts=");
    log_dec(st.pointer.packets_ok());
    log_str(" clicks=");
    log_dec(st.clicks);
    log_str(" mode=");
    log_str(if st.last_was_partial { "dirty" } else { "full" });
    log_str(" frame_us=");
    log_dec(st.last_frame_us);
    log_str(" partial_us=");
    log_dec(st.last_partial_us);
    log_str(" kstack=");
    log_dec(kstack_high_water());
    log_str("\n");
}

#[inline(never)]
fn run_studio_slice(
    rt: &KernelRuntime,
    m: &mut ConsoleMemory,
    hz: u64,
    hv: bool,
    st: &mut StudioState,
) -> StudioExit {
    let gop = rt.info().gop;
    let geom = StudioGeom::compute(gop.h_res as usize, gop.v_res as usize);
    let mut caps = init_caps();

    if !st.initialized {
        let mut init_dq = DirtyQueue::new();
        init_dq.mark_full();
        render_dirty_queue(rt, m, st, &caps, &init_dq, hz);
        st.initialized = true;
        log_state("STEP16_STUDIO_READY", st, caps.xray_active());
    } else if st.pending_run_redraw {
        st.pending_run_redraw = false;
        let mut post_dq = DirtyQueue::new();
        apply_run_redraw(m, st, &geom, &mut post_dq);
        render_dirty_queue(rt, m, st, &caps, &post_dq, hz);
        log_state("STEP16_STUDIO_FRAME", st, caps.xray_active());
    }

    let idle_limit = hz.saturating_mul(if hv { 30 } else { 300 });
    let period = (hz / 1_000_000) * kernel_hal::kbd::POLL_PERIOD_US;
    let mut last_activity = rdtsc_serialized().raw();
    let mut target = last_activity.saturating_add(period);
    let mut clock = boot_guards::MonotonicClock::new(last_activity);

    loop {
        if m.keys.reboot {
            return StudioExit::Reboot;
        }
        let mut dq = DirtyQueue::new();
        let mut exit_to_shell = false;

        // 0. Step 18 physical PS/2 Lock (`Super+L` / `Ctrl+Alt+L`) & SAS X-Ray (`Super+Shift+Esc`)
        if let Some(origin) = m.keys.take_physical_lock() {
            return StudioExit::Lock(origin);
        }
        if let Some(origin) = m.keys.take_physical_sas() {
            last_activity = rdtsc_serialized().raw();
            if m.auth.try_sas_toggle(origin, auth_fsm::KeyKind::SasChord) {
                let next = matches!(m.auth.mode(), auth_fsm::AuthMode::XRay);
                caps.set_xray(next);
                if next {
                    st.direct_fullscreen = false;
                    st.launcher_open = false;
                }
                dq.mark_full();
            }
        }

        // 1. Hardware F5 trigger (works in BOTH Insert and Normal modes!)
        if m.keys.take_studio_f5() {
            last_activity = rdtsc_serialized().raw();
            request_run_current(m, st, false);
        }

        // 2. Keyboard events
        while !st.want_run {
            let Some((ev, _, _)) = m.keys.pop() else {
                break;
            };
            last_activity = rdtsc_serialized().raw();
            if st.edit_mode
                && st.desk == DeskId::D1Workstation
                && !st.launcher_open
                && !caps.xray_active()
            {
                handle_insert_key(ev, m, st, &geom, &mut dq);
            } else if handle_normal_key(ev, m, st, &mut caps, &geom, &mut dq) {
                exit_to_shell = true;
                break;
            }
        }
        if exit_to_shell {
            return StudioExit::Shell;
        }

        // 3. Verified `aux_ps2` PS/2 touchpad/mouse packets (coalesced per poll!)
        let old_px = st.pointer.x();
        let old_py = st.pointer.y();
        let mut clicked_at: Option<(usize, usize)> = None;
        while let Some((s, d)) = m.keys.pop_aux() {
            if let AuxAction::Event(pe) = st.pointer.feed_byte(s, d) {
                last_activity = rdtsc_serialized().raw();
                if pe.left_clicked {
                    clicked_at = Some((pe.x as usize, pe.y as usize));
                }
            }
        }
        let new_px = st.pointer.x();
        let new_py = st.pointer.y();
        if new_px != old_px || new_py != old_py {
            dq.push(geom.cursor_rect(old_px, old_py), geom.sw, geom.sh);
            dq.push(geom.cursor_rect(new_px, new_py), geom.sw, geom.sh);
        }
        if !st.want_run {
            if let Some((cx, cy)) = clicked_at {
                if handle_left_click(cx, cy, m, st, &mut caps, &geom, &mut dq) {
                    return StudioExit::Shell;
                }
            }
        }

        // Pop this ~1.8 KiB UI stack frame BEFORE compiling/running in Ring 3!
        if st.want_run {
            return StudioExit::RunCurrent;
        }

        // 4. Composite & blit ONLY dirty rectangles (or full frame on mode switches)!
        if dq.any() {
            render_dirty_queue(rt, m, st, &caps, &dq, hz);
            log_state("STEP16_STUDIO_FRAME", st, caps.xray_active());
        }

        let now = rdtsc_serialized().raw();
        let _ = clock.observe(now);
        if now.wrapping_sub(last_activity) >= idle_limit {
            log_state("STEP16_STUDIO_IDLE", st, caps.xray_active());
            return StudioExit::Shell;
        }
        if now >= target {
            let _ = m.keys.poll();
            target = now.saturating_add(period);
        } else {
            pause_spin();
        }
    }
}

/// Interactive CreateOS Studio session used by both `login.rs` (Step 18 Session Mode)
/// and `console.rs` (`studio` command). Caller owns `ShadowFb` lifetime when invoked from login.
#[inline(never)]
pub fn run_studio_session(
    rt: &mut KernelRuntime,
    m: &mut ConsoleMemory,
    hz: u64,
    hv: bool,
    start_desk: DeskId,
    _start_light: bool,
    tokens: Option<(auth_fsm::SessionToken, membrane_cap::MembraneToken)>,
) -> StudioSessionExit {
    if let Some((st_tok, mem_tok)) = tokens {
        if !m.auth.token_valid(st_tok, 0) || !m.mem.token_valid(mem_tok) {
            return StudioSessionExit::Shell;
        }
    }
    let gop = rt.info().gop;
    if gop.h_res < 800 || gop.v_res < 600 || gop.h_res > 3840 || gop.v_res > 2160 {
        log_str("STEP16_STUDIO_SKIP dims\n");
        return StudioSessionExit::Shell;
    }
    if m.cc.state[LOADED] == 0 && m.lengths[0] == 0 {
        let _ = load_app_buffer(m, 2);
    }

    let mut st = StudioState::new(start_desk, gop.h_res as u16, gop.v_res as u16);
    if m.cc.state[LOADED] == 3 {
        st.sel_line = 16;
    }

    // Enable polled PS/2 AUX capture strictly while inside Studio; disabled unconditionally on exit!
    m.keys.enable_aux_studio(hz);

    let exit = loop {
        match run_studio_slice(rt, m, hz, hv, &mut st) {
            StudioExit::Shell => break StudioSessionExit::Shell,
            StudioExit::Reboot => break StudioSessionExit::Reboot,
            StudioExit::Lock(origin) => break StudioSessionExit::Lock(origin),
            StudioExit::RunCurrent => {
                st.want_run = false;
                if let Some((st_tok, mem_tok)) = tokens {
                    if !m.auth.token_valid(st_tok, 0) || !m.mem.token_valid(mem_tok) {
                        break StudioSessionExit::Shell;
                    }
                }
                compile_and_run_studio(rt, m, hz, st.file_modified, &mut st.run_res);
                st.pending_run_redraw = true;
            }
        }
    };

    m.keys.disable_aux_studio(hz);
    log_state("STEP16_STUDIO_EXIT", &st, false);
    exit
}

/// Interactive bare-metal CreateOS Frosted-Glass Studio trampoline (Step 17 + Step 18 ShadowFb).
/// Returns `StudioSessionExit` cleanly to `console.rs` so Lock executes the full R1-R6 barrier
/// iteratively without nesting Studio and Login stack frames!
#[inline(never)]
pub fn run_studio(
    rt: &mut KernelRuntime,
    m: &mut ConsoleMemory,
    hz: u64,
    hv: bool,
    start_desk: DeskId,
    start_light: bool,
) -> StudioSessionExit {
    let _slabs = rt.shadow_fb_acquire();
    let exit = run_studio_session(rt, m, hz, hv, start_desk, start_light, None);
    rt.shadow_fb_release();
    exit
}
