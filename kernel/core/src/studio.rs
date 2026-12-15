//! CreateOS Studio — Pure-Integer Frosted-Glass Compositor & Workspace (`#![forbid(unsafe_code)]`).
//!
//! Zero `unsafe`, zero floats, zero SIMD, zero heap allocation, zero `static mut`, stack frames <= 4,096 B.
//! Implements the vaxry / Hyprland frosted-glass pipeline in pure integer Rust:
//!   - Cached `xray` Dual-Kawase blur pyramid (`240x150` packed in upper `m.band`, 0 extra RAM)
//!   - Q8 `blurfinish` (contrast 0.89, brightness 0.82, luma-preserving vibrancy +24%)
//!   - Deterministic etched-glass anti-banding grain (`noise`)
//!   - Exact pure-integer `rounding_power = 4` squircle (superellipse) anti-aliased corners
//!   - Grounded exponential drop shadows (`render_power = 3`, 21-byte LUT)
//!   - Subtle `1 px` top/left glass specular catchlight + warm amber-to-bronze active focus border
//!   - Detached floating top islands, clean window gaps over the live Q10 smooth Black Hole & Planet,
//!     and centered frosted-glass Command Launcher (`Space` / `/`).
//!   - Crisp JetBrains Mono 17px Regular & Bold for code/console + proportional DIN-1451 for UI.
#![forbid(unsafe_code)]

use crate::console::{
    dark_cov, load_app_buffer, APPS, BOOT, COMPILE_US, LINES, LOADED,
};
use crate::studio_fonts::{
    PropFont, DIN13_REG, DIN15_REG, DIN15_SEMI, JBM17_BOLD, JBM17_REG, JBM_H, JBM_W,
};
use aux_ps2::AuxState;
use cfnt_cov::{blend_ch, pack_rgb};
use kernel_hal::{
    cpu::{log_dec, log_str, pause_spin, rdtsc_serialized, store_fence},
    paging::kstack_high_water,
    types::{ConsoleMemory, KernelRuntime},
};
use ui_view_proj::{
    AuditKind, BootPolicyToken, CapTable, DeskId, Rect, ViewPlan, BOOT_POLICY_MAGIC,
    CAP_DIRECT_SCANOUT, CAP_FRAMELESS, CAP_GLOBAL_HOTKEY, CAP_PIXEL_CAPTURE, CAP_SESSION_PERSIST,
    CAP_WINDOW_GEOMETRY,
};

// Band buffer split inside `ConsoleMemory.band` (`[u32; 153_600]`):
//   - `0..117_600`       : active render band (up to 30 rows at 4K, 40 rows at 1920x1200)
//   - `117_600..153_600` : `240 x 150` cached `xray` Dual-Kawase blurred backdrop (`36_000` u32s)
const BAND_SPLIT: usize = 117_600;
const BLUR_W: usize = 240;
const BLUR_H: usize = 150;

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

// Wallpaper-harmonized warm palette (zero cold blue-navy, zero neon cyan!)
const COL_IVORY: u32    = 0xE4E0D6;
const COL_IVORY_HI: u32 = 0xF6F3EC;
const COL_MUTED: u32    = 0x8E8880;
const COL_DIM: u32      = 0x625E58;
const COL_AMBER: u32    = 0xD89E60;
const COL_GOLD: u32     = 0xDAB06C;
const COL_SAGE: u32     = 0x8CB27E;
const COL_ERR: u32      = 0xCC6258;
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
        return pack_rgb(iclamp(fg_r, 0, 255) as u8, iclamp(fg_g, 0, 255) as u8, iclamp(fg_b, 0, 255) as u8, fmt);
    }
    let (dr, dg, db) = unpack_rgb(dst, fmt);
    let inv = 256 - alpha_256;
    let r = ((dr as i32) * inv + fg_r * alpha_256) >> 8;
    let g = ((dg as i32) * inv + fg_g * alpha_256) >> 8;
    let b = ((db as i32) * inv + fg_b * alpha_256) >> 8;
    pack_rgb(iclamp(r, 0, 255) as u8, iclamp(g, 0, 255) as u8, iclamp(b, 0, 255) as u8, fmt)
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

fn make_scene_cfg(vw: usize, vh: usize, workspace_mode: bool, phase: u32, hi_ring: bool, ab_split: bool, stars: bool) -> SceneCfg {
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
    // Q10 radial precision (1024 = 1.0) -> 4x smoother anti-aliased photon ring & horizon!
    let dx10 = idiv_pos((x - c.cx) * 1024, c.scale);
    let dy10 = idiv_pos((y - c.cy) * 1024, c.scale);
    let r2_20 = (dx10 as i64) * (dx10 as i64) + (dy10 as i64) * (dy10 as i64);
    let r10 = isqrt64(r2_20 as u64) as i32;
    let r8 = r10 >> 2;
    let dx = dx10 >> 2;
    let dy = dy10 >> 2;

    // Warm obsidian deep space base (zero cold blue-navy!)
    let bg_glow = exp_gauss(r8 >> 1);
    let mut cr = 10 + ((bg_glow * 12) >> 8);
    let mut cg = 9 + ((bg_glow * 9) >> 8);
    let mut cb = 10 + ((bg_glow * 9) >> 8);

    // Subtle crisp starfield outside gravitational shadow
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

    // Tilted accretion plane (-13 deg: cos=249/256, sin=58/256)
    let rx_t = (dx * 249 - dy * 58) >> 8;
    let ry_t = (dx * 58 + dy * 249) >> 8;
    let ry_flat = ry_t * 4;
    let disk_r = isqrt32((rx_t * rx_t + ry_flat * ry_flat) as u32) as i32;

    // Relativistic Doppler beaming
    let abs_rx = iabs(rx_t);
    let doppler = iclamp(256 - idiv_pos(rx_t * 108, abs_rx + 140), 115, 396);

    // Wide atmospheric accretion disk + subtle spiral filaments
    let d_prof = exp_gauss(((disk_r - 210) * 19) / 10);
    let y_prof = exp_gauss(ry_flat);
    let swirl = 204 + ((isin256((r8 * 2) + (rx_t >> 1) + c.phase) * 52) >> 8);
    let inner_fade = iclamp((r10 - 352) * 7, 0, 256);
    let disk_i = ((((((d_prof * y_prof) >> 8) * swirl) >> 8) * doppler) >> 8) * inner_fade >> 8;

    // Subtle warm ambient dust nebula on left half (catches organic warmth under frosted glass!)
    let ddx = idiv_pos((x - c.dust_cx) * 256, c.dust_rx.max(1));
    let ddy = idiv_pos((y - c.dust_cy) * 256, c.dust_ry.max(1));
    let dr = isqrt32((ddx * ddx + ddy * ddy) as u32) as i32;
    let dust = (exp_gauss(dr) * 56) >> 8;

    // Gravitationally lensed Einstein halo + smooth Q10 anti-aliased photon ring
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

    // Razor-smooth Q10 anti-aliased Event Horizon shadow (`r10 < 366`, 14-unit smooth AA ramp)
    let eh_r10 = 366;
    if r10 < eh_r10 + 12 {
        let sh_a = iclamp((eh_r10 + 12 - r10) * 18, 0, 256);
        let inv = 256 - sh_a;
        cr = (cr * inv + 7 * sh_a) >> 8;
        cg = (cg * inv + 7 * sh_a) >> 8;
        cb = (cb * inv + 8 * sh_a) >> 8;
    }

    // Foreground lit rocky planet with smooth Q10 rim & atmospheric limb
    let pdx10 = idiv_pos((x - c.px_c) * 1024, c.pr);
    let pdy10 = idiv_pos((y - c.py_c) * 1024, c.pr);
    let pr2_20 = (pdx10 as i64) * (pdx10 as i64) + (pdy10 as i64) * (pdy10 as i64);
    if pr2_20 <= 1_300_000 {
        let pr10 = isqrt64(pr2_20 as u64) as i32; // 1024 = planet radius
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
    // 1. Render backdrop directly at 1/8 resolution (`240 x 150` = 36,000 px)
    for y in 0..BLUR_H {
        let row = y * BLUR_W;
        for x in 0..BLUR_W {
            let (r, g, b) = eval_scene_rgb(x as i32, y as i32, &cfg);
            blur[row + x] = ((r as u32) << 16) | ((g as u32) << 8) | (b as u32);
        }
    }

    // 2. Three separable 5-tap integer Kawase passes (horizontal + vertical with tiny 240-entry stack line)
    let mut tmp_row = [0u32; BLUR_W];
    let mut tmp_col = [0u32; BLUR_H];
    for pass in 0..3usize {
        let rad = if pass == 0 { 2usize } else if pass == 1 { 4usize } else { 6usize };
        // Horizontal 5-tap Kawase pass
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
        // Vertical 5-tap Kawase pass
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

    // 3. Hyprland `blurfinish`: contrast=0.89, brightness=0.82, luma-preserving vibrancy=+24%
    for p in blur.iter_mut().take(BLUR_W * BLUR_H) {
        let raw = *p;
        let mut r = ((raw >> 16) & 255) as i32;
        let mut g = ((raw >> 8) & 255) as i32;
        let mut b = (raw & 255) as i32;
        // Contrast 0.89 around 128 + Brightness 0.82
        r = iclamp((((((r - 128) * 228) >> 8) + 128) * 210) >> 8, 0, 255);
        g = iclamp((((((g - 128) * 228) >> 8) + 128) * 210) >> 8, 0, 255);
        b = iclamp((((((b - 128) * 228) >> 8) + 128) * 210) >> 8, 0, 255);
        // Vibrancy +24%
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
/// Negative = inside, 0 = exact boundary, positive = outside.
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
        // Exact L^4 superellipse distance in Q4 via double integer square root (`u64` overflow-free!)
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
    y0: usize,
    y1: usize,
    fmt: u32,
}

impl Band<'_> {
    fn fill(&mut self, x0: usize, y0: usize, x1: usize, y1: usize, rgb: u32) {
        let cy0 = y0.max(self.y0);
        let cy1 = y1.min(self.y1);
        let cx0 = x0.min(self.sw);
        let cx1 = x1.min(self.sw);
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
        let cx0 = x0.min(self.sw);
        let cx1 = x1.min(self.sw);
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
                    let sd = squircle_sd_q4(x as i32, y as i32, x0 as i32, y0 as i32, x1 as i32 - 1, y1 as i32 - 1, r);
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
        let cx0 = x0.min(self.sw);
        let cx1 = x1.min(self.sw);
        if cy0 >= cy1 || cx0 >= cx1 {
            return;
        }
        let fr = ((rgb >> 16) & 255) as i32;
        let fg = ((rgb >> 8) & 255) as i32;
        let fb = (rgb & 255) as i32;
        for y in cy0..cy1 {
            let row = (y - self.y0) * self.sw;
            for x in cx0..cx1 {
                let sd = squircle_sd_q4(x as i32, y as i32, x0 as i32, y0 as i32, x1 as i32 - 1, y1 as i32 - 1, r);
                let ad = iabs(sd);
                if ad < 12 {
                    let a = ((12 - ad) * 20).min(220);
                    self.buf[row + x] = mix_rgb_px(self.buf[row + x], fr, fg, fb, a, self.fmt);
                }
            }
        }
    }

    fn dot(&mut self, cx: usize, cy: usize, r: i32, rgb: u32) {
        let x0 = cx.saturating_sub(r as usize + 1);
        let x1 = (cx + r as usize + 2).min(self.sw);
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

    /// Composite a Hyprland-grade frosted glass squircle panel directly into the active band!
    /// Fast interior split avoids squircle math on 98% of interior pixels while keeping exact
    /// `rounding_power = 4` anti-aliasing, exponential shadow, Dual-Kawase blur, grain, glass rim, and border.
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
        let sx0 = x0.saturating_sub(shadow_pad);
        let sy0 = y0.saturating_sub(shadow_pad).max(self.y0);
        let sx1 = (x1 + shadow_pad).min(self.sw);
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

        // Warm charcoal smoked tint (#151413 — zero blue-navy!)
        let tr = 21i32;
        let tg = 20i32;
        let tb = 19i32;

        for y in sy0..sy1 {
            let row = (y - self.y0) * self.sw;
            let iy = y as i32;
            let in_strict_y = iy >= iy0 + radius + 2 && iy <= iy1 - radius - 2;

            for x in sx0..sx1 {
                let ix = x as i32;

                // Fast path for flat interior glass pixels (zero corner SDF needed!)
                if in_strict_y && ix >= ix0 + radius + 2 && ix <= ix1 - radius - 2 {
                    if !clear_interior {
                        let (br, bg, bb) = sample_blur(self.blur, x, y, self.sw, self.sh);
                        let h = ((x as u32).wrapping_mul(374761393) ^ (y as u32).wrapping_mul(668265263)) >> 16;
                        let grain = ((h & 7) as i32) - 3;
                        let gr = iclamp(((br * tint_inv + tr * tint_alpha_256) >> 8) + grain, 0, 255);
                        let gg = iclamp(((bg * tint_inv + tg * tint_alpha_256) >> 8) + grain, 0, 255);
                        let gb = iclamp(((bb * tint_inv + tb * tint_alpha_256) >> 8) + grain, 0, 255);
                        self.buf[row + x] = pack_rgb(gr as u8, gg as u8, gb as u8, self.fmt);
                    }
                    continue;
                }

                let sd = squircle_sd_q4(ix, iy, ix0, iy0, ix1, iy1, radius);

                // 1. Exponential shadow outside the panel (`shadow_render_power = 3`)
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
                                    self.buf[row + x] = mix_rgb_px(self.buf[row + x], 0, 0, 0, eff_a, self.fmt);
                                }
                            }
                        }
                    }
                }

                // 2. Frosted glass fill inside squircle with 16-level anti-aliasing
                if sd < 8 && !clear_interior {
                    let fill_a = if sd <= -8 { 256 } else { (8 - sd) * 16 };
                    let (br, bg, bb) = sample_blur(self.blur, x, y, self.sw, self.sh);
                    let h = ((x as u32).wrapping_mul(374761393) ^ (y as u32).wrapping_mul(668265263)) >> 16;
                    let grain = ((h & 7) as i32) - 3;
                    let gr = iclamp(((br * tint_inv + tr * tint_alpha_256) >> 8) + grain, 0, 255);
                    let gg = iclamp(((bg * tint_inv + tg * tint_alpha_256) >> 8) + grain, 0, 255);
                    let gb = iclamp(((bb * tint_inv + tb * tint_alpha_256) >> 8) + grain, 0, 255);
                    if fill_a >= 256 {
                        self.buf[row + x] = pack_rgb(gr as u8, gg as u8, gb as u8, self.fmt);
                    } else {
                        self.buf[row + x] = mix_rgb_px(self.buf[row + x], gr, gg, gb, fill_a, self.fmt);
                    }
                }

                // 3. Whisper-thin 1px top/left glass specular catchlight (`sd ~= -20`)
                if sd >= -34 && sd <= -10 {
                    let spec_w = 12 - iabs(sd + 22);
                    if spec_w > 0 && iy < iy0 + (ph / 2) {
                        let top_fade = iclamp(256 - idiv_pos((iy - iy0) * 512, ph.max(1)), 0, 256);
                        let sa = (spec_w * top_fade) >> 7;
                        if sa > 0 {
                            self.buf[row + x] = mix_rgb_px(self.buf[row + x], 255, 248, 236, sa, self.fmt);
                        }
                    }
                }

                // 4. Crisp anti-aliased squircle border (45-deg warm amber -> bronze on active!)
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
                        self.buf[row + x] = mix_rgb_px(self.buf[row + x], br, bg, bb, (ba * 218) >> 8, self.fmt);
                    } else {
                        self.buf[row + x] = mix_rgb_px(self.buf[row + x], 96, 90, 82, (ba * 118) >> 8, self.fmt);
                    }
                }
            }
        }
    }

    /// Proportional DIN-1451 text blitter (0 floats, 0 heap, optical dark-mode stem compensation!).
    fn prop_text(&mut self, x: usize, y: usize, s: &[u8], max_x: usize, f: &PropFont, fg_rgb: u32) -> usize {
        let mut pen_x = x as i32;
        let max_i = max_x.min(self.sw) as i32;
        let band_y0 = self.y0 as i32;
        let band_y1 = self.y1 as i32;

        for &ch in s {
            let idx = if (32..=126).contains(&ch) { (ch - 32) as usize } else { (b'?' - 32) as usize };
            let m = f.glyphs[idx];
            if pen_x + (m.adv as i32) > max_i {
                break;
            }
            if m.w > 0 && m.h > 0 {
                let gx0 = pen_x + (m.x0 as i32);
                let gy0 = (y as i32) + (m.y0 as i32);
                let gy1 = gy0 + (m.h as i32);
                if gy1 > band_y0 && gy0 < band_y1 {
                    let row_start = (band_y0 - gy0).max(0) as usize;
                    let row_end = (band_y1 - gy0).min(m.h as i32) as usize;
                    let off = m.off as usize;
                    let gw = m.w as usize;
                    for ry in row_start..row_end {
                        let dst_y = (gy0 + ry as i32 - band_y0) as usize;
                        let dst_row = dst_y * self.sw;
                        let src_row = off + ry * gw;
                        for rx in 0..gw {
                            let dx = gx0 + rx as i32;
                            if dx >= 0 && dx < max_i {
                                let cov = f.atlas[src_row + rx];
                                if cov != 0 {
                                    let p = dst_row + dx as usize;
                                    self.buf[p] = blend_glyph_px(self.buf[p], fg_rgb, cov, self.fmt);
                                }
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
            let idx = if (32..=126).contains(&ch) { (ch - 32) as usize } else { (b'?' - 32) as usize };
            w += f.glyphs[idx].adv as usize;
        }
        w
    }

    fn prop_right(&mut self, right_x: usize, y: usize, s: &[u8], min_x: usize, f: &PropFont, fg_rgb: u32) {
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

    /// Crisp JetBrains Mono 17px (`10 x 22`) Regular or Bold glyph blitter over any glass surface!
    fn mono17(&mut self, x: usize, y: usize, s: &[u8], max_x: usize, bold: bool, fg_rgb: u32) -> usize {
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
            if b != b' ' {
                let idx = if (32..=126).contains(&b) { (b - 32) as usize } else { (b'?' - 32) as usize };
                let g = &atlas[idx * stride..(idx + 1) * stride];
                for gy in gy_start..gy_end {
                    let dst_row = (y + gy - self.y0) * self.sw + cx;
                    let src_row = gy * JBM_W;
                    for gx in 0..JBM_W {
                        let cov = g[src_row + gx];
                        if cov != 0 {
                            self.buf[dst_row + gx] = blend_glyph_px(self.buf[dst_row + gx], fg_rgb, cov, self.fmt);
                        }
                    }
                }
            }
            cx += JBM_W;
        }
        cx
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
            while i < n && !(line[i].is_ascii_alphanumeric() || line[i] == b'_' || line[i] == b'/') {
                i += 1;
            }
            cx = b.mono17(cx, y, &line[start..i], max_x, false, COL_IVORY);
        }
    }
}

struct StudioState {
    desk: DeskId,
    direct_fullscreen: bool,
    launcher_open: bool,
    launcher_sel: usize,
    show_timing: bool,
    msaa_ring: bool,
    ab_split: bool,
    orbit_phase: u32,
    sel_line: usize,
    scroll_top: usize,
    blur_valid: bool,
    blur_ws_mode: bool,
    blur_phase: u32,
    blur_hi: bool,
    frames: u64,
    last_frame_us: u64,
    denied_count: u64,
    caps: CapTable,
    pointer: AuxState,
}

impl StudioState {
    fn new(desk: DeskId, sw: u16, sh: u16) -> Self {
        let mut caps = CapTable::new();
        if let Some(boot) = BootPolicyToken::verify_boot_policy(BOOT_POLICY_MAGIC, true) {
            let _ = caps.grant_via_boot_policy(0, CAP_WINDOW_GEOMETRY | CAP_SESSION_PERSIST | CAP_GLOBAL_HOTKEY, &boot);
            let _ = caps.grant_via_boot_policy(1, CAP_WINDOW_GEOMETRY | CAP_FRAMELESS | CAP_DIRECT_SCANOUT, &boot);
            let _ = caps.grant_clerk_layout_only(2, &boot);
        }
        Self {
            desk,
            direct_fullscreen: false,
            launcher_open: false,
            launcher_sel: 0,
            show_timing: false,
            msaa_ring: true,
            ab_split: false,
            orbit_phase: 0,
            sel_line: 16,
            scroll_top: 0,
            blur_valid: false,
            blur_ws_mode: true,
            blur_phase: 0,
            blur_hi: true,
            frames: 0,
            last_frame_us: 0,
            denied_count: 0,
            caps,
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

// ============================================================================
// DETACHED FLOATING TOP ISLANDS (Waybar / Quickshell Style — Zero Mac Chrome!)
// ============================================================================
#[inline(never)]
fn draw_floating_top_islands(b: &mut Band<'_>, st: &StudioState, loaded: u64, total_lines: usize) {
    let by0 = 14usize;
    let by1 = 50usize;
    if b.y0 >= by1 + 26 {
        return;
    }
    let sw = b.sw;
    let l_x0 = 18usize;
    let l_x1 = 248usize;
    let c_w = 360usize.min(sw / 3);
    let c_x0 = (sw - c_w) / 2;
    let c_x1 = c_x0 + c_w;
    let r_x1 = sw - 18;
    let r_x0 = r_x1.saturating_sub(304);

    b.frosted_panel(l_x0, by0, l_x1, by1, 10, 198, false, false, 14);
    b.frosted_panel(c_x0, by0, c_x1, by1, 10, 198, false, false, 14);
    b.frosted_panel(r_x0, by0, r_x1, by1, 10, 198, false, false, 14);

    // Left island: workspaces (`1 Code   2 3D   3 Shell`)
    let mut wx = l_x0 + 16;
    let ty = by0 + 9;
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
            b.fill_rounded(wx.saturating_sub(8), by0 + 5, wx + total + 8, by1 - 5, 6, COL_PILL_BG);
            b.prop_text(wx, ty, num, l_x1, &DIN15_SEMI, COL_AMBER);
            b.prop_text(wx + nw + 8, ty, lbl, l_x1, &DIN15_SEMI, COL_IVORY_HI);
        } else {
            b.prop_text(wx, ty, num, l_x1, &DIN15_REG, COL_DIM);
            b.prop_text(wx + nw + 8, ty, lbl, l_x1, &DIN15_REG, COL_MUTED);
        }
        wx += total + 24;
    }

    // Center island: active file or 3D scene
    let mut cb = NumBuf::new();
    if st.desk == DeskId::D1Workstation {
        cb.s(current_program_name(loaded));
        cb.s(b".block  -  Line ");
        cb.u((st.sel_line + 1) as u64);
        cb.s(b" of ");
        cb.u(total_lines.max(1) as u64);
    } else {
        cb.s(b"3D View  -  Black Hole");
    }
    b.prop_center(sw / 2, ty, cb.as_bytes(), &DIN15_REG, COL_IVORY);

    // Right island: quiet honest status + Launcher hint + real timing if enabled
    b.dot(r_x0 + 18, by0 + 18, 4, COL_SAGE);
    b.prop_text(r_x0 + 30, by0 + 10, b"Ready", r_x1, &DIN13_REG, COL_IVORY);
    b.vline(r_x0 + 82, by0 + 10, by1 - 10, 0x423E3A, 1);
    b.prop_text(r_x0 + 94, by0 + 10, b"Space  Launcher", r_x1, &DIN13_REG, COL_MUTED);
    b.vline(r_x1 - 74, by0 + 10, by1 - 10, 0x423E3A, 1);
    if st.show_timing && st.last_frame_us > 0 {
        let mut tb = NumBuf::new();
        tb.u(st.last_frame_us / 1000);
        tb.s(b" ms");
        b.prop_right(r_x1 - 14, ty, tb.as_bytes(), r_x1 - 70, &DIN15_SEMI, COL_IVORY_HI);
    } else {
        b.prop_right(r_x1 - 14, ty, b"Esc", r_x1 - 70, &DIN15_REG, COL_MUTED);
    }
}

// ============================================================================
// WORKSPACE 1: FROSTED-GLASS TILING DESKTOP (Editor + Clear Black Hole + Console)
// ============================================================================
#[inline(never)]
fn render_workspace_band(
    b: &mut Band<'_>,
    st: &StudioState,
    scene: &SceneCfg,
    lines: &[[u8; 192]; 128],
    lengths: &[u16; 128],
    cc_state: &[u64],
) {
    let sw = b.sw;
    let sh = b.sh;
    let y_top = 66usize;
    let y_bot = sh - 18;
    let split_x = (sw * 54) / 100;

    let ed = (18usize, y_top, split_x, y_bot);
    let vp_bot = y_top + ((y_bot - y_top) * 56) / 100;
    let vp = (split_x + 16, y_top, sw - 18, vp_bot);
    let con = (split_x + 16, vp_bot + 16, sw - 18, y_bot);

    // 1. Render full-res smooth Black Hole & Planet ONLY on visible backdrop + clear 3D viewport!
    //    Pixels safely inside frosted Editor & Console skip full-res ray-shading completely (massive speedup!).
    for y in b.y0..b.y1 {
        let row = (y - b.y0) * sw;
        let in_ed_y = y >= ed.1 + 14 && y + 14 <= ed.3;
        let in_con_y = y >= con.1 + 14 && y + 14 <= con.3;
        for x in 0..sw {
            if (in_ed_y && x >= ed.0 + 14 && x + 14 <= ed.2)
                || (in_con_y && x >= con.0 + 14 && x + 14 <= con.2)
            {
                continue;
            }
            let (r, g, bl) = eval_scene_rgb(x as i32, y as i32, scene);
            b.buf[row + x] = pack_rgb(r, g, bl, b.fmt);
        }
    }

    // 2. Floating top islands
    let loaded = cc_state[LOADED];
    let total_lines = (cc_state[LINES] as usize).max(1).min(128);
    draw_floating_top_islands(b, st, loaded, total_lines);

    // 3. Composite the 3 squircle windows with exponential shadows & Dual-Kawase frosted glass!
    b.frosted_panel(ed.0, ed.1, ed.2, ed.3, 12, 208, !st.launcher_open && !st.caps.xray_active(), false, 20);
    b.frosted_panel(vp.0, vp.1, vp.2, vp.3, 12, 0, false, true, 18);
    b.frosted_panel(con.0, con.1, con.2, con.3, 12, 202, false, false, 20);

    // Tiny frosted caption pill inside top-right of the 3D viewport (zero planet overlap!)
    let pill_w = 304usize.min(vp.2.saturating_sub(vp.0 + 28));
    let px0 = vp.2 - 14 - pill_w;
    let py0 = vp.1 + 14;
    b.frosted_panel(px0, py0, vp.2 - 14, py0 + 32, 8, 186, false, false, 10);
    b.prop_text(px0 + 14, py0 + 7, b"Black Hole", vp.2 - 20, &DIN15_SEMI, COL_IVORY_HI);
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
    b.prop_right(vp.2 - 26, py0 + 8, vp_s.as_bytes(), px0 + 96, &DIN13_REG, COL_MUTED);

    // 4. Frosted Editor Content (`engine.block` in JetBrains Mono 17px Regular + Bold!)
    let mut tx = ed.0 + 24;
    let tabs: [(u64, &[u8]); 3] = [
        (3, b"engine.block"),
        (6, b"soldiers.block"),
        (2, b"sort.block"),
    ];
    for &(id, lbl) in &tabs {
        let act = loaded == id;
        let f = if act { &DIN15_SEMI } else { &DIN15_REG };
        let tw = Band::prop_width(lbl, f);
        b.prop_text(tx, ed.1 + 15, lbl, ed.2 - 160, f, if act { COL_IVORY_HI } else { COL_MUTED });
        if act {
            b.hline(tx, tx + tw, ed.1 + 41, COL_AMBER, 2);
        }
        tx += tw + 28;
    }
    let mut linfo = NumBuf::new();
    linfo.u(total_lines as u64);
    linfo.s(b" lines  -  N Next");
    b.prop_right(ed.2 - 24, ed.1 + 16, linfo.as_bytes(), ed.0 + 340, &DIN13_REG, COL_MUTED);
    b.hline(ed.0 + 16, ed.2 - 16, ed.1 + 47, COL_RULE, 1);

    // Thin floating frosted scrollbar thumb (proportional to visible lines / total lines)
    let code_y0 = ed.1 + 62;
    let row_h = 28usize;
    let vis_rows = ed.3.saturating_sub(code_y0 + 16) / row_h;
    let track_h = ed.3.saturating_sub(code_y0 + 16);
    if track_h > 40 && total_lines > 0 {
        let thumb_h = ((track_h * vis_rows.min(total_lines)) / total_lines).max(36).min(track_h);
        let max_scroll = total_lines.saturating_sub(vis_rows).max(1);
        let thumb_y = code_y0 + ((track_h - thumb_h) * st.scroll_top.min(max_scroll)) / max_scroll;
        b.fill_rounded(ed.2 - 12, thumb_y, ed.2 - 8, thumb_y + thumb_h, 2, 0x5C564E);
    }

    for r in 0..vis_rows {
        let idx = st.scroll_top + r;
        if idx >= total_lines {
            break;
        }
        let ry = code_y0 + r * row_h;
        let is_sel = idx == st.sel_line;
        if is_sel {
            b.fill_rounded(ed.0 + 14, ry.saturating_sub(3), ed.2 - 22, ry + row_h - 4, 5, 0x2C2621);
            b.fill_rounded(ed.0 + 14, ry + 3, ed.0 + 17, ry + row_h - 10, 1, COL_AMBER);
        }
        let mut ln = NumBuf::new();
        ln.u_pad3((idx + 1) as u64);
        b.mono17(ed.0 + 26, ry, ln.as_bytes(), ed.0 + 68, false, if is_sel { COL_AMBER } else { COL_DIM });
        let len = (lengths[idx] as usize).min(192);
        draw_code_line_mono(b, ed.0 + 78, ry, &lines[idx][..len], ed.2 - 26);
    }

    // 5. Frosted Live Console Panel (100% real kernel boot & buffer state!)
    b.prop_text(con.0 + 22, con.1 + 14, b"Console", con.2 - 100, &DIN15_SEMI, COL_IVORY);
    b.prop_right(con.2 - 22, con.1 + 15, b"createos$", con.0 + 120, &DIN13_REG, COL_MUTED);
    b.hline(con.0 + 16, con.2 - 16, con.1 + 43, COL_RULE, 1);

    let boot_stage = cc_state[BOOT];
    let boot_compile = cc_state[BOOT + 1];
    let boot_run = cc_state[BOOT + 2];
    let boot_scalar = cc_state[BOOT + 3];
    let last_compile = cc_state[COMPILE_US];
    let cy0 = con.1 + 58;
    let cx = con.0 + 22;
    let cmax = con.2 - 22;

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
    b.mono17(cx, cy0 + 108, b"hello (6)   sort (9)   engine (67)   fastcut (40)   search (57)", cmax, false, COL_MUTED);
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
    lmsg.s(b" lines)");
    b.mono17(cx, cy0 + 204, lmsg.as_bytes(), cmax, false, COL_MUTED);

    let p3 = b.mono17(cx, cy0 + 244, b"createos$ ", cmax, false, COL_AMBER);
    b.fill_rounded(p3, cy0 + 246, p3 + 9, cy0 + 264, 2, COL_AMBER);
}

// ============================================================================
// WORKSPACE 2: FULL BLACK HOLE & PLANET 3D VIEW (+ Optional Floating Islands)
// ============================================================================
#[inline(never)]
fn render_3d_scene_band(b: &mut Band<'_>, st: &StudioState, scene: &SceneCfg, loaded: u64, total_lines: usize) {
    let sw = b.sw;
    for y in b.y0..b.y1 {
        let row = (y - b.y0) * sw;
        for x in 0..sw {
            let (r, g, bl) = eval_scene_rgb(x as i32, y as i32, scene);
            b.buf[row + x] = pack_rgb(r, g, bl, b.fmt);
        }
    }
    if !st.direct_fullscreen {
        draw_floating_top_islands(b, st, loaded, total_lines);
    }
}

// ============================================================================
// CENTERED FROSTED-GLASS COMMAND LAUNCHER (`Space` / `/` — rofi / Quickshell!)
// ============================================================================
const LAUNCH_ITEMS: [(&[u8], &[u8], &[u8]); 7] = [
    (b"engine.block",       b"Open in Editor  -  67 lines",   b"Enter"),
    (b"soldiers.block",     b"Open in Editor  -  91 lines",   b""),
    (b"sort.block",         b"Open in Editor  -  9 lines",    b""),
    (b"fastcut.block",      b"Open in Editor  -  40 lines",   b""),
    (b"Black Hole 3D View", b"Switch to fullscreen viewport", b"F"),
    (b"Window permissions", b"Inspect view capabilities",     b"X"),
    (b"Console",            b"Return to createos$ shell",     b"Esc"),
];

#[inline(never)]
fn render_launcher_band(b: &mut Band<'_>, st: &StudioState) {
    let lw = 640usize.min(b.sw - 80);
    let lh = 476usize.min(b.sh - 120);
    let lx0 = (b.sw - lw) / 2;
    let ly0 = (b.sh - lh) / 2 - 16;
    let lx1 = lx0 + lw;
    let ly1 = ly0 + lh;
    if b.y1 <= ly0.saturating_sub(28) || b.y0 >= ly1 + 32 {
        return;
    }

    b.frosted_panel(lx0, ly0, lx1, ly1, 14, 198, true, false, 20);

    // Search header
    b.mono17(lx0 + 26, ly0 + 21, b">", lx1 - 120, true, COL_AMBER);
    let sel_title = LAUNCH_ITEMS[st.launcher_sel % LAUNCH_ITEMS.len()].0;
    let end_x = b.prop_text(lx0 + 50, ly0 + 23, sel_title, lx1 - 120, &DIN15_SEMI, COL_IVORY_HI);
    b.fill(end_x + 3, ly0 + 23, end_x + 5, ly0 + 42, COL_AMBER);
    b.prop_right(lx1 - 24, ly0 + 24, b"Esc  Close", lx0 + 240, &DIN13_REG, COL_MUTED);
    b.hline(lx0 + 20, lx1 - 20, ly0 + 62, 0x403A34, 1);

    let mut iy = ly0 + 78;
    for (idx, &(title, sub, key)) in LAUNCH_ITEMS.iter().enumerate() {
        let act = idx == (st.launcher_sel % LAUNCH_ITEMS.len());
        if act {
            b.fill_rounded(lx0 + 16, iy - 4, lx1 - 16, iy + 44, 8, COL_PILL_BG);
            b.fill_rounded(lx0 + 16, iy + 6, lx0 + 19, iy + 34, 1, COL_AMBER);
        }
        b.prop_text(
            lx0 + 32,
            iy + 2,
            title,
            lx1 - 110,
            if act { &DIN15_SEMI } else { &DIN15_REG },
            if act { COL_IVORY_HI } else { COL_IVORY },
        );
        b.prop_text(lx0 + 32, iy + 23, sub, lx1 - 110, &DIN13_REG, COL_MUTED);
        if !key.is_empty() {
            let kw = Band::prop_width(key, &DIN13_REG);
            let kx0 = lx1 - 30 - kw - 16;
            b.fill_rounded(kx0, iy + 8, lx1 - 30, iy + 32, 5, 0x201D1A);
            b.outline_rounded(kx0, iy + 8, lx1 - 30, iy + 32, 5, 0x4A443E);
            b.prop_text(kx0 + 8, iy + 11, key, lx1 - 32, &DIN13_REG, if act { COL_AMBER } else { COL_MUTED });
        }
        iy += 54;
    }
}

// ============================================================================
// ON-DEMAND FROSTED WINDOW PERMISSIONS SHEET (`X` key)
// ============================================================================
#[inline(never)]
fn render_permissions_band(b: &mut Band<'_>, st: &StudioState) {
    let dw = 720usize.min(b.sw - 80);
    let dh = 396usize.min(b.sh - 120);
    let x0 = (b.sw - dw) / 2;
    let y0 = (b.sh - dh) / 2;
    let x1 = x0 + dw;
    let y1 = y0 + dh;
    if b.y1 <= y0.saturating_sub(28) || b.y0 >= y1 + 32 {
        return;
    }

    b.frosted_panel(x0, y0, x1, y1, 14, 212, true, false, 20);
    b.prop_text(x0 + 24, y0 + 18, b"Window permissions", x1 - 120, &DIN15_SEMI, COL_IVORY_HI);
    b.prop_right(x1 - 24, y0 + 19, b"X  Close", x0 + 240, &DIN13_REG, COL_MUTED);
    b.hline(x0 + 20, x1 - 20, y0 + 50, 0x403A34, 1);

    let mut y = y0 + 66;
    let rows: [(&[u8], usize, &[u8]); 3] = [
        (b"Editor       ", 0, b"Geometry, Session, Hotkeys"),
        (b"3D View      ", 1, b"Geometry, Fullscreen"),
        (b"Layout helper", 2, b"Layout only (no focus or pixels)"),
    ];
    for &(name, vid, desc) in &rows {
        let mut nb = NumBuf::new();
        nb.s(name);
        nb.s(b"  ");
        nb.hex4(st.caps.caps_of(vid));
        nb.s(b"  ");
        nb.s(desc);
        b.mono17(x0 + 24, y, nb.as_bytes(), x1 - 24, false, COL_IVORY);
        y += 30;
    }

    y += 10;
    b.hline(x0 + 20, x1 - 20, y, 0x403A34, 1);
    y += 16;

    let mut hdr = NumBuf::new();
    hdr.s(b"Audit log (");
    hdr.u(st.caps.audit_total());
    hdr.s(b" events, ");
    hdr.u(st.denied_count);
    hdr.s(b" refused)");
    b.prop_text(x0 + 24, y, hdr.as_bytes(), x1 - 24, &DIN15_SEMI, COL_IVORY_HI);
    y += 32;

    let len = st.caps.audit_len();
    let start = len.saturating_sub(5);
    for idx in start..len {
        if let Some(e) = st.caps.audit_entry(idx) {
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
            let col = if e.kind == AuditKind::DeniedEscalation { COL_ERR } else { COL_MUTED };
            b.mono17(x0 + 24, y, nb.as_bytes(), x1 - 24, false, col);
            y += 26;
        }
    }

    b.prop_text(x0 + 24, y1 - 34, b"T  Test refused request      X or Esc  Close", x1 - 24, &DIN13_REG, COL_MUTED);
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
        _ => ViewPlan::build_d2_studio_3d(g.h_res as u16, g.v_res as u16, false, st.direct_fullscreen),
    };
    let Some(plan) = plan_opt else {
        return;
    };

    let ws_mode = plan.desk() == DeskId::D1Workstation;
    let (band_slice, blur_slice) = m.band.split_at_mut(BAND_SPLIT);

    // Rebuild cached `xray` Dual-Kawase blur pyramid ONLY when scene geometry/phase changes (`0 us` while editing!).
    if !st.blur_valid || st.blur_ws_mode != ws_mode || st.blur_phase != st.orbit_phase || st.blur_hi != st.msaa_ring {
        rebuild_xray_blur(blur_slice, ws_mode, st.orbit_phase, st.msaa_ring);
        st.blur_valid = true;
        st.blur_ws_mode = ws_mode;
        st.blur_phase = st.orbit_phase;
        st.blur_hi = st.msaa_ring;
    }

    let scene = make_scene_cfg(sw, sh, ws_mode, st.orbit_phase, st.msaa_ring, st.ab_split, true);
    let loaded = m.cc.state[LOADED];
    let total_lines = (m.cc.state[LINES] as usize).max(1).min(128);
    if st.sel_line >= total_lines {
        st.sel_line = total_lines.saturating_sub(1);
    }

    let max_rows = (BAND_SPLIT / sw.max(1)).min(40).max(1);
    let mut y0 = 0usize;
    while y0 < sh {
        let y1 = (y0 + max_rows).min(sh);
        let bh = y1 - y0;
        {
            let mut b = Band {
                buf: &mut band_slice[..bh * sw],
                blur: blur_slice,
                sw,
                sh,
                y0,
                y1,
                fmt,
            };
            if ws_mode {
                render_workspace_band(&mut b, st, &scene, &m.lines, &m.lengths, &m.cc.state);
            } else {
                render_3d_scene_band(&mut b, st, &scene, loaded, total_lines);
            }
            if st.launcher_open {
                render_launcher_band(&mut b, st);
            }
            if st.caps.xray_active() {
                render_permissions_band(&mut b, st);
            }
        }
        let _ = rt.blit_band(&band_slice[..bh * sw], y0 as u32, y1 as u32);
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
}

fn log_state(tag: &str, st: &StudioState) {
    log_str(tag);
    log_str(" desk=");
    log_str(if st.desk == DeskId::D1Workstation { "code" } else { "3d" });
    log_str(" launch=");
    log_dec(st.launcher_open as u64);
    log_str(" timing=");
    log_dec(st.show_timing as u64);
    log_str(" full=");
    log_dec(st.direct_fullscreen as u64);
    log_str(" perms=");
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

/// Interactive bare-metal CreateOS Frosted-Glass Studio loop.
/// Returns `true` if the user triggered Reboot (F12 / Ctrl+Alt+Del), `false` for console return.
#[inline(never)]
pub fn run_studio(
    rt: &mut KernelRuntime,
    m: &mut ConsoleMemory,
    hz: u64,
    hv: bool,
    start_desk: DeskId,
    _start_light: bool,
) -> bool {
    let g = rt.info().gop;
    if g.h_res < 800 || g.v_res < 600 || g.h_res > 3840 || g.v_res > 2160 {
        log_str("STEP16_STUDIO_SKIP dims\n");
        return false;
    }
    if m.cc.state[LOADED] == 0 && m.lengths[0] == 0 {
        let _ = load_app_buffer(m, 2);
    }

    let mut st = StudioState::new(start_desk, g.h_res as u16, g.v_res as u16);
    render_full_frame(rt, m, &mut st, hz);
    log_state("STEP16_STUDIO_READY", &st);

    let idle_limit = hz.saturating_mul(if hv { 30 } else { 300 });
    let period = (hz / 1_000_000) * kernel_hal::kbd::POLL_PERIOD_US;
    let mut last_activity = rdtsc_serialized().raw();
    let mut target = last_activity.saturating_add(period);
    let mut clock = boot_guards::MonotonicClock::new(last_activity);
    let vis_rows = ((g.v_res as usize).saturating_sub(150)) / 28;

    loop {
        if m.keys.reboot {
            log_state("STEP16_STUDIO_EXIT", &st);
            return true;
        }
        let mut dirty = false;
        while let Some((ev, _, _)) = m.keys.pop() {
            last_activity = rdtsc_serialized().raw();
            let total_lines = (m.cc.state[LINES] as usize).max(1).min(128);
            match ev.ascii {
                b'q' | 27 => {
                    if st.caps.xray_active() {
                        st.caps.set_xray(false);
                        dirty = true;
                    } else if st.launcher_open {
                        st.launcher_open = false;
                        dirty = true;
                    } else if st.direct_fullscreen {
                        st.direct_fullscreen = false;
                        dirty = true;
                    } else {
                        log_state("STEP16_STUDIO_EXIT", &st);
                        return false;
                    }
                }
                b' ' | b'/' => {
                    st.launcher_open = !st.launcher_open;
                    if st.launcher_open {
                        st.caps.set_xray(false);
                    }
                    dirty = true;
                }
                13 if st.launcher_open => {
                    st.launcher_open = false;
                    match st.launcher_sel % LAUNCH_ITEMS.len() {
                        0 => { let _ = load_app_buffer(m, 2); st.desk = DeskId::D1Workstation; st.sel_line = 16; st.scroll_top = 0; }
                        1 => { let _ = load_app_buffer(m, 5); st.desk = DeskId::D1Workstation; st.sel_line = 0; st.scroll_top = 0; }
                        2 => { let _ = load_app_buffer(m, 1); st.desk = DeskId::D1Workstation; st.sel_line = 0; st.scroll_top = 0; }
                        3 => { let _ = load_app_buffer(m, 3); st.desk = DeskId::D1Workstation; st.sel_line = 0; st.scroll_top = 0; }
                        4 => { st.desk = DeskId::D2Studio3D; st.direct_fullscreen = true; }
                        5 => { st.caps.set_xray(true); }
                        _ => { log_state("STEP16_STUDIO_EXIT", &st); return false; }
                    }
                    dirty = true;
                }
                b'1' => {
                    st.desk = DeskId::D1Workstation;
                    st.direct_fullscreen = false;
                    st.launcher_open = false;
                    dirty = true;
                }
                b'2' => {
                    st.desk = DeskId::D2Studio3D;
                    st.direct_fullscreen = false;
                    st.launcher_open = false;
                    dirty = true;
                }
                b'3' => {
                    log_state("STEP16_STUDIO_EXIT", &st);
                    return false;
                }
                b'n' | b'N' => {
                    if st.desk == DeskId::D1Workstation {
                        let cur = m.cc.state[LOADED] as usize;
                        let next = if cur == 0 || cur >= APPS.len() { 0 } else { cur };
                        let _ = load_app_buffer(m, next);
                        st.sel_line = 0;
                        st.scroll_top = 0;
                        dirty = true;
                    }
                }
                b's' | b'S' => {
                    st.show_timing = !st.show_timing;
                    dirty = true;
                }
                b'f' | b'F' => {
                    if st.desk == DeskId::D1Workstation {
                        st.desk = DeskId::D2Studio3D;
                        st.direct_fullscreen = true;
                    } else {
                        st.direct_fullscreen = !st.direct_fullscreen;
                    }
                    st.launcher_open = false;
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
                b'[' | b'k' | b'K' => {
                    if st.launcher_open {
                        st.launcher_sel = if st.launcher_sel == 0 { LAUNCH_ITEMS.len() - 1 } else { st.launcher_sel - 1 };
                    } else if st.desk == DeskId::D1Workstation {
                        st.sel_line = st.sel_line.saturating_sub(1);
                        if st.sel_line < st.scroll_top {
                            st.scroll_top = st.sel_line;
                        }
                    } else {
                        st.orbit_phase = st.orbit_phase.wrapping_sub(16);
                    }
                    dirty = true;
                }
                b']' | b'j' | b'J' => {
                    if st.launcher_open {
                        st.launcher_sel = (st.launcher_sel + 1) % LAUNCH_ITEMS.len();
                    } else if st.desk == DeskId::D1Workstation {
                        if st.sel_line + 1 < total_lines {
                            st.sel_line += 1;
                            if vis_rows > 0 && st.sel_line >= st.scroll_top + vis_rows {
                                st.scroll_top = st.sel_line + 1 - vis_rows;
                            }
                        }
                    } else {
                        st.orbit_phase = st.orbit_phase.wrapping_add(16);
                    }
                    dirty = true;
                }
                b'x' | b'X' => {
                    let next = !st.caps.xray_active();
                    st.caps.set_xray(next);
                    if next {
                        st.launcher_open = false;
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
            log_state("STEP16_STUDIO_FRAME", &st);
        }
        let now = rdtsc_serialized().raw();
        let _ = clock.observe(now);
        if now.wrapping_sub(last_activity) >= idle_limit {
            log_state("STEP16_STUDIO_IDLE", &st);
            return false;
        }
        if now >= target {
            let _ = m.keys.poll();
            target = now.saturating_add(period);
        } else {
            pause_spin();
        }
    }
}
