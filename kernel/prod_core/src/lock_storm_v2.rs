//! Phase 17B Pure-Black Matrix Cloud Storm Lock Screen (`#![forbid(unsafe_code)]`).
//!
//! Pure integer, zero-float, zero-SIMD, zero-heap live lock-screen renderer:
//!   - Pure `#000000` black sky canvas (`y >= 36`, Layer-0 `TrustedBar` strictly untouched)
//!   - Chunky lumpy storm clouds drifting across the top band (`PixelLake.hlsl`-inspired)
//!   - Matrix words & symbols raining straight out of active clouds into a rising dark water pool
//!   - Jagged chunky lightning bolts revealing a wide, subtle 3D-extruded `CreateOS` title
//!     that lingers ~3.6 s into pure black while falling Matrix drops catch its glow
//!   - Blind zero-feedback password prompt (`password: _` never moves, never renders dots,
//!     never fires keystroke visuals, and never receives `pass_len` or password keypress events)
//!   - Dirty-cell differential cache (`StaticU64Buf<MAX_CELLS>` in `.bss`) so ~80% of pure-black
//!     cells skip redraw per frame (`< 4 ms/frame` on real silicon, instant static frame on QEMU).
#![forbid(unsafe_code)]

use kernel_hal::types::ProdRuntime;
use prod_display_v2::{DisplayRect, TRUSTED_BAR_H};

use crate::glyphs_v2::{blend4, glyph_alpha4, GLYPH_H, GLYPH_W};
use crate::surface_v2::{
    build_pill_u64, draw_text_into_strip, fill_ws_rect, paint_trusted_bar, present_ws_strip_fmt,
    with_paint_strip, LockBanner, LockViewInfo, COL_DIM, COL_LOCK_BG, COL_MUTED, COL_REJECT_BG,
    STRIP_W,
};

pub const MAX_COLS: usize = 128;
pub const MAX_ROWS: usize = 48;
pub const MAX_CELLS: usize = MAX_COLS * MAX_ROWS; // 6,144 u64 words = 48 KiB in `.bss`

const MAX_CLOUDS: usize = 9;

// Cell render flags packed in bits 56..63 of the dirty-cell cache word.
const FL_TOP_RIM: u8 = 1 << 0;
const FL_LEFT_RIM: u8 = 1 << 1;
const FL_SHADOW_EDGE: u8 = 1 << 2;
const FL_SPLASH: u8 = 1 << 3;

// Matrix green palette on pure #000000 black.
const COL_M_HEAD: u32 = 0x00D7_FFE4;
const COL_M_BRIGHT: u32 = 0x0038_E876;
const COL_M_MID: u32 = 0x0012_803E;
const COL_M_DIM: u32 = 0x0005_2A14;
const COL_CLOUD_DARK: u32 = 0x0006_160D;
const COL_CLOUD_MID: u32 = 0x000C_2E19;
const COL_CLOUD_RIM: u32 = 0x001C_6636;
const COL_BOLT_CORE: u32 = 0x00E4_FFEE;
const COL_BOLT_GLOW: u32 = 0x003C_DC7D;
const COL_WATER_DEEP: u32 = 0x0003_120C;
const COL_WATER_MID: u32 = 0x0009_3A22;
const COL_WATER_FOAM: u32 = 0x005E_F098;

const WELCOME_LINE: &[u8] = b"Welcome to CreateOS";
const GLYPH_POOL: &[u8] = b"0123456789ABCDEFabcdef+-*/=<>[]{}|:;.,~^@#%$&?!";

const WORD_POOL: [&[u8]; 16] = [
    b"CREATEOS", b"PROOF", b"AXIOM", b"INVARIANT",
    b"RING3", b"VERIFY", b"KERNEL", b"BOUND",
    b"STATE", b"SEALED", b"PRIME", b"GUARD",
    b"PURE", b"LOGIC", b"KPTI", b"ZERO",
];

// 64-entry integer sine table (`-64..=64`), zero floats!
const SIN64: [i8; 64] = [
    0, 6, 12, 19, 24, 30, 36, 41, 45, 49, 53, 56, 59, 61, 63, 64,
    64, 64, 63, 61, 59, 56, 53, 49, 45, 41, 36, 30, 24, 19, 12, 6,
    0, -6, -12, -19, -24, -30, -36, -41, -45, -49, -53, -56, -59, -61, -63, -64,
    -64, -64, -63, -61, -59, -56, -53, -49, -45, -41, -36, -30, -24, -19, -12, -6,
];

// Wide architectural 8-row `CreateOS` pixel font with clean open counters (`C, r, e, a, t, e, O, S`).
// Each letter is `(width, [8 row masks])` where bit `(width - 1 - c)` = column `c`.
// Total width = 8+2+7+2+9+2+9+2+7+2+9+2+9+2+8 = 80 cols x 8 rows!
const LOGO_TOTAL_W: usize = 80;
const LOGO_TOTAL_H: usize = 8;

struct LogoLetter {
    x0: u8,
    w: u8,
    rows: [u16; 8],
}

const LOGO_LETTERS: [LogoLetter; 8] = [
    // 'C' (8x8) at x0 = 0
    LogoLetter { x0: 0, w: 8, rows: [0b0111_1110, 0b1100_0011, 0b1100_0000, 0b1100_0000, 0b1100_0000, 0b1100_0000, 0b1100_0011, 0b0111_1110] },
    // 'r' (7x8) at x0 = 10
    LogoLetter { x0: 10, w: 7, rows: [0b000_0000, 0b000_0000, 0b110_1111, 0b111_0001, 0b110_0000, 0b110_0000, 0b110_0000, 0b110_0000] },
    // 'e' (9x8) at x0 = 19
    LogoLetter { x0: 19, w: 9, rows: [0b0_0000_0000, 0b0_0000_0000, 0b0_1111_1110, 0b1_1000_0011, 0b1_1111_1111, 0b1_1000_0000, 0b1_1000_0011, 0b0_1111_1110] },
    // 'a' (9x8) at x0 = 30
    LogoLetter { x0: 30, w: 9, rows: [0b0_0000_0000, 0b0_0000_0000, 0b0_1111_1100, 0b0_0000_0011, 0b0_1111_1111, 0b1_1000_0011, 0b1_1000_0011, 0b0_1111_1111] },
    // 't' (7x8) at x0 = 41
    LogoLetter { x0: 41, w: 7, rows: [0b001_1000, 0b001_1000, 0b111_1111, 0b001_1000, 0b001_1000, 0b001_1000, 0b001_1011, 0b000_1110] },
    // 'e' (9x8) at x0 = 50
    LogoLetter { x0: 50, w: 9, rows: [0b0_0000_0000, 0b0_0000_0000, 0b0_1111_1110, 0b1_1000_0011, 0b1_1111_1111, 0b1_1000_0000, 0b1_1000_0011, 0b0_1111_1110] },
    // 'O' (9x8) at x0 = 61
    LogoLetter { x0: 61, w: 9, rows: [0b0_1111_1110, 0b1_1000_0011, 0b1_1000_0011, 0b1_1000_0011, 0b1_1000_0011, 0b1_1000_0011, 0b1_1000_0011, 0b0_1111_1110] },
    // 'S' (8x8) at x0 = 72
    LogoLetter { x0: 72, w: 8, rows: [0b0111_1111, 0b1100_0000, 0b1100_0000, 0b0111_1110, 0b0000_0011, 0b0000_0011, 0b1100_0011, 0b0111_1110] },
];

#[derive(Copy, Clone)]
pub struct StormGeom {
    pub sw: usize,
    pub sh: usize,
    pub cell_w: usize,
    pub cell_h: usize,
    pub cols: usize,
    pub rows: usize,
    pub grid_x0: usize,
    pub grid_y0: usize,
    pub lock_tx: usize,
    pub welcome_y: usize,
    pub prompt_y: usize,
    pub status_y: usize,
    pub logo_ox: usize,
    pub logo_oy: usize,
}

pub fn compute_storm_geom(sw_u32: u32, sh_u32: u32) -> StormGeom {
    let sw = sw_u32 as usize;
    let sh = sh_u32 as usize;
    let top_min = TRUSTED_BAR_H as usize;
    let avail_h = sh.saturating_sub(top_min);
    // Scale cell size dynamically to fill ~96..128 cols and <= 48 rows on ANY monitor
    // (256x160 handheld, portrait 480x800/1080x1920, 1920x1200, 3440x1440, 5120x1440, 5K, 6K, 8K, 16K).
    let cell_h = (avail_h / MAX_ROWS).max(16).min(STRIP_W);
    let min_cw = (sw + MAX_COLS - 1) / MAX_COLS;
    let cell_w = (sw / 96).min(cell_h).max(min_cw).max(cell_h / 2).max(10).min(STRIP_W);
    let cols = udiv_usize(sw, cell_w).min(MAX_COLS).max(1);
    let rows = udiv_usize(avail_h, cell_h).min(MAX_ROWS).max(1);
    let grid_x0 = sw.saturating_sub(cols * cell_w) / 2;
    let grid_y0 = sh.saturating_sub(rows * cell_h).max(top_min);

    let lock_tx = if sw >= 380 { 72usize + sw.saturating_sub(2560) / 2 } else { 12usize };
    let welcome_y = ((sh * 65) / 100).min(sh.saturating_sub(88)).max(top_min + 8);
    let prompt_y = welcome_y + 34;
    let status_y = prompt_y + 30;
    let logo_ox = cols.saturating_sub(LOGO_TOTAL_W) / 2;
    let logo_oy = (rows * 27) / 100;

    StormGeom {
        sw,
        sh,
        cell_w,
        cell_h,
        cols,
        rows,
        grid_x0,
        grid_y0,
        lock_tx,
        welcome_y,
        prompt_y,
        status_y,
        logo_ox,
        logo_oy,
    }
}

#[derive(Copy, Clone)]
struct CloudSpec {
    half_w: i32,
    y_row: i32,
    speed_q8: u32,
    phase: u32,
    id: u32,
}

#[derive(Copy, Clone)]
struct RainStream {
    active: bool,
    use_word: bool,
    word_idx: u8,
    trail: u8,
    y_q8: u16,
    speed_q8: u16,
    seed: u16,
    splash: u8,
}

impl RainStream {
    const fn empty() -> Self {
        Self {
            active: false,
            use_word: false,
            word_idx: 0,
            trail: 8,
            y_q8: 0,
            speed_q8: 64,
            seed: 1,
            splash: 0,
        }
    }
}

#[derive(Copy, Clone)]
pub struct LockStormState {
    tick: u32,
    rng: u32,
    water_q8: u16, // Q8 rows of water at bottom (0..=6*256)
    bolt_life: u8, // 0..255
    bolt_x: u8,
    bolt_seed: u32,
    bolt_cooldown: u16,
    logo_flash: u8, // 0..255 (~110 ticks @ 30fps = ~3.6 s slow dissolve!)
    last_caret_on: bool,
    clouds: [CloudSpec; MAX_CLOUDS],
    streams: [RainStream; MAX_COLS],
}

pub static EMPTY_LOCK_STORM_OPT: Option<LockStormState> = Some(LockStormState::const_new());

#[inline(always)]
fn udiv32(a: u32, b: u32) -> u32 {
    match a.checked_div(b) {
        Some(v) => v,
        None => 0,
    }
}

#[inline(always)]
fn urem32(a: u32, b: u32) -> u32 {
    match a.checked_rem(b) {
        Some(v) => v,
        None => 0,
    }
}

#[inline(always)]
fn udiv_usize(a: usize, b: usize) -> usize {
    match a.checked_div(b) {
        Some(v) => v,
        None => 0,
    }
}

#[inline(always)]
fn urem_usize(a: usize, b: usize) -> usize {
    match a.checked_rem(b) {
        Some(v) => v,
        None => 0,
    }
}

#[inline(never)]
fn ihash32(x: u32) -> u32 {
    let mut h = (x ^ 0x9E37_79B9).wrapping_mul(0x85EB_CA6B);
    h = (h ^ (h >> 13)).wrapping_mul(0xC2B2_AE35);
    h ^ (h >> 16)
}

#[inline(always)]
fn iabs32(v: i32) -> i32 {
    if v < 0 { 0i32.wrapping_sub(v) } else { v }
}

#[inline(never)]
fn scale_rgb(c: u32, k256: u32) -> u32 {
    let k = if k256 > 256 { 256 } else { k256 };
    let r = (((c >> 16) & 0xFF) * k) >> 8;
    let g = (((c >> 8) & 0xFF) * k) >> 8;
    let b = ((c & 0xFF) * k) >> 8;
    (r << 16) | (g << 8) | b
}

#[inline(never)]
fn lerp_rgb(a: u32, b: u32, t256: u32) -> u32 {
    let t = if t256 > 256 { 256 } else { t256 };
    let inv = 256 - t;
    let r = ((((a >> 16) & 0xFF) * inv + ((b >> 16) & 0xFF) * t) >> 8) & 0xFF;
    let g = ((((a >> 8) & 0xFF) * inv + ((b >> 8) & 0xFF) * t) >> 8) & 0xFF;
    let bl = (((a & 0xFF) * inv + (b & 0xFF) * t) >> 8) & 0xFF;
    (r << 16) | (g << 8) | bl
}

#[inline(always)]
fn pack_cell(bg: u32, fg: u32, ch: u8, flags: u8) -> u64 {
    ((bg & 0x00FF_FFFF) as u64)
        | (((fg & 0x00FF_FFFF) as u64) << 24)
        | ((ch as u64) << 48)
        | ((flags as u64) << 56)
}

#[inline(never)]
fn logo_hit(lx: i32, ly: i32) -> bool {
    if lx < 0 || ly < 0 || lx >= LOGO_TOTAL_W as i32 || ly >= LOGO_TOTAL_H as i32 {
        return false;
    }
    let ux = lx as usize;
    let uy = ly as usize;
    let mut i = 0usize;
    while i < LOGO_LETTERS.len() {
        let lt = &LOGO_LETTERS[i];
        let x0 = lt.x0 as usize;
        let w = lt.w as usize;
        if ux >= x0 && ux < x0 + w {
            let bit = (w - 1) - (ux - x0);
            return ((lt.rows[uy] >> bit) & 1) != 0;
        }
        i += 1;
    }
    false
}

impl LockStormState {
    pub const fn const_new() -> Self {
        Self {
            tick: 0,
            rng: 0xC4EA_7E05,
            water_q8: 256,
            bolt_life: 0,
            bolt_x: 48,
            bolt_seed: 1,
            bolt_cooldown: 75,
            logo_flash: 0,
            last_caret_on: true,
            clouds: [CloudSpec { half_w: 7, y_row: 3, speed_q8: 16, phase: 0, id: 0 }; MAX_CLOUDS],
            streams: [RainStream::empty(); MAX_COLS],
        }
    }

    #[inline(never)]
    pub fn reset(&mut self, sw: u32, sh: u32, seed: u32, is_hypervisor: bool) {
        let g = compute_storm_geom(sw, sh);
        self.tick = 0;
        self.last_caret_on = true;
        self.rng = seed ^ 0x517C_C1B7;
        self.water_q8 = if is_hypervisor { 3 * 256 } else { 256 };
        self.bolt_life = 0;
        self.bolt_x = (g.cols / 2) as u8;
        self.bolt_seed = seed.wrapping_add(17);
        // First gentle thunder reveal ~2.5 s after boot on real hardware!
        self.bolt_cooldown = 75;
        self.logo_flash = if is_hypervisor { 176 } else { 0 };

        let mut ci = 0usize;
        while ci < MAX_CLOUDS {
            let h1 = ihash32((ci as u32) * 73 + 17);
            let h2 = ihash32((ci as u32) * 49 + 52);
            let h3 = ihash32((ci as u32) * 19 + 3);
            self.clouds[ci] = CloudSpec {
                half_w: 5 + ((h1 & 7) as i32),           // 5..12 cols
                y_row: 2 + ((h2 & 3) as i32),            // rows 2..5 (strictly below row 0!)
                speed_q8: 10 + urem32(h1 >> 8, 18),      // gentle drift
                phase: urem32(h3, g.cols as u32 + 32),
                id: ci as u32,
            };
            ci += 1;
        }

        let mut c = 0usize;
        while c < MAX_COLS {
            let h = ihash32((c as u32) * 31 + 9 + seed);
            let y_span = g.rows.saturating_sub(14).max(1) as u32;
            self.streams[c] = RainStream {
                active: is_hypervisor && c >= 4 && ((h & 3) == 0),
                use_word: (h & 7) < 4,
                word_idx: ((h >> 4) & 15) as u8,
                trail: (6 + urem32(h >> 8, 9)) as u8,
                y_q8: if is_hypervisor {
                    ((8 + urem32(h >> 12, y_span)) as u16) << 8
                } else {
                    0
                },
                speed_q8: (42 + urem32(h >> 16, 72)) as u16,
                seed: (h & 0xFFFF) as u16,
                splash: 0,
            };
            c += 1;
        }
    }

    #[inline(always)]
    fn next_rand(&mut self) -> u32 {
        self.rng = self.rng.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        self.rng
    }

    #[inline(never)]
    fn cloud_density(&self, c: i32, r: i32, cols: i32) -> u32 {
        // Keep row 0 pure black (top breathing room + Oracle #26 anchor at (24, 48)).
        if r < 1 || r > 7 {
            return 0;
        }
        let mut best = 0u32;
        let mut i = 0usize;
        while i < MAX_CLOUDS {
            let cl = &self.clouds[i];
            let span_u = (cols + cl.half_w * 4).max(1) as u32;
            let drift_u = (self.tick.wrapping_mul(cl.speed_q8)) >> 8;
            let cx = (urem32(drift_u.wrapping_add(cl.phase), span_u) as i32) - cl.half_w * 2;
            let dx = c - cx;
            let dy = iabs32(r - cl.y_row);
            if dy < 3 {
                let lump = (ihash32(((dx + 128) as u32).wrapping_add(cl.id * 31)) & 1) as i32;
                let row_hw = cl.half_w - dy * 2 - lump;
                if iabs32(dx) < row_hw {
                    let edge = ((row_hw - iabs32(dx)) as u32).min(3) * 64;
                    let vert = ((3 - dy) as u32) * 32;
                    let shade = (edge + vert).min(255).max(64);
                    if shade > best {
                        best = shade;
                    }
                }
            }
            i += 1;
        }
        best
    }

    #[inline(never)]
    fn surface_row(&self, c: usize, rows: usize) -> usize {
        let wr = (self.water_q8 >> 8) as usize;
        if wr == 0 {
            return rows;
        }
        let base = rows.saturating_sub(wr);
        let n1 = (ihash32((c as u32).wrapping_add((self.tick >> 3).wrapping_mul(97))) & 3) as i32 - 1;
        let ph = (((self.tick >> 2) as usize).wrapping_add(c.wrapping_mul(3))) & 63;
        let s = (SIN64[ph] as i32) >> 5; // -2..=2
        let mut r = (base as i32) + ((n1 + s) >> 1);
        let min_r = rows.saturating_sub(7).max(rows / 2);
        if r < min_r as i32 {
            r = min_r as i32;
        }
        if r > rows as i32 {
            r = rows as i32;
        }
        r as usize
    }

    #[inline(never)]
    pub fn step_frame(&mut self, sw: u32, sh: u32) {
        let g = compute_storm_geom(sw, sh);
        self.tick = self.tick.wrapping_add(1);

        // 1. Lightning + slow ~3.6 s `CreateOS` phosphor dissolve.
        if self.bolt_life > 0 {
            self.bolt_life = self.bolt_life.saturating_sub(28);
        } else if self.bolt_cooldown > 0 {
            self.bolt_cooldown -= 1;
        } else {
            let r = self.next_rand();
            let bspan = g.cols.saturating_sub(16).max(1) as u32;
            let bx = 8 + (urem32(r, bspan) as u8);
            self.bolt_x = bx;
            self.bolt_life = 255;
            self.bolt_seed = self.next_rand() | 1;
            self.logo_flash = 255;
            self.bolt_cooldown = (210 + urem32(self.next_rand(), 180)) as u16; // ~7-13 s @ 30fps
        }
        if self.logo_flash > 0 {
            // 255 -> 0 over ~110 frames (~3.6 s @ 30fps)
            self.logo_flash = self.logo_flash.saturating_sub(2);
        }

        // 2. Update Matrix rain streams spawning beneath active cloud bellies.
        let max_water_q8: u16 = 5 * 256;
        let mut c = 0usize;
        while c < g.cols {
            let surf = self.surface_row(c, g.rows);
            if self.streams[c].splash > 0 {
                self.streams[c].splash = self.streams[c].splash.saturating_sub(36);
            }
            if !self.streams[c].active {
                // Keep columns 0..3 quiet for top-left dot & Oracle #26 anchor.
                if c >= 4 {
                    let mut bottom_r = 0usize;
                    let mut dens = 0u32;
                    let mut rr = 1usize;
                    while rr <= 7 {
                        let d = self.cloud_density(c as i32, rr as i32, g.cols as i32);
                        if d > 48 {
                            bottom_r = rr;
                            if d > dens {
                                dens = d;
                            }
                        }
                        rr += 1;
                    }
                    if bottom_r >= 1 && (self.next_rand() & 255) < ((dens >> 4) + 5) {
                        let r1 = self.next_rand();
                        let r2 = self.next_rand();
                        self.streams[c].active = true;
                        self.streams[c].y_q8 = (bottom_r as u16) << 8;
                        self.streams[c].speed_q8 = (46 + urem32(r1, 74)) as u16;
                        self.streams[c].trail = (6 + urem32(r2, 9)) as u8;
                        self.streams[c].use_word = (r1 & 7) < 4;
                        self.streams[c].word_idx = ((r2 >> 4) & 15) as u8;
                        self.streams[c].seed = (r1 >> 16) as u16;
                    }
                }
            } else {
                let prev_r = (self.streams[c].y_q8 >> 8) as usize;
                self.streams[c].y_q8 = self.streams[c].y_q8.saturating_add(self.streams[c].speed_q8);
                let cur_r = (self.streams[c].y_q8 >> 8) as usize;
                if prev_r < surf && cur_r >= surf {
                    self.streams[c].splash = 240;
                    if self.water_q8 < max_water_q8 {
                        self.water_q8 = self.water_q8.saturating_add(5).min(max_water_q8);
                    }
                }
                if cur_r > surf + (self.streams[c].trail as usize) + 2 {
                    self.streams[c].active = false;
                }
            }
            c += 1;
        }
    }

    fn moat_scale(&self, g: &StormGeom, c: usize, r: usize) -> u32 {
        let px = g.grid_x0 + c * g.cell_w;
        let py = g.grid_y0 + r * g.cell_h;
        let x0 = g.lock_tx.saturating_sub(24);
        let x1 = g.lock_tx + 380;
        let y0 = g.welcome_y.saturating_sub(18);
        let y1 = g.status_y + GLYPH_H + 18;
        if px + g.cell_w > x0 && px < x1 && py + g.cell_h > y0 && py < y1 {
            return 0; // Prompt text zone is owned by `paint_prompt_overlay`
        }
        // Soft 2-cell moat ring around the prompt text so rain fades smoothly into pure black.
        let mx0 = x0.saturating_sub(g.cell_w * 2);
        let mx1 = x1 + g.cell_w * 2;
        let my0 = y0.saturating_sub(g.cell_h * 2);
        let my1 = y1 + g.cell_h * 2;
        if px + g.cell_w > mx0 && px < mx1 && py + g.cell_h > my0 && py < my1 {
            return 96; // 37% dim halo
        }
        256
    }

    #[inline(never)]
    fn eval_cell(&self, g: &StormGeom, c: usize, r: usize, strobe: u32, bolt_col_for_row: i32) -> u64 {
        let moat = self.moat_scale(g, c, r);
        if moat == 0 {
            return pack_cell(COL_LOCK_BG, COL_LOCK_BG, b' ', 0);
        }

        // Pure black sky background + subtle thunder flash tint
        let mut bg = if strobe > 8 {
            scale_rgb(0x0014_3E24, (strobe * strobe) >> 9)
        } else {
            COL_LOCK_BG
        };
        let mut fg = COL_LOCK_BG;
        let mut ch = b' ';
        let mut flags = 0u8;

        // 1. Rising choppy dark water pool at bottom (`r >= surf`)
        let surf = self.surface_row(c, g.rows);
        if r >= surf {
            let depth = r - surf;
            let wr = ((self.water_q8 >> 8) as usize).max(1);
            let depth_t = udiv_usize(depth * 256, wr).min(256) as u32;
            let sparkle = (ihash32((c as u32) * 31 + (r as u32) * 13 + (self.tick >> 2)) & 3) == 0;
            let mut wcol = lerp_rgb(COL_WATER_MID, COL_WATER_DEEP, (depth_t * 235) >> 8);
            if depth == 0 {
                wcol = lerp_rgb(wcol, COL_WATER_FOAM, if sparkle { 155 } else { 72 });
            } else if depth == 1 && sparkle {
                wcol = lerp_rgb(wcol, COL_WATER_FOAM, 34);
            }
            if strobe > 8 {
                let d = iabs32(c as i32 - self.bolt_x as i32);
                if d < 22 {
                    let rf = udiv32(strobe * ((22 - d) as u32) * (if depth == 0 { 190 } else { 64 }), 22 * 256);
                    wcol = lerp_rgb(wcol, COL_BOLT_CORE, rf.min(220));
                }
            }
            bg = wcol;
            if depth > 0 && (ihash32((c as u32) * 41 + (r as u32) * 29 + (self.tick >> 4)) & 3) == 0 {
                let gi = urem_usize(ihash32((c as u32) * 17 + (r as u32) * 53 + (self.tick >> 3)) as usize, GLYPH_POOL.len());
                ch = GLYPH_POOL[gi];
                fg = lerp_rgb(bg, COL_M_BRIGHT, ((256 - depth_t) * 60) >> 8);
            }
            return pack_cell(bg, fg, ch, 0);
        }

        // 2. Chunky lumpy storm clouds across top rows (`1..=7`)
        let cd = self.cloud_density(c as i32, r as i32, g.cols as i32);
        if cd > 24 {
            let lower_edge = self.cloud_density(c as i32, r as i32 + 1, g.cols as i32) <= 24;
            let mut bcol = lerp_rgb(COL_CLOUD_DARK, COL_CLOUD_MID, cd);
            if lower_edge {
                bcol = lerp_rgb(bcol, COL_CLOUD_RIM, 112);
            }
            let mut blit = 0u32;
            if strobe > 8 {
                let bd = iabs32(c as i32 - self.bolt_x as i32);
                if bd < 18 {
                    blit = udiv32(strobe * ((18 - bd) as u32), 18);
                    bcol = lerp_rgb(bcol, COL_BOLT_GLOW, (blit * 210) >> 8);
                }
            }
            bg = scale_rgb(bcol, moat);
            let gi = urem_usize(ihash32((c as u32) * 97 + (r as u32) * 37 + (self.tick >> 3)) as usize, GLYPH_POOL.len());
            ch = GLYPH_POOL[gi];
            let gb = ((if lower_edge { 122 } else { 62 }) + ((blit * 160) >> 8)).min(255);
            fg = scale_rgb(lerp_rgb(COL_M_DIM, COL_M_BRIGHT, gb), moat);
        }

        // 3. Elevated wide subtle 3D-extruded `CreateOS` title revealed on lightning (~3.6 s dissolve!)
        let mut logo_glow = 0u32;
        if self.logo_flash > 4 && g.cols >= LOGO_TOTAL_W {
            let lx = (c as i32) - (g.logo_ox as i32);
            let ly = (r as i32) - (g.logo_oy as i32);
            let on_face = logo_hit(lx, ly);
            let on_shadow = !on_face && logo_hit(lx - 1, ly - 1);
            if on_face || on_shadow {
                let lf = self.logo_flash as u32;
                let smooth_fade = (lf * lf) >> 8; // quadratic fade-out
                let jit = (ihash32(((lx + 64) as u32) * 37 + ((ly + 64) as u32) * 71 + self.bolt_seed) & 63) as u32;
                let tail = if smooth_fade > jit {
                    udiv32((smooth_fade - jit) * 256, (256 - jit).max(1))
                } else {
                    0
                };
                let vis = (tail + (strobe >> 2)).min(255);
                if vis > 8 {
                    let eff = (vis * moat) >> 8;
                    if on_face {
                        logo_glow = eff;
                        let face_col = lerp_rgb(COL_M_DIM, COL_M_MID, (eff * 215) >> 8);
                        bg = lerp_rgb(bg, face_col, (eff * 90) >> 8);
                        let gi = urem_usize(ihash32((c as u32) * 29 + (r as u32) * 43 + (self.tick >> 3)) as usize, GLYPH_POOL.len());
                        ch = GLYPH_POOL[gi];
                        let gcol = lerp_rgb(COL_M_MID, if strobe > 50 { COL_M_HEAD } else { COL_M_BRIGHT }, (eff * 190) >> 8);
                        fg = scale_rgb(gcol, (eff * 150) >> 8);
                        if !logo_hit(lx, ly - 1) {
                            flags |= FL_TOP_RIM;
                        }
                        if !logo_hit(lx - 1, ly) {
                            flags |= FL_LEFT_RIM;
                        }
                    } else {
                        // Chiseled dark 3D extrusion step (+1, +1) behind the letter strokes!
                        bg = lerp_rgb(bg, COL_M_DIM, (eff * 120) >> 8);
                        flags |= FL_SHADOW_EDGE;
                    }
                }
            }
        }

        // 4. Falling Matrix word & glyph rain (physically catches `CreateOS` glow when passing across lit letters!)
        let st = &self.streams[c];
        if st.active {
            let head_r = (st.y_q8 >> 8) as usize;
            if r <= head_r && r >= 2 {
                let k = head_r - r;
                if k < st.trail as usize {
                    let t_fade = udiv_usize((st.trail as usize - k) * 256, (st.trail as usize).max(1)) as u32;
                    let mut rcol = if k == 0 {
                        bg = lerp_rgb(bg, COL_M_DIM, (180 * moat) >> 8);
                        COL_M_HEAD
                    } else if k <= 2 {
                        lerp_rgb(COL_M_BRIGHT, COL_M_HEAD, 92)
                    } else {
                        lerp_rgb(COL_M_DIM, COL_M_BRIGHT, (t_fade * t_fade) >> 8)
                    };
                    // Rain catches glow from lit 3D `CreateOS` title!
                    if logo_glow > 8 {
                        rcol = lerp_rgb(rcol, COL_M_HEAD, (logo_glow * 170) >> 8);
                    }
                    if strobe > 8 && iabs32(c as i32 - self.bolt_x as i32) < 12 {
                        rcol = lerp_rgb(rcol, COL_BOLT_CORE, (strobe * 120) >> 8);
                    }
                    ch = if st.use_word {
                        let w = WORD_POOL[(st.word_idx as usize) & 15];
                        w[urem_usize(r + st.seed as usize, w.len())]
                    } else {
                        let tk = if k == 0 { self.tick >> 1 } else { (self.tick >> 3) + (r as u32) };
                        let gi = urem_usize(ihash32((st.seed as u32) + (r as u32) * 17 + tk * 7) as usize, GLYPH_POOL.len());
                        GLYPH_POOL[gi]
                    };
                    fg = scale_rgb(rcol, moat);
                }
            }
        }
        if st.splash > 16 && r + 1 == surf {
            flags |= FL_SPLASH;
        }

        // 5. Jagged chunky lightning bolt descending from cloud into the water
        if strobe > 12 && r >= 3 && bolt_col_for_row >= 0 {
            let bd = iabs32(c as i32 - bolt_col_for_row);
            if bd == 0 {
                bg = lerp_rgb(bg, COL_BOLT_CORE, (strobe * 230 * moat) >> 16);
                fg = COL_M_DIM;
            } else if bd == 1 {
                bg = lerp_rgb(bg, COL_BOLT_GLOW, (strobe * 78 * moat) >> 16);
            }
        }

        pack_cell(bg, fg, ch, flags)
    }

    /// Blits ONLY changed cells using the static `.bss` dirty-cell cache (`prev_cells`).
    #[inline(never)]
    pub fn render_dirty_cells(
        &mut self,
        rt: &ProdRuntime,
        prev_cells: &mut [u64; MAX_CELLS],
        force_full: bool,
    ) {
        let g = compute_storm_geom(rt.info().gop.h_res, rt.info().gop.v_res);
        let strobe: u32 = if self.bolt_life > 0 {
            let fl = if (ihash32(self.tick.wrapping_mul(3).wrapping_add(self.bolt_seed)) & 7) > 2 {
                256u32
            } else {
                168u32
            };
            ((self.bolt_life as u32) * fl) >> 8
        } else {
            0
        };

        let mut bolt_bx = self.bolt_x as i32;
        let mut any_drawn = false;

        let mut r = 0usize;
        while r < g.rows {
            let bolt_col = if strobe > 12 && r >= 3 {
                let wob = (urem32(ihash32(self.bolt_seed.wrapping_mul(17).wrapping_add((r as u32) * 19)), 3) as i32) - 1;
                bolt_bx = (bolt_bx + wob).max(2).min((g.cols as i32) - 3);
                bolt_bx
            } else {
                -1
            };

            let mut c = 0usize;
            while c < g.cols {
                let idx = r * MAX_COLS + c;
                let next_w = self.eval_cell(&g, c, r, strobe, bolt_col);
                if force_full || prev_cells[idx] != next_w {
                    prev_cells[idx] = next_w;
                    // Never overwrite the prompt overlay box from the background cell loop.
                    if self.moat_scale(&g, c, r) != 0 {
                        blit_single_cell(rt, &g, c, r, next_w);
                        any_drawn = true;
                    }
                }
                c += 1;
            }
            r += 1;
        }

        if any_drawn {
            rt.flush_prod_fb();
        }
    }
}

#[inline(never)]
fn fill_u32_slice(dst: &mut [u32], col: u32) {
    let mut i = 0usize;
    while i < dst.len() {
        dst[i] = col;
        i += 1;
    }
}

#[inline(never)]
fn blit_single_cell(rt: &ProdRuntime, g: &StormGeom, c: usize, r: usize, packed: u64) {
    let bg = (packed & 0x00FF_FFFF) as u32;
    let fg = ((packed >> 24) & 0x00FF_FFFF) as u32;
    let ch = ((packed >> 48) & 0xFF) as u8;
    let flags = ((packed >> 56) & 0xFF) as u8;

    let x0 = g.grid_x0 + c * g.cell_w;
    let y0 = g.grid_y0 + r * g.cell_h;
    if y0 < TRUSTED_BAR_H as usize || x0 + g.cell_w > g.sw || y0 + g.cell_h > g.sh {
        return;
    }

    let cw = g.cell_w.min(STRIP_W);
    let gx_off = g.cell_w.saturating_sub(GLYPH_W) / 2;
    let gy_off = g.cell_h.saturating_sub(GLYPH_H) / 2;

    with_paint_strip(|row_buf| {
        let mut dy = 0usize;
        while dy < g.cell_h {
            fill_u32_slice(&mut row_buf[..cw], bg);
            if (flags & FL_TOP_RIM) != 0 && dy < 2 {
                fill_u32_slice(&mut row_buf[..cw], lerp_rgb(bg, COL_M_BRIGHT, 140));
            }
            if (flags & FL_LEFT_RIM) != 0 && cw >= 2 {
                let rim = lerp_rgb(bg, COL_M_MID, 160);
                row_buf[0] = rim;
                row_buf[1] = rim;
            }
            if (flags & FL_SHADOW_EDGE) != 0 {
                let edge = lerp_rgb(bg, COL_M_MID, 60);
                if dy + 1 == g.cell_h {
                    fill_u32_slice(&mut row_buf[..cw], edge);
                } else if cw >= 1 {
                    row_buf[cw - 1] = edge;
                }
            }
            if (flags & FL_SPLASH) != 0 && dy + 3 >= g.cell_h && cw > 2 {
                fill_u32_slice(&mut row_buf[1..cw - 1], COL_WATER_FOAM);
            }
            if ch > b' ' && dy >= gy_off && dy < gy_off + GLYPH_H {
                let gy = dy - gy_off;
                let mut gx = 0usize;
                while gx < GLYPH_W && gx_off + gx < cw {
                    let a = glyph_alpha4(ch, gx, gy);
                    if a > 0 {
                        row_buf[gx_off + gx] = blend4(row_buf[gx_off + gx], fg, a);
                    }
                    gx += 1;
                }
            }
            let _ = present_ws_strip_fmt(rt, x0 as u32, (y0 + dy) as u32, &mut row_buf[..cw]);
            dy += 1;
        }
    });
}

#[inline(never)]
fn wait_ms_bare_metal(rt: &ProdRuntime, ms: u64) {
    if rt.info().features.is_hypervisor || ms == 0 {
        return;
    }
    let hz = rt.timer_report().tsc_hz;
    if hz < 1_000_000 {
        return;
    }
    let ticks = (hz / 1_000).saturating_mul(ms);
    let t0 = kernel_hal::cpu::rdtsc_serialized().raw();
    while kernel_hal::cpu::rdtsc_serialized().raw().wrapping_sub(t0) < ticks {
        core::hint::spin_loop();
    }
}

// Matrix 1999 CRT phosphor prompt & glowing block cursor colors (matching `:45–:49` opening).
const COL_MATRIX_TEXT: u32 = 0x00A6_FFC4;
const COL_MATRIX_PROMPT: u32 = 0x005C_BE82;
const COL_MATRIX_CARET_CORE: u32 = 0x00E4_FFEE;
const COL_MATRIX_CARET_RIM: u32 = 0x0034_F082;
const COL_MATRIX_CARET_HALO: u32 = 0x000E_542B;

#[inline(never)]
fn draw_caret_into_strip(strip: &mut [u32], x0: usize, y: usize, cx: usize, cy: usize) {
    if y + 1 < cy || y >= cy + GLYPH_H + 1 {
        return;
    }
    let y_core = y >= cy + 1 && y < cy + GLYPH_H - 1;
    let y_rim = y >= cy && y < cy + GLYPH_H;
    let i0 = cx.saturating_sub(2).saturating_sub(x0);
    let i1 = (cx + 12).saturating_sub(x0).min(strip.len());
    let mut i = i0;
    while i < i1 {
        let px = x0 + i;
        strip[i] = if y_core && px >= cx && px < cx + 10 {
            COL_MATRIX_CARET_CORE
        } else if y_rim && px + 1 >= cx && px < cx + 11 {
            COL_MATRIX_CARET_RIM
        } else {
            COL_MATRIX_CARET_HALO
        };
        i += 1;
    }
}

#[inline(never)]
fn paint_welcome_prefix(rt: &ProdRuntime, g: &StormGeom, chars_shown: usize, cursor_on: bool) {
    let rx0 = g.lock_tx.saturating_sub(4);
    let rx1 = (g.lock_tx + (WELCOME_LINE.len() + 2) * GLYPH_W + 6).min(g.sw);
    let y0 = g.welcome_y.saturating_sub(2);
    let y1 = (g.welcome_y + GLYPH_H + 2).min(g.sh);
    if rx1 <= rx0 || y0 < TRUSTED_BAR_H as usize || y1 <= y0 {
        return;
    }
    let n = (rx1 - rx0).min(STRIP_W);
    let caret_x = g.lock_tx + chars_shown * GLYPH_W + 2;
    with_paint_strip(|strip| {
        let mut y = y0;
        while y < y1 {
            fill_u32_slice(&mut strip[..n], COL_LOCK_BG);
            if chars_shown > 0 && y >= g.welcome_y && y < g.welcome_y + GLYPH_H {
                let show = chars_shown.min(WELCOME_LINE.len());
                draw_text_into_strip(&mut strip[..n], rx0, y, g.lock_tx, g.welcome_y, &WELCOME_LINE[..show], COL_MATRIX_TEXT);
            }
            if cursor_on {
                draw_caret_into_strip(&mut strip[..n], rx0, y, caret_x, g.welcome_y);
            }
            let _ = present_ws_strip_fmt(rt, rx0 as u32, y as u32, &mut strip[..n]);
            y += 1;
        }
    });
    rt.flush_prod_fb();
}

/// Fast partial repaint of ONLY the blind `password: _` prompt and status line (`< 1 ms`).
/// Displays zero length dots and never moves the caret on keypress (anti-shoulder-surfing / zero keystroke tracking).
#[inline(never)]
pub fn paint_storm_prompt(rt: &ProdRuntime, info: LockViewInfo) {
    let g = compute_storm_geom(rt.info().gop.h_res, rt.info().gop.v_res);
    let y0 = g.prompt_y.saturating_sub(2);
    let y1 = (g.status_y + GLYPH_H + 8).min(g.sh);
    if y0 < TRUSTED_BAR_H as usize || y1 <= y0 {
        return;
    }

    let prompt_lbl = b"password: ";
    let caret_x = g.lock_tx + prompt_lbl.len() * GLYPH_W + 2; // stationary at 72 + 100 + 2 = 174
    let show_caret = !matches!(info.banner, LockBanner::SealedHalt | LockBanner::Unlocking);

    let mut err_buf = [0u8; 48];
    let (status_txt, status_fg, show_err_bar): (&[u8], u32, bool) = match info.banner {
        LockBanner::Ready => (b"", COL_DIM, false),
        LockBanner::Unlocking => (b"unlocking...", COL_MUTED, false),
        LockBanner::WrongPass(fails) => {
            let n = build_pill_u64(b"incorrect (", fails as u64, b"/10)", &mut err_buf);
            (&err_buf[..n], COL_REJECT_BG, true)
        }
        LockBanner::RelockedSuperL => (b"locked", COL_DIM, false),
        LockBanner::SealedHalt => (b"locked (10 attempts - reboot)", COL_REJECT_BG, true),
        LockBanner::EnrollNew => (b"new passphrase (min 12 chars)", COL_MUTED, false),
        LockBanner::EnrollConfirm => (b"confirm new passphrase:", COL_MUTED, false),
        LockBanner::EnrollErr(1) => (b"too short (min 12 chars)", COL_REJECT_BG, true),
        LockBanner::EnrollErr(2) => (b"default password forbidden", COL_REJECT_BG, true),
        LockBanner::EnrollErr(_) => (b"passphrases did not match", COL_REJECT_BG, true),
        LockBanner::EntropyDenied => (b"hw rng unavailable (<256b)", COL_REJECT_BG, true),
    };

    let rx0 = 52usize;
    let rx1 = (g.lock_tx + 380).min(g.sw);
    with_paint_strip(|strip| {
        let mut y = y0;
        while y < y1 {
            let mut x0 = rx0;
            while x0 < rx1 {
                let n = (rx1 - x0).min(STRIP_W);
                fill_u32_slice(&mut strip[..n], COL_LOCK_BG);
                if y >= g.prompt_y && y < g.prompt_y + GLYPH_H {
                    draw_text_into_strip(&mut strip[..n], x0, y, g.lock_tx, g.prompt_y, prompt_lbl, COL_MATRIX_PROMPT);
                }
                if show_caret {
                    draw_caret_into_strip(&mut strip[..n], x0, y, caret_x, g.prompt_y);
                }
                if !status_txt.is_empty() && y >= g.status_y && y < g.status_y + GLYPH_H {
                    if show_err_bar && y >= g.status_y + 2 && y < g.status_y + GLYPH_H - 2 {
                        let mut p = 0usize;
                        while p < n {
                            let px = x0 + p;
                            if px >= 60 && px < 64 {
                                strip[p] = COL_REJECT_BG;
                            }
                            p += 1;
                        }
                    }
                    draw_text_into_strip(&mut strip[..n], x0, y, g.lock_tx, g.status_y, status_txt, status_fg);
                }
                let _ = present_ws_strip_fmt(rt, x0 as u32, y as u32, &mut strip[..n]);
                x0 += n;
            }
            y += 1;
        }
    });
    rt.flush_prod_fb();
}

/// Pure wall-clock (`storm.tick`) blinking cursor update for the stationary `password: _` box.
/// Strictly independent of password bytes, length, or keypress timing (zero keystroke leakage!).
#[inline(never)]
pub fn update_storm_caret_blink(rt: &ProdRuntime, storm: &mut LockStormState, banner: LockBanner) {
    let want_on = !matches!(banner, LockBanner::SealedHalt | LockBanner::Unlocking)
        && ((storm.tick / 15) & 1) == 0;
    if want_on == storm.last_caret_on {
        return;
    }
    storm.last_caret_on = want_on;
    let g = compute_storm_geom(rt.info().gop.h_res, rt.info().gop.v_res);
    let caret_x = g.lock_tx + 10 * GLYPH_W + 2; // stationary right after `password: `
    let rx0 = caret_x.saturating_sub(2);
    let rx1 = (caret_x + 12).min(g.sw);
    let y0 = g.prompt_y.saturating_sub(1);
    let y1 = (g.prompt_y + GLYPH_H + 1).min(g.sh);
    if rx1 <= rx0 || y0 < TRUSTED_BAR_H as usize || y1 <= y0 {
        return;
    }
    let n = (rx1 - rx0).min(STRIP_W);
    with_paint_strip(|strip| {
        let mut y = y0;
        while y < y1 {
            let mut p = 0usize;
            while p < n {
                strip[p] = COL_LOCK_BG;
                p += 1;
            }
            if want_on {
                draw_caret_into_strip(&mut strip[..n], rx0, y, caret_x, g.prompt_y);
            }
            let _ = present_ws_strip_fmt(rt, rx0 as u32, y as u32, &mut strip[..n]);
            y += 1;
        }
    });
    rt.flush_prod_fb();
}

#[inline(never)]
fn fill_black_below_bar(rt: &ProdRuntime) {
    let g = rt.info().gop;
    let _ = fill_ws_rect(
        rt,
        DisplayRect { x: 0, y: TRUSTED_BAR_H, w: g.h_res, h: g.v_res - TRUSTED_BAR_H },
        COL_LOCK_BG,
    );
}

#[inline(never)]
fn step_welcome_frame(
    rt: &ProdRuntime,
    storm: &mut LockStormState,
    prev_cells: &mut [u64; MAX_CELLS],
    g: &StormGeom,
    chars_shown: usize,
    cursor_on: bool,
    wait_ms: u64,
) {
    storm.step_frame(g.sw as u32, g.sh as u32);
    storm.render_dirty_cells(rt, prev_cells, false);
    paint_welcome_prefix(rt, g, chars_shown, cursor_on);
    wait_ms_bare_metal(rt, wait_ms);
}

#[inline(never)]
fn init_storm_canvas(
    rt: &ProdRuntime,
    storm: &mut LockStormState,
    prev_cells: &mut [u64; MAX_CELLS],
    info: LockViewInfo,
    seed: u32,
) -> (StormGeom, bool) {
    let sw = rt.info().gop.h_res;
    let sh = rt.info().gop.v_res;
    let is_hyp = rt.info().features.is_hypervisor;
    let g = compute_storm_geom(sw, sh);

    paint_trusted_bar(rt, info.tpm_aem_verified);
    fill_black_below_bar(rt);
    let mut i = 0usize;
    while i < MAX_CELLS {
        prev_cells[i] = 0;
        i += 1;
    }
    storm.reset(sw, sh, seed, is_hyp);
    storm.render_dirty_cells(rt, prev_cells, true);
    (g, is_hyp)
}

/// First-boot Matrix storm + fast `Welcome to CreateOS` typewriter + `password: _` prompt.
#[inline(never)]
pub fn start_storm_boot_screen(
    rt: &ProdRuntime,
    storm: &mut LockStormState,
    prev_cells: &mut [u64; MAX_CELLS],
    info: LockViewInfo,
    seed: u32,
) {
    let (g, is_hyp) = init_storm_canvas(rt, storm, prev_cells, info, seed);

    if is_hyp {
        paint_welcome_prefix(rt, &g, WELCOME_LINE.len(), false);
        paint_storm_prompt(rt, info);
        return;
    }

    // Opening Matrix `:45` solo cursor blinks before typing starts (storm rains live overhead).
    let mut pre = 0usize;
    while pre < 20 {
        let on = pre < 6 || (pre >= 11 && pre < 17);
        step_welcome_frame(rt, storm, prev_cells, &g, 0, on, 34);
        pre += 1;
    }
    let mut ci = 0usize;
    while ci < WELCOME_LINE.len() {
        let ch = WELCOME_LINE[ci];
        ci += 1;
        step_welcome_frame(rt, storm, prev_cells, &g, ci, true, if ch == b' ' { 48 } else { 26 });
    }
    // Two crisp cursor blinks on `Welcome to CreateOS_` before dropping to `password: _`.
    let mut b = 0usize;
    while b < 14 {
        let on = b < 4 || (b >= 8 && b < 12);
        step_welcome_frame(rt, storm, prev_cells, &g, WELCOME_LINE.len(), on, 34);
        b += 1;
    }
    paint_welcome_prefix(rt, &g, WELCOME_LINE.len(), false);
    storm.last_caret_on = true;
    paint_storm_prompt(rt, info);
}

/// Instant full-screen Matrix storm relock (used after `Super+L` hardware wipe and `SealedHalt`).
#[inline(never)]
pub fn paint_storm_relock_screen(
    rt: &ProdRuntime,
    storm: &mut LockStormState,
    prev_cells: &mut [u64; MAX_CELLS],
    info: LockViewInfo,
    seed: u32,
) {
    let (g, _) = init_storm_canvas(rt, storm, prev_cells, info, seed);
    paint_welcome_prefix(rt, &g, WELCOME_LINE.len(), false);
    paint_storm_prompt(rt, info);
}
