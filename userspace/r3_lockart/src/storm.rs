//! Unprivileged Ring-3 (`Dom 2` / `LockArt`) Pure-Integer Matrix Cloud Storm Engine.
//!
//! Strictly `#![forbid(unsafe_code)]`, zero floats, zero SIMD, zero heap, zero absolute pointers
//! (0 `.reloc` entries!), zero secrets, zero framebuffer MMIO, zero keyboard/HID access!
//! Evaluates `MAX_COLS x MAX_ROWS` (`128 x 48 = 6,144`) packed `u64` storm cells into the
//! Ring-3 output buffer (`48 KiB` = `12 x 4 KiB` pages), which Ring-0 `DisplayGate` clips and blits
//! strictly below `y = 36` and strictly outside the trusted authentication prompt box.
#![forbid(unsafe_code)]

pub const MAX_COLS: usize = 128;
pub const MAX_ROWS: usize = 48;
pub const MAX_CELLS: usize = MAX_COLS * MAX_ROWS; // 6,144 u64 = 48 KiB = 12 pages
const MAX_CLOUDS: usize = 9;
const TRUSTED_BAR_H: usize = 36;
const STRIP_W: usize = 128;
const GLYPH_H: usize = 16;

// Cell render flags packed in bits 56..63.
const FL_TOP_RIM: u8 = 1 << 0;
const FL_LEFT_RIM: u8 = 1 << 1;
const FL_SHADOW_EDGE: u8 = 1 << 2;
const FL_SPLASH: u8 = 1 << 3;

// Matrix green palette on pure #000000 black.
const COL_LOCK_BG: u32 = 0x0000_0000;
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

// Inline fixed arrays (zero pointers -> 0 PE `.reloc` entries!).
const GLYPH_POOL: [u8; 47] = *b"0123456789ABCDEFabcdef+-*/=<>[]{}|:;.,~^@#%$&?!";

const WORD_POOL: [[u8; 10]; 16] = [
    *b"CREATEOS  ", *b"PROOF     ", *b"AXIOM     ", *b"INVARIANT ",
    *b"RING3     ", *b"VERIFY    ", *b"KERNEL    ", *b"BOUND     ",
    *b"STATE     ", *b"SEALED    ", *b"PRIME     ", *b"GUARD     ",
    *b"PURE      ", *b"LOGIC     ", *b"KPTI      ", *b"ZERO      ",
];
const WORD_LENS: [u8; 16] = [8, 5, 5, 9, 5, 6, 6, 5, 5, 6, 5, 5, 4, 5, 4, 4];

// 64-entry integer sine table (`-64..=64`), zero floats!
const SIN64: [i8; 64] = [
    0, 6, 12, 19, 24, 30, 36, 41, 45, 49, 53, 56, 59, 61, 63, 64,
    64, 64, 63, 61, 59, 56, 53, 49, 45, 41, 36, 30, 24, 19, 12, 6,
    0, -6, -12, -19, -24, -30, -36, -41, -45, -49, -53, -56, -59, -61, -63, -64,
    -64, -64, -63, -61, -59, -56, -53, -49, -45, -41, -36, -30, -24, -19, -12, -6,
];

const LOGO_TOTAL_W: usize = 80;
const LOGO_TOTAL_H: usize = 8;

struct LogoLetter {
    x0: u8,
    w: u8,
    rows: [u16; 8],
}

const LOGO_LETTERS: [LogoLetter; 8] = [
    LogoLetter { x0: 0, w: 8, rows: [0b0111_1110, 0b1100_0011, 0b1100_0000, 0b1100_0000, 0b1100_0000, 0b1100_0000, 0b1100_0011, 0b0111_1110] },
    LogoLetter { x0: 10, w: 7, rows: [0b000_0000, 0b000_0000, 0b110_1111, 0b111_0001, 0b110_0000, 0b110_0000, 0b110_0000, 0b110_0000] },
    LogoLetter { x0: 19, w: 9, rows: [0b0_0000_0000, 0b0_0000_0000, 0b0_1111_1110, 0b1_1000_0011, 0b1_1111_1111, 0b1_1000_0000, 0b1_1000_0011, 0b0_1111_1110] },
    LogoLetter { x0: 30, w: 9, rows: [0b0_0000_0000, 0b0_0000_0000, 0b0_1111_1100, 0b0_0000_0011, 0b0_1111_1111, 0b1_1000_0011, 0b1_1000_0011, 0b0_1111_1111] },
    LogoLetter { x0: 41, w: 7, rows: [0b001_1000, 0b001_1000, 0b111_1111, 0b001_1000, 0b001_1000, 0b001_1000, 0b001_1011, 0b000_1110] },
    LogoLetter { x0: 50, w: 9, rows: [0b0_0000_0000, 0b0_0000_0000, 0b0_1111_1110, 0b1_1000_0011, 0b1_1111_1111, 0b1_1000_0000, 0b1_1000_0011, 0b0_1111_1110] },
    LogoLetter { x0: 61, w: 9, rows: [0b0_1111_1110, 0b1_1000_0011, 0b1_1000_0011, 0b1_1000_0011, 0b1_1000_0011, 0b1_1000_0011, 0b1_1000_0011, 0b0_1111_1110] },
    LogoLetter { x0: 72, w: 8, rows: [0b0111_1111, 0b1100_0000, 0b1100_0000, 0b0111_1110, 0b0000_0011, 0b0000_0011, 0b1100_0011, 0b0111_1110] },
];

#[derive(Copy, Clone)]
pub struct StormGeom {
    pub cell_w: usize,
    pub cell_h: usize,
    pub cols: usize,
    pub rows: usize,
    pub grid_x0: usize,
    pub grid_y0: usize,
    pub lock_tx: usize,
    pub welcome_y: usize,
    pub status_y: usize,
    pub logo_ox: usize,
    pub logo_oy: usize,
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

#[derive(Copy, Clone)]
pub struct LockStormState {
    pub tick: u32,
    rng: u32,
    water_q8: u16,
    bolt_life: u8,
    bolt_x: u8,
    bolt_seed: u32,
    bolt_cooldown: u16,
    logo_flash: u8,
    clouds: [CloudSpec; MAX_CLOUDS],
    streams: [RainStream; MAX_COLS],
}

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

#[inline(always)]
fn get_u8(arr: &[u8], i: usize) -> u8 {
    match arr.get(i) {
        Some(&v) => v,
        None => b' ',
    }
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
        if let Some(lt) = LOGO_LETTERS.get(i) {
            let x0 = lt.x0 as usize;
            let w = lt.w as usize;
            if ux >= x0 && ux < x0.wrapping_add(w) {
                let bit = w.saturating_sub(1).saturating_sub(ux - x0);
                let row = match lt.rows.get(uy) {
                    Some(&v) => v,
                    None => 0,
                };
                return ((row >> (bit & 15)) & 1) != 0;
            }
        }
        i = i.wrapping_add(1);
    }
    false
}

pub fn compute_storm_geom(sw_u32: u32, sh_u32: u32) -> StormGeom {
    let sw = (sw_u32 as usize).max(256).min(16384);
    let sh = (sh_u32 as usize).max(160).min(16384);
    let top_min = TRUSTED_BAR_H;
    let avail_h = sh.saturating_sub(top_min);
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
        cell_w,
        cell_h,
        cols,
        rows,
        grid_x0,
        grid_y0,
        lock_tx,
        welcome_y,
        status_y,
        logo_ox,
        logo_oy,
    }
}

impl LockStormState {
    pub const fn zeroed() -> Self {
        Self {
            tick: 0,
            rng: 0,
            water_q8: 0,
            bolt_life: 0,
            bolt_x: 0,
            bolt_seed: 0,
            bolt_cooldown: 0,
            logo_flash: 0,
            clouds: [CloudSpec { half_w: 0, y_row: 0, speed_q8: 0, phase: 0, id: 0 }; MAX_CLOUDS],
            streams: [RainStream {
                active: false,
                use_word: false,
                word_idx: 0,
                trail: 0,
                y_q8: 0,
                speed_q8: 0,
                seed: 0,
                splash: 0,
            }; MAX_COLS],
        }
    }

    #[inline(never)]
    pub fn reset(&mut self, sw: u32, sh: u32, seed: u32, is_hypervisor: bool) {
        let g = compute_storm_geom(sw, sh);
        self.tick = 0;
        self.rng = seed ^ 0x517C_C1B7;
        self.water_q8 = if is_hypervisor { 3 * 256 } else { 256 };
        self.bolt_life = 0;
        self.bolt_x = (g.cols / 2) as u8;
        self.bolt_seed = seed.wrapping_add(17);
        self.bolt_cooldown = 75;
        self.logo_flash = if is_hypervisor { 176 } else { 0 };

        let mut ci = 0usize;
        while ci < MAX_CLOUDS {
            let h1 = ihash32((ci as u32).wrapping_mul(73).wrapping_add(17));
            let h2 = ihash32((ci as u32).wrapping_mul(49).wrapping_add(52));
            let h3 = ihash32((ci as u32).wrapping_mul(19).wrapping_add(3));
            if let Some(cl) = self.clouds.get_mut(ci) {
                *cl = CloudSpec {
                    half_w: 5 + ((h1 & 7) as i32),
                    y_row: 2 + ((h2 & 3) as i32),
                    speed_q8: 10 + urem32(h1 >> 8, 18),
                    phase: urem32(h3, (g.cols as u32).wrapping_add(32)),
                    id: ci as u32,
                };
            }
            ci = ci.wrapping_add(1);
        }

        let mut c = 0usize;
        while c < MAX_COLS {
            let h = ihash32((c as u32).wrapping_mul(31).wrapping_add(9).wrapping_add(seed));
            let y_span = g.rows.saturating_sub(14).max(1) as u32;
            if let Some(st) = self.streams.get_mut(c) {
                *st = RainStream {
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
            }
            c = c.wrapping_add(1);
        }
    }

    #[inline(always)]
    fn next_rand(&mut self) -> u32 {
        self.rng = self.rng.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        self.rng
    }

    #[inline(never)]
    fn cloud_density(&self, c: i32, r: i32, cols: i32) -> u32 {
        if r < 1 || r > 7 {
            return 0;
        }
        let mut best = 0u32;
        let mut i = 0usize;
        while i < MAX_CLOUDS {
            if let Some(cl) = self.clouds.get(i) {
                let span_u = cols.wrapping_add(cl.half_w.wrapping_mul(4)).max(1) as u32;
                let drift_u = (self.tick.wrapping_mul(cl.speed_q8)) >> 8;
                let cx = (urem32(drift_u.wrapping_add(cl.phase), span_u) as i32).wrapping_sub(cl.half_w.wrapping_mul(2));
                let dx = c.wrapping_sub(cx);
                let dy = iabs32(r.wrapping_sub(cl.y_row));
                if dy < 3 {
                    let lump = (ihash32(((dx.wrapping_add(128)) as u32).wrapping_add(cl.id.wrapping_mul(31))) & 1) as i32;
                    let row_hw = cl.half_w.wrapping_sub(dy.wrapping_mul(2)).wrapping_sub(lump);
                    if iabs32(dx) < row_hw {
                        let edge = ((row_hw.wrapping_sub(iabs32(dx))) as u32).min(3).wrapping_mul(64);
                        let vert = ((3i32.wrapping_sub(dy)) as u32).wrapping_mul(32);
                        let shade = edge.wrapping_add(vert).min(255).max(64);
                        if shade > best {
                            best = shade;
                        }
                    }
                }
            }
            i = i.wrapping_add(1);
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
        let sv = match SIN64.get(ph) {
            Some(&v) => v as i32,
            None => 0,
        };
        let s = sv >> 5;
        let mut r = (base as i32).wrapping_add((n1.wrapping_add(s)) >> 1);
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
            self.bolt_cooldown = (210 + urem32(self.next_rand(), 180)) as u16;
        }
        if self.logo_flash > 0 {
            self.logo_flash = self.logo_flash.saturating_sub(2);
        }

        let max_water_q8: u16 = 5 * 256;
        let mut c = 0usize;
        while c < g.cols && c < MAX_COLS {
            let surf = self.surface_row(c, g.rows);
            let active_now = match self.streams.get_mut(c) {
                Some(st) => {
                    if st.splash > 0 {
                        st.splash = st.splash.saturating_sub(36);
                    }
                    st.active
                }
                None => false,
            };
            if !active_now {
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
                        rr = rr.wrapping_add(1);
                    }
                    if bottom_r >= 1 && (self.next_rand() & 255) < ((dens >> 4).wrapping_add(5)) {
                        let r1 = self.next_rand();
                        let r2 = self.next_rand();
                        if let Some(st) = self.streams.get_mut(c) {
                            st.active = true;
                            st.y_q8 = (bottom_r as u16) << 8;
                            st.speed_q8 = (46 + urem32(r1, 74)) as u16;
                            st.trail = (6 + urem32(r2, 9)) as u8;
                            st.use_word = (r1 & 7) < 4;
                            st.word_idx = ((r2 >> 4) & 15) as u8;
                            st.seed = (r1 >> 16) as u16;
                        }
                    }
                }
            } else if let Some(st) = self.streams.get_mut(c) {
                let prev_r = (st.y_q8 >> 8) as usize;
                st.y_q8 = st.y_q8.saturating_add(st.speed_q8);
                let cur_r = (st.y_q8 >> 8) as usize;
                if prev_r < surf && cur_r >= surf {
                    st.splash = 240;
                    if self.water_q8 < max_water_q8 {
                        self.water_q8 = self.water_q8.saturating_add(5).min(max_water_q8);
                    }
                }
                if cur_r > surf.saturating_add(st.trail as usize).saturating_add(2) {
                    st.active = false;
                }
            }
            c = c.wrapping_add(1);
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
            return 0;
        }
        let mx0 = x0.saturating_sub(g.cell_w * 2);
        let mx1 = x1 + g.cell_w * 2;
        let my0 = y0.saturating_sub(g.cell_h * 2);
        let my1 = y1 + g.cell_h * 2;
        if px + g.cell_w > mx0 && px < mx1 && py + g.cell_h > my0 && py < my1 {
            return 96;
        }
        256
    }

    #[inline(never)]
    fn eval_cell(&self, g: &StormGeom, c: usize, r: usize, strobe: u32, bolt_col_for_row: i32) -> u64 {
        let moat = self.moat_scale(g, c, r);
        if moat == 0 {
            return pack_cell(COL_LOCK_BG, COL_LOCK_BG, b' ', 0);
        }

        let mut bg = if strobe > 8 {
            scale_rgb(0x0014_3E24, (strobe * strobe) >> 9)
        } else {
            COL_LOCK_BG
        };
        let mut fg = COL_LOCK_BG;
        let mut ch = b' ';
        let mut flags = 0u8;

        let surf = self.surface_row(c, g.rows);
        if r >= surf {
            let depth = r - surf;
            let wr = ((self.water_q8 >> 8) as usize).max(1);
            let depth_t = udiv_usize(depth * 256, wr).min(256) as u32;
            let sparkle = (ihash32((c as u32) * 31 + (r as u32) * 13 + (self.tick >> 2)) & 3) == 0;
            let mut wcol = lerp_rgb(COL_WATER_MID, COL_WATER_DEEP, (depth_t * 235) >> 8);
            if depth == 0 {
                wcol = lerp_rgb(wcol, 0x005E_F098, if sparkle { 155 } else { 72 });
            } else if depth == 1 && sparkle {
                wcol = lerp_rgb(wcol, 0x005E_F098, 34);
            }
            if strobe > 8 {
                let d = iabs32(c as i32 - self.bolt_x as i32);
                if d < 22 {
                    let rf = udiv32(strobe * ((22 - d) as u32) * (if depth == 0 { 190 } else { 64 }), 22 * 256);
                    wcol = lerp_rgb(wcol, COL_BOLT_CORE, rf.min(220));
                }
            }
            bg = wcol;
            if depth > 0 && (ihash32((c as u32).wrapping_mul(41).wrapping_add((r as u32).wrapping_mul(29)).wrapping_add(self.tick >> 4)) & 3) == 0 {
                let gi = urem_usize(ihash32((c as u32).wrapping_mul(17).wrapping_add((r as u32).wrapping_mul(53)).wrapping_add(self.tick >> 3)) as usize, GLYPH_POOL.len());
                ch = get_u8(&GLYPH_POOL, gi);
                fg = lerp_rgb(bg, COL_M_BRIGHT, ((256u32.saturating_sub(depth_t)).wrapping_mul(60)) >> 8);
            }
            return pack_cell(bg, fg, ch, 0);
        }

        let cd = self.cloud_density(c as i32, r as i32, g.cols as i32);
        if cd > 24 {
            let lower_edge = self.cloud_density(c as i32, (r as i32).wrapping_add(1), g.cols as i32) <= 24;
            let mut bcol = lerp_rgb(COL_CLOUD_DARK, COL_CLOUD_MID, cd);
            if lower_edge {
                bcol = lerp_rgb(bcol, COL_CLOUD_RIM, 112);
            }
            let mut blit = 0u32;
            if strobe > 8 {
                let bd = iabs32((c as i32).wrapping_sub(self.bolt_x as i32));
                if bd < 18 {
                    blit = udiv32(strobe.wrapping_mul((18i32.wrapping_sub(bd)) as u32), 18);
                    bcol = lerp_rgb(bcol, COL_BOLT_GLOW, (blit.wrapping_mul(210)) >> 8);
                }
            }
            bg = scale_rgb(bcol, moat);
            let gi = urem_usize(ihash32((c as u32).wrapping_mul(97).wrapping_add((r as u32).wrapping_mul(37)).wrapping_add(self.tick >> 3)) as usize, GLYPH_POOL.len());
            ch = get_u8(&GLYPH_POOL, gi);
            let gb = ((if lower_edge { 122u32 } else { 62u32 }).wrapping_add((blit.wrapping_mul(160)) >> 8)).min(255);
            fg = scale_rgb(lerp_rgb(COL_M_DIM, COL_M_BRIGHT, gb), moat);
        }

        let mut logo_glow = 0u32;
        if self.logo_flash > 4 && g.cols >= LOGO_TOTAL_W {
            let lx = (c as i32).wrapping_sub(g.logo_ox as i32);
            let ly = (r as i32).wrapping_sub(g.logo_oy as i32);
            let on_face = logo_hit(lx, ly);
            let on_shadow = !on_face && logo_hit(lx.wrapping_sub(1), ly.wrapping_sub(1));
            if on_face || on_shadow {
                let lf = self.logo_flash as u32;
                let smooth_fade = (lf.wrapping_mul(lf)) >> 8;
                let jit = (ihash32(((lx.wrapping_add(64)) as u32).wrapping_mul(37).wrapping_add(((ly.wrapping_add(64)) as u32).wrapping_mul(71)).wrapping_add(self.bolt_seed)) & 63) as u32;
                let tail = if smooth_fade > jit {
                    udiv32((smooth_fade.wrapping_sub(jit)).wrapping_mul(256), (256u32.saturating_sub(jit)).max(1))
                } else {
                    0
                };
                let vis = (tail.wrapping_add(strobe >> 2)).min(255);
                if vis > 8 {
                    let eff = (vis.wrapping_mul(moat)) >> 8;
                    if on_face {
                        logo_glow = eff;
                        let face_col = lerp_rgb(COL_M_DIM, COL_M_MID, (eff.wrapping_mul(215)) >> 8);
                        bg = lerp_rgb(bg, face_col, (eff.wrapping_mul(90)) >> 8);
                        let gi = urem_usize(ihash32((c as u32).wrapping_mul(29).wrapping_add((r as u32).wrapping_mul(43)).wrapping_add(self.tick >> 3)) as usize, GLYPH_POOL.len());
                        ch = get_u8(&GLYPH_POOL, gi);
                        let gcol = lerp_rgb(COL_M_MID, if strobe > 50 { COL_M_HEAD } else { COL_M_BRIGHT }, (eff.wrapping_mul(190)) >> 8);
                        fg = scale_rgb(gcol, (eff.wrapping_mul(150)) >> 8);
                        if !logo_hit(lx, ly.wrapping_sub(1)) {
                            flags |= FL_TOP_RIM;
                        }
                        if !logo_hit(lx.wrapping_sub(1), ly) {
                            flags |= FL_LEFT_RIM;
                        }
                    } else {
                        bg = lerp_rgb(bg, COL_M_DIM, (eff.wrapping_mul(120)) >> 8);
                        flags |= FL_SHADOW_EDGE;
                    }
                }
            }
        }

        if let Some(st) = self.streams.get(c) {
            if st.active {
                let head_r = (st.y_q8 >> 8) as usize;
                if r <= head_r && r >= 2 {
                    let k = head_r.wrapping_sub(r);
                    if k < st.trail as usize {
                        let t_fade = udiv_usize((st.trail as usize).saturating_sub(k).wrapping_mul(256), (st.trail as usize).max(1)) as u32;
                        let mut rcol = if k == 0 {
                            bg = lerp_rgb(bg, COL_M_DIM, (180u32.wrapping_mul(moat)) >> 8);
                            COL_M_HEAD
                        } else if k <= 2 {
                            lerp_rgb(COL_M_BRIGHT, COL_M_HEAD, 92)
                        } else {
                            lerp_rgb(COL_M_DIM, COL_M_BRIGHT, (t_fade.wrapping_mul(t_fade)) >> 8)
                        };
                        if logo_glow > 8 {
                            rcol = lerp_rgb(rcol, COL_M_HEAD, (logo_glow.wrapping_mul(170)) >> 8);
                        }
                        if strobe > 8 && iabs32((c as i32).wrapping_sub(self.bolt_x as i32)) < 12 {
                            rcol = lerp_rgb(rcol, COL_BOLT_CORE, (strobe.wrapping_mul(120)) >> 8);
                        }
                        ch = if st.use_word {
                            let wi = (st.word_idx as usize) & 15;
                            let wlen = (get_u8(&WORD_LENS, wi) as usize).max(1);
                            match WORD_POOL.get(wi) {
                                Some(w) => get_u8(w, urem_usize(r.wrapping_add(st.seed as usize), wlen)),
                                None => b' ',
                            }
                        } else {
                            let tk = if k == 0 { self.tick >> 1 } else { (self.tick >> 3).wrapping_add(r as u32) };
                            let gi = urem_usize(ihash32((st.seed as u32).wrapping_add((r as u32).wrapping_mul(17)).wrapping_add(tk.wrapping_mul(7))) as usize, GLYPH_POOL.len());
                            get_u8(&GLYPH_POOL, gi)
                        };
                        fg = scale_rgb(rcol, moat);
                    }
                }
            }
            if st.splash > 16 && r.wrapping_add(1) == surf {
                flags |= FL_SPLASH;
            }
        }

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

    #[inline(never)]
    pub fn render_grid(&self, sw: u32, sh: u32, out_cells: &mut [u64; MAX_CELLS]) -> u32 {
        let g = compute_storm_geom(sw, sh);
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
            while c < g.cols && c < MAX_COLS {
                if let Some(cell) = out_cells.get_mut(r.wrapping_mul(MAX_COLS).wrapping_add(c)) {
                    *cell = self.eval_cell(&g, c, r, strobe, bolt_col);
                }
                c = c.wrapping_add(1);
            }
            r = r.wrapping_add(1);
        }
        (g.rows * g.cols) as u32
    }
}
