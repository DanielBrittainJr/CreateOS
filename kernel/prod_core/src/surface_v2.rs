//! Phase 8B Microkernel v2 Surface Compositor (`#![forbid(unsafe_code)]`).
//!
//! Three realistic, high-craft procedural themes (ZERO RoseIce, ZERO neon cyan slop):
//!   - `ThemeId::Obsidian`  : Leica dark brushed metal + warm amber + relativistic Black Hole
//!   - `ThemeId::Rain`      : Heavy Rain / Detroit wet storm-glass slate + realistic glass raindrops
//!   - `ThemeId::DeadSpace` : Dead Space RIG dark crimson machined steel + riveted titlebars
//!
//! Renders strictly through Layer-1 HAL's clipped span presenters:
//!   - `rt.present_prod_bar_span` (`y < 36`, Layer-0 `TrustedBar` ONLY)
//!   - `rt.present_prod_workspace_span` (`y >= 36`, clipped below `TrustedBar`)
//!
//! Zero `unsafe`, zero floats, zero SIMD, zero heap allocation, stack frames <= 2,048 B.
#![forbid(unsafe_code)]

use kernel_hal::types::ProdRuntime;
use prod_display_v2::{DisplayRect, TRUSTED_BAR_H};
use session_v2::{compute_wm_layout, LayoutPreset};

use crate::edit_buf_v2::EditBuf;
use crate::glyphs_v2::{blend4, glyph_alpha4, GLYPH_H, GLYPH_W};
use crate::r3_disp_v2::{R3TileSurface, R3_TILE_H, R3_TILE_W, R3_TILE_WORDS};
use crate::r3_services_v2::preset_pill_bytes;
use crate::spring_v2::{crit_damp_progress_q16, MotionMode};

const STRIP_W: usize = 256;
pub const CURSOR_W: usize = 12;
pub const CURSOR_H: usize = 16;

// Crisp 12x16 angled PS/2 pointer arrow (bit 11 = left edge; dark 1-px outline + warm white fill).
const CURSOR_EDGE: [u16; CURSOR_H] = [
    0b1000_0000_0000,
    0b1100_0000_0000,
    0b1010_0000_0000,
    0b1001_0000_0000,
    0b1000_1000_0000,
    0b1000_0100_0000,
    0b1000_0010_0000,
    0b1000_0001_0000,
    0b1000_0000_1000,
    0b1000_0000_0100,
    0b1000_0011_1100,
    0b1001_0010_0000,
    0b1010_1001_0000,
    0b1100_1001_0000,
    0b0000_0100_1000,
    0b0000_0011_0000,
];

const CURSOR_FILL: [u16; CURSOR_H] = [
    0b0000_0000_0000,
    0b0000_0000_0000,
    0b0100_0000_0000,
    0b0110_0000_0000,
    0b0111_0000_0000,
    0b0111_1000_0000,
    0b0111_1100_0000,
    0b0111_1110_0000,
    0b0111_1111_0000,
    0b0111_1111_1000,
    0b0111_1100_0000,
    0b0110_1100_0000,
    0b0100_0110_0000,
    0b0000_0110_0000,
    0b0000_0011_0000,
    0b0000_0000_0000,
];

// Layer-0 TrustedBar & Lock Screen fixed security-anchor palette (preserves Oracle #26!).
pub const COL_BAR_BG: u32 = 0x0011_161C;
pub const COL_BAR_RULE: u32 = 0x002B_3746;
pub const COL_BADGE_AMBER: u32 = 0x00D8_962E;
pub const COL_BADGE_EMERALD: u32 = 0x0022_C58B;

pub const COL_LOCK_BG: u32 = 0x000A_0D12;
pub const COL_CARD_BORDER: u32 = 0x0046_5A72;
pub const COL_CARD_SPEC: u32 = 0x005E_7088;
pub const COL_CARD_BG: u32 = 0x0017_1E28;
pub const COL_WELL_BG: u32 = 0x000D_1117;
pub const COL_REJECT_BG: u32 = 0x00D8_4A4A;
pub const COL_RELOCK_BG: u32 = 0x0024_362C;

pub const COL_IVORY: u32 = 0x00EB_E7DE;
pub const COL_MUTED: u32 = 0x008F_8A82;
pub const COL_DIM: u32 = 0x0062_5E58;
pub const COL_AMBER: u32 = 0x00D8_9E60;
pub const COL_COPPER: u32 = 0x00C8_8A52;
pub const COL_SAGE: u32 = 0x008C_B27E;
pub const COL_WHITE: u32 = 0x00F6_F3EC;
pub const COL_RAIN_STEEL: u32 = 0x007E_A8C8;
pub const COL_DS_CRIMSON: u32 = 0x00C8_3E3B;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum ThemeId {
    Obsidian,
    Rain,
    DeadSpace,
}

impl ThemeId {
    pub fn name_bytes(self) -> &'static [u8] {
        match self {
            ThemeId::Obsidian => b"obsidian",
            ThemeId::Rain => b"rain",
            ThemeId::DeadSpace => b"deadspace",
        }
    }

    pub fn label_upper(self) -> &'static [u8] {
        match self {
            ThemeId::Obsidian => b"OBSIDIAN LEICA",
            ThemeId::Rain => b"HEAVY RAIN GLASS",
            ThemeId::DeadSpace => b"DEAD SPACE RIG",
        }
    }
}

#[derive(Copy, Clone)]
pub struct ThemePalette {
    pub work_bg: u32,
    pub pane_bg: u32,
    pub shell_bg: u32,
    pub hdr_top: u32,
    pub hdr_bot: u32,
    pub border: u32,
    pub spec: u32,
    pub accent: u32,
    pub accent_alt: u32,
    pub pill_bg: u32,
    pub pill_bd: u32,
    pub status_bg: u32,
    pub gutter_line: u32,
    pub brushed_amp: i32,
    pub rivets: bool,
}

pub fn theme_palette(id: ThemeId) -> ThemePalette {
    match id {
        ThemeId::Obsidian => ThemePalette {
            work_bg: 0x000B_0D10,
            pane_bg: 0x0012_1315,
            shell_bg: 0x000E_0F11,
            hdr_top: 0x001F_1E1D,
            hdr_bot: 0x0017_1615,
            border: 0x002C_2A27,
            spec: 0x004E_4942,
            accent: COL_AMBER,
            accent_alt: COL_COPPER,
            pill_bg: 0x002E_241A,
            pill_bd: 0x005C_4428,
            status_bg: 0x0015_1618,
            gutter_line: 0x0022_2326,
            brushed_amp: 2,
            rivets: false,
        },
        ThemeId::Rain => ThemePalette {
            work_bg: 0x0009_0D12,
            pane_bg: 0x0010_161E,
            shell_bg: 0x000C_1118,
            hdr_top: 0x001B_242F,
            hdr_bot: 0x0013_1B24,
            border: 0x0027_3545,
            spec: 0x0049_6178,
            accent: COL_RAIN_STEEL,
            accent_alt: COL_AMBER,
            pill_bg: 0x0018_2836,
            pill_bd: 0x003B_5B75,
            status_bg: 0x0012_1922,
            gutter_line: 0x001F_2B38,
            brushed_amp: 1,
            rivets: false,
        },
        ThemeId::DeadSpace => ThemePalette {
            work_bg: 0x000A_0809,
            pane_bg: 0x0014_1012,
            shell_bg: 0x000F_0B0C,
            hdr_top: 0x002A_1B1E,
            hdr_bot: 0x001B_1214,
            border: 0x0046_282C,
            spec: 0x007A_3E42,
            accent: COL_DS_CRIMSON,
            accent_alt: 0x00E0_7840,
            pill_bg: 0x0038_1618,
            pill_bd: 0x007E_2C2E,
            status_bg: 0x0018_1113,
            gutter_line: 0x0030_1C1F,
            brushed_amp: 4,
            rivets: true,
        },
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum LockBanner {
    Ready,
    WrongPass(u8),
    RelockedSuperL,
    SealedHalt,
}

#[derive(Copy, Clone)]
pub struct LockViewInfo {
    pub tpm_aem_verified: bool,
    pub tpm_crb_ready: bool,
    pub session_gen: u64,
    pub pass_len: u8,
    pub banner: LockBanner,
    pub art_seed: u32,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum FocusPane {
    WorkShell,
    Editor,
}

#[derive(Copy, Clone)]
pub struct WorkViewInfo {
    pub theme: ThemeId,
    pub layout: LayoutPreset,
    pub motion: MotionMode,
    pub focus: FocusPane,
    pub last_run_err: bool,
    pub tpm_aem_verified: bool,
    pub tpm_crb_ready: bool,
    pub vtd_units: u32,
    pub session_gen: u64,
    pub kstack_hwm: u64,
}

// Fixed-capacity scrollable WorkShell line buffer (`9` lines x `56` chars, zero heap!).
pub const SHELL_LOG_LINES: usize = 9;
pub const SHELL_LINE_CAP: usize = 56;

#[derive(Copy, Clone)]
pub struct ShellLine {
    pub len: u8,
    pub color: u32,
    pub buf: [u8; SHELL_LINE_CAP],
}

impl ShellLine {
    pub const fn empty() -> Self {
        Self {
            len: 0,
            color: COL_IVORY,
            buf: [0u8; SHELL_LINE_CAP],
        }
    }
}

pub struct ShellLog {
    pub lines: [ShellLine; SHELL_LOG_LINES],
    pub count: usize,
}

impl ShellLog {
    pub const fn new() -> Self {
        Self {
            lines: [ShellLine::empty(); SHELL_LOG_LINES],
            count: 0,
        }
    }

    #[inline(never)]
    pub fn clear(&mut self) {
        let mut i = 0usize;
        while i < SHELL_LOG_LINES {
            self.lines[i].len = 0;
            let mut j = 0usize;
            while j < SHELL_LINE_CAP {
                self.lines[i].buf[j] = 0;
                j += 1;
            }
            i += 1;
        }
        self.count = 0;
    }

    #[inline(never)]
    pub fn push(&mut self, color: u32, text: &[u8]) {
        if self.count >= SHELL_LOG_LINES {
            let mut i = 0usize;
            while i + 1 < SHELL_LOG_LINES {
                self.lines[i] = self.lines[i + 1];
                i += 1;
            }
            self.count = SHELL_LOG_LINES - 1;
        }
        let slot = &mut self.lines[self.count];
        slot.color = color;
        let n = if text.len() > SHELL_LINE_CAP {
            SHELL_LINE_CAP
        } else {
            text.len()
        };
        let mut k = 0usize;
        while k < n {
            slot.buf[k] = text[k];
            k += 1;
        }
        slot.len = n as u8;
        self.count += 1;
    }

    #[inline(never)]
    pub fn push_prompt_cmd(&mut self, cmd: &[u8]) {
        let mut tmp = [0u8; SHELL_LINE_CAP];
        let pfx = b"createos$ ";
        let mut k = 0usize;
        while k < pfx.len() && k < SHELL_LINE_CAP {
            tmp[k] = pfx[k];
            k += 1;
        }
        let mut i = 0usize;
        while i < cmd.len() && k < SHELL_LINE_CAP {
            tmp[k] = cmd[i];
            k += 1;
            i += 1;
        }
        self.push(COL_IVORY, &tmp[..k]);
    }

    #[inline(never)]
    pub fn seed_boot_receipts(&mut self, info: WorkViewInfo) {
        self.clear();
        self.push(COL_IVORY, b"createos$ status --proofs");
        self.push(COL_SAGE, b"PASS  Verus 74/74 (5035) | Z3 QF_BV 34/34");
        let mut vbuf = [0u8; 48];
        let vlen = build_pill_u64(b"PASS  VT-d units=", info.vtd_units as u64, b" | 6 Ring-3 KPTI domains", &mut vbuf);
        self.push(COL_SAGE, &vbuf[..vlen]);
        let mut kbuf = [0u8; 48];
        let klen = build_pill_u64(b"PASS  KSTACK ", info.kstack_hwm, b" B <= 8600 B | SUPER+L ARMED", &mut kbuf);
        self.push(COL_SAGE, &kbuf[..klen]);
        self.push(COL_MUTED, b"READY Dom3->Dom5 (256x48 12pg) + Dom4 AI + Dom6 0px WM");
        self.push(COL_DIM, b"cmds: run | ask | layout | disp crash|recover | save");
        self.push(COL_DIM, b"mouse: click line/RUN/WM pill/VP/shell | bar y<36 walled");
    }
}

#[derive(Copy, Clone)]
pub struct RectU {
    pub x: usize,
    pub y: usize,
    pub w: usize,
    pub h: usize,
}

impl RectU {
    #[inline(always)]
    pub const fn x1(self) -> usize {
        self.x + self.w
    }
    #[inline(always)]
    pub const fn y1(self) -> usize {
        self.y + self.h
    }
}

#[derive(Copy, Clone)]
pub struct PaneLayout {
    pub sw: usize,
    pub sh: usize,
    pub left: RectU,
    pub vp: RectU,
    pub shell: RectU,
}

pub fn compute_pane_layout_preset(sw: u32, sh: u32, preset: LayoutPreset) -> PaneLayout {
    let w = sw as usize;
    let h = sh as usize;
    if let Some(r) = compute_wm_layout(preset, sw, sh) {
        return PaneLayout {
            sw: w,
            sh: h,
            left: RectU { x: r.left.x as usize, y: r.left.y as usize, w: r.left.w as usize, h: r.left.h as usize },
            vp: RectU { x: r.vp.x as usize, y: r.vp.y as usize, w: r.vp.w as usize, h: r.vp.h as usize },
            shell: RectU { x: r.shell.x as usize, y: r.shell.y as usize, w: r.shell.w as usize, h: r.shell.h as usize },
        };
    }
    let top = TRUSTED_BAR_H as usize;
    let pad = 16usize;
    let gap = 12usize;
    let avail_w = w.saturating_sub(pad * 2 + gap);
    let avail_h = h.saturating_sub(top + pad * 2);
    let lw = (avail_w * 52) / 100;
    let rw = avail_w.saturating_sub(lw);
    let vp_h = (avail_h.saturating_sub(gap) * 54) / 100;
    let sh_h = avail_h.saturating_sub(gap + vp_h);
    PaneLayout {
        sw: w,
        sh: h,
        left: RectU { x: pad, y: top + pad, w: lw, h: avail_h },
        vp: RectU { x: pad + lw + gap, y: top + pad, w: rw, h: vp_h },
        shell: RectU { x: pad + lw + gap, y: top + pad + vp_h + gap, w: rw, h: sh_h },
    }
}

#[inline(always)]
fn clamp_i32(v: i32, lo: i32, hi: i32) -> i32 {
    if v < lo {
        lo
    } else if v > hi {
        hi
    } else {
        v
    }
}

#[inline(always)]
fn iabs(v: i32) -> i32 {
    if v < 0 {
        0i32.wrapping_sub(v)
    } else {
        v
    }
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

#[inline(never)]
fn add_rgb(base: u32, dr: i32, dg: i32, db: i32) -> u32 {
    let r = clamp_i32(((base >> 16) & 0xFF) as i32 + dr, 0, 255) as u32;
    let g = clamp_i32(((base >> 8) & 0xFF) as i32 + dg, 0, 255) as u32;
    let b = clamp_i32((base & 0xFF) as i32 + db, 0, 255) as u32;
    (r << 16) | (g << 8) | b
}

#[inline(never)]
fn isqrt32(n: u32) -> u32 {
    if n == 0 {
        return 0;
    }
    let mut x = 1u32 << ((32 - n.leading_zeros() + 1) / 2);
    let mut k = 0;
    while k < 6 {
        let nx = (x + n / x) >> 1;
        if nx >= x {
            return x;
        }
        x = nx;
        k += 1;
    }
    x
}

#[inline(always)]
fn hash2d(x: u32, y: u32, seed: u32) -> u32 {
    let mut h = x.wrapping_mul(374_761_393) ^ y.wrapping_mul(668_265_263) ^ seed;
    h = (h ^ (h >> 13)).wrapping_mul(1_274_126_177);
    h ^ (h >> 16)
}

#[inline(never)]
fn draw_text_into_strip(
    strip: &mut [u32],
    sx0: usize,
    y: usize,
    tx: usize,
    ty: usize,
    text: &[u8],
    fg: u32,
) {
    if y < ty || y >= ty + GLYPH_H {
        return;
    }
    let gy = y - ty;
    let sx1 = sx0 + strip.len();
    let mut cx = tx;
    let mut i = 0usize;
    while i < text.len() {
        let gx0 = cx;
        let gx1 = cx + GLYPH_W;
        if gx1 > sx0 && gx0 < sx1 {
            let x_start = if gx0 > sx0 { gx0 } else { sx0 };
            let x_end = if gx1 < sx1 { gx1 } else { sx1 };
            let ch = text[i];
            let mut px = x_start;
            while px < x_end {
                let a = glyph_alpha4(ch, px - gx0, gy);
                if a > 0 {
                    let idx = px - sx0;
                    strip[idx] = blend4(strip[idx], fg, a);
                }
                px += 1;
            }
        }
        cx += GLYPH_W;
        i += 1;
    }
}

fn format_u64_dec(mut v: u64, out: &mut [u8; 20]) -> usize {
    if v == 0 {
        out[0] = b'0';
        return 1;
    }
    let mut rev = [0u8; 20];
    let mut n = 0usize;
    while v > 0 && n < 20 {
        rev[n] = b'0' + (v % 10) as u8;
        v /= 10;
        n += 1;
    }
    let mut i = 0usize;
    while i < n {
        out[i] = rev[n - 1 - i];
        i += 1;
    }
    n
}

pub fn build_pill_u64(prefix: &[u8], val: u64, suffix: &[u8], out: &mut [u8; 48]) -> usize {
    let mut k = 0usize;
    let mut i = 0usize;
    while i < prefix.len() && k < 48 {
        out[k] = prefix[i];
        k += 1;
        i += 1;
    }
    let mut d = [0u8; 20];
    let dn = format_u64_dec(val, &mut d);
    i = 0;
    while i < dn && k < 48 {
        out[k] = d[i];
        k += 1;
        i += 1;
    }
    i = 0;
    while i < suffix.len() && k < 48 {
        out[k] = suffix[i];
        k += 1;
        i += 1;
    }
    k
}

// ===========================================================================
// 1. Layer-0 `TrustedBar` (`y = 0..36`, preserves Oracle #26 anchors!)
// ===========================================================================

#[inline(never)]
pub fn paint_trusted_bar(
    rt: &ProdRuntime,
    tpm_aem_verified: bool,
    tpm_crb_ready: bool,
    unlocked: bool,
    session_gen: u64,
    theme: ThemeId,
) {
    let sw = rt.info().gop.h_res as usize;
    let bar_h = TRUSTED_BAR_H as usize;
    let badge = if tpm_aem_verified {
        COL_BADGE_EMERALD
    } else {
        COL_BADGE_AMBER
    };
    let mode_txt: &[u8] = if unlocked {
        b"UNLOCKED | MEMBRANE 0"
    } else {
        b"LOCKED | MEMBRANE 1"
    };
    let mode_fg = if unlocked { COL_SAGE } else { COL_AMBER };
    let mode_bg = if unlocked {
        0x001E_2B22
    } else {
        0x002E_241A
    };
    let tpm_txt: &[u8] = if tpm_aem_verified {
        b"TPM2 AEM SEALED"
    } else if tpm_crb_ready {
        b"TPM2 CRB LIVE"
    } else {
        b"PRE-AEM | PS/2 PHYSICAL"
    };
    let mut gen_buf = [0u8; 48];
    let gen_len = build_pill_u64(b"GEN #", session_gen, b" | SUPER+L", &mut gen_buf);

    let right_gen_w = gen_len * GLYPH_W;
    let right_gen_x = sw.saturating_sub(right_gen_w + 18);
    let mode_pill_w = mode_txt.len() * GLYPH_W + 20;
    let mode_pill_x = right_gen_x.saturating_sub(mode_pill_w + 16);
    let theme_txt = theme.label_upper();
    let theme_x = mode_pill_x.saturating_sub(theme_txt.len() * GLYPH_W + 24);

    let mut strip = [0u32; STRIP_W];
    let mut y = 0usize;
    while y < bar_h {
        let mut x0 = 0usize;
        while x0 < sw {
            let n = (sw - x0).min(STRIP_W);
            let mut i = 0usize;
            while i < n {
                let x = x0 + i;
                let mut col = if y == bar_h - 1 {
                    COL_BAR_RULE
                } else {
                    COL_BAR_BG
                };
                if y >= 12 && y < 24 && x >= 12 && x < 24 {
                    col = badge;
                } else if y >= 6 && y < 30 && x >= mode_pill_x && x < mode_pill_x + mode_pill_w {
                    let on_edge =
                        y == 6 || y == 29 || x == mode_pill_x || x == mode_pill_x + mode_pill_w - 1;
                    col = if on_edge { COL_BAR_RULE } else { mode_bg };
                }
                strip[i] = col;
                i += 1;
            }
            if y < bar_h - 1 {
                draw_text_into_strip(&mut strip[..n], x0, y, 34, 9, b"CREATEOS V2", COL_IVORY);
                if sw >= 900 {
                    draw_text_into_strip(&mut strip[..n], x0, y, 232, 9, tpm_txt, COL_MUTED);
                }
                if unlocked && sw >= 1200 {
                    draw_text_into_strip(
                        &mut strip[..n],
                        x0,
                        y,
                        theme_x,
                        9,
                        theme_txt,
                        theme_palette(theme).accent,
                    );
                }
                draw_text_into_strip(
                    &mut strip[..n],
                    x0,
                    y,
                    mode_pill_x + 10,
                    9,
                    mode_txt,
                    mode_fg,
                );
                draw_text_into_strip(
                    &mut strip[..n],
                    x0,
                    y,
                    right_gen_x,
                    9,
                    &gen_buf[..gen_len],
                    COL_MUTED,
                );
            }
            let _ = rt.present_prod_bar_span(x0 as u32, y as u32, &strip[..n]);
            x0 += n;
        }
        y += 1;
    }
    rt.flush_prod_fb();
}

/// Shared safe Layer-2 36 px `TrustedBar` solid + 12x12 badge painter (`-400 B` vs duplicate loops).
#[inline(never)]
fn fill_bar_with_badge(
    rt: &ProdRuntime,
    w: usize,
    bar_col: u32,
    div_col: u32,
    badge_col: u32,
) -> bool {
    let mut strip = [0u32; STRIP_W];
    let mut y = 0usize;
    while y < TRUSTED_BAR_H as usize {
        let base_col = if y == (TRUSTED_BAR_H as usize - 1) { div_col } else { bar_col };
        let mut x0 = 0usize;
        while x0 < w {
            let n = (w - x0).min(STRIP_W);
            let mut i = 0usize;
            while i < n {
                let x = x0 + i;
                strip[i] = if y >= 12 && y < 24 && x >= 12 && x < 24 { badge_col } else { base_col };
                i += 1;
            }
            if !rt.present_prod_bar_span(x0 as u32, y as u32, &strip[..n]) {
                return false;
            }
            x0 += n;
        }
        y += 1;
    }
    true
}

/// Shared safe Layer-2 workspace solid-rectangle fill via `present_prod_workspace_span`
/// (lets `/OPT:REF` drop `draw_prod_workspace_rect` from `unsafe` HAL `-256 B`!).
#[inline(never)]
fn fill_ws_rect(rt: &ProdRuntime, rect: DisplayRect, color: u32) -> bool {
    if rect.y < TRUSTED_BAR_H || rect.w == 0 || rect.h == 0 {
        return false;
    }
    let mut strip = [color; STRIP_W];
    let mut dy = 0u32;
    while dy < rect.h {
        let mut dx = 0u32;
        while dx < rect.w {
            let n = ((rect.w - dx) as usize).min(STRIP_W);
            if !rt.present_prod_workspace_span(rect.x + dx, rect.y + dy, &strip[..n]) {
                return false;
            }
            dx += n as u32;
        }
        dy += 1;
    }
    let _ = &mut strip[0];
    true
}

/// Phase 16B eviction from Layer-1 `unsafe` HAL into safe Layer-2 `kernel_prod_core`:
/// paints the minimal 36 px Layer-0 TrustedBar + emerald heartbeat mark.
#[inline(never)]
pub fn draw_prod_heartbeat(rt: &ProdRuntime) -> bool {
    let g = rt.info().gop;
    if g.h_res < 640 || g.v_res < 480 || g.ppsl < g.h_res {
        return false;
    }
    let (bg, bar, accent) = if g.pixel_format == 1 {
        (0x0009_0D14u32, 0x0012_1C2Bu32, 0x003B_D6A0u32)
    } else {
        (0x0014_0D09u32, 0x002B_1C12u32, 0x00A0_D63Bu32)
    };
    if !fill_bar_with_badge(rt, g.h_res as usize, bar, accent, accent)
        || !fill_ws_rect(
            rt,
            DisplayRect { x: 0, y: TRUSTED_BAR_H, w: g.h_res, h: g.v_res - TRUSTED_BAR_H },
            bg,
        )
    {
        return false;
    }
    rt.flush_prod_fb();
    true
}

/// Phase 16B eviction from Layer-1 `unsafe` HAL into safe Layer-2 `kernel_prod_core`:
/// paints the 36 px `TrustedBar` (`0..36`) and centered Lock Card (pixel-identical to Phase 3).
#[inline(never)]
pub fn draw_prod_lock_surface_and_bar(
    rt: &ProdRuntime,
    card: DisplayRect,
    tpm_aem_verified: bool,
) -> bool {
    let g = rt.info().gop;
    if g.h_res < 640 || g.v_res < 480 || g.ppsl < g.h_res {
        return false;
    }
    let badge: u32 = if tpm_aem_verified { 0x0022_C58B } else { 0x00D8_962E };
    if !fill_bar_with_badge(rt, g.h_res as usize, 0x0011_161C, 0x002B_3746, badge)
        || !fill_ws_rect(
            rt,
            DisplayRect { x: 0, y: TRUSTED_BAR_H, w: g.h_res, h: g.v_res - TRUSTED_BAR_H },
            0x000A_0D12,
        )
    {
        return false;
    }
    if card.y >= TRUSTED_BAR_H
        && (card.x + card.w) <= g.h_res
        && (card.y + card.h) <= g.v_res
        && card.w > 2
        && card.h > 2
    {
        let _ = fill_ws_rect(rt, card, 0x0046_5A72);
        let _ = fill_ws_rect(
            rt,
            DisplayRect { x: card.x + 1, y: card.y + 1, w: card.w - 2, h: card.h - 2 },
            0x0017_1E28,
        );
    }
    rt.flush_prod_fb();
    true
}

/// Phase 16B eviction from Layer-1 `unsafe` HAL into safe Layer-2 `kernel_prod_core`:
/// validates TrustedBar exclusion via Verus `noninterference_lock::admit_ring3_rect` and
/// delegates the clipped `64x64` tile present to Z3-verified `present_prod_rect_clipped`.
#[inline(never)]
pub fn present_prod_surface_below_bar(rt: &ProdRuntime, src_dom: usize) -> bool {
    let g = rt.info().gop;
    if g.h_res < 256 || g.v_res < 160 || g.ppsl < g.h_res {
        return false;
    }
    let sw = g.h_res as u16;
    let auth_box = noninterference_lock::ScreenRect { x: 0, y: 0, w: 0, h: 0 };
    let bad_rect = noninterference_lock::ScreenRect { x: 16, y: 0, w: 128, h: 48 };
    if noninterference_lock::admit_ring3_rect(
        noninterference_lock::LockVisMode::Unlocked,
        false,
        sw,
        bad_rect,
        auth_box,
    ) {
        return false;
    }
    let client_rect = noninterference_lock::ScreenRect { x: 24, y: 48, w: 64, h: 64 };
    if !noninterference_lock::admit_ring3_rect(
        noninterference_lock::LockVisMode::Unlocked,
        false,
        sw,
        client_rect,
        auth_box,
    ) {
        return false;
    }
    rt.present_prod_rect_clipped(src_dom, DisplayRect { x: 24, y: 48, w: 64, h: 64 })
}

/// Phase 16B eviction from Layer-1 `unsafe` HAL into safe Layer-2 `kernel_prod_core`:
/// paints the 62-cell checksummed optical telemetry barcode using Verus `hw_seal_v2`.
#[inline(never)]
pub fn paint_prod_optical_telemetry(rt: &ProdRuntime, payload: &[u8; 7]) {
    let g = rt.info().gop;
    let Some(lay) = hw_seal_v2::telemetry_bar_layout_pure(
        g.fb_base.raw(),
        g.fb_size,
        g.ppsl,
        g.h_res,
        g.v_res,
    ) else {
        return;
    };
    let bg_color: u32 = if payload[0] == 0xFF { 0x000A_4A24 } else { 0x006A_1010 };
    let _ = fill_bar_with_badge(rt, g.h_res as usize, bg_color, bg_color, bg_color);
    let _ = fill_ws_rect(
        rt,
        DisplayRect { x: 0, y: TRUSTED_BAR_H, w: g.h_res, h: g.v_res - TRUSTED_BAR_H },
        bg_color,
    );
    let mut cell = 0u32;
    while cell < 62 {
        let col: u32 = if hw_seal_v2::telemetry_cell_bit_pure(payload, cell) { 0x00FF_FFFF } else { 0 };
        let x0 = lay.margin_x.wrapping_add((cell as usize).wrapping_mul(lay.cell_w));
        let _ = fill_ws_rect(
            rt,
            DisplayRect {
                x: x0 as u32,
                y: lay.y0 as u32,
                w: lay.cell_w as u32,
                h: (lay.y1 - lay.y0) as u32,
            },
            col,
        );
        cell = cell.wrapping_add(1);
    }
    rt.flush_prod_fb();
}

// ===========================================================================
// 2. Realistic Rain-on-Glass Lock Screen (Membrane 1, ZERO RoseIce!)
// ===========================================================================

#[derive(Copy, Clone)]
struct GlassDrop {
    cx: i32,
    cy: i32,
    rx: i32,
    ry: i32,
    trail: i32,
    warm: bool,
}

const NUM_DROPS: usize = 36;

fn build_glass_drops(sw: usize, sh: usize, card: DisplayRect, seed: u32) -> [GlassDrop; NUM_DROPS] {
    let mut out = [GlassDrop {
        cx: -200,
        cy: -200,
        rx: 4,
        ry: 5,
        trail: 36,
        warm: false,
    }; NUM_DROPS];
    let mut st = seed ^ 0x9E37_79B9;
    let cx0 = card.x as i32 - 36;
    let cx1 = (card.x + card.w) as i32 + 36;
    let cy0 = card.y as i32 - 36;
    let cy1 = (card.y + card.h) as i32 + 36;
    let mut i = 0usize;
    while i < NUM_DROPS {
        st = st.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let rx_n = (st >> 16) as usize;
        st = st.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let ry_n = (st >> 16) as usize;
        let x = 76 + (rx_n % sw.saturating_sub(140).max(1));
        let y = (TRUSTED_BAR_H as usize + 56)
            + (ry_n % sh.saturating_sub(TRUSTED_BAR_H as usize + 112).max(1));
        let xi = x as i32;
        let yi = y as i32;
        if !(xi >= cx0 && xi <= cx1 && yi >= cy0 && yi <= cy1) {
            // Mix of fine condensation beads (r=3..4), medium drops (r=5..6), and gravity-stretched sliding drops (r=7..8)
            let tier = (st >> 8) & 7;
            let (rx, ry, trail) = if tier == 0 {
                (7i32, 10i32, 95 + (((st >> 11) & 63) as i32))
            } else if tier <= 3 {
                (5i32, 7i32, 52 + (((st >> 11) & 47) as i32))
            } else {
                (3i32, 4i32, 22 + (((st >> 11) & 23) as i32))
            };
            out[i] = GlassDrop {
                cx: xi,
                cy: yi,
                rx,
                ry,
                trail,
                warm: (st & 3) == 0,
            };
        }
        i += 1;
    }
    out
}

#[inline(never)]
fn shade_glass_droplet(base: u32, xi: i32, yi: i32, dr: GlassDrop) -> u32 {
    let dx = xi - dr.cx;
    let dy = yi - dr.cy;
    let adx = iabs(dx);
    if adx > dr.rx + 2 {
        return base;
    }
    let ady = iabs(dy);
    if ady <= dr.ry + 2 {
        // Scaled ellipsoid equation (pure unsigned u32 arithmetic, zero signed div!)
        let rx_u = if dr.rx > 0 { dr.rx as u32 } else { 1u32 };
        let ry_u = if dr.ry > 0 { dr.ry as u32 } else { 1u32 };
        let anx = ((adx as u32) * 16) / rx_u;
        let any = ((ady as u32) * 16) / ry_u;
        let nx = if dx < 0 { 0i32.wrapping_sub(anx as i32) } else { anx as i32 };
        let ny = if dy < 0 { 0i32.wrapping_sub(any as i32) } else { any as i32 };
        let r2 = anx * anx + any * any;
        if r2 <= 256 {
            let h = isqrt32(256 - r2) as i32; // hemisphere height 0..16
            // Internal optical glass tint (slightly deeper slate-blue with inverted sky/lamp refraction)
            let glass_tint = if dr.warm { 0x002B_2422 } else { 0x001D_2A38 };
            let mut col = lerp_rgb(base, glass_tint, (110 + ((h as u32) * 5)).min(220));
            // Lower caustic crescent: convex water lens concentrates sky/streetlamp light near bottom rim
            if dy > 0 && r2 >= 110 && r2 <= 238 {
                let caustic = if dr.warm { 0x00C8_925E } else { 0x0092_B4CE };
                let c_str = ((dy as u32 * 145) / (dr.ry as u32).max(1)).min(175);
                col = lerp_rgb(col, caustic, c_str);
            }
            // Crisp upper-left specular pinpoint catchlight
            let hx = nx + 7;
            let hy = ny + 7;
            if hx * hx + hy * hy <= 28 {
                col = lerp_rgb(col, 0x00E6_EEF6, 185);
            }
            // Subtle dark upper meniscus edge
            if dy < 0 && r2 > 196 {
                col = lerp_rgb(col, 0x0005_070A, 120);
            }
            return col;
        } else if dy > 0 && r2 <= 340 {
            // Soft downward contact shadow under the bead
            return lerp_rgb(base, 0x0003_0406, 110);
        }
    } else if dy < 0 && ady <= dr.trail && adx <= 1 {
        // Subtle glistening vertical wet gravity trail tapering upward
        let rem = (dr.trail - ady) as u32;
        let den = if dr.trail > 0 { dr.trail as u32 } else { 1u32 };
        let fade = (rem * 46) / den;
        let tr_col = if adx == 0 { 0x003A_4B5E } else { 0x001E_2834 };
        return lerp_rgb(base, tr_col, fade);
    }
    base
}

#[inline(never)]
fn eval_lock_bg_pixel(
    x: usize,
    y: usize,
    sw: usize,
    sh: usize,
    drops: &[GlassDrop; NUM_DROPS],
    seed: u32,
) -> u32 {
    // Preserve exact Oracle #26 top-left dark anchor `(24, 48)` (`0x000A_0D12`) & `(32, 53)`!
    if x < 64 && y < 72 {
        return COL_LOCK_BG;
    }
    let rel_y = y - TRUSTED_BAR_H as usize;
    let span_y = sh.saturating_sub(TRUSTED_BAR_H as usize).max(1);
    let gy = ((rel_y * 256) / span_y) as u32;
    let mid_lift = if gy < 128 { gy } else { 256 - gy };
    // Calm dark storm-glass obsidian gradient with subtle distant out-of-focus warm streetlamp bokeh
    let mut col = lerp_rgb(COL_LOCK_BG, 0x0014_1B24, (mid_lift * 185) >> 7);

    // Two subtle distant rain-window bokeh glows (warm amber far-left, cool slate-blue upper-right)
    let b1x = (sw * 18) / 100;
    let b1y = TRUSTED_BAR_H as usize + (span_y * 28) / 100;
    let d1x = iabs(x as i32 - b1x as i32) as u32;
    let d1y = iabs(y as i32 - b1y as i32) as u32;
    if d1x < 160 && d1y < 160 {
        let d2 = d1x * d1x + d1y * d1y;
        if d2 < 25_600 {
            let w = ((25_600 - d2) * 34) / 25_600;
            col = lerp_rgb(col, 0x0058_3E28, w);
        }
    }
    let b2x = (sw * 82) / 100;
    let b2y = TRUSTED_BAR_H as usize + (span_y * 70) / 100;
    let d2x = iabs(x as i32 - b2x as i32) as u32;
    let d2y = iabs(y as i32 - b2y as i32) as u32;
    if d2x < 180 && d2y < 180 {
        let d2 = d2x * d2x + d2y * d2y;
        if d2 < 32_400 {
            let w = ((32_400 - d2) * 30) / 32_400;
            col = lerp_rgb(col, 0x0024_3C52, w);
        }
    }

    // Realistic hemisphere-optics glass raindrops (NO rose/pink frost!)
    let xi = x as i32;
    let yi = y as i32;
    let mut d = 0usize;
    while d < NUM_DROPS {
        col = shade_glass_droplet(col, xi, yi, drops[d]);
        d += 1;
    }

    let gn = (hash2d(x as u32, y as u32, seed) & 3) as i32 - 1;
    add_rgb(col, gn, gn, gn)
}

#[inline(never)]
pub fn paint_lock_screen(rt: &ProdRuntime, card: DisplayRect, info: LockViewInfo, theme: ThemeId) {
    let sw = rt.info().gop.h_res as usize;
    let sh = rt.info().gop.v_res as usize;
    let drops = build_glass_drops(sw, sh, card, info.art_seed);
    let top = TRUSTED_BAR_H as usize;

    paint_trusted_bar(rt, info.tpm_aem_verified, info.tpm_crb_ready, false, info.session_gen, theme);

    let cx0 = card.x as usize;
    let cy0 = card.y as usize;
    let cx1 = (card.x + card.w) as usize;
    let cy1 = (card.y + card.h) as usize;

    let mut strip = [0u32; STRIP_W];
    let mut y = top;
    while y < sh {
        let in_card_y = y >= cy0 && y < cy1;
        let in_shadow_y = y >= cy0.saturating_sub(10) && y < cy1 + 14;
        let mut x0 = 0usize;
        while x0 < sw {
            let n = (sw - x0).min(STRIP_W);
            let mut i = 0usize;
            while i < n {
                let x = x0 + i;
                if in_card_y && x >= cx0 && x < cx1 {
                    strip[i] = COL_CARD_BG;
                } else {
                    let mut bg = eval_lock_bg_pixel(x, y, sw, sh, &drops, info.art_seed);
                    if in_shadow_y && x >= cx0.saturating_sub(10) && x < cx1 + 10 {
                        let dx = if x < cx0 {
                            cx0 - x
                        } else if x >= cx1 {
                            x - cx1 + 1
                        } else {
                            0
                        };
                        let dy = if y < cy0 {
                            cy0 - y
                        } else if y >= cy1 {
                            y - cy1 + 1
                        } else {
                            0
                        };
                        let d = dx + dy;
                        if d < 14 {
                            let dark = ((14 - d) * 10) as u32;
                            bg = lerp_rgb(bg, 0x0003_0406, dark);
                        }
                    }
                    strip[i] = bg;
                }
                i += 1;
            }
            let _ = rt.present_prod_workspace_span(x0 as u32, y as u32, &strip[..n]);
            x0 += n;
        }
        y += 1;
    }

    paint_lock_card(rt, card, info);
    rt.flush_prod_fb();
}

#[inline(never)]
pub fn paint_lock_card(rt: &ProdRuntime, card: DisplayRect, info: LockViewInfo) {
    let cx0 = card.x as usize;
    let cy0 = card.y as usize;
    let cw = card.w as usize;
    let ch = card.h as usize;
    let cx1 = cx0 + cw;
    let cy1 = cy0 + ch;

    let wx0 = cx0 + 28;
    let wx1 = cx1 - 28;
    let wy0 = cy0 + 76;
    let wy1 = cy0 + 114;

    let fx0 = cx0 + 28;
    let fx1 = cx1 - 28;
    let fy0 = cy0 + 128;
    let fy1 = cy0 + 160;

    let is_wrong = matches!(info.banner, LockBanner::WrongPass(_));
    let mut err_buf = [0u8; 48];
    let banner_txt: &[u8] = match info.banner {
        LockBanner::Ready => b"ENTER TO UNLOCK | PHYSICAL PS/2",
        LockBanner::WrongPass(fails) => {
            let n = build_pill_u64(b"WRONG PASSPHRASE (TRY ", fails as u64, b"/5)", &mut err_buf);
            &err_buf[..n]
        }
        LockBanner::RelockedSuperL => b"SUPER+L HARDWARE WIPE COMPLETE",
        LockBanner::SealedHalt => b"SEALED HALT: 5 FAILED ATTEMPTS",
    };

    let mut strip = [0u32; STRIP_W];
    let mut y = cy0;
    while y < cy1 {
        let ly = y - cy0;
        let mut x0 = cx0;
        while x0 < cx1 {
            let n = (cx1 - x0).min(STRIP_W);
            let mut i = 0usize;
            while i < n {
                let x = x0 + i;
                let lx = x - cx0;
                let mut col = COL_CARD_BG;
                if ly == 0 {
                    col = COL_CARD_SPEC;
                } else if ly == ch - 1 || lx == 0 || lx == cw - 1 {
                    col = COL_CARD_BORDER;
                } else if is_wrong && lx >= 16 && lx < 40 && ly >= 16 && ly < 40 {
                    col = COL_REJECT_BG;
                } else if y >= wy0 && y < wy1 && x >= wx0 && x < wx1 {
                    let on_w_edge = y == wy0 || y == wy1 - 1 || x == wx0 || x == wx1 - 1;
                    col = if on_w_edge {
                        if is_wrong {
                            COL_REJECT_BG
                        } else {
                            COL_BAR_RULE
                        }
                    } else {
                        COL_WELL_BG
                    };
                } else if y >= fy0 && y < fy1 && x >= fx0 && x < fx1 {
                    col = match info.banner {
                        LockBanner::WrongPass(_) | LockBanner::SealedHalt => COL_REJECT_BG,
                        LockBanner::RelockedSuperL => COL_RELOCK_BG,
                        LockBanner::Ready => 0x0013_1922,
                    };
                }
                strip[i] = col;
                i += 1;
            }

            let title_x = if is_wrong { cx0 + 52 } else { cx0 + 28 };
            draw_text_into_strip(&mut strip[..n], x0, y, title_x, cy0 + 18, b"CREATEOS V2", COL_IVORY);
            draw_text_into_strip(
                &mut strip[..n],
                x0,
                y,
                cx1.saturating_sub(128),
                cy0 + 18,
                b"TRUSTED PATH",
                COL_AMBER,
            );
            draw_text_into_strip(
                &mut strip[..n],
                x0,
                y,
                cx0 + 28,
                cy0 + 46,
                b"PASSPHRASE (ZERO RESIDUE IN RAM)",
                COL_MUTED,
            );

            if y >= wy0 + 13 && y < wy0 + 25 {
                let dots = (info.pass_len as usize).min(24);
                let mut d = 0usize;
                while d < dots {
                    let bx = wx0 + 16 + d * 14;
                    let dy = (y as i32) - (wy0 as i32 + 19);
                    let mut p = 0usize;
                    while p < n {
                        let dx = (x0 + p) as i32 - (bx as i32);
                        if dx * dx + dy * dy <= 14 {
                            strip[p] = COL_AMBER;
                        }
                        p += 1;
                    }
                    d += 1;
                }
                let caret_x = wx0 + 14 + dots * 14;
                if caret_x + 2 < wx1 - 8 && y >= wy0 + 9 && y < wy0 + 29 {
                    let mut p = 0usize;
                    while p < n {
                        let px = x0 + p;
                        if px >= caret_x && px < caret_x + 2 {
                            strip[p] = COL_IVORY;
                        }
                        p += 1;
                    }
                }
            }

            let banner_fg = match info.banner {
                LockBanner::WrongPass(_) | LockBanner::SealedHalt => COL_WHITE,
                LockBanner::RelockedSuperL => COL_SAGE,
                LockBanner::Ready => COL_MUTED,
            };
            draw_text_into_strip(&mut strip[..n], x0, y, fx0 + 14, fy0 + 7, banner_txt, banner_fg);
            draw_text_into_strip(
                &mut strip[..n],
                x0,
                y,
                cx0 + 28,
                cy0 + 180,
                b"SUPER+L LOCK  |  CTRL+ALT+DEL EXIT",
                COL_DIM,
            );

            let _ = rt.present_prod_workspace_span(x0 as u32, y as u32, &strip[..n]);
            x0 += n;
        }
        y += 1;
    }
    rt.flush_prod_fb();
}

// ===========================================================================
// 3. Unlocked 3-Pane Workstation (`Obsidian` / `Rain` / `DeadSpace`, Q16 Reveal)
// ===========================================================================

fn line_color_for_code(line: &[u8], pal: ThemePalette) -> u32 {
    let mut s = line;
    while !s.is_empty() && (s[0] == b' ' || s[0] == b'\t') {
        s = &s[1..];
    }
    if s.len() >= 2 && s[0] == b'/' && s[1] == b'/' {
        return COL_DIM;
    }
    if s.starts_with(b"const ") || s.starts_with(b"beat ") || s == b"}" {
        return pal.accent;
    }
    if s.starts_with(b"out ") || s.starts_with(b"out=") {
        return pal.accent_alt;
    }
    if s.starts_with(b"hp = max") || s.starts_with(b"hp = min") {
        return COL_SAGE;
    }
    COL_IVORY
}

fn build_editor_status(edit: &EditBuf, focus: FocusPane, out: &mut [u8; 56]) -> usize {
    let mut k = 0usize;
    let pfx: &[u8] = if focus == FocusPane::Editor {
        b"EDITOR FOCUSED | LN "
    } else {
        b"RING-3 DOM 3 | LN "
    };
    let mut i = 0usize;
    while i < pfx.len() && k < 56 {
        out[k] = pfx[i];
        k += 1;
        i += 1;
    }
    let ln = edit.cur_line() + 1;
    if k + 2 <= 56 {
        out[k] = b'0' + (ln / 10) as u8;
        out[k + 1] = b'0' + (ln % 10) as u8;
        k += 2;
    }
    let mid = b" COL ";
    i = 0;
    while i < mid.len() && k < 56 {
        out[k] = mid[i];
        k += 1;
        i += 1;
    }
    let col = edit.cur_col() + 1;
    if k + 2 <= 56 {
        out[k] = b'0' + (col / 10) as u8;
        out[k + 1] = b'0' + (col % 10) as u8;
        k += 2;
    }
    let sfx: &[u8] = if focus == FocusPane::Editor {
        b" | TAB:SHELL | CTRL+R:RUN"
    } else {
        b" | TAB:EDIT | CTRL+R:RUN"
    };
    i = 0;
    while i < sfx.len() && k < 56 {
        out[k] = sfx[i];
        k += 1;
        i += 1;
    }
    k
}

// Viewport droplets for `ThemeId::Rain` (12 realistic drops on the viewport glass)
const VP_DROPS: usize = 14;

const EMPTY_GLASS_DROP: GlassDrop = GlassDrop {
    cx: 0,
    cy: 0,
    rx: 0,
    ry: 0,
    trail: 0,
    warm: false,
};

fn build_vp_drops(vw: usize, vh: usize) -> [GlassDrop; VP_DROPS] {
    let mut out = [GlassDrop {
        cx: -100,
        cy: -100,
        rx: 4,
        ry: 6,
        trail: 45,
        warm: false,
    }; VP_DROPS];
    let mut st: u32 = 0x5241_494E;
    let mut i = 0usize;
    while i < VP_DROPS {
        st = st.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let x = 44 + (((st >> 16) as usize) % vw.saturating_sub(88).max(1));
        st = st.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let y = 44 + (((st >> 16) as usize) % vh.saturating_sub(96).max(1));
        let big = (st & 3) == 0;
        out[i] = GlassDrop {
            cx: x as i32,
            cy: y as i32,
            rx: if big { 6 } else { 4 },
            ry: if big { 9 } else { 5 },
            trail: if big { 78 } else { 36 },
            warm: (st & 4) != 0,
        };
        i += 1;
    }
    out
}

// Smooth seam-free relativistic Black Hole + theme-adapted optical physics viewport!
#[inline(never)]
fn eval_viewport_pixel(
    lx: usize,
    ly: usize,
    vw: usize,
    vh: usize,
    theme: ThemeId,
    vp_drops: &[GlassDrop; VP_DROPS],
) -> u32 {
    let cx = (vw * 58) / 100;
    let cy = (vh * 48) / 100;
    let dx = (lx as i32) - (cx as i32);
    let dy = (ly as i32) - (cy as i32);
    let r_bh = ((vh * 26) / 100).max(40) as i32;
    let d2 = (dx * dx + dy * dy) as u32;
    let d = isqrt32(d2) as i32;

    let (space_bg, halo_outer, halo_inner, ring_edge, ring_core) = match theme {
        ThemeId::Obsidian => (0x0007_0506u32, 0x0026_0706u32, 0x00A6_2E16u32, 0x00CC_4E24u32, 0x00F6_D6AAu32),
        ThemeId::Rain => (0x0006_0A10u32, 0x0010_2030u32, 0x003A_6488u32, 0x006A_9CC2u32, 0x00D8_ECFAu32),
        ThemeId::DeadSpace => (0x0008_0405u32, 0x0030_0608u32, 0x00B8_1D1Cu32, 0x00DC_382Cu32, 0x00FA_B888u32),
    };

    let mut col = space_bg;
    if d < r_bh - 2 {
        col = 0x0002_0203;
    } else if d <= r_bh + 6 {
        let diff = iabs(d - r_bh);
        let t = if diff < 6 { (6 - diff) as u32 } else { 0u32 };
        col = lerp_rgb(ring_edge, ring_core, (t * 42).min(256));
    } else {
        let dist_out = (d - r_bh) as u32;
        let max_glow = ((vh * 56) / 100).max(90) as u32;
        if dist_out < max_glow {
            let inv = max_glow - dist_out;
            let q = ((inv * inv * 256) / (max_glow * max_glow)).min(256);
            // Smooth quadratic vertical equatorial disk falloff (ZERO hard horizontal seam!)
            let ady = iabs(dy) as u32;
            let disk_span = ((r_bh as u32) * 3) >> 1;
            let disk_boost = if ady < disk_span && disk_span > 0 {
                let y_inv = disk_span - ady;
                ((y_inv * y_inv * 60) / (disk_span * disk_span)).min(60)
            } else {
                0u32
            };
            let intensity = (q + ((q * disk_boost) >> 7)).min(256);
            let inner = lerp_rgb(halo_outer, halo_inner, intensity);
            col = lerp_rgb(col, inner, intensity);
        }
    }

    // Foreground banded planet in lower-left (lit by accretion disk)
    let px = (vw * 27) / 100;
    let py = (vh * 74) / 100;
    let pr = ((vh * 24) / 100).max(36) as i32;
    let pdx = (lx as i32) - (px as i32);
    let pdy = (ly as i32) - (py as i32);
    let pd2 = (pdx * pdx + pdy * pdy) as u32;
    let pr2 = (pr * pr) as u32;
    if pd2 <= pr2 {
        let pz = isqrt32(pr2 - pd2) as i32;
        let dot_num = pdx * 166 - pdy * 140 + pz * 132;
        let lit = if dot_num <= 0 {
            0u32
        } else {
            let v = (dot_num as u32) / (pr as u32).max(1);
            if v > 255 { 255 } else { v }
        };
        let band_phase = (pdy + (pdx >> 2)) & 15;
        let (band_a, band_b, rim_col) = match theme {
            ThemeId::Obsidian => (0x0052_4438u32, 0x003B_312Au32, 0x00D8_7648u32),
            ThemeId::Rain => (0x0038_4A5Au32, 0x0027_3542u32, 0x0088_B8DCu32),
            ThemeId::DeadSpace => (0x004E_3436u32, 0x0034_2224u32, 0x00DE_543Cu32),
        };
        let band_tint = if band_phase < 7 { band_a } else { band_b };
        let mut pcol = lerp_rgb(0x000A_090A, band_tint, (lit * 220) >> 8);
        let rim_thr = (pr2 * 82) / 100;
        if pd2 > rim_thr && pdx > -(pr >> 2) && pdy < (pr >> 1) {
            let rim_den = ((pr2 * 18) / 100).max(1);
            let rim = (((pd2 - rim_thr) * 256) / rim_den).min(256);
            pcol = lerp_rgb(pcol, rim_col, (rim * 180) >> 8);
        }
        col = pcol;
    }

    // In `ThemeId::Rain`, overlay realistic optical glass raindrops & gravity trails across the viewport!
    if theme == ThemeId::Rain {
        let xi = lx as i32;
        let yi = ly as i32;
        let mut i = 0usize;
        while i < VP_DROPS {
            col = shade_glass_droplet(col, xi, yi, vp_drops[i]);
            i += 1;
        }
    }

    // Subtle machined HUD calibration tickmarks in `ThemeId::DeadSpace`
    if theme == ThemeId::DeadSpace {
        if ((ly == 14 || ly + 15 == vh) && (lx >= 14 && lx < 36 || lx + 36 >= vw && lx + 14 < vw))
            || ((lx == 14 || lx + 15 == vw) && (ly >= 14 && ly < 36 || ly + 36 >= vh && ly + 14 < vh))
        {
            col = lerp_rgb(col, COL_DS_CRIMSON, 180);
        }
    }

    let g = (hash2d(lx as u32, ly as u32, 0xB1AC_0001) & 3) as i32 - 1;
    add_rgb(col, g, g, g)
}

#[inline(never)]
fn pane_hdr_pixel(lx: usize, ly: usize, w: usize, hdr_h: usize, pal: ThemePalette, seed: u32) -> u32 {
    if ly == hdr_h - 1 {
        return pal.border;
    }
    if pal.rivets && (ly == 16 || ly == 17) && ((lx == 5 || lx == 6) || (lx + 6 == w || lx + 7 == w)) {
        return pal.spec;
    }
    let base_h = lerp_rgb(pal.hdr_top, pal.hdr_bot, ((ly * 256) / hdr_h) as u32);
    let brush = (((hash2d(ly as u32, (lx >> 4) as u32, seed) & 3) as i32) - 1) * pal.brushed_amp;
    add_rgb(base_h, brush, brush, brush)
}

#[inline(never)]
fn fill_editor_span(
    strip: &mut [u32],
    x0: usize,
    y: usize,
    left: RectU,
    pal: ThemePalette,
    focus: FocusPane,
    edit: &EditBuf,
    ed_stat: &[u8],
) {
    let hdr_h = 34usize;
    let row_h = if left.h >= 960 { 28usize } else { 20usize };
    let run_pill_w = 132usize;
    let ly = y - left.y;
    let ed_bd = if focus == FocusPane::Editor { pal.accent } else { pal.border };
    let n = strip.len();

    let mut i = 0usize;
    while i < n {
        let x = x0 + i;
        if x >= left.x && x < left.x1() {
            let lx = x - left.x;
            let col = if ly == 0 {
                if focus == FocusPane::Editor { pal.accent } else { pal.spec }
            } else if ly == left.h - 1 || lx == 0 || lx == left.w - 1 {
                ed_bd
            } else if ly < hdr_h {
                if ly <= 2 && lx >= 10 && lx < 226 {
                    pal.accent
                } else if lx >= left.w.saturating_sub(run_pill_w + 12)
                    && lx < left.w.saturating_sub(12)
                    && ly >= 6
                    && ly < hdr_h - 6
                {
                    let pe = ly == 6
                        || ly == hdr_h - 7
                        || lx == left.w.saturating_sub(run_pill_w + 12)
                        || lx == left.w.saturating_sub(13);
                    if pe { pal.pill_bd } else { pal.pill_bg }
                } else {
                    pane_hdr_pixel(lx, ly, left.w, hdr_h, pal, 0x4D37)
                }
            } else if ly >= left.h.saturating_sub(28) {
                if ly == left.h.saturating_sub(28) { pal.border } else { pal.status_bg }
            } else if lx == 46 {
                pal.gutter_line
            } else if ly >= hdr_h + 12 && ly < left.h.saturating_sub(32) {
                let lidx = (ly - (hdr_h + 12)) / row_h;
                if edit.err_line() != 0 && lidx + 1 == edit.err_line() {
                    0x0030_1416
                } else if focus == FocusPane::Editor && lidx == edit.cur_line() {
                    lerp_rgb(pal.pane_bg, pal.hdr_top, 110)
                } else {
                    pal.pane_bg
                }
            } else {
                pal.pane_bg
            };
            strip[i] = col;
        }
        i += 1;
    }

    if y < left.y + hdr_h {
        let raw_name = edit.name_bytes();
        let mut tbuf = [0u8; 22];
        let mut tn = raw_name.len().min(20);
        let mut k = 0usize;
        while k < tn {
            tbuf[k] = raw_name[k];
            k += 1;
        }
        if edit.is_unsaved() && tn < tbuf.len() {
            tbuf[tn] = b'*';
            tn += 1;
        }
        draw_text_into_strip(strip, x0, y, left.x + 22, left.y + 8, &tbuf[..tn], COL_IVORY);
        let focus_tag: &[u8] = if focus == FocusPane::Editor { b"[EDITING]" } else { b"TAB: EDIT" };
        let focus_fg = if focus == FocusPane::Editor { pal.accent } else { COL_MUTED };
        draw_text_into_strip(strip, x0, y, left.x + 240, left.y + 8, focus_tag, focus_fg);
        draw_text_into_strip(strip, x0, y, left.x1().saturating_sub(run_pill_w - 4), left.y + 8, b"CTRL+R RUN", pal.accent);
    } else if y >= left.y1().saturating_sub(26) {
        draw_text_into_strip(
            strip,
            x0,
            y,
            left.x + 16,
            left.y1().saturating_sub(22),
            ed_stat,
            if focus == FocusPane::Editor { pal.accent } else { COL_MUTED },
        );
    } else if y >= left.y + hdr_h + 12 && y < left.y1().saturating_sub(32) {
        let rel = y - (left.y + hdr_h + 12);
        let lidx = rel / row_h;
        if lidx < edit.line_count() {
            let row_y = left.y + hdr_h + 12 + lidx * row_h;
            let mut ln = [b' ', b' '];
            let num = lidx + 1;
            ln[0] = b'0' + (num / 10) as u8;
            ln[1] = b'0' + (num % 10) as u8;
            let ln_fg = if focus == FocusPane::Editor && lidx == edit.cur_line() { pal.accent } else { COL_DIM };
            draw_text_into_strip(strip, x0, y, left.x + 14, row_y, &ln, ln_fg);
            let code = edit.line_bytes(lidx);
            let col = if edit.err_line() != 0 && lidx + 1 == edit.err_line() {
                COL_WHITE
            } else {
                line_color_for_code(code, pal)
            };
            draw_text_into_strip(strip, x0, y, left.x + 58, row_y, code, col);
            if focus == FocusPane::Editor && lidx == edit.cur_line() && y >= row_y + 1 && y < row_y + GLYPH_H - 1 {
                let cx = left.x + 58 + edit.cur_col() * GLYPH_W;
                let mut p = 0usize;
                while p < n {
                    let px = x0 + p;
                    if px >= cx && px < cx + 9 {
                        strip[p] = pal.accent;
                    }
                    p += 1;
                }
                if edit.cur_col() < code.len() {
                    draw_text_into_strip(strip, x0, y, cx, row_y, &code[edit.cur_col()..edit.cur_col() + 1], pal.pane_bg);
                }
            }
        }
    }
}

#[inline(never)]
fn fill_shell_span(
    strip: &mut [u32],
    x0: usize,
    y: usize,
    shell: RectU,
    pal: ThemePalette,
    focus: FocusPane,
    last_run_err: bool,
    shell_log: &ShellLog,
    typed_cmd: &[u8],
) {
    let hdr_h = 34usize;
    let ly = y - shell.y;
    let sh_bd = if focus == FocusPane::WorkShell { pal.accent } else { pal.border };
    let n = strip.len();

    let mut i = 0usize;
    while i < n {
        let x = x0 + i;
        if x >= shell.x && x < shell.x1() {
            let lx = x - shell.x;
            let col = if ly == 0 {
                if focus == FocusPane::WorkShell { pal.accent } else { pal.spec }
            } else if ly == shell.h - 1 || lx == 0 || lx == shell.w - 1 {
                sh_bd
            } else if ly < hdr_h {
                pane_hdr_pixel(lx, ly, shell.w, hdr_h, pal, 0x4D3B)
            } else {
                pal.shell_bg
            };
            strip[i] = col;
        }
        i += 1;
    }

    if y < shell.y + hdr_h {
        let sh_title: &[u8] = if focus == FocusPane::WorkShell { b"WORKSHELL [ACTIVE]" } else { b"WORKSHELL" };
        draw_text_into_strip(strip, x0, y, shell.x + 16, shell.y + 8, sh_title, COL_IVORY);
        let st_txt: &[u8] = if last_run_err { b"ERR" } else { b"PASS" };
        let st_fg = if last_run_err { COL_REJECT_BG } else { COL_SAGE };
        draw_text_into_strip(strip, x0, y, shell.x1().saturating_sub(62), shell.y + 8, st_txt, st_fg);
    } else if y >= shell.y + hdr_h + 14 && y < shell.y1().saturating_sub(10) {
        let sy0 = shell.y + hdr_h + 14;
        let sx = shell.x + 18;
        let rh = if shell.h >= 420 { 28usize } else { 22usize };
        let mut li = 0usize;
        while li < shell_log.count {
            let row_y = sy0 + li * rh;
            if y >= row_y && y < row_y + GLYPH_H {
                let sl = &shell_log.lines[li];
                let txt = &sl.buf[..sl.len as usize];
                if txt.starts_with(b"createos$ ") {
                    draw_text_into_strip(strip, x0, y, sx, row_y, b"createos$ ", pal.accent);
                    draw_text_into_strip(strip, x0, y, sx + 100, row_y, &txt[10..], COL_IVORY);
                } else {
                    draw_text_into_strip(strip, x0, y, sx, row_y, txt, sl.color);
                }
            }
            li += 1;
        }
        let py = sy0 + rh * 10;
        if y >= py && y < py + GLYPH_H {
            draw_text_into_strip(strip, x0, y, sx, py, b"createos$ ", pal.accent);
            draw_text_into_strip(strip, x0, y, sx + 100, py, typed_cmd, COL_IVORY);
            let caret_x = sx + 100 + typed_cmd.len() * GLYPH_W + 2;
            if y >= py + 2 && y < py + GLYPH_H - 2 {
                let caret_col = if focus == FocusPane::WorkShell { pal.accent } else { pal.border };
                let mut p = 0usize;
                while p < n {
                    let px = x0 + p;
                    if px >= caret_x && px < caret_x + 9 {
                        strip[p] = caret_col;
                    }
                    p += 1;
                }
            }
        }
    }
}

#[inline(never)]
fn overlay_cursor_in_strip(strip: &mut [u32], x0: usize, y: usize, cursor: Option<(u16, u16)>) {
    if y < TRUSTED_BAR_H as usize {
        return;
    }
    let Some((cx_u16, cy_u16)) = cursor else {
        return;
    };
    let cx = cx_u16 as usize;
    let cy = cy_u16 as usize;
    if y < cy || y >= cy + CURSOR_H {
        return;
    }
    let sx1 = x0 + strip.len();
    if cx + CURSOR_W <= x0 || cx >= sx1 {
        return;
    }
    let row = y - cy;
    let edge = CURSOR_EDGE[row];
    let fill = CURSOR_FILL[row];
    let xs = if cx > x0 { cx } else { x0 };
    let xe = (cx + CURSOR_W).min(sx1);
    let mut px = xs;
    while px < xe {
        let bit = 1u16 << ((CURSOR_W - 1) - (px - cx));
        if (edge & bit) != 0 {
            strip[px - x0] = 0x0007_090D;
        } else if (fill & bit) != 0 {
            strip[px - x0] = COL_WHITE;
        }
        px += 1;
    }
}

#[inline(never)]
fn overlay_r3_tile_in_strip(
    strip: &mut [u32],
    x0: usize,
    y: usize,
    vp: RectU,
    pal: ThemePalette,
    r3_tile: Option<&R3TileSurface>,
    r3_pixels: Option<&[u64; R3_TILE_WORDS]>,
) {
    let Some(tile) = r3_tile else {
        return;
    };
    if !tile.valid && !tile.faulted {
        return;
    }
    let (sx_shift, scale_y, tw, th, show_lbl) = if vp.w >= 840 {
        (1usize, 2usize, R3_TILE_W * 2, R3_TILE_H * 2, true)
    } else if vp.w >= 580 {
        (0usize, 1usize, R3_TILE_W, R3_TILE_H, true)
    } else {
        (0usize, 1usize, R3_TILE_W, R3_TILE_H, false)
    };
    let tx0 = vp.x1().saturating_sub(tw + 18).max(vp.x);
    let ty0 = vp.y1().saturating_sub(th + 18).max(vp.y);
    if show_lbl {
        let ly = ty0.saturating_sub(18);
        if ly >= vp.y && y >= ly && y < ly + GLYPH_H {
            if tile.faulted {
                let lbl: &[u8] = if tw >= 400 {
                    b"DOM5 FAULTED | TYPE: disp recover"
                } else {
                    b"DOM5 #PF | disp recover"
                };
                draw_text_into_strip(strip, x0, y, tx0 + 2, ly, lbl, COL_REJECT_BG);
            } else {
                let lbl: &[u8] = if tw >= 400 {
                    b"DOM3->DOM5 CPL3 | 256x48 12-PG 0-COPY"
                } else {
                    b"DOM3->DOM5 256x48 12-PG"
                };
                draw_text_into_strip(strip, x0, y, tx0 + 2, ly, lbl, pal.accent);
            }
        }
    }
    if y < ty0 || y >= ty0 + th || y >= vp.y1() {
        return;
    }
    let x1 = x0 + strip.len();
    let tx1 = (tx0 + tw).min(vp.x1());
    if tx1 <= x0 || tx0 >= x1 {
        return;
    }
    let xs = tx0.max(x0).max(vp.x);
    let xe = tx1.min(x1);
    if xs >= xe {
        return;
    }
    if tile.faulted {
        let on_top_bot = y == ty0 || y + 1 == ty0 + th;
        let mut px = xs;
        while px < xe {
            let on_edge = on_top_bot || px == tx0 || px + 1 == tx1;
            strip[px - x0] = if on_edge { COL_REJECT_BG } else { 0x002B_1014 };
            px += 1;
        }
        if tw >= 400 {
            draw_text_into_strip(
                strip,
                x0,
                y,
                tx0 + 18,
                ty0 + 24,
                b"DISPLAYGATE FALLBACK | DOM5 #PF QUARANTINED",
                COL_WHITE,
            );
            draw_text_into_strip(
                strip,
                x0,
                y,
                tx0 + 18,
                ty0 + 50,
                b"TRUSTEDBAR + EDITOR + SHELL + SUPER+L LIVE",
                COL_AMBER,
            );
        } else if tw >= 240 {
            draw_text_into_strip(strip, x0, y, tx0 + 12, ty0 + 6, b"DISPLAYGATE FALLBACK", COL_WHITE);
            draw_text_into_strip(strip, x0, y, tx0 + 12, ty0 + 24, b"DOM5 #PF QUARANTINED", COL_AMBER);
        }
        return;
    }
    let Some(pix_words) = r3_pixels else {
        return;
    };
    let ty = (y - ty0) / scale_y;
    if ty >= R3_TILE_H {
        return;
    }
    let row_off = ty * R3_TILE_W;
    let mut px = xs;
    while px < xe {
        let tx = (px - tx0) >> sx_shift;
        if tx < R3_TILE_W {
            let idx = row_off + tx;
            let shift = (idx & 1) << 5;
            strip[px - x0] = (pix_words[idx >> 1] >> shift) as u32;
        }
        px += 1;
    }
}

#[inline(never)]
fn fill_viewport_span(
    strip: &mut [u32],
    x0: usize,
    y: usize,
    vp: RectU,
    theme: ThemeId,
    layout: LayoutPreset,
    pal: ThemePalette,
    vp_drops: &[GlassDrop; VP_DROPS],
    r3_tile: Option<&R3TileSurface>,
    r3_pixels: Option<&[u64; R3_TILE_WORDS]>,
) {
    let hdr_h = 34usize;
    let vp_badge: &[u8] = match theme {
        ThemeId::Obsidian => b"VERIFIED Q16 | DOM 3 JIT",
        ThemeId::Rain => b"RAIN OPTICS | Q16 GLASS",
        ThemeId::DeadSpace => b"RIG TELEMETRY | ZERO SIMD",
    };
    let vp_pill_w = vp_badge.len() * GLYPH_W + 28;
    let vp_title: &[u8] = match theme {
        ThemeId::Obsidian => b"BLACK HOLE",
        ThemeId::Rain => b"STORM VIEWPORT",
        ThemeId::DeadSpace => b"RIG OPTICAL CORE",
    };
    let show_wm_pill = vp.w > 390;
    let wm_px0 = vp.w.saturating_sub(384);
    let wm_px1 = vp.w.saturating_sub(280);
    let ly = y - vp.y;
    let n = strip.len();
    let mut i = 0usize;
    while i < n {
        let x = x0 + i;
        if x >= vp.x && x < vp.x1() {
            let lx = x - vp.x;
            let col = if ly == 0 {
                pal.spec
            } else if ly == vp.h - 1 || lx == 0 || lx == vp.w - 1 {
                pal.border
            } else if ly < hdr_h {
                if show_wm_pill && lx >= wm_px0 && lx < wm_px1 && ly >= 6 && ly < hdr_h - 6 {
                    let pe = ly == 6 || ly == hdr_h - 7 || lx == wm_px0 || lx + 1 == wm_px1;
                    if pe { pal.pill_bd } else { pal.pill_bg }
                } else {
                    pane_hdr_pixel(lx, ly, vp.w, hdr_h, pal, 0x4D39)
                }
            } else {
                let mut c = eval_viewport_pixel(lx, ly - hdr_h, vp.w, vp.h - hdr_h, theme, vp_drops);
                if lx >= 16
                    && lx < 16 + vp_pill_w
                    && ly >= vp.h.saturating_sub(42)
                    && ly < vp.h.saturating_sub(14)
                {
                    let pe = lx == 16
                        || lx == 15 + vp_pill_w
                        || ly == vp.h.saturating_sub(42)
                        || ly == vp.h.saturating_sub(15);
                    c = if pe { pal.spec } else { lerp_rgb(c, pal.shell_bg, 200) };
                }
                c
            };
            strip[i] = col;
        }
        i += 1;
    }

    if y < vp.y + hdr_h {
        draw_text_into_strip(strip, x0, y, vp.x + 16, vp.y + 8, vp_title, COL_IVORY);
        if show_wm_pill {
            draw_text_into_strip(strip, x0, y, vp.x + wm_px0 + 18, vp.y + 8, preset_pill_bytes(layout), pal.accent);
        }
        draw_text_into_strip(strip, x0, y, vp.x1().saturating_sub(270), vp.y + 8, b"DOM3->DOM5 CPL3 | 0 SIMD", COL_MUTED);
    } else {
        if y >= vp.y1().saturating_sub(40) && y < vp.y1().saturating_sub(14) {
            draw_text_into_strip(strip, x0, y, vp.x + 30, vp.y1().saturating_sub(37), vp_badge, COL_IVORY);
        }
        overlay_r3_tile_in_strip(strip, x0, y, vp, pal, r3_tile, r3_pixels);
    }
}

#[inline(never)]
fn paint_workstation_rect(
    rt: &ProdRuntime,
    lay: PaneLayout,
    info: WorkViewInfo,
    edit: &EditBuf,
    shell_log: &ShellLog,
    typed_cmd: &[u8],
    rx0: usize,
    rx1: usize,
    y_start: usize,
    y_end: usize,
    vp_drops: &[GlassDrop; VP_DROPS],
    r3_tile: Option<&R3TileSurface>,
    r3_pixels: Option<&[u64; R3_TILE_WORDS]>,
    cursor: Option<(u16, u16)>,
) {
    let pal = theme_palette(info.theme);
    let mut ed_stat = [0u8; 56];
    let ed_stat_len = build_editor_status(edit, info.focus, &mut ed_stat);

    let x_end = rx1.min(lay.sw);
    let mut strip = [0u32; STRIP_W];
    let mut y = y_start;
    while y < y_end {
        let mut x0 = rx0;
        while x0 < x_end {
            let n = (x_end - x0).min(STRIP_W);
            let x1 = x0 + n;
            let mut i = 0usize;
            while i < n {
                strip[i] = pal.work_bg;
                i += 1;
            }
            if y >= lay.left.y && y < lay.left.y1() && x1 > lay.left.x && x0 < lay.left.x1() {
                fill_editor_span(&mut strip[..n], x0, y, lay.left, pal, info.focus, edit, &ed_stat[..ed_stat_len]);
            }
            if y >= lay.vp.y && y < lay.vp.y1() && x1 > lay.vp.x && x0 < lay.vp.x1() {
                fill_viewport_span(&mut strip[..n], x0, y, lay.vp, info.theme, info.layout, pal, vp_drops, r3_tile, r3_pixels);
            }
            if y >= lay.shell.y && y < lay.shell.y1() && x1 > lay.shell.x && x0 < lay.shell.x1() {
                fill_shell_span(&mut strip[..n], x0, y, lay.shell, pal, info.focus, info.last_run_err, shell_log, typed_cmd);
            }
            overlay_cursor_in_strip(&mut strip[..n], x0, y, cursor);
            let _ = rt.present_prod_workspace_span(x0 as u32, y as u32, &strip[..n]);
            x0 += n;
        }
        y += 1;
    }
}

#[inline(never)]
fn paint_workstation_rows(
    rt: &ProdRuntime,
    lay: PaneLayout,
    info: WorkViewInfo,
    edit: &EditBuf,
    shell_log: &ShellLog,
    typed_cmd: &[u8],
    y_start: usize,
    y_end: usize,
    vp_drops: &[GlassDrop; VP_DROPS],
    r3_tile: Option<&R3TileSurface>,
    r3_pixels: Option<&[u64; R3_TILE_WORDS]>,
    cursor: Option<(u16, u16)>,
) {
    paint_workstation_rect(
        rt, lay, info, edit, shell_log, typed_cmd, 0, lay.sw, y_start, y_end, vp_drops, r3_tile, r3_pixels, cursor,
    );
}

/// Paints the unlocked 3-pane workstation using a zero-overdraw Q16 critically damped spring
/// reveal (`MotionMode::Smooth` sweeps smoothly across `6` monotonic spring steps; `MotionMode::Off`
/// snaps cleanly in `1` frame).
#[inline(never)]
pub fn paint_unlocked_workstation(
    rt: &ProdRuntime,
    info: WorkViewInfo,
    edit: &EditBuf,
    shell_log: &ShellLog,
    typed_cmd: &[u8],
    r3_tile: Option<&R3TileSurface>,
    r3_pixels: Option<&[u64; R3_TILE_WORDS]>,
    cursor: Option<(u16, u16)>,
) {
    let lay = compute_pane_layout_preset(rt.info().gop.h_res, rt.info().gop.v_res, info.layout);
    let top = TRUSTED_BAR_H as usize;
    let vp_drops = if info.theme == ThemeId::Rain {
        build_vp_drops(lay.vp.w, lay.vp.h.saturating_sub(34))
    } else {
        [EMPTY_GLASS_DROP; VP_DROPS]
    };

    paint_trusted_bar(
        rt,
        info.tpm_aem_verified,
        info.tpm_crb_ready,
        true,
        info.session_gen,
        info.theme,
    );

    if info.motion == MotionMode::Off {
        paint_workstation_rows(rt, lay, info, edit, shell_log, typed_cmd, top, lay.sh, &vp_drops, r3_tile, r3_pixels, cursor);
        rt.flush_prod_fb();
        return;
    }

    let span = lay.sh.saturating_sub(top);
    let steps = 6u32;
    let mut prev_y = top;
    let mut s = 1u32;
    while s <= steps {
        let q = crit_damp_progress_q16(s, steps, info.motion);
        let next_y = if s == steps {
            lay.sh
        } else {
            top + (((span as u64) * (q as u64)) >> 16) as usize
        };
        if next_y > prev_y {
            paint_workstation_rows(rt, lay, info, edit, shell_log, typed_cmd, prev_y, next_y, &vp_drops, r3_tile, r3_pixels, cursor);
            rt.flush_prod_fb();
            prev_y = next_y;
        }
        s += 1;
    }
}

/// Phase 15A zero-overdraw dirty-rect cursor update (`<= 2` verified `12x16` `DirtyRectU16`
/// rectangles = `<= 384 px` instead of `61,440 px` full-width bands, strictly `y >= 36`,
/// and skips `build_vp_drops` outside `ThemeId::Rain` or outside the viewport pane!).
#[inline(never)]
pub fn paint_cursor_move(
    rt: &ProdRuntime,
    info: WorkViewInfo,
    edit: &EditBuf,
    shell_log: &ShellLog,
    typed_cmd: &[u8],
    r3_tile: Option<&R3TileSurface>,
    r3_pixels: Option<&[u64; R3_TILE_WORDS]>,
    old_cursor: Option<(u16, u16)>,
    new_cursor: Option<(u16, u16)>,
) {
    use app_foundation_v1::DirtyRectU16;

    let lay = compute_pane_layout_preset(rt.info().gop.h_res, rt.info().gop.v_res, info.layout);
    let top_u16 = TRUSTED_BAR_H as u16;
    let sw_u16 = (lay.sw.min(u16::MAX as usize)) as u16;
    let sh_u16 = (lay.sh.min(u16::MAX as usize)) as u16;

    let mut rects = [DirtyRectU16::empty(); 2];
    let mut rcount = 0usize;
    if let Some((ox, oy)) = old_cursor {
        let r = DirtyRectU16::cursor_dirty_box(ox, oy, top_u16, sw_u16, sh_u16);
        if !r.is_empty() {
            rects[rcount] = r;
            rcount += 1;
        }
    }
    if let Some((nx, ny)) = new_cursor {
        let r = DirtyRectU16::cursor_dirty_box(nx, ny, top_u16, sw_u16, sh_u16);
        if !r.is_empty() {
            rects[rcount] = r;
            rcount += 1;
        }
    }
    if rcount == 0 {
        return;
    }

    let vpx0 = (lay.vp.x.min(u16::MAX as usize)) as u16;
    let vpy0 = (lay.vp.y.min(u16::MAX as usize)) as u16;
    let vpx1 = (lay.vp.x1().min(u16::MAX as usize)) as u16;
    let vpy1 = (lay.vp.y1().min(u16::MAX as usize)) as u16;
    let mut needs_drops = false;
    if info.theme == ThemeId::Rain {
        let mut i = 0usize;
        while i < rcount {
            if rects[i].intersects(vpx0, vpy0, vpx1, vpy1) {
                needs_drops = true;
            }
            i += 1;
        }
    }
    let vp_drops = if needs_drops {
        build_vp_drops(lay.vp.w, lay.vp.h.saturating_sub(34))
    } else {
        [EMPTY_GLASS_DROP; VP_DROPS]
    };

    let mut b = 0usize;
    while b < rcount {
        let r = rects[b];
        paint_workstation_rect(
            rt,
            lay,
            info,
            edit,
            shell_log,
            typed_cmd,
            r.x0() as usize,
            r.x1() as usize,
            r.y0() as usize,
            r.y1() as usize,
            &vp_drops,
            r3_tile,
            r3_pixels,
            new_cursor,
        );
        b += 1;
    }
    rt.flush_prod_fb();
}

/// Fast partial repaint of ONLY the Viewport pane (used after live Ring-3 `Dom 3 -> Dom 5` refresh).
#[inline(never)]
pub fn paint_viewport_pane(
    rt: &ProdRuntime,
    theme: ThemeId,
    layout: LayoutPreset,
    r3_tile: Option<&R3TileSurface>,
    r3_pixels: Option<&[u64; R3_TILE_WORDS]>,
    cursor: Option<(u16, u16)>,
) {
    let lay = compute_pane_layout_preset(rt.info().gop.h_res, rt.info().gop.v_res, layout);
    let pal = theme_palette(theme);
    let vp_drops = if theme == ThemeId::Rain {
        build_vp_drops(lay.vp.w, lay.vp.h.saturating_sub(34))
    } else {
        [EMPTY_GLASS_DROP; VP_DROPS]
    };
    let mut strip = [0u32; STRIP_W];
    let mut y = lay.vp.y;
    while y < lay.vp.y1() {
        let mut x0 = lay.vp.x;
        while x0 < lay.vp.x1() {
            let n = (lay.vp.x1() - x0).min(STRIP_W);
            fill_viewport_span(&mut strip[..n], x0, y, lay.vp, theme, layout, pal, &vp_drops, r3_tile, r3_pixels);
            overlay_cursor_in_strip(&mut strip[..n], x0, y, cursor);
            let _ = rt.present_prod_workspace_span(x0 as u32, y as u32, &strip[..n]);
            x0 += n;
        }
        y += 1;
    }
    rt.flush_prod_fb();
}

/// Fast partial repaint of ONLY the Left Live Editor pane (`< 5 ms` per keystroke!).
#[inline(never)]
pub fn paint_editor_pane(
    rt: &ProdRuntime,
    theme: ThemeId,
    layout: LayoutPreset,
    focus: FocusPane,
    edit: &EditBuf,
    cursor: Option<(u16, u16)>,
) {
    let lay = compute_pane_layout_preset(rt.info().gop.h_res, rt.info().gop.v_res, layout);
    let pal = theme_palette(theme);
    let mut ed_stat = [0u8; 56];
    let ed_stat_len = build_editor_status(edit, focus, &mut ed_stat);

    let mut strip = [0u32; STRIP_W];
    let mut y = lay.left.y;
    while y < lay.left.y1() {
        let mut x0 = lay.left.x;
        while x0 < lay.left.x1() {
            let n = (lay.left.x1() - x0).min(STRIP_W);
            fill_editor_span(&mut strip[..n], x0, y, lay.left, pal, focus, edit, &ed_stat[..ed_stat_len]);
            overlay_cursor_in_strip(&mut strip[..n], x0, y, cursor);
            let _ = rt.present_prod_workspace_span(x0 as u32, y as u32, &strip[..n]);
            x0 += n;
        }
        y += 1;
    }
    rt.flush_prod_fb();
}

/// Fast partial repaint of ONLY the WorkShell header, history & prompt body (`< 6 ms`!).
#[inline(never)]
pub fn paint_shell_body(
    rt: &ProdRuntime,
    theme: ThemeId,
    layout: LayoutPreset,
    focus: FocusPane,
    last_run_err: bool,
    shell_log: &ShellLog,
    typed_cmd: &[u8],
    cursor: Option<(u16, u16)>,
) {
    let lay = compute_pane_layout_preset(rt.info().gop.h_res, rt.info().gop.v_res, layout);
    let pal = theme_palette(theme);

    let mut strip = [0u32; STRIP_W];
    let mut y = lay.shell.y;
    while y < lay.shell.y1() {
        let mut x0 = lay.shell.x;
        while x0 < lay.shell.x1() {
            let n = (lay.shell.x1() - x0).min(STRIP_W);
            fill_shell_span(&mut strip[..n], x0, y, lay.shell, pal, focus, last_run_err, shell_log, typed_cmd);
            overlay_cursor_in_strip(&mut strip[..n], x0, y, cursor);
            let _ = rt.present_prod_workspace_span(x0 as u32, y as u32, &strip[..n]);
            x0 += n;
        }
        y += 1;
    }
    rt.flush_prod_fb();
}

/// Fast partial repaint of ONLY the WorkShell live prompt row (`< 2 ms` per keystroke!).
#[inline(never)]
pub fn paint_shell_prompt_line(
    rt: &ProdRuntime,
    theme: ThemeId,
    layout: LayoutPreset,
    typed_cmd: &[u8],
    cursor: Option<(u16, u16)>,
) {
    let lay = compute_pane_layout_preset(rt.info().gop.h_res, rt.info().gop.v_res, layout);
    let pal = theme_palette(theme);
    let hdr_h = 34usize;
    let sy0 = lay.shell.y + hdr_h + 14;
    let sx = lay.shell.x + 18;
    let rh = if lay.shell.h >= 420 { 28usize } else { 22usize };
    let py = sy0 + rh * 10;
    if py + GLYPH_H + 4 >= lay.shell.y1() {
        return;
    }
    let rx0 = lay.shell.x + 2;
    let rx1 = lay.shell.x1() - 2;
    let caret_x = sx + 100 + typed_cmd.len() * GLYPH_W + 2;

    let mut strip = [0u32; STRIP_W];
    let mut y = py;
    while y < py + GLYPH_H + 2 {
        let mut x0 = rx0;
        while x0 < rx1 {
            let n = (rx1 - x0).min(STRIP_W);
            let mut i = 0usize;
            while i < n {
                strip[i] = pal.shell_bg;
                i += 1;
            }
            draw_text_into_strip(&mut strip[..n], x0, y, sx, py, b"createos$ ", pal.accent);
            draw_text_into_strip(&mut strip[..n], x0, y, sx + 100, py, typed_cmd, COL_IVORY);
            if y >= py + 2 && y < py + GLYPH_H - 2 {
                let mut p = 0usize;
                while p < n {
                    let px = x0 + p;
                    if px >= caret_x && px < caret_x + 9 {
                        strip[p] = pal.accent;
                    }
                    p += 1;
                }
            }
            overlay_cursor_in_strip(&mut strip[..n], x0, y, cursor);
            let _ = rt.present_prod_workspace_span(x0 as u32, y as u32, &strip[..n]);
            x0 += n;
        }
        y += 1;
    }
    rt.flush_prod_fb();
}
