//! CreateOS Barebones Surface Compositor (`#![forbid(unsafe_code)]`).
//!
//! Single restrained matte dark surface (`#0A0D12`), fast typewriter boot terminal
//! (`Welcome to CreateOS` -> cursor blink -> `password: `), and stripped-down
//! 3-pane barebones workspace (editor, live Ring-3 output surface, terminal).
//! Zero decorative rain, zero Black Hole/planet art, zero multi-theme clutter,
//! zero self-narrating kernel jargon, 1-frame instant redraw.
//!
//! Renders strictly through Layer-1 HAL's clipped span presenters:
//!   - `rt.present_prod_bar_span` (`y < 36`, hardware-walled Layer-0 strip)
//!   - `rt.present_prod_workspace_span` (`y >= 36`, clipped below `y = 36`)
//!
//! Zero `unsafe`, zero floats, zero SIMD, zero heap allocation, stack frames <= 2,048 B.
#![forbid(unsafe_code)]

use kernel_hal::types::ProdRuntime;
use prod_display_v2::{DisplayRect, TRUSTED_BAR_H};
use session_v2::{compute_wm_layout, LayoutPreset};

use crate::edit_buf_v2::EditBuf;
use crate::glyphs_v2::{blend4, glyph_alpha4, GLYPH_H, GLYPH_W};
use crate::r3_disp_v2::{R3TileSurface, R3_TILE_H, R3_TILE_W, R3_TILE_WORDS};

const STRIP_W: usize = 256;
pub const CURSOR_W: usize = 12;
pub const CURSOR_H: usize = 16;

// Clean barebones boot terminal anchors (`y >= 36`, generous editorial margin).
pub const LOCK_TX: usize = 72;
pub const LOCK_WELCOME_Y: usize = 96;
pub const LOCK_PROMPT_Y: usize = 136;
pub const LOCK_STATUS_Y: usize = 172;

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

// Core matte dark palette (single consistent surface across top strip, boot terminal, and workspace).
pub const COL_LOCK_BG: u32 = 0x000A_0D12;
pub const COL_BADGE_AMBER: u32 = 0x00D8_962E;
pub const COL_BADGE_EMERALD: u32 = 0x0022_C58B;
pub const COL_REJECT_BG: u32 = 0x00D8_4A4A;

pub const COL_IVORY: u32 = 0x00EB_E7DE;
pub const COL_MUTED: u32 = 0x008F_8A82;
pub const COL_DIM: u32 = 0x0062_5E58;
pub const COL_AMBER: u32 = 0x00D8_9E60;
pub const COL_COPPER: u32 = 0x00C8_8A52;
pub const COL_SAGE: u32 = 0x008C_B27E;
pub const COL_WHITE: u32 = 0x00F6_F3EC;

#[derive(Copy, Clone)]
pub struct StudioPalette {
    pub work_bg: u32,
    pub pane_bg: u32,
    pub shell_bg: u32,
    pub hdr_bg: u32,
    pub border: u32,
    pub spec: u32,
    pub accent: u32,
    pub accent_alt: u32,
    pub status_bg: u32,
    pub gutter_line: u32,
    pub active_row: u32,
}

pub const STUDIO_PAL: StudioPalette = StudioPalette {
    work_bg: COL_LOCK_BG,
    pane_bg: 0x000F_131A,
    shell_bg: 0x000D_1016,
    hdr_bg: 0x0013_1820,
    border: 0x0022_2935,
    spec: 0x0032_3B4A,
    accent: COL_AMBER,
    accent_alt: COL_COPPER,
    status_bg: 0x0011_151C,
    gutter_line: 0x001C_222C,
    active_row: 0x0016_1C26,
};

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum LockBanner {
    Ready,
    Unlocking,
    WrongPass(u8),
    RelockedSuperL,
    SealedHalt,
}

#[derive(Copy, Clone)]
pub struct LockViewInfo {
    pub tpm_aem_verified: bool,
    pub pass_len: u8,
    pub banner: LockBanner,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum FocusPane {
    WorkShell,
    Editor,
}

#[derive(Copy, Clone)]
pub struct WorkViewInfo {
    pub layout: LayoutPreset,
    pub focus: FocusPane,
    pub last_run_err: bool,
    pub tpm_aem_verified: bool,
}

// Fixed-capacity scrollable terminal line buffer (`9` lines x `56` chars, zero heap!).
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
        let pfx = b"createos> ";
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
    pub fn seed_welcome(&mut self) {
        self.clear();
        self.push(COL_IVORY, b"CreateOS ready.");
        self.push(COL_MUTED, b"Tab switches editor and terminal. Ctrl+R runs.");
        self.push(COL_DIM, b"Commands: run, save, load, ls, layout, status, lock");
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
// 1. Seamless Layer-0 Hardware-Protected Strip (`y = 0..36`) + Boot Oracles
// ===========================================================================

/// Seamless top 36 px hardware-walled strip: matches matte `#0A0D12` background with ONLY
/// one quiet `12x12` hardware status dot in the top-left corner (`amber` pre-AEM, `emerald` AEM).
#[inline(never)]
pub fn paint_trusted_bar(rt: &ProdRuntime, tpm_aem_verified: bool) {
    let sw = rt.info().gop.h_res as usize;
    let badge = if tpm_aem_verified {
        COL_BADGE_EMERALD
    } else {
        COL_BADGE_AMBER
    };
    let _ = fill_bar_with_badge(rt, sw, COL_LOCK_BG, COL_LOCK_BG, badge);
    rt.flush_prod_fb();
}

/// Shared safe Layer-2 36 px `TrustedBar` solid + 12x12 badge painter.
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

/// Shared safe Layer-2 workspace solid-rectangle fill via `present_prod_workspace_span`.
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

/// Boot-time heartbeat mark (Oracles #22-#25).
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

/// Boot-time `Super+L` self-test lock surface (preserves Oracles #22-#25 pixel anchors unchanged).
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

/// Validates TrustedBar exclusion via Verus `noninterference_lock::admit_ring3_rect` and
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

/// Paints the 62-cell checksummed optical telemetry barcode using Verus `hw_seal_v2`.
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
// 2. Barebones Fast Typewriter Boot Terminal (`Welcome to CreateOS`)
// ===========================================================================

const WELCOME_LINE: &[u8] = b"Welcome to CreateOS";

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

#[inline(never)]
fn paint_welcome_line_prefix(rt: &ProdRuntime, chars_shown: usize, cursor_on: bool) {
    let sw = rt.info().gop.h_res as usize;
    let rx0 = LOCK_TX;
    let rx1 = (LOCK_TX + (WELCOME_LINE.len() + 2) * GLYPH_W + 4).min(sw);
    if rx1 <= rx0 {
        return;
    }
    let n = (rx1 - rx0).min(STRIP_W);
    let caret_x = LOCK_TX + chars_shown * GLYPH_W + 2;
    let mut strip = [COL_LOCK_BG; STRIP_W];
    let mut y = LOCK_WELCOME_Y;
    while y < LOCK_WELCOME_Y + GLYPH_H {
        let mut i = 0usize;
        while i < n {
            strip[i] = COL_LOCK_BG;
            i += 1;
        }
        if chars_shown > 0 {
            let show = chars_shown.min(WELCOME_LINE.len());
            draw_text_into_strip(&mut strip[..n], rx0, y, LOCK_TX, LOCK_WELCOME_Y, &WELCOME_LINE[..show], COL_IVORY);
        }
        if cursor_on && y >= LOCK_WELCOME_Y + 1 && y < LOCK_WELCOME_Y + GLYPH_H - 1 {
            let mut p = 0usize;
            while p < n {
                let px = rx0 + p;
                if px >= caret_x && px < caret_x + 9 {
                    strip[p] = COL_IVORY;
                }
                p += 1;
            }
        }
        let _ = rt.present_prod_workspace_span(rx0 as u32, y as u32, &strip[..n]);
        y += 1;
    }
    rt.flush_prod_fb();
}

/// First-boot terminal entry: types `Welcome to CreateOS` quickly one character at a time
/// (~28 ms/char, ~52 ms/space on bare metal; instant on hypervisor), blinks the cursor twice,
/// and reveals the bare `password: ` prompt underneath.
#[inline(never)]
pub fn paint_lock_welcome_typewriter(rt: &ProdRuntime, info: LockViewInfo) {
    let g = rt.info().gop;
    paint_trusted_bar(rt, info.tpm_aem_verified);
    let _ = fill_ws_rect(
        rt,
        DisplayRect { x: 0, y: TRUSTED_BAR_H, w: g.h_res, h: g.v_res - TRUSTED_BAR_H },
        COL_LOCK_BG,
    );
    rt.flush_prod_fb();

    if rt.info().features.is_hypervisor {
        paint_welcome_line_prefix(rt, WELCOME_LINE.len(), false);
        paint_lock_prompt(rt, info);
        return;
    }

    paint_welcome_line_prefix(rt, 0, true);
    wait_ms_bare_metal(rt, 100);

    let mut i = 0usize;
    while i < WELCOME_LINE.len() {
        let ch = WELCOME_LINE[i];
        i += 1;
        paint_welcome_line_prefix(rt, i, true);
        let delay_ms = if ch == b' ' { 52 } else { 28 };
        wait_ms_bare_metal(rt, delay_ms);
    }

    // Two crisp cursor blinks at the end of `Welcome to CreateOS` before showing `password: `.
    wait_ms_bare_metal(rt, 160);
    paint_welcome_line_prefix(rt, WELCOME_LINE.len(), false);
    wait_ms_bare_metal(rt, 180);
    paint_welcome_line_prefix(rt, WELCOME_LINE.len(), true);
    wait_ms_bare_metal(rt, 200);
    paint_welcome_line_prefix(rt, WELCOME_LINE.len(), false);

    paint_lock_prompt(rt, info);
}

/// Instant full-screen lock redraw (used after `Super+L` hardware wipe and `SealedHalt`).
#[inline(never)]
pub fn paint_lock_screen(rt: &ProdRuntime, info: LockViewInfo) {
    let g = rt.info().gop;
    paint_trusted_bar(rt, info.tpm_aem_verified);
    let _ = fill_ws_rect(
        rt,
        DisplayRect { x: 0, y: TRUSTED_BAR_H, w: g.h_res, h: g.v_res - TRUSTED_BAR_H },
        COL_LOCK_BG,
    );
    paint_welcome_line_prefix(rt, WELCOME_LINE.len(), false);
    paint_lock_prompt(rt, info);
}

/// Fast partial repaint of ONLY the `password: ` prompt row and optional single status line (`< 1 ms`).
#[inline(never)]
pub fn paint_lock_prompt(rt: &ProdRuntime, info: LockViewInfo) {
    let sw = rt.info().gop.h_res as usize;
    let sh = rt.info().gop.v_res as usize;
    let y0 = LOCK_PROMPT_Y.saturating_sub(2);
    let y1 = (LOCK_STATUS_Y + GLYPH_H + 8).min(sh);
    if y0 < TRUSTED_BAR_H as usize || y1 <= y0 {
        return;
    }

    let prompt_lbl = b"password: ";
    let dots_x0 = LOCK_TX + prompt_lbl.len() * GLYPH_W; // 72 + 100 = 172
    let dots = (info.pass_len as usize).min(32);
    let caret_x = dots_x0 + dots * 12 + 2;
    let show_caret = !matches!(info.banner, LockBanner::SealedHalt | LockBanner::Unlocking);

    let mut err_buf = [0u8; 48];
    let (status_txt, status_fg, show_err_bar): (&[u8], u32, bool) = match info.banner {
        LockBanner::Ready => (b"", COL_DIM, false),
        LockBanner::Unlocking => (b"unlocking...", COL_MUTED, false),
        LockBanner::WrongPass(fails) => {
            let n = build_pill_u64(b"incorrect (", fails as u64, b"/5)", &mut err_buf);
            (&err_buf[..n], COL_REJECT_BG, true)
        }
        LockBanner::RelockedSuperL => (b"locked", COL_DIM, false),
        LockBanner::SealedHalt => (b"locked (too many attempts)", COL_REJECT_BG, true),
    };

    let rx0 = 52usize;
    let rx1 = (LOCK_TX + 560).min(sw);
    let mut strip = [COL_LOCK_BG; STRIP_W];
    let mut y = y0;
    while y < y1 {
        let mut x0 = rx0;
        while x0 < rx1 {
            let n = (rx1 - x0).min(STRIP_W);
            let mut i = 0usize;
            while i < n {
                strip[i] = COL_LOCK_BG;
                i += 1;
            }

            if y >= LOCK_PROMPT_Y && y < LOCK_PROMPT_Y + GLYPH_H {
                draw_text_into_strip(&mut strip[..n], x0, y, LOCK_TX, LOCK_PROMPT_Y, prompt_lbl, COL_MUTED);
                if y >= LOCK_PROMPT_Y + 6 && y < LOCK_PROMPT_Y + 12 {
                    let dy = (y as i32) - (LOCK_PROMPT_Y as i32 + 9);
                    let mut d = 0usize;
                    while d < dots {
                        let bx = dots_x0 + d * 12 + 4;
                        let mut p = 0usize;
                        while p < n {
                            let dx = (x0 + p) as i32 - (bx as i32);
                            if dx * dx + dy * dy <= 9 {
                                strip[p] = COL_AMBER;
                            }
                            p += 1;
                        }
                        d += 1;
                    }
                }
                if show_caret && y >= LOCK_PROMPT_Y + 1 && y < LOCK_PROMPT_Y + GLYPH_H - 1 {
                    let mut p = 0usize;
                    while p < n {
                        let px = x0 + p;
                        if px >= caret_x && px < caret_x + 9 {
                            strip[p] = COL_IVORY;
                        }
                        p += 1;
                    }
                }
            }

            if !status_txt.is_empty() && y >= LOCK_STATUS_Y && y < LOCK_STATUS_Y + GLYPH_H {
                if show_err_bar && y >= LOCK_STATUS_Y + 2 && y < LOCK_STATUS_Y + GLYPH_H - 2 {
                    let mut p = 0usize;
                    while p < n {
                        let px = x0 + p;
                        if px >= 60 && px < 64 {
                            strip[p] = COL_REJECT_BG;
                        }
                        p += 1;
                    }
                }
                draw_text_into_strip(&mut strip[..n], x0, y, LOCK_TX, LOCK_STATUS_Y, status_txt, status_fg);
            }

            let _ = rt.present_prod_workspace_span(x0 as u32, y as u32, &strip[..n]);
            x0 += n;
        }
        y += 1;
    }
    rt.flush_prod_fb();
}

// ===========================================================================
// 3. Barebones 3-Pane Workspace (1-Frame Instant Redraw, Single Matte Palette)
// ===========================================================================

fn line_color_for_code(line: &[u8]) -> u32 {
    let mut s = line;
    while !s.is_empty() && (s[0] == b' ' || s[0] == b'\t') {
        s = &s[1..];
    }
    if s.len() >= 2 && s[0] == b'/' && s[1] == b'/' {
        return COL_DIM;
    }
    if s.starts_with(b"const ") || s.starts_with(b"beat ") || s == b"}" {
        return STUDIO_PAL.accent;
    }
    if s.starts_with(b"out ") || s.starts_with(b"out=") {
        return STUDIO_PAL.accent_alt;
    }
    if s.starts_with(b"hp = max") || s.starts_with(b"hp = min") {
        return COL_SAGE;
    }
    COL_IVORY
}

fn build_editor_status(edit: &EditBuf, focus: FocusPane, out: &mut [u8; 56]) -> usize {
    let mut k = 0usize;
    let pfx = b"Ln ";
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
    let mid = b"  Col ";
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
        b"  |  Tab: terminal  |  Ctrl+R: run"
    } else {
        b"  |  Tab: editor  |  Ctrl+R: run"
    };
    i = 0;
    while i < sfx.len() && k < 56 {
        out[k] = sfx[i];
        k += 1;
        i += 1;
    }
    k
}

fn layout_label_bytes(p: LayoutPreset) -> &'static [u8] {
    match p {
        LayoutPreset::Balanced => b"balanced",
        LayoutPreset::WideEditor => b"wide ed",
        LayoutPreset::WideViewport => b"wide out",
    }
}

#[inline(never)]
fn fill_editor_span(
    strip: &mut [u32],
    x0: usize,
    y: usize,
    left: RectU,
    focus: FocusPane,
    edit: &EditBuf,
    ed_stat: &[u8],
) {
    let pal = STUDIO_PAL;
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
            let col = if ly == 0 || (focus == FocusPane::Editor && ly == 1) {
                ed_bd
            } else if ly == left.h - 1 || lx == 0 || lx == left.w - 1 {
                ed_bd
            } else if ly < hdr_h {
                if ly == hdr_h - 1 { pal.border } else { pal.hdr_bg }
            } else if ly >= left.h.saturating_sub(28) {
                if ly == left.h.saturating_sub(28) { pal.border } else { pal.status_bg }
            } else if lx == 46 {
                pal.gutter_line
            } else if ly >= hdr_h + 12 && ly < left.h.saturating_sub(32) {
                let lidx = (ly - (hdr_h + 12)) / row_h;
                if edit.err_line() != 0 && lidx + 1 == edit.err_line() {
                    0x0030_1416
                } else if focus == FocusPane::Editor && lidx == edit.cur_line() {
                    pal.active_row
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
        draw_text_into_strip(strip, x0, y, left.x + 18, left.y + 8, &tbuf[..tn], COL_IVORY);
        if left.w > run_pill_w + 20 {
            draw_text_into_strip(
                strip,
                x0,
                y,
                left.x1().saturating_sub(run_pill_w - 4),
                left.y + 8,
                b"Ctrl+R run",
                if focus == FocusPane::Editor { pal.accent } else { COL_MUTED },
            );
        }
    } else if y >= left.y1().saturating_sub(26) {
        draw_text_into_strip(
            strip,
            x0,
            y,
            left.x + 16,
            left.y1().saturating_sub(22),
            ed_stat,
            COL_MUTED,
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
                line_color_for_code(code)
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
    focus: FocusPane,
    last_run_err: bool,
    shell_log: &ShellLog,
    typed_cmd: &[u8],
) {
    let pal = STUDIO_PAL;
    let hdr_h = 34usize;
    let ly = y - shell.y;
    let sh_bd = if focus == FocusPane::WorkShell { pal.accent } else { pal.border };
    let n = strip.len();

    let mut i = 0usize;
    while i < n {
        let x = x0 + i;
        if x >= shell.x && x < shell.x1() {
            let lx = x - shell.x;
            let col = if ly == 0 || (focus == FocusPane::WorkShell && ly == 1) {
                sh_bd
            } else if ly == shell.h - 1 || lx == 0 || lx == shell.w - 1 {
                sh_bd
            } else if ly < hdr_h {
                if ly == hdr_h - 1 { pal.border } else { pal.hdr_bg }
            } else {
                pal.shell_bg
            };
            strip[i] = col;
        }
        i += 1;
    }

    if y < shell.y + hdr_h {
        draw_text_into_strip(strip, x0, y, shell.x + 16, shell.y + 8, b"terminal", COL_IVORY);
        let st_txt: &[u8] = if last_run_err { b"err" } else { b"ok" };
        let st_fg = if last_run_err { COL_REJECT_BG } else { COL_SAGE };
        draw_text_into_strip(strip, x0, y, shell.x1().saturating_sub(48), shell.y + 8, st_txt, st_fg);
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
                if txt.starts_with(b"createos> ") {
                    draw_text_into_strip(strip, x0, y, sx, row_y, b"createos> ", pal.accent);
                    draw_text_into_strip(strip, x0, y, sx + 100, row_y, &txt[10..], COL_IVORY);
                } else {
                    draw_text_into_strip(strip, x0, y, sx, row_y, txt, sl.color);
                }
            }
            li += 1;
        }
        let py = sy0 + rh * 10;
        if y >= py && y < py + GLYPH_H {
            draw_text_into_strip(strip, x0, y, sx, py, b"createos> ", pal.accent);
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
    r3_tile: Option<&R3TileSurface>,
    r3_pixels: Option<&[u64; R3_TILE_WORDS]>,
) {
    let Some(tile) = r3_tile else {
        return;
    };
    if !tile.valid && !tile.faulted {
        return;
    }
    let hdr_h = 34usize;
    let body_y0 = vp.y + hdr_h;
    let body_h = vp.h.saturating_sub(hdr_h);
    let (sx_shift, scale_y, tw, th) = if vp.w >= 580 && body_h >= 160 {
        (1usize, 2usize, R3_TILE_W * 2, R3_TILE_H * 2)
    } else {
        (0usize, 1usize, R3_TILE_W, R3_TILE_H)
    };
    let tx0 = vp.x + vp.w.saturating_sub(tw) / 2;
    let ty0 = body_y0 + body_h.saturating_sub(th) / 2;

    // Quiet caption directly above the centered live output tile.
    let cap_y = ty0.saturating_sub(26);
    if cap_y >= body_y0 + 4 && y >= cap_y && y < cap_y + GLYPH_H {
        if tile.faulted {
            draw_text_into_strip(strip, x0, y, tx0, cap_y, b"output paused - run: disp recover", COL_REJECT_BG);
        } else {
            draw_text_into_strip(strip, x0, y, tx0, cap_y, b"live output", COL_DIM);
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
            strip[px - x0] = if on_edge { COL_REJECT_BG } else { 0x0024_1114 };
            px += 1;
        }
        draw_text_into_strip(strip, x0, y, tx0 + 16, ty0 + 18, b"display process paused", COL_IVORY);
        if th >= 80 {
            draw_text_into_strip(strip, x0, y, tx0 + 16, ty0 + 44, b"type: disp recover", COL_AMBER);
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
    layout: LayoutPreset,
    r3_tile: Option<&R3TileSurface>,
    r3_pixels: Option<&[u64; R3_TILE_WORDS]>,
) {
    let pal = STUDIO_PAL;
    let hdr_h = 34usize;
    let show_wm_lbl = vp.w > 390;
    let wm_px0 = vp.w.saturating_sub(384);
    let ly = y - vp.y;
    let n = strip.len();

    let mut i = 0usize;
    while i < n {
        let x = x0 + i;
        if x >= vp.x && x < vp.x1() {
            let lx = x - vp.x;
            let col = if ly == 0 || ly == vp.h - 1 || lx == 0 || lx == vp.w - 1 {
                pal.border
            } else if ly < hdr_h {
                if ly == hdr_h - 1 { pal.border } else { pal.hdr_bg }
            } else {
                pal.shell_bg
            };
            strip[i] = col;
        }
        i += 1;
    }

    if y < vp.y + hdr_h {
        draw_text_into_strip(strip, x0, y, vp.x + 16, vp.y + 8, b"output", COL_IVORY);
        if show_wm_lbl {
            draw_text_into_strip(strip, x0, y, vp.x + wm_px0 + 10, vp.y + 8, layout_label_bytes(layout), COL_MUTED);
        }
    } else {
        overlay_r3_tile_in_strip(strip, x0, y, vp, r3_tile, r3_pixels);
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
    r3_tile: Option<&R3TileSurface>,
    r3_pixels: Option<&[u64; R3_TILE_WORDS]>,
    cursor: Option<(u16, u16)>,
) {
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
                strip[i] = STUDIO_PAL.work_bg;
                i += 1;
            }
            if y >= lay.left.y && y < lay.left.y1() && x1 > lay.left.x && x0 < lay.left.x1() {
                fill_editor_span(&mut strip[..n], x0, y, lay.left, info.focus, edit, &ed_stat[..ed_stat_len]);
            }
            if y >= lay.vp.y && y < lay.vp.y1() && x1 > lay.vp.x && x0 < lay.vp.x1() {
                fill_viewport_span(&mut strip[..n], x0, y, lay.vp, info.layout, r3_tile, r3_pixels);
            }
            if y >= lay.shell.y && y < lay.shell.y1() && x1 > lay.shell.x && x0 < lay.shell.x1() {
                fill_shell_span(&mut strip[..n], x0, y, lay.shell, info.focus, info.last_run_err, shell_log, typed_cmd);
            }
            overlay_cursor_in_strip(&mut strip[..n], x0, y, cursor);
            let _ = rt.present_prod_workspace_span(x0 as u32, y as u32, &strip[..n]);
            x0 += n;
        }
        y += 1;
    }
}

/// Paints the unlocked barebones 3-pane workspace in 1 instant frame.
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

    paint_trusted_bar(rt, info.tpm_aem_verified);
    paint_workstation_rect(
        rt,
        lay,
        info,
        edit,
        shell_log,
        typed_cmd,
        0,
        lay.sw,
        top,
        lay.sh,
        r3_tile,
        r3_pixels,
        cursor,
    );
    rt.flush_prod_fb();
}

/// Zero-overdraw dirty-rect cursor update (`<= 2` verified `12x16` `DirtyRectU16` rectangles).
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
            r3_tile,
            r3_pixels,
            new_cursor,
        );
        b += 1;
    }
    rt.flush_prod_fb();
}

/// Fast partial repaint of ONLY the output pane.
#[inline(never)]
pub fn paint_viewport_pane(
    rt: &ProdRuntime,
    layout: LayoutPreset,
    r3_tile: Option<&R3TileSurface>,
    r3_pixels: Option<&[u64; R3_TILE_WORDS]>,
    cursor: Option<(u16, u16)>,
) {
    let lay = compute_pane_layout_preset(rt.info().gop.h_res, rt.info().gop.v_res, layout);
    let mut strip = [0u32; STRIP_W];
    let mut y = lay.vp.y;
    while y < lay.vp.y1() {
        let mut x0 = lay.vp.x;
        while x0 < lay.vp.x1() {
            let n = (lay.vp.x1() - x0).min(STRIP_W);
            fill_viewport_span(&mut strip[..n], x0, y, lay.vp, layout, r3_tile, r3_pixels);
            overlay_cursor_in_strip(&mut strip[..n], x0, y, cursor);
            let _ = rt.present_prod_workspace_span(x0 as u32, y as u32, &strip[..n]);
            x0 += n;
        }
        y += 1;
    }
    rt.flush_prod_fb();
}

/// Fast partial repaint of ONLY the left editor pane.
#[inline(never)]
pub fn paint_editor_pane(
    rt: &ProdRuntime,
    layout: LayoutPreset,
    focus: FocusPane,
    edit: &EditBuf,
    cursor: Option<(u16, u16)>,
) {
    let lay = compute_pane_layout_preset(rt.info().gop.h_res, rt.info().gop.v_res, layout);
    let mut ed_stat = [0u8; 56];
    let ed_stat_len = build_editor_status(edit, focus, &mut ed_stat);

    let mut strip = [0u32; STRIP_W];
    let mut y = lay.left.y;
    while y < lay.left.y1() {
        let mut x0 = lay.left.x;
        while x0 < lay.left.x1() {
            let n = (lay.left.x1() - x0).min(STRIP_W);
            fill_editor_span(&mut strip[..n], x0, y, lay.left, focus, edit, &ed_stat[..ed_stat_len]);
            overlay_cursor_in_strip(&mut strip[..n], x0, y, cursor);
            let _ = rt.present_prod_workspace_span(x0 as u32, y as u32, &strip[..n]);
            x0 += n;
        }
        y += 1;
    }
    rt.flush_prod_fb();
}

/// Fast partial repaint of ONLY the terminal pane.
#[inline(never)]
pub fn paint_shell_body(
    rt: &ProdRuntime,
    layout: LayoutPreset,
    focus: FocusPane,
    last_run_err: bool,
    shell_log: &ShellLog,
    typed_cmd: &[u8],
    cursor: Option<(u16, u16)>,
) {
    let lay = compute_pane_layout_preset(rt.info().gop.h_res, rt.info().gop.v_res, layout);

    let mut strip = [0u32; STRIP_W];
    let mut y = lay.shell.y;
    while y < lay.shell.y1() {
        let mut x0 = lay.shell.x;
        while x0 < lay.shell.x1() {
            let n = (lay.shell.x1() - x0).min(STRIP_W);
            fill_shell_span(&mut strip[..n], x0, y, lay.shell, focus, last_run_err, shell_log, typed_cmd);
            overlay_cursor_in_strip(&mut strip[..n], x0, y, cursor);
            let _ = rt.present_prod_workspace_span(x0 as u32, y as u32, &strip[..n]);
            x0 += n;
        }
        y += 1;
    }
    rt.flush_prod_fb();
}

/// Fast partial repaint of ONLY the terminal live prompt row.
#[inline(never)]
pub fn paint_shell_prompt_line(
    rt: &ProdRuntime,
    layout: LayoutPreset,
    typed_cmd: &[u8],
    cursor: Option<(u16, u16)>,
) {
    let lay = compute_pane_layout_preset(rt.info().gop.h_res, rt.info().gop.v_res, layout);
    let pal = STUDIO_PAL;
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
            draw_text_into_strip(&mut strip[..n], x0, y, sx, py, b"createos> ", pal.accent);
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
