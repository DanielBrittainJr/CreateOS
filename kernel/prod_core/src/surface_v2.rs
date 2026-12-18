//! CreateOS Phase 19A Ring-0 `DisplayGate` + Ring-3 `Dom 7 (Workspace Compositor)` Driver
//! (`#![forbid(unsafe_code)]`).
//!
//! Security boundary:
//!   - ALL 3-pane unlocked workspace rendering (editor, syntax highlighting, live Ring-3 output
//!     pane, terminal log & prompt, live `HH:MM:SS` wall clock, and `12x16` PS/2 arrow cursor)
//!     executes strictly in **unprivileged Ring-3 (`Dom 7`, `CPL=3, CS=0x33`)** inside its own
//!     disjoint `512 KiB` slice of the `8 MiB` physical RAM arena (`P=0` in VT-d)!
//!   - `Dom 7` runs simultaneously resident alongside `Dom 2 (LockArt)` with ZERO eviction,
//!     ZERO GOP MMIO, ZERO keyboard/HID, ZERO secrets, ZERO NVMe, ZERO TPM!
//!   - Ring-0 `DisplayGate` (this module) owns ONLY:
//!       1. The `36 px` Layer-0 `TrustedBar` (`y < 36`) + boot heartbeat / optical telemetry
//!       2. The thin band-snapshot writer & clipped `y >= 36` blitter for `Dom 7`
//!       3. Fail-closed fault quarantine (`#PF`/`#GP`/`#UD`/timeout -> scrub `Dom 7` + matte fallback).
#![forbid(unsafe_code)]

use kernel_hal::cpu::{log_dec, log_hex, log_str};
use kernel_hal::prod_kpti::ProdDomainRegs;
use kernel_hal::types::ProdRuntime;
use kernel_hal::KCell;
use prod_display_v2::{rgb_to_hw_pixel, screen_vsize_valid, DisplayRect, TRUSTED_BAR_H};
use session_v2::{compute_workspace_geom, LayoutPreset, WorkspaceGeom};

use crate::edit_buf_v2::EditBuf;
use crate::glyphs_v2::{blend4, glyph_alpha4, GLYPH_H, GLYPH_W};
use crate::r3_disp_v2::{R3TileSurface, R3_TILE_WORDS};

pub const DOM_WORKSPACE: usize = 7;
pub static WORKSPACE_R3_BUNDLE: &[u8] = &r3_workspace_blob::WORKSPACE_R3_BUNDLE;

const VEC_SYSCALL: u64 = 0x80;
const VEC_PF: u64 = 14;
const WS_CMD_RENDER_BAND: u32 = 0;
const WS_CMD_PROBE_GUARD_FAULT: u32 = 3;
const WS_OUT_MAX_PIXELS: usize = 64 * 1024;
const WS_R3_TILE_OFF: usize = 4096;

pub(crate) const STRIP_W: usize = 256;
static PAINT_STRIP: KCell<[u32; STRIP_W]> = KCell::new();

#[derive(Copy, Clone)]
struct WorkspaceR3Driver {
    regs: ProdDomainRegs,
    active: bool,
    faulted: bool,
}

impl WorkspaceR3Driver {
    const fn new() -> Self {
        Self {
            regs: ProdDomainRegs::zeroed(),
            active: false,
            faulted: false,
        }
    }
}

static PROD_WS_R3: KCell<WorkspaceR3Driver> = KCell::new();

#[inline(never)]
fn init_ws_r3_once(slot: &mut Option<WorkspaceR3Driver>) {
    if slot.is_none() {
        *slot = Some(WorkspaceR3Driver::new());
    }
}

#[inline(never)]
fn init_paint_strip_once(slot: &mut Option<[u32; STRIP_W]>) {
    if slot.is_none() {
        *slot = Some([0u32; STRIP_W]);
    }
}

/// Shared off-stack `256`-pixel (`1 KiB`) scanline scratch buffer in `.bss`.
#[inline(always)]
pub(crate) fn with_paint_strip<R>(f: impl FnOnce(&mut [u32; STRIP_W]) -> R) -> R {
    PAINT_STRIP.with(|slot| {
        if slot.is_none() {
            init_paint_strip_once(slot);
        }
        f(slot.as_mut().unwrap())
    })
}

/// Converts internal `0x00RR_GGBB` (`BGRX`) into `RGBX` (`0x00BB_GGRR`) when `pixel_format == 0`.
#[inline(never)]
fn convert_strip_for_gop(buf: &mut [u32], pixel_format: u32) {
    if pixel_format == 0 {
        let mut i = 0usize;
        while i < buf.len() {
            buf[i] = buf[i].swap_bytes() >> 8;
            i += 1;
        }
    }
}

#[inline(never)]
pub(crate) fn present_ws_strip_fmt(rt: &ProdRuntime, x: u32, y: u32, buf: &mut [u32]) -> bool {
    convert_strip_for_gop(buf, rt.info().gop.pixel_format);
    rt.present_prod_workspace_span(x, y, buf)
}

#[inline(never)]
fn present_bar_strip_fmt(rt: &ProdRuntime, x: u32, y: u32, buf: &mut [u32]) -> bool {
    convert_strip_for_gop(buf, rt.info().gop.pixel_format);
    rt.present_prod_bar_span(x, y, buf)
}

pub const CURSOR_W: usize = 12;
pub const CURSOR_H: usize = 16;

// Core pure-black lock canvas + matte dark unlocked workspace palette.
pub const COL_LOCK_BG: u32 = 0x0000_0000;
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
    work_bg: 0x000A_0D12,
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
    EnrollNew,
    EnrollConfirm,
    EnrollErr(u8),
    EntropyDenied,
}

#[derive(Copy, Clone)]
pub struct LockViewInfo {
    pub tpm_aem_verified: bool,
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
        let n = text.len().min(SHELL_LINE_CAP);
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

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum WorkPaintRegion {
    Full,
    Editor,
    Viewport,
    Shell,
    ShellPrompt,
    ShellHeader,
}

#[inline(always)]
fn rect_u(r: DisplayRect) -> RectU {
    RectU { x: r.x as usize, y: r.y as usize, w: r.w as usize, h: r.h as usize }
}

#[derive(Copy, Clone)]
pub struct PaneLayout {
    pub sw: usize,
    pub sh: usize,
    pub left: RectU,
    pub vp: RectU,
    pub shell: RectU,
    pub run_pill: Option<DisplayRect>,
    pub wm_pill: Option<DisplayRect>,
}

fn pane_layout_from_geom(sw: u32, sh: u32, g: WorkspaceGeom) -> PaneLayout {
    PaneLayout {
        sw: sw as usize,
        sh: sh as usize,
        left: rect_u(g.panes.left),
        vp: rect_u(g.panes.vp),
        shell: rect_u(g.panes.shell),
        run_pill: g.run_pill,
        wm_pill: g.wm_pill,
    }
}

/// Returns the proved `DisplayRect` for a given `WorkPaintRegion` (for per-pane `can_present_studio_rect`).
pub fn region_display_rect(sw: u32, sh: u32, preset: LayoutPreset, region: WorkPaintRegion) -> Option<DisplayRect> {
    let g = compute_workspace_geom(preset, sw, sh)?;
    match region {
        WorkPaintRegion::Full => Some(DisplayRect { x: 0, y: TRUSTED_BAR_H, w: sw, h: sh.saturating_sub(TRUSTED_BAR_H) }),
        WorkPaintRegion::Editor => Some(g.panes.left),
        WorkPaintRegion::Viewport => Some(g.panes.vp),
        WorkPaintRegion::Shell | WorkPaintRegion::ShellPrompt => Some(g.panes.shell),
        WorkPaintRegion::ShellHeader => Some(DisplayRect {
            x: g.panes.shell.x,
            y: g.panes.shell.y,
            w: g.panes.shell.w,
            h: g.panes.shell.h.min(34),
        }),
    }
}

/// Shared safe `10x18` text painter (used by Ring-0 trusted lock-screen prompt in `lock_storm_v2`).
#[inline(never)]
pub(crate) fn draw_text_into_strip(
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

#[inline(never)]
pub fn build_pill_u64(prefix: &[u8], val: u64, suffix: &[u8], out: &mut [u8; 48]) -> usize {
    let mut k = 0usize;
    crate::r3_jit_v2::append_bytes(out, &mut k, prefix);
    crate::r3_jit_v2::append_u64(out, &mut k, val);
    crate::r3_jit_v2::append_bytes(out, &mut k, suffix);
    k
}

/// Returns current UEFI-seeded monotonic wall-clock `(valid, packed_hms)` via Verus `wall_clock_hms_pure`.
#[inline(never)]
pub fn read_wall_clock_packed(rt: &ProdRuntime) -> (bool, u32) {
    let bi = rt.info();
    if !bi.boot_wall_valid {
        return (false, 0);
    }
    let now = kernel_hal::cpu::rdtsc_serialized().raw();
    let hms = hw_seal_v2::wall_clock_hms_pure(
        bi.boot_wall_sec,
        now.wrapping_sub(bi.exit_boot_tsc),
        rt.timer_report().tsc_hz,
    );
    (true, hms)
}

// ===========================================================================
// 1. Seamless Layer-0 Hardware-Protected Strip (`y = 0..36`) + Boot Oracles
// ===========================================================================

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

#[inline(never)]
fn fill_bar_with_badge(
    rt: &ProdRuntime,
    w: usize,
    bar_col: u32,
    div_col: u32,
    badge_col: u32,
) -> bool {
    with_paint_strip(|strip| {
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
                if !present_bar_strip_fmt(rt, x0 as u32, y as u32, &mut strip[..n]) {
                    return false;
                }
                x0 += n;
            }
            y += 1;
        }
        true
    })
}

#[inline(never)]
pub(crate) fn fill_ws_rect(rt: &ProdRuntime, rect: DisplayRect, color: u32) -> bool {
    if rect.y < TRUSTED_BAR_H || rect.w == 0 || rect.h == 0 {
        return false;
    }
    let packed = rgb_to_hw_pixel(color, rt.info().gop.pixel_format);
    with_paint_strip(|strip| {
        let mut i = 0usize;
        while i < STRIP_W {
            strip[i] = packed;
            i += 1;
        }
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
        true
    })
}

#[inline(never)]
pub fn draw_prod_heartbeat(rt: &ProdRuntime) -> bool {
    let g = rt.info().gop;
    if !screen_vsize_valid(g.h_res, g.v_res, g.ppsl, g.fb_size, g.pixel_format) {
        return false;
    }
    let (bg, bar, accent) = (0x0009_0D14u32, 0x0012_1C2Bu32, 0x003B_D6A0u32);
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

#[inline(never)]
pub fn draw_prod_lock_surface_and_bar(
    rt: &ProdRuntime,
    card: DisplayRect,
    tpm_aem_verified: bool,
) -> bool {
    let g = rt.info().gop;
    if !screen_vsize_valid(g.h_res, g.v_res, g.ppsl, g.fb_size, g.pixel_format) {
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
// 2. Thin Ring-0 Driver for Unprivileged Ring-3 `Dom 7 (Workspace Compositor)`
// ===========================================================================

#[inline(always)]
fn put_u32(buf: &mut [u8], off: usize, v: u32) {
    let b = v.to_le_bytes();
    buf[off] = b[0];
    buf[off + 1] = b[1];
    buf[off + 2] = b[2];
    buf[off + 3] = b[3];
}

#[inline(always)]
fn put_rect(buf: &mut [u8], off: usize, r: RectU) {
    put_u32(buf, off, r.x as u32);
    put_u32(buf, off + 4, r.y as u32);
    put_u32(buf, off + 8, r.w as u32);
    put_u32(buf, off + 12, r.h as u32);
}

#[inline(always)]
fn put_opt_rect(buf: &mut [u8], off: usize, r: Option<DisplayRect>) {
    if let Some(d) = r {
        put_u32(buf, off, d.x);
        put_u32(buf, off + 4, d.y);
        put_u32(buf, off + 8, d.w);
        put_u32(buf, off + 12, d.h);
    }
}

/// Scrubs and unmaps Ring-3 `Dom 7 (Workspace)` (`Super+L` / clean reboot).
#[inline(never)]
pub fn scrub_workspace_r3(rt: &ProdRuntime) {
    PROD_WS_R3.with(|slot| {
        if let Some(drv) = slot.as_mut() {
            drv.active = false;
            drv.faulted = false;
        }
    });
    let _ = rt.scrub_prod_mp_domain(DOM_WORKSPACE);
}

/// Phase 19A Boot-A simultaneous multi-domain check for `Dom 7 (Workspace Compositor)`:
/// Stages `Dom 7` WHILE `Dom 2 (LockArt)` is live, renders a `64x36` band of the editor header,
/// verifies pixel `(32, 56) == 0x0013_1820` (`STUDIO_PAL.hdr_bg`), proves hardware `P=0` guard
/// page trap `#PF (vec=14, err=6)`, and scrubs ONLY `Dom 7` (leaving `Dom 2` untouched!).
#[inline(never)]
pub fn run_workspace_r3_boot_probe(rt: &ProdRuntime) -> Option<(u32, u64, u64)> {
    let mut regs = ProdDomainRegs::zeroed();
    if !rt.stage_prod_domain_mp(DOM_WORKSPACE, WORKSPACE_R3_BUNDLE, &mut regs) {
        return None;
    }
    let mut hdr = [0u8; 256];
    put_u32(&mut hdr, 0, WS_CMD_RENDER_BAND);
    put_u32(&mut hdr, 4, 1920);
    put_u32(&mut hdr, 8, 1200);
    put_u32(&mut hdr, 12, 16); // bx0
    put_u32(&mut hdr, 16, 52); // by0
    put_u32(&mut hdr, 20, 64); // bw
    put_u32(&mut hdr, 24, 36); // bh
    put_u32(&mut hdr, 28, 0);  // flags (WorkShell focus, Balanced)
    put_rect(&mut hdr, 32, RectU { x: 16, y: 52, w: 936, h: 1132 });
    if !rt.write_prod_mp_cmd(DOM_WORKSPACE, 0, &hdr) {
        let _ = rt.scrub_prod_mp_domain(DOM_WORKSPACE);
        return None;
    }
    rt.run_prod_domain(&mut regs);
    if regs.trap_vec() != VEC_SYSCALL || regs.rax() != 0 || regs.rdi() != (64 * 36) as u64 {
        let _ = rt.scrub_prod_mp_domain(DOM_WORKSPACE);
        return None;
    }
    let mut px = [0u32; 1];
    // Local pixel (16, 4) inside band (16, 52, w=64) == screen (32, 56) == Oracle #26 `ed_hdr_pt`!
    let got = rt.copy_prod_mp_out_u32(DOM_WORKSPACE, 4 * 64 + 16, &mut px);
    let sample = if got == 1 { px[0] } else { 0 };

    // Probe hardware `P=0` guard page fault (`GUARD_VA = 0x100_0000_0000` -> `#PF vec=14 err=6`)!
    let guard_cmd = WS_CMD_PROBE_GUARD_FAULT.to_le_bytes();
    let _ = rt.write_prod_mp_cmd(DOM_WORKSPACE, 0, &guard_cmd);
    rt.run_prod_domain(&mut regs);
    let pf_vec = regs.trap_vec();
    let pf_err = regs.trap_err();
    let pf_cr2 = regs.trap_cr2();
    let scrubbed = rt.scrub_prod_mp_domain(DOM_WORKSPACE);
    if scrubbed && sample == STUDIO_PAL.hdr_bg && pf_vec == VEC_PF && pf_err == 6 && pf_cr2 == hw_seal_v2::R3_MP_BASE_VA {
        Some((sample, pf_vec, pf_err))
    } else {
        None
    }
}

#[inline(never)]
fn stage_ws_snapshot(
    rt: &ProdRuntime,
    lay: PaneLayout,
    info: WorkViewInfo,
    edit: &EditBuf,
    shell_log: &ShellLog,
    typed_cmd: &[u8],
    r3_tile: Option<&R3TileSurface>,
    r3_pixels: Option<&[u64; R3_TILE_WORDS]>,
    cursor: Option<(u16, u16)>,
    need_tile_pixels: bool,
) -> bool {
    let (clock_valid, clock_hms) = read_wall_clock_packed(rt);
    let preset_bits: u32 = match info.layout {
        LayoutPreset::Balanced => 0,
        LayoutPreset::WideEditor => 1,
        LayoutPreset::WideViewport => 2,
    };
    let tile_valid = r3_tile.map(|t| t.valid).unwrap_or(false);
    let tile_faulted = r3_tile.map(|t| t.faulted).unwrap_or(false);
    let mut flags: u32 = preset_bits << 1;
    if info.focus == FocusPane::Editor { flags |= 1 << 0; }
    if info.last_run_err { flags |= 1 << 3; }
    if lay.run_pill.is_some() { flags |= 1 << 4; }
    if lay.wm_pill.is_some() { flags |= 1 << 5; }
    if edit.is_unsaved() { flags |= 1 << 6; }
    if cursor.is_some() { flags |= 1 << 7; }
    if tile_valid { flags |= 1 << 8; }
    if tile_faulted { flags |= 1 << 9; }
    if clock_valid { flags |= 1 << 10; }

    let mut hdr = [0u8; 256];
    put_u32(&mut hdr, 0, WS_CMD_RENDER_BAND);
    put_u32(&mut hdr, 4, lay.sw as u32);
    put_u32(&mut hdr, 8, lay.sh as u32);
    put_u32(&mut hdr, 28, flags);
    put_rect(&mut hdr, 32, lay.left);
    put_rect(&mut hdr, 48, lay.vp);
    put_rect(&mut hdr, 64, lay.shell);
    put_opt_rect(&mut hdr, 80, lay.run_pill);
    put_opt_rect(&mut hdr, 96, lay.wm_pill);
    if let Some((cx, cy)) = cursor {
        put_u32(&mut hdr, 112, cx as u32);
        put_u32(&mut hdr, 116, cy as u32);
    }
    put_u32(&mut hdr, 120, clock_hms);
    let lcnt = edit.line_count().min(32);
    put_u32(&mut hdr, 124, lcnt as u32);
    put_u32(&mut hdr, 128, edit.cur_line() as u32);
    put_u32(&mut hdr, 132, edit.cur_col() as u32);
    put_u32(&mut hdr, 136, edit.err_line() as u32);
    let nm = edit.name_bytes();
    let nlen = nm.len().min(20);
    put_u32(&mut hdr, 140, nlen as u32);
    hdr[144..144 + nlen].copy_from_slice(&nm[..nlen]);
    let scnt = shell_log.count.min(SHELL_LOG_LINES);
    put_u32(&mut hdr, 168, scnt as u32);
    let tlen = typed_cmd.len().min(SHELL_LINE_CAP);
    put_u32(&mut hdr, 172, tlen as u32);
    hdr[176..176 + tlen].copy_from_slice(&typed_cmd[..tlen]);
    if !rt.write_prod_mp_cmd(DOM_WORKSPACE, 0, &hdr) {
        return false;
    }

    let zeros = [0u8; 64];
    let mut elens = [0u8; 32];
    let mut r = 0usize;
    while r < 32 {
        let clen = if r < lcnt {
            let lb = edit.line_bytes(r);
            let n = lb.len().min(64);
            elens[r] = n as u8;
            if n > 0 && !rt.write_prod_mp_cmd(DOM_WORKSPACE, 288 + r * 64, &lb[..n]) {
                return false;
            }
            n
        } else {
            0
        };
        if clen < 64 && !rt.write_prod_mp_cmd(DOM_WORKSPACE, 288 + r * 64 + clen, &zeros[..64 - clen]) {
            return false;
        }
        r += 1;
    }
    if !rt.write_prod_mp_cmd(DOM_WORKSPACE, 256, &elens) {
        return false;
    }

    let mut scols = [0u8; 36];
    let mut slens = [0u8; 12];
    let mut li = 0usize;
    while li < SHELL_LOG_LINES {
        let n = if li < scnt {
            let sl = &shell_log.lines[li];
            put_u32(&mut scols, li * 4, sl.color);
            let len = (sl.len as usize).min(SHELL_LINE_CAP);
            slens[li] = len as u8;
            if len > 0 && !rt.write_prod_mp_cmd(DOM_WORKSPACE, 2384 + li * SHELL_LINE_CAP, &sl.buf[..len]) {
                return false;
            }
            len
        } else {
            0
        };
        if n < SHELL_LINE_CAP
            && !rt.write_prod_mp_cmd(
                DOM_WORKSPACE,
                2384 + li * SHELL_LINE_CAP + n,
                &zeros[..SHELL_LINE_CAP - n],
            )
        {
            return false;
        }
        li += 1;
    }
    if !rt.write_prod_mp_cmd(DOM_WORKSPACE, 2336, &scols)
        || !rt.write_prod_mp_cmd(DOM_WORKSPACE, 2372, &slens)
    {
        return false;
    }

    if need_tile_pixels && tile_valid && !tile_faulted {
        if let Some(pix) = r3_pixels {
            let mut chunk = [0u8; 256];
            let mut wi = 0usize;
            while wi < R3_TILE_WORDS {
                let n_w = (R3_TILE_WORDS - wi).min(32);
                let mut k = 0usize;
                while k < n_w {
                    let b = pix[wi + k].to_le_bytes();
                    chunk[k * 8..k * 8 + 8].copy_from_slice(&b);
                    k += 1;
                }
                if !rt.write_prod_mp_cmd(DOM_WORKSPACE, WS_R3_TILE_OFF + wi * 8, &chunk[..n_w * 8]) {
                    return false;
                }
                wi += n_w;
            }
        }
    }
    true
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
    let x_end = rx1.min(lay.sw);
    let y_lim = y_end.min(lay.sh);
    if rx0 >= x_end || y_start >= y_lim || y_start < TRUSTED_BAR_H as usize {
        return;
    }
    let bw = x_end - rx0;
    let max_bh = (WS_OUT_MAX_PIXELS / bw).max(1);
    let overlaps_vp = y_lim > lay.vp.y + 34 && y_start < lay.vp.y1() && x_end > lay.vp.x && rx0 < lay.vp.x1();

    let ok = PROD_WS_R3.with(|slot| {
        if slot.is_none() {
            init_ws_r3_once(slot);
        }
        let Some(drv) = slot.as_mut() else {
            return false;
        };
        if drv.faulted {
            return false;
        }
        if !drv.active {
            if !rt.stage_prod_domain_mp(DOM_WORKSPACE, WORKSPACE_R3_BUNDLE, &mut drv.regs) {
                drv.faulted = true;
                return false;
            }
            drv.active = true;
        }
        if !stage_ws_snapshot(rt, lay, info, edit, shell_log, typed_cmd, r3_tile, r3_pixels, cursor, overlaps_vp) {
            return false;
        }

        let mut by = y_start;
        while by < y_lim {
            let bh = (y_lim - by).min(max_bh);
            let mut band = [0u8; 16];
            put_u32(&mut band, 0, rx0 as u32);
            put_u32(&mut band, 4, by as u32);
            put_u32(&mut band, 8, bw as u32);
            put_u32(&mut band, 12, bh as u32);
            if !rt.write_prod_mp_cmd(DOM_WORKSPACE, 12, &band) {
                return false;
            }
            rt.run_prod_domain(&mut drv.regs);
            if drv.regs.trap_vec() != VEC_SYSCALL
                || drv.regs.rax() != 0
                || drv.regs.rdi() != (bw * bh) as u64
            {
                let tv = drv.regs.trap_vec();
                let te = drv.regs.trap_err();
                let tc = drv.regs.trap_cr2();
                drv.active = false;
                drv.faulted = true;
                let _ = rt.scrub_prod_mp_domain(DOM_WORKSPACE);
                log_str("PROD_WS_R3: QUARANTINED vec=");
                log_dec(tv);
                log_str(" err=");
                log_dec(te);
                log_str(" cr2=");
                log_hex(tc);
                log_str("\n");
                return false;
            }
            with_paint_strip(|strip| {
                let mut row = 0usize;
                while row < bh {
                    let y = by + row;
                    let mut dx = 0usize;
                    while dx < bw {
                        let n = (bw - dx).min(STRIP_W);
                        let got = rt.copy_prod_mp_out_u32(DOM_WORKSPACE, row * bw + dx, &mut strip[..n]);
                        if got == n {
                            let _ = present_ws_strip_fmt(rt, (rx0 + dx) as u32, y as u32, &mut strip[..n]);
                        }
                        dx += n;
                    }
                    row += 1;
                }
            });
            by += bh;
        }
        true
    });

    if !ok {
        let _ = fill_ws_rect(
            rt,
            DisplayRect { x: rx0 as u32, y: y_start as u32, w: bw as u32, h: (y_lim - y_start) as u32 },
            STUDIO_PAL.work_bg,
        );
    }
}

#[inline(never)]
pub fn paint_workstation_region(
    rt: &ProdRuntime,
    region: WorkPaintRegion,
    info: WorkViewInfo,
    edit: &EditBuf,
    shell_log: &ShellLog,
    typed_cmd: &[u8],
    r3_tile: Option<&R3TileSurface>,
    r3_pixels: Option<&[u64; R3_TILE_WORDS]>,
    cursor: Option<(u16, u16)>,
) {
    let sw = rt.info().gop.h_res;
    let sh = rt.info().gop.v_res;
    let Some(geom) = compute_workspace_geom(info.layout, sw, sh) else {
        return;
    };
    let lay = pane_layout_from_geom(sw, sh, geom);
    let (rx0, rx1, y0, y1) = match region {
        WorkPaintRegion::Full => {
            paint_trusted_bar(rt, info.tpm_aem_verified);
            (0usize, lay.sw, TRUSTED_BAR_H as usize, lay.sh)
        }
        WorkPaintRegion::Editor => (lay.left.x, lay.left.x1(), lay.left.y, lay.left.y1()),
        WorkPaintRegion::Viewport => (lay.vp.x, lay.vp.x1(), lay.vp.y, lay.vp.y1()),
        WorkPaintRegion::Shell => (lay.shell.x, lay.shell.x1(), lay.shell.y, lay.shell.y1()),
        WorkPaintRegion::ShellHeader => (lay.shell.x, lay.shell.x1(), lay.shell.y, lay.shell.y + lay.shell.h.min(34)),
        WorkPaintRegion::ShellPrompt => {
            let sy0 = lay.shell.y + 34 + 14;
            let rh = if lay.shell.h >= 420 { 28usize } else { 22usize };
            let py = sy0 + rh * 10;
            if py + GLYPH_H + 4 >= lay.shell.y1() {
                return;
            }
            (lay.shell.x + 2, lay.shell.x1().saturating_sub(2), py, py + GLYPH_H + 2)
        }
    };
    paint_workstation_rect(rt, lay, info, edit, shell_log, typed_cmd, rx0, rx1, y0, y1, r3_tile, r3_pixels, cursor);
    rt.flush_prod_fb();
}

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

    let sw = rt.info().gop.h_res;
    let sh = rt.info().gop.v_res;
    let Some(geom) = compute_workspace_geom(info.layout, sw, sh) else {
        return;
    };
    let lay = pane_layout_from_geom(sw, sh, geom);
    let top_u16 = TRUSTED_BAR_H as u16;
    let sw_u16 = (lay.sw.min(u16::MAX as usize)) as u16;
    let sh_u16 = (lay.sh.min(u16::MAX as usize)) as u16;

    let mut any = false;
    for cur in [old_cursor, new_cursor] {
        if let Some((cx, cy)) = cur {
            let r = DirtyRectU16::cursor_dirty_box(cx, cy, top_u16, sw_u16, sh_u16);
            if !r.is_empty() {
                any = true;
                paint_workstation_rect(
                    rt, lay, info, edit, shell_log, typed_cmd,
                    r.x0() as usize, r.x1() as usize, r.y0() as usize, r.y1() as usize,
                    r3_tile, r3_pixels, new_cursor,
                );
            }
        }
    }
    if any {
        rt.flush_prod_fb();
    }
}
