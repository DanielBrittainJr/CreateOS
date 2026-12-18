//! Layer 0 Verus — Interactive Production Session State Machine (`session_v2`).
//!
//! Phase 6 Crate `#72` composing:
//!   - `auth_fsm` (`AuthMode`, `KbdSink`, `InputOrigin`, `MAX_ONLINE_PIN_FAILS`)
//!   - `kbd_ps2` (`KeyEvent` Set-1 PS/2 decoded events)
//!   - `prod_display_v2` (`DisplayMode`, `DisplayRect`, `DisplayLockReceipt`, `TRUSTED_BAR_H`)
//!   - `sys_theorem_v2` (`WorkstationPosture`, `spec_system_invariants`)
//!
//! Verified Security Invariants (enforced inductively by `#[verifier::type_invariant]`):
//!   1. Zero Workspace Exposure While Locked:
//!      `auth_mode != Unlocked ==> !workspace_visible && kbd_sink == KernelTrustedPathOnly`
//!   2. Unforgeable Physical Trusted Path:
//!      Synthetic origins (`!origin.is_physical()`) can NEVER type passphrase bytes while locked,
//!      trigger `Super+L`, or request a clean reboot.
//!   3. Zero-Residue Passphrase Length Tracking & 5-Strike Fail-Closed Lockout:
//!      Every `on_auth_result` clears `pass_len == 0`; reaching `5` consecutive failures transitions
//!      monotonically into `AuthMode::SealedHalt` (permanent lockout, cannot unlock even if `auth_ok`).
//!   4. Atomic `Super+L` Relock Coupled to Hardware `DisplayLockReceipt`:
//!      Consumes a linear `DisplayLockReceipt` matching `session_gen`, advances `session_gen`,
//!      clears `workspace_visible = false`, clears `pass_len = 0`, and restores `KernelTrustedPathOnly`.
//!   5. TrustedBar Non-Overlap:
//!      `can_present_studio_rect` permits painting ONLY when `workspace_visible` AND `rect.y >= 36`.
//!
//! Gate 8 compliant: ZERO `requires` on any `pub` exec `fn`; ZERO `pub` fields on invariant structs;
//! ZERO `unsafe`/`assume`/`admit`/`external_body`/`rlimit`.
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

extern crate auth_fsm;
extern crate kbd_ps2;
extern crate prod_display_v2;
extern crate sys_theorem_v2;

use auth_fsm::{AuthMode, InputOrigin, KbdSink, MAX_ONLINE_PIN_FAILS};
use kbd_ps2::KeyEvent;
use prod_display_v2::{
    point_in_rect_spec, rect_below_trusted_bar_spec, rect_contained_in_spec, rect_valid,
    rect_valid_spec, rects_disjoint_spec, DisplayLockReceipt, DisplayMode, DisplayRect,
    MAX_SCREEN_H, MAX_SCREEN_W, MIN_SCREEN_H, MIN_SCREEN_W, TRUSTED_BAR_H,
};
use sys_theorem_v2::{spec_system_invariants, WorkstationPosture};
use vstd::prelude::*;

verus! {

pub const MAX_SESSION_PASS_LEN: u8 = 32u8;

pub const UNLOCKED_KEY_TAB: u8 = 9u8;
pub const UNLOCKED_KEY_CTRL_R: u8 = 18u8;
pub const UNLOCKED_KEY_CTRL_Z: u8 = 26u8;
pub const UNLOCKED_KEY_ESC: u8 = 27u8;
pub const UNLOCKED_KEY_UP: u8 = 0x80u8;
pub const UNLOCKED_KEY_DOWN: u8 = 0x81u8;
pub const UNLOCKED_KEY_LEFT: u8 = 0x82u8;
pub const UNLOCKED_KEY_RIGHT: u8 = 0x83u8;
pub const UNLOCKED_KEY_HOME: u8 = 0x84u8;
pub const UNLOCKED_KEY_END: u8 = 0x85u8;
pub const UNLOCKED_KEY_DELETE: u8 = 0x86u8;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum LayoutPreset {
    Balanced,
    WideEditor,
    WideViewport,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct WmLayoutRects {
    pub left: DisplayRect,
    pub vp: DisplayRect,
    pub shell: DisplayRect,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct WorkspaceGeom {
    pub panes: WmLayoutRects,
    pub run_pill: Option<DisplayRect>,
    pub wm_pill: Option<DisplayRect>,
}

pub open spec fn spec_wm_layout_valid(r: WmLayoutRects, sw: u32, sh: u32) -> bool {
    &&& rect_valid_spec(r.left, sw, sh)
    &&& rect_valid_spec(r.vp, sw, sh)
    &&& rect_valid_spec(r.shell, sw, sh)
    &&& rect_below_trusted_bar_spec(r.left)
    &&& rect_below_trusted_bar_spec(r.vp)
    &&& rect_below_trusted_bar_spec(r.shell)
    &&& rects_disjoint_spec(r.left, r.vp)
    &&& rects_disjoint_spec(r.left, r.shell)
    &&& rects_disjoint_spec(r.vp, r.shell)
}

pub open spec fn spec_workspace_geom_valid(g: WorkspaceGeom, sw: u32, sh: u32) -> bool {
    &&& spec_wm_layout_valid(g.panes, sw, sh)
    &&& (g.run_pill.is_some() ==> rect_contained_in_spec(g.run_pill.unwrap(), g.panes.left))
    &&& (g.wm_pill.is_some() ==> rect_contained_in_spec(g.wm_pill.unwrap(), g.panes.vp))
}

pub open spec fn spec_preset_left_pct(p: LayoutPreset) -> u32 {
    match p {
        LayoutPreset::Balanced => 52u32,
        LayoutPreset::WideEditor => 66u32,
        LayoutPreset::WideViewport => 38u32,
    }
}

pub open spec fn spec_preset_vp_pct(p: LayoutPreset) -> u32 {
    match p {
        LayoutPreset::Balanced => 54u32,
        LayoutPreset::WideEditor => 48u32,
        LayoutPreset::WideViewport => 62u32,
    }
}

/// Phase 18A Total Screen-Invariant Layout Tree (`256x160 .. 16384x16384`, landscape + portrait + compact):
///   - Landscape `>= 640x480` (`sw >= sh`): exact 3-pane split (`pad=16, gap=12`) bit-identical to Oracle #26.
///   - Portrait (`sh > sw && sh >= 480`): vertical 3-pane stack (`42% / 28% / 30%`, `pad=12, gap=10`).
///   - Compact (`256..640` or `160..480`): tight 3-pane split (`pad=4, gap=4`) with zero overlap/underflow.
#[inline(never)]
pub fn compute_wm_layout(preset: LayoutPreset, sw: u32, sh: u32) -> (out: Option<WmLayoutRects>)
    ensures
        out.is_some() <==> (
            sw >= MIN_SCREEN_W && sw <= MAX_SCREEN_W
            && sh >= MIN_SCREEN_H && sh <= MAX_SCREEN_H
        ),
        out.is_some() ==> spec_wm_layout_valid(out.unwrap(), sw, sh),
{
    if sw < MIN_SCREEN_W || sw > MAX_SCREEN_W || sh < MIN_SCREEN_H || sh > MAX_SCREEN_H {
        return None;
    }
    let lpct: u32 = match preset {
        LayoutPreset::Balanced => 52u32,
        LayoutPreset::WideEditor => 66u32,
        LayoutPreset::WideViewport => 38u32,
    };
    let vpct: u32 = match preset {
        LayoutPreset::Balanced => 54u32,
        LayoutPreset::WideEditor => 48u32,
        LayoutPreset::WideViewport => 62u32,
    };
    // Portrait vertical 3-pane stack (telescoping prefix-floor splits: 0 lost px, 0 overlap)
    if sh > sw && sh >= 480u32 {
        let pad: u32 = 12u32;
        let gap: u32 = 10u32;
        let avail_w: u32 = sw - pad * 2u32;
        let avail_h: u32 = sh - (TRUSTED_BAR_H + pad * 2u32 + gap * 2u32);
        let c1: u32 = (avail_h * 42u32) / 100u32;
        let c2: u32 = (avail_h * 70u32) / 100u32;
        let h0: u32 = c1;
        let h1: u32 = c2 - c1;
        let h2: u32 = avail_h - c2;
        let y0: u32 = TRUSTED_BAR_H + pad;
        let y1: u32 = y0 + h0 + gap;
        let y2: u32 = y1 + h1 + gap;
        let left = DisplayRect { x: pad, y: y0, w: avail_w, h: h0 };
        let vp = DisplayRect { x: pad, y: y1, w: avail_w, h: h1 };
        let shell = DisplayRect { x: pad, y: y2, w: avail_w, h: h2 };
        return Some(WmLayoutRects { left, vp, shell });
    }
    let (pad, gap): (u32, u32) = if sw >= 640u32 && sh >= 480u32 {
        (16u32, 12u32)
    } else {
        (4u32, 4u32)
    };
    let avail_w: u32 = sw - (pad * 2u32 + gap);
    let avail_h: u32 = sh - (TRUSTED_BAR_H + pad * 2u32);
    let lw: u32 = (avail_w * lpct) / 100u32;
    let rw: u32 = avail_w - lw;
    let vp_h: u32 = ((avail_h - gap) * vpct) / 100u32;
    let sh_h: u32 = (avail_h - gap) - vp_h;
    let left = DisplayRect { x: pad, y: TRUSTED_BAR_H + pad, w: lw, h: avail_h };
    let vp = DisplayRect { x: pad + lw + gap, y: TRUSTED_BAR_H + pad, w: rw, h: vp_h };
    let shell = DisplayRect { x: pad + lw + gap, y: TRUSTED_BAR_H + pad + vp_h + gap, w: rw, h: sh_h };
    Some(WmLayoutRects { left, vp, shell })
}

/// Phase 18A Unified Draw & Hit-Test Geometry Tree (`Nitpicker` draw == click parity):
/// Single source of truth for panes and clickable header pills (`run_pill`, `wm_pill`).
#[inline(never)]
pub fn compute_workspace_geom(preset: LayoutPreset, sw: u32, sh: u32) -> (out: Option<WorkspaceGeom>)
    ensures
        out.is_some() <==> (
            sw >= MIN_SCREEN_W && sw <= MAX_SCREEN_W
            && sh >= MIN_SCREEN_H && sh <= MAX_SCREEN_H
        ),
        out.is_some() ==> spec_workspace_geom_valid(out.unwrap(), sw, sh),
{
    let panes = match compute_wm_layout(preset, sw, sh) {
        Some(r) => r,
        None => return None,
    };
    let hdr_h: u32 = 34u32;
    let run_pill_w: u32 = 132u32;
    let run_pill = if panes.left.h >= hdr_h && panes.left.w > run_pill_w + 12u32 {
        Some(DisplayRect {
            x: panes.left.x + (panes.left.w - (run_pill_w + 12u32)),
            y: panes.left.y,
            w: run_pill_w,
            h: hdr_h,
        })
    } else {
        None
    };
    let wm_pill = if panes.vp.h >= hdr_h && panes.vp.w > 390u32 {
        Some(DisplayRect {
            x: panes.vp.x + (panes.vp.w - 384u32),
            y: panes.vp.y,
            w: 104u32,
            h: hdr_h,
        })
    } else {
        None
    };
    Some(WorkspaceGeom { panes, run_pill, wm_pill })
}

/// Gate-8-total admission check for an untrusted Ring-3 `Dom 6` (WM) layout preset proposal.
/// Any out-of-range id fails closed (`None`); every admitted proposal satisfies `spec_wm_layout_valid`.
#[inline(never)]
pub fn wm_admit_layout_proposal(
    raw_preset_id: u8,
    sw: u32,
    sh: u32,
) -> (out: Option<(LayoutPreset, WmLayoutRects)>)
    ensures
        out.is_some() <==> (
            raw_preset_id <= 2u8
            && sw >= MIN_SCREEN_W && sw <= MAX_SCREEN_W
            && sh >= MIN_SCREEN_H && sh <= MAX_SCREEN_H
        ),
        raw_preset_id > 2u8 ==> out.is_none(),
        out.is_some() ==> spec_wm_layout_valid(out.unwrap().1, sw, sh),
{
    let preset = if raw_preset_id == 0u8 {
        LayoutPreset::Balanced
    } else if raw_preset_id == 1u8 {
        LayoutPreset::WideEditor
    } else if raw_preset_id == 2u8 {
        LayoutPreset::WideViewport
    } else {
        return None;
    };
    match compute_wm_layout(preset, sw, sh) {
        Some(r) => Some((preset, r)),
        None => None,
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct AiClerkDecision {
    pub allow_device_io: bool,
    pub allow_pixel_read: bool,
    pub allow_vault_write: bool,
    pub summary_code: u8,
}

/// Gate-8-total confinement gate for Ring-3 `Dom 4` (`AI Clerk`):
/// mathematically forbids device I/O, pixel reads, and NVMe vault writes under ALL inputs.
#[inline(never)]
pub fn check_ai_clerk_confinement(
    _req_device: bool,
    _req_pixel: bool,
    _req_vault_write: bool,
    query_kind: u8,
) -> (d: AiClerkDecision)
    ensures
        !d.allow_device_io,
        !d.allow_pixel_read,
        !d.allow_vault_write,
        d.summary_code <= 3u8,
{
    let code: u8 = if query_kind <= 3u8 { query_kind } else { 0u8 };
    AiClerkDecision {
        allow_device_io: false,
        allow_pixel_read: false,
        allow_vault_write: false,
        summary_code: code,
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum WorkspaceHitTarget {
    TrustedBarBlocked,
    EditorRunPill,
    WmLayoutPill,
    EditorLine(usize),
    EditorPane,
    ViewportPane,
    WorkShellPane,
    None,
}

pub open spec fn spec_point_in_opt_rect(x: u32, y: u32, r: Option<DisplayRect>) -> bool {
    r.is_some() && point_in_rect_spec(x, y, r.unwrap())
}

pub open spec fn spec_hit_is_safe(t: WorkspaceHitTarget, py: u16, line_count: usize) -> bool {
    &&& ((py as u32) < TRUSTED_BAR_H ==> t == WorkspaceHitTarget::TrustedBarBlocked)
    &&& (match t {
        WorkspaceHitTarget::EditorLine(idx) => idx < line_count && idx < 32usize,
        _ => true,
    })
}

/// Gate-8-total draw == click parity hit-tester against a single proved `WorkspaceGeom`.
#[inline(never)]
pub fn hit_test_workspace_with_geom(
    px: u16,
    py: u16,
    sw: u32,
    sh: u32,
    line_count: usize,
    geom: WorkspaceGeom,
) -> (target: WorkspaceHitTarget)
    ensures
        spec_hit_is_safe(target, py, line_count),
        (py as u32) < TRUSTED_BAR_H ==> target == WorkspaceHitTarget::TrustedBarBlocked,
        (spec_workspace_geom_valid(geom, sw, sh)
            && (py as u32) >= TRUSTED_BAR_H
            && (px as u32) < sw
            && (py as u32) < sh) ==> (
            (target == WorkspaceHitTarget::EditorRunPill
                <==> spec_point_in_opt_rect(px as u32, py as u32, geom.run_pill))
            && (target == WorkspaceHitTarget::WmLayoutPill
                <==> spec_point_in_opt_rect(px as u32, py as u32, geom.wm_pill))
        ),
{
    let x: u32 = px as u32;
    let y: u32 = py as u32;
    if y < TRUSTED_BAR_H {
        return WorkspaceHitTarget::TrustedBarBlocked;
    }
    if x >= sw || y >= sh {
        return WorkspaceHitTarget::None;
    }
    let lay = geom.panes;
    let hdr_h: u32 = 34u32;

    if let Some(rp) = geom.run_pill {
        if x >= rp.x && x - rp.x < rp.w && y >= rp.y && y - rp.y < rp.h {
            return WorkspaceHitTarget::EditorRunPill;
        }
    }
    if x >= lay.left.x && x - lay.left.x < lay.left.w && y >= lay.left.y && y - lay.left.y < lay.left.h {
        let ly: u32 = y - lay.left.y;
        let row_h: u32 = if lay.left.h >= 960u32 { 28u32 } else { 20u32 };
        let body_top: u32 = hdr_h + 12u32;
        if ly >= body_top && lay.left.h > 32u32 && ly < lay.left.h - 32u32 {
            let lidx: usize = ((ly - body_top) / row_h) as usize;
            let capped: usize = if line_count > 32usize { 32usize } else { line_count };
            if lidx < capped {
                return WorkspaceHitTarget::EditorLine(lidx);
            }
        }
        return WorkspaceHitTarget::EditorPane;
    }

    if let Some(wp) = geom.wm_pill {
        if x >= wp.x && x - wp.x < wp.w && y >= wp.y && y - wp.y < wp.h {
            return WorkspaceHitTarget::WmLayoutPill;
        }
    }
    if x >= lay.vp.x && x - lay.vp.x < lay.vp.w && y >= lay.vp.y && y - lay.vp.y < lay.vp.h {
        return WorkspaceHitTarget::ViewportPane;
    }

    if x >= lay.shell.x && x - lay.shell.x < lay.shell.w && y >= lay.shell.y && y - lay.shell.y < lay.shell.h {
        return WorkspaceHitTarget::WorkShellPane;
    }
    WorkspaceHitTarget::None
}

/// Gate-8-total verified workspace hit-tester for any WM `LayoutPreset`:
///   - Mathematically blocks ALL clicks inside the `36 px` Layer-0 `TrustedBar` (`y < 36`)!
///   - Delegates strictly to `compute_workspace_geom` + `hit_test_workspace_with_geom` (zero duplicate math!).
#[inline(never)]
pub fn hit_test_workspace_with_preset(
    px: u16,
    py: u16,
    sw: u32,
    sh: u32,
    line_count: usize,
    preset: LayoutPreset,
) -> (target: WorkspaceHitTarget)
    ensures
        spec_hit_is_safe(target, py, line_count),
        (py as u32) < TRUSTED_BAR_H ==> target == WorkspaceHitTarget::TrustedBarBlocked,
{
    if (py as u32) < TRUSTED_BAR_H {
        return WorkspaceHitTarget::TrustedBarBlocked;
    }
    let geom = match compute_workspace_geom(preset, sw, sh) {
        Some(g) => g,
        None => return WorkspaceHitTarget::None,
    };
    hit_test_workspace_with_geom(px, py, sw, sh, line_count, geom)
}

#[inline(never)]
pub fn hit_test_workspace(
    px: u16,
    py: u16,
    sw: u32,
    sh: u32,
    line_count: usize,
) -> (target: WorkspaceHitTarget)
    ensures
        spec_hit_is_safe(target, py, line_count),
        (py as u32) < TRUSTED_BAR_H ==> target == WorkspaceHitTarget::TrustedBarBlocked,
{
    hit_test_workspace_with_preset(px, py, sw, sh, line_count, LayoutPreset::Balanced)
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum SessionKeyCmd {
    Printable(u8),
    Backspace,
    Submit,
    Ignore,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum SessionUiAction {
    NoAction,
    AppendPassByte(u8),
    PopPassByte,
    VerifyPassphrase,
    ShowAuthReject,
    EnterUnlockedStudio,
    EnterSealedHalt,
    RepaintStudioWorkspace(u8),
}

pub open spec fn spec_is_printable_ascii(a: u8) -> bool {
    a >= 0x20u8 && a <= 0x7Eu8
}

pub open spec fn spec_classify_key_event(ev: KeyEvent) -> SessionKeyCmd {
    if ev.ascii == 13u8 {
        SessionKeyCmd::Submit
    } else if ev.ascii == 8u8 {
        SessionKeyCmd::Backspace
    } else if spec_is_printable_ascii(ev.ascii) {
        SessionKeyCmd::Printable(ev.ascii)
    } else {
        SessionKeyCmd::Ignore
    }
}

#[inline(never)]
pub fn classify_key_event(ev: KeyEvent) -> (cmd: SessionKeyCmd)
    ensures
        cmd == spec_classify_key_event(ev),
{
    if ev.ascii == 13u8 {
        SessionKeyCmd::Submit
    } else if ev.ascii == 8u8 {
        SessionKeyCmd::Backspace
    } else if ev.ascii >= 0x20u8 && ev.ascii <= 0x7Eu8 {
        SessionKeyCmd::Printable(ev.ascii)
    } else {
        SessionKeyCmd::Ignore
    }
}

pub open spec fn spec_classify_unlocked_key(ev: KeyEvent) -> u8 {
    if (ev.mods & 12u8) != 0u8 {
        if ev.ascii == 114u8 || ev.ascii == 82u8 {
            UNLOCKED_KEY_CTRL_R
        } else if ev.ascii == 122u8 || ev.ascii == 90u8 {
            UNLOCKED_KEY_CTRL_Z
        } else {
            0u8
        }
    } else if ev.extended && ev.ascii == 0u8 {
        if ev.code == kbd_ps2::UP {
            UNLOCKED_KEY_UP
        } else if ev.code == kbd_ps2::DOWN {
            UNLOCKED_KEY_DOWN
        } else if ev.code == kbd_ps2::LEFT {
            UNLOCKED_KEY_LEFT
        } else if ev.code == kbd_ps2::RIGHT {
            UNLOCKED_KEY_RIGHT
        } else if ev.code == kbd_ps2::HOME {
            UNLOCKED_KEY_HOME
        } else if ev.code == kbd_ps2::END {
            UNLOCKED_KEY_END
        } else if ev.code == kbd_ps2::DELETE {
            UNLOCKED_KEY_DELETE
        } else {
            0u8
        }
    } else if ev.ascii == 9u8 {
        UNLOCKED_KEY_TAB
    } else if ev.ascii == 27u8 {
        UNLOCKED_KEY_ESC
    } else if ev.ascii == 8u8 {
        8u8
    } else if ev.ascii == 13u8 {
        13u8
    } else if spec_is_printable_ascii(ev.ascii) {
        ev.ascii
    } else {
        0u8
    }
}

#[inline(never)]
pub fn classify_unlocked_key(ev: KeyEvent) -> (code: u8)
    ensures
        code == spec_classify_unlocked_key(ev),
{
    if (ev.mods & 12u8) != 0u8 {
        if ev.ascii == 114u8 || ev.ascii == 82u8 {
            UNLOCKED_KEY_CTRL_R
        } else if ev.ascii == 122u8 || ev.ascii == 90u8 {
            UNLOCKED_KEY_CTRL_Z
        } else {
            0u8
        }
    } else if ev.extended && ev.ascii == 0u8 {
        if ev.code == kbd_ps2::UP {
            UNLOCKED_KEY_UP
        } else if ev.code == kbd_ps2::DOWN {
            UNLOCKED_KEY_DOWN
        } else if ev.code == kbd_ps2::LEFT {
            UNLOCKED_KEY_LEFT
        } else if ev.code == kbd_ps2::RIGHT {
            UNLOCKED_KEY_RIGHT
        } else if ev.code == kbd_ps2::HOME {
            UNLOCKED_KEY_HOME
        } else if ev.code == kbd_ps2::END {
            UNLOCKED_KEY_END
        } else if ev.code == kbd_ps2::DELETE {
            UNLOCKED_KEY_DELETE
        } else {
            0u8
        }
    } else if ev.ascii == 9u8 {
        UNLOCKED_KEY_TAB
    } else if ev.ascii == 27u8 {
        UNLOCKED_KEY_ESC
    } else if ev.ascii == 8u8 {
        8u8
    } else if ev.ascii == 13u8 {
        13u8
    } else if ev.ascii >= 0x20u8 && ev.ascii <= 0x7Eu8 {
        ev.ascii
    } else {
        0u8
    }
}

pub struct ProdSessionState {
    auth_mode: AuthMode,
    display_mode: DisplayMode,
    kbd_sink: KbdSink,
    screen_w: u32,
    screen_h: u32,
    session_gen: u64,
    failed_attempts: u8,
    pass_len: u8,
    workspace_visible: bool,
    studio_draws: u64,
    super_l_locks: u64,
    reboot_requested: bool,
}

impl ProdSessionState {
    #[verifier::type_invariant]
    closed spec fn inv(self) -> bool {
        &&& (self.auth_mode == AuthMode::Locked
            || self.auth_mode == AuthMode::Unlocked
            || self.auth_mode == AuthMode::SealedHalt)
        &&& (self.display_mode == DisplayMode::Locked || self.display_mode == DisplayMode::Unlocked)
        &&& self.screen_w >= MIN_SCREEN_W
        &&& self.screen_w <= MAX_SCREEN_W
        &&& self.screen_h >= MIN_SCREEN_H
        &&& self.screen_h <= MAX_SCREEN_H
        &&& self.session_gen >= 1u64
        &&& self.failed_attempts <= MAX_ONLINE_PIN_FAILS
        &&& self.pass_len <= MAX_SESSION_PASS_LEN
        &&& (self.auth_mode == AuthMode::Unlocked <==> self.display_mode == DisplayMode::Unlocked)
        &&& (self.workspace_visible <==> self.auth_mode == AuthMode::Unlocked)
        &&& (self.auth_mode != AuthMode::Unlocked ==> self.kbd_sink == KbdSink::KernelTrustedPathOnly)
        &&& (self.auth_mode == AuthMode::Unlocked ==> (
            self.kbd_sink == KbdSink::WorkspaceFocused
            && self.pass_len == 0u8
            && self.failed_attempts < MAX_ONLINE_PIN_FAILS
        ))
        &&& (self.failed_attempts >= MAX_ONLINE_PIN_FAILS ==> self.auth_mode == AuthMode::SealedHalt)
        &&& (self.auth_mode == AuthMode::SealedHalt ==> (self.pass_len == 0u8 && !self.workspace_visible))
        &&& (self.reboot_requested ==> (!self.workspace_visible && self.pass_len == 0u8))
    }

    pub closed spec fn auth_mode_spec(self) -> AuthMode { self.auth_mode }
    pub closed spec fn display_mode_spec(self) -> DisplayMode { self.display_mode }
    pub closed spec fn kbd_sink_spec(self) -> KbdSink { self.kbd_sink }
    pub closed spec fn screen_w_spec(self) -> u32 { self.screen_w }
    pub closed spec fn screen_h_spec(self) -> u32 { self.screen_h }
    pub closed spec fn session_gen_spec(self) -> u64 { self.session_gen }
    pub closed spec fn failed_attempts_spec(self) -> u8 { self.failed_attempts }
    pub closed spec fn pass_len_spec(self) -> u8 { self.pass_len }
    pub closed spec fn workspace_visible_spec(self) -> bool { self.workspace_visible }
    pub closed spec fn studio_draws_spec(self) -> u64 { self.studio_draws }
    pub closed spec fn super_l_locks_spec(self) -> u64 { self.super_l_locks }
    pub closed spec fn reboot_requested_spec(self) -> bool { self.reboot_requested }

    #[inline(never)]
    pub fn new_locked(screen_w: u32, screen_h: u32, initial_gen: u64) -> (res: Option<Self>)
        ensures
            res.is_some() <==> (
                screen_w >= MIN_SCREEN_W
                && screen_w <= MAX_SCREEN_W
                && screen_h >= MIN_SCREEN_H
                && screen_h <= MAX_SCREEN_H
                && initial_gen >= 1u64
            ),
            res.is_some() ==> {
                let s = res.unwrap();
                s.auth_mode_spec() == AuthMode::Locked
                    && s.display_mode_spec() == DisplayMode::Locked
                    && s.kbd_sink_spec() == KbdSink::KernelTrustedPathOnly
                    && s.screen_w_spec() == screen_w
                    && s.screen_h_spec() == screen_h
                    && s.session_gen_spec() == initial_gen
                    && s.failed_attempts_spec() == 0u8
                    && s.pass_len_spec() == 0u8
                    && !s.workspace_visible_spec()
                    && !s.reboot_requested_spec()
            },
    {
        if screen_w < MIN_SCREEN_W
            || screen_w > MAX_SCREEN_W
            || screen_h < MIN_SCREEN_H
            || screen_h > MAX_SCREEN_H
            || initial_gen == 0u64
        {
            return None;
        }
        Some(ProdSessionState {
            auth_mode: AuthMode::Locked,
            display_mode: DisplayMode::Locked,
            kbd_sink: KbdSink::KernelTrustedPathOnly,
            screen_w,
            screen_h,
            session_gen: initial_gen,
            failed_attempts: 0u8,
            pass_len: 0u8,
            workspace_visible: false,
            studio_draws: 0u64,
            super_l_locks: 0u64,
            reboot_requested: false,
        })
    }

    pub fn auth_mode(&self) -> (m: AuthMode)
        ensures m == self.auth_mode_spec(),
    {
        self.auth_mode
    }

    pub fn display_mode(&self) -> (m: DisplayMode)
        ensures m == self.display_mode_spec(),
    {
        self.display_mode
    }

    pub fn kbd_sink(&self) -> (k: KbdSink)
        ensures
            k == self.kbd_sink_spec(),
            self.auth_mode_spec() != AuthMode::Unlocked ==> k == KbdSink::KernelTrustedPathOnly,
    {
        proof { use_type_invariant(self); }
        self.kbd_sink
    }

    pub fn session_gen(&self) -> (g: u64)
        ensures g == self.session_gen_spec(), g >= 1u64,
    {
        proof { use_type_invariant(self); }
        self.session_gen
    }

    pub fn failed_attempts(&self) -> (f: u8)
        ensures f == self.failed_attempts_spec(), f <= MAX_ONLINE_PIN_FAILS,
    {
        proof { use_type_invariant(self); }
        self.failed_attempts
    }

    pub fn pass_len(&self) -> (n: u8)
        ensures n == self.pass_len_spec(), n <= MAX_SESSION_PASS_LEN,
    {
        proof { use_type_invariant(self); }
        self.pass_len
    }

    pub fn workspace_visible(&self) -> (v: bool)
        ensures
            v == self.workspace_visible_spec(),
            v <==> (self.auth_mode_spec() == AuthMode::Unlocked),
    {
        proof { use_type_invariant(self); }
        self.workspace_visible
    }

    pub fn studio_draws(&self) -> (n: u64)
        ensures n == self.studio_draws_spec(),
    {
        self.studio_draws
    }

    pub fn super_l_locks(&self) -> (n: u64)
        ensures n == self.super_l_locks_spec(),
    {
        self.super_l_locks
    }

    pub fn reboot_requested(&self) -> (r: bool)
        ensures r == self.reboot_requested_spec(),
    {
        self.reboot_requested
    }

    pub fn is_locked_out(&self) -> (b: bool)
        ensures b == (self.auth_mode_spec() == AuthMode::SealedHalt || self.failed_attempts_spec() >= MAX_ONLINE_PIN_FAILS),
    {
        proof { use_type_invariant(self); }
        match self.auth_mode {
            AuthMode::SealedHalt => true,
            _ => self.failed_attempts >= MAX_ONLINE_PIN_FAILS,
        }
    }

    /// Handles a decoded PS/2 `KeyEvent` tagged with sealed `InputOrigin`.
    /// Rejects non-physical inputs while `Locked`; never exposes workspace on keystroke while locked.
    #[inline(never)]
    pub fn on_key_event(&mut self, origin: InputOrigin, ev: KeyEvent) -> (act: SessionUiAction)
        ensures
            final(self).screen_w_spec() == old(self).screen_w_spec(),
            final(self).screen_h_spec() == old(self).screen_h_spec(),
            final(self).auth_mode_spec() == old(self).auth_mode_spec(),
            final(self).workspace_visible_spec() == old(self).workspace_visible_spec(),
            final(self).session_gen_spec() == old(self).session_gen_spec(),
            (!origin.is_physical_spec() && old(self).auth_mode_spec() != AuthMode::Unlocked) ==> (
                act == SessionUiAction::NoAction
                && *final(self) == *old(self)
            ),
            (old(self).auth_mode_spec() == AuthMode::SealedHalt || old(self).reboot_requested_spec()) ==> (
                act == SessionUiAction::NoAction
                && *final(self) == *old(self)
            ),
            (old(self).auth_mode_spec() == AuthMode::Unlocked && !old(self).reboot_requested_spec()) ==> (
                final(self).pass_len_spec() == 0u8
            ),
    {
        proof { use_type_invariant(&*self); }
        if self.reboot_requested {
            return SessionUiAction::NoAction;
        }
        match self.auth_mode {
            AuthMode::SealedHalt => SessionUiAction::NoAction,
            AuthMode::Locked => {
                if !origin.is_physical() {
                    return SessionUiAction::NoAction;
                }
                match classify_key_event(ev) {
                    SessionKeyCmd::Printable(ch) => {
                        if self.pass_len < MAX_SESSION_PASS_LEN {
                            self.pass_len = self.pass_len + 1u8;
                            SessionUiAction::AppendPassByte(ch)
                        } else {
                            SessionUiAction::NoAction
                        }
                    }
                    SessionKeyCmd::Backspace => {
                        if self.pass_len > 0u8 {
                            self.pass_len = self.pass_len - 1u8;
                            SessionUiAction::PopPassByte
                        } else {
                            SessionUiAction::NoAction
                        }
                    }
                    SessionKeyCmd::Submit => SessionUiAction::VerifyPassphrase,
                    SessionKeyCmd::Ignore => SessionUiAction::NoAction,
                }
            }
            AuthMode::Unlocked => {
                let code = classify_unlocked_key(ev);
                if code != 0u8 {
                    if self.studio_draws < u64::MAX {
                        self.studio_draws = self.studio_draws + 1u64;
                    }
                    SessionUiAction::RepaintStudioWorkspace(code)
                } else {
                    SessionUiAction::NoAction
                }
            }
            AuthMode::XRay => SessionUiAction::NoAction,
        }
    }

    /// Commits the constant-time HAL KDF authentication result (`hal_verify_passphrase_ct`).
    /// Always clears `pass_len == 0`. Enforces 5-strike fail-closed `SealedHalt` lockout.
    #[inline(never)]
    pub fn on_auth_result(&mut self, auth_ok: bool) -> (act: SessionUiAction)
        ensures
            final(self).pass_len_spec() == 0u8,
            final(self).screen_w_spec() == old(self).screen_w_spec(),
            final(self).screen_h_spec() == old(self).screen_h_spec(),
            final(self).session_gen_spec() >= old(self).session_gen_spec(),
            (old(self).auth_mode_spec() == AuthMode::SealedHalt || old(self).failed_attempts_spec() >= MAX_ONLINE_PIN_FAILS) ==> (
                final(self).auth_mode_spec() == AuthMode::SealedHalt
                && !final(self).workspace_visible_spec()
                && act == SessionUiAction::EnterSealedHalt
            ),
            (old(self).auth_mode_spec() == AuthMode::Locked && !old(self).reboot_requested_spec() && !auth_ok) ==> (
                !final(self).workspace_visible_spec()
                && final(self).kbd_sink_spec() == KbdSink::KernelTrustedPathOnly
            ),
            (old(self).auth_mode_spec() == AuthMode::Locked
                && !old(self).reboot_requested_spec()
                && old(self).failed_attempts_spec() < MAX_ONLINE_PIN_FAILS
                && old(self).session_gen_spec() < u64::MAX
                && auth_ok) ==> (
                final(self).auth_mode_spec() == AuthMode::Unlocked
                && final(self).display_mode_spec() == DisplayMode::Unlocked
                && final(self).workspace_visible_spec()
                && final(self).kbd_sink_spec() == KbdSink::WorkspaceFocused
                && final(self).session_gen_spec() == old(self).session_gen_spec() + 1u64
                && final(self).failed_attempts_spec() == 0u8
                && act == SessionUiAction::EnterUnlockedStudio
            ),
    {
        proof { use_type_invariant(&*self); }
        let is_sealed = match self.auth_mode {
            AuthMode::SealedHalt => true,
            _ => false,
        };
        if is_sealed || self.failed_attempts >= MAX_ONLINE_PIN_FAILS {
            *self = ProdSessionState {
                auth_mode: AuthMode::SealedHalt,
                display_mode: DisplayMode::Locked,
                kbd_sink: KbdSink::KernelTrustedPathOnly,
                pass_len: 0u8,
                workspace_visible: false,
                ..*self
            };
            return SessionUiAction::EnterSealedHalt;
        }
        let is_locked = match self.auth_mode {
            AuthMode::Locked => true,
            _ => false,
        };
        if self.reboot_requested || !is_locked {
            *self = ProdSessionState {
                pass_len: 0u8,
                ..*self
            };
            return SessionUiAction::NoAction;
        }
        if auth_ok {
            if self.session_gen == u64::MAX {
                *self = ProdSessionState {
                    auth_mode: AuthMode::SealedHalt,
                    display_mode: DisplayMode::Locked,
                    kbd_sink: KbdSink::KernelTrustedPathOnly,
                    pass_len: 0u8,
                    workspace_visible: false,
                    ..*self
                };
                return SessionUiAction::EnterSealedHalt;
            }
            *self = ProdSessionState {
                auth_mode: AuthMode::Unlocked,
                display_mode: DisplayMode::Unlocked,
                kbd_sink: KbdSink::WorkspaceFocused,
                session_gen: self.session_gen + 1u64,
                failed_attempts: 0u8,
                pass_len: 0u8,
                workspace_visible: true,
                ..*self
            };
            SessionUiAction::EnterUnlockedStudio
        } else {
            let next_fails = self.failed_attempts + 1u8;
            if next_fails >= MAX_ONLINE_PIN_FAILS {
                *self = ProdSessionState {
                    auth_mode: AuthMode::SealedHalt,
                    display_mode: DisplayMode::Locked,
                    kbd_sink: KbdSink::KernelTrustedPathOnly,
                    failed_attempts: next_fails,
                    pass_len: 0u8,
                    workspace_visible: false,
                    ..*self
                };
                SessionUiAction::EnterSealedHalt
            } else {
                *self = ProdSessionState {
                    auth_mode: AuthMode::Locked,
                    display_mode: DisplayMode::Locked,
                    kbd_sink: KbdSink::KernelTrustedPathOnly,
                    failed_attempts: next_fails,
                    pass_len: 0u8,
                    workspace_visible: false,
                    ..*self
                };
                SessionUiAction::ShowAuthReject
            }
        }
    }

    pub open spec fn spec_super_l_admitted(self, origin: InputOrigin, receipt_gen: u64) -> bool {
        origin.is_physical_spec()
            && self.auth_mode_spec() != AuthMode::SealedHalt
            && !self.reboot_requested_spec()
            && receipt_gen == self.session_gen_spec()
    }

    /// Physical `Super+L` / `Ctrl+Alt+L` atomic lock barrier transition.
    /// Consumes a non-`Copy` hardware `DisplayLockReceipt` matching `self.session_gen` AND
    /// requires `origin.is_physical()` (synthetic events are mathematically rejected!).
    #[inline(never)]
    pub fn on_physical_super_l(
        &mut self,
        origin: InputOrigin,
        receipt: DisplayLockReceipt,
    ) -> (ok: bool)
        ensures
            ok <==> old(self).spec_super_l_admitted(origin, receipt.session_gen_spec()),
            !origin.is_physical_spec() ==> (!ok && *final(self) == *old(self)),
            (receipt.session_gen_spec() != old(self).session_gen_spec()) ==> (!ok && *final(self) == *old(self)),
            ok ==> (
                origin.is_physical_spec()
                && !final(self).workspace_visible_spec()
                && final(self).display_mode_spec() == DisplayMode::Locked
                && final(self).kbd_sink_spec() == KbdSink::KernelTrustedPathOnly
                && final(self).pass_len_spec() == 0u8
                && (old(self).session_gen_spec() < u64::MAX ==> (
                    final(self).auth_mode_spec() == AuthMode::Locked
                    && final(self).session_gen_spec() == old(self).session_gen_spec() + 1u64
                ))
            ),
    {
        proof { use_type_invariant(&*self); }
        if !origin.is_physical() {
            return false;
        }
        let is_sealed = match self.auth_mode {
            AuthMode::SealedHalt => true,
            _ => false,
        };
        if is_sealed || self.reboot_requested {
            return false;
        }
        if receipt.session_gen() != self.session_gen {
            return false;
        }
        let next_locks = if self.super_l_locks < u64::MAX {
            self.super_l_locks + 1u64
        } else {
            self.super_l_locks
        };
        if self.session_gen == u64::MAX {
            *self = ProdSessionState {
                auth_mode: AuthMode::SealedHalt,
                display_mode: DisplayMode::Locked,
                kbd_sink: KbdSink::KernelTrustedPathOnly,
                pass_len: 0u8,
                workspace_visible: false,
                super_l_locks: next_locks,
                ..*self
            };
        } else {
            *self = ProdSessionState {
                auth_mode: AuthMode::Locked,
                display_mode: DisplayMode::Locked,
                kbd_sink: KbdSink::KernelTrustedPathOnly,
                session_gen: self.session_gen + 1u64,
                pass_len: 0u8,
                workspace_visible: false,
                super_l_locks: next_locks,
                ..*self
            };
        }
        true
    }

    /// Physical `Ctrl+Alt+Del` / `F12` clean reboot chord. Rejects synthetic origins.
    #[inline(never)]
    pub fn on_reboot_chord(&mut self, origin: InputOrigin) -> (ok: bool)
        ensures
            !origin.is_physical_spec() ==> (!ok && *final(self) == *old(self)),
            ok ==> (
                origin.is_physical_spec()
                && final(self).reboot_requested_spec()
                && !final(self).workspace_visible_spec()
                && final(self).pass_len_spec() == 0u8
                && final(self).kbd_sink_spec() == KbdSink::KernelTrustedPathOnly
            ),
    {
        proof { use_type_invariant(&*self); }
        if !origin.is_physical() {
            return false;
        }
        let next_mode = match self.auth_mode {
            AuthMode::SealedHalt => AuthMode::SealedHalt,
            _ => AuthMode::Locked,
        };
        *self = ProdSessionState {
            auth_mode: next_mode,
            display_mode: DisplayMode::Locked,
            kbd_sink: KbdSink::KernelTrustedPathOnly,
            pass_len: 0u8,
            workspace_visible: false,
            reboot_requested: true,
            ..*self
        };
        true
    }

    /// Layer-0 presentation gate for live Studio workspace updates:
    /// permits painting ONLY while `Unlocked` AND strictly below the 36 px `TrustedBar`.
    #[inline(never)]
    pub fn can_present_studio_rect(&self, rect: DisplayRect) -> (ok: bool)
        ensures
            ok == (
                self.workspace_visible_spec()
                && rect_valid_spec(rect, self.screen_w_spec(), self.screen_h_spec())
                && rect_below_trusted_bar_spec(rect)
            ),
            !self.workspace_visible_spec() ==> !ok,
            rect.y < TRUSTED_BAR_H ==> !ok,
    {
        proof { use_type_invariant(self); }
        if !self.workspace_visible || rect.y < TRUSTED_BAR_H {
            return false;
        }
        rect_valid(rect, self.screen_w, self.screen_h)
    }

    /// Phase 9 Trusted-Path pointer gate: permits routing PS/2 AUX pointer events ONLY when
    /// `Unlocked` (`workspace_visible`) AND strictly below the `36 px` Layer-0 `TrustedBar`.
    #[inline(never)]
    pub fn can_route_pointer(&self, py: u16) -> (ok: bool)
        ensures
            ok == (self.workspace_visible_spec() && !self.reboot_requested_spec() && (py as u32) >= TRUSTED_BAR_H),
            self.auth_mode_spec() != AuthMode::Unlocked ==> !ok,
            (py as u32) < TRUSTED_BAR_H ==> !ok,
    {
        proof { use_type_invariant(self); }
        self.workspace_visible && !self.reboot_requested && (py as u32) >= TRUSTED_BAR_H
    }
}

// ===========================================================================
// Cross-Crate Composition with `sys_theorem_v2` & Standalone Security Theorems
// ===========================================================================

pub open spec fn spec_session_couples_posture(s: ProdSessionState, p: WorkstationPosture) -> bool {
    &&& spec_system_invariants(p)
    &&& s.screen_w_spec() == p.screen_w
    &&& s.screen_h_spec() == p.screen_h
    &&& s.display_mode_spec() == p.display_mode
    &&& s.session_gen_spec() == p.session_gen
    &&& s.workspace_visible_spec() == p.session_active
}

pub proof fn theorem_locked_zero_workspace_exposure(tracked s: &ProdSessionState, rect: DisplayRect)
    requires
        s.auth_mode_spec() != AuthMode::Unlocked,
    ensures
        !(s.workspace_visible_spec()
            && rect_valid_spec(rect, s.screen_w_spec(), s.screen_h_spec())
            && rect_below_trusted_bar_spec(rect)),
{
    use_type_invariant(s);
}

pub proof fn theorem_synthetic_cannot_spoof_super_l(
    s: ProdSessionState,
    origin: InputOrigin,
    receipt_gen: u64,
)
    requires
        !origin.is_physical_spec(),
    ensures
        !s.spec_super_l_admitted(origin, receipt_gen),
{
}

pub proof fn theorem_five_fails_locks_out(tracked s: &ProdSessionState)
    requires
        s.failed_attempts_spec() >= MAX_ONLINE_PIN_FAILS,
    ensures
        s.auth_mode_spec() == AuthMode::SealedHalt,
        !s.workspace_visible_spec(),
        s.kbd_sink_spec() == KbdSink::KernelTrustedPathOnly,
{
    use_type_invariant(s);
}

pub proof fn theorem_session_couples_sys_theorem(tracked s: &ProdSessionState, p: WorkstationPosture)
    requires
        spec_session_couples_posture(*s, p),
        s.auth_mode_spec() != AuthMode::Unlocked,
    ensures
        !p.session_active,
        p.display_mode == DisplayMode::Locked,
        p.wm_pixel_caps == 0u16,
        p.ai_pixel_caps == 0u16,
        p.vault_clear_bytes_on_disk == 0u64,
{
    use_type_invariant(s);
}

pub proof fn theorem_pointer_never_bypasses_lock_or_bar(
    tracked s: &ProdSessionState,
    py: u16,
)
    requires
        s.auth_mode_spec() != AuthMode::Unlocked || (py as u32) < TRUSTED_BAR_H,
    ensures
        !(s.workspace_visible_spec() && !s.reboot_requested_spec() && (py as u32) >= TRUSTED_BAR_H),
{
    use_type_invariant(s);
}

pub struct CompositorHealthState {
    faulted: bool,
    fault_count: u32,
    last_trap_vec: u64,
    compositor_gen: u64,
}

impl CompositorHealthState {
    #[verifier::type_invariant]
    closed spec fn inv(self) -> bool {
        &&& self.compositor_gen >= 1u64
        &&& (self.faulted ==> self.fault_count >= 1u32)
    }

    pub closed spec fn faulted_spec(self) -> bool { self.faulted }
    pub closed spec fn fault_count_spec(self) -> u32 { self.fault_count }
    pub closed spec fn last_trap_vec_spec(self) -> u64 { self.last_trap_vec }
    pub closed spec fn compositor_gen_spec(self) -> u64 { self.compositor_gen }

    #[inline(never)]
    pub fn new_healthy() -> (s: Self)
        ensures
            !s.faulted_spec(),
            s.fault_count_spec() == 0u32,
            s.last_trap_vec_spec() == 0u64,
            s.compositor_gen_spec() == 1u64,
    {
        CompositorHealthState {
            faulted: false,
            fault_count: 0u32,
            last_trap_vec: 0u64,
            compositor_gen: 1u64,
        }
    }

    pub fn is_faulted(&self) -> (f: bool)
        ensures f == self.faulted_spec(),
    {
        self.faulted
    }

    pub fn fault_count(&self) -> (n: u32)
        ensures n == self.fault_count_spec(),
    {
        self.fault_count
    }

    pub fn last_trap_vec(&self) -> (v: u64)
        ensures v == self.last_trap_vec_spec(),
    {
        self.last_trap_vec
    }

    pub fn compositor_gen(&self) -> (g: u64)
        ensures g == self.compositor_gen_spec(), g >= 1u64,
    {
        proof { use_type_invariant(self); }
        self.compositor_gen
    }

    /// Transitions Ring-3 `Dom 5` (`DisplayServer`) into quarantined fallback on ANY non-syscall trap.
    #[inline(never)]
    pub fn on_dom5_trap(&mut self, trap_vec: u64)
        ensures
            trap_vec != 0x80u64 ==> (
                final(self).faulted_spec()
                && final(self).last_trap_vec_spec() == trap_vec
                && final(self).fault_count_spec() >= 1u32
            ),
            trap_vec == 0x80u64 ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if trap_vec != 0x80u64 {
            let next_cnt: u32 = if self.fault_count < u32::MAX { self.fault_count + 1u32 } else { u32::MAX };
            *self = CompositorHealthState {
                faulted: true,
                fault_count: next_cnt,
                last_trap_vec: trap_vec,
                compositor_gen: self.compositor_gen,
            };
        }
    }

    /// Re-admits a freshly re-staged clean `Dom 5` compositor after explicit recovery.
    #[inline(never)]
    pub fn recover_dom5(&mut self)
        ensures
            !final(self).faulted_spec(),
            final(self).compositor_gen_spec() >= old(self).compositor_gen_spec(),
    {
        proof { use_type_invariant(&*self); }
        let next_gen: u64 = if self.compositor_gen < u64::MAX {
            self.compositor_gen + 1u64
        } else {
            self.compositor_gen
        };
        *self = CompositorHealthState {
            faulted: false,
            fault_count: self.fault_count,
            last_trap_vec: self.last_trap_vec,
            compositor_gen: next_gen,
        };
    }

    /// Layer-0 `DisplayGate` admission check for Ring-3 `Dom 5` surface blits:
    /// refuses ALL blits while `Dom 5` is faulted OR if `rect` overlaps the `36 px` `TrustedBar`.
    #[inline(never)]
    pub fn can_blit_dom5_surface(&self, rect: DisplayRect, sw: u32, sh: u32) -> (ok: bool)
        ensures
            ok == (!self.faulted_spec() && rect_valid_spec(rect, sw, sh) && rect_below_trusted_bar_spec(rect)),
            self.faulted_spec() ==> !ok,
            rect.y < TRUSTED_BAR_H ==> !ok,
    {
        proof { use_type_invariant(self); }
        if self.faulted || rect.y < TRUSTED_BAR_H {
            return false;
        }
        rect_valid(rect, sw, sh)
    }
}

pub proof fn theorem_wm_layout_never_touches_bar(r: WmLayoutRects, sw: u32, sh: u32)
    requires
        spec_wm_layout_valid(r, sw, sh),
    ensures
        r.left.y >= TRUSTED_BAR_H,
        r.vp.y >= TRUSTED_BAR_H,
        r.shell.y >= TRUSTED_BAR_H,
        rects_disjoint_spec(r.left, r.vp),
        rects_disjoint_spec(r.left, r.shell),
        rects_disjoint_spec(r.vp, r.shell),
{
}

pub proof fn theorem_dom5_crash_cannot_corrupt_bar_or_block_lock(
    tracked s: &ProdSessionState,
    tracked c: &CompositorHealthState,
    rect: DisplayRect,
)
    requires
        c.faulted_spec(),
    ensures
        !(!c.faulted_spec() && rect_valid_spec(rect, s.screen_w_spec(), s.screen_h_spec()) && rect_below_trusted_bar_spec(rect)),
        s.session_gen_spec() >= 1u64,
{
    use_type_invariant(s);
    use_type_invariant(c);
}

pub const PROD_SURF_RING_MAX_PAGES: usize = 12usize;

pub open spec fn spec_multipage_ring_admitted(src_dom: u8, dst_dom: u8, pages: usize) -> bool {
    src_dom == 3u8 && dst_dom == 5u8 && pages >= 1usize && pages <= PROD_SURF_RING_MAX_PAGES
}

#[inline(never)]
pub fn validate_multipage_ring_transfer(src_dom: u8, dst_dom: u8, pages: usize) -> (ok: bool)
    ensures
        ok == spec_multipage_ring_admitted(src_dom, dst_dom, pages),
        (dst_dom == 4u8 || dst_dom == 6u8) ==> !ok,
        (pages == 0usize || pages > PROD_SURF_RING_MAX_PAGES) ==> !ok,
{
    src_dom == 3u8 && dst_dom == 5u8 && pages >= 1usize && pages <= PROD_SURF_RING_MAX_PAGES
}

pub proof fn theorem_multipage_ring_confines_pixels_to_dom3_dom5(src_dom: u8, dst_dom: u8, pages: usize)
    requires
        spec_multipage_ring_admitted(src_dom, dst_dom, pages),
    ensures
        src_dom == 3u8,
        dst_dom == 5u8,
        dst_dom != 4u8,
        dst_dom != 6u8,
        pages * 4096usize <= 49152usize,
{
}

pub proof fn theorem_session_v2_non_vacuous()
    ensures
        spec_is_printable_ascii(b'c'),
        !spec_is_printable_ascii(13u8),
        spec_classify_key_event(KeyEvent { code: 0x1Cu8, ascii: 13u8, mods: 0u8, extended: false }) == SessionKeyCmd::Submit,
        spec_classify_key_event(KeyEvent { code: 0x0Eu8, ascii: 8u8, mods: 0u8, extended: false }) == SessionKeyCmd::Backspace,
        spec_classify_key_event(KeyEvent { code: 0x2Eu8, ascii: b'c', mods: 0u8, extended: false }) == SessionKeyCmd::Printable(b'c'),
        spec_classify_unlocked_key(KeyEvent { code: 0x0Fu8, ascii: 9u8, mods: 0u8, extended: false }) == UNLOCKED_KEY_TAB,
        spec_classify_unlocked_key(KeyEvent { code: 0x13u8, ascii: b'r', mods: 4u8, extended: false }) == UNLOCKED_KEY_CTRL_R,
        spec_classify_unlocked_key(KeyEvent { code: 0x2Cu8, ascii: b'z', mods: 4u8, extended: false }) == UNLOCKED_KEY_CTRL_Z,
        spec_classify_unlocked_key(KeyEvent { code: kbd_ps2::UP, ascii: 0u8, mods: 0u8, extended: true }) == UNLOCKED_KEY_UP,
        spec_classify_unlocked_key(KeyEvent { code: kbd_ps2::END, ascii: 0u8, mods: 0u8, extended: true }) == UNLOCKED_KEY_END,
        spec_classify_unlocked_key(KeyEvent { code: kbd_ps2::DELETE, ascii: 0u8, mods: 0u8, extended: true }) == UNLOCKED_KEY_DELETE,
{
    assert((0u8 & 12u8) == 0u8) by (bit_vector);
    assert((4u8 & 12u8) == 4u8) by (bit_vector);
}

} // verus!
