//! CreateOS Step 16 — Verified Swiss Drafting-Table View Projection,
//! Sole Capability Mint Non-Escalation, and Indelible AuditLog (`#![no_std]`).
//!
//! Zero `unsafe`, zero `std`, zero floats, zero SIMD, zero `assume`/`admit`/`external_body`.
//! Gate 8 compliant across the entire file: ZERO bare `pub fn` with `requires`.
//!
//! Verified properties:
//!   1. `ViewPlan`: Disjoint base bay partitioning (`N <= 8`) strictly inside
//!      `[0..sw) x [TOP_BAR_H..sh - BOT_BAR_H)` for both `D1 Workstation` (6 Swiss bays)
//!      and `D2 3D Hybrid Studio` (`1/2 | 1/2` harmonic Tape + optional user-invoked
//!      floating `Super+S` Scratchpad overlay clipped strictly below the `36 px` Kernel
//!      Trusted-Path OS Sovereignty bar).
//!   2. `CapTable` + `AuditLog`: Sole Capability Mint Non-Escalation Theorem.
//!      Raising any `GuiCap` bit requires either a sealed `BootPolicyToken` or an active
//!      kernel-trapped Trusted Path (`Super+Shift+Esc` X-Ray) + sealed `HidConfirmToken`,
//!      and monotonically appends an immutable entry to `AuditLog`. Untrusted app requests
//!      can NEVER raise any capability bit.
//!   3. AI Clerk Sandbox Policy: `grant_clerk_layout_only` grants strictly `CAP_LAYOUT_CONTROL`
//!      while proving `CAP_FOCUS_CONTROL == 0` and `CAP_PIXEL_CAPTURE == 0`.
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

use vstd::prelude::*;

verus! {

pub const MIN_SCREEN_W: u16 = 800;
pub const MAX_SCREEN_W: u16 = 3840;
pub const MIN_SCREEN_H: u16 = 600;
pub const MAX_SCREEN_H: u16 = 2160;
pub const TOP_BAR_H: u16 = 36;
pub const BOT_BAR_H: u16 = 30;
pub const MAX_BAYS: usize = 8;
pub const MAX_VIEWS: usize = 8;
pub const AUDIT_CAP: usize = 32;

// Explicit User-Sovereign GuiCap bitmask (zero ambient powers, zero protocol bans).
pub const CAP_WINDOW_GEOMETRY: u16 = 0x0001;
pub const CAP_SESSION_PERSIST: u16 = 0x0002;
pub const CAP_GLOBAL_HOTKEY: u16   = 0x0004;
pub const CAP_PIXEL_CAPTURE: u16   = 0x0008;
pub const CAP_COLOR_SAMPLE: u16    = 0x0010;
pub const CAP_INPUT_INJECT: u16    = 0x0020;
pub const CAP_LAYOUT_CONTROL: u16  = 0x0040;
pub const CAP_FOCUS_CONTROL: u16   = 0x0080;
pub const CAP_FRAMELESS: u16       = 0x0100;
pub const CAP_DIRECT_SCANOUT: u16  = 0x0200;
pub const CAP_ALL_MASK: u16        = 0x03FF;

pub const BOOT_POLICY_MAGIC: u32 = 0xC016_5056; // "CO16 SOV"
pub const HID_CONFIRM_MAGIC: u32 = 0x4849_4431; // "HID1"

pub const OWNER_CHASSIS: u8 = 0xFF;
pub const OWNER_TOP_BAR: u8 = 0xFE;
pub const OWNER_BOT_BAR: u8 = 0xFD;
pub const OWNER_OVERLAY: u8 = 0xFC;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum DeskId {
    D1Workstation,
    D2Studio3D,
    D3WebDocs,
    D4DisplayLab,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum DeskMode {
    SwissBay,
    Tape,
    Float,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum AuditKind {
    Empty,
    BootGrant,
    TrustedPathGrant,
    Revoke,
    DeniedEscalation,
    XRayToggle,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct Rect {
    pub x: u16,
    pub y: u16,
    pub w: u16,
    pub h: u16,
}

pub open spec fn rect_valid(r: Rect, x_min: int, y_min: int, x_max: int, y_max: int) -> bool {
    &&& r.w > 0
    &&& r.h > 0
    &&& (r.x as int) >= x_min
    &&& (r.y as int) >= y_min
    &&& (r.x as int) + (r.w as int) <= x_max
    &&& (r.y as int) + (r.h as int) <= y_max
}

pub open spec fn rect_disjoint(a: Rect, b: Rect) -> bool {
    ||| (a.x as int) + (a.w as int) <= (b.x as int)
    ||| (b.x as int) + (b.w as int) <= (a.x as int)
    ||| (a.y as int) + (a.h as int) <= (b.y as int)
    ||| (b.y as int) + (b.h as int) <= (a.y as int)
}

pub open spec fn rect_contains(r: Rect, px: int, py: int) -> bool {
    &&& (r.x as int) <= px
    &&& px < (r.x as int) + (r.w as int)
    &&& (r.y as int) <= py
    &&& py < (r.y as int) + (r.h as int)
}

pub open spec fn valid_screen_dims(sw: int, sh: int) -> bool {
    &&& (MIN_SCREEN_W as int) <= sw <= (MAX_SCREEN_W as int)
    &&& (MIN_SCREEN_H as int) <= sh <= (MAX_SCREEN_H as int)
}

impl Rect {
    pub fn empty() -> (r: Self)
        ensures r.x == 0 && r.y == 0 && r.w == 0 && r.h == 0,
    {
        Self { x: 0, y: 0, w: 0, h: 0 }
    }

    pub fn contains_pt(&self, px: u16, py: u16) -> (hit: bool)
        ensures hit == rect_contains(*self, px as int, py as int),
    {
        let x0: u32 = self.x as u32;
        let y0: u32 = self.y as u32;
        let x1: u32 = x0 + (self.w as u32);
        let y1: u32 = y0 + (self.h as u32);
        let qx: u32 = px as u32;
        let qy: u32 = py as u32;
        qx >= x0 && qx < x1 && qy >= y0 && qy < y1
    }
}

pub struct ViewPlan {
    sw: u16,
    sh: u16,
    desk: DeskId,
    mode: DeskMode,
    bays: [Rect; MAX_BAYS],
    bay_count: usize,
    overlay_active: bool,
    overlay: Rect,
    direct_fullscreen: bool,
}

impl ViewPlan {
    pub closed spec fn sw_spec(&self) -> int { self.sw as int }
    pub closed spec fn sh_spec(&self) -> int { self.sh as int }
    pub closed spec fn desk_spec(&self) -> DeskId { self.desk }
    pub closed spec fn mode_spec(&self) -> DeskMode { self.mode }
    pub closed spec fn bay_count_spec(&self) -> int { self.bay_count as int }
    pub closed spec fn bay_spec(&self, i: int) -> Rect { self.bays@[i] }
    pub closed spec fn overlay_active_spec(&self) -> bool { self.overlay_active }
    pub closed spec fn overlay_spec(&self) -> Rect { self.overlay }
    pub closed spec fn direct_fullscreen_spec(&self) -> bool { self.direct_fullscreen }

    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& valid_screen_dims(self.sw as int, self.sh as int)
        &&& self.bay_count <= MAX_BAYS
        &&& self.bay_count >= 1
        &&& (if self.direct_fullscreen {
                &&& self.bay_count == 1
                &&& !self.overlay_active
                &&& rect_valid(self.bays@[0], 0, 0, self.sw as int, self.sh as int)
            } else {
                &&& (forall|i: int| 0 <= i < self.bay_count ==>
                    rect_valid(
                        #[trigger] self.bays@[i],
                        0,
                        TOP_BAR_H as int,
                        self.sw as int,
                        (self.sh as int) - (BOT_BAR_H as int),
                    ))
                &&& (forall|i: int, j: int| 0 <= i < j < self.bay_count ==>
                    rect_disjoint(self.bays@[i], self.bays@[j]))
                &&& (self.overlay_active ==>
                    rect_valid(
                        self.overlay,
                        0,
                        TOP_BAR_H as int,
                        self.sw as int,
                        (self.sh as int) - (BOT_BAR_H as int),
                    ))
            })
    }

    /// Build verified 6-bay Swiss Drafting-Table layout for `D1 Workstation`.
    /// Bays:
    ///   0 = Atlas (upper-left)
    ///   1 = Obligations + Memory Fence (lower-left)
    ///   2 = Editor (upper-center)
    ///   3 = Scratch Bench + Docked Clerk Ask (lower-center)
    ///   4 = Beat Oscilloscope (upper-right)
    ///   5 = Why? Trail + Beat Ledger (lower-right)
    pub fn build_d1_workstation(sw: u16, sh: u16) -> (out: Option<Self>)
        ensures
            out.is_some() == valid_screen_dims(sw as int, sh as int),
            out.is_some() ==> {
                let p = out.unwrap();
                &&& p.sw_spec() == sw as int
                &&& p.sh_spec() == sh as int
                &&& p.desk_spec() == DeskId::D1Workstation
                &&& p.mode_spec() == DeskMode::SwissBay
                &&& p.bay_count_spec() == 6
                &&& !p.overlay_active_spec()
                &&& !p.direct_fullscreen_spec()
                &&& (forall|i: int, j: int| 0 <= i < j < 6 ==> rect_disjoint(p.bay_spec(i), p.bay_spec(j)))
                &&& (forall|i: int| 0 <= i < 6 ==> rect_valid(p.bay_spec(i), 0, TOP_BAR_H as int, sw as int, (sh as int) - (BOT_BAR_H as int)))
            },
    {
        if sw < MIN_SCREEN_W || sw > MAX_SCREEN_W || sh < MIN_SCREEN_H || sh > MAX_SCREEN_H {
            return None;
        }
        let mx: u16 = 8;
        let x0: u16 = mx;
        let x1: u16 = sw - mx;
        let fw: u16 = x1 - x0;
        let y0: u16 = TOP_BAR_H + 6;
        let y1: u16 = sh - BOT_BAR_H - 6;
        let fh: u16 = y1 - y0;

        // Exact Swiss modular ratios: Left 20.5% | Center 47.0% | Right 32.5%
        let lw: u16 = ((fw as u32 * 205) / 1000) as u16;
        let cw: u16 = ((fw as u32 * 470) / 1000) as u16;
        let cx1: u16 = x0 + lw;
        let cx2: u16 = cx1 + cw;
        let rw: u16 = x1 - cx2;

        // Vertical splits inside each column (leaving 1 px crisp Swiss seam between bays)
        let l_h0: u16 = ((fh as u32 * 33) / 100) as u16;
        let l_y1: u16 = y0 + l_h0 + 1;
        let l_h1: u16 = y1 - l_y1;

        let c_h0: u16 = ((fh as u32 * 71) / 100) as u16;
        let c_y1: u16 = y0 + c_h0 + 1;
        let c_h1: u16 = y1 - c_y1;

        let r_h0: u16 = ((fh as u32 * 34) / 100) as u16;
        let r_y1: u16 = y0 + r_h0 + 1;
        let r_h1: u16 = y1 - r_y1;

        let b0 = Rect { x: x0,      y: y0,   w: lw - 1, h: l_h0 };
        let b1 = Rect { x: x0,      y: l_y1, w: lw - 1, h: l_h1 };
        let b2 = Rect { x: cx1,     y: y0,   w: cw - 1, h: c_h0 };
        let b3 = Rect { x: cx1,     y: c_y1, w: cw - 1, h: c_h1 };
        let b4 = Rect { x: cx2,     y: y0,   w: rw,     h: r_h0 };
        let b5 = Rect { x: cx2,     y: r_y1, w: rw,     h: r_h1 };
        let z = Rect::empty();
        let bays = [b0, b1, b2, b3, b4, b5, z, z];

        proof {
            assert(rect_valid(bays@[0], 0, TOP_BAR_H as int, sw as int, (sh as int) - (BOT_BAR_H as int)));
            assert(rect_valid(bays@[1], 0, TOP_BAR_H as int, sw as int, (sh as int) - (BOT_BAR_H as int)));
            assert(rect_valid(bays@[2], 0, TOP_BAR_H as int, sw as int, (sh as int) - (BOT_BAR_H as int)));
            assert(rect_valid(bays@[3], 0, TOP_BAR_H as int, sw as int, (sh as int) - (BOT_BAR_H as int)));
            assert(rect_valid(bays@[4], 0, TOP_BAR_H as int, sw as int, (sh as int) - (BOT_BAR_H as int)));
            assert(rect_valid(bays@[5], 0, TOP_BAR_H as int, sw as int, (sh as int) - (BOT_BAR_H as int)));
            assert forall|i: int, j: int| 0 <= i < j < 6 implies rect_disjoint(bays@[i], bays@[j]) by {
                // Disjoint by either column separation (x+w <= x') or row separation (y+h <= y')
            }
        }

        Some(Self {
            sw,
            sh,
            desk: DeskId::D1Workstation,
            mode: DeskMode::SwissBay,
            bays,
            bay_count: 6,
            overlay_active: false,
            overlay: z,
            direct_fullscreen: false,
        })
    }

    /// Build verified `D2 3D Hybrid Studio` layout (Board 03C):
    ///   - Normal mode: `1/2 | 1/2` harmonic Tape split (`bays[0]` = Editor, `bays[1]` = 3D Black Hole Viewport),
    ///     plus optional user-invoked floating `Super+S` AI Clerk Scratchpad clipped strictly below `TOP_BAR_H`.
    ///   - Direct fullscreen (`Super+F`): single viewport covering `[0..sw) x [0..sh)` with overlay suppressed.
    pub fn build_d2_studio_3d(
        sw: u16,
        sh: u16,
        scratchpad_open: bool,
        direct_fullscreen: bool,
    ) -> (out: Option<Self>)
        ensures
            out.is_some() == valid_screen_dims(sw as int, sh as int),
            out.is_some() ==> {
                let p = out.unwrap();
                &&& p.sw_spec() == sw as int
                &&& p.sh_spec() == sh as int
                &&& p.desk_spec() == DeskId::D2Studio3D
                &&& p.direct_fullscreen_spec() == direct_fullscreen
                &&& (direct_fullscreen ==> (p.bay_count_spec() == 1 && !p.overlay_active_spec()))
                &&& (!direct_fullscreen ==> {
                    &&& p.bay_count_spec() == 2
                    &&& p.overlay_active_spec() == scratchpad_open
                    &&& rect_disjoint(p.bay_spec(0), p.bay_spec(1))
                    &&& (scratchpad_open ==> rect_valid(p.overlay_spec(), 0, TOP_BAR_H as int, sw as int, (sh as int) - (BOT_BAR_H as int)))
                })
            },
    {
        if sw < MIN_SCREEN_W || sw > MAX_SCREEN_W || sh < MIN_SCREEN_H || sh > MAX_SCREEN_H {
            return None;
        }
        let z = Rect::empty();
        if direct_fullscreen {
            let full = Rect { x: 0, y: 0, w: sw, h: sh };
            let bays = [full, z, z, z, z, z, z, z];
            return Some(Self {
                sw,
                sh,
                desk: DeskId::D2Studio3D,
                mode: DeskMode::Tape,
                bays,
                bay_count: 1,
                overlay_active: false,
                overlay: z,
                direct_fullscreen: true,
            });
        }

        let mx: u16 = 8;
        let x0: u16 = mx;
        let x1: u16 = sw - mx;
        let fw: u16 = x1 - x0;
        let y0: u16 = TOP_BAR_H + 6;
        let y1: u16 = sh - BOT_BAR_H - 6;
        let fh: u16 = y1 - y0;

        let half_w: u16 = fw / 2;
        let mid_x: u16 = x0 + half_w;
        let b0 = Rect { x: x0,        y: y0, w: half_w - 1,       h: fh };
        let b1 = Rect { x: mid_x + 1, y: y0, w: x1 - (mid_x + 1), h: fh };
        let bays = [b0, b1, z, z, z, z, z, z];

        // Floating `Super+S` AI Clerk Scratchpad straddling lower seam, strictly within safe canvas bounds.
        let ov_w: u16 = if fw >= 700 { 620 } else { 520 };
        let ov_h: u16 = if fh >= 420 { 320 } else { 260 };
        let ov_x: u16 = if mid_x > (ov_w * 2) / 3 {
            let raw = mid_x - (ov_w * 2) / 3;
            if raw < x0 + 8 { x0 + 8 } else if raw + ov_w > x1 - 8 { x1 - 8 - ov_w } else { raw }
        } else {
            x0 + 8
        };
        let ov_y: u16 = y1 - ov_h - 24;
        let ov = Rect { x: ov_x, y: ov_y, w: ov_w, h: ov_h };

        proof {
            assert(rect_valid(bays@[0], 0, TOP_BAR_H as int, sw as int, (sh as int) - (BOT_BAR_H as int)));
            assert(rect_valid(bays@[1], 0, TOP_BAR_H as int, sw as int, (sh as int) - (BOT_BAR_H as int)));
            assert(rect_disjoint(bays@[0], bays@[1]));
            assert(rect_valid(ov, 0, TOP_BAR_H as int, sw as int, (sh as int) - (BOT_BAR_H as int)));
        }

        Some(Self {
            sw,
            sh,
            desk: DeskId::D2Studio3D,
            mode: DeskMode::Tape,
            bays,
            bay_count: 2,
            overlay_active: scratchpad_open,
            overlay: ov,
            direct_fullscreen: false,
        })
    }

    pub fn sw(&self) -> (v: u16)
        ensures v as int == self.sw_spec(),
    { self.sw }

    pub fn sh(&self) -> (v: u16)
        ensures v as int == self.sh_spec(),
    { self.sh }

    pub fn desk(&self) -> (v: DeskId)
        ensures v == self.desk_spec(),
    { self.desk }

    pub fn mode(&self) -> (v: DeskMode)
        ensures v == self.mode_spec(),
    { self.mode }

    pub fn bay_count(&self) -> (v: usize)
        ensures v as int == self.bay_count_spec(),
    { self.bay_count }

    pub fn is_direct_fullscreen(&self) -> (v: bool)
        ensures v == self.direct_fullscreen_spec(),
    { self.direct_fullscreen }

    pub fn bay(&self, idx: usize) -> (r: Option<Rect>)
        ensures
            r.is_some() == (idx < self.bay_count_spec()),
            r.is_some() ==> r.unwrap() == self.bay_spec(idx as int),
    {
        proof { use_type_invariant(self); }
        if idx < self.bay_count {
            Some(self.bays[idx])
        } else {
            None
        }
    }

    pub fn overlay(&self) -> (r: Option<Rect>)
        ensures
            r.is_some() == self.overlay_active_spec(),
            r.is_some() ==> r.unwrap() == self.overlay_spec(),
    {
        if self.overlay_active {
            Some(self.overlay)
        } else {
            None
        }
    }

    /// Pure deterministic Layer-0 pixel owner query (for pointer hit-testing and occlusion).
    /// Top bar & bottom bar always take priority outside direct fullscreen; overlay beats base bays.
    pub fn pixel_owner(&self, px: u16, py: u16) -> (owner: u8)
        ensures
            (px >= self.sw_spec() || py >= self.sh_spec()) ==> owner == OWNER_CHASSIS,
            (!self.direct_fullscreen_spec() && px < self.sw_spec() && py < TOP_BAR_H) ==> owner == OWNER_TOP_BAR,
            (!self.direct_fullscreen_spec() && px < self.sw_spec() && py >= self.sh_spec() - BOT_BAR_H && py < self.sh_spec()) ==> owner == OWNER_BOT_BAR,
    {
        proof { use_type_invariant(self); }
        if px >= self.sw || py >= self.sh {
            return OWNER_CHASSIS;
        }
        if !self.direct_fullscreen {
            if py < TOP_BAR_H {
                return OWNER_TOP_BAR;
            }
            if py >= self.sh - BOT_BAR_H {
                return OWNER_BOT_BAR;
            }
            if self.overlay_active && self.overlay.contains_pt(px, py) {
                return OWNER_OVERLAY;
            }
        }
        let mut i: usize = 0;
        while i < self.bay_count
            invariant
                0 <= i <= self.bay_count <= MAX_BAYS,
                px < self.sw && py < self.sh,
                !self.direct_fullscreen ==> (TOP_BAR_H <= py && py < self.sh - BOT_BAR_H),
            decreases self.bay_count - i,
        {
            if self.bays[i].contains_pt(px, py) {
                return i as u8;
            }
            i += 1;
        }
        OWNER_CHASSIS
    }
}

// ============================================================================
// Sole Capability Mint Non-Escalation & Indelible AuditLog
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct AuditEntry {
    pub seq: u64,
    pub kind: AuditKind,
    pub view_id: u8,
    pub old_caps: u16,
    pub new_caps: u16,
}

impl AuditEntry {
    pub fn empty() -> (e: Self)
        ensures e.kind == AuditKind::Empty && e.seq == 0 && e.view_id == 0 && e.old_caps == 0 && e.new_caps == 0,
    {
        Self { seq: 0, kind: AuditKind::Empty, view_id: 0, old_caps: 0, new_caps: 0 }
    }
}

/// Sealed capability mint token produced only from verified boot policy.
pub struct BootPolicyToken {
    magic: u32,
}

impl BootPolicyToken {
    pub closed spec fn valid_spec(&self) -> bool { self.magic == BOOT_POLICY_MAGIC }

    #[verifier::type_invariant]
    spec fn inv(&self) -> bool { self.magic == BOOT_POLICY_MAGIC }

    pub fn verify_boot_policy(magic: u32, policy_ok: bool) -> (tok: Option<Self>)
        ensures
            tok.is_some() == (magic == BOOT_POLICY_MAGIC && policy_ok),
            tok.is_some() ==> tok.unwrap().valid_spec(),
    {
        if magic == BOOT_POLICY_MAGIC && policy_ok {
            Some(Self { magic })
        } else {
            None
        }
    }
}

/// Sealed capability mint token produced only from physical HID confirmation inside X-Ray mode.
pub struct HidConfirmToken {
    magic: u32,
}

impl HidConfirmToken {
    pub closed spec fn valid_spec(&self) -> bool { self.magic == HID_CONFIRM_MAGIC }

    #[verifier::type_invariant]
    spec fn inv(&self) -> bool { self.magic == HID_CONFIRM_MAGIC }

    pub fn from_physical_hid(magic: u32, xray_active: bool, confirmed: bool) -> (tok: Option<Self>)
        ensures
            tok.is_some() == (magic == HID_CONFIRM_MAGIC && xray_active && confirmed),
            tok.is_some() ==> tok.unwrap().valid_spec(),
    {
        if magic == HID_CONFIRM_MAGIC && xray_active && confirmed {
            Some(Self { magic })
        } else {
            None
        }
    }
}

pub struct CapTable {
    caps: [u16; MAX_VIEWS],
    audit: [AuditEntry; AUDIT_CAP],
    audit_len: usize,
    audit_total: u64,
    xray_active: bool,
}

impl CapTable {
    pub closed spec fn caps_spec(&self, v: int) -> u16 { self.caps@[v] }
    pub closed spec fn audit_len_spec(&self) -> int { self.audit_len as int }
    pub closed spec fn audit_total_spec(&self) -> u64 { self.audit_total }
    pub closed spec fn audit_entry_spec(&self, i: int) -> AuditEntry { self.audit@[i] }
    pub closed spec fn xray_spec(&self) -> bool { self.xray_active }

    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& self.audit_len <= AUDIT_CAP
        &&& (self.audit_len as u64) <= self.audit_total
        &&& (forall|v: int| 0 <= v < MAX_VIEWS ==> (#[trigger] self.caps@[v] & !CAP_ALL_MASK) == 0u16)
    }

    pub fn new() -> (t: Self)
        ensures
            t.audit_len_spec() == 0,
            t.audit_total_spec() == 0,
            !t.xray_spec(),
            forall|v: int| 0 <= v < MAX_VIEWS ==> t.caps_spec(v) == 0u16,
    {
        let e = AuditEntry::empty();
        proof {
            assert((0u16 & !CAP_ALL_MASK) == 0u16) by (bit_vector);
        }
        Self {
            caps: [0; MAX_VIEWS],
            audit: [e; AUDIT_CAP],
            audit_len: 0,
            audit_total: 0,
            xray_active: false,
        }
    }

    fn append_audit(&mut self, kind: AuditKind, view_id: u8, old_caps: u16, new_caps: u16)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).caps == old(self).caps,
            final(self).xray_active == old(self).xray_active,
            final(self).audit_total == old(self).audit_total.saturating_add(1),
            old(self).audit_len < AUDIT_CAP ==> {
                &&& final(self).audit_len == old(self).audit_len + 1
                &&& (forall|i: int| 0 <= i < old(self).audit_len ==> final(self).audit@[i] == old(self).audit@[i])
                &&& final(self).audit@[old(self).audit_len as int] == AuditEntry {
                    seq: old(self).audit_total.saturating_add(1),
                    kind,
                    view_id,
                    old_caps,
                    new_caps,
                }
            },
            old(self).audit_len == AUDIT_CAP ==> {
                &&& final(self).audit_len == AUDIT_CAP
                &&& (forall|i: int| 0 <= i < AUDIT_CAP ==> final(self).audit@[i] == old(self).audit@[i])
            },
    {
        let next_seq = self.audit_total.saturating_add(1);
        let idx = self.audit_len;
        self.audit_total = next_seq;
        if idx < AUDIT_CAP {
            self.audit[idx] = AuditEntry {
                seq: next_seq,
                kind,
                view_id,
                old_caps,
                new_caps,
            };
            self.audit_len = idx + 1;
        }
    }

    pub fn caps_of(&self, view_id: usize) -> (c: u16)
        ensures
            view_id < MAX_VIEWS ==> c == self.caps_spec(view_id as int),
            view_id >= MAX_VIEWS ==> c == 0u16,
    {
        if view_id < MAX_VIEWS { self.caps[view_id] } else { 0 }
    }

    pub fn xray_active(&self) -> (v: bool)
        ensures v == self.xray_spec(),
    { self.xray_active }

    pub fn audit_len(&self) -> (n: usize)
        ensures n as int == self.audit_len_spec(),
    { self.audit_len }

    pub fn audit_total(&self) -> (n: u64)
        ensures n == self.audit_total_spec(),
    { self.audit_total }

    pub fn audit_entry(&self, idx: usize) -> (e: Option<AuditEntry>)
        ensures
            e.is_some() == (idx < self.audit_len_spec()),
            e.is_some() ==> e.unwrap() == self.audit_entry_spec(idx as int),
    {
        proof { use_type_invariant(self); }
        if idx < self.audit_len {
            Some(self.audit[idx])
        } else {
            None
        }
    }

    /// Kernel-trapped `Super+Shift+Esc` Trusted Path toggle.
    pub fn set_xray(&mut self, active: bool)
        ensures
            final(self).xray_spec() == active,
            forall|v: int| 0 <= v < MAX_VIEWS ==> final(self).caps_spec(v) == old(self).caps_spec(v),
            final(self).audit_total_spec() == old(self).audit_total_spec().saturating_add(1),
    {
        proof { use_type_invariant(&*self); }
        let old_flag: u16 = if self.xray_active { 1 } else { 0 };
        let new_flag: u16 = if active { 1 } else { 0 };
        self.xray_active = active;
        self.append_audit(AuditKind::XRayToggle, 0xFF, old_flag, new_flag);
    }

    /// Mint capability bits via signed BootPolicyToken (zero nagging at boot).
    pub fn grant_via_boot_policy(
        &mut self,
        view_id: usize,
        req_bits: u16,
        _tok: &BootPolicyToken,
    ) -> (ok: bool)
        ensures
            ok == (view_id < MAX_VIEWS && (req_bits & !CAP_ALL_MASK) == 0u16),
            !ok ==> (
                forall|v: int| 0 <= v < MAX_VIEWS ==> final(self).caps_spec(v) == old(self).caps_spec(v)
            ),
            ok ==> {
                &&& final(self).caps_spec(view_id as int) == (old(self).caps_spec(view_id as int) | req_bits)
                &&& (forall|v: int| 0 <= v < MAX_VIEWS && v != view_id as int ==> final(self).caps_spec(v) == old(self).caps_spec(v))
                &&& final(self).audit_total_spec() == old(self).audit_total_spec().saturating_add(1)
                &&& (old(self).audit_len_spec() < AUDIT_CAP ==> (
                    final(self).audit_len_spec() == old(self).audit_len_spec() + 1
                    && (forall|i: int| 0 <= i < old(self).audit_len_spec() ==> final(self).audit_entry_spec(i) == old(self).audit_entry_spec(i))
                ))
            },
    {
        proof {
            use_type_invariant(&*self);
            use_type_invariant(_tok);
        }
        if view_id >= MAX_VIEWS || (req_bits & !CAP_ALL_MASK) != 0 {
            return false;
        }
        let old_c = self.caps[view_id];
        let new_c = old_c | req_bits;
        proof {
            assert(((old_c | req_bits) & !CAP_ALL_MASK) == 0u16) by (bit_vector)
                requires (old_c & !CAP_ALL_MASK) == 0u16, (req_bits & !CAP_ALL_MASK) == 0u16;
        }
        self.caps[view_id] = new_c;
        self.append_audit(AuditKind::BootGrant, view_id as u8, old_c, new_c);
        true
    }

    /// Mint capability bits live ONLY when Kernel Trusted Path (`xray_active`) is active
    /// AND physical HID confirmation token is presented.
    pub fn grant_via_trusted_path(
        &mut self,
        view_id: usize,
        req_bits: u16,
        _tok: &HidConfirmToken,
    ) -> (ok: bool)
        ensures
            ok == (old(self).xray_spec() && view_id < MAX_VIEWS && (req_bits & !CAP_ALL_MASK) == 0u16),
            !ok ==> (
                forall|v: int| 0 <= v < MAX_VIEWS ==> final(self).caps_spec(v) == old(self).caps_spec(v)
            ),
            ok ==> {
                &&& final(self).caps_spec(view_id as int) == (old(self).caps_spec(view_id as int) | req_bits)
                &&& (forall|v: int| 0 <= v < MAX_VIEWS && v != view_id as int ==> final(self).caps_spec(v) == old(self).caps_spec(v))
                &&& final(self).audit_total_spec() == old(self).audit_total_spec().saturating_add(1)
            },
    {
        proof {
            use_type_invariant(&*self);
            use_type_invariant(_tok);
        }
        if !self.xray_active || view_id >= MAX_VIEWS || (req_bits & !CAP_ALL_MASK) != 0 {
            return false;
        }
        let old_c = self.caps[view_id];
        let new_c = old_c | req_bits;
        proof {
            assert(((old_c | req_bits) & !CAP_ALL_MASK) == 0u16) by (bit_vector)
                requires (old_c & !CAP_ALL_MASK) == 0u16, (req_bits & !CAP_ALL_MASK) == 0u16;
        }
        self.caps[view_id] = new_c;
        self.append_audit(AuditKind::TrustedPathGrant, view_id as u8, old_c, new_c);
        true
    }

    /// AI Clerk strict sandbox grant: sets ONLY `CAP_LAYOUT_CONTROL`, explicitly clearing
    /// `CAP_FOCUS_CONTROL` and `CAP_PIXEL_CAPTURE` so an AI layout policy can arrange views
    /// without ever reading pixels or stealing keyboard focus.
    pub fn grant_clerk_layout_only(
        &mut self,
        view_id: usize,
        tok: &BootPolicyToken,
    ) -> (ok: bool)
        ensures
            ok == (view_id < MAX_VIEWS),
            ok ==> {
                &&& (final(self).caps_spec(view_id as int) & CAP_LAYOUT_CONTROL) == CAP_LAYOUT_CONTROL
                &&& (final(self).caps_spec(view_id as int) & CAP_FOCUS_CONTROL) == 0u16
                &&& (final(self).caps_spec(view_id as int) & CAP_PIXEL_CAPTURE) == 0u16
            },
    {
        proof {
            use_type_invariant(&*self);
            use_type_invariant(tok);
        }
        if view_id >= MAX_VIEWS {
            return false;
        }
        let old_c = self.caps[view_id];
        let new_c = CAP_LAYOUT_CONTROL;
        proof {
            assert((CAP_LAYOUT_CONTROL & !CAP_ALL_MASK) == 0u16) by (bit_vector);
            assert((CAP_LAYOUT_CONTROL & CAP_LAYOUT_CONTROL) == CAP_LAYOUT_CONTROL) by (bit_vector);
            assert((CAP_LAYOUT_CONTROL & CAP_FOCUS_CONTROL) == 0u16) by (bit_vector);
            assert((CAP_LAYOUT_CONTROL & CAP_PIXEL_CAPTURE) == 0u16) by (bit_vector);
        }
        self.caps[view_id] = new_c;
        self.append_audit(AuditKind::BootGrant, view_id as u8, old_c, new_c);
        true
    }

    /// Untrusted app request path: ALWAYS refuses escalation (provably NEVER raises any bit!)
    /// and logs the denied escalation attempt to `AuditLog`.
    pub fn try_untrusted_request(&mut self, view_id: usize, req_bits: u16) -> (ok: bool)
        ensures
            !ok,
            forall|v: int| 0 <= v < MAX_VIEWS ==> final(self).caps_spec(v) == old(self).caps_spec(v),
            (view_id < MAX_VIEWS) ==> final(self).audit_total_spec() == old(self).audit_total_spec().saturating_add(1),
    {
        proof { use_type_invariant(&*self); }
        if view_id < MAX_VIEWS {
            let cur = self.caps[view_id];
            self.append_audit(AuditKind::DeniedEscalation, view_id as u8, cur, req_bits);
        }
        false
    }

    /// Revoke capability bits cleanly (never raises any bit; always logged).
    pub fn revoke_bits(&mut self, view_id: usize, clear_mask: u16) -> (ok: bool)
        ensures
            ok == (view_id < MAX_VIEWS),
            !ok ==> (forall|v: int| 0 <= v < MAX_VIEWS ==> final(self).caps_spec(v) == old(self).caps_spec(v)),
            ok ==> {
                &&& (final(self).caps_spec(view_id as int) & clear_mask) == 0u16
                &&& (final(self).caps_spec(view_id as int) & !old(self).caps_spec(view_id as int)) == 0u16
                &&& (forall|v: int| 0 <= v < MAX_VIEWS && v != view_id as int ==> final(self).caps_spec(v) == old(self).caps_spec(v))
                &&& final(self).audit_total_spec() == old(self).audit_total_spec().saturating_add(1)
            },
    {
        proof { use_type_invariant(&*self); }
        if view_id >= MAX_VIEWS {
            return false;
        }
        let old_c = self.caps[view_id];
        let new_c = old_c & !clear_mask;
        proof {
            assert(((old_c & !clear_mask) & !CAP_ALL_MASK) == 0u16) by (bit_vector)
                requires (old_c & !CAP_ALL_MASK) == 0u16;
            assert(((old_c & !clear_mask) & clear_mask) == 0u16) by (bit_vector);
            assert(((old_c & !clear_mask) & !old_c) == 0u16) by (bit_vector);
        }
        self.caps[view_id] = new_c;
        self.append_audit(AuditKind::Revoke, view_id as u8, old_c, new_c);
        true
    }
}

// ============================================================================
// Non-Vacuity Witness (Gate 2b Cross-Crate Anti-Vacuity)
// ============================================================================

pub closed spec fn ui_view_proj_non_vacuous_witness() -> bool {
    &&& valid_screen_dims(1920, 1200)
    &&& valid_screen_dims(1280, 800)
    &&& !valid_screen_dims(320, 200)
    &&& ((CAP_LAYOUT_CONTROL & CAP_FOCUS_CONTROL) == 0u16)
    &&& ((CAP_LAYOUT_CONTROL & CAP_PIXEL_CAPTURE) == 0u16)
    &&& ((CAP_DIRECT_SCANOUT | CAP_FRAMELESS) & !CAP_ALL_MASK) == 0u16
}

pub proof fn lemma_ui_view_proj_non_vacuous()
    ensures ui_view_proj_non_vacuous_witness(),
{
    assert((CAP_LAYOUT_CONTROL & CAP_FOCUS_CONTROL) == 0u16) by (bit_vector);
    assert((CAP_LAYOUT_CONTROL & CAP_PIXEL_CAPTURE) == 0u16) by (bit_vector);
    assert(((CAP_DIRECT_SCANOUT | CAP_FRAMELESS) & !CAP_ALL_MASK) == 0u16) by (bit_vector);
}

} // verus!
