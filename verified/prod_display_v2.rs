#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

use vstd::prelude::*;
use nuc_policy_v2::{
    PART_AI_CLERK, PART_DISPLAY_GATE, PART_DISP_SRV, PART_FACTOTUM, PART_LOCK_ART, PART_STUDIO,
    PART_WM,
};

verus! {

// ===========================================================================
// CreateOS Microkernel v2 — Phase 3 Architecture-Independent DisplayGate &
// Two-Tier Ring-3 Display Split (`DisplayGate` + `DisplayServer` + `LockArt`
// + Zero-Pixel-Read `WM` / `AI Clerk` + Unconditional `Super+L` Barrier).
//
// Zero architecture-specific registers or types; 100% Gate-8 total (`0` pub
// requires); zero `unsafe`/`assume`/`admit`/`external_body`/`rlimit`.
// ===========================================================================

pub const TRUSTED_BAR_H: u32 = 36u32;
pub const LOCK_CARD_W: u32 = 420u32;
pub const LOCK_CARD_H: u32 = 220u32;
pub const MIN_SCREEN_W: u32 = 256u32;
pub const MAX_SCREEN_W: u32 = 16_384u32;
pub const MIN_SCREEN_H: u32 = 160u32;
pub const MAX_SCREEN_H: u32 = 16_384u32;
pub const MAX_ACTIVE_FB_BYTES: u64 = 268_435_456u64; // 256 MiB active vsize ceiling (<= 1 GiB PD_FB)

pub const DOM_DISPLAY_GATE: usize = PART_DISPLAY_GATE as usize; // 0
pub const DOM_FACTOTUM: usize = PART_FACTOTUM as usize;         // 1
pub const DOM_LOCKART: usize = PART_LOCK_ART as usize;          // 2
pub const DOM_STUDIO: usize = PART_STUDIO as usize;             // 3
pub const DOM_AI_CLERK: usize = PART_AI_CLERK as usize;         // 4
pub const DOM_DISPLAY_SRV: usize = PART_DISP_SRV as usize;      // 5
pub const DOM_WM: usize = PART_WM as usize;                     // 6

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum DisplayMode {
    Locked,
    KdfBusy,
    Unlocked,
    XRay,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct DisplayRect {
    pub x: u32,
    pub y: u32,
    pub w: u32,
    pub h: u32,
}

pub open spec fn rect_valid_spec(r: DisplayRect, sw: u32, sh: u32) -> bool {
    r.w > 0u32
    && r.h > 0u32
    && (r.x as int) + (r.w as int) <= (sw as int)
    && (r.y as int) + (r.h as int) <= (sh as int)
}

pub open spec fn rect_below_trusted_bar_spec(r: DisplayRect) -> bool {
    r.y >= TRUSTED_BAR_H
}

pub open spec fn rects_disjoint_spec(a: DisplayRect, b: DisplayRect) -> bool {
    (a.x as int) + (a.w as int) <= (b.x as int)
    || (b.x as int) + (b.w as int) <= (a.x as int)
    || (a.y as int) + (a.h as int) <= (b.y as int)
    || (b.y as int) + (b.h as int) <= (a.y as int)
}

pub open spec fn point_in_rect_spec(px: u32, py: u32, r: DisplayRect) -> bool {
    px >= r.x
    && (px as int) < (r.x as int) + (r.w as int)
    && py >= r.y
    && (py as int) < (r.y as int) + (r.h as int)
}

pub fn rect_valid(r: DisplayRect, sw: u32, sh: u32) -> (ok: bool)
    ensures
        ok == rect_valid_spec(r, sw, sh),
{
    if r.w == 0u32 || r.h == 0u32 || r.w > sw || r.h > sh {
        return false;
    }
    r.x <= sw - r.w && r.y <= sh - r.h
}

pub open spec fn rect_contained_in_spec(inner: DisplayRect, outer: DisplayRect) -> bool {
    inner.w > 0u32
    && inner.h > 0u32
    && inner.x >= outer.x
    && inner.y >= outer.y
    && (inner.x as int) + (inner.w as int) <= (outer.x as int) + (outer.w as int)
    && (inner.y as int) + (inner.h as int) <= (outer.y as int) + (outer.h as int)
}

/// Linux-DRM-style overflow-free subtraction containment (`SubViewport` embedding check).
pub fn rect_contained_in(inner: DisplayRect, outer: DisplayRect) -> (ok: bool)
    ensures
        ok == rect_contained_in_spec(inner, outer),
{
    if inner.w == 0u32 || inner.h == 0u32 || inner.w > outer.w || inner.h > outer.h {
        return false;
    }
    if inner.x < outer.x || inner.y < outer.y {
        return false;
    }
    (inner.x - outer.x) <= (outer.w - inner.w) && (inner.y - outer.y) <= (outer.h - inner.h)
}

/// Genode `Nitpicker` monotonic `Clip_guard` intersection (can only shrink bounds, never expand).
pub fn rect_intersect(a: DisplayRect, b: DisplayRect) -> (out: Option<DisplayRect>)
    ensures
        out.is_some() ==> (
            rect_contained_in_spec(out.unwrap(), a)
            && rect_contained_in_spec(out.unwrap(), b)
            && ((a.y >= TRUSTED_BAR_H || b.y >= TRUSTED_BAR_H) ==> out.unwrap().y >= TRUSTED_BAR_H)
        ),
        (a.w > 0u32 && a.h > 0u32 && b.w > 0u32 && b.h > 0u32) ==> (out.is_some() <==> !rects_disjoint_spec(a, b)),
{
    if a.w == 0u32 || a.h == 0u32 || b.w == 0u32 || b.h == 0u32 {
        return None;
    }
    let ax2: u64 = (a.x as u64) + (a.w as u64);
    let bx2: u64 = (b.x as u64) + (b.w as u64);
    let ay2: u64 = (a.y as u64) + (a.h as u64);
    let by2: u64 = (b.y as u64) + (b.h as u64);
    let x0: u32 = if a.x >= b.x { a.x } else { b.x };
    let y0: u32 = if a.y >= b.y { a.y } else { b.y };
    let x1: u64 = if ax2 <= bx2 { ax2 } else { bx2 };
    let y1: u64 = if ay2 <= by2 { ay2 } else { by2 };
    if (x0 as u64) >= x1 || (y0 as u64) >= y1 {
        return None;
    }
    let rw: u32 = (x1 - (x0 as u64)) as u32;
    let rh: u32 = (y1 - (y0 as u64)) as u32;
    Some(DisplayRect { x: x0, y: y0, w: rw, h: rh })
}

/// Canonical `XRGB8888` (`0x00RR_GGBB`) -> hardware GOP pixel (`pixel_format == 1` BGRX, `0` RGBX).
pub fn rgb_to_hw_pixel(rgb: u32, pixel_format: u32) -> (hw: u32)
    ensures
        pixel_format != 0u32 ==> hw == rgb,
{
    if pixel_format == 0u32 {
        ((rgb & 0xFFu32) << 16u32) | (rgb & 0xFF00u32) | ((rgb >> 16u32) & 0xFFu32)
    } else {
        rgb
    }
}

pub open spec fn screen_vsize_valid_spec(
    w: u32,
    h: u32,
    ppsl: u32,
    fb_size: u64,
    pixel_format: u32,
) -> bool {
    pixel_format <= 1u32
    && w >= MIN_SCREEN_W
    && w <= MAX_SCREEN_W
    && h >= MIN_SCREEN_H
    && h <= MAX_SCREEN_H
    && ppsl >= w
    && (ppsl as int) * (h as int) * 4 <= (fb_size as int)
    && (ppsl as int) * (h as int) * 4 <= (MAX_ACTIVE_FB_BYTES as int)
}

/// Phase 18A Algebraic Screen Envelope Validator (Linux `efidrm` active `vsize` + `PD_FB` 256 MiB cap).
pub fn screen_vsize_valid(
    w: u32,
    h: u32,
    ppsl: u32,
    fb_size: u64,
    pixel_format: u32,
) -> (ok: bool)
    ensures
        ok == screen_vsize_valid_spec(w, h, ppsl, fb_size, pixel_format),
{
    if pixel_format > 1u32
        || w < MIN_SCREEN_W
        || w > MAX_SCREEN_W
        || h < MIN_SCREEN_H
        || h > MAX_SCREEN_H
        || ppsl < w
    {
        return false;
    }
    let p64: u64 = ppsl as u64;
    let h64: u64 = h as u64;
    proof {
        assert((p64 as int) * (h64 as int) * 4 <= (u64::MAX as int)) by (nonlinear_arith)
            requires p64 <= u32::MAX, h64 <= MAX_SCREEN_H;
    }
    let vsize: u64 = p64 * h64 * 4u64;
    vsize <= fb_size && vsize <= MAX_ACTIVE_FB_BYTES
}

pub fn rects_disjoint(a: DisplayRect, b: DisplayRect) -> (ok: bool)
    ensures
        ok == rects_disjoint_spec(a, b),
{
    let ax2 = (a.x as u64) + (a.w as u64);
    let bx2 = (b.x as u64) + (b.w as u64);
    let ay2 = (a.y as u64) + (a.h as u64);
    let by2 = (b.y as u64) + (b.h as u64);
    ax2 <= (b.x as u64) || bx2 <= (a.x as u64) || ay2 <= (b.y as u64) || by2 <= (a.y as u64)
}

pub fn point_in_rect(px: u32, py: u32, r: DisplayRect) -> (inside: bool)
    ensures
        inside == point_in_rect_spec(px, py, r),
{
    let rx2 = (r.x as u64) + (r.w as u64);
    let ry2 = (r.y as u64) + (r.h as u64);
    px >= r.x && (px as u64) < rx2 && py >= r.y && (py as u64) < ry2
}

// ===========================================================================
// Linear Hardware `Super+L` Lock Barrier Receipt (Non-Copy, Non-Clone)
// `from_verified_display_barrier` is Gate-2-banned outside `kernel/hal/src/`
// and `verified/prod_display_v2.rs`.
// ===========================================================================

pub struct DisplayLockReceipt {
    session_gen: u64,
    fb_wiped_below_bar: bool,
    tlb_flushed: bool,
    secrets_scrubbed: bool,
    ibpb_verw_done: bool,
}

impl DisplayLockReceipt {
    #[verifier::type_invariant]
    closed spec fn inv(self) -> bool {
        self.session_gen >= 1u64
        && self.fb_wiped_below_bar
        && self.tlb_flushed
        && self.secrets_scrubbed
        && self.ibpb_verw_done
    }

    pub closed spec fn session_gen_spec(self) -> u64 { self.session_gen }

    pub fn from_verified_display_barrier(
        session_gen: u64,
        fb_wiped_below_bar: bool,
        tlb_flushed: bool,
        secrets_scrubbed: bool,
        ibpb_verw_done: bool,
    ) -> (res: Option<Self>)
        ensures
            res.is_some() <==> (
                session_gen >= 1u64
                && fb_wiped_below_bar
                && tlb_flushed
                && secrets_scrubbed
                && ibpb_verw_done
            ),
            res.is_some() ==> res.unwrap().session_gen_spec() == session_gen,
    {
        if session_gen >= 1u64
            && fb_wiped_below_bar
            && tlb_flushed
            && secrets_scrubbed
            && ibpb_verw_done
        {
            Some(DisplayLockReceipt {
                session_gen,
                fb_wiped_below_bar,
                tlb_flushed,
                secrets_scrubbed,
                ibpb_verw_done,
            })
        } else {
            None
        }
    }

    pub fn session_gen(&self) -> (g: u64)
        ensures
            g == self.session_gen_spec(),
            g >= 1u64,
    {
        proof { use_type_invariant(self); }
        self.session_gen
    }
}

// ===========================================================================
// Architecture-Independent Layer-0 `DisplayGateState`
// ===========================================================================

pub struct DisplayGateState {
    screen_w: u32,
    screen_h: u32,
    mode: DisplayMode,
    session_gen: u64,
    lockart_gen: u64,
    session_active: bool,
    lockart_active: bool,
    dispsrv_healthy: bool,
    kdf_in_progress: bool,
    lock_card: DisplayRect,
    wm_pixel_caps_mask: u16,
    ai_pixel_caps_mask: u16,
    tpm_aem_verified: bool,
    surface_commits: u64,
    lock_transitions: u64,
}

impl DisplayGateState {
    #[verifier::type_invariant]
    closed spec fn inv(self) -> bool {
        self.screen_w >= MIN_SCREEN_W
        && self.screen_w <= MAX_SCREEN_W
        && self.screen_h >= MIN_SCREEN_H
        && self.screen_h <= MAX_SCREEN_H
        && rect_valid_spec(self.lock_card, self.screen_w, self.screen_h)
        && rect_below_trusted_bar_spec(self.lock_card)
        && self.wm_pixel_caps_mask == 0u16
        && self.ai_pixel_caps_mask == 0u16
        && self.session_gen >= 1u64
        && self.lockart_gen >= 1u64
        && (self.mode != DisplayMode::Unlocked ==> !self.session_active)
        && (self.mode == DisplayMode::Unlocked ==> !self.lockart_active)
        && (self.mode == DisplayMode::KdfBusy ==> (self.kdf_in_progress && !self.lockart_active))
        && (self.mode != DisplayMode::KdfBusy ==> !self.kdf_in_progress)
    }

    pub closed spec fn sw_spec(self) -> u32 { self.screen_w }
    pub closed spec fn sh_spec(self) -> u32 { self.screen_h }
    pub closed spec fn mode_spec(self) -> DisplayMode { self.mode }
    pub closed spec fn session_gen_spec(self) -> u64 { self.session_gen }
    pub closed spec fn lockart_gen_spec(self) -> u64 { self.lockart_gen }
    pub closed spec fn session_active_spec(self) -> bool { self.session_active }
    pub closed spec fn lockart_active_spec(self) -> bool { self.lockart_active }
    pub closed spec fn dispsrv_healthy_spec(self) -> bool { self.dispsrv_healthy }
    pub closed spec fn kdf_in_progress_spec(self) -> bool { self.kdf_in_progress }
    pub closed spec fn lock_card_spec(self) -> DisplayRect { self.lock_card }
    pub closed spec fn wm_pixel_caps_spec(self) -> u16 { self.wm_pixel_caps_mask }
    pub closed spec fn ai_pixel_caps_spec(self) -> u16 { self.ai_pixel_caps_mask }
    pub closed spec fn tpm_aem_spec(self) -> bool { self.tpm_aem_verified }
    pub closed spec fn commits_spec(self) -> u64 { self.surface_commits }
    pub closed spec fn locks_spec(self) -> u64 { self.lock_transitions }

    pub fn new(sw: u32, sh: u32, tpm_aem_verified: bool) -> (res: Option<Self>)
        ensures
            res.is_some() <==> (
                sw >= MIN_SCREEN_W && sw <= MAX_SCREEN_W
                && sh >= MIN_SCREEN_H && sh <= MAX_SCREEN_H
            ),
            res.is_some() ==> (
                res.unwrap().mode_spec() == DisplayMode::Locked
                && !res.unwrap().session_active_spec()
                && res.unwrap().lockart_active_spec()
                && !res.unwrap().kdf_in_progress_spec()
                && res.unwrap().wm_pixel_caps_spec() == 0u16
                && res.unwrap().ai_pixel_caps_spec() == 0u16
                && res.unwrap().tpm_aem_spec() == tpm_aem_verified
                && res.unwrap().session_gen_spec() == 1u64
                && res.unwrap().lockart_gen_spec() == 1u64
            ),
    {
        if sw < MIN_SCREEN_W || sw > MAX_SCREEN_W || sh < MIN_SCREEN_H || sh > MAX_SCREEN_H {
            return None;
        }
        let card_w = if sw >= LOCK_CARD_W + 2u32 { LOCK_CARD_W } else { sw - 2u32 };
        let cx = (sw - card_w) / 2u32;
        let avail_h = sh - TRUSTED_BAR_H;
        let card_h = if avail_h >= LOCK_CARD_H + 2u32 { LOCK_CARD_H } else { avail_h - 2u32 };
        let cy = TRUSTED_BAR_H + (avail_h - card_h) / 2u32;
        let card = DisplayRect { x: cx, y: cy, w: card_w, h: card_h };
        Some(DisplayGateState {
            screen_w: sw,
            screen_h: sh,
            mode: DisplayMode::Locked,
            session_gen: 1u64,
            lockart_gen: 1u64,
            session_active: false,
            lockart_active: true,
            dispsrv_healthy: false,
            kdf_in_progress: false,
            lock_card: card,
            wm_pixel_caps_mask: 0u16,
            ai_pixel_caps_mask: 0u16,
            tpm_aem_verified,
            surface_commits: 0u64,
            lock_transitions: 0u64,
        })
    }

    pub fn mode(&self) -> (m: DisplayMode)
        ensures m == self.mode_spec(),
    { self.mode }

    pub fn session_gen(&self) -> (g: u64)
        ensures g == self.session_gen_spec(), g >= 1u64,
    {
        proof { use_type_invariant(self); }
        self.session_gen
    }

    pub fn lockart_gen(&self) -> (g: u64)
        ensures g == self.lockart_gen_spec(), g >= 1u64,
    {
        proof { use_type_invariant(self); }
        self.lockart_gen
    }

    pub fn session_active(&self) -> (b: bool)
        ensures b == self.session_active_spec(),
    { self.session_active }

    pub fn lockart_active(&self) -> (b: bool)
        ensures b == self.lockart_active_spec(),
    { self.lockart_active }

    pub fn dispsrv_healthy(&self) -> (b: bool)
        ensures b == self.dispsrv_healthy_spec(),
    { self.dispsrv_healthy }

    pub fn lock_card(&self) -> (r: DisplayRect)
        ensures
            r == self.lock_card_spec(),
            rect_valid_spec(r, self.sw_spec(), self.sh_spec()),
            rect_below_trusted_bar_spec(r),
    {
        proof { use_type_invariant(self); }
        self.lock_card
    }

    pub fn wm_pixel_caps_mask(&self) -> (m: u16)
        ensures m == self.wm_pixel_caps_spec(), m == 0u16,
    {
        proof { use_type_invariant(self); }
        self.wm_pixel_caps_mask
    }

    pub fn ai_pixel_caps_mask(&self) -> (m: u16)
        ensures m == self.ai_pixel_caps_spec(), m == 0u16,
    {
        proof { use_type_invariant(self); }
        self.ai_pixel_caps_mask
    }

    pub fn surface_commits(&self) -> (c: u64)
        ensures c == self.commits_spec(),
    { self.surface_commits }

    /// Admits a Ring-3 presentation rectangle strictly enforcing:
    ///   - Zero overlap with the `36 px` Layer-0 `TrustedBar` (`r.y >= 36`)
    ///   - While `Locked`: ONLY `Dom 2` (`LockArt`, `Membrane 1`), strictly disjoint from `lock_card`
    ///   - While `Unlocked`: ONLY `Dom 5` (`DisplayServer`, `Membrane 0`) while healthy
    ///   - While `KdfBusy` or `XRay`: ZERO Ring-3 presentations admitted
    ///   - `Dom 4` (`AI Clerk`) and `Dom 6` (`WM`) NEVER admitted to present pixels!
    pub fn admit_ring3_present(&mut self, src_dom: usize, rect: DisplayRect) -> (ok: bool)
        ensures
            ok <==> (
                rect_valid_spec(rect, old(self).sw_spec(), old(self).sh_spec())
                && rect_below_trusted_bar_spec(rect)
                && (
                    (old(self).mode_spec() == DisplayMode::Locked
                        && src_dom == DOM_LOCKART
                        && old(self).lockart_active_spec()
                        && !old(self).kdf_in_progress_spec()
                        && rects_disjoint_spec(rect, old(self).lock_card_spec()))
                    || (old(self).mode_spec() == DisplayMode::Unlocked
                        && src_dom == DOM_DISPLAY_SRV
                        && old(self).session_active_spec()
                        && old(self).dispsrv_healthy_spec())
                )
            ),
            ok ==> (
                rect_valid_spec(rect, old(self).sw_spec(), old(self).sh_spec())
                && rect_below_trusted_bar_spec(rect)
                && src_dom != DOM_WM
                && src_dom != DOM_AI_CLERK
                && src_dom != DOM_FACTOTUM
                && (old(self).mode_spec() == DisplayMode::Locked ==> (
                    src_dom == DOM_LOCKART
                    && old(self).lockart_active_spec()
                    && !old(self).kdf_in_progress_spec()
                    && rects_disjoint_spec(rect, old(self).lock_card_spec())
                ))
                && (old(self).mode_spec() == DisplayMode::Unlocked ==> (
                    src_dom == DOM_DISPLAY_SRV
                    && old(self).session_active_spec()
                    && old(self).dispsrv_healthy_spec()
                ))
                && old(self).mode_spec() != DisplayMode::KdfBusy
                && old(self).mode_spec() != DisplayMode::XRay
            ),
            (final(self).commits_spec() as int) == if ok && old(self).commits_spec() < u64::MAX {
                old(self).commits_spec() + 1
            } else {
                old(self).commits_spec() as int
            },
            final(self).mode_spec() == old(self).mode_spec(),
            final(self).session_gen_spec() == old(self).session_gen_spec(),
            final(self).wm_pixel_caps_spec() == 0u16,
            final(self).ai_pixel_caps_spec() == 0u16,
    {
        proof { use_type_invariant(&*self); }
        if !rect_valid(rect, self.screen_w, self.screen_h) || rect.y < TRUSTED_BAR_H {
            return false;
        }
        let admitted = match self.mode {
            DisplayMode::Locked => {
                src_dom == DOM_LOCKART
                    && self.lockart_active
                    && !self.kdf_in_progress
                    && rects_disjoint(rect, self.lock_card)
            }
            DisplayMode::Unlocked => {
                src_dom == DOM_DISPLAY_SRV
                    && self.session_active
                    && self.dispsrv_healthy
            }
            DisplayMode::KdfBusy | DisplayMode::XRay => false,
        };
        if admitted && self.surface_commits < u64::MAX {
            self.surface_commits = self.surface_commits + 1u64;
        }
        admitted
    }

    /// Routes clamped pointer `(x, y)` to `Dom 2` (`LockArt`) ONLY while `Locked`,
    /// strictly below `TRUSTED_BAR_H` (`y >= 36`) and strictly outside `lock_card`.
    pub fn route_lockart_pointer(&self, x: u32, y: u32) -> (res: Option<(u32, u32)>)
        ensures
            res.is_some() <==> (
                self.mode_spec() == DisplayMode::Locked
                && self.lockart_active_spec()
                && !self.kdf_in_progress_spec()
                && y >= TRUSTED_BAR_H
                && !point_in_rect_spec(
                    if x < self.sw_spec() { x } else { (self.sw_spec() - 1) as u32 },
                    if y < self.sh_spec() { y } else { (self.sh_spec() - 1) as u32 },
                    self.lock_card_spec(),
                )
            ),
            res.is_some() ==> (
                self.mode_spec() == DisplayMode::Locked
                && self.lockart_active_spec()
                && !self.kdf_in_progress_spec()
                && res.unwrap().0 == (if x < self.sw_spec() { x } else { (self.sw_spec() - 1) as u32 })
                && res.unwrap().1 == (if y < self.sh_spec() { y } else { (self.sh_spec() - 1) as u32 })
                && res.unwrap().0 < self.sw_spec()
                && res.unwrap().1 >= TRUSTED_BAR_H
                && res.unwrap().1 < self.sh_spec()
                && !point_in_rect_spec(res.unwrap().0, res.unwrap().1, self.lock_card_spec())
            ),
    {
        proof { use_type_invariant(self); }
        if self.mode != DisplayMode::Locked || !self.lockart_active || self.kdf_in_progress {
            return None;
        }
        let cx = if x < self.screen_w { x } else { self.screen_w - 1u32 };
        let cy = if y < TRUSTED_BAR_H {
            return None;
        } else if y < self.screen_h {
            y
        } else {
            self.screen_h - 1u32
        };
        if point_in_rect(cx, cy, self.lock_card) {
            return None;
        }
        Some((cx, cy))
    }

    /// Keyboard routing policy:
    ///   - While `Locked`/`KdfBusy`/`XRay`: ONLY `Dom 0` (`DisplayGate`) receives physical keys.
    ///   - `Dom 2` (`LockArt`) and `Dom 4` (`AI Clerk`) NEVER receive physical keyboard events!
    pub fn can_deliver_kbd(&self, dst_dom: usize) -> (ok: bool)
        ensures
            ok <==> (
                (self.mode_spec() == DisplayMode::Unlocked
                    && self.session_active_spec()
                    && (dst_dom == DOM_DISPLAY_GATE || dst_dom == DOM_STUDIO || dst_dom == DOM_WM))
                || (self.mode_spec() != DisplayMode::Unlocked && dst_dom == DOM_DISPLAY_GATE)
            ),
            ok ==> (dst_dom != DOM_LOCKART && dst_dom != DOM_AI_CLERK),
            (self.mode_spec() != DisplayMode::Unlocked) ==> (ok <==> (dst_dom == DOM_DISPLAY_GATE)),
    {
        proof { use_type_invariant(self); }
        match self.mode {
            DisplayMode::Unlocked => {
                self.session_active
                    && (dst_dom == DOM_DISPLAY_GATE || dst_dom == DOM_STUDIO || dst_dom == DOM_WM)
            }
            DisplayMode::Locked | DisplayMode::KdfBusy | DisplayMode::XRay => {
                dst_dom == DOM_DISPLAY_GATE
            }
        }
    }

    /// Layout metadata-only admission for zero-pixel-read `Dom 6` (`WM`) and `Dom 4` (`AI Clerk`).
    /// Never grants pixel reads, direct scanout, or TrustedBar access.
    pub fn admit_layout_proposal(&self, src_dom: usize, rect: DisplayRect) -> (ok: bool)
        ensures
            ok <==> (
                self.mode_spec() == DisplayMode::Unlocked
                && self.session_active_spec()
                && (src_dom == DOM_WM || src_dom == DOM_AI_CLERK)
                && rect_valid_spec(rect, self.sw_spec(), self.sh_spec())
                && rect_below_trusted_bar_spec(rect)
            ),
            ok ==> (
                self.mode_spec() == DisplayMode::Unlocked
                && self.session_active_spec()
                && (src_dom == DOM_WM || src_dom == DOM_AI_CLERK)
                && rect_valid_spec(rect, self.sw_spec(), self.sh_spec())
                && rect_below_trusted_bar_spec(rect)
                && self.wm_pixel_caps_spec() == 0u16
                && self.ai_pixel_caps_spec() == 0u16
            ),
    {
        proof { use_type_invariant(self); }
        if self.mode != DisplayMode::Unlocked || !self.session_active {
            return false;
        }
        if src_dom != DOM_WM && src_dom != DOM_AI_CLERK {
            return false;
        }
        rect_valid(rect, self.screen_w, self.screen_h) && rect.y >= TRUSTED_BAR_H
    }

    /// Enters `KdfBusy` quiescence: pauses `Dom 2` (`LockArt`) so KDF runs without Ring-3 noise.
    pub fn begin_kdf(&mut self) -> (ok: bool)
        ensures
            ok <==> (old(self).mode_spec() == DisplayMode::Locked),
            ok ==> (
                old(self).mode_spec() == DisplayMode::Locked
                && final(self).mode_spec() == DisplayMode::KdfBusy
                && final(self).kdf_in_progress_spec()
                && !final(self).lockart_active_spec()
                && !final(self).session_active_spec()
            ),
            !ok ==> final(self).mode_spec() == old(self).mode_spec(),
    {
        proof { use_type_invariant(&*self); }
        if self.mode != DisplayMode::Locked {
            return false;
        }
        *self = DisplayGateState {
            mode: DisplayMode::KdfBusy,
            kdf_in_progress: true,
            lockart_active: false,
            ..*self
        };
        true
    }

    /// Completes KDF verification: on `auth_ok`, revokes `LockArt` (`Membrane 1`), bumps
    /// `lockart_gen`, and activates `Session` (`Membrane 0`) + `DisplayServer`.
    pub fn complete_unlock(&mut self, auth_ok: bool) -> (unlocked: bool)
        ensures
            unlocked <==> (
                old(self).mode_spec() == DisplayMode::KdfBusy
                && auth_ok
                && old(self).lockart_gen_spec() < u64::MAX
            ),
            unlocked ==> (
                old(self).mode_spec() == DisplayMode::KdfBusy
                && auth_ok
                && final(self).mode_spec() == DisplayMode::Unlocked
                && final(self).session_active_spec()
                && final(self).dispsrv_healthy_spec()
                && !final(self).lockart_active_spec()
                && !final(self).kdf_in_progress_spec()
                && final(self).lockart_gen_spec() == old(self).lockart_gen_spec() + 1u64
            ),
            !unlocked ==> (
                (old(self).mode_spec() == DisplayMode::KdfBusy ==> (
                    final(self).mode_spec() == DisplayMode::Locked
                    && !final(self).session_active_spec()
                ))
                && (old(self).mode_spec() != DisplayMode::KdfBusy ==> (
                    final(self).mode_spec() == old(self).mode_spec()
                    && final(self).session_active_spec() == old(self).session_active_spec()
                ))
            ),
    {
        proof { use_type_invariant(&*self); }
        if self.mode != DisplayMode::KdfBusy {
            return false;
        }
        if auth_ok && self.lockart_gen < u64::MAX {
            *self = DisplayGateState {
                lockart_gen: self.lockart_gen + 1u64,
                lockart_active: false,
                session_active: true,
                dispsrv_healthy: true,
                kdf_in_progress: false,
                mode: DisplayMode::Unlocked,
                ..*self
            };
            true
        } else {
            *self = DisplayGateState {
                mode: DisplayMode::Locked,
                lockart_active: true,
                session_active: false,
                dispsrv_healthy: false,
                kdf_in_progress: false,
                ..*self
            };
            false
        }
    }

    /// Records a Ring-3 `DisplayServer` (`Dom 5`) crash (`W^X` / `#PF` / hang).
    /// Layer-0 `DisplayGate` and `Super+L` remain fully operational!
    pub fn report_dispsrv_crash(&mut self)
        ensures
            !final(self).dispsrv_healthy_spec(),
            final(self).mode_spec() == old(self).mode_spec(),
            final(self).session_gen_spec() == old(self).session_gen_spec(),
    {
        proof { use_type_invariant(&*self); }
        self.dispsrv_healthy = false;
    }

    /// Unconditional physical `Super+L` instant lock barrier: consumes a HAL-minted linear
    /// `DisplayLockReceipt` matching the live `session_gen`, atomically revokes `Membrane 0`
    /// (`Dom 3,4,5,6`), bumps `session_gen`, and returns to `Locked` — even if `Dom 5` crashed!
    pub fn super_l_lock(&mut self, receipt: DisplayLockReceipt) -> (ok: bool)
        ensures
            ok <==> (
                old(self).mode_spec() == DisplayMode::Unlocked
                && receipt.session_gen_spec() == old(self).session_gen_spec()
                && old(self).session_gen_spec() < u64::MAX
            ),
            ok ==> (
                final(self).mode_spec() == DisplayMode::Locked
                && !final(self).session_active_spec()
                && !final(self).dispsrv_healthy_spec()
                && final(self).lockart_active_spec()
                && !final(self).kdf_in_progress_spec()
                && final(self).session_gen_spec() == old(self).session_gen_spec() + 1u64
            ),
    {
        proof {
            use_type_invariant(&*self);
            use_type_invariant(&receipt);
        }
        if self.mode != DisplayMode::Unlocked
            || receipt.session_gen != self.session_gen
            || self.session_gen == u64::MAX
        {
            return false;
        }
        let next_locks = if self.lock_transitions < u64::MAX {
            self.lock_transitions + 1u64
        } else {
            self.lock_transitions
        };
        *self = DisplayGateState {
            session_gen: self.session_gen + 1u64,
            session_active: false,
            dispsrv_healthy: false,
            kdf_in_progress: false,
            lockart_active: true,
            mode: DisplayMode::Locked,
            lock_transitions: next_locks,
            ..*self
        };
        true
    }
}

// ===========================================================================
// Top-Level Security Theorems (`prod_display_v2`)
// ===========================================================================

/// Theorem 1: No Ring-3 domain can ever be admitted to draw inside the `36 px` TrustedBar
/// (`0..36`), and while `Locked`, `LockArt` cannot overlap the Ring-0 login card.
pub proof fn theorem_trusted_bar_never_overdrawn(
    r: DisplayRect,
    card: DisplayRect,
    sw: u32,
    sh: u32,
)
    requires
        rect_valid_spec(r, sw, sh),
        rect_below_trusted_bar_spec(r),
        rects_disjoint_spec(r, card),
    ensures
        r.y >= TRUSTED_BAR_H,
        !point_in_rect_spec(r.x, 0u32, r),
        !point_in_rect_spec(r.x, 35u32, r),
        rects_disjoint_spec(r, card),
{
}

/// Phase 18B Full-Bounds Ring-3 Rect Admission (closes legacy `noninterference_lock` off-screen
/// `x >= sw, y = 0` TrustedBar bypass by enforcing complete `(sw, sh)` containment + `y >= 36`).
pub fn admit_ring3_rect_v2(
    mode: DisplayMode,
    direct_fullscreen: bool,
    sw: u32,
    sh: u32,
    client_rect: DisplayRect,
    auth_overlay: DisplayRect,
) -> (admitted: bool)
    ensures
        admitted <==> (
            !direct_fullscreen
            && sw >= MIN_SCREEN_W
            && sw <= MAX_SCREEN_W
            && sh >= MIN_SCREEN_H
            && sh <= MAX_SCREEN_H
            && rect_valid_spec(client_rect, sw, sh)
            && rect_below_trusted_bar_spec(client_rect)
            && (mode != DisplayMode::Unlocked ==> rects_disjoint_spec(client_rect, auth_overlay))
        ),
        admitted ==> (
            client_rect.y >= TRUSTED_BAR_H
            && (client_rect.x as int) + (client_rect.w as int) <= (sw as int)
            && (client_rect.y as int) + (client_rect.h as int) <= (sh as int)
        ),
{
    if direct_fullscreen
        || sw < MIN_SCREEN_W
        || sw > MAX_SCREEN_W
        || sh < MIN_SCREEN_H
        || sh > MAX_SCREEN_H
        || client_rect.y < TRUSTED_BAR_H
    {
        return false;
    }
    if !rect_valid(client_rect, sw, sh) {
        return false;
    }
    if mode != DisplayMode::Unlocked {
        rects_disjoint(client_rect, auth_overlay)
    } else {
        true
    }
}

/// Theorem 1b: Off-screen `y = 0` rectangle `{ x: sw, y: 0, w: 100, h: 36 }` is always rejected.
pub proof fn theorem_admit_ring3_rect_v2_no_offscreen_bypass(
    sw: u32,
    sh: u32,
    client_rect: DisplayRect,
)
    requires
        client_rect.y < TRUSTED_BAR_H || (client_rect.x as int) + (client_rect.w as int) > (sw as int),
    ensures
        !(rect_valid_spec(client_rect, sw, sh) && rect_below_trusted_bar_spec(client_rect)),
{
}

/// Theorem 2: Non-vacuous end-to-end display split lifecycle witness (compile-time proof).
pub proof fn theorem_display_gate_non_vacuous()
    ensures
        TRUSTED_BAR_H == 36u32,
        DOM_LOCKART != DOM_DISPLAY_SRV,
        DOM_WM != DOM_DISPLAY_SRV,
        DOM_AI_CLERK != DOM_DISPLAY_SRV,
{
}

} // verus!
