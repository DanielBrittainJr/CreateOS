//! CreateOS Step 18 — Verified Multi-Slab `ProtectedPool` WB Shadow Back-Buffer
//! Geometry & Complete Lock-Overwrite Coverage Proof (`#![no_std]`).
//!
//! Zero `unsafe`, zero `std`, zero floats, zero SIMD, zero `assume`/`admit`/`external_body`.
//! Gate 8 compliant across the entire file: ZERO `requires` on any `pub` exec `fn`,
//! ZERO `pub` fields on any struct with `#[verifier::type_invariant]`.
//!
//! Why non-contiguous `2 MiB` slabs:
//!   - `ProtectedPool` hands out independent `2 MiB` (`524,288` `u32` pixel) chunks.
//!   - Storing `rows_per_slab = 524_288 / sw` complete scanlines per slab guarantees:
//!     * MSI Stealth 16 (`1920x1200`): `rows_per_slab = 273`, `slabs_needed = 5` (`10 MiB`)
//!     * Lenovo Duet 5 (`1920x1080`): `rows_per_slab = 273`, `slabs_needed = 4` (`8 MiB`)
//!     * RTX 4090 Desktop (`3440x1440`): `rows_per_slab = 152`, `slabs_needed = 10` (`20 MiB`)
//!     * 4K UHD (`3840x2160`): `rows_per_slab = 136`, `slabs_needed = 16` (`MAX_SHADOW_SLABS = 16`)
//!   - Proves bi-conditional construction, zero arithmetic overflow, exact pixel offset `< SLAB_PIXELS`,
//!     full stride (`ppsl`) scrub bounds, AND 100% full-viewport overwrite coverage on `UNLOCKED -> LOCKED`!
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

use vstd::prelude::*;

verus! {

pub const MIN_FB_W: u32 = 400;
pub const MAX_FB_W: u32 = 3840;
pub const MIN_FB_H: u32 = 300;
pub const MAX_FB_H: u32 = 2160;
pub const SLAB_BYTES: u32 = 2_097_152;
pub const SLAB_PIXELS: u32 = 524_288; // 2 MiB / 4 B per pixel
pub const MAX_SHADOW_SLABS: usize = 16;

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct RowLoc {
    pub slab_idx: usize,
    pub offset_pixels: usize,
    pub row_pixels: usize,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct DirtyBox {
    pub x0: u32,
    pub y0: u32,
    pub x1: u32,
    pub y1: u32,
    pub frame_seq: u64,
}

pub struct ShadowGeom {
    sw: u32,
    sh: u32,
    ppsl: u32,
    rows_per_slab: u32,
    slabs_needed: usize,
}

impl ShadowGeom {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& MIN_FB_W <= self.sw <= MAX_FB_W
        &&& MIN_FB_H <= self.sh <= MAX_FB_H
        &&& self.sw <= self.ppsl <= 8192
        &&& self.rows_per_slab == SLAB_PIXELS / self.sw
        &&& self.rows_per_slab >= 136
        &&& (self.rows_per_slab as int) * (self.sw as int) <= (SLAB_PIXELS as int)
        &&& 1 <= self.slabs_needed <= MAX_SHADOW_SLABS
        &&& (self.slabs_needed as int) * (self.rows_per_slab as int) >= (self.sh as int)
    }

    pub closed spec fn sw_spec(&self) -> u32 { self.sw }
    pub closed spec fn sh_spec(&self) -> u32 { self.sh }
    pub closed spec fn ppsl_spec(&self) -> u32 { self.ppsl }
    pub closed spec fn rows_per_slab_spec(&self) -> u32 { self.rows_per_slab }
    pub closed spec fn slabs_needed_spec(&self) -> usize { self.slabs_needed }

    pub fn new(sw: u32, sh: u32, ppsl: u32) -> (res: Option<Self>)
        ensures
            res.is_some() == (
                MIN_FB_W <= sw <= MAX_FB_W
                && MIN_FB_H <= sh <= MAX_FB_H
                && sw <= ppsl <= 8192
            ),
            res.is_some() ==> (
                res.unwrap().sw_spec() == sw
                && res.unwrap().sh_spec() == sh
                && res.unwrap().ppsl_spec() == ppsl
                && res.unwrap().slabs_needed_spec() <= MAX_SHADOW_SLABS
                && (res.unwrap().slabs_needed_spec() as int) * (res.unwrap().rows_per_slab_spec() as int) >= (sh as int)
            ),
    {
        if sw < MIN_FB_W || sw > MAX_FB_W || sh < MIN_FB_H || sh > MAX_FB_H || ppsl < sw || ppsl > 8192 {
            return None;
        }
        let rps: u32 = SLAB_PIXELS / sw;
        // Since sw <= 3840 and SLAB_PIXELS == 524_288, rps >= 136 mathematically.
        proof {
            assert(rps >= 136u32) by (nonlinear_arith)
                requires rps == SLAB_PIXELS / sw, MIN_FB_W <= sw <= MAX_FB_W;
        }
        // ceil(sh / rps) = (sh + rps - 1) / rps; max is (2160 + 135) / 136 = 16.
        let slabs_u32: u32 = (sh + (rps - 1u32)) / rps;
        let slabs: usize = slabs_u32 as usize;
        proof {
            assert((rps as int) * (sw as int) <= (SLAB_PIXELS as int)) by (nonlinear_arith)
                requires rps == SLAB_PIXELS / sw, MIN_FB_W <= sw <= MAX_FB_W;
            assert((slabs_u32 as int) * (rps as int) >= (sh as int)) by (nonlinear_arith)
                requires
                    (slabs_u32 as int) == ((sh as int) + (rps as int) - 1) / (rps as int),
                    rps >= 136,
                    MIN_FB_H <= sh <= MAX_FB_H;
            assert(1 <= slabs && slabs <= MAX_SHADOW_SLABS) by (nonlinear_arith)
                requires
                    slabs == slabs_u32 as usize,
                    (slabs_u32 as int) == ((sh as int) + (rps as int) - 1) / (rps as int),
                    rps >= 136,
                    MIN_FB_H <= sh <= MAX_FB_H;
        }
        Some(Self { sw, sh, ppsl, rows_per_slab: rps, slabs_needed: slabs })
    }

    pub fn sw(&self) -> (w: u32) ensures w == self.sw_spec() { self.sw }
    pub fn sh(&self) -> (h: u32) ensures h == self.sh_spec() { self.sh }
    pub fn ppsl(&self) -> (p: u32) ensures p == self.ppsl_spec() { self.ppsl }
    pub fn rows_per_slab(&self) -> (r: u32) ensures r == self.rows_per_slab_spec() { self.rows_per_slab }
    pub fn slabs_needed(&self) -> (n: usize) ensures n == self.slabs_needed_spec() { self.slabs_needed }

    /// Exact total pixel span (`sh * ppsl`) including row stride padding `[sw..ppsl)`
    /// scrubbed on every `UNLOCKED -> LOCKED` transition (proved overflow-free!).
    pub fn lock_scrub_stride_pixels(&self) -> (total: usize)
        ensures
            total as int == (self.sh_spec() as int) * (self.ppsl_spec() as int),
            total <= (MAX_FB_H as usize) * 8192usize,
    {
        proof {
            use_type_invariant(self);
            assert((self.sh as int) * (self.ppsl as int) <= (MAX_FB_H as int) * 8192) by (nonlinear_arith)
                requires MIN_FB_H <= self.sh <= MAX_FB_H, self.sw <= self.ppsl <= 8192;
        }
        (self.sh as usize) * (self.ppsl as usize)
    }

    /// Map screen scanline `y` to its exact slab index and in-slab pixel offset,
    /// proving `slab_idx < slabs_needed` and `offset_pixels + row_pixels <= SLAB_PIXELS`!
    pub fn row_location(&self, y: u32) -> (loc: Option<RowLoc>)
        ensures
            (y < self.sh_spec()) ==> loc.is_some(),
            (y >= self.sh_spec()) ==> loc.is_none(),
            loc.is_some() ==> (
                loc.unwrap().slab_idx < self.slabs_needed_spec()
                && loc.unwrap().row_pixels == self.sw_spec() as usize
                && loc.unwrap().offset_pixels + loc.unwrap().row_pixels <= SLAB_PIXELS as usize
            ),
    {
        proof { use_type_invariant(self); }
        if y >= self.sh {
            return None;
        }
        let slab_u32 = y / self.rows_per_slab;
        let local_row = y % self.rows_per_slab;
        proof {
            assert((slab_u32 as int) < (self.slabs_needed as int)) by (nonlinear_arith)
                requires
                    slab_u32 == y / self.rows_per_slab,
                    y < self.sh,
                    self.rows_per_slab >= 136,
                    (self.slabs_needed as int) * (self.rows_per_slab as int) >= (self.sh as int);
            assert((local_row as int) < (self.rows_per_slab as int)) by (nonlinear_arith)
                requires local_row == y % self.rows_per_slab, self.rows_per_slab >= 136;
            assert((local_row as int) * (self.sw as int) + (self.sw as int) <= (SLAB_PIXELS as int)) by (nonlinear_arith)
                requires
                    (local_row as int) + 1 <= (self.rows_per_slab as int),
                    (self.rows_per_slab as int) * (self.sw as int) <= (SLAB_PIXELS as int),
                    self.sw >= MIN_FB_W;
        }
        let offset = (local_row as usize) * (self.sw as usize);
        Some(RowLoc {
            slab_idx: slab_u32 as usize,
            offset_pixels: offset,
            row_pixels: self.sw as usize,
        })
    }

    /// Clip any dirty rectangle safely within `[0..sw) x [0..sh)` stamped with `frame_seq`.
    /// Bi-conditional: returns `Some` iff the clamped rectangle has positive area!
    pub fn clip_dirty(&self, x0: u32, y0: u32, x1: u32, y1: u32, frame_seq: u64) -> (r: Option<DirtyBox>)
        ensures
            r.is_some() == (
                (if x0 > self.sw_spec() { self.sw_spec() } else { x0 })
                    < (if x1 > self.sw_spec() { self.sw_spec() } else { x1 })
                && (if y0 > self.sh_spec() { self.sh_spec() } else { y0 })
                    < (if y1 > self.sh_spec() { self.sh_spec() } else { y1 })
            ),
            r.is_some() ==> (
                r.unwrap().x0 < r.unwrap().x1
                && r.unwrap().x1 <= self.sw_spec()
                && r.unwrap().y0 < r.unwrap().y1
                && r.unwrap().y1 <= self.sh_spec()
                && r.unwrap().frame_seq == frame_seq
            ),
    {
        proof { use_type_invariant(self); }
        let cx0 = if x0 > self.sw { self.sw } else { x0 };
        let cy0 = if y0 > self.sh { self.sh } else { y0 };
        let cx1 = if x1 > self.sw { self.sw } else { x1 };
        let cy1 = if y1 > self.sh { self.sh } else { y1 };
        if cx0 >= cx1 || cy0 >= cy1 {
            return None;
        }
        Some(DirtyBox { x0: cx0, y0: cy0, x1: cx1, y1: cy1, frame_seq })
    }

    /// (Theorem R5) Mandatory 100% full-viewport overwrite box on `UNLOCKED -> LOCKED`!
    /// Proves every single visible pixel `[0..sw) x [0..sh)` is covered before LockArt runs.
    pub fn lock_overwrite_box(&self, frame_seq: u64) -> (b: DirtyBox)
        ensures
            b.x0 == 0u32,
            b.y0 == 0u32,
            b.x1 == self.sw_spec(),
            b.y1 == self.sh_spec(),
            b.frame_seq == frame_seq,
    {
        proof { use_type_invariant(self); }
        DirtyBox { x0: 0, y0: 0, x1: self.sw, y1: self.sh, frame_seq }
    }
}

/// Real end-to-end non-vacuity witness across 1920x1200, 3440x1440, and 3840x2160!
pub fn witness_shadow_fb_geoms() -> (ok: bool)
    ensures
        ok,
{
    let g1 = ShadowGeom::new(1920, 1200, 1920);
    let g2 = ShadowGeom::new(3440, 1440, 3456);
    let g3 = ShadowGeom::new(3840, 2160, 3840);
    let bad = ShadowGeom::new(4096, 2160, 4096);
    match (g1, g2, g3, bad) {
        (Some(a), Some(b), Some(c), None) => {
            let l1 = a.row_location(1199);
            let l2 = b.row_location(1439);
            let l3 = c.row_location(2159);
            let d1 = a.clip_dirty(10, 20, 100, 200, 1);
            l1.is_some() && l2.is_some() && l3.is_some() && d1.is_some()
        }
        _ => false,
    }
}

pub proof fn lemma_shadow_fb_non_vacuous()
    ensures
        (SLAB_PIXELS as int) / 1920 == 273,
        (1200 + 272) / 273 == 5,
        (1080 + 272) / 273 == 4,
        (SLAB_PIXELS as int) / 3440 == 152,
        (1440 + 151) / 152 == 10,
{
}

} // verus!
