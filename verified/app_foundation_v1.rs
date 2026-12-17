//! Phase 15A — Tiny, Trait-Free Concrete App Foundation Library (`#![no_std]`, Gate 8 Total).
//!
//! Contains ONLY small stateless `Copy` primitives proven reusable across CreateOS apps
//! (Rule of Two: `app_edit_v1` in Phase 15A, `app_sim_v1` in Phase 16):
//!   1. `RevClock`: strictly separated monotone `(C, S, R)` revisions (`content_rev`,
//!      `Option<saved_rev>`, `Option<run_rev>`). Proves `mark_ran_clean` NEVER clears `is_unsaved`.
//!   2. `UndoOpKind` + `UndoRecord12`: exact 12-bit minimal-fiber cursor position codec
//!      (`32 * 65 = 2,080 < 2^12 = 4,096`) and packed 22-bit undo record with bijection proofs.
//!   3. `DirtyRectU16`: workspace-clipped minimal dirty rectangle (`y0 >= top_y`, `12x16 <= 192 px`)
//!      for zero-overdraw cursor updates and `TrustedBar` (`y < 36`) exclusion.
//!
//! Gate 8 compliant: ZERO `requires` on any `pub` exec `fn`; ZERO `pub` fields on any
//! `#[verifier::type_invariant]` struct; ZERO generic traits; ZERO `unsafe`; ZERO floats.
//! `prod_display_v2` (`Dom 0 DisplayGate`) NEVER imports this crate (strict Simplex independence).

#![no_std]

use vstd::prelude::*;

verus! {

// ============================================================================
// 1. Monotone Revision Clock `(C, S, R)`
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum ClockErr {
    RevOverflow,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct RevClock {
    content_rev: u64,
    saved_rev: Option<u64>,
    run_rev: Option<u64>,
}

impl RevClock {
    pub closed spec fn spec_content(self) -> u64 {
        self.content_rev
    }

    pub closed spec fn spec_saved(self) -> Option<u64> {
        self.saved_rev
    }

    pub closed spec fn spec_run(self) -> Option<u64> {
        self.run_rev
    }

    pub open spec fn spec_is_unsaved(self) -> bool {
        match self.spec_saved() {
            Some(s) => s != self.spec_content(),
            None => true,
        }
    }

    pub open spec fn spec_is_run_stale(self) -> bool {
        match self.spec_run() {
            Some(r) => r != self.spec_content(),
            None => true,
        }
    }

    pub closed spec fn wf(self) -> bool {
        &&& (match self.saved_rev {
            Some(s) => s <= self.content_rev,
            None => true,
        })
        &&& (match self.run_rev {
            Some(r) => r <= self.content_rev,
            None => true,
        })
    }

    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.wf()
    }

    pub closed spec fn spec_clean() -> Self {
        RevClock {
            content_rev: 0u64,
            saved_rev: Some(0u64),
            run_rev: None,
        }
    }

    pub closed spec fn spec_unsaved() -> Self {
        RevClock {
            content_rev: 1u64,
            saved_rev: None,
            run_rev: None,
        }
    }

    pub closed spec fn spec_after_run(self) -> Self {
        RevClock {
            content_rev: self.content_rev,
            saved_rev: self.saved_rev,
            run_rev: Some(self.content_rev),
        }
    }

    pub fn new_clean() -> (c: Self)
        ensures
            c == Self::spec_clean(),
            c.wf(),
            c.spec_content() == 0u64,
            c.spec_saved() == Some(0u64),
            c.spec_run() == None::<u64>,
            !c.spec_is_unsaved(),
            c.spec_is_run_stale(),
    {
        RevClock {
            content_rev: 0u64,
            saved_rev: Some(0u64),
            run_rev: None,
        }
    }

    pub fn new_unsaved() -> (c: Self)
        ensures
            c == Self::spec_unsaved(),
            c.wf(),
            c.spec_content() == 1u64,
            c.spec_saved() == None::<u64>,
            c.spec_run() == None::<u64>,
            c.spec_is_unsaved(),
            c.spec_is_run_stale(),
    {
        RevClock {
            content_rev: 1u64,
            saved_rev: None,
            run_rev: None,
        }
    }

    pub fn content_rev(&self) -> (r: u64)
        ensures
            r == self.spec_content(),
        no_unwind
    {
        proof { use_type_invariant(self); }
        self.content_rev
    }

    pub fn saved_rev(&self) -> (r: Option<u64>)
        ensures
            r == self.spec_saved(),
    {
        proof { use_type_invariant(self); }
        self.saved_rev
    }

    pub fn run_rev(&self) -> (r: Option<u64>)
        ensures
            r == self.spec_run(),
    {
        proof { use_type_invariant(self); }
        self.run_rev
    }

    pub fn is_unsaved(&self) -> (u: bool)
        ensures
            u == self.spec_is_unsaved(),
    {
        proof { use_type_invariant(self); }
        match self.saved_rev {
            Some(s) => s != self.content_rev,
            None => true,
        }
    }

    pub fn is_run_stale(&self) -> (u: bool)
        ensures
            u == self.spec_is_run_stale(),
    {
        proof { use_type_invariant(self); }
        match self.run_rev {
            Some(r) => r != self.content_rev,
            None => true,
        }
    }

    /// Monotone content revision bump. Refuses on `u64::MAX` leaving `*self` unchanged.
    /// On success, strictly invalidates both `saved` and `run` freshness.
    pub fn mark_edited(&mut self) -> (res: Result<u64, ClockErr>)
        ensures
            final(self).wf(),
            old(self).spec_content() == u64::MAX ==> (
                res == Err::<u64, ClockErr>(ClockErr::RevOverflow)
                && *final(self) == *old(self)
            ),
            old(self).spec_content() < u64::MAX ==> (
                res == Ok::<u64, ClockErr>((old(self).spec_content() + 1u64) as u64)
                && final(self).spec_content() == old(self).spec_content() + 1u64
                && final(self).spec_saved() == old(self).spec_saved()
                && final(self).spec_run() == old(self).spec_run()
                && final(self).spec_is_unsaved()
                && final(self).spec_is_run_stale()
            ),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if self.content_rev == u64::MAX {
            return Err(ClockErr::RevOverflow);
        }
        let next = self.content_rev + 1u64;
        self.content_rev = next;
        Ok(next)
    }

    /// Marks the current content revision as durably saved (`S' = Some(C)`).
    /// Strictly preserves `C` and `R`.
    pub fn mark_saved(&mut self)
        ensures
            final(self).wf(),
            final(self).spec_content() == old(self).spec_content(),
            final(self).spec_saved() == Some(old(self).spec_content()),
            final(self).spec_run() == old(self).spec_run(),
            !final(self).spec_is_unsaved(),
            final(self).spec_is_run_stale() == old(self).spec_is_run_stale(),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        self.saved_rev = Some(self.content_rev);
    }

    /// Marks the current content revision as cleanly executed (`R' = Some(C)`).
    /// Strictly preserves `C` and `S` — mathematically impossible for Run to clear `is_unsaved`!
    pub fn mark_ran_clean(&mut self)
        ensures
            final(self).wf(),
            final(self).spec_content() == old(self).spec_content(),
            final(self).spec_saved() == old(self).spec_saved(),
            final(self).spec_run() == Some(old(self).spec_content()),
            final(self).spec_is_unsaved() == old(self).spec_is_unsaved(),
            !final(self).spec_is_run_stale(),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        self.run_rev = Some(self.content_rev);
    }

    pub fn reset_clean(&mut self)
        ensures
            *final(self) == Self::spec_clean(),
            final(self).wf(),
            !final(self).spec_is_unsaved(),
            final(self).spec_is_run_stale(),
        no_unwind
    {
        *self = RevClock {
            content_rev: 0u64,
            saved_rev: Some(0u64),
            run_rev: None,
        };
    }

    pub fn reset_unsaved(&mut self)
        ensures
            *final(self) == Self::spec_unsaved(),
            final(self).wf(),
            final(self).spec_is_unsaved(),
            final(self).spec_is_run_stale(),
        no_unwind
    {
        *self = RevClock {
            content_rev: 1u64,
            saved_rev: None,
            run_rev: None,
        };
    }
}

// ============================================================================
// 2. 12-Bit Minimal-Fiber Position & Packed 22-Bit Undo Delta Codec
// ============================================================================

pub const PACK_MAX_LINES: u8 = 32u8;
pub const PACK_MAX_COLS: u8 = 64u8;
pub const PACK_COLS_STRIDE: u16 = 65u16;
pub const PACK_POS_LIMIT: u16 = 2080u16; // 32 * 65 = 2,080 < 4,096 = 2^12

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum UndoOpKind {
    InsertChar,
    DeleteChar,
    SplitLine,
    JoinLine,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct UndoRecord12 {
    pub kind: UndoOpKind,
    pub line: u8,
    pub col: u8,
    pub ch: u8,
}

pub open spec fn spec_is_printable_ascii(b: u8) -> bool {
    0x20u8 <= b && b <= 0x7Eu8
}

pub open spec fn spec_pos_valid(line: u8, col: u8) -> bool {
    line < PACK_MAX_LINES && col <= PACK_MAX_COLS
}

pub open spec fn spec_pack_pos_12(line: u8, col: u8) -> Option<u16> {
    if spec_pos_valid(line, col) {
        Some(((line as u16) * PACK_COLS_STRIDE + (col as u16)) as u16)
    } else {
        None
    }
}

pub open spec fn spec_unpack_pos_12(code: u16) -> Option<(u8, u8)> {
    if code < PACK_POS_LIMIT {
        Some(((code / PACK_COLS_STRIDE) as u8, (code % PACK_COLS_STRIDE) as u8))
    } else {
        None
    }
}

pub fn pack_pos_12(line: u8, col: u8) -> (res: Option<u16>)
    ensures
        res == spec_pack_pos_12(line, col),
        match res {
            Some(code) => code < PACK_POS_LIMIT && (code & 0xF000u16) == 0u16,
            None => !spec_pos_valid(line, col),
        },
    no_unwind
{
    if line < PACK_MAX_LINES && col <= PACK_MAX_COLS {
        let code: u16 = (line as u16) * PACK_COLS_STRIDE + (col as u16);
        proof {
            assert(code < 2080u16);
            assert(code < 2080u16 ==> (code & 0xF000u16) == 0u16) by (bit_vector);
        }
        Some(code)
    } else {
        None
    }
}

pub fn unpack_pos_12(code: u16) -> (res: Option<(u8, u8)>)
    ensures
        res == spec_unpack_pos_12(code),
        match res {
            Some((l, c)) => spec_pos_valid(l, c) && spec_pack_pos_12(l, c) == Some(code),
            None => code >= PACK_POS_LIMIT,
        },
    no_unwind
{
    if code < PACK_POS_LIMIT {
        let l: u8 = (code / PACK_COLS_STRIDE) as u8;
        let c: u8 = (code % PACK_COLS_STRIDE) as u8;
        Some((l, c))
    } else {
        None
    }
}

pub proof fn lemma_pack_unpack_pos_12(line: u8, col: u8)
    requires
        spec_pos_valid(line, col),
    ensures
        spec_pack_pos_12(line, col).is_some(),
        spec_pack_pos_12(line, col).unwrap() < PACK_POS_LIMIT,
        spec_unpack_pos_12(spec_pack_pos_12(line, col).unwrap()) == Some((line, col)),
{
    let code = ((line as u16) * PACK_COLS_STRIDE + (col as u16)) as u16;
    assert(code < PACK_POS_LIMIT);
    assert((code as int) / 65 == line as int);
    assert((code as int) % 65 == col as int);
}

pub open spec fn spec_kind_bits(k: UndoOpKind) -> u32 {
    match k {
        UndoOpKind::InsertChar => 0u32,
        UndoOpKind::DeleteChar => 1u32,
        UndoOpKind::SplitLine => 2u32,
        UndoOpKind::JoinLine => 3u32,
    }
}

pub open spec fn spec_bits_to_kind(bits: u32) -> UndoOpKind {
    if bits == 0u32 {
        UndoOpKind::InsertChar
    } else if bits == 1u32 {
        UndoOpKind::DeleteChar
    } else if bits == 2u32 {
        UndoOpKind::SplitLine
    } else {
        UndoOpKind::JoinLine
    }
}

pub open spec fn spec_undo_record_valid(rec: UndoRecord12) -> bool {
    &&& spec_pos_valid(rec.line, rec.col)
    &&& match rec.kind {
        UndoOpKind::InsertChar | UndoOpKind::DeleteChar => spec_is_printable_ascii(rec.ch),
        UndoOpKind::SplitLine | UndoOpKind::JoinLine => rec.ch == 0u8,
    }
}

pub open spec fn spec_pack_undo_record(rec: UndoRecord12) -> Option<u32> {
    if spec_undo_record_valid(rec) {
        let pos: u32 = ((rec.line as u32) * 65u32 + (rec.col as u32)) as u32;
        let kbits: u32 = spec_kind_bits(rec.kind);
        let ch: u32 = rec.ch as u32;
        Some(pos | (kbits << 12u32) | (ch << 14u32))
    } else {
        None
    }
}

pub open spec fn spec_unpack_undo_record(word: u32) -> Option<UndoRecord12> {
    if (word & 0xFFC0_0000u32) != 0u32 {
        None
    } else {
        let pos: u16 = (word & 0x0FFFu32) as u16;
        let kbits: u32 = (word >> 12u32) & 3u32;
        let ch: u8 = ((word >> 14u32) & 0xFFu32) as u8;
        let kind = spec_bits_to_kind(kbits);
        match spec_unpack_pos_12(pos) {
            Some((line, col)) => {
                let rec = UndoRecord12 { kind, line, col, ch };
                if spec_undo_record_valid(rec) {
                    Some(rec)
                } else {
                    None
                }
            }
            None => None,
        }
    }
}

proof fn lemma_pack_bits_roundtrip(pos: u32, kbits: u32, ch: u32)
    requires
        pos < 2080u32,
        kbits < 4u32,
        ch < 128u32,
    ensures
        ({
            let w: u32 = pos | (kbits << 12u32) | (ch << 14u32);
            &&& (w & 0xFFC0_0000u32) == 0u32
            &&& (w & 0x0FFFu32) == pos
            &&& ((w >> 12u32) & 3u32) == kbits
            &&& ((w >> 14u32) & 0xFFu32) == ch
        }),
{
    assert(
        pos < 2080u32 && kbits < 4u32 && ch < 128u32 ==> (
            (((pos | (kbits << 12u32) | (ch << 14u32)) & 0xFFC0_0000u32) == 0u32)
            && (((pos | (kbits << 12u32) | (ch << 14u32)) & 0x0FFFu32) == pos)
            && ((((pos | (kbits << 12u32) | (ch << 14u32)) >> 12u32) & 3u32) == kbits)
            && ((((pos | (kbits << 12u32) | (ch << 14u32)) >> 14u32) & 0xFFu32) == ch)
        )
    ) by (bit_vector);
}

proof fn lemma_unpack_repack_word(w: u32)
    requires
        (w & 0xFFC0_0000u32) == 0u32,
    ensures
        (w & 0x0FFFu32) < 4096u32,
        ((w >> 12u32) & 3u32) < 4u32,
        ((w >> 14u32) & 0xFFu32) < 256u32,
        ({
            let pos = w & 0x0FFFu32;
            let kbits = (w >> 12u32) & 3u32;
            let ch = (w >> 14u32) & 0xFFu32;
            (pos | (kbits << 12u32) | (ch << 14u32)) == w
        }),
{
    assert(
        (w & 0xFFC0_0000u32) == 0u32 ==> (
            ((w & 0x0FFFu32) < 4096u32)
            && (((w >> 12u32) & 3u32) < 4u32)
            && (((w >> 14u32) & 0xFFu32) < 256u32)
            && (((w & 0x0FFFu32) | (((w >> 12u32) & 3u32) << 12u32) | (((w >> 14u32) & 0xFFu32) << 14u32)) == w)
        )
    ) by (bit_vector);
}

pub fn pack_undo_record(rec: UndoRecord12) -> (res: Option<u32>)
    ensures
        res == spec_pack_undo_record(rec),
        match res {
            Some(w) => (w & 0xFFC0_0000u32) == 0u32 && spec_unpack_undo_record(w) == Some(rec),
            None => !spec_undo_record_valid(rec),
        },
    no_unwind
{
    let valid_ch = match rec.kind {
        UndoOpKind::InsertChar | UndoOpKind::DeleteChar => rec.ch >= 0x20u8 && rec.ch <= 0x7Eu8,
        UndoOpKind::SplitLine | UndoOpKind::JoinLine => rec.ch == 0u8,
    };
    if !valid_ch {
        return None;
    }
    let Some(pos16) = pack_pos_12(rec.line, rec.col) else {
        return None;
    };
    let pos: u32 = pos16 as u32;
    let kbits: u32 = match rec.kind {
        UndoOpKind::InsertChar => 0u32,
        UndoOpKind::DeleteChar => 1u32,
        UndoOpKind::SplitLine => 2u32,
        UndoOpKind::JoinLine => 3u32,
    };
    let ch: u32 = rec.ch as u32;
    let w: u32 = pos | (kbits << 12u32) | (ch << 14u32);
    proof {
        lemma_pack_bits_roundtrip(pos, kbits, ch);
        lemma_pack_unpack_pos_12(rec.line, rec.col);
    }
    Some(w)
}

pub fn unpack_undo_record(word: u32) -> (res: Option<UndoRecord12>)
    ensures
        res == spec_unpack_undo_record(word),
        match res {
            Some(rec) => spec_undo_record_valid(rec) && spec_pack_undo_record(rec) == Some(word),
            None => true,
        },
    no_unwind
{
    if (word & 0xFFC0_0000u32) != 0u32 {
        return None;
    }
    proof {
        lemma_unpack_repack_word(word);
    }
    let pos16: u16 = (word & 0x0FFFu32) as u16;
    let Some((line, col)) = unpack_pos_12(pos16) else {
        return None;
    };
    let kbits: u32 = (word >> 12u32) & 3u32;
    let ch: u8 = ((word >> 14u32) & 0xFFu32) as u8;
    let kind = if kbits == 0u32 {
        UndoOpKind::InsertChar
    } else if kbits == 1u32 {
        UndoOpKind::DeleteChar
    } else if kbits == 2u32 {
        UndoOpKind::SplitLine
    } else {
        UndoOpKind::JoinLine
    };
    let valid_ch = match kind {
        UndoOpKind::InsertChar | UndoOpKind::DeleteChar => ch >= 0x20u8 && ch <= 0x7Eu8,
        UndoOpKind::SplitLine | UndoOpKind::JoinLine => ch == 0u8,
    };
    if !valid_ch {
        return None;
    }
    let rec = UndoRecord12 { kind, line, col, ch };
    proof {
        assert(((line as u32) * 65u32 + (col as u32)) == (pos16 as u32));
        assert(spec_kind_bits(kind) == kbits);
        assert((rec.ch as u32) == ((word >> 14u32) & 0xFFu32));
    }
    Some(rec)
}

// ============================================================================
// 3. Minimal Workspace-Clipped Dirty Rectangle (`DirtyRectU16`)
// ============================================================================

pub const CURSOR_DIRTY_W: u16 = 12u16;
pub const CURSOR_DIRTY_H: u16 = 16u16;
pub const CURSOR_DIRTY_MAX_PX: u32 = 192u32; // 12 * 16 = 192 pixels

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct DirtyRectU16 {
    x0: u16,
    y0: u16,
    x1: u16,
    y1: u16,
}

impl DirtyRectU16 {
    pub closed spec fn sx0(self) -> u16 { self.x0 }
    pub closed spec fn sy0(self) -> u16 { self.y0 }
    pub closed spec fn sx1(self) -> u16 { self.x1 }
    pub closed spec fn sy1(self) -> u16 { self.y1 }

    pub closed spec fn wf(self) -> bool {
        self.x0 <= self.x1 && self.y0 <= self.y1
    }

    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.wf()
    }

    pub open spec fn spec_is_empty(self) -> bool {
        self.sx0() == self.sx1() || self.sy0() == self.sy1()
    }

    pub open spec fn spec_width(self) -> int {
        (self.sx1() as int) - (self.sx0() as int)
    }

    pub open spec fn spec_height(self) -> int {
        (self.sy1() as int) - (self.sy0() as int)
    }

    pub open spec fn spec_area(self) -> int {
        self.spec_width() * self.spec_height()
    }

    pub open spec fn spec_intersects(self, rx0: u16, ry0: u16, rx1: u16, ry1: u16) -> bool {
        !self.spec_is_empty()
            && rx0 < rx1
            && ry0 < ry1
            && self.sx0() < rx1
            && rx0 < self.sx1()
            && self.sy0() < ry1
            && ry0 < self.sy1()
    }

    pub fn empty() -> (r: Self)
        ensures
            r.wf(),
            r.spec_is_empty(),
            r.spec_area() == 0,
    {
        DirtyRectU16 { x0: 0u16, y0: 0u16, x1: 0u16, y1: 0u16 }
    }

    pub fn x0(&self) -> (v: u16)
        ensures v == self.sx0()
    {
        proof { use_type_invariant(self); }
        self.x0
    }

    pub fn y0(&self) -> (v: u16)
        ensures v == self.sy0()
    {
        proof { use_type_invariant(self); }
        self.y0
    }

    pub fn x1(&self) -> (v: u16)
        ensures v == self.sx1()
    {
        proof { use_type_invariant(self); }
        self.x1
    }

    pub fn y1(&self) -> (v: u16)
        ensures v == self.sy1()
    {
        proof { use_type_invariant(self); }
        self.y1
    }

    pub fn is_empty(&self) -> (e: bool)
        ensures e == self.spec_is_empty()
    {
        proof { use_type_invariant(self); }
        self.x0 == self.x1 || self.y0 == self.y1
    }

    pub fn width(&self) -> (w: u16)
        ensures (w as int) == self.spec_width()
    {
        proof { use_type_invariant(self); }
        self.x1 - self.x0
    }

    pub fn height(&self) -> (h: u16)
        ensures (h as int) == self.spec_height()
    {
        proof { use_type_invariant(self); }
        self.y1 - self.y0
    }

    pub fn area_px(&self) -> (a: u32)
        ensures (a as int) == self.spec_area()
    {
        proof { use_type_invariant(self); }
        let w: u32 = (self.x1 - self.x0) as u32;
        let h: u32 = (self.y1 - self.y0) as u32;
        proof {
            assert((w as int) * (h as int) <= u32::MAX as int) by (nonlinear_arith)
                requires
                    0 <= w <= u16::MAX,
                    0 <= h <= u16::MAX;
        }
        w * h
    }

    /// Clips `(x, y, w, h)` to workspace `[0..sw) x [top_y..sh)`, guaranteeing:
    ///   - Non-empty rects ALWAYS satisfy `y0 >= top_y` (never touches `TrustedBar` `y < 36`!),
    ///   - `x1 <= sw`, `y1 <= sh`, `width <= w`, `height <= h`, `area <= w * h`.
    pub fn from_origin_size_clipped(
        x: u16,
        y: u16,
        w: u16,
        h: u16,
        top_y: u16,
        sw: u16,
        sh: u16,
    ) -> (r: Self)
        ensures
            r.wf(),
            r.spec_area() <= (w as int) * (h as int),
            !r.spec_is_empty() ==> (
                r.sy0() >= top_y
                && r.sx1() <= sw
                && r.sy1() <= sh
                && r.spec_width() <= (w as int)
                && r.spec_height() <= (h as int)
            ),
    {
        let raw_x1: u32 = (x as u32) + (w as u32);
        let raw_y1: u32 = (y as u32) + (h as u32);
        let cx0: u16 = if x > sw { sw } else { x };
        let cx1: u16 = if raw_x1 > (sw as u32) { sw } else { raw_x1 as u16 };
        let cy0: u16 = if y < top_y { top_y } else if y > sh { sh } else { y };
        let cy1: u16 = if raw_y1 > (sh as u32) { sh } else { raw_y1 as u16 };
        if cx0 < cx1 && cy0 < cy1 {
            let r = DirtyRectU16 { x0: cx0, y0: cy0, x1: cx1, y1: cy1 };
            proof {
                assert(r.spec_width() <= (w as int));
                assert(r.spec_height() <= (h as int));
                assert(r.spec_area() <= (w as int) * (h as int)) by (nonlinear_arith)
                    requires
                        r.spec_area() == r.spec_width() * r.spec_height(),
                        0 <= r.spec_width() <= (w as int),
                        0 <= r.spec_height() <= (h as int);
            }
            r
        } else {
            let r = DirtyRectU16 { x0: 0u16, y0: 0u16, x1: 0u16, y1: 0u16 };
            proof {
                assert(r.spec_width() == 0 && r.spec_height() == 0);
                assert(r.spec_area() <= (w as int) * (h as int)) by (nonlinear_arith)
                    requires
                        r.spec_area() == r.spec_width() * r.spec_height(),
                        r.spec_width() == 0,
                        r.spec_height() == 0,
                        0 <= w as int,
                        0 <= h as int;
            }
            r
        }
    }

    /// Exact `12x16` hardware cursor dirty rectangle clipped strictly below `top_y` (`TrustedBar`).
    pub fn cursor_dirty_box(cx: u16, cy: u16, top_y: u16, sw: u16, sh: u16) -> (r: Self)
        ensures
            r.wf(),
            r.spec_area() <= CURSOR_DIRTY_MAX_PX as int,
            !r.spec_is_empty() ==> (
                r.sy0() >= top_y
                && r.sx1() <= sw
                && r.sy1() <= sh
                && r.spec_width() <= CURSOR_DIRTY_W as int
                && r.spec_height() <= CURSOR_DIRTY_H as int
            ),
    {
        Self::from_origin_size_clipped(cx, cy, CURSOR_DIRTY_W, CURSOR_DIRTY_H, top_y, sw, sh)
    }

    pub fn intersects(&self, rx0: u16, ry0: u16, rx1: u16, ry1: u16) -> (hit: bool)
        ensures
            hit == self.spec_intersects(rx0, ry0, rx1, ry1),
    {
        proof { use_type_invariant(self); }
        self.x0 < self.x1
            && self.y0 < self.y1
            && rx0 < rx1
            && ry0 < ry1
            && self.x0 < rx1
            && rx0 < self.x1
            && self.y0 < ry1
            && ry0 < self.y1
    }
}

// ============================================================================
// 4. Positive + Negative Boundary Witnesses & Non-Vacuity Canary
// ============================================================================

pub proof fn lemma_run_never_clears_unsaved(c: RevClock)
    requires
        c.wf(),
        c.spec_is_unsaved(),
    ensures
        c.spec_after_run().wf(),
        c.spec_after_run().spec_content() == c.spec_content(),
        c.spec_after_run().spec_saved() == c.spec_saved(),
        c.spec_after_run().spec_is_unsaved(),
        !c.spec_after_run().spec_is_run_stale(),
{}

pub proof fn lemma_app_foundation_v1_non_vacuous()
    ensures
        RevClock::spec_clean().wf(),
        !RevClock::spec_clean().spec_is_unsaved(),
        RevClock::spec_unsaved().wf(),
        RevClock::spec_unsaved().spec_is_unsaved(),
        spec_pack_pos_12(31u8, 64u8) == Some(2079u16),
        spec_unpack_pos_12(2079u16) == Some((31u8, 64u8)),
        spec_pack_pos_12(32u8, 0u8) == None::<u16>,
        spec_pack_pos_12(0u8, 65u8) == None::<u16>,
        spec_unpack_pos_12(2080u16) == None::<(u8, u8)>,
{
    lemma_pack_unpack_pos_12(31u8, 64u8);
    lemma_run_never_clears_unsaved(RevClock::spec_unsaved());
}

} // verus!
