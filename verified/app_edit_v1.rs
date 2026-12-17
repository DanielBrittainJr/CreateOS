//! Phase 15A — Gold-Tier Gate-8 Verified Editor State Machine (`#![no_std]`, zero heap).
//!
//! Replaces unverified `edit_buf_v2.rs` internals with a mathematically proved state machine:
//!   - All fields PRIVATE under `#[verifier::type_invariant]` (`wf(self)`):
//!     * `1 <= line_count <= 32`, `cur_line < line_count`, `cur_col <= line_lens[cur_line] <= 64`,
//!     * Active bytes are printable ASCII (`0x20..=0x7E`), inactive/trailing bytes are strictly `0`,
//!     * `RevClock` separates `(C, S, R)` so `mark_ran_clean` NEVER clears `is_unsaved`,
//!     * Bounded 64-entry 12-bit-packed undo ring bound to `undo_session_gen`.
//!   - Every public mutator mutates IN PLACE (`&mut self`) for minimal kernel stack frames (Gate 6),
//!     has ZERO `requires` (Gate 8 total), and returns `Result<EditApplied, EditReject>` proving
//!     strict refusal immutability: `res.is_err() ==> *final(self) == *old(self)`.
//!   - Proves exact text + cursor invertibility (`InsertChar -> Undo`, `Backspace(char) -> Undo`,
//!     `Newline -> Undo`) directly on the real exec primitives.

#![no_std]

extern crate app_foundation_v1;

use app_foundation_v1::{
    pack_undo_record, spec_is_printable_ascii, spec_unpack_undo_record, unpack_undo_record,
    RevClock, UndoOpKind, UndoRecord12,
};
use vstd::prelude::*;

verus! {

pub const EDIT_MAX_LINES: usize = 32;
pub const EDIT_MAX_COLS: usize = 64;
pub const EDIT_MAX_NAME: usize = 20;
pub const EDIT_TEXT_BYTES: usize = 2048; // 32 * 64
pub const EDIT_UNDO_CAP: usize = 64;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum EditOpV1 {
    MoveUp,
    MoveDown,
    MoveLeft,
    MoveRight,
    MoveHome,
    MoveEnd,
    SetCursor { line: usize, col: usize },
    InsertChar(u8),
    Backspace,
    DeleteChar,
    Newline,
    Undo { session_gen: u64 },
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum EditApplied {
    CursorMoved,
    TextEdited { content_rev: u64 },
    Undone { content_rev: u64 },
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum EditReject {
    LineOutOfRange,
    NonPrintable,
    LineFull,
    BufferFull,
    AtStart,
    AtEnd,
    MergeOverflow,
    RevOverflow,
    SessionMismatch,
    UndoEmpty,
    UndoInvalid,
}

/// Trigger-friendly 2D cell accessor over the flat 2048-byte buffer.
pub open spec fn cell(text: Seq<u8>, r: int, c: int) -> u8 {
    text[r * 64 + c]
}

pub open spec fn spec_ring_slot(head: int, len: int, k: int) -> int {
    (head + 64 - len + k) % 64
}

pub open spec fn spec_line_from(text: Seq<u8>, lens: Seq<u8>, r: int) -> Seq<u8> {
    text.subrange(r * 64, r * 64 + (lens[r] as int))
}

struct EditData {
    text: [u8; 2048],
    line_lens: [u8; 32],
    line_count: usize,
    cur_line: usize,
    cur_col: usize,
    clock: RevClock,
    err_line: usize,
    name: [u8; 20],
    name_len: u8,
    undo_ring: [u32; 64],
    undo_head: usize,
    undo_len: usize,
    undo_session_gen: u64,
}

impl EditData {
    spec fn wf(self) -> bool {
        &&& self.text@.len() == 2048
        &&& self.line_lens@.len() == 32
        &&& self.name@.len() == 20
        &&& self.undo_ring@.len() == 64
        &&& 1 <= self.line_count <= 32
        &&& self.cur_line < self.line_count
        &&& self.err_line <= self.line_count
        &&& self.name_len <= 20
        &&& self.clock.wf()
        &&& self.undo_head < 64
        &&& self.undo_len <= 64
        &&& forall|r: int| 0 <= r < 32 ==> (
            #[trigger] self.line_lens@[r] <= 64u8
            && (r >= self.line_count ==> self.line_lens@[r] == 0u8)
        )
        &&& (self.cur_col as int) <= (self.line_lens@[self.cur_line as int] as int)
        &&& forall|r: int, c: int| 0 <= r < 32 && 0 <= c < 64 ==> {
            let b = #[trigger] cell(self.text@, r, c);
            if c < (self.line_lens@[r] as int) {
                spec_is_printable_ascii(b)
            } else {
                b == 0u8
            }
        }
        &&& forall|i: int| (self.name_len as int) <= i < 20 ==> #[trigger] self.name@[i] == 0u8
        &&& forall|k: int| 0 <= k < (self.undo_len as int) ==>
            spec_unpack_undo_record(
                self.undo_ring@[#[trigger] spec_ring_slot(self.undo_head as int, self.undo_len as int, k)]
            ).is_some()
    }

    spec fn line(self, r: int) -> Seq<u8> {
        spec_line_from(self.text@, self.line_lens@, r)
    }

    spec fn top_undo(self) -> Option<UndoRecord12> {
        if self.undo_len == 0 {
            None
        } else {
            let slot = ((self.undo_head as int) + 63) % 64;
            spec_unpack_undo_record(self.undo_ring@[slot])
        }
    }

    spec fn text_eq(self, other: Self) -> bool {
        &&& self.line_count == other.line_count
        &&& forall|r: int| 0 <= r < (self.line_count as int) ==>
            #[trigger] self.line(r) =~= other.line(r)
    }

    spec fn undo_ok(self) -> bool {
        &&& self.undo_head < 64
        &&& self.undo_len <= 64
        &&& forall|k: int| 0 <= k < (self.undo_len as int) ==>
            spec_unpack_undo_record(
                self.undo_ring@[#[trigger] spec_ring_slot(self.undo_head as int, self.undo_len as int, k)]
            ).is_some()
    }

    spec fn name_ok(self) -> bool {
        &&& self.name_len <= 20
        &&& forall|i: int| (self.name_len as int) <= i < 20 ==> #[trigger] self.name@[i] == 0u8
    }

    #[inline(always)]
    fn set_cell(&mut self, r: usize, c: usize, v: u8)
        requires
            r < 32,
            c < 64,
        ensures
            final(self).line_lens@ == old(self).line_lens@,
            final(self).line_count == old(self).line_count,
            final(self).cur_line == old(self).cur_line,
            final(self).cur_col == old(self).cur_col,
            final(self).clock == old(self).clock,
            final(self).err_line == old(self).err_line,
            final(self).name@ == old(self).name@,
            final(self).name_len == old(self).name_len,
            final(self).undo_ring@ == old(self).undo_ring@,
            final(self).undo_head == old(self).undo_head,
            final(self).undo_len == old(self).undo_len,
            final(self).undo_session_gen == old(self).undo_session_gen,
            cell(final(self).text@, r as int, c as int) == v,
            forall|rr: int, cc: int| 0 <= rr < 32 && 0 <= cc < 64 && (rr != r || cc != c) ==>
                #[trigger] cell(final(self).text@, rr, cc) == cell(old(self).text@, rr, cc),
        no_unwind
    {
        self.text[r * EDIT_MAX_COLS + c] = v;
        proof {
            assert forall|rr: int, cc: int| 0 <= rr < 32 && 0 <= cc < 64 && (rr != r || cc != c) implies
                #[trigger] cell(self.text@, rr, cc) == cell(old(self).text@, rr, cc)
            by {
                assert(rr * 64 + cc != (r as int) * 64 + (c as int));
            }
        }
    }

    fn push_undo_word(&mut self, word: u32)
        requires
            old(self).wf(),
            spec_unpack_undo_record(word).is_some(),
        ensures
            final(self).wf(),
            final(self).text_eq(*old(self)),
            final(self).line_lens@ == old(self).line_lens@,
            final(self).text@ == old(self).text@,
            final(self).cur_line == old(self).cur_line,
            final(self).cur_col == old(self).cur_col,
            final(self).clock == old(self).clock,
            final(self).err_line == old(self).err_line,
            final(self).undo_session_gen == old(self).undo_session_gen,
            final(self).undo_len == if old(self).undo_len < 64 { old(self).undo_len + 1 } else { 64 },
            final(self).top_undo() == spec_unpack_undo_record(word),
        no_unwind
    {
        let old_head = self.undo_head;
        let old_len = self.undo_len;
        let new_head = (old_head + 1) % EDIT_UNDO_CAP;
        let new_len = if old_len < EDIT_UNDO_CAP { old_len + 1 } else { EDIT_UNDO_CAP };
        self.undo_ring[old_head] = word;
        self.undo_head = new_head;
        self.undo_len = new_len;
        proof {
            assert(((new_head as int) + 63) % 64 == old_head as int);
            assert forall|k: int| 0 <= k < new_len implies
                spec_unpack_undo_record(
                    self.undo_ring@[#[trigger] spec_ring_slot(new_head as int, new_len as int, k)]
                ).is_some()
            by {
                let s = spec_ring_slot(new_head as int, new_len as int, k);
                if k == new_len - 1 {
                    assert(s == old_head as int);
                } else {
                    let prev_k = if old_len < 64 { k } else { k + 1 };
                    assert(0 <= prev_k < old_len);
                    assert(s == spec_ring_slot(old_head as int, old_len as int, prev_k));
                    assert(s != old_head as int);
                }
            }
        }
    }

    fn pop_undo_word(&mut self) -> (word: u32)
        requires
            old(self).wf(),
            old(self).undo_len > 0,
        ensures
            final(self).wf(),
            final(self).text_eq(*old(self)),
            final(self).line_lens@ == old(self).line_lens@,
            final(self).text@ == old(self).text@,
            final(self).cur_line == old(self).cur_line,
            final(self).cur_col == old(self).cur_col,
            final(self).clock == old(self).clock,
            final(self).err_line == old(self).err_line,
            final(self).undo_session_gen == old(self).undo_session_gen,
            final(self).undo_len == old(self).undo_len - 1,
            spec_unpack_undo_record(word) == old(self).top_undo(),
            spec_unpack_undo_record(word).is_some(),
        no_unwind
    {
        let old_head = self.undo_head;
        let old_len = self.undo_len;
        let prev_head = (old_head + EDIT_UNDO_CAP - 1) % EDIT_UNDO_CAP;
        let word = self.undo_ring[prev_head];
        let new_len = old_len - 1;
        proof {
            assert(spec_ring_slot(old_head as int, old_len as int, old_len as int - 1) == prev_head as int);
            assert(spec_unpack_undo_record(word).is_some());
        }
        self.undo_ring[prev_head] = 0u32;
        self.undo_head = prev_head;
        self.undo_len = new_len;
        proof {
            assert forall|k: int| 0 <= k < new_len implies
                spec_unpack_undo_record(
                    self.undo_ring@[#[trigger] spec_ring_slot(prev_head as int, new_len as int, k)]
                ).is_some()
            by {
                let s = spec_ring_slot(prev_head as int, new_len as int, k);
                assert(s == spec_ring_slot(old_head as int, old_len as int, k));
                assert(s != prev_head as int);
            }
        }
        word
    }

    fn raw_insert_char_at(&mut self, row: usize, col: usize, ch: u8)
        requires
            old(self).wf(),
            row < old(self).line_count,
            col <= old(self).line_lens@[row as int],
            old(self).line_lens@[row as int] < 64u8,
            spec_is_printable_ascii(ch),
        ensures
            final(self).wf(),
            final(self).line_count == old(self).line_count,
            final(self).cur_line == old(self).cur_line,
            final(self).clock == old(self).clock,
            final(self).err_line == old(self).err_line,
            final(self).undo_len == old(self).undo_len,
            final(self).undo_session_gen == old(self).undo_session_gen,
            final(self).top_undo() == old(self).top_undo(),
            final(self).line_lens@[row as int] == old(self).line_lens@[row as int] + 1,
            forall|r: int| 0 <= r < (final(self).line_count as int) && r != row ==>
                #[trigger] final(self).line(r) =~= old(self).line(r),
            final(self).line(row as int) =~=
                old(self).line(row as int).subrange(0, col as int)
                    .push(ch)
                    .add(old(self).line(row as int).subrange(col as int, old(self).line_lens@[row as int] as int)),
        no_unwind
    {
        let len = self.line_lens[row] as usize;
        let base = row * EDIT_MAX_COLS;
        let mut i = len;
        while i > col
            invariant
                self.line_count == old(self).line_count,
                row < self.line_count <= 32,
                base == row * 64,
                col <= i <= len < 64,
                len == old(self).line_lens@[row as int] as usize,
                self.line_lens@ == old(self).line_lens@,
                self.cur_line == old(self).cur_line,
                self.cur_col == old(self).cur_col,
                self.clock == old(self).clock,
                self.err_line == old(self).err_line,
                self.name@ == old(self).name@,
                self.name_len == old(self).name_len,
                self.undo_ring@ == old(self).undo_ring@,
                self.undo_head == old(self).undo_head,
                self.undo_len == old(self).undo_len,
                self.undo_session_gen == old(self).undo_session_gen,
                forall|r: int, c: int| 0 <= r < 32 && 0 <= c < 64 && r != row ==>
                    #[trigger] cell(self.text@, r, c) == cell(old(self).text@, r, c),
                forall|c: int| 0 <= c < i ==>
                    #[trigger] cell(self.text@, row as int, c) == cell(old(self).text@, row as int, c),
                forall|c: int| i < c <= len ==>
                    #[trigger] cell(self.text@, row as int, c) == cell(old(self).text@, row as int, c - 1),
                forall|c: int| len + 1 <= c < 64 ==>
                    #[trigger] cell(self.text@, row as int, c) == 0u8,
            decreases i - col,
        {
            let v = self.text[base + i - 1];
            proof { assert(v == cell(self.text@, row as int, i as int - 1)); }
            self.set_cell(row, i, v);
            i -= 1;
        }
        self.set_cell(row, col, ch);
        self.line_lens[row] = (len + 1) as u8;
        proof {
            let old_s = old(self).line(row as int);
            let new_s = self.line(row as int);
            let expected = old_s.subrange(0, col as int).push(ch).add(old_s.subrange(col as int, len as int));
            assert(new_s.len() == expected.len());
            assert forall|c: int| 0 <= c < new_s.len() implies new_s[c] == expected[c] by {
                if c < col as int {
                    assert(cell(self.text@, row as int, c) == cell(old(self).text@, row as int, c));
                } else if c == col as int {
                    assert(cell(self.text@, row as int, c) == ch);
                } else {
                    assert(cell(self.text@, row as int, c) == cell(old(self).text@, row as int, c - 1));
                }
            }
            assert(new_s =~= expected);
            assert forall|r: int, c: int| 0 <= r < 32 && 0 <= c < 64 implies ({
                let b = #[trigger] cell(self.text@, r, c);
                if c < (self.line_lens@[r] as int) { spec_is_printable_ascii(b) } else { b == 0u8 }
            }) by {
                if r != row as int {
                    assert(cell(self.text@, r, c) == cell(old(self).text@, r, c));
                } else if c < col as int {
                    assert(cell(self.text@, r, c) == cell(old(self).text@, r, c));
                } else if c == col as int {
                    assert(cell(self.text@, r, c) == ch);
                } else if c <= len as int {
                    assert(cell(self.text@, r, c) == cell(old(self).text@, r, c - 1));
                } else {
                    assert(cell(self.text@, r, c) == 0u8);
                }
            }
            assert forall|r: int| 0 <= r < (self.line_count as int) && r != row implies
                #[trigger] self.line(r) =~= old(self).line(r)
            by {
                assert forall|c: int| 0 <= c < self.line_lens@[r] as int implies
                    self.line(r)[c] == old(self).line(r)[c]
                by {
                    assert(cell(self.text@, r, c) == cell(old(self).text@, r, c));
                }
            }
        }
    }

    fn raw_delete_char_at(&mut self, row: usize, col: usize) -> (removed: u8)
        requires
            old(self).wf(),
            row < old(self).line_count,
            col < old(self).line_lens@[row as int],
        ensures
            final(self).wf(),
            removed == old(self).line(row as int)[col as int],
            spec_is_printable_ascii(removed),
            final(self).line_count == old(self).line_count,
            final(self).cur_line == old(self).cur_line,
            final(self).clock == old(self).clock,
            final(self).err_line == old(self).err_line,
            final(self).undo_len == old(self).undo_len,
            final(self).undo_session_gen == old(self).undo_session_gen,
            final(self).top_undo() == old(self).top_undo(),
            final(self).line_lens@[row as int] == old(self).line_lens@[row as int] - 1,
            forall|r: int| 0 <= r < (final(self).line_count as int) && r != row ==>
                #[trigger] final(self).line(r) =~= old(self).line(r),
            final(self).line(row as int) =~=
                old(self).line(row as int).subrange(0, col as int)
                    .add(old(self).line(row as int).subrange(col as int + 1, old(self).line_lens@[row as int] as int)),
        no_unwind
    {
        let len = self.line_lens[row] as usize;
        let base = row * EDIT_MAX_COLS;
        let removed = self.text[base + col];
        proof {
            assert(cell(old(self).text@, row as int, col as int) == removed);
        }
        if self.cur_line == row && self.cur_col >= len {
            self.cur_col = len - 1;
        }
        let mut i = col;
        while i + 1 < len
            invariant
                self.line_count == old(self).line_count,
                row < self.line_count <= 32,
                base == row * 64,
                col <= i < len <= 64,
                len == old(self).line_lens@[row as int] as usize,
                removed == cell(old(self).text@, row as int, col as int),
                self.line_lens@ == old(self).line_lens@,
                self.cur_line == old(self).cur_line,
                self.cur_line == row ==> self.cur_col <= len - 1,
                self.cur_line != row ==> self.cur_col == old(self).cur_col,
                self.clock == old(self).clock,
                self.err_line == old(self).err_line,
                self.name@ == old(self).name@,
                self.name_len == old(self).name_len,
                self.undo_ring@ == old(self).undo_ring@,
                self.undo_head == old(self).undo_head,
                self.undo_len == old(self).undo_len,
                self.undo_session_gen == old(self).undo_session_gen,
                forall|r: int, c: int| 0 <= r < 32 && 0 <= c < 64 && r != row ==>
                    #[trigger] cell(self.text@, r, c) == cell(old(self).text@, r, c),
                forall|c: int| 0 <= c < col ==>
                    #[trigger] cell(self.text@, row as int, c) == cell(old(self).text@, row as int, c),
                forall|c: int| col <= c < i ==>
                    #[trigger] cell(self.text@, row as int, c) == cell(old(self).text@, row as int, c + 1),
                forall|c: int| i <= c < len ==>
                    #[trigger] cell(self.text@, row as int, c) == cell(old(self).text@, row as int, c),
                forall|c: int| len <= c < 64 ==>
                    #[trigger] cell(self.text@, row as int, c) == 0u8,
            decreases len - 1 - i,
        {
            let v = self.text[base + i + 1];
            proof { assert(v == cell(self.text@, row as int, i as int + 1)); }
            self.set_cell(row, i, v);
            i += 1;
        }
        self.set_cell(row, len - 1, 0u8);
        self.line_lens[row] = (len - 1) as u8;
        proof {
            let old_s = old(self).line(row as int);
            let new_s = self.line(row as int);
            let expected = old_s.subrange(0, col as int).add(old_s.subrange(col as int + 1, len as int));
            assert(new_s.len() == expected.len());
            assert forall|c: int| 0 <= c < new_s.len() implies new_s[c] == expected[c] by {
                if c < col as int {
                    assert(cell(self.text@, row as int, c) == cell(old(self).text@, row as int, c));
                } else {
                    assert(cell(self.text@, row as int, c) == cell(old(self).text@, row as int, c + 1));
                }
            }
            assert(new_s =~= expected);
            assert forall|r: int, c: int| 0 <= r < 32 && 0 <= c < 64 implies ({
                let b = #[trigger] cell(self.text@, r, c);
                if c < (self.line_lens@[r] as int) { spec_is_printable_ascii(b) } else { b == 0u8 }
            }) by {
                if r != row as int {
                    assert(cell(self.text@, r, c) == cell(old(self).text@, r, c));
                } else if c < col as int {
                    assert(cell(self.text@, r, c) == cell(old(self).text@, r, c));
                } else if c < (len as int) - 1 {
                    assert(cell(self.text@, r, c) == cell(old(self).text@, r, c + 1));
                } else {
                    assert(cell(self.text@, r, c) == 0u8);
                }
            }
            assert forall|r: int| 0 <= r < (self.line_count as int) && r != row implies
                #[trigger] self.line(r) =~= old(self).line(r)
            by {
                assert forall|c: int| 0 <= c < self.line_lens@[r] as int implies
                    self.line(r)[c] == old(self).line(r)[c]
                by {
                    assert(cell(self.text@, r, c) == cell(old(self).text@, r, c));
                }
            }
        }
        removed
    }

    fn raw_split_line_at(&mut self, row: usize, col: usize)
        requires
            old(self).wf(),
            old(self).line_count < 32,
            row < old(self).line_count,
            col <= old(self).line_lens@[row as int],
        ensures
            final(self).wf(),
            final(self).line_count == old(self).line_count + 1,
            final(self).clock == old(self).clock,
            final(self).err_line == old(self).err_line,
            final(self).undo_len == old(self).undo_len,
            final(self).undo_session_gen == old(self).undo_session_gen,
            final(self).top_undo() == old(self).top_undo(),
            forall|r: int| 0 <= r < row ==> #[trigger] final(self).line(r) =~= old(self).line(r),
            final(self).line(row as int) =~= old(self).line(row as int).subrange(0, col as int),
            final(self).line(row as int + 1) =~= old(self).line(row as int).subrange(col as int, old(self).line_lens@[row as int] as int),
            forall|r: int| row + 2 <= r < (final(self).line_count as int) ==>
                #[trigger] final(self).line(r) =~= old(self).line(r - 1),
        no_unwind
    {
        let old_lc = self.line_count;
        let old_len = self.line_lens[row] as usize;
        let tail_len = old_len - col;
        let mut r = old_lc;
        while r > row + 1
            invariant
                row + 1 <= r <= old_lc < 32,
                self.line_count == old_lc,
                self.cur_line == old(self).cur_line,
                self.cur_col == old(self).cur_col,
                self.clock == old(self).clock,
                self.err_line == old(self).err_line,
                self.name@ == old(self).name@,
                self.name_len == old(self).name_len,
                self.undo_ring@ == old(self).undo_ring@,
                self.undo_head == old(self).undo_head,
                self.undo_len == old(self).undo_len,
                self.undo_session_gen == old(self).undo_session_gen,
                forall|rr: int| 0 <= rr < r ==> #[trigger] self.line_lens@[rr] == old(self).line_lens@[rr],
                forall|rr: int| r < rr <= old_lc ==> #[trigger] self.line_lens@[rr] == old(self).line_lens@[rr - 1],
                forall|rr: int| old_lc < rr < 32 ==> #[trigger] self.line_lens@[rr] == 0u8,
                forall|rr: int, c: int| 0 <= rr < r && 0 <= c < 64 ==>
                    #[trigger] cell(self.text@, rr, c) == cell(old(self).text@, rr, c),
                forall|rr: int, c: int| r < rr <= old_lc && 0 <= c < 64 ==>
                    #[trigger] cell(self.text@, rr, c) == cell(old(self).text@, rr - 1, c),
                forall|rr: int, c: int| old_lc < rr < 32 && 0 <= c < 64 ==>
                    #[trigger] cell(self.text@, rr, c) == 0u8,
            decreases r - (row + 1),
        {
            let dst_base = r * EDIT_MAX_COLS;
            let src_base = (r - 1) * EDIT_MAX_COLS;
            self.line_lens[r] = self.line_lens[r - 1];
            let mut c: usize = 0;
            while c < EDIT_MAX_COLS
                invariant
                    row + 1 < r <= old_lc < 32,
                    dst_base == r * 64,
                    src_base == (r - 1) * 64,
                    0 <= c <= 64,
                    self.line_count == old_lc,
                    self.cur_line == old(self).cur_line,
                    self.cur_col == old(self).cur_col,
                    self.clock == old(self).clock,
                    self.err_line == old(self).err_line,
                    self.name@ == old(self).name@,
                    self.name_len == old(self).name_len,
                    self.undo_ring@ == old(self).undo_ring@,
                    self.undo_head == old(self).undo_head,
                    self.undo_len == old(self).undo_len,
                    self.undo_session_gen == old(self).undo_session_gen,
                    forall|rr: int| 0 <= rr < r ==> #[trigger] self.line_lens@[rr] == old(self).line_lens@[rr],
                    forall|rr: int| r <= rr <= old_lc ==> #[trigger] self.line_lens@[rr] == old(self).line_lens@[rr - 1],
                    forall|rr: int| old_lc < rr < 32 ==> #[trigger] self.line_lens@[rr] == 0u8,
                    forall|rr: int, cc: int| 0 <= rr < r && 0 <= cc < 64 ==>
                        #[trigger] cell(self.text@, rr, cc) == cell(old(self).text@, rr, cc),
                    forall|cc: int| 0 <= cc < c ==>
                        #[trigger] cell(self.text@, r as int, cc) == cell(old(self).text@, r as int - 1, cc),
                    forall|rr: int, cc: int| r < rr <= old_lc && 0 <= cc < 64 ==>
                        #[trigger] cell(self.text@, rr, cc) == cell(old(self).text@, rr - 1, cc),
                    forall|rr: int, cc: int| old_lc < rr < 32 && 0 <= cc < 64 ==>
                        #[trigger] cell(self.text@, rr, cc) == 0u8,
                decreases EDIT_MAX_COLS - c,
            {
                let v = self.text[src_base + c];
                proof { assert(v == cell(self.text@, r as int - 1, c as int)); }
                self.set_cell(r, c, v);
                c += 1;
            }
            r -= 1;
        }
        let src_row_base = row * EDIT_MAX_COLS;
        let new_row_base = (row + 1) * EDIT_MAX_COLS;
        let mut k: usize = 0;
        while k < EDIT_MAX_COLS
            invariant
                0 <= k <= 64,
                row < old_lc < 32,
                col <= old_len <= 64,
                src_row_base == row * 64,
                new_row_base == (row + 1) * 64,
                old_len == old(self).line_lens@[row as int] as usize,
                tail_len == old_len - col,
                self.line_count == old_lc,
                self.cur_line == old(self).cur_line,
                self.cur_col == old(self).cur_col,
                self.clock == old(self).clock,
                self.err_line == old(self).err_line,
                self.name@ == old(self).name@,
                self.name_len == old(self).name_len,
                self.undo_ring@ == old(self).undo_ring@,
                self.undo_head == old(self).undo_head,
                self.undo_len == old(self).undo_len,
                self.undo_session_gen == old(self).undo_session_gen,
                forall|rr: int| 0 <= rr <= row ==> #[trigger] self.line_lens@[rr] == old(self).line_lens@[rr],
                forall|rr: int| row + 2 <= rr <= old_lc ==> #[trigger] self.line_lens@[rr] == old(self).line_lens@[rr - 1],
                forall|rr: int| old_lc < rr < 32 ==> #[trigger] self.line_lens@[rr] == 0u8,
                forall|rr: int, cc: int| 0 <= rr < row && 0 <= cc < 64 ==>
                    #[trigger] cell(self.text@, rr, cc) == cell(old(self).text@, rr, cc),
                forall|cc: int| 0 <= cc < col ==>
                    #[trigger] cell(self.text@, row as int, cc) == cell(old(self).text@, row as int, cc),
                forall|cc: int| col <= cc < col + k && cc < 64 ==>
                    #[trigger] cell(self.text@, row as int, cc) == 0u8,
                forall|cc: int| col + k <= cc < 64 ==>
                    #[trigger] cell(self.text@, row as int, cc) == cell(old(self).text@, row as int, cc),
                forall|cc: int| 0 <= cc < k && cc < tail_len ==>
                    #[trigger] cell(self.text@, row as int + 1, cc) == cell(old(self).text@, row as int, col as int + cc),
                forall|cc: int| tail_len <= cc < k ==>
                    #[trigger] cell(self.text@, row as int + 1, cc) == 0u8,
                forall|rr: int, cc: int| row + 2 <= rr <= old_lc && 0 <= cc < 64 ==>
                    #[trigger] cell(self.text@, rr, cc) == cell(old(self).text@, rr - 1, cc),
                forall|rr: int, cc: int| old_lc < rr < 32 && 0 <= cc < 64 ==>
                    #[trigger] cell(self.text@, rr, cc) == 0u8,
            decreases EDIT_MAX_COLS - k,
        {
            if k < tail_len {
                let v = self.text[src_row_base + col + k];
                proof { assert(v == cell(self.text@, row as int, (col + k) as int)); }
                self.set_cell(row + 1, k, v);
                self.set_cell(row, col + k, 0u8);
            } else {
                self.set_cell(row + 1, k, 0u8);
                if col + k < EDIT_MAX_COLS {
                    self.set_cell(row, col + k, 0u8);
                }
            }
            k += 1;
        }
        self.line_lens[row] = col as u8;
        self.line_lens[row + 1] = tail_len as u8;
        self.line_count = old_lc + 1;
        let clen = self.line_lens[self.cur_line] as usize;
        if self.cur_col > clen {
            self.cur_col = clen;
        }
        proof {
            assert forall|rr: int| 0 <= rr < 32 implies (
                #[trigger] self.line_lens@[rr] <= 64u8
                && (rr >= self.line_count ==> self.line_lens@[rr] == 0u8)
            ) by {
                if rr < row as int {
                    assert(self.line_lens@[rr] == old(self).line_lens@[rr]);
                } else if rr == row as int {
                    assert(self.line_lens@[rr] == col as u8);
                } else if rr == row as int + 1 {
                    assert(self.line_lens@[rr] == tail_len as u8);
                } else if rr <= old_lc as int {
                    assert(self.line_lens@[rr] == old(self).line_lens@[rr - 1]);
                } else {
                    assert(self.line_lens@[rr] == 0u8);
                }
            }
            assert forall|rr: int, cc: int| 0 <= rr < 32 && 0 <= cc < 64 implies ({
                let b = #[trigger] cell(self.text@, rr, cc);
                if cc < (self.line_lens@[rr] as int) { spec_is_printable_ascii(b) } else { b == 0u8 }
            }) by {
                if rr < row as int {
                    assert(cell(self.text@, rr, cc) == cell(old(self).text@, rr, cc));
                } else if rr == row as int {
                    if cc < col as int {
                        assert(cell(self.text@, rr, cc) == cell(old(self).text@, rr, cc));
                    } else {
                        assert(cell(self.text@, rr, cc) == 0u8);
                    }
                } else if rr == row as int + 1 {
                    if cc < tail_len as int {
                        assert(cell(self.text@, rr, cc) == cell(old(self).text@, row as int, col as int + cc));
                    } else {
                        assert(cell(self.text@, rr, cc) == 0u8);
                    }
                } else if rr <= old_lc as int {
                    assert(cell(self.text@, rr, cc) == cell(old(self).text@, rr - 1, cc));
                } else {
                    assert(cell(self.text@, rr, cc) == 0u8);
                }
            }
            assert forall|cc: int| 0 <= cc < col as int implies #[trigger] self.line(row as int)[cc] == old(self).line(row as int).subrange(0, col as int)[cc] by {
                assert(cell(self.text@, row as int, cc) == cell(old(self).text@, row as int, cc));
            }
            assert(self.line(row as int) =~= old(self).line(row as int).subrange(0, col as int));
            assert forall|cc: int| 0 <= cc < tail_len as int implies #[trigger] self.line(row as int + 1)[cc] == old(self).line(row as int).subrange(col as int, old_len as int)[cc] by {
                assert(cell(self.text@, row as int + 1, cc) == cell(old(self).text@, row as int, col as int + cc));
            }
            assert(self.line(row as int + 1) =~= old(self).line(row as int).subrange(col as int, old_len as int));
            assert forall|rr: int| 0 <= rr < row implies #[trigger] self.line(rr) =~= old(self).line(rr) by {
                assert forall|cc: int| 0 <= cc < self.line_lens@[rr] as int implies #[trigger] self.line(rr)[cc] == old(self).line(rr)[cc] by {
                    assert(cell(self.text@, rr, cc) == cell(old(self).text@, rr, cc));
                }
            }
            assert forall|rr: int| row + 2 <= rr < (self.line_count as int) implies #[trigger] self.line(rr) =~= old(self).line(rr - 1) by {
                assert forall|cc: int| 0 <= cc < self.line_lens@[rr] as int implies #[trigger] self.line(rr)[cc] == old(self).line(rr - 1)[cc] by {
                    assert(cell(self.text@, rr, cc) == cell(old(self).text@, rr - 1, cc));
                }
            }
        }
    }

    fn raw_join_line_at(&mut self, row: usize)
        requires
            old(self).wf(),
            row + 1 < old(self).line_count,
            (old(self).line_lens@[row as int] as int) + (old(self).line_lens@[row as int + 1] as int) <= 64,
        ensures
            final(self).wf(),
            final(self).line_count == old(self).line_count - 1,
            final(self).line_lens@[row as int] == (old(self).line_lens@[row as int] + old(self).line_lens@[row as int + 1]) as u8,
            final(self).clock == old(self).clock,
            final(self).undo_len == old(self).undo_len,
            final(self).undo_session_gen == old(self).undo_session_gen,
            final(self).top_undo() == old(self).top_undo(),
            forall|r: int| 0 <= r < row ==> #[trigger] final(self).line(r) =~= old(self).line(r),
            final(self).line(row as int) =~= old(self).line(row as int).add(old(self).line(row as int + 1)),
            forall|r: int| row + 1 <= r < (final(self).line_count as int) ==>
                #[trigger] final(self).line(r) =~= old(self).line(r + 1),
        no_unwind
    {
        let old_lc = self.line_count;
        let len0 = self.line_lens[row] as usize;
        let len1 = self.line_lens[row + 1] as usize;
        let base0 = row * EDIT_MAX_COLS;
        let base1 = (row + 1) * EDIT_MAX_COLS;
        let mut k: usize = 0;
        while k < len1
            invariant
                0 <= k <= len1,
                len0 + len1 <= 64,
                row + 1 < old_lc <= 32,
                base0 == row * 64,
                base1 == (row + 1) * 64,
                len0 == old(self).line_lens@[row as int] as usize,
                len1 == old(self).line_lens@[row as int + 1] as usize,
                self.line_count == old_lc,
                self.line_lens@ == old(self).line_lens@,
                self.clock == old(self).clock,
                self.name@ == old(self).name@,
                self.name_len == old(self).name_len,
                self.undo_ring@ == old(self).undo_ring@,
                self.undo_head == old(self).undo_head,
                self.undo_len == old(self).undo_len,
                self.undo_session_gen == old(self).undo_session_gen,
                forall|rr: int, cc: int| 0 <= rr < 32 && 0 <= cc < 64 && rr != row ==>
                    #[trigger] cell(self.text@, rr, cc) == cell(old(self).text@, rr, cc),
                forall|cc: int| 0 <= cc < len0 ==>
                    #[trigger] cell(self.text@, row as int, cc) == cell(old(self).text@, row as int, cc),
                forall|cc: int| 0 <= cc < k ==>
                    #[trigger] cell(self.text@, row as int, len0 as int + cc) == cell(old(self).text@, row as int + 1, cc),
                forall|cc: int| len0 + k <= cc < 64 ==>
                    #[trigger] cell(self.text@, row as int, cc) == 0u8,
            decreases len1 - k,
        {
            let v = self.text[base1 + k];
            proof { assert(v == cell(self.text@, row as int + 1, k as int)); }
            self.set_cell(row, len0 + k, v);
            k += 1;
        }
        self.line_lens[row] = (len0 + len1) as u8;
        proof {
            assert forall|cc: int| len0 <= cc < len0 + len1 implies
                #[trigger] cell(self.text@, row as int, cc) == cell(old(self).text@, row as int + 1, cc - len0 as int)
            by {
                let off = cc - len0 as int;
                assert(0 <= off < len1 as int);
                assert(cell(self.text@, row as int, len0 as int + off) == cell(old(self).text@, row as int + 1, off));
            }
        }
        let mut r = row + 1;
        while r + 1 < old_lc
            invariant
                row + 1 <= r < old_lc <= 32,
                len0 + len1 <= 64,
                self.line_count == old_lc,
                self.clock == old(self).clock,
                self.name@ == old(self).name@,
                self.name_len == old(self).name_len,
                self.undo_ring@ == old(self).undo_ring@,
                self.undo_head == old(self).undo_head,
                self.undo_len == old(self).undo_len,
                self.undo_session_gen == old(self).undo_session_gen,
                forall|rr: int| 0 <= rr < row ==> #[trigger] self.line_lens@[rr] == old(self).line_lens@[rr],
                self.line_lens@[row as int] == (len0 + len1) as u8,
                forall|rr: int| row + 1 <= rr < r ==> #[trigger] self.line_lens@[rr] == old(self).line_lens@[rr + 1],
                forall|rr: int| r < rr < 32 ==> #[trigger] self.line_lens@[rr] == old(self).line_lens@[rr],
                forall|rr: int, cc: int| 0 <= rr < row && 0 <= cc < 64 ==>
                    #[trigger] cell(self.text@, rr, cc) == cell(old(self).text@, rr, cc),
                forall|cc: int| 0 <= cc < len0 ==>
                    #[trigger] cell(self.text@, row as int, cc) == cell(old(self).text@, row as int, cc),
                forall|cc: int| len0 <= cc < len0 + len1 ==>
                    #[trigger] cell(self.text@, row as int, cc) == cell(old(self).text@, row as int + 1, cc - len0 as int),
                forall|cc: int| len0 + len1 <= cc < 64 ==>
                    #[trigger] cell(self.text@, row as int, cc) == 0u8,
                forall|rr: int, cc: int| row + 1 <= rr < r && 0 <= cc < 64 ==>
                    #[trigger] cell(self.text@, rr, cc) == cell(old(self).text@, rr + 1, cc),
                forall|rr: int, cc: int| r < rr < 32 && 0 <= cc < 64 ==>
                    #[trigger] cell(self.text@, rr, cc) == cell(old(self).text@, rr, cc),
            decreases old_lc - 1 - r,
        {
            let dst_base = r * EDIT_MAX_COLS;
            let src_base = (r + 1) * EDIT_MAX_COLS;
            self.line_lens[r] = self.line_lens[r + 1];
            let mut c: usize = 0;
            while c < EDIT_MAX_COLS
                invariant
                    row + 1 <= r < old_lc - 1,
                    old_lc <= 32,
                    len0 + len1 <= 64,
                    dst_base == r * 64,
                    src_base == (r + 1) * 64,
                    0 <= c <= 64,
                    self.line_count == old_lc,
                    self.clock == old(self).clock,
                    self.name@ == old(self).name@,
                    self.name_len == old(self).name_len,
                    self.undo_ring@ == old(self).undo_ring@,
                    self.undo_head == old(self).undo_head,
                    self.undo_len == old(self).undo_len,
                    self.undo_session_gen == old(self).undo_session_gen,
                    forall|rr: int| 0 <= rr < row ==> #[trigger] self.line_lens@[rr] == old(self).line_lens@[rr],
                    self.line_lens@[row as int] == (len0 + len1) as u8,
                    forall|rr: int| row + 1 <= rr <= r ==> #[trigger] self.line_lens@[rr] == old(self).line_lens@[rr + 1],
                    forall|rr: int| r < rr < 32 ==> #[trigger] self.line_lens@[rr] == old(self).line_lens@[rr],
                    forall|rr: int, cc: int| 0 <= rr < row && 0 <= cc < 64 ==>
                        #[trigger] cell(self.text@, rr, cc) == cell(old(self).text@, rr, cc),
                    forall|cc: int| 0 <= cc < len0 ==>
                        #[trigger] cell(self.text@, row as int, cc) == cell(old(self).text@, row as int, cc),
                    forall|cc: int| len0 <= cc < len0 + len1 ==>
                        #[trigger] cell(self.text@, row as int, cc) == cell(old(self).text@, row as int + 1, cc - len0 as int),
                    forall|cc: int| len0 + len1 <= cc < 64 ==>
                        #[trigger] cell(self.text@, row as int, cc) == 0u8,
                    forall|rr: int, cc: int| row + 1 <= rr < r && 0 <= cc < 64 ==>
                        #[trigger] cell(self.text@, rr, cc) == cell(old(self).text@, rr + 1, cc),
                    forall|cc: int| 0 <= cc < c ==>
                        #[trigger] cell(self.text@, r as int, cc) == cell(old(self).text@, r as int + 1, cc),
                    forall|rr: int, cc: int| r < rr < 32 && 0 <= cc < 64 ==>
                        #[trigger] cell(self.text@, rr, cc) == cell(old(self).text@, rr, cc),
                decreases EDIT_MAX_COLS - c,
            {
                let v = self.text[src_base + c];
                proof { assert(v == cell(self.text@, r as int + 1, c as int)); }
                self.set_cell(r, c, v);
                c += 1;
            }
            r += 1;
        }
        let last = old_lc - 1;
        let last_base = last * EDIT_MAX_COLS;
        self.line_lens[last] = 0u8;
        let mut z: usize = 0;
        while z < EDIT_MAX_COLS
            invariant
                last == old_lc - 1,
                last_base == last * 64,
                0 <= z <= 64,
                row < last < 32,
                len0 + len1 <= 64,
                self.line_count == old_lc,
                self.clock == old(self).clock,
                self.name@ == old(self).name@,
                self.name_len == old(self).name_len,
                self.undo_ring@ == old(self).undo_ring@,
                self.undo_head == old(self).undo_head,
                self.undo_len == old(self).undo_len,
                self.undo_session_gen == old(self).undo_session_gen,
                forall|rr: int| 0 <= rr < row ==> #[trigger] self.line_lens@[rr] == old(self).line_lens@[rr],
                self.line_lens@[row as int] == (len0 + len1) as u8,
                forall|rr: int| row + 1 <= rr < last ==> #[trigger] self.line_lens@[rr] == old(self).line_lens@[rr + 1],
                forall|rr: int| last <= rr < 32 ==> #[trigger] self.line_lens@[rr] == 0u8,
                forall|rr: int, cc: int| 0 <= rr < row && 0 <= cc < 64 ==>
                    #[trigger] cell(self.text@, rr, cc) == cell(old(self).text@, rr, cc),
                forall|cc: int| 0 <= cc < len0 ==>
                    #[trigger] cell(self.text@, row as int, cc) == cell(old(self).text@, row as int, cc),
                forall|cc: int| len0 <= cc < len0 + len1 ==>
                    #[trigger] cell(self.text@, row as int, cc) == cell(old(self).text@, row as int + 1, cc - len0 as int),
                forall|cc: int| len0 + len1 <= cc < 64 ==>
                    #[trigger] cell(self.text@, row as int, cc) == 0u8,
                forall|rr: int, cc: int| row + 1 <= rr < last && 0 <= cc < 64 ==>
                    #[trigger] cell(self.text@, rr, cc) == cell(old(self).text@, rr + 1, cc),
                forall|cc: int| 0 <= cc < z ==>
                    #[trigger] cell(self.text@, last as int, cc) == 0u8,
                forall|rr: int, cc: int| last < rr < 32 && 0 <= cc < 64 ==>
                    #[trigger] cell(self.text@, rr, cc) == 0u8,
            decreases EDIT_MAX_COLS - z,
        {
            self.set_cell(last, z, 0u8);
            z += 1;
        }
        self.line_count = last;
        if self.cur_line >= last {
            self.cur_line = last - 1;
        }
        let clen = self.line_lens[self.cur_line] as usize;
        if self.cur_col > clen {
            self.cur_col = clen;
        }
        if self.err_line > last {
            self.err_line = 0;
        }
        proof {
            assert forall|rr: int, cc: int| 0 <= rr < 32 && 0 <= cc < 64 implies ({
                let b = #[trigger] cell(self.text@, rr, cc);
                if cc < (self.line_lens@[rr] as int) { spec_is_printable_ascii(b) } else { b == 0u8 }
            }) by {
                if rr < row as int {
                    assert(cell(self.text@, rr, cc) == cell(old(self).text@, rr, cc));
                } else if rr == row as int {
                    if cc < len0 as int {
                        assert(cell(self.text@, rr, cc) == cell(old(self).text@, rr, cc));
                    } else if cc < (len0 + len1) as int {
                        assert(cell(self.text@, rr, cc) == cell(old(self).text@, rr + 1, cc - len0 as int));
                    } else {
                        assert(cell(self.text@, rr, cc) == 0u8);
                    }
                } else if rr < last as int {
                    assert(cell(self.text@, rr, cc) == cell(old(self).text@, rr + 1, cc));
                } else {
                    assert(cell(self.text@, rr, cc) == 0u8);
                }
            }
            let old0 = old(self).line(row as int);
            let old1 = old(self).line(row as int + 1);
            let joined = self.line(row as int);
            assert(joined.len() == old0.len() + old1.len());
            assert forall|c: int| 0 <= c < joined.len() implies #[trigger] joined[c] == old0.add(old1)[c] by {
                if c < len0 as int {
                    assert(cell(self.text@, row as int, c) == cell(old(self).text@, row as int, c));
                } else {
                    assert(cell(self.text@, row as int, c) == cell(old(self).text@, row as int + 1, c - len0 as int));
                }
            }
            assert(joined =~= old0.add(old1));
            assert forall|rr: int| 0 <= rr < row implies #[trigger] self.line(rr) =~= old(self).line(rr) by {
                assert forall|cc: int| 0 <= cc < self.line_lens@[rr] as int implies self.line(rr)[cc] == old(self).line(rr)[cc] by {
                    assert(cell(self.text@, rr, cc) == cell(old(self).text@, rr, cc));
                }
            }
            assert forall|rr: int| row + 1 <= rr < (self.line_count as int) implies #[trigger] self.line(rr) =~= old(self).line(rr + 1) by {
                assert forall|cc: int| 0 <= cc < self.line_lens@[rr] as int implies self.line(rr)[cc] == old(self).line(rr + 1)[cc] by {
                    assert(cell(self.text@, rr, cc) == cell(old(self).text@, rr + 1, cc));
                }
            }
        }
    }

    fn set_name_inner(&mut self, src: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).text@ == old(self).text@,
            final(self).line_lens@ == old(self).line_lens@,
            final(self).line_count == old(self).line_count,
            final(self).text_eq(*old(self)),
            final(self).cur_line == old(self).cur_line,
            final(self).cur_col == old(self).cur_col,
            final(self).clock == old(self).clock,
            final(self).undo_len == old(self).undo_len,
        no_unwind
    {
        let n: usize = if src.len() > EDIT_MAX_NAME { EDIT_MAX_NAME } else { src.len() };
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n <= 20,
                n <= src@.len(),
                self.text@ == old(self).text@,
                self.line_lens@ == old(self).line_lens@,
                self.line_count == old(self).line_count,
                self.cur_line == old(self).cur_line,
                self.cur_col == old(self).cur_col,
                self.clock == old(self).clock,
                self.err_line == old(self).err_line,
                self.undo_ring@ == old(self).undo_ring@,
                self.undo_head == old(self).undo_head,
                self.undo_len == old(self).undo_len,
                self.undo_session_gen == old(self).undo_session_gen,
            decreases n - i,
        {
            self.name[i] = src[i];
            i += 1;
        }
        let mut z: usize = n;
        while z < EDIT_MAX_NAME
            invariant
                n <= z <= 20,
                self.text@ == old(self).text@,
                self.line_lens@ == old(self).line_lens@,
                self.line_count == old(self).line_count,
                self.cur_line == old(self).cur_line,
                self.cur_col == old(self).cur_col,
                self.clock == old(self).clock,
                self.err_line == old(self).err_line,
                self.undo_ring@ == old(self).undo_ring@,
                self.undo_head == old(self).undo_head,
                self.undo_len == old(self).undo_len,
                self.undo_session_gen == old(self).undo_session_gen,
                forall|j: int| n <= j < z ==> #[trigger] self.name@[j] == 0u8,
            decreases EDIT_MAX_NAME - z,
        {
            self.name[z] = 0u8;
            z += 1;
        }
        self.name_len = n as u8;
    }

    fn scrub_reset_inner(&mut self, next_session_gen: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).line_count == 1,
            final(self).cur_line == 0,
            final(self).cur_col == 0,
            final(self).err_line == 0,
            final(self).undo_len == 0,
            final(self).undo_session_gen == next_session_gen,
            !final(self).clock.spec_is_unsaved(),
            forall|i: int| 0 <= i < 2048 ==> #[trigger] final(self).text@[i] == 0u8,
            forall|r: int| 0 <= r < 32 ==> #[trigger] final(self).line_lens@[r] == 0u8,
            final(self).name_len == 0u8,
        no_unwind
    {
        let mut r: usize = 0;
        while r < EDIT_MAX_LINES
            invariant
                0 <= r <= 32,
                forall|rr: int| 0 <= rr < r ==> #[trigger] self.line_lens@[rr] == 0u8,
                forall|rr: int, cc: int| 0 <= rr < r && 0 <= cc < 64 ==>
                    #[trigger] cell(self.text@, rr, cc) == 0u8,
            decreases EDIT_MAX_LINES - r,
        {
            self.line_lens[r] = 0u8;
            let base = r * EDIT_MAX_COLS;
            let mut c: usize = 0;
            while c < EDIT_MAX_COLS
                invariant
                    0 <= r < 32,
                    base == r * 64,
                    0 <= c <= 64,
                    self.line_lens@[r as int] == 0u8,
                    forall|rr: int| 0 <= rr < r ==> #[trigger] self.line_lens@[rr] == 0u8,
                    forall|rr: int, cc: int| 0 <= rr < r && 0 <= cc < 64 ==>
                        #[trigger] cell(self.text@, rr, cc) == 0u8,
                    forall|cc: int| 0 <= cc < c ==> #[trigger] cell(self.text@, r as int, cc) == 0u8,
                decreases EDIT_MAX_COLS - c,
            {
                self.set_cell(r, c, 0u8);
                c += 1;
            }
            r += 1;
        }
        let mut ni: usize = 0;
        while ni < EDIT_MAX_NAME
            invariant
                0 <= ni <= 20,
                forall|rr: int| 0 <= rr < 32 ==> #[trigger] self.line_lens@[rr] == 0u8,
                forall|rr: int, cc: int| 0 <= rr < 32 && 0 <= cc < 64 ==>
                    #[trigger] cell(self.text@, rr, cc) == 0u8,
                forall|j: int| 0 <= j < ni ==> #[trigger] self.name@[j] == 0u8,
            decreases EDIT_MAX_NAME - ni,
        {
            self.name[ni] = 0u8;
            ni += 1;
        }
        let mut ui: usize = 0;
        while ui < EDIT_UNDO_CAP
            invariant
                0 <= ui <= 64,
                forall|rr: int| 0 <= rr < 32 ==> #[trigger] self.line_lens@[rr] == 0u8,
                forall|rr: int, cc: int| 0 <= rr < 32 && 0 <= cc < 64 ==>
                    #[trigger] cell(self.text@, rr, cc) == 0u8,
                forall|j: int| 0 <= j < 20 ==> #[trigger] self.name@[j] == 0u8,
            decreases EDIT_UNDO_CAP - ui,
        {
            self.undo_ring[ui] = 0u32;
            ui += 1;
        }
        self.line_count = 1;
        self.cur_line = 0;
        self.cur_col = 0;
        self.err_line = 0;
        self.name_len = 0u8;
        self.undo_len = 0;
        self.undo_head = 0;
        self.undo_session_gen = next_session_gen;
        self.clock.reset_clean();
        proof {
            assert forall|i: int| 0 <= i < 2048 implies #[trigger] self.text@[i] == 0u8 by {
                let rr = i / 64;
                let cc = i % 64;
                assert(0 <= rr < 32 && 0 <= cc < 64 && rr * 64 + cc == i);
                assert(cell(self.text@, rr, cc) == 0u8);
            }
        }
    }

    fn load_line_sanitized_inner(&mut self, row: usize, src: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
        no_unwind
    {
        if row >= EDIT_MAX_LINES {
            return;
        }
        if row >= self.line_count {
            self.line_count = row + 1;
        }
        let n: usize = if src.len() > EDIT_MAX_COLS { EDIT_MAX_COLS } else { src.len() };
        let base = row * EDIT_MAX_COLS;
        let mut c: usize = 0;
        while c < n
            invariant
                row < self.line_count <= 32,
                base == row * 64,
                0 <= c <= n <= 64,
                n <= src@.len(),
                self.cur_line < self.line_count,
                self.err_line <= self.line_count,
                self.cur_line != row ==> (self.cur_col as int) <= (self.line_lens@[self.cur_line as int] as int),
                forall|rr: int| 0 <= rr < 32 ==> (
                    #[trigger] self.line_lens@[rr] <= 64u8
                    && (rr >= self.line_count ==> self.line_lens@[rr] == 0u8)
                ),
                forall|rr: int, cc: int| 0 <= rr < 32 && 0 <= cc < 64 && rr != row ==> ({
                    let b = #[trigger] cell(self.text@, rr, cc);
                    if cc < (self.line_lens@[rr] as int) { spec_is_printable_ascii(b) } else { b == 0u8 }
                }),
                forall|cc: int| 0 <= cc < c ==> spec_is_printable_ascii(#[trigger] cell(self.text@, row as int, cc)),
                self.clock.wf(),
                self.name_ok(),
                self.undo_ok(),
            decreases n - c,
        {
            let b = src[c];
            let clean = if b >= 0x20u8 && b <= 0x7Eu8 { b } else { 0x20u8 };
            self.set_cell(row, c, clean);
            c += 1;
        }
        let mut z: usize = n;
        while z < EDIT_MAX_COLS
            invariant
                row < self.line_count <= 32,
                base == row * 64,
                n <= z <= 64,
                self.cur_line < self.line_count,
                self.err_line <= self.line_count,
                self.cur_line != row ==> (self.cur_col as int) <= (self.line_lens@[self.cur_line as int] as int),
                forall|rr: int| 0 <= rr < 32 ==> (
                    #[trigger] self.line_lens@[rr] <= 64u8
                    && (rr >= self.line_count ==> self.line_lens@[rr] == 0u8)
                ),
                forall|rr: int, cc: int| 0 <= rr < 32 && 0 <= cc < 64 && rr != row ==> ({
                    let b = #[trigger] cell(self.text@, rr, cc);
                    if cc < (self.line_lens@[rr] as int) { spec_is_printable_ascii(b) } else { b == 0u8 }
                }),
                forall|cc: int| 0 <= cc < n ==> spec_is_printable_ascii(#[trigger] cell(self.text@, row as int, cc)),
                forall|cc: int| n <= cc < z ==> #[trigger] cell(self.text@, row as int, cc) == 0u8,
                self.clock.wf(),
                self.name_ok(),
                self.undo_ok(),
            decreases EDIT_MAX_COLS - z,
        {
            self.set_cell(row, z, 0u8);
            z += 1;
        }
        self.line_lens[row] = n as u8;
        if self.cur_line == row && self.cur_col > n {
            self.cur_col = n;
        }
    }

    fn finish_load_inner(&mut self, cur_line: usize, mark_unsaved: bool, session_gen: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).err_line == 0,
            final(self).undo_len == 0,
            final(self).undo_session_gen == session_gen,
            final(self).clock.spec_is_unsaved() == mark_unsaved,
            final(self).clock.spec_is_run_stale(),
        no_unwind
    {
        let tgt = if cur_line < self.line_count { cur_line } else { self.line_count - 1 };
        self.cur_line = tgt;
        self.cur_col = self.line_lens[tgt] as usize;
        self.err_line = 0;
        self.undo_len = 0;
        self.undo_head = 0;
        self.undo_session_gen = session_gen;
        if mark_unsaved {
            self.clock.reset_unsaved();
        } else {
            self.clock.reset_clean();
        }
    }

    fn step_cursor_inner(&mut self, op: EditOpV1) -> (res: Result<EditApplied, EditReject>)
        requires
            old(self).wf(),
            matches!(
                op,
                EditOpV1::MoveUp
                    | EditOpV1::MoveDown
                    | EditOpV1::MoveLeft
                    | EditOpV1::MoveRight
                    | EditOpV1::MoveHome
                    | EditOpV1::MoveEnd
                    | EditOpV1::SetCursor { .. }
            ),
        ensures
            final(self).wf(),
            res.is_err() ==> *final(self) == *old(self),
            final(self).text@ == old(self).text@,
            final(self).line_lens@ == old(self).line_lens@,
            final(self).line_count == old(self).line_count,
            final(self).text_eq(*old(self)),
            final(self).clock == old(self).clock,
            final(self).undo_len == old(self).undo_len,
            match op {
                EditOpV1::SetCursor { line, col } => (
                    (line >= old(self).line_count ==> res == Err::<EditApplied, EditReject>(EditReject::LineOutOfRange))
                    && (line < old(self).line_count ==> (
                        res == Ok::<EditApplied, EditReject>(EditApplied::CursorMoved)
                        && final(self).cur_line == line
                        && final(self).cur_col == if col <= old(self).line_lens@[line as int] as usize { col } else { old(self).line_lens@[line as int] as usize }
                    ))
                ),
                _ => res == Ok::<EditApplied, EditReject>(EditApplied::CursorMoved),
            },
        no_unwind
    {
        match op {
            EditOpV1::MoveUp => {
                if self.cur_line > 0 {
                    self.cur_line -= 1;
                    let len = self.line_lens[self.cur_line] as usize;
                    if self.cur_col > len {
                        self.cur_col = len;
                    }
                }
                Ok(EditApplied::CursorMoved)
            }
            EditOpV1::MoveDown => {
                if self.cur_line + 1 < self.line_count {
                    self.cur_line += 1;
                    let len = self.line_lens[self.cur_line] as usize;
                    if self.cur_col > len {
                        self.cur_col = len;
                    }
                }
                Ok(EditApplied::CursorMoved)
            }
            EditOpV1::MoveLeft => {
                if self.cur_col > 0 {
                    self.cur_col -= 1;
                } else if self.cur_line > 0 {
                    self.cur_line -= 1;
                    self.cur_col = self.line_lens[self.cur_line] as usize;
                }
                Ok(EditApplied::CursorMoved)
            }
            EditOpV1::MoveRight => {
                let len = self.line_lens[self.cur_line] as usize;
                if self.cur_col < len {
                    self.cur_col += 1;
                } else if self.cur_line + 1 < self.line_count {
                    self.cur_line += 1;
                    self.cur_col = 0;
                }
                Ok(EditApplied::CursorMoved)
            }
            EditOpV1::MoveHome => {
                self.cur_col = 0;
                Ok(EditApplied::CursorMoved)
            }
            EditOpV1::MoveEnd => {
                self.cur_col = self.line_lens[self.cur_line] as usize;
                Ok(EditApplied::CursorMoved)
            }
            EditOpV1::SetCursor { line, col } => {
                if line >= self.line_count {
                    return Err(EditReject::LineOutOfRange);
                }
                let len = self.line_lens[line] as usize;
                self.cur_line = line;
                self.cur_col = if col <= len { col } else { len };
                Ok(EditApplied::CursorMoved)
            }
            _ => {
                proof { assert(false); }
                Err(EditReject::LineOutOfRange)
            }
        }
    }

    fn step_insert_inner(&mut self, ch: u8) -> (res: Result<EditApplied, EditReject>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_err() ==> *final(self) == *old(self),
            res.is_ok() ==> (
                spec_is_printable_ascii(ch)
                && (old(self).line_lens@[old(self).cur_line as int] as int) < 64
                && final(self).line_count == old(self).line_count
                && final(self).cur_line == old(self).cur_line
                && final(self).cur_col == old(self).cur_col + 1
                && final(self).clock.spec_is_unsaved()
                && final(self).clock.spec_is_run_stale()
                && final(self).err_line == 0
                && final(self).undo_len > 0
                && final(self).top_undo() == Some(UndoRecord12 {
                    kind: UndoOpKind::InsertChar,
                    line: old(self).cur_line as u8,
                    col: old(self).cur_col as u8,
                    ch,
                })
                && (forall|r: int| 0 <= r < (final(self).line_count as int) && r != old(self).cur_line ==>
                    #[trigger] final(self).line(r) =~= old(self).line(r))
                && final(self).line(old(self).cur_line as int) =~=
                    old(self).line(old(self).cur_line as int).subrange(0, old(self).cur_col as int)
                        .push(ch)
                        .add(old(self).line(old(self).cur_line as int).subrange(
                            old(self).cur_col as int,
                            old(self).line_lens@[old(self).cur_line as int] as int,
                        ))
            ),
        no_unwind
    {
        if ch < 0x20u8 || ch > 0x7Eu8 {
            return Err(EditReject::NonPrintable);
        }
        let row = self.cur_line;
        let col = self.cur_col;
        if (self.line_lens[row] as usize) >= EDIT_MAX_COLS {
            return Err(EditReject::LineFull);
        }
        if self.clock.content_rev() == u64::MAX {
            return Err(EditReject::RevOverflow);
        }
        let rec = UndoRecord12 {
            kind: UndoOpKind::InsertChar,
            line: row as u8,
            col: col as u8,
            ch,
        };
        let Some(word) = pack_undo_record(rec) else {
            return Err(EditReject::UndoInvalid);
        };
        self.raw_insert_char_at(row, col, ch);
        let ghost post_raw = *self;
        self.cur_col = col + 1;
        self.err_line = 0;
        let Ok(rev) = self.clock.mark_edited() else {
            proof { assert(false); }
            return Err(EditReject::RevOverflow);
        };
        self.push_undo_word(word);
        proof {
            assert(self.text@ == post_raw.text@ && self.line_lens@ == post_raw.line_lens@);
            assert(self.line(row as int) =~= post_raw.line(row as int));
            assert forall|r: int| 0 <= r < (self.line_count as int) && r != row implies #[trigger] self.line(r) =~= old(self).line(r) by {
                assert(self.line(r) == post_raw.line(r));
            }
        }
        Ok(EditApplied::TextEdited { content_rev: rev })
    }

    fn step_backspace_inner(&mut self) -> (res: Result<EditApplied, EditReject>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_err() ==> *final(self) == *old(self),
            res.is_ok() ==> (
                final(self).clock.spec_is_unsaved()
                && final(self).clock.spec_is_run_stale()
                && final(self).err_line == 0
                && final(self).undo_len > 0
                && (old(self).cur_col > 0 ==> (
                    final(self).line_count == old(self).line_count
                    && final(self).cur_line == old(self).cur_line
                    && final(self).cur_col == old(self).cur_col - 1
                    && final(self).top_undo() == Some(UndoRecord12 {
                        kind: UndoOpKind::DeleteChar,
                        line: old(self).cur_line as u8,
                        col: (old(self).cur_col - 1) as u8,
                        ch: old(self).line(old(self).cur_line as int)[old(self).cur_col as int - 1],
                    })
                    && (forall|r: int| 0 <= r < (final(self).line_count as int) && r != old(self).cur_line ==>
                        #[trigger] final(self).line(r) =~= old(self).line(r))
                    && final(self).line(old(self).cur_line as int) =~=
                        old(self).line(old(self).cur_line as int).subrange(0, old(self).cur_col as int - 1)
                            .add(old(self).line(old(self).cur_line as int).subrange(
                                old(self).cur_col as int,
                                old(self).line_lens@[old(self).cur_line as int] as int,
                            ))
                ))
            ),
        no_unwind
    {
        let row = self.cur_line;
        let col = self.cur_col;
        if col > 0 {
            if self.clock.content_rev() == u64::MAX {
                return Err(EditReject::RevOverflow);
            }
            let dcol = col - 1;
            let ch = self.text[row * EDIT_MAX_COLS + dcol];
            proof {
                assert(cell(self.text@, row as int, dcol as int) == ch);
            }
            let rec = UndoRecord12 {
                kind: UndoOpKind::DeleteChar,
                line: row as u8,
                col: dcol as u8,
                ch,
            };
            let Some(word) = pack_undo_record(rec) else {
                return Err(EditReject::UndoInvalid);
            };
            let _ = self.raw_delete_char_at(row, dcol);
            let ghost post_raw = *self;
            self.cur_col = dcol;
            self.err_line = 0;
            let Ok(rev) = self.clock.mark_edited() else {
                proof { assert(false); }
                return Err(EditReject::RevOverflow);
            };
            self.push_undo_word(word);
            proof {
                assert(self.text@ == post_raw.text@ && self.line_lens@ == post_raw.line_lens@);
                assert(self.line(row as int) =~= post_raw.line(row as int));
                assert forall|r: int| 0 <= r < (self.line_count as int) && r != row implies #[trigger] self.line(r) =~= old(self).line(r) by {
                    assert(self.line(r) == post_raw.line(r));
                }
            }
            Ok(EditApplied::TextEdited { content_rev: rev })
        } else if row > 0 {
            let prev = row - 1;
            let prev_len = self.line_lens[prev] as usize;
            let cur_len = self.line_lens[row] as usize;
            if prev_len + cur_len > EDIT_MAX_COLS {
                return Err(EditReject::MergeOverflow);
            }
            if self.clock.content_rev() == u64::MAX {
                return Err(EditReject::RevOverflow);
            }
            let rec = UndoRecord12 {
                kind: UndoOpKind::JoinLine,
                line: prev as u8,
                col: prev_len as u8,
                ch: 0u8,
            };
            let Some(word) = pack_undo_record(rec) else {
                return Err(EditReject::UndoInvalid);
            };
            self.raw_join_line_at(prev);
            self.cur_line = prev;
            self.cur_col = prev_len;
            self.err_line = 0;
            let Ok(rev) = self.clock.mark_edited() else {
                proof { assert(false); }
                return Err(EditReject::RevOverflow);
            };
            self.push_undo_word(word);
            Ok(EditApplied::TextEdited { content_rev: rev })
        } else {
            Err(EditReject::AtStart)
        }
    }

    fn step_delete_inner(&mut self) -> (res: Result<EditApplied, EditReject>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_err() ==> *final(self) == *old(self),
            res.is_ok() ==> (
                final(self).clock.spec_is_unsaved()
                && final(self).clock.spec_is_run_stale()
                && final(self).err_line == 0
                && final(self).undo_len > 0
            ),
        no_unwind
    {
        let row = self.cur_line;
        let col = self.cur_col;
        let len = self.line_lens[row] as usize;
        if col < len {
            if self.clock.content_rev() == u64::MAX {
                return Err(EditReject::RevOverflow);
            }
            let ch = self.text[row * EDIT_MAX_COLS + col];
            proof {
                assert(cell(self.text@, row as int, col as int) == ch);
            }
            let rec = UndoRecord12 {
                kind: UndoOpKind::DeleteChar,
                line: row as u8,
                col: col as u8,
                ch,
            };
            let Some(word) = pack_undo_record(rec) else {
                return Err(EditReject::UndoInvalid);
            };
            let _ = self.raw_delete_char_at(row, col);
            self.err_line = 0;
            let Ok(rev) = self.clock.mark_edited() else {
                proof { assert(false); }
                return Err(EditReject::RevOverflow);
            };
            self.push_undo_word(word);
            Ok(EditApplied::TextEdited { content_rev: rev })
        } else if row + 1 < self.line_count {
            let next_len = self.line_lens[row + 1] as usize;
            if len + next_len > EDIT_MAX_COLS {
                return Err(EditReject::MergeOverflow);
            }
            if self.clock.content_rev() == u64::MAX {
                return Err(EditReject::RevOverflow);
            }
            let rec = UndoRecord12 {
                kind: UndoOpKind::JoinLine,
                line: row as u8,
                col: len as u8,
                ch: 0u8,
            };
            let Some(word) = pack_undo_record(rec) else {
                return Err(EditReject::UndoInvalid);
            };
            self.raw_join_line_at(row);
            self.cur_line = row;
            self.cur_col = len;
            self.err_line = 0;
            let Ok(rev) = self.clock.mark_edited() else {
                proof { assert(false); }
                return Err(EditReject::RevOverflow);
            };
            self.push_undo_word(word);
            Ok(EditApplied::TextEdited { content_rev: rev })
        } else {
            Err(EditReject::AtEnd)
        }
    }

    fn step_newline_inner(&mut self) -> (res: Result<EditApplied, EditReject>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_err() ==> *final(self) == *old(self),
            res.is_ok() ==> (
                old(self).line_count < 32
                && final(self).line_count == old(self).line_count + 1
                && final(self).cur_line == old(self).cur_line + 1
                && final(self).cur_col == 0
                && final(self).clock.spec_is_unsaved()
                && final(self).clock.spec_is_run_stale()
                && final(self).err_line == 0
                && final(self).undo_len > 0
                && final(self).top_undo() == Some(UndoRecord12 {
                    kind: UndoOpKind::SplitLine,
                    line: old(self).cur_line as u8,
                    col: old(self).cur_col as u8,
                    ch: 0u8,
                })
                && (forall|r: int| 0 <= r < old(self).cur_line ==>
                    #[trigger] final(self).line(r) =~= old(self).line(r))
                && final(self).line(old(self).cur_line as int) =~=
                    old(self).line(old(self).cur_line as int).subrange(0, old(self).cur_col as int)
                && final(self).line(old(self).cur_line as int + 1) =~=
                    old(self).line(old(self).cur_line as int).subrange(
                        old(self).cur_col as int,
                        old(self).line_lens@[old(self).cur_line as int] as int,
                    )
                && (forall|r: int| old(self).cur_line + 2 <= r < (final(self).line_count as int) ==>
                    #[trigger] final(self).line(r) =~= old(self).line(r - 1))
            ),
        no_unwind
    {
        if self.line_count >= EDIT_MAX_LINES {
            return Err(EditReject::BufferFull);
        }
        if self.clock.content_rev() == u64::MAX {
            return Err(EditReject::RevOverflow);
        }
        let row = self.cur_line;
        let col = self.cur_col;
        let rec = UndoRecord12 {
            kind: UndoOpKind::SplitLine,
            line: row as u8,
            col: col as u8,
            ch: 0u8,
        };
        let Some(word) = pack_undo_record(rec) else {
            return Err(EditReject::UndoInvalid);
        };
        self.raw_split_line_at(row, col);
        let ghost post_raw = *self;
        self.cur_line = row + 1;
        self.cur_col = 0;
        self.err_line = 0;
        let Ok(rev) = self.clock.mark_edited() else {
            proof { assert(false); }
            return Err(EditReject::RevOverflow);
        };
        self.push_undo_word(word);
        proof {
            assert(self.text@ == post_raw.text@ && self.line_lens@ == post_raw.line_lens@);
            assert(self.line(row as int) =~= post_raw.line(row as int));
            assert(self.line(row as int + 1) =~= post_raw.line(row as int + 1));
            assert forall|r: int| 0 <= r < row implies #[trigger] self.line(r) =~= old(self).line(r) by {
                assert(self.line(r) == post_raw.line(r));
            }
            assert forall|r: int| row + 2 <= r < (self.line_count as int) implies #[trigger] self.line(r) =~= old(self).line(r - 1) by {
                assert(self.line(r) == post_raw.line(r));
            }
        }
        Ok(EditApplied::TextEdited { content_rev: rev })
    }

    fn undo_insert_inner(&mut self, r: usize, c: usize) -> (res: Result<EditApplied, EditReject>)
        requires
            old(self).wf(),
            old(self).undo_len > 0,
            old(self).clock.spec_content() < u64::MAX,
        ensures
            final(self).wf(),
            res.is_err() ==> *final(self) == *old(self),
            res.is_ok() ==> (
                (r as int) < old(self).line_count
                && (c as int) < (old(self).line_lens@[r as int] as int)
                && final(self).undo_len == old(self).undo_len - 1
                && final(self).clock.spec_is_unsaved()
                && final(self).clock.spec_is_run_stale()
                && final(self).err_line == 0
                && final(self).line_count == old(self).line_count
                && final(self).cur_line == r
                && final(self).cur_col == c
                && (forall|rr: int| 0 <= rr < (final(self).line_count as int) && rr != r ==>
                    #[trigger] final(self).line(rr) =~= old(self).line(rr))
                && final(self).line(r as int) =~=
                    old(self).line(r as int).subrange(0, c as int)
                        .add(old(self).line(r as int).subrange(
                            c as int + 1,
                            old(self).line_lens@[r as int] as int,
                        ))
            ),
        no_unwind
    {
        if r >= self.line_count || c >= (self.line_lens[r] as usize) {
            return Err(EditReject::UndoInvalid);
        }
        let _ = self.pop_undo_word();
        let ghost post_pop = *self;
        let _ = self.raw_delete_char_at(r, c);
        let ghost post_raw = *self;
        self.cur_line = r;
        self.cur_col = c;
        self.err_line = 0;
        let Ok(rev) = self.clock.mark_edited() else {
            proof { assert(false); }
            return Err(EditReject::RevOverflow);
        };
        proof {
            assert(post_pop.text@ == old(self).text@ && post_pop.line_lens@ == old(self).line_lens@);
            assert(self.text@ == post_raw.text@ && self.line_lens@ == post_raw.line_lens@);
            assert(post_pop.line(r as int) == old(self).line(r as int));
            assert(self.line(r as int) == post_raw.line(r as int));
            assert forall|rr: int| 0 <= rr < (self.line_count as int) && rr != r implies #[trigger] self.line(rr) =~= old(self).line(rr) by {
                assert(self.line(rr) == post_raw.line(rr));
                assert(post_pop.line(rr) == old(self).line(rr));
            }
        }
        Ok(EditApplied::Undone { content_rev: rev })
    }

    fn undo_delete_inner(&mut self, r: usize, c: usize, ch: u8) -> (res: Result<EditApplied, EditReject>)
        requires
            old(self).wf(),
            old(self).undo_len > 0,
            old(self).clock.spec_content() < u64::MAX,
            spec_is_printable_ascii(ch),
        ensures
            final(self).wf(),
            res.is_err() ==> *final(self) == *old(self),
            res.is_ok() ==> (
                (r as int) < old(self).line_count
                && (c as int) <= (old(self).line_lens@[r as int] as int)
                && (old(self).line_lens@[r as int] as int) < 64
                && final(self).undo_len == old(self).undo_len - 1
                && final(self).clock.spec_is_unsaved()
                && final(self).clock.spec_is_run_stale()
                && final(self).err_line == 0
                && final(self).line_count == old(self).line_count
                && final(self).cur_line == r
                && final(self).cur_col == c + 1
                && (forall|rr: int| 0 <= rr < (final(self).line_count as int) && rr != r ==>
                    #[trigger] final(self).line(rr) =~= old(self).line(rr))
                && final(self).line(r as int) =~=
                    old(self).line(r as int).subrange(0, c as int)
                        .push(ch)
                        .add(old(self).line(r as int).subrange(
                            c as int,
                            old(self).line_lens@[r as int] as int,
                        ))
            ),
        no_unwind
    {
        if r >= self.line_count || c > (self.line_lens[r] as usize)
            || (self.line_lens[r] as usize) >= EDIT_MAX_COLS
        {
            return Err(EditReject::UndoInvalid);
        }
        let _ = self.pop_undo_word();
        let ghost post_pop = *self;
        self.raw_insert_char_at(r, c, ch);
        let ghost post_raw = *self;
        self.cur_line = r;
        self.cur_col = c + 1;
        self.err_line = 0;
        let Ok(rev) = self.clock.mark_edited() else {
            proof { assert(false); }
            return Err(EditReject::RevOverflow);
        };
        proof {
            assert(post_pop.text@ == old(self).text@ && post_pop.line_lens@ == old(self).line_lens@);
            assert(self.text@ == post_raw.text@ && self.line_lens@ == post_raw.line_lens@);
            assert(post_pop.line(r as int) == old(self).line(r as int));
            assert(self.line(r as int) == post_raw.line(r as int));
            assert forall|rr: int| 0 <= rr < (self.line_count as int) && rr != r implies #[trigger] self.line(rr) =~= old(self).line(rr) by {
                assert(self.line(rr) == post_raw.line(rr));
                assert(post_pop.line(rr) == old(self).line(rr));
            }
        }
        Ok(EditApplied::Undone { content_rev: rev })
    }

    fn undo_split_inner(&mut self, r: usize, c: usize) -> (res: Result<EditApplied, EditReject>)
        requires
            old(self).wf(),
            old(self).undo_len > 0,
            old(self).clock.spec_content() < u64::MAX,
        ensures
            final(self).wf(),
            res.is_err() ==> *final(self) == *old(self),
            res.is_ok() ==> (
                (r as int) + 1 < old(self).line_count
                && (c as int) == (old(self).line_lens@[r as int] as int)
                && final(self).undo_len == old(self).undo_len - 1
                && final(self).clock.spec_is_unsaved()
                && final(self).clock.spec_is_run_stale()
                && final(self).err_line == 0
                && final(self).line_count == old(self).line_count - 1
                && final(self).cur_line == r
                && final(self).cur_col == c
                && (forall|rr: int| 0 <= rr < r ==>
                    #[trigger] final(self).line(rr) =~= old(self).line(rr))
                && final(self).line(r as int) =~=
                    old(self).line(r as int).add(old(self).line(r as int + 1))
                && (forall|rr: int| r + 1 <= rr < (final(self).line_count as int) ==>
                    #[trigger] final(self).line(rr) =~= old(self).line(rr + 1))
            ),
        no_unwind
    {
        if r >= self.line_count
            || r + 1 >= self.line_count
            || c != (self.line_lens[r] as usize)
            || (self.line_lens[r] as usize) + (self.line_lens[r + 1] as usize) > EDIT_MAX_COLS
        {
            return Err(EditReject::UndoInvalid);
        }
        let _ = self.pop_undo_word();
        let ghost post_pop = *self;
        self.raw_join_line_at(r);
        let ghost post_raw = *self;
        self.cur_line = r;
        self.cur_col = c;
        self.err_line = 0;
        let Ok(rev) = self.clock.mark_edited() else {
            proof { assert(false); }
            return Err(EditReject::RevOverflow);
        };
        proof {
            assert(post_pop.text@ == old(self).text@ && post_pop.line_lens@ == old(self).line_lens@);
            assert(self.text@ == post_raw.text@ && self.line_lens@ == post_raw.line_lens@);
            assert(post_pop.line(r as int) == old(self).line(r as int));
            assert(post_pop.line(r as int + 1) == old(self).line(r as int + 1));
            assert(self.line(r as int) == post_raw.line(r as int));
            assert forall|rr: int| 0 <= rr < r implies #[trigger] self.line(rr) =~= old(self).line(rr) by {
                assert(self.line(rr) == post_raw.line(rr));
                assert(post_pop.line(rr) == old(self).line(rr));
            }
            assert forall|rr: int| r + 1 <= rr < (self.line_count as int) implies #[trigger] self.line(rr) =~= old(self).line(rr + 1) by {
                assert(self.line(rr) == post_raw.line(rr));
                assert(post_pop.line(rr + 1) == old(self).line(rr + 1));
            }
        }
        Ok(EditApplied::Undone { content_rev: rev })
    }

    fn undo_join_inner(&mut self, r: usize, c: usize) -> (res: Result<EditApplied, EditReject>)
        requires
            old(self).wf(),
            old(self).undo_len > 0,
            old(self).clock.spec_content() < u64::MAX,
        ensures
            final(self).wf(),
            res.is_err() ==> *final(self) == *old(self),
            res.is_ok() ==> (
                final(self).undo_len == old(self).undo_len - 1
                && final(self).clock.spec_is_unsaved()
                && final(self).clock.spec_is_run_stale()
                && final(self).err_line == 0
                && final(self).line_count == old(self).line_count + 1
                && final(self).cur_line == r + 1
                && final(self).cur_col == 0
            ),
        no_unwind
    {
        if self.line_count >= EDIT_MAX_LINES || r >= self.line_count || c > (self.line_lens[r] as usize) {
            return Err(EditReject::UndoInvalid);
        }
        let _ = self.pop_undo_word();
        self.raw_split_line_at(r, c);
        self.cur_line = r + 1;
        self.cur_col = 0;
        self.err_line = 0;
        let Ok(rev) = self.clock.mark_edited() else {
            proof { assert(false); }
            return Err(EditReject::RevOverflow);
        };
        Ok(EditApplied::Undone { content_rev: rev })
    }

    fn step_undo_inner(&mut self, session_gen: u64) -> (res: Result<EditApplied, EditReject>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_err() ==> *final(self) == *old(self),
            session_gen != old(self).undo_session_gen ==> res == Err::<EditApplied, EditReject>(EditReject::SessionMismatch),
            session_gen == old(self).undo_session_gen && old(self).undo_len == 0 ==> res == Err::<EditApplied, EditReject>(EditReject::UndoEmpty),
            res.is_ok() ==> (
                final(self).undo_len == old(self).undo_len - 1
                && final(self).clock.spec_is_unsaved()
                && final(self).clock.spec_is_run_stale()
                && final(self).err_line == 0
                && match old(self).top_undo() {
                    Some(rec) => match rec.kind {
                        UndoOpKind::InsertChar => (
                            (rec.line as int) < old(self).line_count
                            && (rec.col as int) < (old(self).line_lens@[rec.line as int] as int)
                            && final(self).line_count == old(self).line_count
                            && final(self).cur_line == rec.line as usize
                            && final(self).cur_col == rec.col as usize
                            && (forall|r: int| 0 <= r < (final(self).line_count as int) && r != rec.line as int ==>
                                #[trigger] final(self).line(r) =~= old(self).line(r))
                            && final(self).line(rec.line as int) =~=
                                old(self).line(rec.line as int).subrange(0, rec.col as int)
                                    .add(old(self).line(rec.line as int).subrange(
                                        rec.col as int + 1,
                                        old(self).line_lens@[rec.line as int] as int,
                                    ))
                        ),
                        UndoOpKind::DeleteChar => (
                            (rec.line as int) < old(self).line_count
                            && (rec.col as int) <= (old(self).line_lens@[rec.line as int] as int)
                            && (old(self).line_lens@[rec.line as int] as int) < 64
                            && final(self).line_count == old(self).line_count
                            && final(self).cur_line == rec.line as usize
                            && final(self).cur_col == (rec.col as usize) + 1
                            && (forall|r: int| 0 <= r < (final(self).line_count as int) && r != rec.line as int ==>
                                #[trigger] final(self).line(r) =~= old(self).line(r))
                            && final(self).line(rec.line as int) =~=
                                old(self).line(rec.line as int).subrange(0, rec.col as int)
                                    .push(rec.ch)
                                    .add(old(self).line(rec.line as int).subrange(
                                        rec.col as int,
                                        old(self).line_lens@[rec.line as int] as int,
                                    ))
                        ),
                        UndoOpKind::SplitLine => (
                            (rec.line as int) + 1 < old(self).line_count
                            && (rec.col as int) == (old(self).line_lens@[rec.line as int] as int)
                            && final(self).line_count == old(self).line_count - 1
                            && final(self).cur_line == rec.line as usize
                            && final(self).cur_col == rec.col as usize
                            && (forall|r: int| 0 <= r < rec.line as int ==>
                                #[trigger] final(self).line(r) =~= old(self).line(r))
                            && final(self).line(rec.line as int) =~=
                                old(self).line(rec.line as int).add(old(self).line(rec.line as int + 1))
                            && (forall|r: int| rec.line as int + 1 <= r < (final(self).line_count as int) ==>
                                #[trigger] final(self).line(r) =~= old(self).line(r + 1))
                        ),
                        UndoOpKind::JoinLine => (
                            final(self).line_count == old(self).line_count + 1
                            && final(self).cur_line == (rec.line as usize) + 1
                            && final(self).cur_col == 0
                        ),
                    },
                    None => false,
                }
            ),
        no_unwind
    {
        if session_gen != self.undo_session_gen {
            return Err(EditReject::SessionMismatch);
        }
        if self.undo_len == 0 {
            return Err(EditReject::UndoEmpty);
        }
        if self.clock.content_rev() == u64::MAX {
            return Err(EditReject::RevOverflow);
        }
        let top_slot = (self.undo_head + EDIT_UNDO_CAP - 1) % EDIT_UNDO_CAP;
        let top_word = self.undo_ring[top_slot];
        let Some(rec) = unpack_undo_record(top_word) else {
            return Err(EditReject::UndoInvalid);
        };
        let r = rec.line as usize;
        let c = rec.col as usize;
        match rec.kind {
            UndoOpKind::InsertChar => self.undo_insert_inner(r, c),
            UndoOpKind::DeleteChar => self.undo_delete_inner(r, c, rec.ch),
            UndoOpKind::SplitLine => self.undo_split_inner(r, c),
            UndoOpKind::JoinLine => self.undo_join_inner(r, c),
        }
    }
}

// ============================================================================
// Public Sealed Gate-8 Wrapper (`#[verifier::type_invariant]`, ZERO `pub` fields)
// ============================================================================

pub struct AppEditV1 {
    inner: EditData,
}

impl AppEditV1 {
    pub closed spec fn spec_text(self) -> Seq<u8> { self.inner.text@ }
    pub closed spec fn spec_lens(self) -> Seq<u8> { self.inner.line_lens@ }
    pub closed spec fn spec_line_count(self) -> int { self.inner.line_count as int }
    pub closed spec fn spec_cur_line(self) -> int { self.inner.cur_line as int }
    pub closed spec fn spec_cur_col(self) -> int { self.inner.cur_col as int }
    pub closed spec fn spec_clock(self) -> RevClock { self.inner.clock }
    pub closed spec fn spec_err_line(self) -> int { self.inner.err_line as int }
    pub closed spec fn spec_name_bytes(self) -> Seq<u8> { self.inner.name@.subrange(0, self.inner.name_len as int) }
    pub closed spec fn spec_undo_len(self) -> int { self.inner.undo_len as int }
    pub closed spec fn spec_undo_gen(self) -> u64 { self.inner.undo_session_gen }
    pub closed spec fn spec_top_undo(self) -> Option<UndoRecord12> { self.inner.top_undo() }

    pub open spec fn spec_line(self, r: int) -> Seq<u8> {
        spec_line_from(self.spec_text(), self.spec_lens(), r)
    }

    pub open spec fn spec_text_eq(self, other: Self) -> bool {
        &&& self.spec_line_count() == other.spec_line_count()
        &&& forall|r: int| 0 <= r < self.spec_line_count() ==>
            #[trigger] self.spec_line(r) =~= other.spec_line(r)
    }

    pub open spec fn spec_cursor_eq(self, other: Self) -> bool {
        self.spec_cur_line() == other.spec_cur_line()
            && self.spec_cur_col() == other.spec_cur_col()
    }

    pub closed spec fn wf(self) -> bool {
        self.inner.wf()
    }

    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.wf()
    }

    pub fn new_empty(session_gen: u64) -> (e: Self)
        ensures
            e.wf(),
            e.spec_line_count() == 1,
            e.spec_cur_line() == 0,
            e.spec_cur_col() == 0,
            e.spec_err_line() == 0,
            e.spec_undo_len() == 0,
            e.spec_undo_gen() == session_gen,
            !e.spec_clock().spec_is_unsaved(),
            e.spec_clock().spec_is_run_stale(),
            e.spec_line(0) =~= Seq::<u8>::empty(),
    {
        let d = EditData {
            text: [0u8; 2048],
            line_lens: [0u8; 32],
            line_count: 1,
            cur_line: 0,
            cur_col: 0,
            clock: RevClock::new_clean(),
            err_line: 0,
            name: [0u8; 20],
            name_len: 0,
            undo_ring: [0u32; 64],
            undo_head: 0,
            undo_len: 0,
            undo_session_gen: session_gen,
        };
        let e = AppEditV1 { inner: d };
        proof {
            assert(e.spec_line(0) =~= Seq::<u8>::empty());
        }
        e
    }

    pub fn line_count(&self) -> (n: usize)
        ensures n as int == self.spec_line_count(), 1 <= n <= EDIT_MAX_LINES
    {
        proof { use_type_invariant(self); }
        self.inner.line_count
    }

    pub fn cur_line(&self) -> (l: usize)
        ensures l as int == self.spec_cur_line(), l < self.spec_line_count()
    {
        proof { use_type_invariant(self); }
        self.inner.cur_line
    }

    pub fn cur_col(&self) -> (c: usize)
        ensures c as int == self.spec_cur_col(), c <= EDIT_MAX_COLS
    {
        proof { use_type_invariant(self); }
        self.inner.cur_col
    }

    pub fn err_line(&self) -> (e: usize)
        ensures e as int == self.spec_err_line(), e <= self.spec_line_count()
    {
        proof { use_type_invariant(self); }
        self.inner.err_line
    }

    pub fn undo_len(&self) -> (n: usize)
        ensures n as int == self.spec_undo_len(), n <= EDIT_UNDO_CAP
    {
        proof { use_type_invariant(self); }
        self.inner.undo_len
    }

    pub fn undo_session_gen(&self) -> (g: u64)
        ensures g == self.spec_undo_gen()
    {
        proof { use_type_invariant(self); }
        self.inner.undo_session_gen
    }

    pub fn is_unsaved(&self) -> (u: bool)
        ensures u == self.spec_clock().spec_is_unsaved()
    {
        proof { use_type_invariant(self); }
        self.inner.clock.is_unsaved()
    }

    pub fn is_run_stale(&self) -> (u: bool)
        ensures u == self.spec_clock().spec_is_run_stale()
    {
        proof { use_type_invariant(self); }
        self.inner.clock.is_run_stale()
    }

    pub fn content_rev(&self) -> (r: u64)
        ensures r == self.spec_clock().spec_content()
    {
        proof { use_type_invariant(self); }
        self.inner.clock.content_rev()
    }

    pub fn saved_rev(&self) -> (r: Option<u64>)
        ensures r == self.spec_clock().spec_saved()
    {
        proof { use_type_invariant(self); }
        self.inner.clock.saved_rev()
    }

    pub fn run_rev(&self) -> (r: Option<u64>)
        ensures r == self.spec_clock().spec_run()
    {
        proof { use_type_invariant(self); }
        self.inner.clock.run_rev()
    }

    pub fn line_bytes(&self, row: usize) -> (s: &[u8])
        ensures
            row < self.spec_line_count() ==> s@ =~= self.spec_line(row as int),
            row >= self.spec_line_count() ==> s@.len() == 0,
    {
        proof { use_type_invariant(self); }
        if row >= self.inner.line_count {
            return &self.inner.text[0..0];
        }
        let len = self.inner.line_lens[row] as usize;
        let base = row * EDIT_MAX_COLS;
        &self.inner.text[base..base + len]
    }

    pub fn name_slice(&self) -> (s: &[u8])
        ensures s@ =~= self.spec_name_bytes()
    {
        proof { use_type_invariant(self); }
        let n = self.inner.name_len as usize;
        &self.inner.name[0..n]
    }

    pub fn set_name(&mut self, src: &[u8])
        ensures
            final(self).wf(),
            final(self).spec_text_eq(*old(self)),
            final(self).spec_cursor_eq(*old(self)),
            final(self).spec_clock() == old(self).spec_clock(),
            final(self).spec_undo_len() == old(self).spec_undo_len(),
    {
        proof { use_type_invariant(&*self); }
        self.inner.set_name_inner(src);
    }

    pub fn mark_saved(&mut self)
        ensures
            final(self).wf(),
            final(self).spec_text_eq(*old(self)),
            final(self).spec_cursor_eq(*old(self)),
            final(self).spec_err_line() == old(self).spec_err_line(),
            final(self).spec_undo_len() == old(self).spec_undo_len(),
            !final(self).spec_clock().spec_is_unsaved(),
            final(self).spec_clock().spec_content() == old(self).spec_clock().spec_content(),
            final(self).spec_clock().spec_run() == old(self).spec_clock().spec_run(),
    {
        proof { use_type_invariant(&*self); }
        self.inner.clock.mark_saved();
    }

    pub fn mark_ran_clean(&mut self)
        ensures
            final(self).wf(),
            final(self).spec_text_eq(*old(self)),
            final(self).spec_cursor_eq(*old(self)),
            final(self).spec_err_line() == 0,
            final(self).spec_undo_len() == old(self).spec_undo_len(),
            final(self).spec_clock().spec_content() == old(self).spec_clock().spec_content(),
            final(self).spec_clock().spec_saved() == old(self).spec_clock().spec_saved(),
            final(self).spec_clock().spec_is_unsaved() == old(self).spec_clock().spec_is_unsaved(),
            !final(self).spec_clock().spec_is_run_stale(),
    {
        proof { use_type_invariant(&*self); }
        self.inner.err_line = 0;
        self.inner.clock.mark_ran_clean();
    }

    pub fn set_err_line(&mut self, line: usize)
        ensures
            final(self).wf(),
            final(self).spec_text_eq(*old(self)),
            final(self).spec_cursor_eq(*old(self)),
            final(self).spec_clock() == old(self).spec_clock(),
            final(self).spec_err_line() == if line <= old(self).spec_line_count() { line as int } else { old(self).spec_line_count() },
    {
        proof { use_type_invariant(&*self); }
        self.inner.err_line = if line <= self.inner.line_count { line } else { self.inner.line_count };
    }

    pub fn scrub_reset(&mut self, next_session_gen: u64)
        ensures
            final(self).wf(),
            final(self).spec_line_count() == 1,
            final(self).spec_cur_line() == 0,
            final(self).spec_cur_col() == 0,
            final(self).spec_err_line() == 0,
            final(self).spec_undo_len() == 0,
            final(self).spec_undo_gen() == next_session_gen,
            !final(self).spec_clock().spec_is_unsaved(),
            forall|i: int| 0 <= i < 2048 ==> #[trigger] final(self).spec_text()[i] == 0u8,
            forall|r: int| 0 <= r < 32 ==> #[trigger] final(self).spec_lens()[r] == 0u8,
            final(self).spec_name_bytes().len() == 0,
    {
        proof { use_type_invariant(&*self); }
        self.inner.scrub_reset_inner(next_session_gen);
    }

    pub fn load_line_sanitized(&mut self, row: usize, src: &[u8])
        ensures
            final(self).wf(),
    {
        proof { use_type_invariant(&*self); }
        self.inner.load_line_sanitized_inner(row, src);
    }

    pub fn finish_load(&mut self, cur_line: usize, mark_unsaved: bool, session_gen: u64)
        ensures
            final(self).wf(),
            final(self).spec_err_line() == 0,
            final(self).spec_undo_len() == 0,
            final(self).spec_undo_gen() == session_gen,
            final(self).spec_clock().spec_is_unsaved() == mark_unsaved,
            final(self).spec_clock().spec_is_run_stale(),
    {
        proof { use_type_invariant(&*self); }
        self.inner.finish_load_inner(cur_line, mark_unsaved, session_gen);
    }

    pub fn step_op(&mut self, op: EditOpV1) -> (res: Result<EditApplied, EditReject>)
        ensures
            final(self).wf(),
            res.is_err() ==> *final(self) == *old(self),
            match op {
                EditOpV1::MoveUp | EditOpV1::MoveDown | EditOpV1::MoveLeft | EditOpV1::MoveRight
                | EditOpV1::MoveHome | EditOpV1::MoveEnd => (
                    res == Ok::<EditApplied, EditReject>(EditApplied::CursorMoved)
                    && final(self).spec_text_eq(*old(self))
                    && final(self).spec_clock() == old(self).spec_clock()
                    && final(self).spec_undo_len() == old(self).spec_undo_len()
                ),
                EditOpV1::SetCursor { line, col } => (
                    (line >= old(self).spec_line_count() ==> res == Err::<EditApplied, EditReject>(EditReject::LineOutOfRange))
                    && (line < old(self).spec_line_count() ==> (
                        res == Ok::<EditApplied, EditReject>(EditApplied::CursorMoved)
                        && final(self).spec_cur_line() == line as int
                        && final(self).spec_cur_col() == if col <= old(self).spec_lens()[line as int] as usize { col as int } else { old(self).spec_lens()[line as int] as int }
                        && final(self).spec_text_eq(*old(self))
                        && final(self).spec_clock() == old(self).spec_clock()
                    ))
                ),
                EditOpV1::InsertChar(ch) => (
                    res.is_ok() ==> (
                        spec_is_printable_ascii(ch)
                        && (old(self).spec_lens()[old(self).spec_cur_line()] as int) < 64
                        && final(self).spec_line_count() == old(self).spec_line_count()
                        && final(self).spec_cur_line() == old(self).spec_cur_line()
                        && final(self).spec_cur_col() == old(self).spec_cur_col() + 1
                        && final(self).spec_clock().spec_is_unsaved()
                        && final(self).spec_clock().spec_is_run_stale()
                        && final(self).spec_err_line() == 0
                        && final(self).spec_undo_len() > 0
                        && final(self).spec_top_undo() == Some(UndoRecord12 {
                            kind: UndoOpKind::InsertChar,
                            line: old(self).spec_cur_line() as u8,
                            col: old(self).spec_cur_col() as u8,
                            ch,
                        })
                        && (forall|r: int| 0 <= r < final(self).spec_line_count() && r != old(self).spec_cur_line() ==>
                            #[trigger] final(self).spec_line(r) =~= old(self).spec_line(r))
                        && final(self).spec_line(old(self).spec_cur_line()) =~=
                            old(self).spec_line(old(self).spec_cur_line()).subrange(0, old(self).spec_cur_col())
                                .push(ch)
                                .add(old(self).spec_line(old(self).spec_cur_line()).subrange(
                                    old(self).spec_cur_col(),
                                    old(self).spec_lens()[old(self).spec_cur_line()] as int,
                                ))
                    )
                ),
                EditOpV1::Backspace => (
                    res.is_ok() ==> (
                        final(self).spec_clock().spec_is_unsaved()
                        && final(self).spec_clock().spec_is_run_stale()
                        && final(self).spec_err_line() == 0
                        && final(self).spec_undo_len() > 0
                        && (old(self).spec_cur_col() > 0 ==> (
                            final(self).spec_line_count() == old(self).spec_line_count()
                            && final(self).spec_cur_line() == old(self).spec_cur_line()
                            && final(self).spec_cur_col() == old(self).spec_cur_col() - 1
                            && final(self).spec_top_undo() == Some(UndoRecord12 {
                                kind: UndoOpKind::DeleteChar,
                                line: old(self).spec_cur_line() as u8,
                                col: (old(self).spec_cur_col() - 1) as u8,
                                ch: old(self).spec_line(old(self).spec_cur_line())[old(self).spec_cur_col() - 1],
                            })
                            && (forall|r: int| 0 <= r < final(self).spec_line_count() && r != old(self).spec_cur_line() ==>
                                #[trigger] final(self).spec_line(r) =~= old(self).spec_line(r))
                            && final(self).spec_line(old(self).spec_cur_line()) =~=
                                old(self).spec_line(old(self).spec_cur_line()).subrange(0, old(self).spec_cur_col() - 1)
                                    .add(old(self).spec_line(old(self).spec_cur_line()).subrange(
                                        old(self).spec_cur_col(),
                                        old(self).spec_lens()[old(self).spec_cur_line()] as int,
                                    ))
                        ))
                    )
                ),
                EditOpV1::DeleteChar => (
                    res.is_ok() ==> (
                        final(self).spec_clock().spec_is_unsaved()
                        && final(self).spec_clock().spec_is_run_stale()
                        && final(self).spec_err_line() == 0
                        && final(self).spec_undo_len() > 0
                    )
                ),
                EditOpV1::Newline => (
                    res.is_ok() ==> (
                        old(self).spec_line_count() < 32
                        && final(self).spec_line_count() == old(self).spec_line_count() + 1
                        && final(self).spec_cur_line() == old(self).spec_cur_line() + 1
                        && final(self).spec_cur_col() == 0
                        && final(self).spec_clock().spec_is_unsaved()
                        && final(self).spec_clock().spec_is_run_stale()
                        && final(self).spec_err_line() == 0
                        && final(self).spec_undo_len() > 0
                        && final(self).spec_top_undo() == Some(UndoRecord12 {
                            kind: UndoOpKind::SplitLine,
                            line: old(self).spec_cur_line() as u8,
                            col: old(self).spec_cur_col() as u8,
                            ch: 0u8,
                        })
                        && (forall|r: int| 0 <= r < old(self).spec_cur_line() ==>
                            #[trigger] final(self).spec_line(r) =~= old(self).spec_line(r))
                        && final(self).spec_line(old(self).spec_cur_line()) =~=
                            old(self).spec_line(old(self).spec_cur_line()).subrange(0, old(self).spec_cur_col())
                        && final(self).spec_line(old(self).spec_cur_line() + 1) =~=
                            old(self).spec_line(old(self).spec_cur_line()).subrange(
                                old(self).spec_cur_col(),
                                old(self).spec_lens()[old(self).spec_cur_line()] as int,
                            )
                        && (forall|r: int| old(self).spec_cur_line() + 2 <= r < final(self).spec_line_count() ==>
                            #[trigger] final(self).spec_line(r) =~= old(self).spec_line(r - 1))
                    )
                ),
                EditOpV1::Undo { session_gen } => (
                    (session_gen != old(self).spec_undo_gen() ==> res == Err::<EditApplied, EditReject>(EditReject::SessionMismatch))
                    && (session_gen == old(self).spec_undo_gen() && old(self).spec_undo_len() == 0 ==> res == Err::<EditApplied, EditReject>(EditReject::UndoEmpty))
                    && (res.is_ok() ==> (
                        final(self).spec_undo_len() == old(self).spec_undo_len() - 1
                        && final(self).spec_clock().spec_is_unsaved()
                        && final(self).spec_clock().spec_is_run_stale()
                        && final(self).spec_err_line() == 0
                        && match old(self).spec_top_undo() {
                            Some(rec) => match rec.kind {
                                UndoOpKind::InsertChar => (
                                    (rec.line as int) < old(self).spec_line_count()
                                    && (rec.col as int) < (old(self).spec_lens()[rec.line as int] as int)
                                    && final(self).spec_line_count() == old(self).spec_line_count()
                                    && final(self).spec_cur_line() == rec.line as int
                                    && final(self).spec_cur_col() == rec.col as int
                                    && (forall|r: int| 0 <= r < final(self).spec_line_count() && r != rec.line as int ==>
                                        #[trigger] final(self).spec_line(r) =~= old(self).spec_line(r))
                                    && final(self).spec_line(rec.line as int) =~=
                                        old(self).spec_line(rec.line as int).subrange(0, rec.col as int)
                                            .add(old(self).spec_line(rec.line as int).subrange(
                                                rec.col as int + 1,
                                                old(self).spec_lens()[rec.line as int] as int,
                                            ))
                                ),
                                UndoOpKind::DeleteChar => (
                                    (rec.line as int) < old(self).spec_line_count()
                                    && (rec.col as int) <= (old(self).spec_lens()[rec.line as int] as int)
                                    && (old(self).spec_lens()[rec.line as int] as int) < 64
                                    && final(self).spec_line_count() == old(self).spec_line_count()
                                    && final(self).spec_cur_line() == rec.line as int
                                    && final(self).spec_cur_col() == rec.col as int + 1
                                    && (forall|r: int| 0 <= r < final(self).spec_line_count() && r != rec.line as int ==>
                                        #[trigger] final(self).spec_line(r) =~= old(self).spec_line(r))
                                    && final(self).spec_line(rec.line as int) =~=
                                        old(self).spec_line(rec.line as int).subrange(0, rec.col as int)
                                            .push(rec.ch)
                                            .add(old(self).spec_line(rec.line as int).subrange(
                                                rec.col as int,
                                                old(self).spec_lens()[rec.line as int] as int,
                                            ))
                                ),
                                UndoOpKind::SplitLine => (
                                    (rec.line as int) + 1 < old(self).spec_line_count()
                                    && (rec.col as int) == (old(self).spec_lens()[rec.line as int] as int)
                                    && final(self).spec_line_count() == old(self).spec_line_count() - 1
                                    && final(self).spec_cur_line() == rec.line as int
                                    && final(self).spec_cur_col() == rec.col as int
                                    && (forall|r: int| 0 <= r < rec.line as int ==>
                                        #[trigger] final(self).spec_line(r) =~= old(self).spec_line(r))
                                    && final(self).spec_line(rec.line as int) =~=
                                        old(self).spec_line(rec.line as int).add(old(self).spec_line(rec.line as int + 1))
                                    && (forall|r: int| rec.line as int + 1 <= r < final(self).spec_line_count() ==>
                                        #[trigger] final(self).spec_line(r) =~= old(self).spec_line(r + 1))
                                ),
                                UndoOpKind::JoinLine => (
                                    final(self).spec_line_count() == old(self).spec_line_count() + 1
                                    && final(self).spec_cur_line() == rec.line as int + 1
                                    && final(self).spec_cur_col() == 0
                                ),
                            },
                            None => false,
                        }
                    ))
                ),
            },
    {
        proof { use_type_invariant(&*self); }
        let res = match op {
            EditOpV1::MoveUp
            | EditOpV1::MoveDown
            | EditOpV1::MoveLeft
            | EditOpV1::MoveRight
            | EditOpV1::MoveHome
            | EditOpV1::MoveEnd
            | EditOpV1::SetCursor { .. } => self.inner.step_cursor_inner(op),
            EditOpV1::InsertChar(ch) => self.inner.step_insert_inner(ch),
            EditOpV1::Backspace => self.inner.step_backspace_inner(),
            EditOpV1::DeleteChar => self.inner.step_delete_inner(),
            EditOpV1::Newline => self.inner.step_newline_inner(),
            EditOpV1::Undo { session_gen } => self.inner.step_undo_inner(session_gen),
        };
        proof {
            assert forall|r: int| 0 <= r < self.spec_line_count() implies #[trigger] self.spec_line(r) == self.inner.line(r) by {}
            assert forall|r: int| 0 <= r < old(self).spec_line_count() implies #[trigger] old(self).spec_line(r) == old(self).inner.line(r) by {}
        }
        res
    }
}

// ============================================================================
// Exact Round-Trip Invertibility & Non-Vacuity Proofs
// ============================================================================

pub fn exec_prove_insert_undo_roundtrip(e: &mut AppEditV1, ch: u8, session_gen: u64) -> (ok: bool)
    ensures
        final(e).wf(),
        ok ==> (final(e).spec_text_eq(*old(e)) && final(e).spec_cursor_eq(*old(e))),
{
    proof { use_type_invariant(&*e); }
    if e.undo_session_gen() != session_gen || e.content_rev() >= u64::MAX - 1u64 {
        return false;
    }
    let r1 = e.step_op(EditOpV1::InsertChar(ch));
    if r1.is_err() {
        return false;
    }
    let r2 = e.step_op(EditOpV1::Undo { session_gen });
    match r2 {
        Ok(_) => {
            proof {
                let row = old(e).spec_cur_line();
                let col = old(e).spec_cur_col();
                let s0 = old(e).spec_line(row);
                let s1 = s0.subrange(0, col).push(ch).add(s0.subrange(col, s0.len() as int));
                let s2 = s1.subrange(0, col).add(s1.subrange(col + 1, s1.len() as int));
                assert(s2 =~= s0);
                assert(final(e).spec_line(row) =~= s0);
                assert(final(e).spec_text_eq(*old(e)));
                assert(final(e).spec_cursor_eq(*old(e)));
            }
            true
        }
        Err(_) => false,
    }
}

pub fn exec_prove_backspace_char_undo_roundtrip(e: &mut AppEditV1, session_gen: u64) -> (ok: bool)
    ensures
        final(e).wf(),
        ok ==> (final(e).spec_text_eq(*old(e)) && final(e).spec_cursor_eq(*old(e))),
{
    proof { use_type_invariant(&*e); }
    if e.undo_session_gen() != session_gen || e.cur_col() == 0 || e.content_rev() >= u64::MAX - 1u64 {
        return false;
    }
    let r1 = e.step_op(EditOpV1::Backspace);
    if r1.is_err() {
        return false;
    }
    let r2 = e.step_op(EditOpV1::Undo { session_gen });
    match r2 {
        Ok(_) => {
            proof {
                let row = old(e).spec_cur_line();
                let col = old(e).spec_cur_col();
                let s0 = old(e).spec_line(row);
                let dch = s0[col - 1];
                let s1 = s0.subrange(0, col - 1).add(s0.subrange(col, s0.len() as int));
                let s2 = s1.subrange(0, col - 1).push(dch).add(s1.subrange(col - 1, s1.len() as int));
                assert(s2 =~= s0);
                assert(final(e).spec_line(row) =~= s0);
                assert(final(e).spec_text_eq(*old(e)));
                assert(final(e).spec_cursor_eq(*old(e)));
            }
            true
        }
        Err(_) => false,
    }
}

pub fn exec_prove_newline_undo_roundtrip(e: &mut AppEditV1, session_gen: u64) -> (ok: bool)
    ensures
        final(e).wf(),
        ok ==> (final(e).spec_text_eq(*old(e)) && final(e).spec_cursor_eq(*old(e))),
{
    proof { use_type_invariant(&*e); }
    if e.undo_session_gen() != session_gen || e.content_rev() >= u64::MAX - 1u64 {
        return false;
    }
    let r1 = e.step_op(EditOpV1::Newline);
    if r1.is_err() {
        return false;
    }
    let r2 = e.step_op(EditOpV1::Undo { session_gen });
    match r2 {
        Ok(_) => {
            proof {
                let row = old(e).spec_cur_line();
                let col = old(e).spec_cur_col();
                let s0 = old(e).spec_line(row);
                let joined = s0.subrange(0, col).add(s0.subrange(col, s0.len() as int));
                assert(joined =~= s0);
                assert(final(e).spec_line(row) =~= s0);
                assert(final(e).spec_text_eq(*old(e)));
                assert(final(e).spec_cursor_eq(*old(e)));
            }
            true
        }
        Err(_) => false,
    }
}

pub proof fn lemma_app_edit_v1_non_vacuous()
    ensures
        EDIT_MAX_LINES == 32,
        EDIT_MAX_COLS == 64,
        EDIT_UNDO_CAP == 64,
{
    app_foundation_v1::lemma_app_foundation_v1_non_vacuous();
}

} // verus!
