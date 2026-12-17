//! Phase 15A Live Editable Source Buffer — Verified `app_edit_v1` Wrapper (`#![forbid(unsafe_code)]`).
//!
//! All editor state (`lines`, `line_count`, `cur_line`, `cur_col`, separated `(C, S, R)` `RevClock`,
//! `err_line`, `name`, and 64-entry 12-bit-packed session-bound undo ring) lives inside private
//! Verus-proved `app_edit_v1::AppEditV1` (`Gate 8` total API, strict refusal immutability).
//! Running code (`mark_ran_clean`) mathematically NEVER clears `is_unsaved`.
#![forbid(unsafe_code)]

use app_edit_v1::{AppEditV1, EditApplied, EditOpV1, EditReject};

pub use app_edit_v1::{EDIT_MAX_COLS, EDIT_MAX_LINES, EDIT_MAX_NAME};

pub struct EditBuf {
    inner: AppEditV1,
}

const NEW_TEMPLATE_SOURCE: [&[u8]; 10] = [
    b"// New Dual-Wall Verified Ring-3 Dom 3 Block",
    b"const N = 32;",
    b"const GAIN = 2;",
    b"const BIAS = 1;",
    b"",
    b"beat CreateEngine {",
    b"    px = px + vx;",
    b"    val = px * GAIN;",
    b"    out = val + BIAS;",
    b"}",
];

const DEFAULT_ENGINE_SOURCE: [&[u8]; 16] = [
    b"// Verified Wall-1 block_emit_v1 + Ring-3 Dom 3 Kernel",
    b"// Tab: switch pane | Arrows: move | Ctrl+R: run",
    b"const N = 32;",
    b"const GAIN = 3;",
    b"const BIAS = 7;",
    b"",
    b"// Seeded in Dom 3 U_RW data page (AttemptCtxV1):",
    b"//   px[i] = i*4, vx[i] = 2+(i&3), hp[i] = 100",
    b"beat CreateEngine {",
    b"    px = px + vx;",
    b"    val = px * GAIN;",
    b"    val = val + BIAS;",
    b"    hp = hp - val;",
    b"    hp = max(hp, 0);",
    b"    out = val;",
    b"}",
];

impl EditBuf {
    #[inline(never)]
    pub fn empty(session_gen: u64) -> Self {
        Self {
            inner: AppEditV1::new_empty(session_gen),
        }
    }

    pub fn line_count(&self) -> usize {
        self.inner.line_count()
    }

    pub fn cur_line(&self) -> usize {
        self.inner.cur_line()
    }

    pub fn cur_col(&self) -> usize {
        self.inner.cur_col()
    }

    pub fn err_line(&self) -> usize {
        self.inner.err_line()
    }

    pub fn undo_len(&self) -> usize {
        self.inner.undo_len()
    }

    pub fn is_unsaved(&self) -> bool {
        self.inner.is_unsaved()
    }

    pub fn is_run_stale(&self) -> bool {
        self.inner.is_run_stale()
    }

    pub fn line_bytes(&self, row: usize) -> &[u8] {
        self.inner.line_bytes(row)
    }

    pub fn name_bytes(&self) -> &[u8] {
        let s = self.inner.name_slice();
        if s.is_empty() {
            b"engine.block"
        } else {
            s
        }
    }

    #[inline(never)]
    pub fn set_name(&mut self, name: &[u8]) {
        self.inner.set_name(name);
    }

    pub fn mark_saved(&mut self) {
        self.inner.mark_saved();
    }

    pub fn mark_ran_clean(&mut self) {
        self.inner.mark_ran_clean();
    }

    pub fn set_err_line(&mut self, line: usize) {
        self.inner.set_err_line(line);
    }

    #[inline(never)]
    pub fn scrub_zero(&mut self, next_session_gen: u64) {
        self.inner.scrub_reset(next_session_gen);
    }

    #[inline(never)]
    fn load_static_lines(&mut self, src_lines: &[&[u8]], name: &[u8], cur_line: usize, mark_unsaved: bool, session_gen: u64) {
        self.inner.scrub_reset(session_gen);
        self.inner.set_name(name);
        let mut r = 0usize;
        while r < src_lines.len() && r < EDIT_MAX_LINES {
            self.inner.load_line_sanitized(r, src_lines[r]);
            r += 1;
        }
        self.inner.finish_load(cur_line, mark_unsaved, session_gen);
    }

    #[inline(never)]
    pub fn reset_default(&mut self, session_gen: u64) {
        self.load_static_lines(&DEFAULT_ENGINE_SOURCE, b"engine.block", 3, false, session_gen);
    }

    #[inline(never)]
    pub fn new_template(&mut self, name: &[u8], session_gen: u64) {
        self.load_static_lines(&NEW_TEMPLATE_SOURCE, name, 2, true, session_gen);
    }

    #[inline(never)]
    pub fn load_vault_page_lines(
        &mut self,
        name: &[u8],
        lcnt: usize,
        file_page: &[u8; 4096],
        lens_off: usize,
        text_off: usize,
        session_gen: u64,
    ) -> u16 {
        self.inner.scrub_reset(session_gen);
        self.inner.set_name(name);
        let mut total_bytes: u16 = 0;
        let clamped_lcnt = lcnt.min(EDIT_MAX_LINES).max(1);
        let mut r = 0usize;
        while r < clamped_lcnt {
            let clen = (file_page[lens_off + r] as usize).min(EDIT_MAX_COLS);
            total_bytes = total_bytes.saturating_add(clen as u16);
            let row_off = text_off + r * EDIT_MAX_COLS;
            self.inner.load_line_sanitized(r, &file_page[row_off..row_off + clen]);
            r += 1;
        }
        let cur = if clamped_lcnt > 3 { 3 } else { 0 };
        self.inner.finish_load(cur, false, session_gen);
        total_bytes
    }

    pub fn step(&mut self, op: EditOpV1) -> Result<EditApplied, EditReject> {
        self.inner.step_op(op)
    }

    pub fn move_up(&mut self) {
        let _ = self.inner.step_op(EditOpV1::MoveUp);
    }

    pub fn move_down(&mut self) {
        let _ = self.inner.step_op(EditOpV1::MoveDown);
    }

    pub fn move_left(&mut self) {
        let _ = self.inner.step_op(EditOpV1::MoveLeft);
    }

    pub fn move_right(&mut self) {
        let _ = self.inner.step_op(EditOpV1::MoveRight);
    }

    pub fn move_home(&mut self) {
        let _ = self.inner.step_op(EditOpV1::MoveHome);
    }

    pub fn move_end(&mut self) {
        let _ = self.inner.step_op(EditOpV1::MoveEnd);
    }

    pub fn set_cursor_checked(&mut self, line: usize, col: usize) -> Result<EditApplied, EditReject> {
        self.inner.step_op(EditOpV1::SetCursor { line, col })
    }

    pub fn insert_char(&mut self, ch: u8) -> Result<EditApplied, EditReject> {
        self.inner.step_op(EditOpV1::InsertChar(ch))
    }

    pub fn backspace(&mut self) -> Result<EditApplied, EditReject> {
        self.inner.step_op(EditOpV1::Backspace)
    }

    pub fn delete_char(&mut self) -> Result<EditApplied, EditReject> {
        self.inner.step_op(EditOpV1::DeleteChar)
    }

    pub fn newline(&mut self) -> Result<EditApplied, EditReject> {
        self.inner.step_op(EditOpV1::Newline)
    }

    pub fn undo(&mut self, session_gen: u64) -> Result<EditApplied, EditReject> {
        self.inner.step_op(EditOpV1::Undo { session_gen })
    }
}
