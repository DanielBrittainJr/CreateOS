//! Phase 8C Live Editable Source Buffer (`#![forbid(unsafe_code)]`, zero heap).
//!
//! Stores the editable `engine.block` buffer in bounded fixed arrays (housed in static `.bss`
//! via `KCell` so kernel stack frames stay minimal) and scrubs every byte on `Super+L` and
//! `Ctrl+Alt+Delete`.
#![forbid(unsafe_code)]

pub const EDIT_MAX_LINES: usize = 32;
pub const EDIT_MAX_COLS: usize = 64;
pub const EDIT_MAX_NAME: usize = 20;

#[derive(Copy, Clone)]
pub struct EditLine {
    pub len: u8,
    pub buf: [u8; EDIT_MAX_COLS],
}

impl EditLine {
    pub const fn empty() -> Self {
        Self {
            len: 0,
            buf: [0u8; EDIT_MAX_COLS],
        }
    }

    pub fn as_bytes(&self) -> &[u8] {
        let n = (self.len as usize).min(EDIT_MAX_COLS);
        &self.buf[..n]
    }
}

pub struct EditBuf {
    pub lines: [EditLine; EDIT_MAX_LINES],
    pub line_count: usize,
    pub cur_line: usize,
    pub cur_col: usize,
    pub dirty: bool,
    pub err_line: usize, // 0 = no error, 1..=EDIT_MAX_LINES = 1-based failing line
    pub name: [u8; EDIT_MAX_NAME],
    pub name_len: u8,
}

const NEW_TEMPLATE_SOURCE: [&[u8]; 10] = [
    b"// New Ring-3 Dom 3 Block Kernel",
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
    b"// Verified Ring-3 Dom 3 Block Kernel (live editable)",
    b"// Tab: switch pane | Arrows: move | Ctrl+R: run",
    b"const N = 32;",
    b"const GAIN = 3;",
    b"const BIAS = 7;",
    b"",
    b"// Seeded in Dom 3 U_RW data page (R8):",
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
    pub const fn empty() -> Self {
        Self {
            lines: [EditLine::empty(); EDIT_MAX_LINES],
            line_count: 1,
            cur_line: 0,
            cur_col: 0,
            dirty: false,
            err_line: 0,
            name: [0u8; EDIT_MAX_NAME],
            name_len: 0,
        }
    }

    pub fn name_bytes(&self) -> &[u8] {
        let n = (self.name_len as usize).min(EDIT_MAX_NAME);
        if n == 0 {
            b"engine.block"
        } else {
            &self.name[..n]
        }
    }

    #[inline(never)]
    pub fn set_name(&mut self, name: &[u8]) {
        let mut i = 0usize;
        while i < EDIT_MAX_NAME {
            self.name[i] = 0;
            i += 1;
        }
        let n = name.len().min(EDIT_MAX_NAME);
        i = 0;
        while i < n {
            self.name[i] = name[i];
            i += 1;
        }
        self.name_len = n as u8;
    }

    #[inline(never)]
    pub fn scrub_zero(&mut self) {
        let mut r = 0usize;
        while r < EDIT_MAX_LINES {
            self.lines[r].len = 0;
            let mut c = 0usize;
            while c < EDIT_MAX_COLS {
                self.lines[r].buf[c] = 0;
                c += 1;
            }
            r += 1;
        }
        let mut i = 0usize;
        while i < EDIT_MAX_NAME {
            self.name[i] = 0;
            i += 1;
        }
        self.name_len = 0;
        self.line_count = 1;
        self.cur_line = 0;
        self.cur_col = 0;
        self.dirty = false;
        self.err_line = 0;
    }

    #[inline(never)]
    fn load_static_lines(&mut self, src_lines: &[&[u8]], name: &[u8], cur_line: usize) {
        self.scrub_zero();
        self.set_name(name);
        let mut r = 0usize;
        while r < src_lines.len() && r < EDIT_MAX_LINES {
            let src = src_lines[r];
            let n = src.len().min(EDIT_MAX_COLS);
            let mut c = 0usize;
            while c < n {
                self.lines[r].buf[c] = src[c];
                c += 1;
            }
            self.lines[r].len = n as u8;
            r += 1;
        }
        self.line_count = src_lines.len().min(EDIT_MAX_LINES);
        self.cur_line = cur_line.min(self.line_count.saturating_sub(1));
        self.cur_col = self.lines[self.cur_line].len as usize;
        self.dirty = false;
        self.err_line = 0;
    }

    pub fn reset_default(&mut self) {
        self.load_static_lines(&DEFAULT_ENGINE_SOURCE, b"engine.block", 3);
    }

    pub fn new_template(&mut self, name: &[u8]) {
        self.load_static_lines(&NEW_TEMPLATE_SOURCE, name, 2);
        self.dirty = true;
    }

    fn clamp_cursor(&mut self) {
        if self.line_count == 0 {
            self.line_count = 1;
        }
        if self.cur_line >= self.line_count {
            self.cur_line = self.line_count - 1;
        }
        let len = (self.lines[self.cur_line].len as usize).min(EDIT_MAX_COLS);
        if self.cur_col > len {
            self.cur_col = len;
        }
    }

    pub fn move_up(&mut self) {
        if self.cur_line > 0 {
            self.cur_line -= 1;
        }
        self.clamp_cursor();
    }

    pub fn move_down(&mut self) {
        if self.cur_line + 1 < self.line_count {
            self.cur_line += 1;
        }
        self.clamp_cursor();
    }

    pub fn move_left(&mut self) {
        if self.cur_col > 0 {
            self.cur_col -= 1;
        } else if self.cur_line > 0 {
            self.cur_line -= 1;
            self.cur_col = (self.lines[self.cur_line].len as usize).min(EDIT_MAX_COLS);
        }
    }

    pub fn move_right(&mut self) {
        let len = (self.lines[self.cur_line].len as usize).min(EDIT_MAX_COLS);
        if self.cur_col < len {
            self.cur_col += 1;
        } else if self.cur_line + 1 < self.line_count {
            self.cur_line += 1;
            self.cur_col = 0;
        }
    }

    pub fn move_home(&mut self) {
        self.cur_col = 0;
    }

    pub fn move_end(&mut self) {
        self.cur_col = (self.lines[self.cur_line].len as usize).min(EDIT_MAX_COLS);
    }

    #[inline(never)]
    pub fn insert_char(&mut self, ch: u8) {
        if ch < 0x20 || ch > 0x7E {
            return;
        }
        self.clamp_cursor();
        let line = &mut self.lines[self.cur_line];
        let len = (line.len as usize).min(EDIT_MAX_COLS);
        if len >= EDIT_MAX_COLS {
            return;
        }
        let mut i = len;
        while i > self.cur_col {
            line.buf[i] = line.buf[i - 1];
            i -= 1;
        }
        line.buf[self.cur_col] = ch;
        line.len = (len + 1) as u8;
        self.cur_col += 1;
        self.dirty = true;
        self.err_line = 0;
    }

    #[inline(never)]
    pub fn backspace(&mut self) {
        self.clamp_cursor();
        if self.cur_col > 0 {
            let line = &mut self.lines[self.cur_line];
            let len = (line.len as usize).min(EDIT_MAX_COLS);
            let mut i = self.cur_col - 1;
            while i + 1 < len {
                line.buf[i] = line.buf[i + 1];
                i += 1;
            }
            if len > 0 {
                line.buf[len - 1] = 0;
                line.len = (len - 1) as u8;
            }
            self.cur_col -= 1;
            self.dirty = true;
            self.err_line = 0;
        } else if self.cur_line > 0 {
            // Merge current line onto end of previous line if it fits.
            let prev_idx = self.cur_line - 1;
            let prev_len = (self.lines[prev_idx].len as usize).min(EDIT_MAX_COLS);
            let cur_len = (self.lines[self.cur_line].len as usize).min(EDIT_MAX_COLS);
            if prev_len + cur_len <= EDIT_MAX_COLS {
                let mut k = 0usize;
                while k < cur_len {
                    self.lines[prev_idx].buf[prev_len + k] = self.lines[self.cur_line].buf[k];
                    k += 1;
                }
                self.lines[prev_idx].len = (prev_len + cur_len) as u8;
                let mut r = self.cur_line;
                while r + 1 < self.line_count {
                    self.lines[r] = self.lines[r + 1];
                    r += 1;
                }
                if self.line_count > 1 {
                    let last = self.line_count - 1;
                    self.lines[last] = EditLine::empty();
                    self.line_count -= 1;
                }
                self.cur_line = prev_idx;
                self.cur_col = prev_len;
                self.dirty = true;
                self.err_line = 0;
            }
        }
    }

    #[inline(never)]
    pub fn delete_char(&mut self) {
        self.clamp_cursor();
        let len = (self.lines[self.cur_line].len as usize).min(EDIT_MAX_COLS);
        if self.cur_col < len {
            let line = &mut self.lines[self.cur_line];
            let mut i = self.cur_col;
            while i + 1 < len {
                line.buf[i] = line.buf[i + 1];
                i += 1;
            }
            line.buf[len - 1] = 0;
            line.len = (len - 1) as u8;
            self.dirty = true;
            self.err_line = 0;
        } else if self.cur_line + 1 < self.line_count {
            let next_idx = self.cur_line + 1;
            let next_len = (self.lines[next_idx].len as usize).min(EDIT_MAX_COLS);
            if len + next_len <= EDIT_MAX_COLS {
                let mut k = 0usize;
                while k < next_len {
                    self.lines[self.cur_line].buf[len + k] = self.lines[next_idx].buf[k];
                    k += 1;
                }
                self.lines[self.cur_line].len = (len + next_len) as u8;
                let mut r = next_idx;
                while r + 1 < self.line_count {
                    self.lines[r] = self.lines[r + 1];
                    r += 1;
                }
                let last = self.line_count - 1;
                self.lines[last] = EditLine::empty();
                self.line_count -= 1;
                self.dirty = true;
                self.err_line = 0;
            }
        }
    }

    #[inline(never)]
    pub fn newline(&mut self) {
        self.clamp_cursor();
        if self.line_count >= EDIT_MAX_LINES {
            return;
        }
        let mut r = self.line_count;
        while r > self.cur_line + 1 {
            self.lines[r] = self.lines[r - 1];
            r -= 1;
        }
        let new_idx = self.cur_line + 1;
        self.lines[new_idx] = EditLine::empty();
        let old_len = (self.lines[self.cur_line].len as usize).min(EDIT_MAX_COLS);
        let tail_len = old_len.saturating_sub(self.cur_col);
        let mut k = 0usize;
        while k < tail_len {
            self.lines[new_idx].buf[k] = self.lines[self.cur_line].buf[self.cur_col + k];
            self.lines[self.cur_line].buf[self.cur_col + k] = 0;
            k += 1;
        }
        self.lines[self.cur_line].len = self.cur_col as u8;
        self.lines[new_idx].len = tail_len as u8;
        self.line_count += 1;
        self.cur_line = new_idx;
        self.cur_col = 0;
        self.dirty = true;
        self.err_line = 0;
    }
}
