//! Polled kernel console. All bulk storage lives in the two protected slabs.
#![forbid(unsafe_code)]
use crate::console_font::{CELL_H, CELL_W, CFNT_12X26_HEADER, CFNT_12X26_PAYLOAD, HUD_H};
use cfnt_cov::{blend_ch, draw_row_band, fill_ramp, pack_rgb, ValidatedCovHeader};
use kernel_hal::{
    cpu::{log_dec, log_str, pause_spin, rdtsc_serialized, read_smi_count, store_fence},
    paging::kstack_high_water,
    types::{ConsoleMemory, KernelRuntime},
};
use term_dirty::{put_run_marked, resize_marked};
use term_grid::{Cell, BLANK};

const ASCII: &str = r##" !"#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\]^_`abcdefghijklmnopqrstuvwxyz{|}~"##;
// Pre-2021 neutral charcoal palette (Gruvbox / Linux TTY / OpenBSD lineage).
// Zero cold blue-navy, zero electric cyan, zero neon accents.
const BG: u32 = 0x181818;
const WHITE: u32 = 0xCCCAC2;
const PROMPT: u32 = 0x8F8D86;
const DIM: u32 = 0x7A7872;
const GOLD: u32 = 0xC9A255;
const SUBTLE: u32 = 0xA8A69E;
const OK_COL: u32 = 0x88A878;
const ERR_COL: u32 = 0xC45D54;

// Optional Daylight Paper console palette (xterm / Plan 9 Acme lineage).
const PAPER_BG: u32 = 0xF3F1EB;
const PAPER_INK: u32 = 0x1C1C1A;
const PAPER_PROMPT: u32 = 0x6E6C66;
const PAPER_DIM: u32 = 0x76746E;
const PAPER_WARN: u32 = 0x8A5A10;
const PAPER_SUBTLE: u32 = 0x4A4842;
const PAPER_OK: u32 = 0x2F6332;
const PAPER_ERR: u32 = 0x9E2F26;

/// Polarity-aware dark-mode coverage curve (~1.48 effective gamma via Verus `blend_ch`)
/// to prevent bright-on-dark optical stem bloat and halos on matte IPS / OLED displays.
#[inline(always)]
pub(crate) fn dark_cov(cov: u8) -> u8 {
    let c = cov as u32;
    ((c * (105 + (150 * c) / 255)) / 255) as u8
}

#[inline(never)]
pub(crate) fn fill_ramp_dark(bg: u32, fg: u32, fmt: u32, out: &mut [u32; 256]) {
    let br = ((bg >> 16) & 255) as u8;
    let bgc = ((bg >> 8) & 255) as u8;
    let bb = (bg & 255) as u8;
    let fr = ((fg >> 16) & 255) as u8;
    let fgc = ((fg >> 8) & 255) as u8;
    let fb = (fg & 255) as u8;
    let mut i = 0usize;
    while i < 256 {
        let c = dark_cov(i as u8);
        let r = blend_ch(br, fr, c);
        let g = blend_ch(bgc, fgc, c);
        let b = blend_ch(bb, fb, c);
        out[i] = pack_rgb(r, g, b, fmt);
        i += 1;
    }
}
fn stamp() -> u64 {
    rdtsc_serialized().raw()
}
fn us(t: u64, hz: u64) -> u64 {
    t.saturating_mul(1_000_000) / hz.max(1)
}
fn field(label: &str, n: u64) {
    log_str(label);
    log_dec(n);
}
fn color(c: u32, fmt: u32) -> u32 {
    pack_rgb(((c >> 16) & 255) as u8, ((c >> 8) & 255) as u8, (c & 255) as u8, fmt)
}
#[inline(never)]
fn init_ramps(m: &mut ConsoleMemory, fmt: u32, light: bool) {
    if light {
        let body_pairs: [(u32, u32); 8] = [
            (PAPER_BG, PAPER_INK),    // 0: TEXT
            (PAPER_BG, PAPER_PROMPT), // 1: PROMPT / QUIET ACCENT
            (PAPER_BG, PAPER_DIM),    // 2: MUTED
            (PAPER_BG, PAPER_WARN),   // 3: WARN
            (PAPER_BG, PAPER_SUBTLE), // 4: SUBTLE
            (PAPER_INK, PAPER_BG),    // 5: CURSOR (inverted ink block)
            (PAPER_BG, PAPER_OK),     // 6: OK
            (PAPER_BG, PAPER_ERR),    // 7: ERR
        ];
        for (i, &(bg, fg)) in body_pairs.iter().enumerate() {
            if i == 5 {
                fill_ramp_dark(bg, fg, fmt, &mut m.body_ramps[i]);
            } else {
                fill_ramp(bg, fg, fmt, &mut m.body_ramps[i]);
            }
        }
    } else {
        let body_pairs: [(u32, u32); 8] = [
            (BG, WHITE),    // 0: TEXT
            (BG, PROMPT),   // 1: PROMPT / QUIET ACCENT
            (BG, DIM),      // 2: MUTED
            (BG, GOLD),     // 3: WARN
            (BG, SUBTLE),   // 4: SUBTLE
            (WHITE, BG),    // 5: CURSOR (inverted calm light block)
            (BG, OK_COL),   // 6: OK
            (BG, ERR_COL),  // 7: ERR
        ];
        for (i, &(bg, fg)) in body_pairs.iter().enumerate() {
            if i == 5 {
                fill_ramp(bg, fg, fmt, &mut m.body_ramps[i]);
            } else {
                fill_ramp_dark(bg, fg, fmt, &mut m.body_ramps[i]);
            }
        }
    }
}

struct Text<'a>(&'a mut [u8], usize);
impl Text<'_> {
    fn byte(&mut self, c: u8) {
        if self.1 < self.0.len() {
            self.0[self.1] = c;
            self.1 += 1;
        }
    }
    fn add(&mut self, s: &str) {
        for c in s.bytes() {
            self.byte(c);
        }
    }
    fn dec(&mut self, v: u64) {
        let mut div = 1u64;
        while v / div >= 10 {
            div *= 10;
        }
        while div > 0 {
            self.byte(b'0' + (v / div % 10) as u8);
            div /= 10;
        }
    }
    fn hex_byte(&mut self, value: u8) {
        let digits = b"0123456789ABCDEF";
        self.add("0x");
        self.byte(digits[(value >> 4) as usize]);
        self.byte(digits[(value & 15) as usize]);
    }
    fn val(&mut self, label: &str, v: u64) {
        self.add(label);
        self.dec(v);
    }
}

#[derive(PartialEq, Eq, Copy, Clone)]
enum Mode {
    Shell,
    Normal,
    Insert,
    Colon,
    Quit,
}
struct Console<'a> {
    mode: Mode,
    font: ValidatedCovHeader,
    m: &'a mut ConsoleMemory,
    live: &'a mut [Cell],
    committed: &'a mut [Cell],
    w: u16,
    h: u16,
    row: u16,
    col: u16,
    hz: u64,
    hv: bool,
    stack: u64,
    key: u64,
    blit: u64,
    smi: u64,
    frames: u64,
    samples: usize,
    fence: u64,
    light: bool,
}

fn decimal(bytes: &[u8], max: u32) -> Option<u32> {
    let mut n = 0;
    for &b in bytes {
        if !b.is_ascii_digit() {
            return None;
        }
        n = n * 10 + (b - 48) as u32;
        if n > max {
            return None;
        }
    }
    (n > 0).then_some(n)
}
impl Console<'_> {
    fn put(&mut self, r: u16, c: u16, b: u8, ink: u16, repeat: u32) {
        put_run_marked(
            &mut self.m.meta,
            &mut self.m.tracker,
            self.live,
            r,
            c,
            Cell {
                glyph: b as u32,
                hl_id: ink,
                flags: 0,
            },
            repeat,
        );
    }
    fn at(&mut self, r: u16, c: u16, s: &str, ink: u16) {
        for (i, b) in s
            .bytes()
            .take(self.w.saturating_sub(c) as usize)
            .enumerate()
        {
            self.put(r, c + i as u16, b, ink, 1);
        }
    }
    fn bg_rgb(&self) -> u32 {
        if self.light { PAPER_BG } else { BG }
    }
    fn header(&mut self) {
        self.at(1, 2, "CreateOS", 0);
    }
    fn start(&mut self) {
        self.header();
        self.at(3, 2, "Type 'help' for commands, or 'studio' for the workspace.", 0);
        self.at(
            5,
            2,
            "help   studio   light   dark   apps   load <name>   edit   compile   run   reboot",
            2,
        );
        self.row = 7;
        self.prompt();
    }
    fn prompt(&mut self) {
        self.at(self.row, 2, "createos$ ", 1);
        self.col = 12;
        self.put(self.row, self.col, b' ', 5, 1);
    }
    fn hud(&mut self, rt: &KernelRuntime, _dirty: u32) {
        if self.frames != 0 {
            return;
        }
        let g = rt.info().gop;
        let w = g.h_res as usize;
        let f = g.pixel_format;
        let bg = self.bg_rgb();
        let band = self.m.band.get_mut(..HUD_H * w).unwrap();
        band.fill(color(bg, f));
        rt.blit_band(band, 0, HUD_H as u32);
    }
    #[inline(never)]
    fn present(&mut self, rt: &KernelRuntime) {
        let g = rt.info().gop;
        let w = g.h_res as usize;
        let f = g.pixel_format;
        let m = &mut *self.m;
        m.tracker
            .pack_dirty(self.live, self.committed, &mut m.spans);
        let stats = m.sync.plan_frame(&m.meta, &m.spans, &mut m.plan);
        if !stats.ok {
            return;
        }
        if self.frames == 0 {
            let mut y = HUD_H as u32 + CELL_H as u32 * self.h as u32;
            if y < g.v_res {
                m.band.fill(color(if self.light { PAPER_BG } else { BG }, f));
            }
            while y < g.v_res {
                let end = (y + HUD_H as u32).min(g.v_res);
                rt.blit_band(&m.band, y, end);
                y = end;
            }
        }
        let mut ticks = 0u64;
        // The top margin shares the scratch band, so start each frame with a full
        // clear. Between emitted rows only the rendered prefix can have ink.
        let mut clear = w;
        let bg = color(if self.light { PAPER_BG } else { BG }, f);
        let cols = (self.w as usize).min(512);
        for r in 0..self.h {
            let p = m.meta.phys_row(r) as usize;
            #[cfg(not(plant_console_scroll_stale))]
            let span = m.plan[r as usize];
            #[cfg(plant_console_scroll_stale)]
            let span = m.spans[p];
            if span.start >= span.end {
                continue;
            }
            let band = m.band.get_mut(..CELL_H * w).unwrap();
            if clear == w {
                band.fill(bg);
            } else if clear != 0 {
                for y in 0..CELL_H {
                    band[y * w..y * w + clear].fill(bg);
                }
            }
            clear = 0;
            // Pack cell bytes and roles for one verified CFNT-COV8 row pass.
            for c in 0..cols {
                let cell = self.committed[p * 512 + c];
                let v = cell.glyph as u8;
                let role = if cell.hl_id < 8 { cell.hl_id as u8 } else { 0u8 };
                m.row_cells[c] = v;
                m.row_roles[c] = role;
                if !(v == 32 && role == 0) {
                    clear = (c + 1) * CELL_W;
                }
            }
            let _ = draw_row_band(
                &self.font,
                &CFNT_12X26_PAYLOAD,
                &m.row_cells[..cols],
                &m.row_roles[..cols],
                &m.body_ramps,
                true,
                band,
                w,
                cols,
                0,
                0,
            );
            let Some((a, b)) = m.sync.row_band_range(r, (g.fb_size / 4) as usize) else {
                return;
            };
            let t = stamp();
            rt.blit_band(
                band,
                (a / (g.ppsl as usize).max(1)) as u32,
                (b / (g.ppsl as usize).max(1)) as u32,
            );
            ticks += stamp().wrapping_sub(t);
        }
        let t = stamp();
        self.hud(rt, stats.dirty_rows);
        store_fence();
        let done = stamp();
        self.fence = done;
        self.blit = us(ticks + done.wrapping_sub(t), self.hz);
        self.frames += 1;
    }

    #[inline(never)]
    fn boot_result(
        &mut self,
        mut stage: usize,
        start: u64,
        free: usize,
        before: usize,
        after: usize,
    ) {
        let c = &mut self.m.cc;
        if before != after
            || before != self.m.after
            || free != live::free()
            || self.m.after + 2 != self.m.before
        {
            stage = 9;
        }
        c.state[BOOT] = stage as u64;
        c.state[LOADED] = 0;
        c.state[DIRTY] = 1;
        c.state[ERROR] = 0;
        c.state[live::COUNT] = 0;
        c.state[LINES] = 1;
        self.m.lengths.fill(0);
        self.stack = self.stack.max(kstack_high_water());
        let elapsed = us(stamp().wrapping_sub(start), self.hz);
        if stage == 0 {
            field("STEP14_SELFHOST: PASS compile_us=", c.state[BOOT + 1]);
            field(" run_us=", c.state[BOOT + 2]);
            field(" chunks=1 scalar=", c.state[BOOT + 3]);
            log_str(" sha_match=1 neg=OK");
        } else {
            log_str("STEP14_SELFHOST: FAIL stage=");
            log_str(BOOT_ERRORS[stage]);
        }
        field(" kstack=", self.stack);
        field(" pool_free=", after as u64);
        field(" pool_before=", before as u64);
        field(" v1l_free_before=", free as u64);
        field(" v1l_free_after=", live::free() as u64);
        field(" total_us=", elapsed);
        log_str("\n");
    }
    fn receipt(&mut self) {
        let s = &self.m.cc.state;
        let (stage, compile, run, scalar) =
            (s[BOOT] as usize, s[BOOT + 1], s[BOOT + 2], s[BOOT + 3]);
        let mut t = self.line();
        t.add("Self-test: ");
        if stage == 0 {
            t.val("pass   compile ", compile);
            t.val(" us   run ", run);
            t.val(" us   result ", scalar);
        } else {
            t.add("fail (");
            t.add(BOOT_ERRORS[stage]);
            t.add(")");
        }
        self.paint_line(8, if stage == 0 { 6 } else { 7 });
    }
    fn ensure_visible(&mut self) -> bool {
        let top = self.m.cc.state[TOP] as u16;
        let next = top.min(self.row).max(self.row.saturating_sub(self.h - 4));
        if top == next {
            return false;
        }
        self.m.cc.state[TOP] = next as u64;
        for y in next..next + self.h - 3 {
            self.draw_line(y);
        }
        true
    }
    fn draw_line(&mut self, y: u16) {
        let top = self.m.cc.state[TOP] as u16;
        if y < top || y >= top + self.h - 3 || y >= 128 {
            return;
        }
        let r = y - top + 2;
        let len = self.m.lengths[y as usize];
        let ink = if self.m.cc.state[ERROR] == y as u64 + 1 {
            3
        } else {
            2
        };
        self.put(r, 0, b' ', 0, self.w as u32);
        for (i, d) in [100, 10, 1].iter().enumerate() {
            self.put(r, 1 + i as u16, b'0' + (((y + 1) / d) % 10) as u8, ink, 1);
        }
        self.put(r, 5, b'|', ink, 1);
        let left = if self.row == y {
            self.col.saturating_sub(self.w - 8)
        } else {
            0
        };
        for x in left..len.min(self.w - 7 + left) {
            self.put(
                r,
                7 + x - left,
                self.m.lines[y as usize][x as usize],
                if ink == 3 { 3 } else { 0 },
                1,
            );
        }
        if self.row == y {
            let b = if self.col < len {
                self.m.lines[y as usize][self.col as usize]
            } else {
                b' '
            };
            self.put(r, 7 + self.col - left, b, 5, 1);
        }
    }
    fn status(&mut self) {
        self.put(0, 0, b' ', 0, self.w as u32);
        let label = match self.mode {
            Mode::Insert => "INSERT",
            Mode::Colon => ":",
            Mode::Quit => ":q",
            _ => "NORMAL",
        };
        self.at(0, 2, "SCRATCH   /", 2);
        self.at(0, 16, label, 1);
    }
    #[inline(never)]
    fn open_editor(&mut self) {
        self.mode = Mode::Normal;
        self.row = self.m.cc.state[ERROR].saturating_sub(1).min(127) as u16;
        self.m.cc.state[TOP] = self.row.saturating_sub(self.h - 4) as u64;
        self.col = 0;
        term_dirty::clear_marked(&mut self.m.meta, &mut self.m.tracker, self.live);
        self.status();
        for i in 0..self.h - 3 {
            self.draw_line(i + self.m.cc.state[TOP] as u16);
        }
        self.at(
            self.h - 1,
            2,
            "i  insert    Esc  normal    x  delete    :q  close",
            2,
        );
    }
    #[inline(never)]
    fn close_editor(&mut self, rt: &KernelRuntime) {
        self.mode = Mode::Shell;
        term_dirty::clear_marked(&mut self.m.meta, &mut self.m.tracker, self.live);
        self.start();
        self.at(self.row, 12, "info", 0);
        self.info(rt);
        self.down();
        self.msg("SESSION   /   LATEST COMMANDS", 4);
        for i in 0..self.m.history_len {
            self.down();
            self.at(self.row, 2, "+", 1);
            for j in 0..(self.w as usize - 6).min(self.m.history[i].len()) {
                let b = self.m.history[i][j];
                if b == 0 {
                    break;
                }
                self.put(
                    self.row,
                    6 + j as u16,
                    b,
                    if b.is_ascii_digit() { 3 } else { 0 },
                    1,
                );
            }
        }
        self.down();
        self.msg("EDITOR   /   SCRATCH SAVED IN MEMORY", 4);
        self.down();
        self.at(self.row, 2, "01   |", 2);
        for j in 0..self.m.lengths[0].min(self.w - 10) {
            self.put(self.row, j + 10, self.m.lines[0][j as usize], 1, 1);
        }
        self.down();
        self.down();
        self.prompt();
    }
    fn remember(&mut self) {
        if self.m.history_len == 8 {
            for j in 0..7 {
                self.m.history[j] = self.m.history[j + 1];
            }
            self.m.history_len -= 1;
        }
        for i in 0..128 {
            self.m.history[self.m.history_len][i] = self.m.hud[i + 2];
        }
        self.m.history_len += 1;
    }
    fn erase(&mut self) {
        let y = self.row as usize;
        let n = self.m.lengths[y] as usize;
        if (self.col as usize) < n {
            for i in self.col as usize..n - 1 {
                self.m.lines[y][i] = self.m.lines[y][i + 1];
            }
            self.m.lengths[y] -= 1;
            self.dirty();
        }
    }
    #[inline(never)]
    fn edit_key(&mut self, rt: &KernelRuntime, e: kbd_ps2::KeyEvent) {
        let (old, mode) = (self.row, self.mode);
        let y = old as usize;
        let x = self.col as usize;
        let n = self.m.lengths[y] as usize;
        let cap = 192;
        let last = 127;
        // A split or join shifts the occupied suffix by one row. Include
        // the row being vacated, but keep the unchanged blank tail clean.
        let mut tail = last;
        if e.ascii == 13 || (e.ascii == 8 && x == 0) {
            while tail > y && self.m.lengths[tail] == 0 {
                tail -= 1;
            }
        }
        let mut reflow_end = None;
        if e.ascii == 27 {
            self.mode = Mode::Normal;
        } else if self.mode == Mode::Insert && (!e.extended || e.ascii != 0) {
            match e.ascii {
                b @ 32..=126 if n < cap => {
                    for i in (x..n).rev() {
                        self.m.lines[y][i + 1] = self.m.lines[y][i];
                    }
                    self.m.lines[y][x] = b;
                    self.m.lengths[y] += 1;
                    self.dirty();
                    self.m.cc.state[LINES] = self.m.cc.state[LINES].max(y as u64 + 1);
                    self.col += 1;
                }
                8 if x > 0 => {
                    self.col -= 1;
                    self.erase();
                }
                8 if y > 0 && n + self.m.lengths[y - 1] as usize <= cap => {
                    let at = self.m.lengths[y - 1];
                    for j in 0..n {
                        self.m.lines[y - 1][at as usize + j] = self.m.lines[y][j];
                    }
                    self.m.lengths[y - 1] += n as u16;
                    for j in y..tail {
                        self.m.lines[j] = self.m.lines[j + 1];
                        self.m.lengths[j] = self.m.lengths[j + 1];
                    }
                    self.m.lengths[tail] = 0;
                    self.dirty();
                    self.m.cc.state[LINES] = self.m.cc.state[LINES].saturating_sub(1).max(y as u64);
                    self.row -= 1;
                    self.col = at;
                    reflow_end = Some(tail);
                }
                13 if y < last && self.m.cc.state[LINES] < 128 => {
                    self.dirty();
                    self.m.cc.state[LINES] = (self.m.cc.state[LINES] + 1).max(y as u64 + 2);
                    for j in (y + 1..=tail).rev() {
                        self.m.lines[j + 1] = self.m.lines[j];
                        self.m.lengths[j + 1] = self.m.lengths[j];
                    }
                    for j in x..n {
                        self.m.lines[y + 1][j - x] = self.m.lines[y][j];
                    }
                    self.m.lengths[y + 1] = (n - x) as u16;
                    self.m.lengths[y] = self.col;
                    self.row += 1;
                    self.col = 0;
                    reflow_end = Some(tail + 1);
                }
                _ => {}
            }
        } else if self.mode == Mode::Colon && e.ascii == b'q' {
            self.mode = Mode::Quit;
        } else if self.mode == Mode::Quit && e.ascii == 13 {
            self.close_editor(rt);
            return;
        } else {
            if self.mode != Mode::Insert {
                self.mode = Mode::Normal;
            }
            let arrow = if e.extended { e.code } else { 0 };
            match (e.ascii, arrow) {
                (b'h', _) | (_, kbd_ps2::LEFT) => self.col = self.col.saturating_sub(1),
                (b'l', _) | (_, kbd_ps2::RIGHT) => self.col += 1,
                (b'k', _) | (_, kbd_ps2::UP) => self.row = self.row.saturating_sub(1),
                (b'j', _) | (_, kbd_ps2::DOWN) => self.row = (self.row + 1).min(last as u16),
                (b'0', _) | (_, kbd_ps2::HOME) => self.col = 0,
                (b'$', _) | (_, kbd_ps2::END) => self.col = n as u16,
                (b'i', _) => self.mode = Mode::Insert,
                (b'x', _) => self.erase(),
                (b':', _) => self.mode = Mode::Colon,
                _ => {}
            }
        }
        self.col = self.col.min(self.m.lengths[self.row as usize]);
        if self.mode != mode {
            self.status();
        }
        if self.ensure_visible() {
            return;
        }
        if let Some(end) = reflow_end {
            for i in old.min(self.row)..=end as u16 {
                self.draw_line(i);
            }
        } else {
            if old != self.row {
                self.draw_line(old);
            }
            self.draw_line(self.row);
        }
    }

    fn down(&mut self) {
        if self.row + 1 < self.h {
            self.row += 1;
        } else {
            self.rotate();
        }
    }
    fn rotate(&mut self) -> u32 {
        let m = &mut *self.m;
        let (_, stats, _) = term_dirty::scroll_marked(
            &mut m.meta,
            &mut m.tracker,
            self.live,
            0,
            self.h,
            0,
            self.w,
            1,
        );
        put_run_marked(
            &mut m.meta,
            &mut m.tracker,
            self.live,
            self.h - 1,
            0,
            BLANK,
            self.w as u32,
        );
        self.row = self.h - 1;
        stats.cells
    }
    fn emit(&mut self, ink: u16) {
        self.down();
        self.paint_line(self.row, ink);
    }
    fn paint_line(&mut self, row: u16, ink: u16) {
        for i in 2..self.w as usize {
            let b = self.m.hud[i];
            if b == 0 {
                break;
            }
            self.put(row, i as u16, b, ink, 1);
        }
    }
    fn msg(&mut self, s: &str, ink: u16) {
        self.down();
        self.at(self.row, 2, s, ink);
    }
    fn line(&mut self) -> Text<'_> {
        self.m.hud.fill(0);
        Text(&mut self.m.hud, 2)
    }
    fn quantiles(&mut self) -> (u64, u64, u64) {
        let n = self.samples.min(256);
        if n == 0 {
            return (0, 0, 0);
        }
        let t = &mut self.m.sorted;
        for i in 0..n {
            let v = self.m.samples[i];
            let mut j = i;
            while j > 0 && t[j - 1] > v {
                t[j] = t[j - 1];
                j -= 1;
            }
            t[j] = v;
        }
        (t[(n - 1) / 2], t[(95 * n - 1) / 100], t[n - 1])
    }
    #[inline(never)]
    fn info(&mut self, rt: &KernelRuntime) {
        let (p50, p95, max) = self.quantiles();
        let k = &self.m.keys;
        let mode = k.mode();
        let (before, after) = (self.m.before as u64, self.m.after as u64);
        let (keys, mods, bus, aux, err, dropped) = (
            k.key_makes,
            k.mod_makes,
            k.bus_ff,
            k.aux_discarded,
            k.err_discarded,
            k.ring_dropped,
        );
        let (hz, w, h) = (self.hz, self.w as u64, self.h as u64);
        let mut t = self.line();
        t.val("TSC ", hz);
        t.val(" Hz   GRID ", w);
        t.val(" x ", h);
        t.add("   KBD ");
        t.add(mode);
        t.val("   hugepool_free ", before);
        t.val(" -> ", after);
        self.emit(0);
        let mut t = self.line();
        t.val("keys ", keys);
        t.val("   modifiers ", mods);
        t.val("   bus_ff ", bus);
        t.val("   aux ", aux);
        t.val("   errors ", err);
        t.val("   dropped ", dropped);
        self.emit(2);
        let mut t = self.line();
        t.val("key_to_fb_us   p50 ", p50);
        t.val("   p95 ", p95);
        t.val("   max ", max);
        t.val("   vtd_ro ", rt.vtd_report().vtd_ro_pages as u64);
        self.emit(1);
        log_str("INFO mode=");
        log_str(mode);
        field(" hugepool_free_before=", before);
        field(" hugepool_free_after=", after);
        field(" tsc_hz=", hz);
        field(" cols=", w);
        field(" rows=", h);
        field(" key_makes=", keys);
        field(" released=", self.m.keys.released);
        field(" mod_makes=", mods);
        field(" bus_ff=", bus);
        field(" aux_discarded=", aux);
        field(" err_discarded=", err);
        field(" ring_dropped=", dropped);
        field(" key_to_fb_us_p50=", p50);
        field(" p95=", p95);
        field(" max=", max);
        log_str("\n");
    }
    #[inline(never)]
    fn telemetry(&mut self, rt: &KernelRuntime) {
        self.info(rt);
        let media = rt.media_report();
        if media.identified {
            let mut t = self.line();
            t.val("NVMe   unsafe_shdn ", media.unsafe_shdn);
            t.val("   pwr_cyc ", media.pwr_cyc);
            t.val("   shutdown_ok ", media.shutdown_ok as u64);
            self.emit(3);
        } else {
            self.msg("NVMe   no controller identified", 2);
        }
        let (peak, smis) = (self.stack, self.m.keys.smi_delta);
        let mut t = self.line();
        t.val("Stack peak ", peak);
        t.val(" B   SMI over 1000 reads ", smis);
        self.emit(2);
    }
    #[inline(never)]
    fn soldiers(&mut self, rt: &mut KernelRuntime) {
        // This call repaints the watermark. Retain the peak from before it.
        self.stack = self.stack.max(kstack_high_water());
        let ticks = rt.timer_report().beat_ticks;
        let (work, total, hwm, digest) = crate::beat_v1l::run_step12_soldiers_10k(rt, ticks);
        self.stack = self.stack.max(hwm);
        let mut t = self.line();
        t.val("10,000 soldiers   work ", work);
        t.val(" us   total ", total);
        t.val(" us   stack ", hwm);
        t.add(" B   digest 0x");
        for s in [12, 8, 4, 0] {
            t.byte(b"0123456789abcdef"[((digest >> s) & 15) as usize]);
        }
        self.remember();
        self.emit(3);
        log_str("SOLDIERS10K cached=0 digest16=");
        kernel_hal::cpu::log_hex(digest as u64);
        field(" work_us=", work);
        field(" total_us=", total);
        field(" kstack=", hwm);
        log_str("\n");
    }
    #[inline(never)]
    fn scroll(&mut self, rt: &KernelRuntime, n: u32) {
        let t = stamp();
        let first = self.frames;
        let mut copies = 0u64;
        for i in 1..=n {
            copies += self.rotate() as u64;
            if i == n {
                self.prompt();
                if self.w >= 80 {
                    let mut t = self.line();
                    t.val("SCROLL  ", n as u64);
                    t.add(" ROWS");
                    let len = t.1;
                    for j in 2..len {
                        self.put(self.row, self.w - 24 + j as u16, self.m.hud[j], 2, 1);
                    }
                }
            } else {
                let mut t = self.line();
                t.val("row ", i as u64);
                t.val(" / ", n as u64);
                let len = t.1;
                for j in 2..len {
                    self.put(self.row, j as u16, self.m.hud[j], 2, 1);
                }
                self.at(self.row, 20, "|", 2);
                self.at(self.row, 24, "scroll", 1);
            }
        }
        let grid = stamp().wrapping_sub(t);
        self.present(rt);
        let elapsed = stamp().wrapping_sub(t);
        let total = us(elapsed, self.hz);
        let mut t = self.line();
        t.val("Scroll   rows ", n as u64);
        t.val("   copies ", copies);
        t.val("   total ", total);
        t.add(" us");
        self.remember();
        field("SCROLL n=", n as u64);
        field(" copies=", copies);
        field(" presents=", self.frames - first);
        field(" grid_us=", us(grid, self.hz));
        field(" blit_us=", self.blit);
        field(" total_us=", us(elapsed, self.hz));
        log_str("\n");
    }
    #[inline(never)]
    fn dispatch(&mut self, rt: &mut KernelRuntime) -> Action {
        let n = (self.col - 12) as usize;
        self.put(self.row, self.col, b' ', 0, 1);
        match &self.m.command[..n] {
            b"reboot" => return Action::Reboot,
            b"edit" => {
                self.open_editor();
                return Action::None;
            }
            b"info" => self.info(rt),
            b"scroll" => {
                self.scroll(rt, 200);
                return Action::None;
            }
            cmd if cmd.starts_with(b"scroll ") => {
                if let Some(n) = decimal(&cmd[7..], 9999) {
                    self.scroll(rt, n);
                    return Action::None;
                }
                self.msg("Usage: scroll [1..9999]", 3);
            }
            b"telemetry" | b"stats" => self.telemetry(rt),
            b"light" => {
                self.light = true;
                init_ramps(self.m, rt.info().gop.pixel_format, true);
                self.frames = 0;
                self.committed.fill(Cell { glyph: 0xFFFF, hl_id: 0, flags: 0 });
                self.m.tracker.mark_all();
                self.msg("Switched to light theme.", 2);
                self.down();
                self.prompt();
                self.present(rt);
                return Action::None;
            }
            b"dark" => {
                self.light = false;
                init_ramps(self.m, rt.info().gop.pixel_format, false);
                self.frames = 0;
                self.committed.fill(Cell { glyph: 0xFFFF, hl_id: 0, flags: 0 });
                self.m.tracker.mark_all();
                self.msg("Switched to dark theme.", 2);
                self.down();
                self.prompt();
                self.present(rt);
                return Action::None;
            }
            b"soldiers" => return Action::Soldiers,
            b"login" => return Action::Login,
            b"studio" | b"studio d1" => return Action::Studio(ui_view_proj::DeskId::D1Workstation, self.light),
            b"studio paper" | b"studio light" => return Action::Studio(ui_view_proj::DeskId::D1Workstation, true),
            b"studio d2" | b"d2" | b"3d" => return Action::Studio(ui_view_proj::DeskId::D2Studio3D, self.light),
            b"apps" => self.apps(),
            cmd if cmd.starts_with(b"load ") => {
                if let Some(id) = APPS.iter().position(|a| a.0.as_bytes() == &cmd[5..]) {
                    self.load(id, true);
                } else {
                    self.msg("Unknown template. Type apps.", 3);
                }
            }
            b"inspect" => self.inspect(),
            b"compile" => return Action::Compile,
            cmd if cmd == b"run"
                || cmd == b"live"
                || cmd.starts_with(b"run ")
                || cmd.starts_with(b"live ") =>
            {
                let live = cmd[0] == b'l';
                let count = cmd
                    .iter()
                    .position(|&b| b == 32)
                    .map_or(Some(1), |i| decimal(&cmd[i + 1..], 64));
                if let Some(n) = count {
                    return if live {
                        Action::Live(n as u8)
                    } else {
                        Action::Run(n as u8)
                    };
                }
                self.msg("Usage: run [1..64] or live [1..64]", 3);
            }
            b"help" => {
                self.msg(
                    "apps   load <name>   edit   compile   inspect   run [n]   live [n]",
                    0,
                );
                self.msg("studio [light|3d]   light   dark   info   stats   scroll [n]   soldiers   reboot", 0);
                self.msg(
                    "Editor: h j k l or arrows   i insert   Esc normal   x delete   :q Enter quit",
                    2,
                );
                self.msg("Reboot: Ctrl+Alt+F12 or Ctrl+Alt+Delete", 2);
            }
            b"" => {}
            _ => {
                self.msg("Unknown command. Type help.", 3);
                log_str("COMMAND_UNKNOWN\n");
            }
        }
        self.down();
        self.prompt();
        Action::None
    }
    #[inline(never)]
    fn input(&mut self, rt: &mut KernelRuntime, e: kbd_ps2::KeyEvent) -> Action {
        if self.mode != Mode::Shell {
            self.edit_key(rt, e);
            return Action::None;
        }
        match e.ascii {
            13 => return self.dispatch(rt),
            8 if self.col > 12 => {
                self.put(self.row, self.col, b' ', 0, 1);
                self.col -= 1;
            }
            b @ 32..=126 if self.col + 1 < self.w && ((self.col - 12) as usize) < self.m.command.len() => {
                self.m.command[(self.col - 12) as usize] = b;
                self.put(self.row, self.col, b, 0, 1);
                self.col += 1;
            }
            _ => {}
        }
        self.put(self.row, self.col, b' ', 5, 1);
        Action::None
    }
    #[inline(never)]
    fn after_command(&mut self, rt: &KernelRuntime, heavy: bool) {
        let p = &self.m.cc.state[PENDING..];
        let (t, smi, old, frames, ascii, code) = (p[0], p[1], p[2], p[3], p[4], p[5]);
        if heavy {
            self.down();
            self.prompt();
        }
        if heavy || frames == self.frames {
            self.present(rt);
        }
        self.key = us(self.fence.wrapping_sub(t), self.hz);
        self.smi = read_smi_count(self.hv).wrapping_sub(smi);
        if ascii != 13 || old == Mode::Insert as u64 {
            self.m.samples[self.samples % 256] = self.key;
            self.samples += 1;
        }
        if self.mode != Mode::Shell {
            log_str(match self.mode {
                Mode::Normal => "EDIT_NORMAL",
                Mode::Insert => "EDIT_INSERT",
                Mode::Colon => "EDIT_COLON",
                _ => "EDIT_QUIT",
            });
            field(" key=", code);
            field(" row=", self.row as u64);
            field(" col=", self.col as u64);
            field(" line0_len=", self.m.lengths[0] as u64);
            log_str("\n");
        } else if ascii == 13 {
            if old == Mode::Quit as u64 {
                log_str("EDIT_EXIT_OK line0=\"");
                for &b in self.m.lines[0].iter().take(self.m.lengths[0] as usize) {
                    if let Some(s) = ASCII.get(b as usize - 32..b as usize - 31) {
                        log_str(s);
                    }
                }
                log_str("\"\n");
            }
            log_str("STEP13_PROMPT\n");
        }
        self.stack = self.stack.max(kstack_high_water());
    }
    #[inline(never)]
    fn interact(&mut self, rt: &mut KernelRuntime) -> Action {
        let mut last = stamp();
        let idle = self.hz.saturating_mul(if self.hv { 30 } else { 300 });
        let period = (self.hz / 1_000_000) * kernel_hal::kbd::POLL_PERIOD_US;
        let mut target = last.saturating_add(period);
        let mut clock = boot_guards::MonotonicClock::new(last);
        loop {
            if self.m.keys.reboot {
                return Action::Reboot;
            }
            while let Some((e, t, smi)) = self.m.keys.pop() {
                self.m.cc.state[PENDING..PENDING + 6].copy_from_slice(&[
                    t,
                    smi,
                    self.mode as u64,
                    self.frames,
                    e.ascii as u64,
                    e.code as u64,
                ]);
                let act = self.input(rt, e);
                if act != Action::None {
                    return act;
                }
                self.after_command(rt, false);
            }
            let t = stamp();
            if t.wrapping_sub(last) >= idle {
                return Action::Idle;
            }
            if t < target {
                rt.wait_for_beat_target(&mut clock, target);
            }
            target = stamp().saturating_add(period);
            if self.m.keys.poll() {
                last = stamp();
            }
        }
    }
    // Standalone boot receipt. Keep the original byte distinct from the
    // requested write. A failed probe has no confirmed byte to display.
    #[inline(never)]
    fn boot_status(&mut self, rt: &KernelRuntime, restore: Option<&str>) {
        term_dirty::clear_marked(&mut self.m.meta, &mut self.m.tracker, self.live);
        self.header();
        self.stack = self.stack.max(kstack_high_water());
        let k = &self.m.keys;
        let (mode, orig, ccb) = (k.mode(), k.original(), k.config());
        self.smi = k.smi_delta;
        let (w, h, smi, stack) = (self.w, self.h, self.smi, self.stack);
        let (before, after) = (self.m.before, self.m.after);
        let mut t = self.line();
        t.add("Keyboard: ");
        t.add(mode);
        self.paint_line(3, 0);
        let mut t = self.line();
        if mode == "ready" {
            t.add("Controller: orig ");
            t.hex_byte(orig);
            t.add("   new ");
            t.hex_byte(ccb);
        } else {
            t.add("Controller: orig --   new --");
        }
        self.paint_line(4, 2);
        let mut t = self.line();
        t.val("SMI over 1000 reads: ", smi);
        self.paint_line(5, if smi == 0 { 2 } else { 3 });
        let mut t = self.line();
        t.val("Grid: ", w as u64);
        t.val(" x ", h as u64);
        t.val("   Pool: ", before as u64);
        t.val(" -> ", after as u64);
        self.paint_line(6, 2);
        let mut t = self.line();
        t.val("Kernel stack: ", stack);
        t.add(" B");
        self.paint_line(7, 2);
        self.receipt();
        if let Some(result) = restore {
            self.at(9, 2, "Keyboard restore: ", 0);
            self.at(9, 20, result, 0);
        } else if w >= 48 {
            self.at(9, 2, "Press any key for console (auto-exit in 10s)", 3);
        } else {
            self.at(9, 2, "Press any key (auto-exit in 10s)", 3);
        }
        self.present(rt);
    }

    #[inline(never)]
    fn arm(&mut self, rt: &mut KernelRuntime) -> ArmResult {
        let seconds = if self.hv { 1 } else { 10 };
        // On an unattended hypervisor boot leave the Step 12 GOP intact.
        if !self.hv {
            self.boot_status(rt, None);
        }
        let begin = stamp();
        let mut left = seconds;
        let period = (self.hz / 1_000_000) * kernel_hal::kbd::POLL_PERIOD_US;
        let mut next = begin;
        loop {
            let t = stamp();
            let elapsed = t.wrapping_sub(begin);
            if elapsed >= self.hz.saturating_mul(seconds) {
                field("STEP13_ARM_TIMEOUT us=", us(elapsed, self.hz));
                log_str("\n");
                return ArmResult::AutoExit;
            }
            if t < next {
                pause_spin();
                continue;
            }
            next = t.saturating_add(period);
            if self.m.keys.poll() || self.m.keys.reboot {
                break;
            }
            if !self.hv && elapsed >= self.hz * (seconds - left + 1) {
                left -= 1;
                let digit = if self.w >= 48 { 42 } else { 30 };
                self.put(9, digit, b' ', 3, 1);
                self.put(9, digit + 1, b'0' + left as u8, 3, 1);
                self.present(rt);
            }
        }
        if !self.hv {
            term_dirty::clear_marked(&mut self.m.meta, &mut self.m.tracker, self.live);
            self.start();
        }
        self.present(rt);
        if self.m.keys.reboot {
            ArmResult::Reboot
        } else {
            ArmResult::Interactive
        }
    }
}
#[inline(never)]
fn session(
    rt: &mut KernelRuntime,
    m: &mut ConsoleMemory,
    live: &mut [Cell],
    committed: &mut [Cell],
) -> bool {
    let (h, w) = (m.sync.rows(), m.sync.cols());
    if !resize_marked(&mut m.meta, &mut m.tracker, live, h, w) {
        return false;
    }
    let Some(font) = ValidatedCovHeader::parse_cov(&CFNT_12X26_HEADER) else {
        return false;
    };
    init_ramps(m, rt.info().gop.pixel_format, false);
    let hz = rt.timer_report().tsc_hz;
    let hv = rt.info().features.is_hypervisor;
    let mut con = Console {
        mode: Mode::Shell,
        font,
        m,
        live,
        committed,
        w,
        h,
        row: 0,
        col: 0,
        hz,
        hv,
        stack: kstack_high_water(),
        key: 0,
        blit: 0,
        smi: 0,
        frames: 0,
        samples: 0,
        fence: 0,
        light: false,
    };
    if hv {
        con.start();
    } else {
        con.header();
        con.at(3, 2, "Checking keyboard controller...", 0);
        con.present(rt);
    }
    con.m.keys.start(hz, hv);
    let begin = stamp();
    let pool_before = rt.protected_free();
    let free = live::reset(rt);
    let mut request = if con.load(1, false) {
        Action::Run(1)
    } else {
        Action::None
    };
    let mut boot = true;
    let reboot = loop {
        let mut stage = 0;
        match request {
            Action::Reboot => break true,
            Action::Idle => break false,
            Action::Soldiers => con.soldiers(rt),
            Action::Login => {
                if crate::login::run_login_session(rt, con.m, hz, hv, false) {
                    break true;
                }
                init_ramps(con.m, rt.info().gop.pixel_format, con.light);
                con.frames = 0;
                con.committed.fill(Cell { glyph: 0xFFFF, hl_id: 0, flags: 0 });
                term_dirty::clear_marked(&mut con.m.meta, &mut con.m.tracker, con.live);
                con.header();
                con.at(3, 2, "Returned from Step 18 login session.", 2);
                con.row = 5;
            }
            Action::Studio(desk, paper) => {
                match crate::studio::run_studio(rt, con.m, hz, hv, desk, paper) {
                    crate::studio::StudioSessionExit::Reboot => break true,
                    crate::studio::StudioSessionExit::Lock(_) => {
                        // Execute FULL R1-R6 barrier and enter locked session iteratively (no nesting!)
                        crate::login::run_lock_barrier_standalone(rt, con.m, hz);
                        if crate::login::run_login_session(rt, con.m, hz, hv, false) {
                            break true;
                        }
                    }
                    crate::studio::StudioSessionExit::Shell => {}
                }
                init_ramps(con.m, rt.info().gop.pixel_format, con.light);
                con.frames = 0;
                con.committed.fill(Cell { glyph: 0xFFFF, hl_id: 0, flags: 0 });
                term_dirty::clear_marked(&mut con.m.meta, &mut con.m.tracker, con.live);
                con.header();
                con.at(3, 2, "Returned to console.", 2);
                con.row = 5;
            }
            Action::Compile => {
                con.compile(true);
            }
            Action::Run(n) | Action::Live(n) => {
                if con.m.cc.state[DIRTY] != 0 && !con.compile(!boot) {
                    stage = con.m.cc.state[STAGE] as usize;
                } else if boot && (con.m.cc.state[live::COUNT] != 1 || !live::parity(&con.m.cc)) {
                    stage = 4;
                } else if con.m.cc.state[LOADED] == 6 {
                    con.msg("Use soldiers for the tiled 10,000-row run.", 3);
                } else {
                    let streaming = matches!(request, Action::Live(_));
                    con.m.cc.state[START] = stamp();
                    con.m.cc.state[BEFORE] = con.m.cc.state[live::ENTRIES];
                    let mut result = live::install(rt, &mut con.m.cc);
                    let mut report = RunReport::new();
                    let mut finished = 0;
                    if result.is_ok() {
                        for beat in 1..=n {
                            result = live::beat(rt, &mut con.m.cc, &mut report, beat);
                            if result.is_err() {
                                break;
                            }
                            finished = beat;
                            con.m.cc.state[TOTAL_US] =
                                us(stamp().wrapping_sub(con.m.cc.state[START]), hz);
                            if streaming {
                                con.result(beat, &report);
                                con.present(rt);
                                report.smi = 0;
                                con.m.cc.state[START] = stamp();
                            }
                            if !boot {
                                con.m.keys.poll();
                                let mut stop = con.m.keys.reboot;
                                while let Some((e, _, _)) = con.m.keys.pop() {
                                    stop |= matches!(e.ascii, 27 | b'q');
                                }
                                if stop {
                                    break;
                                }
                            }
                        }
                    }
                    if let Err(e) = live::detach(rt) {
                        result = Err(e);
                    }
                    con.m.cc.state[TOTAL_US] = us(stamp().wrapping_sub(con.m.cc.state[START]), hz);
                    if boot {
                        let s = &mut con.m.cc.state;
                        s[BOOT + 1] = s[COMPILE_US];
                        s[BOOT + 2] = s[TOTAL_US];
                        s[BOOT + 3] = report.scalar as u64;
                        stage = match result {
                            Err(RunErr::Install(_)) => 5,
                            Err(_) => 6,
                            Ok(()) if report.reference != "MATCH" => 7,
                            Ok(()) => 0,
                        };
                    } else if let Err(e) = result {
                        let entries = con.m.cc.state[live::ENTRIES] - con.m.cc.state[BEFORE];
                        con.run_error(e, &report, entries);
                    } else if !streaming {
                        con.result(finished, &report);
                    }
                }
            }
            Action::None => {
                stage = 1;
            }
        }
        if boot {
            if stage == 0 {
                let before = con.m.cc.state[live::INSTALLS];
                if let Some(i) = con.m.lines[0].iter().position(|&b| b == b';') {
                    con.m.lines[0][i] = b'@';
                    con.dirty();
                    if con.compile(false)
                        || con.m.cc.state[STAGE] != 1
                        || con.m.cc.state[live::INSTALLS] != before
                    {
                        stage = 8;
                    }
                } else {
                    stage = 8;
                }
            }
            con.boot_result(stage, begin, free, pool_before, rt.protected_free());
            boot = false;
            log_str("STEP13_CONSOLE_READY kbd=polled mode=");
            log_str(con.m.keys.mode());
            let c = con.m.keys.config() as u64;
            field(" ccb_irq1=", c & 1);
            field(" ccb_irq12=", (c >> 1) & 1);
            field(" aux_dis=", (c >> 5) & 1);
            field(" xlat=", (c >> 6) & 1);
            field(" cols=", w as u64);
            field(" rows=", h as u64);
            field(" pitch=", rt.info().gop.ppsl as u64);
            field(" fmt=", rt.info().gop.pixel_format as u64);
            field(" smi_delta=", con.m.keys.smi_delta);
            log_str("\n");
            match con.arm(rt) {
                ArmResult::AutoExit => break false,
                ArmResult::Reboot => break true,
                ArmResult::Interactive => log_str("STEP13_CONSOLE_INTERACTIVE\n"),
            }
        } else {
            con.after_command(rt, true);
        }
        request = con.interact(rt);
    };
    let restore = con.m.keys.restore();
    if !hv {
        con.boot_status(rt, Some(restore));
        let since = stamp();
        let hold = hz.saturating_add(hz / 2);
        while stamp().wrapping_sub(since) < hold {
            pause_spin();
        }
    }
    con.stack = con.stack.max(kstack_high_water());
    let (p50, p95, maximum) = con.quantiles();
    log_str(if reboot {
        "CONSOLE_REBOOT_CLEAN restore="
    } else {
        "CONSOLE_EXIT restore="
    });
    log_str(restore);
    field(" keys=", con.m.keys.key_makes);
    field(" ring_dropped=", con.m.keys.ring_dropped);
    field(" STEP13_KSTACK_HWM=", con.stack);
    field(" STEP14_KSTACK_HWM=", con.stack);
    field(" mod_makes=", con.m.keys.mod_makes);
    field(" typing=", con.samples as u64);
    field(" key_to_fb_us_p50=", p50);
    field(" p95=", p95);
    field(" max=", maximum);
    field(" aux=", con.m.keys.aux_discarded);
    log_str("\n");
    log_str("STEP13_TYPING_US");
    for &v in con.m.samples.iter().take(con.samples) {
        field(" ", v);
    }
    log_str("\n");
    reboot
}
#[inline(never)]
pub fn run(rt: &mut KernelRuntime) -> bool {
    rt.with_console(session)
}

/// Step 18 Fast `Mode::Session` entry: skips the 10 s console `arm()` countdown and
/// enters the Frame-0 Focused Trusted Login Screen immediately after Steps 1–8 hardware seal.
#[inline(never)]
fn session_fast(
    rt: &mut KernelRuntime,
    m: &mut ConsoleMemory,
    _live: &mut [Cell],
    _committed: &mut [Cell],
) -> bool {
    let hz = rt.timer_report().tsc_hz;
    let hv = rt.info().features.is_hypervisor;
    m.keys.start(hz, hv);
    // Run isolated Ring-3 LockArtSim probe BEFORE pushing LoginState onto stack!
    let (art_ok, art_scalar) = crate::login::probe_lock_art_ring3(rt, m);
    let reboot = crate::login::run_login_session_with_art(rt, m, hz, hv, false, art_ok, art_scalar);
    let restore = m.keys.restore();
    log_str("STEP18_SESSION_EXIT restore=");
    log_str(restore);
    field(" kstack=", kstack_high_water());
    log_str("\n");
    reboot
}

#[inline(never)]
pub fn run_session(rt: &mut KernelRuntime) -> bool {
    rt.with_console(session_fast)
}
use crate::beat_v1l::live::{self, RunErr, RunReport};
use crate::blang_v3_front::{self, pack, CompileErr, Scratch};
use kernel_hal::types::{CompilerSlab, V1LCacheError};

pub(crate) const APPS: [(&str, &str, &str); 6] = [
    (
        "hello",
        include_str!("../../../blockc/examples/hello_v3.block"),
        "",
    ),
    (
        "sort",
        include_str!("../../../blockc/examples/sort4096_v3.block"),
        "ascending",
    ),
    (
        "engine",
        include_str!("../../../blockc/examples/create_engine_v3.block"),
        "uniform",
    ),
    (
        "fastcut",
        include_str!("../../../blockc/examples/fastcut_play_v3.block"),
        "playback",
    ),
    (
        "search",
        include_str!("../../../blockc/examples/fast_search_v3.block"),
        "alphabet32",
    ),
    (
        "soldiers",
        include_str!("../../../blockc/examples/soldiers_10k_v3.block"),
        "",
    ),
];

const TOP: usize = live::EDITOR;
pub(crate) const ERROR: usize = TOP + 1;
pub(crate) const DIRTY: usize = TOP + 2;
pub(crate) const LOADED: usize = TOP + 3;
pub(crate) const LINES: usize = TOP + 4;
const PENDING: usize = TOP + 5; // timestamp, SMI count, old mode, frames, ASCII, code
pub(crate) const COMPILE_US: usize = PENDING + 6;
pub(crate) const BOOT: usize = COMPILE_US + 1; // stage, compile, run, scalar

pub(crate) fn load_app_buffer(m: &mut ConsoleMemory, id: usize) -> bool {
    if id >= APPS.len() {
        return false;
    }
    let (_, src, _) = APPS[id];
    let bytes = src.as_bytes();
    let trimmed = bytes.strip_suffix(b"\n").unwrap_or(bytes);
    let mut count = 0usize;
    for raw in trimmed.split(|&b| b == b'\n') {
        let line = raw.strip_suffix(b"\r").unwrap_or(raw);
        if count >= 128 || line.len() > 192 {
            return false;
        }
        for (j, &b) in line.iter().enumerate() {
            m.lines[count][j] = b;
        }
        m.lengths[count] = line.len() as u16;
        count += 1;
    }
    for i in count..128 {
        m.lengths[i] = 0;
    }
    m.cc.state[TOP] = 0;
    m.cc.state[LINES] = count as u64;
    m.cc.state[LOADED] = (id + 1) as u64;
    m.cc.state[DIRTY] = 1;
    m.cc.state[ERROR] = 0;
    true
}

#[derive(Copy, Clone)]
pub(crate) struct StudioRunSummary {
    pub ran: bool,
    pub ok: bool,
    pub compile_only: bool,
    pub compile_us: u64,
    pub run_us: u64,
    pub scalar: i64,
    pub digest: u64,
    pub chunks: u16,
    pub insns: u32,
    pub out_len: u8,
    pub preview: [i64; 8],
    pub err_line: u16,
    pub err_col: u16,
    pub ref_tag: &'static str,
    pub msg: &'static str,
}

impl StudioRunSummary {
    pub const fn empty() -> Self {
        Self {
            ran: false,
            ok: false,
            compile_only: false,
            compile_us: 0,
            run_us: 0,
            scalar: 0,
            digest: 0,
            chunks: 0,
            insns: 0,
            out_len: 0,
            preview: [0; 8],
            err_line: 0,
            err_col: 0,
            ref_tag: "NONE",
            msg: "",
        }
    }
}

/// Compile the live Editor buffer and execute one verified Ring-3 beat directly from Studio.
/// Writes directly into `out` so stack usage stays minimal under the 8,600 B kstack ceiling.
#[inline(never)]
pub(crate) fn compile_and_run_studio(
    rt: &mut KernelRuntime,
    m: &mut ConsoleMemory,
    hz: u64,
    modified: bool,
    out: &mut StudioRunSummary,
) {
    *out = StudioRunSummary::empty();
    out.ran = true;

    let start = stamp();
    let n = flatten(m);
    let loaded = m.cc.state[LOADED] as usize;
    let c = &mut m.cc;
    c.state[live::COUNT] = 0;
    c.state[DIRTY] = 1;
    c.state[STAGE] = 2;
    let case = if modified {
        ""
    } else {
        loaded.checked_sub(1).map_or("", |i| APPS[i].2)
    };
    if let Err(e) = translate(c, n, case) {
        c.state[ERROR] = e.line as u64;
        if e.msg == "unknown punctuation" {
            c.state[STAGE] = 1;
        }
        out.ok = false;
        out.err_line = e.line as u16;
        out.err_col = e.col as u16;
        out.msg = e.msg;
        log_str("STEP17_STUDIO_RUN ok=0 kind=compile line=");
        log_dec(e.line as u64);
        log_str(" col=");
        log_dec(e.col as u64);
        log_str(" msg=");
        log_str(e.msg);
        field(" kstack=", kstack_high_water());
        log_str("\n");
        return;
    }

    live::sha(c);
    let compile_us = us(stamp().wrapping_sub(start), hz);
    c.state[COMPILE_US] = compile_us;
    c.state[ERROR] = 0;
    c.state[DIRTY] = 0;
    c.state[STAGE] = 0;

    let count = (c.state[live::COUNT] as usize).min(8);
    let mut insns = 0u32;
    for i in 0..count {
        insns = insns.saturating_add(c.insns[i] as u32);
    }
    out.compile_us = compile_us;
    out.chunks = count as u16;
    out.insns = insns;

    if !modified && loaded == 6 {
        out.ok = true;
        out.compile_only = true;
        out.msg = "Tiled 10k program: run 'soldiers' in shell for full bench.";
        log_str("STEP17_STUDIO_RUN ok=1 kind=tiled compile_us=");
        log_dec(compile_us);
        field(" chunks=", count as u64);
        field(" insns=", insns as u64);
        field(" kstack=", kstack_high_water());
        log_str("\n");
        return;
    }

    m.cc.state[START] = stamp();
    m.cc.state[BEFORE] = m.cc.state[live::ENTRIES];
    let mut result = live::install(rt, &mut m.cc);
    let mut report = RunReport::new();
    if result.is_ok() {
        result = live::beat(rt, &mut m.cc, &mut report, 1);
    }
    if let Err(e) = live::detach(rt) {
        result = Err(e);
    }
    let run_us = us(stamp().wrapping_sub(m.cc.state[START]), hz);
    m.cc.state[TOTAL_US] = run_us;
    out.run_us = run_us;

    match result {
        Ok(()) => {
            out.ok = true;
            out.scalar = report.scalar;
            out.digest = report.digest;
            out.ref_tag = report.reference;
            let len = report.len.min(8);
            out.out_len = len as u8;
            for i in 0..len {
                out.preview[i] = m.cc.preview[i];
            }
            log_str("STEP17_STUDIO_RUN ok=1 kind=beat compile_us=");
            log_dec(compile_us);
            field(" run_us=", run_us);
            log_str(" scalar=");
            if report.scalar < 0 {
                log_str("-");
            }
            log_dec(report.scalar.unsigned_abs());
            log_str(" ref=");
            log_str(report.reference);
            field(" chunks=", count as u64);
            field(" insns=", insns as u64);
            log_str(" out=[");
            for i in 0..len {
                if i > 0 {
                    log_str(",");
                }
                if out.preview[i] < 0 {
                    log_str("-");
                }
                log_dec(out.preview[i].unsigned_abs());
            }
            log_str("]");
            field(" kstack=", kstack_high_water());
            log_str("\n");
        }
        Err(e) => {
            out.ok = false;
            out.msg = match e {
                RunErr::Shape => "Shape check failed for live Ring-3 beat",
                RunErr::Install(_) => "Ring-3 slot install refused",
                RunErr::Fault => "Ring-3 fault caught (output withheld, uninstalled)",
                RunErr::Timeout => "Ring-3 beat timeout (caught and uninstalled)",
                RunErr::Fuel => "Ring-3 fuel limit reached",
                RunErr::Stack => "Ring-3 stack limit reached",
            };
            log_str("STEP17_STUDIO_RUN ok=0 kind=run msg=");
            log_str(out.msg);
            field(" vec=", report.vec);
            field(" kstack=", kstack_high_water());
            log_str("\n");
        }
    }
}
const TOTAL_US: usize = BOOT + 4;
const START: usize = TOTAL_US + 1;
const BEFORE: usize = START + 1;
const STAGE: usize = BEFORE + 1;

const BOOT_ERRORS: [&str; 10] = [
    "", "lex", "lower", "pack", "sha", "install", "run", "ref", "neg", "restore",
];

#[derive(Clone, Copy, PartialEq)]
enum Action {
    None,
    Reboot,
    Idle,
    Soldiers,
    Login,
    Studio(ui_view_proj::DeskId, bool),
    Compile,
    Run(u8),
    Live(u8),
}
enum ArmResult {
    AutoExit,
    Reboot,
    Interactive,
}

fn flatten(m: &mut ConsoleMemory) -> usize {
    let mut at = 0;
    for i in 0..m.cc.state[LINES].max(1) as usize {
        let n = m.lengths[i] as usize;
        for j in 0..n {
            m.cc.src[at + j] = m.lines[i][j];
        }
        m.cc.src[at + n] = b'\n';
        at += n + 1;
    }
    at
}

#[inline(never)]
pub(crate) fn translate_raw(c: &mut CompilerSlab, n: usize, case: &str) -> Result<(), CompileErr> {
    translate(c, n, case)
}

#[inline(never)]
fn translate(c: &mut CompilerSlab, n: usize, case: &str) -> Result<(), CompileErr> {
    let mut scratch = Scratch {
        tok: &mut c.tok,
        expr: &mut c.expr,
        args: &mut c.args,
        vars: &mut c.vars,
        undo: &mut c.undo,
        stmt: &mut c.stmt,
        ops: &mut c.ops,
        expected: "",
    };
    let raw = blang_v3_front::lower(&c.src[..n], &mut scratch)?;
    c.state[STAGE] = 3;
    let mut w = pack::Workspace {
        main: &mut c.main,
        tmp: &mut c.tmp,
        flat: &mut c.flat,
        pc: &mut c.pc,
        chunks: &mut c.chunks,
        lens: &mut c.lens,
        insns: &mut c.insns,
        cuts: &mut c.cuts,
    };
    let packed = pack::pack_program_into(&raw, &mut w)?;
    live::shape(&mut c.pc, &mut c.state, &c.src[..n], &raw, case);
    c.state[live::WINDOW] = packed.window_cut as u64;
    c.state[live::COUNT] = packed.count as u64;
    Ok(())
}

impl Text<'_> {
    fn signed(&mut self, x: i64) {
        if x < 0 {
            self.byte(b'-');
        }
        self.dec(x.unsigned_abs());
    }
    fn hex(&mut self, x: u64, n: usize) {
        for i in (0..n).rev() {
            self.byte(b"0123456789abcdef"[((x >> (4 * i)) & 15) as usize]);
        }
    }
}
impl Console<'_> {
    fn send(&mut self, ink: u16) {
        let end = self.m.hud[2..]
            .iter()
            .position(|&b| b == 0)
            .map_or(192, |i| i + 2);
        for &b in &self.m.hud[2..end] {
            let i = b.wrapping_sub(32) as usize;
            log_str(ASCII.get(i..i + 1).unwrap_or("?"));
        }
        log_str("\n");
        let mut i = 2;
        while i < end {
            self.down();
            for x in 2..self.w {
                if i >= end {
                    break;
                }
                self.put(self.row, x, self.m.hud[i], ink, 1);
                i += 1;
            }
        }
    }
    fn lines(src: &str) -> impl Iterator<Item = &[u8]> {
        let bytes = src.as_bytes();
        bytes
            .strip_suffix(b"\n")
            .unwrap_or(bytes)
            .split(|&b| b == b'\n')
            .map(|line| line.strip_suffix(b"\r").unwrap_or(line))
    }
    fn apps(&mut self) {
        for (name, source, _) in APPS {
            let mut t = self.line();
            t.add(name);
            t.val(" lines=", Self::lines(source).count() as u64);
            self.send(2);
        }
    }
    fn dirty(&mut self) {
        self.m.cc.state[DIRTY] = 1;
        self.m.cc.state[LOADED] = 0;
        self.m.cc.state[ERROR] = 0;
        self.m.cc.state[live::COUNT] = 0;
    }
    #[inline(never)]
    fn load(&mut self, id: usize, show: bool) -> bool {
        let (name, src, _) = APPS[id];
        let count = Self::lines(src).count();
        if count > 128 || Self::lines(src).any(|s| s.len() > 192 || s.iter().any(|&b| b > 127)) {
            if show {
                self.msg("Template exceeds editor limits", 3);
            }
            return false;
        }
        self.dirty();
        self.m.lengths.fill(0);
        for (i, line) in Self::lines(src).enumerate() {
            for (j, &b) in line.iter().enumerate() {
                self.m.lines[i][j] = b;
            }
            self.m.lengths[i] = line.len() as u16;
        }
        self.m.cc.state[TOP] = 0;
        self.m.cc.state[LINES] = count as u64;
        self.m.cc.state[LOADED] = (id + 1) as u64;
        if show {
            let mut t = self.line();
            t.add("LOADED ");
            t.add(name);
            t.val(" lines=", count as u64);
            self.send(1);
        }
        true
    }
    #[inline(never)]
    fn inspect(&mut self) {
        let count = self.m.cc.state[live::COUNT] as usize;
        if count == 0 {
            self.msg("Compile the current source first.", 3);
            return;
        }
        let window = self.m.cc.state[live::WINDOW];
        self.line().val("window_cut=", window);
        self.send(1);
        for i in 0..count {
            let c = &self.m.cc;
            let (n, b, h, a, z) = (c.insns[i], c.lens[i], c.sha[i][0], c.cuts[i], c.cuts[i + 1]);
            let mut t = self.line();
            t.val("chunk=", i as u64);
            t.val(" insns=", n as u64);
            t.val("/512 bytes=", b as u64);
            t.add("/4096 sha8=");
            t.hex(h as u64, 8);
            t.val(" cut=", a as u64);
            t.val("..", z as u64);
            self.send(0);
        }
        for i in 0..32 {
            let c = &self.m.cc;
            if i % 16 >= c.state[if i < 16 { live::RO } else { live::RW }] as usize {
                continue;
            }
            self.m.hud.fill(0);
            let mut t = Text(&mut self.m.hud, 2);
            t.val(if i < 16 { "RO " } else { "RW " }, i as u64);
            t.add(" ");
            for &b in live::name(c, i) {
                t.byte(b);
            }
            t.add(" ");
            t.add(live::ty(c, i));
            t.val(" ", c.pc[i] as u64);
            self.send(2);
        }
    }
    #[inline(never)]
    fn compile(&mut self, show: bool) -> bool {
        let start = stamp();
        let n = flatten(self.m);
        let c = &mut self.m.cc;
        c.state[live::COUNT] = 0;
        c.state[DIRTY] = 1;
        c.state[STAGE] = 2;
        let case = (c.state[LOADED] as usize)
            .checked_sub(1)
            .map_or("", |i| APPS[i].2);
        let installs = c.state[live::INSTALLS];
        if let Err(e) = translate(c, n, case) {
            c.state[ERROR] = e.line as u64;
            if e.msg == "unknown punctuation" {
                c.state[STAGE] = 1;
            }
            if show {
                field("STEP14_COMPILE_ERR line=", e.line as u64);
                field(" col=", e.col as u64);
                log_str(" msg=");
                log_str(e.msg);
                field(" installs=", c.state[live::INSTALLS] - installs);
                field(" kstack=", kstack_high_water());
                log_str("\n");
                let mut t = self.line();
                t.val("COMPILE ERR line ", e.line as u64);
                t.val(" col ", e.col as u64);
                t.add(": ");
                t.add(e.msg);
                self.emit(3);
            }
            return false;
        }
        live::sha(c);
        let s = &mut c.state;
        s[COMPILE_US] = us(stamp().wrapping_sub(start), self.hz);
        s[ERROR] = 0;
        s[DIRTY] = 0;
        s[STAGE] = 0;
        if show {
            let count = s[live::COUNT] as usize;
            let insns = c.insns[..count].iter().map(|&x| x as u64).sum();
            let bytes = c.lens[..count].iter().map(|&x| x as u64).sum();
            self.m.hud.fill(0);
            let mut t = Text(&mut self.m.hud, 2);
            t.add("STEP14_COMPILE: OK name=");
            for &b in live::name(c, 32) {
                t.byte(b);
            }
            let s = &c.state;
            t.val(" ro=", s[live::RO]);
            t.val(" rw=", s[live::RW]);
            t.val(" out=", s[live::OUT]);
            t.val(" chunks=", s[live::COUNT]);
            t.val("/8 insns=", insns);
            t.val(" bytes=", bytes);
            t.add(" sha16=");
            t.hex(s[live::SHA16], 16);
            t.val(" window_cut=", s[live::WINDOW]);
            t.val(" us=", s[COMPILE_US]);
            t.val(" kstack=", kstack_high_water());
            self.send(1);
        }
        true
    }
    fn result(&mut self, n: u8, r: &RunReport) {
        let (compile, run) = (self.m.cc.state[COMPILE_US], self.m.cc.state[TOTAL_US]);
        let mut t = self.line();
        t.val("STEP14_RUN: OK beats=", n as u64);
        t.add(" scalar=");
        t.signed(r.scalar);
        t.add(" digest=");
        t.hex(r.digest, 16);
        t.add(" ref=");
        t.add(r.reference);
        t.val(" compile_us=", compile);
        t.val(" run_us=", run);
        t.val(" smi=", r.smi);
        t.val(" kstack=", kstack_high_water());
        self.send(if r.reference == "MISMATCH" { 3 } else { 1 });
        self.m.hud.fill(0);
        let mut t = Text(&mut self.m.hud, 2);
        t.add("out[0][0..8] = [");
        for i in 0..r.len.min(8) {
            if i > 0 {
                t.add(", ");
            }
            t.signed(self.m.cc.preview[i]);
        }
        t.byte(b']');
        self.send(4);
    }
    fn run_error(&mut self, e: RunErr, r: &RunReport, entries: u64) {
        let kind = match e {
            RunErr::Shape => "Shape",
            RunErr::Install(_) => "Install",
            RunErr::Fault => "Fault",
            RunErr::Timeout => "Timeout",
            RunErr::Fuel => "Fuel",
            RunErr::Stack => "Stack",
        };
        let mut t = self.line();
        t.add("STEP14_RUN_ERR kind=");
        t.add(kind);
        t.val(" vec=", r.vec);
        t.add(" rip=0x");
        t.hex(r.rip, 16);
        t.add(" cr2=0x");
        t.hex(r.cr2, 16);
        t.val(" withheld=", r.withheld as u64);
        t.add(" uninstalled=1 audit=1");
        t.val(" err=", r.err);
        t.val(" entries=", entries);
        if let RunErr::Install(why) = e {
            t.add(" reason=");
            t.add(match why {
                V1LCacheError::Invalid => "Invalid",
                V1LCacheError::Busy => "Busy",
                V1LCacheError::Linked => "Linked",
                V1LCacheError::WrongSha => "WrongSha",
                V1LCacheError::Empty => "Empty",
                V1LCacheError::OutOfRange => "OutOfRange",
                V1LCacheError::Identity => "Identity",
            });
        }
        t.val(" kstack=", kstack_high_water());
        self.send(3);
    }
}
