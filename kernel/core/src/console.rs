//! Polled kernel console. All bulk storage lives in the two protected slabs.
#![forbid(unsafe_code)]
use crate::console_font::FONT_8X16;
use kernel_hal::{
    cpu::{log_dec, log_str, pause_spin, rdtsc_serialized, read_smi_count, store_fence},
    paging::kstack_high_water,
    types::{ConsoleMemory, KernelRuntime},
};
use term_dirty::{put_run_marked, resize_marked};
use term_grid::{Cell, BLANK};

const ASCII: &str =
    r##" !"#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\]^_`abcdefghijklmnopqrstuvwxyz{|}~"##;
const BG: u32 = 0x09131f;
const PANEL: u32 = 0x112638;
const WHITE: u32 = 0xe3eff8;
const CYAN: u32 = 0x52dfda;
const DIM: u32 = 0x86a5c1;
const GOLD: u32 = 0xffc66b;
const LILAC: u32 = 0xbda9ff;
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
    if fmt == 1 {
        c
    } else {
        c.swap_bytes() >> 8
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
    fn counter(&mut self, label: &str, n: u64, width: usize) {
        self.add(label);
        let mut div = 1u64;
        for _ in 1..width {
            div *= 10;
        }
        if n / div.max(1) >= 10 {
            for _ in 0..width {
                self.byte(b'#');
            }
        } else {
            while div > 1 && div > n {
                self.byte(b' ');
                div /= 10;
            }
            self.dec(n);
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
}

fn glyph(buf: &mut [u32], w: usize, x: usize, y: usize, ch: u8, fg: u32, bg: u32) {
    let glyph = &FONT_8X16[(ch & 127) as usize];
    for (gy, &bits) in glyph.iter().enumerate() {
        let start = (y + gy) * w + x;
        for (i, p) in buf.get_mut(start..start + 8).unwrap().iter_mut().enumerate() {
            *p = if bits & (128 >> i) != 0 { fg } else { bg };
        }
    }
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
        for (i, b) in s.bytes().take(self.w.saturating_sub(c) as usize).enumerate() {
            self.put(r, c + i as u16, b, ink, 1);
        }
    }
    fn header(&mut self) {
        self.at(1, 2, "//  CREATE OS", 1);
        self.at(1, 19, "SYSTEM CONSOLE", 2);
    }
    fn start(&mut self) {
        self.header();
        self.at(3, 2, "Ready. Type help to list commands.", 0);
        self.at(
            5,
            2,
            "help   info   scroll [n]   soldiers   edit   telemetry   reboot",
            2,
        );
        self.row = 7;
        self.prompt();
    }
    fn prompt(&mut self) {
        self.at(self.row, 2, "createos> ", 1);
        self.col = 12;
        self.put(self.row, self.col, b' ', 5, 1);
    }
    fn hud(&mut self, rt: &KernelRuntime, dirty: u32) {
        let g = rt.info().gop;
        let w = g.h_res as usize;
        let f = g.pixel_format;
        let mut t = Text(&mut self.m.hud, 0);
        let compact = w < 570;
        if compact {
            t.add("CREATEOS STEP13");
            t.counter("|KEY ", self.key, 6);
            t.add("|POLL 1000");
            t.counter("|BLIT ", self.blit, 6);
            t.counter("|DIRTY ", dirty as u64, 2);
            t.counter("|SMI ", self.smi, 3);
            t.counter("|KSTACK ", self.stack, 4);
            t.counter("|AUX ", self.m.keys.aux_discarded, 5);
            t.add("|NVME OFF");
        } else {
            t.add(" CREATEOS STEP13");
            t.counter(" | KEY ", self.key, 6);
            t.add(" | POLL 1000");
            t.counter(" | BLIT ", self.blit, 6);
            t.counter(" | DIRTY ", dirty as u64, 2);
            t.counter(" | SMI ", self.smi, 3);
            t.counter(" | KSTACK ", self.stack, 4);
            t.counter(" | AUX ", self.m.keys.aux_discarded, 5);
            t.add(" | NVME OFF");
        }
        let len = t.1;
        let pitch = (g.ppsl as usize).max(1);
        let band = self.m.band.get_mut(..40 * w).unwrap();
        let full = self.frames == 0;
        if full {
            band.fill(color(PANEL, f));
            band.get_mut(39 * w..).unwrap().fill(color(CYAN, f));
        }
        let advance = if compact { 8 } else { 10 };
        let cols = (w / advance).max(1);
        for i in 0..len.min(cols * 2) {
            if !full && self.m.previous[i] == self.m.hud[i] {
                continue;
            }
            self.m.previous[i] = self.m.hud[i];
            let y = if len <= cols { 11 } else { 1 + i / cols * 19 };
            let x = i % cols * advance + if compact { 0 } else { 1 };
            let Some(pos) = self
                .m
                .sync
                .hud_offset(x as u32, y as u32, (g.fb_size / 4) as usize)
            else {
                return;
            };
            let fg = if i <= 16 {
                CYAN
            } else if self.m.hud[i] == b'|' {
                DIM
            } else {
                WHITE
            };
            glyph(
                band,
                w,
                pos % pitch,
                pos / pitch,
                self.m.hud[i],
                color(fg, f),
                color(PANEL, f),
            );
            if !full {
                rt.blit_hud_glyph(band, x, y);
            }
        }
        if full {
            rt.blit_band(band, 0, 40);
        }
    }
    #[inline(never)]
    fn present(&mut self, rt: &KernelRuntime) {
        let g = rt.info().gop;
        let w = g.h_res as usize;
        let f = g.pixel_format;
        let m = &mut *self.m;
        m.tracker.pack_dirty(self.live, self.committed, &mut m.spans);
        let stats = m.sync.plan_frame(&m.meta, &m.spans, &mut m.plan);
        if !stats.ok {
            return;
        }
        if self.frames == 0 {
            let mut y = 40 + 20 * self.h as u32;
            if y < g.v_res {
                m.band.fill(color(BG, f));
            }
            while y < g.v_res {
                let end = (y + 40).min(g.v_res);
                rt.blit_band(&m.band, y, end);
                y = end;
            }
        }
        let mut ticks = 0u64;
        for r in 0..self.h {
            let p = m.meta.phys_row(r) as usize;
            #[cfg(not(plant_console_scroll_stale))]
            let span = m.plan[r as usize];
            #[cfg(plant_console_scroll_stale)]
            let span = m.spans[p];
            if span.start >= span.end {
                continue;
            }
            let band = m.band.get_mut(..20 * w).unwrap();
            let bg = color(BG, f);
            band.fill(bg);
            // A row band is emitted as one unit, including unchanged cells.
            for c in 0..self.w as usize {
                let cell = self.committed[p * 512 + c];
                let v = cell.glyph as u8;
                if v == 32 && cell.hl_id != 5 {
                    continue;
                }
                let fg = match cell.hl_id {
                    1 => CYAN,
                    2 => DIM,
                    3 => GOLD,
                    4 => LILAC,
                    5 => BG,
                    _ => WHITE,
                };
                let back = if cell.hl_id == 5 { color(CYAN, f) } else { bg };
                if back != bg {
                    for y in 0..20 {
                        let i = y * w + c * 10;
                        band.get_mut(i..i + 10).unwrap().fill(back);
                    }
                }
                glyph(band, w, c * 10 + 1, 2, v, color(fg, f), back);
            }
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

    fn draw_line(&mut self, y: u16) {
        let r = y + 2;
        let len = self.m.lengths[y as usize];
        self.put(r, 0, b' ', 0, self.w as u32);
        for x in 0..len {
            self.put(r, x + 2, self.m.lines[y as usize][x as usize], 0, 1);
        }
        if self.row == y {
            let b = if self.col < len {
                self.m.lines[y as usize][self.col as usize]
            } else {
                b' '
            };
            self.put(r, self.col + 2, b, 5, 1);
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
        self.row = 0;
        self.col = 0;
        term_dirty::clear_marked(&mut self.m.meta, &mut self.m.tracker, self.live);
        self.status();
        for i in 0..self.h - 3 {
            self.draw_line(i);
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
        }
    }
    #[inline(never)]
    fn edit_key(&mut self, rt: &KernelRuntime, e: kbd_ps2::KeyEvent) {
        let (old, mode) = (self.row, self.mode);
        let y = old as usize;
        let x = self.col as usize;
        let n = self.m.lengths[y] as usize;
        let cap = (self.w - 4) as usize;
        let last = (self.h - 4) as usize;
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
                    self.row -= 1;
                    self.col = at;
                    reflow_end = Some(tail);
                }
                13 if y < last && self.m.lengths[last] == 0 => {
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
        let (_, stats, _) =
            term_dirty::scroll_marked(&mut m.meta, &mut m.tracker, self.live, 0, self.h, 0, self.w, 1);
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
    fn dispatch(&mut self, rt: &mut KernelRuntime) -> bool {
        let n = (self.col - 12) as usize;
        self.put(self.row, self.col, b' ', 0, 1);
        match self.m.command.get(..n).unwrap() {
            b"reboot" => return true,
            b"edit" => {
                self.open_editor();
                return false;
            }
            b"info" => self.info(rt),
            b"scroll" => {
                self.scroll(rt, 200);
                return false;
            }
            cmd if cmd.starts_with(b"scroll ") => {
                let mut count = 0u32;
                for b in cmd.iter().skip(7) {
                    if !b.is_ascii_digit() || count > 999 {
                        count = 0;
                        break;
                    }
                    count = count * 10 + (b - b'0') as u32;
                }
                if count > 0 {
                    self.scroll(rt, count);
                    return false;
                }
                self.msg("Usage: scroll [1..9999]", 3);
            }
            b"telemetry" => self.telemetry(rt),
            b"soldiers" => self.soldiers(rt),
            b"help" => {
                self.msg("info   scroll [n]   soldiers   edit   telemetry   reboot", 0);
                self.msg(
                    "Editor   h j k l / arrows   i insert   Esc normal   x delete   :q Enter quit",
                    2,
                );
                self.msg("Reboot   F12 or Ctrl+Alt+Delete", 3);
            }
            b"" => {}
            _ => {
                self.msg("Unknown command. Type help.", 3);
                log_str("COMMAND_UNKNOWN\n");
            }
        }
        self.down();
        self.prompt();
        false
    }
    #[inline(never)]
    fn input(&mut self, rt: &mut KernelRuntime, e: kbd_ps2::KeyEvent) -> bool {
        if self.mode != Mode::Shell {
            self.edit_key(rt, e);
            return false;
        }
        match e.ascii {
            13 => return self.dispatch(rt),
            8 if self.col > 12 => {
                self.put(self.row, self.col, b' ', 0, 1);
                self.col -= 1;
            }
            b @ 32..=126 if self.col + 1 < self.w => {
                self.m.command[(self.col - 12) as usize] = b;
                self.put(self.row, self.col, b, 0, 1);
                self.col += 1;
            }
            _ => {}
        }
        self.put(self.row, self.col, b' ', 5, 1);
        false
    }
    #[inline(never)]
    fn interact(&mut self, rt: &mut KernelRuntime) -> bool {
        let mut last = stamp();
        let idle = self.hz.saturating_mul(if self.hv { 30 } else { 300 });
        let period = (self.hz / 1_000_000) * kernel_hal::kbd::POLL_PERIOD_US;
        let mut target = last.saturating_add(period);
        let mut clock = boot_guards::MonotonicClock::new(last);
        log_str("STEP13_CONSOLE_INTERACTIVE\n");
        loop {
            if self.m.keys.reboot {
                return true;
            }
            while let Some((e, t, smi)) = self.m.keys.pop() {
                let old = self.mode;
                let frames = self.frames;
                if self.input(rt, e) {
                    return true;
                }
                if frames == self.frames {
                    self.present(rt);
                }
                self.key = us(self.fence.wrapping_sub(t), self.hz);
                self.smi = read_smi_count(self.hv).wrapping_sub(smi);
                // Include editing and navigation, exclude command submissions.
                if e.ascii != 13 || old == Mode::Insert {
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
                    field(" key=", e.code as u64);
                    field(" row=", self.row as u64);
                    field(" col=", self.col as u64);
                    field(" line0_len=", self.m.lengths[0] as u64);
                    log_str("\n");
                } else if e.ascii == 13 {
                    if old == Mode::Quit {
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
            let t = stamp();
            if t.wrapping_sub(last) >= idle {
                return false;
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
        t.add("KBD MODE: ");
        t.add(mode);
        self.paint_line(3, 1);
        let mut t = self.line();
        if mode == "ready" {
            t.add("CCB   ORIG: ");
            t.hex_byte(orig);
            t.add("   NEW: ");
            t.hex_byte(ccb);
        } else {
            t.add("CCB   ORIG: --     NEW: --");
        }
        self.paint_line(4, 0);
        let mut t = self.line();
        t.val("SMI OVER 1000 READS: ", smi);
        self.paint_line(5, if smi == 0 { 1 } else { 3 });
        let mut t = self.line();
        t.val("GRID: ", w as u64);
        t.val(" x ", h as u64);
        t.val("   POOL: ", before as u64);
        t.val(" -> ", after as u64);
        self.paint_line(6, 0);
        let mut t = self.line();
        t.val("KSTACK: ", stack);
        t.add(" B");
        self.paint_line(7, 0);
        if let Some(result) = restore {
            self.at(9, 2, "KBD RESTORE: ", 3);
            self.at(9, 15, result, 3);
        } else if w >= 46 {
            self.at(9, 2, "PRESS ANY KEY FOR CONSOLE   AUTO EXIT IN 10s", 3);
        } else {
            self.at(9, 2, "PRESS ANY KEY   AUTO EXIT IN 10s", 3);
        }
        self.present(rt);
    }

    #[inline(never)]
    fn arm(&mut self, rt: &mut KernelRuntime) -> bool {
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
                return false;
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
                let digit = if self.w >= 46 { 43 } else { 31 };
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
        self.interact(rt)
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
    let hz = rt.timer_report().tsc_hz;
    let hv = rt.info().features.is_hypervisor;
    let mut con = Console {
        mode: Mode::Shell,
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
    };
    if hv {
        con.start();
    } else {
        con.header();
        con.at(3, 2, "Checking keyboard controller...", 0);
        con.present(rt);
    }
    con.m.keys.start(hz, hv);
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
    let reboot = con.arm(rt);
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
