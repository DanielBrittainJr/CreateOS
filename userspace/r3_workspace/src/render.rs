//! Phase 19A Unprivileged Ring-3 `Dom 7` 3-Pane Barebones Workspace Renderer
//! (`#![forbid(unsafe_code)]`, zero slice-index panics -> zero `core::fmt` / zero SSE2!).
#![forbid(unsafe_code)]

use crate::glyphs::{blend4, glyph_alpha4, GLYPH_H, GLYPH_W};

pub const CMD_TOTAL_BYTES: usize = 13 * 4096; // 53,248 B (`13` U_RO+NX pages)
pub const OUT_MAX_PIXELS: usize = 64 * 1024;  // 65,536 u32 (`64` U_RW+NX pages = 256 KiB)

const TRUSTED_BAR_H: usize = 36;
const EDIT_MAX_LINES: usize = 32;
const EDIT_MAX_COLS: usize = 64;
const SHELL_LOG_LINES: usize = 9;
const SHELL_LINE_CAP: usize = 56;
const R3_TILE_W: usize = 256;
const R3_TILE_H: usize = 48;
const R3_TILE_OFFSET: usize = 4096;

const FL_FOCUS_EDITOR: u32 = 1 << 0;
const FL_LAST_RUN_ERR: u32 = 1 << 3;
const FL_HAS_RUN_PILL: u32 = 1 << 4;
const FL_HAS_WM_PILL: u32 = 1 << 5;
const FL_EDIT_UNSAVED: u32 = 1 << 6;
const FL_CURSOR_VIS: u32 = 1 << 7;
const FL_R3_TILE_VALID: u32 = 1 << 8;
const FL_R3_TILE_FAULTED: u32 = 1 << 9;
const FL_CLOCK_VALID: u32 = 1 << 10;

const COL_REJECT_BG: u32 = 0x00D8_4A4A;
const COL_IVORY: u32 = 0x00EB_E7DE;
const COL_MUTED: u32 = 0x008F_8A82;
const COL_DIM: u32 = 0x0062_5E58;
const COL_AMBER: u32 = 0x00D8_9E60;
const COL_COPPER: u32 = 0x00C8_8A52;
const COL_SAGE: u32 = 0x008C_B27E;
const COL_WHITE: u32 = 0x00F6_F3EC;

const PAL_WORK_BG: u32 = 0x000A_0D12;
const PAL_PANE_BG: u32 = 0x000F_131A;
const PAL_SHELL_BG: u32 = 0x000D_1016;
const PAL_HDR_BG: u32 = 0x0013_1820;
const PAL_BORDER: u32 = 0x0022_2935;
const PAL_ACCENT: u32 = COL_AMBER;
const PAL_ACCENT_ALT: u32 = COL_COPPER;
const PAL_STATUS_BG: u32 = 0x0011_151C;
const PAL_GUTTER_LINE: u32 = 0x001C_222C;
const PAL_ACTIVE_ROW: u32 = 0x0016_1C26;

const CURSOR_W: usize = 12;
const CURSOR_H: usize = 16;

const CURSOR_EDGE: [u16; CURSOR_H] = [
    0b1000_0000_0000,
    0b1100_0000_0000,
    0b1010_0000_0000,
    0b1001_0000_0000,
    0b1000_1000_0000,
    0b1000_0100_0000,
    0b1000_0010_0000,
    0b1000_0001_0000,
    0b1000_0000_1000,
    0b1000_0000_0100,
    0b1000_0011_1100,
    0b1001_0010_0000,
    0b1010_1001_0000,
    0b1100_1001_0000,
    0b0000_0100_1000,
    0b0000_0011_0000,
];

const CURSOR_FILL: [u16; CURSOR_H] = [
    0b0000_0000_0000,
    0b0000_0000_0000,
    0b0100_0000_0000,
    0b0110_0000_0000,
    0b0111_0000_0000,
    0b0111_1000_0000,
    0b0111_1100_0000,
    0b0111_1110_0000,
    0b0111_1111_0000,
    0b0111_1111_1000,
    0b0111_1100_0000,
    0b0110_1100_0000,
    0b0100_0110_0000,
    0b0000_0110_0000,
    0b0000_0011_0000,
    0b0000_0000_0000,
];

#[derive(Copy, Clone)]
struct RectU {
    x: usize,
    y: usize,
    w: usize,
    h: usize,
}

impl RectU {
    #[inline(always)]
    const fn x1(self) -> usize {
        self.x.saturating_add(self.w)
    }
    #[inline(always)]
    const fn y1(self) -> usize {
        self.y.saturating_add(self.h)
    }
}

#[inline(always)]
fn r_u8(cmd: &[u8], off: usize) -> u8 {
    cmd.get(off).copied().unwrap_or(0)
}

#[inline(always)]
fn r_u32(cmd: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([
        r_u8(cmd, off),
        r_u8(cmd, off.wrapping_add(1)),
        r_u8(cmd, off.wrapping_add(2)),
        r_u8(cmd, off.wrapping_add(3)),
    ])
}

#[inline(always)]
fn r_rect(cmd: &[u8], off: usize) -> RectU {
    RectU {
        x: r_u32(cmd, off) as usize,
        y: r_u32(cmd, off.wrapping_add(4)) as usize,
        w: r_u32(cmd, off.wrapping_add(8)) as usize,
        h: r_u32(cmd, off.wrapping_add(12)) as usize,
    }
}

#[inline(always)]
fn subslice(s: &[u8], start: usize, len: usize) -> &[u8] {
    match start.checked_add(len).and_then(|end| s.get(start..end)) {
        Some(v) => v,
        None => &[],
    }
}

#[inline(always)]
fn clip_strip_mut(strip: &mut [u32], bx0: usize, x_lo: usize, x_hi: usize) -> (usize, &mut [u32]) {
    let px0 = bx0.max(x_lo);
    let px1 = bx0.wrapping_add(strip.len()).min(x_hi);
    if px1 <= px0 {
        return (bx0, &mut []);
    }
    let s = px0.saturating_sub(bx0);
    let e = px1.saturating_sub(bx0);
    match strip.get_mut(s..e) {
        Some(sub) => (px0, sub),
        None => (bx0, &mut []),
    }
}

#[inline(always)]
fn set_px(strip: &mut [u32], idx: usize, col: u32) {
    if let Some(slot) = strip.get_mut(idx) {
        *slot = col;
    }
}

#[inline(always)]
fn append_bytes(dst: &mut [u8], pos: &mut usize, src: &[u8]) {
    let mut i = 0usize;
    while i < src.len() {
        if let (Some(d), Some(&b)) = (dst.get_mut(*pos), src.get(i)) {
            *d = b;
            *pos = (*pos).wrapping_add(1);
        } else {
            break;
        }
        i = i.wrapping_add(1);
    }
}

#[inline(never)]
fn draw_text_into_strip(
    strip: &mut [u32],
    sx0: usize,
    y: usize,
    tx: usize,
    ty: usize,
    text: &[u8],
    fg: u32,
) {
    if y < ty || y >= ty.wrapping_add(GLYPH_H) {
        return;
    }
    let gy = y.wrapping_sub(ty);
    let sx1 = sx0.wrapping_add(strip.len());
    let mut cx = tx;
    let mut i = 0usize;
    while i < text.len() {
        let gx0 = cx;
        let gx1 = cx.wrapping_add(GLYPH_W);
        if gx1 > sx0 && gx0 < sx1 {
            let x_start = if gx0 > sx0 { gx0 } else { sx0 };
            let x_end = if gx1 < sx1 { gx1 } else { sx1 };
            let ch = r_u8(text, i);
            let mut px = x_start;
            while px < x_end {
                let a = glyph_alpha4(ch, px.wrapping_sub(gx0), gy);
                if a > 0 {
                    let idx = px.wrapping_sub(sx0);
                    if let Some(slot) = strip.get_mut(idx) {
                        *slot = blend4(*slot, fg, a);
                    }
                }
                px = px.wrapping_add(1);
            }
        }
        cx = cx.wrapping_add(GLYPH_W);
        i = i.wrapping_add(1);
    }
}

#[inline(never)]
fn fill_caret_span(strip: &mut [u32], x0: usize, cx: usize, col: u32) {
    let mut p = 0usize;
    while p < strip.len() {
        let px = x0.wrapping_add(p);
        if px >= cx && px < cx.wrapping_add(9) {
            set_px(strip, p, col);
        }
        p = p.wrapping_add(1);
    }
}

#[inline(never)]
fn starts_with_bytes(a: &[u8], pfx: &[u8]) -> bool {
    if a.len() < pfx.len() {
        return false;
    }
    let mut i = 0usize;
    while i < pfx.len() {
        if r_u8(a, i) != r_u8(pfx, i) {
            return false;
        }
        i = i.wrapping_add(1);
    }
    true
}

fn ends_with_ci(s: &[u8], sfx: &[u8]) -> bool {
    if s.len() < sfx.len() {
        return false;
    }
    let base = s.len().wrapping_sub(sfx.len());
    let mut i = 0usize;
    while i < sfx.len() {
        let a = r_u8(s, base.wrapping_add(i));
        let al = if a >= b'A' && a <= b'Z' { a.wrapping_add(32) } else { a };
        if al != r_u8(sfx, i) {
            return false;
        }
        i = i.wrapping_add(1);
    }
    true
}

fn is_markdown_name(cmd: &[u8]) -> bool {
    let raw_len = (r_u32(cmd, 140) as usize).min(20);
    let name = subslice(cmd, 144, raw_len);
    ends_with_ci(name, b".md") || ends_with_ci(name, b".txt")
}

fn line_color_for_code(line: &[u8], is_md: bool) -> u32 {
    let mut skip = 0usize;
    while skip < line.len() {
        let c = r_u8(line, skip);
        if c != b' ' && c != b'\t' {
            break;
        }
        skip = skip.wrapping_add(1);
    }
    let s = subslice(line, skip, line.len().saturating_sub(skip));
    if is_md {
        if starts_with_bytes(s, b"##") {
            return PAL_ACCENT_ALT;
        }
        if starts_with_bytes(s, b"# ") || (s.len() == 1 && r_u8(s, 0) == b'#') {
            return PAL_ACCENT;
        }
        if starts_with_bytes(s, b"- ") || starts_with_bytes(s, b"* ") || starts_with_bytes(s, b"> ") {
            return COL_SAGE;
        }
        if starts_with_bytes(s, b"```") || skip >= 4 {
            return COL_WHITE;
        }
        return COL_IVORY;
    }
    if s.len() >= 2 && r_u8(s, 0) == b'/' && r_u8(s, 1) == b'/' {
        return COL_DIM;
    }
    if starts_with_bytes(s, b"const ") || starts_with_bytes(s, b"beat ") || (s.len() == 1 && r_u8(s, 0) == b'}') {
        return PAL_ACCENT;
    }
    if starts_with_bytes(s, b"out ") || starts_with_bytes(s, b"out=") {
        return PAL_ACCENT_ALT;
    }
    if starts_with_bytes(s, b"hp = max") || starts_with_bytes(s, b"hp = min") {
        return COL_SAGE;
    }
    COL_IVORY
}

fn append_dec2(dst: &mut [u8], pos: &mut usize, v: usize) {
    let d = v.min(99);
    append_bytes(dst, pos, &[b'0'.wrapping_add((d / 10) as u8), b'0'.wrapping_add((d % 10) as u8)]);
}

fn shell_line_color(txt: &[u8], fallback: u32) -> u32 {
    if starts_with_bytes(txt, b"ok ")
        || starts_with_bytes(txt, b"saved ")
        || starts_with_bytes(txt, b"loaded ")
        || starts_with_bytes(txt, b"PASS ")
        || starts_with_bytes(txt, b"OK ")
    {
        return COL_SAGE;
    }
    if starts_with_bytes(txt, b"err")
        || starts_with_bytes(txt, b"FAIL")
        || starts_with_bytes(txt, b"DENY")
        || starts_with_bytes(txt, b"refused")
    {
        return COL_REJECT_BG;
    }
    if starts_with_bytes(txt, b"warn") || starts_with_bytes(txt, b"WARN") {
        return COL_AMBER;
    }
    fallback
}

fn layout_label_bytes(preset: u32) -> &'static [u8] {
    match preset {
        1 => b"wide ed",
        2 => b"wide out",
        _ => b"balanced",
    }
}

fn build_editor_status(
    cur_line: usize,
    line_count: usize,
    cur_col: usize,
    focus_editor: bool,
    is_md: bool,
    out: &mut [u8; 72],
) -> usize {
    let mut k = 0usize;
    append_bytes(out, &mut k, b"Ln ");
    append_dec2(out, &mut k, cur_line.saturating_add(1));
    append_bytes(out, &mut k, b"/");
    append_dec2(out, &mut k, line_count.max(1));
    append_bytes(out, &mut k, b" Col ");
    append_dec2(out, &mut k, cur_col.saturating_add(1));
    append_bytes(out, &mut k, if is_md { b" [MD]" } else { b" [BL]" });
    let sfx: &[u8] = if focus_editor {
        b" | Tab:shell Ctrl+R:run Super+L:lock"
    } else {
        b" | Tab:edit Ctrl+R:run Super+L:lock"
    };
    append_bytes(out, &mut k, sfx);
    k
}

fn format_clock_hms(hms: u32, out: &mut [u8; 8]) {
    let hh = ((hms >> 16) & 0xFF).min(23) as u8;
    let mm = ((hms >> 8) & 0xFF).min(59) as u8;
    let ss = (hms & 0xFF).min(59) as u8;
    out[0] = b'0'.wrapping_add(hh / 10);
    out[1] = b'0'.wrapping_add(hh % 10);
    out[2] = b':';
    out[3] = b'0'.wrapping_add(mm / 10);
    out[4] = b'0'.wrapping_add(mm % 10);
    out[5] = b':';
    out[6] = b'0'.wrapping_add(ss / 10);
    out[7] = b'0'.wrapping_add(ss % 10);
}

#[inline(never)]
fn fill_editor_span(
    strip: &mut [u32],
    x0: usize,
    y: usize,
    cmd: &[u8],
    left: RectU,
    run_pill: Option<RectU>,
    flags: u32,
    ed_stat: &[u8],
) {
    let hdr_h = 34usize;
    let row_h = if left.h >= 960 { 28usize } else { 20usize };
    let ly = y.saturating_sub(left.y);
    let focus_ed = (flags & FL_FOCUS_EDITOR) != 0;
    let ed_bd = if focus_ed { PAL_ACCENT } else { PAL_BORDER };
    let cur_line = r_u32(cmd, 128) as usize;
    let cur_col = r_u32(cmd, 132) as usize;
    let err_line = r_u32(cmd, 136) as usize;
    let line_count = (r_u32(cmd, 124) as usize).min(EDIT_MAX_LINES);
    let is_md = is_markdown_name(cmd);
    let body_top = hdr_h.wrapping_add(12);
    let body_bot = left.h.saturating_sub(32);
    let body_h = body_bot.saturating_sub(body_top);
    let vis_rows = (body_h / row_h).max(1);
    let scroll_top = if cur_line >= vis_rows {
        cur_line.saturating_sub(vis_rows.saturating_sub(1))
    } else {
        0
    };
    let show_sb = line_count > vis_rows && body_h >= 24;
    let (sb_y0, sb_y1) = if show_sb {
        let th = (body_h.wrapping_mul(vis_rows) / line_count).max(18).min(body_h);
        let max_top = line_count.saturating_sub(vis_rows).max(1);
        let track = body_h.saturating_sub(th);
        let sy = body_top.wrapping_add(scroll_top.wrapping_mul(track) / max_top);
        (sy, sy.wrapping_add(th))
    } else {
        (0, 0)
    };
    let n = strip.len();

    let mut i = 0usize;
    while i < n {
        let x = x0.wrapping_add(i);
        if x >= left.x && x < left.x1() {
            let lx = x.wrapping_sub(left.x);
            let col = if ly == 0 || (focus_ed && ly == 1) {
                ed_bd
            } else if ly == left.h.saturating_sub(1) || lx == 0 || lx == left.w.saturating_sub(1) {
                ed_bd
            } else if ly < hdr_h {
                if ly == hdr_h.wrapping_sub(1) { PAL_BORDER } else { PAL_HDR_BG }
            } else if ly >= left.h.saturating_sub(28) {
                if ly == left.h.saturating_sub(28) { PAL_BORDER } else { PAL_STATUS_BG }
            } else if show_sb && lx >= left.w.saturating_sub(7) && lx <= left.w.saturating_sub(4) && ly >= body_top && ly < body_bot {
                if ly >= sb_y0 && ly < sb_y1 { PAL_ACCENT } else { PAL_GUTTER_LINE }
            } else if lx == 46 {
                PAL_GUTTER_LINE
            } else if ly >= body_top && ly < body_bot {
                let lidx = scroll_top.wrapping_add(ly.wrapping_sub(body_top) / row_h);
                if err_line != 0 && lidx.wrapping_add(1) == err_line {
                    0x0030_1416
                } else if focus_ed && lidx == cur_line {
                    PAL_ACTIVE_ROW
                } else {
                    PAL_PANE_BG
                }
            } else {
                PAL_PANE_BG
            };
            set_px(strip, i, col);
        }
        i = i.wrapping_add(1);
    }

    let (tx0, tstrip) = clip_strip_mut(strip, x0, left.x.wrapping_add(2), left.x1().saturating_sub(2));
    if tstrip.is_empty() {
        return;
    }

    if y < left.y.wrapping_add(hdr_h) {
        let raw_len = (r_u32(cmd, 140) as usize).min(20);
        let mut tbuf = [0u8; 22];
        let mut tn = 0usize;
        while tn < raw_len {
            if let Some(slot) = tbuf.get_mut(tn) {
                *slot = r_u8(cmd, 144usize.wrapping_add(tn));
            }
            tn = tn.wrapping_add(1);
        }
        if (flags & FL_EDIT_UNSAVED) != 0 {
            if let Some(slot) = tbuf.get_mut(tn) {
                *slot = b'*';
                tn = tn.wrapping_add(1);
            }
        }
        draw_text_into_strip(tstrip, tx0, y, left.x.wrapping_add(18), left.y.wrapping_add(8), subslice(&tbuf, 0, tn), COL_IVORY);
        if let Some(rp) = run_pill {
            draw_text_into_strip(
                tstrip,
                tx0,
                y,
                rp.x.wrapping_add(16),
                rp.y.wrapping_add(8),
                b"Ctrl+R run",
                if focus_ed { PAL_ACCENT } else { COL_MUTED },
            );
        }
    } else if y >= left.y1().saturating_sub(26) {
        draw_text_into_strip(
            tstrip,
            tx0,
            y,
            left.x.wrapping_add(16),
            left.y1().saturating_sub(22),
            ed_stat,
            COL_MUTED,
        );
    } else if y >= left.y.wrapping_add(body_top) && y < left.y.wrapping_add(body_bot) {
        let rel = y.wrapping_sub(left.y.wrapping_add(body_top));
        let vrow = rel / row_h;
        let lidx = scroll_top.wrapping_add(vrow);
        if lidx < line_count {
            let row_y = left.y.wrapping_add(body_top).wrapping_add(vrow.wrapping_mul(row_h));
            let num = lidx.wrapping_add(1).min(99);
            let ln = [b'0'.wrapping_add((num / 10) as u8), b'0'.wrapping_add((num % 10) as u8)];
            let ln_fg = if focus_ed && lidx == cur_line { PAL_ACCENT } else { COL_DIM };
            draw_text_into_strip(tstrip, tx0, y, left.x.wrapping_add(14), row_y, &ln, ln_fg);
            let clen = (r_u8(cmd, 256usize.wrapping_add(lidx)) as usize).min(EDIT_MAX_COLS);
            let row_off = 288usize.wrapping_add(lidx.wrapping_mul(EDIT_MAX_COLS));
            let code = subslice(cmd, row_off, clen);
            let col = if err_line != 0 && lidx.wrapping_add(1) == err_line {
                COL_WHITE
            } else {
                line_color_for_code(code, is_md)
            };
            draw_text_into_strip(tstrip, tx0, y, left.x.wrapping_add(58), row_y, code, col);
            if focus_ed && lidx == cur_line && y >= row_y.wrapping_add(1) && y < row_y.wrapping_add(GLYPH_H.wrapping_sub(1)) {
                let cx = left.x.wrapping_add(58).wrapping_add(cur_col.wrapping_mul(GLYPH_W));
                fill_caret_span(tstrip, tx0, cx, PAL_ACCENT);
                if cur_col < code.len() {
                    let ch_slice = subslice(code, cur_col, 1);
                    draw_text_into_strip(tstrip, tx0, y, cx, row_y, ch_slice, PAL_PANE_BG);
                }
            }
        }
    }
}

#[inline(never)]
fn fill_shell_span(
    strip: &mut [u32],
    x0: usize,
    y: usize,
    cmd: &[u8],
    shell: RectU,
    flags: u32,
    clock_hms: u32,
) {
    let hdr_h = 34usize;
    let ly = y.saturating_sub(shell.y);
    let focus_shell = (flags & FL_FOCUS_EDITOR) == 0;
    let sh_bd = if focus_shell { PAL_ACCENT } else { PAL_BORDER };
    let n = strip.len();

    let mut i = 0usize;
    while i < n {
        let x = x0.wrapping_add(i);
        if x >= shell.x && x < shell.x1() {
            let lx = x.wrapping_sub(shell.x);
            let col = if ly == 0 || (focus_shell && ly == 1) {
                sh_bd
            } else if ly == shell.h.saturating_sub(1) || lx == 0 || lx == shell.w.saturating_sub(1) {
                sh_bd
            } else if ly < hdr_h {
                if ly == hdr_h.wrapping_sub(1) { PAL_BORDER } else { PAL_HDR_BG }
            } else {
                PAL_SHELL_BG
            };
            set_px(strip, i, col);
        }
        i = i.wrapping_add(1);
    }

    let (tx0, tstrip) = clip_strip_mut(strip, x0, shell.x.wrapping_add(2), shell.x1().saturating_sub(2));
    if tstrip.is_empty() {
        return;
    }

    if y < shell.y.wrapping_add(hdr_h) {
        draw_text_into_strip(tstrip, tx0, y, shell.x.wrapping_add(16), shell.y.wrapping_add(8), b"terminal", COL_IVORY);
        if (flags & FL_CLOCK_VALID) != 0 && shell.w >= 260 {
            let mut cbuf = [0u8; 8];
            format_clock_hms(clock_hms, &mut cbuf);
            draw_text_into_strip(tstrip, tx0, y, shell.x1().saturating_sub(148), shell.y.wrapping_add(8), &cbuf, COL_MUTED);
        }
        let last_err = (flags & FL_LAST_RUN_ERR) != 0;
        let st_txt: &[u8] = if last_err { b"err" } else { b"ok" };
        let st_fg = if last_err { COL_REJECT_BG } else { COL_SAGE };
        draw_text_into_strip(tstrip, tx0, y, shell.x1().saturating_sub(48), shell.y.wrapping_add(8), st_txt, st_fg);
    } else if y >= shell.y.wrapping_add(hdr_h.wrapping_add(14)) && y < shell.y1().saturating_sub(10) {
        let sy0 = shell.y.wrapping_add(hdr_h.wrapping_add(14));
        let sx = shell.x.wrapping_add(18);
        let rh = if shell.h >= 420 { 28usize } else { 22usize };
        let shell_cnt = (r_u32(cmd, 168) as usize).min(SHELL_LOG_LINES);
        let mut li = 0usize;
        while li < shell_cnt {
            let row_y = sy0.wrapping_add(li.wrapping_mul(rh));
            if y >= row_y && y < row_y.wrapping_add(GLYPH_H) {
                let sl_len = (r_u8(cmd, 2372usize.wrapping_add(li)) as usize).min(SHELL_LINE_CAP);
                let sl_off = 2384usize.wrapping_add(li.wrapping_mul(SHELL_LINE_CAP));
                let txt = subslice(cmd, sl_off, sl_len);
                let sl_col = r_u32(cmd, 2336usize.wrapping_add(li.wrapping_mul(4)));
                if starts_with_bytes(txt, b"createos> ") {
                    draw_text_into_strip(tstrip, tx0, y, sx, row_y, b"createos> ", PAL_ACCENT);
                    let rest = subslice(txt, 10, txt.len().saturating_sub(10));
                    draw_text_into_strip(tstrip, tx0, y, sx.wrapping_add(100), row_y, rest, COL_IVORY);
                } else {
                    draw_text_into_strip(tstrip, tx0, y, sx, row_y, txt, shell_line_color(txt, sl_col));
                }
            }
            li = li.wrapping_add(1);
        }
        let py = sy0.wrapping_add(rh.wrapping_mul(10));
        if y >= py && y < py.wrapping_add(GLYPH_H) {
            let tlen = (r_u32(cmd, 172) as usize).min(SHELL_LINE_CAP);
            let typed = subslice(cmd, 176, tlen);
            draw_text_into_strip(tstrip, tx0, y, sx, py, b"createos> ", PAL_ACCENT);
            draw_text_into_strip(tstrip, tx0, y, sx.wrapping_add(100), py, typed, COL_IVORY);
            let caret_x = sx.wrapping_add(100).wrapping_add(typed.len().wrapping_mul(GLYPH_W)).wrapping_add(2);
            if y >= py.wrapping_add(2) && y < py.wrapping_add(GLYPH_H.wrapping_sub(2)) {
                let caret_col = if focus_shell { PAL_ACCENT } else { PAL_BORDER };
                fill_caret_span(tstrip, tx0, caret_x, caret_col);
            }
        }
    }
}

#[inline(never)]
fn overlay_r3_tile_in_strip(
    strip: &mut [u32],
    x0: usize,
    y: usize,
    vp: RectU,
    cmd: &[u8],
    flags: u32,
) {
    let valid = (flags & FL_R3_TILE_VALID) != 0;
    let faulted = (flags & FL_R3_TILE_FAULTED) != 0;
    if !valid && !faulted {
        return;
    }
    let hdr_h = 34usize;
    let body_y0 = vp.y.wrapping_add(hdr_h);
    let body_h = vp.h.saturating_sub(hdr_h);
    let (sx_shift, scale_y, tw, th) = if vp.w >= 580 && body_h >= 160 {
        (1usize, 2usize, R3_TILE_W * 2, R3_TILE_H * 2)
    } else {
        (0usize, 1usize, R3_TILE_W, R3_TILE_H)
    };
    let tx0 = vp.x.wrapping_add(vp.w.saturating_sub(tw) >> 1);
    let ty0 = body_y0.wrapping_add(body_h.saturating_sub(th) >> 1);

    let cap_y = ty0.saturating_sub(26);
    if cap_y >= body_y0.wrapping_add(4) && y >= cap_y && y < cap_y.wrapping_add(GLYPH_H) {
        if faulted {
            draw_text_into_strip(strip, x0, y, tx0, cap_y, b"output paused - run: disp recover", COL_REJECT_BG);
        } else {
            draw_text_into_strip(strip, x0, y, tx0, cap_y, b"live output", COL_DIM);
        }
    }

    if y < ty0 || y >= ty0.wrapping_add(th) || y >= vp.y1() {
        return;
    }
    let x1 = x0.wrapping_add(strip.len());
    let tx1 = tx0.wrapping_add(tw).min(vp.x1());
    if tx1 <= x0 || tx0 >= x1 {
        return;
    }
    let xs = tx0.max(x0).max(vp.x);
    let xe = tx1.min(x1);
    if xs >= xe {
        return;
    }
    if faulted {
        let on_top_bot = y == ty0 || y.wrapping_add(1) == ty0.wrapping_add(th);
        let mut px = xs;
        while px < xe {
            let on_edge = on_top_bot || px == tx0 || px.wrapping_add(1) == tx1;
            set_px(strip, px.wrapping_sub(x0), if on_edge { COL_REJECT_BG } else { 0x0024_1114 });
            px = px.wrapping_add(1);
        }
        draw_text_into_strip(strip, x0, y, tx0.wrapping_add(16), ty0.wrapping_add(18), b"display process paused", COL_IVORY);
        if th >= 80 {
            draw_text_into_strip(strip, x0, y, tx0.wrapping_add(16), ty0.wrapping_add(44), b"type: disp recover", COL_AMBER);
        }
        return;
    }
    let ty = if scale_y == 2 { y.wrapping_sub(ty0) >> 1 } else { y.wrapping_sub(ty0) };
    if ty >= R3_TILE_H {
        return;
    }
    let row_off = ty.wrapping_mul(R3_TILE_W);
    let mut px = xs;
    while px < xe {
        let tx = px.wrapping_sub(tx0) >> sx_shift;
        if tx < R3_TILE_W {
            let idx = row_off.wrapping_add(tx);
            let boff = R3_TILE_OFFSET.wrapping_add(idx << 2);
            set_px(strip, px.wrapping_sub(x0), r_u32(cmd, boff));
        }
        px = px.wrapping_add(1);
    }
}

#[inline(never)]
fn fill_viewport_span(
    strip: &mut [u32],
    x0: usize,
    y: usize,
    vp: RectU,
    wm_pill: Option<RectU>,
    cmd: &[u8],
    flags: u32,
) {
    let hdr_h = 34usize;
    let ly = y.saturating_sub(vp.y);
    let n = strip.len();

    let mut i = 0usize;
    while i < n {
        let x = x0.wrapping_add(i);
        if x >= vp.x && x < vp.x1() {
            let lx = x.wrapping_sub(vp.x);
            let col = if ly == 0 || ly == vp.h.saturating_sub(1) || lx == 0 || lx == vp.w.saturating_sub(1) {
                PAL_BORDER
            } else if ly < hdr_h {
                if ly == hdr_h.wrapping_sub(1) { PAL_BORDER } else { PAL_HDR_BG }
            } else {
                PAL_SHELL_BG
            };
            set_px(strip, i, col);
        }
        i = i.wrapping_add(1);
    }

    if y < vp.y.wrapping_add(hdr_h) {
        draw_text_into_strip(strip, x0, y, vp.x.wrapping_add(16), vp.y.wrapping_add(8), b"output", COL_IVORY);
        if let Some(wp) = wm_pill {
            let preset = (flags >> 1) & 3;
            draw_text_into_strip(strip, x0, y, wp.x.wrapping_add(10), wp.y.wrapping_add(8), layout_label_bytes(preset), COL_MUTED);
        }
    } else {
        overlay_r3_tile_in_strip(strip, x0, y, vp, cmd, flags);
    }
}

#[inline(never)]
fn overlay_cursor_in_strip(strip: &mut [u32], x0: usize, y: usize, cursor: Option<(usize, usize)>) {
    if y < TRUSTED_BAR_H {
        return;
    }
    let Some((cx, cy)) = cursor else {
        return;
    };
    if y < cy || y >= cy.wrapping_add(CURSOR_H) {
        return;
    }
    let sx1 = x0.wrapping_add(strip.len());
    if cx.wrapping_add(CURSOR_W) <= x0 || cx >= sx1 {
        return;
    }
    let row = y.wrapping_sub(cy);
    let edge = CURSOR_EDGE.get(row).copied().unwrap_or(0);
    let fill = CURSOR_FILL.get(row).copied().unwrap_or(0);
    let xs = if cx > x0 { cx } else { x0 };
    let xe = cx.wrapping_add(CURSOR_W).min(sx1);
    let mut px = xs;
    while px < xe {
        let shift = (CURSOR_W.wrapping_sub(1)).wrapping_sub(px.wrapping_sub(cx));
        let bit = 1u16.wrapping_shl(shift as u32);
        if (edge & bit) != 0 {
            set_px(strip, px.wrapping_sub(x0), 0x0007_090D);
        } else if (fill & bit) != 0 {
            set_px(strip, px.wrapping_sub(x0), COL_WHITE);
        }
        px = px.wrapping_add(1);
    }
}

#[inline(never)]
pub fn render_workspace_band(cmd: &[u8], out: &mut [u32]) -> (usize, u32) {
    let sw = r_u32(cmd, 4) as usize;
    let sh = r_u32(cmd, 8) as usize;
    let bx0 = r_u32(cmd, 12) as usize;
    let by0 = r_u32(cmd, 16) as usize;
    let bw = r_u32(cmd, 20) as usize;
    let bh = r_u32(cmd, 24) as usize;
    let flags = r_u32(cmd, 28);

    if bw == 0 || bh == 0 || by0 < TRUSTED_BAR_H || bx0.saturating_add(bw) > sw || by0.saturating_add(bh) > sh {
        return (0, 0);
    }
    let total = match bw.checked_mul(bh) {
        Some(v) if v <= out.len() => v,
        _ => return (0, 0),
    };

    let left = r_rect(cmd, 32);
    let vp = r_rect(cmd, 48);
    let shell = r_rect(cmd, 64);
    let run_pill = if (flags & FL_HAS_RUN_PILL) != 0 { Some(r_rect(cmd, 80)) } else { None };
    let wm_pill = if (flags & FL_HAS_WM_PILL) != 0 { Some(r_rect(cmd, 96)) } else { None };
    let cursor = if (flags & FL_CURSOR_VIS) != 0 {
        Some((r_u32(cmd, 112) as usize, r_u32(cmd, 116) as usize))
    } else {
        None
    };
    let clock_hms = r_u32(cmd, 120);

    let mut ed_stat = [0u8; 72];
    let ed_stat_len = build_editor_status(
        r_u32(cmd, 128) as usize,
        (r_u32(cmd, 124) as usize).min(EDIT_MAX_LINES),
        r_u32(cmd, 132) as usize,
        (flags & FL_FOCUS_EDITOR) != 0,
        is_markdown_name(cmd),
        &mut ed_stat,
    );
    let ed_stat_slice = subslice(&ed_stat, 0, ed_stat_len);

    let bx1 = bx0.wrapping_add(bw);
    let mut row = 0usize;
    let mut digest = 0x811C_9DC5u32;
    while row < bh {
        let y = by0.wrapping_add(row);
        let off = row.wrapping_mul(bw);
        let Some(strip) = out.get_mut(off..off.wrapping_add(bw)) else {
            break;
        };
        let mut i = 0usize;
        while i < bw {
            set_px(strip, i, PAL_WORK_BG);
            i = i.wrapping_add(1);
        }
        if left.w > 0 && y >= left.y && y < left.y1() && bx1 > left.x && bx0 < left.x1() {
            fill_editor_span(strip, bx0, y, cmd, left, run_pill, flags, ed_stat_slice);
        }
        if vp.w > 0 && y >= vp.y && y < vp.y1() && bx1 > vp.x && bx0 < vp.x1() {
            fill_viewport_span(strip, bx0, y, vp, wm_pill, cmd, flags);
        }
        if shell.w > 0 && y >= shell.y && y < shell.y1() && bx1 > shell.x && bx0 < shell.x1() {
            fill_shell_span(strip, bx0, y, cmd, shell, flags, clock_hms);
        }
        overlay_cursor_in_strip(strip, bx0, y, cursor);
        let p0 = strip.first().copied().unwrap_or(0);
        let p1 = strip.last().copied().unwrap_or(0);
        digest = digest.rotate_left(5) ^ p0 ^ p1;
        row = row.wrapping_add(1);
    }
    (total, digest)
}
