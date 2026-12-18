//! Phase 18D Ring-0 `DisplayGate` + Unprivileged Ring-3 `Dom 2 (LockArt)` Driver
//! (`#![forbid(unsafe_code)]`).
//!
//! Security boundary:
//!   - ALL Matrix Cloud Storm physics, clouds, rain streams, word/glyph pools, water waves,
//!     jagged lightning bolts, and 3D `CreateOS` title rendering execute strictly in **unprivileged
//!     Ring-3 (`Dom 2`, `CPL=3, CS=0x33`)** loaded from the flat Verus-validated `R3B1` bundle
//!     (`LOCKART_R3_BUNDLE`, `.rodata` — ZERO Ring-0 `.text`!).
//!   - Ring-3 `Dom 2` has ZERO keyboard/HID, ZERO secrets, ZERO TPM, ZERO NVMe, ZERO GOP MMIO,
//!     `U_RX` `.text`, `U_RO+NX` `.rdata` + `CMD_VA`, `U_RW+NX` `.bss` + `stack` + `OUT_VA`
//!     with `P=0` guard pages around every segment, and executes under hardware LAPIC preemption.
//!   - Ring-0 `DisplayGate` (this module) owns ONLY:
//!       1. The `36 px` Layer-0 `TrustedBar` (`y < 36`)
//!       2. The blind zero-feedback `Welcome to CreateOS` / `password: _` prompt & status banner
//!       3. The clipped dirty-cell blitter strictly enforcing `y >= 36` AND `!in_prompt_box`
//!       4. Fail-closed fault quarantine (`#PF`/`#GP`/`#UD`/timeout -> scrub `Dom 2` + pure black sky)
#![forbid(unsafe_code)]

use kernel_hal::cpu::{halt_with_fatal, log_dec, log_hex, log_str};
use kernel_hal::prod_kpti::ProdDomainRegs;
use kernel_hal::types::ProdRuntime;
use prod_display_v2::{DisplayRect, DOM_LOCKART, TRUSTED_BAR_H};

use crate::glyphs_v2::{blend4, glyph_alpha4, GLYPH_H, GLYPH_W};
use crate::surface_v2::{
    build_pill_u64, draw_text_into_strip, fill_ws_rect, paint_trusted_bar, present_ws_strip_fmt,
    with_paint_strip, LockBanner, LockViewInfo, COL_DIM, COL_LOCK_BG, COL_MUTED, COL_REJECT_BG,
    STRIP_W,
};

pub const MAX_COLS: usize = 128;
pub const MAX_ROWS: usize = 48;
pub const MAX_CELLS: usize = MAX_COLS * MAX_ROWS; // 6,144 u64 words = 48 KiB

// Build-packed, 0-reloc, 0-import, 0-SIMD, 0-priv-op Ring-3 `Dom 2 (LockArt)` R3B1 bundle (`.rdata`).
pub static LOCKART_R3_BUNDLE: &[u8] = &r3_lockart_blob::LOCKART_R3_BUNDLE;

const VEC_SYSCALL: u64 = 0x80;
const VEC_PF: u64 = 14;
const CMD_RESET_RENDER: u32 = 0;
const CMD_STEP_RENDER: u32 = 1;
const CMD_PROBE_WX_FAULT: u32 = 2;
const CMD_PROBE_RO_FAULT: u32 = 3;

// Cell render flags packed in bits 56..63.
const FL_TOP_RIM: u8 = 1 << 0;
const FL_LEFT_RIM: u8 = 1 << 1;
const FL_SHADOW_EDGE: u8 = 1 << 2;
const FL_SPLASH: u8 = 1 << 3;

const COL_M_BRIGHT: u32 = 0x0038_E876;
const COL_M_MID: u32 = 0x0012_803E;
const COL_WATER_FOAM: u32 = 0x005E_F098;

// Matrix 1999 CRT phosphor prompt & glowing block cursor colors.
const COL_MATRIX_TEXT: u32 = 0x00A6_FFC4;
const COL_MATRIX_PROMPT: u32 = 0x005C_BE82;
const COL_MATRIX_CARET_CORE: u32 = 0x00E4_FFEE;
const COL_MATRIX_CARET_RIM: u32 = 0x0034_F082;
const COL_MATRIX_CARET_HALO: u32 = 0x000E_542B;

const WELCOME_LINE: &[u8] = b"Welcome to CreateOS";

#[derive(Copy, Clone)]
pub struct StormGeom {
    pub sw: usize,
    pub sh: usize,
    pub cell_w: usize,
    pub cell_h: usize,
    pub cols: usize,
    pub rows: usize,
    pub grid_x0: usize,
    pub grid_y0: usize,
    pub lock_tx: usize,
    pub welcome_y: usize,
    pub prompt_y: usize,
    pub status_y: usize,
}

#[inline(always)]
fn udiv_usize(a: usize, b: usize) -> usize {
    match a.checked_div(b) {
        Some(v) => v,
        None => 0,
    }
}

pub fn compute_storm_geom(sw_u32: u32, sh_u32: u32) -> StormGeom {
    let sw = sw_u32 as usize;
    let sh = sh_u32 as usize;
    let top_min = TRUSTED_BAR_H as usize;
    let avail_h = sh.saturating_sub(top_min);
    let cell_h = (avail_h / MAX_ROWS).max(16).min(STRIP_W);
    let min_cw = (sw + MAX_COLS - 1) / MAX_COLS;
    let cell_w = (sw / 96).min(cell_h).max(min_cw).max(cell_h / 2).max(10).min(STRIP_W);
    let cols = udiv_usize(sw, cell_w).min(MAX_COLS).max(1);
    let rows = udiv_usize(avail_h, cell_h).min(MAX_ROWS).max(1);
    let grid_x0 = sw.saturating_sub(cols * cell_w) / 2;
    let grid_y0 = sh.saturating_sub(rows * cell_h).max(top_min);

    let lock_tx = if sw >= 380 { 72usize + sw.saturating_sub(2560) / 2 } else { 12usize };
    let welcome_y = ((sh * 65) / 100).min(sh.saturating_sub(88)).max(top_min + 8);
    let prompt_y = welcome_y + 34;
    let status_y = prompt_y + 30;

    StormGeom {
        sw,
        sh,
        cell_w,
        cell_h,
        cols,
        rows,
        grid_x0,
        grid_y0,
        lock_tx,
        welcome_y,
        prompt_y,
        status_y,
    }
}

/// Hard Ring-0 `DisplayGate` exclusion clip: untrusted Ring-3 `Dom 2` cells can NEVER
/// overwrite any pixel inside the trusted authentication prompt box!
#[inline(always)]
fn in_prompt_box(g: &StormGeom, c: usize, r: usize) -> bool {
    let px = g.grid_x0 + c * g.cell_w;
    let py = g.grid_y0 + r * g.cell_h;
    let x0 = g.lock_tx.saturating_sub(24);
    let x1 = g.lock_tx + 380;
    let y0 = g.welcome_y.saturating_sub(18);
    let y1 = g.status_y + GLYPH_H + 18;
    px + g.cell_w > x0 && px < x1 && py + g.cell_h > y0 && py < y1
}

#[inline(never)]
fn lerp_rgb(a: u32, b: u32, t256: u32) -> u32 {
    let t = if t256 > 256 { 256 } else { t256 };
    let inv = 256 - t;
    let r = ((((a >> 16) & 0xFF) * inv + ((b >> 16) & 0xFF) * t) >> 8) & 0xFF;
    let g = ((((a >> 8) & 0xFF) * inv + ((b >> 8) & 0xFF) * t) >> 8) & 0xFF;
    let bl = (((a & 0xFF) * inv + (b & 0xFF) * t) >> 8) & 0xFF;
    (r << 16) | (g << 8) | bl
}

#[inline(never)]
fn fill_u32_slice(dst: &mut [u32], col: u32) {
    let mut i = 0usize;
    while i < dst.len() {
        dst[i] = col;
        i += 1;
    }
}

#[inline(never)]
fn blit_single_cell(rt: &ProdRuntime, g: &StormGeom, c: usize, r: usize, packed: u64) {
    let bg = (packed & 0x00FF_FFFF) as u32;
    let fg = ((packed >> 24) & 0x00FF_FFFF) as u32;
    let ch = ((packed >> 48) & 0xFF) as u8;
    let flags = ((packed >> 56) & 0xFF) as u8;

    let x0 = g.grid_x0 + c * g.cell_w;
    let y0 = g.grid_y0 + r * g.cell_h;
    if y0 < TRUSTED_BAR_H as usize || x0 + g.cell_w > g.sw || y0 + g.cell_h > g.sh {
        return;
    }

    let cw = g.cell_w.min(STRIP_W);
    let gx_off = g.cell_w.saturating_sub(GLYPH_W) / 2;
    let gy_off = g.cell_h.saturating_sub(GLYPH_H) / 2;

    with_paint_strip(|row_buf| {
        let mut dy = 0usize;
        while dy < g.cell_h {
            fill_u32_slice(&mut row_buf[..cw], bg);
            if (flags & FL_TOP_RIM) != 0 && dy < 2 {
                fill_u32_slice(&mut row_buf[..cw], lerp_rgb(bg, COL_M_BRIGHT, 140));
            }
            if (flags & FL_LEFT_RIM) != 0 && cw >= 2 {
                let rim = lerp_rgb(bg, COL_M_MID, 160);
                row_buf[0] = rim;
                row_buf[1] = rim;
            }
            if (flags & FL_SHADOW_EDGE) != 0 {
                let edge = lerp_rgb(bg, COL_M_MID, 60);
                if dy + 1 == g.cell_h {
                    fill_u32_slice(&mut row_buf[..cw], edge);
                } else if cw >= 1 {
                    row_buf[cw - 1] = edge;
                }
            }
            if (flags & FL_SPLASH) != 0 && dy + 3 >= g.cell_h && cw > 2 {
                fill_u32_slice(&mut row_buf[1..cw - 1], COL_WATER_FOAM);
            }
            if ch > b' ' && dy >= gy_off && dy < gy_off + GLYPH_H {
                let gy = dy - gy_off;
                let mut gx = 0usize;
                while gx < GLYPH_W && gx_off + gx < cw {
                    let a = glyph_alpha4(ch, gx, gy);
                    if a > 0 {
                        row_buf[gx_off + gx] = blend4(row_buf[gx_off + gx], fg, a);
                    }
                    gx += 1;
                }
            }
            let _ = present_ws_strip_fmt(rt, x0 as u32, (y0 + dy) as u32, &mut row_buf[..cw]);
            dy += 1;
        }
    });
}

/// Thin Ring-0 supervisor handle for unprivileged Ring-3 `Dom 2 (LockArt)`.
/// Holds ZERO storm state (all clouds/rain/waves/logo state live in Ring-3 `Dom 2` `.bss`!).
#[derive(Copy, Clone)]
pub struct LockArtR3Driver {
    regs: ProdDomainRegs,
    active: bool,
    tick: u32,
    last_caret_on: bool,
    faulted: bool,
}

pub static EMPTY_LOCKART_R3_OPT: Option<LockArtR3Driver> = Some(LockArtR3Driver::const_new());

#[inline(never)]
fn write_lockart_cmd(rt: &ProdRuntime, cmd: u32, sw: u32, sh: u32, seed: u32, is_hyp: u32) -> bool {
    let mut buf = [0u8; 32];
    buf[0..4].copy_from_slice(&cmd.to_le_bytes());
    buf[4..8].copy_from_slice(&sw.to_le_bytes());
    buf[8..12].copy_from_slice(&sh.to_le_bytes());
    buf[12..16].copy_from_slice(&seed.to_le_bytes());
    buf[16..20].copy_from_slice(&is_hyp.to_le_bytes());
    rt.write_prod_mp_cmd(DOM_LOCKART, 0, &buf)
}

impl LockArtR3Driver {
    pub const fn const_new() -> Self {
        Self {
            regs: ProdDomainRegs::zeroed(),
            active: false,
            tick: 0,
            last_caret_on: true,
            faulted: false,
        }
    }

    #[inline(never)]
    pub fn scrub(&mut self, rt: &ProdRuntime) {
        self.active = false;
        self.faulted = false;
        let _ = rt.scrub_prod_mp_domain(DOM_LOCKART);
    }

    #[inline(never)]
    fn stage_fresh(&mut self, rt: &ProdRuntime) -> bool {
        self.faulted = false;
        self.tick = 0;
        self.last_caret_on = true;
        if rt.stage_prod_domain_mp(DOM_LOCKART, LOCKART_R3_BUNDLE, &mut self.regs) {
            self.active = true;
            true
        } else {
            self.active = false;
            self.faulted = true;
            false
        }
    }

    /// Executes one Ring-3 `Dom 2` quantum under LAPIC preemption and blits ONLY changed cells
    /// strictly inside `y >= 36` and strictly outside the trusted prompt box.
    #[inline(never)]
    pub fn step_and_present(
        &mut self,
        rt: &ProdRuntime,
        cmd: u32,
        seed: u32,
        prev_cells: &mut [u64; MAX_CELLS],
        cur_cells: &mut [u64; MAX_CELLS],
        force_full: bool,
    ) {
        if cmd == CMD_RESET_RENDER && !self.stage_fresh(rt) {
            return;
        }
        if self.faulted || !self.active {
            return;
        }
        let sw = rt.info().gop.h_res;
        let sh = rt.info().gop.v_res;
        let is_hyp = if rt.info().features.is_hypervisor { 1u32 } else { 0u32 };
        if !write_lockart_cmd(rt, cmd, sw, sh, seed, is_hyp) {
            self.scrub(rt);
            self.faulted = true;
            return;
        }

        rt.run_prod_domain(&mut self.regs);
        if self.regs.trap_vec() != VEC_SYSCALL || self.regs.rax() != 0 {
            let tv = self.regs.trap_vec();
            let te = self.regs.trap_err();
            let tc = self.regs.trap_cr2();
            self.scrub(rt);
            self.faulted = true;
            log_str("PROD_LOCKART_R3: QUARANTINED vec=");
            log_dec(tv);
            log_str(" err=");
            log_dec(te);
            log_str(" cr2=");
            log_hex(tc);
            log_str("\n");
            return;
        }

        self.tick = self.regs.rdi() as u32;
        let copied = rt.copy_prod_mp_out_words(DOM_LOCKART, cur_cells);
        if copied < MAX_CELLS {
            return;
        }

        let g = compute_storm_geom(sw, sh);
        let mut any_drawn = false;
        let mut r = 0usize;
        while r < g.rows {
            let mut c = 0usize;
            while c < g.cols {
                let idx = r * MAX_COLS + c;
                let next_w = cur_cells[idx];
                if force_full || prev_cells[idx] != next_w {
                    prev_cells[idx] = next_w;
                    if !in_prompt_box(&g, c, r) {
                        blit_single_cell(rt, &g, c, r, next_w);
                        any_drawn = true;
                    }
                }
                c += 1;
            }
            r += 1;
        }
        if any_drawn {
            rt.flush_prod_fb();
        }
    }
}

#[inline(never)]
fn mp_exec_cmd(rt: &ProdRuntime, regs: &mut ProdDomainRegs, cmd: u32, sw: u32, sh: u32, seed: u32, is_hyp: u32) -> bool {
    if !write_lockart_cmd(rt, cmd, sw, sh, seed, is_hyp) {
        return false;
    }
    rt.run_prod_domain(regs);
    true
}

/// Phase 18D Boot-A Live Multi-Page Ring-3 Loader & Hardware `W^X` / `U_RO` Enforcement Proof:
///   1. Stages real compiled `LOCKART_R3_BUNDLE` (`R3B1`) into `Dom 2 (LockArt)`
///   2. Runs live `CPL=3` `reset+render` + `step+render` (`int 0x80` `SYS_YIELD_BEAT`), verifying
///      non-zero storm cells written across the `12`-page (`48 KiB`) output buffer
///   3. Proves live CPU `#PF (vec=14, err=7)` when `Dom 2` tries to write its own `U_RX` `.text` page
///   4. Proves live CPU `#PF (vec=14, err=7)` when `Dom 2` tries to write its `U_RO+NX` `CMD_VA` page
///   5. Scrubs & audits `Dom 2` revoked (`audit_prod_domain_pml4(2, true)`).
#[inline(never)]
pub fn run_prod_r3_mp_boot_check(rt: &ProdRuntime, scratch_cells: &mut [u64; MAX_CELLS]) {
    let plan = match hw_seal_v2::parse_and_validate_r3b1_pure(LOCKART_R3_BUNDLE) {
        Some(p) => p,
        None => halt_with_fatal("FATAL: Phase 18D R3B1 plan invalid\n"),
    };
    let mut regs = ProdDomainRegs::zeroed();
    if !rt.stage_prod_domain_mp(DOM_LOCKART, LOCKART_R3_BUNDLE, &mut regs) {
        halt_with_fatal("FATAL: Phase 18D stage_prod_domain_mp failed\n");
    }
    let ok0 = mp_exec_cmd(rt, &mut regs, CMD_RESET_RENDER, 1280, 800, 0x8B01_C4E5, 1)
        && regs.trap_vec() == VEC_SYSCALL && regs.rax() == 0 && regs.rsi() > 0;
    let cells0 = regs.rsi();
    let n_copied = rt.copy_prod_mp_out_words(DOM_LOCKART, scratch_cells);
    let mut non_zero = 0usize;
    let mut i = 0usize;
    while i < n_copied && i < MAX_CELLS {
        if scratch_cells[i] != 0 {
            non_zero += 1;
        }
        scratch_cells[i] = 0;
        i += 1;
    }
    // Phase 19A Simultaneous Multi-Domain Proof: stage & run `Dom 7 (Workspace)` WHILE `Dom 2`
    // stays resident (ZERO eviction!), verify exact rendered pixel + `P=0` guard `#PF 14/6`,
    // then resume `Dom 2` (`CMD_STEP_RENDER`) WITHOUT re-staging `Dom 2` (`tick == 1`)!
    let ws_probe = if ok0 {
        crate::surface_v2::run_workspace_r3_boot_probe(rt)
    } else {
        None
    };
    let ok1 = ok0 && ws_probe.is_some() && n_copied >= MAX_CELLS && non_zero >= 100
        && mp_exec_cmd(rt, &mut regs, CMD_STEP_RENDER, 1280, 800, 0x8B01_C4E5, 1)
        && regs.trap_vec() == VEC_SYSCALL && regs.rax() == 0 && regs.rdi() == 1;
    let wx_cr2 = hw_seal_v2::R3_MP_BASE_VA + ((plan.rx_slot as u64) << 12);
    let ok2 = ok1
        && mp_exec_cmd(rt, &mut regs, CMD_PROBE_WX_FAULT, 1280, 800, 0, 1)
        && regs.trap_vec() == VEC_PF && regs.trap_err() == 7 && regs.trap_cr2() == wx_cr2;
    let ro_cr2 = hw_seal_v2::R3_MP_BASE_VA + ((hw_seal_v2::R3_MP_CMD_SLOT as u64) << 12);
    let mut ok3 = false;
    if ok2 && rt.stage_prod_domain_mp(DOM_LOCKART, LOCKART_R3_BUNDLE, &mut regs) {
        ok3 = mp_exec_cmd(rt, &mut regs, CMD_PROBE_RO_FAULT, 1280, 800, 0, 1)
            && regs.trap_vec() == VEC_PF && regs.trap_err() == 7 && regs.trap_cr2() == ro_cr2;
    }
    if !ok3 || !rt.scrub_prod_mp_domain(DOM_LOCKART) {
        halt_with_fatal("FATAL: Phase 19A Dom 2+7 R3 MP boot check failed\n");
    }

    log_str("PROD_R3_MP: OK dom=2 rx=");
    log_dec(plan.rx_pages as u64);
    log_str("p ro=");
    log_dec(plan.ro_pages as u64);
    log_str("p rw=");
    log_dec(plan.rw_pages as u64);
    log_str("p stk=");
    log_dec(plan.stk_pages as u64);
    log_str("p out=");
    log_dec(plan.out_pages as u64);
    log_str("p pool=");
    log_dec(plan.total_pool_pages as u64);
    log_str("p cells=");
    log_dec(cells0);
    log_str(" nz=");
    log_dec(non_zero as u64);
    log_str(" wx_pf=14/7 ro_pf=14/7\n");
    if let Some((px, v, e)) = ws_probe {
        log_str("PROD_R3_MP_MULTI: OK dom2_kept=1 dom7_px=");
        log_hex(px as u64);
        log_str(" dom7_pf=");
        log_dec(v);
        log_str("/");
        log_dec(e);
        log_str(" arena_mib=8\n");
    }
}

#[inline(never)]
fn wait_ms_bare_metal(rt: &ProdRuntime, ms: u64) {
    if rt.info().features.is_hypervisor || ms == 0 {
        return;
    }
    let hz = rt.timer_report().tsc_hz;
    if hz < 1_000_000 {
        return;
    }
    let ticks = (hz / 1_000).saturating_mul(ms);
    let t0 = kernel_hal::cpu::rdtsc_serialized().raw();
    while kernel_hal::cpu::rdtsc_serialized().raw().wrapping_sub(t0) < ticks {
        core::hint::spin_loop();
    }
}

#[inline(never)]
fn draw_caret_into_strip(strip: &mut [u32], x0: usize, y: usize, cx: usize, cy: usize) {
    if y + 1 < cy || y >= cy + GLYPH_H + 1 {
        return;
    }
    let y_core = y >= cy + 1 && y < cy + GLYPH_H - 1;
    let y_rim = y >= cy && y < cy + GLYPH_H;
    let i0 = cx.saturating_sub(2).saturating_sub(x0);
    let i1 = (cx + 12).saturating_sub(x0).min(strip.len());
    let mut i = i0;
    while i < i1 {
        let px = x0 + i;
        strip[i] = if y_core && px >= cx && px < cx + 10 {
            COL_MATRIX_CARET_CORE
        } else if y_rim && px + 1 >= cx && px < cx + 11 {
            COL_MATRIX_CARET_RIM
        } else {
            COL_MATRIX_CARET_HALO
        };
        i += 1;
    }
}

#[inline(never)]
fn paint_welcome_prefix(rt: &ProdRuntime, g: &StormGeom, chars_shown: usize, cursor_on: bool) {
    let rx0 = g.lock_tx.saturating_sub(4);
    let rx1 = (g.lock_tx + (WELCOME_LINE.len() + 2) * GLYPH_W + 6).min(g.sw);
    let y0 = g.welcome_y.saturating_sub(2);
    let y1 = (g.welcome_y + GLYPH_H + 2).min(g.sh);
    if rx1 <= rx0 || y0 < TRUSTED_BAR_H as usize || y1 <= y0 {
        return;
    }
    let n = (rx1 - rx0).min(STRIP_W);
    let caret_x = g.lock_tx + chars_shown * GLYPH_W + 2;
    with_paint_strip(|strip| {
        let mut y = y0;
        while y < y1 {
            fill_u32_slice(&mut strip[..n], COL_LOCK_BG);
            if chars_shown > 0 && y >= g.welcome_y && y < g.welcome_y + GLYPH_H {
                let show = chars_shown.min(WELCOME_LINE.len());
                draw_text_into_strip(&mut strip[..n], rx0, y, g.lock_tx, g.welcome_y, &WELCOME_LINE[..show], COL_MATRIX_TEXT);
            }
            if cursor_on {
                draw_caret_into_strip(&mut strip[..n], rx0, y, caret_x, g.welcome_y);
            }
            let _ = present_ws_strip_fmt(rt, rx0 as u32, y as u32, &mut strip[..n]);
            y += 1;
        }
    });
    rt.flush_prod_fb();
}

/// Fast partial repaint of ONLY the blind `password: _` prompt and status line (`< 1 ms`).
#[inline(never)]
pub fn paint_storm_prompt(rt: &ProdRuntime, info: LockViewInfo) {
    let g = compute_storm_geom(rt.info().gop.h_res, rt.info().gop.v_res);
    let y0 = g.prompt_y.saturating_sub(2);
    let y1 = (g.status_y + GLYPH_H + 8).min(g.sh);
    if y0 < TRUSTED_BAR_H as usize || y1 <= y0 {
        return;
    }

    let prompt_lbl = b"password: ";
    let caret_x = g.lock_tx + prompt_lbl.len() * GLYPH_W + 2;
    let show_caret = !matches!(info.banner, LockBanner::SealedHalt | LockBanner::Unlocking);

    let mut err_buf = [0u8; 48];
    let (status_txt, status_fg, show_err_bar): (&[u8], u32, bool) = match info.banner {
        LockBanner::Ready => (b"", COL_DIM, false),
        LockBanner::Unlocking => (b"unlocking...", COL_MUTED, false),
        LockBanner::WrongPass(fails) => {
            let n = build_pill_u64(b"incorrect (", fails as u64, b"/10)", &mut err_buf);
            (&err_buf[..n], COL_REJECT_BG, true)
        }
        LockBanner::RelockedSuperL => (b"locked", COL_DIM, false),
        LockBanner::SealedHalt => (b"locked (10 attempts - reboot)", COL_REJECT_BG, true),
        LockBanner::EnrollNew => (b"new passphrase (min 12 chars)", COL_MUTED, false),
        LockBanner::EnrollConfirm => (b"confirm new passphrase:", COL_MUTED, false),
        LockBanner::EnrollErr(1) => (b"too short (min 12 chars)", COL_REJECT_BG, true),
        LockBanner::EnrollErr(2) => (b"default password forbidden", COL_REJECT_BG, true),
        LockBanner::EnrollErr(_) => (b"passphrases did not match", COL_REJECT_BG, true),
        LockBanner::EntropyDenied => (b"hw rng unavailable (<256b)", COL_REJECT_BG, true),
    };

    let rx0 = 52usize;
    let rx1 = (g.lock_tx + 380).min(g.sw);
    with_paint_strip(|strip| {
        let mut y = y0;
        while y < y1 {
            let mut x0 = rx0;
            while x0 < rx1 {
                let n = (rx1 - x0).min(STRIP_W);
                fill_u32_slice(&mut strip[..n], COL_LOCK_BG);
                if y >= g.prompt_y && y < g.prompt_y + GLYPH_H {
                    draw_text_into_strip(&mut strip[..n], x0, y, g.lock_tx, g.prompt_y, prompt_lbl, COL_MATRIX_PROMPT);
                }
                if show_caret {
                    draw_caret_into_strip(&mut strip[..n], x0, y, caret_x, g.prompt_y);
                }
                if !status_txt.is_empty() && y >= g.status_y && y < g.status_y + GLYPH_H {
                    if show_err_bar && y >= g.status_y + 2 && y < g.status_y + GLYPH_H - 2 {
                        let mut p = 0usize;
                        while p < n {
                            let px = x0 + p;
                            if px >= 60 && px < 64 {
                                strip[p] = COL_REJECT_BG;
                            }
                            p += 1;
                        }
                    }
                    draw_text_into_strip(&mut strip[..n], x0, y, g.lock_tx, g.status_y, status_txt, status_fg);
                }
                let _ = present_ws_strip_fmt(rt, x0 as u32, y as u32, &mut strip[..n]);
                x0 += n;
            }
            y += 1;
        }
    });
    rt.flush_prod_fb();
}

/// Pure wall-clock blinking cursor update for the stationary `password: _` box (zero keystroke leak).
#[inline(never)]
pub fn update_storm_caret_blink(rt: &ProdRuntime, drv: &mut LockArtR3Driver, banner: LockBanner) {
    let want_on = !matches!(banner, LockBanner::SealedHalt | LockBanner::Unlocking)
        && ((drv.tick / 15) & 1) == 0;
    if want_on == drv.last_caret_on {
        return;
    }
    drv.last_caret_on = want_on;
    let g = compute_storm_geom(rt.info().gop.h_res, rt.info().gop.v_res);
    let caret_x = g.lock_tx + 10 * GLYPH_W + 2;
    let rx0 = caret_x.saturating_sub(2);
    let rx1 = (caret_x + 12).min(g.sw);
    let y0 = g.prompt_y.saturating_sub(1);
    let y1 = (g.prompt_y + GLYPH_H + 1).min(g.sh);
    if rx1 <= rx0 || y0 < TRUSTED_BAR_H as usize || y1 <= y0 {
        return;
    }
    let n = (rx1 - rx0).min(STRIP_W);
    with_paint_strip(|strip| {
        let mut y = y0;
        while y < y1 {
            fill_u32_slice(&mut strip[..n], COL_LOCK_BG);
            if want_on {
                draw_caret_into_strip(&mut strip[..n], rx0, y, caret_x, g.prompt_y);
            }
            let _ = present_ws_strip_fmt(rt, rx0 as u32, y as u32, &mut strip[..n]);
            y += 1;
        }
    });
    rt.flush_prod_fb();
}

#[inline(never)]
fn fill_black_below_bar(rt: &ProdRuntime) {
    let g = rt.info().gop;
    let _ = fill_ws_rect(
        rt,
        DisplayRect { x: 0, y: TRUSTED_BAR_H, w: g.h_res, h: g.v_res - TRUSTED_BAR_H },
        COL_LOCK_BG,
    );
}

#[inline(never)]
fn step_welcome_frame(
    rt: &ProdRuntime,
    drv: &mut LockArtR3Driver,
    prev_cells: &mut [u64; MAX_CELLS],
    cur_cells: &mut [u64; MAX_CELLS],
    g: &StormGeom,
    chars_shown: usize,
    cursor_on: bool,
    wait_ms: u64,
) {
    drv.step_and_present(rt, CMD_STEP_RENDER, 0, prev_cells, cur_cells, false);
    paint_welcome_prefix(rt, g, chars_shown, cursor_on);
    wait_ms_bare_metal(rt, wait_ms);
}

#[inline(never)]
fn init_storm_canvas(
    rt: &ProdRuntime,
    drv: &mut LockArtR3Driver,
    prev_cells: &mut [u64; MAX_CELLS],
    cur_cells: &mut [u64; MAX_CELLS],
    info: LockViewInfo,
    seed: u32,
) -> (StormGeom, bool) {
    let sw = rt.info().gop.h_res;
    let sh = rt.info().gop.v_res;
    let is_hyp = rt.info().features.is_hypervisor;
    let g = compute_storm_geom(sw, sh);

    paint_trusted_bar(rt, info.tpm_aem_verified);
    fill_black_below_bar(rt);
    let mut i = 0usize;
    while i < MAX_CELLS {
        prev_cells[i] = 0;
        i += 1;
    }
    drv.step_and_present(rt, CMD_RESET_RENDER, seed, prev_cells, cur_cells, true);
    (g, is_hyp)
}

/// First-boot Ring-3 Matrix storm + fast `Welcome to CreateOS` typewriter + `password: _` prompt.
#[inline(never)]
pub fn start_storm_boot_screen(
    rt: &ProdRuntime,
    drv: &mut LockArtR3Driver,
    prev_cells: &mut [u64; MAX_CELLS],
    cur_cells: &mut [u64; MAX_CELLS],
    info: LockViewInfo,
    seed: u32,
) {
    let (g, is_hyp) = init_storm_canvas(rt, drv, prev_cells, cur_cells, info, seed);

    if is_hyp {
        paint_welcome_prefix(rt, &g, WELCOME_LINE.len(), false);
        paint_storm_prompt(rt, info);
        return;
    }

    let mut pre = 0usize;
    while pre < 20 {
        let on = pre < 6 || (pre >= 11 && pre < 17);
        step_welcome_frame(rt, drv, prev_cells, cur_cells, &g, 0, on, 34);
        pre += 1;
    }
    let mut ci = 0usize;
    while ci < WELCOME_LINE.len() {
        let ch = WELCOME_LINE[ci];
        ci += 1;
        step_welcome_frame(rt, drv, prev_cells, cur_cells, &g, ci, true, if ch == b' ' { 48 } else { 26 });
    }
    let mut b = 0usize;
    while b < 14 {
        let on = b < 4 || (b >= 8 && b < 12);
        step_welcome_frame(rt, drv, prev_cells, cur_cells, &g, WELCOME_LINE.len(), on, 34);
        b += 1;
    }
    paint_welcome_prefix(rt, &g, WELCOME_LINE.len(), false);
    drv.last_caret_on = true;
    paint_storm_prompt(rt, info);
}

/// Instant full-screen Ring-3 Matrix storm relock (used after `Super+L` hardware wipe and `SealedHalt`).
#[inline(never)]
pub fn paint_storm_relock_screen(
    rt: &ProdRuntime,
    drv: &mut LockArtR3Driver,
    prev_cells: &mut [u64; MAX_CELLS],
    cur_cells: &mut [u64; MAX_CELLS],
    info: LockViewInfo,
    seed: u32,
) {
    let (g, _) = init_storm_canvas(rt, drv, prev_cells, cur_cells, info, seed);
    paint_welcome_prefix(rt, &g, WELCOME_LINE.len(), false);
    paint_storm_prompt(rt, info);
}

#[inline(never)]
pub fn tick_storm_r3_frame(
    rt: &ProdRuntime,
    drv: &mut LockArtR3Driver,
    prev_cells: &mut [u64; MAX_CELLS],
    cur_cells: &mut [u64; MAX_CELLS],
    banner: LockBanner,
) {
    drv.step_and_present(rt, CMD_STEP_RENDER, 0, prev_cells, cur_cells, false);
    update_storm_caret_blink(rt, drv, banner);
}
