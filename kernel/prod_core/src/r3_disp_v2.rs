//! Phase 9 + 10C + 11C Real Multi-Page Ring-3 Display Compositor Pipeline
//! (`Dom 3 -> 12-Page Zero-Copy U_RO Flip -> Dom 5 -> DisplayGate`).
//!
//! Strictly `#![forbid(unsafe_code)]`, zero floats, zero SIMD, zero heap allocation.
//! Uses a **12-page (`48 KiB`) zero-copy multi-page shared framebuffer (`256 x 48 = 12,288` native
//! Ring-3 pixels — `13.7x` jump over Phase 10C's single-page `64x14` tile!)** mapped at
//! `PROD_SURF_RING_VA` (`0x100_0001_0000..0x100_0001_C000`, `usr_pt[16..28]`) and
//! `PROD_SURF_OUT_VA` (`0x100_0002_0000..0x100_0002_C000`, `usr_pt[32..44]`) across TWO isolated
//! hardware `CPL=3, CS=0x33` user domains per live viewport refresh:
//!   1. `Dom 3` (`Studio`): native x86-64 machine code renders a high-res dual-channel `256x48`
//!      RGB oscilloscope + harmonic envelope + reference graticule directly into `PROD_SURF_RING_VA`
//!      (`12` pages `U_RW + NX`) and traps `int 0x80 (SYS_SURFACE_COMMIT, 12288)`.
//!   2. Hardware Zero-Copy 12-Page PTE Flip (`rt.flip_prod_surface_ring_ro(3, 5)` — Z3 Binary Proof #21):
//!      strips `PTE_RW` on all 12 pages in `Dom 3` (`U_RW -> U_RO + NX`), maps the EXACT same 12 physical
//!      frames strictly `U_RO + NX` in `Dom 5` (`DisplayServer`), maps 12 private output pages `U_RW + NX`
//!      at `PROD_SURF_OUT_VA` in `Dom 5`, hardware-refuses `Dom 4` (AI) and `Dom 6` (WM), and proves
//!      `Dom 6` & `Dom 4` retain `0` pixel mappings!
//!   3. `Dom 5` (`DisplayServer`): native x86-64 machine code reads `Dom 3`'s 12-page zero-copy `U_RO`
//!      surface from `PROD_SURF_RING_VA`, composites a crisp bezel + 2-px channel divider + `4x4`
//!      emerald health LED + rolling `rol 5 + xor` pixel checksum into `PROD_SURF_OUT_VA`, and traps
//!      `int 0x80 (SYS_YIELD_BEAT)`.
//!   4. Immediate Unmap & `96 KiB` Scrub (`rt.finish_and_unmap_prod_surface_ring`): copies the `48 KiB`
//!      output into `.bss` `PROD_R3_PIXELS`, unmaps `usr_pt[16..44]` in both `Dom 3` and `Dom 5`,
//!      scrubs all `96 KiB` (`PROD_SURF_D3 + PROD_SURF_D5`), flushes CR3, and re-audits both PML4s!
#![forbid(unsafe_code)]

use kernel_hal::prod_kpti::{
    PROD_CODE_VA, PROD_SURF_OUT_VA, PROD_SURF_RING_PAGES, PROD_SURF_RING_VA,
};
use kernel_hal::types::ProdRuntime;
use prod_display_v2::DisplayRect;
use session_v2::{validate_multipage_ring_transfer, CompositorHealthState};

use crate::surface_v2::{COL_BADGE_EMERALD, STUDIO_PAL};

pub const R3_TILE_W: usize = 256;
pub const R3_TILE_H: usize = 48;
pub const R3_TILE_PIXELS: usize = R3_TILE_W * R3_TILE_H; // 12,288 u32 = 48 KiB = 12 x 4 KiB pages!
pub const R3_TILE_WORDS: usize = R3_TILE_PIXELS / 2;     // 6,144 u64 words in `.bss` StaticU64Buf

const OFF_SAMPLES: u32 = 0;   // 32 * 8 = 256 B -> [0..256) in Dom 3 private data page
const OFF_PAL: u32 = 256;     // 5 * 4  = 20 B  -> [256..276) in Dom 3 private data page
const VEC_SYSCALL: u64 = 0x80;

/// Compact metadata for the Ring-3 display tile (`< 64 B`, zero stack bloat; actual `48 KiB` pixels
/// live in static `.bss` `PROD_R3_PIXELS: StaticU64Buf<R3_TILE_WORDS>`).
pub struct R3TileSurface {
    pub valid: bool,
    pub faulted: bool,
    pub last_trap_vec: u64,
    pub last_trap_err: u64,
    pub last_trap_cr2: u64,
    pub frame_seq: u32,
    pub checksum: u32,
    pub wm_zero_px: bool,
    pub ai_zero_px: bool,
    pub ring_deny_ok: bool,
    pub pages: u8,
}

impl R3TileSurface {
    pub const fn empty() -> Self {
        Self {
            valid: false,
            faulted: false,
            last_trap_vec: 0,
            last_trap_err: 0,
            last_trap_cr2: 0,
            frame_seq: 0,
            checksum: 0,
            wm_zero_px: false,
            ai_zero_px: false,
            ring_deny_ok: false,
            pages: 0,
        }
    }

    #[inline(never)]
    pub fn scrub_meta(&mut self) {
        self.valid = false;
        self.faulted = false;
        self.last_trap_vec = 0;
        self.last_trap_err = 0;
        self.last_trap_cr2 = 0;
        self.frame_seq = 0;
        self.checksum = 0;
        self.wm_zero_px = false;
        self.ai_zero_px = false;
        self.ring_deny_ok = false;
        self.pages = 0;
    }

    #[inline(never)]
    pub fn mark_faulted(&mut self, vec: u64, err: u64, cr2: u64) {
        self.scrub_meta();
        self.faulted = true;
        self.last_trap_vec = vec;
        self.last_trap_err = err;
        self.last_trap_cr2 = cr2;
    }
}

#[inline(never)]
pub fn scrub_r3_pixel_words(words: &mut [u64; R3_TILE_WORDS]) {
    let mut i = 0usize;
    while i < R3_TILE_WORDS {
        words[i] = 0;
        i += 1;
    }
}

#[derive(Copy, Clone)]
pub struct R3DispReceipt {
    pub frame_seq: u32,
    pub checksum: u32,
    pub wm_zero_px: bool,
    pub ai_zero_px: bool,
    pub ring_deny_ok: bool,
    pub pages: u8,
}

#[derive(Copy, Clone)]
pub struct R3Dom5FaultReceipt {
    pub trap_vec: u64,
    pub trap_err: u64,
    pub trap_cr2: u64,
    pub expected_wx_pf: bool,
}

struct TinyEmit {
    buf: [u8; 384],
    len: usize,
    overflow: bool,
}

impl TinyEmit {
    fn new() -> Self {
        Self { buf: [0u8; 384], len: 0, overflow: false }
    }
    #[inline(never)]
    fn b(&mut self, v: u8) {
        if self.len < 384 {
            self.buf[self.len] = v;
            self.len += 1;
        } else {
            self.overflow = true;
        }
    }
    #[inline(never)]
    fn s(&mut self, xs: &[u8]) {
        let mut i = 0usize;
        while i < xs.len() {
            self.b(xs[i]);
            i += 1;
        }
    }
    #[inline(never)]
    fn u32_le(&mut self, v: u32) {
        self.s(&v.to_le_bytes());
    }
    #[inline(never)]
    fn u64_le(&mut self, v: u64) {
        self.s(&v.to_le_bytes());
    }
    #[inline(never)]
    fn jcc_rel32_placeholder(&mut self, cc: u8) -> usize {
        self.b(0x0F);
        self.b(cc);
        let pos = self.len;
        self.u32_le(0);
        pos
    }
    #[inline(never)]
    fn jmp_rel32_placeholder(&mut self) -> usize {
        self.b(0xE9);
        let pos = self.len;
        self.u32_le(0);
        pos
    }
    #[inline(never)]
    fn patch_rel32(&mut self, slot: usize, target: usize) {
        if self.overflow || slot > self.len || self.len - slot < 4 || target > self.len || slot > 380 {
            self.overflow = true;
            return;
        }
        let rel = (target as isize) - ((slot + 4) as isize);
        if rel < -384 || rel > 384 {
            self.overflow = true;
            return;
        }
        let bs = (rel as i32).to_le_bytes();
        self.buf[slot] = bs[0];
        self.buf[slot + 1] = bs[1];
        self.buf[slot + 2] = bs[2];
        self.buf[slot + 3] = bs[3];
    }
    #[inline(never)]
    fn emit_jl_rel32(&mut self, target: usize) {
        if self.overflow || target > self.len {
            self.overflow = true;
            return;
        }
        self.s(&[0x0F, 0x8C]);
        let rel = (target as isize) - ((self.len + 4) as isize);
        if rel < -384 || rel > 384 {
            self.overflow = true;
            return;
        }
        self.s(&(rel as i32).to_le_bytes());
    }
    /// Fail-closed Ring-3 machine-code validation gate (`Wall-1` for display emitters):
    /// rejects any truncated/overflowed emission, any opcode outside the closed scalar Ring-3
    /// display ISA, any `movabs` outside `{PROD_SURF_RING_VA, PROD_SURF_OUT_VA}`, any branch
    /// target not landing on a decoded instruction boundary inside `0..len`, or any stream
    /// not terminated solely by `int 0x80; ud2` at `len - 4..len`.
    #[inline(never)]
    fn validated_bytes(&self) -> Option<&[u8]> {
        if self.overflow || self.len < 4 || self.len > 384 {
            return None;
        }
        let code = self.buf.get(..self.len)?;
        if !validate_r3_disp_stream(code) {
            return None;
        }
        Some(code)
    }
}

/// Strict two-pass instruction-boundary validator for Ring-3 display microprograms (`<= 384 B`).
#[inline(never)]
fn validate_r3_disp_stream(code: &[u8]) -> bool {
    let n = code.len();
    if n < 4 || n > 384 {
        return false;
    }
    let mut starts = [0u64; 6]; // 384-bit bitmap of valid instruction start offsets
    let mut targets = [0u16; 32];
    let mut n_targets = 0usize;
    let mut pc = 0usize;

    let read_u32 = |off: usize| -> Option<u32> {
        let b0 = *code.get(off)?;
        let b1 = *code.get(off + 1)?;
        let b2 = *code.get(off + 2)?;
        let b3 = *code.get(off + 3)?;
        Some(u32::from_le_bytes([b0, b1, b2, b3]))
    };
    let read_u64 = |off: usize| -> Option<u64> {
        let lo = read_u32(off)? as u64;
        let hi = read_u32(off + 4)? as u64;
        Some(lo | (hi << 32))
    };

    while pc < n {
        let word = pc >> 6;
        if word >= 6 {
            return false;
        }
        starts[word] |= 1u64 << (pc & 63);

        let Some(&b0) = code.get(pc) else { return false; };
        let b1 = code.get(pc + 1).copied();
        let b2 = code.get(pc + 2).copied();
        let b3 = code.get(pc + 3).copied();

        let step: usize = match b0 {
            0x31 => match b1 {
                Some(0xC0 | 0xC7 | 0xC9 | 0xD2 | 0xFF) => 2,
                _ => return false,
            },
            0x39 => match b1 {
                Some(0xF2) => 2,
                _ => return false,
            },
            0x79 => {
                let Some(rel8) = b1 else { return false; };
                let tgt = (pc as isize) + 2 + (rel8 as i8 as isize);
                if tgt < 0 || (tgt as usize) >= n || n_targets >= 32 {
                    return false;
                }
                targets[n_targets] = tgt as u16;
                n_targets += 1;
                2
            }
            0x81 => match b1 {
                Some(0xF9) if pc + 6 <= n => 6,
                _ => return false,
            },
            0x83 => match b1 {
                Some(0xC0 | 0xE0 | 0xE6 | 0xF9 | 0xFA | 0xFE) if pc + 3 <= n => 3,
                _ => return false,
            },
            0x85 => match b1 {
                Some(0xC9 | 0xD2) => 2,
                _ => return false,
            },
            0x89 => match b1 {
                Some(0xC8 | 0xCE) => 2,
                _ => return false,
            },
            0xB8 | 0xBF => {
                if pc + 5 <= n { 5 } else { return false; }
            }
            0xC1 => match b1 {
                Some(0xC7 | 0xE8) if pc + 3 <= n => 3,
                _ => return false,
            },
            0xCD => {
                // `int 0x80` ONLY allowed as the penultimate instruction (`pc == n - 4`).
                if b1 == Some(0x80) && pc + 4 == n { 2 } else { return false; }
            }
            0xE9 => {
                let Some(rel_u) = read_u32(pc + 1) else { return false; };
                let tgt = (pc as isize) + 5 + (rel_u as i32 as isize);
                if tgt < 0 || (tgt as usize) >= n || n_targets >= 32 {
                    return false;
                }
                targets[n_targets] = tgt as u16;
                n_targets += 1;
                5
            }
            0xF7 => match b1 {
                Some(0xC1) if pc + 6 <= n => 6,
                _ => return false,
            },
            0xFF => match b1 {
                Some(0xC1 | 0xC2) => 2,
                _ => return false,
            },
            0x0F => match b1 {
                // `ud2` ONLY allowed as the final instruction (`pc == n - 2`).
                Some(0x0B) if pc + 2 == n => 2,
                Some(0x82 | 0x83 | 0x84 | 0x85 | 0x8C) => {
                    let Some(rel_u) = read_u32(pc + 2) else { return false; };
                    let tgt = (pc as isize) + 6 + (rel_u as i32 as isize);
                    if tgt < 0 || (tgt as usize) >= n || n_targets >= 32 {
                        return false;
                    }
                    targets[n_targets] = tgt as u16;
                    n_targets += 1;
                    6
                }
                _ => return false,
            },
            0x41 => match (b1, b2) {
                (Some(0x01), Some(0xCB))
                | (Some(0x29), Some(0xC2))
                | (Some(0x89), Some(0xD3))
                | (Some(0x8B), Some(0x00)) => 3,
                (Some(0x8B), Some(0x40))
                | (Some(0x8D), Some(0x72))
                | (Some(0xC1), Some(0xE3))
                    if pc + 4 <= n => 4,
                (Some(0xBA), _) if pc + 6 <= n => 6,
                (Some(0x8B), Some(0x80)) if pc + 7 <= n => 7,
                _ => return false,
            },
            0x43 => match (b1, b2, b3) {
                (Some(0x89), Some(0x04), Some(0x99 | 0x9A))
                | (Some(0x8B), Some(0x04), Some(0x99)) => 4,
                _ => return false,
            },
            0x44 => match (b1, b2) {
                (Some(0x39), Some(0xD2)) => 3,
                _ => return false,
            },
            0x48 => match (b1, b2) {
                (Some(0x31), Some(0xF0))
                | (Some(0x85), Some(0xC0))
                | (Some(0x89), Some(0xC6))
                | (Some(0xF7), Some(0xD8)) => 3,
                (Some(0xC1), Some(0xE8 | 0xEE)) if pc + 4 <= n => 4,
                _ => return false,
            },
            0x49 => match (b1, b2, b3) {
                (Some(0x8B), Some(0x04), Some(0xC0)) => 4,
                (Some(0xB9 | 0xBA), _, _) => {
                    let Some(imm) = read_u64(pc + 2) else { return false; };
                    if imm != PROD_SURF_RING_VA && imm != PROD_SURF_OUT_VA {
                        return false;
                    }
                    10
                }
                _ => return false,
            },
            _ => return false,
        };
        if pc + step > n {
            return false;
        }
        pc += step;
    }

    // Must end strictly with `int 0x80; ud2` and every branch target must hit a decoded boundary.
    if code.get(n - 4..n) != Some(&[0xCD, 0x80, 0x0F, 0x0B]) {
        return false;
    }
    let mut ti = 0usize;
    while ti < n_targets {
        let t = targets[ti] as usize;
        if t >= n || (starts[t >> 6] & (1u64 << (t & 63))) == 0 {
            return false;
        }
        ti += 1;
    }
    true
}

/// Emits native x86-64 Ring-3 code for `Dom 3` (`Studio`) producing a `256x48` (`48 KiB`, `12`-page)
/// dual-channel oscilloscope + harmonic envelope + horizontal graticule inside `PROD_SURF_RING_VA`
/// from `out[0..32]` at `[r8 + 0..256)` and 5-color palette at `[r8 + 256..276)`.
#[inline(never)]
fn emit_dom3_producer() -> TinyEmit {
    let mut e = TinyEmit::new();
    // movabs r9, PROD_SURF_RING_VA
    e.s(&[0x49, 0xB9]);
    e.u64_le(PROD_SURF_RING_VA);
    // xor ecx, ecx (x = 0..256)
    e.s(&[0x31, 0xC9]);
    let loop_x = e.len;
    // eax = (ecx >> 2) & 31 (4-px wide columns -> 32 bars per 128-px channel)
    e.s(&[0x89, 0xC8, 0xC1, 0xE8, 0x02, 0x83, 0xE0, 0x1F]);
    // mov rax, qword ptr [r8 + rax*8] (OFF_SAMPLES == 0)
    e.s(&[0x49, 0x8B, 0x04, 0xC0]);
    // If x >= 128 (right channel), mix harmonic envelope: rax ^= (rax >> 3)
    e.s(&[0xF7, 0xC1, 0x80, 0x00, 0x00, 0x00]);
    let jz_ch0 = e.jcc_rel32_placeholder(0x84);
    e.s(&[0x48, 0x89, 0xC6, 0x48, 0xC1, 0xEE, 0x03, 0x48, 0x31, 0xF0]);
    let ch_done = e.len;
    e.patch_rel32(jz_ch0, ch_done);

    // abs(rax): test rax, rax; jns +3; neg rax
    e.s(&[0x48, 0x85, 0xC0, 0x79, 0x03, 0x48, 0xF7, 0xD8]);
    // bar height h = ((rax >> 2) & 31) + 5 (5..=36); top_y (r10d) = 44 - h (8..=39)
    e.s(&[0x48, 0xC1, 0xE8, 0x02, 0x83, 0xE0, 0x1F, 0x83, 0xC0, 0x05]);
    e.s(&[0x41, 0xBA]);
    e.u32_le(44u32);
    e.s(&[0x41, 0x29, 0xC2]); // sub r10d, eax

    // xor edx, edx (y = 0..48)
    e.s(&[0x31, 0xD2]);
    let loop_y = e.len;
    // Default background pixel: mov eax, [r8 + OFF_PAL] (col_bg)
    e.s(&[0x41, 0x8B, 0x80]);
    e.u32_le(OFF_PAL);
    // Subtle oscilloscope horizontal graticule grid lines at y == 12, 24, 36
    e.s(&[0x83, 0xFA, 12u8]);
    let j_g0 = e.jcc_rel32_placeholder(0x84);
    e.s(&[0x83, 0xFA, 24u8]);
    let j_g1 = e.jcc_rel32_placeholder(0x84);
    e.s(&[0x83, 0xFA, 36u8]);
    let j_g2 = e.jcc_rel32_placeholder(0x84);
    let jmp_after_grid = e.jmp_rel32_placeholder();

    let grid_lbl = e.len;
    e.patch_rel32(j_g0, grid_lbl);
    e.patch_rel32(j_g1, grid_lbl);
    e.patch_rel32(j_g2, grid_lbl);
    // mov eax, [r8 + OFF_PAL + 16] (col_grid)
    e.s(&[0x41, 0x8B, 0x80]);
    e.u32_le(OFF_PAL + 16);

    let after_grid = e.len;
    e.patch_rel32(jmp_after_grid, after_grid);
    // 1-px column separator when (x & 3) == 3 -> keep bg/grid
    e.s(&[0x89, 0xCE, 0x83, 0xE6, 0x03, 0x83, 0xFE, 0x03]);
    let je_gap = e.jcc_rel32_placeholder(0x84);
    // Bottom baseline margin y >= 44 -> keep bg
    e.s(&[0x83, 0xFA, 44u8]);
    let jae_bot = e.jcc_rel32_placeholder(0x83);
    // Above bar: cmp edx, r10d; jb write_lbl
    e.s(&[0x44, 0x39, 0xD2]);
    let jb_write = e.jcc_rel32_placeholder(0x82);
    // 2-px bright peak cap: y == top_y || y == top_y + 1
    let je_peak0 = e.jcc_rel32_placeholder(0x84);
    e.s(&[0x41, 0x8D, 0x72, 0x01, 0x39, 0xF2]); // lea esi, [r10 + 1]; cmp edx, esi
    let je_peak1 = e.jcc_rel32_placeholder(0x84);

    // Bar body: x < 128 -> col_bar, else col_bar2
    e.s(&[0xF7, 0xC1, 0x80, 0x00, 0x00, 0x00]);
    let jnz_bar2 = e.jcc_rel32_placeholder(0x85);
    e.s(&[0x41, 0x8B, 0x80]);
    e.u32_le(OFF_PAL + 4);
    let jmp_w1 = e.jmp_rel32_placeholder();

    let bar2_lbl = e.len;
    e.patch_rel32(jnz_bar2, bar2_lbl);
    e.s(&[0x41, 0x8B, 0x80]);
    e.u32_le(OFF_PAL + 12);
    let jmp_w2 = e.jmp_rel32_placeholder();

    let peak_lbl = e.len;
    e.patch_rel32(je_peak0, peak_lbl);
    e.patch_rel32(je_peak1, peak_lbl);
    e.s(&[0x41, 0x8B, 0x80]);
    e.u32_le(OFF_PAL + 8);

    let write_lbl = e.len;
    e.patch_rel32(je_gap, write_lbl);
    e.patch_rel32(jae_bot, write_lbl);
    e.patch_rel32(jb_write, write_lbl);
    e.patch_rel32(jmp_w1, write_lbl);
    e.patch_rel32(jmp_w2, write_lbl);
    // r11d = (edx << 8) + ecx; mov dword ptr [r9 + r11*4], eax
    e.s(&[0x41, 0x89, 0xD3, 0x41, 0xC1, 0xE3, 0x08, 0x41, 0x01, 0xCB, 0x43, 0x89, 0x04, 0x99]);
    // inc edx; cmp edx, 48; jl loop_y
    e.s(&[0xFF, 0xC2, 0x83, 0xFA, R3_TILE_H as u8]);
    e.emit_jl_rel32(loop_y);
    // inc ecx; cmp ecx, 256 (imm32!); jl loop_x
    e.s(&[0xFF, 0xC1, 0x81, 0xF9]);
    e.u32_le(R3_TILE_W as u32);
    e.emit_jl_rel32(loop_x);
    // mov eax, 4 (SYS_SURFACE_COMMIT); mov edi, 12288; int 0x80; ud2
    e.s(&[0xB8, 0x04, 0x00, 0x00, 0x00, 0xBF]);
    e.u32_le(R3_TILE_PIXELS as u32);
    e.s(&[0xCD, 0x80, 0x0F, 0x0B]);
    e
}

/// Emits native x86-64 Ring-3 code for `Dom 5` (`DisplayServer`) reading `Dom 3`'s 12-page
/// zero-copy `U_RO` `256x48` surface at `PROD_SURF_RING_VA`, compositing a 1-px theme bezel +
/// 2-px center channel divider (`x=127,128`) + `4x4` live emerald health LED at `(4..8, 4..8)`
/// into `PROD_SURF_OUT_VA`, and returning a rolling `rol 5 + xor` pixel checksum in `rdi`.
#[inline(never)]
fn emit_dom5_compositor() -> TinyEmit {
    let mut e = TinyEmit::new();
    // movabs r9, PROD_SURF_RING_VA; movabs r10, PROD_SURF_OUT_VA
    e.s(&[0x49, 0xB9]);
    e.u64_le(PROD_SURF_RING_VA);
    e.s(&[0x49, 0xBA]);
    e.u64_le(PROD_SURF_OUT_VA);
    // xor edi, edi (checksum); xor edx, edx (y)
    e.s(&[0x31, 0xFF, 0x31, 0xD2]);
    let loop_y = e.len;
    // xor ecx, ecx (x)
    e.s(&[0x31, 0xC9]);
    let loop_x = e.len;
    // r11d = (edx << 8) + ecx
    e.s(&[0x41, 0x89, 0xD3, 0x41, 0xC1, 0xE3, 0x08, 0x41, 0x01, 0xCB]);
    // Outer bezel & 2-px center divider: y==0 || y==47 || x==0 || x==255 || x==127 || x==128
    e.s(&[0x85, 0xD2]);
    let j_b0 = e.jcc_rel32_placeholder(0x84);
    e.s(&[0x83, 0xFA, (R3_TILE_H - 1) as u8]);
    let j_b1 = e.jcc_rel32_placeholder(0x84);
    e.s(&[0x85, 0xC9]);
    let j_b2 = e.jcc_rel32_placeholder(0x84);
    e.s(&[0x81, 0xF9]);
    e.u32_le((R3_TILE_W - 1) as u32);
    let j_b3 = e.jcc_rel32_placeholder(0x84);
    e.s(&[0x81, 0xF9]);
    e.u32_le(127u32);
    let j_b4 = e.jcc_rel32_placeholder(0x84);
    e.s(&[0x81, 0xF9]);
    e.u32_le(128u32);
    let j_b5 = e.jcc_rel32_placeholder(0x84);

    // 4x4 emerald live-health LED at x in 4..8 && y in 4..8
    e.s(&[0x83, 0xFA, 4u8]);
    let j_no_led0 = e.jcc_rel32_placeholder(0x82);
    e.s(&[0x83, 0xFA, 8u8]);
    let j_no_led1 = e.jcc_rel32_placeholder(0x83);
    e.s(&[0x83, 0xF9, 4u8]);
    let j_no_led2 = e.jcc_rel32_placeholder(0x82);
    e.s(&[0x83, 0xF9, 8u8]);
    let j_no_led3 = e.jcc_rel32_placeholder(0x83);
    // mov eax, [r8 + 4] (col_led)
    e.s(&[0x41, 0x8B, 0x40, 0x04]);
    let jmp_store_led = e.jmp_rel32_placeholder();

    let interior_lbl = e.len;
    e.patch_rel32(j_no_led0, interior_lbl);
    e.patch_rel32(j_no_led1, interior_lbl);
    e.patch_rel32(j_no_led2, interior_lbl);
    e.patch_rel32(j_no_led3, interior_lbl);
    // Zero-copy U_RO pixel read from Dom 3's 12-page ring: mov eax, [r9 + r11*4]
    e.s(&[0x43, 0x8B, 0x04, 0x99]);
    let jmp_store = e.jmp_rel32_placeholder();

    let border_lbl = e.len;
    e.patch_rel32(j_b0, border_lbl);
    e.patch_rel32(j_b1, border_lbl);
    e.patch_rel32(j_b2, border_lbl);
    e.patch_rel32(j_b3, border_lbl);
    e.patch_rel32(j_b4, border_lbl);
    e.patch_rel32(j_b5, border_lbl);
    // mov eax, [r8] (col_border)
    e.s(&[0x41, 0x8B, 0x00]);

    let store_lbl = e.len;
    e.patch_rel32(jmp_store, store_lbl);
    e.patch_rel32(jmp_store_led, store_lbl);
    // mov [r10 + r11*4], eax; rol edi, 5; xor edi, eax
    e.s(&[0x43, 0x89, 0x04, 0x9A, 0xC1, 0xC7, 0x05, 0x31, 0xC7]);
    // inc ecx; cmp ecx, 256 (imm32!); jl loop_x
    e.s(&[0xFF, 0xC1, 0x81, 0xF9]);
    e.u32_le(R3_TILE_W as u32);
    e.emit_jl_rel32(loop_x);
    // inc edx; cmp edx, 48; jl loop_y
    e.s(&[0xFF, 0xC2, 0x83, 0xFA, R3_TILE_H as u8]);
    e.emit_jl_rel32(loop_y);
    // xor eax, eax (SYS_YIELD_BEAT); int 0x80; ud2
    e.s(&[0x31, 0xC0, 0xCD, 0x80, 0x0F, 0x0B]);
    e
}

/// Hostile W^X write to `PROD_CODE_VA` (`r8 - 0x4000`, mapped `U_RX`) used by `disp crash`
/// to prove live Ring-3 `Dom 5` `#PF` crash quarantine & fallback without crashing the OS!
const DOM5_HOSTILE_WX_CRASH_CODE: &[u8] = &[
    0x41, 0xC6, 0x80, 0x00, 0xC0, 0xFF, 0xFF, 0x90, // mov byte ptr [r8 - 0x4000], 0x90 -> #PF (err=7)!
    0x0F, 0x0B,
];

/// Runs the complete hardware Ring-3 `Dom 3 -> 12-page zero-copy U_RO flip -> Dom 5` compositor
/// pipeline when `health` and Verus `validate_multipage_ring_transfer` admit presentation.
#[inline(never)]
pub fn run_r3_viewport_compositor(
    rt: &ProdRuntime,
    samples: &[i64; 32],
    health: &mut CompositorHealthState,
    tile: &mut R3TileSurface,
    pixel_words: &mut [u64; R3_TILE_WORDS],
) -> Option<R3DispReceipt> {
    let sw = rt.info().gop.h_res;
    let sh = rt.info().gop.v_res;
    let probe_rect = DisplayRect { x: 24, y: 48, w: 64, h: 64 };
    if !health.can_blit_dom5_surface(probe_rect, sw, sh) {
        return None;
    }
    if !validate_multipage_ring_transfer(3, 5, PROD_SURF_RING_PAGES)
        || validate_multipage_ring_transfer(3, 6, PROD_SURF_RING_PAGES)
        || validate_multipage_ring_transfer(3, 4, PROD_SURF_RING_PAGES)
    {
        return None;
    }

    let pal = STUDIO_PAL;
    let d3_code = emit_dom3_producer();
    let d5_code = emit_dom5_compositor();
    let d3_bytes = d3_code.validated_bytes()?;
    let d5_bytes = d5_code.validated_bytes()?;

    let mut d3_regs = rt.stage_prod_domain(3, d3_bytes, false)?;
    let mut i = 0usize;
    while i < 32 {
        let _ = rt.write_prod_frame_u64(3, 2, (OFF_SAMPLES as usize) + i * 8, samples[i] as u64);
        i += 1;
    }
    let pal0 = (pal.shell_bg as u64) | ((pal.accent_alt as u64) << 32);
    let pal1 = (pal.accent as u64) | ((pal.spec as u64) << 32);
    let pal2 = pal.border as u64;
    let _ = rt.write_prod_frame_u64(3, 2, OFF_PAL as usize, pal0);
    let _ = rt.write_prod_frame_u64(3, 2, (OFF_PAL as usize) + 8, pal1);
    let _ = rt.write_prod_frame_u64(3, 2, (OFF_PAL as usize) + 16, pal2);

    // Map 12 zero-copy pages (48 KiB) strictly U_RW+NX inside Dom 3 ONLY!
    if !rt.map_prod_surface_ring_d3() {
        let _ = rt.finish_and_unmap_prod_surface_ring(&mut [], false);
        return None;
    }

    // Stage 1: Execute Dom 3 (`Studio`) at genuine hardware CPL=3!
    rt.run_prod_domain(&mut d3_regs);
    if d3_regs.trap_vec() != VEC_SYSCALL || d3_regs.rax() != 4 {
        let _ = rt.finish_and_unmap_prod_surface_ring(&mut [], false);
        return None;
    }

    // Stage 2: Stage Dom 5 (`DisplayServer`) + Z3-proved 12-page zero-copy U_RW->U_RO PTE flip!
    let mut d5_regs = match rt.stage_prod_domain(5, d5_bytes, false) {
        Some(r) => r,
        None => {
            let _ = rt.finish_and_unmap_prod_surface_ring(&mut [], false);
            return None;
        }
    };
    let d5_pal = (pal.spec as u64) | ((COL_BADGE_EMERALD as u64) << 32);
    let _ = rt.write_prod_frame_u64(5, 2, 0, d5_pal);

    // Hardware negative controls: Dom 4 (AI) and Dom 6 (WM) MUST be refused by Z3-proved flip!
    let ring_deny_ok = !rt.flip_prod_surface_ring_ro(3, 6) && !rt.flip_prod_surface_ring_ro(3, 4);
    if !ring_deny_ok || !rt.flip_prod_surface_ring_ro(3, 5) {
        let _ = rt.finish_and_unmap_prod_surface_ring(&mut [], false);
        return None;
    }
    let wm_zero_px = rt.verify_prod_dom_zero_pixel_mappings(6);
    let ai_zero_px = rt.verify_prod_dom_zero_pixel_mappings(4);
    if !wm_zero_px || !ai_zero_px {
        let _ = rt.finish_and_unmap_prod_surface_ring(&mut [], false);
        return None;
    }

    // Stage 3: Execute Dom 5 (`DisplayServer`) at genuine hardware CPL=3!
    rt.run_prod_domain(&mut d5_regs);
    let tv = d5_regs.trap_vec();
    if tv != VEC_SYSCALL {
        health.on_dom5_trap(tv);
        tile.mark_faulted(tv, d5_regs.trap_err(), d5_regs.trap_cr2());
        scrub_r3_pixel_words(pixel_words);
        let _ = rt.finish_and_unmap_prod_surface_ring(&mut [], false);
        let _ = rt.stage_prod_domain(5, &[0x0F, 0x0B], false);
        return None;
    }
    let checksum = d5_regs.rdi() as u32;

    // Stage 4: Copy 48 KiB from Dom 5's 12-page output, immediately unmap + scrub 96 KiB + re-audit PML4s!
    if !rt.finish_and_unmap_prod_surface_ring(pixel_words, true) {
        scrub_r3_pixel_words(pixel_words);
        tile.scrub_meta();
        return None;
    }

    tile.valid = true;
    tile.faulted = false;
    tile.frame_seq = tile.frame_seq.wrapping_add(1);
    tile.checksum = checksum;
    tile.wm_zero_px = wm_zero_px;
    tile.ai_zero_px = ai_zero_px;
    tile.ring_deny_ok = ring_deny_ok;
    tile.pages = PROD_SURF_RING_PAGES as u8;

    Some(R3DispReceipt {
        frame_seq: tile.frame_seq,
        checksum,
        wm_zero_px,
        ai_zero_px,
        ring_deny_ok,
        pages: PROD_SURF_RING_PAGES as u8,
    })
}

/// Phase 10C + 11C Live Crash-Survival Probe: runs hostile `W^X` code inside unprivileged Ring-3
/// `Dom 5`, catches genuine hardware `CPL=3 #PF` (`vec=14, err=7, cr2=PROD_CODE_VA`), transitions
/// Verus `CompositorHealthState` into quarantined fallback, and scrubs `Dom 5` + 12-page ring + tile!
#[inline(never)]
pub fn run_r3_dom5_crash_probe(
    rt: &ProdRuntime,
    health: &mut CompositorHealthState,
    tile: &mut R3TileSurface,
    pixel_words: &mut [u64; R3_TILE_WORDS],
) -> Option<R3Dom5FaultReceipt> {
    let mut regs = rt.stage_prod_domain(5, DOM5_HOSTILE_WX_CRASH_CODE, false)?;
    rt.run_prod_domain(&mut regs);
    let vec = regs.trap_vec();
    let err = regs.trap_err();
    let cr2 = regs.trap_cr2();
    health.on_dom5_trap(vec);
    tile.mark_faulted(vec, err, cr2);
    scrub_r3_pixel_words(pixel_words);
    // Unconditionally unmap + scrub 96 KiB multi-page ring + Dom 5 frames & XSAVE!
    let _ = rt.finish_and_unmap_prod_surface_ring(&mut [], false);
    let _ = rt.stage_prod_domain(5, &[0x0F, 0x0B], false);
    Some(R3Dom5FaultReceipt {
        trap_vec: vec,
        trap_err: err,
        trap_cr2: cr2,
        expected_wx_pf: vec == 14 && err == 7 && cr2 == PROD_CODE_VA,
    })
}
