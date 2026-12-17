//! Phase 9 + 10C Real Ring-3 Display Compositor Pipeline (`Dom 3 -> SYS_SURFACE_COMMIT -> Dom 5 -> DisplayGate`).
//!
//! Strictly `#![forbid(unsafe_code)]`, zero floats, zero SIMD, zero heap allocation.
//! Uses a full `4 KiB` zero-copy `U_RO` surface page (`64 x 14 = 896` `u32` pixels = `3,584 B`
//! + `256 B` live `out[0..32]` samples + `16 B` theme palette = `3,856 B <= 4,096 B`) across TWO
//! isolated hardware `CPL=3, CS=0x33` user domains per live viewport refresh:
//!   1. `Dom 3` (`Studio`): native x86-64 machine code renders a dual-channel `64x14` RGB spectrum
//!      & phase-envelope instrument (left `32` bars = live `out[0..32]`, right `32` bars = harmonic
//!      envelope) into `[PROD_DATA_VA + 0..3584)` and traps `int 0x80 (SYS_SURFACE_COMMIT)`.
//!   2. Hardware Zero-Copy PTE Flip (`rt.flip_prod_surface_ro(3, 5)`): strips `PTE_RW` on `Dom 3`
//!      (`U_RW -> U_RO`), maps the EXACT same physical frame `U_RO` at `PROD_SHARED_RO_VA` inside
//!      `Dom 5` (`DisplayServer`), and proves `Dom 6` (`WM`) & `Dom 4` (`AI Clerk`) keep `0` pixel maps!
//!   3. `Dom 5` (`DisplayServer`): native x86-64 machine code reads `Dom 3`'s shared `U_RO` surface
//!      from `PROD_SHARED_RO_VA`, composites theme bezel + center divider + emerald live LED +
//!      32-bit rolling `rol 5 + xor` pixel integrity checksum, and returns via `int 0x80`.
//!   4. Phase 10C Crash-Survival Test (`run_r3_dom5_crash_probe`): intentionally injects a hostile
//!      `W^X` code-page write into unprivileged `Dom 5`, catching genuine hardware `CPL=3 #PF`
//!      (`vec=14, err=7, cr2=PROD_CODE_VA`), scrubbing `Dom 5` & tile, and quarantining via Verus
//!      `CompositorHealthState` with zero Ring-0 faults and zero-reboot recovery!
#![forbid(unsafe_code)]

use kernel_hal::prod_kpti::{PROD_CODE_VA, PROD_DATA_PAGE, PROD_SHARED_RO_VA};
use kernel_hal::types::ProdRuntime;
use prod_display_v2::DisplayRect;
use session_v2::CompositorHealthState;

use crate::surface_v2::{theme_palette, ThemeId, COL_BADGE_EMERALD};

pub const R3_TILE_W: usize = 64;
pub const R3_TILE_H: usize = 14;
pub const R3_TILE_PIXELS: usize = R3_TILE_W * R3_TILE_H; // 896 u32 = 3,584 B (fits in 1 x 4 KiB page!)

const OFF_SAMPLES: u32 = 3584; // 32 * 8 = 256 B -> [3584..3840)
const OFF_PAL: u32 = 3840;     // 4 * 4 = 16 B  -> [3840..3856)
const VEC_SYSCALL: u64 = 0x80;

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
    pub pixels: [u32; R3_TILE_PIXELS],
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
            pixels: [0u32; R3_TILE_PIXELS],
        }
    }

    #[inline(never)]
    pub fn scrub_zero(&mut self) {
        self.valid = false;
        self.faulted = false;
        self.last_trap_vec = 0;
        self.last_trap_err = 0;
        self.last_trap_cr2 = 0;
        self.frame_seq = 0;
        self.checksum = 0;
        self.wm_zero_px = false;
        self.ai_zero_px = false;
        let mut i = 0usize;
        while i < R3_TILE_PIXELS {
            self.pixels[i] = 0;
            i += 1;
        }
    }

    #[inline(never)]
    pub fn mark_faulted(&mut self, vec: u64, err: u64, cr2: u64) {
        self.scrub_zero();
        self.faulted = true;
        self.last_trap_vec = vec;
        self.last_trap_err = err;
        self.last_trap_cr2 = cr2;
    }
}

#[derive(Copy, Clone)]
pub struct R3DispReceipt {
    pub frame_seq: u32,
    pub checksum: u32,
    pub wm_zero_px: bool,
    pub ai_zero_px: bool,
}

#[derive(Copy, Clone)]
pub struct R3Dom5FaultReceipt {
    pub trap_vec: u64,
    pub trap_err: u64,
    pub trap_cr2: u64,
    pub expected_wx_pf: bool,
}

struct TinyEmit {
    buf: [u8; 256],
    len: usize,
}

impl TinyEmit {
    fn new() -> Self {
        Self { buf: [0u8; 256], len: 0 }
    }
    #[inline(never)]
    fn b(&mut self, v: u8) {
        if self.len < 256 {
            self.buf[self.len] = v;
            self.len += 1;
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
    fn jcc_placeholder(&mut self, op: u8) -> usize {
        self.b(op);
        let pos = self.len;
        self.b(0);
        pos
    }
    #[inline(never)]
    fn patch_rel8(&mut self, slot: usize, target: usize) {
        let rel = (target as isize) - ((slot + 1) as isize);
        self.buf[slot] = (rel as i8) as u8;
    }
    #[inline(never)]
    fn emit_jl_rel32(&mut self, target: usize) {
        self.s(&[0x0F, 0x8C]);
        let rel = (target as isize) - ((self.len + 4) as isize);
        self.s(&(rel as i32).to_le_bytes());
    }
}

/// Emits native x86-64 Ring-3 code for `Dom 3` (`Studio`) producing a full-page `64x14` dual-channel
/// RGB spectrum + harmonic envelope inside `[r8 + 0..3584)` from `out[0..32]` at `[r8 + 3584..3840)`.
#[inline(never)]
fn emit_dom3_producer() -> TinyEmit {
    let mut e = TinyEmit::new();
    // xor ecx, ecx (x = 0..64)
    e.s(&[0x31, 0xC9]);
    let loop_x = e.len;
    // r9d = ecx & 31
    e.s(&[0x41, 0x89, 0xC9, 0x41, 0x83, 0xE1, 0x1F]);
    // mov rax, qword ptr [r8 + r9*8 + 3584]
    e.s(&[0x4B, 0x8B, 0x84, 0xC8]);
    e.u32_le(OFF_SAMPLES);
    // If x >= 32 (right channel), mix harmonic envelope: rax ^= (rax >> 3)
    e.s(&[0xF7, 0xC1, 0x20, 0x00, 0x00, 0x00]);
    let jz_ch0 = e.jcc_placeholder(0x74);
    e.s(&[0x48, 0x89, 0xC2, 0x48, 0xC1, 0xEA, 0x03, 0x48, 0x31, 0xD0]);
    let ch_done = e.len;
    e.patch_rel8(jz_ch0, ch_done);

    // abs(rax): test rax, rax; jns +3; neg rax
    e.s(&[0x48, 0x85, 0xC0, 0x79, 0x03, 0x48, 0xF7, 0xD8]);
    // bar height h = ((rax >> 4) & 7) + 2 (2..=9); top_y (r10d) = 12 - h (3..=10, always inside 1..12!)
    e.s(&[0x48, 0xC1, 0xE8, 0x04, 0x83, 0xE0, 0x07, 0x83, 0xC0, 0x02]);
    e.s(&[0x41, 0xBA]);
    e.u32_le(12u32);
    e.s(&[0x41, 0x29, 0xC2]); // sub r10d, eax

    // xor edx, edx (y = 0..14)
    e.s(&[0x31, 0xD2]);
    let loop_y = e.len;
    // mov eax, [r8 + OFF_PAL] (col_bg)
    e.s(&[0x41, 0x8B, 0x80]);
    e.u32_le(OFF_PAL);
    // cmp edx, r10d
    e.s(&[0x44, 0x39, 0xD2]);
    let jb_write = e.jcc_placeholder(0x72);
    let je_peak = e.jcc_placeholder(0x74);
    // Choose bar color by channel (x < 32 -> col_bar, else col_bar2)
    e.s(&[0xF7, 0xC1, 0x20, 0x00, 0x00, 0x00]);
    let jnz_bar2 = e.jcc_placeholder(0x75);
    e.s(&[0x41, 0x8B, 0x80]);
    e.u32_le(OFF_PAL + 4);
    let jmp_write1 = e.jcc_placeholder(0xEB);

    let bar2_lbl = e.len;
    e.patch_rel8(jnz_bar2, bar2_lbl);
    e.s(&[0x41, 0x8B, 0x80]);
    e.u32_le(OFF_PAL + 12);
    let jmp_write2 = e.jcc_placeholder(0xEB);

    let peak_lbl = e.len;
    e.patch_rel8(je_peak, peak_lbl);
    // mov eax, [r8 + OFF_PAL + 8] (col_peak)
    e.s(&[0x41, 0x8B, 0x80]);
    e.u32_le(OFF_PAL + 8);

    let write_lbl = e.len;
    e.patch_rel8(jb_write, write_lbl);
    e.patch_rel8(jmp_write1, write_lbl);
    e.patch_rel8(jmp_write2, write_lbl);
    // r11d = (edx << 6) + ecx; mov [r8 + r11*4], eax
    e.s(&[0x41, 0x89, 0xD3, 0x41, 0xC1, 0xE3, 0x06, 0x41, 0x01, 0xCB, 0x43, 0x89, 0x04, 0x98]);
    // inc edx; cmp edx, 14; jl loop_y
    e.s(&[0xFF, 0xC2, 0x83, 0xFA, R3_TILE_H as u8]);
    e.emit_jl_rel32(loop_y);
    // inc ecx; cmp ecx, 64; jl loop_x
    e.s(&[0xFF, 0xC1, 0x83, 0xF9, R3_TILE_W as u8]);
    e.emit_jl_rel32(loop_x);
    // mov eax, 4 (SYS_SURFACE_COMMIT); mov edi, 896; int 0x80; ud2
    e.s(&[0xB8, 0x04, 0x00, 0x00, 0x00, 0xBF]);
    e.u32_le(R3_TILE_PIXELS as u32);
    e.s(&[0xCD, 0x80, 0x0F, 0x0B]);
    e
}

/// Emits native x86-64 Ring-3 code for `Dom 5` (`DisplayServer`) reading `Dom 3`'s zero-copy
/// `U_RO` `64x14` surface at `PROD_SHARED_RO_VA`, compositing a 1-px theme bezel + center channel
/// divider + live emerald health LED at `(2,2)`, and returning a rolling `rol 5 + xor` checksum in `rdi`.
#[inline(never)]
fn emit_dom5_compositor() -> TinyEmit {
    let mut e = TinyEmit::new();
    // movabs r9, PROD_SHARED_RO_VA
    e.s(&[0x49, 0xB9]);
    e.u64_le(PROD_SHARED_RO_VA);
    // xor edi, edi (checksum); xor edx, edx (y)
    e.s(&[0x31, 0xFF, 0x31, 0xD2]);
    let loop_y = e.len;
    // xor ecx, ecx (x)
    e.s(&[0x31, 0xC9]);
    let loop_x = e.len;
    // r11d = (edx << 6) + ecx
    e.s(&[0x41, 0x89, 0xD3, 0x41, 0xC1, 0xE3, 0x06, 0x41, 0x01, 0xCB]);
    // Border & center-divider check: y==0 || y==13 || x==0 || x==63 || x==32
    e.s(&[0x85, 0xD2]);
    let j_b0 = e.jcc_placeholder(0x74);
    e.s(&[0x83, 0xFA, (R3_TILE_H - 1) as u8]);
    let j_b1 = e.jcc_placeholder(0x74);
    e.s(&[0x85, 0xC9]);
    let j_b2 = e.jcc_placeholder(0x74);
    e.s(&[0x83, 0xF9, (R3_TILE_W - 1) as u8]);
    let j_b3 = e.jcc_placeholder(0x74);
    e.s(&[0x83, 0xF9, 32u8]);
    let j_b4 = e.jcc_placeholder(0x74);
    // Live emerald health LED at (x==2, y==2)
    e.s(&[0x83, 0xFA, 2u8]);
    let j_no_led0 = e.jcc_placeholder(0x75);
    e.s(&[0x83, 0xF9, 2u8]);
    let j_no_led1 = e.jcc_placeholder(0x75);
    // mov eax, [r8 + OFF_PAL + 4] (col_led)
    e.s(&[0x41, 0x8B, 0x80]);
    e.u32_le(OFF_PAL + 4);
    let jmp_store_led = e.jcc_placeholder(0xEB);

    let interior_lbl = e.len;
    e.patch_rel8(j_no_led0, interior_lbl);
    e.patch_rel8(j_no_led1, interior_lbl);
    // Interior: read zero-copy U_RO pixel from Dom 3: mov eax, [r9 + r11*4]
    e.s(&[0x43, 0x8B, 0x04, 0x99]);
    let jmp_store = e.jcc_placeholder(0xEB);

    let border_lbl = e.len;
    e.patch_rel8(j_b0, border_lbl);
    e.patch_rel8(j_b1, border_lbl);
    e.patch_rel8(j_b2, border_lbl);
    e.patch_rel8(j_b3, border_lbl);
    e.patch_rel8(j_b4, border_lbl);
    // mov eax, [r8 + OFF_PAL] (col_border)
    e.s(&[0x41, 0x8B, 0x80]);
    e.u32_le(OFF_PAL);

    let store_lbl = e.len;
    e.patch_rel8(jmp_store, store_lbl);
    e.patch_rel8(jmp_store_led, store_lbl);
    // mov [r8 + r11*4], eax; rol edi, 5; xor edi, eax
    e.s(&[0x43, 0x89, 0x04, 0x98, 0xC1, 0xC7, 0x05, 0x31, 0xC7]);
    // inc ecx; cmp ecx, 64; jl loop_x
    e.s(&[0xFF, 0xC1, 0x83, 0xF9, R3_TILE_W as u8]);
    e.emit_jl_rel32(loop_x);
    // inc edx; cmp edx, 14; jl loop_y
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

/// Runs the complete hardware Ring-3 `Dom 3 -> zero-copy U_RO flip -> Dom 5` compositor pipeline
/// when `health` admits presentation strictly below `y = 36`.
#[inline(never)]
pub fn run_r3_viewport_compositor(
    rt: &ProdRuntime,
    theme: ThemeId,
    samples: &[i64; 32],
    health: &mut CompositorHealthState,
    tile: &mut R3TileSurface,
) -> Option<R3DispReceipt> {
    let sw = rt.info().gop.h_res;
    let sh = rt.info().gop.v_res;
    let probe_rect = DisplayRect { x: 24, y: 48, w: 64, h: 64 };
    if !health.can_blit_dom5_surface(probe_rect, sw, sh) {
        return None;
    }
    let pal = theme_palette(theme);
    let d3_code = emit_dom3_producer();
    let d5_code = emit_dom5_compositor();

    let mut d3_regs = rt.stage_prod_domain(3, &d3_code.buf[..d3_code.len], false)?;
    let mut i = 0usize;
    while i < 32 {
        let _ = rt.write_prod_frame_u64(3, 2, (OFF_SAMPLES as usize) + i * 8, samples[i] as u64);
        i += 1;
    }
    let pal0 = (pal.shell_bg as u64) | ((pal.accent_alt as u64) << 32);
    let pal1 = (pal.accent as u64) | ((pal.spec as u64) << 32);
    let _ = rt.write_prod_frame_u64(3, 2, OFF_PAL as usize, pal0);
    let _ = rt.write_prod_frame_u64(3, 2, (OFF_PAL as usize) + 8, pal1);

    // Stage 1: Execute Dom 3 (`Studio`) at genuine hardware CPL=3!
    rt.run_prod_domain(&mut d3_regs);
    if d3_regs.trap_vec() != VEC_SYSCALL || d3_regs.rax() != 4 {
        return None;
    }

    // Stage 2: Stage Dom 5 (`DisplayServer`) + hardware zero-copy U_RW->U_RO PTE flip (Dom 3 -> Dom 5)!
    let mut d5_regs = rt.stage_prod_domain(5, &d5_code.buf[..d5_code.len], false)?;
    let d5_pal = (pal.spec as u64) | ((COL_BADGE_EMERALD as u64) << 32);
    let _ = rt.write_prod_frame_u64(5, 2, OFF_PAL as usize, d5_pal);
    if !rt.flip_prod_surface_ro(3, 5) {
        return None;
    }
    let wm_zero_px = rt.verify_prod_dom_zero_pixel_mappings(6);
    let ai_zero_px = rt.verify_prod_dom_zero_pixel_mappings(4);
    if !wm_zero_px || !ai_zero_px {
        return None;
    }

    // Stage 3: Execute Dom 5 (`DisplayServer`) at genuine hardware CPL=3!
    rt.run_prod_domain(&mut d5_regs);
    let tv = d5_regs.trap_vec();
    if tv != VEC_SYSCALL {
        health.on_dom5_trap(tv);
        tile.mark_faulted(tv, d5_regs.trap_err(), d5_regs.trap_cr2());
        let _ = rt.stage_prod_domain(5, &[0x0F, 0x0B], false);
        return None;
    }
    let checksum = d5_regs.rdi() as u32;

    // Stage 4: Read Dom 5's full 64x14 Ring-3-composited pixels into Layer-0 DisplayGate tile buffer.
    let mut q = 0usize;
    while q < R3_TILE_PIXELS / 2 {
        let word = rt.read_prod_frame_u64(5, 2, q * 8).unwrap_or(0);
        tile.pixels[q * 2] = word as u32;
        tile.pixels[q * 2 + 1] = (word >> 32) as u32;
        q += 1;
    }
    let _ = PROD_DATA_PAGE;
    tile.valid = true;
    tile.faulted = false;
    tile.frame_seq = tile.frame_seq.wrapping_add(1);
    tile.checksum = checksum;
    tile.wm_zero_px = wm_zero_px;
    tile.ai_zero_px = ai_zero_px;

    Some(R3DispReceipt {
        frame_seq: tile.frame_seq,
        checksum,
        wm_zero_px,
        ai_zero_px,
    })
}

/// Phase 10C Live Crash-Survival Probe: runs hostile `W^X` code inside unprivileged Ring-3 `Dom 5`,
/// catches genuine hardware `CPL=3 #PF` (`vec=14, err=7, cr2=PROD_CODE_VA`), transitions Verus
/// `CompositorHealthState` into quarantined fallback, and scrubs `Dom 5` + tile immediately!
#[inline(never)]
pub fn run_r3_dom5_crash_probe(
    rt: &ProdRuntime,
    health: &mut CompositorHealthState,
    tile: &mut R3TileSurface,
) -> Option<R3Dom5FaultReceipt> {
    let mut regs = rt.stage_prod_domain(5, DOM5_HOSTILE_WX_CRASH_CODE, false)?;
    rt.run_prod_domain(&mut regs);
    let vec = regs.trap_vec();
    let err = regs.trap_err();
    let cr2 = regs.trap_cr2();
    health.on_dom5_trap(vec);
    tile.mark_faulted(vec, err, cr2);
    // Unconditionally scrub faulted Dom 5 frames & XSAVE!
    let _ = rt.stage_prod_domain(5, &[0x0F, 0x0B], false);
    Some(R3Dom5FaultReceipt {
        trap_vec: vec,
        trap_err: err,
        trap_cr2: cr2,
        expected_wx_pf: vec == 14 && err == 7 && cr2 == PROD_CODE_VA,
    })
}
