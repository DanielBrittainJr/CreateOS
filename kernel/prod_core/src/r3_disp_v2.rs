//! Phase 9 Real Ring-3 Display Compositor Pipeline (`Dom 3 -> SYS_SURFACE_COMMIT -> Dom 5 -> DisplayGate`).
//!
//! Strictly `#![forbid(unsafe_code)]`, zero floats, zero SIMD, zero heap allocation.
//! Executes TWO genuine isolated hardware `CPL=3, CS=0x33` user domains per live viewport refresh:
//!   1. `Dom 3` (`Studio`): native x86-64 machine code reads the latest `32` Block-kernel outputs
//!      and theme palette from its private `U_RW` frame (`PROD_DATA_VA`), renders a `32x16` RGB
//!      spectrum tile into `[PROD_DATA_VA + 0..2048)`, and traps `int 0x80 (SYS_SURFACE_COMMIT)`.
//!   2. Hardware Zero-Copy PTE Flip (`rt.flip_prod_surface_ro(3, 5)`): strips `PTE_RW` on `Dom 3`
//!      (`U_RW -> U_RO`), maps the EXACT same physical frame `U_RO` at `PROD_SHARED_RO_VA` inside
//!      `Dom 5` (`DisplayServer`), and verifies `Dom 6` (`WM`) & `Dom 4` (`AI Clerk`) still hold
//!      ZERO pixel mappings!
//!   3. `Dom 5` (`DisplayServer`): native x86-64 machine code reads `Dom 3`'s shared `U_RO` surface
//!      from `PROD_SHARED_RO_VA`, composites a theme-beveled frame border + XOR integrity checksum,
//!      and returns via `int 0x80`.
//!   4. Layer-0 `DisplayGate` reads `Dom 5`'s Ring-3-composited tile into `.bss` `R3TileSurface`
//!      (scrubbed unconditionally on `Super+L` and `Ctrl+Alt+Delete`) and blits strictly below `y=36`.
#![forbid(unsafe_code)]

use kernel_hal::prod_kpti::{PROD_DATA_PAGE, PROD_SHARED_RO_VA};
use kernel_hal::types::ProdRuntime;

use crate::surface_v2::{theme_palette, ThemeId};

pub const R3_TILE_W: usize = 32;
pub const R3_TILE_H: usize = 16;
pub const R3_TILE_PIXELS: usize = R3_TILE_W * R3_TILE_H; // 512 u32 = 2,048 B

const VEC_SYSCALL: u64 = 0x80;

pub struct R3TileSurface {
    pub valid: bool,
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
}

#[derive(Copy, Clone)]
pub struct R3DispReceipt {
    pub frame_seq: u32,
    pub checksum: u32,
    pub wm_zero_px: bool,
    pub ai_zero_px: bool,
}

struct TinyEmit {
    buf: [u8; 256],
    len: usize,
}

impl TinyEmit {
    fn new() -> Self {
        Self { buf: [0u8; 256], len: 0 }
    }
    fn b(&mut self, v: u8) {
        if self.len < 256 {
            self.buf[self.len] = v;
            self.len += 1;
        }
    }
    fn s(&mut self, xs: &[u8]) {
        let mut i = 0usize;
        while i < xs.len() {
            self.b(xs[i]);
            i += 1;
        }
    }
    fn u32_le(&mut self, v: u32) {
        self.s(&v.to_le_bytes());
    }
    fn u64_le(&mut self, v: u64) {
        self.s(&v.to_le_bytes());
    }
    fn jcc_placeholder(&mut self, op: u8) -> usize {
        self.b(op);
        let pos = self.len;
        self.b(0);
        pos
    }
    fn patch_rel8(&mut self, slot: usize, target: usize) {
        let rel = (target as isize) - ((slot + 1) as isize);
        self.buf[slot] = (rel as i8) as u8;
    }
    fn emit_rel8_back(&mut self, op: u8, target: usize) {
        self.b(op);
        let rel = (target as isize) - ((self.len + 1) as isize);
        self.b((rel as i8) as u8);
    }
}

/// Emits native x86-64 Ring-3 code for `Dom 3` (`Studio`) producing a `32x16` RGB spectrum tile
/// inside `[r8 + 0..2048)` from `out[0..32]` at `[r8 + 2048..2304)` + palette at `[r8 + 2304..2316)`.
#[inline(never)]
fn emit_dom3_producer() -> TinyEmit {
    let mut e = TinyEmit::new();
    // xor ecx, ecx (x = 0..32)
    e.s(&[0x31, 0xC9]);
    let loop_x = e.len;
    // mov rax, qword ptr [r8 + rcx*8 + 2048]
    e.s(&[0x49, 0x8B, 0x84, 0xC8]);
    e.u32_le(2048);
    // abs(rax): test rax, rax; jns +3; neg rax
    e.s(&[0x48, 0x85, 0xC0, 0x79, 0x03, 0x48, 0xF7, 0xD8]);
    // bar height h = ((rax >> 4) & 11) + 2 (2..=13); top_y (r10d) = 15 - h (2..=13, always inside 1..14 border!)
    e.s(&[0x48, 0xC1, 0xE8, 0x04, 0x83, 0xE0, 0x0B, 0x83, 0xC0, 0x02]);
    e.s(&[0x41, 0xBA]);
    e.u32_le((R3_TILE_H - 1) as u32);
    e.s(&[0x41, 0x29, 0xC2]); // sub r10d, eax

    // xor edx, edx (y = 0..16)
    e.s(&[0x31, 0xD2]);
    let loop_y = e.len;
    // mov eax, [r8 + 2304] (col_bg)
    e.s(&[0x41, 0x8B, 0x80]);
    e.u32_le(2304);
    // cmp edx, r10d
    e.s(&[0x44, 0x39, 0xD2]);
    let jb_write = e.jcc_placeholder(0x72);
    let je_peak = e.jcc_placeholder(0x74);
    // mov eax, [r8 + 2308] (col_bar)
    e.s(&[0x41, 0x8B, 0x80]);
    e.u32_le(2308);
    let jmp_write = e.jcc_placeholder(0xEB);

    let peak_lbl = e.len;
    e.patch_rel8(je_peak, peak_lbl);
    // mov eax, [r8 + 2312] (col_peak)
    e.s(&[0x41, 0x8B, 0x80]);
    e.u32_le(2312);

    let write_lbl = e.len;
    e.patch_rel8(jb_write, write_lbl);
    e.patch_rel8(jmp_write, write_lbl);
    // r11d = (edx << 5) + ecx; mov [r8 + r11*4], eax
    e.s(&[0x41, 0x89, 0xD3, 0x41, 0xC1, 0xE3, 0x05, 0x41, 0x01, 0xCB, 0x43, 0x89, 0x04, 0x98]);
    // inc edx; cmp edx, 16; jl loop_y
    e.s(&[0xFF, 0xC2, 0x83, 0xFA, R3_TILE_H as u8]);
    e.emit_rel8_back(0x7C, loop_y);
    // inc ecx; cmp ecx, 32; jl loop_x
    e.s(&[0xFF, 0xC1, 0x83, 0xF9, R3_TILE_W as u8]);
    e.emit_rel8_back(0x7C, loop_x);
    // mov eax, 4 (SYS_SURFACE_COMMIT); mov edi, 512; int 0x80; ud2
    e.s(&[0xB8, 0x04, 0x00, 0x00, 0x00, 0xBF]);
    e.u32_le(R3_TILE_PIXELS as u32);
    e.s(&[0xCD, 0x80, 0x0F, 0x0B]);
    e
}

/// Emits native x86-64 Ring-3 code for `Dom 5` (`DisplayServer`) reading `Dom 3`'s zero-copy
/// `U_RO` surface at `PROD_SHARED_RO_VA`, compositing a 1-px theme border into `Dom 5`'s
/// output frame `[r8 + 0..2048)`, and returning an XOR pixel checksum in `rdi`.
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
    // r11d = (edx << 5) + ecx
    e.s(&[0x41, 0x89, 0xD3, 0x41, 0xC1, 0xE3, 0x05, 0x41, 0x01, 0xCB]);
    // Border check: y==0 || y==15 || x==0 || x==31
    e.s(&[0x85, 0xD2]);
    let j_b0 = e.jcc_placeholder(0x74);
    e.s(&[0x83, 0xFA, (R3_TILE_H - 1) as u8]);
    let j_b1 = e.jcc_placeholder(0x74);
    e.s(&[0x85, 0xC9]);
    let j_b2 = e.jcc_placeholder(0x74);
    e.s(&[0x83, 0xF9, (R3_TILE_W - 1) as u8]);
    let j_b3 = e.jcc_placeholder(0x74);
    // Interior: read zero-copy U_RO pixel from Dom 3: mov eax, [r9 + r11*4]
    e.s(&[0x43, 0x8B, 0x04, 0x99]);
    let jmp_store = e.jcc_placeholder(0xEB);

    let border_lbl = e.len;
    e.patch_rel8(j_b0, border_lbl);
    e.patch_rel8(j_b1, border_lbl);
    e.patch_rel8(j_b2, border_lbl);
    e.patch_rel8(j_b3, border_lbl);
    // mov eax, [r8 + 2304] (col_border)
    e.s(&[0x41, 0x8B, 0x80]);
    e.u32_le(2304);

    let store_lbl = e.len;
    e.patch_rel8(jmp_store, store_lbl);
    // mov [r8 + r11*4], eax; rol edi, 5; xor edi, eax
    e.s(&[0x43, 0x89, 0x04, 0x98, 0xC1, 0xC7, 0x05, 0x31, 0xC7]);
    // inc ecx; cmp ecx, 32; jl loop_x
    e.s(&[0xFF, 0xC1, 0x83, 0xF9, R3_TILE_W as u8]);
    e.emit_rel8_back(0x7C, loop_x);
    // inc edx; cmp edx, 16; jl loop_y
    e.s(&[0xFF, 0xC2, 0x83, 0xFA, R3_TILE_H as u8]);
    e.emit_rel8_back(0x7C, loop_y);
    // xor eax, eax (SYS_YIELD_BEAT); int 0x80; ud2
    e.s(&[0x31, 0xC0, 0xCD, 0x80, 0x0F, 0x0B]);
    e
}

/// Runs the complete hardware Ring-3 `Dom 3 -> zero-copy U_RO flip -> Dom 5` compositor pipeline
/// and populates `tile` for clipped Layer-0 `DisplayGate` presentation strictly below `y = 36`.
#[inline(never)]
pub fn run_r3_viewport_compositor(
    rt: &ProdRuntime,
    theme: ThemeId,
    samples: &[i64; 32],
    tile: &mut R3TileSurface,
) -> Option<R3DispReceipt> {
    let pal = theme_palette(theme);
    let d3_code = emit_dom3_producer();
    let d5_code = emit_dom5_compositor();

    let mut d3_regs = rt.stage_prod_domain(3, &d3_code.buf[..d3_code.len], false)?;
    let mut i = 0usize;
    while i < 32 {
        let _ = rt.write_prod_frame_u64(3, 2, 2048 + i * 8, samples[i] as u64);
        i += 1;
    }
    let pal0 = (pal.shell_bg as u64) | ((pal.accent_alt as u64) << 32);
    let pal1 = (pal.accent as u64) | ((pal.spec as u64) << 32);
    let _ = rt.write_prod_frame_u64(3, 2, 2304, pal0);
    let _ = rt.write_prod_frame_u64(3, 2, 2312, pal1);

    // Stage 1: Execute Dom 3 (`Studio`) at genuine hardware CPL=3!
    rt.run_prod_domain(&mut d3_regs);
    if d3_regs.trap_vec() != VEC_SYSCALL || d3_regs.rax() != 4 {
        return None;
    }

    // Stage 2: Stage Dom 5 (`DisplayServer`) + hardware zero-copy U_RW->U_RO PTE flip (Dom 3 -> Dom 5)!
    let mut d5_regs = rt.stage_prod_domain(5, &d5_code.buf[..d5_code.len], false)?;
    let _ = rt.write_prod_frame_u64(5, 2, 2304, pal.spec as u64);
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
    if d5_regs.trap_vec() != VEC_SYSCALL {
        return None;
    }
    let checksum = d5_regs.rdi() as u32;

    // Stage 4: Read Dom 5's Ring-3-composited pixels into Layer-0 DisplayGate tile buffer.
    let mut q = 0usize;
    while q < R3_TILE_PIXELS / 2 {
        let word = rt.read_prod_frame_u64(5, 2, q * 8).unwrap_or(0);
        tile.pixels[q * 2] = word as u32;
        tile.pixels[q * 2 + 1] = (word >> 32) as u32;
        q += 1;
    }
    let _ = PROD_DATA_PAGE; // Reference constant cleanly
    tile.valid = true;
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
