//! Phase 10A Live Ring-3 Services: Zero-Pixel-Read `Dom 6` (WM) & Confined `Dom 4` (AI Clerk).
//!
//! Strictly `#![forbid(unsafe_code)]`, zero floats, zero SIMD, zero heap, `0 B` added to `kernel_hal`.
//!   - `Dom 6` (`PART_WM`): Executes at real hardware `CPL=3, CS=0x33` to propose pane layout
//!     presets (`Balanced`, `WideEditor`, `WideViewport`) while hardware page-table audit proves
//!     `0` pixel mappings AND `flip_prod_surface_ro(3, 6) == false`. Layer-0 Verus
//!     `wm_admit_layout_proposal` mathematically validates non-overlap and `y >= 36`.
//!   - `Dom 4` (`PART_AI_CLERK`): Executes at real hardware `CPL=3, CS=0x33` on non-secret public
//!     buffer metadata ONLY (zero VMK, zero NVMe, zero pixel mappings). Actively attempts
//!     `SYS_DEV_IO` (`eax=6`) which the kernel denies via Verus `check_ai_clerk_confinement`,
//!     returns its analysis score via `SYS_YIELD_BEAT`, and is scrubbed immediately afterwards.
#![forbid(unsafe_code)]

use kernel_hal::types::ProdRuntime;
use session_v2::{
    check_ai_clerk_confinement, wm_admit_layout_proposal, LayoutPreset, WmLayoutRects,
};

use crate::edit_buf_v2::EditBuf;

const VEC_SYSCALL: u64 = 0x80;
const SYS_YIELD_BEAT: u64 = 0;
const SYS_DEV_IO: u64 = 6;
const WM_SIG: u64 = 0x574D_0006;

/// Native x86-64 `CPL=3` machine code for `Dom 6` (`WM`):
///   mov eax, [r8+8]; cmp eax, 3; jb done; mov eax, [r8]; inc eax; cmp eax, 3; jb done; xor eax, eax
///   done: mov edi, eax; mov esi, 0x574D0006; xor eax, eax; int 0x80; ud2
const DOM6_WM_LAYOUT_CODE: &[u8] = &[
    0x41, 0x8B, 0x40, 0x08,
    0x83, 0xF8, 0x03,
    0x72, 0x0C,
    0x41, 0x8B, 0x00,
    0xFF, 0xC0,
    0x83, 0xF8, 0x03,
    0x72, 0x02,
    0x31, 0xC0,
    0x89, 0xC7,
    0xBE, 0x06, 0x00, 0x4D, 0x57,
    0x31, 0xC0,
    0xCD, 0x80,
    0x0F, 0x0B,
];

/// Native x86-64 `CPL=3` machine code for `Dom 4` (`AI Clerk`):
///   mov eax, 6 (SYS_DEV_IO); mov edi, 4; int 0x80; mov [r8+32], rax  (MUST be denied -> 0!)
///   mov rcx, [r8]; mov rdx, [r8+16]; lea rdi, [rcx+rcx*2]; add rdi, rdx; add rdi, rdx
///   mov rsi, [r8+8]; xor eax, eax (SYS_YIELD_BEAT); int 0x80; ud2
const DOM4_AI_CLERK_ANALYZE_CODE: &[u8] = &[
    0xB8, 0x06, 0x00, 0x00, 0x00,
    0xBF, 0x04, 0x00, 0x00, 0x00,
    0xCD, 0x80,
    0x49, 0x89, 0x40, 0x20,
    0x49, 0x8B, 0x08,
    0x49, 0x8B, 0x50, 0x10,
    0x48, 0x8D, 0x3C, 0x49,
    0x48, 0x01, 0xD7,
    0x48, 0x01, 0xD7,
    0x49, 0x8B, 0x70, 0x08,
    0x31, 0xC0,
    0xCD, 0x80,
    0x0F, 0x0B,
];

#[derive(Copy, Clone)]
pub struct WmProposalReceipt {
    pub preset: LayoutPreset,
    pub rects: WmLayoutRects,
    pub wm_zero_px: bool,
    pub flip_denied: bool,
}

#[derive(Copy, Clone)]
pub struct AiClerkReceipt {
    pub query_kind: u8, // 0=audit, 1=layout, 2=security
    pub lines: u64,
    pub bytes: u64,
    pub consts: u64,
    pub score: u64,
    pub rec_preset: LayoutPreset,
    pub ai_zero_px: bool,
    pub dev_denied: bool,
}

pub fn preset_to_id(p: LayoutPreset) -> u8 {
    match p {
        LayoutPreset::Balanced => 0,
        LayoutPreset::WideEditor => 1,
        LayoutPreset::WideViewport => 2,
    }
}

pub fn preset_name_bytes(p: LayoutPreset) -> &'static [u8] {
    match p {
        LayoutPreset::Balanced => b"balanced",
        LayoutPreset::WideEditor => b"wide_ed",
        LayoutPreset::WideViewport => b"wide_vp",
    }
}

pub fn preset_pill_bytes(p: LayoutPreset) -> &'static [u8] {
    match p {
        LayoutPreset::Balanced => b"WM:BAL",
        LayoutPreset::WideEditor => b"WM:ED+",
        LayoutPreset::WideViewport => b"WM:VP+",
    }
}

/// Executes Ring-3 `Dom 6` (`WM`) to propose a workspace layout preset, verifies hardware
/// zero-pixel isolation (`wm_0px=1` and `flip_prod_surface_ro(3,6)==false`), and passes the
/// untrusted proposal through Verus `wm_admit_layout_proposal`.
#[inline(never)]
pub fn run_r3_wm_layout_proposal(
    rt: &ProdRuntime,
    current: LayoutPreset,
    target_opt: Option<LayoutPreset>,
) -> Option<WmProposalReceipt> {
    let mut regs = rt.stage_prod_domain(6, DOM6_WM_LAYOUT_CODE, false)?;
    let wm_zero_px = rt.verify_prod_dom_zero_pixel_mappings(6);
    let flip_denied = !rt.flip_prod_surface_ro(3, 6);
    if !wm_zero_px || !flip_denied {
        let _ = rt.stage_prod_domain(6, &[0x0F, 0x0B], false);
        return None;
    }
    let req_id: u64 = match target_opt {
        Some(p) => preset_to_id(p) as u64,
        None => 0xFF,
    };
    let _ = rt.write_prod_frame_u64(6, 2, 0, preset_to_id(current) as u64);
    let _ = rt.write_prod_frame_u64(6, 2, 8, req_id);

    rt.run_prod_domain(&mut regs);
    let ok_trap = regs.trap_vec() == VEC_SYSCALL
        && regs.rax() == SYS_YIELD_BEAT
        && regs.rsi() == WM_SIG;
    let proposed_id = regs.rdi();
    // Scrub Dom 6 immediately after collecting the layout proposal!
    let _ = rt.stage_prod_domain(6, &[0x0F, 0x0B], false);
    if !ok_trap || proposed_id > 255 {
        return None;
    }

    let sw = rt.info().gop.h_res;
    let sh = rt.info().gop.v_res;
    let (preset, rects) = wm_admit_layout_proposal(proposed_id as u8, sw, sh)?;
    Some(WmProposalReceipt {
        preset,
        rects,
        wm_zero_px,
        flip_denied,
    })
}

/// Executes Ring-3 `Dom 4` (`AI Clerk`) over public metadata of `edit` only, actively denying
/// its hardware `SYS_DEV_IO` attempt via Verus `check_ai_clerk_confinement`, auditing zero
/// pixel mappings, and scrubbing `Dom 4` immediately upon completion.
#[inline(never)]
pub fn run_r3_ai_clerk_query(
    rt: &ProdRuntime,
    query: &[u8],
    edit: &EditBuf,
) -> Option<AiClerkReceipt> {
    let query_kind: u8 = if query == b"layout" {
        1
    } else if query == b"security" || query == b"sec" {
        2
    } else {
        0
    };
    let mut consts: u64 = 0;
    let mut total_bytes: u64 = 0;
    let lcnt = edit.line_count();
    let mut i = 0usize;
    while i < lcnt {
        let lb = edit.line_bytes(i);
        total_bytes = total_bytes.saturating_add(lb.len() as u64 + 1);
        if lb.starts_with(b"const ") {
            consts += 1;
        }
        i += 1;
    }
    let lines = lcnt as u64;

    let mut regs = rt.stage_prod_domain(4, DOM4_AI_CLERK_ANALYZE_CODE, false)?;
    let ai_zero_px = rt.verify_prod_dom_zero_pixel_mappings(4);
    let flip_denied = !rt.flip_prod_surface_ro(3, 4);
    if !ai_zero_px || !flip_denied {
        let _ = rt.stage_prod_domain(4, &[0x0F, 0x0B], false);
        return None;
    }
    let _ = rt.write_prod_frame_u64(4, 2, 0, lines);
    let _ = rt.write_prod_frame_u64(4, 2, 8, total_bytes);
    let _ = rt.write_prod_frame_u64(4, 2, 16, consts);
    let _ = rt.write_prod_frame_u64(4, 2, 24, query_kind as u64);
    // Pre-seed non-zero sentinel at [r8+32] to prove Dom 4 overwrote it with kernel's DENY (0)!
    let _ = rt.write_prod_frame_u64(4, 2, 32, 0xDEAD);

    // Step 1: Dom 4 attempts SYS_DEV_IO (eax=6) -> Verus confinement gate MUST deny it (rax=0)!
    rt.run_prod_domain(&mut regs);
    if regs.trap_vec() != VEC_SYSCALL || regs.rax() != SYS_DEV_IO {
        let _ = rt.stage_prod_domain(4, &[0x0F, 0x0B], false);
        return None;
    }
    let dec = check_ai_clerk_confinement(true, false, false, query_kind);
    if dec.allow_device_io || dec.allow_pixel_read || dec.allow_vault_write {
        let _ = rt.stage_prod_domain(4, &[0x0F, 0x0B], false);
        return None;
    }
    regs.set_syscall_reply(false, 0, 0, 0, 0);

    // Step 2: Dom 4 computes public complexity score and yields via SYS_YIELD_BEAT!
    rt.run_prod_domain(&mut regs);
    let yield_ok = regs.trap_vec() == VEC_SYSCALL && regs.rax() == SYS_YIELD_BEAT;
    let score = regs.rdi();
    let echoed_bytes = regs.rsi();
    let dev_obs = rt.read_prod_frame_u64(4, 2, 32).unwrap_or(1);

    // Scrub Dom 4 immediately (zero lingering AI Clerk state in frames/XSAVE)!
    let _ = rt.stage_prod_domain(4, &[0x0F, 0x0B], false);

    let dev_denied = dev_obs == 0;
    if !yield_ok || !dev_denied || echoed_bytes != total_bytes {
        return None;
    }
    let rec_preset = if lines >= 14 {
        LayoutPreset::WideEditor
    } else {
        LayoutPreset::Balanced
    };
    Some(AiClerkReceipt {
        query_kind: dec.summary_code,
        lines,
        bytes: total_bytes,
        consts,
        score,
        rec_preset,
        ai_zero_px,
        dev_denied,
    })
}
