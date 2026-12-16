//! Layer 1 HAL — Unified `ud2`-only Ring-3 staging, KPTI entry/preemption, column access, and GOP paint.
//!
//! DOM1 staging enforces Loading -> copy -> S_RO seal -> CPUID fence -> post-seal Verus
//! `validate_block` directly on the sealed `U_RX` page slice.

use core::ptr;

use boot_guards::{TimerMode, VEC_BEAT_TIMER};
use ptable::{encode_block_code_pte, encode_leaf_4k, BlockPhase, MemType, PageRights, MAX_PHYS_ADDR};
use validator::{validate_block, LiveSwapSlot};

use crate::apic::{lapic_eoi_now, lapic_read, lapic_write, DRAINING_IRR};
use crate::cpu::{
    cpu_pause, cpuid, drain_irr_pulse, fatal_halt, mfence, rdtsc, sfence, wrmsr,
    HAS_IBRS_IBPB_GLOBAL,
};
use crate::kpti::{kpti_enter_user, RunUserArgs, TrapFrame};
use crate::paging::{
    set_4k_pte_and_invlpg, BLOCK_CODE_PAGE, COL_A_PAGE, DOM1_STACK_PAGE, DOM2_CODE_PAGE,
    DOM2_COL_PAGE, DOM2_RO_COL_PAGE, DOM2_STACK_PAGE, USER_CODE_VA, USER_COL_VA, USER_STACK_VA,
};
use crate::types::TrapInfo;
use crate::{memcpy, memset};

static mut LAST_USER_CR3: u64 = 0;

#[inline(never)]
pub(crate) unsafe fn stage_dom1_code_sealed(bytes: &[u8], slot: &LiveSwapSlot) {
    stage_code_sealed(ptr::addr_of!(BLOCK_CODE_PAGE) as u64, bytes, slot)
}

#[inline(never)]
pub(crate) unsafe fn stage_code_sealed(block_phys: u64, bytes: &[u8], slot: &LiveSwapSlot) {
    if bytes.len() != slot.active_len() || bytes.len() > 4096 {
        fatal_halt("FATAL: staging length disagrees with admitted LiveSwapSlot\n");
    }
    let pte_loading = match encode_block_code_pte(block_phys, BlockPhase::Loading) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_block_code_pte(Loading) failed\n"),
    };
    if !set_4k_pte_and_invlpg(block_phys, pte_loading) {
        fatal_halt("FATAL: failed to set BLOCK_CODE_PAGE Loading PTE\n");
    }
    let dst = block_phys as *mut u8;
    memset(dst, 0xCC, 4096);
    memcpy(dst, bytes.as_ptr(), bytes.len());
    let pte_ro = match encode_leaf_4k(block_phys, PageRights::ReadOnly, MemType::Wb) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_leaf_4k(S_RO) failed\n"),
    };
    if !set_4k_pte_and_invlpg(block_phys, pte_ro) {
        fatal_halt("FATAL: failed to re-seal BLOCK_CODE_PAGE S_RO\n");
    }
    let _ = cpuid(0, 0);
    // Re-validate the sealed U_RX bytes directly in memory (closes memcpy/FNV-1a gap).
    let sealed_slice = &*ptr::slice_from_raw_parts(block_phys as *const u8, bytes.len());
    match validate_block(sealed_slice, 512) {
        Ok(rep)
            if rep.byte_len == slot.active_len()
                && rep.insn_count == slot.active_insns()
                && rep.digest == slot.active_hash()
                && rep.sha256.eq_digest(&slot.active_sha256())
                && rep.uses_avx2 == slot.active_uses_avx2() => {}
        _ => fatal_halt("FATAL: post-seal validate_block mismatch against LiveSwapSlot\n"),
    }
}

#[inline(never)]
pub(crate) unsafe fn stage_dom2_code(bytes: &[u8]) {
    if bytes.len() > 4096 {
        fatal_halt("FATAL: DOM2 hostile payload exceeds 4096 bytes\n");
    }
    let dst = (*ptr::addr_of_mut!(DOM2_CODE_PAGE)).0.as_mut_ptr();
    memset(dst, 0xCC, 4096);
    memcpy(dst, bytes.as_ptr(), bytes.len());
    let _ = cpuid(0, 0);
}

#[inline(never)]
pub(crate) unsafe fn stage_dom2_code_sealed(bytes: &[u8], slot: &LiveSwapSlot) {
    let block_phys = ptr::addr_of!(DOM2_CODE_PAGE) as u64;
    if bytes.len() != slot.active_len() || bytes.len() > 4096 {
        fatal_halt("FATAL: DOM2 consumer staging length disagrees with LiveSwapSlot\n");
    }
    let pte_loading = match encode_block_code_pte(block_phys, BlockPhase::Loading) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_block_code_pte(DOM2 Loading) failed\n"),
    };
    if !set_4k_pte_and_invlpg(block_phys, pte_loading) {
        fatal_halt("FATAL: failed to set DOM2_CODE_PAGE Loading PTE\n");
    }
    let dst = block_phys as *mut u8;
    memset(dst, 0xCC, 4096);
    memcpy(dst, bytes.as_ptr(), bytes.len());
    let pte_ro = match encode_leaf_4k(block_phys, PageRights::ReadOnly, MemType::Wb) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_leaf_4k(DOM2 S_RO) failed\n"),
    };
    if !set_4k_pte_and_invlpg(block_phys, pte_ro) {
        fatal_halt("FATAL: failed to seal DOM2_CODE_PAGE S_RO\n");
    }
    let _ = cpuid(0, 0);
    let sealed_slice = &*ptr::slice_from_raw_parts(block_phys as *const u8, bytes.len());
    match validate_block(sealed_slice, 512) {
        Ok(rep)
            if rep.byte_len == slot.active_len()
                && rep.insn_count == slot.active_insns()
                && rep.digest == slot.active_hash()
                && rep.sha256.eq_digest(&slot.active_sha256())
                && rep.uses_avx2 == slot.active_uses_avx2() => {}
        _ => fatal_halt("FATAL: post-seal validate_block mismatch on DOM2_CODE_PAGE\n"),
    }
}

#[inline(never)]
pub(crate) unsafe fn scrub_dom2_code_and_seal_ro() {
    let dst = (*ptr::addr_of_mut!(DOM2_CODE_PAGE)).0.as_mut_ptr();
    memset(dst, 0xCC, 4096);
    let pa = ptr::addr_of!(DOM2_CODE_PAGE) as u64;
    let pte_ro = match encode_leaf_4k(pa, PageRights::ReadOnly, MemType::Wb) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_leaf_4k(DOM2_CODE_PAGE S_RO) failed\n"),
    };
    if !set_4k_pte_and_invlpg(pa, pte_ro) {
        fatal_halt("FATAL: failed to seal DOM2_CODE_PAGE S_RO on revoke\n");
    }
    let _ = cpuid(0, 0);
}

#[inline(never)]
unsafe fn run_ring3_with_deadline(
    user_cr3: u64,
    arg_rcx: u64,
    arg_rdx: u64,
    do_verw: u64,
    preempt_ticks: u64,
    timer_mode: TimerMode,
    is_x2apic: bool,
    tsc_hz: u64,
    lapic_hz: u64,
    elapsed: Option<&mut u64>,
) -> (TrapInfo, u64) {
    // H4: Issue IBPB on cross-domain CR3 switch when hardware supports IBRS/IBPB
    let prev_cr3 = ptr::read_volatile(ptr::addr_of!(LAST_USER_CR3));
    if prev_cr3 != user_cr3 {
        ptr::write_volatile(ptr::addr_of_mut!(LAST_USER_CR3), user_cr3);
        if ptr::read_volatile(ptr::addr_of!(HAS_IBRS_IBPB_GLOBAL)) {
            wrmsr(0x49, 1);
        }
    }
    // H1: Drain stale pending LAPIC IRR before arming Ring-3 preemption timer
    ptr::write_volatile(ptr::addr_of_mut!(DRAINING_IRR), 1);
    drain_irr_pulse();
    ptr::write_volatile(ptr::addr_of_mut!(DRAINING_IRR), 0);

    let start_tsc = rdtsc();
    let deadline_tsc = start_tsc.wrapping_add(preempt_ticks);
    if timer_mode == TimerMode::TscDeadline {
        if !is_x2apic { mfence(); }
        wrmsr(0x6E0, deadline_tsc);
    } else {
        let mut cnt = if tsc_hz > 0 && lapic_hz > 0 {
            (preempt_ticks.wrapping_mul(lapic_hz)) / tsc_hz
        } else {
            100_000
        };
        if cnt == 0 { cnt = 1; }
        if cnt > 0xFFFF_FFFF { cnt = 0xFFFF_FFFF; }
        lapic_write(0x380, cnt as u32);
    }
    if preempt_ticks == 1 {
        let irr_off = 0x200u32 + ((VEC_BEAT_TIMER as u32) >> 5) * 0x10;
        let irr_bit = 1u32 << ((VEC_BEAT_TIMER as u32) & 31);
        let mut spins = 0u32;
        while (lapic_read(irr_off) & irr_bit) == 0 && spins < 1_000_000 {
            cpu_pause();
            spins = spins.wrapping_add(1);
        }
    }

    let mut trap = TrapFrame::zeroed();
    let args = RunUserArgs {
        user_cr3,
        user_rip: USER_CODE_VA,
        user_rsp: USER_STACK_VA.wrapping_add(4096 - 8),
        arg_rcx,
        arg_rdx,
        do_verw,
        out_trap: ptr::addr_of_mut!(trap),
    };
    crate::nvme::require_inactive();
    if let Some(ticks) = elapsed {
        // Tightest available interval without modifying the entry trampoline.
        let before = crate::cpu::rdtsc_serialized().raw();
        kpti_enter_user(ptr::addr_of!(args));
        *ticks = crate::cpu::rdtsc_serialized().raw().wrapping_sub(before);
    } else {
        kpti_enter_user(ptr::addr_of!(args));
    }

    if timer_mode == TimerMode::TscDeadline {
        wrmsr(0x6E0, 0);
        if !is_x2apic { mfence(); }
    } else {
        lapic_write(0x380, 0);
    }
    if trap.vec >= 32 && trap.vec != 255 {
        lapic_eoi_now();
    }
    if trap.vec >= 32 && trap.vec != VEC_BEAT_TIMER as u64 {
        fatal_halt("FATAL: unexpected external/spurious IRQ during Ring-3 execution\n");
    }
    (
        TrapInfo {
            vec: trap.vec,
            err: trap.err,
            rip: trap.rip,
            cs: trap.cs,
            user_rflags: trap.user_rflags,
            user_rsp: trap.user_rsp,
            user_ss: trap.user_ss,
            cr2: trap.cr2,
            ring0_rflags: trap.ring0_rflags,
            rax: trap.rax,
            rcx: trap.rcx,
            rdx: trap.rdx,
        },
        deadline_tsc,
    )
}

#[inline(never)]
pub(crate) unsafe fn run_v1l_chunk_raw(
    cr3: u64, cap: &beat_pub_v2::AttemptCapV2, verw: u64, budget: u64, mode: TimerMode, x2: bool,
    tsc: u64, lapic: u64, elapsed: Option<&mut u64>,
) -> (TrapInfo, u64) {
    // RDX is the compatibility loop count. Per-table capacities live in
    // the RO context. The scalar page remains mapped across chunk exits.
    let rows = cap.grant().expected_nrows as u64;
    run_ring3_with_deadline(cr3, crate::paging::V1_CTX_VA, rows, verw, budget, mode, x2, tsc, lapic, elapsed)
}

pub(crate) unsafe fn v1l_force_ibpb_next() {
    ptr::write_volatile(ptr::addr_of_mut!(LAST_USER_CR3), 0);
}

/// (Theorem R6) Execute synchronous immediate hardware speculation & MDS barriers AT LOCK TIME:
///   - Clears `LAST_USER_CR3 = 0`
///   - Issues immediate `wrmsr(0x49, 1)` (`IBPB`) when hardware supports IBRS/IBPB
///   - Issues immediate `VERW` (`KPTI_GDT_PAGE.verw_sel`) when hardware supports MD_CLEAR
///   - Issues `mfence()`
/// Returns `(ibpb_executed_hw, verw_executed_hw)` for honest serial telemetry!
#[inline(never)]
pub(crate) unsafe fn v1l_sync_ibpb_verw(has_md_clear: bool) -> (bool, bool) {
    ptr::write_volatile(ptr::addr_of_mut!(LAST_USER_CR3), 0);
    let ibpb_hw = if ptr::read_volatile(ptr::addr_of!(HAS_IBRS_IBPB_GLOBAL)) {
        wrmsr(0x49, 1);
        true
    } else {
        false
    };
    let verw_hw = if has_md_clear {
        crate::cpu::verw_mds_clear();
        true
    } else {
        false
    };
    mfence();
    (ibpb_hw, verw_hw)
}

#[inline(never)]
pub(crate) unsafe fn run_v1_chunk_raw(
    cr3: u64, rows: u64, verw: u64, budget: u64, mode: TimerMode, x2: bool,
    tsc: u64, lapic: u64,
) -> (TrapInfo, u64) {
    // The emitter carries its stack across chunks of a single attempt.
    run_ring3_with_deadline(cr3, crate::paging::V1_CTX_VA, rows, verw, budget, mode, x2, tsc, lapic, None)
}

#[inline(never)]
pub(crate) unsafe fn run_dom1_once_raw(
    dom1_cr3: u64,
    arg_rcx: u64,
    arg_rdx: u64,
    do_verw: u64,
    preempt_ticks: u64,
    timer_mode: TimerMode,
    is_x2apic: bool,
    tsc_hz: u64,
    lapic_hz: u64,
) -> (TrapInfo, u64) {
    let stk = (*ptr::addr_of_mut!(DOM1_STACK_PAGE)).0.as_mut_ptr();
    memset(stk, 0, 4096);
    run_ring3_with_deadline(
        dom1_cr3,
        arg_rcx,
        arg_rdx,
        do_verw,
        preempt_ticks,
        timer_mode,
        is_x2apic,
        tsc_hz,
        lapic_hz,
        None,
    )
}

#[inline(never)]
pub(crate) unsafe fn run_dom2_ud2_raw(
    dom2_cr3: u64,
    arg_rcx: u64,
    arg_rdx: u64,
    do_verw: u64,
    preempt_ticks: u64,
    timer_mode: TimerMode,
    is_x2apic: bool,
    tsc_hz: u64,
    lapic_hz: u64,
) -> (TrapInfo, u64) {
    let stk = (*ptr::addr_of_mut!(DOM2_STACK_PAGE)).0.as_mut_ptr();
    memset(stk, 0, 4096);
    run_ring3_with_deadline(
        dom2_cr3,
        arg_rcx,
        arg_rdx,
        do_verw,
        preempt_ticks,
        timer_mode,
        is_x2apic,
        tsc_hz,
        lapic_hz,
        None,
    )
}

#[inline(never)]
pub(crate) unsafe fn run_dom2_once_raw(
    dom2_cr3: u64,
    do_verw: u64,
    preempt_ticks: u64,
    timer_mode: TimerMode,
    is_x2apic: bool,
    tsc_hz: u64,
    lapic_hz: u64,
) -> (TrapInfo, u64) {
    let stk = (*ptr::addr_of_mut!(DOM2_STACK_PAGE)).0.as_mut_ptr();
    memset(stk, 0, 4096);
    run_ring3_with_deadline(
        dom2_cr3,
        USER_COL_VA,
        0,
        do_verw,
        preempt_ticks,
        timer_mode,
        is_x2apic,
        tsc_hz,
        lapic_hz,
        None,
    )
}

pub(crate) unsafe fn read_dom1_col_u64_at(index: usize) -> u64 {
    if index >= 512 {
        fatal_halt("FATAL: DOM1 col u64 read OOB\n");
    }
    let p = (*ptr::addr_of!(COL_A_PAGE)).0.as_ptr() as *const u64;
    ptr::read_volatile(p.add(index))
}

pub(crate) unsafe fn read_dom1_col_u32_at(byte_off: usize) -> u32 {
    if byte_off.checked_add(4).map_or(true, |end| end > 4096) || (byte_off & 3) != 0 {
        fatal_halt("FATAL: DOM1 col u32 read OOB\n");
    }
    let p = (*ptr::addr_of!(COL_A_PAGE)).0.as_ptr().add(byte_off) as *const u32;
    ptr::read_volatile(p)
}

pub(crate) unsafe fn write_dom1_col_u64_at(index: usize, val: u64) {
    if index >= 512 {
        fatal_halt("FATAL: DOM1 col u64 write OOB\n");
    }
    let p = (*ptr::addr_of_mut!(COL_A_PAGE)).0.as_mut_ptr() as *mut u64;
    ptr::write_volatile(p.add(index), val);
}

pub(crate) unsafe fn write_dom1_col_u32_at(byte_off: usize, val: u32) {
    if byte_off.checked_add(4).map_or(true, |end| end > 4096) || (byte_off & 3) != 0 {
        fatal_halt("FATAL: DOM1 col u32 write OOB\n");
    }
    let p = (*ptr::addr_of_mut!(COL_A_PAGE)).0.as_mut_ptr().add(byte_off) as *mut u32;
    ptr::write_volatile(p, val);
}

pub(crate) unsafe fn zero_dom1_col_prefix(val: u8, len: usize) {
    if len > 4096 {
        fatal_halt("FATAL: DOM1 col fill OOB\n");
    }
    let p = (*ptr::addr_of_mut!(COL_A_PAGE)).0.as_mut_ptr();
    memset(p, val as i32, len);
}

pub(crate) unsafe fn zero_dom2_col() {
    let p = (*ptr::addr_of_mut!(DOM2_COL_PAGE)).0.as_mut_ptr();
    memset(p, 0, 4096);
}

pub(crate) unsafe fn write_dom2_ro_col_u64(val: u64) {
    let p = (*ptr::addr_of_mut!(DOM2_RO_COL_PAGE)).0.as_mut_ptr() as *mut u64;
    ptr::write_volatile(p, val);
}

pub(crate) unsafe fn write_dom2_col_u64_at(byte_off: usize, val: u64) {
    if byte_off.checked_add(8).map_or(true, |end| end > 4096) || (byte_off & 7) != 0 {
        fatal_halt("FATAL: DOM2 col u64 write OOB\n");
    }
    let p = (*ptr::addr_of_mut!(DOM2_COL_PAGE)).0.as_mut_ptr().add(byte_off) as *mut u64;
    ptr::write_volatile(p, val);
}

pub(crate) unsafe fn write_dom2_col_u32_at(byte_off: usize, val: u32) {
    if byte_off.checked_add(4).map_or(true, |end| end > 4096) || (byte_off & 3) != 0 {
        fatal_halt("FATAL: DOM2 col u32 write OOB\n");
    }
    let p = (*ptr::addr_of_mut!(DOM2_COL_PAGE)).0.as_mut_ptr().add(byte_off) as *mut u32;
    ptr::write_volatile(p, val);
}

pub(crate) unsafe fn read_dom2_col_u64_at(byte_off: usize) -> u64 {
    if byte_off.checked_add(8).map_or(true, |end| end > 4096) || (byte_off & 7) != 0 {
        fatal_halt("FATAL: DOM2 col u64 read OOB\n");
    }
    let p = (*ptr::addr_of!(DOM2_COL_PAGE)).0.as_ptr().add(byte_off) as *const u64;
    ptr::read_volatile(p)
}

pub(crate) unsafe fn read_dom2_col_u32_at(byte_off: usize) -> u32 {
    if byte_off.checked_add(4).map_or(true, |end| end > 4096) || (byte_off & 3) != 0 {
        fatal_halt("FATAL: DOM2 col u32 read OOB\n");
    }
    let p = (*ptr::addr_of!(DOM2_COL_PAGE)).0.as_ptr().add(byte_off) as *const u32;
    ptr::read_volatile(p)
}

pub(crate) unsafe fn paint_gop_heartbeat(
    fb_base: u64,
    fb_size: u64,
    ppsl: u32,
    h_res: u32,
    v_res: u32,
    beat: u64,
) {
    if fb_base == 0 || fb_base >= MAX_PHYS_ADDR || h_res < 32 || v_res < 32 || ppsl < h_res {
        return;
    }
    let need_bytes = (24u64).checked_mul(ppsl as u64).and_then(|p| p.checked_mul(4));
    if need_bytes.map_or(true, |b| b > fb_size) {
        return;
    }
    let fb = fb_base as *mut u32;
    let color: u32 = if (beat & 1) == 0 { 0x0020_D080 } else { 0x0030_90FF };
    let bar_w = if h_res > 64 { 64u32 } else { h_res };
    let mut y = 8u32;
    while y < 24 {
        let row = (y as usize).wrapping_mul(ppsl as usize);
        let mut x = 8u32;
        while x < bar_w {
            ptr::write_volatile(fb.add(row.wrapping_add(x as usize)), color);
            x = x.wrapping_add(1);
        }
        y = y.wrapping_add(1);
    }
}


pub(crate) unsafe fn paint_optical_rows(
    fb_base: u64, fb_size: u64, ppsl: u32, h_res: u32, v_res: u32, rows: &[[u8; 14]; 7],
) {
    if fb_base == 0 || fb_base >= MAX_PHYS_ADDR || h_res < 640 || v_res < 360 || ppsl < h_res {
        return;
    }
    let need_bytes = (v_res as u64).checked_mul(ppsl as u64).and_then(|p| p.checked_mul(4));
    if need_bytes.map_or(true, |b| b > fb_size || b > MAX_PHYS_ADDR - fb_base) {
        return;
    }
    let fb = fb_base as *mut u32;
    let x = h_res as usize * 40 / 1000;
    let width = h_res as usize * 920 / 1000 / 118;
    for (i, payload) in rows.iter().enumerate() {
        // Seven equal 72 per mille bands. Cut 8 starts at 700.
        let (y, end) = (70 + 90*i, 142 + 90*i);
        let top = v_res as usize * y / 1000;
        let bottom = v_res as usize * end / 1000;
        for cell in 0..118 {
            let on = if cell < 6 { cell & 1 == 0 } else {
                let bit = cell - 6;
                payload[bit / 8] & (0x80 >> (bit % 8)) != 0
            };
            let left = x + cell * width;
            for line in top..bottom {
                for col in left..left + width {
                    ptr::write_volatile(fb.add(line * ppsl as usize + col), if on { 0xffffff } else { 0 });
                }
            }
        }
    }
    sfence();
}

// Low 16 bits of FNV-1a/32, over all UTF-8 bytes (including newline).
fn fatal_payload(msg: &str) -> [u8; 7] {
    let hash = msg.bytes().fold(0x811c_9dc5u32, |h,b| (h ^ b as u32).wrapping_mul(0x0100_0193));
    let [hi, lo] = (hash as u16).to_be_bytes();
    let len = msg.len().min(255) as u8;
    [0xEE, hi, lo, len, 0xFA, 0x11, 0xEE ^ hi ^ lo ^ len ^ 0xFA ^ 0x11]
}

pub(crate) unsafe fn paint_fatal_bar(g: crate::types::GopInfo, msg: &str) -> bool {
    let base = g.fb_base.raw();
    let size = (g.v_res as u64 * g.ppsl as u64).checked_mul(4);
    if base == 0 || base >= MAX_PHYS_ADDR || base % 4 != 0
        || g.h_res < 640 || g.v_res < 360 || g.ppsl < g.h_res
        || g.h_res > u32::MAX / 46 || g.v_res > u32::MAX / 92
        || size.map_or(true, |b| b > g.fb_size || b > MAX_PHYS_ADDR - base) {
        return false;
    }
    // Cut 8 already fills crimson for non-FF payloads and ends in sfence.
    paint_optical_telemetry_bar(base, g.fb_size, g.ppsl, g.h_res, g.v_res, &fatal_payload(msg));
    true
}

pub(crate) unsafe fn paint_optical_telemetry_bar(
    fb_base: u64,
    fb_size: u64,
    ppsl: u32,
    h_res: u32,
    v_res: u32,
    payload: &[u8; 7],
) {
    if fb_base == 0 || fb_base >= MAX_PHYS_ADDR || h_res < 640 || v_res < 360 || ppsl < h_res {
        return;
    }
    let need_bytes = (v_res as u64).checked_mul(ppsl as u64).and_then(|p| p.checked_mul(4));
    if need_bytes.map_or(true, |b| b > fb_size) {
        return;
    }
    let fb = fb_base as *mut u32;
    let bg_color: u32 = if payload[0] == 0xFF { 0x000A_4A24 } else { 0x006A_1010 };
    let mut y = 0u32;
    while y < v_res {
        let row = (y as usize).wrapping_mul(ppsl as usize);
        let mut x = 0u32;
        while x < h_res {
            ptr::write_volatile(fb.add(row.wrapping_add(x as usize)), bg_color);
            x = x.wrapping_add(1);
        }
        y = y.wrapping_add(1);
    }

    let margin_x = (h_res.wrapping_mul(38)) / 100;
    let bar_w = (h_res.wrapping_mul(46)) / 100;
    let cell_w = bar_w / 62;
    let y0 = (v_res.wrapping_mul(70)) / 100;
    let y1 = (v_res.wrapping_mul(92)) / 100;
    let mut cell = 0u32;
    while cell < 62 {
        let bit_on = if cell < 6 {
            (cell & 1) == 0
        } else {
            let bit_idx = (cell.wrapping_sub(6)) as usize;
            let byte_i = bit_idx >> 3;
            let bit_i = 7usize.wrapping_sub(bit_idx & 7);
            ((*payload.as_ptr().add(byte_i) >> bit_i) & 1) != 0
        };
        let col: u32 = if bit_on { 0x00FF_FFFF } else { 0x0000_0000 };
        let x0 = margin_x.wrapping_add(cell.wrapping_mul(cell_w));
        let x1 = x0.wrapping_add(cell_w);
        let mut yy = y0;
        while yy < y1 {
            let row = (yy as usize).wrapping_mul(ppsl as usize);
            let mut xx = x0;
            while xx < x1 {
                ptr::write_volatile(fb.add(row.wrapping_add(xx as usize)), col);
                xx = xx.wrapping_add(1);
            }
            yy = yy.wrapping_add(1);
        }
        cell = cell.wrapping_add(1);
    }
    sfence();
}

