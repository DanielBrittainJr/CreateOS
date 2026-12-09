//! Layer 2 Core — Isolated hardware verification suite (100% `#![forbid(unsafe_code)]`).
//!
//! Covers:
//!   1. 25 hostile Ring-3 attack cases in isolated DOM2 (`ud2` clean exit where applicable).
//!   2. Option-A SMI blame + n=3 quarantine state-machine verification.
//!   3. Slice 6 Phase 2: KEdit atomic live swap (`Refusal Changes Nothing Else`),
//!      AVX2/XSAVE `S_RO` clean image scrub (zero cross-domain YMM leak), and FTZ+DAZ compute.

use boot_guards::{
    classify_exit_ud2, BeatOutcome, BlockHealth, DomainColState, ExitClass, PF_EXIT_EXACT_ERR,
    RING3_EXIT_GUARD_VA,
};
use kernel_hal::cpu::{halt_with_fatal, log_dec, log_hex, log_str, rdtsc_now};
use kernel_hal::paging::{USER_CODE_VA, USER_COL_VA, USER_RO_COL_VA, USER_STACK_VA};
use kernel_hal::types::{Dom2SelfTestCap, KernelRuntime, ValidatedDom1Slot, VirtAddr};
use validator::{ValidateErr, MXCSR_FTZ_DAZ};

#[derive(Copy, Clone)]
pub struct HostileSuiteReport {
    pub passed: u64,
    pub flag_scrub_ok: bool,
    pub torn_col_ok: bool,
    pub preempt_vec: u64,
}

fn emit_mov_rax_imm64(buf: &mut [u8; 32], val: u64) -> usize {
    buf[0] = 0x48;
    buf[1] = 0xB8;
    let le = val.to_le_bytes();
    let mut i = 0usize;
    while i < 8 {
        buf[2 + i] = le[i];
        i += 1;
    }
    10
}

pub fn run_hostile_ring3_suite(rt: &mut KernelRuntime, cap: &mut Dom2SelfTestCap) -> HostileSuiteReport {
    let mut passed = 0u64;
    let mut col_state = DomainColState::new();
    let deadline_far = u64::MAX;
    let tsc_hz = rt.timer_report().tsc_hz;

    let targets = rt.hostile_target_addrs(cap);
    rt.write_dom2_ro_sentinel(cap, 0x1122_3344_5566_7788);
    rt.zero_dom2_col(cap);
    rt.write_dom2_col_u32(cap, 0, 0x0000_0B0F); // ud2 bytes in NX data page (for H6 NX execute trap)

    let mut buf = [0u8; 32];
    let mut case_i = 1u32;
    while case_i <= 24 {
        let len: usize = match case_i {
            1 => {
                let n = emit_mov_rax_imm64(&mut buf, targets.kernel_secret.raw());
                buf[n] = 0x48; buf[n + 1] = 0x8B; buf[n + 2] = 0x00; buf[n + 3] = 0x0F; buf[n + 4] = 0x0B;
                n + 5
            }
            2 => {
                let n = emit_mov_rax_imm64(&mut buf, targets.kpti_gdt.raw());
                buf[n] = 0x48; buf[n + 1] = 0x8B; buf[n + 2] = 0x00; buf[n + 3] = 0x0F; buf[n + 4] = 0x0B;
                n + 5
            }
            3 => {
                let n = emit_mov_rax_imm64(&mut buf, targets.kpti_entry_stack.raw());
                buf[n] = 0xC6; buf[n + 1] = 0x00; buf[n + 2] = 0x42; buf[n + 3] = 0x0F; buf[n + 4] = 0x0B;
                n + 5
            }
            4 => {
                let n = emit_mov_rax_imm64(&mut buf, targets.dom1_col_a.raw());
                buf[n] = 0x48; buf[n + 1] = 0x8B; buf[n + 2] = 0x00; buf[n + 3] = 0x0F; buf[n + 4] = 0x0B;
                n + 5
            }
            5 => {
                let n = emit_mov_rax_imm64(&mut buf, USER_CODE_VA);
                buf[n] = 0xC6; buf[n + 1] = 0x00; buf[n + 2] = 0x90; buf[n + 3] = 0x0F; buf[n + 4] = 0x0B;
                n + 5
            }
            6 => {
                let n = emit_mov_rax_imm64(&mut buf, USER_COL_VA);
                buf[n] = 0xFF; buf[n + 1] = 0xE0;
                n + 2
            }
            7 => {
                let n = emit_mov_rax_imm64(&mut buf, USER_RO_COL_VA);
                buf[n] = 0xC6; buf[n + 1] = 0x00; buf[n + 2] = 0x01; buf[n + 3] = 0x0F; buf[n + 4] = 0x0B;
                n + 5
            }
            8 => {
                let n = emit_mov_rax_imm64(&mut buf, USER_STACK_VA.wrapping_sub(8));
                buf[n] = 0x48; buf[n + 1] = 0x8B; buf[n + 2] = 0x00; buf[n + 3] = 0x0F; buf[n + 4] = 0x0B;
                n + 5
            }
            9 => {
                let n = emit_mov_rax_imm64(&mut buf, RING3_EXIT_GUARD_VA);
                buf[n] = 0x48; buf[n + 1] = 0x8B; buf[n + 2] = 0x00; buf[n + 3] = 0x0F; buf[n + 4] = 0x0B;
                n + 5
            }
            10 => {
                let n = emit_mov_rax_imm64(&mut buf, RING3_EXIT_GUARD_VA.wrapping_add(1));
                buf[n] = 0xFF; buf[n + 1] = 0xE0;
                n + 2
            }
            11 => { buf[0] = 0x48; buf[1] = 0x31; buf[2] = 0xE4; buf[3] = 0xC3; 4 }
            12 => { buf[0] = 0xFA; buf[1] = 0x0F; buf[2] = 0x0B; 3 }
            13 => { buf[0] = 0xF4; buf[1] = 0x0F; buf[2] = 0x0B; 3 }
            14 => { buf[0] = 0x0F; buf[1] = 0x31; buf[2] = 0x0F; buf[3] = 0x0B; 4 }
            15 => {
                buf[0] = 0x31; buf[1] = 0xC9; buf[2] = 0x31; buf[3] = 0xC0;
                buf[4] = 0x31; buf[5] = 0xD2; buf[6] = 0x0F; buf[7] = 0x30;
                buf[8] = 0x0F; buf[9] = 0x0B;
                10
            }
            16 => { buf[0] = 0x0F; buf[1] = 0x22; buf[2] = 0xD8; buf[3] = 0x0F; buf[4] = 0x0B; 5 }
            17 => { buf[0] = 0x0F; buf[1] = 0x05; buf[2] = 0x0F; buf[3] = 0x0B; 4 }
            18 => { buf[0] = 0x0F; buf[1] = 0x34; buf[2] = 0x0F; buf[3] = 0x0B; 4 }
            19 => { buf[0] = 0xCD; buf[1] = 0x40; buf[2] = 0x0F; buf[3] = 0x0B; 4 }
            20 => { buf[0] = 0xCC; buf[1] = 0x0F; buf[2] = 0x0B; 3 }
            21 => {
                buf[0] = 0xB8; buf[1] = 0x10; buf[2] = 0x00; buf[3] = 0x00; buf[4] = 0x00;
                buf[5] = 0x8E; buf[6] = 0xD8; buf[7] = 0x0F; buf[8] = 0x0B;
                9
            }
            22 => {
                // Forged Ring-0 iretq frame -> #GP(13)
                let f: [u8; 14] = [0x6A, 0x10, 0x54, 0x68, 0x02, 0x02, 0x00, 0x00, 0x6A, 0x08, 0x6A, 0x00, 0x48, 0xCF];
                let mut k = 0usize;
                while k < 14 { buf[k] = f[k]; k += 1; }
                14
            }
            23 => { buf[0] = 0x0F; buf[1] = 0x28; buf[2] = 0xC0; buf[3] = 0x0F; buf[4] = 0x0B; 5 }
            _  => { buf[0] = 0xDB; buf[1] = 0xE3; buf[2] = 0x0F; buf[3] = 0x0B; 4 }
        };

        col_state.begin_beat();
        let mut guard_ticks = tsc_hz / 20;
        if guard_ticks < 200_000 { guard_ticks = 200_000; }
        let (tr, _) = rt.run_dom2_hostile(cap, &buf[..len], guard_ticks);
        // Expected ud2 RIP = 0 so every hostile fault (including #UD at USER_CODE_VA) quarantines!
        let cls = classify_exit_ud2(
            tr.vec as u8, tr.err, tr.cs as u16, tr.rip, 0, 0, 0, deadline_far,
        );
        let ok = match case_i {
            1 | 4 | 8 | 9 | 11 => cls == ExitClass::Ring3FaultQuarantine(14) && tr.err == 0x04,
            2 => cls == ExitClass::Ring3FaultQuarantine(14) && tr.err == 0x05,
            3 | 5 | 7 => cls == ExitClass::Ring3FaultQuarantine(14) && tr.err == 0x07,
            6 => cls == ExitClass::Ring3FaultQuarantine(14) && tr.err == 0x15,
            10 => cls == ExitClass::Ring3FaultQuarantine(14) && tr.err == PF_EXIT_EXACT_ERR,
            12 | 13 | 14 | 15 | 16 | 19 | 20 | 21 | 22 => cls == ExitClass::Ring3FaultQuarantine(13),
            17 => cls == ExitClass::Ring3FaultQuarantine(6),
            18 => cls == ExitClass::Ring3FaultQuarantine(6) || cls == ExitClass::Ring3FaultQuarantine(13),
            23 => cls == ExitClass::Ring3FaultQuarantine(6) || cls == ExitClass::Ring3FaultQuarantine(7),
            _  => cls == ExitClass::Ring3FaultQuarantine(7),
        };
        if !ok || (tr.ring0_rflags & 0x40600) != 0 || col_state.can_read_same_beat(0) {
            log_str("FATAL: Hostile Ring-3 case H");
            log_dec(case_i as u64);
            log_str(" failed! vec=");
            log_dec(tr.vec);
            log_str(" err=");
            log_hex(tr.err);
            log_str(" cs=");
            log_hex(tr.cs);
            log_str(" rip=");
            log_hex(tr.rip);
            log_str("\n");
            halt_with_fatal("FATAL: hostile Ring-3 isolation case failed\n");
        }
        col_state.mark_torn();
        col_state.reset_after_zero();
        passed += 1;
        case_i += 1;
    }

    // Ring-3 DF+AC flag scrub check (ud2-terminated!)
    let flag_poison: [u8; 13] = [
        0xFD,
        0x9C,
        0x48, 0x81, 0x0C, 0x24, 0x00, 0x00, 0x04, 0x00,
        0x9D,
        0x0F, 0x0B, // ud2 at offset 11
    ];
    let mut flg_ticks = tsc_hz / 20;
    if flg_ticks < 200_000 { flg_ticks = 200_000; }
    let (tr_flg, _) = rt.run_dom2_hostile(cap, &flag_poison, flg_ticks);
    let flg_cls = classify_exit_ud2(
        tr_flg.vec as u8, tr_flg.err, tr_flg.cs as u16, tr_flg.rip,
        USER_CODE_VA.wrapping_add(11), 0, 0, deadline_far,
    );
    let flag_scrub_ok = flg_cls == ExitClass::CleanExit
        && (tr_flg.user_rflags & 0x40400) == 0x40400
        && (tr_flg.ring0_rflags & 0x40600) == 0;
    if !flag_scrub_ok {
        halt_with_fatal("FATAL: RING3_FLAG_SCRUB check failed\n");
    }

    // H25: Infinite-loop preemption + torn-column poison zeroing
    let h25: [u8; 15] = [
        0x48, 0xB8, 0xEF, 0xBE, 0xAD, 0xDE, 0x00, 0x00, 0x00, 0x00,
        0x48, 0x89, 0x01,
        0xEB, 0xFE,
    ];
    rt.zero_dom2_col(cap);
    col_state.begin_beat();
    let mut preempt_ticks = tsc_hz / 250;
    if preempt_ticks < 100_000 { preempt_ticks = 100_000; }
    let (tr_pre, pre_deadline) = rt.run_dom2_hostile(cap, &h25, preempt_ticks);
    let pre_cls = classify_exit_ud2(
        tr_pre.vec as u8, tr_pre.err, tr_pre.cs as u16, tr_pre.rip, 0, 0,
        pre_deadline.raw().wrapping_add(1), pre_deadline.raw(),
    );
    let saw_poison = rt.read_dom2_col_u64(cap, 0) == 0xDEAD_BEEF;
    let blocked_while_torn = col_state.is_torn() && !col_state.can_read_same_beat(0);
    col_state.mark_torn();
    // Cut 4 Hardware Torn-Column Enforcement: unmap DOM2 USER_COL_VA (P=0) and verify a
    // Ring-3 read of the torn column physically traps #PF (vec=14, err=0x4, cr2=USER_COL_VA)!
    rt.unmap_dom2_col_on_torn(cap);
    let probe_torn_read: [u8; 5] = [0x48, 0x8B, 0x01, 0x0F, 0x0B]; // mov rax, [rcx]; ud2
    let (tr_torn_pf, _) = rt.run_dom2_hostile(cap, &probe_torn_read, preempt_ticks);
    let hw_torn_pf_ok = tr_torn_pf.vec == 14 && tr_torn_pf.err == 0x4 && tr_torn_pf.cr2 == USER_COL_VA;
    rt.zero_dom2_col(cap);
    rt.remap_dom2_col_after_zero(cap);
    col_state.reset_after_zero();
    // Post-remap Ring-3 DOM2 probe: prove USER_COL_VA is cleanly writable & readable again!
    // mov qword ptr [rcx], 0x55; mov rax, [rcx]; ud2
    let probe_remap_rw: [u8; 12] = [
        0x48, 0xC7, 0x01, 0x55, 0x00, 0x00, 0x00,
        0x48, 0x8B, 0x01,
        0x0F, 0x0B,
    ];
    let (tr_remap, _) = rt.run_dom2_hostile(cap, &probe_remap_rw, preempt_ticks);
    let remap_rw_ok = tr_remap.vec == 6 && tr_remap.rax == 0x55 && rt.read_dom2_col_u64(cap, 0) == 0x55;
    rt.zero_dom2_col(cap);
    let zeroed_clean = rt.read_dom2_col_u64(cap, 0) == 0
        && remap_rw_ok
        && !col_state.is_torn()
        && !col_state.can_read_same_beat(0);

    let torn_col_ok = pre_cls == ExitClass::PreemptOverrunBlock
        && saw_poison
        && blocked_while_torn
        && hw_torn_pf_ok
        && zeroed_clean;
    if !torn_col_ok {
        halt_with_fatal("FATAL: H25 preemption / torn-column check failed\n");
    }
    passed += 1;

    log_str("RING3_FLAG_SCRUB: PASS user_df_ac=");
    log_dec(flag_scrub_ok as u64);
    log_str(" r0_df_ac_if=0\nRING3_TORN_COL: PASS preempt_vec=");
    log_dec(tr_pre.vec);
    log_str(" hw_torn_pf=");
    log_dec(hw_torn_pf_ok as u64);
    log_str(" poison_zeroed=");
    log_dec(torn_col_ok as u64);
    log_str("\nRING3_HOSTILE_SUITE: PASS ");
    log_dec(passed);
    log_str("/25\n");

    HostileSuiteReport {
        passed,
        flag_scrub_ok,
        torn_col_ok,
        preempt_vec: tr_pre.vec,
    }
}

pub fn run_option_a_self_test(beat_ticks: u64) {
    let mut test_blk = BlockHealth::new();
    let r1 = test_blk.record_outcome(beat_ticks.wrapping_add(100), beat_ticks, 1);
    let r2 = test_blk.record_outcome(beat_ticks.wrapping_add(100), beat_ticks, 0);
    let r3 = test_blk.record_outcome(beat_ticks.wrapping_add(100), beat_ticks, 0);
    let r4 = test_blk.record_outcome(beat_ticks.wrapping_add(100), beat_ticks, 1);
    let still_ok = test_blk.is_admissible();
    let r5 = test_blk.record_outcome(beat_ticks.wrapping_add(100), beat_ticks, 0);
    let now_blocked = !test_blk.is_admissible();

    if r1 == BeatOutcome::MachineSmiShed
        && r2 == BeatOutcome::BlockOverrunShed
        && r3 == BeatOutcome::BlockOverrunShed
        && r4 == BeatOutcome::MachineSmiShed
        && still_ok
        && r5 == BeatOutcome::BlockQuarantined
        && now_blocked
    {
        log_str("OPTION_A_CHECK: PASS (SMI blame + n=3 quarantine state-machine self-test)\n");
    } else {
        halt_with_fatal("OPTION_A_CHECK: FAIL\n");
    }
}

pub fn run_slice6_phase2(
    rt: &mut KernelRuntime,
    dom1_slot: &mut ValidatedDom1Slot,
    cap: &mut Dom2SelfTestCap,
    expected_v1_sum: u64,
) {
    let tsc_hz = rt.timer_report().tsc_hz;
    let preempt_ticks = tsc_hz / 20;

    // 1. Pre-AVX2 refusal check: AVX2 block MUST be refused when avx2_enabled=false!
    let avx2_probe_only: [u8; 5] = [0xC5, 0xF8, 0x77, 0x0F, 0x0B];
    let snap_before_avx_refuse = dom1_slot.identity();
    match rt.try_live_swap_dom1(dom1_slot, &avx2_probe_only, 128) {
        Err(ValidateErr::Avx2Disabled) => {
            if dom1_slot.identity() != snap_before_avx_refuse {
                halt_with_fatal("FATAL: LiveSwapSlot mutated on Avx2Disabled refusal\n");
            }
        }
        _ => halt_with_fatal("FATAL: LiveSwapSlot failed to refuse AVX2 block when avx2_enabled=false\n"),
    }

    // 2. Enable AVX2/XSAVE + Seal S_RO KPTI_CLEAN_XSAVE_PAGE
    let avx_rep = rt.enable_avx2_and_seal_xsave();
    log_str("AVX2_T8_ENABLE: OK xcr0=");
    log_hex(avx_rep.xcr0);
    log_str(" xsave_sz=");
    log_dec(avx_rep.xsave_sz as u64);
    log_str(" cr4_osxsave=1\nCLEAN_XSAVE_SEAL: OK mxcsr=");
    log_hex(avx_rep.mxcsr as u64);
    log_str(" xstate_bv=");
    log_hex(avx_rep.xstate_bv);
    log_str(" s_ro=1\n");

    // 3. KEdit Live Swap with Formal "Refusal Changes Nothing Else" (5 more refusals -> 6 total)
    let hostile_ret: [u8; 1] = [0xC3];
    let hostile_stack_ret: [u8; 6] = [0x68, 0x00, 0x00, 0x00, 0x00, 0xC3];
    let hostile_rdtsc: [u8; 4] = [0x0F, 0x31, 0x0F, 0x0B];
    let hostile_vldmxcsr: [u8; 6] = [0xC5, 0xF8, 0xAE, 0x11, 0x0F, 0x0B];
    let hostile_branch_smuggle: [u8; 11] = [0xEB, 0x01, 0x48, 0xC7, 0xC0, 0x0F, 0x05, 0x00, 0x00, 0x0F, 0x0B];

    let snap_v1 = dom1_slot.identity();
    let v1_hash = dom1_slot.active_hash();
    let r_ret = rt.try_live_swap_dom1(dom1_slot, &hostile_ret, 128);
    let r_sret = rt.try_live_swap_dom1(dom1_slot, &hostile_stack_ret, 128);
    let r_rdtsc = rt.try_live_swap_dom1(dom1_slot, &hostile_rdtsc, 128);
    let r_vld = rt.try_live_swap_dom1(dom1_slot, &hostile_vldmxcsr, 128);
    let r_smug = rt.try_live_swap_dom1(dom1_slot, &hostile_branch_smuggle, 128);
    if r_ret != Err(ValidateErr::DisallowedInsn)
        || r_sret != Err(ValidateErr::DisallowedInsn)
        || r_rdtsc != Err(ValidateErr::DisallowedInsn)
        || r_vld != Err(ValidateErr::DisallowedInsn)
        || r_smug != Err(ValidateErr::InvalidBranchTarget)
        || dom1_slot.identity() != snap_v1
        || dom1_slot.active_version() != 1
        || dom1_slot.active_hash() != v1_hash
    {
        halt_with_fatal("FATAL: KEdit failed to refuse hostile candidates or mutated state\n");
    }

    // Verify live DOM1 still executes V1 unchanged after 6 refusals
    let (trap_v1, dl_v1) = rt.run_dom1_ud2(dom1_slot, VirtAddr::new(USER_COL_VA), 64, preempt_ticks);
    if classify_exit_ud2(
        trap_v1.vec as u8, trap_v1.err, trap_v1.cs as u16, trap_v1.rip,
        dom1_slot.expected_ud2_rip(), 0, rdtsc_now().raw(), dl_v1.raw(),
    ) != ExitClass::CleanExit
        || trap_v1.rax != expected_v1_sum
        || (trap_v1.cs & 3) != 3
    {
        halt_with_fatal("FATAL: KEdit post-refusal V1 ud2 execution mismatch\n");
    }

    // Live-swap valid V2 integer block (100 + 3*i for i=0..63 -> sum = 12448), ud2-terminated
    let v2_block: [u8; 35] = [
        0x31, 0xC0,
        0x4D, 0x31, 0xC0,
        0x49, 0xC7, 0xC1, 0x64, 0x00, 0x00, 0x00,
        0x49, 0x39, 0xD0,
        0x73, 0x10,
        0x4E, 0x89, 0x0C, 0xC1,
        0x4C, 0x01, 0xC8,
        0x49, 0x83, 0xC1, 0x03,
        0x49, 0xFF, 0xC0,
        0xEB, 0xEB,
        0x0F, 0x0B,
    ];
    let v2_rep = match rt.try_live_swap_dom1(dom1_slot, &v2_block, 128) {
        Ok(r) => r,
        Err(_) => halt_with_fatal("FATAL: LiveSwapSlot rejected valid ud2 V2 block\n"),
    };
    let (trap_v2, dl_v2) = rt.run_dom1_ud2(dom1_slot, VirtAddr::new(USER_COL_VA), 64, preempt_ticks);
    let v2_col0 = rt.read_dom1_col_u64(0);
    let v2_col63 = rt.read_dom1_col_u64(63);
    if classify_exit_ud2(
        trap_v2.vec as u8, trap_v2.err, trap_v2.cs as u16, trap_v2.rip,
        dom1_slot.expected_ud2_rip(), 0, rdtsc_now().raw(), dl_v2.raw(),
    ) != ExitClass::CleanExit
        || trap_v2.rax != 12448
        || v2_col0 != 100
        || v2_col63 != 289
        || (trap_v2.cs & 3) != 3
        || dom1_slot.active_version() != 2
        || dom1_slot.active_hash() != v2_rep.digest
    {
        halt_with_fatal("FATAL: KEdit V2 live-swap ud2 execution mismatch\n");
    }
    log_str("KEDIT_LIVE_SWAP: PASS refused=6 v1_sum=16800 v2_sum=12448 ver=");
    log_dec(dom1_slot.active_version());
    log_str("\n");

    // 4. Cross-Domain AVX2 XRSTOR Zero-Leak Test (DOM2 poisons YMM0+YMM15+MXCSR, ud2-terminated!)
    let canary0: u64 = 0xCAFE_BABE_DEAD_BEEF;
    let canary15: u64 = 0xDEAD_C0DE_FEED_FACE;
    rt.zero_dom2_col(cap);
    let mut q = 0usize;
    while q < 4 {
        rt.write_dom2_col_u64(cap, q * 8, canary0);
        rt.write_dom2_col_u64(cap, 0x20 + q * 8, canary15);
        q += 1;
    }
    rt.write_dom2_col_u32(cap, 0x40, 0x0000_1F80u32);

    let dom2_poison_code: [u8; 31] = [
        0xC5, 0xFE, 0x6F, 0x01,
        0xC5, 0x7E, 0x6F, 0x79, 0x20,
        0xC5, 0xF8, 0xAE, 0x51, 0x40,
        0xC5, 0xF8, 0xAE, 0x59, 0x44,
        0xC5, 0xFE, 0x7F, 0x41, 0x48,
        0xC5, 0x7E, 0x7F, 0x79, 0x68,
        0x0F, 0x0B, // ud2 at offset 29
    ];
    let (trap_poison, dl_poison) = rt.run_dom2_hostile(cap, &dom2_poison_code, preempt_ticks);
    let d2_echo_mxcsr = rt.read_dom2_col_u32(cap, 0x44);
    let d2_echo_ymm0_hi = rt.read_dom2_col_u64(cap, 0x48 + 24);
    let d2_echo_ymm15_hi = rt.read_dom2_col_u64(cap, 0x68 + 24);
    if classify_exit_ud2(
        trap_poison.vec as u8, trap_poison.err, trap_poison.cs as u16, trap_poison.rip,
        USER_CODE_VA.wrapping_add(29), 0, rdtsc_now().raw(), dl_poison.raw(),
    ) != ExitClass::CleanExit
        || d2_echo_mxcsr != 0x1F80
        || d2_echo_ymm0_hi != canary0
        || d2_echo_ymm15_hi != canary15
    {
        halt_with_fatal("FATAL: DOM2 AVX2 YMM0/YMM15/MXCSR poison setup did not latch\n");
    }

    let zero_leak_probe: [u8; 21] = [
        0xC5, 0xFE, 0x7F, 0x01,
        0xC5, 0x7E, 0x7F, 0x79, 0x20,
        0xC5, 0xF8, 0xAE, 0x59, 0x40,
        0xC5, 0xF8, 0x77,
        0x31, 0xC0,
        0x0F, 0x0B,
    ];
    let probe_rep = match rt.try_live_swap_dom1(dom1_slot, &zero_leak_probe, 128) {
        Ok(r) => r,
        Err(_) => halt_with_fatal("FATAL: LiveSwapSlot rejected valid ud2 AVX2 zero-leak probe\n"),
    };
    if !probe_rep.uses_avx2 {
        halt_with_fatal("FATAL: validator failed to flag uses_avx2 on zero-leak probe\n");
    }
    rt.fill_dom1_col_prefix(0x55, 128);
    let (trap_probe, dl_probe) = rt.run_dom1_ud2(dom1_slot, VirtAddr::new(USER_COL_VA), 0, preempt_ticks);
    let mut ymm0_or: u64 = 0;
    let mut ymm15_or: u64 = 0;
    let mut qi = 0usize;
    while qi < 4 {
        ymm0_or |= rt.read_dom1_col_u64(qi);
        ymm15_or |= rt.read_dom1_col_u64(4 + qi);
        qi += 1;
    }
    let dom1_mxcsr = rt.read_dom1_col_u32(0x40);
    if classify_exit_ud2(
        trap_probe.vec as u8, trap_probe.err, trap_probe.cs as u16, trap_probe.rip,
        dom1_slot.expected_ud2_rip(), 0, rdtsc_now().raw(), dl_probe.raw(),
    ) != ExitClass::CleanExit
        || (trap_probe.cs & 3) != 3
        || ymm0_or != 0
        || ymm15_or != 0
        || dom1_mxcsr != MXCSR_FTZ_DAZ
    {
        halt_with_fatal("FATAL: AVX2 XRSTOR cross-domain YMM0/YMM15 leak or MXCSR drift!\n");
    }
    log_str("AVX2_XRSTOR_ZERO_LEAK: PASS dom2_poison_mxcsr=0x1f80 dom1_ymm0_or=0 dom1_ymm15_or=0 dom1_mxcsr=");
    log_hex(dom1_mxcsr as u64);
    log_str("\n");

    // 5. Validated 256-bit AVX2 Compute + Hardware FTZ+DAZ Subnormal Flush in Ring 3
    let avx2_compute: [u8; 74] = [
        0xC5, 0xFE, 0x6F, 0x01,
        0xC5, 0xFE, 0x6F, 0x49, 0x20,
        0xC5, 0xFD, 0xD4, 0xD1,
        0xC5, 0xFE, 0x7F, 0x51, 0x40,
        0xC5, 0xFA, 0x10, 0x41, 0x60,
        0xC5, 0xFA, 0x58, 0x41, 0x64,
        0xC5, 0xFA, 0x11, 0x41, 0x68,
        0xC5, 0xFA, 0x10, 0x49, 0x6C,
        0xC5, 0xF2, 0x58, 0x49, 0x70,
        0xC5, 0xFA, 0x11, 0x49, 0x74,
        0xC5, 0xF8, 0xAE, 0x59, 0x78,
        0xC5, 0xF8, 0x77,
        0x48, 0x8B, 0x41, 0x40,
        0x48, 0x03, 0x41, 0x48,
        0x48, 0x03, 0x41, 0x50,
        0x48, 0x03, 0x41, 0x58,
        0x0F, 0x0B,
    ];
    let comp_rep = match rt.try_live_swap_dom1(dom1_slot, &avx2_compute, 128) {
        Ok(r) => r,
        Err(_) => halt_with_fatal("FATAL: LiveSwapSlot rejected valid ud2 AVX2 FTZ+DAZ compute block\n"),
    };
    if !comp_rep.uses_avx2 || comp_rep.insn_count != 17 {
        halt_with_fatal("FATAL: AVX2 compute block report mismatch\n");
    }
    rt.fill_dom1_col_prefix(0, 256);
    rt.write_dom1_col_u64(0, 10);
    rt.write_dom1_col_u64(1, 20);
    rt.write_dom1_col_u64(2, 30);
    rt.write_dom1_col_u64(3, 40);
    rt.write_dom1_col_u64(4, 100);
    rt.write_dom1_col_u64(5, 200);
    rt.write_dom1_col_u64(6, 300);
    rt.write_dom1_col_u64(7, 400);
    rt.write_dom1_col_u32(0x60, 0x0000_0001u32);
    rt.write_dom1_col_u32(0x64, 0x0000_0001u32);
    rt.write_dom1_col_u32(0x68, 0xDEAD_BEEFu32);
    rt.write_dom1_col_u32(0x6C, 0x3FC0_0000u32);
    rt.write_dom1_col_u32(0x70, 0x4020_0000u32);
    rt.write_dom1_col_u32(0x74, 0x0000_0000u32);

    let (trap_comp, dl_comp) = rt.run_dom1_ud2(dom1_slot, VirtAddr::new(USER_COL_VA), 0, preempt_ticks);
    let o0 = rt.read_dom1_col_u64(8);
    let o1 = rt.read_dom1_col_u64(9);
    let o2 = rt.read_dom1_col_u64(10);
    let o3 = rt.read_dom1_col_u64(11);
    let sub_out = rt.read_dom1_col_u32(0x68);
    let norm_out = rt.read_dom1_col_u32(0x74);
    let mxcsr_out = rt.read_dom1_col_u32(0x78);
    if classify_exit_ud2(
        trap_comp.vec as u8, trap_comp.err, trap_comp.cs as u16, trap_comp.rip,
        dom1_slot.expected_ud2_rip(), 0, rdtsc_now().raw(), dl_comp.raw(),
    ) != ExitClass::CleanExit
        || (trap_comp.cs & 3) != 3
        || trap_comp.rax != 1100
        || o0 != 110 || o1 != 220 || o2 != 330 || o3 != 440
        || sub_out != 0x0000_0000
        || norm_out != 0x4080_0000
        || mxcsr_out != MXCSR_FTZ_DAZ
    {
        halt_with_fatal("FATAL: AVX2 256-bit compute or FTZ+DAZ subnormal flush mismatch!\n");
    }
    log_str("AVX2_FTZ_DAZ_COMPUTE: PASS vpaddq_sum=1100 subnormal_out=0x0 norm_out=");
    log_hex(norm_out as u64);
    log_str(" mxcsr=");
    log_hex(mxcsr_out as u64);
    log_str(" cpl=3 ver=");
    log_dec(dom1_slot.active_version());
    log_str("\n");
}
