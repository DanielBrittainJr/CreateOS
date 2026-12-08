//! Layer 2 Core — Unified `ud2`-only 60 Hz & 144 Hz beat runner + Gregory 8.6.4.8 RDTSC cycle trap.
//!
//! 100% `#![forbid(unsafe_code)]`. Requires `&ValidatedDom1Slot` so unvalidated code or legacy
//! `ret/#PF` blocks physically cannot execute on the beat loop.

use boot_guards::{
    classify_exit_ud2, BeatClock, BeatOutcome, BlockHealth, DomainColState, ExitClass,
    MonotonicClock, Rate,
};
use kernel_hal::cpu::{
    halt_with_fatal, log_dec, log_str, pause_spin, rdtsc_now, read_smi_count, store_fence,
};
use kernel_hal::paging::{USER_COL_VA, USER_RO_COL_VA};
use kernel_hal::types::{KernelRuntime, ValidatedDom1Slot, ValidatedDom2Slot, VirtAddr};
use sched::{BeatScheduler, SchedErr, SlotExitKind, SlotVerdict};

pub fn run_60hz_and_144hz_beats(
    rt: &mut KernelRuntime,
    dom1_slot: &ValidatedDom1Slot,
    beat_rate: Rate,
    smoke_count: u64,
    expected_sum: u64,
    sentinel: u64,
) {
    let is_hv = rt.info().features.is_hypervisor;
    let tsc_hz = rt.timer_report().tsc_hz;
    let beat_ticks = beat_rate.base_ticks();
    let expected_ud2_rip = dom1_slot.expected_ud2_rip();

    let t0 = rdtsc_now().raw();
    let mut clock = MonotonicClock::new(t0);
    let mut beat_clock = BeatClock::new(beat_rate, t0);
    let mut health = BlockHealth::new();
    let mut dom1_col_state = DomainColState::new();

    let mut min_work_tsc = u64::MAX;
    let mut max_work_tsc = 0u64;
    let mut sum_work_tsc = 0u64;
    let mut sample_cnt = 0u64;

    let mut beat = 1u64;
    while beat <= 15 {
        let target = match beat_clock.step() {
            Some(t) => t,
            None => halt_with_fatal("FATAL: BeatClock::step overflow\n"),
        };
        rt.wait_for_beat_target(&mut clock, target);

        let smi_before = read_smi_count(is_hv);
        let wake_tsc = clock.observe(rdtsc_now().raw());
        let mut sum = 0u64;
        let mut last_cpl = 0u64;
        let mut col_b_ok = 0u64;

        if health.is_admissible() {
            rt.isolate_dom1_columns_for_beat();
            dom1_col_state.begin_beat();

            let (trap, beat_deadline) = rt.run_dom1_ud2(
                dom1_slot,
                VirtAddr::new(USER_COL_VA),
                smoke_count,
                beat_ticks,
            );

            let done_exec = clock.observe(rdtsc_now().raw());
            let smi_mid = read_smi_count(is_hv).wrapping_sub(smi_before);
            let cls = classify_exit_ud2(
                trap.vec as u8,
                trap.err,
                trap.cs as u16,
                trap.rip,
                expected_ud2_rip,
                smi_mid,
                done_exec,
                beat_deadline.raw(),
            );
            if cls == ExitClass::CleanExit {
                dom1_col_state.commit_clean(beat);
                if !dom1_col_state.can_read_same_beat(beat) {
                    halt_with_fatal("FATAL: Domain 1 DomainColState commit_clean invariant failed\n");
                }
                sum = trap.rax;
                last_cpl = trap.cs & 3;
                let col0 = rt.read_dom1_col_u64(0);
                let col63 = rt.read_dom1_col_u64(63);
                let b_val = rt.restore_col_b_ro_and_read();
                col_b_ok = (b_val == sentinel) as u64;

                if sum != expected_sum || col0 != 42 || col63 != 483 || col_b_ok == 0 {
                    halt_with_fatal("FATAL: Ring-3 Domain 1 smoke block output/isolation mismatch!\n");
                }
            } else if cls == ExitClass::CleanExitOverrunSmi || cls == ExitClass::PreemptOverrunSmi {
                // Hardware torn-column defense on production DOM1: unmap -> zero -> remap!
                dom1_col_state.mark_torn();
                rt.unmap_dom1_col_on_torn();
                rt.fill_dom1_col_prefix(0, 4096);
                rt.remap_dom1_col_after_zero();
                dom1_col_state.reset_after_zero();
                let b_val = rt.restore_col_b_ro_and_read();
                col_b_ok = (b_val == sentinel) as u64;
                if col_b_ok == 0 {
                    halt_with_fatal("FATAL: Ring-3 Domain 1 COL_B isolation mismatch after SMI shed!\n");
                }
                last_cpl = trap.cs & 3;
            } else {
                halt_with_fatal("FATAL: Domain 1 Ring-3 ud2 beat did not exit cleanly!\n");
            }
        }

        rt.paint_heartbeat(beat);
        store_fence();

        let done_tsc = clock.observe(rdtsc_now().raw());
        let smi_after = read_smi_count(is_hv);
        let smi_delta = smi_after.wrapping_sub(smi_before);
        let work_ticks = done_tsc.wrapping_sub(wake_tsc);
        if smi_delta == 0 {
            if work_ticks < min_work_tsc {
                min_work_tsc = work_ticks;
            }
            if work_ticks > max_work_tsc {
                max_work_tsc = work_ticks;
            }
            sum_work_tsc = sum_work_tsc.saturating_add(work_ticks);
            sample_cnt = sample_cnt.wrapping_add(1);
        }

        let outcome = if health.is_admissible() {
            health.record_outcome(work_ticks, beat_ticks, smi_delta)
        } else {
            BeatOutcome::BlockQuarantined
        };
        let irqs = rt.beat_irq_count();

        log_str("BEAT ");
        log_dec(beat);
        log_str(": sum=");
        log_dec(sum);
        log_str(" colB_ok=");
        log_dec(col_b_ok);
        log_str(" cpl=");
        log_dec(last_cpl);
        log_str(" work_tsc=");
        log_dec(work_ticks);
        log_str(" irqs=");
        log_dec(irqs);
        log_str(" ok=");
        log_dec((outcome == BeatOutcome::OnTime) as u64);
        log_str("\n");

        beat += 1;
    }

    // Gregory 8.6.4.8 Profile Trap: every non-SMI beat must finish strictly inside beat_ticks
    if max_work_tsc == 0 || max_work_tsc > beat_ticks {
        halt_with_fatal("FATAL: BEAT_CYCLE_TRAP exceeded 60 Hz beat cycle budget!\n");
    }
    let avg_work_tsc = if sample_cnt > 0 { sum_work_tsc / sample_cnt } else { 0 };
    let max_pct = if beat_ticks > 0 { max_work_tsc.saturating_mul(100) / beat_ticks } else { 100 };
    log_str("BEAT_CYCLE_TRAP: PASS min_tsc=");
    log_dec(min_work_tsc);
    log_str(" avg_tsc=");
    log_dec(avg_work_tsc);
    log_str(" max_tsc=");
    log_dec(max_work_tsc);
    log_str(" budget_tsc=");
    log_dec(beat_ticks);
    log_str(" max_pct=");
    log_dec(max_pct);
    log_str("%\n");

    // Rate-agnostic native 144/1 Hz burst (5 beats in Ring 3, ud2-only!)
    let rate144 = match Rate::new(144, 1, tsc_hz) {
        Ok(r) => r,
        Err(_) => halt_with_fatal("FATAL: Rate::new(144, 1, tsc_hz) rejected\n"),
    };
    let beat144_ticks = rate144.base_ticks();
    log_str("BEAT_RATE_144: 144/1 base_ticks=");
    log_dec(beat144_ticks);
    log_str(" rem=");
    log_dec(rate144.remainder());
    log_str("\n");

    let mut bc144 = BeatClock::new(rate144, clock.observe(rdtsc_now().raw()));
    let mut b144 = 1u64;
    while b144 <= 5 {
        let tgt = match bc144.step() {
            Some(t) => t,
            None => halt_with_fatal("FATAL: BeatClock(144)::step overflow\n"),
        };
        while clock.observe(rdtsc_now().raw()) < tgt {
            pause_spin();
        }
        rt.isolate_dom1_columns_for_beat();
        let smi144_before = read_smi_count(is_hv);
        let (trap144, dl144) = rt.run_dom1_ud2(
            dom1_slot,
            VirtAddr::new(USER_COL_VA),
            smoke_count,
            beat144_ticks,
        );
        let done144 = clock.observe(rdtsc_now().raw());
        let smi144_delta = read_smi_count(is_hv).wrapping_sub(smi144_before);
        let cls144 = classify_exit_ud2(
            trap144.vec as u8,
            trap144.err,
            trap144.cs as u16,
            trap144.rip,
            expected_ud2_rip,
            smi144_delta,
            done144,
            dl144.raw(),
        );
        if cls144 == ExitClass::CleanExitOverrunSmi || cls144 == ExitClass::PreemptOverrunSmi {
            rt.unmap_dom1_col_on_torn();
            rt.fill_dom1_col_prefix(0, 4096);
            rt.remap_dom1_col_after_zero();
        } else if cls144 != ExitClass::CleanExit || trap144.rax != expected_sum {
            halt_with_fatal("FATAL: Ring-3 144 Hz ud2 beat failed\n");
        }
        let b144_sentinel = rt.restore_col_b_ro_and_read();
        if b144_sentinel != sentinel {
            halt_with_fatal("FATAL: Ring-3 144 Hz COL_B isolation mismatch\n");
        }
        rt.paint_heartbeat(b144.wrapping_add(15));
        store_fence();
        log_str("BEAT144 ");
        log_dec(b144);
        log_str(": sum=");
        log_dec(trap144.rax);
        log_str(" cpl=");
        log_dec(trap144.cs & 3);
        log_str("\n");
        b144 += 1;
    }
}

/// Verifies `verified/sched.rs` runtime contracts: DAG cycle rejection, duplicate ID rejection,
/// beat budget over-subscription rejection, Option-A SMI immunity, `n=3` quarantine, and
/// `LiveSwapSlot` re-admission recovery.
pub fn run_sched_self_test(beat_ticks: u64) {
    let budget = if beat_ticks >= 4000 { beat_ticks } else { 4000 };
    let mut s = match BeatScheduler::new(budget) {
        Some(v) => v,
        None => halt_with_fatal("FATAL: BeatScheduler::new failed\n"),
    };
    // 1. Cycle / forward-dependency rejection at slot 0 (deps_mask = 1<<0 is self/forward!)
    let dag_rej = match s.register_domain(99, 1000, 1u16 << 0) {
        Err(SchedErr::InvalidDependency) => true,
        _ => false,
    };
    let slot0 = match s.register_domain(1, budget / 2, 0) {
        Ok(idx) => idx,
        Err(_) => halt_with_fatal("FATAL: BeatScheduler register slot 0 failed\n"),
    };
    // 2. Duplicate domain ID rejection
    let dup_rej = match s.register_domain(1, 100, 0) {
        Err(SchedErr::DuplicateDomainId) => true,
        _ => false,
    };
    // 3. Budget over-subscription rejection
    let over_budget = budget.wrapping_sub(s.used_budget()).wrapping_add(1);
    let budget_rej = match s.register_domain(2, over_budget, 1u16 << 0) {
        Err(SchedErr::BudgetExceeded) => true,
        _ => false,
    };
    if !dag_rej || !dup_rej || !budget_rej {
        halt_with_fatal("FATAL: BeatScheduler registration invariants failed\n");
    }
    // 3b. Same-beat double-dispatch & in-flight begin_beat rejection (MED-5)!
    if s.begin_beat().is_none() || s.start_slot(slot0).is_err() {
        halt_with_fatal("FATAL: BeatScheduler clean beat setup failed\n");
    }
    if s.begin_beat().is_some() {
        halt_with_fatal("FATAL: BeatScheduler allowed begin_beat while slot0 running\n");
    }
    if s.finish_slot(slot0, 10, 0, SlotExitKind::CleanUd2) != Ok(SlotVerdict::CommittedClean) {
        halt_with_fatal("FATAL: BeatScheduler clean commit failed\n");
    }
    if s.can_dispatch(slot0) || s.start_slot(slot0) != Err(SchedErr::NotDispatchable) {
        halt_with_fatal("FATAL: BeatScheduler allowed same-beat double dispatch\n");
    }
    // 4. Option-A SMI immunity: 10 consecutive SMI sheds -> 0 strikes, never quarantined!
    let mut k = 0u64;
    while k < 10 {
        if s.begin_beat().is_none() || s.start_slot(slot0).is_err() {
            halt_with_fatal("FATAL: BeatScheduler SMI immunity setup failed\n");
        }
        let v = s.finish_slot(slot0, (budget / 2).wrapping_add(10), 1, SlotExitKind::Preempted);
        if v != Ok(SlotVerdict::ShedSmiNoBlame) || !s.reset_torn_after_zero(slot0) {
            halt_with_fatal("FATAL: BeatScheduler Option-A SMI immunity failed\n");
        }
        k += 1;
    }
    let e_after_smi = match s.entry(slot0) {
        Some(e) => e,
        None => halt_with_fatal("FATAL: BeatScheduler missing slot0\n"),
    };
    if e_after_smi.strikes != 0 || e_after_smi.quarantined {
        halt_with_fatal("FATAL: BeatScheduler blamed SMI overrun\n");
    }
    // 5. n=3 non-SMI faults -> StrikeRecorded, StrikeRecorded, Quarantined!
    let mut strike_i = 0u64;
    while strike_i < 3 {
        if s.begin_beat().is_none() || s.start_slot(slot0).is_err() {
            halt_with_fatal("FATAL: BeatScheduler quarantine setup failed\n");
        }
        let v = s.finish_slot(slot0, (budget / 2).wrapping_add(10), 0, SlotExitKind::Preempted);
        let expected = if strike_i < 2 {
            Ok(SlotVerdict::StrikeRecorded)
        } else {
            Ok(SlotVerdict::Quarantined)
        };
        if v != expected || !s.reset_torn_after_zero(slot0) {
            halt_with_fatal("FATAL: BeatScheduler n=3 quarantine verdict mismatch\n");
        }
        strike_i += 1;
    }
    if s.can_dispatch(slot0) {
        halt_with_fatal("FATAL: Quarantined slot was still dispatchable\n");
    }
    // 5b. Quarantine bypass via finish_slot MUST be rejected (HIGH-1)!
    if s.finish_slot(slot0, 1, 0, SlotExitKind::CleanUd2) != Err(SchedErr::NotRunning) {
        halt_with_fatal("FATAL: Quarantined slot bypassed via finish_slot!\n");
    }
    // 6. Monotonic LiveSwapSlot re-admission recovery (stale ver=1 rejected, ver=2 admitted)
    if s.readmit_after_live_swap(slot0, 1) {
        halt_with_fatal("FATAL: BeatScheduler accepted stale swap_version=1 on re-admission\n");
    }
    if !s.readmit_after_live_swap(slot0, 2) || !s.can_dispatch(slot0) {
        halt_with_fatal("FATAL: BeatScheduler LiveSwapSlot re-admission failed\n");
    }

    log_str("SCHED_SELFTEST: PASS dag_cycle_rejected=1 budget_rejected=1 smi_immune=1 quarantine_n3=1 readmit_ok=1\n");
}

/// Live 2-Domain Producer (`DOM1`) -> Consumer (`DOM2`) KPTI Pipeline governed by Verus
/// `BeatScheduler` over a `cap_pt`-audited `U_RO` shared column (`COL_A_PAGE` @ `USER_RO_COL_VA`).
pub fn run_two_domain_scheduled_beats(
    rt: &mut KernelRuntime,
    dom1_slot: &mut ValidatedDom1Slot,
    dom2_slot: &ValidatedDom2Slot,
    v1_ud2_block: &[u8],
    beat_ticks: u64,
    smoke_count: u64,
    expected_prod_sum: u64,
) {
    // Swap DOM1 back to the canonical v1 Producer block (`col_a[i] = 42 + 7*i`, sum=16800)
    if rt.try_live_swap_dom1(dom1_slot, v1_ud2_block, 128).is_err() {
        halt_with_fatal("FATAL: failed to swap DOM1 back to Producer block for 2-domain pipeline\n");
    }
    let is_hv = rt.info().features.is_hypervisor;
    let d1_rip = dom1_slot.expected_ud2_rip();
    let d2_rip = dom2_slot.expected_ud2_rip();
    let half_budget = if beat_ticks >= 4 { beat_ticks / 2 } else { 2 };
    let total_budget = half_budget.wrapping_mul(2);

    let mut sched = match BeatScheduler::new(total_budget) {
        Some(v) => v,
        None => halt_with_fatal("FATAL: BeatScheduler::new(2dom) failed\n"),
    };
    let s_prod = match sched.register_domain(1, half_budget, 0) {
        Ok(i) => i,
        Err(_) => halt_with_fatal("FATAL: register Producer DOM1 failed\n"),
    };
    let s_cons = match sched.register_domain(2, half_budget, 1u16 << 0) {
        Ok(i) => i,
        Err(_) => halt_with_fatal("FATAL: register Consumer DOM2 failed\n"),
    };

    let expected_cons_sum = expected_prod_sum.wrapping_mul(2);
    let mut clock = MonotonicClock::new(rdtsc_now().raw());
    let mut clean_beats = 0u64;
    let mut torn_blocked_ok = false;
    let mut last_prod_sum = 0u64;
    let mut last_cons_sum = 0u64;
    let mut last_c0 = 0u64;
    let mut last_c63 = 0u64;
    let mut last_cpl = 0u64;

    let mut attempt = 0u64;
    while clean_beats < 4 && attempt < 12 {
        attempt += 1;
        if sched.begin_beat().is_none() {
            halt_with_fatal("FATAL: 2-domain BeatScheduler::begin_beat overflow\n");
        }
        // Consumer MUST NOT be dispatchable before Producer commits on this beat!
        if sched.can_dispatch(s_cons) {
            halt_with_fatal("FATAL: Consumer dispatchable before Producer committed on current beat\n");
        }

        // On attempt 4 (after 3 clean beats), run the live torn-producer hardware + scheduler proof!
        if clean_beats == 3 && !torn_blocked_ok {
            if sched.start_slot(s_prod).is_err() {
                halt_with_fatal("FATAL: start_slot(prod) failed for torn test\n");
            }
            if sched.can_dispatch(s_cons) {
                halt_with_fatal("FATAL: Consumer dispatchable while Producer is torn!\n");
            }
            rt.unmap_dom1_col_on_torn();
            rt.unmap_dom2_shared_ro_on_torn(dom2_slot);
            // Live hardware defense-in-depth proof (MED-7): even if Consumer DOM2 were somehow
            // entered while Producer COL_A is torn & unmapped, hardware immediately traps #PF!
            let (tr_ro_pf, _) = rt.run_dom2_ud2(
                dom2_slot,
                VirtAddr::new(USER_RO_COL_VA),
                VirtAddr::new(USER_COL_VA),
                half_budget,
            );
            if tr_ro_pf.vec != 14 || tr_ro_pf.err != 0x4 || tr_ro_pf.cr2 != USER_RO_COL_VA {
                halt_with_fatal("FATAL: DOM2 did not #PF(err=0x4) reading unmapped torn Producer COL_A\n");
            }
            let v = sched.finish_slot(
                s_prod,
                half_budget.wrapping_add(1),
                1,
                SlotExitKind::Preempted,
            );
            if v != Ok(SlotVerdict::ShedSmiNoBlame) {
                halt_with_fatal("FATAL: torn Producer SMI shed verdict mismatch\n");
            }
            rt.fill_dom1_col_prefix(0, 4096);
            rt.remap_dom1_col_after_zero();
            rt.remap_dom2_shared_ro_clean(dom2_slot);
            if !sched.reset_torn_after_zero(s_prod) {
                halt_with_fatal("FATAL: reset_torn_after_zero(prod) failed\n");
            }
            // Even AFTER zero+remap, Producer did NOT commit on this beat -> Consumer MUST stay blocked!
            if sched.can_dispatch(s_cons) {
                halt_with_fatal("FATAL: Consumer dispatchable on shed beat after Producer zero+remap!\n");
            }
            torn_blocked_ok = true;
            continue;
        }

        // Normal 2-domain Producer (DOM1) -> Consumer (DOM2) live hardware execution
        let prod_budget = match sched.start_slot(s_prod) {
            Ok(b) => b,
            Err(_) => halt_with_fatal("FATAL: start_slot(prod) rejected\n"),
        };
        if sched.can_dispatch(s_cons) {
            halt_with_fatal("FATAL: Consumer dispatchable while Producer running\n");
        }
        rt.isolate_dom1_columns_for_beat();
        let smi_p0 = read_smi_count(is_hv);
        let (tr1, dl1) = rt.run_dom1_ud2(dom1_slot, VirtAddr::new(USER_COL_VA), smoke_count, prod_budget);
        let t_p1 = clock.observe(rdtsc_now().raw());
        let smi_pd = read_smi_count(is_hv).wrapping_sub(smi_p0);
        let start_p = dl1.raw().wrapping_sub(prod_budget);
        let elapsed_p = t_p1.saturating_sub(start_p);
        let cls1 = classify_exit_ud2(
            tr1.vec as u8, tr1.err, tr1.cs as u16, tr1.rip, d1_rip, smi_pd, t_p1, dl1.raw(),
        );
        if cls1 == ExitClass::CleanExitOverrunSmi || cls1 == ExitClass::PreemptOverrunSmi {
            rt.unmap_dom1_col_on_torn();
            rt.unmap_dom2_shared_ro_on_torn(dom2_slot);
            let _ = sched.finish_slot(s_prod, elapsed_p, smi_pd.max(1), SlotExitKind::Preempted);
            rt.fill_dom1_col_prefix(0, 4096);
            rt.remap_dom1_col_after_zero();
            rt.remap_dom2_shared_ro_clean(dom2_slot);
            let _ = rt.restore_col_b_ro_and_read();
            let _ = sched.reset_torn_after_zero(s_prod);
            continue;
        }
        if cls1 != ExitClass::CleanExit || tr1.rax != expected_prod_sum {
            halt_with_fatal("FATAL: 2-domain Producer DOM1 did not exit cleanly\n");
        }
        let v1 = sched.finish_slot(s_prod, elapsed_p, smi_pd, SlotExitKind::CleanUd2);
        if v1 == Ok(SlotVerdict::ShedSmiNoBlame) {
            rt.unmap_dom1_col_on_torn();
            rt.unmap_dom2_shared_ro_on_torn(dom2_slot);
            rt.fill_dom1_col_prefix(0, 4096);
            rt.remap_dom1_col_after_zero();
            rt.remap_dom2_shared_ro_clean(dom2_slot);
            let _ = rt.restore_col_b_ro_and_read();
            let _ = sched.reset_torn_after_zero(s_prod);
            continue;
        }
        if v1 != Ok(SlotVerdict::CommittedClean) {
            halt_with_fatal("FATAL: BeatScheduler did not commit clean Producer DOM1\n");
        }
        let _ = rt.restore_col_b_ro_and_read();

        // Producer committed cleanly -> Consumer MUST now be dispatchable!
        if !sched.can_dispatch(s_cons) {
            halt_with_fatal("FATAL: Consumer blocked despite clean Producer commit\n");
        }
        let cons_budget = match sched.start_slot(s_cons) {
            Ok(b) => b,
            Err(_) => halt_with_fatal("FATAL: start_slot(cons) rejected\n"),
        };
        let smi_c0 = read_smi_count(is_hv);
        let (tr2, dl2) = rt.run_dom2_ud2(
            dom2_slot,
            VirtAddr::new(USER_RO_COL_VA),
            VirtAddr::new(USER_COL_VA),
            cons_budget,
        );
        let t_c1 = clock.observe(rdtsc_now().raw());
        let smi_cd = read_smi_count(is_hv).wrapping_sub(smi_c0);
        let start_c = dl2.raw().wrapping_sub(cons_budget);
        let elapsed_c = t_c1.saturating_sub(start_c);
        let cls2 = classify_exit_ud2(
            tr2.vec as u8, tr2.err, tr2.cs as u16, tr2.rip, d2_rip, smi_cd, t_c1, dl2.raw(),
        );
        if cls2 == ExitClass::CleanExitOverrunSmi || cls2 == ExitClass::PreemptOverrunSmi {
            rt.unmap_dom2_consumer_col_on_torn(dom2_slot);
            let _ = sched.finish_slot(s_cons, elapsed_c, smi_cd.max(1), SlotExitKind::Preempted);
            rt.zero_dom2_consumer_col(dom2_slot);
            rt.remap_dom2_consumer_col_after_zero(dom2_slot);
            let _ = sched.reset_torn_after_zero(s_cons);
            continue;
        }
        if cls2 != ExitClass::CleanExit {
            halt_with_fatal("FATAL: 2-domain Consumer DOM2 did not exit cleanly via ud2\n");
        }
        let v2 = sched.finish_slot(s_cons, elapsed_c, smi_cd, SlotExitKind::CleanUd2);
        if v2 == Ok(SlotVerdict::ShedSmiNoBlame) {
            rt.unmap_dom2_consumer_col_on_torn(dom2_slot);
            rt.zero_dom2_consumer_col(dom2_slot);
            rt.remap_dom2_consumer_col_after_zero(dom2_slot);
            let _ = sched.reset_torn_after_zero(s_cons);
            continue;
        }
        if v2 != Ok(SlotVerdict::CommittedClean) {
            halt_with_fatal("FATAL: BeatScheduler did not commit clean Consumer DOM2\n");
        }
        let c0 = rt.read_dom2_consumer_col_u64(dom2_slot, 0);
        let c63 = rt.read_dom2_consumer_col_u64(dom2_slot, 63);
        if tr2.rax != expected_cons_sum || c0 != 84 || c63 != 966 || (tr2.cs & 3) != 3 {
            halt_with_fatal("FATAL: 2-domain Consumer DOM2 output mismatch across shared U_RO column\n");
        }
        last_prod_sum = tr1.rax;
        last_cons_sum = tr2.rax;
        last_c0 = c0;
        last_c63 = c63;
        last_cpl = tr2.cs & 3;
        clean_beats += 1;
    }

    if clean_beats != 4 || !torn_blocked_ok {
        halt_with_fatal("FATAL: 2-domain scheduled pipeline failed to complete 4 clean beats + torn block\n");
    }

    log_str("SCHED_2DOM_PIPELINE: PASS clean_beats=");
    log_dec(clean_beats);
    log_str(" torn_blocked_consumer=1 hw_torn_ro_pf=1 prod_sum=");
    log_dec(last_prod_sum);
    log_str(" cons_sum=");
    log_dec(last_cons_sum);
    log_str(" c0=");
    log_dec(last_c0);
    log_str(" c63=");
    log_dec(last_c63);
    log_str(" cpl=");
    log_dec(last_cpl);
    log_str("\n");
}
