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
use kernel_hal::paging::USER_COL_VA;
use kernel_hal::types::{KernelRuntime, ValidatedDom1Slot, VirtAddr};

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
            } else if cls == ExitClass::CleanExitOverrunSmi {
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
        if cls144 == ExitClass::CleanExitOverrunSmi {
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
