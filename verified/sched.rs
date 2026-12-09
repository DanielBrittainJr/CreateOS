//! CreateOS v2 — Slice 7 Formally Verified Deterministic Multi-Domain Beat Scheduler (`verified/sched.rs`).
//!
//! 100% `#![no_std]` pure Rust + Verus:
//!   - ZERO `unsafe`, ZERO `assume`, ZERO `external_body`, ZERO floats
//!   - 100% Gate 8 total `pub` exec API (ZERO `requires` on any `pub fn`, using
//!     `#[verifier::type_invariant]` + checked total returns)
//!
//! Formally proves:
//!   1. **Strict DAG Acyclicity (`all_deps_below` + `lemma_dag_acyclic`):** every dependency `j`
//!      in `entries[i].deps_mask` satisfies `j < i`, guaranteeing a cycle-free topological order
//!      `0, 1, ..., count - 1`.
//!   2. **Global Beat Budget Soundness (`sum_budgets_spec == used_budget <= beat_budget`):**
//!      each domain can dispatch at most once per beat (`!(has_committed && clean_beat == current_beat)`),
//!      so the total admitted per-beat cycle budget never exceeds `beat_budget` and never overflows `u64`.
//!   3. **Zero Torn-Column Cross-Domain Reads (`can_dispatch` + `lemma_torn_producer_blocks_consumer`):**
//!      a consumer domain CANNOT be dispatched unless every upstream producer in its `deps_mask`
//!      is non-running, non-torn, non-quarantined, and committed cleanly on `current_beat`.
//!   4. **Strict Running vs. Torn Separation (`e.running ==> e.torn && !e.quarantined` +
//!      `lemma_quarantined_cannot_finish`):** `finish_slot` requires `e.running` and unconditionally
//!      clears `e.running = false`, making it impossible to bypass quarantine or torn-column zeroing.
//!   5. **Option-A SMI Immunity (`lemma_smi_never_quarantines`):** SMI-induced overruns/preemptions
//!      (`smi_delta > 0`) shed the beat (`torn = true`, `running = false`) WITHOUT incrementing strikes
//!      or quarantining.
//!   6. **Bounded `n = 3` Non-SMI Quarantine & Monotonic `LiveSwapSlot` Re-Admission Recovery:** three
//!      non-SMI faults/overruns quarantine a domain until hardware zero-remap (`!torn && !running`) AND
//!      a strictly newer verified `LiveSwapSlot` version (`swap_version > admitted_version`) re-admit it.

#![no_std]

extern crate sha256;

use sha256::Sha256Digest;
use validator::LiveSwapSlot;
use vstd::prelude::*;

verus! {

pub const MAX_SCHED_DOMAINS: usize = 16;
pub const MAX_STRIKES: u8 = 3;
pub const SMI_SHED_WATCHDOG_THRESHOLD: u64 = 64;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum SchedErr {
    Full,
    ZeroBudget,
    DuplicateDomainId,
    InvalidDependency,
    BudgetExceeded,
    InvalidSlot,
    NotDispatchable,
    NotRunning,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum SlotExitKind {
    CleanUd2,
    Preempted,
    Faulted,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum SlotVerdict {
    CommittedClean,
    ShedSmiNoBlame,
    StrikeRecorded,
    Quarantined,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct DomainEntry {
    pub active: bool,
    pub dom_id: u16,
    pub budget_ticks: u64,
    pub deps_mask: u16,
    pub strikes: u8,
    pub quarantined: bool,
    pub has_committed: bool,
    pub clean_beat: u64,
    pub running: bool,
    pub torn: bool,
    pub admitted_version: u64,
    pub admitted_hash: u64,
    pub admitted_sha256: Sha256Digest,
    pub consecutive_smi_sheds: u64,
}

impl DomainEntry {
    pub const fn empty() -> Self {
        Self {
            active: false,
            dom_id: 0,
            budget_ticks: 0,
            deps_mask: 0,
            strikes: 0,
            quarantined: false,
            has_committed: false,
            clean_beat: 0,
            running: false,
            torn: false,
            admitted_version: 0,
            admitted_hash: 0,
            admitted_sha256: Sha256Digest::ZERO,
            consecutive_smi_sheds: 0,
        }
    }
}

pub open spec fn dep_in_mask(mask: u16, j: int) -> bool {
    0 <= j < MAX_SCHED_DOMAINS && (((mask >> (j as u16)) & 1u16) != 0u16)
}

pub open spec fn all_deps_below(mask: u16, slot: int) -> bool {
    forall|j: int| 0 <= j < MAX_SCHED_DOMAINS && dep_in_mask(mask, j) ==> j < slot
}

pub open spec fn sum_budgets_spec(entries: Seq<DomainEntry>, n: int) -> nat
    decreases n
{
    if n <= 0 {
        0nat
    } else {
        sum_budgets_spec(entries, n - 1) + (entries[n - 1].budget_ticks as nat)
    }
}

proof fn lemma_sum_budgets_preserved(a: Seq<DomainEntry>, b: Seq<DomainEntry>, n: int)
    requires
        0 <= n <= a.len(),
        a.len() == b.len(),
        forall|k: int| 0 <= k < n ==> a[k].budget_ticks == b[k].budget_ticks,
    ensures
        sum_budgets_spec(a, n) == sum_budgets_spec(b, n),
    decreases n
{
    if n > 0 {
        lemma_sum_budgets_preserved(a, b, n - 1);
    }
}

pub open spec fn entry_wf(e: DomainEntry, slot: int) -> bool {
    &&& e.active
    &&& e.budget_ticks > 0
    &&& e.admitted_version >= 1
    &&& all_deps_below(e.deps_mask, slot)
    &&& e.strikes <= MAX_STRIKES
    &&& (e.quarantined <==> e.strikes >= MAX_STRIKES)
    &&& (e.running ==> (e.torn && !e.quarantined))
}

pub open spec fn no_slot_running_spec(entries: Seq<DomainEntry>, count: int) -> bool {
    forall|k: int| 0 <= k < count ==> !entries[k].running
}

pub open spec fn deps_ready_spec(entries: Seq<DomainEntry>, slot: int, beat: u64) -> bool {
    forall|j: int| 0 <= j < slot && dep_in_mask(entries[slot].deps_mask, j) ==> (
        !entries[j].running
        && !entries[j].torn
        && !entries[j].quarantined
        && entries[j].has_committed
        && entries[j].clean_beat == beat
    )
}

pub open spec fn finish_slot_next_entry_spec(
    e: DomainEntry,
    elapsed_ticks: u64,
    smi_delta: u64,
    exit_kind: SlotExitKind,
    current_beat: u64,
) -> DomainEntry {
    if exit_kind == SlotExitKind::CleanUd2 && elapsed_ticks <= e.budget_ticks {
        DomainEntry {
            running: false,
            torn: false,
            has_committed: true,
            clean_beat: current_beat,
            strikes: 0,
            quarantined: false,
            consecutive_smi_sheds: 0,
            ..e
        }
    } else if smi_delta > 0 && exit_kind != SlotExitKind::Faulted {
        let next_smi: u64 = if e.consecutive_smi_sheds < u64::MAX {
            (e.consecutive_smi_sheds + 1) as u64
        } else {
            u64::MAX
        };
        DomainEntry {
            running: false,
            consecutive_smi_sheds: next_smi,
            ..e
        }
    } else {
        let ns: u8 = if e.strikes < MAX_STRIKES { (e.strikes + 1) as u8 } else { MAX_STRIKES };
        DomainEntry {
            running: false,
            strikes: ns,
            quarantined: ns >= MAX_STRIKES,
            ..e
        }
    }
}

#[derive(Copy, Clone)]
pub struct BeatScheduler {
    beat_budget: u64,
    used_budget: u64,
    count: usize,
    current_beat: u64,
    entries: [DomainEntry; MAX_SCHED_DOMAINS],
}

impl BeatScheduler {
    #[verifier::type_invariant]
    pub closed spec fn wf(&self) -> bool {
        &&& self.beat_budget > 0
        &&& self.count <= MAX_SCHED_DOMAINS
        &&& self.entries@.len() == MAX_SCHED_DOMAINS
        &&& sum_budgets_spec(self.entries@, self.count as int) == (self.used_budget as nat)
        &&& self.used_budget <= self.beat_budget
        &&& forall|i: int| 0 <= i < self.count ==> entry_wf(self.entries@[i], i)
        &&& forall|i: int, j: int| 0 <= i < self.count && 0 <= j < self.count && i != j ==>
                self.entries@[i].dom_id != self.entries@[j].dom_id
    }

    pub closed spec fn count_spec(&self) -> int {
        self.count as int
    }

    pub closed spec fn beat_budget_spec(&self) -> u64 {
        self.beat_budget
    }

    pub closed spec fn used_budget_spec(&self) -> u64 {
        self.used_budget
    }

    pub closed spec fn current_beat_spec(&self) -> u64 {
        self.current_beat
    }

    pub closed spec fn entry_at_spec(&self, slot: int) -> DomainEntry {
        self.entries@[slot]
    }

    pub open spec fn no_running_spec(&self) -> bool {
        forall|k: int| 0 <= k < self.count_spec() ==> !self.entry_at_spec(k).running
    }

    pub open spec fn can_dispatch_spec(&self, slot: int) -> bool {
        &&& 0 <= slot < self.count_spec()
        &&& !self.entry_at_spec(slot).quarantined
        &&& !self.entry_at_spec(slot).torn
        &&& !self.entry_at_spec(slot).running
        &&& !(self.entry_at_spec(slot).has_committed && self.entry_at_spec(slot).clean_beat == self.current_beat_spec())
        &&& (forall|j: int| 0 <= j < slot && dep_in_mask(self.entry_at_spec(slot).deps_mask, j) ==> (
            !self.entry_at_spec(j).running
            && !self.entry_at_spec(j).torn
            && !self.entry_at_spec(j).quarantined
            && self.entry_at_spec(j).has_committed
            && self.entry_at_spec(j).clean_beat == self.current_beat_spec()
        ))
    }

    /// Creates a new deterministic beat scheduler with total beat budget `beat_budget`.
    /// Total (0 `requires`): returns `None` iff `beat_budget == 0`.
    pub fn new(beat_budget: u64) -> (res: Option<Self>)
        ensures
            match res {
                Some(s) => {
                    &&& beat_budget > 0
                    &&& s.beat_budget_spec() == beat_budget
                    &&& s.used_budget_spec() == 0
                    &&& s.count_spec() == 0
                    &&& s.current_beat_spec() == 0
                }
                None => beat_budget == 0,
            }
    {
        if beat_budget == 0 {
            return None;
        }
        Some(Self {
            beat_budget,
            used_budget: 0,
            count: 0,
            current_beat: 0,
            entries: [DomainEntry::empty(); MAX_SCHED_DOMAINS],
        })
    }

    pub fn domain_count(&self) -> (c: usize)
        ensures
            c as int == self.count_spec(),
            c <= MAX_SCHED_DOMAINS,
    {
        proof { use_type_invariant(self); }
        self.count
    }

    pub fn beat_budget(&self) -> (b: u64)
        ensures
            b == self.beat_budget_spec(),
            b > 0,
    {
        proof { use_type_invariant(self); }
        self.beat_budget
    }

    pub fn used_budget(&self) -> (u: u64)
        ensures
            u == self.used_budget_spec(),
            u <= self.beat_budget_spec(),
    {
        proof { use_type_invariant(self); }
        self.used_budget
    }

    pub fn current_beat(&self) -> (b: u64)
        ensures b == self.current_beat_spec(),
    {
        proof { use_type_invariant(self); }
        self.current_beat
    }

    pub fn entry(&self, slot: usize) -> (res: Option<DomainEntry>)
        ensures
            match res {
                Some(e) => slot < self.count_spec() && e == self.entry_at_spec(slot as int),
                None => slot >= self.count_spec(),
            }
    {
        proof { use_type_invariant(self); }
        if slot >= self.count || slot >= MAX_SCHED_DOMAINS {
            return None;
        }
        Some(self.entries[slot])
    }

    /// Registers a new domain slot in strict topological order (`deps_mask` bits strictly `< slot`)
    /// while preserving global beat budget soundness (`used_budget + budget_ticks <= beat_budget`).
    /// On any error, `self` is completely unchanged.
    pub fn register_domain(
        &mut self,
        dom_id: u16,
        budget_ticks: u64,
        deps_mask: u16,
    ) -> (res: Result<usize, SchedErr>)
        ensures
            match res {
                Ok(slot) => {
                    &&& slot as int == old(self).count_spec()
                    &&& final(self).count_spec() == old(self).count_spec() + 1
                    &&& final(self).current_beat_spec() == old(self).current_beat_spec()
                    &&& final(self).used_budget_spec() == old(self).used_budget_spec() + budget_ticks
                    &&& final(self).used_budget_spec() <= final(self).beat_budget_spec()
                    &&& final(self).entry_at_spec(slot as int).dom_id == dom_id
                    &&& final(self).entry_at_spec(slot as int).budget_ticks == budget_ticks
                    &&& final(self).entry_at_spec(slot as int).deps_mask == deps_mask
                    &&& all_deps_below(deps_mask, slot as int)
                    &&& !final(self).entry_at_spec(slot as int).running
                    &&& !final(self).entry_at_spec(slot as int).torn
                    &&& !final(self).entry_at_spec(slot as int).quarantined
                    &&& final(self).entry_at_spec(slot as int).admitted_version == 1
                    &&& forall|k: int| 0 <= k < old(self).count_spec() ==>
                            final(self).entry_at_spec(k) == old(self).entry_at_spec(k)
                }
                Err(_) => *final(self) == *old(self),
            }
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if self.count >= MAX_SCHED_DOMAINS {
            return Err(SchedErr::Full);
        }
        if budget_ticks == 0 {
            return Err(SchedErr::ZeroBudget);
        }
        if budget_ticks > self.beat_budget - self.used_budget {
            return Err(SchedErr::BudgetExceeded);
        }
        let mut i: usize = 0;
        while i < self.count && i < MAX_SCHED_DOMAINS
            invariant
                0 <= i <= self.count <= MAX_SCHED_DOMAINS,
                forall|k: int| 0 <= k < i ==> self.entries@[k].dom_id != dom_id,
            decreases self.count - i,
        {
            if self.entries[i].dom_id == dom_id {
                return Err(SchedErr::DuplicateDomainId);
            }
            i = i + 1;
        }
        let mut j: usize = 0;
        while j < MAX_SCHED_DOMAINS
            invariant
                0 <= j <= MAX_SCHED_DOMAINS,
                forall|k: int| 0 <= k < j && dep_in_mask(deps_mask, k) ==> k < self.count,
            decreases MAX_SCHED_DOMAINS - j,
        {
            if ((deps_mask >> (j as u16)) & 1u16) != 0u16 && j >= self.count {
                return Err(SchedErr::InvalidDependency);
            }
            j = j + 1;
        }

        let slot = self.count;
        let new_entry = DomainEntry {
            active: true,
            dom_id,
            budget_ticks,
            deps_mask,
            strikes: 0,
            quarantined: false,
            has_committed: false,
            clean_beat: 0,
            running: false,
            torn: false,
            admitted_version: 1,
            admitted_hash: 0,
            admitted_sha256: Sha256Digest::ZERO,
            consecutive_smi_sheds: 0,
        };
        let mut next_entries = self.entries;
        next_entries[slot] = new_entry;
        proof {
            lemma_sum_budgets_preserved(self.entries@, next_entries@, slot as int);
            assert(sum_budgets_spec(next_entries@, (slot + 1) as int)
                == sum_budgets_spec(next_entries@, slot as int) + (budget_ticks as nat));
        }
        *self = BeatScheduler {
            beat_budget: self.beat_budget,
            used_budget: self.used_budget + budget_ticks,
            count: slot + 1,
            current_beat: self.current_beat,
            entries: next_entries,
        };
        Ok(slot)
    }

    /// Advances the scheduler to the next monotonic beat index ONLY when no slot is in flight.
    pub fn begin_beat(&mut self) -> (res: Option<u64>)
        ensures
            res.is_some() <==> (old(self).current_beat_spec() < u64::MAX && old(self).no_running_spec()),
            match res {
                Some(b) => {
                    &&& old(self).current_beat_spec() < u64::MAX
                    &&& old(self).no_running_spec()
                    &&& b == old(self).current_beat_spec() + 1
                    &&& final(self).current_beat_spec() == b
                    &&& final(self).count_spec() == old(self).count_spec()
                    &&& forall|k: int| 0 <= k < MAX_SCHED_DOMAINS ==>
                            final(self).entry_at_spec(k) == old(self).entry_at_spec(k)
                }
                None => *final(self) == *old(self),
            }
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if self.current_beat == u64::MAX {
            return None;
        }
        let mut i: usize = 0;
        while i < self.count && i < MAX_SCHED_DOMAINS
            invariant
                0 <= i <= self.count <= MAX_SCHED_DOMAINS,
                forall|k: int| 0 <= k < i ==> !self.entries@[k].running,
            decreases self.count - i,
        {
            if self.entries[i].running {
                proof { assert(self.entry_at_spec(i as int).running); }
                return None;
            }
            i = i + 1;
        }
        self.current_beat = self.current_beat + 1;
        Some(self.current_beat)
    }

    /// Returns `true` iff `slot` is admissible (non-quarantined, non-torn, non-running, not
    /// already committed on `current_beat`) AND every upstream producer in `deps_mask` is
    /// non-running, non-torn, non-quarantined, and committed cleanly on `current_beat`.
    pub fn can_dispatch(&self, slot: usize) -> (ok: bool)
        ensures
            ok <==> self.can_dispatch_spec(slot as int),
            ok ==> (
                slot < self.count_spec()
                && !self.entry_at_spec(slot as int).running
                && !self.entry_at_spec(slot as int).torn
                && !self.entry_at_spec(slot as int).quarantined
                && !(self.entry_at_spec(slot as int).has_committed
                     && self.entry_at_spec(slot as int).clean_beat == self.current_beat_spec())
                && forall|j: int| 0 <= j < slot && dep_in_mask(self.entry_at_spec(slot as int).deps_mask, j) ==> (
                    !self.entry_at_spec(j).running
                    && !self.entry_at_spec(j).torn
                    && !self.entry_at_spec(j).quarantined
                    && self.entry_at_spec(j).has_committed
                    && self.entry_at_spec(j).clean_beat == self.current_beat_spec()
                )
            ),
        no_unwind
    {
        proof { use_type_invariant(self); }
        if slot >= self.count || slot >= MAX_SCHED_DOMAINS {
            return false;
        }
        let e = self.entries[slot];
        if e.quarantined || e.torn || e.running || (e.has_committed && e.clean_beat == self.current_beat) {
            return false;
        }
        let mask = e.deps_mask;
        let mut j: usize = 0;
        while j < slot && j < MAX_SCHED_DOMAINS
            invariant
                0 <= j <= slot < self.count <= MAX_SCHED_DOMAINS,
                e == self.entries@[slot as int],
                mask == e.deps_mask,
                !e.quarantined && !e.torn && !e.running,
                !(e.has_committed && e.clean_beat == self.current_beat),
                forall|k: int| 0 <= k < j && dep_in_mask(mask, k) ==> (
                    !self.entries@[k].running
                    && !self.entries@[k].torn
                    && !self.entries@[k].quarantined
                    && self.entries@[k].has_committed
                    && self.entries@[k].clean_beat == self.current_beat
                ),
            decreases slot - j,
        {
            if ((mask >> (j as u16)) & 1u16) != 0u16 {
                let dep = self.entries[j];
                if dep.running || dep.torn || dep.quarantined || !dep.has_committed || dep.clean_beat != self.current_beat {
                    proof {
                        assert(dep_in_mask(self.entries@[slot as int].deps_mask, j as int));
                    }
                    return false;
                }
            }
            j = j + 1;
        }
        true
    }

    /// Marks `slot` as entering its write phase (`running = true, torn = true`) and returns its
    /// cycle budget. Fails closed (`NotDispatchable`) if `slot` already ran on this beat or any
    /// upstream dependency is not cleanly committed on `current_beat`.
    pub fn start_slot(&mut self, slot: usize) -> (res: Result<u64, SchedErr>)
        ensures
            res.is_ok() <==> (slot < old(self).count_spec() && old(self).can_dispatch_spec(slot as int)),
            match res {
                Ok(budget) => {
                    &&& old(self).can_dispatch_spec(slot as int)
                    &&& slot < final(self).count_spec()
                    &&& budget == final(self).entry_at_spec(slot as int).budget_ticks
                    &&& budget > 0
                    &&& final(self).entry_at_spec(slot as int) == DomainEntry {
                            running: true,
                            torn: true,
                            ..old(self).entry_at_spec(slot as int)
                        }
                    &&& final(self).entry_at_spec(slot as int).running
                    &&& final(self).entry_at_spec(slot as int).torn
                    &&& final(self).count_spec() == old(self).count_spec()
                    &&& final(self).current_beat_spec() == old(self).current_beat_spec()
                    &&& forall|k: int| 0 <= k < MAX_SCHED_DOMAINS && k != slot ==>
                            final(self).entry_at_spec(k) == old(self).entry_at_spec(k)
                }
                Err(_) => *final(self) == *old(self),
            }
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if slot >= self.count || slot >= MAX_SCHED_DOMAINS {
            return Err(SchedErr::InvalidSlot);
        }
        if !self.can_dispatch(slot) {
            return Err(SchedErr::NotDispatchable);
        }
        let mut e = self.entries[slot];
        e.running = true;
        e.torn = true;
        proof {
            lemma_sum_budgets_preserved(self.entries@, self.entries@.update(slot as int, e), self.count as int);
        }
        self.entries[slot] = e;
        Ok(e.budget_ticks)
    }

    /// Records completion of an in-flight (`running == true`) domain slot with Option-A SMI
    /// immunity and bounded `n = 3` non-SMI quarantine. Unconditionally clears `running = false`,
    /// so quarantined or already-finished torn slots can NEVER be re-finished without zeroing
    /// and/or monotonic `LiveSwapSlot` re-admission.
    pub fn finish_slot(
        &mut self,
        slot: usize,
        elapsed_ticks: u64,
        smi_delta: u64,
        exit_kind: SlotExitKind,
    ) -> (res: Result<SlotVerdict, SchedErr>)
        ensures
            res.is_ok() <==> (slot < old(self).count_spec() && old(self).entry_at_spec(slot as int).running),
            match res {
                Ok(verdict) => {
                    &&& slot < final(self).count_spec()
                    &&& old(self).entry_at_spec(slot as int).running
                    &&& !old(self).entry_at_spec(slot as int).quarantined
                    &&& !final(self).entry_at_spec(slot as int).running
                    &&& final(self).count_spec() == old(self).count_spec()
                    &&& final(self).current_beat_spec() == old(self).current_beat_spec()
                    &&& forall|k: int| 0 <= k < MAX_SCHED_DOMAINS && k != slot ==>
                            final(self).entry_at_spec(k) == old(self).entry_at_spec(k)
                    &&& (verdict == SlotVerdict::CommittedClean ==> (
                        exit_kind == SlotExitKind::CleanUd2
                        && elapsed_ticks <= old(self).entry_at_spec(slot as int).budget_ticks
                        && !final(self).entry_at_spec(slot as int).torn
                        && final(self).entry_at_spec(slot as int).has_committed
                        && final(self).entry_at_spec(slot as int).clean_beat == final(self).current_beat_spec()
                        && final(self).entry_at_spec(slot as int).strikes == 0
                        && !final(self).entry_at_spec(slot as int).quarantined
                    ))
                    &&& (verdict == SlotVerdict::ShedSmiNoBlame ==> (
                        smi_delta > 0
                        && exit_kind != SlotExitKind::Faulted
                        && final(self).entry_at_spec(slot as int).torn
                        && final(self).entry_at_spec(slot as int).strikes == old(self).entry_at_spec(slot as int).strikes
                        && final(self).entry_at_spec(slot as int).quarantined == old(self).entry_at_spec(slot as int).quarantined
                    ))
                    &&& (verdict == SlotVerdict::Quarantined ==> (
                        final(self).entry_at_spec(slot as int).torn
                        && final(self).entry_at_spec(slot as int).strikes == MAX_STRIKES
                        && final(self).entry_at_spec(slot as int).quarantined
                    ))
                    &&& (verdict == SlotVerdict::StrikeRecorded ==> (
                        final(self).entry_at_spec(slot as int).torn
                        && final(self).entry_at_spec(slot as int).strikes < MAX_STRIKES
                        && !final(self).entry_at_spec(slot as int).quarantined
                    ))
                    &&& final(self).entry_at_spec(slot as int) == finish_slot_next_entry_spec(
                        old(self).entry_at_spec(slot as int),
                        elapsed_ticks,
                        smi_delta,
                        exit_kind,
                        old(self).current_beat_spec(),
                    )
                }
                Err(_) => *final(self) == *old(self),
            }
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if slot >= self.count || slot >= MAX_SCHED_DOMAINS {
            return Err(SchedErr::InvalidSlot);
        }
        let mut e = self.entries[slot];
        if !e.running {
            return Err(SchedErr::NotRunning);
        }
        e.running = false;
        let is_clean_ud2 = match exit_kind {
            SlotExitKind::CleanUd2 => true,
            _ => false,
        };
        let is_faulted = match exit_kind {
            SlotExitKind::Faulted => true,
            _ => false,
        };
        let verdict = if is_clean_ud2 && elapsed_ticks <= e.budget_ticks {
            e.torn = false;
            e.has_committed = true;
            e.clean_beat = self.current_beat;
            e.strikes = 0;
            e.quarantined = false;
            e.consecutive_smi_sheds = 0;
            SlotVerdict::CommittedClean
        } else if smi_delta > 0 && !is_faulted {
            // Option-A SMI immunity: shed beat (`running=false`, `torn=true` until zero+remap), ZERO blame!
            // Track consecutive SMI sheds for NEON-6 anti-evasion telemetry/watchdog.
            e.consecutive_smi_sheds = if e.consecutive_smi_sheds < u64::MAX {
                e.consecutive_smi_sheds + 1
            } else {
                u64::MAX
            };
            SlotVerdict::ShedSmiNoBlame
        } else {
            let next_strikes = if e.strikes < MAX_STRIKES { e.strikes + 1 } else { MAX_STRIKES };
            e.strikes = next_strikes;
            e.quarantined = next_strikes >= MAX_STRIKES;
            if e.quarantined {
                SlotVerdict::Quarantined
            } else {
                SlotVerdict::StrikeRecorded
            }
        };
        proof {
            lemma_sum_budgets_preserved(self.entries@, self.entries@.update(slot as int, e), self.count as int);
        }
        self.entries[slot] = e;
        Ok(verdict)
    }

    /// Clears `torn` AFTER the slot has exited (`!running`) and the HAL has unmapped, zeroed,
    /// and remapped its torn column page. Does NOT mark `current_beat` as committed.
    pub fn reset_torn_after_zero(&mut self, slot: usize) -> (ok: bool)
        ensures
            ok <==> (
                slot < old(self).count_spec()
                && old(self).entry_at_spec(slot as int).torn
                && !old(self).entry_at_spec(slot as int).running
            ),
            ok ==> (
                slot < final(self).count_spec()
                && !old(self).entry_at_spec(slot as int).running
                && old(self).entry_at_spec(slot as int).torn
                && !final(self).entry_at_spec(slot as int).torn
                && !final(self).entry_at_spec(slot as int).running
                && final(self).entry_at_spec(slot as int).clean_beat == old(self).entry_at_spec(slot as int).clean_beat
                && final(self).entry_at_spec(slot as int).has_committed == old(self).entry_at_spec(slot as int).has_committed
                && final(self).entry_at_spec(slot as int).strikes == old(self).entry_at_spec(slot as int).strikes
                && final(self).entry_at_spec(slot as int).quarantined == old(self).entry_at_spec(slot as int).quarantined
                && final(self).entry_at_spec(slot as int) == DomainEntry {
                    torn: false,
                    ..old(self).entry_at_spec(slot as int)
                }
                && final(self).count_spec() == old(self).count_spec()
                && final(self).current_beat_spec() == old(self).current_beat_spec()
                && forall|k: int| 0 <= k < MAX_SCHED_DOMAINS && k != slot ==>
                        final(self).entry_at_spec(k) == old(self).entry_at_spec(k)
            ),
            !ok ==> *final(self) == *old(self),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if slot >= self.count || slot >= MAX_SCHED_DOMAINS {
            return false;
        }
        let mut e = self.entries[slot];
        if !e.torn || e.running {
            return false;
        }
        e.torn = false;
        proof {
            lemma_sum_budgets_preserved(self.entries@, self.entries@.update(slot as int, e), self.count as int);
        }
        self.entries[slot] = e;
        true
    }

    /// NEON-6 anti-evasion telemetry: returns true iff `slot` has experienced at least
    /// `SMI_SHED_WATCHDOG_THRESHOLD` consecutive SMI-shed beats without a clean commit.
    pub fn smi_watchdog_tripped(&self, slot: usize) -> (tripped: bool)
        ensures
            tripped <==> (
                slot < self.count_spec()
                && self.entry_at_spec(slot as int).consecutive_smi_sheds >= SMI_SHED_WATCHDOG_THRESHOLD
            ),
    {
        proof { use_type_invariant(&*self); }
        if slot >= self.count || slot >= MAX_SCHED_DOMAINS {
            return false;
        }
        self.entries[slot].consecutive_smi_sheds >= SMI_SHED_WATCHDOG_THRESHOLD
    }

    /// Binds a registered slot's initial `(admitted_version, admitted_hash)` to an admitted
    /// `LiveSwapSlot` so quarantine re-admission can prove the replacement code genuinely changed
    /// (NEON-11: rejects identical-hash re-swaps of the same faulting block).
    pub fn bind_initial_slot(&mut self, slot: usize, live_slot: &LiveSwapSlot) -> (ok: bool)
        ensures
            ok ==> (
                slot < final(self).count_spec()
                && live_slot.spec_len() >= 2
                && live_slot.spec_version() >= 1
                && live_slot.spec_hash() != 0
                && live_slot.spec_sha256().is_nonzero_spec()
                && final(self).entry_at_spec(slot as int) == DomainEntry {
                    admitted_version: live_slot.spec_version(),
                    admitted_hash: live_slot.spec_hash(),
                    admitted_sha256: live_slot.spec_sha256(),
                    ..old(self).entry_at_spec(slot as int)
                }
                && !final(self).entry_at_spec(slot as int).running
                && final(self).entry_at_spec(slot as int).admitted_version == live_slot.spec_version()
                && final(self).entry_at_spec(slot as int).admitted_hash == live_slot.spec_hash()
                && final(self).entry_at_spec(slot as int).admitted_sha256 == live_slot.spec_sha256()
                && final(self).entry_at_spec(slot as int).dom_id == old(self).entry_at_spec(slot as int).dom_id
                && final(self).entry_at_spec(slot as int).deps_mask == old(self).entry_at_spec(slot as int).deps_mask
                && final(self).entry_at_spec(slot as int).budget_ticks == old(self).entry_at_spec(slot as int).budget_ticks
                && final(self).count_spec() == old(self).count_spec()
                && final(self).current_beat_spec() == old(self).current_beat_spec()
                && forall|k: int| 0 <= k < final(self).count_spec() && k != slot ==>
                        final(self).entry_at_spec(k) == old(self).entry_at_spec(k)
            ),
            !ok ==> *final(self) == *old(self),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if slot >= self.count || slot >= MAX_SCHED_DOMAINS {
            return false;
        }
        let v = live_slot.active_version();
        let h = live_slot.active_hash();
        let h256 = live_slot.active_sha256();
        let l = live_slot.active_len();
        let mut e = self.entries[slot];
        if e.running || e.quarantined || e.admitted_hash != 0 || l < 2 || v < 1 || h == 0 || !h256.is_nonzero() {
            return false;
        }
        e.admitted_version = v;
        e.admitted_hash = h;
        e.admitted_sha256 = h256;
        proof {
            lemma_sum_budgets_preserved(self.entries@, self.entries@.update(slot as int, e), self.count as int);
        }
        self.entries[slot] = e;
        true
    }

    /// Re-admits a quarantined domain ONLY after any torn column has been zeroed (`!torn && !running`)
    /// AND a real, Verus-verified `LiveSwapSlot` replacement (`live_slot.active_len() >= 2`,
    /// `live_slot.active_version() > admitted_version`, AND `live_slot.active_hash() != 0 && != admitted_hash`)
    /// is presented (NEON-6 + NEON-11: unforgeable version + code-hash change proof).
    pub fn readmit_after_live_swap(&mut self, slot: usize, live_slot: &LiveSwapSlot) -> (ok: bool)
        ensures
            ok ==> (
                slot < final(self).count_spec()
                && live_slot.spec_len() >= 2
                && live_slot.spec_version() > old(self).entry_at_spec(slot as int).admitted_version
                && live_slot.spec_hash() != 0
                && live_slot.spec_hash() != old(self).entry_at_spec(slot as int).admitted_hash
                && live_slot.spec_sha256().is_nonzero_spec()
                && live_slot.spec_sha256().words_spec() != old(self).entry_at_spec(slot as int).admitted_sha256.words_spec()
                && final(self).entry_at_spec(slot as int).admitted_version == live_slot.spec_version()
                && final(self).entry_at_spec(slot as int).admitted_hash == live_slot.spec_hash()
                && final(self).entry_at_spec(slot as int).admitted_sha256 == live_slot.spec_sha256()
                && !final(self).entry_at_spec(slot as int).running
                && !final(self).entry_at_spec(slot as int).torn
                && !final(self).entry_at_spec(slot as int).quarantined
                && final(self).entry_at_spec(slot as int).strikes == 0
                && final(self).entry_at_spec(slot as int).consecutive_smi_sheds == 0
                && !final(self).entry_at_spec(slot as int).has_committed
                && final(self).entry_at_spec(slot as int).dom_id == old(self).entry_at_spec(slot as int).dom_id
                && final(self).entry_at_spec(slot as int).deps_mask == old(self).entry_at_spec(slot as int).deps_mask
                && final(self).entry_at_spec(slot as int).budget_ticks == old(self).entry_at_spec(slot as int).budget_ticks
                && final(self).count_spec() == old(self).count_spec()
                && final(self).current_beat_spec() == old(self).current_beat_spec()
                && forall|k: int| 0 <= k < MAX_SCHED_DOMAINS && k != slot ==>
                        final(self).entry_at_spec(k) == old(self).entry_at_spec(k)
            ),
            !ok ==> *final(self) == *old(self),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if slot >= self.count || slot >= MAX_SCHED_DOMAINS {
            return false;
        }
        let swap_version = live_slot.active_version();
        let swap_hash = live_slot.active_hash();
        let swap_sha256 = live_slot.active_sha256();
        let swap_len = live_slot.active_len();
        let mut e = self.entries[slot];
        if e.torn || e.running || !e.quarantined || swap_len < 2
            || swap_version <= e.admitted_version
            || swap_hash == 0 || swap_hash == e.admitted_hash
            || !swap_sha256.is_nonzero()
            || swap_sha256.eq_digest(&e.admitted_sha256)
        {
            return false;
        }
        e.strikes = 0;
        e.quarantined = false;
        e.has_committed = false;
        e.admitted_version = swap_version;
        e.admitted_hash = swap_hash;
        e.admitted_sha256 = swap_sha256;
        e.consecutive_smi_sheds = 0;
        proof {
            lemma_sum_budgets_preserved(self.entries@, self.entries@.update(slot as int, e), self.count as int);
        }
        self.entries[slot] = e;
        true
    }

    /// Updates a healthy (non-quarantined, `!running && !torn`) slot's bound code version and
    /// digest after an atomic `LiveSwapSlot` replacement (`swap_version > admitted_version`).
    /// On any failure, leaves `self` completely unchanged.
    pub fn commit_live_swap(&mut self, slot: usize, live_slot: &LiveSwapSlot) -> (ok: bool)
        ensures
            ok ==> (
                slot < final(self).count_spec()
                && !old(self).entry_at_spec(slot as int).running
                && !old(self).entry_at_spec(slot as int).torn
                && !old(self).entry_at_spec(slot as int).quarantined
                && live_slot.spec_len() >= 2
                && live_slot.spec_version() > old(self).entry_at_spec(slot as int).admitted_version
                && live_slot.spec_hash() != 0
                && live_slot.spec_sha256().is_nonzero_spec()
                && final(self).entry_at_spec(slot as int) == DomainEntry {
                    admitted_version: live_slot.spec_version(),
                    admitted_hash: live_slot.spec_hash(),
                    admitted_sha256: live_slot.spec_sha256(),
                    ..old(self).entry_at_spec(slot as int)
                }
                && final(self).entry_at_spec(slot as int).admitted_version == live_slot.spec_version()
                && final(self).entry_at_spec(slot as int).admitted_hash == live_slot.spec_hash()
                && final(self).entry_at_spec(slot as int).admitted_sha256 == live_slot.spec_sha256()
                && final(self).entry_at_spec(slot as int).deps_mask == old(self).entry_at_spec(slot as int).deps_mask
                && final(self).entry_at_spec(slot as int).budget_ticks == old(self).entry_at_spec(slot as int).budget_ticks
                && final(self).entry_at_spec(slot as int).dom_id == old(self).entry_at_spec(slot as int).dom_id
                && !final(self).entry_at_spec(slot as int).running
                && !final(self).entry_at_spec(slot as int).torn
                && !final(self).entry_at_spec(slot as int).quarantined
                && final(self).count_spec() == old(self).count_spec()
                && final(self).current_beat_spec() == old(self).current_beat_spec()
                && forall|k: int| 0 <= k < MAX_SCHED_DOMAINS && k != slot ==>
                        final(self).entry_at_spec(k) == old(self).entry_at_spec(k)
            ),
            !ok ==> *final(self) == *old(self),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if slot >= self.count || slot >= MAX_SCHED_DOMAINS {
            return false;
        }
        let swap_version = live_slot.active_version();
        let swap_hash = live_slot.active_hash();
        let swap_sha256 = live_slot.active_sha256();
        let swap_len = live_slot.active_len();
        let mut e = self.entries[slot];
        if e.torn || e.running || e.quarantined || swap_len < 2
            || swap_version <= e.admitted_version
            || swap_hash == 0
            || !swap_sha256.is_nonzero()
        {
            return false;
        }
        e.admitted_version = swap_version;
        e.admitted_hash = swap_hash;
        e.admitted_sha256 = swap_sha256;
        proof {
            lemma_sum_budgets_preserved(self.entries@, self.entries@.update(slot as int, e), self.count as int);
        }
        self.entries[slot] = e;
        true
    }

    pub proof fn lemma_sched_wf(tracked &self)
        ensures
            self.wf(),
            0 <= self.count_spec() <= MAX_SCHED_DOMAINS,
            forall|d: int| 0 <= d < self.count_spec() ==> entry_wf(self.entry_at_spec(d), d),
    {
        use_type_invariant(self);
    }

    pub proof fn lemma_sched_entry_wf(&self, d: int)
        requires
            self.wf(),
            0 <= d < self.count_spec(),
        ensures
            entry_wf(self.entry_at_spec(d), d),
    {}
}

/// Proof Theorem 1: Any dependency edge `j -> i` in a well-formed `BeatScheduler` satisfies `j < i`
/// (therefore no self-loop or multi-hop cycle can ever exist).
pub proof fn lemma_dag_acyclic(s: &BeatScheduler, i: int, j: int)
    requires
        s.wf(),
        0 <= i < s.count_spec(),
        dep_in_mask(s.entry_at_spec(i).deps_mask, j),
    ensures
        0 <= j < i,
{
    assert(entry_wf(s.entry_at_spec(i), i));
}

/// Proof Theorem 2: If any upstream producer `j` of consumer `i` is running, torn, quarantined,
/// or has not committed cleanly on `current_beat`, then `i` CANNOT be dispatched.
pub proof fn lemma_torn_producer_blocks_consumer(s: &BeatScheduler, prod: int, cons: int)
    requires
        s.wf(),
        0 <= prod < cons < s.count_spec(),
        dep_in_mask(s.entry_at_spec(cons).deps_mask, prod),
        s.entry_at_spec(prod).running
            || s.entry_at_spec(prod).torn
            || s.entry_at_spec(prod).quarantined
            || !s.entry_at_spec(prod).has_committed
            || s.entry_at_spec(prod).clean_beat != s.current_beat_spec(),
    ensures
        !s.can_dispatch_spec(cons),
{
}

/// Proof Theorem 3: Option-A SMI immunity — for ANY well-formed non-quarantined domain entry,
/// an SMI-induced overrun or preemption (`smi_delta > 0`, `exit_kind != Faulted`) NEVER
/// increments strikes and NEVER quarantines the domain.
pub proof fn lemma_smi_never_quarantines(
    e: DomainEntry,
    slot: int,
    elapsed_ticks: u64,
    smi_delta: u64,
    exit_kind: SlotExitKind,
    current_beat: u64,
)
    requires
        entry_wf(e, slot),
        !e.quarantined,
        smi_delta > 0,
        exit_kind != SlotExitKind::Faulted,
    ensures
        ({
            let next = finish_slot_next_entry_spec(e, elapsed_ticks, smi_delta, exit_kind, current_beat);
            !next.running && next.strikes <= e.strikes && next.strikes < MAX_STRIKES && !next.quarantined
        }),
{
}

/// Proof Theorem 4: Quarantine Irreversibility under `finish_slot` — a quarantined slot is
/// NEVER `running`, so `finish_slot` MUST reject it (`NotRunning`) and cannot clear quarantine.
pub proof fn lemma_quarantined_cannot_finish(s: &BeatScheduler, slot: int)
    requires
        s.wf(),
        0 <= slot < s.count_spec(),
        s.entry_at_spec(slot).quarantined,
    ensures
        !s.entry_at_spec(slot).running,
        !s.can_dispatch_spec(slot),
{
    assert(entry_wf(s.entry_at_spec(slot), slot));
}

/// Proof Theorem 5: Dispatch decision for `slot` depends ONLY on `current_beat`, `count`,
/// `entry_at_spec(slot)`, and entries `j` in `slot`'s `deps_mask` (used by `system_isolation`
/// to prove Step Consistency under `equiv_for`).
pub proof fn lemma_can_dispatch_depends_on_self_and_deps(
    s1: &BeatScheduler,
    s2: &BeatScheduler,
    slot: int,
)
    requires
        s1.wf(),
        s2.wf(),
        s1.count_spec() == s2.count_spec(),
        s1.current_beat_spec() == s2.current_beat_spec(),
        0 <= slot < s1.count_spec(),
        s1.entry_at_spec(slot) == s2.entry_at_spec(slot),
        forall|j: int| 0 <= j < slot && dep_in_mask(s1.entry_at_spec(slot).deps_mask, j) ==>
            s1.entry_at_spec(j) == s2.entry_at_spec(j),
    ensures
        s1.can_dispatch_spec(slot) == s2.can_dispatch_spec(slot),
{
    assert(entry_wf(s1.entry_at_spec(slot), slot));
    assert(entry_wf(s2.entry_at_spec(slot), slot));
    if s1.can_dispatch_spec(slot) {
        assert forall|j: int| 0 <= j < slot && dep_in_mask(s2.entries@[slot].deps_mask, j) implies (
            !s2.entries@[j].running
            && !s2.entries@[j].torn
            && !s2.entries@[j].quarantined
            && s2.entries@[j].has_committed
            && s2.entries@[j].clean_beat == s2.current_beat
        ) by {
            assert(dep_in_mask(s1.entry_at_spec(slot).deps_mask, j));
            assert(s1.entry_at_spec(j) == s2.entry_at_spec(j));
        };
    }
    if s2.can_dispatch_spec(slot) {
        assert forall|j: int| 0 <= j < slot && dep_in_mask(s1.entries@[slot].deps_mask, j) implies (
            !s1.entries@[j].running
            && !s1.entries@[j].torn
            && !s1.entries@[j].quarantined
            && s1.entries@[j].has_committed
            && s1.entries@[j].clean_beat == s1.current_beat
        ) by {
            assert(dep_in_mask(s1.entry_at_spec(slot).deps_mask, j));
            assert(s1.entry_at_spec(j) == s2.entry_at_spec(j));
        };
    }
}

} // verus!
