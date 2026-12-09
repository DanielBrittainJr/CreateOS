//! CreateOS v2 — Compact Ring-0 Hardware Kernel System Governor (`verified/sys_gov.rs`).
//!
//! Runtime Layer-0 kernel controller unifying:
//!   - `cap_pt::RegionList` (`FrameType::Column`, `FrameType::UserCode`, `allowed_rights`)
//!   - `sched::BeatScheduler` (DAG acyclicity, split-phase `running`/`torn`, `n=3` quarantine, Option-A SMI immunity)
//!   - `validator::LiveSwapSlot` + `sha256::Sha256Digest` (256-bit cryptographic code-slot authenticity)
//!
//! Designed strictly for x86-64 UEFI Ring-0 execution under Gate 6 (`<= 4096B` `.pdata` stack frames):
//!   - Zero `TableState` or `EmittedBlock` emulation arrays (lives in `verified/system_isolation.rs`,
//!     which imports this crate and proves the `T7` forward-simulation refinement theorems onto `AbsSysState`!).
//!   - Direct RVO constructor `KernelSystemGovernor::new(beat_budget) -> Self` (no `Option<Self>` stack doubling).
//!   - 100% Verus-proved `#![no_std]` pure Rust: ZERO `unsafe`, ZERO `assume`, ZERO `admit`,
//!     ZERO `external_body`, ZERO `broadcast`, ZERO floats, 100% Gate 8 total public API.

#![no_std]

extern crate cap_pt;
extern crate sha256;
extern crate validator;
extern crate sched;

use vstd::prelude::*;

use cap_pt::{allowed_rights_spec, FrameType, RegionList, MAX_PFN_39, MAX_REGIONS};
use sched::{
    dep_in_mask, finish_slot_next_entry_spec, BeatScheduler, DomainEntry, SlotExitKind, SlotVerdict,
};
use validator::LiveSwapSlot;

verus! {

/// Maximum domains in `KernelSystemGovernor` (matches `system_isolation::MAX_SYS_DOMAINS`).
pub const MAX_GOV_DOMAINS: usize = 8;

/// Number of architectural columns in `read_mask: u8` (matches `block_ir::MAX_COLS`).
pub const MAX_GOV_COLS: usize = 8;

/// Base physical frame number matching `system_isolation::SYS_BASE_PFN`.
pub const GOV_BASE_PFN: u64 = 0x100;

pub open spec fn gov_col_pfn_spec(d: int) -> u64 {
    (GOV_BASE_PFN as int + 2 * d) as u64
}

pub open spec fn gov_code_pfn_spec(d: int) -> u64 {
    (GOV_BASE_PFN as int + 2 * d + 1) as u64
}

pub open spec fn gov_is_owned_column_ft(ft: FrameType, d: int) -> bool {
    match ft {
        FrameType::Column { owner, .. } => owner == d as u16,
        _ => false,
    }
}

pub open spec fn gov_col_in_mask(mask: u8, c: int) -> bool {
    0 <= c < MAX_GOV_COLS && (((mask >> (c as u8)) & 1u8) == 1u8)
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum GovErr {
    Unarmed,
    CapacityFull,
    InvalidSlot,
    UnauthorizedChannel,
    InvalidSchedule,
    ValidationRejected,
    RegionAllocationFailed,
    NotDispatchable,
}

proof fn lemma_gov_col_in_mask_iff(mask: u8, c: int)
    requires
        0 <= c < MAX_GOV_COLS,
    ensures
        gov_col_in_mask(mask, c) <==> (((mask >> (c as u8)) & 1u8) != 0u8),
{
    let cu = c as u8;
    assert(
        (cu < 8u8) ==> ((((mask >> cu) & 1u8) == 1u8) <==> (((mask >> cu) & 1u8) != 0u8))
    ) by (bit_vector);
}

proof fn lemma_gov_dep_mask_set_bit(m: u16, c: int, k: int)
    requires
        0 <= c < 8,
        0 <= k < 16,
    ensures
        dep_in_mask(m | (1u16 << (c as u16)), k) <==> (dep_in_mask(m, k) || k == c),
{
    let cu = c as u16;
    let ku = k as u16;
    assert(
        (cu < 8u16 && ku < 16u16) ==> (
            ((((m | (1u16 << cu)) >> ku) & 1u16) != 0u16)
            <==> ((((m >> ku) & 1u16) != 0u16) || ku == cu)
        )
    ) by (bit_vector);
}

proof fn lemma_gov_dep_in_zero(k: int)
    requires 0 <= k < 16,
    ensures !dep_in_mask(0u16, k),
{
    let ku = k as u16;
    assert((ku < 16u16) ==> (((0u16 >> ku) & 1u16) == 0u16)) by (bit_vector);
}

pub open spec fn gov_slot_wf(
    sched: BeatScheduler,
    regions: RegionList,
    read_masks: Seq<u8>,
    d: int,
) -> bool {
    let e = sched.entry_at_spec(d);
    let rmask = read_masks[d];
    &&& sched::entry_wf(e, d)
    &&& e.dom_id == d as u16
    &&& e.admitted_hash != 0
    &&& e.admitted_sha256.is_nonzero_spec()
    &&& regions.ft_at(gov_code_pfn_spec(d)) == (FrameType::UserCode { dom: d as u16 })
    &&& gov_is_owned_column_ft(regions.ft_at(gov_col_pfn_spec(d)), d)
    &&& (forall|c: int| 0 <= c < MAX_GOV_COLS && gov_col_in_mask(rmask, c) ==> (
        0 <= c <= d
        && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, regions.ft_at(gov_col_pfn_spec(c))).present
        && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, regions.ft_at(gov_col_pfn_spec(c))).user
        && (c != d ==> dep_in_mask(e.deps_mask, c))
    ))
    &&& (forall|j: int| 0 <= j < d && dep_in_mask(e.deps_mask, j) ==> (
        allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, regions.ft_at(gov_col_pfn_spec(j))).present
        && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, regions.ft_at(gov_col_pfn_spec(j))).user
    ))
}

/// Compact, Gate-6-safe (`< 2.5 KiB` stack frames), Gate-8-total Ring-0 kernel governor
/// binding `cap_pt::RegionList`, `sched::BeatScheduler`, and cryptographic 256-bit SHA-256
/// `validator::LiveSwapSlot` code identities.
#[inline(never)]
fn reg_and_bind_sched(
    sched: &mut BeatScheduler,
    slot: usize,
    budget_ticks: u64,
    deps_mask: u16,
    live_slot: &LiveSwapSlot,
) -> (ok: bool)
    requires
        old(sched).wf(),
        slot as int == old(sched).count_spec(),
        slot < MAX_GOV_DOMAINS,
    ensures
        ok ==> (
            final(sched).wf()
            && final(sched).count_spec() == old(sched).count_spec() + 1
            && final(sched).current_beat_spec() == old(sched).current_beat_spec()
            && final(sched).entry_at_spec(slot as int).dom_id == slot as u16
            && final(sched).entry_at_spec(slot as int).deps_mask == deps_mask
            && final(sched).entry_at_spec(slot as int).budget_ticks == budget_ticks
            && final(sched).entry_at_spec(slot as int).admitted_version == live_slot.spec_version()
            && final(sched).entry_at_spec(slot as int).admitted_hash == live_slot.spec_hash()
            && final(sched).entry_at_spec(slot as int).admitted_sha256 == live_slot.spec_sha256()
            && live_slot.spec_hash() != 0
            && live_slot.spec_sha256().is_nonzero_spec()
            && !final(sched).entry_at_spec(slot as int).running
            && !final(sched).entry_at_spec(slot as int).torn
            && !final(sched).entry_at_spec(slot as int).quarantined
            && forall|k: int| 0 <= k < old(sched).count_spec() ==>
                    final(sched).entry_at_spec(k) == old(sched).entry_at_spec(k)
        ),
{
    let reg_slot = match sched.register_domain(slot as u16, budget_ticks, deps_mask) {
        Ok(s) => s,
        Err(_) => return false,
    };
    if reg_slot != slot || !sched.bind_initial_slot(reg_slot, live_slot) {
        return false;
    }
    proof { sched.lemma_sched_wf(); }
    true
}

#[inline(never)]
fn add_two_domain_regions(
    regions: &mut RegionList,
    slot: usize,
    col_pfn: u64,
    code_pfn: u64,
    readers_mask: u64,
)
    requires
        col_pfn == gov_col_pfn_spec(slot as int),
        code_pfn == gov_code_pfn_spec(slot as int),
        slot < MAX_GOV_DOMAINS,
        old(regions).len_spec() + 2 <= MAX_REGIONS,
        old(regions).max_end_spec() <= col_pfn,
        code_pfn + 1 <= MAX_PFN_39,
    ensures
        final(regions).len_spec() == old(regions).len_spec() + 2,
        final(regions).max_end_spec() == code_pfn + 1,
        final(regions).ft_at(col_pfn) == (FrameType::Column { owner: slot as u16, readers_mask }),
        final(regions).ft_at(code_pfn) == (FrameType::UserCode { dom: slot as u16 }),
        forall|p: u64| p != col_pfn && p != code_pfn ==> final(regions).ft_at(p) == old(regions).ft_at(p),
{
    let ok1 = regions.add_region(
        col_pfn,
        col_pfn + 1u64,
        FrameType::Column { owner: slot as u16, readers_mask },
    );
    proof { assert(ok1); }
    let ok2 = regions.add_region(
        code_pfn,
        code_pfn + 1u64,
        FrameType::UserCode { dom: slot as u16 },
    );
    proof { assert(ok2); }
}

#[derive(Copy, Clone)]
struct GovInner {
    armed: bool,
    regions: RegionList,
    sched: BeatScheduler,
    read_masks: [u8; MAX_GOV_DOMAINS],
}

#[derive(Copy, Clone)]
pub struct KernelSystemGovernor {
    inner: GovInner,
}

impl KernelSystemGovernor {
    #[verifier::type_invariant]
    pub closed spec fn wf(&self) -> bool {
        &&& self.inner.sched.wf()
        &&& 0 <= self.inner.sched.count_spec() <= MAX_GOV_DOMAINS
        &&& self.inner.regions.len_spec() == (2 * self.inner.sched.count_spec()) as nat
        &&& self.inner.regions.max_end_spec() <= gov_col_pfn_spec(self.inner.sched.count_spec())
        &&& (forall|p: u64| p >= gov_col_pfn_spec(self.inner.sched.count_spec()) ==>
                self.inner.regions.ft_at(p) == FrameType::Unused)
        &&& self.inner.read_masks@.len() == MAX_GOV_DOMAINS
        &&& (forall|d: int| 0 <= d < self.inner.sched.count_spec() ==>
                #[trigger] gov_slot_wf(self.inner.sched, self.inner.regions, self.inner.read_masks@, d))
    }

    pub closed spec fn armed_spec(&self) -> bool { self.inner.armed }
    pub closed spec fn count_spec(&self) -> int { self.inner.sched.count_spec() }
    pub closed spec fn current_beat_spec(&self) -> u64 { self.inner.sched.current_beat_spec() }
    pub closed spec fn regions_spec(&self) -> RegionList { self.inner.regions }
    pub closed spec fn entry_at_spec(&self, d: int) -> DomainEntry { self.inner.sched.entry_at_spec(d) }
    pub closed spec fn read_mask_at_spec(&self, d: int) -> u8 { self.inner.read_masks@[d] }

    pub open spec fn no_running_spec(&self) -> bool {
        forall|k: int| 0 <= k < self.count_spec() ==> !self.entry_at_spec(k).running
    }

    pub open spec fn sched_can_dispatch_spec(&self, slot: int) -> bool {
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

    /// Direct-return RVO constructor (Gate 6: avoids `Option<Self>` stack doubling).
    /// Armed iff `beat_budget > 0`.
    #[inline(never)]
    pub fn new(beat_budget: u64) -> (g: Self)
        ensures
            g.armed_spec() <==> (beat_budget > 0),
            g.count_spec() == 0,
            g.current_beat_spec() == 0,
            g.no_running_spec(),
    {
        let armed = beat_budget > 0;
        let eff_budget = if armed { beat_budget } else { 1u64 };
        let sched = BeatScheduler::new(eff_budget).unwrap();
        let regions = RegionList::new();
        proof {
            sched.lemma_sched_wf();
        }
        KernelSystemGovernor {
            inner: GovInner {
                armed,
                regions,
                sched,
                read_masks: [0u8; MAX_GOV_DOMAINS],
            },
        }
    }

    pub fn is_armed(&self) -> (ok: bool)
        ensures ok <==> self.armed_spec(),
    {
        proof { use_type_invariant(&*self); }
        self.inner.armed
    }

    pub fn domain_count(&self) -> (c: usize)
        ensures c as int == self.count_spec(),
    {
        proof { use_type_invariant(&*self); }
        self.inner.sched.domain_count()
    }

    pub fn current_beat(&self) -> (b: u64)
        ensures b == self.current_beat_spec(),
    {
        proof { use_type_invariant(&*self); }
        self.inner.sched.current_beat()
    }

    pub fn entry_at(&self, slot: usize) -> (res: Option<DomainEntry>)
        ensures
            match res {
                Some(e) => slot < self.count_spec() && e == self.entry_at_spec(slot as int),
                None => slot >= self.count_spec(),
            }
    {
        proof { use_type_invariant(&*self); }
        self.inner.sched.entry(slot)
    }

    pub fn can_dispatch(&self, slot: usize) -> (ok: bool)
        ensures ok <==> self.sched_can_dispatch_spec(slot as int),
    {
        proof { use_type_invariant(&*self); }
        self.inner.sched.can_dispatch(slot)
    }

    /// Registers a hardware Ring-3 domain in topological DAG order, validating every
    /// cross-domain read channel in `read_mask` against `cap_pt::RegionList`, deriving
    /// `deps_mask` directly from `read_mask`, and cryptographically binding `live_slot`
    /// (both FNV-1a and 256-bit FIPS 180-4 SHA-256!) in `BeatScheduler`.
    #[inline(never)]
    pub fn register_hw_domain(
        &mut self,
        budget_ticks: u64,
        readers_mask: u64,
        read_mask: u8,
        live_slot: &LiveSwapSlot,
    ) -> (res: Result<usize, GovErr>)
        ensures
            match res {
                Ok(slot) => {
                    &&& old(self).armed_spec()
                    &&& final(self).armed_spec()
                    &&& slot as int == old(self).count_spec()
                    &&& final(self).count_spec() == old(self).count_spec() + 1
                    &&& final(self).current_beat_spec() == old(self).current_beat_spec()
                    &&& final(self).entry_at_spec(slot as int).admitted_version == live_slot.spec_version()
                    &&& final(self).entry_at_spec(slot as int).admitted_hash == live_slot.spec_hash()
                    &&& final(self).entry_at_spec(slot as int).admitted_sha256 == live_slot.spec_sha256()
                    &&& !final(self).entry_at_spec(slot as int).running
                    &&& !final(self).entry_at_spec(slot as int).torn
                    &&& final(self).regions_spec().ft_at(gov_col_pfn_spec(slot as int))
                        == (FrameType::Column { owner: slot as u16, readers_mask })
                    &&& final(self).regions_spec().ft_at(gov_code_pfn_spec(slot as int))
                        == (FrameType::UserCode { dom: slot as u16 })
                    &&& forall|d: int| 0 <= d < old(self).count_spec() ==>
                            final(self).entry_at_spec(d) == old(self).entry_at_spec(d)
                    &&& forall|p: u64| p != gov_col_pfn_spec(slot as int) && p != gov_code_pfn_spec(slot as int) ==>
                            final(self).regions_spec().ft_at(p) == old(self).regions_spec().ft_at(p)
                },
                Err(_) => *final(self) == *old(self),
            }
    {
        proof { use_type_invariant(&*self); }
        if !self.inner.armed {
            return Err(GovErr::Unarmed);
        }
        let slot = self.inner.sched.domain_count();
        if slot >= MAX_GOV_DOMAINS {
            return Err(GovErr::CapacityFull);
        }
        if budget_ticks == 0 {
            return Err(GovErr::InvalidSchedule);
        }
        if live_slot.active_len() < 2
            || live_slot.active_version() < 1
            || live_slot.active_hash() == 0
            || !live_slot.active_sha256().is_nonzero()
        {
            return Err(GovErr::ValidationRejected);
        }

        // Validate every read channel in `read_mask` against `cap_pt::RegionList` and derive `deps_mask`.
        let mut deps_mask: u16 = 0;
        let mut c: usize = 0;
        proof {
            assert forall|j: int| 0 <= j < sched::MAX_SCHED_DOMAINS implies !dep_in_mask(0u16, j) by {
                lemma_gov_dep_in_zero(j);
            };
        }
        while c < MAX_GOV_COLS
            invariant
                0 <= c <= MAX_GOV_COLS,
                slot < MAX_GOV_DOMAINS,
                slot as int == self.inner.sched.count_spec(),
                self.wf(),
                sched::all_deps_below(deps_mask, slot as int),
                forall|k: int| 0 <= k < c && gov_col_in_mask(read_mask, k) ==> (
                    0 <= k <= slot
                    && (k != slot ==> (
                        allowed_rights_spec(cap_pt::View::Domain { dom: slot as u16 }, self.inner.regions.ft_at(gov_col_pfn_spec(k))).present
                        && allowed_rights_spec(cap_pt::View::Domain { dom: slot as u16 }, self.inner.regions.ft_at(gov_col_pfn_spec(k))).user
                        && dep_in_mask(deps_mask, k)
                    ))
                ),
                forall|j: int| 0 <= j < slot && dep_in_mask(deps_mask, j) ==> (
                    j < c
                    && allowed_rights_spec(cap_pt::View::Domain { dom: slot as u16 }, self.inner.regions.ft_at(gov_col_pfn_spec(j))).present
                    && allowed_rights_spec(cap_pt::View::Domain { dom: slot as u16 }, self.inner.regions.ft_at(gov_col_pfn_spec(j))).user
                ),
            decreases MAX_GOV_COLS - c,
        {
            proof { lemma_gov_col_in_mask_iff(read_mask, c as int); }
            if ((read_mask >> (c as u8)) & 1u8) != 0u8 {
                if c > slot {
                    return Err(GovErr::UnauthorizedChannel);
                }
                if c < slot {
                    let pfn = GOV_BASE_PFN + (2u64 * (c as u64));
                    let ft = self.inner.regions.lookup(pfn);
                    let r = cap_pt::allowed_rights(cap_pt::View::Domain { dom: slot as u16 }, ft);
                    if !r.present || !r.user {
                        return Err(GovErr::UnauthorizedChannel);
                    }
                    let old_deps = deps_mask;
                    let bit: u16 = 1u16 << (c as u16);
                    deps_mask = old_deps | bit;
                    proof {
                        assert forall|k: int| 0 <= k < sched::MAX_SCHED_DOMAINS implies
                            dep_in_mask(deps_mask, k) <==> (dep_in_mask(old_deps, k) || k == c as int)
                        by {
                            lemma_gov_dep_mask_set_bit(old_deps, c as int, k);
                        };
                    }
                }
            }
            c = c + 1;
        }

        let col_pfn = GOV_BASE_PFN + (2u64 * (slot as u64));
        let code_pfn = col_pfn + 1u64;
        if self.inner.regions.count() + 2 > MAX_REGIONS || code_pfn + 1 > MAX_PFN_39 {
            return Err(GovErr::RegionAllocationFailed);
        }

        let ghost old_regions = self.inner.regions;
        let ghost old_sched = self.inner.sched;
        let ghost old_masks = self.inner.read_masks@;
        let ghost old_n = self.inner.sched.count_spec();

        let mut next = self.inner;
        if !reg_and_bind_sched(&mut next.sched, slot, budget_ticks, deps_mask, live_slot) {
            return Err(GovErr::InvalidSchedule);
        }
        add_two_domain_regions(&mut next.regions, slot, col_pfn, code_pfn, readers_mask);
        next.read_masks[slot] = read_mask;

        proof {
            next.sched.lemma_sched_wf();
            let new_n = old_n + 1;
            assert(next.regions.len_spec() == (2 * new_n) as nat);
            assert(next.regions.max_end_spec() == gov_col_pfn_spec(new_n));
            assert forall|p: u64| p >= gov_col_pfn_spec(new_n) implies next.regions.ft_at(p) == FrameType::Unused by {
                assert(p >= gov_col_pfn_spec(old_n));
                assert(p != code_pfn);
                assert(p != col_pfn);
                assert(next.regions.ft_at(p) == old_regions.ft_at(p));
            };
            assert forall|d: int| 0 <= d < new_n implies #[trigger] gov_slot_wf(next.sched, next.regions, next.read_masks@, d) by {
                if d < old_n {
                    assert(gov_slot_wf(old_sched, old_regions, old_masks, d));
                    assert(next.sched.entry_at_spec(d) == old_sched.entry_at_spec(d));
                    assert(next.read_masks@[d] == old_masks[d]);
                    assert(next.regions.ft_at(gov_code_pfn_spec(d)) == old_regions.ft_at(gov_code_pfn_spec(d)));
                    assert(next.regions.ft_at(gov_col_pfn_spec(d)) == old_regions.ft_at(gov_col_pfn_spec(d)));
                    assert forall|k: int| 0 <= k < MAX_GOV_COLS && gov_col_in_mask(next.read_masks@[d], k) implies (
                        0 <= k <= d
                        && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next.regions.ft_at(gov_col_pfn_spec(k))).present
                        && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next.regions.ft_at(gov_col_pfn_spec(k))).user
                        && (k != d ==> dep_in_mask(next.sched.entry_at_spec(d).deps_mask, k))
                    ) by {
                        assert(k <= d && d < old_n);
                        assert(next.regions.ft_at(gov_col_pfn_spec(k)) == old_regions.ft_at(gov_col_pfn_spec(k)));
                    };
                    assert forall|j: int| 0 <= j < d && dep_in_mask(next.sched.entry_at_spec(d).deps_mask, j) implies (
                        allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next.regions.ft_at(gov_col_pfn_spec(j))).present
                        && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next.regions.ft_at(gov_col_pfn_spec(j))).user
                    ) by {
                        assert(j < d && d < old_n);
                        assert(next.regions.ft_at(gov_col_pfn_spec(j)) == old_regions.ft_at(gov_col_pfn_spec(j)));
                    };
                } else {
                    assert(d == slot as int);
                    assert(next.regions.ft_at(gov_col_pfn_spec(d)) == (FrameType::Column { owner: d as u16, readers_mask }));
                    assert(next.regions.ft_at(gov_code_pfn_spec(d)) == (FrameType::UserCode { dom: d as u16 }));
                    assert forall|k: int| 0 <= k < MAX_GOV_COLS && gov_col_in_mask(next.read_masks@[d], k) implies (
                        0 <= k <= d
                        && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next.regions.ft_at(gov_col_pfn_spec(k))).present
                        && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next.regions.ft_at(gov_col_pfn_spec(k))).user
                        && (k != d ==> dep_in_mask(next.sched.entry_at_spec(d).deps_mask, k))
                    ) by {
                        if k == d {
                            let r_self = allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next.regions.ft_at(gov_col_pfn_spec(d)));
                            assert(r_self.present && r_self.user);
                        } else {
                            assert(k < old_n);
                            assert(next.regions.ft_at(gov_col_pfn_spec(k)) == old_regions.ft_at(gov_col_pfn_spec(k)));
                        }
                    };
                    assert forall|j: int| 0 <= j < d && dep_in_mask(next.sched.entry_at_spec(d).deps_mask, j) implies (
                        allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next.regions.ft_at(gov_col_pfn_spec(j))).present
                        && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next.regions.ft_at(gov_col_pfn_spec(j))).user
                    ) by {
                        assert(j < old_n);
                        assert(next.regions.ft_at(gov_col_pfn_spec(j)) == old_regions.ft_at(gov_col_pfn_spec(j)));
                    };
                }
            };
        }
        self.inner = next;
        Ok(slot)
    }

    /// Advances the global beat counter by 1 iff `armed && current_beat < u64::MAX && no_running`.
    #[inline(never)]
    pub fn begin_beat(&mut self) -> (res: Option<u64>)
        ensures
            res.is_some() <==> (old(self).armed_spec() && old(self).current_beat_spec() < u64::MAX && old(self).no_running_spec()),
            match res {
                Some(b) => {
                    &&& b == old(self).current_beat_spec() + 1
                    &&& final(self).current_beat_spec() == b
                    &&& final(self).armed_spec() == old(self).armed_spec()
                    &&& final(self).count_spec() == old(self).count_spec()
                    &&& final(self).regions_spec() == old(self).regions_spec()
                    &&& forall|d: int| 0 <= d < MAX_GOV_DOMAINS ==>
                            final(self).entry_at_spec(d) == old(self).entry_at_spec(d)
                },
                None => *final(self) == *old(self),
            }
    {
        proof {
            use_type_invariant(&*self);
            if self.no_running_spec() {
                assert forall|k: int| 0 <= k < self.inner.sched.count_spec() implies !self.inner.sched.entry_at_spec(k).running by {
                    assert(self.entry_at_spec(k) == self.inner.sched.entry_at_spec(k));
                };
                assert(self.inner.sched.no_running_spec());
            }
            if self.inner.sched.no_running_spec() {
                assert forall|k: int| 0 <= k < self.count_spec() implies !self.entry_at_spec(k).running by {
                    assert(self.entry_at_spec(k) == self.inner.sched.entry_at_spec(k));
                };
                assert(self.no_running_spec());
            }
        }
        if !self.inner.armed {
            return None;
        }
        let mut next_sched = self.inner.sched;
        let res = next_sched.begin_beat();
        if res.is_none() {
            return None;
        }
        proof {
            next_sched.lemma_sched_wf();
            assert forall|d: int| 0 <= d < next_sched.count_spec() implies
                #[trigger] gov_slot_wf(next_sched, self.inner.regions, self.inner.read_masks@, d)
            by {
                assert(gov_slot_wf(self.inner.sched, self.inner.regions, self.inner.read_masks@, d));
                assert(next_sched.entry_at_spec(d) == self.inner.sched.entry_at_spec(d));
            };
        }
        self.inner.sched = next_sched;
        res
    }

    /// Split-phase Ring-3 hardware entry: marks `slot` as `running + torn` and returns its cycle budget.
    #[inline(never)]
    pub fn start_hw_slot(&mut self, slot: usize) -> (res: Result<u64, GovErr>)
        ensures
            res.is_ok() <==> (old(self).armed_spec() && slot < old(self).count_spec() && old(self).sched_can_dispatch_spec(slot as int)),
            match res {
                Ok(budget) => {
                    &&& slot < final(self).count_spec()
                    &&& budget == old(self).entry_at_spec(slot as int).budget_ticks
                    &&& final(self).armed_spec() == old(self).armed_spec()
                    &&& final(self).count_spec() == old(self).count_spec()
                    &&& final(self).current_beat_spec() == old(self).current_beat_spec()
                    &&& final(self).regions_spec() == old(self).regions_spec()
                    &&& final(self).entry_at_spec(slot as int) == (DomainEntry {
                            running: true,
                            torn: true,
                            ..old(self).entry_at_spec(slot as int)
                        })
                    &&& forall|d: int| 0 <= d < MAX_GOV_DOMAINS && d != slot ==>
                            final(self).entry_at_spec(d) == old(self).entry_at_spec(d)
                },
                Err(_) => *final(self) == *old(self),
            }
    {
        proof { use_type_invariant(&*self); }
        if !self.inner.armed {
            return Err(GovErr::Unarmed);
        }
        let mut next_sched = self.inner.sched;
        let b = match next_sched.start_slot(slot) {
            Ok(b) => b,
            Err(sched::SchedErr::InvalidSlot) => return Err(GovErr::InvalidSlot),
            Err(_) => return Err(GovErr::NotDispatchable),
        };
        proof {
            next_sched.lemma_sched_wf();
            assert forall|d: int| 0 <= d < next_sched.count_spec() implies
                #[trigger] gov_slot_wf(next_sched, self.inner.regions, self.inner.read_masks@, d)
            by {
                assert(gov_slot_wf(self.inner.sched, self.inner.regions, self.inner.read_masks@, d));
                if d != slot as int {
                    assert(next_sched.entry_at_spec(d) == self.inner.sched.entry_at_spec(d));
                }
            };
        }
        self.inner.sched = next_sched;
        Ok(b)
    }

    /// Split-phase Ring-3 hardware exit: records clean commit, SMI no-blame shed, overrun, or fault strike.
    #[inline(never)]
    pub fn finish_hw_slot(
        &mut self,
        slot: usize,
        elapsed_ticks: u64,
        smi_delta: u64,
        exit_kind: SlotExitKind,
    ) -> (res: Result<SlotVerdict, GovErr>)
        ensures
            res.is_ok() <==> (old(self).armed_spec() && slot < old(self).count_spec() && old(self).entry_at_spec(slot as int).running),
            match res {
                Ok(v) => {
                    &&& slot < final(self).count_spec()
                    &&& final(self).armed_spec() == old(self).armed_spec()
                    &&& final(self).count_spec() == old(self).count_spec()
                    &&& final(self).current_beat_spec() == old(self).current_beat_spec()
                    &&& final(self).regions_spec() == old(self).regions_spec()
                    &&& final(self).entry_at_spec(slot as int) == finish_slot_next_entry_spec(
                            old(self).entry_at_spec(slot as int),
                            elapsed_ticks,
                            smi_delta,
                            exit_kind,
                            old(self).current_beat_spec(),
                        )
                    &&& !final(self).entry_at_spec(slot as int).running
                    &&& forall|d: int| 0 <= d < MAX_GOV_DOMAINS && d != slot ==>
                            final(self).entry_at_spec(d) == old(self).entry_at_spec(d)
                },
                Err(_) => *final(self) == *old(self),
            }
    {
        proof { use_type_invariant(&*self); }
        if !self.inner.armed {
            return Err(GovErr::Unarmed);
        }
        let mut next_sched = self.inner.sched;
        let v = match next_sched.finish_slot(slot, elapsed_ticks, smi_delta, exit_kind) {
            Ok(v) => v,
            Err(_) => return Err(GovErr::InvalidSchedule),
        };
        proof {
            next_sched.lemma_sched_wf();
            assert forall|d: int| 0 <= d < next_sched.count_spec() implies
                #[trigger] gov_slot_wf(next_sched, self.inner.regions, self.inner.read_masks@, d)
            by {
                assert(gov_slot_wf(self.inner.sched, self.inner.regions, self.inner.read_masks@, d));
                if d != slot as int {
                    assert(next_sched.entry_at_spec(d) == self.inner.sched.entry_at_spec(d));
                }
            };
        }
        self.inner.sched = next_sched;
        Ok(v)
    }

    /// Clears `torn` ONLY AFTER Ring-0 hardware has unmapped, zeroed, and remapped `slot`'s column.
    #[inline(never)]
    pub fn reset_torn_hw_slot(&mut self, slot: usize) -> (ok: bool)
        ensures
            ok <==> (
                old(self).armed_spec()
                && slot < old(self).count_spec()
                && old(self).entry_at_spec(slot as int).torn
                && !old(self).entry_at_spec(slot as int).running
            ),
            ok ==> (
                final(self).armed_spec() == old(self).armed_spec()
                && final(self).count_spec() == old(self).count_spec()
                && final(self).current_beat_spec() == old(self).current_beat_spec()
                && final(self).regions_spec() == old(self).regions_spec()
                && final(self).entry_at_spec(slot as int) == (DomainEntry {
                    torn: false,
                    ..old(self).entry_at_spec(slot as int)
                })
                && forall|d: int| 0 <= d < MAX_GOV_DOMAINS && d != slot ==>
                        final(self).entry_at_spec(d) == old(self).entry_at_spec(d)
            ),
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if !self.inner.armed {
            return false;
        }
        let mut next_sched = self.inner.sched;
        if !next_sched.reset_torn_after_zero(slot) {
            return false;
        }
        proof {
            next_sched.lemma_sched_wf();
            assert forall|d: int| 0 <= d < next_sched.count_spec() implies
                #[trigger] gov_slot_wf(next_sched, self.inner.regions, self.inner.read_masks@, d)
            by {
                assert(gov_slot_wf(self.inner.sched, self.inner.regions, self.inner.read_masks@, d));
                if d != slot as int {
                    assert(next_sched.entry_at_spec(d) == self.inner.sched.entry_at_spec(d));
                }
            };
        }
        self.inner.sched = next_sched;
        true
    }

    /// Live-swaps or re-admits a domain from a verified `LiveSwapSlot` (enforcing monotonic
    /// version AND 256-bit cryptographic SHA-256 distinctness on quarantine recovery!).
    #[inline(never)]
    pub fn live_swap_hw_slot(&mut self, slot: usize, live_slot: &LiveSwapSlot) -> (ok: bool)
        ensures
            ok ==> (
                old(self).armed_spec()
                && final(self).armed_spec()
                && slot < final(self).count_spec()
                && final(self).count_spec() == old(self).count_spec()
                && final(self).current_beat_spec() == old(self).current_beat_spec()
                && final(self).regions_spec() == old(self).regions_spec()
                && final(self).entry_at_spec(slot as int).admitted_version == live_slot.spec_version()
                && final(self).entry_at_spec(slot as int).admitted_hash == live_slot.spec_hash()
                && final(self).entry_at_spec(slot as int).admitted_sha256 == live_slot.spec_sha256()
                && !final(self).entry_at_spec(slot as int).quarantined
                && !final(self).entry_at_spec(slot as int).running
                && !final(self).entry_at_spec(slot as int).torn
                && (old(self).entry_at_spec(slot as int).quarantined ==>
                        live_slot.spec_sha256().words_spec() != old(self).entry_at_spec(slot as int).admitted_sha256.words_spec())
                && forall|d: int| 0 <= d < MAX_GOV_DOMAINS && d != slot ==>
                        final(self).entry_at_spec(d) == old(self).entry_at_spec(d)
            ),
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if !self.inner.armed {
            return false;
        }
        let cur = match self.inner.sched.entry(slot) {
            Some(e) => e,
            None => return false,
        };
        let mut next_sched = self.inner.sched;
        let ok = if cur.quarantined {
            next_sched.readmit_after_live_swap(slot, live_slot)
        } else {
            next_sched.commit_live_swap(slot, live_slot)
        };
        if !ok {
            return false;
        }
        proof {
            next_sched.lemma_sched_wf();
            assert forall|d: int| 0 <= d < next_sched.count_spec() implies
                #[trigger] gov_slot_wf(next_sched, self.inner.regions, self.inner.read_masks@, d)
            by {
                assert(gov_slot_wf(self.inner.sched, self.inner.regions, self.inner.read_masks@, d));
                if d != slot as int {
                    assert(next_sched.entry_at_spec(d) == self.inner.sched.entry_at_spec(d));
                }
            };
        }
        self.inner.sched = next_sched;
        true
    }
}

} // verus!
