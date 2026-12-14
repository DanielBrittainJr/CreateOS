//! CreateOS v2 — Verus-Proved O(1) Release Gate & Unforgeable Scoped Tickets
//!
//! Gate 8 compliant: ZERO `requires` clauses on any `pub` exec function;
//! `Gate` and `Ticket` keep all fields private and maintain `blocking == recount(slots@)`
//! via `#[verifier::type_invariant]`.

use vstd::prelude::*;

verus! {

/// Full 256-bit SHA-256 fingerprint split into four u64 words.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Key(pub u64, pub u64, pub u64, pub u64);

impl Key {
    pub fn same(self, other: Key) -> (yes: bool)
        ensures yes == (self == other),
    {
        self.0 == other.0 && self.1 == other.1 && self.2 == other.2 && self.3 == other.3
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    Pending,
    Passed,
    Failed,
}

#[derive(Clone, Copy)]
struct Slot {
    attempt: u64,
    verdict: Verdict,
}

/// Unforgeable worker ticket scoped to one (Key, generation, slot, attempt).
#[derive(Clone, Copy)]
pub struct Ticket {
    key: Key,
    generation: u64,
    index: usize,
    attempt: u64,
}

impl Ticket {
    pub closed spec fn slot(&self) -> int { self.index as int }
    pub closed spec fn scope(&self) -> (Key, u64) { (self.key, self.generation) }

    pub fn slot_index(&self) -> (idx: usize)
        ensures idx as int == self.slot(),
    {
        self.index
    }
}

spec fn weight(slot: Slot) -> int {
    if slot.verdict is Passed { 0 } else { 1 }
}

/// Independent reference specification: visit every required slot.
spec fn recount(slots: Seq<Slot>) -> int
    decreases slots.len(),
{
    if slots.len() == 0 {
        0
    } else {
        recount(slots.drop_last()) + weight(slots.last())
    }
}

proof fn recount_bounds(s: Seq<Slot>)
    ensures
        0 <= recount(s) <= s.len(),
        (recount(s) == 0) == (forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).verdict is Passed),
    decreases s.len(),
{
    if s.len() > 0 {
        let tail = s.len() - 1;
        recount_bounds(s.drop_last());
        assert(s[tail] == s.last());
        assert forall|i: int| 0 <= i < s.len() && recount(s) == 0
            implies (#[trigger] s[i]).verdict is Passed by {
            if i < tail {
                assert(s.drop_last()[i] == s[i]);
            }
        }
        if forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).verdict is Passed {
            assert forall|i: int| 0 <= i < tail
                implies (#[trigger] s.drop_last()[i]).verdict is Passed by {
                assert(s[i] == s.drop_last()[i]);
            }
        }
    }
}

proof fn one_slot(s: Seq<Slot>, i: int, next: Slot)
    requires 0 <= i < s.len(),
    ensures recount(s.update(i, next)) == recount(s) - weight(s[i]) + weight(next),
    decreases s.len(),
{
    let updated = s.update(i, next);
    if i == s.len() - 1 {
        assert(updated.drop_last() =~= s.drop_last());
    } else {
        one_slot(s.drop_last(), i, next);
        assert(updated.drop_last() =~= s.drop_last().update(i, next));
    }
}

fn replace_slot(slots: &mut Vec<Slot>, blocking: &mut usize, i: usize, next: Slot)
    requires
        *old(blocking) as int == recount(old(slots)@),
        i < old(slots).len(),
    ensures
        *final(blocking) as int == recount(final(slots)@),
        final(slots)@ == old(slots)@.update(i as int, next),
{
    let prior = slots[i];
    proof {
        one_slot(slots@, i as int, next);
        recount_bounds(slots@.update(i as int, next));
    }
    if matches!(prior.verdict, Verdict::Passed) && !matches!(next.verdict, Verdict::Passed) {
        *blocking = *blocking + 1;
    } else if !matches!(prior.verdict, Verdict::Passed) && matches!(next.verdict, Verdict::Passed) {
        *blocking = *blocking - 1;
    }
    slots.set(i, next);
}

/// O(1) Release Checklist Gate with Verus-enforced type invariant.
pub struct Gate {
    key: Key,
    generation: u64,
    slots: Vec<Slot>,
    blocking: usize,
}

impl Gate {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.blocking as int == recount(self.slots@)
    }

    pub closed spec fn reference(&self) -> int { recount(self.slots@) }
    pub closed spec fn passed_at(&self, i: int) -> bool { self.slots@[i].verdict is Passed }
    pub closed spec fn failed_at(&self, i: int) -> bool { self.slots@[i].verdict is Failed }
    pub closed spec fn identity(&self) -> (Key, u64) { (self.key, self.generation) }
    pub closed spec fn tally(&self) -> int { self.blocking as int }
    pub closed spec fn size(&self) -> int { self.slots.len() as int }
    pub closed spec fn all_passed(&self) -> bool {
        self.slots.len() > 0 && forall|i: int| 0 <= i < self.slots.len()
            ==> (#[trigger] self.slots@[i]).verdict is Passed
    }
    pub closed spec fn current(&self, ticket: Ticket) -> bool {
        &&& ticket.key == self.key
        &&& ticket.generation == self.generation
        &&& ticket.index < self.slots.len()
        &&& ticket.attempt == self.slots@[ticket.index as int].attempt
        &&& 0 < ticket.attempt < u64::MAX
    }

    pub fn new(key: Key, generation: u64) -> (gate: Self)
        ensures
            gate.size() == 0,
            gate.tally() == 0,
            gate.identity() == (key, generation),
    {
        Self { key, generation, slots: Vec::new(), blocking: 0 }
    }

    pub fn add_required(&mut self) -> (added: bool)
        ensures
            final(self).identity() == old(self).identity(),
            added ==> final(self).tally() == old(self).tally() + 1,
            added ==> final(self).size() == old(self).size() + 1,
            !added ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if self.slots.len() == usize::MAX {
            return false;
        }
        let mut owned = Self::new(self.key, self.generation);
        core::mem::swap(self, &mut owned);
        let Gate { key, generation, mut slots, mut blocking } = owned;
        proof { recount_bounds(slots@); }
        slots.push(Slot { attempt: 0, verdict: Verdict::Pending });
        assert(slots@.drop_last() =~= old(self).slots@);
        blocking += 1;
        *self = Gate { key, generation, slots, blocking };
        true
    }

    /// Dispatch invalidates any prior ticket on slot `i` before issuing a fresh one.
    pub fn dispatch(&mut self, i: usize) -> (ticket: Option<Ticket>)
        ensures
            final(self).identity() == old(self).identity(),
            final(self).size() == old(self).size(),
            ticket is Some ==> final(self).current(ticket.unwrap())
                && final(self).tally() > 0
                && ticket.unwrap().scope() == final(self).identity()
                && ticket.unwrap().slot() == i,
            forall|t: Ticket| old(self).current(t) && t.slot() == i ==> !final(self).current(t),
    {
        proof { use_type_invariant(&*self); }
        if i >= self.slots.len() {
            return None;
        }
        let mut owned = Self::new(self.key, self.generation);
        core::mem::swap(self, &mut owned);
        let Gate { key, generation, mut slots, mut blocking } = owned;
        let attempt = slots[i].attempt;
        if attempt >= u64::MAX - 1 {
            replace_slot(&mut slots, &mut blocking, i, Slot { attempt: u64::MAX, verdict: Verdict::Failed });
            *self = Gate { key, generation, slots, blocking };
            return None;
        }
        replace_slot(&mut slots, &mut blocking, i, Slot { attempt: attempt + 1, verdict: Verdict::Pending });
        proof { recount_bounds(slots@); }
        *self = Gate { key, generation, slots, blocking };
        Some(Ticket {
            key,
            generation,
            index: i,
            attempt: attempt + 1,
        })
    }

    /// Report a worker outcome. Stale or foreign tickets never mutate state; failure wins.
    pub fn report(&mut self, ticket: Ticket, passed: bool) -> (accepted: bool)
        ensures
            final(self).identity() == old(self).identity(),
            final(self).size() == old(self).size(),
            accepted == old(self).current(ticket),
            !accepted ==> *final(self) == *old(self),
            ticket.scope() != old(self).identity() ==> !accepted && *final(self) == *old(self),
            accepted ==> final(self).passed_at(ticket.slot())
                == (passed && !old(self).failed_at(ticket.slot())),
    {
        proof { use_type_invariant(&*self); }
        if !self.key.same(ticket.key)
            || self.generation != ticket.generation
            || ticket.index >= self.slots.len()
            || ticket.attempt == 0
            || ticket.attempt == u64::MAX
        {
            return false;
        }
        let slot = self.slots[ticket.index];
        if slot.attempt != ticket.attempt {
            return false;
        }
        if matches!(slot.verdict, Verdict::Failed)
            || (matches!(slot.verdict, Verdict::Passed) && passed)
        {
            return true;
        }
        let mut owned = Self::new(self.key, self.generation);
        core::mem::swap(self, &mut owned);
        let Gate { key, generation, mut slots, mut blocking } = owned;
        replace_slot(
            &mut slots,
            &mut blocking,
            ticket.index,
            Slot {
                attempt: slot.attempt,
                verdict: if passed { Verdict::Passed } else { Verdict::Failed },
            },
        );
        *self = Gate { key, generation, slots, blocking };
        true
    }

    fn covers(&self, key: Key, generation: u64) -> (yes: bool)
        ensures yes == (self.identity() == (key, generation) && self.size() > 0),
    {
        self.key.same(key) && self.generation == generation && !self.slots.is_empty()
    }

    pub fn permits(&self, key: Key, generation: u64) -> (yes: bool)
        ensures yes == (self.identity() == (key, generation) && self.all_passed()),
    {
        proof {
            use_type_invariant(self);
            recount_bounds(self.slots@);
        }
        self.covers(key, generation) && self.blocking == 0
    }

    pub fn blocking_count(&self) -> (n: usize)
        ensures n as int == self.reference(),
    {
        proof { use_type_invariant(self); }
        self.blocking
    }

    pub fn slot_count(&self) -> (n: usize)
        ensures n as int == self.size(),
    {
        self.slots.len()
    }

    /// Audit path only. The O(1) release path never calls this.
    pub fn full_recount(&self) -> (n: usize)
        ensures n as int == self.reference(),
    {
        let mut n = 0usize;
        let mut i = 0usize;
        while i < self.slots.len()
            invariant
                i <= self.slots.len(),
                n <= i,
                n as int == recount(self.slots@.take(i as int)),
            decreases self.slots.len() - i,
        {
            let ghost prefix = self.slots@.take(i as int + 1);
            assert(prefix.drop_last() =~= self.slots@.take(i as int));
            assert(prefix.last() == self.slots@[i as int]);
            if !matches!(self.slots[i].verdict, Verdict::Passed) {
                n += 1;
            }
            i += 1;
        }
        assert(self.slots@.take(i as int) =~= self.slots@);
        n
    }
}

pub fn total_blocking(source: &Gate, image: &Gate) -> (n: u128)
    ensures n as int == source.reference() + image.reference(),
{
    source.blocking_count() as u128 + image.blocking_count() as u128
}

/// Authoritative O(1) publication decision binding source + exact BOOTX64.EFI image bytes.
pub fn can_publish(
    source: &Gate,
    source_key: Key,
    source_generation: u64,
    image: &Gate,
    image_key: Key,
    image_generation: u64,
) -> (yes: bool)
    ensures
        yes == (source.identity() == (source_key, source_generation)
            && source.all_passed()
            && image.identity() == (image_key, image_generation)
            && image.all_passed()),
{
    proof {
        use_type_invariant(source);
        use_type_invariant(image);
        recount_bounds(source.slots@);
        recount_bounds(image.slots@);
    }
    source.covers(source_key, source_generation)
        && image.covers(image_key, image_generation)
        && total_blocking(source, image) == 0
}


/// Twelve named host-side runtime oracle slots (0..=11).
///   0 = Normal Boot QMP + TCG host oracle (bound to exact release `BOOTX64.EFI` Key)
///   1..=6 = 6 distinct planted-fault variants (each bound to its own distinct EFI Key)
///   7 = frozen active DOM_V1 page tables (distinct EFI Key)
///   8 = OPT, mixed and CreateEngine after C1 (three distinct EFI keys)
///   9 = supervisor write to a resident code frame (Fault #7)
///  10 = read-only NVMe host oracle (#11)
///  11 = NVMe isolation witness (Fault #8)
pub const ORACLE_SLOT_COUNT: usize = 12;

#[derive(Copy, Clone)]
pub struct NamedOracleSlot {
    pub slot_id: u8,
    pub populated: bool,
    pub artifact_key: Key,
    pub host_oracle_passed: bool,
}

impl NamedOracleSlot {
    pub fn empty(slot_id: u8) -> (s: Self)
        ensures
            s.slot_id == slot_id,
            !s.populated,
            !s.host_oracle_passed,
    {
        NamedOracleSlot {
            slot_id,
            populated: false,
            artifact_key: Key(0, 0, 0, 0),
            host_oracle_passed: false,
        }
    }
}

/// Each of the ten slots (0..=9) binds a distinct image digest to its host verdict.
/// Slot 0 covers release, 1..=6 cover planted faults, and 7 and 8 cover
/// active DOM_V1 and DOM_V1L mappings respectively. Slot 9 covers the cache fault.
/// Slot 8 requires two further image-bound observations, mixed and flagship.
/// No image key can be used for more than one verdict.
pub struct RuntimeOracleSuite {
    pub release_key: Key,
    pub slots: Vec<NamedOracleSlot>,
    mixed: Option<Key>,
    flagship: Option<Key>,
}

impl RuntimeOracleSuite {
    pub closed spec fn spec_release_key(&self) -> Key { self.release_key }
    pub closed spec fn spec_slots(&self) -> Seq<NamedOracleSlot> { self.slots@ }
    pub closed spec fn spec_mixed(&self) -> Option<Key> { self.mixed }
    pub closed spec fn spec_flagship(&self) -> Option<Key> { self.flagship }

    pub closed spec fn wf(&self) -> bool {
        self.slots.len() == ORACLE_SLOT_COUNT
    }

    pub closed spec fn slot_verified_at(&self, idx: int) -> bool {
        0 <= idx < ORACLE_SLOT_COUNT
        && self.mixed.is_some() && self.mixed != Some(self.slots@[idx].artifact_key)
        && self.flagship.is_some() && self.flagship != Some(self.slots@[idx].artifact_key)
        && self.flagship != self.mixed
        && self.slots@[idx].populated
        && self.slots@[idx].slot_id == idx as u8
        && self.slots@[idx].host_oracle_passed
        && (if idx == 0 {
                self.slots@[idx].artifact_key == self.release_key
            } else {
                self.slots@[idx].artifact_key != self.release_key
            })
    }

    pub closed spec fn variant_keys_distinct(&self) -> bool {
        forall|i: int, j: int|
            0 <= i < ORACLE_SLOT_COUNT && 0 <= j < ORACLE_SLOT_COUNT && i != j ==>
                self.slots@[i].artifact_key != self.slots@[j].artifact_key
    }

    pub closed spec fn all_verified_spec(&self, target_key: Key) -> bool {
        self.wf()
        && self.release_key == target_key
        && (forall|i: int| 0 <= i < ORACLE_SLOT_COUNT ==> self.slot_verified_at(i))
        && self.variant_keys_distinct()
    }

    pub fn new(release_key: Key) -> (s: Self)
        ensures
            s.wf(),
            s.spec_release_key() == release_key,
    {
        let mut slots: Vec<NamedOracleSlot> = Vec::with_capacity(ORACLE_SLOT_COUNT);
        let mut i: usize = 0;
        while i < ORACLE_SLOT_COUNT
            invariant
                i <= ORACLE_SLOT_COUNT,
                slots.len() == i,
            decreases ORACLE_SLOT_COUNT - i,
        {
            slots.push(NamedOracleSlot::empty(i as u8));
            i += 1;
        }
        RuntimeOracleSuite { release_key, slots, mixed: None, flagship: None }
    }

    pub fn record_v1l_mixed(&mut self, key: Key, passed: bool) -> (accepted: bool)
        ensures
            accepted ==> passed && old(self).spec_mixed().is_none() && final(self).spec_mixed() == Some(key)
                && key != old(self).spec_release_key() && forall|i: int| 0 <= i < old(self).spec_slots().len()
                    && old(self).spec_slots()[i].populated ==> old(self).spec_slots()[i].artifact_key != key,
            !accepted ==> *final(self) == *old(self),
            final(self).spec_slots() == old(self).spec_slots() && final(self).spec_release_key() == old(self).spec_release_key(),
    {
        if !passed || self.mixed.is_some() || key.same(self.release_key)
            || self.slots.len() != ORACLE_SLOT_COUNT { return false; }
        let mut i = 0usize;
        while i < ORACLE_SLOT_COUNT
            invariant *self == *old(self), self.wf(), i <= ORACLE_SLOT_COUNT,
                forall|j: int| 0 <= j < i && self.slots@[j].populated ==> self.slots@[j].artifact_key != key,
            decreases ORACLE_SLOT_COUNT-i,
        {
            if self.slots[i].populated && self.slots[i].artifact_key.same(key) { return false; }
            i += 1;
        }
        self.mixed = Some(key);
        true
    }

    /// Bind the third walk only after a distinct mixed checkpoint was recorded.
    pub fn record_v1l_flagship(&mut self, key: Key, passed: bool) -> (accepted: bool)
        ensures
            accepted ==> passed && old(self).spec_flagship().is_none()
                && final(self).spec_flagship() == Some(key)
                && old(self).spec_mixed().is_some() && old(self).spec_mixed() != Some(key)
                && key != old(self).spec_release_key() && forall|i: int| 0 <= i < old(self).spec_slots().len()
                    && old(self).spec_slots()[i].populated ==> old(self).spec_slots()[i].artifact_key != key,
            !accepted ==> *final(self) == *old(self),
            final(self).spec_mixed() == old(self).spec_mixed(),
            final(self).spec_slots() == old(self).spec_slots() && final(self).spec_release_key() == old(self).spec_release_key(),
    {
        if !passed || self.flagship.is_some() || key.same(self.release_key)
            || self.slots.len() != ORACLE_SLOT_COUNT { return false; }
        match self.mixed {
            Some(k) => if k.same(key) { return false; },
            None => return false,
        }
        let mut i = 0usize;
        while i < ORACLE_SLOT_COUNT
            invariant *self == *old(self), self.wf(), i <= ORACLE_SLOT_COUNT,
                forall|j: int| 0 <= j < i && self.slots@[j].populated ==> self.slots@[j].artifact_key != key,
            decreases ORACLE_SLOT_COUNT-i,
        {
            if self.slots[i].populated && self.slots[i].artifact_key.same(key) { return false; }
            i += 1;
        }
        self.flagship = Some(key);
        true
    }

    /// Record a named independent host-oracle verdict bound to an exact EFI artifact digest.
    /// Rejects out-of-range slots, duplicate writes, release-key mismatch on slot 0, or
    /// reuse of the release key or another image's key on slots 1..=9.
    pub fn record_named_slot(
        &mut self,
        slot_id: usize,
        artifact_key: Key,
        host_oracle_passed: bool,
    ) -> (accepted: bool)
        ensures
            old(self).wf() ==> final(self).wf(),
            final(self).spec_release_key() == old(self).spec_release_key(),
            accepted ==> final(self).wf(),
    {
        if self.slots.len() != ORACLE_SLOT_COUNT || slot_id >= ORACLE_SLOT_COUNT {
            return false;
        }
        if let Some(mixed) = self.mixed {
            if mixed.same(artifact_key) { return false; }
        }
        if let Some(k) = self.flagship {
            if k.same(artifact_key) { return false; }
        }
        if self.slots[slot_id].populated {
            return false;
        }
        if slot_id == 0 {
            if !artifact_key.same(self.release_key) {
                return false;
            }
        } else {
            if artifact_key.same(self.release_key) {
                return false;
            }
        }
        let mut k: usize = 0;
        while k < ORACLE_SLOT_COUNT
            invariant
                k <= ORACLE_SLOT_COUNT,
                self.slots.len() == ORACLE_SLOT_COUNT,
            decreases ORACLE_SLOT_COUNT - k,
        {
            if k != slot_id && self.slots[k].populated && self.slots[k].artifact_key.same(artifact_key) {
                return false;
            }
            k += 1;
        }
        let entry = NamedOracleSlot {
            slot_id: slot_id as u8,
            populated: true,
            artifact_key,
            host_oracle_passed,
        };
        let mut next_slots: Vec<NamedOracleSlot> = Vec::with_capacity(ORACLE_SLOT_COUNT);
        let mut j: usize = 0;
        while j < ORACLE_SLOT_COUNT
            invariant
                j <= ORACLE_SLOT_COUNT,
                self.slots.len() == ORACLE_SLOT_COUNT,
                next_slots.len() == j,
            decreases ORACLE_SLOT_COUNT - j,
        {
            if j == slot_id {
                next_slots.push(entry);
            } else {
                next_slots.push(self.slots[j]);
            }
            j += 1;
        }
        self.slots = next_slots;
        true
    }

    pub fn all_verified_for(&self, target_key: Key) -> (yes: bool)
        ensures
            yes == self.all_verified_spec(target_key),
    {
        if self.slots.len() != ORACLE_SLOT_COUNT || !self.release_key.same(target_key) {
            return false;
        }
        let mut i: usize = 0;
        while i < ORACLE_SLOT_COUNT
            invariant
                i <= ORACLE_SLOT_COUNT,
                self.wf(),
                self.release_key == target_key,
                forall|m: int| 0 <= m < i as int ==> self.slot_verified_at(m),
            decreases ORACLE_SLOT_COUNT - i,
        {
            let s = self.slots[i];
            let independent = match (self.mixed, self.flagship) {
                (Some(m), Some(f)) => !m.same(s.artifact_key) && !f.same(s.artifact_key) && !m.same(f),
                _ => false,
            };
            if !independent || !s.populated || s.slot_id != i as u8 || !s.host_oracle_passed {
                proof { assert(!self.slot_verified_at(i as int)); }
                return false;
            }
            if i == 0 {
                if !s.artifact_key.same(self.release_key) {
                    proof { assert(!self.slot_verified_at(i as int)); }
                    return false;
                }
            } else {
                if s.artifact_key.same(self.release_key) {
                    proof { assert(!self.slot_verified_at(i as int)); }
                    return false;
                }
            }
            i += 1;
        }
        let mut a: usize = 0;
        while a < ORACLE_SLOT_COUNT
            invariant
                a <= ORACLE_SLOT_COUNT,
                self.wf(),
                self.release_key == target_key,
                forall|m: int| 0 <= m < ORACLE_SLOT_COUNT ==> self.slot_verified_at(m),
                forall|x: int, y: int|
                    0 <= x < a as int && 0 <= y < ORACLE_SLOT_COUNT && x != y ==>
                        self.slots@[x].artifact_key != self.slots@[y].artifact_key,
            decreases ORACLE_SLOT_COUNT - a,
        {
            let mut b: usize = 0;
            while b < ORACLE_SLOT_COUNT
                invariant
                    a < ORACLE_SLOT_COUNT,
                    b <= ORACLE_SLOT_COUNT,
                    self.wf(),
                    self.release_key == target_key,
                    forall|m: int| 0 <= m < ORACLE_SLOT_COUNT ==> self.slot_verified_at(m),
                    forall|x: int, y: int|
                        0 <= x < a as int && 0 <= y < ORACLE_SLOT_COUNT && x != y ==>
                            self.slots@[x].artifact_key != self.slots@[y].artifact_key,
                    forall|y: int|
                        0 <= y < b as int && a as int != y ==>
                            self.slots@[a as int].artifact_key != self.slots@[y].artifact_key,
                decreases ORACLE_SLOT_COUNT - b,
            {
                if a != b && self.slots[a].artifact_key.same(self.slots[b].artifact_key) {
                    proof {
                        assert(self.slots@[a as int].artifact_key == self.slots@[b as int].artifact_key);
                        assert(!self.variant_keys_distinct());
                    }
                    return false;
                }
                b += 1;
            }
            a += 1;
        }
        true
    }
}

/// Authoritative publication decision requiring BOTH source+image Verus gates AND the
/// independent host-side runtime oracle suite across all ten named slots, including all three slot 8 images.
pub fn can_publish_with_oracle(
    source: &Gate,
    source_key: Key,
    source_generation: u64,
    image: &Gate,
    image_key: Key,
    image_generation: u64,
    oracle: &RuntimeOracleSuite,
) -> (yes: bool)
    ensures
        yes == (source.identity() == (source_key, source_generation)
            && source.all_passed()
            && image.identity() == (image_key, image_generation)
            && image.all_passed()
            && oracle.all_verified_spec(image_key)),
{
    can_publish(source, source_key, source_generation, image, image_key, image_generation)
        && oracle.all_verified_for(image_key)
}

} // verus!
