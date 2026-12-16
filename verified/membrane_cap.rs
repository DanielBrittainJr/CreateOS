//! CreateOS Step 18 — Verified 2-Level Subtree-Confined KeyKOS Membrane &
//! Caretaker Capability Table + Complete 6-Part Hardware Lock Barrier (`#![no_std]`).
//!
//! Zero `unsafe`, zero `std`, zero floats, zero SIMD, zero `assume`/`admit`/`external_body`.
//! Gate 8 compliant across the entire file: ZERO `requires` on any `pub` exec `fn`,
//! ZERO `pub` fields on any struct with `#[verifier::type_invariant]`.
//!
//! Verified Security Theorems:
//!   1. Subtree-Confined Total Membrane Revocation (`revoke_membrane`): bumps `membrane_gen`
//!      (checked), marks every child domain `active = false`, preserves sibling membranes/domains,
//!      invalidates every prior token in that subtree, and sets `hw_barrier_pending = true`!
//!   2. Selective Domain Caretaker Revocation (`revoke_domain`): revokes ONE rogue domain
//!      (`caretaker_gen++`, `active = false`), sets `hw_barrier_pending = true` so hardware PTE/TLB
//!      barrier is required, without disturbing sibling domains.
//!   3. Complete Hardware Lock Barrier (`complete_hardware_lock_barrier`): takes a sealed
//!      `HardwareBarrierProof` (Gate-2-restricted to `kernel/hal/src/`) and refuses to clear
//!      `hw_barrier_pending` if `saturated == true` OR any of R1–R6 failed!
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

use vstd::prelude::*;

verus! {

pub const MAX_MEMBRANES: usize = 16;
pub const MAX_DOMAINS: usize = 64;

/// Sealed 6-part hardware lock-barrier receipt.
/// `from_verified_receipts` is Gate-2-banned in `kernel/core/src/` so ONLY `kernel/hal/src/`
/// can construct this token from genuine PTE unmap, CR3 TLB flush, keyboard scrub, NVMe
/// inactivity verification, full-stride framebuffer overwrite, and synchronous IBPB/VERW!
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct HardwareBarrierProof {
    pte_unmapped: bool,
    tlb_flushed: bool,
    queues_drained: bool,
    nvme_inactive: bool,
    fb_overwritten: bool,
    ibpb_verw_done: bool,
}

impl HardwareBarrierProof {
    pub closed spec fn all_satisfied_spec(&self) -> bool {
        self.pte_unmapped
            && self.tlb_flushed
            && self.queues_drained
            && self.nvme_inactive
            && self.fb_overwritten
            && self.ibpb_verw_done
    }

    pub fn from_verified_receipts(
        pte_unmapped: bool,
        tlb_flushed: bool,
        queues_drained: bool,
        nvme_inactive: bool,
        fb_overwritten: bool,
        ibpb_verw_done: bool,
    ) -> (p: Self)
        ensures
            p.all_satisfied_spec() == (
                pte_unmapped
                && tlb_flushed
                && queues_drained
                && nvme_inactive
                && fb_overwritten
                && ibpb_verw_done
            ),
    {
        Self {
            pte_unmapped,
            tlb_flushed,
            queues_drained,
            nvme_inactive,
            fb_overwritten,
            ibpb_verw_done,
        }
    }

    pub fn pte_unmapped(&self) -> (b: bool) { self.pte_unmapped }
    pub fn tlb_flushed(&self) -> (b: bool) { self.tlb_flushed }
    pub fn queues_drained(&self) -> (b: bool) { self.queues_drained }
    pub fn nvme_inactive(&self) -> (b: bool) { self.nvme_inactive }
    pub fn fb_overwritten(&self) -> (b: bool) { self.fb_overwritten }
    pub fn ibpb_verw_done(&self) -> (b: bool) { self.ibpb_verw_done }

    pub fn all_satisfied(&self) -> (b: bool)
        ensures b == self.all_satisfied_spec(),
    {
        self.pte_unmapped
            && self.tlb_flushed
            && self.queues_drained
            && self.nvme_inactive
            && self.fb_overwritten
            && self.ibpb_verw_done
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct MembraneToken {
    membrane_id: u8,
    domain_id: u8,
    membrane_gen: u64,
    caretaker_gen: u64,
    cap_bits: u16,
}

impl MembraneToken {
    pub closed spec fn membrane_spec(&self) -> int { self.membrane_id as int }
    pub closed spec fn domain_spec(&self) -> int { self.domain_id as int }
    pub closed spec fn mgen_spec(&self) -> u64 { self.membrane_gen }
    pub closed spec fn cgen_spec(&self) -> u64 { self.caretaker_gen }
    pub closed spec fn caps_spec(&self) -> u16 { self.cap_bits }

    pub fn membrane_id(&self) -> (m: u8) ensures m as int == self.membrane_spec() { self.membrane_id }
    pub fn domain_id(&self) -> (d: u8) ensures d as int == self.domain_spec() { self.domain_id }
    pub fn cap_bits(&self) -> (c: u16) ensures c == self.caps_spec() { self.cap_bits }
}

pub struct MembraneTable {
    mem_active: [bool; MAX_MEMBRANES],
    mem_gen: [u64; MAX_MEMBRANES],
    dom_active: [bool; MAX_DOMAINS],
    dom_parent: [u8; MAX_DOMAINS],
    dom_gen: [u64; MAX_DOMAINS],
    dom_caps: [u16; MAX_DOMAINS],
    hw_barrier_pending: bool,
    saturated: bool,
}

impl MembraneTable {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& forall|d: int| 0 <= d < MAX_DOMAINS ==> (self.dom_parent[d] as int) < MAX_MEMBRANES
        &&& forall|d: int| 0 <= d < MAX_DOMAINS ==> (
            #[trigger] self.dom_active[d] ==> self.mem_active[self.dom_parent[d] as int]
        )
        &&& (self.saturated ==> self.hw_barrier_pending)
        &&& (self.saturated ==> forall|m: int| 0 <= m < MAX_MEMBRANES ==> !self.mem_active[m])
        &&& (self.saturated ==> forall|d: int| 0 <= d < MAX_DOMAINS ==> !self.dom_active[d])
    }

    pub closed spec fn mem_active_spec(&self, m: int) -> bool {
        0 <= m < MAX_MEMBRANES && self.mem_active[m]
    }

    pub closed spec fn mem_gen_spec(&self, m: int) -> u64 {
        if 0 <= m < MAX_MEMBRANES { self.mem_gen[m] } else { 0u64 }
    }

    pub closed spec fn dom_active_spec(&self, d: int) -> bool {
        0 <= d < MAX_DOMAINS && self.dom_active[d]
    }

    pub closed spec fn dom_parent_spec(&self, d: int) -> int {
        if 0 <= d < MAX_DOMAINS { self.dom_parent[d] as int } else { 0 }
    }

    pub closed spec fn dom_gen_spec(&self, d: int) -> u64 {
        if 0 <= d < MAX_DOMAINS { self.dom_gen[d] } else { 0u64 }
    }

    pub closed spec fn hw_barrier_pending_spec(&self) -> bool {
        self.hw_barrier_pending
    }

    pub closed spec fn saturated_spec(&self) -> bool {
        self.saturated
    }

    pub closed spec fn token_valid_spec(&self, tok: MembraneToken) -> bool {
        let m = tok.membrane_spec();
        let d = tok.domain_spec();
        &&& !self.saturated
        &&& !self.hw_barrier_pending
        &&& 0 <= m < MAX_MEMBRANES
        &&& 0 <= d < MAX_DOMAINS
        &&& self.mem_active[m]
        &&& self.dom_active[d]
        &&& (self.dom_parent[d] as int) == m
        &&& self.mem_gen[m] == tok.mgen_spec()
        &&& self.dom_gen[d] == tok.cgen_spec()
        &&& (tok.caps_spec() & !self.dom_caps[d]) == 0u16
    }

    pub fn new() -> (t: Self)
        ensures
            !t.hw_barrier_pending_spec(),
            !t.saturated_spec(),
            forall|m: int| 0 <= m < MAX_MEMBRANES ==> !t.mem_active_spec(m),
            forall|m: int| 0 <= m < MAX_MEMBRANES ==> t.mem_gen_spec(m) == 1u64,
            forall|d: int| 0 <= d < MAX_DOMAINS ==> !t.dom_active_spec(d),
            forall|d: int| 0 <= d < MAX_DOMAINS ==> t.dom_gen_spec(d) == 1u64,
    {
        Self {
            mem_active: [false; MAX_MEMBRANES],
            mem_gen: [1u64; MAX_MEMBRANES],
            dom_active: [false; MAX_DOMAINS],
            dom_parent: [0u8; MAX_DOMAINS],
            dom_gen: [1u64; MAX_DOMAINS],
            dom_caps: [0u16; MAX_DOMAINS],
            hw_barrier_pending: false,
            saturated: false,
        }
    }

    pub fn hw_barrier_pending(&self) -> (p: bool)
        ensures p == self.hw_barrier_pending_spec(),
    {
        self.hw_barrier_pending
    }

    pub fn domain_runnable(&self, dom_id: usize) -> (ok: bool)
        ensures
            ok == (!self.hw_barrier_pending_spec() && self.dom_active_spec(dom_id as int)),
    {
        if dom_id >= MAX_DOMAINS || self.hw_barrier_pending {
            return false;
        }
        self.dom_active[dom_id]
    }

    /// Open (activate) a fresh Session Membrane after authentication succeeds.
    /// Requires any pending hardware lock barrier to have been completed first!
    pub fn open_membrane(&mut self, mem_id: usize) -> (ok: bool)
        ensures
            ok == (
                mem_id < MAX_MEMBRANES
                && !old(self).saturated_spec()
                && !old(self).hw_barrier_pending_spec()
                && !old(self).mem_active_spec(mem_id as int)
                && old(self).mem_gen_spec(mem_id as int) < u64::MAX
            ),
            ok ==> (
                mem_id < MAX_MEMBRANES
                && final(self).mem_active_spec(mem_id as int)
                && final(self).mem_gen_spec(mem_id as int) == old(self).mem_gen_spec(mem_id as int) + 1u64
                && !final(self).hw_barrier_pending_spec()
                && !final(self).saturated_spec()
                && (forall|d: int| 0 <= d < MAX_DOMAINS ==> final(self).dom_active_spec(d) == old(self).dom_active_spec(d))
                && (forall|d: int| 0 <= d < MAX_DOMAINS ==> final(self).dom_gen_spec(d) == old(self).dom_gen_spec(d))
            ),
            (mem_id >= MAX_MEMBRANES || old(self).hw_barrier_pending_spec()) ==> (!ok && *final(self) == *old(self)),
    {
        proof { use_type_invariant(&*self); }
        if mem_id >= MAX_MEMBRANES || self.saturated || self.hw_barrier_pending || self.mem_active[mem_id] {
            return false;
        }
        match self.mem_gen[mem_id].checked_add(1u64) {
            Some(next_g) => {
                let mut mem_active = self.mem_active;
                let mut mem_gen = self.mem_gen;
                mem_active[mem_id] = true;
                mem_gen[mem_id] = next_g;
                *self = Self {
                    mem_active,
                    mem_gen,
                    dom_active: self.dom_active,
                    dom_parent: self.dom_parent,
                    dom_gen: self.dom_gen,
                    dom_caps: self.dom_caps,
                    hw_barrier_pending: false,
                    saturated: false,
                };
                true
            }
            None => {
                *self = Self::sealed_closed(self.mem_gen, self.dom_gen);
                false
            }
        }
    }

    /// Attach a Caretaker Domain strictly inside an active parent Membrane and mint its token.
    pub fn attach_domain(&mut self, mem_id: usize, dom_id: usize, cap_bits: u16) -> (tok: Option<MembraneToken>)
        ensures
            tok.is_some() == (
                mem_id < MAX_MEMBRANES
                && dom_id < MAX_DOMAINS
                && !old(self).saturated_spec()
                && !old(self).hw_barrier_pending_spec()
                && old(self).mem_active_spec(mem_id as int)
                && !old(self).dom_active_spec(dom_id as int)
                && old(self).dom_gen_spec(dom_id as int) < u64::MAX
            ),
            tok.is_some() ==> (
                mem_id < MAX_MEMBRANES
                && dom_id < MAX_DOMAINS
                && !final(self).saturated_spec()
                && !final(self).hw_barrier_pending_spec()
                && final(self).mem_active_spec(mem_id as int)
                && final(self).mem_gen_spec(mem_id as int) == old(self).mem_gen_spec(mem_id as int)
                && final(self).dom_active_spec(dom_id as int)
                && final(self).dom_parent_spec(dom_id as int) == mem_id as int
                && final(self).token_valid_spec(tok.unwrap())
                && tok.unwrap().membrane_spec() == mem_id as int
                && tok.unwrap().domain_spec() == dom_id as int
            ),
    {
        proof { use_type_invariant(&*self); }
        if mem_id >= MAX_MEMBRANES || dom_id >= MAX_DOMAINS || self.saturated || self.hw_barrier_pending {
            return None;
        }
        if !self.mem_active[mem_id] || self.dom_active[dom_id] {
            return None;
        }
        match self.dom_gen[dom_id].checked_add(1u64) {
            Some(next_g) => {
                let mut dom_active = self.dom_active;
                let mut dom_parent = self.dom_parent;
                let mut dom_gen = self.dom_gen;
                let mut dom_caps = self.dom_caps;
                dom_active[dom_id] = true;
                dom_parent[dom_id] = mem_id as u8;
                dom_gen[dom_id] = next_g;
                dom_caps[dom_id] = cap_bits;
                let mg = self.mem_gen[mem_id];
                *self = Self {
                    mem_active: self.mem_active,
                    mem_gen: self.mem_gen,
                    dom_active,
                    dom_parent,
                    dom_gen,
                    dom_caps,
                    hw_barrier_pending: false,
                    saturated: false,
                };
                proof {
                    assert((cap_bits & !cap_bits) == 0u16) by (bit_vector);
                }
                Some(MembraneToken {
                    membrane_id: mem_id as u8,
                    domain_id: dom_id as u8,
                    membrane_gen: mg,
                    caretaker_gen: next_g,
                    cap_bits,
                })
            }
            None => {
                *self = Self::sealed_closed(self.mem_gen, self.dom_gen);
                None
            }
        }
    }

    /// Total Subtree-Confined Membrane Revocation (`O(64)`, `0` `assume`!):
    /// Bumps `mem_gen[mem_id]`, disables the membrane and EVERY child domain in its subtree,
    /// preserves sibling membranes & domains, and sets `hw_barrier_pending = true`!
    pub fn revoke_membrane(&mut self, mem_id: usize) -> (revoked: bool)
        ensures
            revoked == (mem_id < MAX_MEMBRANES && old(self).mem_gen_spec(mem_id as int) < u64::MAX),
            (mem_id < MAX_MEMBRANES) ==> (
                !final(self).mem_active_spec(mem_id as int)
                && final(self).hw_barrier_pending_spec()
                && (revoked ==> (
                    final(self).mem_gen_spec(mem_id as int) == old(self).mem_gen_spec(mem_id as int) + 1u64
                    && final(self).saturated_spec() == old(self).saturated_spec()
                ))
                && (forall|d: int| 0 <= d < MAX_DOMAINS && old(self).dom_parent_spec(d) == mem_id as int
                    ==> !final(self).dom_active_spec(d))
                && (forall|tok: MembraneToken| #[trigger] tok.membrane_spec() == mem_id as int ==> !final(self).token_valid_spec(tok))
                && (forall|om: int| 0 <= om < MAX_MEMBRANES && om != mem_id as int && !final(self).saturated_spec()
                    ==> final(self).mem_active_spec(om) == old(self).mem_active_spec(om))
                && (forall|od: int| 0 <= od < MAX_DOMAINS && old(self).dom_parent_spec(od) != mem_id as int && !final(self).saturated_spec()
                    ==> final(self).dom_active_spec(od) == old(self).dom_active_spec(od))
            ),
    {
        proof { use_type_invariant(&*self); }
        if mem_id >= MAX_MEMBRANES {
            return false;
        }
        let next_opt = self.mem_gen[mem_id].checked_add(1u64);
        match next_opt {
            None => {
                *self = Self::sealed_closed(self.mem_gen, self.dom_gen);
                false
            }
            Some(ng) => {
                let mut mem_active = self.mem_active;
                let mut mem_gen = self.mem_gen;
                let mut dom_active = self.dom_active;
                let mut dom_caps = self.dom_caps;
                let dom_parent = self.dom_parent;
                mem_active[mem_id] = false;
                mem_gen[mem_id] = ng;

                let mut i: usize = 0;
                while i < MAX_DOMAINS
                    invariant
                        0 <= i <= MAX_DOMAINS,
                        mem_id < MAX_MEMBRANES,
                        !mem_active[mem_id as int],
                        forall|m: int| 0 <= m < MAX_MEMBRANES && m != mem_id as int ==> #[trigger] mem_active[m] == self.mem_active[m],
                        forall|d: int| 0 <= d < MAX_DOMAINS ==> #[trigger] dom_parent[d] == self.dom_parent[d],
                        forall|d: int| 0 <= d < MAX_DOMAINS ==> (dom_parent[d] as int) < MAX_MEMBRANES,
                        forall|d: int| 0 <= d < i && (dom_parent[d] as int) == mem_id as int ==> !dom_active[d],
                        forall|d: int| 0 <= d < MAX_DOMAINS && (dom_parent[d] as int) != mem_id as int ==> #[trigger] dom_active[d] == self.dom_active[d],
                        self.saturated ==> forall|m: int| 0 <= m < MAX_MEMBRANES ==> !mem_active[m],
                        self.saturated ==> forall|d: int| 0 <= d < MAX_DOMAINS ==> !dom_active[d],
                    decreases MAX_DOMAINS - i,
                {
                    if (dom_parent[i] as usize) == mem_id {
                        dom_active[i] = false;
                        dom_caps[i] = 0u16;
                    }
                    i = i + 1;
                }
                *self = Self {
                    mem_active,
                    mem_gen,
                    dom_active,
                    dom_parent,
                    dom_gen: self.dom_gen,
                    dom_caps,
                    hw_barrier_pending: true,
                    saturated: self.saturated,
                };
                true
            }
        }
    }

    /// Selective Caretaker Revocation: revokes ONE single domain (`dom_id`), sets
    /// `hw_barrier_pending = true` (forcing PTE/TLB/IBPB barrier before reopening!),
    /// without touching sibling domains or other sessions!
    pub fn revoke_domain(&mut self, dom_id: usize) -> (revoked: bool)
        ensures
            revoked == (dom_id < MAX_DOMAINS && old(self).dom_gen_spec(dom_id as int) < u64::MAX),
            (dom_id < MAX_DOMAINS) ==> (
                !final(self).dom_active_spec(dom_id as int)
                && final(self).hw_barrier_pending_spec()
                && (forall|tok: MembraneToken| #[trigger] tok.domain_spec() == dom_id as int ==> !final(self).token_valid_spec(tok))
                && (forall|other: int| 0 <= other < MAX_DOMAINS && other != dom_id as int && !final(self).saturated_spec()
                    ==> final(self).dom_active_spec(other) == old(self).dom_active_spec(other))
            ),
    {
        proof { use_type_invariant(&*self); }
        if dom_id >= MAX_DOMAINS {
            return false;
        }
        match self.dom_gen[dom_id].checked_add(1u64) {
            Some(ng) => {
                let mut dom_active = self.dom_active;
                let mut dom_gen = self.dom_gen;
                let mut dom_caps = self.dom_caps;
                dom_active[dom_id] = false;
                dom_gen[dom_id] = ng;
                dom_caps[dom_id] = 0u16;
                *self = Self {
                    mem_active: self.mem_active,
                    mem_gen: self.mem_gen,
                    dom_active,
                    dom_parent: self.dom_parent,
                    dom_gen,
                    dom_caps,
                    hw_barrier_pending: true,
                    saturated: self.saturated,
                };
                true
            }
            None => {
                *self = Self::sealed_closed(self.mem_gen, self.dom_gen);
                false
            }
        }
    }

    /// Complete the 6-Part Hardware Revocation Barrier (`Theorem R-Lock: R1–R6`).
    /// Clears `hw_barrier_pending` ONLY when NOT saturated AND ALL 6 physical receipts succeeded!
    pub fn complete_hardware_lock_barrier(&mut self, hw: HardwareBarrierProof) -> (cleared: bool)
        ensures
            cleared == (!old(self).saturated_spec() && hw.all_satisfied_spec()),
            cleared ==> !final(self).hw_barrier_pending_spec(),
            !cleared ==> (final(self).hw_barrier_pending_spec() == old(self).hw_barrier_pending_spec()),
            final(self).saturated_spec() == old(self).saturated_spec(),
            forall|m: int| 0 <= m < MAX_MEMBRANES ==> final(self).mem_active_spec(m) == old(self).mem_active_spec(m),
            forall|m: int| 0 <= m < MAX_MEMBRANES ==> final(self).mem_gen_spec(m) == old(self).mem_gen_spec(m),
            old(self).saturated_spec() ==> (!cleared && final(self).saturated_spec() && final(self).hw_barrier_pending_spec()),
    {
        proof { use_type_invariant(&*self); }
        if self.saturated {
            return false;
        }
        let all_ok = hw.all_satisfied();
        if all_ok {
            *self = Self { hw_barrier_pending: false, ..*self };
            true
        } else {
            false
        }
    }

    pub fn token_valid(&self, tok: MembraneToken) -> (ok: bool)
        ensures
            ok == self.token_valid_spec(tok),
    {
        let m = tok.membrane_id as usize;
        let d = tok.domain_id as usize;
        if self.saturated || self.hw_barrier_pending || m >= MAX_MEMBRANES || d >= MAX_DOMAINS {
            return false;
        }
        self.mem_active[m]
            && self.dom_active[d]
            && (self.dom_parent[d] as usize) == m
            && self.mem_gen[m] == tok.membrane_gen
            && self.dom_gen[d] == tok.caretaker_gen
            && (tok.cap_bits & !self.dom_caps[d]) == 0u16
    }

    fn sealed_closed(mem_gen: [u64; MAX_MEMBRANES], dom_gen: [u64; MAX_DOMAINS]) -> (t: Self)
        ensures
            t.saturated_spec(),
            t.hw_barrier_pending_spec(),
            forall|m: int| 0 <= m < MAX_MEMBRANES ==> !t.mem_active_spec(m),
            forall|d: int| 0 <= d < MAX_DOMAINS ==> !t.dom_active_spec(d),
            forall|tok: MembraneToken| !t.token_valid_spec(tok),
    {
        Self {
            mem_active: [false; MAX_MEMBRANES],
            mem_gen,
            dom_active: [false; MAX_DOMAINS],
            dom_parent: [0u8; MAX_DOMAINS],
            dom_gen,
            dom_caps: [0u16; MAX_DOMAINS],
            hw_barrier_pending: true,
            saturated: true,
        }
    }
}

/// Real end-to-end non-vacuity witness exercising open -> attach -> validate -> revoke ->
/// blocked reopen -> incomplete barrier reject -> complete barrier -> reopen!
pub fn witness_membrane_lifecycle() -> (ok: bool)
    ensures
        ok,
{
    let mut tab = MembraneTable::new();
    let o1 = tab.open_membrane(0);
    let tok_opt = tab.attach_domain(0, 0, 0x001Fu16);
    let valid_before = match tok_opt {
        Some(t) => tab.token_valid(t),
        None => false,
    };
    let rev = tab.revoke_membrane(0);
    let valid_after = match tok_opt {
        Some(t) => !tab.token_valid(t),
        None => false,
    };
    let blocked_reopen = !tab.open_membrane(0);
    let partial = HardwareBarrierProof::from_verified_receipts(true, true, true, true, true, false);
    let partial_rejected = !tab.complete_hardware_lock_barrier(partial);
    let full = HardwareBarrierProof::from_verified_receipts(true, true, true, true, true, true);
    let barrier_ok = tab.complete_hardware_lock_barrier(full);
    let o2 = tab.open_membrane(0);
    o1 && valid_before && rev && valid_after && blocked_reopen && partial_rejected && barrier_ok && o2
}

pub proof fn lemma_membrane_cap_non_vacuous()
    ensures
        MAX_MEMBRANES == 16usize,
        MAX_DOMAINS == 64usize,
{
    assert(MAX_MEMBRANES == 16usize);
    assert(MAX_DOMAINS == 64usize);
}

} // verus!
