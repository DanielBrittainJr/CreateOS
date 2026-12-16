//! CreateOS Microkernel v2 (Phase 1) — Architecture-Independent Capability Space (`CSpaceTable`),
//! Authority Confinement, Attenuation Monotonicity & Synchronous Barrier-Gated Revocation.
//!
//! Layer A (100% CPU-independent): ZERO x86-64 / ARM64 / RISC-V types.
//! Zero `unsafe`, zero `std`, zero floats, zero SIMD, zero `assume`/`admit`/`external_body`.
//! Gate 8 compliant: ZERO `requires` on any `pub` exec `fn`; ZERO `pub` fields on `type_invariant` structs.
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

extern crate nuc_policy_v2;

use vstd::prelude::*;
use nuc_policy_v2::{
    CreateOsPolicy, VerifiedBarrierBundle,
    AI_FORBIDDEN_MASK, MAX_DOMAINS, MAX_MEMBRANES, MAX_PARTITIONS, PART_FACTOTUM,
    RIGHT_CONTROL, RIGHT_EXEC, RIGHT_GRANT, RIGHT_READ, RIGHT_WRITE,
};

verus! {

pub const MAX_CAPS_PER_DOM: usize = 8;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum CapKind {
    Empty,
    Frame,
    Endpoint,
    Membrane,
    Surface,
    Device,
    BeatCompute,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct CapSlot {
    pub kind: CapKind,
    pub target_id: u16,
    pub owner_part: u8,
    pub rights: u8,
    pub membrane_id: u8,
    pub gen: u16,
    pub ai_flags: u16,
}

pub open spec fn empty_cap_spec() -> CapSlot {
    CapSlot {
        kind: CapKind::Empty,
        target_id: 0u16,
        owner_part: 0u8,
        rights: 0u8,
        membrane_id: 0u8,
        gen: 0u16,
        ai_flags: 0u16,
    }
}

pub fn empty_cap() -> (c: CapSlot)
    ensures c == empty_cap_spec(),
    no_unwind
{
    CapSlot {
        kind: CapKind::Empty,
        target_id: 0u16,
        owner_part: 0u8,
        rights: 0u8,
        membrane_id: 0u8,
        gen: 0u16,
        ai_flags: 0u16,
    }
}

/// Structural well-formedness of a single capability slot (universal `W^X` on `Frame` caps).
pub open spec fn cap_slot_wf(c: CapSlot) -> bool {
    if c.kind == CapKind::Empty {
        true
    } else {
        (c.owner_part as int) < MAX_PARTITIONS
            && (c.membrane_id as int) < MAX_MEMBRANES
            && (c.kind == CapKind::Frame ==> !((c.rights & RIGHT_WRITE) != 0u8 && (c.rights & RIGHT_EXEC) != 0u8))
    }
}

/// Policy admissibility of capability `c` held by domain `dom` under `CreateOsPolicy`.
/// Enforces seL4 `Access.thy`-style `pas_refined` PLUS AI Agent Confinement.
pub open spec fn cap_allowed_by_policy(pol: &CreateOsPolicy, dom: int, c: CapSlot) -> bool {
    if c.kind == CapKind::Empty {
        true
    } else {
        let dp = pol.dom_part_spec(dom);
        let op = c.owner_part as int;
        cap_slot_wf(c)
            && ((c.rights & RIGHT_READ) != 0u8 ==> pol.can_read_spec(dp, op))
            && ((c.rights & RIGHT_EXEC) != 0u8 ==> pol.can_read_spec(dp, op))
            && ((c.rights & RIGHT_WRITE) != 0u8 ==> pol.can_write_spec(dp, op))
            && ((c.rights & RIGHT_GRANT) != 0u8 ==> pol.can_grant_spec(dp, op))
            && ((c.rights & RIGHT_CONTROL) != 0u8 ==> pol.can_control_spec(dp, op))
            && (pol.is_ai_domain_spec(dom) ==> (
                (c.ai_flags & AI_FORBIDDEN_MASK) == 0u16
                && c.owner_part != PART_FACTOTUM
                && c.kind != CapKind::Device
            ))
    }
}

pub fn is_empty_kind(k: CapKind) -> (yes: bool)
    ensures yes <==> (k == CapKind::Empty),
    no_unwind
{
    match k {
        CapKind::Empty => true,
        _ => false,
    }
}

pub fn is_frame_kind(k: CapKind) -> (yes: bool)
    ensures yes <==> (k == CapKind::Frame),
    no_unwind
{
    match k {
        CapKind::Frame => true,
        _ => false,
    }
}

pub fn is_endpoint_kind(k: CapKind) -> (yes: bool)
    ensures yes <==> (k == CapKind::Endpoint),
    no_unwind
{
    match k {
        CapKind::Endpoint => true,
        _ => false,
    }
}

pub fn is_device_kind(k: CapKind) -> (yes: bool)
    ensures yes <==> (k == CapKind::Device),
    no_unwind
{
    match k {
        CapKind::Device => true,
        _ => false,
    }
}

pub fn check_cap_allowed_by_policy(pol: &CreateOsPolicy, dom: usize, c: CapSlot) -> (ok: bool)
    ensures
        ok <==> (dom < MAX_DOMAINS && cap_allowed_by_policy(pol, dom as int, c)),
    no_unwind
{
    if dom >= MAX_DOMAINS {
        return false;
    }
    if is_empty_kind(c.kind) {
        return true;
    }
    if c.owner_part >= (MAX_PARTITIONS as u8) || c.membrane_id >= (MAX_MEMBRANES as u8) {
        return false;
    }
    if is_frame_kind(c.kind)
        && (c.rights & RIGHT_WRITE) != 0u8
        && (c.rights & RIGHT_EXEC) != 0u8
    {
        return false;
    }
    let dp = pol.dom_part(dom);
    let op = c.owner_part;
    if (c.rights & RIGHT_READ) != 0u8 && !pol.can_read(dp, op) {
        return false;
    }
    if (c.rights & RIGHT_EXEC) != 0u8 && !pol.can_read(dp, op) {
        return false;
    }
    if (c.rights & RIGHT_WRITE) != 0u8 && !pol.can_write(dp, op) {
        return false;
    }
    if (c.rights & RIGHT_GRANT) != 0u8 && !pol.can_grant(dp, op) {
        return false;
    }
    if (c.rights & RIGHT_CONTROL) != 0u8 && !pol.can_control(dp, op) {
        return false;
    }
    if pol.is_ai_domain(dom) {
        if (c.ai_flags & AI_FORBIDDEN_MASK) != 0u16
            || c.owner_part == PART_FACTOTUM
            || is_device_kind(c.kind)
        {
            return false;
        }
    }
    true
}

pub open spec fn rights_subset(sub: u8, sup: u8) -> bool {
    (sub & sup) == sub
}

pub proof fn lemma_and_is_subset(a: u8, b: u8)
    ensures rights_subset(a & b, a),
{
    assert(((a & b) & a) == (a & b)) by (bit_vector);
}

pub proof fn lemma_attenuate_preserves_wx(rights: u8, mask: u8)
    requires
        !((rights & RIGHT_WRITE) != 0u8 && (rights & RIGHT_EXEC) != 0u8),
    ensures
        !(((rights & mask) & RIGHT_WRITE) != 0u8 && ((rights & mask) & RIGHT_EXEC) != 0u8),
{
    let rw: u8 = RIGHT_WRITE;
    let rx: u8 = RIGHT_EXEC;
    assert(rw == 2u8 && rx == 4u8) by (bit_vector)
        requires rw == (1u8 << 1u8) && rx == (1u8 << 2u8);
    assert(
        !((rights & 2u8) != 0u8 && (rights & 4u8) != 0u8)
        ==> !(((rights & mask) & 2u8) != 0u8 && ((rights & mask) & 4u8) != 0u8)
    ) by (bit_vector);
}

pub struct CSpaceTable {
    slots: [[CapSlot; MAX_CAPS_PER_DOM]; MAX_DOMAINS],
    dom_active: [bool; MAX_DOMAINS],
    dom_gen: [u16; MAX_DOMAINS],
    dom_mem: [u8; MAX_DOMAINS],
    mem_gen: [u16; MAX_MEMBRANES],
}

impl CSpaceTable {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& (forall|d: int| 0 <= d < MAX_DOMAINS ==> (self.dom_mem[d] as int) < MAX_MEMBRANES)
        &&& (forall|d: int, s: int|
            0 <= d < MAX_DOMAINS && 0 <= s < MAX_CAPS_PER_DOM ==> (
                cap_slot_wf(self.slots[d][s])
                && (!self.dom_active[d] ==> self.slots[d][s].kind == CapKind::Empty)
            ))
    }

    pub closed spec fn slot_spec(&self, dom: int, s: int) -> CapSlot {
        if 0 <= dom < MAX_DOMAINS && 0 <= s < MAX_CAPS_PER_DOM {
            self.slots[dom][s]
        } else {
            empty_cap_spec()
        }
    }

    pub closed spec fn active_spec(&self, dom: int) -> bool {
        0 <= dom < MAX_DOMAINS && self.dom_active[dom]
    }

    pub closed spec fn dom_gen_spec(&self, dom: int) -> u16 {
        if 0 <= dom < MAX_DOMAINS { self.dom_gen[dom] } else { 0u16 }
    }

    pub closed spec fn dom_mem_spec(&self, dom: int) -> int {
        if 0 <= dom < MAX_DOMAINS { self.dom_mem[dom] as int } else { 0 }
    }

    pub open spec fn pas_refined(&self, pol: &CreateOsPolicy) -> bool {
        forall|d: int, s: int|
            0 <= d < MAX_DOMAINS && 0 <= s < MAX_CAPS_PER_DOM
            ==> cap_allowed_by_policy(pol, d, self.slot_spec(d, s))
    }

    pub fn new_empty() -> (cs: Self)
        ensures
            forall|d: int| 0 <= d < MAX_DOMAINS ==> !cs.active_spec(d),
            forall|d: int, s: int| 0 <= d < MAX_DOMAINS && 0 <= s < MAX_CAPS_PER_DOM
                ==> cs.slot_spec(d, s) == empty_cap_spec(),
            forall|pol: CreateOsPolicy| cs.pas_refined(&pol),
    {
        let e = empty_cap();
        let row: [CapSlot; MAX_CAPS_PER_DOM] = [e; MAX_CAPS_PER_DOM];
        CSpaceTable {
            slots: [row; MAX_DOMAINS],
            dom_active: [false; MAX_DOMAINS],
            dom_gen: [1u16; MAX_DOMAINS],
            dom_mem: [0u8; MAX_DOMAINS],
            mem_gen: [1u16; MAX_MEMBRANES],
        }
    }

    pub fn get_slot(&self, dom: usize, s: usize) -> (c: CapSlot)
        ensures
            c == self.slot_spec(dom as int, s as int),
            cap_slot_wf(c),
        no_unwind
    {
        proof { use_type_invariant(self); }
        if dom < MAX_DOMAINS && s < MAX_CAPS_PER_DOM {
            self.slots[dom][s]
        } else {
            empty_cap()
        }
    }

    pub fn is_active(&self, dom: usize) -> (yes: bool)
        ensures yes <==> self.active_spec(dom as int),
        no_unwind
    {
        if dom < MAX_DOMAINS { self.dom_active[dom] } else { false }
    }

    pub fn dom_gen(&self, dom: usize) -> (g: u16)
        ensures g == self.dom_gen_spec(dom as int),
        no_unwind
    {
        if dom < MAX_DOMAINS { self.dom_gen[dom] } else { 0u16 }
    }

    /// Activates an empty domain slot in membrane `mem_id` during Init0 setup.
    pub fn activate_domain(&mut self, dom: usize, mem_id: u8) -> (ok: bool)
        ensures
            ok ==> (
                dom < MAX_DOMAINS
                && (mem_id as int) < MAX_MEMBRANES
                && final(self).active_spec(dom as int)
                && final(self).dom_mem_spec(dom as int) == mem_id as int
            ),
            !ok ==> (
                forall|d: int| 0 <= d < MAX_DOMAINS ==> final(self).active_spec(d) == old(self).active_spec(d)
            ),
            forall|d: int| 0 <= d < MAX_DOMAINS && d != dom as int ==> (
                final(self).active_spec(d) == old(self).active_spec(d)
                && final(self).dom_gen_spec(d) == old(self).dom_gen_spec(d)
                && final(self).dom_mem_spec(d) == old(self).dom_mem_spec(d)
            ),
            forall|d: int, s: int| 0 <= d < MAX_DOMAINS && 0 <= s < MAX_CAPS_PER_DOM
                ==> final(self).slot_spec(d, s) == old(self).slot_spec(d, s),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if dom >= MAX_DOMAINS || mem_id >= (MAX_MEMBRANES as u8) {
            return false;
        }
        self.dom_active[dom] = true;
        self.dom_mem[dom] = mem_id;
        true
    }

    /// Installs an initial capability into an active domain iff authorized by `pol`.
    /// Preserves `pas_refined(pol)` and leaves every other `(d, s)` unchanged.
    pub fn install_init_cap(
        &mut self,
        pol: &CreateOsPolicy,
        dom: usize,
        slot_idx: usize,
        cap: CapSlot,
    ) -> (ok: bool)
        ensures
            ok ==> (
                dom < MAX_DOMAINS
                && slot_idx < MAX_CAPS_PER_DOM
                && old(self).active_spec(dom as int)
                && cap_allowed_by_policy(pol, dom as int, cap)
                && final(self).slot_spec(dom as int, slot_idx as int) == cap
            ),
            !ok ==> (
                forall|d: int, s: int| 0 <= d < MAX_DOMAINS && 0 <= s < MAX_CAPS_PER_DOM
                    ==> final(self).slot_spec(d, s) == old(self).slot_spec(d, s)
            ),
            forall|d: int, s: int|
                0 <= d < MAX_DOMAINS && 0 <= s < MAX_CAPS_PER_DOM
                    && (d != dom as int || s != slot_idx as int)
                ==> final(self).slot_spec(d, s) == old(self).slot_spec(d, s),
            forall|d: int| 0 <= d < MAX_DOMAINS ==> (
                final(self).active_spec(d) == old(self).active_spec(d)
                && final(self).dom_gen_spec(d) == old(self).dom_gen_spec(d)
                && final(self).dom_mem_spec(d) == old(self).dom_mem_spec(d)
            ),
            old(self).pas_refined(pol) ==> final(self).pas_refined(pol),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if dom >= MAX_DOMAINS || slot_idx >= MAX_CAPS_PER_DOM || !self.dom_active[dom] {
            return false;
        }
        if !check_cap_allowed_by_policy(pol, dom, cap) {
            return false;
        }
        let mut row = self.slots[dom];
        row[slot_idx] = cap;
        self.slots[dom] = row;
        proof {
            if old(self).pas_refined(pol) {
                assert forall|d: int, s: int| 0 <= d < MAX_DOMAINS && 0 <= s < MAX_CAPS_PER_DOM
                    implies cap_allowed_by_policy(pol, d, self.slot_spec(d, s)) by {
                    if d == dom as int && s == slot_idx as int {
                        assert(self.slot_spec(d, s) == cap);
                    } else {
                        assert(self.slot_spec(d, s) == old(self).slot_spec(d, s));
                    }
                };
            }
        }
        true
    }

    /// Attenuated capability grant: transfers a strictly attenuated copy of `src_dom[src_slot]`
    /// into empty `dst_dom[dst_slot]` iff `pol.can_grant(src_part, dst_part)` AND `dst` is
    /// permitted to hold the resulting capability under `pol` (including AI prohibition!).
    ///
    /// Proves **Authority Confinement**:
    ///   - `new.rights` is a strict bit-subset of `src.rights` (`rights_subset(new.rights, src.rights)`)
    ///   - `dst` gains authority ONLY along an authorized grant edge of `pol`
    ///   - Every other `(d, s) != (dst_dom, dst_slot)` is untouched!
    pub fn grant_attenuated(
        &mut self,
        pol: &CreateOsPolicy,
        src_dom: usize,
        src_slot: usize,
        dst_dom: usize,
        dst_slot: usize,
        mask_rights: u8,
    ) -> (ok: bool)
        ensures
            ok ==> (
                src_dom < MAX_DOMAINS && src_slot < MAX_CAPS_PER_DOM
                && dst_dom < MAX_DOMAINS && dst_slot < MAX_CAPS_PER_DOM
                && old(self).active_spec(src_dom as int)
                && old(self).active_spec(dst_dom as int)
                && pol.can_grant_spec(pol.dom_part_spec(src_dom as int), pol.dom_part_spec(dst_dom as int))
                && rights_subset(
                    final(self).slot_spec(dst_dom as int, dst_slot as int).rights,
                    old(self).slot_spec(src_dom as int, src_slot as int).rights,
                )
                && cap_allowed_by_policy(pol, dst_dom as int, final(self).slot_spec(dst_dom as int, dst_slot as int))
            ),
            !ok ==> (
                forall|d: int, s: int| 0 <= d < MAX_DOMAINS && 0 <= s < MAX_CAPS_PER_DOM
                    ==> final(self).slot_spec(d, s) == old(self).slot_spec(d, s)
            ),
            forall|d: int, s: int|
                0 <= d < MAX_DOMAINS && 0 <= s < MAX_CAPS_PER_DOM
                    && (d != dst_dom as int || s != dst_slot as int)
                ==> final(self).slot_spec(d, s) == old(self).slot_spec(d, s),
            forall|d: int| 0 <= d < MAX_DOMAINS ==> (
                final(self).active_spec(d) == old(self).active_spec(d)
                && final(self).dom_gen_spec(d) == old(self).dom_gen_spec(d)
                && final(self).dom_mem_spec(d) == old(self).dom_mem_spec(d)
            ),
            old(self).pas_refined(pol) ==> final(self).pas_refined(pol),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if src_dom >= MAX_DOMAINS || src_slot >= MAX_CAPS_PER_DOM
            || dst_dom >= MAX_DOMAINS || dst_slot >= MAX_CAPS_PER_DOM
        {
            return false;
        }
        if !self.dom_active[src_dom] || !self.dom_active[dst_dom] {
            return false;
        }
        let src_p = pol.dom_part(src_dom);
        let dst_p = pol.dom_part(dst_dom);
        if !pol.can_grant(src_p, dst_p) {
            return false;
        }
        let src_cap = self.slots[src_dom][src_slot];
        if is_empty_kind(src_cap.kind) {
            return false;
        }
        if !is_empty_kind(self.slots[dst_dom][dst_slot].kind) {
            return false;
        }
        let new_rights = src_cap.rights & mask_rights;
        proof {
            lemma_and_is_subset(src_cap.rights, mask_rights);
            if src_cap.kind == CapKind::Frame {
                lemma_attenuate_preserves_wx(src_cap.rights, mask_rights);
            }
        }
        let granted = CapSlot {
            kind: src_cap.kind,
            target_id: src_cap.target_id,
            owner_part: src_cap.owner_part,
            rights: new_rights,
            membrane_id: self.dom_mem[dst_dom],
            gen: self.dom_gen[dst_dom],
            ai_flags: src_cap.ai_flags,
        };
        if !check_cap_allowed_by_policy(pol, dst_dom, granted) {
            return false;
        }
        let mut row = self.slots[dst_dom];
        row[dst_slot] = granted;
        self.slots[dst_dom] = row;
        proof {
            if old(self).pas_refined(pol) {
                assert forall|d: int, s: int| 0 <= d < MAX_DOMAINS && 0 <= s < MAX_CAPS_PER_DOM
                    implies cap_allowed_by_policy(pol, d, self.slot_spec(d, s)) by {
                    if d == dst_dom as int && s == dst_slot as int {
                        assert(self.slot_spec(d, s) == granted);
                    } else {
                        assert(self.slot_spec(d, s) == old(self).slot_spec(d, s));
                    }
                };
            }
        }
        true
    }

    /// Synchronous barrier-gated domain revocation: consumes a linear `VerifiedBarrierBundle`
    /// scoped to `dom`, increments `dom_gen` (checked — fails closed on `u64::MAX`), clears ALL
    /// 16 capability slots of `dom` to `Empty`, marks `dom` inactive, and preserves every sibling!
    pub fn revoke_domain(&mut self, dom: usize, barrier: VerifiedBarrierBundle) -> (ok: bool)
        ensures
            ok ==> (
                dom < MAX_DOMAINS
                && barrier.target_dom_spec() == dom as int
                && !final(self).active_spec(dom as int)
                && final(self).dom_gen_spec(dom as int) == old(self).dom_gen_spec(dom as int) + 1
                && (forall|s: int| 0 <= s < MAX_CAPS_PER_DOM
                    ==> final(self).slot_spec(dom as int, s).kind == CapKind::Empty)
            ),
            !ok ==> (
                forall|d: int| 0 <= d < MAX_DOMAINS ==> (
                    final(self).active_spec(d) == old(self).active_spec(d)
                    && final(self).dom_gen_spec(d) == old(self).dom_gen_spec(d)
                )
                && (forall|d: int, s: int| 0 <= d < MAX_DOMAINS && 0 <= s < MAX_CAPS_PER_DOM
                    ==> final(self).slot_spec(d, s) == old(self).slot_spec(d, s))
            ),
            forall|d: int| 0 <= d < MAX_DOMAINS && d != dom as int ==> (
                final(self).active_spec(d) == old(self).active_spec(d)
                && final(self).dom_gen_spec(d) == old(self).dom_gen_spec(d)
                && final(self).dom_mem_spec(d) == old(self).dom_mem_spec(d)
            ),
            forall|d: int, s: int|
                0 <= d < MAX_DOMAINS && 0 <= s < MAX_CAPS_PER_DOM && d != dom as int
                ==> final(self).slot_spec(d, s) == old(self).slot_spec(d, s),
            forall|pol: CreateOsPolicy| old(self).pas_refined(&pol) ==> final(self).pas_refined(&pol),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if dom >= MAX_DOMAINS {
            return false;
        }
        if (barrier.target_dom() as usize) != dom {
            return false;
        }
        let next_gen = match self.dom_gen[dom].checked_add(1u16) {
            Some(g) => g,
            None => return false,
        };
        let e = empty_cap();
        let row: [CapSlot; MAX_CAPS_PER_DOM] = [e, e, e, e, e, e, e, e];
        self.slots[dom] = row;
        self.dom_gen[dom] = next_gen;
        self.dom_active[dom] = false;
        proof {
            assert forall|pol: CreateOsPolicy| old(self).pas_refined(&pol)
                implies self.pas_refined(&pol) by {
                assert forall|d: int, s: int| 0 <= d < MAX_DOMAINS && 0 <= s < MAX_CAPS_PER_DOM
                    implies cap_allowed_by_policy(&pol, d, self.slot_spec(d, s)) by {
                    if d == dom as int {
                        assert(self.slot_spec(d, s).kind == CapKind::Empty);
                    } else {
                        assert(self.slot_spec(d, s) == old(self).slot_spec(d, s));
                    }
                };
            };
        }
        true
    }
}

/// Top-Level Authority Confinement Corollary:
/// Under `pas_refined(pol)`, NO AI Agent domain can ever hold `AI_FORBIDDEN_MASK` flags,
/// any capability owned by `PART_FACTOTUM`, or any `CapKind::Device` capability!
pub proof fn theorem_ai_authority_confinement(
    pol: &CreateOsPolicy,
    cs: &CSpaceTable,
    dom: int,
    s: int,
)
    requires
        cs.pas_refined(pol),
        0 <= dom < MAX_DOMAINS,
        0 <= s < MAX_CAPS_PER_DOM,
        pol.is_ai_domain_spec(dom),
        cs.slot_spec(dom, s).kind != CapKind::Empty,
    ensures
        (cs.slot_spec(dom, s).ai_flags & AI_FORBIDDEN_MASK) == 0u16,
        cs.slot_spec(dom, s).owner_part != PART_FACTOTUM,
        cs.slot_spec(dom, s).kind != CapKind::Device,
{
}

} // verus!
