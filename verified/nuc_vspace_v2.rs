//! CreateOS Microkernel v2 (Phase 1) — Architecture-Independent Virtual Address Space (`VSpaceTable`),
//! Universal `W^X`, Zero-Copy Surface Flip & Spatial Isolation Over `PAS`.
//!
//! Layer A (100% CPU-independent): proves `W^X` and cross-partition spatial isolation purely over
//! abstract page indices and `CreateOsPolicy`; x86-64 (`cap_pt`/`ptable`) independently discharges `H1`.
//!
//! Zero `unsafe`, zero `std`, zero floats, zero SIMD, zero `assume`/`admit`/`external_body`.
//! Gate 8 compliant: ZERO `requires` on any `pub` exec `fn`; ZERO `pub` fields on `type_invariant` structs.
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

extern crate nuc_policy_v2;
extern crate nuc_cspace_v2;

use vstd::prelude::*;
use nuc_policy_v2::{
    CreateOsPolicy,
    MAX_DOMAINS, MAX_PARTITIONS, PART_FACTOTUM,
    RIGHT_EXEC, RIGHT_READ, RIGHT_WRITE,
};
use nuc_cspace_v2::{
    CSpaceTable, CapKind, MAX_CAPS_PER_DOM, is_frame_kind, rights_subset,
};

verus! {

pub const MAX_MAPPINGS_PER_DOM: usize = 8;

/// Abstract canonical user-space virtual page range (`0x0000_0100_0000_0000 .. 0x0000_0100_0800_0000`,
/// matching x86-64 `PML4[2]` user canonical VA base `0x100_0000_0000` >> 12 = `0x1000_0000`).
pub const USER_VA_MIN_PAGE: u32 = 0x1000_0000u32;
pub const USER_VA_MAX_PAGE: u32 = 0x1000_8000u32;

/// Compact 8-byte virtual mapping (`rights == 0` encodes unmapped/empty slot!).
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VMapping {
    pub va_page: u32,
    pub frame_id: u16,
    pub owner_part: u8,
    pub rights: u8,
}

pub open spec fn empty_mapping_spec() -> VMapping {
    VMapping {
        va_page: 0u32,
        frame_id: 0u16,
        owner_part: 0u8,
        rights: 0u8,
    }
}

pub fn empty_mapping() -> (m: VMapping)
    ensures m == empty_mapping_spec(),
    no_unwind
{
    VMapping {
        va_page: 0u32,
        frame_id: 0u16,
        owner_part: 0u8,
        rights: 0u8,
    }
}

pub open spec fn mapping_is_valid(m: VMapping) -> bool {
    m.rights != 0u8
}

pub open spec fn mapping_wf(m: VMapping) -> bool {
    if !mapping_is_valid(m) {
        true
    } else {
        USER_VA_MIN_PAGE <= m.va_page && m.va_page < USER_VA_MAX_PAGE
            && (m.owner_part as int) < MAX_PARTITIONS
            && !((m.rights & RIGHT_WRITE) != 0u8 && (m.rights & RIGHT_EXEC) != 0u8)
            && ((m.rights & (RIGHT_READ | RIGHT_WRITE | RIGHT_EXEC)) != 0u8)
    }
}

pub open spec fn mapping_allowed_by_policy(pol: &CreateOsPolicy, dom: int, m: VMapping) -> bool {
    if !mapping_is_valid(m) {
        true
    } else {
        let dp = pol.dom_part_spec(dom);
        let op = m.owner_part as int;
        mapping_wf(m)
            && ((m.rights & RIGHT_READ) != 0u8 ==> pol.can_read_spec(dp, op))
            && ((m.rights & RIGHT_EXEC) != 0u8 ==> pol.can_read_spec(dp, op))
            && ((m.rights & RIGHT_WRITE) != 0u8 ==> pol.can_write_spec(dp, op))
            && (pol.is_ai_domain_spec(dom) ==> m.owner_part != PART_FACTOTUM)
    }
}

pub struct VSpaceTable {
    maps: [[VMapping; MAX_MAPPINGS_PER_DOM]; MAX_DOMAINS],
}

impl VSpaceTable {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& (forall|d: int, m: int|
            0 <= d < MAX_DOMAINS && 0 <= m < MAX_MAPPINGS_PER_DOM
            ==> mapping_wf(self.maps[d][m]))
        &&& (forall|d: int, m1: int, m2: int|
            0 <= d < MAX_DOMAINS && 0 <= m1 < MAX_MAPPINGS_PER_DOM && 0 <= m2 < MAX_MAPPINGS_PER_DOM
                && m1 != m2 && mapping_is_valid(self.maps[d][m1]) && mapping_is_valid(self.maps[d][m2])
            ==> self.maps[d][m1].va_page != self.maps[d][m2].va_page)
    }

    pub closed spec fn mapping_spec(&self, dom: int, slot: int) -> VMapping {
        if 0 <= dom < MAX_DOMAINS && 0 <= slot < MAX_MAPPINGS_PER_DOM {
            self.maps[dom][slot]
        } else {
            empty_mapping_spec()
        }
    }

    pub open spec fn vspace_refined(&self, pol: &CreateOsPolicy) -> bool {
        forall|d: int, m: int|
            0 <= d < MAX_DOMAINS && 0 <= m < MAX_MAPPINGS_PER_DOM
            ==> mapping_allowed_by_policy(pol, d, self.mapping_spec(d, m))
    }

    pub fn new_empty() -> (vs: Self)
        ensures
            forall|d: int, m: int| 0 <= d < MAX_DOMAINS && 0 <= m < MAX_MAPPINGS_PER_DOM
                ==> vs.mapping_spec(d, m) == empty_mapping_spec(),
            forall|pol: CreateOsPolicy| vs.vspace_refined(&pol),
    {
        let e = empty_mapping();
        let row: [VMapping; MAX_MAPPINGS_PER_DOM] = [e; MAX_MAPPINGS_PER_DOM];
        VSpaceTable {
            maps: [row; MAX_DOMAINS],
        }
    }

    pub fn get_mapping(&self, dom: usize, slot: usize) -> (m: VMapping)
        ensures
            m == self.mapping_spec(dom as int, slot as int),
            mapping_wf(m),
        no_unwind
    {
        proof { use_type_invariant(self); }
        if dom < MAX_DOMAINS && slot < MAX_MAPPINGS_PER_DOM {
            self.maps[dom][slot]
        } else {
            empty_mapping()
        }
    }

    /// Maps an authorized `CapKind::Frame` capability into `dom`'s `map_slot` at `va_page`.
    /// Enforces `W^X`, canonical user VA bounds, non-duplicate VA, capability-right subsetting,
    /// and `PAS` policy admissibility. Leaves all other domains & slots unchanged.
    pub fn map_from_cap(
        &mut self,
        pol: &CreateOsPolicy,
        cs: &CSpaceTable,
        dom: usize,
        cap_slot: usize,
        map_slot: usize,
        va_page: u32,
        req_rights: u8,
    ) -> (ok: bool)
        ensures
            ok ==> (
                dom < MAX_DOMAINS && cap_slot < MAX_CAPS_PER_DOM && map_slot < MAX_MAPPINGS_PER_DOM
                && mapping_is_valid(final(self).mapping_spec(dom as int, map_slot as int))
                && final(self).mapping_spec(dom as int, map_slot as int).va_page == va_page
                && final(self).mapping_spec(dom as int, map_slot as int).rights == req_rights
                && mapping_allowed_by_policy(pol, dom as int, final(self).mapping_spec(dom as int, map_slot as int))
            ),
            !ok ==> (
                forall|d: int, m: int| 0 <= d < MAX_DOMAINS && 0 <= m < MAX_MAPPINGS_PER_DOM
                    ==> final(self).mapping_spec(d, m) == old(self).mapping_spec(d, m)
            ),
            forall|d: int, m: int|
                0 <= d < MAX_DOMAINS && 0 <= m < MAX_MAPPINGS_PER_DOM
                    && (d != dom as int || m != map_slot as int)
                ==> final(self).mapping_spec(d, m) == old(self).mapping_spec(d, m),
            old(self).vspace_refined(pol) ==> final(self).vspace_refined(pol),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if dom >= MAX_DOMAINS || cap_slot >= MAX_CAPS_PER_DOM || map_slot >= MAX_MAPPINGS_PER_DOM {
            return false;
        }
        if !cs.is_active(dom) {
            return false;
        }
        if va_page < USER_VA_MIN_PAGE || va_page >= USER_VA_MAX_PAGE {
            return false;
        }
        if (req_rights & RIGHT_WRITE) != 0u8 && (req_rights & RIGHT_EXEC) != 0u8 {
            return false;
        }
        if req_rights == 0u8 || (req_rights & (RIGHT_READ | RIGHT_WRITE | RIGHT_EXEC)) == 0u8 {
            return false;
        }
        let cap = cs.get_slot(dom, cap_slot);
        if !is_frame_kind(cap.kind) {
            return false;
        }
        if (req_rights & cap.rights) != req_rights {
            return false;
        }
        if cap.owner_part >= (MAX_PARTITIONS as u8) {
            return false;
        }
        let dp = pol.dom_part(dom);
        let op = cap.owner_part;
        if (req_rights & RIGHT_READ) != 0u8 && !pol.can_read(dp, op) {
            return false;
        }
        if (req_rights & RIGHT_EXEC) != 0u8 && !pol.can_read(dp, op) {
            return false;
        }
        if (req_rights & RIGHT_WRITE) != 0u8 && !pol.can_write(dp, op) {
            return false;
        }
        if pol.is_ai_domain(dom) && op == PART_FACTOTUM {
            return false;
        }
        // Reject duplicate VA in any other valid slot of this domain.
        let mut k: usize = 0;
        while k < MAX_MAPPINGS_PER_DOM
            invariant
                0 <= k <= MAX_MAPPINGS_PER_DOM,
                dom < MAX_DOMAINS,
                map_slot < MAX_MAPPINGS_PER_DOM,
                forall|j: int| 0 <= j < k && j != map_slot as int && mapping_is_valid(self.maps[dom as int][j])
                    ==> self.maps[dom as int][j].va_page != va_page,
            decreases MAX_MAPPINGS_PER_DOM - k,
        {
            if k != map_slot && self.maps[dom][k].rights != 0u8 && self.maps[dom][k].va_page == va_page {
                return false;
            }
            k = k + 1;
        }

        let new_m = VMapping {
            va_page,
            frame_id: cap.target_id,
            owner_part: op,
            rights: req_rights,
        };
        let mut row = self.maps[dom];
        row[map_slot] = new_m;
        self.maps[dom] = row;
        proof {
            if old(self).vspace_refined(pol) {
                assert forall|d: int, m: int| 0 <= d < MAX_DOMAINS && 0 <= m < MAX_MAPPINGS_PER_DOM
                    implies mapping_allowed_by_policy(pol, d, self.mapping_spec(d, m)) by {
                    if d == dom as int && m == map_slot as int {
                        assert(self.mapping_spec(d, m) == new_m);
                    } else {
                        assert(self.mapping_spec(d, m) == old(self).mapping_spec(d, m));
                    }
                };
            }
        }
        true
    }

    /// Unmaps one slot in `dom`. Leaves all other `(d, m)` unchanged.
    pub fn unmap_slot(&mut self, dom: usize, map_slot: usize) -> (ok: bool)
        ensures
            ok ==> (
                dom < MAX_DOMAINS && map_slot < MAX_MAPPINGS_PER_DOM
                && !mapping_is_valid(final(self).mapping_spec(dom as int, map_slot as int))
            ),
            forall|d: int, m: int|
                0 <= d < MAX_DOMAINS && 0 <= m < MAX_MAPPINGS_PER_DOM
                    && (d != dom as int || m != map_slot as int)
                ==> final(self).mapping_spec(d, m) == old(self).mapping_spec(d, m),
            forall|pol: CreateOsPolicy| old(self).vspace_refined(&pol) ==> final(self).vspace_refined(&pol),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if dom >= MAX_DOMAINS || map_slot >= MAX_MAPPINGS_PER_DOM {
            return false;
        }
        let mut row = self.maps[dom];
        row[map_slot] = empty_mapping();
        self.maps[dom] = row;
        proof {
            assert forall|pol: CreateOsPolicy| old(self).vspace_refined(&pol)
                implies self.vspace_refined(&pol) by {
                assert forall|d: int, m: int| 0 <= d < MAX_DOMAINS && 0 <= m < MAX_MAPPINGS_PER_DOM
                    implies mapping_allowed_by_policy(&pol, d, self.mapping_spec(d, m)) by {
                    if d == dom as int && m == map_slot as int {
                        assert(!mapping_is_valid(self.mapping_spec(d, m)));
                    } else {
                        assert(self.mapping_spec(d, m) == old(self).mapping_spec(d, m));
                    }
                };
            };
        }
        true
    }

    /// Synchronously clears 100% of `dom`'s user mappings (called during `revoke_domain`).
    pub fn unmap_all_domain(&mut self, dom: usize)
        ensures
            dom < MAX_DOMAINS ==> (
                forall|m: int| 0 <= m < MAX_MAPPINGS_PER_DOM
                    ==> !mapping_is_valid(final(self).mapping_spec(dom as int, m))
            ),
            forall|d: int, m: int|
                0 <= d < MAX_DOMAINS && 0 <= m < MAX_MAPPINGS_PER_DOM && d != dom as int
                ==> final(self).mapping_spec(d, m) == old(self).mapping_spec(d, m),
            forall|pol: CreateOsPolicy| old(self).vspace_refined(&pol) ==> final(self).vspace_refined(&pol),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if dom < MAX_DOMAINS {
            let e = empty_mapping();
            let row: [VMapping; MAX_MAPPINGS_PER_DOM] = [e, e, e, e, e, e, e, e];
            self.maps[dom] = row;
            proof {
                assert forall|pol: CreateOsPolicy| old(self).vspace_refined(&pol)
                    implies self.vspace_refined(&pol) by {
                    assert forall|d: int, m: int| 0 <= d < MAX_DOMAINS && 0 <= m < MAX_MAPPINGS_PER_DOM
                        implies mapping_allowed_by_policy(&pol, d, self.mapping_spec(d, m)) by {
                        if d == dom as int {
                            assert(!mapping_is_valid(self.mapping_spec(d, m)));
                        } else {
                            assert(self.mapping_spec(d, m) == old(self).mapping_spec(d, m));
                        }
                    };
                };
            }
        }
    }

    /// Zero-copy `SYS_SURFACE_COMMIT` flip: strips `RIGHT_WRITE` from `src_dom[src_slot]`
    /// and exposes the exact same frame strictly `RIGHT_READ` (`U_RO`) in `dst_dom[dst_slot]`
    /// iff `pol.can_read(dst_part, owner_part)` AND `dst` is not an AI domain!
    pub fn flip_surface_ro(
        &mut self,
        pol: &CreateOsPolicy,
        src_dom: usize,
        src_slot: usize,
        dst_dom: usize,
        dst_slot: usize,
        dst_va_page: u32,
    ) -> (ok: bool)
        ensures
            ok ==> (
                src_dom < MAX_DOMAINS && src_slot < MAX_MAPPINGS_PER_DOM
                && dst_dom < MAX_DOMAINS && dst_slot < MAX_MAPPINGS_PER_DOM
                && src_dom != dst_dom
                && !pol.is_ai_domain_spec(dst_dom as int)
                && final(self).mapping_spec(src_dom as int, src_slot as int).rights == RIGHT_READ
                && mapping_is_valid(final(self).mapping_spec(dst_dom as int, dst_slot as int))
                && final(self).mapping_spec(dst_dom as int, dst_slot as int).rights == RIGHT_READ
                && final(self).mapping_spec(dst_dom as int, dst_slot as int).frame_id
                    == old(self).mapping_spec(src_dom as int, src_slot as int).frame_id
            ),
            !ok ==> (
                forall|d: int, m: int| 0 <= d < MAX_DOMAINS && 0 <= m < MAX_MAPPINGS_PER_DOM
                    ==> final(self).mapping_spec(d, m) == old(self).mapping_spec(d, m)
            ),
            forall|d: int, m: int|
                0 <= d < MAX_DOMAINS && 0 <= m < MAX_MAPPINGS_PER_DOM
                    && (d != src_dom as int || m != src_slot as int)
                    && (d != dst_dom as int || m != dst_slot as int)
                ==> final(self).mapping_spec(d, m) == old(self).mapping_spec(d, m),
            old(self).vspace_refined(pol) ==> final(self).vspace_refined(pol),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if src_dom >= MAX_DOMAINS || src_slot >= MAX_MAPPINGS_PER_DOM
            || dst_dom >= MAX_DOMAINS || dst_slot >= MAX_MAPPINGS_PER_DOM
            || src_dom == dst_dom
        {
            return false;
        }
        // AI Clerk domains NEVER receive pixel-surface mappings (hardware zero-pixel-read!).
        if pol.is_ai_domain(dst_dom) {
            return false;
        }
        if dst_va_page < USER_VA_MIN_PAGE || dst_va_page >= USER_VA_MAX_PAGE {
            return false;
        }
        let src_m = self.maps[src_dom][src_slot];
        if src_m.rights == 0u8 {
            return false;
        }
        let src_p = pol.dom_part(src_dom);
        let dst_p = pol.dom_part(dst_dom);
        let op = src_m.owner_part;
        if !pol.can_read(src_p, op) || !pol.can_read(dst_p, op) {
            return false;
        }
        if pol.is_ai_domain(src_dom) && op == PART_FACTOTUM {
            return false;
        }
        // Reject duplicate VA in destination domain.
        let mut k: usize = 0;
        while k < MAX_MAPPINGS_PER_DOM
            invariant
                0 <= k <= MAX_MAPPINGS_PER_DOM,
                dst_dom < MAX_DOMAINS,
                dst_slot < MAX_MAPPINGS_PER_DOM,
                forall|j: int| 0 <= j < k && j != dst_slot as int && mapping_is_valid(self.maps[dst_dom as int][j])
                    ==> self.maps[dst_dom as int][j].va_page != dst_va_page,
            decreases MAX_MAPPINGS_PER_DOM - k,
        {
            if k != dst_slot && self.maps[dst_dom][k].rights != 0u8 && self.maps[dst_dom][k].va_page == dst_va_page {
                return false;
            }
            k = k + 1;
        }

        let src_ro = VMapping {
            va_page: src_m.va_page,
            frame_id: src_m.frame_id,
            owner_part: op,
            rights: RIGHT_READ,
        };
        let dst_ro = VMapping {
            va_page: dst_va_page,
            frame_id: src_m.frame_id,
            owner_part: op,
            rights: RIGHT_READ,
        };
        proof {
            let rr: u8 = RIGHT_READ;
            let rw: u8 = RIGHT_WRITE;
            let rx: u8 = RIGHT_EXEC;
            assert(rr != 0u8 && (rr & rw) == 0u8 && (rr & rx) == 0u8 && (rr & (rr | rw | rx)) != 0u8) by (bit_vector)
                requires rr == (1u8 << 0u8) && rw == (1u8 << 1u8) && rx == (1u8 << 2u8);
            assert(mapping_is_valid(src_ro) && mapping_is_valid(dst_ro));
            assert(mapping_wf(src_ro));
            assert(mapping_wf(dst_ro));
        }
        let mut srow = self.maps[src_dom];
        srow[src_slot] = src_ro;
        self.maps[src_dom] = srow;

        let mut drow = self.maps[dst_dom];
        drow[dst_slot] = dst_ro;
        self.maps[dst_dom] = drow;
        proof {
            if old(self).vspace_refined(pol) {
                assert forall|d: int, m: int| 0 <= d < MAX_DOMAINS && 0 <= m < MAX_MAPPINGS_PER_DOM
                    implies mapping_allowed_by_policy(pol, d, self.mapping_spec(d, m)) by {
                    if d == src_dom as int && m == src_slot as int {
                        assert(self.mapping_spec(d, m) == src_ro);
                    } else if d == dst_dom as int && m == dst_slot as int {
                        assert(self.mapping_spec(d, m) == dst_ro);
                    } else {
                        assert(self.mapping_spec(d, m) == old(self).mapping_spec(d, m));
                    }
                };
            }
        }
        true
    }
}

/// Top-Level Universal `W^X` Theorem: NO valid user mapping in ANY domain can ever be both
/// writable and executable.
pub proof fn theorem_wx_universal(tracked vs: &VSpaceTable, dom: int, slot: int)
    requires
        0 <= dom < MAX_DOMAINS,
        0 <= slot < MAX_MAPPINGS_PER_DOM,
        mapping_is_valid(vs.mapping_spec(dom, slot)),
    ensures
        !((vs.mapping_spec(dom, slot).rights & RIGHT_WRITE) != 0u8
            && (vs.mapping_spec(dom, slot).rights & RIGHT_EXEC) != 0u8),
{
    use_type_invariant(vs);
}

/// Top-Level Architecture-Independent Spatial Isolation Theorem:
/// If `d1` maps frame `owner_part = p` writable and `d2` maps any frame of `owner_part = p`
/// readable/executable, then `PAS` MUST allow information flow `part(d1) ~> part(d2)`.
/// Contrapositively: if `part(d1) !~> part(d2)` (e.g., `PART_FACTOTUM !~> PART_STUDIO` or
/// `PART_FACTOTUM !~> PART_AI_CLERK`), `d2` CANNOT read any frame writable by `d1`!
pub proof fn theorem_spatial_isolation(
    tracked pol: &CreateOsPolicy,
    vs: &VSpaceTable,
    d1: int,
    m1: int,
    d2: int,
    m2: int,
)
    requires
        vs.vspace_refined(pol),
        0 <= d1 < MAX_DOMAINS && 0 <= m1 < MAX_MAPPINGS_PER_DOM,
        0 <= d2 < MAX_DOMAINS && 0 <= m2 < MAX_MAPPINGS_PER_DOM,
        mapping_is_valid(vs.mapping_spec(d1, m1)) && mapping_is_valid(vs.mapping_spec(d2, m2)),
        vs.mapping_spec(d1, m1).owner_part == vs.mapping_spec(d2, m2).owner_part,
        (vs.mapping_spec(d1, m1).rights & RIGHT_WRITE) != 0u8,
        ((vs.mapping_spec(d2, m2).rights & RIGHT_READ) != 0u8
            || (vs.mapping_spec(d2, m2).rights & RIGHT_EXEC) != 0u8),
    ensures
        pol.flows_spec(pol.dom_part_spec(d1), pol.dom_part_spec(d2)),
{
    pol.lemma_policy_axioms();
    let p1 = pol.dom_part_spec(d1);
    let p2 = pol.dom_part_spec(d2);
    let op = vs.mapping_spec(d1, m1).owner_part as int;
    assert(0 <= p1 < MAX_PARTITIONS && 0 <= p2 < MAX_PARTITIONS && 0 <= op < MAX_PARTITIONS);
    assert(pol.can_write_spec(p1, op));
    assert(pol.can_read_spec(p2, op));
    assert(pol.flows_spec(p1, op));
    assert(pol.flows_spec(op, p2));
}

} // verus!
