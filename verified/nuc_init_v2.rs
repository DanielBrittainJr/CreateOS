//! CreateOS Microkernel v2 (Phase 1) — Architecture-Independent `capDL`-Lite Static `Init0`
//! Manifest Verifier (`I(S_0, P)` Base Case).
//!
//! Zero Ring-0 dynamic ELF parsing: validates build-packed `<= 4`-segment (`RX`/`RO`/`RW`/`Stack`)
//! static domain manifests and initial capability lists, establishing `I(S_0, P)` (`pas_refined`,
//! `vspace_refined`, `ipc_refined`, universal `W^X`, budget feasibility, AI confinement) at boot!
//!
//! Zero `unsafe`, zero `std`, zero floats, zero SIMD, zero `assume`/`admit`/`external_body`.
//! Gate 8 compliant: ZERO `requires` on any `pub` exec `fn`; ZERO `pub` fields on `type_invariant` structs.
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

extern crate nuc_policy_v2;
extern crate nuc_cspace_v2;
extern crate nuc_vspace_v2;
extern crate nuc_ipc_sched_v2;

use vstd::prelude::*;
use nuc_policy_v2::{
    CreateOsPolicy, MAX_DOMAINS, MAX_MEMBRANES, RIGHT_EXEC, RIGHT_READ, RIGHT_WRITE,
};
use nuc_cspace_v2::{
    CSpaceTable, CapKind, CapSlot, empty_cap,
};
use nuc_vspace_v2::{
    VSpaceTable,
};
use nuc_ipc_sched_v2::{
    SchedState,
};

verus! {

pub const MAX_INIT_SEGS: usize = 4; // RX, RO, RW, Stack
pub const MAX_INIT_EXTRA_CAPS: usize = 4;

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct InitSegment {
    pub valid: bool,
    pub va_page: u32,
    pub frame_id: u16,
    pub rights: u8,
}

pub fn empty_init_seg() -> (s: InitSegment) {
    InitSegment {
        valid: false,
        va_page: 0u32,
        frame_id: 0u16,
        rights: 0u8,
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct InitDomainManifest {
    pub active: bool,
    pub mem_id: u8,
    pub budget: u32,
    pub segs: [InitSegment; MAX_INIT_SEGS],
    pub extra_caps: [CapSlot; MAX_INIT_EXTRA_CAPS],
}

pub fn empty_init_manifest() -> (m: InitDomainManifest) {
    let seg = empty_init_seg();
    let cap = empty_cap();
    InitDomainManifest {
        active: false,
        mem_id: 0u8,
        budget: 0u32,
        segs: [seg; MAX_INIT_SEGS],
        extra_caps: [cap; MAX_INIT_EXTRA_CAPS],
    }
}

/// Verified initial system bundle establishing `I(S_0, P)` at boot.
pub struct InitNucleus {
    policy: CreateOsPolicy,
    cspace: CSpaceTable,
    vspace: VSpaceTable,
    sched: SchedState,
}

impl InitNucleus {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.cspace.pas_refined(&self.policy)
        &&& self.vspace.vspace_refined(&self.policy)
        &&& self.sched.ipc_refined(&self.policy)
    }

    pub closed spec fn policy_spec(&self) -> CreateOsPolicy { self.policy }
    pub closed spec fn cspace_spec(&self) -> CSpaceTable { self.cspace }
    pub closed spec fn vspace_spec(&self) -> VSpaceTable { self.vspace }
    pub closed spec fn sched_spec(&self) -> SchedState { self.sched }

    pub fn into_parts(self) -> (parts: (CreateOsPolicy, CSpaceTable, VSpaceTable, SchedState))
        ensures
            parts.0 == self.policy_spec(),
            parts.1 == self.cspace_spec(),
            parts.2 == self.vspace_spec(),
            parts.3 == self.sched_spec(),
            parts.1.pas_refined(&parts.0),
            parts.2.vspace_refined(&parts.0),
            parts.3.ipc_refined(&parts.0),
    {
        proof { use_type_invariant(&self); }
        (self.policy, self.cspace, self.vspace, self.sched)
    }
}

/// Installs one static domain manifest (`<= 4` flat `W^X` segments + `<= 4` extra caps)
/// directly into `(cspace, vspace)` in place (zero large stack frames!).
pub fn install_one_domain_manifest(
    pol: &CreateOsPolicy,
    cspace: &mut CSpaceTable,
    vspace: &mut VSpaceTable,
    d: usize,
    m: &InitDomainManifest,
) -> (ok: bool)
    ensures
        old(cspace).pas_refined(pol) ==> final(cspace).pas_refined(pol),
        old(vspace).vspace_refined(pol) ==> final(vspace).vspace_refined(pol),
    no_unwind
{
    if d >= MAX_DOMAINS {
        return false;
    }
    if !m.active {
        return true;
    }
    if m.mem_id >= (MAX_MEMBRANES as u8) {
        return false;
    }
    if !cspace.activate_domain(d, m.mem_id) {
        return false;
    }
    let dp = pol.dom_part(d);
    let mut s: usize = 0;
    while s < MAX_INIT_SEGS
        invariant
            0 <= d < MAX_DOMAINS,
            0 <= s <= MAX_INIT_SEGS,
            old(cspace).pas_refined(pol) ==> cspace.pas_refined(pol),
            old(vspace).vspace_refined(pol) ==> vspace.vspace_refined(pol),
        decreases MAX_INIT_SEGS - s,
    {
        let seg = m.segs[s];
        if seg.valid {
            if (seg.rights & RIGHT_WRITE) != 0u8 && (seg.rights & RIGHT_EXEC) != 0u8 {
                return false;
            }
            let frame_cap = CapSlot {
                kind: CapKind::Frame,
                target_id: seg.frame_id,
                owner_part: dp,
                rights: seg.rights,
                membrane_id: m.mem_id,
                gen: cspace.dom_gen(d),
                ai_flags: 0u16,
            };
            if !cspace.install_init_cap(pol, d, s, frame_cap) {
                return false;
            }
            if !vspace.map_from_cap(pol, cspace, d, s, s, seg.va_page, seg.rights) {
                return false;
            }
        }
        s = s + 1;
    }
    let mut e: usize = 0;
    while e < MAX_INIT_EXTRA_CAPS
        invariant
            0 <= d < MAX_DOMAINS,
            0 <= e <= MAX_INIT_EXTRA_CAPS,
            old(cspace).pas_refined(pol) ==> cspace.pas_refined(pol),
            old(vspace).vspace_refined(pol) ==> vspace.vspace_refined(pol),
        decreases MAX_INIT_EXTRA_CAPS - e,
    {
        let cap = m.extra_caps[e];
        if !cspace.install_init_cap(pol, d, MAX_INIT_SEGS + e, cap) {
            return false;
        }
        e = e + 1;
    }
    true
}

/// Base-case `Init0` builder: verifies all `16` static manifests against `pol` and `frame_budget`,
/// installs all initial Frame/Endpoint/Surface capabilities into `CSpaceTable`, maps all `<= 4`
/// `W^X` flat segments into `VSpaceTable`, verifies `sum(budgets) <= frame_budget`, and returns
/// `Some(InitNucleus)` proving `I(S_0, P)`! Fails closed (`None`) on ANY invalid segment or cap.
pub fn build_initial_nucleus(
    pol: CreateOsPolicy,
    frame_budget: u32,
    manifests: &[InitDomainManifest; MAX_DOMAINS],
) -> (res: Option<InitNucleus>)
    ensures
        res.is_some() ==> (
            res.unwrap().policy_spec() == pol
            && res.unwrap().cspace_spec().pas_refined(&pol)
            && res.unwrap().vspace_spec().vspace_refined(&pol)
            && res.unwrap().sched_spec().ipc_refined(&pol)
        ),
{
    let mut budgets: [u32; MAX_DOMAINS] = [0u32; MAX_DOMAINS];
    let mut i: usize = 0;
    while i < MAX_DOMAINS
        invariant 0 <= i <= MAX_DOMAINS,
        decreases MAX_DOMAINS - i,
    {
        budgets[i] = manifests[i].budget;
        i = i + 1;
    }

    let sched = match SchedState::new_checked(frame_budget, budgets) {
        Some(s) => s,
        None => return None,
    };

    let mut cspace = CSpaceTable::new_empty();
    let mut vspace = VSpaceTable::new_empty();

    let mut d: usize = 0;
    while d < MAX_DOMAINS
        invariant
            0 <= d <= MAX_DOMAINS,
            cspace.pas_refined(&pol),
            vspace.vspace_refined(&pol),
        decreases MAX_DOMAINS - d,
    {
        if !install_one_domain_manifest(&pol, &mut cspace, &mut vspace, d, &manifests[d]) {
            return None;
        }
        d = d + 1;
    }

    Some(InitNucleus {
        policy: pol,
        cspace,
        vspace,
        sched,
    })
}

/// Base-case theorem `I(S_0, P)`: every accepted `InitNucleus` establishes `pas_refined`,
/// `vspace_refined`, and `ipc_refined` over `pol`!
pub proof fn theorem_init0_establishes_invariant(tracked init: &InitNucleus)
    ensures
        init.cspace_spec().pas_refined(&init.policy_spec()),
        init.vspace_spec().vspace_refined(&init.policy_spec()),
        init.sched_spec().ipc_refined(&init.policy_spec()),
{
    use_type_invariant(init);
}

} // verus!
