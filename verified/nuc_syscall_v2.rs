//! CreateOS Microkernel v2 (Phase 1) — Unified `NucleusState` & Verified `8`-Syscall
//! State Machine (`I(S_0, P)` + Step Invariant Preservation + Global Integrity + AI Confinement).
//!
//! Layer A (100% CPU-independent):
//!   - `SYS_YIELD_BEAT     = 0` (charge beat ticks / advance epoch)
//!   - `SYS_IPC_EXCHANGE   = 1` (bounded non-blocking send/recv mailbox IPC)
//!   - `SYS_CAP_MAP        = 2` (map/unmap frame capability into caller VSpace, strict `W^X`)
//!   - `SYS_MEMBRANE_OP    = 3` (attenuated grant OR barrier-gated synchronous domain revocation)
//!   - `SYS_SURFACE_COMMIT = 4` (zero-copy `U_RO` surface flip, hardware-blocking AI pixel reads)
//!   - `SYS_HID_POLL       = 5` (trusted-path-gated input dequeue)
//!   - `SYS_DEV_IO         = 6` (capability-gated device proxy; structurally denied to AI agents)
//!   - `SYS_BEAT_ADMIT     = 7` (Lane B proof-carrying `blang v3` compute admission)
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
extern crate nuc_init_v2;

use vstd::prelude::*;
use nuc_policy_v2::{
    CreateOsPolicy, VerifiedBarrierBundle,
    AI_FORBIDDEN_MASK, MAX_DOMAINS, PART_DISPLAY_GATE, PART_FACTOTUM,
    RIGHT_CONTROL, RIGHT_DEV, RIGHT_EXEC, RIGHT_READ, RIGHT_WRITE,
};
use nuc_cspace_v2::{
    CSpaceTable, CapKind, CapSlot, MAX_CAPS_PER_DOM, is_device_kind,
};
use nuc_vspace_v2::{
    VMapping, VSpaceTable, MAX_MAPPINGS_PER_DOM,
};
use nuc_ipc_sched_v2::{
    IpcSlot, SchedState,
};
use nuc_init_v2::{
    InitDomainManifest, InitNucleus, install_one_domain_manifest,
};

verus! {

pub const SYS_YIELD_BEAT: u64     = 0u64;
pub const SYS_IPC_EXCHANGE: u64   = 1u64;
pub const SYS_CAP_MAP: u64        = 2u64;
pub const SYS_MEMBRANE_OP: u64    = 3u64;
pub const SYS_SURFACE_COMMIT: u64 = 4u64;
pub const SYS_HID_POLL: u64       = 5u64;
pub const SYS_DEV_IO: u64         = 6u64;
pub const SYS_BEAT_ADMIT: u64     = 7u64;

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct SyscallReply {
    pub ok: bool,
    pub v0: u64,
    pub v1: u64,
    pub v2: u64,
    pub v3: u64,
}

pub open spec fn fail_reply_spec() -> SyscallReply {
    SyscallReply { ok: false, v0: 0u64, v1: 0u64, v2: 0u64, v3: 0u64 }
}

pub fn fail_reply() -> (r: SyscallReply)
    ensures r == fail_reply_spec(),
{
    SyscallReply { ok: false, v0: 0u64, v1: 0u64, v2: 0u64, v3: 0u64 }
}

pub fn ok_reply(v0: u64, v1: u64, v2: u64, v3: u64) -> (r: SyscallReply)
    ensures r == (SyscallReply { ok: true, v0, v1, v2, v3 }),
{
    SyscallReply { ok: true, v0, v1, v2, v3 }
}

/// Complete Architecture-Independent Microkernel v2 Nucleus State.
/// Its `#[verifier::type_invariant]` IS the global security invariant `I(S, P)`:
///   `cspace.pas_refined(&policy) && vspace.vspace_refined(&policy) && sched.ipc_refined(&policy)`.
pub struct NucleusState {
    policy: CreateOsPolicy,
    cspace: CSpaceTable,
    vspace: VSpaceTable,
    sched: SchedState,
    trusted_path_locked: bool,
    step_count: u64,
}

impl NucleusState {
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
    pub closed spec fn trusted_path_locked_spec(&self) -> bool { self.trusted_path_locked }
    pub closed spec fn step_count_spec(&self) -> u64 { self.step_count }

    pub closed spec fn cap_spec(&self, dom: int, s: int) -> CapSlot {
        self.cspace.slot_spec(dom, s)
    }

    pub closed spec fn dom_active_spec(&self, dom: int) -> bool {
        self.cspace.active_spec(dom)
    }

    pub closed spec fn dom_gen_spec(&self, dom: int) -> u16 {
        self.cspace.dom_gen_spec(dom)
    }

    pub closed spec fn mapping_spec(&self, dom: int, m: int) -> VMapping {
        self.vspace.mapping_spec(dom, m)
    }

    pub closed spec fn mailbox_spec(&self, dom: int) -> IpcSlot {
        self.sched.mailbox_spec(dom)
    }

    pub closed spec fn dom_withheld_spec(&self, dom: int) -> bool {
        self.sched.dom_withheld_spec(dom)
    }

    /// Zero-option empty constructor establishing `I(S_0, P)` directly into static storage (`<= 3.1 KiB`).
    pub fn new_empty(policy: CreateOsPolicy, start_locked: bool) -> (s: Self)
        ensures
            s.policy_spec() == policy,
            s.trusted_path_locked_spec() == start_locked,
            s.step_count_spec() == 0u64,
    {
        NucleusState {
            policy,
            cspace: CSpaceTable::new_empty(),
            vspace: VSpaceTable::new_empty(),
            sched: SchedState::new_empty_default(),
            trusted_path_locked: start_locked,
            step_count: 0u64,
        }
    }

    /// In-place `Init0` budget setup (preserves `I(S, P)` without stack-copying `NucleusState`).
    pub fn init_budgets(&mut self, frame_budget: u32, budgets: [u32; MAX_DOMAINS]) -> (ok: bool)
        ensures
            final(self).policy_spec() == old(self).policy_spec(),
            final(self).cspace_spec() == old(self).cspace_spec(),
            final(self).vspace_spec() == old(self).vspace_spec(),
            final(self).trusted_path_locked_spec() == old(self).trusted_path_locked_spec(),
    {
        proof { use_type_invariant(&*self); }
        self.sched.set_budgets_checked(frame_budget, budgets)
    }

    /// In-place `Init0` per-domain manifest installation (preserves `I(S, P)` with `< 256 B` stack!).
    pub fn init_install_domain(&mut self, dom: usize, m: &InitDomainManifest) -> (ok: bool)
        ensures
            final(self).policy_spec() == old(self).policy_spec(),
            final(self).sched_spec() == old(self).sched_spec(),
            final(self).trusted_path_locked_spec() == old(self).trusted_path_locked_spec(),
    {
        proof { use_type_invariant(&*self); }
        install_one_domain_manifest(&self.policy, &mut self.cspace, &mut self.vspace, dom, m)
    }

    /// Inductive base case `I(S_0, P)`: constructs `NucleusState` from a verified `InitNucleus`.
    pub fn from_init(init: InitNucleus, start_locked: bool) -> (s: Self)
        ensures
            s.policy_spec() == init.policy_spec(),
            s.cspace_spec() == init.cspace_spec(),
            s.vspace_spec() == init.vspace_spec(),
            s.sched_spec() == init.sched_spec(),
            s.trusted_path_locked_spec() == start_locked,
            s.step_count_spec() == 0u64,
    {
        let (policy, cspace, vspace, sched) = init.into_parts();
        NucleusState {
            policy,
            cspace,
            vspace,
            sched,
            trusted_path_locked: start_locked,
            step_count: 0u64,
        }
    }

    pub fn policy(&self) -> (p: &CreateOsPolicy)
        ensures *p == self.policy_spec(),
    {
        &self.policy
    }

    pub fn trusted_path_locked(&self) -> (b: bool)
        ensures b == self.trusted_path_locked_spec(),
    {
        self.trusted_path_locked
    }

    pub fn dom_active(&self, dom: usize) -> (yes: bool)
        ensures yes == self.dom_active_spec(dom as int),
    {
        self.cspace.is_active(dom)
    }

    pub fn dom_withheld(&self, dom: usize) -> (w: bool)
        ensures w == self.dom_withheld_spec(dom as int),
    {
        self.sched.dom_withheld(dom)
    }

    pub fn get_mapping(&self, dom: usize, slot: usize) -> (m: VMapping)
        ensures m == self.mapping_spec(dom as int, slot as int),
    {
        self.vspace.get_mapping(dom, slot)
    }

    pub fn step_count(&self) -> (n: u64)
        ensures n == self.step_count_spec(),
    {
        self.step_count
    }

    /// Trusted Layer-0 `DisplayGate` lock toggle (`Super+L` / unlock).
    pub fn set_trusted_path_lock(&mut self, locked: bool)
        ensures
            final(self).policy_spec() == old(self).policy_spec(),
            final(self).cspace_spec() == old(self).cspace_spec(),
            final(self).vspace_spec() == old(self).vspace_spec(),
            final(self).sched_spec() == old(self).sched_spec(),
            final(self).trusted_path_locked_spec() == locked,
    {
        proof { use_type_invariant(&*self); }
        self.trusted_path_locked = locked;
    }

    /// Hardware fault handler (`#PF`/`#GP`/`#UD` from CPL=3): quarantines the faulting domain
    /// (`Withheld`) without affecting `dom 0` (`DisplayGate`) or any sibling domain!
    pub fn handle_domain_fault(&mut self, dom: usize)
        ensures
            final(self).policy_spec() == old(self).policy_spec(),
            final(self).cspace_spec() == old(self).cspace_spec(),
            final(self).vspace_spec() == old(self).vspace_spec(),
            final(self).trusted_path_locked_spec() == old(self).trusted_path_locked_spec(),
            !final(self).dom_withheld_spec(0),
            (1 <= dom < MAX_DOMAINS) ==> final(self).dom_withheld_spec(dom as int),
            forall|d: int| 0 <= d < MAX_DOMAINS && d != dom as int ==> (
                final(self).dom_withheld_spec(d) == old(self).dom_withheld_spec(d)
                && final(self).mailbox_spec(d) == old(self).mailbox_spec(d)
            ),
    {
        proof { use_type_invariant(&*self); }
        self.sched.record_fault_withheld(dom);
        self.step_count = self.step_count.saturating_add(1u64);
    }

    /// Unified `8`-Syscall Microkernel v2 Dispatcher (`int 0x80` -> `iretq`).
    ///
    /// Proves **Inductive Preservation of `I(S, P)`**, **Global Integrity** (any domain `d`
    /// with `!pol.flows(caller_part, dom_part(d))` keeps its CSpace, VSpace, mailbox, active
    /// flag, generation, and withheld flag 100% unchanged!), AND **Non-Forgeable Barrier
    /// Consumption** on revocation!
    pub fn dispatch_syscall(
        &mut self,
        caller: usize,
        nr: u64,
        a0: u64,
        a1: u64,
        a2: u64,
        a3: u64,
        barrier: Option<VerifiedBarrierBundle>,
    ) -> (reply: SyscallReply)
        ensures
            final(self).policy_spec() == old(self).policy_spec(),
            final(self).trusted_path_locked_spec() == old(self).trusted_path_locked_spec(),
            // Global Integrity / Local Respect across ALL 8 syscalls:
            // Any domain `d` that `caller` cannot flow into under `PAS` is 100% UNCHANGED!
            forall|d: int|
                0 <= d < MAX_DOMAINS
                    && (caller >= MAX_DOMAINS
                        || !old(self).policy_spec().flows_spec(
                            old(self).policy_spec().dom_part_spec(caller as int),
                            old(self).policy_spec().dom_part_spec(d),
                        ))
                ==> (
                    final(self).dom_active_spec(d) == old(self).dom_active_spec(d)
                    && final(self).dom_gen_spec(d) == old(self).dom_gen_spec(d)
                    && final(self).mailbox_spec(d) == old(self).mailbox_spec(d)
                    && final(self).dom_withheld_spec(d) == old(self).dom_withheld_spec(d)
                    && (forall|s: int| 0 <= s < MAX_CAPS_PER_DOM
                        ==> final(self).cap_spec(d, s) == old(self).cap_spec(d, s))
                    && (forall|m: int| 0 <= m < MAX_MAPPINGS_PER_DOM
                        ==> final(self).mapping_spec(d, m) == old(self).mapping_spec(d, m))
                ),
    {
        proof {
            use_type_invariant(&*self);
            self.policy.lemma_policy_axioms();
        }
        if caller >= MAX_DOMAINS || !self.cspace.is_active(caller) || self.sched.dom_withheld(caller) {
            return fail_reply();
        }
        self.step_count = self.step_count.saturating_add(1u64);

        if nr == SYS_YIELD_BEAT {
            // a0 = ticks consumed (must fit in u32); a1 = 1 to advance epoch (restricted to dom 0 / DisplayGate)
            if a0 > (u32::MAX as u64) {
                return fail_reply();
            }
            let within = self.sched.record_beat_tick(caller, a0 as u32);
            if a1 == 1u64 && caller == 0 {
                let advanced = self.sched.advance_beat_epoch();
                return ok_reply(within as u64, advanced as u64, self.sched.beat_epoch(), 0u64);
            }
            return ok_reply(within as u64, 0u64, self.sched.beat_epoch(), 0u64);
        }

        if nr == SYS_IPC_EXCHANGE {
            // a0 = mode (0 = recv, 1 = send); when send: a1 = ep_slot, a2 = tag (u16), a3 = w0 (u64)
            if a0 == 0u64 {
                match self.sched.recv_ipc(caller) {
                    Some(msg) => ok_reply(msg.sender_dom as u64, msg.tag as u64, msg.w0, 0u64),
                    None => fail_reply(),
                }
            } else if a0 == 1u64 {
                let ep_slot = a1 as usize;
                let tag = (a2 & 0xFFFFu64) as u16;
                let ok = self.sched.send_ipc(&self.policy, &self.cspace, caller, ep_slot, tag, a3);
                if ok {
                    ok_reply(1u64, 0u64, 0u64, 0u64)
                } else {
                    fail_reply()
                }
            } else {
                fail_reply()
            }
        } else if nr == SYS_CAP_MAP {
            // a0 = mode (0 = unmap, 1 = map); a1 = cap_slot | (map_slot << 8); a2 = va_page (u32); a3 = req_rights
            let cap_slot = (a1 & 0xFFu64) as usize;
            let map_slot = ((a1 >> 8u64) & 0xFFu64) as usize;
            if a0 == 0u64 {
                let ok = self.vspace.unmap_slot(caller, map_slot);
                if ok { ok_reply(1u64, 0u64, 0u64, 0u64) } else { fail_reply() }
            } else if a0 == 1u64 {
                if a2 > (u32::MAX as u64) {
                    return fail_reply();
                }
                let req_rights = (a3 & 0xFFu64) as u8;
                let ok = self.vspace.map_from_cap(
                    &self.policy, &self.cspace, caller, cap_slot, map_slot, a2 as u32, req_rights,
                );
                if ok { ok_reply(1u64, a2, req_rights as u64, 0u64) } else { fail_reply() }
            } else {
                fail_reply()
            }
        } else if nr == SYS_MEMBRANE_OP {
            // a0 = 0: attenuated grant (a1 = src_slot, a2 = dst_dom | (dst_slot << 8), a3 = mask_rights)
            // a0 = 1: synchronous barrier-gated revoke_domain (a1 = target_dom, requires `Some(barrier)`)
            if a0 == 0u64 {
                let src_slot = a1 as usize;
                let dst_dom = (a2 & 0xFFu64) as usize;
                let dst_slot = ((a2 >> 8u64) & 0xFFu64) as usize;
                let mask_rights = (a3 & 0xFFu64) as u8;
                let ok = self.cspace.grant_attenuated(
                    &self.policy, caller, src_slot, dst_dom, dst_slot, mask_rights,
                );
                if ok { ok_reply(1u64, dst_dom as u64, dst_slot as u64, 0u64) } else { fail_reply() }
            } else if a0 == 1u64 {
                let target_dom = a1 as usize;
                if target_dom >= MAX_DOMAINS {
                    return fail_reply();
                }
                let cp = self.policy.dom_part(caller);
                let tp = self.policy.dom_part(target_dom);
                // Caller must hold `can_control(cp, tp)` (or self-revoke) -> guarantees `flows(cp, tp)`!
                if target_dom != caller && !self.policy.can_control(cp, tp) {
                    return fail_reply();
                }
                match barrier {
                    Some(b) => {
                        if self.cspace.revoke_domain(target_dom, b) {
                            self.vspace.unmap_all_domain(target_dom);
                            self.sched.clear_revoked_domain(target_dom);
                            ok_reply(1u64, target_dom as u64, self.cspace.dom_gen(target_dom) as u64, 0u64)
                        } else {
                            fail_reply()
                        }
                    }
                    None => fail_reply(),
                }
            } else {
                fail_reply()
            }
        } else if nr == SYS_SURFACE_COMMIT {
            // Zero-copy U_RO surface flip: a0 = src_slot, a1 = dst_dom, a2 = dst_slot, a3 = dst_va_page (u32)
            let src_slot = a0 as usize;
            let dst_dom = a1 as usize;
            let dst_slot = a2 as usize;
            if dst_dom >= MAX_DOMAINS || a3 > (u32::MAX as u64) {
                return fail_reply();
            }
            let cp = self.policy.dom_part(caller);
            let dp = self.policy.dom_part(dst_dom);
            // Require caller write authority to dst_part so flow `cp ~> dp` holds!
            if !self.policy.can_write(cp, dp) {
                return fail_reply();
            }
            let ok = self.vspace.flip_surface_ro(
                &self.policy, caller, src_slot, dst_dom, dst_slot, a3 as u32,
            );
            if ok { ok_reply(1u64, dst_dom as u64, a3, 0u64) } else { fail_reply() }
        } else if nr == SYS_HID_POLL {
            // While `trusted_path_locked == true`, ONLY `PART_DISPLAY_GATE` can poll HID!
            let cp = self.policy.dom_part(caller);
            if self.trusted_path_locked && cp != PART_DISPLAY_GATE {
                return fail_reply();
            }
            ok_reply(1u64, cp as u64, 0u64, 0u64)
        } else if nr == SYS_DEV_IO {
            // Capability-gated device proxy (a0 = cap_slot). AI agents NEVER hold `CapKind::Device`.
            let slot = a0 as usize;
            if slot >= MAX_CAPS_PER_DOM {
                return fail_reply();
            }
            let cap = self.cspace.get_slot(caller, slot);
            if !is_device_kind(cap.kind) || (cap.rights & RIGHT_DEV) == 0u8 {
                return fail_reply();
            }
            ok_reply(1u64, cap.target_id as u64, a1, a2)
        } else if nr == SYS_BEAT_ADMIT {
            // Lane B proof-carrying `blang v3` compute admission: a0 = cap_slot, a1 = validator_v2_passed
            let slot = a0 as usize;
            if slot >= MAX_CAPS_PER_DOM || a1 != 1u64 {
                return fail_reply();
            }
            let cap = self.cspace.get_slot(caller, slot);
            let is_beat = match cap.kind {
                CapKind::BeatCompute => true,
                _ => false,
            };
            if !is_beat || (cap.rights & RIGHT_EXEC) == 0u8 {
                return fail_reply();
            }
            ok_reply(1u64, cap.target_id as u64, 0u64, 0u64)
        } else {
            fail_reply()
        }
    }
}

/// Top-Level Inductive Global Invariant Theorem (`I(S_n, P)`):
/// For EVERY reachable `NucleusState`, `pas_refined`, `vspace_refined`, `ipc_refined`,
/// universal `W^X`, AI-Agent confinement, and Factotum isolation hold simultaneously!
pub proof fn theorem_nucleus_global_security(
    tracked s: &NucleusState,
    dom: int,
    slot: int,
)
    requires
        0 <= dom < MAX_DOMAINS,
        0 <= slot < MAX_CAPS_PER_DOM,
    ensures
        s.cspace_spec().pas_refined(&s.policy_spec()),
        s.vspace_spec().vspace_refined(&s.policy_spec()),
        s.sched_spec().ipc_refined(&s.policy_spec()),
        (s.policy_spec().is_ai_domain_spec(dom) && s.cap_spec(dom, slot).kind != CapKind::Empty) ==> (
            (s.cap_spec(dom, slot).ai_flags & AI_FORBIDDEN_MASK) == 0u16
            && s.cap_spec(dom, slot).owner_part != PART_FACTOTUM
            && s.cap_spec(dom, slot).kind != CapKind::Device
        ),
{
    use_type_invariant(s);
}

} // verus!
