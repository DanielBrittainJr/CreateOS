//! CreateOS Microkernel v2 (Phase 1) — Architecture-Independent Non-Blocking Mailbox IPC
//! & Temporal Beat-Budget Scheduler (`SchedState`).
//!
//! Layer A (100% CPU-independent):
//!   - **Temporal Guarantee:** `sum_{i=0..15} dom_budget[i] <= frame_budget`, bounded per-beat usage,
//!     and `Withheld` fault quarantine that NEVER starves `dom 0` (`PART_DISPLAY_GATE`).
//!   - **Architectural Security:** Non-blocking copy-in mailbox IPC checked against `CSpaceTable`
//!     and `CreateOsPolicy` (`pol.can_write(src_part, dst_part)` -> `pol.flows(src_part, dst_part)`).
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
    CreateOsPolicy, MAX_DOMAINS, RIGHT_WRITE,
};
use nuc_cspace_v2::{
    CSpaceTable, CapKind, MAX_CAPS_PER_DOM, is_endpoint_kind,
};

verus! {

/// Compact 16-byte non-blocking mailbox slot (sender + 16-bit tag + 64-bit payload `w0`).
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct IpcSlot {
    pub full: bool,
    pub sender_dom: u8,
    pub tag: u16,
    pub w0: u64,
}

pub open spec fn empty_ipc_spec() -> IpcSlot {
    IpcSlot {
        full: false,
        sender_dom: 0u8,
        tag: 0u16,
        w0: 0u64,
    }
}

pub fn empty_ipc() -> (s: IpcSlot)
    ensures s == empty_ipc_spec(),
    no_unwind
{
    IpcSlot {
        full: false,
        sender_dom: 0u8,
        tag: 0u16,
        w0: 0u64,
    }
}

pub open spec fn sum_budgets_prefix(b: [u32; MAX_DOMAINS], n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else if n > MAX_DOMAINS as int {
        sum_budgets_prefix(b, MAX_DOMAINS as int)
    } else {
        sum_budgets_prefix(b, n - 1) + (b[n - 1] as int)
    }
}

pub open spec fn sum_budgets(b: [u32; MAX_DOMAINS]) -> int {
    sum_budgets_prefix(b, MAX_DOMAINS as int)
}

pub struct SchedState {
    frame_budget: u32,
    dom_budget: [u32; MAX_DOMAINS],
    dom_used: [u32; MAX_DOMAINS],
    dom_withheld: [bool; MAX_DOMAINS],
    dom_strikes: [u8; MAX_DOMAINS],
    active_dom: u8,
    beat_epoch: u64,
    mailbox: [IpcSlot; MAX_DOMAINS],
}

impl SchedState {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.frame_budget > 0u32
        &&& (self.active_dom as int) < MAX_DOMAINS
        &&& sum_budgets(self.dom_budget) <= (self.frame_budget as int)
        &&& !self.dom_withheld[0]
        &&& (forall|d: int| 0 <= d < MAX_DOMAINS ==> self.dom_used[d] <= self.dom_budget[d])
        &&& (forall|d: int| 0 <= d < MAX_DOMAINS && self.mailbox[d].full
            ==> (self.mailbox[d].sender_dom as int) < MAX_DOMAINS)
    }

    pub closed spec fn frame_budget_spec(&self) -> u32 { self.frame_budget }
    pub closed spec fn beat_epoch_spec(&self) -> u64 { self.beat_epoch }
    pub closed spec fn active_dom_spec(&self) -> int { self.active_dom as int }

    pub closed spec fn dom_budget_spec(&self, dom: int) -> u32 {
        if 0 <= dom < MAX_DOMAINS { self.dom_budget[dom] } else { 0u32 }
    }

    pub closed spec fn dom_used_spec(&self, dom: int) -> u32 {
        if 0 <= dom < MAX_DOMAINS { self.dom_used[dom] } else { 0u32 }
    }

    pub closed spec fn dom_withheld_spec(&self, dom: int) -> bool {
        0 <= dom < MAX_DOMAINS && self.dom_withheld[dom]
    }

    pub closed spec fn mailbox_spec(&self, dom: int) -> IpcSlot {
        if 0 <= dom < MAX_DOMAINS { self.mailbox[dom] } else { empty_ipc_spec() }
    }

    pub open spec fn ipc_refined(&self, pol: &CreateOsPolicy) -> bool {
        forall|d: int| 0 <= d < MAX_DOMAINS && self.mailbox_spec(d).full ==> (
            (self.mailbox_spec(d).sender_dom as int) < MAX_DOMAINS
            && pol.flows_spec(
                pol.dom_part_spec(self.mailbox_spec(d).sender_dom as int),
                pol.dom_part_spec(d),
            )
        )
    }

    /// Zero-option empty constructor (default 16,000 us beat frame, all budgets 0) for in-place boot init.
    pub fn new_empty_default() -> (s: Self)
        ensures
            s.frame_budget_spec() == 16_000u32,
            s.beat_epoch_spec() == 0u64,
            !s.dom_withheld_spec(0),
            forall|d: int| 0 <= d < MAX_DOMAINS ==> (
                s.dom_budget_spec(d) == 0u32
                && s.dom_used_spec(d) == 0u32
                && !s.dom_withheld_spec(d)
                && !s.mailbox_spec(d).full
            ),
            forall|pol: CreateOsPolicy| s.ipc_refined(&pol),
    {
        let b = [0u32; MAX_DOMAINS];
        proof {
            lemma_sum_zeros(b, MAX_DOMAINS as int);
        }
        let e = empty_ipc();
        SchedState {
            frame_budget: 16_000u32,
            dom_budget: b,
            dom_used: [0u32; MAX_DOMAINS],
            dom_withheld: [false; MAX_DOMAINS],
            dom_strikes: [0u8; MAX_DOMAINS],
            active_dom: 0u8,
            beat_epoch: 0u64,
            mailbox: [e; MAX_DOMAINS],
        }
    }

    /// In-place budget configuration verifying `sum(budgets) <= frame_budget` via checked arithmetic.
    pub fn set_budgets_checked(&mut self, frame_budget: u32, budgets: [u32; MAX_DOMAINS]) -> (ok: bool)
        ensures
            ok <==> (frame_budget > 0u32 && sum_budgets(budgets) <= frame_budget as int),
            ok ==> (
                final(self).frame_budget_spec() == frame_budget
                && (forall|d: int| 0 <= d < MAX_DOMAINS ==> (
                    final(self).dom_budget_spec(d) == budgets[d]
                    && final(self).dom_used_spec(d) == 0u32
                ))
            ),
            forall|d: int| 0 <= d < MAX_DOMAINS ==> (
                final(self).mailbox_spec(d) == old(self).mailbox_spec(d)
                && final(self).dom_withheld_spec(d) == old(self).dom_withheld_spec(d)
            ),
            forall|pol: CreateOsPolicy| old(self).ipc_refined(&pol) ==> final(self).ipc_refined(&pol),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if frame_budget == 0u32 {
            return false;
        }
        let mut acc: u32 = 0u32;
        let mut i: usize = 0;
        while i < MAX_DOMAINS
            invariant
                0 <= i <= MAX_DOMAINS,
                acc as int == sum_budgets_prefix(budgets, i as int),
                acc <= frame_budget,
            decreases MAX_DOMAINS - i,
        {
            match acc.checked_add(budgets[i]) {
                Some(next) if next <= frame_budget => {
                    acc = next;
                }
                _ => {
                    proof {
                        lemma_sum_prefix_monotone(budgets, (i + 1) as int, MAX_DOMAINS as int);
                    }
                    return false;
                }
            }
            i = i + 1;
        }
        let z = [0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32];
        proof {
            lemma_sum_zeros(z, MAX_DOMAINS as int);
        }
        self.dom_used = z;
        self.dom_budget = z;
        self.frame_budget = frame_budget;
        self.dom_budget = budgets;
        proof {
            assert forall|pol: CreateOsPolicy| old(self).ipc_refined(&pol)
                implies self.ipc_refined(&pol) by {
                assert forall|d: int| 0 <= d < MAX_DOMAINS && self.mailbox_spec(d).full implies (
                    (self.mailbox_spec(d).sender_dom as int) < MAX_DOMAINS
                    && pol.flows_spec(
                        pol.dom_part_spec(self.mailbox_spec(d).sender_dom as int),
                        pol.dom_part_spec(d),
                    )
                ) by {
                    assert(self.mailbox_spec(d) == old(self).mailbox_spec(d));
                };
            };
        }
        true
    }

    /// Gate-8-total constructor verifying `sum(budgets) <= frame_budget` via checked arithmetic.
    pub fn new_checked(frame_budget: u32, budgets: [u32; MAX_DOMAINS]) -> (res: Option<Self>)
        ensures
            res.is_some() <==> (frame_budget > 0u32 && sum_budgets(budgets) <= frame_budget as int),
            res.is_some() ==> (
                res.unwrap().frame_budget_spec() == frame_budget
                && res.unwrap().beat_epoch_spec() == 0u64
                && !res.unwrap().dom_withheld_spec(0)
                && (forall|d: int| 0 <= d < MAX_DOMAINS ==> (
                    res.unwrap().dom_budget_spec(d) == budgets[d]
                    && res.unwrap().dom_used_spec(d) == 0u32
                    && !res.unwrap().dom_withheld_spec(d)
                    && !res.unwrap().mailbox_spec(d).full
                ))
                && (forall|pol: CreateOsPolicy| res.unwrap().ipc_refined(&pol))
            ),
    {
        if frame_budget == 0u32 {
            return None;
        }
        let mut acc: u32 = 0u32;
        let mut i: usize = 0;
        while i < MAX_DOMAINS
            invariant
                0 <= i <= MAX_DOMAINS,
                acc as int == sum_budgets_prefix(budgets, i as int),
                acc <= frame_budget,
            decreases MAX_DOMAINS - i,
        {
            match acc.checked_add(budgets[i]) {
                Some(next) if next <= frame_budget => {
                    acc = next;
                }
                _ => {
                    proof {
                        // Show sum_budgets(budgets) > frame_budget!
                        lemma_sum_prefix_monotone(budgets, (i + 1) as int, MAX_DOMAINS as int);
                    }
                    return None;
                }
            }
            i = i + 1;
        }
        let e = empty_ipc();
        Some(SchedState {
            frame_budget,
            dom_budget: budgets,
            dom_used: [0u32; MAX_DOMAINS],
            dom_withheld: [false; MAX_DOMAINS],
            dom_strikes: [0u8; MAX_DOMAINS],
            active_dom: 0u8,
            beat_epoch: 0u64,
            mailbox: [e; MAX_DOMAINS],
        })
    }

    pub fn dom_withheld(&self, dom: usize) -> (w: bool)
        ensures w <==> self.dom_withheld_spec(dom as int),
        no_unwind
    {
        if dom < MAX_DOMAINS { self.dom_withheld[dom] } else { false }
    }

    pub fn beat_epoch(&self) -> (e: u64)
        ensures e == self.beat_epoch_spec(),
        no_unwind
    {
        self.beat_epoch
    }

    pub fn peek_mailbox(&self, dom: usize) -> (m: IpcSlot)
        ensures m == self.mailbox_spec(dom as int),
        no_unwind
    {
        if dom < MAX_DOMAINS { self.mailbox[dom] } else { empty_ipc() }
    }

    /// Non-blocking copy-in IPC send: requires valid `CapKind::Endpoint` with `RIGHT_WRITE`
    /// and `pol.can_write(src_part, dst_part)` (`==> pol.flows(src_part, dst_part)`!).
    /// Never blocks; fails closed if target mailbox is already full.
    pub fn send_ipc(
        &mut self,
        pol: &CreateOsPolicy,
        cs: &CSpaceTable,
        src_dom: usize,
        ep_slot: usize,
        tag: u16,
        w0: u64,
    ) -> (ok: bool)
        ensures
            ok ==> (
                src_dom < MAX_DOMAINS && ep_slot < MAX_CAPS_PER_DOM
                && (cs.slot_spec(src_dom as int, ep_slot as int).target_id as int) < MAX_DOMAINS
                && pol.can_write_spec(
                    pol.dom_part_spec(src_dom as int),
                    pol.dom_part_spec(cs.slot_spec(src_dom as int, ep_slot as int).target_id as int),
                )
                && final(self).mailbox_spec(cs.slot_spec(src_dom as int, ep_slot as int).target_id as int).full
                && final(self).mailbox_spec(cs.slot_spec(src_dom as int, ep_slot as int).target_id as int).sender_dom == src_dom as u8
                && final(self).mailbox_spec(cs.slot_spec(src_dom as int, ep_slot as int).target_id as int).tag == tag
                && final(self).mailbox_spec(cs.slot_spec(src_dom as int, ep_slot as int).target_id as int).w0 == w0
            ),
            !ok ==> (
                forall|d: int| 0 <= d < MAX_DOMAINS
                    ==> final(self).mailbox_spec(d) == old(self).mailbox_spec(d)
            ),
            forall|d: int|
                0 <= d < MAX_DOMAINS
                    && d != (cs.slot_spec(src_dom as int, ep_slot as int).target_id as int)
                ==> final(self).mailbox_spec(d) == old(self).mailbox_spec(d),
            final(self).frame_budget_spec() == old(self).frame_budget_spec(),
            final(self).beat_epoch_spec() == old(self).beat_epoch_spec(),
            forall|d: int| 0 <= d < MAX_DOMAINS ==> (
                final(self).dom_budget_spec(d) == old(self).dom_budget_spec(d)
                && final(self).dom_used_spec(d) == old(self).dom_used_spec(d)
                && final(self).dom_withheld_spec(d) == old(self).dom_withheld_spec(d)
            ),
            old(self).ipc_refined(pol) ==> final(self).ipc_refined(pol),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
            pol.lemma_policy_axioms();
        }
        if src_dom >= MAX_DOMAINS || ep_slot >= MAX_CAPS_PER_DOM {
            return false;
        }
        if !cs.is_active(src_dom) || self.dom_withheld[src_dom] {
            return false;
        }
        let cap = cs.get_slot(src_dom, ep_slot);
        if !is_endpoint_kind(cap.kind) || (cap.rights & RIGHT_WRITE) == 0u8 {
            return false;
        }
        let dst_dom = cap.target_id as usize;
        if dst_dom >= MAX_DOMAINS || !cs.is_active(dst_dom) {
            return false;
        }
        let src_p = pol.dom_part(src_dom);
        let dst_p = pol.dom_part(dst_dom);
        if !pol.can_write(src_p, dst_p) {
            return false;
        }
        if self.mailbox[dst_dom].full {
            return false;
        }
        self.mailbox[dst_dom] = IpcSlot {
            full: true,
            sender_dom: src_dom as u8,
            tag,
            w0,
        };
        proof {
            if old(self).ipc_refined(pol) {
                assert(pol.flows_spec(src_p as int, dst_p as int));
                assert forall|d: int| 0 <= d < MAX_DOMAINS && self.mailbox_spec(d).full implies (
                    (self.mailbox_spec(d).sender_dom as int) < MAX_DOMAINS
                    && pol.flows_spec(
                        pol.dom_part_spec(self.mailbox_spec(d).sender_dom as int),
                        pol.dom_part_spec(d),
                    )
                ) by {
                    if d == dst_dom as int {
                        assert(self.mailbox_spec(d).sender_dom as int == src_dom as int);
                    } else {
                        assert(self.mailbox_spec(d) == old(self).mailbox_spec(d));
                    }
                };
            }
        }
        true
    }

    /// Non-blocking IPC receive: atomically dequeues & zeros `dst_dom`'s mailbox.
    pub fn recv_ipc(&mut self, dst_dom: usize) -> (msg: Option<IpcSlot>)
        ensures
            msg.is_some() <==> (dst_dom < MAX_DOMAINS && old(self).mailbox_spec(dst_dom as int).full),
            msg.is_some() ==> msg.unwrap() == old(self).mailbox_spec(dst_dom as int),
            dst_dom < MAX_DOMAINS ==> !final(self).mailbox_spec(dst_dom as int).full,
            forall|d: int| 0 <= d < MAX_DOMAINS && d != dst_dom as int
                ==> final(self).mailbox_spec(d) == old(self).mailbox_spec(d),
            final(self).frame_budget_spec() == old(self).frame_budget_spec(),
            final(self).beat_epoch_spec() == old(self).beat_epoch_spec(),
            forall|d: int| 0 <= d < MAX_DOMAINS ==> (
                final(self).dom_budget_spec(d) == old(self).dom_budget_spec(d)
                && final(self).dom_used_spec(d) == old(self).dom_used_spec(d)
                && final(self).dom_withheld_spec(d) == old(self).dom_withheld_spec(d)
            ),
            forall|pol: CreateOsPolicy| old(self).ipc_refined(&pol) ==> final(self).ipc_refined(&pol),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if dst_dom >= MAX_DOMAINS || !self.mailbox[dst_dom].full {
            return None;
        }
        let m = self.mailbox[dst_dom];
        self.mailbox[dst_dom] = empty_ipc();
        proof {
            assert forall|pol: CreateOsPolicy| old(self).ipc_refined(&pol)
                implies self.ipc_refined(&pol) by {
                assert forall|d: int| 0 <= d < MAX_DOMAINS && self.mailbox_spec(d).full implies (
                    (self.mailbox_spec(d).sender_dom as int) < MAX_DOMAINS
                    && pol.flows_spec(
                        pol.dom_part_spec(self.mailbox_spec(d).sender_dom as int),
                        pol.dom_part_spec(d),
                    )
                ) by {
                    assert(d != dst_dom as int);
                    assert(self.mailbox_spec(d) == old(self).mailbox_spec(d));
                };
            };
        }
        Some(m)
    }

    /// Charges `ticks` against `dom`'s beat budget. Exceeding `dom_budget[dom]` fails closed
    /// and withholds `dom` (for `dom != 0`) WITHOUT starving `dom 0` (`PART_DISPLAY_GATE`) or siblings!
    pub fn record_beat_tick(&mut self, dom: usize, ticks: u32) -> (within: bool)
        ensures
            !final(self).dom_withheld_spec(0),
            forall|d: int| 0 <= d < MAX_DOMAINS && d != dom as int ==> (
                final(self).dom_used_spec(d) == old(self).dom_used_spec(d)
                && final(self).dom_withheld_spec(d) == old(self).dom_withheld_spec(d)
            ),
            forall|d: int| 0 <= d < MAX_DOMAINS ==> (
                final(self).dom_budget_spec(d) == old(self).dom_budget_spec(d)
                && final(self).mailbox_spec(d) == old(self).mailbox_spec(d)
            ),
            final(self).frame_budget_spec() == old(self).frame_budget_spec(),
            final(self).beat_epoch_spec() == old(self).beat_epoch_spec(),
            forall|pol: CreateOsPolicy| old(self).ipc_refined(&pol) ==> final(self).ipc_refined(&pol),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if dom >= MAX_DOMAINS {
            return false;
        }
        match self.dom_used[dom].checked_add(ticks) {
            Some(next) if next <= self.dom_budget[dom] => {
                self.dom_used[dom] = next;
                proof {
                    assert forall|pol: CreateOsPolicy| old(self).ipc_refined(&pol)
                        implies self.ipc_refined(&pol) by {
                        assert forall|d: int| 0 <= d < MAX_DOMAINS && self.mailbox_spec(d).full implies (
                            (self.mailbox_spec(d).sender_dom as int) < MAX_DOMAINS
                            && pol.flows_spec(
                                pol.dom_part_spec(self.mailbox_spec(d).sender_dom as int),
                                pol.dom_part_spec(d),
                            )
                        ) by {
                            assert(self.mailbox_spec(d) == old(self).mailbox_spec(d));
                        };
                    };
                }
                true
            }
            _ => {
                if dom != 0 {
                    self.dom_withheld[dom] = true;
                    if self.dom_strikes[dom] < u8::MAX {
                        self.dom_strikes[dom] = self.dom_strikes[dom] + 1u8;
                    }
                }
                proof {
                    assert forall|pol: CreateOsPolicy| old(self).ipc_refined(&pol)
                        implies self.ipc_refined(&pol) by {
                        assert forall|d: int| 0 <= d < MAX_DOMAINS && self.mailbox_spec(d).full implies (
                            (self.mailbox_spec(d).sender_dom as int) < MAX_DOMAINS
                            && pol.flows_spec(
                                pol.dom_part_spec(self.mailbox_spec(d).sender_dom as int),
                                pol.dom_part_spec(d),
                            )
                        ) by {
                            assert(self.mailbox_spec(d) == old(self).mailbox_spec(d));
                        };
                    };
                }
                false
            }
        }
    }

    /// Quarantines a faulting Ring-3 domain (`Withheld`), clears its pending mailbox, and
    /// preserves `dom 0` (`PART_DISPLAY_GATE`) and all sibling domains.
    pub fn record_fault_withheld(&mut self, dom: usize)
        ensures
            !final(self).dom_withheld_spec(0),
            (1 <= dom < MAX_DOMAINS) ==> (
                final(self).dom_withheld_spec(dom as int)
                && !final(self).mailbox_spec(dom as int).full
            ),
            forall|d: int| 0 <= d < MAX_DOMAINS && d != dom as int ==> (
                final(self).dom_withheld_spec(d) == old(self).dom_withheld_spec(d)
                && final(self).mailbox_spec(d) == old(self).mailbox_spec(d)
            ),
            forall|d: int| 0 <= d < MAX_DOMAINS ==> (
                final(self).dom_budget_spec(d) == old(self).dom_budget_spec(d)
                && final(self).dom_used_spec(d) == old(self).dom_used_spec(d)
            ),
            final(self).frame_budget_spec() == old(self).frame_budget_spec(),
            final(self).beat_epoch_spec() == old(self).beat_epoch_spec(),
            forall|pol: CreateOsPolicy| old(self).ipc_refined(&pol) ==> final(self).ipc_refined(&pol),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if dom >= 1 && dom < MAX_DOMAINS {
            self.dom_withheld[dom] = true;
            if self.dom_strikes[dom] < u8::MAX {
                self.dom_strikes[dom] = self.dom_strikes[dom] + 1u8;
            }
            self.mailbox[dom] = empty_ipc();
            proof {
                assert forall|pol: CreateOsPolicy| old(self).ipc_refined(&pol)
                    implies self.ipc_refined(&pol) by {
                    assert forall|d: int| 0 <= d < MAX_DOMAINS && self.mailbox_spec(d).full implies (
                        (self.mailbox_spec(d).sender_dom as int) < MAX_DOMAINS
                        && pol.flows_spec(
                            pol.dom_part_spec(self.mailbox_spec(d).sender_dom as int),
                            pol.dom_part_spec(d),
                        )
                    ) by {
                        assert(d != dom as int);
                        assert(self.mailbox_spec(d) == old(self).mailbox_spec(d));
                    };
                };
            }
        }
    }

    /// Clears a revoked domain's mailbox & resets its used budget without touching siblings.
    pub fn clear_revoked_domain(&mut self, dom: usize)
        ensures
            !final(self).dom_withheld_spec(0),
            dom < MAX_DOMAINS ==> (
                !final(self).mailbox_spec(dom as int).full
                && final(self).dom_used_spec(dom as int) == 0u32
            ),
            forall|d: int| 0 <= d < MAX_DOMAINS && d != dom as int ==> (
                final(self).mailbox_spec(d) == old(self).mailbox_spec(d)
                && final(self).dom_used_spec(d) == old(self).dom_used_spec(d)
                && final(self).dom_withheld_spec(d) == old(self).dom_withheld_spec(d)
            ),
            forall|d: int| 0 <= d < MAX_DOMAINS ==> final(self).dom_budget_spec(d) == old(self).dom_budget_spec(d),
            final(self).frame_budget_spec() == old(self).frame_budget_spec(),
            final(self).beat_epoch_spec() == old(self).beat_epoch_spec(),
            forall|pol: CreateOsPolicy| old(self).ipc_refined(&pol) ==> final(self).ipc_refined(&pol),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        if dom < MAX_DOMAINS {
            self.mailbox[dom] = empty_ipc();
            self.dom_used[dom] = 0u32;
            if dom != 0 {
                self.dom_withheld[dom] = true;
            }
            proof {
                assert forall|pol: CreateOsPolicy| old(self).ipc_refined(&pol)
                    implies self.ipc_refined(&pol) by {
                    assert forall|d: int| 0 <= d < MAX_DOMAINS && self.mailbox_spec(d).full implies (
                        (self.mailbox_spec(d).sender_dom as int) < MAX_DOMAINS
                        && pol.flows_spec(
                            pol.dom_part_spec(self.mailbox_spec(d).sender_dom as int),
                            pol.dom_part_spec(d),
                        )
                    ) by {
                        assert(d != dom as int);
                        assert(self.mailbox_spec(d) == old(self).mailbox_spec(d));
                    };
                };
            }
        }
    }

    /// Advances the global beat epoch (checked against `u64::MAX`) and resets `dom_used` to `0`.
    pub fn advance_beat_epoch(&mut self) -> (ok: bool)
        ensures
            ok ==> (
                final(self).beat_epoch_spec() == old(self).beat_epoch_spec() + 1
                && (forall|d: int| 0 <= d < MAX_DOMAINS ==> final(self).dom_used_spec(d) == 0u32)
            ),
            !ok ==> (
                final(self).beat_epoch_spec() == old(self).beat_epoch_spec()
                && (forall|d: int| 0 <= d < MAX_DOMAINS ==> final(self).dom_used_spec(d) == old(self).dom_used_spec(d))
            ),
            final(self).frame_budget_spec() == old(self).frame_budget_spec(),
            forall|d: int| 0 <= d < MAX_DOMAINS ==> (
                final(self).dom_budget_spec(d) == old(self).dom_budget_spec(d)
                && final(self).dom_withheld_spec(d) == old(self).dom_withheld_spec(d)
                && final(self).mailbox_spec(d) == old(self).mailbox_spec(d)
            ),
            forall|pol: CreateOsPolicy| old(self).ipc_refined(&pol) ==> final(self).ipc_refined(&pol),
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        let next = match self.beat_epoch.checked_add(1u64) {
            Some(e) => e,
            None => return false,
        };
        self.beat_epoch = next;
        self.dom_used = [0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32];
        proof {
            assert forall|pol: CreateOsPolicy| old(self).ipc_refined(&pol)
                implies self.ipc_refined(&pol) by {
                assert forall|d: int| 0 <= d < MAX_DOMAINS && self.mailbox_spec(d).full implies (
                    (self.mailbox_spec(d).sender_dom as int) < MAX_DOMAINS
                    && pol.flows_spec(
                        pol.dom_part_spec(self.mailbox_spec(d).sender_dom as int),
                        pol.dom_part_spec(d),
                    )
                ) by {
                    assert(self.mailbox_spec(d) == old(self).mailbox_spec(d));
                };
            };
        }
        true
    }
}

pub proof fn lemma_sum_zeros(b: [u32; MAX_DOMAINS], n: int)
    requires
        0 <= n <= MAX_DOMAINS,
        forall|i: int| 0 <= i < n ==> b[i] == 0u32,
    ensures
        sum_budgets_prefix(b, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_sum_zeros(b, n - 1);
    }
}

pub proof fn lemma_sum_prefix_monotone(b: [u32; MAX_DOMAINS], m: int, n: int)
    requires
        0 <= m <= n <= MAX_DOMAINS,
    ensures
        sum_budgets_prefix(b, m) <= sum_budgets_prefix(b, n),
    decreases n - m,
{
    if m < n {
        lemma_sum_prefix_monotone(b, m, n - 1);
    }
}

/// Top-Level Temporal Budget Feasibility Theorem:
/// Every well-formed `SchedState` satisfies `sum_{i=0..15} b_i <= B` and `dom 0` (`DisplayGate`)
/// is never withheld.
pub proof fn theorem_budget_feasibility(tracked sched: &SchedState)
    ensures
        sched.frame_budget_spec() > 0u32,
        !sched.dom_withheld_spec(0),
        forall|d: int| 0 <= d < MAX_DOMAINS ==> sched.dom_used_spec(d) <= sched.dom_budget_spec(d),
{
    use_type_invariant(sched);
}

} // verus!
