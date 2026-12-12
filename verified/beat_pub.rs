//! CreateOS v2 — Step 7 Formally Verified `PublisherAuthority`, `BeatPublisher`,
//! `AttemptDescriptor`, Single-Use `AttemptCap`, and Linear `AttemptReceipt`
//! (`verified/beat_pub.rs`).
//!
//! 100% `#![no_std]`, zero `unsafe`, zero `assume`/`admit`/`external_body`, zero floats,
//! zero `rlimit`/`spinoff`/`loop_isolation` overrides, zero `pub(` tokens, and
//! 100% Gate 8 total `pub` exec API (`0` `requires` on any `pub fn`, enforced via
//! `#[verifier::type_invariant]` + checked total returns).
//!
//! Architectural & Concurrency Boundary (explicit trusted integration obligation):
//!   - This crate formally verifies the **sequential single-lock publication state machine**:
//!     monotonic unique publisher identities (`PublisherAuthority`), linear non-copyable reader
//!     leases (`ReaderPin`), complete attempt descriptors (`AttemptDescriptor`), publisher-minted
//!     single-use page-aligned execution capabilities (`AttemptCap`), linear execution completion
//!     receipts (`AttemptReceipt`), zero-masked declared-output commits, atomic active-slot
//!     switching, deterministic `fuel_exhausted` / transient-interruption withholding (NO
//!     `allow_partial`), and post-commit idempotent acknowledgment.
//!   - Because this crate is `#![no_std]` with zero `unsafe`, **actual kernel multi-core
//!     synchronization (one spinlock / IRQ exclusion around `acquire_lock`..`release_lock`),
//!     hardware memory ordering, immutable physical-page backing for lock-free concurrent
//!     `read_pinned` readers, physical page-table installation/revocation, and kernel copy-out
//!     authentication into `complete_and_revoke` remain explicit trusted kernel-HAL integration
//!     obligations** (wired at the host harness boundary via `Mutex` + `Arc<SnapView>` in Step 7,
//!     and into the bare-metal kernel HAL in Step 8).
//!
//! Proved properties:
//!   1. Unique Non-Reusable Publisher Identities (`PublisherAuthority`): `BeatPublisher` has no
//!      public constructor; every publisher minted by a `PublisherAuthority` receives a strictly
//!      increasing `pub_id >= 1`, even across drop/recreation.
//!   2. Single-Use Disjoint Page-Aligned `AttemptCap` (`lemma_attempt_cap_wx`,
//!      `lemma_attempt_cap_ro_inputs_immutable`, `lemma_attempt_cap_inactive_unmapped`):
//!      non-copyable capability minted ONLY by `BeatPublisher::begin_attempt`; `Pending -> Active`
//!      -> consumed by move into `AttemptReceipt`. Every 4 KiB page satisfies strict W^X, RO
//!      inputs & `AttemptCtx` are never writable/executable, kernel frames (`< 0x100`) are
//!      strictly unmapped, `declared_out_count <= MAX_PUB_COLS`, and all pages are unmapped
//!      whenever not `Active`.
//!   3. Execution-to-Publication Binding (`AttemptDescriptor` + `AttemptReceipt`):
//!      `AttemptCap::complete_and_revoke` consumes the active cap by move and seals the stopped
//!      attempt's identity (`pub_id`, `attempt_id`, complete `AttemptDescriptor` including
//!      `program_digest`, `base_version`, `base_cursor`, `target_cursor`, `expected_nrows`, and
//!      `grant`), flags, and zero-masked declared outputs into a linear `AttemptReceipt` whose
//!      Ring-3 rights are unconditionally unmapped (`lemma_receipt_always_unmapped`).
//!      `BeatPublisher::publish_or_withhold_attempt(&mut self, receipt: &mut AttemptReceipt)`
//!      accepts NO caller-supplied columns, flags, or cursor — every commit/withhold input is
//!      derived strictly from the verified `AttemptReceipt` matching `active_attempt_desc`.
//!   4. Non-Losing Linear Reader Leases & Pinned Immutability (`lemma_pinned_reader_immutable`):
//!      `ReaderPin` is non-`Copy`, non-`Clone` with per-lease tracking (`MAX_READER_LEASES = 8`)
//!      and proved count invariant `slots[k].reader_refs == spec_count_leases_for_slot(...)`.
//!      Rejected `unpin_reader` calls return the untouched `ReaderPin` alongside the error so
//!      leases cannot be leaked on caller mistakes. `lemma_pinned_reader_immutable` derives
//!      post-transition pin validity directly from `spec_all_leases_preserved`.
//!   5. Complete Exact Transition Contracts: every method specifies exact success/error priority
//!      (with `AlreadyCommitted` strictly prioritized ahead of `AttemptAlreadyActive` /
//!      `NoActiveAttempt` in both `begin_attempt` and `publish_or_withhold_attempt`) and full
//!      preservation frames for every unaffected field.

#![no_std]

extern crate cap_pt;

use cap_pt::{unmapped_rights, Rights, MAX_DOMAINS, MAX_PFN_39};
use core::sync::atomic::{AtomicU64, Ordering};
use vstd::prelude::*;

verus! {

/// Process/boot-wide monotonic authority generation counter (`LOCK CMPXCHG` overflow-safe;
/// starts at 1, rejects allocation at `u64::MAX` without wrapping). Ensures independently
/// constructed `PublisherAuthority` instances receive distinct `auth_gen` values so their
/// publishers, `ReaderPin`s, `AttemptCap`s, and `AttemptReceipt`s can never collide.
exec static NEXT_AUTH_GEN: AtomicU64 = AtomicU64::new(1);

pub const KERNEL_RESERVED_TOP_PFN: u64 = 0x100;
pub const MAX_ATTEMPT_RO_PAGES: usize = 8;
pub const MAX_ATTEMPT_RW_PAGES: usize = 12;
pub const MAX_SNAPSHOT_SLOTS: usize = 4;
pub const MAX_READER_LEASES: usize = 8;
pub const MAX_PUB_COLS: usize = 8;
pub const MAX_PUB_ROWS: usize = 8;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum PubErr {
    AuthorityContended,
    InvalidDomain,
    InvalidPageBounds,
    PageOverlap,
    InvalidCount,
    CapNotPending,
    CapNotActive,
    ReceiptRetired,
    LockContended,
    LockNotHeld,
    AttemptAlreadyActive,
    NoActiveAttempt,
    AttemptMismatch,
    PublisherMismatch,
    NoFreeCandidateSlot,
    NoFreeLeaseSlot,
    SlotInUseOrPinned,
    PinMismatch,
    VersionOverflow,
    InvalidShape,
    InvalidBeatId,
    StaleBeatId,
    BaseMismatch,
    CursorRegression,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum AttemptPhase {
    Pending,
    Active,
}

/// Page-aligned physical frame grant request validated by `BeatPublisher::begin_attempt`
/// before minting the unique single-use `AttemptCap`.
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct AttemptPageGrant {
    pub dom_id: u16,
    pub ctx_pfn: u64,
    pub code_pfn: u64,
    pub stack_pfn: u64,
    pub scalar_out_pfn: u64,
    pub ro_in_pfns: [u64; MAX_ATTEMPT_RO_PAGES],
    pub ro_in_count: usize,
    pub rw_out_pfns: [u64; MAX_ATTEMPT_RW_PAGES],
    pub rw_out_count: usize,
    pub declared_out_count: usize,
}

impl AttemptPageGrant {
    fn empty() -> (g: AttemptPageGrant) {
        AttemptPageGrant {
            dom_id: 0,
            ctx_pfn: 0,
            code_pfn: 0,
            stack_pfn: 0,
            scalar_out_pfn: 0,
            ro_in_pfns: [0u64; MAX_ATTEMPT_RO_PAGES],
            ro_in_count: 0,
            rw_out_pfns: [0u64; MAX_ATTEMPT_RW_PAGES],
            rw_out_count: 0,
            declared_out_count: 0,
        }
    }
}

/// Complete frozen execution descriptor bound to an active attempt at `begin_attempt`,
/// carried verbatim by `AttemptCap` and `AttemptReceipt`, and checked in full at commit/withhold.
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct AttemptDescriptor {
    pub beat_id: u64,
    pub program_ver: u64,
    pub program_digest: [u8; 32],
    pub base_version: u64,
    pub base_cursor: u64,
    pub target_cursor: u64,
    pub expected_nrows: usize,
    pub grant: AttemptPageGrant,
}

impl AttemptDescriptor {
    fn empty() -> (d: AttemptDescriptor) {
        AttemptDescriptor {
            beat_id: 0,
            program_ver: 0,
            program_digest: [0u8; 32],
            base_version: 0,
            base_cursor: 0,
            target_cursor: 0,
            expected_nrows: 0,
            grant: AttemptPageGrant::empty(),
        }
    }
}

fn grant_eq(a: &AttemptPageGrant, b: &AttemptPageGrant) -> (eq: bool)
    ensures eq <==> (*a == *b),
{
    if a.dom_id != b.dom_id
        || a.ctx_pfn != b.ctx_pfn
        || a.code_pfn != b.code_pfn
        || a.stack_pfn != b.stack_pfn
        || a.scalar_out_pfn != b.scalar_out_pfn
        || a.ro_in_count != b.ro_in_count
        || a.rw_out_count != b.rw_out_count
        || a.declared_out_count != b.declared_out_count
    {
        return false;
    }
    let mut i: usize = 0;
    while i < MAX_ATTEMPT_RO_PAGES
        invariant
            0 <= i <= MAX_ATTEMPT_RO_PAGES,
            forall|k: int| 0 <= k < i as int ==> a.ro_in_pfns@[k] == b.ro_in_pfns@[k],
        decreases MAX_ATTEMPT_RO_PAGES - i,
    {
        if a.ro_in_pfns[i] != b.ro_in_pfns[i] {
            return false;
        }
        i = i + 1;
    }
    let mut j: usize = 0;
    while j < MAX_ATTEMPT_RW_PAGES
        invariant
            0 <= j <= MAX_ATTEMPT_RW_PAGES,
            forall|k: int| 0 <= k < j as int ==> a.rw_out_pfns@[k] == b.rw_out_pfns@[k],
        decreases MAX_ATTEMPT_RW_PAGES - j,
    {
        if a.rw_out_pfns[j] != b.rw_out_pfns[j] {
            return false;
        }
        j = j + 1;
    }
    proof {
        assert(a.ro_in_pfns@ =~= b.ro_in_pfns@);
        assert(a.rw_out_pfns@ =~= b.rw_out_pfns@);
        assert(a.ro_in_pfns == b.ro_in_pfns);
        assert(a.rw_out_pfns == b.rw_out_pfns);
    }
    true
}

fn desc_eq(a: &AttemptDescriptor, b: &AttemptDescriptor) -> (eq: bool)
    ensures eq <==> (*a == *b),
{
    if a.beat_id != b.beat_id
        || a.program_ver != b.program_ver
        || a.base_version != b.base_version
        || a.base_cursor != b.base_cursor
        || a.target_cursor != b.target_cursor
        || a.expected_nrows != b.expected_nrows
    {
        return false;
    }
    if !grant_eq(&a.grant, &b.grant) {
        return false;
    }
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            forall|k: int| 0 <= k < i as int ==> a.program_digest@[k] == b.program_digest@[k],
        decreases 32 - i,
    {
        if a.program_digest[i] != b.program_digest[i] {
            return false;
        }
        i = i + 1;
    }
    proof {
        assert(a.program_digest@ =~= b.program_digest@);
        assert(a.program_digest == b.program_digest);
    }
    true
}

/// Non-copyable linear reader pin bound to one `BeatPublisher` `(auth_gen, pub_id)` and one
/// unique tracked lease (`lease_id`, `lease_idx`). Borrowed on `read_pinned`, consumed on
/// successful `unpin_reader`, and returned untouched on any rejected `unpin_reader`.
pub struct ReaderPin {
    auth_gen: u64,
    pub_id: u64,
    lease_id: u64,
    lease_idx: usize,
    slot: usize,
    version: u64,
    cursor: u64,
}

impl ReaderPin {
    pub closed spec fn spec_auth_gen(self) -> u64 { self.auth_gen }
    pub closed spec fn spec_pub_id(self) -> u64 { self.pub_id }
    pub closed spec fn spec_lease_id(self) -> u64 { self.lease_id }
    pub closed spec fn spec_lease_idx(self) -> usize { self.lease_idx }
    pub closed spec fn spec_slot(self) -> usize { self.slot }
    pub closed spec fn spec_version(self) -> u64 { self.version }
    pub closed spec fn spec_cursor(self) -> u64 { self.cursor }

    pub fn auth_gen(&self) -> (v: u64) ensures v == self.spec_auth_gen() { self.auth_gen }
    pub fn pub_id(&self) -> (v: u64) ensures v == self.spec_pub_id() { self.pub_id }
    pub fn lease_id(&self) -> (v: u64) ensures v == self.spec_lease_id() { self.lease_id }
    pub fn slot(&self) -> (v: usize) ensures v == self.spec_slot() { self.slot }
    pub fn version(&self) -> (v: u64) ensures v == self.spec_version() { self.version }
    pub fn cursor(&self) -> (v: u64) ensures v == self.spec_cursor() { self.cursor }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct SnapView {
    pub slot: usize,
    pub version: u64,
    pub cursor: u64,
    pub beat_id: u64,
    pub program_ver: u64,
    pub nrows: usize,
    pub ncols: usize,
    pub cols: [[i64; MAX_PUB_ROWS]; MAX_PUB_COLS],
    pub scalar_export: i64,
}

pub enum BeginOutcome {
    Started {
        cap: AttemptCap,
        base_version: u64,
        base_cursor: u64,
    },
    AlreadyCommitted {
        version: u64,
        cursor: u64,
    },
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum PublishOutcome {
    Published {
        slot: usize,
        version: u64,
        cursor: u64,
    },
    WithheldFuelExhausted,
    WithheldInterrupted,
    AlreadyCommitted {
        version: u64,
        cursor: u64,
    },
}

// ============================================================================
// Pure Spec Helpers for Page Grants, Descriptors, Leases & Declared-Cell Masking
// ============================================================================

pub open spec fn spec_user_pfn_valid(pfn: u64) -> bool {
    KERNEL_RESERVED_TOP_PFN <= pfn && pfn < MAX_PFN_39
}

pub open spec fn spec_ro_contains(pfns: Seq<u64>, count: int, pfn: u64) -> bool {
    exists|i: int| 0 <= i < count && pfns[i] == pfn
}

pub open spec fn spec_rw_contains(pfns: Seq<u64>, count: int, pfn: u64) -> bool {
    exists|i: int| 0 <= i < count && pfns[i] == pfn
}

pub open spec fn spec_grant_counts_ok(g: AttemptPageGrant) -> bool {
    &&& g.ro_in_count <= MAX_ATTEMPT_RO_PAGES
    &&& g.rw_out_count <= MAX_ATTEMPT_RW_PAGES
    &&& g.declared_out_count <= g.rw_out_count
    &&& g.declared_out_count <= MAX_PUB_COLS
}

pub open spec fn spec_grant_bounds_ok(g: AttemptPageGrant) -> bool {
    &&& spec_user_pfn_valid(g.ctx_pfn)
    &&& spec_user_pfn_valid(g.code_pfn)
    &&& spec_user_pfn_valid(g.stack_pfn)
    &&& spec_user_pfn_valid(g.scalar_out_pfn)
    &&& forall|i: int| 0 <= i < g.ro_in_count as int ==> spec_user_pfn_valid(#[trigger] g.ro_in_pfns@[i])
    &&& forall|i: int| 0 <= i < g.rw_out_count as int ==> spec_user_pfn_valid(#[trigger] g.rw_out_pfns@[i])
}

pub open spec fn spec_grant_disjoint_ok(g: AttemptPageGrant) -> bool {
    &&& g.ctx_pfn != g.code_pfn
    &&& g.ctx_pfn != g.stack_pfn
    &&& g.ctx_pfn != g.scalar_out_pfn
    &&& g.code_pfn != g.stack_pfn
    &&& g.code_pfn != g.scalar_out_pfn
    &&& g.stack_pfn != g.scalar_out_pfn
    &&& forall|i: int| 0 <= i < g.ro_in_count as int ==> (
        (#[trigger] g.ro_in_pfns@[i]) != g.ctx_pfn
        && g.ro_in_pfns@[i] != g.code_pfn
        && g.ro_in_pfns@[i] != g.stack_pfn
        && g.ro_in_pfns@[i] != g.scalar_out_pfn
    )
    &&& forall|i: int| 0 <= i < g.rw_out_count as int ==> (
        (#[trigger] g.rw_out_pfns@[i]) != g.ctx_pfn
        && g.rw_out_pfns@[i] != g.code_pfn
        && g.rw_out_pfns@[i] != g.stack_pfn
        && g.rw_out_pfns@[i] != g.scalar_out_pfn
    )
    &&& forall|i: int, j: int|
        0 <= i < j < g.ro_in_count as int ==> g.ro_in_pfns@[i] != g.ro_in_pfns@[j]
    &&& forall|i: int, j: int|
        0 <= i < j < g.rw_out_count as int ==> g.rw_out_pfns@[i] != g.rw_out_pfns@[j]
    &&& forall|i: int, j: int|
        0 <= i < g.ro_in_count as int && 0 <= j < g.rw_out_count as int ==>
            g.ro_in_pfns@[i] != g.rw_out_pfns@[j]
}

/// Ordered 4-stage error specification for `AttemptPageGrant` admission.
pub open spec fn spec_grant_err(g: AttemptPageGrant) -> Option<PubErr> {
    if g.dom_id >= MAX_DOMAINS {
        Some(PubErr::InvalidDomain)
    } else if !spec_grant_counts_ok(g) {
        Some(PubErr::InvalidCount)
    } else if !spec_grant_bounds_ok(g) {
        Some(PubErr::InvalidPageBounds)
    } else if !spec_grant_disjoint_ok(g) {
        Some(PubErr::PageOverlap)
    } else {
        None
    }
}

pub open spec fn spec_grant_valid(g: AttemptPageGrant) -> bool {
    &&& g.dom_id < MAX_DOMAINS
    &&& spec_grant_counts_ok(g)
    &&& spec_grant_bounds_ok(g)
    &&& spec_grant_disjoint_ok(g)
}

pub open spec fn spec_desc_valid_for_base(
    d: AttemptDescriptor,
    base_version: u64,
    base_cursor: u64,
) -> bool {
    &&& d.beat_id >= 1
    &&& d.base_version == base_version
    &&& d.base_cursor == base_cursor
    &&& d.target_cursor >= base_cursor
    &&& d.expected_nrows <= MAX_PUB_ROWS
    &&& spec_grant_valid(d.grant)
}

pub open spec fn spec_masked_cols(
    src: [[i64; MAX_PUB_ROWS]; MAX_PUB_COLS],
    nrows: usize,
    ncols: usize,
    dst: [[i64; MAX_PUB_ROWS]; MAX_PUB_COLS],
) -> bool {
    forall|c: int, r: int| 0 <= c < MAX_PUB_COLS && 0 <= r < MAX_PUB_ROWS ==> (
        #[trigger] dst@[c]@[r] == if c < ncols as int && r < nrows as int {
            src@[c]@[r]
        } else {
            0i64
        }
    )
}

fn copy_declared_table(
    src: &[[i64; MAX_PUB_ROWS]; MAX_PUB_COLS],
    nrows: usize,
    ncols: usize,
) -> (out: [[i64; MAX_PUB_ROWS]; MAX_PUB_COLS])
    requires
        nrows <= MAX_PUB_ROWS,
        ncols <= MAX_PUB_COLS,
    ensures
        spec_masked_cols(*src, nrows, ncols, out),
{
    let mut out = [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS];
    let mut c: usize = 0;
    while c < ncols
        invariant
            0 <= c <= ncols <= MAX_PUB_COLS,
            nrows <= MAX_PUB_ROWS,
            forall|cc: int, rr: int| 0 <= cc < c as int && 0 <= rr < MAX_PUB_ROWS ==> (
                #[trigger] out@[cc]@[rr] == if rr < nrows as int { src@[cc]@[rr] } else { 0i64 }
            ),
            forall|cc: int, rr: int| c as int <= cc < MAX_PUB_COLS && 0 <= rr < MAX_PUB_ROWS ==> (
                #[trigger] out@[cc]@[rr] == 0i64
            ),
        decreases ncols - c,
    {
        let mut col = [0i64; MAX_PUB_ROWS];
        let mut r: usize = 0;
        while r < nrows
            invariant
                0 <= r <= nrows <= MAX_PUB_ROWS,
                c < ncols <= MAX_PUB_COLS,
                forall|rr: int| 0 <= rr < r as int ==> #[trigger] col@[rr] == src@[c as int]@[rr],
                forall|rr: int| r as int <= rr < MAX_PUB_ROWS ==> #[trigger] col@[rr] == 0i64,
            decreases nrows - r,
        {
            col[r] = src[c][r];
            r = r + 1;
        }
        out[c] = col;
        c = c + 1;
    }
    out
}

fn validate_page_grant(g: &AttemptPageGrant) -> (res: Result<(), PubErr>)
    ensures
        res.is_ok() <==> spec_grant_valid(*g),
        res == match spec_grant_err(*g) {
            None => Ok(()),
            Some(e) => Err(e),
        },
{
    // Stage 1: Domain ID
    if g.dom_id >= MAX_DOMAINS {
        return Err(PubErr::InvalidDomain);
    }
    // Stage 2: Page counts & declared output columns
    if g.ro_in_count > MAX_ATTEMPT_RO_PAGES
        || g.rw_out_count > MAX_ATTEMPT_RW_PAGES
        || g.declared_out_count > g.rw_out_count
        || g.declared_out_count > MAX_PUB_COLS
    {
        return Err(PubErr::InvalidCount);
    }
    // Stage 3: ALL user PFN bounds checked BEFORE any overlap check
    if !(KERNEL_RESERVED_TOP_PFN <= g.ctx_pfn && g.ctx_pfn < MAX_PFN_39)
        || !(KERNEL_RESERVED_TOP_PFN <= g.code_pfn && g.code_pfn < MAX_PFN_39)
        || !(KERNEL_RESERVED_TOP_PFN <= g.stack_pfn && g.stack_pfn < MAX_PFN_39)
        || !(KERNEL_RESERVED_TOP_PFN <= g.scalar_out_pfn && g.scalar_out_pfn < MAX_PFN_39)
    {
        return Err(PubErr::InvalidPageBounds);
    }
    let mut bi: usize = 0;
    while bi < g.ro_in_count
        invariant
            g.dom_id < MAX_DOMAINS,
            spec_grant_counts_ok(*g),
            0 <= bi <= g.ro_in_count <= MAX_ATTEMPT_RO_PAGES,
            forall|a: int| 0 <= a < bi as int ==> spec_user_pfn_valid(#[trigger] g.ro_in_pfns@[a]),
        decreases g.ro_in_count - bi,
    {
        let p = g.ro_in_pfns[bi];
        if !(KERNEL_RESERVED_TOP_PFN <= p && p < MAX_PFN_39) {
            proof {
                assert(!spec_user_pfn_valid(g.ro_in_pfns@[bi as int]));
                assert(!spec_grant_bounds_ok(*g));
            }
            return Err(PubErr::InvalidPageBounds);
        }
        bi = bi + 1;
    }
    let mut bk: usize = 0;
    while bk < g.rw_out_count
        invariant
            g.dom_id < MAX_DOMAINS,
            spec_grant_counts_ok(*g),
            0 <= bk <= g.rw_out_count <= MAX_ATTEMPT_RW_PAGES,
            forall|a: int| 0 <= a < bk as int ==> spec_user_pfn_valid(#[trigger] g.rw_out_pfns@[a]),
        decreases g.rw_out_count - bk,
    {
        let p = g.rw_out_pfns[bk];
        if !(KERNEL_RESERVED_TOP_PFN <= p && p < MAX_PFN_39) {
            proof {
                assert(!spec_user_pfn_valid(g.rw_out_pfns@[bk as int]));
                assert(!spec_grant_bounds_ok(*g));
            }
            return Err(PubErr::InvalidPageBounds);
        }
        bk = bk + 1;
    }

    // Stage 4: ALL pairwise disjointness checks
    if g.ctx_pfn == g.code_pfn
        || g.ctx_pfn == g.stack_pfn
        || g.ctx_pfn == g.scalar_out_pfn
        || g.code_pfn == g.stack_pfn
        || g.code_pfn == g.scalar_out_pfn
        || g.stack_pfn == g.scalar_out_pfn
    {
        return Err(PubErr::PageOverlap);
    }

    let mut i: usize = 0;
    while i < g.ro_in_count
        invariant
            g.dom_id < MAX_DOMAINS,
            spec_grant_counts_ok(*g),
            spec_grant_bounds_ok(*g),
            0 <= i <= g.ro_in_count <= MAX_ATTEMPT_RO_PAGES,
            forall|a: int| 0 <= a < i as int ==> (
                (#[trigger] g.ro_in_pfns@[a]) != g.ctx_pfn
                && g.ro_in_pfns@[a] != g.code_pfn
                && g.ro_in_pfns@[a] != g.stack_pfn
                && g.ro_in_pfns@[a] != g.scalar_out_pfn
            ),
            forall|a: int, b: int|
                0 <= a < b < i as int ==> g.ro_in_pfns@[a] != g.ro_in_pfns@[b],
        decreases g.ro_in_count - i,
    {
        let p = g.ro_in_pfns[i];
        if p == g.ctx_pfn || p == g.code_pfn || p == g.stack_pfn || p == g.scalar_out_pfn {
            proof {
                assert(g.ro_in_pfns@[i as int] == p);
                assert(!spec_grant_disjoint_ok(*g));
            }
            return Err(PubErr::PageOverlap);
        }
        let mut j: usize = 0;
        while j < i
            invariant
                g.dom_id < MAX_DOMAINS,
                spec_grant_counts_ok(*g),
                spec_grant_bounds_ok(*g),
                0 <= j <= i < g.ro_in_count <= MAX_ATTEMPT_RO_PAGES,
                p == g.ro_in_pfns@[i as int],
                forall|a: int| 0 <= a < j as int ==> g.ro_in_pfns@[a] != p,
            decreases i - j,
        {
            if g.ro_in_pfns[j] == p {
                proof {
                    assert(g.ro_in_pfns@[j as int] == g.ro_in_pfns@[i as int]);
                    assert(!spec_grant_disjoint_ok(*g));
                }
                return Err(PubErr::PageOverlap);
            }
            j = j + 1;
        }
        i = i + 1;
    }

    let mut k: usize = 0;
    while k < g.rw_out_count
        invariant
            g.dom_id < MAX_DOMAINS,
            spec_grant_counts_ok(*g),
            spec_grant_bounds_ok(*g),
            0 <= k <= g.rw_out_count <= MAX_ATTEMPT_RW_PAGES,
            g.ro_in_count <= MAX_ATTEMPT_RO_PAGES,
            forall|a: int| 0 <= a < k as int ==> (
                (#[trigger] g.rw_out_pfns@[a]) != g.ctx_pfn
                && g.rw_out_pfns@[a] != g.code_pfn
                && g.rw_out_pfns@[a] != g.stack_pfn
                && g.rw_out_pfns@[a] != g.scalar_out_pfn
            ),
            forall|a: int, b: int|
                0 <= a < b < k as int ==> g.rw_out_pfns@[a] != g.rw_out_pfns@[b],
            forall|a: int, b: int|
                0 <= a < g.ro_in_count as int && 0 <= b < k as int ==>
                    g.ro_in_pfns@[a] != g.rw_out_pfns@[b],
        decreases g.rw_out_count - k,
    {
        let p = g.rw_out_pfns[k];
        if p == g.ctx_pfn || p == g.code_pfn || p == g.stack_pfn || p == g.scalar_out_pfn {
            proof {
                assert(g.rw_out_pfns@[k as int] == p);
                assert(!spec_grant_disjoint_ok(*g));
            }
            return Err(PubErr::PageOverlap);
        }
        let mut m: usize = 0;
        while m < k
            invariant
                g.dom_id < MAX_DOMAINS,
                spec_grant_counts_ok(*g),
                spec_grant_bounds_ok(*g),
                0 <= m <= k < g.rw_out_count <= MAX_ATTEMPT_RW_PAGES,
                p == g.rw_out_pfns@[k as int],
                forall|a: int| 0 <= a < m as int ==> g.rw_out_pfns@[a] != p,
            decreases k - m,
        {
            if g.rw_out_pfns[m] == p {
                proof {
                    assert(g.rw_out_pfns@[m as int] == g.rw_out_pfns@[k as int]);
                    assert(!spec_grant_disjoint_ok(*g));
                }
                return Err(PubErr::PageOverlap);
            }
            m = m + 1;
        }
        let mut r: usize = 0;
        while r < g.ro_in_count
            invariant
                g.dom_id < MAX_DOMAINS,
                spec_grant_counts_ok(*g),
                spec_grant_bounds_ok(*g),
                0 <= k < g.rw_out_count <= MAX_ATTEMPT_RW_PAGES,
                0 <= r <= g.ro_in_count <= MAX_ATTEMPT_RO_PAGES,
                p == g.rw_out_pfns@[k as int],
                forall|a: int| 0 <= a < r as int ==> g.ro_in_pfns@[a] != p,
            decreases g.ro_in_count - r,
        {
            if g.ro_in_pfns[r] == p {
                proof {
                    assert(g.ro_in_pfns@[r as int] == g.rw_out_pfns@[k as int]);
                    assert(!spec_grant_disjoint_ok(*g));
                }
                return Err(PubErr::PageOverlap);
            }
            r = r + 1;
        }
        k = k + 1;
    }
    Ok(())
}

// ============================================================================
// Single-Use Page-Aligned AttemptCap & Linear AttemptReceipt
// ============================================================================

/// Non-copyable single-use page-aligned capability minted ONLY by `BeatPublisher::begin_attempt`.
/// Grants strictly disjoint 4 KiB pages while `phase == Active`, unmaps all pages while
/// `Pending`, and is permanently consumed by move into a linear `AttemptReceipt` on
/// `complete_and_revoke`.
pub struct AttemptCap {
    auth_gen: u64,
    pub_id: u64,
    attempt_id: u64,
    base_slot: usize,
    cand_slot: usize,
    desc: AttemptDescriptor,
    phase: AttemptPhase,
}

impl AttemptCap {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.auth_gen >= 1
        &&& self.pub_id >= 1
        &&& self.attempt_id >= 1
        &&& self.desc.beat_id >= 1
        &&& self.base_slot < MAX_SNAPSHOT_SLOTS
        &&& self.cand_slot < MAX_SNAPSHOT_SLOTS
        &&& self.base_slot != self.cand_slot
        &&& self.desc.expected_nrows <= MAX_PUB_ROWS
        &&& self.desc.target_cursor >= self.desc.base_cursor
        &&& spec_grant_valid(self.desc.grant)
    }

    pub closed spec fn spec_auth_gen(self) -> u64 { self.auth_gen }
    pub closed spec fn spec_pub_id(self) -> u64 { self.pub_id }
    pub closed spec fn spec_attempt_id(self) -> u64 { self.attempt_id }
    pub closed spec fn spec_base_slot(self) -> usize { self.base_slot }
    pub closed spec fn spec_cand_slot(self) -> usize { self.cand_slot }
    pub closed spec fn spec_desc(self) -> AttemptDescriptor { self.desc }
    pub closed spec fn spec_phase(self) -> AttemptPhase { self.phase }

    pub open spec fn spec_beat_id(self) -> u64 { self.spec_desc().beat_id }
    pub open spec fn spec_program_ver(self) -> u64 { self.spec_desc().program_ver }
    pub open spec fn spec_grant(self) -> AttemptPageGrant { self.spec_desc().grant }
    pub open spec fn spec_declared_out_count(self) -> usize { self.spec_desc().grant.declared_out_count }
    pub open spec fn spec_ctx_pfn(self) -> u64 { self.spec_desc().grant.ctx_pfn }
    pub open spec fn spec_code_pfn(self) -> u64 { self.spec_desc().grant.code_pfn }
    pub open spec fn spec_stack_pfn(self) -> u64 { self.spec_desc().grant.stack_pfn }
    pub open spec fn spec_scalar_out_pfn(self) -> u64 { self.spec_desc().grant.scalar_out_pfn }
    pub open spec fn spec_ro_in_pfns(self) -> Seq<u64> { self.spec_desc().grant.ro_in_pfns@ }
    pub open spec fn spec_ro_in_count(self) -> usize { self.spec_desc().grant.ro_in_count }
    pub open spec fn spec_rw_out_pfns(self) -> Seq<u64> { self.spec_desc().grant.rw_out_pfns@ }
    pub open spec fn spec_rw_out_count(self) -> usize { self.spec_desc().grant.rw_out_count }

    pub open spec fn spec_same_identity(self, other: AttemptCap) -> bool {
        &&& self.spec_auth_gen() == other.spec_auth_gen()
        &&& self.spec_pub_id() == other.spec_pub_id()
        &&& self.spec_attempt_id() == other.spec_attempt_id()
        &&& self.spec_base_slot() == other.spec_base_slot()
        &&& self.spec_cand_slot() == other.spec_cand_slot()
        &&& self.spec_desc() == other.spec_desc()
    }

    /// Planned hardware page rights when this capability is actively mapped in Ring 3.
    pub open spec fn spec_planned_ring3_rights(self, pfn: u64) -> Rights {
        let g = self.spec_grant();
        if pfn == g.code_pfn {
            Rights {
                present: true, user: true, writable: false, executable: true,
                pat_wc: false, pat_uc: false,
            }
        } else if pfn == g.ctx_pfn || spec_ro_contains(g.ro_in_pfns@, g.ro_in_count as int, pfn) {
            Rights {
                present: true, user: true, writable: false, executable: false,
                pat_wc: false, pat_uc: false,
            }
        } else if pfn == g.stack_pfn
            || pfn == g.scalar_out_pfn
            || spec_rw_contains(g.rw_out_pfns@, g.rw_out_count as int, pfn)
        {
            Rights {
                present: true, user: true, writable: true, executable: false,
                pat_wc: false, pat_uc: false,
            }
        } else {
            unmapped_rights()
        }
    }

    /// Phase-gated effective Ring-3 page rights: strictly unmapped while `Pending`,
    /// and mapped per `spec_planned_ring3_rights` ONLY while `Active`.
    pub open spec fn spec_ring3_rights(self, pfn: u64) -> Rights {
        if self.spec_phase() == AttemptPhase::Active {
            self.spec_planned_ring3_rights(pfn)
        } else {
            unmapped_rights()
        }
    }

    pub fn auth_gen(&self) -> (v: u64) ensures v == self.spec_auth_gen() { self.auth_gen }
    pub fn pub_id(&self) -> (v: u64) ensures v == self.spec_pub_id() { self.pub_id }
    pub fn attempt_id(&self) -> (v: u64) ensures v == self.spec_attempt_id() { self.attempt_id }
    pub fn base_slot(&self) -> (v: usize) ensures v == self.spec_base_slot() { self.base_slot }
    pub fn cand_slot(&self) -> (v: usize) ensures v == self.spec_cand_slot() { self.cand_slot }
    pub fn desc(&self) -> (v: AttemptDescriptor) ensures v == self.spec_desc() { self.desc }
    pub fn phase(&self) -> (v: AttemptPhase) ensures v == self.spec_phase() { self.phase }

    /// Transition `Pending -> Active` exactly once before Ring-3 dispatch.
    pub fn start_dispatch(&mut self) -> (res: Result<(), PubErr>)
        ensures
            res.is_ok() <==> old(self).spec_phase() == AttemptPhase::Pending,
            match res {
                Ok(()) => {
                    &&& final(self).spec_phase() == AttemptPhase::Active
                    &&& final(self).spec_same_identity(*old(self))
                }
                Err(e) => e == PubErr::CapNotPending && *final(self) == *old(self),
            },
    {
        proof { use_type_invariant(&*self); }
        match self.phase {
            AttemptPhase::Pending => {
                self.phase = AttemptPhase::Active;
                Ok(())
            }
            AttemptPhase::Active => Err(PubErr::CapNotPending),
        }
    }

    /// Permanently consume an `Active` capability on execution stop / revocation and seal
    /// the attempt's identity and declared candidate results into a linear `AttemptReceipt`.
    /// On any rejected call (not `Active` or invalid clean output shape), returns `(self, err)`
    /// untouched so the caller never leaks the capability.
    pub fn complete_and_revoke(
        self,
        fuel_exhausted: bool,
        interrupted: bool,
        cand_cols: [[i64; MAX_PUB_ROWS]; MAX_PUB_COLS],
        cand_nrows: usize,
        cand_ncols: usize,
        cand_scalar: i64,
    ) -> (res: Result<AttemptReceipt, (AttemptCap, PubErr)>)
        ensures
            match res {
                Ok(rcpt) => {
                    &&& self.spec_phase() == AttemptPhase::Active
                    &&& rcpt.spec_auth_gen() == self.spec_auth_gen()
                    &&& rcpt.spec_pub_id() == self.spec_pub_id()
                    &&& rcpt.spec_attempt_id() == self.spec_attempt_id()
                    &&& rcpt.spec_base_slot() == self.spec_base_slot()
                    &&& rcpt.spec_cand_slot() == self.spec_cand_slot()
                    &&& rcpt.spec_desc() == self.spec_desc()
                    &&& rcpt.spec_fuel_exhausted() == fuel_exhausted
                    &&& rcpt.spec_interrupted() == interrupted
                    &&& !rcpt.spec_retired()
                    &&& if fuel_exhausted || interrupted {
                        &&& rcpt.spec_nrows() == 0
                        &&& rcpt.spec_ncols() == 0
                        &&& rcpt.spec_scalar_export() == 0
                        &&& spec_masked_cols(cand_cols, 0, 0, rcpt.spec_cols())
                    } else {
                        &&& cand_nrows == self.spec_desc().expected_nrows
                        &&& cand_ncols == self.spec_declared_out_count()
                        &&& rcpt.spec_nrows() == cand_nrows
                        &&& rcpt.spec_ncols() == cand_ncols
                        &&& rcpt.spec_scalar_export() == cand_scalar
                        &&& spec_masked_cols(cand_cols, cand_nrows, cand_ncols, rcpt.spec_cols())
                    }
                }
                Err((ret_cap, err)) => {
                    &&& ret_cap == self
                    &&& if self.spec_phase() != AttemptPhase::Active {
                        err == PubErr::CapNotActive
                    } else {
                        &&& !fuel_exhausted && !interrupted
                        &&& (cand_nrows != self.spec_desc().expected_nrows
                            || cand_ncols != self.spec_declared_out_count())
                        &&& err == PubErr::InvalidShape
                    }
                }
            },
    {
        proof { use_type_invariant(&self); }
        if !matches!(self.phase, AttemptPhase::Active) {
            return Err((self, PubErr::CapNotActive));
        }
        if fuel_exhausted || interrupted {
            let zero_cols = copy_declared_table(&cand_cols, 0, 0);
            return Ok(AttemptReceipt {
                auth_gen: self.auth_gen,
                pub_id: self.pub_id,
                attempt_id: self.attempt_id,
                base_slot: self.base_slot,
                cand_slot: self.cand_slot,
                desc: self.desc,
                fuel_exhausted,
                interrupted,
                cols: zero_cols,
                nrows: 0,
                ncols: 0,
                scalar_export: 0,
                retired: false,
            });
        }
        if cand_nrows != self.desc.expected_nrows || cand_ncols != self.desc.grant.declared_out_count {
            return Err((self, PubErr::InvalidShape));
        }
        let clean_cols = copy_declared_table(&cand_cols, cand_nrows, cand_ncols);
        Ok(AttemptReceipt {
            auth_gen: self.auth_gen,
            pub_id: self.pub_id,
            attempt_id: self.attempt_id,
            base_slot: self.base_slot,
            cand_slot: self.cand_slot,
            desc: self.desc,
            fuel_exhausted: false,
            interrupted: false,
            cols: clean_cols,
            nrows: cand_nrows,
            ncols: cand_ncols,
            scalar_export: cand_scalar,
            retired: false,
        })
    }

    /// Executable phase-gated hardware-rights query matching `spec_ring3_rights`.
    pub fn ring3_rights_for_pfn(&self, pfn: u64) -> (r: Rights)
        ensures r == self.spec_ring3_rights(pfn),
    {
        proof { use_type_invariant(self); }
        if !matches!(self.phase, AttemptPhase::Active) {
            return Rights {
                present: false, user: false, writable: false, executable: false,
                pat_wc: false, pat_uc: false,
            };
        }
        self.planned_ring3_rights_for_pfn(pfn)
    }

    /// Executable planned hardware-rights query matching `spec_planned_ring3_rights`.
    pub fn planned_ring3_rights_for_pfn(&self, pfn: u64) -> (r: Rights)
        ensures r == self.spec_planned_ring3_rights(pfn),
    {
        proof { use_type_invariant(self); }
        if pfn == self.desc.grant.code_pfn {
            return Rights {
                present: true, user: true, writable: false, executable: true,
                pat_wc: false, pat_uc: false,
            };
        }
        if pfn == self.desc.grant.ctx_pfn {
            return Rights {
                present: true, user: true, writable: false, executable: false,
                pat_wc: false, pat_uc: false,
            };
        }
        let mut i: usize = 0;
        while i < self.desc.grant.ro_in_count
            invariant
                0 <= i <= self.desc.grant.ro_in_count <= MAX_ATTEMPT_RO_PAGES,
                pfn != self.desc.grant.code_pfn,
                pfn != self.desc.grant.ctx_pfn,
                forall|a: int| 0 <= a < i as int ==> self.desc.grant.ro_in_pfns@[a] != pfn,
            decreases self.desc.grant.ro_in_count - i,
        {
            if self.desc.grant.ro_in_pfns[i] == pfn {
                return Rights {
                    present: true, user: true, writable: false, executable: false,
                    pat_wc: false, pat_uc: false,
                };
            }
            i = i + 1;
        }
        if pfn == self.desc.grant.stack_pfn || pfn == self.desc.grant.scalar_out_pfn {
            return Rights {
                present: true, user: true, writable: true, executable: false,
                pat_wc: false, pat_uc: false,
            };
        }
        let mut k: usize = 0;
        while k < self.desc.grant.rw_out_count
            invariant
                0 <= k <= self.desc.grant.rw_out_count <= MAX_ATTEMPT_RW_PAGES,
                pfn != self.desc.grant.code_pfn,
                pfn != self.desc.grant.ctx_pfn,
                pfn != self.desc.grant.stack_pfn,
                pfn != self.desc.grant.scalar_out_pfn,
                !spec_ro_contains(self.desc.grant.ro_in_pfns@, self.desc.grant.ro_in_count as int, pfn),
                forall|a: int| 0 <= a < k as int ==> self.desc.grant.rw_out_pfns@[a] != pfn,
            decreases self.desc.grant.rw_out_count - k,
        {
            if self.desc.grant.rw_out_pfns[k] == pfn {
                return Rights {
                    present: true, user: true, writable: true, executable: false,
                    pat_wc: false, pat_uc: false,
                };
            }
            k = k + 1;
        }
        Rights {
            present: false, user: false, writable: false, executable: false,
            pat_wc: false, pat_uc: false,
        }
    }
}

/// Non-copyable linear execution completion receipt minted EXCLUSIVELY by
/// `AttemptCap::complete_and_revoke`. Carries the stopped attempt's complete identity,
/// flags, and zero-masked declared candidate outputs, with all Ring-3 pages permanently unmapped.
pub struct AttemptReceipt {
    auth_gen: u64,
    pub_id: u64,
    attempt_id: u64,
    base_slot: usize,
    cand_slot: usize,
    desc: AttemptDescriptor,
    fuel_exhausted: bool,
    interrupted: bool,
    cols: [[i64; MAX_PUB_ROWS]; MAX_PUB_COLS],
    nrows: usize,
    ncols: usize,
    scalar_export: i64,
    retired: bool,
}

impl AttemptReceipt {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.auth_gen >= 1
        &&& self.pub_id >= 1
        &&& self.attempt_id >= 1
        &&& self.desc.beat_id >= 1
        &&& self.base_slot < MAX_SNAPSHOT_SLOTS
        &&& self.cand_slot < MAX_SNAPSHOT_SLOTS
        &&& self.base_slot != self.cand_slot
        &&& self.desc.expected_nrows <= MAX_PUB_ROWS
        &&& self.desc.target_cursor >= self.desc.base_cursor
        &&& spec_grant_valid(self.desc.grant)
        &&& self.nrows <= MAX_PUB_ROWS
        &&& self.ncols <= MAX_PUB_COLS
        &&& (!self.fuel_exhausted && !self.interrupted ==> (
            self.nrows == self.desc.expected_nrows
            && self.ncols == self.desc.grant.declared_out_count
        ))
        &&& forall|c: int, r: int| 0 <= c < MAX_PUB_COLS && 0 <= r < MAX_PUB_ROWS ==> (
            (c >= self.ncols as int || r >= self.nrows as int) ==> (#[trigger] self.cols@[c]@[r]) == 0i64
        )
    }

    pub closed spec fn spec_auth_gen(self) -> u64 { self.auth_gen }
    pub closed spec fn spec_pub_id(self) -> u64 { self.pub_id }
    pub closed spec fn spec_attempt_id(self) -> u64 { self.attempt_id }
    pub closed spec fn spec_base_slot(self) -> usize { self.base_slot }
    pub closed spec fn spec_cand_slot(self) -> usize { self.cand_slot }
    pub closed spec fn spec_desc(self) -> AttemptDescriptor { self.desc }
    pub closed spec fn spec_fuel_exhausted(self) -> bool { self.fuel_exhausted }
    pub closed spec fn spec_interrupted(self) -> bool { self.interrupted }
    pub closed spec fn spec_cols(self) -> [[i64; MAX_PUB_ROWS]; MAX_PUB_COLS] { self.cols }
    pub closed spec fn spec_nrows(self) -> usize { self.nrows }
    pub closed spec fn spec_ncols(self) -> usize { self.ncols }
    pub closed spec fn spec_scalar_export(self) -> i64 { self.scalar_export }
    pub closed spec fn spec_retired(self) -> bool { self.retired }

    pub open spec fn spec_same_payload(self, other: AttemptReceipt) -> bool {
        &&& self.spec_auth_gen() == other.spec_auth_gen()
        &&& self.spec_pub_id() == other.spec_pub_id()
        &&& self.spec_attempt_id() == other.spec_attempt_id()
        &&& self.spec_base_slot() == other.spec_base_slot()
        &&& self.spec_cand_slot() == other.spec_cand_slot()
        &&& self.spec_desc() == other.spec_desc()
        &&& self.spec_fuel_exhausted() == other.spec_fuel_exhausted()
        &&& self.spec_interrupted() == other.spec_interrupted()
        &&& self.spec_cols() == other.spec_cols()
        &&& self.spec_nrows() == other.spec_nrows()
        &&& self.spec_ncols() == other.spec_ncols()
        &&& self.spec_scalar_export() == other.spec_scalar_export()
    }

    pub open spec fn spec_ring3_rights(self, _pfn: u64) -> Rights {
        unmapped_rights()
    }

    pub fn auth_gen(&self) -> (v: u64) ensures v == self.spec_auth_gen() { self.auth_gen }
    pub fn pub_id(&self) -> (v: u64) ensures v == self.spec_pub_id() { self.pub_id }
    pub fn attempt_id(&self) -> (v: u64) ensures v == self.spec_attempt_id() { self.attempt_id }
    pub fn desc(&self) -> (v: AttemptDescriptor) ensures v == self.spec_desc() { self.desc }
    pub fn is_retired(&self) -> (v: bool) ensures v == self.spec_retired() { self.retired }
    pub fn fuel_exhausted(&self) -> (v: bool) ensures v == self.spec_fuel_exhausted() { self.fuel_exhausted }
    pub fn interrupted(&self) -> (v: bool) ensures v == self.spec_interrupted() { self.interrupted }
    pub fn nrows(&self) -> (v: usize) ensures v == self.spec_nrows() { self.nrows }
    pub fn ncols(&self) -> (v: usize) ensures v == self.spec_ncols() { self.ncols }
    pub fn scalar_export(&self) -> (v: i64) ensures v == self.spec_scalar_export() { self.scalar_export }

    pub fn ring3_rights_for_pfn(&self, pfn: u64) -> (r: Rights)
        ensures r == self.spec_ring3_rights(pfn),
    {
        let _ = pfn;
        Rights {
            present: false, user: false, writable: false, executable: false,
            pat_wc: false, pat_uc: false,
        }
    }
}

/// Theorem 1 (Strict W^X on every 4 KiB page of an `AttemptCap`, both planned and active).
pub proof fn lemma_attempt_cap_wx(tracked cap: &AttemptCap, pfn: u64)
    ensures
        !(cap.spec_planned_ring3_rights(pfn).writable && cap.spec_planned_ring3_rights(pfn).executable),
        !(cap.spec_ring3_rights(pfn).writable && cap.spec_ring3_rights(pfn).executable),
{
    use_type_invariant(cap);
}

/// Theorem 2 (RO committed inputs and `AttemptCtx` are NEVER writable or executable).
pub proof fn lemma_attempt_cap_ro_inputs_immutable(tracked cap: &AttemptCap, idx: int)
    requires 0 <= idx < cap.spec_ro_in_count() as int,
    ensures
        !cap.spec_planned_ring3_rights(cap.spec_ro_in_pfns()[idx]).writable,
        !cap.spec_planned_ring3_rights(cap.spec_ro_in_pfns()[idx]).executable,
        !cap.spec_planned_ring3_rights(cap.spec_ctx_pfn()).writable,
        !cap.spec_planned_ring3_rights(cap.spec_ctx_pfn()).executable,
        !cap.spec_ring3_rights(cap.spec_ro_in_pfns()[idx]).writable,
        !cap.spec_ring3_rights(cap.spec_ro_in_pfns()[idx]).executable,
        !cap.spec_ring3_rights(cap.spec_ctx_pfn()).writable,
        !cap.spec_ring3_rights(cap.spec_ctx_pfn()).executable,
{
    use_type_invariant(cap);
}

/// Theorem 3 (Kernel frames below `0x100` are strictly unmapped in Ring 3).
pub proof fn lemma_attempt_cap_kernel_unmapped(tracked cap: &AttemptCap, pfn: u64)
    requires pfn < KERNEL_RESERVED_TOP_PFN,
    ensures
        cap.spec_planned_ring3_rights(pfn) == unmapped_rights(),
        cap.spec_ring3_rights(pfn) == unmapped_rights(),
{
    use_type_invariant(cap);
}

/// Theorem 4 (Pending caps AND every `AttemptReceipt` have ALL pages unmapped in Ring 3).
pub proof fn lemma_attempt_cap_inactive_unmapped(tracked cap: &AttemptCap, pfn: u64)
    requires cap.spec_phase() != AttemptPhase::Active,
    ensures cap.spec_ring3_rights(pfn) == unmapped_rights(),
{
    use_type_invariant(cap);
}

pub proof fn lemma_receipt_always_unmapped(tracked rcpt: &AttemptReceipt, pfn: u64)
    ensures rcpt.spec_ring3_rights(pfn) == unmapped_rights(),
{
    use_type_invariant(rcpt);
}

// ============================================================================
// Tracked Reader Lease Table & Exact Refcount Invariant Helpers
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
struct LeaseEntry {
    active: bool,
    lease_id: u64,
    slot: usize,
    version: u64,
    cursor: u64,
}

impl LeaseEntry {
    fn empty() -> (e: LeaseEntry)
        ensures !e.active,
    {
        LeaseEntry { active: false, lease_id: 0, slot: 0, version: 0, cursor: 0 }
    }
}

spec fn spec_count_leases_for_slot(leases: Seq<LeaseEntry>, slot: int, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0nat
    } else {
        let prev = spec_count_leases_for_slot(leases, slot, n - 1);
        if leases[n - 1].active && leases[n - 1].slot as int == slot {
            prev + 1nat
        } else {
            prev
        }
    }
}

proof fn lemma_lease_count_bound(leases: Seq<LeaseEntry>, slot: int, n: int)
    requires 0 <= n <= leases.len(),
    ensures spec_count_leases_for_slot(leases, slot, n) <= n as nat,
    decreases n,
{
    if n > 0 {
        lemma_lease_count_bound(leases, slot, n - 1);
    }
}

proof fn lemma_lease_active_implies_count_pos(leases: Seq<LeaseEntry>, idx: int, slot: int, n: int)
    requires
        0 <= idx < n <= leases.len(),
        leases[idx].active,
        leases[idx].slot as int == slot,
    ensures
        spec_count_leases_for_slot(leases, slot, n) >= 1nat,
    decreases n,
{
    if idx < n - 1 {
        lemma_lease_active_implies_count_pos(leases, idx, slot, n - 1);
    }
}

proof fn lemma_lease_count_zero_all_empty(leases: Seq<LeaseEntry>, slot: int, n: int)
    requires
        0 <= n <= leases.len(),
        forall|i: int| 0 <= i < n ==> !leases[i].active,
    ensures
        spec_count_leases_for_slot(leases, slot, n) == 0nat,
    decreases n,
{
    if n > 0 {
        lemma_lease_count_zero_all_empty(leases, slot, n - 1);
    }
}

proof fn lemma_lease_count_activate(
    old_leases: Seq<LeaseEntry>,
    new_leases: Seq<LeaseEntry>,
    idx: int,
    new_slot: int,
    slot: int,
    n: int,
)
    requires
        0 <= idx < n <= old_leases.len(),
        new_leases.len() == old_leases.len(),
        !old_leases[idx].active,
        new_leases[idx].active,
        new_leases[idx].slot as int == new_slot,
        forall|i: int| 0 <= i < n && i != idx ==> new_leases[i] == old_leases[i],
    ensures
        spec_count_leases_for_slot(new_leases, slot, n)
            == spec_count_leases_for_slot(old_leases, slot, n) + if slot == new_slot { 1nat } else { 0nat },
    decreases n,
{
    if n - 1 == idx {
        lemma_lease_count_eq_prefix(old_leases, new_leases, slot, n - 1);
    } else {
        lemma_lease_count_activate(old_leases, new_leases, idx, new_slot, slot, n - 1);
    }
}

proof fn lemma_lease_count_deactivate(
    old_leases: Seq<LeaseEntry>,
    new_leases: Seq<LeaseEntry>,
    idx: int,
    old_slot: int,
    slot: int,
    n: int,
)
    requires
        0 <= idx < n <= old_leases.len(),
        new_leases.len() == old_leases.len(),
        old_leases[idx].active,
        old_leases[idx].slot as int == old_slot,
        !new_leases[idx].active,
        forall|i: int| 0 <= i < n && i != idx ==> new_leases[i] == old_leases[i],
    ensures
        spec_count_leases_for_slot(old_leases, slot, n)
            == spec_count_leases_for_slot(new_leases, slot, n) + if slot == old_slot { 1nat } else { 0nat },
    decreases n,
{
    if n - 1 == idx {
        lemma_lease_count_eq_prefix(old_leases, new_leases, slot, n - 1);
    } else {
        lemma_lease_count_deactivate(old_leases, new_leases, idx, old_slot, slot, n - 1);
    }
}

proof fn lemma_lease_count_eq_prefix(a: Seq<LeaseEntry>, b: Seq<LeaseEntry>, slot: int, n: int)
    requires
        0 <= n <= a.len(),
        b.len() == a.len(),
        forall|i: int| 0 <= i < n ==> a[i] == b[i],
    ensures
        spec_count_leases_for_slot(a, slot, n) == spec_count_leases_for_slot(b, slot, n),
    decreases n,
{
    if n > 0 {
        lemma_lease_count_eq_prefix(a, b, slot, n - 1);
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
struct SnapSlot {
    occupied: bool,
    version: u64,
    cursor: u64,
    beat_id: u64,
    program_ver: u64,
    nrows: usize,
    ncols: usize,
    cols: [[i64; MAX_PUB_ROWS]; MAX_PUB_COLS],
    scalar_export: i64,
    reader_refs: u32,
}

impl SnapSlot {
    fn empty() -> (s: SnapSlot)
        ensures
            !s.occupied,
            s.reader_refs == 0,
            s.nrows == 0,
            s.ncols == 0,
    {
        SnapSlot {
            occupied: false,
            version: 0,
            cursor: 0,
            beat_id: 0,
            program_ver: 0,
            nrows: 0,
            ncols: 0,
            cols: [[0i64; MAX_PUB_ROWS]; MAX_PUB_COLS],
            scalar_export: 0,
            reader_refs: 0,
        }
    }
}

spec fn spec_slot_to_view(slot: usize, s: SnapSlot) -> SnapView {
    SnapView {
        slot,
        version: s.version,
        cursor: s.cursor,
        beat_id: s.beat_id,
        program_ver: s.program_ver,
        nrows: s.nrows,
        ncols: s.ncols,
        cols: s.cols,
        scalar_export: s.scalar_export,
    }
}

// ============================================================================
// PublisherAuthority: Sole Allocator of Strictly Increasing Unique Publisher IDs
// ============================================================================

/// Sole constructor for `BeatPublisher`, issuing a process/boot-wide atomic authority
/// generation `auth_gen >= 1` (`NEXT_AUTH_GEN`, overflow-safe `LOCK CMPXCHG`) and strictly
/// monotonic `pub_id >= 1` within each authority so publishers across BOTH independent
/// authorities and same-authority drop/recreation carry distinct `(auth_gen, pub_id)` identities.
pub struct PublisherAuthority {
    auth_gen: u64,
    next_pub_id: u64,
}

impl PublisherAuthority {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.auth_gen >= 1
        &&& self.next_pub_id >= 1
    }

    pub closed spec fn spec_auth_gen(self) -> u64 { self.auth_gen }
    pub closed spec fn spec_next_pub_id(self) -> u64 { self.next_pub_id }

    /// Mint a fresh `PublisherAuthority` backed by a unique monotonic `auth_gen >= 1` from
    /// `NEXT_AUTH_GEN` (overflow-safe CAS; never wraps at `u64::MAX`).
    pub fn new() -> (res: Result<PublisherAuthority, PubErr>)
        ensures
            match res {
                Ok(a) => a.spec_auth_gen() >= 1 && a.spec_next_pub_id() == 1,
                Err(e) => e == PubErr::VersionOverflow || e == PubErr::AuthorityContended,
            },
    {
        let mut cur = NEXT_AUTH_GEN.load(Ordering::Acquire);
        let mut tries: u32 = 0;
        while tries < 64
            decreases 64 - tries,
        {
            if cur == 0 || cur == u64::MAX {
                return Err(PubErr::VersionOverflow);
            }
            match NEXT_AUTH_GEN.compare_exchange(cur, cur + 1u64, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => {
                    return Ok(PublisherAuthority {
                        auth_gen: cur,
                        next_pub_id: 1,
                    });
                }
                Err(observed) => {
                    cur = observed;
                }
            }
            tries = tries + 1;
        }
        Err(PubErr::AuthorityContended)
    }

    pub fn auth_gen(&self) -> (v: u64)
        ensures v == self.spec_auth_gen(),
    {
        self.auth_gen
    }

    pub fn next_pub_id(&self) -> (v: u64)
        ensures v == self.spec_next_pub_id(),
    {
        self.next_pub_id
    }

    /// Mint a fresh `BeatPublisher` with unique `(auth_gen, pub_id)` identity,
    /// masking all padding cells outside `0..init_ncols` x `0..init_nrows` to `0i64`.
    pub fn create_publisher(
        &mut self,
        init_cursor: u64,
        init_cols: [[i64; MAX_PUB_ROWS]; MAX_PUB_COLS],
        init_nrows: usize,
        init_ncols: usize,
        init_scalar: i64,
    ) -> (res: Result<BeatPublisher, PubErr>)
        ensures
            res.is_ok() <==> (
                old(self).spec_next_pub_id() < u64::MAX
                && init_nrows <= MAX_PUB_ROWS
                && init_ncols <= MAX_PUB_COLS
            ),
            match res {
                Ok(p) => {
                    &&& p.spec_auth_gen() == old(self).spec_auth_gen()
                    &&& final(self).spec_auth_gen() == old(self).spec_auth_gen()
                    &&& p.spec_pub_id() == old(self).spec_next_pub_id()
                    &&& final(self).spec_next_pub_id() == old(self).spec_next_pub_id() + 1
                    &&& p.spec_pub_id() < final(self).spec_next_pub_id()
                    &&& !p.spec_lock_held()
                    &&& p.spec_active_slot() == 0
                    &&& p.spec_committed_version() == 0
                    &&& p.spec_committed_cursor() == init_cursor
                    &&& !p.spec_has_committed_beat()
                    &&& p.spec_last_committed_beat_id() == 0
                    &&& !p.spec_has_active_attempt()
                    &&& p.spec_next_lease_id() == 1
                    &&& p.spec_next_attempt_id() == 1
                    &&& p.spec_active_view().nrows == init_nrows
                    &&& p.spec_active_view().ncols == init_ncols
                    &&& p.spec_active_view().scalar_export == init_scalar
                    &&& spec_masked_cols(init_cols, init_nrows, init_ncols, p.spec_active_view().cols)
                    &&& forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS ==>
                        p.spec_slot_reader_refs(k) == 0
                }
                Err(e) => {
                    &&& *final(self) == *old(self)
                    &&& if old(self).spec_next_pub_id() == u64::MAX {
                        e == PubErr::VersionOverflow
                    } else {
                        e == PubErr::InvalidShape
                    }
                }
            },
    {
        proof { use_type_invariant(&*self); }
        if self.next_pub_id == u64::MAX {
            return Err(PubErr::VersionOverflow);
        }
        if init_nrows > MAX_PUB_ROWS || init_ncols > MAX_PUB_COLS {
            return Err(PubErr::InvalidShape);
        }
        let agen = self.auth_gen;
        let pid = self.next_pub_id;
        let clean_cols = copy_declared_table(&init_cols, init_nrows, init_ncols);
        let s0 = SnapSlot {
            occupied: true,
            version: 0,
            cursor: init_cursor,
            beat_id: 0,
            program_ver: 0,
            nrows: init_nrows,
            ncols: init_ncols,
            cols: clean_cols,
            scalar_export: init_scalar,
            reader_refs: 0,
        };
        let e = LeaseEntry::empty();
        let leases = [e, e, e, e, e, e, e, e];
        proof {
            assert forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS implies
                spec_count_leases_for_slot(leases@, k, MAX_READER_LEASES as int) == 0nat
            by {
                lemma_lease_count_zero_all_empty(leases@, k, MAX_READER_LEASES as int);
            };
        }
        self.next_pub_id = pid + 1u64;
        Ok(BeatPublisher {
            auth_gen: agen,
            pub_id: pid,
            lock_held: false,
            slots: [s0, SnapSlot::empty(), SnapSlot::empty(), SnapSlot::empty()],
            live_leases: leases,
            next_lease_id: 1,
            active_slot: 0,
            committed_version: 0,
            committed_cursor: init_cursor,
            has_committed_beat: false,
            last_committed_beat_id: 0,
            has_active_attempt: false,
            active_attempt_id: 0,
            active_attempt_desc: AttemptDescriptor::empty(),
            active_attempt_base_slot: 0,
            active_attempt_cand_slot: 0,
            next_attempt_id: 1,
        })
    }
}

/// Theorem 5a (Strict Non-Reusable Publisher Generations Within One Authority):
pub proof fn lemma_authority_unique_pub_ids(
    p1: BeatPublisher,
    auth_after_1: PublisherAuthority,
    p2: BeatPublisher,
)
    requires
        p1.spec_auth_gen() == auth_after_1.spec_auth_gen(),
        p2.spec_auth_gen() == auth_after_1.spec_auth_gen(),
        p1.spec_pub_id() < auth_after_1.spec_next_pub_id(),
        p2.spec_pub_id() >= auth_after_1.spec_next_pub_id(),
    ensures
        p1.spec_pub_id() < p2.spec_pub_id(),
        p1.spec_pub_id() != p2.spec_pub_id(),
{
}

/// Theorem 5b (Cross-Authority Identity Disjointness):
/// Any two publishers from distinct authority generations (`p1.spec_auth_gen() != p2.spec_auth_gen()`)
/// can NEVER accept each other's `ReaderPin` or `AttemptReceipt`, even when both have `pub_id == 1`
/// and identical cursor/shape/slot/attempt coordinates.
pub proof fn lemma_cross_authority_disjoint_identity(
    p1: BeatPublisher,
    p2: BeatPublisher,
    pin: ReaderPin,
    rcpt: AttemptReceipt,
)
    requires
        p1.spec_auth_gen() != p2.spec_auth_gen(),
        pin.spec_auth_gen() == p1.spec_auth_gen(),
        rcpt.spec_auth_gen() == p1.spec_auth_gen(),
    ensures
        !p2.spec_pin_valid(pin),
        !p2.spec_receipt_matches_active(rcpt),
{
}

// ============================================================================
// BeatPublisher: Atomic Root Switch, Single-Lock Discipline, Linear Reader Leases
// ============================================================================

pub struct BeatPublisher {
    auth_gen: u64,
    pub_id: u64,
    lock_held: bool,
    slots: [SnapSlot; MAX_SNAPSHOT_SLOTS],
    live_leases: [LeaseEntry; MAX_READER_LEASES],
    next_lease_id: u64,
    active_slot: usize,
    committed_version: u64,
    committed_cursor: u64,
    has_committed_beat: bool,
    last_committed_beat_id: u64,
    has_active_attempt: bool,
    active_attempt_id: u64,
    active_attempt_desc: AttemptDescriptor,
    active_attempt_base_slot: usize,
    active_attempt_cand_slot: usize,
    next_attempt_id: u64,
}

impl BeatPublisher {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.auth_gen >= 1
        &&& self.pub_id >= 1
        &&& self.next_lease_id >= 1
        &&& self.next_attempt_id >= 1
        &&& self.active_slot < MAX_SNAPSHOT_SLOTS
        &&& self.slots@[self.active_slot as int].occupied
        &&& self.slots@[self.active_slot as int].version == self.committed_version
        &&& self.slots@[self.active_slot as int].cursor == self.committed_cursor
        &&& (self.has_committed_beat ==>
            self.slots@[self.active_slot as int].beat_id == self.last_committed_beat_id)
        &&& forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS ==> {
            &&& ((#[trigger] self.slots@[k]).reader_refs as nat)
                == spec_count_leases_for_slot(self.live_leases@, k, MAX_READER_LEASES as int)
            &&& (self.slots@[k].reader_refs > 0 ==> self.slots@[k].occupied)
            &&& self.slots@[k].nrows <= MAX_PUB_ROWS
            &&& self.slots@[k].ncols <= MAX_PUB_COLS
        }
        &&& forall|l: int| 0 <= l < MAX_READER_LEASES && (#[trigger] self.live_leases@[l]).active ==> {
            &&& 1 <= self.live_leases@[l].lease_id < self.next_lease_id
            &&& (self.live_leases@[l].slot as int) < MAX_SNAPSHOT_SLOTS
            &&& self.slots@[self.live_leases@[l].slot as int].occupied
            &&& self.slots@[self.live_leases@[l].slot as int].version == self.live_leases@[l].version
            &&& self.slots@[self.live_leases@[l].slot as int].cursor == self.live_leases@[l].cursor
        }
        &&& forall|a: int, b: int|
            0 <= a < b < MAX_READER_LEASES
                && self.live_leases@[a].active && self.live_leases@[b].active ==>
                    self.live_leases@[a].lease_id != self.live_leases@[b].lease_id
        &&& (self.has_active_attempt ==> {
            &&& self.active_attempt_id >= 1
            &&& self.active_attempt_id < self.next_attempt_id
            &&& spec_desc_valid_for_base(
                self.active_attempt_desc,
                self.committed_version,
                self.committed_cursor,
            )
            &&& self.active_attempt_base_slot < MAX_SNAPSHOT_SLOTS
            &&& self.active_attempt_cand_slot < MAX_SNAPSHOT_SLOTS
            &&& self.active_attempt_base_slot != self.active_attempt_cand_slot
            &&& self.active_attempt_cand_slot != self.active_slot
            &&& self.slots@[self.active_attempt_base_slot as int].occupied
            &&& !self.slots@[self.active_attempt_cand_slot as int].occupied
            &&& self.slots@[self.active_attempt_cand_slot as int].reader_refs == 0
        })
    }

    pub closed spec fn spec_auth_gen(self) -> u64 { self.auth_gen }
    pub closed spec fn spec_pub_id(self) -> u64 { self.pub_id }
    pub closed spec fn spec_lock_held(self) -> bool { self.lock_held }
    pub closed spec fn spec_active_slot(self) -> usize { self.active_slot }
    pub closed spec fn spec_committed_version(self) -> u64 { self.committed_version }
    pub closed spec fn spec_committed_cursor(self) -> u64 { self.committed_cursor }
    pub closed spec fn spec_has_committed_beat(self) -> bool { self.has_committed_beat }
    pub closed spec fn spec_last_committed_beat_id(self) -> u64 { self.last_committed_beat_id }
    pub closed spec fn spec_has_active_attempt(self) -> bool { self.has_active_attempt }
    pub closed spec fn spec_active_attempt_id(self) -> u64 { self.active_attempt_id }
    pub closed spec fn spec_active_attempt_desc(self) -> AttemptDescriptor { self.active_attempt_desc }
    pub closed spec fn spec_active_attempt_base_slot(self) -> usize { self.active_attempt_base_slot }
    pub closed spec fn spec_active_attempt_cand_slot(self) -> usize { self.active_attempt_cand_slot }
    pub closed spec fn spec_next_lease_id(self) -> u64 { self.next_lease_id }
    pub closed spec fn spec_next_attempt_id(self) -> u64 { self.next_attempt_id }

    pub open spec fn spec_is_already_committed_beat(self, beat_id: u64) -> bool {
        self.spec_has_committed_beat() && beat_id >= 1 && beat_id == self.spec_last_committed_beat_id()
    }

    pub open spec fn spec_same_pub_core(self, other: BeatPublisher) -> bool {
        &&& other.spec_auth_gen() == self.spec_auth_gen()
        &&& other.spec_pub_id() == self.spec_pub_id()
        &&& other.spec_active_slot() == self.spec_active_slot()
        &&& other.spec_committed_version() == self.spec_committed_version()
        &&& other.spec_committed_cursor() == self.spec_committed_cursor()
        &&& other.spec_has_committed_beat() == self.spec_has_committed_beat()
        &&& other.spec_last_committed_beat_id() == self.spec_last_committed_beat_id()
        &&& other.spec_has_active_attempt() == self.spec_has_active_attempt()
        &&& other.spec_active_attempt_id() == self.spec_active_attempt_id()
        &&& other.spec_active_attempt_desc() == self.spec_active_attempt_desc()
        &&& other.spec_active_attempt_base_slot() == self.spec_active_attempt_base_slot()
        &&& other.spec_active_attempt_cand_slot() == self.spec_active_attempt_cand_slot()
        &&& other.spec_next_attempt_id() == self.spec_next_attempt_id()
    }

    pub closed spec fn spec_slot_occupied(self, k: int) -> bool {
        0 <= k < MAX_SNAPSHOT_SLOTS && self.slots@[k].occupied
    }

    pub closed spec fn spec_slot_reader_refs(self, k: int) -> u32 {
        if 0 <= k < MAX_SNAPSHOT_SLOTS { self.slots@[k].reader_refs } else { 0u32 }
    }

    pub closed spec fn spec_slot_view(self, k: int) -> Option<SnapView> {
        if 0 <= k < MAX_SNAPSHOT_SLOTS && self.slots@[k].occupied {
            Some(spec_slot_to_view(k as usize, self.slots@[k]))
        } else {
            None
        }
    }

    pub closed spec fn spec_active_view(self) -> SnapView {
        spec_slot_to_view(self.active_slot, self.slots@[self.active_slot as int])
    }

    pub closed spec fn spec_pin_valid(self, pin: ReaderPin) -> bool {
        &&& pin.auth_gen == self.auth_gen
        &&& pin.pub_id == self.pub_id
        &&& (pin.lease_idx as int) < MAX_READER_LEASES
        &&& self.live_leases@[pin.lease_idx as int].active
        &&& self.live_leases@[pin.lease_idx as int].lease_id == pin.lease_id
        &&& self.live_leases@[pin.lease_idx as int].slot == pin.slot
        &&& self.live_leases@[pin.lease_idx as int].version == pin.version
        &&& self.live_leases@[pin.lease_idx as int].cursor == pin.cursor
    }

    pub closed spec fn spec_has_free_lease_slot(self) -> bool {
        exists|l: int| 0 <= l < MAX_READER_LEASES && !self.live_leases@[l].active
    }

    pub closed spec fn spec_has_free_cand_slot(self) -> bool {
        exists|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS
            && k != self.active_slot as int
            && self.slots@[k].reader_refs == 0
    }

    pub closed spec fn spec_slot_recyclable(self, k: int) -> bool {
        &&& 0 <= k < MAX_SNAPSHOT_SLOTS
        &&& k != self.active_slot as int
        &&& self.slots@[k].reader_refs == 0
        &&& (!self.has_active_attempt
            || (k != self.active_attempt_base_slot as int && k != self.active_attempt_cand_slot as int))
    }

    /// True iff `after` preserves every active lease entry from `self` and keeps the same `(auth_gen, pub_id)`.
    pub closed spec fn spec_all_leases_preserved(self, after: BeatPublisher) -> bool {
        &&& after.auth_gen == self.auth_gen
        &&& after.pub_id == self.pub_id
        &&& forall|l: int| 0 <= l < MAX_READER_LEASES && (#[trigger] self.live_leases@[l]).active ==>
            after.live_leases@[l] == self.live_leases@[l]
    }

    pub open spec fn spec_receipt_matches_active(self, rcpt: AttemptReceipt) -> bool {
        &&& self.spec_has_active_attempt()
        &&& !rcpt.spec_retired()
        &&& rcpt.spec_auth_gen() == self.spec_auth_gen()
        &&& rcpt.spec_pub_id() == self.spec_pub_id()
        &&& rcpt.spec_attempt_id() == self.spec_active_attempt_id()
        &&& rcpt.spec_desc() == self.spec_active_attempt_desc()
        &&& rcpt.spec_base_slot() == self.spec_active_attempt_base_slot()
        &&& rcpt.spec_cand_slot() == self.spec_active_attempt_cand_slot()
    }

    /// Exact ordered error-selection specification for `begin_attempt`.
    pub open spec fn spec_begin_attempt_err(self, desc: AttemptDescriptor) -> Option<PubErr> {
        if !self.spec_lock_held() {
            Some(PubErr::LockNotHeld)
        } else if desc.beat_id == 0 {
            Some(PubErr::InvalidBeatId)
        } else if self.spec_is_already_committed_beat(desc.beat_id) {
            None
        } else if self.spec_has_committed_beat() && desc.beat_id < self.spec_last_committed_beat_id() {
            Some(PubErr::StaleBeatId)
        } else if self.spec_has_active_attempt() {
            Some(PubErr::AttemptAlreadyActive)
        } else if self.spec_next_attempt_id() == u64::MAX {
            Some(PubErr::VersionOverflow)
        } else if desc.base_version != self.spec_committed_version()
            || desc.base_cursor != self.spec_committed_cursor()
        {
            Some(PubErr::BaseMismatch)
        } else if desc.target_cursor < self.spec_committed_cursor() {
            Some(PubErr::CursorRegression)
        } else if desc.expected_nrows > MAX_PUB_ROWS {
            Some(PubErr::InvalidShape)
        } else if spec_grant_err(desc.grant) is Some {
            spec_grant_err(desc.grant)
        } else if !self.spec_has_free_cand_slot() {
            Some(PubErr::NoFreeCandidateSlot)
        } else {
            None
        }
    }

    /// Acquire the single kernel lock serializing commit, active reads, pinning, and recycling.
    pub fn acquire_lock(&mut self) -> (res: Result<(), PubErr>)
        ensures
            res.is_ok() <==> !old(self).spec_lock_held(),
            match res {
                Ok(()) => {
                    &&& final(self).spec_lock_held()
                    &&& old(self).spec_same_pub_core(*final(self))
                    &&& final(self).spec_next_lease_id() == old(self).spec_next_lease_id()
                    &&& final(self).spec_active_view() == old(self).spec_active_view()
                    &&& old(self).spec_all_leases_preserved(*final(self))
                    &&& forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS ==> (
                        final(self).spec_slot_occupied(k) == old(self).spec_slot_occupied(k)
                        && final(self).spec_slot_view(k) == old(self).spec_slot_view(k)
                        && final(self).spec_slot_reader_refs(k) == old(self).spec_slot_reader_refs(k)
                    )
                }
                Err(e) => e == PubErr::LockContended && *final(self) == *old(self),
            },
    {
        proof { use_type_invariant(&*self); }
        if self.lock_held {
            return Err(PubErr::LockContended);
        }
        self.lock_held = true;
        Ok(())
    }

    /// Release the single kernel lock.
    pub fn release_lock(&mut self) -> (res: Result<(), PubErr>)
        ensures
            res.is_ok() <==> old(self).spec_lock_held(),
            match res {
                Ok(()) => {
                    &&& !final(self).spec_lock_held()
                    &&& old(self).spec_same_pub_core(*final(self))
                    &&& final(self).spec_next_lease_id() == old(self).spec_next_lease_id()
                    &&& final(self).spec_active_view() == old(self).spec_active_view()
                    &&& old(self).spec_all_leases_preserved(*final(self))
                    &&& forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS ==> (
                        final(self).spec_slot_occupied(k) == old(self).spec_slot_occupied(k)
                        && final(self).spec_slot_view(k) == old(self).spec_slot_view(k)
                        && final(self).spec_slot_reader_refs(k) == old(self).spec_slot_reader_refs(k)
                    )
                }
                Err(e) => e == PubErr::LockNotHeld && *final(self) == *old(self),
            },
    {
        proof { use_type_invariant(&*self); }
        if !self.lock_held {
            return Err(PubErr::LockNotHeld);
        }
        self.lock_held = false;
        Ok(())
    }

    /// Pin the currently active committed snapshot under the single kernel lock, minting a
    /// non-copyable linear `ReaderPin` backed by a unique tracked lease entry.
    pub fn pin_active_reader(&mut self) -> (res: Result<ReaderPin, PubErr>)
        ensures
            res.is_ok() <==> (
                old(self).spec_lock_held()
                && old(self).spec_next_lease_id() < u64::MAX
                && old(self).spec_has_free_lease_slot()
            ),
            match res {
                Ok(pin) => {
                    &&& final(self).spec_lock_held()
                    &&& old(self).spec_same_pub_core(*final(self))
                    &&& final(self).spec_next_lease_id() == old(self).spec_next_lease_id() + 1
                    &&& pin.spec_auth_gen() == old(self).spec_auth_gen()
                    &&& pin.spec_pub_id() == old(self).spec_pub_id()
                    &&& pin.spec_lease_id() == old(self).spec_next_lease_id()
                    &&& pin.spec_slot() == old(self).spec_active_slot()
                    &&& pin.spec_version() == old(self).spec_committed_version()
                    &&& pin.spec_cursor() == old(self).spec_committed_cursor()
                    &&& final(self).spec_pin_valid(pin)
                    &&& final(self).spec_slot_reader_refs(pin.spec_slot() as int)
                        == old(self).spec_slot_reader_refs(pin.spec_slot() as int) + 1
                    &&& forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS && k != pin.spec_slot() as int ==>
                        final(self).spec_slot_reader_refs(k) == old(self).spec_slot_reader_refs(k)
                    &&& final(self).spec_active_view() == old(self).spec_active_view()
                    &&& old(self).spec_all_leases_preserved(*final(self))
                    &&& forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS ==> (
                        final(self).spec_slot_occupied(k) == old(self).spec_slot_occupied(k)
                        && final(self).spec_slot_view(k) == old(self).spec_slot_view(k)
                    )
                }
                Err(e) => {
                    &&& *final(self) == *old(self)
                    &&& if !old(self).spec_lock_held() {
                        e == PubErr::LockNotHeld
                    } else if old(self).spec_next_lease_id() == u64::MAX {
                        e == PubErr::VersionOverflow
                    } else {
                        e == PubErr::NoFreeLeaseSlot
                    }
                }
            },
    {
        proof { use_type_invariant(&*self); }
        if !self.lock_held {
            return Err(PubErr::LockNotHeld);
        }
        if self.next_lease_id == u64::MAX {
            return Err(PubErr::VersionOverflow);
        }
        let mut free_idx: usize = MAX_READER_LEASES;
        let mut i: usize = 0;
        while i < MAX_READER_LEASES
            invariant
                0 <= i <= MAX_READER_LEASES,
                free_idx <= MAX_READER_LEASES,
                free_idx < MAX_READER_LEASES ==> !self.live_leases@[free_idx as int].active,
                free_idx == MAX_READER_LEASES ==>
                    forall|j: int| 0 <= j < i as int ==> self.live_leases@[j].active,
            decreases MAX_READER_LEASES - i,
        {
            if free_idx == MAX_READER_LEASES && !self.live_leases[i].active {
                free_idx = i;
            }
            i = i + 1;
        }
        if free_idx == MAX_READER_LEASES {
            proof {
                assert forall|l: int| 0 <= l < MAX_READER_LEASES implies self.live_leases@[l].active by {};
                assert(!self.spec_has_free_lease_slot());
            }
            return Err(PubErr::NoFreeLeaseSlot);
        }
        let s = self.active_slot;
        let lid = self.next_lease_id;
        let ver = self.slots[s].version;
        let cur = self.slots[s].cursor;
        proof {
            lemma_lease_count_bound(self.live_leases@, s as int, MAX_READER_LEASES as int);
        }
        let mut next_slots = self.slots;
        next_slots[s].reader_refs = next_slots[s].reader_refs + 1u32;
        let mut next_leases = self.live_leases;
        next_leases[free_idx] = LeaseEntry {
            active: true,
            lease_id: lid,
            slot: s,
            version: ver,
            cursor: cur,
        };
        proof {
            assert forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS implies
                (next_slots@[k].reader_refs as nat)
                    == spec_count_leases_for_slot(next_leases@, k, MAX_READER_LEASES as int)
            by {
                assert(self.slots@[k].nrows <= MAX_PUB_ROWS);
                lemma_lease_count_activate(
                    self.live_leases@, next_leases@, free_idx as int, s as int, k, MAX_READER_LEASES as int,
                );
            };
            assert forall|a: int, b: int|
                0 <= a < b < MAX_READER_LEASES
                    && next_leases@[a].active && next_leases@[b].active implies
                        next_leases@[a].lease_id != next_leases@[b].lease_id
            by {
                if a == free_idx as int {
                    assert(self.live_leases@[b].active);
                } else if b == free_idx as int {
                    assert(self.live_leases@[a].active);
                } else {
                    assert(self.live_leases@[a].active && self.live_leases@[b].active);
                }
            };
        }
        *self = BeatPublisher {
            auth_gen: self.auth_gen,
            pub_id: self.pub_id,
            lock_held: self.lock_held,
            slots: next_slots,
            live_leases: next_leases,
            next_lease_id: lid + 1u64,
            active_slot: self.active_slot,
            committed_version: self.committed_version,
            committed_cursor: self.committed_cursor,
            has_committed_beat: self.has_committed_beat,
            last_committed_beat_id: self.last_committed_beat_id,
            has_active_attempt: self.has_active_attempt,
            active_attempt_id: self.active_attempt_id,
            active_attempt_desc: self.active_attempt_desc,
            active_attempt_base_slot: self.active_attempt_base_slot,
            active_attempt_cand_slot: self.active_attempt_cand_slot,
            next_attempt_id: self.next_attempt_id,
        };
        Ok(ReaderPin {
            auth_gen: self.auth_gen,
            pub_id: self.pub_id,
            lease_id: lid,
            lease_idx: free_idx,
            slot: s,
            version: ver,
            cursor: cur,
        })
    }

    /// Consume and release a linear `ReaderPin` under the single kernel lock.
    /// On ANY rejection (`LockNotHeld`, `PublisherMismatch`, `PinMismatch`), returns the
    /// untouched `ReaderPin` alongside the error so the caller never loses a live lease.
    pub fn unpin_reader(&mut self, pin: ReaderPin) -> (res: Result<(), (ReaderPin, PubErr)>)
        ensures
            res.is_ok() <==> (old(self).spec_lock_held() && old(self).spec_pin_valid(pin)),
            match res {
                Ok(()) => {
                    &&& final(self).spec_lock_held()
                    &&& old(self).spec_same_pub_core(*final(self))
                    &&& final(self).spec_next_lease_id() == old(self).spec_next_lease_id()
                    &&& !final(self).spec_pin_valid(pin)
                    &&& final(self).spec_slot_reader_refs(pin.spec_slot() as int)
                        == old(self).spec_slot_reader_refs(pin.spec_slot() as int) - 1
                    &&& forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS && k != pin.spec_slot() as int ==>
                        final(self).spec_slot_reader_refs(k) == old(self).spec_slot_reader_refs(k)
                    &&& final(self).spec_active_view() == old(self).spec_active_view()
                    &&& forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS ==> (
                        final(self).spec_slot_occupied(k) == old(self).spec_slot_occupied(k)
                        && final(self).spec_slot_view(k) == old(self).spec_slot_view(k)
                    )
                    &&& forall|other: ReaderPin|
                        old(self).spec_pin_valid(other) && other.spec_lease_id() != pin.spec_lease_id() ==>
                            final(self).spec_pin_valid(other)
                }
                Err((ret_pin, err)) => {
                    &&& ret_pin == pin
                    &&& *final(self) == *old(self)
                    &&& if !old(self).spec_lock_held() {
                        err == PubErr::LockNotHeld
                    } else if pin.spec_auth_gen() != old(self).spec_auth_gen()
                        || pin.spec_pub_id() != old(self).spec_pub_id()
                    {
                        err == PubErr::PublisherMismatch
                    } else {
                        err == PubErr::PinMismatch
                    }
                }
            },
    {
        proof { use_type_invariant(&*self); }
        if !self.lock_held {
            return Err((pin, PubErr::LockNotHeld));
        }
        if pin.auth_gen != self.auth_gen || pin.pub_id != self.pub_id {
            return Err((pin, PubErr::PublisherMismatch));
        }
        if pin.lease_idx >= MAX_READER_LEASES {
            return Err((pin, PubErr::PinMismatch));
        }
        let le = self.live_leases[pin.lease_idx];
        if !le.active
            || le.lease_id != pin.lease_id
            || le.slot != pin.slot
            || le.version != pin.version
            || le.cursor != pin.cursor
        {
            return Err((pin, PubErr::PinMismatch));
        }
        proof {
            lemma_lease_active_implies_count_pos(
                self.live_leases@, pin.lease_idx as int, pin.slot as int, MAX_READER_LEASES as int,
            );
        }
        let mut next_slots = self.slots;
        next_slots[pin.slot].reader_refs = next_slots[pin.slot].reader_refs - 1u32;
        let mut next_leases = self.live_leases;
        next_leases[pin.lease_idx] = LeaseEntry::empty();
        proof {
            assert forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS implies
                (next_slots@[k].reader_refs as nat)
                    == spec_count_leases_for_slot(next_leases@, k, MAX_READER_LEASES as int)
            by {
                assert(self.slots@[k].nrows <= MAX_PUB_ROWS);
                lemma_lease_count_deactivate(
                    self.live_leases@, next_leases@, pin.lease_idx as int, pin.slot as int, k, MAX_READER_LEASES as int,
                );
            };
        }
        *self = BeatPublisher {
            auth_gen: self.auth_gen,
            pub_id: self.pub_id,
            lock_held: self.lock_held,
            slots: next_slots,
            live_leases: next_leases,
            next_lease_id: self.next_lease_id,
            active_slot: self.active_slot,
            committed_version: self.committed_version,
            committed_cursor: self.committed_cursor,
            has_committed_beat: self.has_committed_beat,
            last_committed_beat_id: self.last_committed_beat_id,
            has_active_attempt: self.has_active_attempt,
            active_attempt_id: self.active_attempt_id,
            active_attempt_desc: self.active_attempt_desc,
            active_attempt_base_slot: self.active_attempt_base_slot,
            active_attempt_cand_slot: self.active_attempt_cand_slot,
            next_attempt_id: self.next_attempt_id,
        };
        Ok(())
    }

    /// Read a pinned immutable snapshot by borrowing `&ReaderPin`.
    /// Note: in multi-threaded / multi-core deployments, concurrent calls alongside publisher
    /// mutation require immutable backing storage for pinned slots (e.g., host `Arc<SnapView>`
    /// or kernel immutable physical frames released only after `recycle_retired_slot`).
    pub fn read_pinned(&self, pin: &ReaderPin) -> (out: Option<SnapView>)
        ensures
            out.is_some() <==> self.spec_pin_valid(*pin),
            out.is_some() ==> out == self.spec_slot_view(pin.spec_slot() as int),
    {
        proof { use_type_invariant(self); }
        if pin.auth_gen != self.auth_gen || pin.pub_id != self.pub_id || pin.lease_idx >= MAX_READER_LEASES {
            return None;
        }
        let le = self.live_leases[pin.lease_idx];
        if !le.active
            || le.lease_id != pin.lease_id
            || le.slot != pin.slot
            || le.version != pin.version
            || le.cursor != pin.cursor
        {
            return None;
        }
        let s = self.slots[pin.slot];
        Some(SnapView {
            slot: pin.slot,
            version: s.version,
            cursor: s.cursor,
            beat_id: s.beat_id,
            program_ver: s.program_ver,
            nrows: s.nrows,
            ncols: s.ncols,
            cols: s.cols,
            scalar_export: s.scalar_export,
        })
    }

    /// Read the currently active committed snapshot (requires holding the single kernel lock).
    pub fn read_active(&self) -> (out: Result<SnapView, PubErr>)
        ensures
            out.is_ok() <==> self.spec_lock_held(),
            match out {
                Ok(v) => v == self.spec_active_view(),
                Err(e) => e == PubErr::LockNotHeld,
            },
    {
        proof { use_type_invariant(self); }
        if !self.lock_held {
            return Err(PubErr::LockNotHeld);
        }
        let idx = self.active_slot;
        let s = self.slots[idx];
        Ok(SnapView {
            slot: idx,
            version: s.version,
            cursor: s.cursor,
            beat_id: s.beat_id,
            program_ver: s.program_ver,
            nrows: s.nrows,
            ncols: s.ncols,
            cols: s.cols,
            scalar_export: s.scalar_export,
        })
    }

    pub fn auth_gen(&self) -> (v: u64) ensures v == self.spec_auth_gen() { self.auth_gen }
    pub fn pub_id(&self) -> (v: u64) ensures v == self.spec_pub_id() { self.pub_id }
    pub fn active_slot(&self) -> (v: usize) ensures v == self.spec_active_slot() { self.active_slot }
    pub fn committed_version(&self) -> (v: u64) ensures v == self.spec_committed_version() { self.committed_version }
    pub fn committed_cursor(&self) -> (v: u64) ensures v == self.spec_committed_cursor() { self.committed_cursor }
    pub fn has_active_attempt(&self) -> (v: bool) ensures v == self.spec_has_active_attempt() { self.has_active_attempt }

    /// Recycle a retired snapshot slot ONLY if it is not active, has zero pinned readers,
    /// and is not referenced by an in-flight attempt.
    pub fn recycle_retired_slot(&mut self, slot: usize) -> (res: Result<(), PubErr>)
        ensures
            res.is_ok() <==> (old(self).spec_lock_held() && old(self).spec_slot_recyclable(slot as int)),
            match res {
                Ok(()) => {
                    &&& final(self).spec_lock_held()
                    &&& old(self).spec_same_pub_core(*final(self))
                    &&& final(self).spec_next_lease_id() == old(self).spec_next_lease_id()
                    &&& !final(self).spec_slot_occupied(slot as int)
                    &&& final(self).spec_slot_reader_refs(slot as int) == 0
                    &&& final(self).spec_active_view() == old(self).spec_active_view()
                    &&& old(self).spec_all_leases_preserved(*final(self))
                    &&& forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS && k != slot as int ==> (
                        final(self).spec_slot_occupied(k) == old(self).spec_slot_occupied(k)
                        && final(self).spec_slot_view(k) == old(self).spec_slot_view(k)
                        && final(self).spec_slot_reader_refs(k) == old(self).spec_slot_reader_refs(k)
                    )
                }
                Err(e) => {
                    &&& *final(self) == *old(self)
                    &&& if !old(self).spec_lock_held() {
                        e == PubErr::LockNotHeld
                    } else {
                        e == PubErr::SlotInUseOrPinned
                    }
                }
            },
    {
        proof { use_type_invariant(&*self); }
        if !self.lock_held {
            return Err(PubErr::LockNotHeld);
        }
        if slot >= MAX_SNAPSHOT_SLOTS
            || slot == self.active_slot
            || self.slots[slot].reader_refs != 0
            || (self.has_active_attempt
                && (slot == self.active_attempt_base_slot || slot == self.active_attempt_cand_slot))
        {
            return Err(PubErr::SlotInUseOrPinned);
        }
        proof {
            assert forall|l: int| 0 <= l < MAX_READER_LEASES && self.live_leases@[l].active implies
                self.live_leases@[l].slot != slot
            by {
                if self.live_leases@[l].slot == slot {
                    lemma_lease_active_implies_count_pos(
                        self.live_leases@, l, slot as int, MAX_READER_LEASES as int,
                    );
                }
            };
        }
        self.slots[slot] = SnapSlot::empty();
        Ok(())
    }

    /// Begin a beat attempt under the single kernel lock AND exclusively mint its single-use
    /// page-aligned `AttemptCap` bound to the complete `AttemptDescriptor`:
    /// - Checks `AlreadyCommitted` FIRST (returning `Ok(AlreadyCommitted)` with ZERO mutation
    ///   even if another later attempt is active!).
    /// - Validates non-zero monotonic `beat_id`, no active attempt, base `(version, cursor)` match,
    ///   non-regressing `target_cursor`, bounded `expected_nrows`, valid disjoint `AttemptPageGrant`
    ///   (including `declared_out_count <= MAX_PUB_COLS`), and a free unpinned candidate slot.
    pub fn begin_attempt(
        &mut self,
        desc: &AttemptDescriptor,
    ) -> (res: Result<BeginOutcome, PubErr>)
        ensures
            match res {
                Ok(BeginOutcome::AlreadyCommitted { version, cursor }) => {
                    &&& old(self).spec_begin_attempt_err(*desc) is None
                    &&& old(self).spec_lock_held()
                    &&& old(self).spec_is_already_committed_beat(desc.beat_id)
                    &&& version == old(self).spec_committed_version()
                    &&& cursor == old(self).spec_committed_cursor()
                    &&& *final(self) == *old(self)
                }
                Ok(BeginOutcome::Started { cap, base_version, base_cursor }) => {
                    &&& old(self).spec_begin_attempt_err(*desc) is None
                    &&& old(self).spec_lock_held()
                    &&& !old(self).spec_is_already_committed_beat(desc.beat_id)
                    &&& (!old(self).spec_has_committed_beat() || desc.beat_id > old(self).spec_last_committed_beat_id())
                    &&& !old(self).spec_has_active_attempt()
                    &&& old(self).spec_next_attempt_id() < u64::MAX
                    &&& spec_desc_valid_for_base(*desc, old(self).spec_committed_version(), old(self).spec_committed_cursor())
                    &&& old(self).spec_has_free_cand_slot()
                    &&& final(self).spec_lock_held()
                    &&& final(self).spec_auth_gen() == old(self).spec_auth_gen()
                    &&& final(self).spec_pub_id() == old(self).spec_pub_id()
                    &&& final(self).spec_has_active_attempt()
                    &&& final(self).spec_next_attempt_id() == old(self).spec_next_attempt_id() + 1
                    &&& final(self).spec_next_lease_id() == old(self).spec_next_lease_id()
                    &&& cap.spec_auth_gen() == old(self).spec_auth_gen()
                    &&& cap.spec_pub_id() == old(self).spec_pub_id()
                    &&& cap.spec_attempt_id() == old(self).spec_next_attempt_id()
                    &&& cap.spec_base_slot() == old(self).spec_active_slot()
                    &&& cap.spec_cand_slot() != cap.spec_base_slot()
                    &&& cap.spec_desc() == *desc
                    &&& cap.spec_phase() == AttemptPhase::Pending
                    &&& final(self).spec_active_attempt_id() == cap.spec_attempt_id()
                    &&& final(self).spec_active_attempt_desc() == *desc
                    &&& final(self).spec_active_attempt_base_slot() == cap.spec_base_slot()
                    &&& final(self).spec_active_attempt_cand_slot() == cap.spec_cand_slot()
                    &&& base_version == old(self).spec_committed_version()
                    &&& base_cursor == old(self).spec_committed_cursor()
                    &&& final(self).spec_active_slot() == old(self).spec_active_slot()
                    &&& final(self).spec_committed_version() == old(self).spec_committed_version()
                    &&& final(self).spec_committed_cursor() == old(self).spec_committed_cursor()
                    &&& final(self).spec_has_committed_beat() == old(self).spec_has_committed_beat()
                    &&& final(self).spec_last_committed_beat_id() == old(self).spec_last_committed_beat_id()
                    &&& final(self).spec_active_view() == old(self).spec_active_view()
                    &&& old(self).spec_all_leases_preserved(*final(self))
                    &&& forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS && k != cap.spec_cand_slot() as int ==> (
                        final(self).spec_slot_occupied(k) == old(self).spec_slot_occupied(k)
                        && final(self).spec_slot_view(k) == old(self).spec_slot_view(k)
                        && final(self).spec_slot_reader_refs(k) == old(self).spec_slot_reader_refs(k)
                    )
                }
                Err(e) => {
                    &&& *final(self) == *old(self)
                    &&& old(self).spec_begin_attempt_err(*desc) == Some(e)
                }
            },
    {
        proof { use_type_invariant(&*self); }
        if !self.lock_held {
            return Err(PubErr::LockNotHeld);
        }
        if desc.beat_id == 0 {
            return Err(PubErr::InvalidBeatId);
        }
        // Priority 1: idempotent post-commit ack BEFORE concurrent-attempt rejection!
        if self.has_committed_beat {
            if desc.beat_id == self.last_committed_beat_id {
                return Ok(BeginOutcome::AlreadyCommitted {
                    version: self.committed_version,
                    cursor: self.committed_cursor,
                });
            }
            if desc.beat_id < self.last_committed_beat_id {
                return Err(PubErr::StaleBeatId);
            }
        }
        if self.has_active_attempt {
            return Err(PubErr::AttemptAlreadyActive);
        }
        if self.next_attempt_id == u64::MAX {
            return Err(PubErr::VersionOverflow);
        }
        if desc.base_version != self.committed_version || desc.base_cursor != self.committed_cursor {
            return Err(PubErr::BaseMismatch);
        }
        if desc.target_cursor < self.committed_cursor {
            return Err(PubErr::CursorRegression);
        }
        if desc.expected_nrows > MAX_PUB_ROWS {
            return Err(PubErr::InvalidShape);
        }
        validate_page_grant(&desc.grant)?;

        let mut found: usize = MAX_SNAPSHOT_SLOTS;
        let mut i: usize = 0;
        while i < MAX_SNAPSHOT_SLOTS
            invariant
                0 <= i <= MAX_SNAPSHOT_SLOTS,
                found <= MAX_SNAPSHOT_SLOTS,
                found < MAX_SNAPSHOT_SLOTS ==> (
                    found != self.active_slot && self.slots@[found as int].reader_refs == 0
                ),
                found == MAX_SNAPSHOT_SLOTS ==> forall|j: int| 0 <= j < i as int ==> (
                    j == self.active_slot as int || self.slots@[j].reader_refs > 0
                ),
            decreases MAX_SNAPSHOT_SLOTS - i,
        {
            if found == MAX_SNAPSHOT_SLOTS && i != self.active_slot && self.slots[i].reader_refs == 0 {
                found = i;
            }
            i = i + 1;
        }
        if found == MAX_SNAPSHOT_SLOTS {
            proof {
                assert forall|j: int| 0 <= j < MAX_SNAPSHOT_SLOTS implies
                    (j == self.active_slot as int || self.slots@[j].reader_refs > 0) by {};
                assert(!self.spec_has_free_cand_slot());
            }
            return Err(PubErr::NoFreeCandidateSlot);
        }
        proof {
            assert forall|l: int| 0 <= l < MAX_READER_LEASES && self.live_leases@[l].active implies
                self.live_leases@[l].slot != found
            by {
                if self.live_leases@[l].slot == found {
                    lemma_lease_active_implies_count_pos(
                        self.live_leases@, l, found as int, MAX_READER_LEASES as int,
                    );
                }
            };
        }
        let aid = self.next_attempt_id;
        let bslot = self.active_slot;
        let bver = self.committed_version;
        let bcur = self.committed_cursor;
        let mut next_slots = self.slots;
        next_slots[found] = SnapSlot::empty();
        *self = BeatPublisher {
            auth_gen: self.auth_gen,
            pub_id: self.pub_id,
            lock_held: self.lock_held,
            slots: next_slots,
            live_leases: self.live_leases,
            next_lease_id: self.next_lease_id,
            active_slot: self.active_slot,
            committed_version: self.committed_version,
            committed_cursor: self.committed_cursor,
            has_committed_beat: self.has_committed_beat,
            last_committed_beat_id: self.last_committed_beat_id,
            has_active_attempt: true,
            active_attempt_id: aid,
            active_attempt_desc: *desc,
            active_attempt_base_slot: bslot,
            active_attempt_cand_slot: found,
            next_attempt_id: aid + 1u64,
        };
        let cap = AttemptCap {
            auth_gen: self.auth_gen,
            pub_id: self.pub_id,
            attempt_id: aid,
            base_slot: bslot,
            cand_slot: found,
            desc: *desc,
            phase: AttemptPhase::Pending,
        };
        Ok(BeginOutcome::Started {
            cap,
            base_version: bver,
            base_cursor: bcur,
        })
    }

    /// Single atomic publication / withhold switch under the single kernel lock.
    /// Derives EVERY commit/withhold input exclusively from the linear `AttemptReceipt`:
    /// - Checks `lock_held`, `receipt.pub_id == self.pub_id`, and `AlreadyCommitted` FIRST
    ///   (returning `Ok(AlreadyCommitted)` with ZERO mutation even if a later attempt is active!).
    /// - Requires an unretired `AttemptReceipt` matching the active attempt's exact `attempt_id`,
    ///   complete `AttemptDescriptor`, `base_slot`, and `cand_slot`.
    /// - `fuel_exhausted`: ALWAYS withholds (`WithheldFuelExhausted`, NO `allow_partial`).
    /// - `interrupted`: ALWAYS withholds (`WithheldInterrupted`).
    /// - Clean commit: installs the receipt's pre-masked declared table & scalar export into
    ///   `cand_slot`, flips `active_slot`, advances version by 1 and cursor to `desc.target_cursor`,
    ///   and permanently retires `receipt`.
    pub fn publish_or_withhold_attempt(
        &mut self,
        receipt: &mut AttemptReceipt,
    ) -> (res: Result<PublishOutcome, PubErr>)
        ensures
            match res {
                Ok(PublishOutcome::AlreadyCommitted { version, cursor }) => {
                    &&& old(self).spec_lock_held()
                    &&& old(receipt).spec_auth_gen() == old(self).spec_auth_gen()
                    &&& old(receipt).spec_pub_id() == old(self).spec_pub_id()
                    &&& old(self).spec_is_already_committed_beat(old(receipt).spec_desc().beat_id)
                    &&& version == old(self).spec_committed_version()
                    &&& cursor == old(self).spec_committed_cursor()
                    &&& *final(self) == *old(self)
                    &&& *final(receipt) == *old(receipt)
                }
                Ok(PublishOutcome::WithheldFuelExhausted) => {
                    &&& old(self).spec_lock_held()
                    &&& !old(self).spec_is_already_committed_beat(old(receipt).spec_desc().beat_id)
                    &&& old(self).spec_receipt_matches_active(*old(receipt))
                    &&& old(receipt).spec_fuel_exhausted()
                    &&& final(receipt).spec_retired()
                    &&& final(receipt).spec_same_payload(*old(receipt))
                    &&& final(self).spec_lock_held()
                    &&& final(self).spec_auth_gen() == old(self).spec_auth_gen()
                    &&& final(self).spec_pub_id() == old(self).spec_pub_id()
                    &&& !final(self).spec_has_active_attempt()
                    &&& final(self).spec_next_attempt_id() == old(self).spec_next_attempt_id()
                    &&& final(self).spec_next_lease_id() == old(self).spec_next_lease_id()
                    &&& final(self).spec_active_slot() == old(self).spec_active_slot()
                    &&& final(self).spec_committed_version() == old(self).spec_committed_version()
                    &&& final(self).spec_committed_cursor() == old(self).spec_committed_cursor()
                    &&& final(self).spec_has_committed_beat() == old(self).spec_has_committed_beat()
                    &&& final(self).spec_last_committed_beat_id() == old(self).spec_last_committed_beat_id()
                    &&& final(self).spec_active_view() == old(self).spec_active_view()
                    &&& old(self).spec_all_leases_preserved(*final(self))
                    &&& forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS ==> (
                        final(self).spec_slot_occupied(k) == old(self).spec_slot_occupied(k)
                        && final(self).spec_slot_view(k) == old(self).spec_slot_view(k)
                        && final(self).spec_slot_reader_refs(k) == old(self).spec_slot_reader_refs(k)
                    )
                }
                Ok(PublishOutcome::WithheldInterrupted) => {
                    &&& old(self).spec_lock_held()
                    &&& !old(self).spec_is_already_committed_beat(old(receipt).spec_desc().beat_id)
                    &&& old(self).spec_receipt_matches_active(*old(receipt))
                    &&& !old(receipt).spec_fuel_exhausted()
                    &&& old(receipt).spec_interrupted()
                    &&& final(receipt).spec_retired()
                    &&& final(receipt).spec_same_payload(*old(receipt))
                    &&& final(self).spec_lock_held()
                    &&& final(self).spec_auth_gen() == old(self).spec_auth_gen()
                    &&& final(self).spec_pub_id() == old(self).spec_pub_id()
                    &&& !final(self).spec_has_active_attempt()
                    &&& final(self).spec_next_attempt_id() == old(self).spec_next_attempt_id()
                    &&& final(self).spec_next_lease_id() == old(self).spec_next_lease_id()
                    &&& final(self).spec_active_slot() == old(self).spec_active_slot()
                    &&& final(self).spec_committed_version() == old(self).spec_committed_version()
                    &&& final(self).spec_committed_cursor() == old(self).spec_committed_cursor()
                    &&& final(self).spec_has_committed_beat() == old(self).spec_has_committed_beat()
                    &&& final(self).spec_last_committed_beat_id() == old(self).spec_last_committed_beat_id()
                    &&& final(self).spec_active_view() == old(self).spec_active_view()
                    &&& old(self).spec_all_leases_preserved(*final(self))
                    &&& forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS ==> (
                        final(self).spec_slot_occupied(k) == old(self).spec_slot_occupied(k)
                        && final(self).spec_slot_view(k) == old(self).spec_slot_view(k)
                        && final(self).spec_slot_reader_refs(k) == old(self).spec_slot_reader_refs(k)
                    )
                }
                Ok(PublishOutcome::Published { slot, version, cursor }) => {
                    &&& old(self).spec_lock_held()
                    &&& !old(self).spec_is_already_committed_beat(old(receipt).spec_desc().beat_id)
                    &&& old(self).spec_receipt_matches_active(*old(receipt))
                    &&& !old(receipt).spec_fuel_exhausted()
                    &&& !old(receipt).spec_interrupted()
                    &&& old(self).spec_committed_version() < u64::MAX
                    &&& final(receipt).spec_retired()
                    &&& final(receipt).spec_same_payload(*old(receipt))
                    &&& final(self).spec_lock_held()
                    &&& final(self).spec_auth_gen() == old(self).spec_auth_gen()
                    &&& final(self).spec_pub_id() == old(self).spec_pub_id()
                    &&& !final(self).spec_has_active_attempt()
                    &&& final(self).spec_next_attempt_id() == old(self).spec_next_attempt_id()
                    &&& final(self).spec_next_lease_id() == old(self).spec_next_lease_id()
                    &&& slot == old(self).spec_active_attempt_cand_slot()
                    &&& final(self).spec_active_slot() == slot
                    &&& version == old(self).spec_committed_version() + 1
                    &&& final(self).spec_committed_version() == version
                    &&& cursor == old(receipt).spec_desc().target_cursor
                    &&& cursor >= old(self).spec_committed_cursor()
                    &&& final(self).spec_committed_cursor() == cursor
                    &&& final(self).spec_has_committed_beat()
                    &&& final(self).spec_last_committed_beat_id() == old(receipt).spec_desc().beat_id
                    &&& final(self).spec_active_view().beat_id == old(receipt).spec_desc().beat_id
                    &&& final(self).spec_active_view().program_ver == old(receipt).spec_desc().program_ver
                    &&& final(self).spec_active_view().nrows == old(receipt).spec_nrows()
                    &&& final(self).spec_active_view().ncols == old(receipt).spec_ncols()
                    &&& final(self).spec_active_view().cols == old(receipt).spec_cols()
                    &&& final(self).spec_active_view().scalar_export == old(receipt).spec_scalar_export()
                    &&& old(self).spec_all_leases_preserved(*final(self))
                    &&& forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS && k != slot as int ==> (
                        final(self).spec_slot_occupied(k) == old(self).spec_slot_occupied(k)
                        && final(self).spec_slot_view(k) == old(self).spec_slot_view(k)
                        && final(self).spec_slot_reader_refs(k) == old(self).spec_slot_reader_refs(k)
                    )
                }
                Err(e) => {
                    &&& *final(self) == *old(self)
                    &&& *final(receipt) == *old(receipt)
                    &&& !(old(self).spec_lock_held()
                        && old(receipt).spec_auth_gen() == old(self).spec_auth_gen()
                        && old(receipt).spec_pub_id() == old(self).spec_pub_id()
                        && old(self).spec_is_already_committed_beat(old(receipt).spec_desc().beat_id))
                    &&& if !old(self).spec_lock_held() {
                        e == PubErr::LockNotHeld
                    } else if old(receipt).spec_auth_gen() != old(self).spec_auth_gen()
                        || old(receipt).spec_pub_id() != old(self).spec_pub_id()
                    {
                        e == PubErr::PublisherMismatch
                    } else if !old(self).spec_has_active_attempt() {
                        e == PubErr::NoActiveAttempt
                    } else if old(receipt).spec_retired() {
                        e == PubErr::ReceiptRetired
                    } else if !old(self).spec_receipt_matches_active(*old(receipt)) {
                        e == PubErr::AttemptMismatch
                    } else {
                        !old(receipt).spec_fuel_exhausted()
                            && !old(receipt).spec_interrupted()
                            && old(self).spec_committed_version() == u64::MAX
                            && e == PubErr::VersionOverflow
                    }
                }
            },
    {
        proof {
            use_type_invariant(&*self);
            use_type_invariant(&*receipt);
        }
        if !self.lock_held {
            return Err(PubErr::LockNotHeld);
        }
        if receipt.auth_gen != self.auth_gen || receipt.pub_id != self.pub_id {
            return Err(PubErr::PublisherMismatch);
        }
        // Priority 1: idempotent post-commit ack (even if a later attempt B is active!).
        if self.has_committed_beat && receipt.desc.beat_id == self.last_committed_beat_id {
            return Ok(PublishOutcome::AlreadyCommitted {
                version: self.committed_version,
                cursor: self.committed_cursor,
            });
        }
        if !self.has_active_attempt {
            return Err(PubErr::NoActiveAttempt);
        }
        if receipt.retired {
            return Err(PubErr::ReceiptRetired);
        }
        if receipt.attempt_id != self.active_attempt_id
            || !desc_eq(&receipt.desc, &self.active_attempt_desc)
            || receipt.base_slot != self.active_attempt_base_slot
            || receipt.cand_slot != self.active_attempt_cand_slot
        {
            return Err(PubErr::AttemptMismatch);
        }
        // Strict withhold on deterministic fuel exhaustion (NO allow_partial!)
        if receipt.fuel_exhausted {
            self.has_active_attempt = false;
            receipt.retired = true;
            return Ok(PublishOutcome::WithheldFuelExhausted);
        }
        // Strict withhold on transient interruption before atomic root switch
        if receipt.interrupted {
            self.has_active_attempt = false;
            receipt.retired = true;
            return Ok(PublishOutcome::WithheldInterrupted);
        }
        if self.committed_version == u64::MAX {
            return Err(PubErr::VersionOverflow);
        }
        let cand = self.active_attempt_cand_slot;
        let next_ver = self.committed_version + 1u64;
        let next_cur = receipt.desc.target_cursor;
        let beat_id = receipt.desc.beat_id;
        let prog_ver = receipt.desc.program_ver;
        let mut next_slots = self.slots;
        next_slots[cand] = SnapSlot {
            occupied: true,
            version: next_ver,
            cursor: next_cur,
            beat_id,
            program_ver: prog_ver,
            nrows: receipt.nrows,
            ncols: receipt.ncols,
            cols: receipt.cols,
            scalar_export: receipt.scalar_export,
            reader_refs: 0,
        };
        *self = BeatPublisher {
            auth_gen: self.auth_gen,
            pub_id: self.pub_id,
            lock_held: self.lock_held,
            slots: next_slots,
            live_leases: self.live_leases,
            next_lease_id: self.next_lease_id,
            active_slot: cand,
            committed_version: next_ver,
            committed_cursor: next_cur,
            has_committed_beat: true,
            last_committed_beat_id: beat_id,
            has_active_attempt: false,
            active_attempt_id: 0,
            active_attempt_desc: AttemptDescriptor::empty(),
            active_attempt_base_slot: 0,
            active_attempt_cand_slot: 0,
            next_attempt_id: self.next_attempt_id,
        };
        receipt.retired = true;
        Ok(PublishOutcome::Published {
            slot: cand,
            version: next_ver,
            cursor: next_cur,
        })
    }
}

/// Theorem 6 (Non-Tautological Pinned Reader Immutability & Lifetime Preservation):
/// Derives `after.spec_pin_valid(pin)` directly from `before.spec_all_leases_preserved(*after)`
/// (never assuming `after.spec_pin_valid(pin)`), proves `pin.spec_slot() != touched_slot`
/// for any unpinned candidate or recycled slot, and proves the pinned reader observes the
/// exact same `SnapView` across the transition.
pub proof fn lemma_pinned_reader_immutable(
    tracked before: &BeatPublisher,
    tracked after: &BeatPublisher,
    pin: ReaderPin,
    touched_slot: int,
)
    requires
        before.spec_pin_valid(pin),
        before.spec_all_leases_preserved(*after),
        0 <= touched_slot < MAX_SNAPSHOT_SLOTS,
        before.spec_slot_reader_refs(touched_slot) == 0,
        forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS && k != touched_slot ==>
            after.spec_slot_view(k) == before.spec_slot_view(k),
    ensures
        pin.spec_slot() as int != touched_slot,
        after.spec_pin_valid(pin),
        after.spec_slot_view(pin.spec_slot() as int) == before.spec_slot_view(pin.spec_slot() as int),
        after.spec_slot_view(pin.spec_slot() as int).is_some(),
{
    use_type_invariant(before);
    use_type_invariant(after);
    assert(before.live_leases@[pin.lease_idx as int].active);
    assert(after.live_leases@[pin.lease_idx as int] == before.live_leases@[pin.lease_idx as int]);
    lemma_lease_active_implies_count_pos(
        before.live_leases@, pin.lease_idx as int, pin.slot as int, MAX_READER_LEASES as int,
    );
}

} // verus!
