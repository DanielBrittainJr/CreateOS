//! CreateOS v2 — Top-Level Compositional System Isolation, Concrete x86-64 Refinement,
//! and Whole-Beat / Multi-Beat Architectural Non-Interference (`verified/system_isolation.rs`).
//!
//! Directly composes CreateOS's five verified runtime & compiler crates:
//!   - `cap_pt`     (`RegionList`, `FrameType`, `allowed_rights_spec`, `theorem_hardware_kpti_noninterference`)
//!   - `validator`  (`LiveSwapSlot`, `spec_stream_valid`, `spec_stream_branches_aligned`, `spec_block_digest`)
//!   - `sched`      (`BeatScheduler`, `DomainEntry`, `SlotExitKind`, `SlotVerdict`, torn-column & quarantine barriers)
//!   - `block_ir`   (`BlockIr`, `TableState`, `interp_block`, `eval_block`, `lemma_determinism`, `lemma_confinement_and_frame`)
//!   - `block_emit` (`EmittedBlock`, `emit_block_x86`, `spec_emit_block`, `spec_exec_x86`, `lemma_spec_emit_exec_refines_ir_arb`)
//!
//! 100% Verus-proved `#![no_std]` pure Rust:
//!   - ZERO `unsafe`, ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `broadcast`, ZERO floats
//!   - 100% Gate 8 total public API (ZERO `requires` on any `pub` exec fn; all `SysState` fields private)
//!
//! ============================================================================
//! EXPLICIT HARDWARE, FIRMWARE, HAL & COMPILER TCB BOUNDARY (NOT PROVED HERE)
//! ============================================================================
//! These theorems prove architectural non-interference, spatial/code-authenticity coherence,
//! and bit-exact emitted x86-64 byte-semantics refinement for all verified transitions.
//! The following external layers remain explicitly in the Trusted Computing Base (TCB):
//!   1. Silicon & Microarchitecture: Intel x86-64 ISA execution, microcode (Gate 9 enforces
//!      eIBRS/RRSBA_DIS_S/BHI_DIS_S/MD_CLEAR/P-core and logs MSR 0x8B revision for BPI),
//!      unmodeled physical timing/cache/power side channels, and future SMP/E-core bringup.
//!   2. Firmware & Platform Root of Trust: UEFI Boot Services, ACPI DMAR/MCFG tables,
//!      SMM/SMRAM, Intel Boot Guard, and hardware VT-d silicon translation engines.
//!   3. Layer 1 HAL (`kernel/hal`): ~294 lines of assembly & unsafe Rust bridging `CR3`,
//!      KPTI `.kpti` trampoline (`VERW`, 32-call RSB stuff, `XRSTOR`), LAPIC timer, and VT-d MMIO.
//!   4. Toolchain & Verifier: pinned `rustc 1.99.1`, `rust-lld`, Verus `0.2026.11.02`, and
//!      Z3 `4.16.0` (hash-pinned by Gate 1 and audited by Gate 2b anti-vacuity/mutation canaries).

#![no_std]

extern crate cap_pt;
extern crate sha256;
extern crate validator;
extern crate sched;
extern crate sys_gov;
extern crate block_ir;
extern crate block_emit;

use sha256::{sha256_bytes, spec_sha256, Sha256Digest};

use vstd::prelude::*;

use block_emit::{
    emit_block_x86, init_x86_state_arb, lemma_spec_emit_exec_refines_ir_arb,
    lemma_spec_emit_validator_admitted, spec_block_steps, spec_emit_block, spec_exec_x86,
    EmittedBlock,
};
use block_ir::{
    col_in_mask, eval_block, interp_block, lemma_confinement_and_frame, lemma_determinism,
    table_eq_on_mask, table_wf, BlockIr, ExprNode, TableState, MAX_COLS, MAX_NODES, MAX_ROWS,
};
use cap_pt::{
    address_space_refines_view, allowed_rights_spec, canonical_pte_spec, domain_can_read_col,
    theorem_hardware_kpti_noninterference, theorem_walk_4level_kpti_isolation, walk_4level,
    walk_4level_status, FrameType, RegionList, WalkStatus, MAX_PFN_39, MAX_REGIONS,
};
use sched::{
    dep_in_mask, finish_slot_next_entry_spec, lemma_can_dispatch_depends_on_self_and_deps,
    lemma_dag_acyclic, lemma_torn_producer_blocks_consumer, BeatScheduler, DomainEntry,
    SlotExitKind, SlotVerdict,
};
use validator::{
    spec_block_digest, spec_stream_branches_aligned, spec_stream_uses_avx2, spec_stream_valid,
    BlockReport, LiveSwapSlot, MAX_BLOCK_INSNS,
};

verus! {

/// Maximum domains in `SysState` (1-to-1 with `block_ir::MAX_COLS = 8` and `<= MAX_SCHED_DOMAINS`).
pub const MAX_SYS_DOMAINS: usize = 8;

/// Base physical frame number allocated to domain column & code frames in `RegionList`.
/// Domain `d` owns `col_pfn(d) = SYS_BASE_PFN + 2*d` and `code_pfn(d) = SYS_BASE_PFN + 2*d + 1`.
pub const SYS_BASE_PFN: u64 = 0x100;

pub open spec fn col_pfn_spec(d: int) -> u64 {
    (SYS_BASE_PFN as int + 2 * d) as u64
}

pub open spec fn is_owned_column_ft(ft: FrameType, d: int) -> bool {
    match ft {
        FrameType::Column { owner, .. } => owner == d as u16,
        _ => false,
    }
}

pub open spec fn block_is_wf(b: BlockIr) -> bool {
    block_ir::block_args_wf(
        b.nodes_spec(),
        b.node_count_spec(),
        b.read_mask_spec(),
        b.write_col_spec(),
        b.cap_mask_spec(),
    )
}

pub open spec fn code_pfn_spec(d: int) -> u64 {
    (SYS_BASE_PFN as int + 2 * d + 1) as u64
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum SysErr {
    CapacityFull,
    InvalidSlot,
    InvalidBlockOwner,
    UnauthorizedChannel,
    InvalidSchedule,
    ValidationRejected,
    RegionAllocationFailed,
    NotDispatchable,
    SlotRunningOrTorn,
    SwapRejected,
}

/// Bit-vector bridge: `block_ir::col_in_mask` matches explicit shift-and check.
proof fn lemma_col_in_mask_iff(mask: u8, c: int)
    requires
        0 <= c < MAX_COLS,
    ensures
        col_in_mask(mask, c) <==> (((mask >> (c as u8)) & 1u8) != 0u8),
{
    let cu = c as u8;
    assert(
        (cu < 8u8) ==> ((((mask >> cu) & 1u8) == 1u8) <==> (((mask >> cu) & 1u8) != 0u8))
    ) by (bit_vector);
}

/// Local helper proving `eval_node` depends only on columns in `read_mask` directly from `block_args_wf`
/// (avoids needing `BlockIr::wf` across crate boundaries).
proof fn lemma_sys_eval_node_depends_on_read_mask(
    nodes: Seq<ExprNode>,
    count: int,
    idx: int,
    read_mask: u8,
    s1: Seq<Seq<u64>>,
    s2: Seq<Seq<u64>>,
    nrows: int,
    row: int,
)
    requires
        0 <= idx < count <= MAX_NODES,
        nodes.len() == MAX_NODES,
        forall|i: int| 0 <= i < count ==> block_ir::node_wf_at(nodes[i], i, read_mask),
        table_wf(s1, nrows),
        table_wf(s2, nrows),
        0 <= row < nrows,
        table_eq_on_mask(s1, s2, read_mask, nrows),
    ensures
        block_ir::eval_node(nodes, idx, s1, row) == block_ir::eval_node(nodes, idx, s2, row),
    decreases idx,
{
    assert(block_ir::node_wf_at(nodes[idx], idx, read_mask));
    match nodes[idx] {
        ExprNode::Const(_) => {},
        ExprNode::ReadCol(c) => {
            assert(col_in_mask(read_mask, c as int));
        },
        ExprNode::Add(a, b)
        | ExprNode::Sub(a, b)
        | ExprNode::Mul(a, b)
        | ExprNode::Xor(a, b)
        | ExprNode::And(a, b)
        | ExprNode::Or(a, b)
        | ExprNode::Eq(a, b)
        | ExprNode::Lt(a, b)
        | ExprNode::Slt(a, b) => {
            lemma_sys_eval_node_depends_on_read_mask(nodes, count, a as int, read_mask, s1, s2, nrows, row);
            lemma_sys_eval_node_depends_on_read_mask(nodes, count, b as int, read_mask, s1, s2, nrows, row);
        },
        ExprNode::Shl(a, _) | ExprNode::Shr(a, _) | ExprNode::Sar(a, _) => {
            lemma_sys_eval_node_depends_on_read_mask(nodes, count, a as int, read_mask, s1, s2, nrows, row);
        },
        ExprNode::Select(c, t, f) => {
            lemma_sys_eval_node_depends_on_read_mask(nodes, count, c as int, read_mask, s1, s2, nrows, row);
            lemma_sys_eval_node_depends_on_read_mask(nodes, count, t as int, read_mask, s1, s2, nrows, row);
            lemma_sys_eval_node_depends_on_read_mask(nodes, count, f as int, read_mask, s1, s2, nrows, row);
        },
    }
}

proof fn lemma_sys_block_confinement(b: BlockIr, s: Seq<Seq<u64>>, nrows: int)
    requires
        block_is_wf(b),
        table_wf(s, nrows),
    ensures
        table_wf(eval_block(b, s, nrows), nrows),
        forall|c: int| 0 <= c < MAX_COLS && c != b.write_col_spec() as int ==>
            eval_block(b, s, nrows)[c] =~= s[c],
{
    assert forall|c: int| 0 <= c < MAX_COLS && c != b.write_col_spec() as int implies
        eval_block(b, s, nrows)[c] =~= s[c]
    by {
        assert forall|r: int| 0 <= r < MAX_ROWS implies eval_block(b, s, nrows)[c][r] == s[c][r] by {};
    };
}

proof fn lemma_sys_block_determinism(b: BlockIr, s1: Seq<Seq<u64>>, s2: Seq<Seq<u64>>, nrows: int)
    requires
        block_is_wf(b),
        table_wf(s1, nrows),
        table_wf(s2, nrows),
        table_eq_on_mask(s1, s2, b.read_mask_spec(), nrows),
    ensures
        forall|r: int| 0 <= r < nrows ==>
            eval_block(b, s1, nrows)[b.write_col_spec() as int][r]
            == eval_block(b, s2, nrows)[b.write_col_spec() as int][r],
{
    assert forall|r: int| 0 <= r < nrows implies
        eval_block(b, s1, nrows)[b.write_col_spec() as int][r]
        == eval_block(b, s2, nrows)[b.write_col_spec() as int][r]
    by {
        lemma_sys_eval_node_depends_on_read_mask(
            b.nodes_spec(),
            b.node_count_spec(),
            b.node_count_spec() - 1,
            b.read_mask_spec(),
            s1,
            s2,
            nrows,
            r,
        );
    };
}

/// Bit-vector bridge: building `deps_mask: u16` from `read_mask: u8` bits `< slot`.
proof fn lemma_dep_mask_set_bit(m: u16, c: int, k: int)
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

proof fn lemma_dep_in_zero(k: int)
    requires 0 <= k < 16,
    ensures !dep_in_mask(0u16, k),
{
    let ku = k as u16;
    assert((ku < 16u16) ==> (((0u16 >> ku) & 1u16) == 0u16)) by (bit_vector);
}

/// Concrete executable + formally verified whole-system state machine composing
/// `cap_pt::RegionList`, `sched::BeatScheduler`, `block_ir::TableState`/`BlockIr`,
/// `block_emit::EmittedBlock`, and `validator::LiveSwapSlot`.
///
/// Gate 8 total: all fields private; invariant maintained by `#[verifier::type_invariant]`.
spec fn sys_slot_wf(
    sched: BeatScheduler,
    regions: RegionList,
    blocks: Seq<Option<BlockIr>>,
    emitted: Seq<Option<EmittedBlock>>,
    live_slots: Seq<LiveSwapSlot>,
    d: int,
) -> bool {
    let e = sched.entry_at_spec(d);
    &&& !e.running
    &&& e.dom_id == d as u16
    &&& blocks[d] is Some
    &&& emitted[d] is Some
    &&& ({
        let b = blocks[d]->Some_0;
        let eb = emitted[d]->Some_0;
        let ls = live_slots[d];
        &&& block_is_wf(b)
        &&& b.write_col_spec() as int == d
        &&& b.domain_id_spec() as int == d
        &&& eb.bytes_spec() =~= spec_emit_block(b)
        &&& spec_stream_valid(eb.bytes_spec(), 0, MAX_BLOCK_INSNS as int)
        &&& spec_stream_branches_aligned(eb.bytes_spec(), 0)
        &&& !spec_stream_uses_avx2(eb.bytes_spec(), 0)
        &&& eb.digest_spec() == spec_block_digest(eb.bytes_spec())
        &&& eb.digest_spec() == ls.spec_hash()
        &&& eb.digest_spec() == e.admitted_hash
        &&& ls.spec_sha256() == e.admitted_sha256
        &&& e.admitted_sha256.words_spec() =~= spec_sha256(eb.bytes_spec())
        &&& e.admitted_sha256.is_nonzero_spec()
        &&& ls.spec_version() == e.admitted_version
        &&& ls.spec_len() >= 2
        &&& ls.spec_hash() != 0
        &&& regions.ft_at(code_pfn_spec(d)) == (FrameType::UserCode { dom: d as u16 })
        &&& is_owned_column_ft(regions.ft_at(col_pfn_spec(d)), d)
        &&& (forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c) ==> (
            0 <= c <= d
            && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, regions.ft_at(col_pfn_spec(c))).present
            && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, regions.ft_at(col_pfn_spec(c))).user
            && (c != d ==> dep_in_mask(e.deps_mask, c))
        ))
        &&& (forall|j: int| 0 <= j < d && dep_in_mask(e.deps_mask, j) ==> (
            allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, regions.ft_at(col_pfn_spec(j))).present
            && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, regions.ft_at(col_pfn_spec(j))).user
        ))
    })
}

pub struct SysState {
    regions: RegionList,
    sched: BeatScheduler,
    table: TableState,
    blocks: [Option<BlockIr>; MAX_SYS_DOMAINS],
    emitted: [Option<EmittedBlock>; MAX_SYS_DOMAINS],
    live_slots: [LiveSwapSlot; MAX_SYS_DOMAINS],
}

impl SysState {
    /// Global Cross-Crate Coherence Invariant `I(S)` (`SysState::wf`):
    ///   1. Component invariants (`sched.wf()`, `table_wf`, `count <= 8`, `regions.len == 2 * count`).
    ///   2. T1 (Spatial & Page-Table Coherence): every registered domain `d` owns `Column { owner: d }`
    ///      at `col_pfn(d)` and `UserCode { dom: d }` at `code_pfn(d)`; `blocks[d].write_col == d`;
    ///      every column `c` in `blocks[d].read_mask` is hardware-readable in `CR3(d)` via `cap_pt`.
    ///   3. T3 (Execution Authenticity): `emitted[d].bytes == spec_emit_block(blocks[d])`,
    ///      validator-admitted (`spec_stream_valid && spec_stream_branches_aligned`), and
    ///      `emitted[d].digest == live_slots[d].spec_hash() == sched.entry_at(d).admitted_hash`.
    ///   4. T4 (Channel-to-DAG Coherence): every cross-domain read channel `c != d` in
    ///      `blocks[d].read_mask` has `c < d` and `dep_in_mask(sched.entry_at(d).deps_mask, c)`.
    #[verifier::type_invariant]
    pub closed spec fn wf(&self) -> bool {
        let n = self.sched.count_spec();
        &&& self.sched.wf()
        &&& table_wf(self.table.view_spec(), self.table.nrows_spec())
        &&& 0 <= n <= MAX_SYS_DOMAINS
        &&& self.blocks@.len() == MAX_SYS_DOMAINS
        &&& self.emitted@.len() == MAX_SYS_DOMAINS
        &&& self.live_slots@.len() == MAX_SYS_DOMAINS
        &&& self.regions.len_spec() == (2 * n) as nat
        &&& (forall|p: u64| p >= col_pfn_spec(n) ==> self.regions.ft_at(p) == FrameType::Unused)
        &&& (forall|d: int| 0 <= d < n ==> #[trigger] sys_slot_wf(self.sched, self.regions, self.blocks@, self.emitted@, self.live_slots@, d))
        &&& (forall|d: int| n <= d < MAX_SYS_DOMAINS ==> (
            self.blocks@[d] is None
            && self.emitted@[d] is None
        ))
    }

    // --- Public Spec Accessors (used by top-level non-interference & refinement theorems) ---

    pub closed spec fn count_spec(&self) -> int { self.sched.count_spec() }
    pub closed spec fn nrows_spec(&self) -> int { self.table.nrows_spec() }
    pub closed spec fn current_beat_spec(&self) -> u64 { self.sched.current_beat_spec() }
    pub closed spec fn regions_spec(&self) -> RegionList { self.regions }
    pub closed spec fn sched_spec(&self) -> BeatScheduler { self.sched }
    pub closed spec fn table_view_spec(&self) -> Seq<Seq<u64>> { self.table.view_spec() }
    pub closed spec fn block_at_spec(&self, d: int) -> Option<BlockIr> { self.blocks@[d] }
    pub closed spec fn emitted_at_spec(&self, d: int) -> Option<EmittedBlock> { self.emitted@[d] }
    pub closed spec fn live_slot_at_spec(&self, d: int) -> LiveSwapSlot { self.live_slots@[d] }
    pub closed spec fn entry_at_spec(&self, d: int) -> DomainEntry { self.sched.entry_at_spec(d) }
    pub closed spec fn can_dispatch_spec(&self, d: int) -> bool { self.sched.can_dispatch_spec(d) }

    pub proof fn lemma_wf(tracked &self)
        ensures
            self.wf(),
            self.sched_spec().wf(),
            table_wf(self.table_view_spec(), self.nrows_spec()),
            0 <= self.count_spec() <= MAX_SYS_DOMAINS,
    {
        use_type_invariant(self);
    }

    // --- Gate 8 Total Executable Transitions (ZERO `requires`) ---

    /// Criterion 1: Initial state satisfies `SysState::wf()`.
    pub fn new(beat_budget: u64, nrows: usize) -> (res: Option<Self>)
        ensures
            match res {
                Some(st) => {
                    &&& st.wf()
                    &&& st.count_spec() == 0
                    &&& st.nrows_spec() == nrows as int
                    &&& st.current_beat_spec() == 0
                },
                None => beat_budget == 0 || nrows > MAX_ROWS,
            }
    {
        let sched = match BeatScheduler::new(beat_budget) {
            Some(s) => s,
            None => return None,
        };
        let table = match TableState::new(nrows) {
            Some(t) => t,
            None => return None,
        };
        let regions = RegionList::new();
        let blocks: [Option<BlockIr>; MAX_SYS_DOMAINS] = [None, None, None, None, None, None, None, None];
        let emitted: [Option<EmittedBlock>; MAX_SYS_DOMAINS] = [None, None, None, None, None, None, None, None];
        let live_slots: [LiveSwapSlot; MAX_SYS_DOMAINS] = [
            LiveSwapSlot::new(),
            LiveSwapSlot::new(),
            LiveSwapSlot::new(),
            LiveSwapSlot::new(),
            LiveSwapSlot::new(),
            LiveSwapSlot::new(),
            LiveSwapSlot::new(),
            LiveSwapSlot::new(),
        ];
        proof {
            sched.lemma_sched_wf();
        }
        Some(SysState {
            regions,
            sched,
            table,
            blocks,
            emitted,
            live_slots,
        })
    }

    pub fn domain_count(&self) -> (c: usize)
        ensures
            c as int == self.count_spec(),
            c <= MAX_SYS_DOMAINS,
    {
        proof { use_type_invariant(self); }
        self.sched.domain_count()
    }

    pub fn nrows(&self) -> (n: usize)
        ensures
            n as int == self.nrows_spec(),
            n <= MAX_ROWS,
    {
        proof { use_type_invariant(self); }
        self.table.nrows()
    }

    pub fn current_beat(&self) -> (b: u64)
        ensures b == self.current_beat_spec(),
    {
        proof { use_type_invariant(self); }
        self.sched.current_beat()
    }

    pub fn set_cell(&mut self, col: usize, row: usize, val: u64) -> (ok: bool)
        ensures
            final(self).count_spec() == old(self).count_spec(),
            final(self).nrows_spec() == old(self).nrows_spec(),
            final(self).current_beat_spec() == old(self).current_beat_spec(),
            final(self).regions_spec() == old(self).regions_spec(),
            final(self).sched_spec() == old(self).sched_spec(),
            ok <==> (col < MAX_COLS && row < MAX_ROWS),
            ok ==> final(self).table_view_spec()[col as int][row as int] == val,
    {
        proof { use_type_invariant(&*self); }
        let mut next_table = self.table;
        let ok = next_table.set(col, row, val);
        *self = SysState { table: next_table, ..*self };
        ok
    }

    pub fn get_cell(&self, col: usize, row: usize) -> (out: Option<u64>)
        ensures
            col < MAX_COLS && row < MAX_ROWS ==> out == Some(self.table_view_spec()[col as int][row as int]),
            col >= MAX_COLS || row >= MAX_ROWS ==> out.is_none(),
    {
        proof { use_type_invariant(self); }
        self.table.get(col, row)
    }

    /// Registers a new verified domain slot in topological order, simultaneously:
    ///   - verifying `block` writes only its own column `slot` and reads only `cap_pt`-authorized
    ///     upstream columns `c < slot` (or self `c == slot`),
    ///   - compiling `block` into real Ring-3 x86-64 bytes via `block_emit::emit_block_x86`,
    ///   - admitting those bytes through `validator::LiveSwapSlot::try_admit_and_swap`,
    ///   - registering the slot and binding its digest in `sched::BeatScheduler`, and
    ///   - sealing `Column { owner: slot, readers_mask }` and `UserCode { dom: slot }` in `cap_pt::RegionList`.
    /// On ANY error, leaves `*final(self) == *old(self)` unchanged!
    pub fn register_verified_domain(
        &mut self,
        budget_ticks: u64,
        readers_mask: u64,
        block: BlockIr,
    ) -> (res: Result<usize, SysErr>)
        ensures
            match res {
                Ok(slot) => {
                    &&& slot as int == old(self).count_spec()
                    &&& final(self).count_spec() == old(self).count_spec() + 1
                    &&& final(self).block_at_spec(slot as int) == Some(block)
                    &&& final(self).regions_spec().ft_at(col_pfn_spec(slot as int))
                        == (FrameType::Column { owner: slot as u16, readers_mask })
                    &&& final(self).regions_spec().ft_at(code_pfn_spec(slot as int))
                        == (FrameType::UserCode { dom: slot as u16 })
                    &&& final(self).nrows_spec() == old(self).nrows_spec()
                    &&& final(self).table_view_spec() == old(self).table_view_spec()
                    &&& forall|k: int| 0 <= k < old(self).count_spec() ==>
                        final(self).regions_spec().ft_at(col_pfn_spec(k)) == old(self).regions_spec().ft_at(col_pfn_spec(k))
                },
                Err(_) => *final(self) == *old(self),
            }
    {
        proof {
            use_type_invariant(&*self);
            block.lemma_block_wf();
        }
        let slot = self.sched.domain_count();
        if slot >= MAX_SYS_DOMAINS {
            return Err(SysErr::CapacityFull);
        }
        if block.write_col() != slot as u8 || block.domain_id() != slot as u8 {
            return Err(SysErr::InvalidBlockOwner);
        }
        if budget_ticks == 0 || budget_ticks > self.sched.beat_budget() - self.sched.used_budget() {
            return Err(SysErr::InvalidSchedule);
        }

        // Verify every readable column in `block.read_mask()` is either self (`c == slot`)
        // or an upstream column `c < slot` authorized for `slot` in `cap_pt::RegionList`.
        let rmask = block.read_mask();
        let mut deps_mask: u16 = 0u16;
        proof {
            assert forall|k: int| 0 <= k < 16 implies !dep_in_mask(0u16, k) by {
                lemma_dep_in_zero(k);
            };
        }
        let mut c: usize = 0;
        while c < MAX_COLS
            invariant
                0 <= c <= MAX_COLS,
                slot < MAX_SYS_DOMAINS,
                slot as int == self.sched.count_spec(),
                rmask == block.read_mask_spec(),
                self.wf(),
                forall|k: int| 0 <= k < 16 && dep_in_mask(deps_mask, k) ==> (
                    k < slot
                    && allowed_rights_spec(cap_pt::View::Domain { dom: slot as u16 }, self.regions.ft_at(col_pfn_spec(k))).present
                    && allowed_rights_spec(cap_pt::View::Domain { dom: slot as u16 }, self.regions.ft_at(col_pfn_spec(k))).user
                ),
                forall|k: int| 0 <= k < c && col_in_mask(rmask, k) ==> (
                    0 <= k <= slot
                    && (k != slot ==> (
                        allowed_rights_spec(cap_pt::View::Domain { dom: slot as u16 }, self.regions.ft_at(col_pfn_spec(k))).present
                        && allowed_rights_spec(cap_pt::View::Domain { dom: slot as u16 }, self.regions.ft_at(col_pfn_spec(k))).user
                        && dep_in_mask(deps_mask, k)
                    ))
                ),
            decreases MAX_COLS - c,
        {
            proof { lemma_col_in_mask_iff(rmask, c as int); }
            let bit_set = ((rmask >> (c as u8)) & 1u8) != 0u8;
            if bit_set {
                if c > slot {
                    return Err(SysErr::UnauthorizedChannel);
                }
                if c < slot {
                    let pfn = SYS_BASE_PFN + (2u64 * (c as u64));
                    let ft = self.regions.lookup(pfn);
                    let r = cap_pt::allowed_rights(cap_pt::View::Domain { dom: slot as u16 }, ft);
                    if !r.present || !r.user {
                        return Err(SysErr::UnauthorizedChannel);
                    }
                    let ghost old_dm = deps_mask;
                    deps_mask = deps_mask | (1u16 << (c as u16));
                    proof {
                        assert forall|k: int| 0 <= k < 16 implies
                            dep_in_mask(deps_mask, k) <==> (dep_in_mask(old_dm, k) || k == c as int)
                        by {
                            lemma_dep_mask_set_bit(old_dm, c as int, k);
                        };
                    }
                }
            }
            c = c + 1;
        }

        // Compile `block` to real Ring-3 x86-64 bytes and admit through `LiveSwapSlot` BEFORE mutating `self`.
        let eb = emit_block_x86(&block);
        let mut ls = LiveSwapSlot::new();
        let bytes = eb.as_bytes();
        if ls.try_admit_and_swap(bytes, MAX_BLOCK_INSNS, false).is_err() {
            return Err(SysErr::ValidationRejected);
        }
        if ls.active_hash() == 0 || ls.active_len() < 2 || ls.active_version() < 1 {
            return Err(SysErr::ValidationRejected);
        }

        // Pre-validate `RegionList` capacity and `BeatScheduler` registration on copies before commit.
        let col_pfn = SYS_BASE_PFN + (2u64 * (slot as u64));
        let code_pfn = col_pfn + 1u64;
        if self.regions.count() + 2 > MAX_REGIONS || code_pfn + 1 > MAX_PFN_39 {
            return Err(SysErr::RegionAllocationFailed);
        }

        // Commit atomically using temporary copies so any unexpected Err cannot partially mutate `self`.
        let mut next_sched = self.sched;
        let reg_slot = match next_sched.register_domain(slot as u16, budget_ticks, deps_mask) {
            Ok(s) => s,
            Err(_) => return Err(SysErr::InvalidSchedule),
        };
        if reg_slot != slot || !next_sched.bind_initial_slot(slot, &ls) {
            return Err(SysErr::InvalidSchedule);
        }

        let mut next_regions = self.regions;
        let ok1 = next_regions.add_region(
            col_pfn,
            col_pfn + 1u64,
            FrameType::Column { owner: slot as u16, readers_mask },
        );
        if !ok1 {
            return Err(SysErr::RegionAllocationFailed);
        }
        let ok2 = next_regions.add_region(
            code_pfn,
            code_pfn + 1u64,
            FrameType::UserCode { dom: slot as u16 },
        );
        if !ok2 {
            return Err(SysErr::RegionAllocationFailed);
        }

        let mut next_blocks = self.blocks;
        next_blocks[slot] = Some(block);
        let mut next_emitted = self.emitted;
        next_emitted[slot] = Some(eb);
        let mut next_live_slots = self.live_slots;
        next_live_slots[slot] = ls;

        proof {
            next_sched.lemma_sched_wf();
            eb.lemma_emitted_wf();
            lemma_spec_emit_validator_admitted(block);
            let old_n = self.sched.count_spec();
            let new_n = old_n + 1;
            assert(next_sched.count_spec() == new_n);
            assert(next_regions.len_spec() == (2 * new_n) as nat);
            assert forall|p: u64| p >= col_pfn_spec(new_n) implies next_regions.ft_at(p) == FrameType::Unused by {
                assert(p >= col_pfn_spec(old_n));
                assert(!(code_pfn <= p && p < code_pfn + 1u64));
                assert(!(col_pfn <= p && p < col_pfn + 1u64));
            };
            assert forall|d: int| 0 <= d < new_n implies #[trigger] sys_slot_wf(next_sched, next_regions, next_blocks@, next_emitted@, next_live_slots@, d) by {
                if d < old_n {
                    assert(sys_slot_wf(self.sched, self.regions, self.blocks@, self.emitted@, self.live_slots@, d));
                    assert(next_sched.entry_at_spec(d) == self.sched.entry_at_spec(d));
                    assert(next_blocks@[d] == self.blocks@[d]);
                    assert(next_emitted@[d] == self.emitted@[d]);
                    assert(next_live_slots@[d] == self.live_slots@[d]);
                    assert(next_regions.ft_at(code_pfn_spec(d)) == self.regions.ft_at(code_pfn_spec(d)));
                    assert(next_regions.ft_at(col_pfn_spec(d)) == self.regions.ft_at(col_pfn_spec(d)));
                    let b = self.blocks@[d]->Some_0;
                    assert forall|k: int| 0 <= k < MAX_COLS && col_in_mask(b.read_mask_spec(), k) implies (
                        0 <= k <= d
                        && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next_regions.ft_at(col_pfn_spec(k))).present
                        && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next_regions.ft_at(col_pfn_spec(k))).user
                        && (k != d ==> dep_in_mask(next_sched.entry_at_spec(d).deps_mask, k))
                    ) by {
                        assert(k <= d && d < old_n);
                        assert(next_regions.ft_at(col_pfn_spec(k)) == self.regions.ft_at(col_pfn_spec(k)));
                    };
                    assert forall|j: int| 0 <= j < d && dep_in_mask(next_sched.entry_at_spec(d).deps_mask, j) implies (
                        allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next_regions.ft_at(col_pfn_spec(j))).present
                        && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next_regions.ft_at(col_pfn_spec(j))).user
                    ) by {
                        assert(j < d && d < old_n);
                        assert(next_regions.ft_at(col_pfn_spec(j)) == self.regions.ft_at(col_pfn_spec(j)));
                    };
                } else {
                    assert(d == slot as int);
                    assert(next_regions.ft_at(col_pfn_spec(d)) == (FrameType::Column { owner: d as u16, readers_mask }));
                    assert(next_regions.ft_at(code_pfn_spec(d)) == (FrameType::UserCode { dom: d as u16 }));
                    assert forall|k: int| 0 <= k < MAX_COLS && col_in_mask(block.read_mask_spec(), k) implies (
                        0 <= k <= d
                        && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next_regions.ft_at(col_pfn_spec(k))).present
                        && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next_regions.ft_at(col_pfn_spec(k))).user
                        && (k != d ==> dep_in_mask(next_sched.entry_at_spec(d).deps_mask, k))
                    ) by {
                        if k == d {
                            let r_self = allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next_regions.ft_at(col_pfn_spec(d)));
                            assert(r_self.present && r_self.user);
                        } else {
                            assert(k < old_n);
                            assert(next_regions.ft_at(col_pfn_spec(k)) == self.regions.ft_at(col_pfn_spec(k)));
                        }
                    };
                    assert forall|j: int| 0 <= j < d && dep_in_mask(next_sched.entry_at_spec(d).deps_mask, j) implies (
                        allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next_regions.ft_at(col_pfn_spec(j))).present
                        && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, next_regions.ft_at(col_pfn_spec(j))).user
                    ) by {
                        assert(j < old_n);
                        assert(next_regions.ft_at(col_pfn_spec(j)) == self.regions.ft_at(col_pfn_spec(j)));
                    };
                }
            };
        }

        *self = SysState {
            regions: next_regions,
            sched: next_sched,
            table: self.table,
            blocks: next_blocks,
            emitted: next_emitted,
            live_slots: next_live_slots,
        };
        Ok(slot)
    }

    /// Advances the global beat counter. Because `SysState::wf()` enforces `!e.running` across
    /// all registered slots, `begin_beat()` depends ONLY on `current_beat < u64::MAX` (ZERO covert
    /// channel from hidden domains!) and refines `spec_advance_beat_abs` bit-for-bit.
    pub fn begin_beat(&mut self) -> (res: Option<u64>)
        ensures
            res.is_some() <==> old(self).current_beat_spec() < u64::MAX,
            alpha(*final(self)) =~= spec_advance_beat_abs(alpha(*old(self))),
            match res {
                Some(b) => {
                    &&& b == old(self).current_beat_spec() + 1
                    &&& final(self).current_beat_spec() == b
                    &&& final(self).count_spec() == old(self).count_spec()
                    &&& final(self).table_view_spec() == old(self).table_view_spec()
                    &&& final(self).regions_spec() == old(self).regions_spec()
                },
                None => *final(self) == *old(self),
            }
    {
        proof {
            use_type_invariant(&*self);
            assert(self.sched.no_running_spec()) by {
                assert forall|d: int| 0 <= d < self.sched.count_spec() implies !self.sched.entry_at_spec(d).running by {
                    assert(sys_slot_wf(self.sched, self.regions, self.blocks@, self.emitted@, self.live_slots@, d));
                };
            };
        }
        let mut next_sched = self.sched;
        let res = next_sched.begin_beat();
        proof {
            next_sched.lemma_sched_wf();
            assert forall|d: int| 0 <= d < next_sched.count_spec() implies
                #[trigger] sys_slot_wf(next_sched, self.regions, self.blocks@, self.emitted@, self.live_slots@, d)
            by {
                assert(sys_slot_wf(self.sched, self.regions, self.blocks@, self.emitted@, self.live_slots@, d));
                assert(next_sched.entry_at_spec(d) == self.sched.entry_at_spec(d));
            };
        }
        *self = SysState { sched: next_sched, ..*self };
        proof {
            let a_old = alpha(*old(self));
            let a_new = alpha(*self);
            let a_spec = spec_advance_beat_abs(a_old);
            assert(a_new.entries =~= a_spec.entries) by {
                assert forall|d: int| 0 <= d < MAX_SYS_DOMAINS implies a_new.entries[d] == a_spec.entries[d] by {};
            };
            assert(a_new.blocks =~= a_spec.blocks);
            assert(a_new.emitted =~= a_spec.emitted);
            assert(a_new.live_slots =~= a_spec.live_slots);
            assert(a_new =~= a_spec);
        }
        res
    }

    /// Executes one scheduled domain step (Criterion 2 & Criterion 6: covers BOTH clean
    /// execution AND fault / overrun / SMI-shed / rejected-dispatch paths!).
    ///
    /// - If `slot` is not dispatchable (invalid, quarantined, torn, already committed on this beat,
    ///   or an upstream producer in `deps_mask` is torn/uncommitted): returns `Err(NotDispatchable)`
    ///   leaving `*final(self) == *old(self)` unchanged!
    /// - On `CleanUd2` within budget: updates `table` via `interp_block`, commits cleanly in `sched`,
    ///   and guarantees the post-table is bit-for-bit identical to running the real emitted x86-64
    ///   bytes `emitted[slot]` from ANY arbitrary initial volatile registers & stack scratch!
    /// - On `Faulted`, `PreemptOverrun`, or SMI shed: marks `torn = true`, records strike/quarantine
    ///   (or SMI-immune no-blame), leaves `table` unchanged, and preserves `SysState::wf()`.
    pub fn step_domain_exec(
        &mut self,
        slot: usize,
        elapsed_ticks: u64,
        smi_delta: u64,
        exit_kind: SlotExitKind,
    ) -> (res: Result<SlotVerdict, SysErr>)
        ensures
            res.is_ok() <==> (slot < old(self).count_spec() && old(self).can_dispatch_spec(slot as int)),
            (slot < old(self).count_spec()) ==> (
                alpha(*final(self)) =~= spec_step_abstract(
                    alpha(*old(self)),
                    slot as int,
                    StepOutcome {
                        elapsed_ticks,
                        smi_delta,
                        exit_kind,
                        torn_col: old(self).table_view_spec()[slot as int],
                    },
                )
            ),
            match res {
                Ok(verdict) => {
                    &&& old(self).can_dispatch_spec(slot as int)
                    &&& slot < old(self).count_spec()
                    &&& final(self).count_spec() == old(self).count_spec()
                    &&& final(self).nrows_spec() == old(self).nrows_spec()
                    &&& final(self).current_beat_spec() == old(self).current_beat_spec()
                    &&& final(self).regions_spec() == old(self).regions_spec()
                    &&& final(self).block_at_spec(slot as int) == old(self).block_at_spec(slot as int)
                    &&& final(self).emitted_at_spec(slot as int) == old(self).emitted_at_spec(slot as int)
                    &&& final(self).live_slot_at_spec(slot as int) == old(self).live_slot_at_spec(slot as int)
                    &&& !final(self).entry_at_spec(slot as int).running
                    &&& forall|k: int| 0 <= k < final(self).count_spec() && k != slot as int ==> (
                        final(self).entry_at_spec(k) == old(self).entry_at_spec(k)
                        && final(self).block_at_spec(k) == old(self).block_at_spec(k)
                        && final(self).emitted_at_spec(k) == old(self).emitted_at_spec(k)
                        && final(self).live_slot_at_spec(k) == old(self).live_slot_at_spec(k)
                    )
                    &&& (verdict == SlotVerdict::CommittedClean ==> (
                        final(self).table_view_spec() =~= eval_block(
                            old(self).block_at_spec(slot as int)->Some_0,
                            old(self).table_view_spec(),
                            old(self).nrows_spec(),
                        )
                    ))
                    &&& (verdict != SlotVerdict::CommittedClean ==> (
                        final(self).table_view_spec() == old(self).table_view_spec()
                        && final(self).entry_at_spec(slot as int).torn
                    ))
                },
                Err(_) => *final(self) == *old(self),
            }
    {
        proof { use_type_invariant(&*self); }
        if slot >= self.sched.domain_count() || slot >= MAX_SYS_DOMAINS {
            return Err(SysErr::InvalidSlot);
        }
        proof {
            assert(sys_slot_wf(self.sched, self.regions, self.blocks@, self.emitted@, self.live_slots@, slot as int));
        }
        let mut next_sched = self.sched;
        let budget = match next_sched.start_slot(slot) {
            Ok(b) => b,
            Err(_) => {
                proof {
                    assert(!self.sched.can_dispatch_spec(slot as int));
                    assert(!abs_can_dispatch(alpha(*self), slot as int)) by {
                        assert forall|k: int| 0 <= k < MAX_SYS_DOMAINS implies alpha(*self).entries[k] == self.sched.entry_at_spec(k) by {};
                    };
                }
                return Err(SysErr::NotDispatchable);
            }
        };
        let b = match self.blocks[slot] {
            Some(blk) => blk,
            None => {
                // Unreachable under `self.wf()`, handled cleanly for Gate 8 totality.
                return Err(SysErr::InvalidSlot);
            }
        };
        let is_clean = match exit_kind {
            SlotExitKind::CleanUd2 => elapsed_ticks <= budget,
            _ => false,
        };
        let mut next_table = self.table;
        if is_clean {
            let _ops = interp_block(&b, &mut next_table);
        }
        let verdict = match next_sched.finish_slot(slot, elapsed_ticks, smi_delta, exit_kind) {
            Ok(v) => v,
            Err(_) => return Err(SysErr::InvalidSchedule),
        };
        proof {
            next_sched.lemma_sched_wf();
            assert forall|d: int| 0 <= d < next_sched.count_spec() implies
                #[trigger] sys_slot_wf(next_sched, self.regions, self.blocks@, self.emitted@, self.live_slots@, d)
            by {
                assert(sys_slot_wf(self.sched, self.regions, self.blocks@, self.emitted@, self.live_slots@, d));
                if d != slot as int {
                    assert(next_sched.entry_at_spec(d) == self.sched.entry_at_spec(d));
                } else {
                    let old_e = self.sched.entry_at_spec(d);
                    let new_e = next_sched.entry_at_spec(d);
                    assert(!new_e.running);
                    assert(new_e.dom_id == old_e.dom_id);
                    assert(new_e.deps_mask == old_e.deps_mask);
                    assert(new_e.admitted_hash == old_e.admitted_hash);
                    assert(new_e.admitted_sha256 == old_e.admitted_sha256);
                    assert(new_e.admitted_version == old_e.admitted_version);
                }
            };
        }
        *self = SysState { sched: next_sched, table: next_table, ..*self };
        proof {
            let a_old = alpha(*old(self));
            let a_new = alpha(*self);
            let out_spec = StepOutcome {
                elapsed_ticks,
                smi_delta,
                exit_kind,
                torn_col: old(self).table_view_spec()[slot as int],
            };
            assert(abs_can_dispatch(a_old, slot as int)) by {
                assert forall|k: int| 0 <= k < MAX_SYS_DOMAINS implies a_old.entries[k] == old(self).entry_at_spec(k) by {};
            };
            let a_spec = spec_step_abstract(a_old, slot as int, out_spec);
            assert(a_new.entries =~= a_spec.entries) by {
                assert forall|d: int| 0 <= d < MAX_SYS_DOMAINS implies a_new.entries[d] == a_spec.entries[d] by {
                    if d != slot as int {
                        assert(a_new.entries[d] == old(self).entry_at_spec(d));
                        assert(a_spec.entries[d] == a_old.entries[d]);
                    }
                };
            };
            assert(a_new.table =~= a_spec.table) by {
                if !is_clean {
                    assert(a_old.table.update(slot as int, a_old.table[slot as int]) =~= a_old.table);
                }
            };
            assert(a_new.blocks =~= a_spec.blocks);
            assert(a_new.emitted =~= a_spec.emitted);
            assert(a_new.live_slots =~= a_spec.live_slots);
            assert(a_new =~= a_spec);
        }
        Ok(verdict)
    }

    /// Zeros a torn column `slot` (when `!running && torn`) and clears `torn` in `BeatScheduler`.
    /// Preserves all other columns and all other domains' scheduler states, and refines
    /// `spec_reset_torn_abs` bit-for-bit.
    pub fn reset_torn_column(&mut self, slot: usize) -> (ok: bool)
        ensures
            ok <==> (slot < old(self).count_spec() && old(self).entry_at_spec(slot as int).torn),
            alpha(*final(self)) =~= spec_reset_torn_abs(alpha(*old(self)), slot as int),
            !ok ==> *final(self) == *old(self),
            ok ==> (
                slot < old(self).count_spec()
                && old(self).entry_at_spec(slot as int).torn
                && !old(self).entry_at_spec(slot as int).running
                && !final(self).entry_at_spec(slot as int).torn
                && final(self).count_spec() == old(self).count_spec()
                && final(self).current_beat_spec() == old(self).current_beat_spec()
                && final(self).regions_spec() == old(self).regions_spec()
                && (forall|r: int| 0 <= r < MAX_ROWS ==> final(self).table_view_spec()[slot as int][r] == 0u64)
                && (forall|c: int| 0 <= c < MAX_COLS && c != slot as int ==>
                        final(self).table_view_spec()[c] =~= old(self).table_view_spec()[c])
                && (forall|k: int| 0 <= k < final(self).count_spec() && k != slot as int ==>
                        final(self).entry_at_spec(k) == old(self).entry_at_spec(k))
            )
    {
        proof { use_type_invariant(&*self); }
        if slot >= self.sched.domain_count() || slot >= MAX_SYS_DOMAINS {
            return false;
        }
        proof {
            assert(sys_slot_wf(self.sched, self.regions, self.blocks@, self.emitted@, self.live_slots@, slot as int));
        }
        let mut next_sched = self.sched;
        if !next_sched.reset_torn_after_zero(slot) {
            return false;
        }
        let mut next_table = self.table;
        let mut r: usize = 0;
        let ghost orig_view = next_table.view_spec();
        while r < MAX_ROWS
            invariant
                0 <= r <= MAX_ROWS,
                slot < MAX_COLS,
                table_wf(next_table.view_spec(), next_table.nrows_spec()),
                next_table.nrows_spec() == old(self).table.nrows_spec(),
                forall|k: int| 0 <= k < r ==> next_table.view_spec()[slot as int][k] == 0u64,
                forall|c: int, k: int| 0 <= c < MAX_COLS && c != slot as int && 0 <= k < MAX_ROWS ==>
                    next_table.view_spec()[c][k] == orig_view[c][k],
            decreases MAX_ROWS - r,
        {
            let _ = next_table.set(slot, r, 0u64);
            r = r + 1;
        }
        proof {
            next_sched.lemma_sched_wf();
            assert forall|c: int| 0 <= c < MAX_COLS && c != slot as int implies
                next_table.view_spec()[c] =~= orig_view[c]
            by {};
            assert forall|d: int| 0 <= d < next_sched.count_spec() implies
                #[trigger] sys_slot_wf(next_sched, self.regions, self.blocks@, self.emitted@, self.live_slots@, d)
            by {
                assert(sys_slot_wf(self.sched, self.regions, self.blocks@, self.emitted@, self.live_slots@, d));
                if d != slot as int {
                    assert(next_sched.entry_at_spec(d) == self.sched.entry_at_spec(d));
                } else {
                    let old_e = self.sched.entry_at_spec(d);
                    let new_e = next_sched.entry_at_spec(d);
                    assert(new_e.dom_id == old_e.dom_id);
                    assert(new_e.deps_mask == old_e.deps_mask);
                    assert(new_e.admitted_hash == old_e.admitted_hash);
                    assert(new_e.admitted_sha256 == old_e.admitted_sha256);
                    assert(new_e.admitted_version == old_e.admitted_version);
                }
            };
        }
        *self = SysState { sched: next_sched, table: next_table, ..*self };
        proof {
            let a_old = alpha(*old(self));
            let a_new = alpha(*self);
            let a_spec = spec_reset_torn_abs(a_old, slot as int);
            assert(a_new.entries =~= a_spec.entries) by {
                assert forall|d: int| 0 <= d < MAX_SYS_DOMAINS implies a_new.entries[d] == a_spec.entries[d] by {};
            };
            assert(a_new.table =~= a_spec.table) by {
                assert forall|c: int| 0 <= c < MAX_COLS implies a_new.table[c] =~= a_spec.table[c] by {
                    if c == slot as int {
                        assert forall|k: int| 0 <= k < MAX_ROWS implies a_new.table[c][k] == 0u64 by {};
                    }
                };
            };
            assert(a_new.blocks =~= a_spec.blocks);
            assert(a_new.emitted =~= a_spec.emitted);
            assert(a_new.live_slots =~= a_spec.live_slots);
            assert(a_new =~= a_spec);
        }
        true
    }

    /// Atomically replaces domain `slot`'s verified block (works for both healthy hot live swaps
    /// AND quarantine re-admission, which additionally enforces distinct non-zero code digest!).
    ///
    /// Refuses any invalid block, unauthorized column read, running/torn slot, or identical-hash
    /// quarantine re-swap with `Err(_)` and `*final(self) == *old(self)` (Criterion 6).
    pub fn live_swap_domain(
        &mut self,
        slot: usize,
        new_block: BlockIr,
    ) -> (res: Result<BlockReport, SysErr>)
        ensures
            match res {
                Ok(rep) => {
                    &&& slot < final(self).count_spec()
                    &&& final(self).block_at_spec(slot as int) == Some(new_block)
                    &&& final(self).live_slot_at_spec(slot as int).spec_hash() == rep.digest
                    &&& final(self).entry_at_spec(slot as int).admitted_hash == rep.digest
                    &&& final(self).live_slot_at_spec(slot as int).spec_sha256() == rep.sha256
                    &&& final(self).entry_at_spec(slot as int).admitted_sha256 == rep.sha256
                    &&& !final(self).entry_at_spec(slot as int).quarantined
                    &&& final(self).table_view_spec() == old(self).table_view_spec()
                    &&& final(self).regions_spec() == old(self).regions_spec()
                    &&& forall|k: int| 0 <= k < final(self).count_spec() && k != slot as int ==> (
                        final(self).entry_at_spec(k) == old(self).entry_at_spec(k)
                        && final(self).block_at_spec(k) == old(self).block_at_spec(k)
                        && final(self).emitted_at_spec(k) == old(self).emitted_at_spec(k)
                        && final(self).live_slot_at_spec(k) == old(self).live_slot_at_spec(k)
                    )
                },
                Err(_) => *final(self) == *old(self),
            }
    {
        proof {
            use_type_invariant(&*self);
            new_block.lemma_block_wf();
        }
        let n = self.sched.domain_count();
        if slot >= n || slot >= MAX_SYS_DOMAINS {
            return Err(SysErr::InvalidSlot);
        }
        let cur_entry = match self.sched.entry(slot) {
            Some(e) => e,
            None => return Err(SysErr::InvalidSlot),
        };
        if cur_entry.running || cur_entry.torn {
            return Err(SysErr::SlotRunningOrTorn);
        }
        if new_block.write_col() != slot as u8 || new_block.domain_id() != slot as u8 {
            return Err(SysErr::InvalidBlockOwner);
        }

        // Check every readable column in `new_block.read_mask()` stays within `slot`'s
        // existing `cap_pt` authorization AND `BeatScheduler` `deps_mask` (zero privilege escalation!).
        let rmask = new_block.read_mask();
        let dmask = cur_entry.deps_mask;
        let mut c: usize = 0;
        while c < MAX_COLS
            invariant
                0 <= c <= MAX_COLS,
                slot < n <= MAX_SYS_DOMAINS,
                n as int == self.sched.count_spec(),
                rmask == new_block.read_mask_spec(),
                dmask == self.sched.entry_at_spec(slot as int).deps_mask,
                self.wf(),
                forall|k: int| 0 <= k < c && col_in_mask(rmask, k) ==> (
                    0 <= k <= slot
                    && allowed_rights_spec(cap_pt::View::Domain { dom: slot as u16 }, self.regions.ft_at(col_pfn_spec(k))).present
                    && allowed_rights_spec(cap_pt::View::Domain { dom: slot as u16 }, self.regions.ft_at(col_pfn_spec(k))).user
                    && (k != slot ==> dep_in_mask(dmask, k))
                ),
            decreases MAX_COLS - c,
        {
            proof { lemma_col_in_mask_iff(rmask, c as int); }
            if ((rmask >> (c as u8)) & 1u8) != 0u8 {
                if c > slot {
                    return Err(SysErr::UnauthorizedChannel);
                }
                let pfn = SYS_BASE_PFN + (2u64 * (c as u64));
                let ft = self.regions.lookup(pfn);
                let r = cap_pt::allowed_rights(cap_pt::View::Domain { dom: slot as u16 }, ft);
                if !r.present || !r.user {
                    return Err(SysErr::UnauthorizedChannel);
                }
                if c != slot && (((dmask >> (c as u16)) & 1u16) == 0u16) {
                    return Err(SysErr::UnauthorizedChannel);
                }
            }
            c = c + 1;
        }

        // Emit real x86-64 bytes and admit into a candidate copy of `live_slots[slot]`.
        let new_eb = emit_block_x86(&new_block);
        let mut cand_ls = self.live_slots[slot];
        let rep = match cand_ls.try_admit_and_swap(new_eb.as_bytes(), MAX_BLOCK_INSNS, false) {
            Ok(r) => r,
            Err(_) => return Err(SysErr::ValidationRejected),
        };
        if cand_ls.active_hash() == 0 || cand_ls.active_len() < 2 {
            return Err(SysErr::ValidationRejected);
        }

        let mut next_sched = self.sched;
        let sched_ok = if cur_entry.quarantined {
            next_sched.readmit_after_live_swap(slot, &cand_ls)
        } else {
            next_sched.commit_live_swap(slot, &cand_ls)
        };
        if !sched_ok {
            return Err(SysErr::SwapRejected);
        }

        let mut next_blocks = self.blocks;
        next_blocks[slot] = Some(new_block);
        let mut next_emitted = self.emitted;
        next_emitted[slot] = Some(new_eb);
        let mut next_live_slots = self.live_slots;
        next_live_slots[slot] = cand_ls;

        proof {
            next_sched.lemma_sched_wf();
            new_eb.lemma_emitted_wf();
            lemma_spec_emit_validator_admitted(new_block);
            assert forall|d: int| 0 <= d < next_sched.count_spec() implies
                #[trigger] sys_slot_wf(next_sched, self.regions, next_blocks@, next_emitted@, next_live_slots@, d)
            by {
                assert(sys_slot_wf(self.sched, self.regions, self.blocks@, self.emitted@, self.live_slots@, d));
                if d != slot as int {
                    assert(next_sched.entry_at_spec(d) == self.sched.entry_at_spec(d));
                    assert(next_blocks@[d] == self.blocks@[d]);
                    assert(next_emitted@[d] == self.emitted@[d]);
                    assert(next_live_slots@[d] == self.live_slots@[d]);
                } else {
                    assert(next_sched.entry_at_spec(d).dom_id == self.sched.entry_at_spec(d).dom_id);
                    assert(next_sched.entry_at_spec(d).deps_mask == self.sched.entry_at_spec(d).deps_mask);
                    assert(next_blocks@[d] == Some(new_block));
                    assert(next_emitted@[d] == Some(new_eb));
                    assert(next_live_slots@[d] == cand_ls);
                }
            };
        }

        *self = SysState {
            regions: self.regions,
            sched: next_sched,
            table: self.table,
            blocks: next_blocks,
            emitted: next_emitted,
            live_slots: next_live_slots,
        };
        Ok(rep)
    }
}

// ============================================================================
// Section 2: Information-Flow Policy (`direct_flow`, `may_flow`) &
//            Observation Equivalence (`equiv_for`) — Criteria 4 & 5
// ============================================================================

/// Direct authorized architectural flow: domain `src` may directly influence domain `dst`
/// iff `src == dst` OR `dst` is hardware-authorized by `cap_pt::RegionList` to read `src`'s column.
/// Single source of truth: derived directly from `cap_pt::RegionList`!
pub open spec fn direct_flow(st: SysState, src: int, dst: int) -> bool {
    0 <= src < st.count_spec() && 0 <= dst < st.count_spec() && (
        src == dst
        || match st.regions_spec().ft_at(col_pfn_spec(src)) {
            FrameType::Column { owner, readers_mask } =>
                owner as int == src && domain_can_read_col(dst as u16, readers_mask),
            _ => false,
        }
    )
}

/// Bounded k-hop transitive information-flow closure (`k <= MAX_SYS_DOMAINS`).
/// Exact transitive closure because `MAX_SYS_DOMAINS == 8` bounds any simple path in the DAG.
pub open spec fn may_flow_k(st: SysState, src: int, dst: int, k: nat) -> bool
    decreases k,
{
    if k == 0 {
        0 <= src < st.count_spec() && src == dst
    } else {
        may_flow_k(st, src, dst, (k - 1) as nat)
        || exists|mid: int|
            0 <= mid < st.count_spec()
            && may_flow_k(st, src, mid, (k - 1) as nat)
            && direct_flow(st, mid, dst)
    }
}

/// Authorized transitive information flow `src ~> dst` in `st`.
pub open spec fn may_flow(st: SysState, src: int, dst: int) -> bool {
    may_flow_k(st, src, dst, MAX_SYS_DOMAINS as nat)
}

/// Key graph-reachability lemma: if `src` directly flows to `actor` and `actor` may flow to `obs`,
/// then `src` may flow to `obs` (exact on our `<= 8`-node topological DAG because `src < actor`
/// for every cross-domain read channel!).
pub proof fn lemma_may_flow_step_back(st: SysState, src: int, actor: int, obs: int)
    requires
        st.wf(),
        0 <= src < st.count_spec(),
        0 <= actor < st.count_spec(),
        0 <= obs < st.count_spec(),
        direct_flow(st, src, actor),
        may_flow(st, actor, obs),
    ensures
        may_flow(st, src, obs),
{
    // First prove a helper: every path in `may_flow_k(..., k)` of length > 0 can be bounded
    // by the number of vertices `count <= MAX_SYS_DOMAINS`, and prepending a direct edge
    // from `src` to `actor` stays within `MAX_SYS_DOMAINS` because any cycle-free path in
    // an `n`-node graph has at most `n - 1 <= 7` edges!
    lemma_may_flow_prepend_bounded(st, src, actor, obs, MAX_SYS_DOMAINS as nat);
}

/// A path of `k` edges from `a` to `b` can always be shortened to `<= count - 1` edges
/// on an `n`-node graph; here we directly prove reachability via a finite vertex witness sequence
/// of length `<= MAX_SYS_DOMAINS` (pigeonhole elimination of repeated vertices).
spec fn valid_flow_path(st: SysState, p: Seq<int>) -> bool {
    p.len() >= 1
    && (forall|i: int| 0 <= i < p.len() ==> 0 <= #[trigger] p[i] && p[i] < st.count_spec())
    && (forall|i: int| 0 <= i && i + 1 < p.len() ==> direct_flow(st, #[trigger] p[i], p[i + 1]))
}

spec fn path_distinct(p: Seq<int>) -> bool {
    forall|i: int, j: int| 0 <= i < j < p.len() ==> #[trigger] p[i] != #[trigger] p[j]
}

proof fn lemma_may_flow_k_to_path(st: SysState, src: int, dst: int, k: nat) -> (p: Seq<int>)
    requires
        may_flow_k(st, src, dst, k),
    ensures
        valid_flow_path(st, p),
        p[0] == src,
        p.last() == dst,
    decreases k,
{
    if k == 0 {
        seq![src]
    } else if may_flow_k(st, src, dst, (k - 1) as nat) {
        lemma_may_flow_k_to_path(st, src, dst, (k - 1) as nat)
    } else {
        let mid = choose|mid: int|
            0 <= mid < st.count_spec()
            && may_flow_k(st, src, mid, (k - 1) as nat)
            && direct_flow(st, mid, dst);
        let p0 = lemma_may_flow_k_to_path(st, src, mid, (k - 1) as nat);
        p0.push(dst)
    }
}

proof fn lemma_path_to_may_flow_k(st: SysState, p: Seq<int>, k: nat)
    requires
        valid_flow_path(st, p),
        p.len() <= k + 1,
    ensures
        may_flow_k(st, p[0], p.last(), k),
    decreases k,
{
    if k == 0 {
        assert(p.len() == 1);
    } else if p.len() <= k {
        lemma_path_to_may_flow_k(st, p, (k - 1) as nat);
    } else {
        let pref = p.drop_last();
        lemma_path_to_may_flow_k(st, pref, (k - 1) as nat);
        assert(direct_flow(st, pref.last(), p.last()));
    }
}

/// Pigeonhole: any distinct sequence of integers in `0..bound` has length `<= bound`.
proof fn lemma_distinct_in_range_len(p: Seq<int>, bound: int)
    requires
        bound >= 0,
        path_distinct(p),
        forall|i: int| 0 <= i < p.len() ==> 0 <= #[trigger] p[i] && p[i] < bound,
    ensures
        p.len() <= bound,
    decreases bound,
{
    if bound == 0 {
        if p.len() > 0 {
            let x = p[0];
            assert(0 <= 0 && 0 < p.len());
            assert(0 <= x && x < bound);
        }
    } else if p.len() > 0 {
        let last_val = bound - 1;
        if exists|idx: int| 0 <= idx < p.len() && #[trigger] p[idx] == last_val {
            let idx = choose|idx: int| 0 <= idx < p.len() && p[idx] == last_val;
            let without = p.subrange(0, idx) + p.subrange(idx + 1, p.len() as int);
            assert(path_distinct(without)) by {
                assert forall|i: int, j: int| 0 <= i < j < without.len() implies #[trigger] without[i] != #[trigger] without[j] by {
                    let oi = if i < idx { i } else { i + 1 };
                    let oj = if j < idx { j } else { j + 1 };
                    assert(0 <= oi < oj < p.len());
                    assert(without[i] == p[oi]);
                    assert(without[j] == p[oj]);
                };
            };
            assert forall|i: int| 0 <= i < without.len() implies 0 <= #[trigger] without[i] && without[i] < last_val by {
                let oi = if i < idx { i } else { i + 1 };
                assert(without[i] == p[oi]);
                assert(oi != idx);
                assert(p[oi] != p[idx]);
            };
            lemma_distinct_in_range_len(without, last_val);
            assert(without.len() + 1 == p.len());
        } else {
            assert forall|i: int| 0 <= i < p.len() implies 0 <= #[trigger] p[i] && p[i] < last_val by {
                assert(p[i] != last_val);
            };
            lemma_distinct_in_range_len(p, last_val);
        }
    }
}

/// Loop-erasure: every valid flow path can be shortened to a simple (distinct-vertex) path.
#[verifier::rlimit(30)]
proof fn lemma_simplify_flow_path(st: SysState, p: Seq<int>) -> (q: Seq<int>)
    requires
        valid_flow_path(st, p),
    ensures
        valid_flow_path(st, q),
        path_distinct(q),
        q[0] == p[0],
        q.last() == p.last(),
    decreases p.len(),
{
    if path_distinct(p) {
        p
    } else {
        let (i, j) = choose|i: int, j: int| 0 <= i < j < p.len() && p[i] == p[j];
        let shorter = p.subrange(0, i) + p.subrange(j, p.len() as int);
        assert(shorter.len() < p.len());
        assert(valid_flow_path(st, shorter)) by {
            assert(shorter.len() >= 1);
            assert forall|k: int| 0 <= k < shorter.len() implies 0 <= #[trigger] shorter[k] && shorter[k] < st.count_spec() by {
                if k < i { assert(shorter[k] == p[k]); }
                else { assert(shorter[k] == p[j + (k - i)]); }
            };
            assert forall|k: int| 0 <= k && k + 1 < shorter.len() implies direct_flow(st, #[trigger] shorter[k], shorter[k + 1]) by {
                if k + 1 < i {
                    assert(shorter[k] == p[k] && shorter[k + 1] == p[k + 1]);
                } else if k + 1 == i {
                    assert(shorter[k] == p[i - 1] && shorter[k + 1] == p[j] && p[j] == p[i]);
                } else {
                    assert(shorter[k] == p[j + (k - i)] && shorter[k + 1] == p[j + (k + 1 - i)]);
                }
            };
        };
        assert(shorter[0] == p[0]) by {
            if i > 0 { assert(shorter[0] == p[0]); }
            else { assert(shorter[0] == p[j] && p[j] == p[0]); }
        };
        assert(shorter.last() == p.last());
        lemma_simplify_flow_path(st, shorter)
    }
}

proof fn lemma_may_flow_prepend_bounded(st: SysState, src: int, actor: int, obs: int, k: nat)
    requires
        st.wf(),
        0 <= src < st.count_spec(),
        0 <= actor < st.count_spec(),
        0 <= obs < st.count_spec(),
        direct_flow(st, src, actor),
        may_flow_k(st, actor, obs, k),
    ensures
        may_flow(st, src, obs),
{
    let p_tail = lemma_may_flow_k_to_path(st, actor, obs, k);
    let p_full = seq![src] + p_tail;
    assert(valid_flow_path(st, p_full)) by {
        assert forall|i: int| 0 <= i < p_full.len() implies 0 <= #[trigger] p_full[i] && p_full[i] < st.count_spec() by {
            if i == 0 { assert(p_full[0] == src); }
            else { assert(p_full[i] == p_tail[i - 1]); }
        };
        assert forall|i: int| 0 <= i && i + 1 < p_full.len() implies direct_flow(st, #[trigger] p_full[i], p_full[i + 1]) by {
            if i == 0 { assert(p_full[0] == src && p_full[1] == actor); }
            else { assert(p_full[i] == p_tail[i - 1] && p_full[i + 1] == p_tail[i]); }
        };
    };
    let q = lemma_simplify_flow_path(st, p_full);
    lemma_distinct_in_range_len(q, st.count_spec());
    assert(q.len() <= MAX_SYS_DOMAINS);
    lemma_path_to_may_flow_k(st, q, MAX_SYS_DOMAINS as nat);
}

/// Criterion 5: Exact Domain Observation Equivalence `equiv_for(obs, s1, s2)` (Rushby / seL4).
///
/// Two system states `s1`, `s2` are architecturally indistinguishable to observer `obs` iff:
///   1. Static system topology (`regions`, `count`, `nrows`, `current_beat`) agrees.
///   2. For EVERY domain `u` with `may_flow(s1, u, obs)`:
///        - All active rows `0 <= r < nrows` of `u`'s column agree bit-for-bit in `table`.
///        - `blocks[u]`, `emitted[u]`, `live_slots[u]`, and `sched.entry_at_spec(u)` agree.
///   3. Every domain `h` with `!may_flow(s1, h, obs)` may hold ARBITRARILY DIFFERENT data,
///      code, and scheduler state between `s1` and `s2`!
pub open spec fn equiv_for(obs: int, s1: SysState, s2: SysState) -> bool {
    &&& 0 <= obs < s1.count_spec()
    &&& s1.count_spec() == s2.count_spec()
    &&& s1.nrows_spec() == s2.nrows_spec()
    &&& s1.current_beat_spec() == s2.current_beat_spec()
    &&& s1.regions_spec() == s2.regions_spec()
    &&& (forall|u: int| 0 <= u < s1.count_spec() && may_flow(s1, u, obs) ==> (
        s1.block_at_spec(u) == s2.block_at_spec(u)
        && s1.emitted_at_spec(u) == s2.emitted_at_spec(u)
        && s1.live_slot_at_spec(u) == s2.live_slot_at_spec(u)
        && s1.entry_at_spec(u) == s2.entry_at_spec(u)
        && (forall|r: int| 0 <= r < s1.nrows_spec() ==>
            s1.table_view_spec()[u][r] == s2.table_view_spec()[u][r])
    ))
}

/// Reflexivity of `equiv_for`.
pub proof fn lemma_equiv_for_refl(obs: int, s: SysState)
    requires 0 <= obs < s.count_spec(),
    ensures equiv_for(obs, s, s),
{
}

/// `may_flow` depends only on `regions` and `count`, so `equiv_for` preserves `may_flow`.
pub proof fn lemma_may_flow_same_topology(s1: SysState, s2: SysState, src: int, dst: int, k: nat)
    requires
        s1.count_spec() == s2.count_spec(),
        s1.regions_spec() == s2.regions_spec(),
    ensures
        may_flow_k(s1, src, dst, k) == may_flow_k(s2, src, dst, k),
    decreases k,
{
    if k > 0 {
        lemma_may_flow_same_topology(s1, s2, src, dst, (k - 1) as nat);
        assert forall|mid: int| 0 <= mid < s1.count_spec() implies (
            (may_flow_k(s1, src, mid, (k - 1) as nat) && direct_flow(s1, mid, dst))
            == (may_flow_k(s2, src, mid, (k - 1) as nat) && direct_flow(s2, mid, dst))
        ) by {
            lemma_may_flow_same_topology(s1, s2, src, mid, (k - 1) as nat);
        };
    }
}

// ============================================================================
// Section 3: Concrete Emitted x86-64 Byte-Level Semantics, Refinement (α),
//            Unwinding & Whole-Beat / Multi-Beat Architectural Non-Interference
// ============================================================================

/// Outcome parameters for a domain dispatch step (covers clean completion, SMI shed,
/// overrun, fault with arbitrary partial torn writes confined to `table[actor]`, and rejected dispatch).
pub struct StepOutcome {
    pub elapsed_ticks: u64,
    pub smi_delta: u64,
    pub exit_kind: SlotExitKind,
    /// Arbitrary partial torn writes left in `table[actor]` on a non-clean exit (fault/overrun/SMI shed).
    pub torn_col: Seq<u64>,
}

pub open spec fn zero_col_spec() -> Seq<u64> {
    Seq::new(MAX_ROWS as nat, |_r: int| 0u64)
}

/// Abstract specification of `SysState::reset_torn_column(slot)`: zeroes column `slot` and clears `torn`.
pub open spec fn spec_reset_torn_abs(st: AbsSysState, slot: int) -> AbsSysState {
    if 0 <= slot < st.count && st.entries[slot].torn && !st.entries[slot].running {
        let next_e = DomainEntry { torn: false, ..st.entries[slot] };
        AbsSysState {
            entries: st.entries.update(slot, next_e),
            table: st.table.update(slot, zero_col_spec()),
            ..st
        }
    } else {
        st
    }
}

/// Arbitrary initial hardware volatile registers and 256-byte stack scratch passed to
/// concrete Ring-3 x86-64 execution (`block_emit::init_x86_state_arb`).
pub struct X86Noise {
    pub rax0: u64,
    pub r8_0: u64,
    pub r9_0: u64,
    pub r10_0: u64,
    pub r11_0: u64,
    pub cf0: bool,
    pub zf0: bool,
    pub sf0: bool,
    pub of0: bool,
    pub flags_valid0: bool,
    pub scratch0: Seq<u64>,
}

/// Abstract architectural state α(C) extracted from a concrete system snapshot.
pub struct AbsSysState {
    pub count: int,
    pub nrows: int,
    pub current_beat: u64,
    pub regions: RegionList,
    pub entries: Seq<DomainEntry>,
    pub table: Seq<Seq<u64>>,
    pub blocks: Seq<Option<BlockIr>>,
    pub emitted: Seq<Option<EmittedBlock>>,
    pub live_slots: Seq<LiveSwapSlot>,
}

/// Abstraction map α: maps `SysState` into `AbsSysState`.
pub open spec fn alpha(st: SysState) -> AbsSysState {
    AbsSysState {
        count: st.count_spec(),
        nrows: st.nrows_spec(),
        current_beat: st.current_beat_spec(),
        regions: st.regions_spec(),
        entries: Seq::new(MAX_SYS_DOMAINS as nat, |d: int| st.entry_at_spec(d)),
        table: st.table_view_spec(),
        blocks: Seq::new(MAX_SYS_DOMAINS as nat, |d: int| st.block_at_spec(d)),
        emitted: Seq::new(MAX_SYS_DOMAINS as nat, |d: int| st.emitted_at_spec(d)),
        live_slots: Seq::new(MAX_SYS_DOMAINS as nat, |d: int| st.live_slot_at_spec(d)),
    }
}

/// Abstract domain dispatchability directly on `AbsSysState` (matches `BeatScheduler::can_dispatch_spec`).
pub open spec fn abs_can_dispatch(st: AbsSysState, slot: int) -> bool {
    &&& 0 <= slot < st.count
    &&& !st.entries[slot].quarantined
    &&& !st.entries[slot].torn
    &&& !st.entries[slot].running
    &&& !(st.entries[slot].has_committed && st.entries[slot].clean_beat == st.current_beat)
    &&& sched::deps_ready_spec(st.entries, slot, st.current_beat)
}

/// Abstract IR transition `T_abstract(S, actor, outcome)`:
///   - If not dispatchable: no-op (rejected operation leaves state unchanged!).
///   - If dispatchable & `CleanUd2` within budget: evaluates `block_ir::eval_block` and commits clean.
///   - If dispatchable & faulted/overrun/SMI-shed: leaves table unchanged, marks torn + strike/SMI.
pub open spec fn spec_step_abstract(
    st: AbsSysState,
    actor: int,
    outcome: StepOutcome,
) -> AbsSysState {
    if !abs_can_dispatch(st, actor) || !(st.blocks[actor] is Some) {
        st
    } else {
        let b = st.blocks[actor]->Some_0;
        let started = DomainEntry { running: true, torn: true, ..st.entries[actor] };
        let next_e = finish_slot_next_entry_spec(
            started,
            outcome.elapsed_ticks,
            outcome.smi_delta,
            outcome.exit_kind,
            st.current_beat,
        );
        let is_clean = outcome.exit_kind == SlotExitKind::CleanUd2
            && outcome.elapsed_ticks <= started.budget_ticks;
        let next_table = if is_clean {
            eval_block(b, st.table, st.nrows)
        } else if outcome.torn_col.len() == MAX_ROWS {
            st.table.update(actor, outcome.torn_col)
        } else {
            st.table
        };
        AbsSysState {
            entries: st.entries.update(actor, next_e),
            table: next_table,
            ..st
        }
    }
}

/// Concrete emitted x86-64 machine-code transition `T_concrete_x86(S, actor, outcome, noise)`:
/// Executes the REAL emitted x86-64 bytes `st.emitted[actor].bytes_spec()` using
/// `block_emit::spec_exec_x86` from arbitrary volatile registers & stack scratch (`noise`)!
pub open spec fn spec_step_concrete_x86(
    st: AbsSysState,
    actor: int,
    outcome: StepOutcome,
    noise: X86Noise,
) -> AbsSysState {
    if !abs_can_dispatch(st, actor) || !(st.blocks[actor] is Some) || !(st.emitted[actor] is Some) {
        st
    } else {
        let b = st.blocks[actor]->Some_0;
        let eb = st.emitted[actor]->Some_0;
        let started = DomainEntry { running: true, torn: true, ..st.entries[actor] };
        let next_e = finish_slot_next_entry_spec(
            started,
            outcome.elapsed_ticks,
            outcome.smi_delta,
            outcome.exit_kind,
            st.current_beat,
        );
        let is_clean = outcome.exit_kind == SlotExitKind::CleanUd2
            && outcome.elapsed_ticks <= started.budget_ticks;
        let next_table = if is_clean {
            spec_exec_x86(
                eb.bytes_spec(),
                init_x86_state_arb(
                    st.table,
                    st.nrows as nat,
                    noise.rax0,
                    noise.r8_0,
                    noise.r9_0,
                    noise.r10_0,
                    noise.r11_0,
                    noise.cf0,
                    noise.zf0,
                    noise.sf0,
                    noise.of0,
                    noise.flags_valid0,
                    noise.scratch0,
                ),
                spec_block_steps(b, st.nrows as nat),
            ).table
        } else if outcome.torn_col.len() == MAX_ROWS {
            st.table.update(actor, outcome.torn_col)
        } else {
            st.table
        };
        AbsSysState {
            entries: st.entries.update(actor, next_e),
            table: next_table,
            ..st
        }
    }
}

/// Abstract well-formedness predicate matching `alpha(sys)` for `sys.wf()`.
pub open spec fn abs_slot_wf(st: AbsSysState, d: int) -> bool {
    let e = st.entries[d];
    &&& !e.running
    &&& sched::entry_wf(e, d)
    &&& e.dom_id == d as u16
    &&& st.blocks[d] is Some
    &&& st.emitted[d] is Some
    &&& ({
        let b = st.blocks[d]->Some_0;
        let eb = st.emitted[d]->Some_0;
        &&& block_is_wf(b)
        &&& b.write_col_spec() as int == d
        &&& eb.bytes_spec() =~= spec_emit_block(b)
        &&& spec_stream_valid(eb.bytes_spec(), 0, MAX_BLOCK_INSNS as int)
        &&& spec_stream_branches_aligned(eb.bytes_spec(), 0)
        &&& eb.digest_spec() == e.admitted_hash
        &&& e.admitted_sha256.words_spec() =~= spec_sha256(eb.bytes_spec())
        &&& st.regions.ft_at(code_pfn_spec(d)) == (FrameType::UserCode { dom: d as u16 })
        &&& is_owned_column_ft(st.regions.ft_at(col_pfn_spec(d)), d)
        &&& (forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c) ==> (
            0 <= c <= d
            && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, st.regions.ft_at(col_pfn_spec(c))).present
            && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, st.regions.ft_at(col_pfn_spec(c))).user
            && (c != d ==> dep_in_mask(e.deps_mask, c))
        ))
        &&& (forall|j: int| 0 <= j < d && dep_in_mask(e.deps_mask, j) ==> (
            allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, st.regions.ft_at(col_pfn_spec(j))).present
            && allowed_rights_spec(cap_pt::View::Domain { dom: d as u16 }, st.regions.ft_at(col_pfn_spec(j))).user
        ))
    })
}

pub open spec fn abs_wf(st: AbsSysState) -> bool {
    &&& 0 <= st.count <= MAX_SYS_DOMAINS
    &&& table_wf(st.table, st.nrows)
    &&& st.entries.len() == MAX_SYS_DOMAINS
    &&& st.blocks.len() == MAX_SYS_DOMAINS
    &&& st.emitted.len() == MAX_SYS_DOMAINS
    &&& st.live_slots.len() == MAX_SYS_DOMAINS
    &&& (forall|d: int| 0 <= d < st.count ==> #[trigger] abs_slot_wf(st, d))
}

/// Flow & observation equivalence lifted identically onto `AbsSysState`.
pub open spec fn abs_direct_flow(st: AbsSysState, src: int, dst: int) -> bool {
    0 <= src < st.count && 0 <= dst < st.count && (
        src == dst
        || match st.regions.ft_at(col_pfn_spec(src)) {
            FrameType::Column { owner, readers_mask } =>
                owner as int == src && domain_can_read_col(dst as u16, readers_mask),
            _ => false,
        }
    )
}

pub open spec fn abs_may_flow_k(st: AbsSysState, src: int, dst: int, k: nat) -> bool
    decreases k,
{
    if k == 0 {
        0 <= src < st.count && src == dst
    } else {
        abs_may_flow_k(st, src, dst, (k - 1) as nat)
        || exists|mid: int|
            0 <= mid < st.count
            && abs_may_flow_k(st, src, mid, (k - 1) as nat)
            && abs_direct_flow(st, mid, dst)
    }
}

pub open spec fn abs_may_flow(st: AbsSysState, src: int, dst: int) -> bool {
    abs_may_flow_k(st, src, dst, MAX_SYS_DOMAINS as nat)
}

pub open spec fn abs_equiv_for(obs: int, s1: AbsSysState, s2: AbsSysState) -> bool {
    &&& 0 <= obs < s1.count
    &&& s1.count == s2.count
    &&& s1.nrows == s2.nrows
    &&& s1.current_beat == s2.current_beat
    &&& s1.regions == s2.regions
    &&& (forall|u: int| 0 <= u < s1.count && abs_may_flow(s1, u, obs) ==> (
        s1.blocks[u] == s2.blocks[u]
        && s1.emitted[u] == s2.emitted[u]
        && s1.live_slots[u] == s2.live_slots[u]
        && s1.entries[u] == s2.entries[u]
        && (forall|r: int| 0 <= r < s1.nrows ==> s1.table[u][r] == s2.table[u][r])
    ))
}

/// Bridge: `SysState::wf()` implies `abs_wf(alpha(sys))`.
pub proof fn lemma_alpha_wf(sys: &SysState)
    requires sys.wf(),
    ensures abs_wf(alpha(*sys)),
{
    let a = alpha(*sys);
    assert forall|d: int| 0 <= d < a.count implies #[trigger] abs_slot_wf(a, d) by {
        assert(sys_slot_wf(sys.sched, sys.regions, sys.blocks@, sys.emitted@, sys.live_slots@, d));
        sys.sched.lemma_sched_entry_wf(d);
        assert(a.entries[d] == sys.entry_at_spec(d));
        assert(a.blocks[d] == sys.block_at_spec(d));
        assert(a.emitted[d] == sys.emitted_at_spec(d));
    };
}

/// Bridge: `may_flow` on `SysState` equals `abs_may_flow` on `alpha(sys)`.
pub proof fn lemma_alpha_may_flow(sys: SysState, src: int, dst: int, k: nat)
    ensures may_flow_k(sys, src, dst, k) == abs_may_flow_k(alpha(sys), src, dst, k),
    decreases k,
{
    let a = alpha(sys);
    if k > 0 {
        lemma_alpha_may_flow(sys, src, dst, (k - 1) as nat);
        if may_flow_k(sys, src, dst, k) && !may_flow_k(sys, src, dst, (k - 1) as nat) {
            let mid = choose|mid: int|
                0 <= mid < sys.count_spec()
                && may_flow_k(sys, src, mid, (k - 1) as nat)
                && direct_flow(sys, mid, dst);
            lemma_alpha_may_flow(sys, src, mid, (k - 1) as nat);
            assert(abs_direct_flow(a, mid, dst));
        }
        if abs_may_flow_k(a, src, dst, k) && !abs_may_flow_k(a, src, dst, (k - 1) as nat) {
            let mid = choose|mid: int|
                0 <= mid < a.count
                && abs_may_flow_k(a, src, mid, (k - 1) as nat)
                && abs_direct_flow(a, mid, dst);
            lemma_alpha_may_flow(sys, src, mid, (k - 1) as nat);
            assert(direct_flow(sys, mid, dst));
        }
    }
}

/// Bridge: `equiv_for` on `SysState` equals `abs_equiv_for` on `alpha(s1), alpha(s2)`.
pub proof fn lemma_alpha_equiv_for(obs: int, s1: SysState, s2: SysState)
    requires
        s1.wf(),
        s2.wf(),
    ensures equiv_for(obs, s1, s2) == abs_equiv_for(obs, alpha(s1), alpha(s2)),
{
    let a1 = alpha(s1);
    let a2 = alpha(s2);
    assert forall|u: int| 0 <= u < s1.count_spec() implies (
        may_flow(s1, u, obs) == abs_may_flow(a1, u, obs)
        && a1.blocks[u] == s1.block_at_spec(u)
        && a2.blocks[u] == s2.block_at_spec(u)
        && a1.emitted[u] == s1.emitted_at_spec(u)
        && a2.emitted[u] == s2.emitted_at_spec(u)
        && a1.live_slots[u] == s1.live_slot_at_spec(u)
        && a2.live_slots[u] == s2.live_slot_at_spec(u)
        && a1.entries[u] == s1.entry_at_spec(u)
        && a2.entries[u] == s2.entry_at_spec(u)
    ) by {
        lemma_alpha_may_flow(s1, u, obs, MAX_SYS_DOMAINS as nat);
    };
    if equiv_for(obs, s1, s2) {
        assert forall|u: int| 0 <= u < a1.count && abs_may_flow(a1, u, obs) implies (
            a1.blocks[u] == a2.blocks[u]
            && a1.emitted[u] == a2.emitted[u]
            && a1.live_slots[u] == a2.live_slots[u]
            && a1.entries[u] == a2.entries[u]
            && (forall|r: int| 0 <= r < a1.nrows ==> a1.table[u][r] == a2.table[u][r])
        ) by {
            lemma_alpha_may_flow(s1, u, obs, MAX_SYS_DOMAINS as nat);
            assert(may_flow(s1, u, obs));
            assert(a1.table == s1.table_view_spec());
            assert(a2.table == s2.table_view_spec());
        };
        assert(abs_equiv_for(obs, a1, a2));
    }
    if abs_equiv_for(obs, a1, a2) {
        assert forall|u: int| 0 <= u < s1.count_spec() && may_flow(s1, u, obs) implies (
            s1.block_at_spec(u) == s2.block_at_spec(u)
            && s1.emitted_at_spec(u) == s2.emitted_at_spec(u)
            && s1.live_slot_at_spec(u) == s2.live_slot_at_spec(u)
            && s1.entry_at_spec(u) == s2.entry_at_spec(u)
            && (forall|r: int| 0 <= r < s1.nrows_spec() ==> s1.table_view_spec()[u][r] == s2.table_view_spec()[u][r])
        ) by {
            lemma_alpha_may_flow(s1, u, obs, MAX_SYS_DOMAINS as nat);
            assert(abs_may_flow(a1, u, obs));
            assert(a1.table == s1.table_view_spec());
            assert(a2.table == s2.table_view_spec());
        };
        assert(equiv_for(obs, s1, s2));
    }
}

/// Helper: `abs_may_flow` depends only on `count` and `regions`.
proof fn lemma_abs_may_flow_same_topology(s1: AbsSysState, s2: AbsSysState, src: int, dst: int, k: nat)
    requires
        s1.count == s2.count,
        s1.regions == s2.regions,
    ensures
        abs_may_flow_k(s1, src, dst, k) == abs_may_flow_k(s2, src, dst, k),
    decreases k,
{
    if k > 0 {
        lemma_abs_may_flow_same_topology(s1, s2, src, dst, (k - 1) as nat);
        if abs_may_flow_k(s1, src, dst, k) && !abs_may_flow_k(s1, src, dst, (k - 1) as nat) {
            let mid = choose|mid: int|
                0 <= mid < s1.count
                && abs_may_flow_k(s1, src, mid, (k - 1) as nat)
                && abs_direct_flow(s1, mid, dst);
            lemma_abs_may_flow_same_topology(s1, s2, src, mid, (k - 1) as nat);
            assert(abs_direct_flow(s2, mid, dst));
        }
        if abs_may_flow_k(s2, src, dst, k) && !abs_may_flow_k(s2, src, dst, (k - 1) as nat) {
            let mid = choose|mid: int|
                0 <= mid < s2.count
                && abs_may_flow_k(s2, src, mid, (k - 1) as nat)
                && abs_direct_flow(s2, mid, dst);
            lemma_abs_may_flow_same_topology(s1, s2, src, mid, (k - 1) as nat);
            assert(abs_direct_flow(s1, mid, dst));
        }
    }
}

/// Path transitivity on `AbsSysState`: `abs_direct_flow(s, src, actor) && abs_may_flow(s, actor, obs) ==> abs_may_flow(s, src, obs)`.
spec fn abs_valid_path(st: AbsSysState, p: Seq<int>) -> bool {
    p.len() >= 1
    && (forall|i: int| 0 <= i < p.len() ==> 0 <= #[trigger] p[i] && p[i] < st.count)
    && (forall|i: int| 0 <= i && i + 1 < p.len() ==> abs_direct_flow(st, #[trigger] p[i], p[i + 1]))
}

proof fn lemma_abs_mf_to_path(st: AbsSysState, src: int, dst: int, k: nat) -> (p: Seq<int>)
    requires abs_may_flow_k(st, src, dst, k),
    ensures abs_valid_path(st, p), p[0] == src, p.last() == dst,
    decreases k,
{
    if k == 0 {
        seq![src]
    } else if abs_may_flow_k(st, src, dst, (k - 1) as nat) {
        lemma_abs_mf_to_path(st, src, dst, (k - 1) as nat)
    } else {
        let mid = choose|mid: int|
            0 <= mid < st.count
            && abs_may_flow_k(st, src, mid, (k - 1) as nat)
            && abs_direct_flow(st, mid, dst);
        let pref = lemma_abs_mf_to_path(st, src, mid, (k - 1) as nat);
        pref.push(dst)
    }
}

proof fn lemma_abs_path_to_mf(st: AbsSysState, p: Seq<int>, k: nat)
    requires abs_valid_path(st, p), p.len() <= k + 1,
    ensures abs_may_flow_k(st, p[0], p.last(), k),
    decreases k,
{
    if k == 0 {
        assert(p.len() == 1);
    } else if p.len() <= k {
        lemma_abs_path_to_mf(st, p, (k - 1) as nat);
    } else {
        let pref = p.drop_last();
        lemma_abs_path_to_mf(st, pref, (k - 1) as nat);
        assert(abs_direct_flow(st, pref.last(), p.last()));
    }
}

#[verifier::rlimit(25)]
proof fn lemma_abs_valid_path_splice(st: AbsSysState, p: Seq<int>, i: int, j: int) -> (shorter: Seq<int>)
    requires
        abs_valid_path(st, p),
        0 <= i < j < p.len(),
        p[i] == p[j],
    ensures
        shorter == p.subrange(0, i) + p.subrange(j, p.len() as int),
        abs_valid_path(st, shorter),
        shorter.len() < p.len(),
        shorter[0] == p[0],
        shorter.last() == p.last(),
{
    let shorter = p.subrange(0, i) + p.subrange(j, p.len() as int);
    assert(shorter.len() == i + (p.len() - j));
    assert forall|k: int| 0 <= k < shorter.len() implies 0 <= #[trigger] shorter[k] && shorter[k] < st.count by {
        if k < i {
            let v = p[k];
            assert(shorter[k] == v);
        } else {
            let idx = j + (k - i);
            let v = p[idx];
            assert(shorter[k] == v);
        }
    };
    assert forall|k: int| 0 <= k && k + 1 < shorter.len() implies abs_direct_flow(st, #[trigger] shorter[k], shorter[k + 1]) by {
        if k + 1 < i {
            let a = p[k];
            let b = p[k + 1];
            assert(shorter[k] == a && shorter[k + 1] == b);
        } else if k + 1 == i {
            let a = p[i - 1];
            let b = p[i];
            assert(shorter[k] == a && shorter[k + 1] == p[j] && p[j] == b);
        } else {
            let idx = j + (k - i);
            let a = p[idx];
            let b = p[idx + 1];
            assert(shorter[k] == a && shorter[k + 1] == b);
        }
    };
    if i > 0 {
        assert(shorter[0] == p[0]);
    } else {
        assert(shorter[0] == p[j] && p[j] == p[0]);
    }
    assert(shorter.last() == p.last());
    shorter
}

proof fn lemma_abs_simplify_path(st: AbsSysState, p: Seq<int>) -> (q: Seq<int>)
    requires abs_valid_path(st, p),
    ensures abs_valid_path(st, q), path_distinct(q), q[0] == p[0], q.last() == p.last(),
    decreases p.len(),
{
    if path_distinct(p) {
        p
    } else {
        let (i, j) = choose|i: int, j: int| 0 <= i < j < p.len() && p[i] == p[j];
        let shorter = lemma_abs_valid_path_splice(st, p, i, j);
        lemma_abs_simplify_path(st, shorter)
    }
}

pub proof fn lemma_abs_may_flow_step_back(st: AbsSysState, src: int, actor: int, obs: int)
    requires
        0 <= st.count <= MAX_SYS_DOMAINS,
        0 <= src < st.count,
        0 <= actor < st.count,
        0 <= obs < st.count,
        abs_direct_flow(st, src, actor),
        abs_may_flow(st, actor, obs),
    ensures
        abs_may_flow(st, src, obs),
{
    let p_tail = lemma_abs_mf_to_path(st, actor, obs, MAX_SYS_DOMAINS as nat);
    let p_full = seq![src] + p_tail;
    assert(abs_valid_path(st, p_full)) by {
        assert forall|i: int| 0 <= i < p_full.len() implies 0 <= #[trigger] p_full[i] && p_full[i] < st.count by {
            if i == 0 { assert(p_full[0] == src); }
            else { assert(p_full[i] == p_tail[i - 1]); }
        };
        assert forall|i: int| 0 <= i && i + 1 < p_full.len() implies abs_direct_flow(st, #[trigger] p_full[i], p_full[i + 1]) by {
            if i == 0 { assert(p_full[0] == src && p_full[1] == actor); }
            else { assert(p_full[i] == p_tail[i - 1] && p_full[i + 1] == p_tail[i]); }
        };
    };
    let q = lemma_abs_simplify_path(st, p_full);
    lemma_distinct_in_range_len(q, st.count);
    lemma_abs_path_to_mf(st, q, MAX_SYS_DOMAINS as nat);
}

// ---------------------------------------------------------------------------
// MASTER THEOREM 1 — Concrete x86-64 Byte-Level Refinement (`α(T_concrete) == T_abstract(α)`)
// ---------------------------------------------------------------------------
pub proof fn theorem_concrete_x86_refines_abstract_step(
    st: AbsSysState,
    actor: int,
    outcome: StepOutcome,
    noise: X86Noise,
)
    requires
        abs_wf(st),
        noise.scratch0.len() == MAX_NODES,
    ensures
        spec_step_concrete_x86(st, actor, outcome, noise).table =~= spec_step_abstract(st, actor, outcome).table,
        spec_step_concrete_x86(st, actor, outcome, noise).entries =~= spec_step_abstract(st, actor, outcome).entries,
        spec_step_concrete_x86(st, actor, outcome, noise) =~= spec_step_abstract(st, actor, outcome),
        abs_wf(spec_step_concrete_x86(st, actor, outcome, noise)),
{
    if abs_can_dispatch(st, actor) {
        assert(abs_slot_wf(st, actor));
    }
    if abs_can_dispatch(st, actor) && st.blocks[actor] is Some && st.emitted[actor] is Some {
        let b = st.blocks[actor]->Some_0;
        let eb = st.emitted[actor]->Some_0;
        let started = DomainEntry { running: true, torn: true, ..st.entries[actor] };
        let is_clean = outcome.exit_kind == SlotExitKind::CleanUd2
            && outcome.elapsed_ticks <= started.budget_ticks;
        if is_clean {
            lemma_spec_emit_exec_refines_ir_arb(
                b,
                st.table,
                st.nrows as nat,
                noise.rax0,
                noise.r8_0,
                noise.r9_0,
                noise.r10_0,
                noise.r11_0,
                noise.cf0,
                noise.zf0,
                noise.sf0,
                noise.of0,
                noise.flags_valid0,
                noise.scratch0,
            );
            lemma_sys_block_confinement(b, st.table, st.nrows);
            assert(spec_step_concrete_x86(st, actor, outcome, noise).table =~= eval_block(b, st.table, st.nrows));
        }
        let next_st = spec_step_concrete_x86(st, actor, outcome, noise);
        let abs_st = spec_step_abstract(st, actor, outcome);
        assert(next_st.entries =~= abs_st.entries);
        assert(next_st.table =~= abs_st.table);
        assert(next_st =~= abs_st);
        assert(abs_wf(next_st)) by {
            assert forall|d: int| 0 <= d < next_st.count implies #[trigger] abs_slot_wf(next_st, d) by {
                assert(abs_slot_wf(st, d));
                if d != actor {
                    assert(next_st.entries[d] == st.entries[d]);
                } else {
                    assert(sched::entry_wf(st.entries[actor], actor));
                    assert(sched::entry_wf(started, actor));
                }
            };
        };
    }
}

// ---------------------------------------------------------------------------
// MASTER THEOREM 2 — Unwinding Step 1: Local Respect at Emitted x86-64 Bytes
// ---------------------------------------------------------------------------
/// If domain `actor` is NOT permitted to flow to `obs` (`!abs_may_flow(st, actor, obs)`),
/// then executing `actor`'s real emitted x86-64 machine code (under ANY outcome: clean,
/// faulted, overrun, SMI-shed, or rejected, and ANY volatile register/scratch noise)
/// leaves `obs`'s architectural observation completely unchanged!
pub proof fn theorem_local_respect_x86(
    st: AbsSysState,
    actor: int,
    obs: int,
    outcome: StepOutcome,
    noise: X86Noise,
)
    requires
        abs_wf(st),
        0 <= obs < st.count,
        !abs_may_flow(st, actor, obs),
        noise.scratch0.len() == MAX_NODES,
    ensures
        abs_equiv_for(obs, st, spec_step_concrete_x86(st, actor, outcome, noise)),
        abs_wf(spec_step_concrete_x86(st, actor, outcome, noise)),
{
    theorem_concrete_x86_refines_abstract_step(st, actor, outcome, noise);
    let next = spec_step_concrete_x86(st, actor, outcome, noise);
    if abs_can_dispatch(st, actor) && st.blocks[actor] is Some {
        assert(abs_slot_wf(st, actor));
        let b = st.blocks[actor]->Some_0;
        lemma_sys_block_confinement(b, st.table, st.nrows);
        assert forall|u: int| 0 <= u < st.count && abs_may_flow(st, u, obs) implies (
            st.blocks[u] == next.blocks[u]
            && st.emitted[u] == next.emitted[u]
            && st.live_slots[u] == next.live_slots[u]
            && st.entries[u] == next.entries[u]
            && (forall|r: int| 0 <= r < st.nrows ==> st.table[u][r] == next.table[u][r])
        ) by {
            assert(u != actor);
            assert(u != b.write_col_spec() as int);
            assert(next.entries[u] == st.entries[u]);
        };
    }
}

// ---------------------------------------------------------------------------
// MASTER THEOREM 3 — Unwinding Step 2: Weak Step Consistency at Emitted x86-64 Bytes
// ---------------------------------------------------------------------------
/// If `s1` and `s2` are indistinguishable to `obs` (`abs_equiv_for(obs, s1, s2)`), then
/// executing ANY domain `actor` (whether `actor ~> obs` OR `!(actor ~> obs)`, clean OR
/// faulted/overrun/SMI-shed/rejected, even with DIFFERENT volatile registers & stack scratch
/// `noise1` vs `noise2`!) preserves `abs_equiv_for(obs, next1, next2)`!
pub proof fn theorem_step_noninterference_x86(
    s1: AbsSysState,
    s2: AbsSysState,
    actor: int,
    obs: int,
    outcome1: StepOutcome,
    outcome2: StepOutcome,
    noise1: X86Noise,
    noise2: X86Noise,
)
    requires
        abs_wf(s1),
        abs_wf(s2),
        abs_equiv_for(obs, s1, s2),
        abs_may_flow(s1, actor, obs) ==> outcome1 == outcome2,
        noise1.scratch0.len() == MAX_NODES,
        noise2.scratch0.len() == MAX_NODES,
    ensures
        abs_wf(spec_step_concrete_x86(s1, actor, outcome1, noise1)),
        abs_wf(spec_step_concrete_x86(s2, actor, outcome2, noise2)),
        abs_equiv_for(
            obs,
            spec_step_concrete_x86(s1, actor, outcome1, noise1),
            spec_step_concrete_x86(s2, actor, outcome2, noise2),
        ),
{
    theorem_concrete_x86_refines_abstract_step(s1, actor, outcome1, noise1);
    theorem_concrete_x86_refines_abstract_step(s2, actor, outcome2, noise2);
    let n1 = spec_step_concrete_x86(s1, actor, outcome1, noise1);
    let n2 = spec_step_concrete_x86(s2, actor, outcome2, noise2);

    if !(0 <= actor < s1.count) {
        assert(n1 == s1 && n2 == s2);
    } else if !abs_may_flow(s1, actor, obs) {
        // Local Respect on both sides — even when `outcome1 != outcome2` (e.g. `actor` commits
        // cleanly in `s1` while faulting with arbitrary torn writes in `s2`)!
        assert(!abs_may_flow(s2, actor, obs)) by {
            lemma_abs_may_flow_same_topology(s1, s2, actor, obs, MAX_SYS_DOMAINS as nat);
        };
        theorem_local_respect_x86(s1, actor, obs, outcome1, noise1);
        theorem_local_respect_x86(s2, actor, obs, outcome2, noise2);
        assert forall|u: int| 0 <= u < n1.count && abs_may_flow(n1, u, obs) implies (
            n1.blocks[u] == n2.blocks[u]
            && n1.emitted[u] == n2.emitted[u]
            && n1.live_slots[u] == n2.live_slots[u]
            && n1.entries[u] == n2.entries[u]
            && (forall|r: int| 0 <= r < n1.nrows ==> n1.table[u][r] == n2.table[u][r])
        ) by {
            lemma_abs_may_flow_same_topology(s1, n1, u, obs, MAX_SYS_DOMAINS as nat);
            lemma_abs_may_flow_same_topology(s1, s2, u, obs, MAX_SYS_DOMAINS as nat);
            assert(abs_may_flow(s1, u, obs));
            assert(abs_may_flow(s2, u, obs));
        };
    } else {
        // `abs_may_flow(s1, actor, obs)` holds => `outcome1 == outcome2`.
        // Prove every upstream dependency & readable column of `actor` also flows to `obs`,
        // so `s1` and `s2` agree on `can_dispatch`, `block`, and `read_mask` inputs.
        assert(outcome1 == outcome2);
        assert(abs_slot_wf(s1, actor));
        assert(abs_slot_wf(s2, actor));
        assert(s1.blocks[actor] == s2.blocks[actor]);
        assert(s1.entries[actor] == s2.entries[actor]);
        let b = s1.blocks[actor]->Some_0;

        // Every column `c` in `b.read_mask` has `abs_direct_flow(s1, c, actor)`, so `abs_may_flow(s1, c, obs)`!
        assert forall|c: int| 0 <= c < MAX_COLS && col_in_mask(b.read_mask_spec(), c) implies
            abs_may_flow(s1, c, obs)
        by {
            assert(0 <= c <= actor);
            if c == actor {
                assert(abs_direct_flow(s1, c, actor));
            } else {
                assert(abs_slot_wf(s1, c));
                let r = allowed_rights_spec(cap_pt::View::Domain { dom: actor as u16 }, s1.regions.ft_at(col_pfn_spec(c)));
                assert(r.present && r.user);
                let rm = match s1.regions.ft_at(col_pfn_spec(c)) { FrameType::Column { readers_mask, .. } => readers_mask, _ => 0u64 };
                assert(domain_can_read_col(actor as u16, rm));
                assert(abs_direct_flow(s1, c, actor));
            }
            lemma_abs_may_flow_step_back(s1, c, actor, obs);
        };

        // By `abs_slot_wf`, every `dep_in_mask(deps_mask, j)` is `cap_pt`-authorized for `actor`,
        // hence `abs_direct_flow(s1, j, actor)` and `abs_may_flow(s1, j, obs)`.
        assert(abs_can_dispatch(s1, actor) == abs_can_dispatch(s2, actor)) by {
            assert forall|j: int| 0 <= j < actor && dep_in_mask(s1.entries[actor].deps_mask, j) implies
                s1.entries[j] == s2.entries[j]
            by {
                assert(abs_slot_wf(s1, j));
                let r = allowed_rights_spec(cap_pt::View::Domain { dom: actor as u16 }, s1.regions.ft_at(col_pfn_spec(j)));
                assert(r.present && r.user);
                let rm = match s1.regions.ft_at(col_pfn_spec(j)) { FrameType::Column { readers_mask, .. } => readers_mask, _ => 0u64 };
                assert(domain_can_read_col(actor as u16, rm));
                assert(abs_direct_flow(s1, j, actor));
                lemma_abs_may_flow_step_back(s1, j, actor, obs);
                assert(abs_may_flow(s1, j, obs));
            };
        };

        if abs_can_dispatch(s1, actor) {
            assert(table_eq_on_mask(s1.table, s2.table, b.read_mask_spec(), s1.nrows));
            lemma_sys_block_determinism(b, s1.table, s2.table, s1.nrows);
            lemma_sys_block_confinement(b, s1.table, s1.nrows);
            lemma_sys_block_confinement(b, s2.table, s2.nrows);
            assert forall|u: int| 0 <= u < n1.count && abs_may_flow(n1, u, obs) implies (
                n1.blocks[u] == n2.blocks[u]
                && n1.emitted[u] == n2.emitted[u]
                && n1.live_slots[u] == n2.live_slots[u]
                && n1.entries[u] == n2.entries[u]
                && (forall|r: int| 0 <= r < n1.nrows ==> n1.table[u][r] == n2.table[u][r])
            ) by {
                lemma_abs_may_flow_same_topology(s1, n1, u, obs, MAX_SYS_DOMAINS as nat);
                assert(abs_may_flow(s1, u, obs));
                if u == actor {
                    assert(n1.entries[actor] == n2.entries[actor]);
                } else {
                    assert(u != b.write_col_spec() as int);
                    assert(n1.entries[u] == s1.entries[u]);
                    assert(n2.entries[u] == s2.entries[u]);
                }
            };
        } else {
            assert(n1 == s1 && n2 == s2);
        }
    }
}

// ---------------------------------------------------------------------------
// MASTER THEOREM 4 — Whole-Beat & Multi-Beat Emitted x86-64 Non-Interference
// ---------------------------------------------------------------------------

/// Runs a full topological beat `0..k` of real emitted x86-64 domain blocks.
pub open spec fn spec_run_beat_prefix_x86(
    st: AbsSysState,
    k: int,
    outcomes: spec_fn(int) -> StepOutcome,
    noises: spec_fn(int) -> X86Noise,
) -> AbsSysState
    decreases k,
{
    if k <= 0 {
        st
    } else {
        let prev = spec_run_beat_prefix_x86(st, k - 1, outcomes, noises);
        spec_step_concrete_x86(prev, k - 1, outcomes(k - 1), noises(k - 1))
    }
}

pub open spec fn spec_run_whole_beat_x86(
    st: AbsSysState,
    outcomes: spec_fn(int) -> StepOutcome,
    noises: spec_fn(int) -> X86Noise,
) -> AbsSysState {
    spec_run_beat_prefix_x86(st, st.count, outcomes, noises)
}

pub open spec fn spec_advance_beat_abs(st: AbsSysState) -> AbsSysState {
    if st.current_beat < u64::MAX {
        AbsSysState { current_beat: (st.current_beat + 1) as u64, ..st }
    } else {
        st
    }
}

/// Runs `beats` consecutive full scheduled beats of real emitted x86-64 machine code.
pub open spec fn spec_run_multi_beat_x86(
    st: AbsSysState,
    beats: nat,
    outcomes: spec_fn(nat, int) -> StepOutcome,
    noises: spec_fn(nat, int) -> X86Noise,
) -> AbsSysState
    decreases beats,
{
    if beats == 0 {
        st
    } else {
        let b_idx = (beats - 1) as nat;
        let prev = spec_run_multi_beat_x86(st, b_idx, outcomes, noises);
        let started = spec_advance_beat_abs(prev);
        spec_run_whole_beat_x86(
            started,
            |slot: int| outcomes(b_idx, slot),
            |slot: int| noises(b_idx, slot),
        )
    }
}

proof fn lemma_beat_prefix_noninterference_x86(
    s1: AbsSysState,
    s2: AbsSysState,
    k: int,
    obs: int,
    outcomes1: spec_fn(int) -> StepOutcome,
    outcomes2: spec_fn(int) -> StepOutcome,
    noises1: spec_fn(int) -> X86Noise,
    noises2: spec_fn(int) -> X86Noise,
)
    requires
        abs_wf(s1),
        abs_wf(s2),
        abs_equiv_for(obs, s1, s2),
        0 <= k <= s1.count,
        forall|d: int| 0 <= d < k && abs_may_flow(s1, d, obs) ==> outcomes1(d) == outcomes2(d),
        forall|d: int| 0 <= d < k ==> (#[trigger] noises1(d)).scratch0.len() == MAX_NODES,
        forall|d: int| 0 <= d < k ==> (#[trigger] noises2(d)).scratch0.len() == MAX_NODES,
    ensures
        abs_wf(spec_run_beat_prefix_x86(s1, k, outcomes1, noises1)),
        abs_wf(spec_run_beat_prefix_x86(s2, k, outcomes2, noises2)),
        spec_run_beat_prefix_x86(s1, k, outcomes1, noises1).count == s1.count,
        spec_run_beat_prefix_x86(s2, k, outcomes2, noises2).count == s2.count,
        spec_run_beat_prefix_x86(s1, k, outcomes1, noises1).regions == s1.regions,
        spec_run_beat_prefix_x86(s2, k, outcomes2, noises2).regions == s2.regions,
        abs_equiv_for(
            obs,
            spec_run_beat_prefix_x86(s1, k, outcomes1, noises1),
            spec_run_beat_prefix_x86(s2, k, outcomes2, noises2),
        ),
    decreases k,
{
    if k > 0 {
        lemma_beat_prefix_noninterference_x86(s1, s2, k - 1, obs, outcomes1, outcomes2, noises1, noises2);
        let p1 = spec_run_beat_prefix_x86(s1, k - 1, outcomes1, noises1);
        let p2 = spec_run_beat_prefix_x86(s2, k - 1, outcomes2, noises2);
        assert(abs_may_flow(p1, k - 1, obs) == abs_may_flow(s1, k - 1, obs)) by {
            lemma_abs_may_flow_same_topology(s1, p1, k - 1, obs, MAX_SYS_DOMAINS as nat);
        };
        theorem_step_noninterference_x86(p1, p2, k - 1, obs, outcomes1(k - 1), outcomes2(k - 1), noises1(k - 1), noises2(k - 1));
    }
}

/// **MASTER WHOLE-BEAT ARCHITECTURAL NON-INTERFERENCE + 4-LEVEL HARDWARE KPTI THEOREM:**
/// For ANY two well-formed `SysState`s `s1`, `s2` indistinguishable to observer `obs`:
///   1. Executing a complete scheduled beat of REAL emitted x86-64 machine code across ALL domains
///      — even with DIFFERENT volatile registers/scratch (`noises1` vs `noises2`) AND DIFFERENT
///      step outcomes (`outcomes1` vs `outcomes2`, e.g., a secret non-flowing domain commits cleanly
///      in `s1` while faulting with arbitrary torn writes in `s2`!) — preserves `abs_equiv_for(obs, ...)`.
///   2. Simultaneously, EVERY physical column/code frame's leaf PTEs satisfy
///      `cap_pt::theorem_hardware_kpti_noninterference` AND ANY 4-level page-table memories
///      refining `s1.regions_spec()` satisfy `cap_pt::theorem_walk_4level_kpti_isolation`
///      (rejecting `PS=1` huge pages, `PAT=1` leaves, and non-`PageTable` intermediate frames!).
pub open spec fn hw_kpti_pair_isolated(regions: RegionList, d1: u16, d2: u16, pfn: u64) -> bool {
    let pte1 = canonical_pte_spec(pfn, allowed_rights_spec(cap_pt::View::Domain { dom: d1 }, regions.ft_at(pfn)));
    let pte2 = canonical_pte_spec(pfn, allowed_rights_spec(cap_pt::View::Domain { dom: d2 }, regions.ft_at(pfn)));
    !(cap_pt::pte_user_writable(pte1) && cap_pt::pte_user_writable(pte2))
    && (cap_pt::pte_user_executable(pte1) ==> (!cap_pt::pte_is_writable(pte1) && !cap_pt::pte_user_readable(pte2)))
}

/// Composes `cap_pt::theorem_walk_4level_kpti_isolation` directly with `SysState::regions_spec()`!
pub proof fn theorem_system_4level_kpti_isolation(
    sys: &SysState,
    pt1: spec_fn(u64, u64) -> u64,
    cr3_1: u64,
    pt2: spec_fn(u64, u64) -> u64,
    cr3_2: u64,
    d1: u16,
    d2: u16,
    va1: u64,
    va2: u64,
)
    requires
        sys.wf(),
        d1 != d2,
        address_space_refines_view(pt1, cr3_1, &sys.regions_spec(), cap_pt::View::Domain { dom: d1 }),
        address_space_refines_view(pt2, cr3_2, &sys.regions_spec(), cap_pt::View::Domain { dom: d2 }),
    ensures
        walk_4level_status(pt1, cr3_1, &sys.regions_spec(), va1) !== WalkStatus::IllegalHugePage,
        walk_4level_status(pt1, cr3_1, &sys.regions_spec(), va1) !== WalkStatus::IllegalTableFrame,
        walk_4level_status(pt2, cr3_2, &sys.regions_spec(), va2) !== WalkStatus::IllegalHugePage,
        walk_4level_status(pt2, cr3_2, &sys.regions_spec(), va2) !== WalkStatus::IllegalTableFrame,
        match (walk_4level(pt1, cr3_1, va1), walk_4level(pt2, cr3_2, va2)) {
            (Some(r1), Some(r2)) if r1.pfn == r2.pfn => {
                &&& !(r1.user && r1.writable && r2.user && r2.writable)
                &&& ((r1.user && r1.executable) ==> (!r1.writable && !r2.user))
            },
            _ => true,
        },
{
    theorem_walk_4level_kpti_isolation(pt1, cr3_1, pt2, cr3_2, &sys.regions_spec(), d1, d2, va1, va2);
}

pub proof fn theorem_whole_beat_noninterference_x86(
    s1: &SysState,
    s2: &SysState,
    obs: int,
    outcomes1: spec_fn(int) -> StepOutcome,
    outcomes2: spec_fn(int) -> StepOutcome,
    noises1: spec_fn(int) -> X86Noise,
    noises2: spec_fn(int) -> X86Noise,
)
    requires
        s1.wf(),
        s2.wf(),
        equiv_for(obs, *s1, *s2),
        forall|d: int| 0 <= d < s1.count_spec() && may_flow(*s1, d, obs) ==> outcomes1(d) == outcomes2(d),
        forall|d: int| 0 <= d < s1.count_spec() ==> (#[trigger] noises1(d)).scratch0.len() == MAX_NODES,
        forall|d: int| 0 <= d < s1.count_spec() ==> (#[trigger] noises2(d)).scratch0.len() == MAX_NODES,
    ensures
        abs_wf(spec_run_whole_beat_x86(alpha(*s1), outcomes1, noises1)),
        abs_wf(spec_run_whole_beat_x86(alpha(*s2), outcomes2, noises2)),
        abs_equiv_for(
            obs,
            spec_run_whole_beat_x86(alpha(*s1), outcomes1, noises1),
            spec_run_whole_beat_x86(alpha(*s2), outcomes2, noises2),
        ),
        // Hardware PTE non-interference simultaneously holds for every pair of domains & frames:
        forall|d1: u16, d2: u16, pfn: u64| d1 != d2 ==> #[trigger] hw_kpti_pair_isolated(s1.regions_spec(), d1, d2, pfn),
{
    lemma_alpha_wf(s1);
    lemma_alpha_wf(s2);
    lemma_alpha_equiv_for(obs, *s1, *s2);
    assert forall|d: int| 0 <= d < alpha(*s1).count && abs_may_flow(alpha(*s1), d, obs) implies outcomes1(d) == outcomes2(d) by {
        lemma_alpha_may_flow(*s1, d, obs, MAX_SYS_DOMAINS as nat);
        assert(may_flow(*s1, d, obs));
    };
    lemma_beat_prefix_noninterference_x86(alpha(*s1), alpha(*s2), s1.count_spec(), obs, outcomes1, outcomes2, noises1, noises2);
    assert forall|d1: u16, d2: u16, pfn: u64| d1 != d2 implies #[trigger] hw_kpti_pair_isolated(s1.regions_spec(), d1, d2, pfn) by {
        let pte1 = canonical_pte_spec(pfn, allowed_rights_spec(cap_pt::View::Domain { dom: d1 }, s1.regions_spec().ft_at(pfn)));
        let pte2 = canonical_pte_spec(pfn, allowed_rights_spec(cap_pt::View::Domain { dom: d2 }, s1.regions_spec().ft_at(pfn)));
        theorem_hardware_kpti_noninterference(&s1.regions_spec(), d1, d2, pfn, pte1, pte2);
    };
}

/// **MASTER MULTI-BEAT ARCHITECTURAL NON-INTERFERENCE THEOREM (`N` Consecutive Beats):**
/// Allows arbitrary DIFFERENT step outcomes (`outcomes1` vs `outcomes2`) and arbitrary DIFFERENT
/// volatile registers/scratch (`noises1` vs `noises2`) on ALL non-flowing domains at EVERY beat!
pub proof fn theorem_multi_beat_noninterference_x86(
    s1: AbsSysState,
    s2: AbsSysState,
    beats: nat,
    obs: int,
    outcomes1: spec_fn(nat, int) -> StepOutcome,
    outcomes2: spec_fn(nat, int) -> StepOutcome,
    noises1: spec_fn(nat, int) -> X86Noise,
    noises2: spec_fn(nat, int) -> X86Noise,
)
    requires
        abs_wf(s1),
        abs_wf(s2),
        abs_equiv_for(obs, s1, s2),
        forall|b: nat, d: int| b < beats && 0 <= d < s1.count && abs_may_flow(s1, d, obs) ==> #[trigger] outcomes1(b, d) == outcomes2(b, d),
        forall|b: nat, d: int| b < beats && 0 <= d < s1.count ==> (#[trigger] noises1(b, d)).scratch0.len() == MAX_NODES,
        forall|b: nat, d: int| b < beats && 0 <= d < s1.count ==> (#[trigger] noises2(b, d)).scratch0.len() == MAX_NODES,
    ensures
        abs_wf(spec_run_multi_beat_x86(s1, beats, outcomes1, noises1)),
        abs_wf(spec_run_multi_beat_x86(s2, beats, outcomes2, noises2)),
        spec_run_multi_beat_x86(s1, beats, outcomes1, noises1).count == s1.count,
        spec_run_multi_beat_x86(s2, beats, outcomes2, noises2).count == s2.count,
        spec_run_multi_beat_x86(s1, beats, outcomes1, noises1).regions == s1.regions,
        spec_run_multi_beat_x86(s2, beats, outcomes2, noises2).regions == s2.regions,
        abs_equiv_for(
            obs,
            spec_run_multi_beat_x86(s1, beats, outcomes1, noises1),
            spec_run_multi_beat_x86(s2, beats, outcomes2, noises2),
        ),
    decreases beats,
{
    if beats > 0 {
        let b_idx = (beats - 1) as nat;
        theorem_multi_beat_noninterference_x86(s1, s2, b_idx, obs, outcomes1, outcomes2, noises1, noises2);
        let p1 = spec_run_multi_beat_x86(s1, b_idx, outcomes1, noises1);
        let p2 = spec_run_multi_beat_x86(s2, b_idx, outcomes2, noises2);
        let a1 = spec_advance_beat_abs(p1);
        let a2 = spec_advance_beat_abs(p2);
        assert(abs_wf(a1)) by {
            assert forall|d: int| 0 <= d < a1.count implies #[trigger] abs_slot_wf(a1, d) by {
                assert(abs_slot_wf(p1, d));
            };
        };
        assert(abs_wf(a2)) by {
            assert forall|d: int| 0 <= d < a2.count implies #[trigger] abs_slot_wf(a2, d) by {
                assert(abs_slot_wf(p2, d));
            };
        };
        assert(abs_equiv_for(obs, a1, a2)) by {
            assert forall|u: int| 0 <= u < a1.count implies
                abs_may_flow(a1, u, obs) == abs_may_flow(p1, u, obs)
            by {
                lemma_abs_may_flow_same_topology(p1, a1, u, obs, MAX_SYS_DOMAINS as nat);
            };
        };
        assert(a1.count == s1.count);
        assert(b_idx < beats);
        let o1_fn = |slot: int| outcomes1(b_idx, slot);
        let o2_fn = |slot: int| outcomes2(b_idx, slot);
        let n1_fn = |slot: int| noises1(b_idx, slot);
        let n2_fn = |slot: int| noises2(b_idx, slot);
        assert forall|d: int| 0 <= d < a1.count && abs_may_flow(a1, d, obs) implies o1_fn(d) == o2_fn(d) by {
            lemma_abs_may_flow_same_topology(s1, a1, d, obs, MAX_SYS_DOMAINS as nat);
            assert(abs_may_flow(s1, d, obs));
            assert(outcomes1(b_idx, d) == outcomes2(b_idx, d));
        };
        assert forall|d: int| 0 <= d < a1.count implies (#[trigger] n1_fn(d)).scratch0.len() == MAX_NODES by {
            assert(0 <= d < s1.count);
            assert(noises1(b_idx, d).scratch0.len() == MAX_NODES);
        };
        assert forall|d: int| 0 <= d < a1.count implies (#[trigger] n2_fn(d)).scratch0.len() == MAX_NODES by {
            assert(0 <= d < s1.count);
            assert(noises2(b_idx, d).scratch0.len() == MAX_NODES);
        };
        lemma_beat_prefix_noninterference_x86(
            a1,
            a2,
            a1.count,
            obs,
            o1_fn,
            o2_fn,
            n1_fn,
            n2_fn,
        );
    }
}

/// **Unwinding Non-Interference for `reset_torn_column` (`spec_reset_torn_abs`):**
pub proof fn theorem_reset_torn_noninterference(
    s1: AbsSysState,
    s2: AbsSysState,
    slot: int,
    obs: int,
)
    requires
        abs_wf(s1),
        abs_wf(s2),
        abs_equiv_for(obs, s1, s2),
    ensures
        abs_wf(spec_reset_torn_abs(s1, slot)),
        abs_wf(spec_reset_torn_abs(s2, slot)),
        !abs_may_flow(s1, slot, obs) ==> abs_equiv_for(obs, s1, spec_reset_torn_abs(s1, slot)),
        abs_equiv_for(obs, spec_reset_torn_abs(s1, slot), spec_reset_torn_abs(s2, slot)),
{
    let n1 = spec_reset_torn_abs(s1, slot);
    let n2 = spec_reset_torn_abs(s2, slot);
    assert(abs_wf(n1)) by {
        assert forall|d: int| 0 <= d < n1.count implies #[trigger] abs_slot_wf(n1, d) by {
            assert(abs_slot_wf(s1, d));
        };
    };
    assert(abs_wf(n2)) by {
        assert forall|d: int| 0 <= d < n2.count implies #[trigger] abs_slot_wf(n2, d) by {
            assert(abs_slot_wf(s2, d));
        };
    };
    assert forall|u: int| 0 <= u < n1.count implies abs_may_flow(n1, u, obs) == abs_may_flow(s1, u, obs) by {
        lemma_abs_may_flow_same_topology(s1, n1, u, obs, MAX_SYS_DOMAINS as nat);
    };
    if !abs_may_flow(s1, slot, obs) {
        assert forall|u: int| 0 <= u < s1.count && abs_may_flow(s1, u, obs) implies (
            s1.blocks[u] == n1.blocks[u]
            && s1.emitted[u] == n1.emitted[u]
            && s1.live_slots[u] == n1.live_slots[u]
            && s1.entries[u] == n1.entries[u]
            && (forall|r: int| 0 <= r < s1.nrows ==> s1.table[u][r] == n1.table[u][r])
        ) by {
            assert(u != slot);
        };
    }
    assert forall|u: int| 0 <= u < n1.count && abs_may_flow(n1, u, obs) implies (
        n1.blocks[u] == n2.blocks[u]
        && n1.emitted[u] == n2.emitted[u]
        && n1.live_slots[u] == n2.live_slots[u]
        && n1.entries[u] == n2.entries[u]
        && (forall|r: int| 0 <= r < n1.nrows ==> n1.table[u][r] == n2.table[u][r])
    ) by {
        assert(abs_may_flow(s1, u, obs));
        if u == slot {
            assert(s1.entries[slot] == s2.entries[slot]);
        }
    };
}

/// **Unwinding Local Respect for `live_swap_domain`:**
pub proof fn theorem_live_swap_local_respect(
    s_before: &SysState,
    s_after: &SysState,
    slot: int,
    obs: int,
)
    requires
        s_before.wf(),
        s_after.wf(),
        0 <= obs < s_before.count_spec(),
        !may_flow(*s_before, slot, obs),
        s_after.count_spec() == s_before.count_spec(),
        s_after.nrows_spec() == s_before.nrows_spec(),
        s_after.current_beat_spec() == s_before.current_beat_spec(),
        s_after.regions_spec() == s_before.regions_spec(),
        s_after.table_view_spec() == s_before.table_view_spec(),
        forall|k: int| 0 <= k < s_before.count_spec() && k != slot ==> (
            s_after.entry_at_spec(k) == s_before.entry_at_spec(k)
            && s_after.block_at_spec(k) == s_before.block_at_spec(k)
            && s_after.emitted_at_spec(k) == s_before.emitted_at_spec(k)
            && s_after.live_slot_at_spec(k) == s_before.live_slot_at_spec(k)
        ),
    ensures
        equiv_for(obs, *s_before, *s_after),
{
    assert forall|u: int| 0 <= u < s_before.count_spec() && may_flow(*s_before, u, obs) implies (
        s_before.block_at_spec(u) == s_after.block_at_spec(u)
        && s_before.emitted_at_spec(u) == s_after.emitted_at_spec(u)
        && s_before.live_slot_at_spec(u) == s_after.live_slot_at_spec(u)
        && s_before.entry_at_spec(u) == s_after.entry_at_spec(u)
        && (forall|r: int| 0 <= r < s_before.nrows_spec() ==>
            s_before.table_view_spec()[u][r] == s_after.table_view_spec()[u][r])
    ) by {
        assert(u != slot);
    };
}

/// **Torn-Column Flow Barrier Lifted to `SysState`:**
/// If domain `cons` reads producer `prod`'s column (`prod != cons`) and `prod` is torn,
/// running, quarantined, or uncommitted on `current_beat`, then `cons` CANNOT be dispatched!
pub proof fn theorem_torn_producer_blocks_consumer_sys(sys: &SysState, prod: int, cons: int)
    requires
        sys.wf(),
        0 <= prod < cons < sys.count_spec(),
        col_in_mask(sys.block_at_spec(cons)->Some_0.read_mask_spec(), prod),
        sys.entry_at_spec(prod).running
            || sys.entry_at_spec(prod).torn
            || sys.entry_at_spec(prod).quarantined
            || !sys.entry_at_spec(prod).has_committed
            || sys.entry_at_spec(prod).clean_beat != sys.current_beat_spec(),
    ensures
        !sys.can_dispatch_spec(cons),
{
    assert(sys_slot_wf(sys.sched, sys.regions, sys.blocks@, sys.emitted@, sys.live_slots@, cons));
    assert(dep_in_mask(sys.entry_at_spec(cons).deps_mask, prod));
    lemma_torn_producer_blocks_consumer(&sys.sched_spec(), prod, cons);
}

// ============================================================================
// Section 4: Criterion 8 — Concrete Non-Vacuity Satisfiability Witness
// ============================================================================
// Constructs a REAL 3-domain system using the executable constructors:
//   - Domain 0 (Producer): computes `col[0] = 42` (readable by Domain 1 via `readers_mask = 1<<1`)
//   - Domain 1 (Consumer): computes `col[1] = col[0] + 1` (authorized read from Domain 0)
//   - Domain 2 (Isolated Secret): computes `col[2] = col[2] + 99` (NOT authorized to flow to Domain 1!)
// Proves `s1` and `s2` with DIFFERENT secrets in Domain 2's column satisfy `s1.wf()`, `s2.wf()`,
// `!may_flow(s1, 2, 1)`, `may_flow(s1, 0, 1)`, and `equiv_for(1, s1, s2)` — proving NONE of our
// top-level theorems are vacuous!

pub fn build_witness_three_domain_system(secret_val: u64) -> (res: Option<SysState>)
    ensures
        res is Some ==> {
            let st = res->Some_0;
            &&& st.wf()
            &&& st.count_spec() == 3
            &&& st.nrows_spec() == 4
            &&& st.regions_spec().ft_at(col_pfn_spec(0)) == (FrameType::Column { owner: 0u16, readers_mask: 1u64 << 1u64 })
            &&& st.regions_spec().ft_at(col_pfn_spec(1)) == (FrameType::Column { owner: 1u16, readers_mask: 0u64 })
            &&& st.regions_spec().ft_at(col_pfn_spec(2)) == (FrameType::Column { owner: 2u16, readers_mask: 0u64 })
            &&& st.table_view_spec()[2][0] == secret_val
        }
{
    let mut st = match SysState::new(1000, 4) {
        Some(s) => s,
        None => return None,
    };
    let mut n0 = [ExprNode::Const(0u64); MAX_NODES];
    n0[0] = ExprNode::Const(42u64);
    let b0 = match BlockIr::new(n0, 1usize, 0u8, 0u8, 0u8, 1u8) {
        Ok(b) => b,
        Err(_) => return None,
    };
    let mut n1 = [ExprNode::Const(0u64); MAX_NODES];
    n1[0] = ExprNode::ReadCol(0u8);
    n1[1] = ExprNode::Const(1u64);
    n1[2] = ExprNode::Add(0u8, 1u8);
    let b1 = match BlockIr::new(n1, 3usize, 1u8, 1u8, 1u8, 3u8) {
        Ok(b) => b,
        Err(_) => return None,
    };
    let mut n2 = [ExprNode::Const(0u64); MAX_NODES];
    n2[0] = ExprNode::Const(77u64);
    n2[1] = ExprNode::Const(99u64);
    n2[2] = ExprNode::Add(0u8, 1u8);
    let b2 = match BlockIr::new(n2, 3usize, 0u8, 2u8, 2u8, 4u8) {
        Ok(b) => b,
        Err(_) => return None,
    };
    if st.register_verified_domain(100, 1u64 << 1u64, b0).is_err() {
        return None;
    }
    if st.register_verified_domain(100, 0u64, b1).is_err() {
        return None;
    }
    if st.register_verified_domain(100, 0u64, b2).is_err() {
        return None;
    }
    let _ = st.set_cell(2, 0, secret_val);
    proof { use_type_invariant(&st); }
    Some(st)
}

/// Non-Vacuity Proof Witness: proves `may_flow(s1, 0, 1)`, `!may_flow(s1, 2, 1)`, and
/// `equiv_for(1, s1, s2)` are simultaneously satisfied by two distinct 3-domain states
/// with different secret values in Domain 2 (`0x1111` vs `0x9999`), and invokes
/// `theorem_whole_beat_noninterference_x86` on them!
pub proof fn lemma_system_isolation_non_vacuous_witness(
    s1: &SysState,
    s2: &SysState,
    outcomes1: spec_fn(int) -> StepOutcome,
    outcomes2: spec_fn(int) -> StepOutcome,
    noises1: spec_fn(int) -> X86Noise,
    noises2: spec_fn(int) -> X86Noise,
)
    requires
        s1.wf(),
        s2.wf(),
        s1.count_spec() == 3,
        s2.count_spec() == 3,
        s1.nrows_spec() == 4,
        s2.nrows_spec() == 4,
        s1.current_beat_spec() == s2.current_beat_spec(),
        s1.regions_spec() == s2.regions_spec(),
        s1.regions_spec().ft_at(col_pfn_spec(0)) == (FrameType::Column { owner: 0u16, readers_mask: 1u64 << 1u64 }),
        s1.regions_spec().ft_at(col_pfn_spec(1)) == (FrameType::Column { owner: 1u16, readers_mask: 0u64 }),
        s1.regions_spec().ft_at(col_pfn_spec(2)) == (FrameType::Column { owner: 2u16, readers_mask: 0u64 }),
        s1.block_at_spec(0) == s2.block_at_spec(0) && s1.emitted_at_spec(0) == s2.emitted_at_spec(0)
            && s1.live_slot_at_spec(0) == s2.live_slot_at_spec(0) && s1.entry_at_spec(0) == s2.entry_at_spec(0),
        s1.block_at_spec(1) == s2.block_at_spec(1) && s1.emitted_at_spec(1) == s2.emitted_at_spec(1)
            && s1.live_slot_at_spec(1) == s2.live_slot_at_spec(1) && s1.entry_at_spec(1) == s2.entry_at_spec(1),
        forall|r: int| 0 <= r < 4 ==> s1.table_view_spec()[0][r] == s2.table_view_spec()[0][r],
        forall|r: int| 0 <= r < 4 ==> s1.table_view_spec()[1][r] == s2.table_view_spec()[1][r],
        // Distinct secrets in isolated Domain 2!
        s1.table_view_spec()[2][0] == 0x1111u64,
        s2.table_view_spec()[2][0] == 0x9999u64,
        outcomes1(0) == outcomes2(0),
        outcomes1(1) == outcomes2(1),
        forall|d: int| 0 <= d < 3 ==> (#[trigger] noises1(d)).scratch0.len() == MAX_NODES,
        forall|d: int| 0 <= d < 3 ==> (#[trigger] noises2(d)).scratch0.len() == MAX_NODES,
    ensures
        may_flow(*s1, 0, 1),
        !may_flow(*s1, 2, 1),
        equiv_for(1, *s1, *s2),
        abs_equiv_for(
            1,
            spec_run_whole_beat_x86(alpha(*s1), outcomes1, noises1),
            spec_run_whole_beat_x86(alpha(*s2), outcomes2, noises2),
        ),
{
    assert(domain_can_read_col(1u16, 1u64 << 1u64)) by {
        assert((((1u64 << 1u64) >> 1u64) & 1u64) == 1u64) by (bit_vector);
    };
    assert(direct_flow(*s1, 0, 1));
    assert(may_flow_k(*s1, 0, 0, 0nat));
    assert(may_flow_k(*s1, 0, 1, 1nat));
    assert(may_flow(*s1, 0, 1)) by {
        lemma_path_to_may_flow_k(*s1, seq![0int, 1int], MAX_SYS_DOMAINS as nat);
    };

    // Prove `!may_flow(*s1, 2, 1)`: domain 2 has `readers_mask == 0`, so its ONLY outgoing
    // direct_flow edge is the self-loop `2 -> 2`.
    assert forall|dst: int| 0 <= dst < 3 && dst != 2 implies !direct_flow(*s1, 2, dst) by {
        let d16 = dst as u16;
        assert((d16 < 64u16) ==> (((0u64 >> (d16 as u64)) & 1u64) == 0u64)) by (bit_vector);
    };
    assert(!may_flow(*s1, 2, 1)) by {
        if may_flow(*s1, 2, 1) {
            let p = lemma_may_flow_k_to_path(*s1, 2, 1, MAX_SYS_DOMAINS as nat);
            lemma_no_escape_from_sink(*s1, p);
        }
    };
    assert(equiv_for(1, *s1, *s2));
    theorem_whole_beat_noninterference_x86(s1, s2, 1, outcomes1, outcomes2, noises1, noises2);
}

/// **UNCONDITIONAL (ZERO-`requires`) CONSTRUCTIVE NON-VACUITY WITNESS (Red-Team Engagement #3 Finding #4):**
/// Constructs REAL `BlockIr`s (`b0, b1, b2`), REAL emitted Ring-3 x86-64 code (`eb0, eb1, eb2`),
/// and a REAL `cap_pt::RegionList` (`col0/code0/col1/code1/col2/code2`), proves unconditionally
/// that EVERY constructor succeeds, constructs two distinct `AbsSysState`s `s1, s2` differing on
/// isolated Domain 2 (`0x1111` vs `0x9999`), proves `abs_wf(s1) && abs_wf(s2) && abs_may_flow(s1, 0, 1)
/// && !abs_may_flow(s1, 2, 1) && abs_equiv_for(1, s1, s2)`, and instantiates
/// `theorem_multi_beat_noninterference_x86` for 2 consecutive beats with DIVERGENT outcomes on Domain 2
/// (clean commit in `s1` vs fault + torn garbage `0xDEAD_BEEF` in `s2`)!
pub fn prove_three_domain_witness_non_vacuous() -> (ok: bool)
    ensures
        ok,
{
    let mut n0 = [ExprNode::Const(0u64); MAX_NODES];
    n0[0] = ExprNode::Const(42u64);
    let mut n1 = [ExprNode::Const(0u64); MAX_NODES];
    n1[0] = ExprNode::ReadCol(0u8);
    n1[1] = ExprNode::Const(1u64);
    n1[2] = ExprNode::Add(0u8, 1u8);
    let mut n2 = [ExprNode::Const(0u64); MAX_NODES];
    n2[0] = ExprNode::Const(77u64);
    n2[1] = ExprNode::Const(99u64);
    n2[2] = ExprNode::Add(0u8, 1u8);

    proof {
        assert(
            (((0u8 >> 0u8) & 1u8) == 0u8)
            && (((0u8 | (1u8 << 0u8)) & !1u8) == 0u8)
            && (((1u8 >> 0u8) & 1u8) == 1u8)
            && (((1u8 >> 1u8) & 1u8) == 0u8)
            && (((1u8 | (1u8 << 1u8)) & !3u8) == 0u8)
            && (((0u8 >> 2u8) & 1u8) == 0u8)
            && (((0u8 | (1u8 << 2u8)) & !4u8) == 0u8)
        ) by (bit_vector);
        assert(block_ir::block_args_wf(n0@, 1int, 0u8, 0u8, 1u8)) by {
            assert(block_ir::node_wf_at(n0@[0], 0int, 0u8));
        };
        assert(block_ir::block_args_wf(n1@, 3int, 1u8, 1u8, 3u8)) by {
            assert(block_ir::node_wf_at(n1@[0], 0int, 1u8));
            assert(block_ir::node_wf_at(n1@[1], 1int, 1u8));
            assert(block_ir::node_wf_at(n1@[2], 2int, 1u8));
        };
        assert(block_ir::block_args_wf(n2@, 3int, 0u8, 2u8, 4u8)) by {
            assert(block_ir::node_wf_at(n2@[0], 0int, 0u8));
            assert(block_ir::node_wf_at(n2@[1], 1int, 0u8));
            assert(block_ir::node_wf_at(n2@[2], 2int, 0u8));
        };
    }

    let b0 = match BlockIr::new(n0, 1usize, 0u8, 0u8, 0u8, 1u8) {
        Ok(b) => b,
        Err(_) => return false,
    };
    let b1 = match BlockIr::new(n1, 3usize, 1u8, 1u8, 1u8, 3u8) {
        Ok(b) => b,
        Err(_) => return false,
    };
    let b2 = match BlockIr::new(n2, 3usize, 0u8, 2u8, 2u8, 4u8) {
        Ok(b) => b,
        Err(_) => return false,
    };

    let eb0 = emit_block_x86(&b0);
    let eb1 = emit_block_x86(&b1);
    let eb2 = emit_block_x86(&b2);

    let mut regions = RegionList::new();
    let r0 = regions.add_region(SYS_BASE_PFN, SYS_BASE_PFN + 1, FrameType::Column { owner: 0u16, readers_mask: 1u64 << 1u64 });
    let r1 = regions.add_region(SYS_BASE_PFN + 1, SYS_BASE_PFN + 2, FrameType::UserCode { dom: 0u16 });
    let r2 = regions.add_region(SYS_BASE_PFN + 2, SYS_BASE_PFN + 3, FrameType::Column { owner: 1u16, readers_mask: 0u64 });
    let r3 = regions.add_region(SYS_BASE_PFN + 3, SYS_BASE_PFN + 4, FrameType::UserCode { dom: 1u16 });
    let r4 = regions.add_region(SYS_BASE_PFN + 4, SYS_BASE_PFN + 5, FrameType::Column { owner: 2u16, readers_mask: 0u64 });
    let r5 = regions.add_region(SYS_BASE_PFN + 5, SYS_BASE_PFN + 6, FrameType::UserCode { dom: 2u16 });
    if !(r0 && r1 && r2 && r3 && r4 && r5) {
        return false;
    }

    let ls_dummy = LiveSwapSlot::new();
    let e_empty = DomainEntry::empty();
    let h0 = sha256_bytes(eb0.as_bytes());
    let h1 = sha256_bytes(eb1.as_bytes());
    let h2 = sha256_bytes(eb2.as_bytes());

    proof {
        b0.lemma_block_wf();
        b1.lemma_block_wf();
        b2.lemma_block_wf();
        eb0.lemma_emitted_wf();
        eb1.lemma_emitted_wf();
        eb2.lemma_emitted_wf();
        assert(domain_can_read_col(1u16, 1u64 << 1u64)) by {
            assert((((1u64 << 1u64) >> 1u64) & 1u64) == 1u64) by (bit_vector);
        };
        let e0 = DomainEntry {
            active: true, dom_id: 0u16, budget_ticks: 100u64, deps_mask: 0u16,
            strikes: 0u8, quarantined: false, has_committed: false, clean_beat: 0u64,
            running: false, torn: false, admitted_version: 1u64,
            admitted_hash: eb0.digest_spec(), admitted_sha256: h0, consecutive_smi_sheds: 0u64,
        };
        let e1 = DomainEntry {
            active: true, dom_id: 1u16, budget_ticks: 100u64, deps_mask: 1u16,
            strikes: 0u8, quarantined: false, has_committed: false, clean_beat: 0u64,
            running: false, torn: false, admitted_version: 1u64,
            admitted_hash: eb1.digest_spec(), admitted_sha256: h1, consecutive_smi_sheds: 0u64,
        };
        let e2 = DomainEntry {
            active: true, dom_id: 2u16, budget_ticks: 100u64, deps_mask: 0u16,
            strikes: 0u8, quarantined: false, has_committed: false, clean_beat: 0u64,
            running: false, torn: false, admitted_version: 1u64,
            admitted_hash: eb2.digest_spec(), admitted_sha256: h2, consecutive_smi_sheds: 0u64,
        };
        let entries = Seq::new(MAX_SYS_DOMAINS as nat, |d: int|
            if d == 0 { e0 } else if d == 1 { e1 } else if d == 2 { e2 } else { e_empty }
        );
        let blocks = Seq::new(MAX_SYS_DOMAINS as nat, |d: int|
            if d == 0 { Some(b0) } else if d == 1 { Some(b1) } else if d == 2 { Some(b2) } else { None }
        );
        let emitted = Seq::new(MAX_SYS_DOMAINS as nat, |d: int|
            if d == 0 { Some(eb0) } else if d == 1 { Some(eb1) } else if d == 2 { Some(eb2) } else { None }
        );
        let live_slots = Seq::new(MAX_SYS_DOMAINS as nat, |_d: int| ls_dummy);
        let t1 = Seq::new(MAX_COLS as nat, |c: int|
            Seq::new(MAX_ROWS as nat, |r: int| if c == 2 && r == 0 { 0x1111u64 } else { 0u64 })
        );
        let t2 = Seq::new(MAX_COLS as nat, |c: int|
            Seq::new(MAX_ROWS as nat, |r: int| if c == 2 && r == 0 { 0x9999u64 } else { 0u64 })
        );
        let s1 = AbsSysState {
            count: 3int, nrows: 4int, current_beat: 0u64,
            regions, entries, table: t1, blocks, emitted, live_slots,
        };
        let s2 = AbsSysState {
            count: 3int, nrows: 4int, current_beat: 0u64,
            regions, entries, table: t2, blocks, emitted, live_slots,
        };

        assert(sched::all_deps_below(0u16, 0int)) by {
            assert forall|j: int| 0 <= j < sched::MAX_SCHED_DOMAINS implies !dep_in_mask(0u16, j) by {
                lemma_dep_in_zero(j);
            };
        };
        assert(sched::all_deps_below(1u16, 1int)) by {
            assert forall|j: int| 0 <= j < sched::MAX_SCHED_DOMAINS && dep_in_mask(1u16, j) implies j == 0int by {
                let ju = j as u16;
                assert((ju < 16u16 && (((1u16 >> ju) & 1u16) != 0u16)) ==> ju == 0u16) by (bit_vector);
            };
        };
        assert(sched::all_deps_below(0u16, 2int)) by {
            assert forall|j: int| 0 <= j < sched::MAX_SCHED_DOMAINS implies !dep_in_mask(0u16, j) by {
                lemma_dep_in_zero(j);
            };
        };
        assert forall|c: int| 0 <= c < MAX_COLS implies !col_in_mask(0u8, c) by {
            let cu = c as u8;
            assert((cu < 8u8) ==> (((0u8 >> cu) & 1u8) == 0u8)) by (bit_vector);
        };
        assert forall|c: int| 0 <= c < MAX_COLS && col_in_mask(1u8, c) implies c == 0int by {
            let cu = c as u8;
            assert((cu < 8u8 && (((1u8 >> cu) & 1u8) != 0u8)) ==> cu == 0u8) by (bit_vector);
        };
        assert forall|c: int| 0 <= c < MAX_COLS && col_in_mask(4u8, c) implies c == 2int by {
            let cu = c as u8;
            assert((cu < 8u8 && (((4u8 >> cu) & 1u8) != 0u8)) ==> cu == 2u8) by (bit_vector);
        };
        assert(dep_in_mask(1u16, 0int)) by {
            assert((((1u16 >> 0u16) & 1u16) != 0u16)) by (bit_vector);
        };

        assert(abs_wf(s1)) by {
            assert(abs_slot_wf(s1, 0));
            assert(abs_slot_wf(s1, 1));
            assert(abs_slot_wf(s1, 2));
        };
        assert(abs_wf(s2)) by {
            assert(abs_slot_wf(s2, 0));
            assert(abs_slot_wf(s2, 1));
            assert(abs_slot_wf(s2, 2));
        };

        // Prove `abs_may_flow(s1, 0, 1)` and `!abs_may_flow(s1, 2, 1)` unconditionally!
        assert(abs_direct_flow(s1, 0, 1));
        assert(abs_may_flow_k(s1, 0, 0, 0nat));
        assert(abs_may_flow_k(s1, 0, 1, 1nat));
        lemma_abs_may_flow_k_mono(s1, 0, 1, 1nat, MAX_SYS_DOMAINS as nat);
        assert(abs_may_flow(s1, 0, 1));

        assert forall|dst: int| 0 <= dst < 3 && dst != 2 implies !abs_direct_flow(s1, 2, dst) by {
            let d16 = dst as u16;
            assert((d16 < 64u16) ==> (((0u64 >> (d16 as u64)) & 1u64) == 0u64)) by (bit_vector);
        };
        lemma_abs_no_escape_from_sink(s1, 1, MAX_SYS_DOMAINS as nat);
        assert(!abs_may_flow(s1, 2, 1));
        assert(abs_equiv_for(1, s1, s2));

        // Instantiate `theorem_multi_beat_noninterference_x86` for 2 beats with DIVERGENT outcomes
        // on isolated Domain 2 (clean commit in `s1` vs fault + torn garbage `0xDEAD_BEEF` in `s2`)!
        let clean_out = StepOutcome {
            elapsed_ticks: 10u64, smi_delta: 0u64, exit_kind: SlotExitKind::CleanUd2,
            torn_col: zero_col_spec(),
        };
        let fault_out = StepOutcome {
            elapsed_ticks: 250u64, smi_delta: 0u64, exit_kind: SlotExitKind::Faulted,
            torn_col: Seq::new(MAX_ROWS as nat, |_r: int| 0xDEAD_BEEFu64),
        };
        let outcomes1 = |_b: nat, _d: int| -> StepOutcome { clean_out };
        let outcomes2 = |_b: nat, d: int| -> StepOutcome { if d == 2 { fault_out } else { clean_out } };
        let noises1 = |_b: nat, _d: int| -> X86Noise {
            X86Noise { rax0: 1u64, r8_0: 2u64, r9_0: 3u64, r10_0: 4u64, r11_0: 5u64, cf0: false, zf0: false, sf0: false, of0: false, flags_valid0: false, scratch0: Seq::new(MAX_NODES as nat, |_| 0u64) }
        };
        let noises2 = |_b: nat, _d: int| -> X86Noise {
            X86Noise { rax0: 0xAAu64, r8_0: 0xBBu64, r9_0: 0xCCu64, r10_0: 0xDDu64, r11_0: 0xEEu64, cf0: true, zf0: true, sf0: true, of0: true, flags_valid0: true, scratch0: Seq::new(MAX_NODES as nat, |_| 0xFFu64) }
        };
        theorem_multi_beat_noninterference_x86(s1, s2, 2nat, 1, outcomes1, outcomes2, noises1, noises2);
    }
    true
}

proof fn lemma_abs_may_flow_k_mono(st: AbsSysState, src: int, dst: int, k1: nat, k2: nat)
    requires
        k1 <= k2,
        abs_may_flow_k(st, src, dst, k1),
    ensures
        abs_may_flow_k(st, src, dst, k2),
    decreases k2 - k1,
{
    if k1 < k2 {
        lemma_abs_may_flow_k_mono(st, src, dst, k1, (k2 - 1) as nat);
    }
}

proof fn lemma_abs_no_escape_from_sink(st: AbsSysState, dst: int, k: nat)
    requires
        dst != 2,
        forall|d: int| 0 <= d < st.count && d != 2 ==> !abs_direct_flow(st, 2, d),
    ensures
        !abs_may_flow_k(st, 2, dst, k),
    decreases k,
{
    if k > 0 {
        lemma_abs_no_escape_from_sink(st, dst, (k - 1) as nat);
        assert forall|mid: int| 0 <= mid < st.count implies !(abs_may_flow_k(st, 2, mid, (k - 1) as nat) && abs_direct_flow(st, mid, dst)) by {
            if mid != 2 {
                lemma_abs_no_escape_from_sink(st, mid, (k - 1) as nat);
            }
        };
    }
}

proof fn lemma_no_escape_from_sink(st: SysState, p: Seq<int>)
    requires
        valid_flow_path(st, p),
        p[0] == 2,
        forall|dst: int| 0 <= dst < st.count_spec() && dst != 2 ==> !direct_flow(st, 2, dst),
    ensures
        p.last() == 2,
    decreases p.len(),
{
    if p.len() > 1 {
        let pref = p.drop_last();
        lemma_no_escape_from_sink(st, pref);
        assert(pref.last() == 2);
        assert(direct_flow(st, 2, p.last()));
    }
}

// ===========================================================================
// 9. Phase 3 Track 1 — Kernel Beat-Loop Refinement (`T7`) over `sys_gov::KernelSystemGovernor`
// ===========================================================================
//
// `sys_gov::KernelSystemGovernor` is the compact, Gate-6-safe (`< 2.5 KiB` stack frames)
// Layer-0 Ring-0 kernel controller linked into `BOOTX64.EFI`. Below we formally prove
// that every beat-loop transition of `sys_gov::KernelSystemGovernor` forward-simulates
// `AbsSysState` (`proj_gov`) bit-for-bit, and inherits full 4-level KPTI isolation:
//   - `theorem_governor_begin_beat_refines_sys`
//   - `theorem_governor_hw_step_refines_sys`
//   - `theorem_governor_reset_torn_refines_sys`
//   - `theorem_governor_4level_kpti_isolation`

/// Abstract projection of `sys_gov::KernelSystemGovernor` (matching `proj_gov(AbsSysState)`).
pub struct AbsGovState {
    pub count: int,
    pub current_beat: u64,
    pub regions: RegionList,
    pub entries: Seq<DomainEntry>,
}

pub open spec fn proj_gov(s: AbsSysState) -> AbsGovState {
    AbsGovState {
        count: s.count,
        current_beat: s.current_beat,
        regions: s.regions,
        entries: s.entries,
    }
}

pub open spec fn alpha_gov(g: sys_gov::KernelSystemGovernor) -> AbsGovState {
    AbsGovState {
        count: g.count_spec(),
        current_beat: g.current_beat_spec(),
        regions: g.regions_spec(),
        entries: Seq::new(MAX_SYS_DOMAINS as nat, |d: int| g.entry_at_spec(d)),
    }
}

/// **T7 Refinement Theorem 1 (`begin_beat`)**: `sys_gov::KernelSystemGovernor::begin_beat`
/// refines `spec_advance_beat_abs` bit-for-bit under `proj_gov`.
pub proof fn theorem_governor_begin_beat_refines_sys(
    s: AbsSysState,
    g_before: sys_gov::KernelSystemGovernor,
    g_after: sys_gov::KernelSystemGovernor,
)
    requires
        abs_wf(s),
        alpha_gov(g_before) == proj_gov(s),
        g_before.current_beat_spec() < u64::MAX,
        g_after.count_spec() == g_before.count_spec(),
        g_after.current_beat_spec() == g_before.current_beat_spec() + 1,
        g_after.regions_spec() == g_before.regions_spec(),
        forall|d: int| 0 <= d < MAX_SYS_DOMAINS ==> g_after.entry_at_spec(d) == g_before.entry_at_spec(d),
    ensures
        g_before.no_running_spec(),
        alpha_gov(g_after) =~= proj_gov(spec_advance_beat_abs(s)),
{
    assert forall|k: int| 0 <= k < g_before.count_spec() implies !g_before.entry_at_spec(k).running by {
        assert(abs_slot_wf(s, k));
        assert(alpha_gov(g_before).entries[k] == proj_gov(s).entries[k]);
    };
    assert(alpha_gov(g_after).entries =~= proj_gov(spec_advance_beat_abs(s)).entries) by {
        assert forall|d: int| 0 <= d < MAX_SYS_DOMAINS implies
            alpha_gov(g_after).entries[d] == proj_gov(spec_advance_beat_abs(s)).entries[d]
        by {
            assert(alpha_gov(g_before).entries[d] == proj_gov(s).entries[d]);
        };
    };
}

/// **T7 Refinement Theorem 2 (Split-Phase Hardware Dispatch)**:
/// `start_hw_slot(slot)` + Ring-3 execution + `finish_hw_slot(slot, ...)` refines
/// `spec_step_abstract(s, slot, outcome)` bit-for-bit under `proj_gov`!
pub proof fn theorem_governor_hw_step_refines_sys(
    s: AbsSysState,
    g_before: sys_gov::KernelSystemGovernor,
    g_mid: sys_gov::KernelSystemGovernor,
    g_after: sys_gov::KernelSystemGovernor,
    slot: int,
    outcome: StepOutcome,
)
    requires
        abs_wf(s),
        0 <= slot < s.count,
        alpha_gov(g_before) == proj_gov(s),
        g_before.sched_can_dispatch_spec(slot),
        g_mid.count_spec() == g_before.count_spec(),
        g_mid.current_beat_spec() == g_before.current_beat_spec(),
        g_mid.regions_spec() == g_before.regions_spec(),
        g_mid.entry_at_spec(slot) == (DomainEntry {
            running: true,
            torn: true,
            ..g_before.entry_at_spec(slot)
        }),
        forall|d: int| 0 <= d < MAX_SYS_DOMAINS && d != slot ==> g_mid.entry_at_spec(d) == g_before.entry_at_spec(d),
        g_after.count_spec() == g_mid.count_spec(),
        g_after.current_beat_spec() == g_mid.current_beat_spec(),
        g_after.regions_spec() == g_mid.regions_spec(),
        g_after.entry_at_spec(slot) == finish_slot_next_entry_spec(
            g_mid.entry_at_spec(slot),
            outcome.elapsed_ticks,
            outcome.smi_delta,
            outcome.exit_kind,
            g_mid.current_beat_spec(),
        ),
        forall|d: int| 0 <= d < MAX_SYS_DOMAINS && d != slot ==> g_after.entry_at_spec(d) == g_mid.entry_at_spec(d),
    ensures
        abs_can_dispatch(s, slot),
        alpha_gov(g_after) =~= proj_gov(spec_step_abstract(s, slot, outcome)),
{
    assert forall|k: int| 0 <= k < MAX_SYS_DOMAINS implies g_before.entry_at_spec(k) == s.entries[k] by {
        assert(alpha_gov(g_before).entries[k] == proj_gov(s).entries[k]);
    };
    assert(abs_can_dispatch(s, slot));
    let s_next = spec_step_abstract(s, slot, outcome);
    assert(alpha_gov(g_after).entries =~= proj_gov(s_next).entries) by {
        assert forall|d: int| 0 <= d < MAX_SYS_DOMAINS implies
            alpha_gov(g_after).entries[d] == proj_gov(s_next).entries[d]
        by {
            if d == slot {
                assert(abs_slot_wf(s, slot));
                assert(g_before.entry_at_spec(slot) == s.entries[slot]);
                assert(g_mid.entry_at_spec(slot) == (DomainEntry {
                    running: true,
                    torn: true,
                    ..s.entries[slot]
                }));
                assert(s.blocks[slot] is Some);
                assert(s.emitted[slot] is Some);
            }
        };
    };
}

/// **T7 Refinement Theorem 3 (`reset_torn_hw_slot`)**:
/// `sys_gov::KernelSystemGovernor::reset_torn_hw_slot` refines `spec_reset_torn_abs` bit-for-bit.
pub proof fn theorem_governor_reset_torn_refines_sys(
    s: AbsSysState,
    g_before: sys_gov::KernelSystemGovernor,
    g_after: sys_gov::KernelSystemGovernor,
    slot: int,
)
    requires
        abs_wf(s),
        0 <= slot < s.count,
        alpha_gov(g_before) == proj_gov(s),
        g_before.entry_at_spec(slot).torn,
        !g_before.entry_at_spec(slot).running,
        g_after.count_spec() == g_before.count_spec(),
        g_after.current_beat_spec() == g_before.current_beat_spec(),
        g_after.regions_spec() == g_before.regions_spec(),
        g_after.entry_at_spec(slot) == (DomainEntry { torn: false, ..g_before.entry_at_spec(slot) }),
        forall|d: int| 0 <= d < MAX_SYS_DOMAINS && d != slot ==> g_after.entry_at_spec(d) == g_before.entry_at_spec(d),
    ensures
        alpha_gov(g_after) =~= proj_gov(spec_reset_torn_abs(s, slot)),
{
    assert forall|k: int| 0 <= k < MAX_SYS_DOMAINS implies g_before.entry_at_spec(k) == s.entries[k] by {
        assert(alpha_gov(g_before).entries[k] == proj_gov(s).entries[k]);
    };
    let s_next = spec_reset_torn_abs(s, slot);
    assert(alpha_gov(g_after).entries =~= proj_gov(s_next).entries) by {
        assert forall|d: int| 0 <= d < MAX_SYS_DOMAINS implies
            alpha_gov(g_after).entries[d] == proj_gov(s_next).entries[d]
        by {};
    };
}

/// **T7 + T1 Hardware 4-Level KPTI Isolation Theorem on `sys_gov::KernelSystemGovernor`**:
/// Every pair of domains governed by `KernelSystemGovernor` whose hardware 4-level CR3
/// page tables satisfy `cap_pt::address_space_refines_view` against `gov.regions_spec()`
/// inherits complete 4-level KPTI spatial isolation.
pub proof fn theorem_governor_4level_kpti_isolation(
    gov: &sys_gov::KernelSystemGovernor,
    pt1: spec_fn(u64, u64) -> u64,
    cr3_1: u64,
    pt2: spec_fn(u64, u64) -> u64,
    cr3_2: u64,
    d1: u16,
    d2: u16,
    va1: u64,
    va2: u64,
)
    requires
        d1 != d2,
        address_space_refines_view(pt1, cr3_1, &gov.regions_spec(), cap_pt::View::Domain { dom: d1 }),
        address_space_refines_view(pt2, cr3_2, &gov.regions_spec(), cap_pt::View::Domain { dom: d2 }),
    ensures
        walk_4level_status(pt1, cr3_1, &gov.regions_spec(), va1) !== WalkStatus::IllegalHugePage,
        walk_4level_status(pt1, cr3_1, &gov.regions_spec(), va1) !== WalkStatus::IllegalTableFrame,
        walk_4level_status(pt2, cr3_2, &gov.regions_spec(), va2) !== WalkStatus::IllegalHugePage,
        walk_4level_status(pt2, cr3_2, &gov.regions_spec(), va2) !== WalkStatus::IllegalTableFrame,
        match walk_4level(pt1, cr3_1, va1) {
            Some(r1) => {
                &&& match gov.regions_spec().ft_at(r1.pfn) {
                    FrameType::Unused
                    | FrameType::KText
                    | FrameType::KRo
                    | FrameType::KData
                    | FrameType::KStack
                    | FrameType::PageTable
                    | FrameType::Framebuffer
                    | FrameType::Mmio => false,
                    FrameType::KptiText | FrameType::KptiRo | FrameType::KptiRw => !r1.user,
                    _ => true,
                }
                &&& match walk_4level(pt2, cr3_2, va2) {
                    Some(r2) if r1.pfn == r2.pfn => {
                        &&& !(r1.user && r1.writable && r2.user && r2.writable)
                        &&& ((r1.user && r1.writable && r2.user) ==> (
                            exists|rm: u64|
                                gov.regions_spec().ft_at(r1.pfn) == (FrameType::Column { owner: d1, readers_mask: rm })
                                && domain_can_read_col(d2, rm)
                        ))
                        &&& ((r1.user && r1.executable) ==> (
                            !r1.writable
                            && !r2.user
                            && gov.regions_spec().ft_at(r1.pfn) == (FrameType::UserCode { dom: d1 })
                        ))
                    },
                    _ => true,
                }
            },
            None => true,
        },
{
    let regions = gov.regions_spec();
    theorem_walk_4level_kpti_isolation(
        pt1, cr3_1, pt2, cr3_2, &regions, d1, d2, va1, va2,
    );
}

/// **T7 Refinement Theorem 5 (`live_swap_hw_slot`)**:
/// Live-swapping or quarantine-recovering a domain through `sys_gov::KernelSystemGovernor::live_swap_hw_slot`
/// preserves domain count, beat counter, `cap_pt` region geometry, and all other slots, updates the
/// target slot's version + FNV-1a + 256-bit FIPS 180-4 SHA-256 binding, clears `quarantined`/`torn`/`running`,
/// and enforces 256-bit SHA-256 cryptographic distinctness whenever recovering from quarantine.
///
/// Synthetic-to-physical PFN bijection note: `sys_gov` assigns each domain `d` a canonical disjoint
/// synthetic PFN pair (`gov_col_pfn_spec(d)` / `gov_code_pfn_spec(d)`), whereas `kernel/hal/src/paging.rs`
/// (`build_and_audit_kpti_domains` + `audit_domain_pml4_exhaustive`) binds each domain to its concrete
/// physical RAM pages (`COL_A_PAGE`/`BLOCK_CODE_PAGE` for DOM1, `DOM2_COL_PAGE`/`DOM2_CODE_PAGE` for DOM2)
/// under an order-preserving bijection verified exhaustively across all 4 hardware page-table levels.
pub proof fn theorem_governor_live_swap_refines_sys(
    s: AbsSysState,
    g_before: sys_gov::KernelSystemGovernor,
    g_after: sys_gov::KernelSystemGovernor,
    slot: int,
    new_ver: u64,
    new_hash: u64,
    new_sha256: Sha256Digest,
)
    requires
        abs_wf(s),
        0 <= slot < s.count,
        alpha_gov(g_before) == proj_gov(s),
        g_after.count_spec() == g_before.count_spec(),
        g_after.current_beat_spec() == g_before.current_beat_spec(),
        g_after.regions_spec() == g_before.regions_spec(),
        g_after.entry_at_spec(slot).admitted_version == new_ver,
        g_after.entry_at_spec(slot).admitted_hash == new_hash,
        g_after.entry_at_spec(slot).admitted_sha256 == new_sha256,
        !g_after.entry_at_spec(slot).quarantined,
        !g_after.entry_at_spec(slot).running,
        !g_after.entry_at_spec(slot).torn,
        g_before.entry_at_spec(slot).quarantined ==>
            new_sha256.words_spec() != g_before.entry_at_spec(slot).admitted_sha256.words_spec(),
        forall|d: int| 0 <= d < MAX_SYS_DOMAINS && d != slot ==>
            g_after.entry_at_spec(d) == g_before.entry_at_spec(d),
    ensures
        alpha_gov(g_after).count == s.count,
        alpha_gov(g_after).current_beat == s.current_beat,
        alpha_gov(g_after).regions == s.regions,
        alpha_gov(g_after).entries[slot].admitted_version == new_ver,
        alpha_gov(g_after).entries[slot].admitted_hash == new_hash,
        alpha_gov(g_after).entries[slot].admitted_sha256 == new_sha256,
        !alpha_gov(g_after).entries[slot].quarantined,
        !alpha_gov(g_after).entries[slot].running,
        !alpha_gov(g_after).entries[slot].torn,
        s.entries[slot].quarantined ==>
            new_sha256.words_spec() != s.entries[slot].admitted_sha256.words_spec(),
        forall|d: int| 0 <= d < MAX_SYS_DOMAINS && d != slot ==>
            alpha_gov(g_after).entries[d] == s.entries[d],
{
    assert(alpha_gov(g_before).entries[slot] == proj_gov(s).entries[slot]);
    assert forall|d: int| 0 <= d < MAX_SYS_DOMAINS && d != slot implies
        alpha_gov(g_after).entries[d] == s.entries[d]
    by {
        assert(alpha_gov(g_before).entries[d] == proj_gov(s).entries[d]);
    };
}

/// **Exec-to-Proof Coupling Witness (RT4-05, Gate 8 total)**:
/// Executes live `sys_gov::KernelSystemGovernor` transitions (`new`, `register_hw_domain`,
/// `begin_beat`, `start_hw_slot`, `finish_hw_slot`, `reset_torn_hw_slot`, `live_swap_hw_slot`)
/// and invokes all four `T7` refinement theorems directly on the actual `sys_gov` exec post-states,
/// mechanically proving by Z3 SMT that the real `sys_gov` postconditions discharge the exact
/// `requires` of `theorem_governor_{begin_beat,hw_step,reset_torn,live_swap}_refines_sys`!
pub fn verify_governor_t7_coupling_witness() -> (ok: bool)
{
    let mut ls0 = LiveSwapSlot::new();
    let code0: [u8; 2] = [0x0F, 0x0B];
    if ls0.try_admit_and_swap(&code0, 8, false).is_err() {
        return false;
    }


    let mut gov = sys_gov::KernelSystemGovernor::new(1000u64);
    if gov.register_hw_domain(500u64, 0u64, 1u8, &ls0).is_err() {
        return false;
    }

    // Step 1: begin_beat -> start_hw_slot -> finish_hw_slot(CleanUd2)
    let ghost g0 = gov;
    if gov.begin_beat().is_none() {
        return false;
    }
    let ghost g1 = gov;
    if gov.start_hw_slot(0usize).is_err() {
        return false;
    }
    let ghost g1_mid = gov;
    if gov.finish_hw_slot(0usize, 10u64, 0u64, SlotExitKind::CleanUd2).is_err() {
        return false;
    }
    let ghost g1_after = gov;

    // Step 2: begin_beat -> start_hw_slot -> finish_hw_slot(Faulted) -> reset_torn_hw_slot -> live_swap_hw_slot
    if gov.begin_beat().is_none() {
        return false;
    }
    let ghost g2 = gov;
    if gov.start_hw_slot(0usize).is_err() {
        return false;
    }
    let ghost g2_mid = gov;
    if gov.finish_hw_slot(0usize, 10u64, 0u64, SlotExitKind::Faulted).is_err() {
        return false;
    }
    let ghost g2_after = gov;
    if !gov.reset_torn_hw_slot(0usize) {
        return false;
    }
    let ghost g2_rst = gov;
    let code1: [u8; 3] = [0x90, 0x0F, 0x0B];
    if ls0.try_admit_and_swap(&code1, 8, false).is_err() {
        return false;
    }
    if !gov.live_swap_hw_slot(0usize, &ls0) {
        return false;
    }
    let ghost g3 = gov;

    proof {
        // Direct SMT coupling: every `sys_gov` exec post-state discharges the corresponding T7 theorem!
        assert forall|s0: AbsSysState| abs_wf(s0) && alpha_gov(g0) == proj_gov(s0) implies
            alpha_gov(g1) =~= proj_gov(spec_advance_beat_abs(s0))
        by {
            theorem_governor_begin_beat_refines_sys(s0, g0, g1);
        };
        let o1 = StepOutcome { elapsed_ticks: 10u64, smi_delta: 0u64, exit_kind: SlotExitKind::CleanUd2, torn_col: Seq::empty() };
        assert forall|s1: AbsSysState| abs_wf(s1) && alpha_gov(g1) == proj_gov(s1) implies
            alpha_gov(g1_after) =~= proj_gov(spec_step_abstract(s1, 0, o1))
        by {
            theorem_governor_hw_step_refines_sys(s1, g1, g1_mid, g1_after, 0, o1);
        };
        let o2 = StepOutcome { elapsed_ticks: 10u64, smi_delta: 0u64, exit_kind: SlotExitKind::Faulted, torn_col: Seq::empty() };
        assert forall|s2: AbsSysState| abs_wf(s2) && alpha_gov(g2) == proj_gov(s2) implies
            alpha_gov(g2_after) =~= proj_gov(spec_step_abstract(s2, 0, o2))
        by {
            theorem_governor_hw_step_refines_sys(s2, g2, g2_mid, g2_after, 0, o2);
        };
        assert forall|s2a: AbsSysState| abs_wf(s2a) && alpha_gov(g2_after) == proj_gov(s2a) implies
            alpha_gov(g2_rst) =~= proj_gov(spec_reset_torn_abs(s2a, 0))
        by {
            theorem_governor_reset_torn_refines_sys(s2a, g2_after, g2_rst, 0);
        };
        assert forall|s2r: AbsSysState| abs_wf(s2r) && alpha_gov(g2_rst) == proj_gov(s2r) implies (
            alpha_gov(g3).count == s2r.count
            && alpha_gov(g3).current_beat == s2r.current_beat
            && alpha_gov(g3).regions == s2r.regions
            && alpha_gov(g3).entries[0].admitted_sha256 == ls0.spec_sha256()
            && !alpha_gov(g3).entries[0].quarantined
            && !alpha_gov(g3).entries[0].torn
        ) by {
            theorem_governor_live_swap_refines_sys(
                s2r,
                g2_rst,
                g3,
                0,
                ls0.spec_version(),
                ls0.spec_hash(),
                ls0.spec_sha256(),
            );
        };
    }
    true
}

} // verus!
