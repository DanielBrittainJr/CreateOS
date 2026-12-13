//! Composition of v1 admission, per-attempt page rights, and beat publication.
//! Hardware execution and the kernel's collection of results enter at F1e.
#![no_std]

extern crate cap_pt;
extern crate sha256;
extern crate validator;
extern crate beat_pub;
extern crate block_ir_v1;
extern crate block_emit_v1;
extern crate block_rewrite_v1;

use vstd::prelude::verus;
use block_ir_v1::RegionDesc;
use beat_pub::{MAX_PUB_COLS, MAX_PUB_ROWS};

verus! {
pub const MAX_SYS_V1_ATTEMPTS: usize = 8;
pub const DOM_V1_RO_OWNER: u16 = cap_pt::MAX_DOMAINS;
pub type Columns = [[i64; MAX_PUB_ROWS]; MAX_PUB_COLS];
pub type Payload = (Columns, i64);

pub struct AttemptBindingV1 {
    pub dom: u16,
    pub regions: [RegionDesc; block_ir_v1::MAX_REGIONS],
    pub nrows: usize,
    pub ro_input_mask: u16,
    pub out_regions: [u8; MAX_PUB_COLS],
    pub has_scalar_export: bool,
    pub export_scalar_reg: u8,
}

pub enum Ring3ExitV1 {
    Clean { cols: Columns, nrows: usize, ncols: usize, scalar: i64 },
    PageFault { cr2: u64, err: u64 },
    GeneralFault { vec: u8 },
    Interrupted,
    FuelExhausted,
}
}

pub mod grant {
use vstd::prelude::{verus, int, View, SpecShl, SpecShr, SpecOrd, SpecAdd, SpecSub, SpecBitAnd, OptionAdditionalFns};
use beat_pub::{AttemptCap, AttemptPageGrant, spec_ro_contains, spec_rw_contains};
use cap_pt::{FrameType, RegionList, allowed_rights_spec, unmapped_rights};
use super::DOM_V1_RO_OWNER;

verus! {
pub open spec fn ro(g: AttemptPageGrant, p: u64) -> bool {
    p == g.ctx_pfn || spec_ro_contains(g.ro_in_pfns@, g.ro_in_count as int, p)
}

pub open spec fn rw(g: AttemptPageGrant, p: u64) -> bool {
    p == g.stack_pfn || p == g.scalar_out_pfn
        || spec_rw_contains(g.rw_out_pfns@, g.rw_out_count as int, p)
}

pub open spec fn granted(g: AttemptPageGrant, p: u64) -> bool {
    p == g.code_pfn || ro(g, p) || rw(g, p)
}

pub open spec fn spec_grant_ft(g: AttemptPageGrant, p: u64) -> FrameType {
    let dom = g.dom_id;
    let readers_mask = 1u64 << (dom as u64);
    if p == g.code_pfn { FrameType::UserCode { dom } }
    else if ro(g, p) { FrameType::Column { owner: DOM_V1_RO_OWNER, readers_mask } }
    else if p == g.stack_pfn { FrameType::UserStack { dom } }
    else if rw(g, p) { FrameType::Column { owner: dom, readers_mask } }
    else { FrameType::Unused }
}

// Permit supervisor-only KPTI entries outside the exact user grant.
#[verifier::opaque]
pub open spec fn spec_rl_matches_grant(rl: &RegionList, g: AttemptPageGrant) -> bool {
    forall|p: u64| {
        let ft = #[trigger] rl.ft_at(p);
        let rights = allowed_rights_spec(cap_pt::View::Domain { dom: g.dom_id }, ft);
        &&& (rights.present && rights.user ==> granted(g, p))
        &&& (granted(g, p) ==> ft == spec_grant_ft(g, p))
    }
}

pub proof fn lemma_grant_ft_rights(tracked cap: &AttemptCap, p: u64)
    requires cap.spec_grant().dom_id < cap_pt::MAX_DOMAINS,
    ensures ({
        let g = cap.spec_grant();
        let r = allowed_rights_spec(cap_pt::View::Domain { dom: g.dom_id }, spec_grant_ft(g, p));
        &&& r == cap.spec_planned_ring3_rights(p)
        &&& r.present == granted(g, p)
        &&& (!granted(g, p) ==> r == unmapped_rights())
    }),
{
    let d = cap.spec_grant().dom_id as u64;
    assert(d < 64 ==> (((1u64 << d) >> d) & 1u64) == 1u64) by (bit_vector);
}

// Select the next PFN without assuming any physical layout or allocating a sort buffer.
fn next_page(g: &AttemptPageGrant, lo: u64) -> (next: u64)
    requires g.ro_in_count <= 8, g.rw_out_count <= 12,
    ensures
        next != u64::MAX ==> (lo <= next && granted(*g, next)),
        forall|p: u64| lo <= p < next ==> !granted(*g, p),
{
    let mut best = u64::MAX;
    let mut i: usize = 0;
    while i < 4 + g.ro_in_count + g.rw_out_count
        invariant
            g.ro_in_count <= 8, g.rw_out_count <= 12,
            i <= 4 + g.ro_in_count + g.rw_out_count,
            best != u64::MAX ==> (lo <= best && granted(*g, best)),
            i > 0 ==> !(lo <= g.code_pfn < best),
            i > 1 ==> !(lo <= g.ctx_pfn < best),
            i > 2 ==> !(lo <= g.stack_pfn < best),
            i > 3 ==> !(lo <= g.scalar_out_pfn < best),
            forall|j: int| 0 <= j < g.ro_in_count && 4 + j < i ==>
                !(lo <= #[trigger] g.ro_in_pfns@[j] < best),
            forall|j: int| 0 <= j < g.rw_out_count && 4 + g.ro_in_count + j < i ==>
                !(lo <= #[trigger] g.rw_out_pfns@[j] < best),
        decreases 24 - i,
    {
        let p = if i == 0 { g.code_pfn }
            else if i == 1 { g.ctx_pfn }
            else if i == 2 { g.stack_pfn }
            else if i == 3 { g.scalar_out_pfn }
            else if i < 4 + g.ro_in_count { g.ro_in_pfns[i - 4] }
            else { g.rw_out_pfns[i - 4 - g.ro_in_count] };
        if lo <= p && p < best { best = p; }
        i += 1;
    }
    best
}

pub fn build_attempt_regionlist(cap: &AttemptCap) -> (res: Option<RegionList>)
    ensures res is Some ==> spec_rl_matches_grant(&res->Some_0, cap.spec_grant()),
{
    let g = cap.desc().grant;
    if g.dom_id >= cap_pt::MAX_DOMAINS || g.ro_in_count > 8 || g.rw_out_count > 12 {
        return None;
    }
    let readers_mask = 1u64 << (g.dom_id as u64);
    let mut rl = RegionList::new();
    let mut lo = 0u64;
    loop
        invariant
            g == cap.spec_grant(), g.dom_id < cap_pt::MAX_DOMAINS,
            g.ro_in_count <= 8, g.rw_out_count <= 12,
            readers_mask == 1u64 << (g.dom_id as u64),
            forall|p: u64| #[trigger] rl.ft_at(p) ==
                if p < lo { spec_grant_ft(g, p) } else { FrameType::Unused },
        decreases u64::MAX - lo,
    {
        let p = next_page(&g, lo);
        if p == u64::MAX {
            if cap.planned_ring3_rights_for_pfn(p).present { return None; }
            proof { reveal(spec_rl_matches_grant); }
            return Some(rl);
        }
        let rights = cap.planned_ring3_rights_for_pfn(p);
        let ft = if rights.executable { FrameType::UserCode { dom: g.dom_id } }
            else if !rights.writable { FrameType::Column { owner: DOM_V1_RO_OWNER, readers_mask } }
            else if p == g.stack_pfn { FrameType::UserStack { dom: g.dom_id } }
            else { FrameType::Column { owner: g.dom_id, readers_mask } };
        assert(ft == spec_grant_ft(g, p));
        if !rl.add_region(p, p + 1, ft) { return None; }
        assert forall|q: u64| #[trigger] rl.ft_at(q) ==
            (if q <= p { spec_grant_ft(g, q) } else { FrameType::Unused }) by {
            if lo <= q < p { assert(!granted(g, q)); }
        }
        lo = p + 1;
    }
}
}
}

pub mod f2 {
use vstd::prelude::{verus, int, nat, Seq, View, SpecOrd, SpecAdd, SpecSub, SpecMul,
    SpecBitAnd, SpecBitOr, SpecShl, SpecShr};
use vstd::arithmetic::mul::{lemma_mul_inequality, lemma_mul_is_distributive_add_other_way};
use beat_pub::{AttemptReceipt, spec_masked_cols};
use block_ir_v1::{OpV1, RegionDesc, V1State, spec_region_bit, spec_region_seq, spec_run_prog};
use block_rewrite_v1::{RwContract, input, agree, marked, spec_obs_equiv_v1};
use super::{AttemptBindingV1, Columns, Payload};

verus! {
pub open spec fn shape(b: AttemptBindingV1, ncols: usize) -> bool {
    &&& ncols <= 8 && b.nrows <= 8
    &&& forall|i: int| 0 <= i < ncols ==> #[trigger] b.out_regions@[i] < 16
}

pub open spec fn spec_declared_mask(b: AttemptBindingV1, ncols: usize) -> u16
    decreases ncols,
{
    if ncols == 0 || ncols > 8 { 0u16 }
    else {
        spec_declared_mask(b, (ncols - 1) as usize)
            | spec_region_bit(b.out_regions@[ncols - 1])
    }
}

pub open spec fn spec_obs_covers_declared(c: RwContract, b: AttemptBindingV1, ncols: usize) -> bool {
    &&& (spec_declared_mask(b, ncols) & !c.obs_mask) == 0u16
    &&& (b.has_scalar_export ==> c.has_obs_reg && c.obs_reg == b.export_scalar_reg)
    &&& c.regions == b.regions && c.nrows == b.nrows && c.ro_input_mask == b.ro_input_mask
}

pub open spec fn cell(b: AttemptBindingV1, mem: Seq<i64>, i: int, r: int) -> i64 {
    spec_region_seq(b.regions@, mem, b.out_regions@[i] as int)[r]
}

pub open spec fn eight<T>(f: spec_fn(int) -> T) -> [T; 8] {
    [f(0), f(1), f(2), f(3), f(4), f(5), f(6), f(7)]
}

proof fn at<T>(f: spec_fn(int) -> T, i: int)
    requires 0 <= i < 8,
    ensures eight(f)@[i] == f(i),
{
    if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {}
    else if i == 4 {} else if i == 5 {} else if i == 6 {} else {}
}

pub open spec fn cells(b: AttemptBindingV1, ncols: usize, mem: Seq<i64>) -> Columns {
    eight(|i: int| eight(|r: int|
        if i < ncols && r < b.nrows { cell(b, mem, i, r) } else { 0i64 }))
}

#[verifier::opaque]
pub open spec fn spec_payload(b: AttemptBindingV1, ncols: usize, st: V1State) -> Payload {
    (cells(b, ncols, st.mem), if b.has_scalar_export { st.regs[b.export_scalar_reg as int] } else { 0i64 })
}

proof fn cell_at(b: AttemptBindingV1, ncols: usize, mem: Seq<i64>, i: int, r: int)
    requires 0 <= i < 8, 0 <= r < 8,
    ensures cells(b, ncols, mem)@[i]@[r] ==
        (if i < ncols && r < b.nrows { cell(b, mem, i, r) } else { 0i64 }),
{
    at(|j: int| eight(|k: int|
        if j < ncols && k < b.nrows { cell(b, mem, j, k) } else { 0i64 }), i);
    at(|k: int| if i < ncols && k < b.nrows { cell(b, mem, i, k) } else { 0i64 }, r);
}

proof fn end_le(i: int, j: int, n: int)
    requires 0 <= i < j, 0 <= n,
    ensures i * n + n <= j * n,
{
    lemma_mul_is_distributive_add_other_way(n, i, 1);
    lemma_mul_inequality(i + 1, j, n);
}

pub proof fn lemma_packed_layout_bridge(rs: Seq<RegionDesc>, m: int, n: usize)
    requires block_rewrite_v1::spec_uniform_regions_wf(rs, m, n), n <= 8,
    ensures block_emit_v1::spec_uniform_regions_wf(rs, m, n),
{
    assert forall|i: int| 0 <= i < 16 implies
        (#[trigger] rs[i]).offset + rs[i].len <= m && rs[i].len == n by {
        end_le(i, 16, n as int);
    }
    assert forall|i: int, j: int| 0 <= i < 16 && 0 <= j < 16 && i != j implies
        block_ir_v1::spec_regions_disjoint_pair(#[trigger] rs[i], #[trigger] rs[j]) by {
        if i < j { end_le(i, j, n as int); } else { end_le(j, i, n as int); }
    }
}

pub proof fn lemma_marked_iff_region_bit(m: u16, r: u8)
    requires r < 16,
    ensures marked(m, r as int) <==> (m & spec_region_bit(r)) != 0u16,
{
    assert(r < 16 ==> ((((m >> (r as u16)) & 1u16) == 1u16)
        <==> (m & (1u16 << (r as u16))) != 0u16)) by (bit_vector);
}

proof fn mask_member(b: AttemptBindingV1, n: usize, i: int, mask: u16)
    requires 0 <= i < n <= 8, b.out_regions@[i] < 16,
        (spec_declared_mask(b, n) & !mask) == 0u16,
    ensures marked(mask, b.out_regions@[i] as int),
    decreases n,
{
    let prev = spec_declared_mask(b, (n - 1) as usize);
    let last = spec_region_bit(b.out_regions@[n - 1]);
    assert(((prev | last) & !mask) == 0u16 ==> (prev & !mask) == 0u16
        && (mask & last) == last) by (bit_vector);
    if i == n - 1 {
        let r = b.out_regions@[i];
        lemma_marked_iff_region_bit(mask, r);
        assert(r < 16 ==> (1u16 << (r as u16)) != 0u16) by (bit_vector);
    } else {
        mask_member(b, (n - 1) as usize, i, mask);
    }
}

proof fn equal_projection(a: V1State, d: V1State, s: V1State, c: RwContract,
    b: AttemptBindingV1, ncols: usize)
    requires agree(a, d, s, c), shape(b, ncols),
    ensures spec_obs_covers_declared(c, b, ncols) ==>
        spec_payload(b, ncols, a) == spec_payload(b, ncols, d),
{
    if spec_obs_covers_declared(c, b, ncols) {
        reveal(spec_payload);
        let x = cells(b, ncols, a.mem);
        let y = cells(b, ncols, d.mem);
        assert forall|i: int| 0 <= i < 8 implies #[trigger] x@[i] == y@[i] by {
            if i < ncols {
                mask_member(b, ncols, i, c.obs_mask);
                let reg = b.out_regions@[i] as int;
                assert(spec_region_seq(c.regions@, a.mem, reg) == spec_region_seq(c.regions@, d.mem, reg));
            }
            assert forall|r: int| 0 <= r < 8 implies #[trigger] x@[i]@[r] == y@[i]@[r] by {
                cell_at(b, ncols, a.mem, i, r);
                cell_at(b, ncols, d.mem, i, r);
            }
            assert(x@[i] =~= y@[i]);
        }
        assert(x =~= y);
    }
}

pub proof fn theorem_f2_payload_equal(p: Seq<OpV1>, q: Seq<OpV1>, c: RwContract,
    b: AttemptBindingV1, ncols: usize, s: V1State)
    requires
        spec_obs_equiv_v1(p, q, c),
        spec_obs_covers_declared(c, b, ncols),
        input(c, s), shape(b, ncols),
    ensures ({
        let a = spec_run_prog(p, b.regions@, s);
        let d = spec_run_prog(q, b.regions@, s);
        &&& spec_payload(b, ncols, a) == spec_payload(b, ncols, d)
        &&& a.fuel_exhausted == d.fuel_exhausted
    }),
{
    equal_projection(spec_run_prog(p, c.regions@, s), spec_run_prog(q, c.regions@, s),
        s, c, b, ncols);
}

pub open spec fn collected(b: AttemptBindingV1, ncols: usize, mem: Seq<i64>, cand: Columns) -> bool {
    forall|i: int, r: int| 0 <= i < ncols && 0 <= r < b.nrows ==>
        #[trigger] cand@[i]@[r] == cell(b, mem, i, r)
}

pub proof fn projection_masked(b: AttemptBindingV1, ncols: usize, st: V1State, cand: Columns)
    requires shape(b, ncols), collected(b, ncols, st.mem, cand),
    ensures spec_masked_cols(cand, b.nrows, ncols, spec_payload(b, ncols, st).0),
{
    reveal(spec_payload);
    let x = cells(b, ncols, st.mem);
    assert forall|i: int, r: int| 0 <= i < 8 && 0 <= r < 8 implies
        #[trigger] x@[i]@[r] == (if i < ncols && r < b.nrows { cand@[i]@[r] } else { 0i64 }) by {
        cell_at(b, ncols, st.mem, i, r);
    }
}

pub proof fn masked_projection(b: AttemptBindingV1, ncols: usize, st: V1State,
    cand: Columns, dst: Columns)
    requires shape(b, ncols), collected(b, ncols, st.mem, cand),
        spec_masked_cols(cand, b.nrows, ncols, dst),
    ensures dst == spec_payload(b, ncols, st).0,
{
    reveal(spec_payload);
    let x = cells(b, ncols, st.mem);
    assert forall|i: int| 0 <= i < 8 implies #[trigger] dst@[i] == x@[i] by {
        assert forall|r: int| 0 <= r < 8 implies #[trigger] dst@[i]@[r] == x@[i]@[r] by {
            cell_at(b, ncols, st.mem, i, r);
        }
        assert(dst@[i] =~= x@[i]);
    }
    assert(dst =~= x);
}

pub proof fn theorem_f2_receipt_is_payload(b: AttemptBindingV1, ncols: usize, st: V1State,
    cand: Columns, rcpt: &AttemptReceipt)
    requires shape(b, ncols), collected(b, ncols, st.mem, cand),
        rcpt.spec_nrows() == b.nrows, rcpt.spec_ncols() == ncols,
        spec_masked_cols(cand, b.nrows, ncols, rcpt.spec_cols()),
    ensures rcpt.spec_cols() == spec_payload(b, ncols, st).0,
{
    masked_projection(b, ncols, st, cand, rcpt.spec_cols());
}

pub struct BeatEnvV1 {
    pub clean: bool,
    pub inputs: Seq<i64>,
}

#[verifier::opaque]
pub open spec fn spec_beats(p: Seq<OpV1>, b: AttemptBindingV1, ncols: usize,
    seed: spec_fn(Payload, BeatEnvV1) -> V1State, env: spec_fn(nat) -> BeatEnvV1,
    p0: Payload, k: nat) -> Payload
    decreases k,
{
    if k == 0 { p0 } else {
        let prev = spec_beats(p, b, ncols, seed, env, p0, (k - 1) as nat);
        let e = env((k - 1) as nat);
        let fin = spec_run_prog(p, b.regions@, seed(prev, e));
        if e.clean && !fin.fuel_exhausted { spec_payload(b, ncols, fin) } else { prev }
    }
}

pub proof fn theorem_f2_multi_beat(p: Seq<OpV1>, q: Seq<OpV1>, c: RwContract,
    b: AttemptBindingV1, ncols: usize, seed: spec_fn(Payload, BeatEnvV1) -> V1State,
    env: spec_fn(nat) -> BeatEnvV1, p0: Payload, k: nat)
    requires spec_obs_equiv_v1(p, q, c), spec_obs_covers_declared(c, b, ncols), shape(b, ncols),
        forall|pl: Payload, e: BeatEnvV1| input(c, #[trigger] seed(pl, e)),
    ensures spec_beats(p, b, ncols, seed, env, p0, k) == spec_beats(q, b, ncols, seed, env, p0, k),
    decreases k,
{
    reveal(spec_beats);
    if k > 0 {
        let j = (k - 1) as nat;
        theorem_f2_multi_beat(p, q, c, b, ncols, seed, env, p0, j);
        let prev = spec_beats(p, b, ncols, seed, env, p0, j);
        theorem_f2_payload_equal(p, q, c, b, ncols, seed(prev, env(j)));
    }
}

pub proof fn first_cell(b: AttemptBindingV1, a: V1State)
    requires b.nrows > 0,
    ensures spec_payload(b, 1, a).0@[0]@[0] == cell(b, a.mem, 0, 0),
{
    reveal(spec_payload);
    cell_at(b, 1, a.mem, 0, 0);
}

// Shared by the F1e dispatch witness and the F2 coverage witness.
pub open spec fn one_row_regions() -> [RegionDesc; 16] {
    [RegionDesc { offset: 0, len: 1 }, RegionDesc { offset: 1, len: 1 },
     RegionDesc { offset: 2, len: 1 }, RegionDesc { offset: 3, len: 1 },
     RegionDesc { offset: 4, len: 1 }, RegionDesc { offset: 5, len: 1 },
     RegionDesc { offset: 6, len: 1 }, RegionDesc { offset: 7, len: 1 },
     RegionDesc { offset: 8, len: 1 }, RegionDesc { offset: 9, len: 1 },
     RegionDesc { offset: 10, len: 1 }, RegionDesc { offset: 11, len: 1 },
     RegionDesc { offset: 12, len: 1 }, RegionDesc { offset: 13, len: 1 },
     RegionDesc { offset: 14, len: 1 }, RegionDesc { offset: 15, len: 1 }]
}

pub proof fn lemma_one_row_regions()
    ensures block_rewrite_v1::spec_uniform_regions_wf(one_row_regions()@, 16, 1),
{
    let regions = one_row_regions();
    assert forall|i: int| 0 <= i < 16 implies
        #[trigger] regions@[i].offset == i && regions@[i].len == 1 by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {} else if i == 5 {} else if i == 6 {} else if i == 7 {} else if i == 8 {} else if i == 9 {} else if i == 10 {} else if i == 11 {} else if i == 12 {} else if i == 13 {} else if i == 14 {} else {}
    }
}

// Results of the bad copy/add fold with initial cells 0 = 1 and 2 = 0.
// The runtime witness below also executes both programs with this mask.
pub proof fn lemma_f2_coverage_necessary() -> (w: (RwContract, AttemptBindingV1, V1State, V1State))
    ensures ({
        let (c, b, a, d) = w;
        &&& shape(b, 1) && input(c, a) && input(c, d)
        &&& c.regions == b.regions && c.nrows == b.nrows && c.ro_input_mask == b.ro_input_mask
        &&& !b.has_scalar_export && b.out_regions@[0] == 2 && c.obs_mask == 0
        &&& !spec_obs_covers_declared(c, b, 1)
        &&& agree(a, d, a, c)
        &&& spec_payload(b, 1, a).0@[0]@[0] == 2
        &&& spec_payload(b, 1, d).0@[0]@[0] == 1
    }),
{
    let regions = one_row_regions();
    lemma_one_row_regions();
    let c = RwContract { regions, mem_len: 16, nrows: 1, ro_input_mask: 1,
        obs_mask: 0, has_obs_reg: false, obs_reg: 0 };
    let b = AttemptBindingV1 { dom: 4, regions, nrows: 1, ro_input_mask: 1,
        out_regions: [2u8, 2, 2, 2, 2, 2, 2, 2], has_scalar_export: false, export_scalar_reg: 0 };
    let a = V1State { mem: Seq::new(16, |i: int| if i == 0 { 1i64 } else if i == 2 { 2i64 } else { 0i64 }),
        regs: Seq::new(32, |i: int| 0i64), fuel_exhausted: false };
    let d = V1State { mem: a.mem.update(2, 1i64), ..a };
    assert forall|r: int| 0 <= r < 16 implies !marked(0u16, r) by {
        let shift = r as u16;
        assert(((0u16 >> shift) & 1u16) != 1u16) by (bit_vector);
    }
    reveal_with_fuel(spec_declared_mask, 2);
    reveal(spec_payload);
    cell_at(b, 1, a.mem, 0, 0);
    cell_at(b, 1, d.mem, 0, 0);
    assert(shape(b, 1) && input(c, a) && input(c, d));
    assert(spec_declared_mask(b, 0) == 0u16);
    assert(spec_declared_mask(b, 1) == (0u16 | (1u16 << 2u16)));
    assert(((0u16 | (1u16 << 2u16)) & !0u16) == 4u16) by (bit_vector);
    assert(!spec_obs_covers_declared(c, b, 1));
    assert(agree(a, d, a, c));
    assert(cell(b, a.mem, 0, 0) == 2 && cell(b, d.mem, 0, 0) == 1);
    (c, b, a, d)
}
}
}

// The locked chunk runner accepts partial instruction budgets. A dispatch
// boundary, however, is legal only after the preceding chunk reached UD2.
pub mod dispatch {
use vstd::prelude::{verus, int, nat, Seq, View, SpecOrd, SpecAdd, SpecSub, OptionAdditionalFns};
use block_ir_v1::{OpV1, RegionDesc, V1State, spec_run_prog, spec_run_slice, spec_step_op};
use block_emit_v1::{V1X86State, spec_emit_prog_v1, spec_concat_chunks, spec_op_v1_supported,
    spec_prog_v1_subset_ok, spec_v1_chunk_entry, spec_v1_x86_run, spec_v1_x86_run_chunks,
    spec_v1_x86_step};
use super::AttemptBindingV1;

verus! {
// Strict prefixes never export a scalar. The caller checks the final halt
// separately, using the binding's actual export settings.
pub open spec fn spec_prefixes_halted(chunks: Seq<Seq<OpV1>>, rs: Seq<RegionDesc>,
    x0: V1X86State, steps: Seq<nat>) -> bool
    decreases chunks.len(),
{
    if steps.len() != chunks.len() { false }
    else if chunks.len() <= 1 { true } else {
        let n = chunks.len() - 1;
        let pre = chunks.take(n);
        let counts = steps.take(n);
        &&& spec_prefixes_halted(pre, rs, x0, counts)
        &&& match spec_v1_x86_run_chunks(pre, rs, false, 0, x0, counts) {
            Some(x) => x.halted_ud2,
            None => false,
        }
    }
}

pub open spec fn spec_f1e_inputs(b: AttemptBindingV1, chunks: Seq<Seq<OpV1>>,
    ir0: V1State, x0: V1X86State) -> bool {
    &&& chunks.len() >= 1
    &&& forall|i: int| 0 <= i < chunks.len() ==> spec_prog_v1_subset_ok(
        #[trigger] chunks[i], b.ro_input_mask,
        if i == chunks.len() - 1 { b.has_scalar_export } else { false },
        if i == chunks.len() - 1 { b.export_scalar_reg } else { 0u8 })
    &&& block_rewrite_v1::spec_uniform_regions_wf(b.regions@, ir0.mem.len() as int, b.nrows)
    &&& ir0.regs.len() == block_ir_v1::MAX_REGS
    &&& spec_v1_chunk_entry(x0, b.nrows) && x0.mem =~= ir0.mem
}

// Split a straight-line execution at the join, advancing the same IR
// instruction on both sides. The emitter subset excludes If and Repeat.
proof fn run_join(p: Seq<OpV1>, q: Seq<OpV1>, rs: Seq<RegionDesc>, st: V1State, i: int)
    requires
        0 <= i <= p.len() + q.len(),
        forall|j: int| 0 <= j < p.len() ==> spec_op_v1_supported(#[trigger] p[j]),
        forall|j: int| 0 <= j < q.len() ==> spec_op_v1_supported(#[trigger] q[j]),
    ensures spec_run_slice(p + q, rs, st, i, (p.len() + q.len()) as int)
        == if i < p.len() {
            spec_run_prog(q, rs, spec_run_slice(p, rs, st, i, p.len() as int))
        } else {
            spec_run_slice(q, rs, st, i - p.len(), q.len() as int)
        },
    decreases p.len() + q.len() - i,
{
    if i < p.len() + q.len() {
        let op = (p + q)[i];
        if i < p.len() { assert(op == p[i]); } else { assert(op == q[i - p.len()]); }
        assert(spec_op_v1_supported(op));
        run_join(p, q, rs, spec_step_op(op, rs, st), i + 1);
    }
}

// Construct the step vector from single-chunk witnesses. The locked
// multi-chunk postcondition alone does not expose the intermediate halts.
pub proof fn lemma_halting_run(b: AttemptBindingV1, chunks: Seq<Seq<OpV1>>,
    ir0: V1State, x0: V1X86State) -> (res: (V1X86State, Seq<nat>))
    requires b.nrows <= 8, spec_f1e_inputs(b, chunks, ir0, x0),
    ensures ({
        let p = spec_concat_chunks(chunks);
        let fin = spec_run_prog(p, b.regions@, ir0);
        &&& forall|i: int| 0 <= i < p.len() ==> spec_op_v1_supported(#[trigger] p[i])
        &&& res.1.len() == chunks.len()
        &&& spec_prefixes_halted(chunks, b.regions@, x0, res.1)
        &&& spec_v1_x86_run_chunks(chunks, b.regions@, b.has_scalar_export,
            b.export_scalar_reg, x0, res.1) == Some(res.0)
        &&& res.0.halted_ud2 && res.0.mem =~= fin.mem
        &&& spec_v1_chunk_entry(V1X86State { ip: 0, halted_ud2: false, ..res.0 }, b.nrows)
        &&& (b.has_scalar_export ==> res.0.scalar_out == fin.regs[b.export_scalar_reg as int])
    }),
    decreases chunks.len(),
{
    hide(spec_emit_prog_v1);
    hide(spec_v1_x86_run);
    let rs = b.regions@;
    super::f2::lemma_packed_layout_bridge(rs, ir0.mem.len() as int, b.nrows);
    let n = chunks.len() - 1;
    let pre = chunks.take(n);
    let p = spec_concat_chunks(pre);
    let q = chunks[n];
    let (prev, counts) = if n == 0 {
        assert(p =~= Seq::<OpV1>::empty());
        (x0, Seq::<nat>::empty())
    } else {
        assert forall|i: int| 0 <= i < pre.len() implies
            spec_prog_v1_subset_ok(#[trigger] pre[i], b.ro_input_mask, false, 0u8)
        by { assert(pre[i] == chunks[i]); }
        lemma_halting_run(AttemptBindingV1 { has_scalar_export: false, export_scalar_reg: 0, ..b },
            pre, ir0, x0)
    };
    assert forall|i: int| 0 <= i < (p + q).len() implies
        spec_op_v1_supported(#[trigger] (p + q)[i]) by {
        if i < p.len() { assert((p + q)[i] == p[i]); }
        else { assert((p + q)[i] == q[i - p.len()]); }
    }
    block_emit_v1::lemma_supported_slice_lens(p, rs, ir0, 0, p.len() as int);
    run_join(p, q, rs, ir0, 0);
    let mid = spec_run_prog(p, rs, ir0);
    let entry = V1X86State { ip: 0, halted_ud2: false, ..prev };
    let (xf, sf) = block_emit_v1::lemma_emit_v1_exec_refines_ir_v1(q, rs, b.ro_input_mask,
        b.has_scalar_export, b.export_scalar_reg, b.nrows, mid, entry);
    let steps = counts.push(sf);
    assert(steps.take(n) =~= counts);
    assert(steps[n] == sf);
    assert(spec_v1_x86_run_chunks(pre, rs, false, 0, x0, counts) == Some(prev));
    (xf, steps)
}

// UD2 has no successor. Two halted runs of the same bytes from the
// same state must agree, even when given different instruction budgets.
proof fn halted_unique(bytes: Seq<u8>, rs: Seq<RegionDesc>, x: V1X86State,
    a: nat, b: nat, y: V1X86State, z: V1X86State)
    requires
        spec_v1_x86_run(bytes, rs, x, a) == Some(y), y.halted_ud2,
        spec_v1_x86_run(bytes, rs, x, b) == Some(z), z.halted_ud2,
    ensures y == z,
    decreases a,
{
    if a == 0 || b == 0 {
        assert(x.halted_ud2);
        assert(spec_v1_x86_step(bytes, rs, x) == None) by { reveal(spec_v1_x86_step); }
    } else {
        halted_unique(bytes, rs, spec_v1_x86_step(bytes, rs, x).unwrap(),
            (a - 1) as nat, (b - 1) as nat, y, z);
    }
}

pub proof fn lemma_dispatch_unique(chunks: Seq<Seq<OpV1>>, rs: Seq<RegionDesc>,
    export: bool, reg: u8, x0: V1X86State, a: Seq<nat>, b: Seq<nat>, y: V1X86State, z: V1X86State)
    requires
        chunks.len() > 0,
        spec_prefixes_halted(chunks, rs, x0, a), spec_prefixes_halted(chunks, rs, x0, b),
        spec_v1_x86_run_chunks(chunks, rs, export, reg, x0, a) == Some(y), y.halted_ud2,
        spec_v1_x86_run_chunks(chunks, rs, export, reg, x0, b) == Some(z), z.halted_ud2,
    ensures y == z,
    decreases chunks.len(),
{
    hide(spec_emit_prog_v1);
    hide(spec_v1_x86_run);
    let n = chunks.len() - 1;
    let pre = chunks.take(n);
    let u = spec_v1_x86_run_chunks(pre, rs, false, 0, x0, a.take(n)).unwrap();
    let v = spec_v1_x86_run_chunks(pre, rs, false, 0, x0, b.take(n)).unwrap();
    if n > 0 {
        lemma_dispatch_unique(pre, rs, false, 0, x0, a.take(n), b.take(n), u, v);
    } else {
        assert(a.take(n) =~= b.take(n));
    }
    halted_unique(spec_emit_prog_v1(chunks[n], export, reg), rs,
        V1X86State { ip: 0, halted_ud2: false, ..u }, a[n], b[n], y, z);
}
}
}

pub mod f1 {
use vstd::prelude::{verus, old, int, nat, Seq, View, SpecOrd, SpecAdd, SpecSub, SpecBitAnd, SpecBitOr};
use beat_pub::{AttemptCap, AttemptPhase, BeatPublisher, PubErr, PublishOutcome, SnapView,
    MAX_SNAPSHOT_SLOTS, spec_masked_cols};
use cap_pt::{RegionList, address_space_refines_view, walk_4level, theorem_walk_4level_refines_cap_pt};
use block_ir_v1::{OpV1, V1State, spec_run_prog, spec_slice_writes, spec_op_writes_mask};
use block_emit_v1::{EmittedV1Block, V1X86State, spec_prog_v1_subset_ok,
    spec_emit_prog_v1, spec_concat_chunks, spec_v1_x86_run_chunks};
use validator::{spec_stream_valid, spec_stream_branches_aligned, spec_stream_uses_avx2, MAX_BLOCK_INSNS};
use super::{AttemptBindingV1, Columns, Ring3ExitV1};
use super::grant::{granted, rw, ro, spec_rl_matches_grant, lemma_grant_ft_rights};
use super::f2::{shape, collected, spec_payload, masked_projection};
use super::dispatch::{spec_f1e_inputs, spec_prefixes_halted, lemma_halting_run};

verus! {
pub proof fn theorem_f1_walk_confined(pt: spec_fn(u64, u64) -> u64, cr3: u64,
    rl: &RegionList, tracked cap: &AttemptCap, va: u64)
    requires
        cap.spec_phase() == AttemptPhase::Active,
        cap.spec_grant().dom_id < cap_pt::MAX_DOMAINS,
        address_space_refines_view(pt, cr3, rl, cap_pt::View::Domain { dom: cap.spec_grant().dom_id }),
        spec_rl_matches_grant(rl, cap.spec_grant()),
    ensures match walk_4level(pt, cr3, va) {
        Some(w) => {
            let g = cap.spec_grant();
            let rights = cap.spec_ring3_rights(w.pfn);
            &&& !(w.writable && w.executable)
            &&& (w.user ==> granted(g, w.pfn) && rights.present && rights.user)
            &&& (granted(g, w.pfn) ==> {
                &&& (w.writable ==> rights.writable && rw(g, w.pfn))
                &&& (w.executable ==> rights.executable && w.pfn == g.code_pfn)
                &&& cap_pt::allowed_rights_spec(cap_pt::View::Domain { dom: g.dom_id }, rl.ft_at(w.pfn)) == rights
            })
        }
        None => true,
    },
{
    let g = cap.spec_grant();
    theorem_walk_4level_refines_cap_pt(pt, cr3, rl, cap_pt::View::Domain { dom: g.dom_id }, va);
    reveal(spec_rl_matches_grant);
    if let Some(w) = walk_4level(pt, cr3, va) {
        lemma_grant_ft_rights(cap, w.pfn);
    }
}

pub proof fn theorem_f1_ro_confinement(pt: spec_fn(u64, u64) -> u64, cr3: u64,
    rl: &RegionList, tracked cap: &AttemptCap, va: u64)
    requires
        cap.spec_phase() == AttemptPhase::Active,
        cap.spec_grant().dom_id < cap_pt::MAX_DOMAINS,
        cap.spec_ctx_pfn() != cap.spec_code_pfn(),
        address_space_refines_view(pt, cr3, rl, cap_pt::View::Domain { dom: cap.spec_grant().dom_id }),
        spec_rl_matches_grant(rl, cap.spec_grant()),
    ensures match walk_4level(pt, cr3, va) {
        Some(w) => ro(cap.spec_grant(), w.pfn) ==> !w.writable && !w.executable,
        None => true,
    },
{
    theorem_f1_walk_confined(pt, cr3, rl, cap, va);
    if let Some(w) = walk_4level(pt, cr3, va) {
        if ro(cap.spec_grant(), w.pfn) && w.pfn != cap.spec_ctx_pfn() {
            let i = choose|i: int| 0 <= i < cap.spec_ro_in_count() && cap.spec_ro_in_pfns()[i] == w.pfn;
            beat_pub::lemma_attempt_cap_ro_inputs_immutable(cap, i);
        }
    }
}

proof fn writes_disjoint(prog: Seq<OpV1>, mask: u16, i: int)
    requires 0 <= i <= prog.len(),
        forall|j: int| i <= j < prog.len() ==> (spec_op_writes_mask(#[trigger] prog[j]) & mask) == 0u16,
    ensures (spec_slice_writes(prog, i, prog.len() as int) & mask) == 0u16,
    decreases prog.len() - i,
{
    if i < prog.len() {
        writes_disjoint(prog, mask, i + 1);
        let a = spec_op_writes_mask(prog[i]);
        let d = spec_slice_writes(prog, i + 1, prog.len() as int);
        assert((a & mask) == 0u16 && (d & mask) == 0u16 ==>
            ((a | d) & mask) == 0u16) by (bit_vector);
    } else {
        assert((0u16 & mask) == 0u16) by (bit_vector);
    }
}

// The subset and metadata equalities are the successful emitter's postconditions.
pub proof fn theorem_f1_code_admitted(prog: Seq<OpV1>, mask: u16, eb: &EmittedV1Block,
    code: Seq<u8>)
    requires spec_prog_v1_subset_ok(prog, mask, eb.spec_has_scalar_export(), eb.spec_export_scalar_reg()),
        eb.spec_bytes() =~= spec_emit_prog_v1(prog, eb.spec_has_scalar_export(), eb.spec_export_scalar_reg()),
        eb.spec_writes_mask() == spec_slice_writes(prog, 0, prog.len() as int),
        code =~= eb.spec_bytes(),
    ensures
        code =~= spec_emit_prog_v1(prog, eb.spec_has_scalar_export(), eb.spec_export_scalar_reg()),
        spec_stream_valid(code, 0, MAX_BLOCK_INSNS as int),
        spec_stream_branches_aligned(code, 0), !spec_stream_uses_avx2(code, 0),
        (eb.spec_writes_mask() & mask) == 0u16,
{
    block_emit_v1::lemma_emit_v1_universally_admitted(prog, mask,
        eb.spec_has_scalar_export(), eb.spec_export_scalar_reg());
    writes_disjoint(prog, mask, 0);
}

pub fn recheck_sealed(code: &[u8], eb: &EmittedV1Block) -> (ok: bool)
    ensures ok ==> {
        &&& code@ == eb.spec_bytes()
        &&& sha256::spec_sha256(code@) == eb.spec_sha256().words_spec()
        &&& spec_stream_valid(code@, 0, MAX_BLOCK_INSNS as int)
        &&& spec_stream_branches_aligned(code@, 0) && !spec_stream_uses_avx2(code@, 0)
    },
{
    let bytes = eb.as_bytes();
    if code.len() != bytes.len() { return false; }
    let mut i = 0usize;
    while i < code.len()
        invariant i <= code.len() == bytes.len(), bytes@ == eb.spec_bytes(),
            forall|j: int| 0 <= j < i ==> code@[j] == bytes@[j],
        decreases code.len() - i,
    {
        if code[i] != bytes[i] { return false; }
        i += 1;
    }
    assert(code@ =~= bytes@);
    match validator::validate_block(code, MAX_BLOCK_INSNS) {
        Ok(rep) => !rep.uses_avx2 && rep.sha256.eq_digest(&eb.sha256()),
        Err(_) => false,
    }
}

pub open spec fn same_attempt(p: BeatPublisher, cap: AttemptCap) -> bool {
    &&& p.spec_has_active_attempt()
    &&& p.spec_auth_gen() == cap.spec_auth_gen() && p.spec_pub_id() == cap.spec_pub_id()
    &&& p.spec_active_attempt_id() == cap.spec_attempt_id()
    &&& p.spec_active_attempt_desc() == cap.spec_desc()
    &&& p.spec_active_attempt_base_slot() == cap.spec_base_slot()
    &&& p.spec_active_attempt_cand_slot() == cap.spec_cand_slot()
}

pub open spec fn withheld(before: BeatPublisher, after: BeatPublisher) -> bool {
    &&& after.spec_active_view() == before.spec_active_view()
    &&& after.spec_active_slot() == before.spec_active_slot()
    &&& after.spec_committed_version() == before.spec_committed_version()
    &&& after.spec_committed_cursor() == before.spec_committed_cursor()
    &&& forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS ==> (
        after.spec_slot_view(k) == before.spec_slot_view(k)
        && after.spec_slot_occupied(k) == before.spec_slot_occupied(k)
        && after.spec_slot_reader_refs(k) == before.spec_slot_reader_refs(k))
}

pub open spec fn valid_exit(cap: AttemptCap, exit: Ring3ExitV1) -> bool {
    match exit {
        Ring3ExitV1::Clean { nrows, ncols, .. } =>
            nrows == cap.spec_desc().expected_nrows && ncols == cap.spec_declared_out_count(),
        _ => true,
    }
}

pub open spec fn ready(p: BeatPublisher, cap: AttemptCap, exit: Ring3ExitV1) -> bool {
    &&& same_attempt(p, cap) && p.spec_lock_held()
    &&& cap.spec_phase() == AttemptPhase::Active && valid_exit(cap, exit)
    &&& !p.spec_is_already_committed_beat(cap.spec_beat_id())
    &&& (exit is Clean ==> p.spec_committed_version() < u64::MAX)
}

pub open spec fn committed(before: BeatPublisher, after: BeatPublisher,
    cap: AttemptCap, exit: Ring3ExitV1, outcome: PublishOutcome) -> bool {
    &&& !after.spec_has_active_attempt() && after.spec_lock_held()
    &&& before.spec_all_leases_preserved(after)
    &&& match exit {
        Ring3ExitV1::Clean { cols, nrows, ncols, scalar } => {
            let v = after.spec_active_view();
            &&& outcome == (PublishOutcome::Published { slot: cap.spec_cand_slot(),
                version: after.spec_committed_version(), cursor: cap.spec_desc().target_cursor })
            &&& after.spec_active_slot() == cap.spec_cand_slot()
            &&& after.spec_committed_version() == before.spec_committed_version() + 1
            &&& after.spec_committed_cursor() == cap.spec_desc().target_cursor
            &&& v.nrows == nrows && v.ncols == ncols && v.scalar_export == scalar
            &&& v.beat_id == cap.spec_beat_id() && v.program_ver == cap.spec_program_ver()
            &&& spec_masked_cols(cols, nrows, ncols, v.cols)
            &&& forall|k: int| 0 <= k < MAX_SNAPSHOT_SLOTS && k != cap.spec_cand_slot() ==>
                after.spec_slot_view(k) == before.spec_slot_view(k)
        }
        Ring3ExitV1::FuelExhausted =>
            outcome == PublishOutcome::WithheldFuelExhausted && withheld(before, after),
        _ => outcome == PublishOutcome::WithheldInterrupted && withheld(before, after),
    }
}

// Check every observable rejection before moving the linear capability. Only the
// publisher can compare its private active-attempt record to a sealed receipt.
pub fn commit_attempt_v1(p: &mut BeatPublisher, cap: AttemptCap, exit: Ring3ExitV1)
    -> (res: Result<PublishOutcome, (Option<AttemptCap>, PubErr)>)
    ensures
        ready(*old(p), cap, exit) ==> res is Ok,
        same_attempt(*old(p), cap) ==> match res {
            Err((ret, _)) => ret == Some(cap),
            Ok(_) => true,
        },
        match res {
            Ok(outcome) => ready(*old(p), cap, exit) && committed(*old(p), *final(p), cap, exit, outcome),
            Err((ret, e)) => {
                &&& *final(p) == *old(p)
                &&& match ret {
                    Some(c) => c == cap,
                    None => e == PubErr::AttemptMismatch && !same_attempt(*old(p), cap),
                }
            }
        },
{
    if let Err(e) = p.read_active() { return Err((Some(cap), e)); }
    if p.auth_gen() != cap.auth_gen() || p.pub_id() != cap.pub_id() {
        return Err((Some(cap), PubErr::PublisherMismatch));
    }
    if !p.has_active_attempt() { return Err((Some(cap), PubErr::NoActiveAttempt)); }
    // With an active attempt this cannot start another one. The locked API
    // checks an idempotent replay before the concurrent-attempt rejection.
    if p.begin_attempt(&cap.desc()).is_ok() { return Err((Some(cap), PubErr::StaleBeatId)); }
    let (fuel, interrupted, cols, rows, count, scalar) = match exit {
        Ring3ExitV1::Clean { cols, nrows, ncols, scalar } => {
            if p.committed_version() == u64::MAX { return Err((Some(cap), PubErr::VersionOverflow)); }
            (false, false, cols, nrows, ncols, scalar)
        }
        Ring3ExitV1::FuelExhausted => (true, false, [[0i64; 8]; 8], 0usize, 0usize, 0i64),
        _ => (false, true, [[0i64; 8]; 8], 0usize, 0usize, 0i64),
    };
    let mut receipt = match cap.complete_and_revoke(fuel, interrupted, cols, rows, count, scalar) {
        Ok(r) => r,
        Err((c, e)) => return Err((Some(c), e)),
    };
    match p.publish_or_withhold_attempt(&mut receipt) {
        Ok(outcome) => Ok(outcome),
        Err(e) => Err((None, e)),
    }
}

// The CPU must follow the modeled instructions and the collector must read
// exactly the declared cells. An absent scalar export is represented by zero.
pub open spec fn spec_exit_is_x86_result(exit: Ring3ExitV1, b: AttemptBindingV1,
    count: usize, x: V1X86State) -> bool {
    match exit {
        Ring3ExitV1::Clean { cols, nrows, ncols, scalar } => {
            &&& x.halted_ud2 && nrows == b.nrows && ncols == count
            &&& collected(b, count, x.mem, cols)
            &&& scalar == (if b.has_scalar_export { x.scalar_out } else { 0i64 })
        }
        _ => false,
    }
}

// Hardware and copy-out premise for completed sequential dispatches only.
pub open spec fn spec_f1e_exit(b: AttemptBindingV1, count: usize,
    chunks: Seq<Seq<OpV1>>, x0: V1X86State, exit: Ring3ExitV1) -> bool {
    forall|steps: Seq<nat>| match #[trigger] spec_v1_x86_run_chunks(chunks, b.regions@,
        b.has_scalar_export, b.export_scalar_reg, x0, steps) {
        Some(x) => x.halted_ud2 && spec_prefixes_halted(chunks, b.regions@, x0, steps)
            ==> spec_exit_is_x86_result(exit, b, count, x),
        None => true,
    }
}

pub proof fn theorem_f1_clean_exit_refines_ir_v1(b: AttemptBindingV1, count: usize,
    chunks: Seq<Seq<OpV1>>, ir0: V1State, x0: V1X86State, exit: Ring3ExitV1)
    requires
        shape(b, count), spec_f1e_inputs(b, chunks, ir0, x0),
        spec_f1e_exit(b, count, chunks, x0, exit),
    ensures match exit {
        Ring3ExitV1::Clean { cols, nrows, ncols, scalar } => {
            let fin = spec_run_prog(spec_concat_chunks(chunks), b.regions@, ir0);
            let payload = spec_payload(b, count, fin);
            &&& nrows == b.nrows && ncols == count
            &&& collected(b, count, fin.mem, cols)
            &&& spec_masked_cols(cols, nrows, ncols, payload.0)
            &&& scalar == payload.1
            &&& forall|dst: Columns| #[trigger] spec_masked_cols(cols, nrows, ncols, dst)
                ==> (dst, scalar) == payload
        }
        _ => false,
    },
{
    let (xf, steps) = lemma_halting_run(b, chunks, ir0, x0);
    assert(spec_exit_is_x86_result(exit, b, count, xf));
    let fin = spec_run_prog(spec_concat_chunks(chunks), b.regions@, ir0);
    reveal(spec_payload);
    if let Ring3ExitV1::Clean { cols, nrows, ncols, scalar } = exit {
        super::f2::projection_masked(b, count, fin, cols);
        assert forall|dst: Columns| #[trigger] spec_masked_cols(cols, nrows, ncols, dst)
            implies (dst, scalar) == spec_payload(b, count, fin) by {
            masked_projection(b, count, fin, cols, dst);
        }
    }
}

// A retry reuses the same seeding function (including any fixed environmental inputs).
pub proof fn theorem_f1_retry_deterministic(before: BeatPublisher, after: BeatPublisher,
    p: Seq<OpV1>, b: AttemptBindingV1, ncols: usize, seed: spec_fn(SnapView, u64, u64) -> V1State)
    requires withheld(before, after),
    ensures ({
        let a = seed(before.spec_active_view(), before.spec_committed_version(), before.spec_committed_cursor());
        let d = seed(after.spec_active_view(), after.spec_committed_version(), after.spec_committed_cursor());
        &&& a == d
        &&& spec_run_prog(p, b.regions@, a) == spec_run_prog(p, b.regions@, d)
        &&& spec_payload(b, ncols, spec_run_prog(p, b.regions@, a))
            == spec_payload(b, ncols, spec_run_prog(p, b.regions@, d))
    }),
{
    block_ir_v1::lemma_run_prog_deterministic(p, b.regions@,
        seed(before.spec_active_view(), before.spec_committed_version(), before.spec_committed_cursor()),
        seed(after.spec_active_view(), after.spec_committed_version(), after.spec_committed_cursor()));
}
}
}

pub mod f1e_witness {
use vstd::prelude::{verus, int, nat, seq, Seq, View, SpecOrd, SpecBitAnd, SpecShl};
use block_ir_v1::{BinOpV1, OpV1, UnOpV1, V1State, spec_run_prog, spec_run_slice, spec_step_op};
use block_emit_v1::{V1X86State, Val64, V1_STACK_SLOTS, spec_concat_chunks,
    spec_prog_v1_subset_ok, spec_v1_x86_run_chunks};
use super::{AttemptBindingV1, Columns, Ring3ExitV1};
use super::dispatch::{lemma_dispatch_unique, lemma_halting_run, spec_f1e_inputs, spec_prefixes_halted};
use super::f1::{spec_exit_is_x86_result, spec_f1e_exit, theorem_f1_clean_exit_refines_ir_v1};
use super::f2::{one_row_regions, lemma_one_row_regions, shape, spec_payload};

verus! {
pub open spec fn binding() -> AttemptBindingV1 {
    AttemptBindingV1 { dom: 4, regions: one_row_regions(), nrows: 1, ro_input_mask: 1,
        out_regions: [3u8, 3, 3, 3, 3, 3, 3, 3], has_scalar_export: false, export_scalar_reg: 0 }
}

pub open spec fn copy_add() -> Seq<Seq<OpV1>> {
    seq![seq![OpV1::MapUn { dst: 2, src: 0, op: UnOpV1::Copy }],
         seq![OpV1::MapBin { dst: 3, a: 2, b: 2, op: BinOpV1::Add }]]
}

pub open spec fn initial() -> V1State {
    V1State { mem: Seq::new(16, |i: int| if i == 0 { 1i64 } else { 0i64 }),
        regs: Seq::new(32, |i: int| 0i64), fuel_exhausted: false }
}

pub open spec fn entry() -> V1X86State {
    V1X86State { ip: 0, rsp_depth: 0, rax: Val64::Int(0), rcx: Val64::CtxPtr, rdx: 1,
        r8: 0, r9: Val64::Int(0), r10: Val64::Int(0), r11: Val64::Int(0),
        flags_valid: false, zf: false, cf: false, slt: false,
        stack: Seq::new(V1_STACK_SLOTS as nat, |i: int| Val64::Int(0)),
        mem: initial().mem, scalar_out: 0, halted_ud2: false }
}

pub open spec fn columns() -> Columns {
    let zero = [0i64, 0, 0, 0, 0, 0, 0, 0];
    [[2i64, 0, 0, 0, 0, 0, 0, 0], zero, zero, zero, zero, zero, zero, zero]
}

pub open spec fn clean() -> Ring3ExitV1 {
    Ring3ExitV1::Clean { cols: columns(), ncols: 1, nrows: 1, scalar: 0 }
}

proof fn example_inputs()
    ensures shape(binding(), 1), spec_f1e_inputs(binding(), copy_add(), initial(), entry()),
{
    lemma_one_row_regions();
    let c = copy_add();
    reveal_with_fuel(block_emit_v1::spec_ops_prefix_byte_count, 2);
    reveal_with_fuel(block_emit_v1::spec_ops_prefix_insn_count, 2);
    assert(((1u16 << 2u16) & 1u16) == 0u16 && ((1u16 << 3u16) & 1u16) == 0u16
        && (0u32 & !0u32) == 0u32) by (bit_vector);
    assert(spec_prog_v1_subset_ok(c[0], 1, false, 0));
    assert(spec_prog_v1_subset_ok(c[1], 1, false, 0));
    assert forall|i: int| 0 <= i < c.len() implies
        spec_prog_v1_subset_ok(#[trigger] c[i], 1, false, 0) by { if i == 0 {} else {} }
}

proof fn example_cells()
    ensures
        spec_run_prog(spec_concat_chunks(copy_add()), binding().regions@, initial()).mem.len() == 16,
        spec_run_prog(copy_add()[1], binding().regions@, initial()).mem.len() == 16,
        spec_run_prog(spec_concat_chunks(copy_add()), binding().regions@, initial()).mem[3] == 2,
        spec_run_prog(copy_add()[1], binding().regions@, initial()).mem[3] == 0,
{
    let c = copy_add();
    let rs = binding().regions@;
    let s = initial();
    reveal_with_fuel(spec_concat_chunks, 3);
    assert(spec_concat_chunks(c) =~= c[0] + c[1]);
    let mid = spec_step_op(c[0][0], rs, s);
    assert(mid.mem[2] == 1);
    assert(spec_step_op(c[1][0], rs, mid).mem[3] == 2);
    assert(spec_step_op(c[1][0], rs, s).mem[3] == 0);
    reveal_with_fuel(spec_run_slice, 3);
}

// The former premise forces the same exit to report both 2 and 0.
pub proof fn lemma_f1e_unguarded_impossible(exit: Ring3ExitV1)
    ensures !(forall|steps: Seq<nat>| match #[trigger] spec_v1_x86_run_chunks(
        copy_add(), binding().regions@, false, 0, entry(), steps) {
        Some(x) => x.halted_ud2 ==> spec_exit_is_x86_result(exit, binding(), 1, x),
        None => true,
    }),
{
    hide(spec_run_prog);
    hide(spec_concat_chunks);
    hide(block_emit_v1::spec_emit_prog_v1);
    let b = binding();
    let c = copy_add();
    let rs = b.regions@;
    let x0 = entry();
    example_inputs();
    example_cells();
    let (full, counts) = lemma_halting_run(b, c, initial(), x0);
    super::f2::lemma_packed_layout_bridge(rs, 16, 1);
    let (last, sf) = block_emit_v1::lemma_emit_v1_exec_refines_ir_v1(
        c[1], rs, 1, false, 0, 1, initial(), x0);
    let skip = seq![0nat, sf];
    assert(spec_v1_x86_run_chunks(c.take(1).take(0), rs, false, 0, x0,
        skip.take(1).take(0)) == Some(x0));
    assert(spec_v1_x86_run_chunks(c.take(1), rs, false, 0, x0, skip.take(1)) == Some(x0));
    assert(!spec_prefixes_halted(c, rs, x0, skip));
    assert(spec_v1_x86_run_chunks(c, rs, false, 0, x0, skip) == Some(last));
    assert(super::f2::cell(b, full.mem, 0, 0) == 2);
    assert(super::f2::cell(b, last.mem, 0, 0) == 0);
    if let Ring3ExitV1::Clean { cols, .. } = exit {
        assert(spec_exit_is_x86_result(exit, b, 1, full) ==> cols@[0]@[0] == 2);
        assert(spec_exit_is_x86_result(exit, b, 1, last) ==> cols@[0]@[0] == 0);
    }
}

// No premises. Exhibit a real dispatch, prove agreement for every completed
// dispatch, then invoke F1e to obtain the masked payload from the clean exit.
pub proof fn lemma_f1e_multi_chunk_non_vacuous()
    ensures
        shape(binding(), 1), spec_f1e_inputs(binding(), copy_add(), initial(), entry()),
        spec_f1e_exit(binding(), 1, copy_add(), entry(), clean()),
        columns()@[0]@[0] == 2,
        spec_payload(binding(), 1,
            spec_run_prog(spec_concat_chunks(copy_add()), binding().regions@, initial())).0@[0]@[0] == 2,
{
    hide(spec_f1e_inputs);
    hide(spec_run_prog);
    hide(spec_concat_chunks);
    hide(spec_v1_x86_run_chunks);
    hide(spec_prefixes_halted);
    let b = binding();
    let c = copy_add();
    let x0 = entry();
    let rs = b.regions@;
    lemma_f1e_unguarded_impossible(clean());
    example_inputs();
    example_cells();
    let (xf, counts) = lemma_halting_run(b, c, initial(), x0);
    assert(super::f2::cell(b, xf.mem, 0, 0) == 2);
    assert(spec_exit_is_x86_result(clean(), b, 1, xf));
    assert forall|steps: Seq<nat>| match #[trigger] spec_v1_x86_run_chunks(c, rs, false, 0, x0, steps) {
        Some(x) => x.halted_ud2 && spec_prefixes_halted(c, rs, x0, steps)
            ==> spec_exit_is_x86_result(clean(), b, 1, x),
        None => true,
    } by {
        if let Some(x) = spec_v1_x86_run_chunks(c, rs, false, 0, x0, steps) {
            if x.halted_ud2 && spec_prefixes_halted(c, rs, x0, steps) {
                lemma_dispatch_unique(c, rs, false, 0, x0, counts, steps, xf, x);
            }
        }
    }
    assert(spec_f1e_exit(b, 1, c, x0, clean()));
    theorem_f1_clean_exit_refines_ir_v1(b, 1, c, initial(), x0, clean());
}
}
}

pub mod witness {
use vstd::prelude::{verus, int, Seq, View, SpecOrd, SpecSub, SpecBitAnd, SpecBitOr, SpecShl};
use beat_pub::{AttemptDescriptor, AttemptPageGrant, BeginOutcome, PublisherAuthority, PublishOutcome, SnapView};
use block_ir_v1::{OpV1, RegionDesc, BinOpV1, UnOpV1, V1State, exec_prog_v1, spec_run_prog};
use block_rewrite_v1::{RwContract, check_rewrite_v1, witness_copy_add};
use super::{AttemptBindingV1, Ring3ExitV1, f1::commit_attempt_v1, grant::build_attempt_regionlist};
use super::f2::{spec_payload, spec_obs_covers_declared};

verus! {
pub open spec fn missed_output(p: Seq<OpV1>, q: Seq<OpV1>, c: RwContract,
    b: AttemptBindingV1, s: V1State) -> bool {
    &&& block_rewrite_v1::spec_obs_equiv_v1(p, q, c)
    &&& block_rewrite_v1::input(c, s) && super::f2::shape(b, 1)
    &&& c.regions == b.regions && c.nrows == b.nrows && c.ro_input_mask == b.ro_input_mask
    &&& !b.has_scalar_export && c.obs_mask == 0 && b.out_regions@[0] == 2
    &&& !spec_obs_covers_declared(c, b, 1)
    &&& spec_payload(b, 1, spec_run_prog(p, b.regions@, s)).0@[0]@[0] == 2
    &&& spec_payload(b, 1, spec_run_prog(q, b.regions@, s)).0@[0]@[0] == 1
}

pub open spec fn actual_counterexample() -> bool {
    exists|p: Seq<OpV1>, q: Seq<OpV1>, c: RwContract, b: AttemptBindingV1, s: V1State|
        #[trigger] missed_output(p, q, c, b, s)
}

proof fn record_fold(p: Seq<OpV1>, q: Seq<OpV1>, c: RwContract, s: V1State)
    requires
        block_rewrite_v1::spec_obs_equiv_v1(p, q, c),
        c.nrows == 1, c.mem_len == 16, c.obs_mask == 0, s.mem.len() == 16, s.regs.len() == 32,
        spec_run_prog(p, c.regions@, s).mem.len() == 16, spec_run_prog(p, c.regions@, s).mem[2] == 2,
        spec_run_prog(q, c.regions@, s).mem.len() == 16, spec_run_prog(q, c.regions@, s).mem[2] == 1,
    ensures actual_counterexample(),
{
    hide(spec_run_prog);
    let b = AttemptBindingV1 { dom: 4, regions: c.regions, nrows: 1, ro_input_mask: c.ro_input_mask,
        out_regions: [2u8, 2, 2, 2, 2, 2, 2, 2], has_scalar_export: false, export_scalar_reg: 0 };
    super::f2::first_cell(b, spec_run_prog(p, c.regions@, s));
    super::f2::first_cell(b, spec_run_prog(q, c.regions@, s));
    reveal_with_fuel(super::f2::spec_declared_mask, 2);
    assert(((0u16 | (1u16 << 2u16)) & !0u16) == 4u16) by (bit_vector);
    assert(c.regions@[2].offset == 2 && c.regions@[2].len == 1);
    assert(block_rewrite_v1::input(c, s));
    assert(!spec_obs_covers_declared(c, b, 1));
    assert(super::f2::cell(b, spec_run_prog(p, c.regions@, s).mem, 0, 0) == 2);
    assert(super::f2::cell(b, spec_run_prog(q, c.regions@, s).mem, 0, 0) == 1);
    assert(missed_output(p, q, c, b, s));
}

// Expose only the interpreter facts needed by the counterexample.
fn run_to_cell_two(p: &[OpV1], regions: &[RegionDesc; 16], mem: [i64; 16], regs: [i64; 32])
    -> (out: Option<i64>)
    ensures match out {
        Some(v) => {
            let s = V1State { mem: mem@, regs: regs@, fuel_exhausted: false };
            let fin = spec_run_prog(p@, regions@, s);
            &&& fin.mem.len() == 16 && fin.mem[2] == v
        }
        None => true,
    },
{
    let mut x = mem;
    let mut r = regs;
    if exec_prog_v1(p, regions, &mut x, &mut r).ok { Some(x[2]) } else { None }
}

fn bad_fold() -> (ok: bool)
    ensures ok ==> actual_counterexample(),
{
    let mut regions = [RegionDesc { offset: 0, len: 1 }; 16];
    let mut i = 0usize;
    while i < 16
        invariant i <= 16,
        decreases 16 - i,
    {
        regions[i] = RegionDesc { offset: i, len: 1 };
        i += 1;
    }
    let mut c = RwContract { regions, mem_len: 16, nrows: 1, ro_input_mask: 1,
        obs_mask: 0, has_obs_reg: false, obs_reg: 0 };
    let p = [OpV1::MapUn { dst: 2, src: 0, op: UnOpV1::Copy },
        OpV1::MapBin { dst: 2, a: 2, b: 2, op: BinOpV1::Add }];
    let q = [OpV1::MapBin { dst: 2, a: 0, b: 2, op: BinOpV1::Add }];
    let emitted = match block_emit_v1::emit_v1_ring3(&p, 1, false, 0) {
        Ok(e) => e, Err(_) => return false,
    };
    // A standalone UD2 is valid code, but it is not this program.
    if !super::f1::recheck_sealed(emitted.as_bytes(), &emitted)
        || super::f1::recheck_sealed(&[0x0fu8, 0x0b], &emitted) { return false; }
    if check_rewrite_v1(&p, &q, &[], &c).is_err() { return false; }
    let ghost dropped = c;
    c.obs_mask = 4;
    if check_rewrite_v1(&p, &q, &[], &c).is_ok() { return false; }
    let mut x = [0i64; 16];
    x[0] = 1;
    let rx = [0i64; 32];
    let ghost s = V1State { mem: x@, regs: rx@, fuel_exhausted: false };
    if !matches!(run_to_cell_two(&p, &regions, x, rx), Some(2))
        || !matches!(run_to_cell_two(&q, &regions, x, rx), Some(1)) {
        return false;
    }
    proof { record_fold(p@, q@, dropped, s); }
    true
}

fn unchanged(a: &SnapView, b: &SnapView) -> bool {
    if a.slot != b.slot || a.version != b.version || a.cursor != b.cursor
        || a.beat_id != b.beat_id || a.program_ver != b.program_ver
        || a.ncols != b.ncols || a.nrows != b.nrows || a.scalar_export != b.scalar_export {
        return false;
    }
    let mut i = 0usize;
    while i < 64
        invariant i <= 64,
        decreases 64 - i,
    {
        if a.cols[i / 8][i % 8] != b.cols[i / 8][i % 8] { return false; }
        i += 1;
    }
    true
}

pub fn witness_f1_f2() -> (ok: bool)
    ensures ok ==> actual_counterexample(),
{
    if witness_copy_add().is_err() || !bad_fold() { return false; }
    let mut auth = match PublisherAuthority::new() { Ok(a) => a, Err(_) => return false };
    let mut p = match auth.create_publisher(0, [[0i64; 8]; 8], 1, 1, 0) {
        Ok(p) => p, Err(_) => return false,
    };
    if p.acquire_lock().is_err() { return false; }
    let mut desc = AttemptDescriptor {
        beat_id: 1, program_ver: 1, program_digest: [1u8; 32],
        base_version: 0, base_cursor: 0, target_cursor: 1, expected_nrows: 1,
        grant: AttemptPageGrant { dom_id: 4, ctx_pfn: 258, code_pfn: 256, stack_pfn: 257,
            scalar_out_pfn: 259, ro_in_pfns: [260u64; 8], ro_in_count: 1,
            rw_out_pfns: [261u64; 12], rw_out_count: 1, declared_out_count: 1 },
    };
    let mut cap = match p.begin_attempt(&desc) {
        Ok(BeginOutcome::Started { cap, .. }) => cap, _ => return false,
    };
    if build_attempt_regionlist(&cap).is_none() || cap.start_dispatch().is_err() { return false; }
    // Reject a malformed clean exit before revocation. The same linear cap
    // must still work for the correctly shaped candidate.
    let wrong = Ring3ExitV1::Clean { cols: [[0i64; 8]; 8], nrows: 0, ncols: 1, scalar: 0 };
    assert(super::f1::same_attempt(p, cap));
    let cap = match commit_attempt_v1(&mut p, cap, wrong) {
        Err((Some(c), beat_pub::PubErr::InvalidShape)) => c,
        _ => return false,
    };
    let clean = Ring3ExitV1::Clean { cols: [[42i64; 8]; 8], nrows: 1, ncols: 1, scalar: 23 };
    assert(super::f1::ready(p, cap, clean));
    if !matches!(commit_attempt_v1(&mut p, cap, clean),
        Ok(PublishOutcome::Published { version: 1, cursor: 1, .. })) { return false; }
    let base = match p.read_active() { Ok(v) => v, _ => return false };
    if base.version != 1 || base.cursor != 1 || base.cols[0][0] != 42 || base.scalar_export != 23
        || base.cols[0][1] != 0 || base.cols[1][0] != 0 { return false; }
    desc.beat_id = 2;
    desc.base_version = 1;
    desc.base_cursor = 1;
    desc.target_cursor = 2;
    let mut retry = match p.begin_attempt(&desc) {
        Ok(BeginOutcome::Started { cap, .. }) => cap, _ => return false,
    };
    if retry.start_dispatch().is_err() { return false; }
    assert(super::f1::ready(p, retry, Ring3ExitV1::Interrupted));
    if !matches!(commit_attempt_v1(&mut p, retry, Ring3ExitV1::Interrupted),
        Ok(PublishOutcome::WithheldInterrupted)) { return false; }
    let after = match p.read_active() { Ok(v) => v, _ => return false };
    unchanged(&base, &after) && !p.has_active_attempt() && p.release_lock().is_ok()
}
}
}
