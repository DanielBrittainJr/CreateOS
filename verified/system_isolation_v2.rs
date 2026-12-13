//! Stage 10A. Theorems concern the IR, page model and modeled x86 runs.
//! Physical mapping, actual execution, lease expiry and page erasure remain HAL duties.
#![no_std]
extern crate cap_pt;
extern crate sha256;
extern crate validator;
extern crate beat_pub;
extern crate block_ir_v1;
extern crate block_emit_v1;
extern crate block_rewrite_v1;
extern crate beat_pub_v2;
extern crate system_isolation_v1;
extern crate block_rewrite_v2;
use vstd::prelude::*;
use block_ir_v1::RegionDesc;

verus! {
pub const DOM_V1_RO_OWNER: u16 = cap_pt::MAX_DOMAINS;
pub const MAX_V1L_USER_REGIONS: usize = 20;

pub struct AttemptBindingV1L {
    pub dom: u16,
    // Each descriptor carries its own arena offset and capacity. nrows
    // is only the legacy loop count for the locked uniform emitter.
    pub regions: [RegionDesc; 16],
    pub nrows: usize,
    pub ro_input_mask: u16,
    pub rw_mask: u16,
    pub out_regions: [u8; 8],
    pub ncols: usize,
    pub has_scalar_export: bool,
    pub export_scalar_reg: u8,
}
}
const _: () = assert!(core::mem::size_of::<AttemptBindingV1L>() < 1024);

pub mod grant {
use vstd::prelude::*;
use beat_pub_v2::*;
use cap_pt::{FrameType, RegionList, allowed_rights_spec, unmapped_rights};
use super::DOM_V1_RO_OWNER;

verus! {
pub open spec fn ro_v2(g: AttemptPageGrantV2, p: u64) -> bool {
    p == g.ctx_pfn || contains_page(g.ro_in@,g.ro_in_count as int,p)
}

pub open spec fn rw_v2(g: AttemptPageGrantV2, p: u64) -> bool {
    p == g.stack_pfn || p == g.scalar_out_pfn || contains_page(g.rw_out@,g.rw_out_count as int,p)
}

pub open spec fn granted_v2(g: AttemptPageGrantV2, p: u64) -> bool {
    inside(interval(g,0),p) || ro_v2(g, p) || rw_v2(g, p)
}

pub open spec fn spec_grant_v2_ft(g: AttemptPageGrantV2, p: u64) -> FrameType {
    let dom = g.dom_id;
    let readers_mask = 1u64 << (dom as u64);
    if inside(interval(g,0),p) { FrameType::UserCode { dom } }
    else if ro_v2(g, p) { FrameType::Column { owner: DOM_V1_RO_OWNER, readers_mask } }
    else if p == g.stack_pfn { FrameType::UserStack { dom } }
    else if rw_v2(g, p) { FrameType::Column { owner: dom, readers_mask } }
    else { FrameType::Unused }
}

// Permit supervisor-only KPTI entries outside the exact user grant.
#[verifier::opaque]
pub open spec fn spec_rl_matches_grant_v2(rl: &RegionList, g: AttemptPageGrantV2) -> bool {
    forall|p: u64| {
        let ft = #[trigger] rl.ft_at(p);
        let rights = allowed_rights_spec(cap_pt::View::Domain { dom: g.dom_id }, ft);
        &&& (rights.present && rights.user ==> granted_v2(g, p))
        &&& (granted_v2(g, p) ==> ft == spec_grant_v2_ft(g, p))
    }
}

pub proof fn lemma_grant_v2_ft_rights(tracked cap: &AttemptCapV2, p: u64)
    ensures ({
        let g = cap.spec_grant();
        let r = allowed_rights_spec(cap_pt::View::Domain { dom: g.dom_id }, spec_grant_v2_ft(g, p));
        &&& r == cap.spec_planned_ring3_rights(p)
        &&& r.present == granted_v2(g, p)
        &&& (!granted_v2(g, p) ==> r == unmapped_rights())
    }),
{
    lemma_cap_v2_valid(cap);
    let d = cap.spec_grant().dom_id as u64;
    assert(d < 64 ==> (((1u64 << d) >> d) & 1u64) == 1u64) by (bit_vector);
}

proof fn source(g: AttemptPageGrantV2, p: u64) -> (i: int)
    requires granted_v2(g,p),
    ensures 0 <= i < total(g), inside(interval(g,i),p),
{
    if inside(interval(g,0),p) { 0 } else if p == g.ctx_pfn { 1 }
    else if p == g.stack_pfn { 2 } else if p == g.scalar_out_pfn { 3 }
    else if contains_page(g.ro_in@,g.ro_in_count as int,p) {
        let k = choose|k: int| 0 <= k < g.ro_in_count && inside(g.ro_in@[k],p);
        4+k
    } else {
        let k = choose|k: int| 0 <= k < g.rw_out_count && inside(g.rw_out@[k],p);
        4+g.ro_in_count+k
    }
}

proof fn exclusive(g: AttemptPageGrantV2, i: int, j: int, p: u64)
    requires spec_ranges_disjoint(g), 0 <= i < total(g), 0 <= j < total(g),
        inside(interval(g,i),p), inside(interval(g,j),p),
    ensures i == j,
{
    if i < j { assert(apart(interval(g,i),interval(g,j))); }
    if j < i { assert(apart(interval(g,j),interval(g,i))); }
}

pub proof fn ro_not_code(g: AttemptPageGrantV2, p: u64)
    requires spec_ranges_disjoint(g), ro_v2(g,p),
    ensures !inside(interval(g,0),p),
{
    if inside(interval(g,0),p) {
        if p == g.ctx_pfn { exclusive(g,0,1,p); }
        else {
            let k = choose|k: int| 0 <= k < g.ro_in_count && inside(g.ro_in@[k],p);
            exclusive(g,0,4+k,p);
        }
    }
}

pub open spec fn kind(g: AttemptPageGrantV2, i: int) -> FrameType {
    let dom = g.dom_id;
    let readers_mask = 1u64 << (dom as u64);
    if i == 0 { FrameType::UserCode { dom } }
    else if i == 1 || 4 <= i < 4+g.ro_in_count { FrameType::Column { owner: DOM_V1_RO_OWNER, readers_mask } }
    else if i == 2 { FrameType::UserStack { dom } }
    else { FrameType::Column { owner: dom, readers_mask } }
}

proof fn homogeneous(g: AttemptPageGrantV2, i: int, p: u64)
    requires spec_ranges_disjoint(g), 0 <= i < total(g), inside(interval(g,i),p),
    ensures granted_v2(g,p), spec_grant_v2_ft(g,p) == kind(g,i),
{
    if inside(interval(g,0),p) { exclusive(g,i,0,p); }
    if p == g.ctx_pfn { exclusive(g,i,1,p); }
    if p == g.stack_pfn { exclusive(g,i,2,p); }
    if 4 <= i < 4+g.ro_in_count { assert(inside(g.ro_in@[i-4],p)); }
    if i >= 4+g.ro_in_count { assert(inside(g.rw_out@[i-4-g.ro_in_count],p)); }
    if contains_page(g.ro_in@,g.ro_in_count as int,p) {
        let k = choose|k: int| 0 <= k < g.ro_in_count && inside(g.ro_in@[k],p);
        exclusive(g,i,4+k,p);
    }
}

fn next_interval(g: &AttemptPageGrantV2, lo: u64) -> (best: usize)
    requires counts(*g), bounded(*g),
    ensures best <= total(*g),
        best < total(*g) ==> lo <= interval(*g,best as int).base_pfn,
        forall|j: int| 0 <= j < total(*g) && lo <= (#[trigger] interval(*g,j)).base_pfn ==>
            best < total(*g) && interval(*g,best as int).base_pfn <= interval(*g,j).base_pfn,
{
    let n = 4 + g.ro_in_count + g.rw_out_count;
    let mut best = n;
    let mut min = u64::MAX;
    let mut i = 0usize;
    while i < n
        invariant counts(*g), bounded(*g), i <= n == total(*g), best <= n,
            best == n ==> min == u64::MAX,
            best < n ==> lo <= min == interval(*g,best as int).base_pfn,
            forall|j: int| 0 <= j < i && lo <= (#[trigger] interval(*g,j)).base_pfn ==>
                best < n && min <= interval(*g,j).base_pfn,
        decreases n-i,
    {
        let a = range_at(g,i).unwrap();
        if lo <= a.base_pfn && a.base_pfn < min { best = i; min = a.base_pfn; }
        i += 1;
    }
    best
}

spec fn pending(g: AttemptPageGrantV2, n: int, lo: u64) -> int
    decreases n,
{
    if n <= 0 { 0 } else { pending(g,n-1,lo) + if lo <= interval(g,n-1).base_pfn { 1int } else { 0int } }
}

proof fn progress(g: AttemptPageGrantV2, n: int, lo: u64, hi: u64, i: int)
    requires n >= 0, lo <= hi,
    ensures 0 <= pending(g,n,hi) <= pending(g,n,lo) <= n,
        0 <= i < n && lo <= interval(g,i).base_pfn < hi ==> pending(g,n,hi) < pending(g,n,lo),
    decreases n,
{
    if n > 0 { progress(g,n-1,lo,hi,i); }
}

// The HAL appends seven supervisor entries and one PT interval in its merged list.
pub fn build_attempt_regionlist_v2(cap: &AttemptCapV2) -> (res: Option<RegionList>)
    ensures res.is_some(), spec_rl_matches_grant_v2(&res->Some_0,cap.spec_grant()),
        res->Some_0.len_spec() <= total(cap.spec_grant()) <= 20,
        res->Some_0.len_spec() + 7 + 1 <= 28 <= cap_pt::MAX_REGIONS,
{
    let g = cap.grant();
    proof { lemma_cap_v2_valid(cap); progress(*g,total(*g),0,0,0); }
    let mut rl = RegionList::new();
    let mut lo = 0u64;
    let n = 4 + g.ro_in_count + g.rw_out_count;
    loop
        invariant rl.max_end_spec() == lo, *g == cap.spec_grant(), n == total(*g),
            spec_grant_v2_valid(cap.spec_geom(),cap.spec_desc()),
            0 <= pending(*g,total(*g),lo), rl.len_spec()+pending(*g,total(*g),lo) <= total(*g),
            forall|j: int| 0 <= j < total(*g) && (#[trigger] interval(*g,j)).base_pfn < lo ==>
                interval(*g,j).base_pfn + interval(*g,j).page_count <= lo,
            forall|p: u64| #[trigger] rl.ft_at(p) ==
                if p < lo { spec_grant_v2_ft(*g,p) } else { FrameType::Unused },
        decreases pending(*g,total(*g),lo),
    {
        let i = next_interval(g,lo);
        if i == n {
            proof {
                reveal(spec_rl_matches_grant_v2);
                assert forall|p: u64| #[trigger] rl.ft_at(p) == spec_grant_v2_ft(*g,p) by {
                    if granted_v2(*g,p) { let j = source(*g,p); assert(interval(*g,j).base_pfn < lo); }
                }
            }
            return Some(rl);
        }
        let a = range_at(g,i).unwrap();
        assert(shaped(cap.spec_geom(),a,i as int));
        let hi = a.base_pfn + a.page_count as u64;
        proof { progress(*g,total(*g),lo,hi,i as int); }
        let dom = g.dom_id;
        let readers_mask = 1u64 << (dom as u64);
        let ft = if i == 0 { FrameType::UserCode { dom } }
            else if i == 1 || (4 <= i && i < 4+g.ro_in_count) {
                FrameType::Column { owner: DOM_V1_RO_OWNER, readers_mask }
            } else if i == 2 { FrameType::UserStack { dom } }
            else { FrameType::Column { owner: dom, readers_mask } };
        assert(ft == kind(*g,i as int));
        if !rl.add_region(a.base_pfn,hi,ft) { return None; }
        assert forall|j: int| 0 <= j < total(*g) && (#[trigger] interval(*g,j)).base_pfn < hi implies
            interval(*g,j).base_pfn + interval(*g,j).page_count <= hi by {
            let b = interval(*g,j);
            if j < i { assert(apart(b,a)); } else if j > i { assert(apart(a,b)); }
        }
        assert forall|p: u64| #[trigger] rl.ft_at(p) ==
            (if p < hi { spec_grant_v2_ft(*g,p) } else { FrameType::Unused }) by {
            if inside(a,p) { homogeneous(*g,i as int,p); }
            else if lo <= p < a.base_pfn && granted_v2(*g,p) {
                let j = source(*g,p);
                assert(interval(*g,j).base_pfn < lo);
            }
        }
        lo = hi;
    }
}
}
}

// Keep these executable bodies available for cross-crate code generation.
// The kernel needs no host witness or compiler routines from this crate.
// The hardware layout is supplied by the HAL. The frame classifier below
// borrows the grant directly. Only the boot witness materializes a list.
pub mod v1l_audit {
use vstd::prelude::*;
use beat_pub_v2::{AttemptPageGrantV2, PageRange, counts, interval, total, range_at, inside};
use cap_pt::{FrameType, RegionList, allowed_rights_spec, canonical_pte_spec};
use cap_pt::{allowed_rights, encode_canonical_pte, audit_pte_for_view};

verus! {
#[inline]
pub fn audit_pte_ft(view: cap_pt::View, ft: FrameType, pfn: u64, pte: u64) -> (ok: bool)
    ensures
        ok <==> (pte == canonical_pte_spec(pfn, allowed_rights_spec(view, ft))),
        ok ==> !(allowed_rights_spec(view, ft).writable
                 && allowed_rights_spec(view, ft).executable),
{
    let rights = allowed_rights(view, ft);
    let expected = encode_canonical_pte(pfn, rights);
    pte == expected
}

// Verify the two actual executable calls against one another. No premise
// about the PTE (including present, reserved, A, D or XD bits) is needed.
#[inline]
pub fn audit_pte_agreement(rl: &RegionList, view: cap_pt::View, ft: FrameType,
                           pfn: u64, pte: u64) -> (same: bool)
    ensures
        same <==> ((pte == canonical_pte_spec(pfn, allowed_rights_spec(view, ft)))
            == (pte == canonical_pte_spec(pfn, allowed_rights_spec(view, rl.ft_at(pfn))))),
        rl.ft_at(pfn) == ft ==> same,
{
    audit_pte_ft(view, ft, pfn, pte) == audit_pte_for_view(rl, view, pfn, pte)
}

pub struct StaticFrames {
    // Text, GDT, IDT, entry stack, three IST stacks. All addresses are PFNs.
    pub kpti: [u64; 7],
    pub tables: u64,
}

pub open spec fn slots(g: Option<&AttemptPageGrantV2>) -> int {
    match g {
        None => 8,
        Some(a) => if counts(*a) && a.dom_id == beat_pub_v2::DOM_V1L { 8 + total(*a) } else { 0 },
    }
}

#[inline]
fn slot_count(g: Option<&AttemptPageGrantV2>) -> (n: usize)
    ensures n == slots(g), n <= 28,
{
    match g {
        None => 8,
        Some(a) => {
            if a.dom_id != beat_pub_v2::DOM_V1L || a.ro_in_count > 8 || a.rw_out_count > 12
                || a.ro_in_count + a.rw_out_count > 16
                || a.declared_out_count > 8 || a.declared_out_count > a.rw_out_count
                || a.expected_nrows > 4096 { return 0; }
            12 + a.ro_in_count + a.rw_out_count
        },
    }
}

pub open spec fn span(s: &StaticFrames, g: Option<&AttemptPageGrantV2>, i: int)
    -> (PageRange, FrameType)
{
    if i < 7 {
        (PageRange { base_pfn: s.kpti@[i], page_count: 1 },
         if i == 0 { FrameType::KptiText } else if i < 3 { FrameType::KptiRo }
         else { FrameType::KptiRw })
    } else if i == 7 {
        (PageRange { base_pfn: s.tables, page_count: 11 }, FrameType::PageTable)
    } else {
        let a = *(g->Some_0);
        (interval(a,i-8), super::grant::kind(a,i-8))
    }
}

#[inline]
fn slot(s: &StaticFrames, g: Option<&AttemptPageGrantV2>, i: usize)
    -> (result: (PageRange, FrameType))
    requires i < slots(g),
    ensures result == span(s,g,i as int),
{
    if i < 7 {
        (PageRange { base_pfn: s.kpti[i], page_count: 1 },
         if i == 0 { FrameType::KptiText } else if i < 3 { FrameType::KptiRo }
         else { FrameType::KptiRw })
    } else if i == 7 {
        (PageRange { base_pfn: s.tables, page_count: 11 }, FrameType::PageTable)
    } else {
        let a = g.unwrap();
        let j = i - 8;
        let dom = a.dom_id;
        let readers_mask = 1u64 << (dom as u64);
        let ft = if j == 0 { FrameType::UserCode { dom } }
            else if j == 1 || (4 <= j && j < 4 + a.ro_in_count) {
                FrameType::Column { owner: cap_pt::MAX_DOMAINS, readers_mask }
            } else if j == 2 { FrameType::UserStack { dom } }
            else { FrameType::Column { owner: dom, readers_mask } };
        (range_at(a,j).unwrap(), ft)
    }
}

// One more insertion changes precisely the PFNs inside its half-open range.
// Descending lookup needs no sorted copy. Disjointness is checked separately.
pub open spec fn prefix(s: &StaticFrames, g: Option<&AttemptPageGrantV2>, n: int, p: u64)
    -> FrameType
    decreases n,
{
    if n <= 0 { FrameType::Unused }
    else {
        let (r, ft) = span(s,g,n-1);
        if inside(r,p) { ft } else { prefix(s,g,n-1,p) }
    }
}

pub open spec fn spec_v1l_ft(s: &StaticFrames, g: Option<&AttemptPageGrantV2>, p: u64)
    -> FrameType
{
    prefix(s,g,slots(g),p)
}

#[inline]
pub fn lookup_v1l_ft(s: &StaticFrames, g: Option<&AttemptPageGrantV2>, p: u64) -> (ft: FrameType)
    ensures ft == spec_v1l_ft(s,g,p),
{
    let mut n = slot_count(g);
    while n > 0
        invariant n <= slots(g), prefix(s,g,n as int,p) == spec_v1l_ft(s,g,p),
        decreases n,
    {
        n -= 1;
        let (r, ft) = slot(s,g,n);
        if p >= r.base_pfn && p - r.base_pfn < r.page_count as u64 { return ft; }
    }
    FrameType::Unused
}

// The maximal boot layout also reserves every spare pool page as Unused.
// It still participates in overlap rejection, even though it has no rights.
#[inline]
pub fn build_v1l_regions(rl: &mut RegionList, s: &StaticFrames,
                          g: Option<&AttemptPageGrantV2>, spare: PageRange) -> (ok: bool)
    ensures ok ==> forall|p: u64| #[trigger] final(rl).ft_at(p) == spec_v1l_ft(s,g,p),
{
    *rl = RegionList::new();
    let count = slot_count(g);
    if count == 0 { return false; }
    if spare.page_count != 0 {
        let Some(end) = spare.base_pfn.checked_add(spare.page_count as u64) else { return false; };
        if !rl.add_region(spare.base_pfn,end,FrameType::Unused) { return false; }
    }
    let mut i = 0usize;
    while i < count
        invariant i <= count == slots(g),
            forall|p: u64| #[trigger] rl.ft_at(p) == prefix(s,g,i as int,p),
        decreases count-i,
    {
        let (r, ft) = slot(s,g,i);
        let Some(end) = r.base_pfn.checked_add(r.page_count as u64) else { return false; };
        if !rl.add_region(r.base_pfn,end,ft) { return false; }
        assert forall|p: u64| #[trigger] rl.ft_at(p) == prefix(s,g,i+1,p) by {
            if inside(r,p) { assert(rl.ft_at(p) == ft); }
        }
        i += 1;
    }
    true
}
}
}

pub mod bridge {
use vstd::prelude::*;
use beat_pub_v2::*;
use super::AttemptBindingV1L;
use block_ir_v1::{OpV1, spec_op_reads_mask, spec_op_writes_mask};
use block_emit_v1::{V1X86State, Val64, spec_v1_x86_step};

verus! {
pub open spec fn arena(b: AttemptBindingV1L) -> bool {
    &&& b.dom == DOM_V1L && b.ncols <= 8 && b.nrows <= 4096
    &&& b.ro_input_mask & b.rw_mask == 0
    &&& forall|r: int| 0 <= r < 16 ==> #[trigger] b.regions@[r].len <= 4096
    &&& forall|i: int| 0 <= i < b.ncols ==> #[trigger] b.out_regions@[i] < 16
}

pub open spec fn shape_v1l(b: AttemptBindingV1L, p: Seq<OpV1>) -> bool {
    &&& arena(b)
    &&& forall|i: int| 0 <= i < p.len() ==> {
        let op = #[trigger] p[i];
        &&& (spec_op_reads_mask(op) & !(b.ro_input_mask | b.rw_mask)) == 0
        &&& (spec_op_writes_mask(op) & !b.rw_mask) == 0
    }
}

// The IR arena may include unmapped regions. Only mapped regions have
// entries in the HAL context. Output columns are the declared RW prefix.
pub open spec fn binds(b: AttemptBindingV1L, d: AttemptDescriptorV2) -> bool {
    &&& arena(b) && b.dom == d.grant.dom_id && b.nrows == d.grant.expected_nrows
    &&& b.ro_input_mask == d.ro_mask && b.rw_mask == d.rw_mask
    &&& b.ncols == d.grant.declared_out_count && lengths(d)
    &&& forall|r: int| 0 <= r < 16 && (marked(d.ro_mask,r) || marked(d.rw_mask,r)) ==>
        #[trigger] b.regions@[r].len == d.grant.region_lens@[r]
    &&& forall|j: int| 0 <= j < b.ncols ==> {
        let r = #[trigger] b.out_regions@[j] as int;
        &&& marked(d.rw_mask,r) && !marked(d.ro_mask,r) && rank(d.rw_mask,r) == j
    }
}

pub open spec fn pt_slot(r: int, i: int) -> int { 8 + 9*r + i/512 }
pub open spec fn row_pfn(rg: PageRange, i: int) -> int { rg.base_pfn + i/512 }
pub open spec fn row_byte(i: int) -> int { 8*(i%512) }
pub open spec fn mapped_slot(rg: PageRange, r: int, slot: int) -> bool {
    8+9*r <= slot < 8+9*r+rg.page_count
}

pub proof fn lemma_row_page_bridge(rg: PageRange, r: int, n: int, i: int)
    requires 0 <= r < 16, 0 <= i < n <= rg.page_count*512, rg.page_count <= 8, in_bounds(rg),
    ensures
        rg.base_pfn <= row_pfn(rg,i) < rg.base_pfn + rg.page_count <= cap_pt::MAX_PFN_39,
        0 <= row_byte(i) <= 4088, 8*(r*n+i - r*n) == 4096*(row_pfn(rg,i)-rg.base_pfn)+row_byte(i),
        mapped_slot(rg,r,pt_slot(r,i)), 8 <= pt_slot(r,i) < 152,
        !mapped_slot(rg,r,8+9*r+8),
{}

pub proof fn lemma_guard(rg: PageRange, r: int, i: int)
    requires 0 <= r < 16, rg.page_count <= 8, rg.page_count*512 <= i < 9*512,
    ensures !mapped_slot(rg,r,pt_slot(r,i)), pt_slot(r,i) < 8+9*(r+1),
{}

// A physical observation is a PFN and an aligned byte offset in that page.
pub type Pages = spec_fn(int,int) -> i64;
pub open spec fn row(pages: Pages, a: PageRange, i: int) -> i64 {
    pages(row_pfn(a,i),row_byte(i))
}

pub open spec fn projection(pages: Pages, a: PageRange, n: nat) -> Seq<i64> {
    Seq::new(n,|i: int| row(pages,a,i))
}

// The modeled uniform loop observes exactly [0,n). Values after n may
// differ arbitrarily. Physical tail erasure remains a separate parity check.
pub proof fn lemma_tail_projection(a: PageRange, n: nat, x: Pages, y: Pages)
    requires n <= a.page_count*512,
        forall|i: int| 0 <= i < n ==> #[trigger] row(x,a,i) == row(y,a,i),
    ensures projection(x,a,n) == projection(y,a,n),
        forall|i: int,k: int| 0 <= i < n <= k < a.page_count*512 ==>
            (row_pfn(a,i),row_byte(i)) != (row_pfn(a,k),row_byte(k)),
{
    assert(projection(x,a,n) =~= projection(y,a,n));
}

// Exhaust the row addressing forms in block_emit_v1::spec_v1_x86_step.
// These are the R8-indexed stores, loads, reduce-add and binary operations.
pub open spec fn row_instruction(code: Seq<u8>, ip: int) -> bool {
    let op = code[ip+1];
    let m = code[ip+2];
    let sib = code[ip+3];
    &&& 0 <= ip && ip+4 <= code.len()
    &&& (code[ip] == 0x4f && op == 0x8b && (m == 0x1c || m == 0x14) && sib == 0xc2)
        || (code[ip] == 0x4b && (
            (m == 4 && ((op == 0x89 && sib == 0xc1)
              || ((op == 0x8b || op == 3) && sib == 0xc2)
              || ((op == 0x8b || op == 3 || op == 0x2b || op == 0x23 || op == 0x0b
                    || op == 0x33 || op == 0x3b) && sib == 0xc3)))
            || (ip+5 <= code.len() && op == 0x0f && m == 0xaf && sib == 4 && code[ip+4] == 0xc3)))
}

pub proof fn lemma_tail_unobservable(b: AttemptBindingV1L, code: Seq<u8>, x: block_emit_v1::V1X86State,
    a: PageRange, left: Pages, right: Pages)
    requires arena(b), block_rewrite_v1::spec_uniform_regions_wf(b.regions@,16*b.nrows,b.nrows),
        row_instruction(code,x.ip),
        block_emit_v1::spec_v1_x86_step(code,b.regions@,x).is_some(),
        b.nrows <= a.page_count*512,
        forall|i: int| 0 <= i < b.nrows ==> #[trigger] row(left,a,i) == row(right,a,i),
    ensures x.r8 < b.nrows,
        row(left,a,x.r8 as int) == row(right,a,x.r8 as int),
        projection(left,a,b.nrows as nat) == projection(right,a,b.nrows as nat),
{
    lemma_tail_projection(a,b.nrows as nat,left,right);
    assert forall|r: int| 0 <= r < 16 implies #[trigger] b.regions@[r].len == b.nrows by {
        assert(b.regions@[r].offset == r*b.nrows);
    }
    reveal(block_emit_v1::spec_v1_x86_step);
}

// An observation of the model excludes all bytes outside logical regions.
// The two memories need not agree in *any* of the tails, even on empty tables.
pub open spec fn same_rows(b: AttemptBindingV1L, x: Seq<i64>, y: Seq<i64>) -> bool {
    &&& x.len() == y.len()
    &&& forall|r: int,i: int| 0 <= r < 16 && 0 <= i < b.regions@[r].len ==>
        #[trigger] x[b.regions@[r].offset + i] == y[b.regions@[r].offset + i]
}

pub open spec fn same_observation(b: AttemptBindingV1L, x: V1X86State, y: V1X86State) -> bool {
    &&& (V1X86State { mem: y.mem, ..x }) == y
    &&& same_rows(b,x.mem,y.mem)
}

// N5. Model agreement for every instruction including rejected steps.
// Split only by the first byte to keep solver cases small. The complementary
// cases also have to prove the property, so this is not an opcode whitelist.
pub open spec fn step_agrees(b: AttemptBindingV1L, code: Seq<u8>, x: V1X86State, y: V1X86State) -> bool {
    let a = spec_v1_x86_step(code,b.regions@,x);
    let c = spec_v1_x86_step(code,b.regions@,y);
    &&& a.is_some() == c.is_some()
    &&& a.is_some() ==> same_observation(b,a.unwrap(),c.unwrap())
}

proof fn indexed_step(b: AttemptBindingV1L, code: Seq<u8>, x: V1X86State, y: V1X86State)
    requires block_ir_v1::spec_regions_wf(b.regions@,x.mem.len() as int), same_observation(b,x,y),
        0 <= x.ip < code.len(), code[x.ip] == 0x4b || code[x.ip] == 0x4f,
    ensures step_agrees(b,code,x,y),
{
    let rs = b.regions@;
    if x.r9 is RegionPtr && x.rax is Int {
        let r = x.r9->RegionPtr_0 as int;
        if r < 16 && x.r8 < rs[r].len {
            let k = rs[r].offset + x.r8;
            let v = x.rax->Int_0;
            assert(same_rows(b,x.mem.update(k,v), y.mem.update(k,v)));
        }
    }
    if x.r10 is RegionPtr {
        let r = x.r10->RegionPtr_0 as int;
        assert(r < 16 && x.r8 < rs[r].len ==> x.mem[rs[r].offset+x.r8] == y.mem[rs[r].offset+x.r8]);
    }
    if x.r11 is RegionPtr {
        let r = x.r11->RegionPtr_0 as int;
        assert(r < 16 && x.r8 < rs[r].len ==> x.mem[rs[r].offset+x.r8] == y.mem[rs[r].offset+x.r8]);
    }
    reveal(spec_v1_x86_step);
}

proof fn prefix48_step(b: AttemptBindingV1L, code: Seq<u8>, x: V1X86State, y: V1X86State)
    requires same_observation(b,x,y), 0 <= x.ip < code.len(), code[x.ip] == 0x48,
    ensures step_agrees(b,code,x,y),
{
    reveal(spec_v1_x86_step);
}

proof fn prefix49_step(b: AttemptBindingV1L, code: Seq<u8>, x: V1X86State, y: V1X86State)
    requires same_observation(b,x,y), 0 <= x.ip < code.len(), code[x.ip] == 0x49,
    ensures step_agrees(b,code,x,y),
{
    reveal(spec_v1_x86_step);
}

pub proof fn lemma_tail_unobservable_v2(b: AttemptBindingV1L, code: Seq<u8>,
    x: V1X86State, y: V1X86State)
    requires arena(b), block_ir_v1::spec_regions_wf(b.regions@,x.mem.len() as int), same_observation(b,x,y),
    ensures step_agrees(b,code,x,y),
{
    if 0 <= x.ip < code.len() && (code[x.ip] == 0x4b || code[x.ip] == 0x4f) {
        indexed_step(b,code,x,y);
    } else if 0 <= x.ip < code.len() && code[x.ip] == 0x48 {
        prefix48_step(b,code,x,y);
    } else if 0 <= x.ip < code.len() && code[x.ip] == 0x49 {
        prefix49_step(b,code,x,y);
    } else {
        reveal(spec_v1_x86_step);
    }
}

pub open spec fn represents(b: AttemptBindingV1L, d: AttemptDescriptorV2, pages: Pages, mem: Seq<i64>) -> bool {
    &&& block_ir_v1::spec_regions_wf(b.regions@,mem.len() as int)
    &&& forall|r: int,i: int| 0 <= r < 16 && (marked(d.ro_mask,r) || marked(d.rw_mask,r))
        && 0 <= i < d.grant.region_lens@[r] ==>
            #[trigger] row(pages,mapped_range(d,r),i) == mem[b.regions@[r].offset+i]
}

pub proof fn lemma_bridge_non_vacuous()
    ensures ({
        let a = PageRange { base_pfn: 0x1004, page_count: 2 };
        let b = PageRange { base_pfn: 0x1004, page_count: 8 };
        &&& row_pfn(a,512) == 0x1005 && row_byte(512) == 0 && mapped_slot(a,0,pt_slot(0,512))
        &&& row_pfn(b,4095) == 0x100b && row_byte(4095) == 4088 && mapped_slot(b,15,pt_slot(15,4095))
        &&& !mapped_slot(b,15,pt_slot(15,4096))
    }),
{
    let a = PageRange { base_pfn: 0x1004, page_count: 2 };
    let b = PageRange { base_pfn: 0x1004, page_count: 8 };
    lemma_row_page_bridge(a,0,513,512);
    lemma_row_page_bridge(b,15,4096,4095);
    lemma_guard(b,15,4096);
}
}
}

pub mod f2 {
use vstd::prelude::*;
use super::{AttemptBindingV1L,bridge::*};
use beat_pub_v2::{PublisherV2, AttemptReceiptV2, spec_published, mapped_range, len_ok,
    in_bounds, interval, shaped, spec_grant_v2_valid};
use block_ir_v1::{OpV1, RegionDesc, V1State, spec_region_bit, spec_region_seq, spec_run_prog};
use block_rewrite_v1::{RwContract, input, marked};
use block_rewrite_v2::{masks_of, spec_decided_v2};
use vstd::arithmetic::mul::{lemma_mul_inequality, lemma_mul_is_distributive_add_other_way};

verus! {
pub open spec fn spec_declared_mask(b: AttemptBindingV1L, ncols: usize) -> u16
    decreases ncols,
{
    if ncols == 0 || ncols > 8 { 0u16 }
    else {
        spec_declared_mask(b, (ncols - 1) as usize)
            | spec_region_bit(b.out_regions@[ncols - 1])
    }
}

pub open spec fn spec_obs_covers_declared_v1l(c: RwContract, b: AttemptBindingV1L, ncols: usize) -> bool {
    &&& b.nrows <= 4096 && ncols == b.ncols
    &&& (spec_declared_mask(b, ncols) & !c.obs_mask) == 0u16
    &&& (b.has_scalar_export ==> c.has_obs_reg && c.obs_reg == b.export_scalar_reg)
    &&& c.regions == b.regions && c.nrows == b.nrows && c.ro_input_mask == b.ro_input_mask
}
proof fn end_le(i: int, j: int, n: int)
    requires 0 <= i < j, 0 <= n,
    ensures i * n + n <= j * n,
{
    lemma_mul_is_distributive_add_other_way(n, i, 1);
    lemma_mul_inequality(i + 1, j, n);
}

pub proof fn lemma_packed_layout_bridge(rs: Seq<RegionDesc>, m: int, n: usize)
    requires block_rewrite_v1::spec_uniform_regions_wf(rs, m, n), n <= 4096,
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

proof fn mask_member(b: AttemptBindingV1L, n: usize, i: int, mask: u16)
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

pub open spec fn spec_payload_v1l(b: AttemptBindingV1L, mem: Seq<i64>) -> Seq<Seq<i64>> {
    Seq::new(b.ncols as nat, |i: int| spec_region_seq(b.regions@,mem,b.out_regions@[i] as int))
}

pub type Payload = (Seq<Seq<i64>>,i64);
pub open spec fn result(b: AttemptBindingV1L, s: V1State) -> Payload {
    (spec_payload_v1l(b,s.mem), if b.has_scalar_export { s.regs[b.export_scalar_reg as int] } else { 0i64 })
}

pub open spec fn rewrite(p: Seq<OpV1>, q: Seq<OpV1>, c: RwContract, b: AttemptBindingV1L) -> bool {
    &&& spec_decided_v2(p,q,masks_of(c))
    &&& block_rewrite_v1::spec_uniform_regions_wf(c.regions@,c.mem_len as int,c.nrows)
    &&& spec_obs_covers_declared_v1l(c,b,b.ncols) && shape_v1l(b,p) && shape_v1l(b,q)
}

pub proof fn theorem_f2_payload_equal_v1l(p: Seq<OpV1>, q: Seq<OpV1>, c: RwContract,
    b: AttemptBindingV1L, s: V1State)
    requires rewrite(p,q,c,b), input(c,s),
    ensures ({
        let a = spec_run_prog(p,b.regions@,s);
        let d = spec_run_prog(q,b.regions@,s);
        &&& result(b,a) == result(b,d)
        &&& a.fuel_exhausted == d.fuel_exhausted
    }),
{
    block_rewrite_v2::lemma_decide_sound(p,q,masks_of(c),c);
    let a = spec_run_prog(p,b.regions@,s);
    let d = spec_run_prog(q,b.regions@,s);
    assert(block_rewrite_v1::agree(a,d,s,c));
    let x = spec_payload_v1l(b,a.mem);
    let y = spec_payload_v1l(b,d.mem);
    assert forall|i: int| 0 <= i < b.ncols implies #[trigger] x[i] == y[i] by {
        mask_member(b,b.ncols,i,c.obs_mask);
        let r = b.out_regions@[i] as int;
        assert(spec_region_seq(c.regions@,a.mem,r) == spec_region_seq(c.regions@,d.mem,r));
    }
    assert(x =~= y);
}

// The snapshot observes only the dynamic prefix, even when the underlying
// output block retains more pages. No agreement is required on the erased tail.
pub open spec fn dynamic_payload(b: AttemptBindingV1L, mem: Seq<i64>, lens: [usize; 8]) -> Seq<Seq<i64>> {
    Seq::new(b.ncols as nat, |j: int| spec_payload_v1l(b,mem)[j].subrange(0,lens@[j] as int))
}

pub open spec fn published_prefixes(b: AttemptBindingV1L, receipt: AttemptReceiptV2,
    pages: Pages, mem: Seq<i64>) -> bool {
    let d = receipt.spec_desc();
    &&& block_ir_v1::spec_regions_wf(b.regions@,mem.len() as int)
    &&& forall|j: int,i: int| 0 <= j < b.ncols && 0 <= i < receipt.spec_out_lens()@[j] ==>
        #[trigger] row(pages,d.grant.rw_out@[j],i) == mem[b.regions@[b.out_regions@[j] as int].offset+i]
}

// F2 at the HAL boundary. Start with the complete per-region arena
// *before* C1. A scrub may change every slot outside each dynamic prefix.
pub proof fn lemma_f2_prefix_preserved(b: AttemptBindingV1L, receipt: AttemptReceiptV2,
    before: Pages, after: Pages, mem: Seq<i64>)
    requires binds(b,receipt.spec_desc()), beat_pub_v2::outputs_fit(receipt),
        represents(b,receipt.spec_desc(),before,mem),
        forall|j: int,i: int| 0 <= j < b.ncols && 0 <= i < receipt.spec_out_lens()@[j] ==>
            #[trigger] row(after,receipt.spec_desc().grant.rw_out@[j],i)
                == row(before,receipt.spec_desc().grant.rw_out@[j],i),
    ensures published_prefixes(b,receipt,after,mem),
{
    let d = receipt.spec_desc();
    assert forall|j: int,i: int| 0 <= j < b.ncols && 0 <= i < receipt.spec_out_lens()@[j] implies
        #[trigger] row(after,d.grant.rw_out@[j],i) == mem[b.regions@[b.out_regions@[j] as int].offset+i] by {
        let r = b.out_regions@[j] as int;
        assert(len_ok(d,r));
        beat_pub_v2::lemma_region_of(d.rw_mask,r);
        assert(receipt.spec_out_lens()@[j] <= beat_pub_v2::output_capacity(d,j));
        assert(row(before,mapped_range(d,r),i) == mem[b.regions@[r].offset+i]);
    }
}

pub proof fn theorem_f2_snapshot_is_payload(p: PublisherV2, q: PublisherV2, receipt: AttemptReceiptV2,
    b: AttemptBindingV1L, pages: Pages, mem_final: Seq<i64>)
    requires spec_published(p,q,receipt), binds(b,receipt.spec_desc()),
        spec_grant_v2_valid(p.spec_geom(),receipt.spec_desc()),
        published_prefixes(b,receipt,pages,mem_final),
    ensures q.spec_active().nblocks == b.ncols,
        forall|j: int| 0 <= j < b.ncols ==>
            projection(pages,#[trigger] q.spec_active().out@[j],q.spec_active().lens@[j] as nat)
                == dynamic_payload(b,mem_final,receipt.spec_out_lens())[j],
{
    let d = receipt.spec_desc();
    let g = d.grant;
    let s = q.spec_active();
    assert forall|j: int| 0 <= j < b.ncols implies
        projection(pages,#[trigger] s.out@[j],s.lens@[j] as nat)
            == dynamic_payload(b,mem_final,receipt.spec_out_lens())[j] by {
        let r = b.out_regions@[j] as int;
        let a = s.out@[j];
        let n = receipt.spec_out_lens()@[j] as int;
        let k = 4+g.ro_in_count+j;
        assert(in_bounds(interval(g,k)));
        assert(shaped(p.spec_geom(),interval(g,k),k));
        assert(len_ok(d,r));
        assert(a == beat_pub_v2::published_prefix(g.rw_out@[j],receipt.spec_out_lens()@[j]));
        assert(a.base_pfn == mapped_range(d,r).base_pfn);
        beat_pub_v2::lemma_region_of(d.rw_mask,r);
        assert(n <= beat_pub_v2::output_capacity(d,j));
        assert(n <= b.regions@[r].len);
        assert(a.page_count == beat_pub_v2::pages_for(receipt.spec_out_lens()@[j]));
        assert(1 <= a.page_count <= g.rw_out@[j].page_count);
        assert(in_bounds(a));
        let col = spec_region_seq(b.regions@,mem_final,r).subrange(0,n);
        assert forall|i: int| 0 <= i < n implies #[trigger] row(pages,a,i) == col[i] by {
            lemma_row_page_bridge(a,r,n,i);
            assert(row(pages,mapped_range(d,r),i) == mem_final[b.regions@[r].offset+i]);
        }
        assert(projection(pages,a,n as nat) =~= col);
    }
}

pub struct BeatEnvV1L {
    pub clean: bool,
    pub inputs: Seq<i64>,
}

#[verifier::opaque]
pub open spec fn spec_beats_v1l(p: Seq<OpV1>, b: AttemptBindingV1L,
    seed: spec_fn(Payload, BeatEnvV1L) -> V1State, env: spec_fn(nat) -> BeatEnvV1L,
    p0: Payload, k: nat) -> Payload
    decreases k,
{
    if k == 0 { p0 } else {
        let prev = spec_beats_v1l(p, b, seed, env, p0, (k - 1) as nat);
        let e = env((k - 1) as nat);
        let fin = spec_run_prog(p, b.regions@, seed(prev, e));
        if e.clean && !fin.fuel_exhausted { result(b,fin) } else { prev }
    }
}

pub proof fn theorem_f2_multi_beat_v1l(p: Seq<OpV1>, q: Seq<OpV1>, c: RwContract,
    b: AttemptBindingV1L, seed: spec_fn(Payload, BeatEnvV1L) -> V1State,
    env: spec_fn(nat) -> BeatEnvV1L, p0: Payload, k: nat)
    requires rewrite(p,q,c,b),
        forall|pl: Payload, e: BeatEnvV1L| input(c, #[trigger] seed(pl, e)),
    ensures spec_beats_v1l(p, b, seed, env, p0, k) == spec_beats_v1l(q, b, seed, env, p0, k),
    decreases k,
{
    reveal(spec_beats_v1l);
    if k > 0 {
        let j = (k - 1) as nat;
        theorem_f2_multi_beat_v1l(p, q, c, b, seed, env, p0, j);
        let prev = spec_beats_v1l(p, b, seed, env, p0, j);
        theorem_f2_payload_equal_v1l(p, q, c, b, seed(prev, env(j)));
    }
}
}
}

pub mod dispatch {
use vstd::prelude::{verus, int, nat, Seq, View, SpecOrd, SpecAdd, SpecSub, OptionAdditionalFns};
use block_ir_v1::{OpV1, RegionDesc, V1State, spec_run_prog, spec_run_slice, spec_step_op};
use block_emit_v1::{V1X86State, spec_emit_prog_v1, spec_concat_chunks, spec_op_v1_supported,
    spec_prog_v1_subset_ok, spec_v1_chunk_entry, spec_v1_x86_run, spec_v1_x86_run_chunks};
use super::AttemptBindingV1L;

use system_isolation_v1::dispatch::spec_prefixes_halted;
verus! {
pub open spec fn spec_f1e_inputs(b: AttemptBindingV1L, chunks: Seq<Seq<OpV1>>,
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
pub proof fn lemma_halting_run(b: AttemptBindingV1L, chunks: Seq<Seq<OpV1>>,
    ir0: V1State, x0: V1X86State) -> (res: (V1X86State, Seq<nat>))
    requires b.nrows <= 4096, spec_f1e_inputs(b, chunks, ir0, x0),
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
    // A singleton has no strict non-empty prefix. Here the locked
    // multi-chunk contract gives the complete halting witness directly.
    if n == 0 {
        assert(spec_concat_chunks(chunks) =~= q);
        assert(spec_prog_v1_subset_ok(q,b.ro_input_mask,b.has_scalar_export,b.export_scalar_reg));
        return block_emit_v1::lemma_emit_v1_multi_chunk_refines_ir_v1(
            chunks,rs,b.ro_input_mask,b.has_scalar_export,b.export_scalar_reg,b.nrows,ir0,x0);
    }
    let (prev, counts) = {
        assert forall|i: int| 0 <= i < pre.len() implies
            spec_prog_v1_subset_ok(#[trigger] pre[i], b.ro_input_mask, false, 0u8)
        by { assert(pre[i] == chunks[i]); }
        lemma_halting_run(AttemptBindingV1L { has_scalar_export: false, export_scalar_reg: 0, ..b },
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
}
}

pub mod f1 {
use vstd::prelude::*;
use beat_pub_v2::*;
use cap_pt::{RegionList, address_space_refines_view, walk_4level, theorem_walk_4level_refines_cap_pt};
use block_ir_v1::{OpV1, V1State, spec_run_prog, spec_slice_writes, spec_op_writes_mask};
use block_emit_v1::{EmittedV1Block, V1X86State, spec_prog_v1_subset_ok,
    spec_emit_prog_v1, spec_concat_chunks, spec_v1_x86_run_chunks};
use validator::{spec_stream_valid, spec_stream_branches_aligned, spec_stream_uses_avx2, MAX_BLOCK_INSNS};
use super::{AttemptBindingV1L, grant::*, bridge::shape_v1l, f2::{result,lemma_packed_layout_bridge},
    dispatch::{spec_f1e_inputs,lemma_halting_run}};
use system_isolation_v1::dispatch::{spec_prefixes_halted,lemma_dispatch_unique};

verus! {
pub proof fn theorem_f1_walk_confined_v1l(pt: spec_fn(u64, u64) -> u64, cr3: u64,
    rl: &RegionList, tracked cap: &AttemptCapV2, va: u64)
    requires
        cap.spec_phase() == AttemptPhaseV2::Active,
        address_space_refines_view(pt, cr3, rl, cap_pt::View::Domain { dom: cap.spec_grant().dom_id }),
        spec_rl_matches_grant_v2(rl, cap.spec_grant()),
    ensures match walk_4level(pt, cr3, va) {
        Some(w) => {
            let g = cap.spec_grant();
            let rights = cap.spec_ring3_rights(w.pfn);
            &&& !(w.writable && w.executable)
            &&& (w.user ==> granted_v2(g, w.pfn) && rights.present && rights.user)
            &&& (granted_v2(g, w.pfn) ==> {
                &&& (w.writable ==> rights.writable && rw_v2(g, w.pfn))
                &&& (w.executable ==> rights.executable && inside(interval(g,0),w.pfn))
                &&& cap_pt::allowed_rights_spec(cap_pt::View::Domain { dom: g.dom_id }, rl.ft_at(w.pfn)) == rights
            })
        }
        None => true,
    },
{
    beat_pub_v2::lemma_cap_v2_valid(cap);
    let g = cap.spec_grant();
    theorem_walk_4level_refines_cap_pt(pt, cr3, rl, cap_pt::View::Domain { dom: g.dom_id }, va);
    reveal(spec_rl_matches_grant_v2);
    if let Some(w) = walk_4level(pt, cr3, va) {
        lemma_grant_v2_ft_rights(cap, w.pfn);
    }
}

pub proof fn theorem_f1_ro_confinement_v1l(pt: spec_fn(u64, u64) -> u64, cr3: u64,
    rl: &RegionList, tracked cap: &AttemptCapV2, va: u64)
    requires
        cap.spec_phase() == AttemptPhaseV2::Active,
        address_space_refines_view(pt, cr3, rl, cap_pt::View::Domain { dom: cap.spec_grant().dom_id }),
        spec_rl_matches_grant_v2(rl, cap.spec_grant()),
    ensures match walk_4level(pt, cr3, va) {
        Some(w) => ro_v2(cap.spec_grant(), w.pfn) ==> !w.writable && !w.executable,
        None => true,
    },
{
    theorem_f1_walk_confined_v1l(pt, cr3, rl, cap, va);
    if let Some(w) = walk_4level(pt, cr3, va) {
        if ro_v2(cap.spec_grant(),w.pfn) {
            lemma_cap_v2_valid(cap);
            ro_not_code(cap.spec_grant(),w.pfn);
            lemma_cap_v2_ro_immutable(cap,w.pfn);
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
pub proof fn theorem_f1_code_admitted_v1l(prog: Seq<OpV1>, mask: u16, eb: &EmittedV1Block,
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

// A concrete call, from the state immediately after begin. Intervening
// unpins can legitimately free a retained block and are outside this frame.
pub fn theorem_f1_withhold_v1l(p: &mut PublisherV2, cap: AttemptCapV2, exit: ExitV2)
    -> (out: PublishOutcomeV2)
    ensures forall|before: PublisherV2| #[trigger] spec_begin_v2(before, *old(p), cap.spec_desc())
        && cap.spec_auth_gen() == old(p).spec_auth_gen() && cap.spec_pub_id() == old(p).spec_pub_id()
        && cap.spec_attempt_id() == old(p).spec_attempt_id()
        && (exit == ExitV2::Fault || exit == ExitV2::Interrupted || exit == ExitV2::FuelExhausted) ==> {
            &&& out is Withheld
            &&& spec_withheld(*old(p),*final(p))
            &&& final(p).spec_owner() == before.spec_owner()
            &&& final(p).spec_active() == before.spec_active()
            &&& final(p).spec_retained() == before.spec_retained()
        },
{
    let receipt = cap.complete_and_revoke(exit, [0; 8]);
    let out = p.publish_or_withhold_attempt(receipt);
    assert forall|before: PublisherV2| #[trigger] spec_begin_v2(before, *old(p), cap.spec_desc())
        && cap.spec_auth_gen() == old(p).spec_auth_gen() && cap.spec_pub_id() == old(p).spec_pub_id()
        && cap.spec_attempt_id() == old(p).spec_attempt_id()
        && (exit == ExitV2::Fault || exit == ExitV2::Interrupted || exit == ExitV2::FuelExhausted) implies {
            &&& out is Withheld
            &&& spec_withheld(*old(p),*p)
            &&& p.spec_owner() == before.spec_owner()
            &&& p.spec_active() == before.spec_active()
            &&& p.spec_retained() == before.spec_retained()
        } by {
        lemma_begin_receipt(before,*old(p),receipt);
        lemma_withhold_restores_pool(before,*old(p),*p,cap.spec_desc());
    }
    out
}

pub open spec fn spec_f1e_exit(b: AttemptBindingV1L, chunks: Seq<Seq<OpV1>>, x0: V1X86State,
    steps: Seq<nat>, x: V1X86State, exit: ExitV2) -> bool {
    &&& spec_v1_x86_run_chunks(chunks,b.regions@,b.has_scalar_export,b.export_scalar_reg,x0,steps) == Some(x)
    &&& x.halted_ud2 && spec_prefixes_halted(chunks,b.regions@,x0,steps)
    &&& exit == (ExitV2::Clean { nrows: b.nrows, ncols: b.ncols,
        scalar: if b.has_scalar_export { x.scalar_out } else { 0i64 } })
}

/// W9 scope. This hand-written x86 model carries `..x_prev` across chunks.
/// It does not prove silicon behavior or that the HAL preserves registers.
/// Every prefix must halt. A final halt alone can skip an earlier dispatch.
pub proof fn theorem_f1_clean_exit_refines_ir_v1l(b: AttemptBindingV1L, chunks: Seq<Seq<OpV1>>,
    ir0: V1State, x0: V1X86State, steps: Seq<nat>, x: V1X86State, exit: ExitV2)
    requires shape_v1l(b,spec_concat_chunks(chunks)), spec_f1e_inputs(b,chunks,ir0,x0),
        spec_f1e_exit(b,chunks,x0,steps,x,exit),
    ensures ({
        let fin = spec_run_prog(spec_concat_chunks(chunks),b.regions@,ir0);
        &&& x.mem == fin.mem
        &&& exit == (ExitV2::Clean { nrows: b.nrows, ncols: b.ncols, scalar: result(b,fin).1 })
        &&& super::f2::spec_payload_v1l(b,x.mem) == result(b,fin).0
    }),
{
    lemma_packed_layout_bridge(b.regions@,ir0.mem.len() as int,b.nrows);
    let (model, budgets) = block_emit_v1::lemma_emit_v1_multi_chunk_refines_ir_v1(
        chunks,b.regions@,b.ro_input_mask,b.has_scalar_export,b.export_scalar_reg,b.nrows,ir0,x0);
    // The emitter contract exposes a final halt. Construct the stronger
    // prefix-halting trace before invoking determinism on the supplied trace.
    let (xf, counts) = lemma_halting_run(b,chunks,ir0,x0);
    lemma_dispatch_unique(chunks,b.regions@,b.has_scalar_export,b.export_scalar_reg,x0,counts,steps,xf,x);
    assert(x.mem == model.mem);
    assert(b.has_scalar_export ==> x.scalar_out == model.scalar_out);
}
}
}

pub mod f1e_witness {
use vstd::prelude::*;
use super::{AttemptBindingV1L,bridge::shape_v1l,dispatch::{spec_f1e_inputs,lemma_halting_run},
    f1::{spec_f1e_exit,theorem_f1_clean_exit_refines_ir_v1l}};
use block_emit_v1::{V1X86State,spec_concat_chunks};
use block_ir_v1::{spec_run_prog,spec_run_slice,spec_step_op};
use block_emit_v1::spec_prog_v1_subset_ok;
use beat_pub_v2::ExitV2;
use system_isolation_v1::f1e_witness::{copy_add,initial,entry};
use system_isolation_v1::f2::one_row_regions;

verus! {
pub open spec fn binding() -> AttemptBindingV1L {
    AttemptBindingV1L { dom: 5, regions: one_row_regions(), nrows: 1, ro_input_mask: 1,
        rw_mask: 12, ncols: 2, out_regions: [2u8,3,0,0,0,0,0,0],
        has_scalar_export: false, export_scalar_reg: 0 }
}

pub proof fn lemma_f1e_v1l_non_vacuous() -> (w: (Seq<nat>,V1X86State))
    ensures shape_v1l(binding(),spec_concat_chunks(copy_add())),
        spec_f1e_inputs(binding(),copy_add(),initial(),entry()),
        spec_f1e_exit(binding(),copy_add(),entry(),w.0,w.1,ExitV2::Clean { nrows: 1, ncols: 2, scalar: 0 }),
        w.1.mem[3] == 2,
{
    hide(spec_run_prog);
    hide(spec_concat_chunks);
    hide(spec_f1e_inputs);
    hide(block_emit_v1::spec_v1_x86_run_chunks);
    let b = binding();
    let c = copy_add();
    let s = initial();
    let x0 = entry();
    example_inputs();
    example_shape();
    example_cells();
    let (x,steps) = lemma_halting_run(b,c,s,x0);
    let exit = ExitV2::Clean { nrows: 1, ncols: 2, scalar: 0 };
    theorem_f1_clean_exit_refines_ir_v1l(b,c,s,x0,steps,x,exit);
    (steps,x)
}

proof fn example_inputs()
    ensures spec_f1e_inputs(binding(), copy_add(), initial(), entry()),
{
    system_isolation_v1::f2::lemma_one_row_regions();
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

pub(super) proof fn example_cells()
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

pub(super) proof fn example_shape()
    ensures shape_v1l(binding(),spec_concat_chunks(copy_add())),
{
    system_isolation_v1::f2::lemma_one_row_regions();
    let b = binding();
    let c = copy_add();
    reveal_with_fuel(spec_concat_chunks,3);
    let p = spec_concat_chunks(c);
    assert(p =~= c[0]+c[1]);
    assert((1u16 & !(1u16 | 12u16)) == 0u16 && ((4u16 | 4u16) & !(1u16 | 12u16)) == 0u16
        && (4u16 & !12u16) == 0u16 && (8u16 & !12u16) == 0u16
        && (1u16 << 0u16) == 1u16 && (1u16 << 2u16) == 4u16 && (1u16 << 3u16) == 8u16
        && (1u16 & 12u16) == 0u16) by (bit_vector);
    assert forall|i: int| 0 <= i < p.len() implies {
        let op = #[trigger] p[i];
        &&& (block_ir_v1::spec_op_reads_mask(op) & !(b.ro_input_mask | b.rw_mask)) == 0
        &&& (block_ir_v1::spec_op_writes_mask(op) & !b.rw_mask) == 0
    } by { if i == 0 {} else {} }
    assert(shape_v1l(b,p));
}
}
}

pub mod f2_witness {
use vstd::prelude::*;
use super::{AttemptBindingV1L,bridge::*,f2::*};
use block_emit_v1::spec_concat_chunks;
use block_ir_v1::{RegionDesc,OpV1,UnOpV1,BinOpV1,spec_run_prog};
use block_rewrite_v1::{RwContract,input};
use block_rewrite_v2::{RwMasks,check_rewrite_v2,masks_of,spec_decided_v2};
use system_isolation_v1::{f1e_witness::{copy_add,initial},f2::one_row_regions};
use beat_pub_v2::*;

verus! {
pub open spec fn coverage() -> RwContract {
    RwContract { regions: one_row_regions(), mem_len: 16, nrows: 1, ro_input_mask: 1,
        obs_mask: 8, has_obs_reg: false, obs_reg: 0 }
}

pub open spec fn one_output() -> AttemptBindingV1L {
    AttemptBindingV1L { out_regions: [3u8,0,0,0,0,0,0,0], ncols: 1,
        ..super::f1e_witness::binding() }
}

pub open spec fn direct_add() -> Seq<OpV1> {
    seq![OpV1::MapBin { dst: 3, a: 0, b: 0, op: BinOpV1::Add }]
}

// The checker exports a closed decision predicate. Obtain its certificate
// from the actual checker in witness_rewrite_v1l below.
pub proof fn lemma_f2_v1l_non_vacuous()
    requires spec_decided_v2(spec_concat_chunks(copy_add()),direct_add(),masks_of(coverage())),
    ensures ({
        let p = spec_concat_chunks(copy_add());
        let q = direct_add();
        let c = coverage();
        let b = one_output();
        let s = initial();
        let a = result(b,spec_run_prog(p,b.regions@,s));
        let d = result(b,spec_run_prog(q,b.regions@,s));
        &&& p != q && rewrite(p,q,c,b) && input(c,s)
        &&& a == d && a.0.len() == 1 && a.0[0].len() == 1 && d.0[0][0] == 2
    }),
{
    let p = spec_concat_chunks(copy_add());
    let q = direct_add();
    let c = coverage();
    let b = one_output();
    let s = initial();
    super::f1e_witness::example_shape();
    super::f1e_witness::example_cells();
    system_isolation_v1::f2::lemma_one_row_regions();
    reveal_with_fuel(spec_concat_chunks,3);
    reveal_with_fuel(super::f2::spec_declared_mask,2);
    assert((1u16 << 3u16) == 8u16 && (1u16 << 0u16) == 1u16
        && (8u16 & !8u16) == 0u16 && (0u16 | 8u16) == 8u16
        && (8u16 & !12u16) == 0u16 && ((1u16 | 1u16) & !(1u16 | 12u16)) == 0u16)
        by (bit_vector);
    assert(arena(b));
    assert(shape_v1l(b,p));
    assert(shape_v1l(b,q));
    assert(rewrite(p,q,c,b) && input(c,s));
    theorem_f2_payload_equal_v1l(p,q,c,b,s);
    let seed = |_: Payload, _: BeatEnvV1L| initial();
    let env = |k: nat| BeatEnvV1L { clean: k == 0, inputs: s.mem };
    theorem_f2_multi_beat_v1l(p,q,c,b,seed,env,result(b,s),2);
}

// Gate 2b requires true. Neither an identity rewrite nor a checker
// rejection can satisfy this executable witness.
pub fn witness_rewrite_v1l() -> (ok: bool)
    ensures ok ==> rewrite(spec_concat_chunks(copy_add()),direct_add(),coverage(),one_output())
        && input(coverage(),initial())
        && result(one_output(),spec_run_prog(direct_add(),one_row_regions()@,initial())).0[0][0] == 2,
{
    let p = [OpV1::MapUn { dst: 2, src: 0, op: UnOpV1::Copy },
        OpV1::MapBin { dst: 3, a: 2, b: 2, op: BinOpV1::Add }];
    let q = [OpV1::MapBin { dst: 3, a: 0, b: 0, op: BinOpV1::Add }];
    let m = RwMasks { ro_input_mask: 1, obs_mask: 8, has_obs_reg: false, obs_reg: 0 };
    if check_rewrite_v2(&p,&q,&m).is_err() { return false; }
    proof {
        reveal_with_fuel(spec_concat_chunks,3);
        assert(p@ =~= spec_concat_chunks(copy_add()));
        assert(q@ =~= direct_add());
        lemma_f2_v1l_non_vacuous();
    }
    true
}

pub open spec fn nv_geom() -> PoolGeom {
    PoolGeom { base_pfn: 0x1004, blocks: 28, block_pages: 8 }
}

pub open spec fn nv_binding(n: usize) -> AttemptBindingV1L {
    let regions = [RegionDesc { offset: (0*n) as usize, len: n }, RegionDesc { offset: (1*n) as usize, len: n },
        RegionDesc { offset: (2*n) as usize, len: n }, RegionDesc { offset: (3*n) as usize, len: n },
        RegionDesc { offset: (4*n) as usize, len: n }, RegionDesc { offset: (5*n) as usize, len: n },
        RegionDesc { offset: (6*n) as usize, len: n }, RegionDesc { offset: (7*n) as usize, len: n },
        RegionDesc { offset: (8*n) as usize, len: n }, RegionDesc { offset: (9*n) as usize, len: n },
        RegionDesc { offset: (10*n) as usize, len: n }, RegionDesc { offset: (11*n) as usize, len: n },
        RegionDesc { offset: (12*n) as usize, len: n }, RegionDesc { offset: (13*n) as usize, len: n },
        RegionDesc { offset: (14*n) as usize, len: n }, RegionDesc { offset: (15*n) as usize, len: n }];
    AttemptBindingV1L { dom: 5, regions, nrows: n, ro_input_mask: 15, rw_mask: 0x3ff0,
        out_regions: [4u8,5,6,7,0,0,0,0], ncols: 4, has_scalar_export: true, export_scalar_reg: 0 }
}

pub open spec fn nv_range(r: int, cnt: u16) -> PageRange {
    PageRange { base_pfn: (0x1004 + 8*r) as u64, page_count: cnt }
}

pub open spec fn nv_descriptor(n: usize, cnt: u16) -> AttemptDescriptorV2 {
    AttemptDescriptorV2 { beat_id: 1, program_ver: 1, program_digest: [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
        base_version: 0, ro_mask: 15, rw_mask: 0x3ff0,
        grant: AttemptPageGrantV2 { dom_id: 5, code_pfn: 0x0ff9, stack_pfn: 0x1001,
            ctx_pfn: 0x1002, scalar_out_pfn: 0x1003, ro_in_count: 4, rw_out_count: 10,
            declared_out_count: 4, expected_nrows: n,
            region_lens: [n,n,n,n,n,n,n,n,n,n,n,n,n,n,0,0],
            ro_in: [nv_range(0,cnt), nv_range(1,cnt), nv_range(2,cnt), nv_range(3,cnt),
        nv_range(4,cnt), nv_range(5,cnt), nv_range(6,cnt), nv_range(7,cnt)],
            rw_out: [nv_range(4,cnt), nv_range(5,cnt), nv_range(6,cnt), nv_range(7,cnt),
        nv_range(8,cnt), nv_range(9,cnt), nv_range(10,cnt), nv_range(11,cnt),
        nv_range(12,cnt), nv_range(13,cnt), nv_range(14,cnt), nv_range(15,cnt)] } }
}

// Invert only the live cells. Keep all other page bytes outside represents.
pub open spec fn nv_pages(mem: Seq<i64>, n: usize) -> Pages {
    |p: int, off: int| {
        let r = (p-0x1004)/8;
        let i = ((p-0x1004)%8)*512 + off/8;
        if 0 <= r < 14 && 0 <= i < n && 0 <= r*n+i < mem.len() {
            mem[r*n+i]
        } else { 0i64 }
    }
}

proof fn nv_masks(r: int)
    requires 0 <= r <= 16,
    ensures rank(15,r) == if r <= 4 { r } else { 4int },
        rank(0x3ff0,r) == if r <= 4 { 0int } else if r < 14 { r-4 } else { 10int },
        marked(15,r) == (r < 4), marked(0x3ff0,r) == (4 <= r < 14),
    decreases r,
{
    let k = r as u16;
    assert(k <= 16u16 ==> ((((15u16 >> k)&1u16) != 0) == (k < 4u16)
        && (((0x3ff0u16 >> k)&1u16) != 0) == (4u16 <= k && k < 14u16))) by (bit_vector);
    if r > 0 { nv_masks(r-1); }
}

pub(super) proof fn nv_arrays(n: usize, cnt: u16)
    requires n <= 4096,
    ensures
        forall|i: int| 0 <= i < 16 ==> #[trigger] nv_binding(n).regions@[i].offset == i*n
            && nv_binding(n).regions@[i].len == n,
        forall|i: int| 0 <= i < 16 ==> #[trigger] nv_descriptor(n,cnt).grant.region_lens@[i]
            == if i < 14 { n } else { 0usize },
        forall|i: int| 0 <= i < 8 ==> #[trigger] nv_descriptor(n,cnt).grant.ro_in@[i] == nv_range(i,cnt),
        forall|i: int| 0 <= i < 12 ==> #[trigger] nv_descriptor(n,cnt).grant.rw_out@[i] == nv_range(4+i,cnt),
{
    let g = nv_descriptor(n,cnt).grant;
    let a = nv_binding(n).regions;
    assert forall|i: int| 0 <= i < 16 implies
        #[trigger] a@[i].offset == i*n && a@[i].len == n
        && g.region_lens@[i] == (if i < 14 { n } else { 0usize })
        && (i < 8 ==> g.ro_in@[i] == nv_range(i,cnt))
        && (i < 12 ==> g.rw_out@[i] == nv_range(4+i,cnt)) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {} else
        if i == 5 {} else if i == 6 {} else if i == 7 {} else if i == 8 {} else if i == 9 {} else
        if i == 10 {} else if i == 11 {} else if i == 12 {} else if i == 13 {} else if i == 14 {} else {}
    }
}

proof fn nv_grant(n: usize, cnt: u16)
    requires 1 <= cnt <= 8, 1 <= n <= 512*cnt, cnt == pages_for(n),
    ensures spec_grant_v2_valid(nv_geom(),nv_descriptor(n,cnt)),
        binds(nv_binding(n),nv_descriptor(n,cnt)),
        forall|r: int| 0 <= r < 14 ==> #[trigger] mapped_range(nv_descriptor(n,cnt),r) == nv_range(r,cnt),
{
    let b = nv_binding(n);
    let d = nv_descriptor(n,cnt);
    let g = d.grant;
    nv_arrays(n,cnt);
    nv_masks(16);
    assert((15u16 & 0x3ff0u16) == 0u16) by (bit_vector);
    assert forall|r: int| 0 <= r < 14 implies #[trigger] mapped_range(d,r) == nv_range(r,cnt) by {
        nv_masks(r);
        if r < 4 { assert(g.ro_in@[r] == nv_range(r,cnt)); }
        else { assert(g.rw_out@[r-4] == nv_range(r,cnt)); }
    }
    assert forall|r: int| 0 <= r < 16 implies len_ok(d,r) by { nv_masks(r); }
    assert forall|j: int| 0 <= j < b.ncols implies #[trigger] b.out_regions@[j] == 4+j
        && marked(d.rw_mask,4+j) && !marked(d.ro_mask,4+j) && rank(d.rw_mask,4+j) == j by {
        if j == 0 {} else if j == 1 {} else if j == 2 {} else {}
        nv_masks(4+j);
    }
    assert forall|r: int| 0 <= r < 16 && (marked(d.ro_mask,r) || marked(d.rw_mask,r)) implies
        #[trigger] b.regions@[r].len == g.region_lens@[r] by { nv_masks(r); }
    assert(binds(b,d));
    assert forall|i: int| 4 <= i < total(g) implies #[trigger] interval(g,i) == nv_range(i-4,cnt) by {
        if i < 8 { assert(g.ro_in@[i-4] == nv_range(i-4,cnt)); }
        else { assert(g.rw_out@[i-8] == nv_range(i-4,cnt)); }
    }
    assert forall|i: int| 0 <= i < total(g) implies
        in_bounds(#[trigger] interval(g,i)) && shaped(nv_geom(),interval(g,i),i) by {}
    assert forall|i: int,j: int| 0 <= i < j < total(g) implies
        apart(#[trigger] interval(g,i),#[trigger] interval(g,j)) by {}
}

// Total construction for any arena, including both sides of the page boundary.
pub proof fn lemma_f2b_premises_satisfiable(n: usize, cnt: u16, mem: Seq<i64>)
    requires (n == 4096 && cnt == 8 || n == 513 && cnt == 2), mem.len() >= 16*n,
    ensures binds(nv_binding(n),nv_descriptor(n,cnt)),
        spec_grant_v2_valid(nv_geom(),nv_descriptor(n,cnt)),
        represents(nv_binding(n),nv_descriptor(n,cnt),nv_pages(mem,n),mem),
{
    nv_grant(n,cnt);
    lemma_packed_layout_bridge(nv_binding(n).regions@,mem.len() as int,n);
    assert(block_ir_v1::spec_regions_wf(nv_binding(n).regions@,mem.len() as int));
    let d = nv_descriptor(n,cnt);
    let pages = nv_pages(mem,n);
    assert forall|r: int,i: int| 0 <= r < 16 && (marked(d.ro_mask,r) || marked(d.rw_mask,r))
        && 0 <= i < d.grant.region_lens@[r] implies
        #[trigger] row(pages,mapped_range(d,r),i) == mem[r*n+i] by {
        nv_masks(r);
        assert(len_ok(d,r));
        let p = row_pfn(mapped_range(d,r),i);
        assert((p-0x1004)/8 == r && (p-0x1004)%8 == i/512);
        assert(((p-0x1004)%8)*512 + row_byte(i)/8 == i);
        if n == 4096 {} else {}
    }
}
}
}

pub mod witness {
use vstd::prelude::*;
use beat_pub_v2::*;
use super::grant::build_attempt_regionlist_v2;
use super::f2_witness::*;

verus! {
fn geom() -> (h: PoolGeom)
    ensures h == nv_geom(),
{
    PoolGeom { base_pfn: 0x1004, blocks: 28, block_pages: 8 }
}

fn ranges<const N: usize>(start: u8, cnt: u16) -> (a: [PageRange; N])
    requires N <= 12, start <= 16,
    ensures forall|i: int| 0 <= i < N ==> #[trigger] a@[i] == nv_range(start+i,cnt),
{
    let mut a = [PageRange { base_pfn: 0, page_count: 0 }; N];
    let mut i = 0usize;
    while i < N
        invariant i <= N <= 12, start <= 16,
            forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == nv_range(start+j,cnt),
        decreases N-i,
    {
        a[i] = PageRange { base_pfn: 0x1004 + 8*(start as u64 + i as u64), page_count: cnt };
        i += 1;
    }
    a
}

fn descriptor(n: usize, cnt: u16, ro: u8, rw: u8, version: u64) -> (d: AttemptDescriptorV2)
    requires ro <= 16, rw <= 16, version < u64::MAX,
    ensures ro == 0 && rw == 4 && version == 0 && n <= 4096 ==> d == nv_descriptor(n,cnt),
{
    let mut lens = [n; 16];
    lens[14] = 0;
    lens[15] = 0;
    let d = AttemptDescriptorV2 { beat_id: version+1, program_ver: 1, program_digest: [0; 32],
        base_version: version, ro_mask: 15, rw_mask: 0x3ff0,
        grant: AttemptPageGrantV2 { dom_id: 5, code_pfn: 0x0ff9, stack_pfn: 0x1001,
            ctx_pfn: 0x1002, scalar_out_pfn: 0x1003,
            ro_in: ranges::<8>(ro,cnt), ro_in_count: 4, rw_out: ranges::<12>(rw,cnt), rw_out_count: 10,
            declared_out_count: 4, expected_nrows: n, region_lens: lens } };
    proof {
        if ro == 0 && rw == 4 && version == 0 && n <= 4096 {
            nv_arrays(n,cnt);
            let v = nv_descriptor(n,cnt);
            assert(d.grant.ro_in@ =~= v.grant.ro_in@);
            assert(d.grant.rw_out@ =~= v.grant.rw_out@);
            assert(lens@ =~= v.grant.region_lens@);
            assert(d.program_digest@ =~= v.program_digest@);
            assert(d.grant.ro_in == v.grant.ro_in);
            assert(d.grant.rw_out == v.grant.rw_out);
            assert(lens == v.grant.region_lens);
            assert(d.program_digest == v.program_digest);
        }
    }
    d
}

fn initial(n: usize, cnt: u16) -> (res: Result<PublisherV2,PubErrV2>)
    ensures res.is_ok() ==> (res->Ok_0).spec_geom() == nv_geom(),
{
    PublisherV2::new(geom(),[0,1,2,3,0,0,0,0],4,ranges::<8>(0,cnt),[n as u32; 8])
}

// The returned flag is required by Gate 2b for each size. The success
// witness carries the same receipt through revoke, publish and F2b.
pub fn witness_spec_published_v1l(n: usize) -> (ok: bool)
    ensures ok ==> exists|before: PublisherV2, after: PublisherV2, r: AttemptReceiptV2|
        #[trigger] spec_published(before,after,r) && before.spec_geom() == nv_geom()
        && r.spec_desc() == nv_descriptor(n,if n == 513 { 2u16 } else { 8u16 })
        && after.spec_active().nblocks == 4,
{
    if n != 4096 && n != 513 { return false; }
    let cnt = if n == 513 { 2u16 } else { 8u16 };
    let mut p = match initial(n,cnt) { Ok(v) => v, Err(_) => return false };
    let d = descriptor(n,cnt,0,4,0);
    let mut c = match p.begin_attempt_v2(d) { Ok(v) => v, Err(_) => return false };
    if c.start_dispatch().is_err() { return false; }
    let r = c.complete_and_revoke(ExitV2::Clean { nrows: n, ncols: 4, scalar: -7 }, [n; 8]);
    let ghost before = p;
    let ghost receipt = r;
    if !matches!(p.publish_or_withhold_attempt(r),PublishOutcomeV2::Published) { return false; }
    proof {
        let mem = Seq::new((16*n) as nat, |i: int| i as i64);
        lemma_f2b_premises_satisfiable(n,cnt,mem);
        assert(spec_published(before,p,receipt));
        let b = nv_binding(n);
        let pages = nv_pages(mem,n);
        super::f2::lemma_f2_prefix_preserved(b,receipt,pages,pages,mem);
        super::f2::theorem_f2_snapshot_is_payload(before,p,receipt,nv_binding(n),nv_pages(mem,n),mem);
    }
    true
}

fn exercise(n: usize, cnt: u16) -> (ok: bool)
    requires 1 <= n <= 4096, 1 <= cnt <= 8,
{
    let mut p = match initial(n,cnt) { Ok(v) => v, Err(_) => return false };
    if p.version() != 0 || p.free_blocks() != 24 { return false; }
    let mut c = match p.begin_attempt_v2(descriptor(n,cnt,0,4,0)) { Ok(v) => v, Err(_) => return false };
    if c.ring3_rights_for_pfn(0x1000).present || p.free_blocks() != 14 { return false; }
    let last = 0x1004 + 13*8 + cnt as u64 - 1;
    for pfn in 0x0ff9..=0x1000 {
        let rights = c.planned_ring3_rights_for_pfn(pfn);
        if !rights.executable || rights.writable || !rights.user || !rights.present { return false; }
    }
    if c.planned_ring3_rights_for_pfn(0x0ff8).present
        || c.planned_ring3_rights_for_pfn(0x1001).executable { return false; }
    let rx = c.planned_ring3_rights_for_pfn(0x1000);
    let ro = c.planned_ring3_rights_for_pfn(0x1004);
    let rw = c.planned_ring3_rights_for_pfn(0x1004+13*8);
    if !rx.present || !rx.user || !rx.executable || rx.writable
        || !ro.present || !ro.user || ro.writable || ro.executable
        || !rw.present || !rw.user || !rw.writable || rw.executable
        || c.planned_ring3_rights_for_pfn(0x1004+224).present
        || c.planned_ring3_rights_for_pfn(last+1).present { return false; }
    let rl = match build_attempt_regionlist_v2(&c) { Some(v) => v, None => return false };
    if !matches!(rl.lookup(last),cap_pt::FrameType::Column { owner: 5, .. })
        || !matches!(rl.lookup(0x1004),cap_pt::FrameType::Column { owner: 64, .. })
        || !matches!(rl.lookup(last+1),cap_pt::FrameType::Unused) { return false; }
    if c.start_dispatch().is_err() || c.start_dispatch().is_ok()
        || !c.ring3_rights_for_pfn(last).writable { return false; }
    let r = c.complete_and_revoke(ExitV2::Clean { nrows: n, ncols: 4, scalar: -7 }, [n; 8]);
    if r.ring3_rights_for_pfn(last).present
        || !matches!(p.publish_or_withhold_attempt(r),PublishOutcomeV2::Published)
        || p.version() != 1 || p.cursor() != 1 || p.nblocks() != 4 || p.free_blocks() != 24
        || p.blocks()[0] != 4 || p.out()[3].base_pfn != 0x1004+7*8 || p.read_active().scalar != -7
        || !matches!(p.block_owner(13),Some(OWNER_FREE)) { return false; }
    // Map the new snapshot directly as inputs. Keep a pin over the next commit.
    let pin = match p.pin_active() { Ok(v) => v, Err(_) => return false };
    let free = p.free_blocks();
    let mut c = match p.begin_attempt_v2(descriptor(n,cnt,4,8,1)) { Ok(v) => v, Err(_) => return false };
    if c.start_dispatch().is_err() { return false; }
    if !matches!(super::f1::theorem_f1_withhold_v1l(&mut p,c,ExitV2::Interrupted),
        PublishOutcomeV2::Withheld(WithholdReasonV2::Interrupted)) || p.free_blocks() != free
        || p.version() != 1 || p.blocks()[0] != 4 { return false; }
    let mut c = match p.begin_attempt_v2(descriptor(n,cnt,4,8,1)) { Ok(v) => v, Err(_) => return false };
    if c.start_dispatch().is_err() { return false; }
    let r = c.complete_and_revoke(ExitV2::Clean { nrows: n, ncols: 4, scalar: 9 }, [n; 8]);
    if !matches!(p.publish_or_withhold_attempt(r),PublishOutcomeV2::Published)
        || !matches!(p.pin_active(),Err(PubErrV2::PinBusy)) || p.free_blocks() != 20 { return false; }
    match p.read_pinned(&pin) {
        Some(s) => if s.version != 1 || s.blocks[0] != 4 || s.scalar != -7 { return false; },
        None => return false,
    }
    let mut collision = descriptor(n,cnt,8,12,2);
    collision.grant.rw_out[0] = PageRange { base_pfn: 0x1004+4*8, page_count: cnt };
    if !matches!(p.begin_attempt_v2(collision),Err(PubErrV2::BlockBusy)) { return false; }
    let mut c = match p.begin_attempt_v2(descriptor(n,cnt,8,12,2)) { Ok(v) => v, Err(_) => return false };
    if c.start_dispatch().is_err() { return false; }
    let r = c.complete_and_revoke(ExitV2::Clean { nrows: n, ncols: 4, scalar: 10 }, [n; 8]);
    if !matches!(p.publish_or_withhold_attempt(r),PublishOutcomeV2::Published)
        || p.version() != 3 || p.blocks()[0] != 12 || p.free_blocks() != 20 { return false; }
    p.unpin(pin).is_ok() && p.free_blocks() == 24 && matches!(p.block_owner(4),Some(OWNER_FREE))
}

pub fn witness_v1l_opt_4096() -> (ok: bool) { exercise(4096,8) }
pub fn witness_v1l_n8() -> (ok: bool) { exercise(8,1) }

// Exercise the capacity bound at equality. Two snapshots hold eight
// blocks each. The next twelve-block writer should still be admitted.
fn full_pool() -> (ok: bool) {
    let mut p = match PublisherV2::new(geom(),[0,1,2,3,4,5,6,7],8,ranges::<8>(0,2),[513; 8]) {
        Ok(v) => v, Err(_) => return false,
    };
    let pin1 = match p.pin_active() { Ok(v) => v, Err(_) => return false };
    let pin2 = match p.pin_active() { Ok(v) => v, Err(_) => return false };
    let mut d = descriptor(513,2,0,8,0);
    d.grant.rw_out_count = 12;
    d.grant.declared_out_count = 8;
    d.grant.region_lens = [513; 16];
    d.rw_mask = 0xfff0;
    let mut cap = match p.begin_attempt_v2(d) { Ok(v) => v, Err(_) => return false };
    if build_attempt_regionlist_v2(&cap).is_none() || cap.start_dispatch().is_err() { return false; }
    let r = cap.complete_and_revoke(ExitV2::Clean { nrows: 513, ncols: 8, scalar: 1 }, [513; 8]);
    if !matches!(p.publish_or_withhold_attempt(r),PublishOutcomeV2::Published) || p.free_blocks() != 12 {
        return false;
    }
    d.grant.ro_in = p.out();
    d.grant.rw_out = ranges::<12>(16,2);
    d.base_version = 1;
    d.beat_id = 2;
    let mut cap = match p.begin_attempt_v2(d) { Ok(v) => v, Err(_) => return false };
    if p.free_blocks() != 0 || cap.start_dispatch().is_err() { return false; }
    let r = cap.complete_and_revoke(ExitV2::FuelExhausted, [0; 8]);
    if !matches!(p.publish_or_withhold_attempt(r),PublishOutcomeV2::Withheld(WithholdReasonV2::FuelExhausted))
        || p.free_blocks() != 12 || p.unpin(pin1).is_err() || p.free_blocks() != 12
        || !matches!(p.pin_active(),Err(PubErrV2::PinBusy)) { return false; }
    p.unpin(pin2).is_ok() && p.free_blocks() == 20 && p.version() == 1
}

// Sparse masks deliberately separate ordinals from region IDs. A nonempty
// RO column must still be checked when the legacy count is zero.
pub fn witness_heterogeneous_v2() -> (ok: bool) {
    let mut p = match PublisherV2::new(geom(),[0,1,0,0,0,0,0,0],2,ranges::<8>(0,1),[0,64,0,0,0,0,0,0]) {
        Ok(v) => v, Err(_) => return false,
    };
    let mut d = descriptor(0,1,0,2,0);
    d.ro_mask = 0x1004;
    d.rw_mask = 0x8020;
    d.grant.ro_in_count = 2;
    d.grant.rw_out_count = 2;
    d.grant.declared_out_count = 2;
    d.grant.rw_out[1].page_count = 2;
    d.grant.region_lens = [0,0,0,0,0,8,0,0,0,0,0,0,64,0,0,513];
    let c = match p.begin_attempt_v2(d) { Ok(v) => v, Err(_) => return false };
    if p.abort_attempt(c).is_err() || p.free_blocks() != 26 { return false; }
    let mut c = match p.begin_attempt_v2(d) { Ok(v) => v, Err(_) => return false };
    if c.start_dispatch().is_err() { return false; }
    let c = match p.abort_attempt(c) { Ok(_) => return false, Err(v) => v };
    if p.free_blocks() != 24 { return false; }
    let exit = ExitV2::Clean { nrows: 0, ncols: 2, scalar: 7 };
    let r = c.complete_and_revoke(exit,[0,514,0,0,0,0,0,0]);
    if !matches!(p.commit_attempt_v2(r),Err(PubErrV2::LenMismatch))
        || p.version() != 0 || p.free_blocks() != 26 { return false; }
    let mut c = match p.begin_attempt_v2(d) { Ok(v) => v, Err(_) => return false };
    if c.start_dispatch().is_err() { return false; }
    let r = c.complete_and_revoke(exit,[0,5,0,0,0,0,0,0]);
    if !matches!(p.commit_attempt_v2(r),Ok(PublishOutcomeV2::Published))
        || p.read_active().lens[0] != 0 || p.read_active().lens[1] != 5 { return false; }
    d.base_version = 1;
    d.grant.ro_in = p.out();
    d.grant.rw_out = ranges::<12>(4,1);
    d.grant.rw_out[1].page_count = 2;
    // Both columns remain available together, with no input reinstall.
    if d.grant.ro_in[1].page_count != 1 { return false; }
    d.grant.region_lens[12] = 5;
    let both = match p.begin_attempt_v2(d) { Ok(v) => v, Err(_) => return false };
    if p.abort_attempt(both).is_err() { return false; }
    d.grant.region_lens[12] = 6;
    if !matches!(p.begin_attempt_v2(d),Err(PubErrV2::BlockBusy)) { return false; }
    d.grant.region_lens[12] = 513;
    d.grant.ro_in[1].page_count = 2;
    if !matches!(p.begin_attempt_v2(d),Err(PubErrV2::BlockBusy)) { return false; }
    d.ro_mask = 4;
    d.grant.ro_in_count = 1;
    d.grant.region_lens[12] = 0;
    let c = match p.begin_attempt_v2(d) { Ok(v) => v, Err(_) => return false };
    if p.abort_attempt(c).is_err() { return false; }
    d.grant.region_lens[2] = 1;
    matches!(p.begin_attempt_v2(d),Err(PubErrV2::BlockBusy)) && p.free_blocks() == 26
}

pub fn witness_v1l_negatives() -> (ok: bool) {
    // An over-wide range now fails layout before the ownership check.
    let mut short = match initial(513,2) { Ok(v) => v, Err(_) => return false };
    let too_long = descriptor(514,2,0,4,0);
    let mut wider = descriptor(513,2,0,4,0);
    wider.grant.ro_in[0].page_count = 3;
    if validate_grant_v2(geom(),&too_long).is_err() || validate_grant_v2(geom(),&wider).is_ok()
        || !matches!(short.begin_attempt_v2(too_long),Err(PubErrV2::BlockBusy))
        || !matches!(short.begin_attempt_v2(wider),Err(PubErrV2::LenMismatch))
        || short.version() != 0 || short.free_blocks() != 24 { return false; }
    let mut p = match initial(4096,8) { Ok(v) => v, Err(_) => return false };
    let d = descriptor(4096,8,0,4,0);
    let mut bad = d;
    bad.grant.rw_out[1] = bad.grant.rw_out[0];
    if !matches!(p.begin_attempt_v2(bad),Err(PubErrV2::PageOverlap)) { return false; }
    bad = d;
    bad.grant.region_lens[4] = 4097;
    if !matches!(p.begin_attempt_v2(bad),Err(PubErrV2::LenMismatch)) { return false; }
    // Remove the overlapping RO mapping first, so only ownership can reject the RW.
    bad = d;
    bad.grant.ro_in_count = 3;
    bad.ro_mask = 7;
    bad.grant.region_lens[3] = 0;
    bad.grant.rw_out[0] = d.grant.ro_in[3];
    if !matches!(p.begin_attempt_v2(bad),Err(PubErrV2::BlockBusy)) { return false; }
    bad = d;
    bad.grant.dom_id = 4;
    if !matches!(p.begin_attempt_v2(bad),Err(PubErrV2::InvalidDomain)) { return false; }
    bad = d;
    bad.grant.ctx_pfn = 0xff;
    if !matches!(p.begin_attempt_v2(bad),Err(PubErrV2::InvalidPageBounds)) { return false; }
    bad = d;
    bad.grant.ro_in_count = 9;
    bad.grant.rw_out_count = 8;
    if !matches!(p.begin_attempt_v2(bad),Err(PubErrV2::InvalidCount)) { return false; }
    bad = d;
    bad.grant.ro_in_count = 7;
    if !matches!(p.begin_attempt_v2(bad),Err(PubErrV2::InvalidCount)) { return false; }
    bad = d;
    bad.grant.rw_out[9].page_count = 7;
    if !matches!(p.begin_attempt_v2(bad),Err(PubErrV2::LenMismatch)) { return false; }
    bad = d;
    bad.grant.rw_out[9].base_pfn = cap_pt::MAX_PFN_39 - 7;
    if !matches!(p.begin_attempt_v2(bad),Err(PubErrV2::InvalidPageBounds)) { return false; }
    bad = d;
    bad.grant.ro_in[0].base_pfn = 0x1005;
    if !matches!(p.begin_attempt_v2(bad),Err(PubErrV2::RangeShape)) { return false; }
    if p.version() != 0 || p.free_blocks() != 24 { return false; }
    // The same descriptor and attempt number on two independent publishers
    // must not make a foreign receipt acceptable.
    let mut other = match initial(4096,8) { Ok(v) => v, Err(_) => return false };
    let cap = match p.begin_attempt_v2(d) { Ok(v) => v, Err(_) => return false };
    let foreign = match other.begin_attempt_v2(d) { Ok(v) => v, Err(_) => return false };
    if !matches!(p.publish_or_withhold_attempt(foreign.complete_and_revoke(ExitV2::Fault, [0; 8])),
        PublishOutcomeV2::Rejected) || p.free_blocks() != 14 { return false; }
    let pending = cap.complete_and_revoke(ExitV2::Clean { nrows: 4096, ncols: 4, scalar: 0 }, [4096; 8]);
    matches!(p.publish_or_withhold_attempt(pending),PublishOutcomeV2::Withheld(WithholdReasonV2::Fault))
        && p.free_blocks() == 24 && p.version() == 0 && full_pool()
}
}
}

// The HAL owns a single instance. The proof covers every successful transition.
// Physical sealing, the validator's input slice and scrub readback are HAL witnesses.
pub mod resident {
use vstd::prelude::*;
use beat_pub_v2::{AttemptDescriptorV2, DOM_V1L, V1L_CODE_SLOTS};
use validator::{BlockReport, LiveSwapSlot};
use cap_pt::{FrameType, allowed_rights, allowed_rights_spec, canonical_pte_spec,
             encode_canonical_pte, MAX_PFN_39};

verus! {
#[derive(Copy, Clone)]
enum Slot {
    Empty,
    Loading,
    Sealed { report: BlockReport, admitted: Ghost<LiveSwapSlot> },
}

pub struct V1LCodeCache {
    slots: [Slot; 8],
    linked: bool,
    mapped_chunk: Option<usize>,
    program_digest: [u8; 32],
    program_ver: u64,
    chunk_count: usize,
}

pub open spec fn matches_admission(r: BlockReport, s: LiveSwapSlot) -> bool {
    &&& s.spec_version() > 0
    &&& r.byte_len == s.spec_len()
    &&& r.insn_count == s.spec_insns()
    &&& r.digest == s.spec_hash()
    &&& r.sha256.words@ == s.spec_sha256().words@
    &&& !r.uses_avx2 && !s.spec_uses_avx2()
}

// Executable guards are also the three Gate 2b mutation targets.
#[inline]
fn can_begin_load(linked: bool, mapped: Option<usize>) -> (ok: bool)
    ensures ok <==> !linked && mapped.is_none(),
{
    !linked && mapped.is_none()
}

#[inline]
fn accept_seal(r: &BlockReport, s: &LiveSwapSlot) -> (ok: bool)
    ensures ok <==> matches_admission(*r,*s),
{
    s.active_version() > 0 && r.byte_len == s.active_len()
        && r.insn_count == s.active_insns() && r.digest == s.active_hash()
        && r.sha256.eq_digest(&s.active_sha256())
        && !r.uses_avx2 && !s.active_uses_avx2()
}

#[inline]
fn can_map_chunk(slot: &Slot) -> (ok: bool)
    ensures ok <==> *slot is Sealed,
{
    matches!(slot, Slot::Sealed { .. })
}

#[inline]
fn same_program(a: &[u8; 32], b: &[u8; 32]) -> (ok: bool)
    ensures ok <==> a@ == b@,
{
    let mut i = 0;
    while i < 32
        invariant i <= 32, forall|j:int| 0 <= j < i ==> a@[j] == b@[j],
        decreases 32-i,
    {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

pub open spec fn code_rights() -> cap_pt::Rights {
    allowed_rights_spec(cap_pt::View::Domain { dom: DOM_V1L }, FrameType::UserCode { dom: DOM_V1L })
}

impl V1LCodeCache {
    #[verifier::type_invariant]
    spec fn valid(self) -> bool {
        &&& self.chunk_count <= V1L_CODE_SLOTS
        &&& forall|i:int| 0 <= i < 8 ==> {
            let s = #[trigger] self.slots@[i];
            &&& (self.linked ==> !(s is Loading))
            &&& match s {
                Slot::Sealed { report, admitted } => i < self.chunk_count && matches_admission(report, admitted@),
                _ => true,
            }
        }
        &&& match self.mapped_chunk {
            None => true,
            Some(c) => self.linked && c < self.chunk_count && self.slots@[c as int] is Sealed,
        }
    }

    pub closed spec fn idle(self) -> bool { !self.linked && self.mapped_chunk.is_none() }
    pub closed spec fn loading(self, c: int) -> bool { self.slots@[c] is Loading }
    pub closed spec fn empty(self, c: int) -> bool { self.slots@[c] is Empty }
    pub closed spec fn sealed(self, c: int) -> bool { self.slots@[c] is Sealed }
    pub closed spec fn linked(self) -> bool { self.linked }
    pub closed spec fn mapped(self) -> Option<usize> { self.mapped_chunk }
    pub closed spec fn count(self) -> usize { self.chunk_count }
    pub closed spec fn bound(self, d: AttemptDescriptorV2) -> bool {
        self.program_digest@ == d.program_digest@ && self.program_ver == d.program_ver
    }
    pub closed spec fn authenticated(self, c: int) -> bool {
        match self.slots@[c] {
            Slot::Sealed {report, admitted} => matches_admission(report, admitted@),
            _ => false,
        }
    }

    // Projection of cache-backed leaves only. Non-code leaves are audited separately.
    pub closed spec fn cache_leaf(self, i: int) -> Option<usize> {
        if i == 0 && self.linked { self.mapped_chunk } else { None }
    }

    // V2a-c. The type invariant is checked at construction and at every update.
    pub proof fn lemma_resident_wx(tracked s: &V1LCodeCache, c: usize, i: int, j: int, k: usize)
        ensures
            c < 8 && s.loading(c as int) ==> s.idle(),
            s.mapped() == Some(c) ==> s.linked() && c < s.count()
                && s.sealed(c as int) && s.authenticated(c as int),
            s.cache_leaf(i) == Some(c) ==> i == 0 && s.mapped() == Some(c),
            s.cache_leaf(i) == Some(c) && s.cache_leaf(j) == Some(k) ==> i == j && c == k,
    {
        use_type_invariant(s);
    }

    // Boot starts in Loading, never Empty until the first scrub has been witnessed.
    #[inline]
    pub fn new() -> (s: Self)
        ensures s.idle(), forall|i:int| 0 <= i < 8 ==> s.loading(i),
    {
        Self { slots: [Slot::Loading; 8], linked: false, mapped_chunk: None,
            program_digest: [0; 32], program_ver: 0, chunk_count: 0 }
    }

    #[inline]
    pub fn configure(&mut self, digest: [u8; 32], version: u64, n: usize) -> (ok: bool)
        ensures ok ==> old(self).idle() && final(self).idle() && final(self).count() == n,
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if !can_begin_load(self.linked, self.mapped_chunk) || self.chunk_count != 0
            || n == 0 || n > V1L_CODE_SLOTS { return false; }
        let mut i = 0;
        while i < 8
            invariant i <= 8, *self == *old(self),
            decreases 8-i,
        {
            if !matches!(self.slots[i], Slot::Empty) { return false; }
            i += 1;
        }
        self.program_digest = digest;
        self.program_ver = version;
        self.chunk_count = n;
        true
    }

    #[inline]
    pub fn begin_load(&mut self, c: usize) -> (ok: bool)
        ensures ok ==> old(self).idle() && c < old(self).count() && old(self).empty(c as int)
                     && final(self).idle() && final(self).loading(c as int),
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if !can_begin_load(self.linked, self.mapped_chunk) || c >= self.chunk_count
            || !matches!(self.slots[c], Slot::Empty) { return false; }
        self.slots[c] = Slot::Loading;
        true
    }

    #[inline]
    pub fn seal(&mut self, c: usize, report: BlockReport, expected: &LiveSwapSlot) -> (ok: bool)
        ensures ok ==> old(self).idle() && old(self).loading(c as int)
            && final(self).authenticated(c as int) && matches_admission(report,*expected),
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if !can_begin_load(self.linked, self.mapped_chunk) || c >= self.chunk_count
            || !matches!(self.slots[c], Slot::Loading) || !accept_seal(&report,expected) {
            return false;
        }
        self.slots[c] = Slot::Sealed { report, admitted: Ghost(*expected) };
        true
    }

    #[inline]
    pub fn count_chunks(&self) -> (n: usize) ensures n == self.count(), n <= 8 {
        proof { use_type_invariant(self); }
        self.chunk_count
    }

    #[inline]
    pub fn report(&self, c: usize) -> (r: Option<BlockReport>)
        ensures r.is_some() <==> c < 8 && self.sealed(c as int),
    {
        if c >= 8 { return None; }
        match self.slots[c] {
            Slot::Sealed {report, ..} => Some(report),
            _ => None,
        }
    }

    #[inline]
    pub fn link(&mut self) -> (ok: bool)
        ensures ok ==> old(self).idle() && final(self).linked() && final(self).mapped().is_none(),
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if !can_begin_load(self.linked, self.mapped_chunk) { return false; }
        let mut i = 0;
        while i < 8
            invariant i <= 8, *self == *old(self),
                forall|j:int| 0 <= j < i ==> !(self.slots@[j] is Loading),
            decreases 8-i,
        {
            if matches!(self.slots[i], Slot::Loading) { return false; }
            i += 1;
        }
        self.linked = true;
        true
    }

    // V2d-e. This is the actual leaf word consumed by the HAL, not a model of the encoder.
    #[inline]
    pub fn map_chunk(&mut self, c: usize, d: &AttemptDescriptorV2) -> (pte: Option<u64>)
        ensures match pte {
            None => *final(self) == *old(self),
            Some(word) => {
                &&& old(self).linked() && old(self).bound(*d) && c < old(self).count()
                &&& old(self).sealed(c as int) && old(self).authenticated(c as int)
                &&& final(self).cache_leaf(0) == Some(c)
                &&& d.grant.dom_id == DOM_V1L && d.grant.code_pfn + c < MAX_PFN_39
                &&& word == canonical_pte_spec((d.grant.code_pfn + c) as u64, code_rights())
                &&& word & cap_pt::PTE_RW == 0 && word & cap_pt::PTE_P == cap_pt::PTE_P
            }
        },
    {
        proof { use_type_invariant(&*self); }
        if !self.linked || c >= V1L_CODE_SLOTS || !can_map_chunk(&self.slots[c])
            || c >= self.chunk_count || d.program_ver != self.program_ver
            || !same_program(&d.program_digest, &self.program_digest)
            || d.grant.dom_id != DOM_V1L || d.grant.code_pfn > MAX_PFN_39 - 8 {
            return None;
        }
        let view = cap_pt::View::Domain { dom: DOM_V1L };
        let ft = FrameType::UserCode { dom: DOM_V1L };
        proof { cap_pt::lemma_global_wx(view,ft); }
        let pte = encode_canonical_pte(d.grant.code_pfn + c as u64, allowed_rights(view, ft));
        assert(self.authenticated(c as int));
        assert(self.bound(*d));
        assert(code_rights().executable && code_rights().present && !code_rights().writable);
        assert(d.grant.code_pfn + c < MAX_PFN_39);
        assert(pte == canonical_pte_spec((d.grant.code_pfn + c) as u64, code_rights()));
        assert(pte & cap_pt::PTE_RW == 0);
        assert(pte & cap_pt::PTE_P == cap_pt::PTE_P);
        self.mapped_chunk = Some(c);
        assert(self.cache_leaf(0) == Some(c));
        Some(pte)
    }

    #[inline]
    pub fn unlink(&mut self)
        ensures final(self).idle(), final(self).count() == old(self).count(),
    {
        proof { use_type_invariant(&*self); }
        self.mapped_chunk = None;
        self.linked = false;
    }

    #[inline]
    pub fn begin_unload(&mut self) -> (ok: bool)
        ensures ok ==> old(self).idle() && final(self).idle()
                && forall|i:int| 0 <= i < 8 ==> final(self).loading(i),
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if !can_begin_load(self.linked, self.mapped_chunk) { return false; }
        self.slots = [Slot::Loading; 8];
        self.chunk_count = 0;
        self.program_ver = 0;
        self.program_digest = [0; 32];
        true
    }

    #[inline]
    pub fn finish_unload(&mut self, scrubbed: &[bool; 8]) -> (ok: bool)
        ensures ok ==> old(self).idle() && final(self).idle() && final(self).count() == 0
            && forall|i:int| 0 <= i < 8 ==> old(self).loading(i) && scrubbed@[i] && final(self).empty(i),
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if !can_begin_load(self.linked, self.mapped_chunk) || self.chunk_count != 0 { return false; }
        let mut i = 0;
        while i < 8
            invariant i <= 8, *self == *old(self),
                forall|j:int| 0 <= j < i ==> (#[trigger] self.slots@[j] is Loading),
                forall|j:int| 0 <= j < i ==> #[trigger] scrubbed@[j],
            decreases 8-i,
        {
            if !matches!(self.slots[i], Slot::Loading) || !scrubbed[i] { return false; }
            i += 1;
        }
        assert forall|j:int| 0 <= j < 8 implies old(self).loading(j) && scrubbed@[j] by {
            assert(self.slots@[j] is Loading);
        }
        self.slots = [Slot::Empty; 8];
        true
    }
}
}
}
