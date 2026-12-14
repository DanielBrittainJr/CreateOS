//! Stage 10A. Theorems concern the IR, page model and modeled x86 runs.
//! Physical mapping, actual execution, lease expiry and page erasure remain HAL duties.
#![no_std]
extern crate cap_pt;
extern crate sha256;
extern crate validator;
extern crate validator_v2;
extern crate beat_pub;
extern crate beat_pub_v2;
use vstd::prelude::*;

verus! {
pub const DOM_V1_RO_OWNER: u16 = cap_pt::MAX_DOMAINS;
}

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
        if lo <= a.base_pfn as u64 && (a.base_pfn as u64) < min { best = i; min = a.base_pfn as u64; }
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

// Keep the same four private intervals in both lists. Each selected
// pool interval has the original frame number and kind.
pub open spec fn half(g: AttemptPageGrantV2, write: bool) -> AttemptPageGrantV2 {
    if write { AttemptPageGrantV2 { ro_in_count: 0, ..g } }
    else { AttemptPageGrantV2 { rw_out_count: 0, declared_out_count: 0, ..g } }
}

pub fn select_half(g: &AttemptPageGrantV2, write: bool) -> (h: AttemptPageGrantV2)
    ensures h == half(*g,write),
{
    if write { AttemptPageGrantV2 { ro_in_count: 0, ..*g } }
    else { AttemptPageGrantV2 { rw_out_count: 0, declared_out_count: 0, ..*g } }
}

pub proof fn project(g: AttemptPageGrantV2, write: bool, geom: PoolGeom)
    requires counts(g), layout(geom,g), bounded(g), spec_ranges_disjoint(g),
    ensures counts(half(g,write)), layout(geom,half(g,write)), bounded(half(g,write)),
        spec_ranges_disjoint(half(g,write)), total(half(g,write)) <= 20,
{
    let h = half(g,write);
    assert forall|i: int| 0 <= i < total(h) implies
        in_bounds(#[trigger] interval(h,i)) && shaped(geom,interval(h,i),i) by {
        let j = if write && i >= 4 { i + g.ro_in_count } else { i };
        assert(interval(h,i) == interval(g,j));
        assert(shaped(geom,interval(g,j),j));
    }
    assert forall|i:int,j:int| 0 <= i < j < total(h) implies
        apart(#[trigger] interval(h,i),#[trigger] interval(h,j)) by {
        let a = if write && i >= 4 { i + g.ro_in_count } else { i };
        let b = if write && j >= 4 { j + g.ro_in_count } else { j };
        assert(apart(interval(g,a),interval(g,b)));
    }
}

pub fn build_attempt_regionlist_v2(cap: &AttemptCapV2, write: bool) -> (res: Option<RegionList>)
    ensures res.is_some(), spec_rl_matches_grant_v2(&res->Some_0,half(cap.spec_grant(),write)),
        res->Some_0.len_spec() <= total(half(cap.spec_grant(),write)) <= 20,
        res->Some_0.len_spec() + 8 + 1 <= 29 <= cap_pt::MAX_REGIONS,
{
    let selected = select_half(cap.grant(),write);
    let g = &selected;
    proof { lemma_cap_v2_valid(cap); project(cap.spec_grant(),write,cap.spec_geom()); progress(*g,total(*g),0,0,0); }
    let mut rl = RegionList::new();
    let mut lo = 0u64;
    let n = 4 + g.ro_in_count + g.rw_out_count;
    loop
        invariant rl.max_end_spec() == lo, *g == half(cap.spec_grant(),write), n == total(*g) <= 20,
            counts(*g), layout(cap.spec_geom(),*g), bounded(*g), spec_ranges_disjoint(*g), g.dom_id == DOM_V1L,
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
        let hi = a.base_pfn as u64 + a.page_count as u64;
        proof { progress(*g,total(*g),lo,hi,i as int); }
        let dom = g.dom_id;
        let readers_mask = 1u64 << (dom as u64);
        let ft = if i == 0 { FrameType::UserCode { dom } }
            else if i == 1 || (4 <= i && i < 4+g.ro_in_count) {
                FrameType::Column { owner: DOM_V1_RO_OWNER, readers_mask }
            } else if i == 2 { FrameType::UserStack { dom } }
            else { FrameType::Column { owner: dom, readers_mask } };
        assert(ft == kind(*g,i as int));
        if !rl.add_region(a.base_pfn as u64,hi,ft) { return None; }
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
    pub kpti: [u32; 7],
    pub tables: u32,
}

pub open spec fn slots(g: Option<&AttemptPageGrantV2>) -> int {
    match g {
        None => 8,
        Some(a) => if counts(*a) && a.dom_id == beat_pub_v2::DOM_V1L { 8 + total(*a) } else { 0 },
    }
}

#[inline]
fn slot_count(g: Option<&AttemptPageGrantV2>) -> (n: usize)
    ensures n == slots(g), n <= 44,
{
    match g {
        None => 8,
        Some(a) => {
            if a.dom_id != beat_pub_v2::DOM_V1L || a.ro_in_count > 16 || a.rw_out_count > 16
                || a.ro_in_count + a.rw_out_count > 32
                || a.declared_out_count > 16 || a.declared_out_count > a.rw_out_count
                || a.expected_nrows > 4096 { return 0; }
            12 + a.ro_in_count + a.rw_out_count
        },
    }
}

pub open spec fn span(s: &StaticFrames, g: Option<&AttemptPageGrantV2>, i: int)
    -> (PageRange, FrameType)
{
    if i < 7 {
        (PageRange { elem: beat_pub_v2::ElemType::I64, base_pfn: s.kpti@[i], page_count: 1 },
         if i == 0 { FrameType::KptiText } else if i < 3 { FrameType::KptiRo }
         else { FrameType::KptiRw })
    } else if i == 7 {
        (PageRange { elem: beat_pub_v2::ElemType::I64, base_pfn: s.tables, page_count: 11 }, FrameType::PageTable)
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
        (PageRange { elem: beat_pub_v2::ElemType::I64, base_pfn: s.kpti[i], page_count: 1 },
         if i == 0 { FrameType::KptiText } else if i < 3 { FrameType::KptiRo }
         else { FrameType::KptiRw })
    } else if i == 7 {
        (PageRange { elem: beat_pub_v2::ElemType::I64, base_pfn: s.tables, page_count: 11 }, FrameType::PageTable)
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
        if p >= r.base_pfn as u64 && p - (r.base_pfn as u64) < r.page_count as u64 { return ft; }
    }
    FrameType::Unused
}

// A2. Above the chosen slot every later interval misses the frame.
// The proof does not rely on an ordering between the two halves.
proof fn at_region(s: &StaticFrames, g: &AttemptPageGrantV2, i: int, n: int, p: u64)
    requires counts(*g), g.dom_id == beat_pub_v2::DOM_V1L,
        beat_pub_v2::spec_ranges_disjoint(*g), 4 <= i < n <= total(*g), inside(interval(*g,i),p),
    ensures prefix(s,Some(g),8+n,p) == super::grant::kind(*g,i),
    decreases n-i,
{
    assert(span(s,Some(g),8+n-1) == (interval(*g,n-1),super::grant::kind(*g,n-1)));
    if i < n-1 {
        assert(beat_pub_v2::apart(interval(*g,i),interval(*g,n-1)));
        at_region(s,g,i,n-1,p);
    }
}

pub proof fn lemma_a2_half_agrees(s: &StaticFrames, g: &AttemptPageGrantV2, h: &AttemptPageGrantV2,
    geom: beat_pub_v2::PoolGeom, write: bool, i: int, p: u64)
    requires counts(*g), g.dom_id == beat_pub_v2::DOM_V1L, beat_pub_v2::layout(geom,*g),
        beat_pub_v2::bounded(*g), beat_pub_v2::spec_ranges_disjoint(*g),
        *h == super::grant::half(*g,write), 4 <= i < total(*h), inside(interval(*h,i),p),
    ensures spec_v1l_ft(s,Some(h),p) == spec_v1l_ft(s,Some(g),p),
{
    super::grant::project(*g,write,geom);
    let j = if write { i+g.ro_in_count } else { i };
    assert(interval(*h,i) == interval(*g,j));
    at_region(s,h,i,total(*h),p);
    at_region(s,g,j,total(*g),p);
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
        let Some(end) = (spare.base_pfn as u64).checked_add(spare.page_count as u64) else { return false; };
        if !rl.add_region(spare.base_pfn as u64,end,FrameType::Unused) { return false; }
    }
    let mut i = 0usize;
    while i < count
        invariant i <= count == slots(g),
            forall|p: u64| #[trigger] rl.ft_at(p) == prefix(s,g,i as int,p),
        decreases count-i,
    {
        let (r, ft) = slot(s,g,i);
        let Some(end) = (r.base_pfn as u64).checked_add(r.page_count as u64) else { return false; };
        if !rl.add_region(r.base_pfn as u64,end,ft) { return false; }
        assert forall|p: u64| #[trigger] rl.ft_at(p) == prefix(s,g,i+1,p) by {
            if inside(r,p) { assert(rl.ft_at(p) == ft); }
        }
        i += 1;
    }
    true
}
}
}

// The HAL owns a single instance. The proof covers every successful transition.
// Physical sealing, the validator's input slice and scrub readback are HAL witnesses.
pub mod resident {
use vstd::prelude::*;
use beat_pub_v2::{AttemptDescriptorV2, DOM_V1L, V1L_CODE_SLOTS};
use validator::BlockReport;
use validator_v2::LiveSwapSlotV2;
use cap_pt::{FrameType, allowed_rights, allowed_rights_spec, canonical_pte_spec,
             encode_canonical_pte, MAX_PFN_39};

verus! {
#[derive(Copy, Clone)]
enum Slot {
    Empty,
    Loading,
    Sealed { report: BlockReport, admitted: Ghost<LiveSwapSlotV2> },
}

pub struct V1LCodeCache {
    slots: [Slot; 8],
    linked: bool,
    mapped_chunk: Option<usize>,
    program_digest: [u8; 32],
    program_ver: u64,
    chunk_count: usize,
}

pub open spec fn matches_admission(r: BlockReport, s: LiveSwapSlotV2) -> bool {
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
fn accept_seal(r: &BlockReport, s: &LiveSwapSlotV2) -> (ok: bool)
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
    pub fn seal(&mut self, c: usize, report: BlockReport, expected: &LiveSwapSlotV2) -> (ok: bool)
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
            || d.grant.dom_id != DOM_V1L || d.grant.code_pfn as u64 > MAX_PFN_39 - 8 {
            return None;
        }
        let view = cap_pt::View::Domain { dom: DOM_V1L };
        let ft = FrameType::UserCode { dom: DOM_V1L };
        proof { cap_pt::lemma_global_wx(view,ft); }
        let pte = encode_canonical_pte(d.grant.code_pfn as u64 + c as u64, allowed_rights(view, ft));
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
