//! Stage 10A. Metadata only. Physical page contents, mapping and the final
//! hardware pointer swap belong to the HAL. All intervals are half open.
#![no_std]

extern crate beat_pub;
extern crate cap_pt;

use cap_pt::MAX_PFN_39;
use vstd::prelude::*;

verus! {
pub const DOM_V1L: u16 = 5;
pub const V1L_BLOCK_PAGES: u64 = 8;
pub const V1L_BLOCKS: usize = 48;
// code_pfn is the first frame of a single, contiguous executable interval.
pub const V1L_CODE_SLOTS: usize = 8;
pub const V1L_SNAP_SLOTS: usize = 2;
pub const MAX_SNAP_BLOCKS: usize = 16;
pub const MAX_DECLARED_OUT: usize = MAX_SNAP_BLOCKS;
pub const MAX_RO_RANGES: usize = 16;
pub const MAX_RW_RANGES: usize = 16;
pub const MAX_LOGICAL_REGIONS: usize = 32;
pub const I64_ROWS_PER_PAGE: u64 = 512;
pub const MAX_V1L_ROWS: usize = 4096;
pub const BIT_SNAP0: u8 = 1;
pub const BIT_SNAP1: u8 = 2;
pub const BIT_CAND: u8 = 4;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum ElemType { I64, U32, U8 }

pub open spec fn elem_bytes(t: ElemType) -> int {
    match t { ElemType::I64 => 8, ElemType::U32 => 4, ElemType::U8 => 1 }
}

// Keep the width cases linear even for symbolic row counts.
pub open spec fn used_bytes(n: int, t: ElemType) -> int {
    match t { ElemType::I64 => 8*n, ElemType::U32 => 4*n, ElemType::U8 => n }
}

impl ElemType {
    pub fn bytes(self) -> (n: usize) ensures n == elem_bytes(self), 1 <= n <= 8 {
        match self { ElemType::I64 => 8, ElemType::U32 => 4, ElemType::U8 => 1 }
    }
}

pub fn prefix_bytes(n: usize, t: ElemType) -> (size: usize)
    ensures n<=MAX_V1L_ROWS ==> size == used_bytes(n as int,t) && size == n * elem_bytes(t) && size <= 32768,
        n>MAX_V1L_ROWS ==> size==0,
{
    if n>MAX_V1L_ROWS {return 0;}
    match t { ElemType::I64 => 8*n, ElemType::U32 => 4*n, ElemType::U8 => n }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct CarryActive { pub src_out_idx: u8 }

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct CarryList {
    pub count: u8,
    pub entries: [CarryActive; 16],
}
pub const EMPTY_CARRY: CarryActive = CarryActive { src_out_idx: 0 };
pub const NO_CARRY: CarryList = CarryList { count: 0, entries: [EMPTY_CARRY, EMPTY_CARRY, EMPTY_CARRY, EMPTY_CARRY, EMPTY_CARRY, EMPTY_CARRY, EMPTY_CARRY, EMPTY_CARRY, EMPTY_CARRY, EMPTY_CARRY, EMPTY_CARRY, EMPTY_CARRY, EMPTY_CARRY, EMPTY_CARRY, EMPTY_CARRY, EMPTY_CARRY] };

// The locked 39-bit physical address limit needs only 27 PFN bits.
// Widen before arithmetic, especially when converting back to a byte address.
#[derive(Copy, Clone, PartialEq, Eq)]
#[repr(align(8))]
pub struct PageRange {
    pub elem: ElemType,
    pub base_pfn: u32,
    pub page_count: u16,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct PoolGeom {
    pub base_pfn: u64,
    pub blocks: usize,
    pub block_pages: u64,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct AttemptPageGrantV2 {
    pub dom_id: u16,
    pub code_pfn: u32,
    pub stack_pfn: u32,
    pub ctx_pfn: u32,
    pub scalar_out_pfn: u32,
    pub ro_in: [PageRange; 16],
    pub ro_in_count: usize,
    pub rw_out: [PageRange; 16],
    pub rw_out_count: usize,
    pub declared_out_count: usize,
    // Legacy loop count echoed at exit. Each mapped capacity is independent.
    pub expected_nrows: usize,
    pub region_lens: [u16; 32],
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct AttemptDescriptorV2 {
    pub beat_id: u64,
    pub program_ver: u64,
    pub program_digest: [u8; 32],
    pub base_version: u64,
    pub carry: CarryList,
    pub ro_mask: u32,
    pub rw_mask: u32,
    pub grant: AttemptPageGrantV2,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum PubErrV2 {
    InvalidDomain, InvalidCount, InvalidPageBounds, RangeShape, PageOverlap,
    LenMismatch, BlockBusy, AttemptAlreadyActive, BaseMismatch, VersionOverflow,
    CapNotPending, PinBusy, PinMismatch, NoFreeLeaseSlot, AuthorityContended,
}

pub open spec fn geometry(h: PoolGeom) -> bool {
    h.blocks == 48 && h.block_pages == 8 && h.base_pfn >= beat_pub::KERNEL_RESERVED_TOP_PFN
        && h.base_pfn + 384 <= MAX_PFN_39
}

pub open spec fn counts(g: AttemptPageGrantV2) -> bool {
    &&& g.ro_in_count <= MAX_RO_RANGES
        && g.rw_out_count <= MAX_RW_RANGES
        && g.ro_in_count + g.rw_out_count <= MAX_LOGICAL_REGIONS
    &&& g.declared_out_count <= MAX_DECLARED_OUT && g.declared_out_count <= g.rw_out_count
    &&& g.expected_nrows <= MAX_V1L_ROWS
}

pub open spec fn total(g: AttemptPageGrantV2) -> int { 4 + g.ro_in_count + g.rw_out_count }

pub open spec fn interval(g: AttemptPageGrantV2, i: int) -> PageRange {
    if i < 4 {
        PageRange { elem: ElemType::I64, base_pfn: if i == 0 { g.code_pfn } else if i == 1 { g.ctx_pfn }
            else if i == 2 { g.stack_pfn } else { g.scalar_out_pfn },
            page_count: if i == 0 { V1L_CODE_SLOTS as u16 } else { 1 } }
    } else if i < 4 + g.ro_in_count { g.ro_in@[i-4] }
    else { g.rw_out@[i-4-g.ro_in_count] }
}

pub fn range_at(g: &AttemptPageGrantV2, i: usize) -> (a: Option<PageRange>)
    ensures counts(*g) && i < total(*g) ==> a == Some(interval(*g, i as int)),
{
    if i < 4 {
        Some(PageRange { elem: ElemType::I64, base_pfn: if i == 0 { g.code_pfn } else if i == 1 { g.ctx_pfn }
            else if i == 2 { g.stack_pfn } else { g.scalar_out_pfn },
            page_count: if i == 0 { V1L_CODE_SLOTS as u16 } else { 1 } })
    } else if i-4 < g.ro_in_count {
        if i-4 < MAX_RO_RANGES { Some(g.ro_in[i-4]) } else { None }
    } else if i-4-g.ro_in_count < MAX_RW_RANGES && i-4-g.ro_in_count < g.rw_out_count {
        Some(g.rw_out[i-4-g.ro_in_count])
    } else { None }
}

pub open spec fn inside(a: PageRange, p: u64) -> bool {
    a.base_pfn <= p < a.base_pfn + a.page_count
}

pub open spec fn in_bounds(a: PageRange) -> bool {
    a.base_pfn >= 0x100 && a.base_pfn + a.page_count <= MAX_PFN_39
}

pub open spec fn block(h: PoolGeom, a: PageRange) -> int { (a.base_pfn - h.base_pfn) / 8 }

pub open spec fn aligned(h: PoolGeom, a: PageRange) -> bool {
    1 <= a.page_count <= 8 && 0 <= block(h,a) < 48 && a.base_pfn == h.base_pfn + 8*block(h,a)
}

pub open spec fn shaped(h: PoolGeom, a: PageRange, i: int) -> bool {
    if i < 4 { a.base_pfn + a.page_count <= h.base_pfn || a.base_pfn >= h.base_pfn + 384 }
    else { aligned(h,a) }
}

pub open spec fn apart(a: PageRange, b: PageRange) -> bool {
    a.base_pfn + a.page_count <= b.base_pfn || b.base_pfn + b.page_count <= a.base_pfn
}

pub open spec fn bounded(g: AttemptPageGrantV2) -> bool {
    forall|i: int| 0 <= i < total(g) ==> in_bounds(#[trigger] interval(g,i))
}

pub open spec fn layout(h: PoolGeom, g: AttemptPageGrantV2) -> bool {
    geometry(h) && forall|i: int| 0 <= i < total(g) ==> shaped(h, #[trigger] interval(g,i), i)
}

pub open spec fn spec_ranges_disjoint(g: AttemptPageGrantV2) -> bool {
    forall|i: int, j: int| 0 <= i < j < total(g) ==> apart(#[trigger] interval(g,i),#[trigger] interval(g,j))
}

pub open spec fn marked(mask: u32, r: int) -> bool {
    ((mask >> (r as u32)) & 1u32) != 0
}

pub open spec fn rank(mask: u32, r: int) -> int
    decreases r,
{
    if r <= 0 { 0 } else { rank(mask,r-1) + if marked(mask,r-1) { 1int } else { 0int } }
}

pub open spec fn mapped_range(d: AttemptDescriptorV2, r: int) -> PageRange {
    if marked(d.ro_mask,r) { d.grant.ro_in@[rank(d.ro_mask,r)] }
    else { d.grant.rw_out@[rank(d.rw_mask,r)] }
}

pub open spec fn pages_for(n: usize, t: ElemType) -> int {
    if n == 0 { 1 } else { (used_bytes(n as int,t) + 4095) / 4096 }
}

pub fn pages_for_len(n: usize, t: ElemType) -> (pages: u16)
    ensures n<=MAX_V1L_ROWS ==> pages == pages_for(n,t) && 1 <= pages <= 8
            && used_bytes(n as int,t) <= pages * 4096,
        n>MAX_V1L_ROWS ==> pages==0,
{
    if n>MAX_V1L_ROWS {return 0;}
    if n == 0 { 1 } else { ((prefix_bytes(n,t) + 4095) / 4096) as u16 }
}

// A published view exposes the canonical prefix. The owner table still
// reserves the complete pool block indexed by the unchanged base PFN.
pub open spec fn published_prefix(a: PageRange, n: usize) -> PageRange {
    PageRange { elem: a.elem, base_pfn: a.base_pfn, page_count: pages_for(n,a.elem) as u16 }
}

// Inverse of rank on the set bits. Sparse RO and RW masks use the same order.
pub open spec fn spec_region_of(mask: u32, i: int) -> int {
    choose|r: int| 0 <= r < 32 && marked(mask,r) && rank(mask,r) == i
}

proof fn rank_order(mask: u32, a: int, b: int)
    requires 0 <= a < b <= 32, marked(mask,a),
    ensures rank(mask,a) < rank(mask,b),
    decreases b-a,
{
    if a+1 < b { rank_order(mask,a,b-1); }
}

pub proof fn lemma_region_of(mask: u32, r: int)
    requires 0 <= r < 32, marked(mask,r),
    ensures spec_region_of(mask,rank(mask,r)) == r,
{
    let i = rank(mask,r);
    assert(exists|k: int| 0 <= k < 32 && marked(mask,k) && rank(mask,k) == i);
    let k = spec_region_of(mask,i);
    if k < r { rank_order(mask,k,r); }
    if r < k { rank_order(mask,r,k); }
}

// Total even for malformed ordinals. Index 32 is never a mapped region.
pub fn region_of(mask: u32, i: usize) -> (r: usize)
    ensures r <= 32,
        i < rank(mask,32) ==> r < 32 && marked(mask,r as int)
            && rank(mask,r as int) == i && r == spec_region_of(mask,i as int),
        r == 32 ==> i >= rank(mask,32),
{
    let mut r = 0usize;
    let mut k = 0usize;
    while r < 32
        invariant r <= 32, k <= r, k <= i, k == rank(mask,r as int),
        decreases 32-r,
    {
        if (mask >> (r as u32)) & 1 != 0 {
            if k == i {
                proof { lemma_region_of(mask,r as int); }
                return r;
            }
            k += 1;
        }
        r += 1;
    }
    32
}

pub open spec fn len_ok(d: AttemptDescriptorV2, r: int) -> bool {
    let g = d.grant;
    let lens = g.region_lens@[r];
    if marked(d.ro_mask,r) || marked(d.rw_mask,r) {
        &&& !(marked(d.ro_mask,r) && marked(d.rw_mask,r))
        &&& if marked(d.ro_mask,r) { 0 <= rank(d.ro_mask,r) < g.ro_in_count }
            else { 0 <= rank(d.rw_mask,r) < g.rw_out_count }
        &&& lens <= MAX_V1L_ROWS
        &&& mapped_range(d,r).page_count == pages_for(lens as usize,mapped_range(d,r).elem)
        &&& used_bytes(lens as int,mapped_range(d,r).elem) <= mapped_range(d,r).page_count * 4096
    } else { lens == 0 }
}

pub open spec fn lengths(d: AttemptDescriptorV2) -> bool {
    &&& d.ro_mask & d.rw_mask == 0
    &&& rank(d.ro_mask,32) == d.grant.ro_in_count
    &&& rank(d.rw_mask,32) == d.grant.rw_out_count
    &&& forall|r: int| 0 <= r < 32 ==> len_ok(d,r)
}

// The seventh check (BlockBusy) depends on the publisher's current owner table.
pub open spec fn spec_layout_v2_err(h: PoolGeom, d: AttemptDescriptorV2) -> Option<PubErrV2> {
    let g = d.grant;
    if g.dom_id != DOM_V1L { Some(PubErrV2::InvalidDomain) }
    else if !counts(g) { Some(PubErrV2::InvalidCount) }
    else if !bounded(g) { Some(PubErrV2::InvalidPageBounds) }
    else if !layout(h,g) { Some(PubErrV2::RangeShape) }
    else if !spec_ranges_disjoint(g) { Some(PubErrV2::PageOverlap) }
    else if !lengths(d) { Some(PubErrV2::LenMismatch) }
    else { None }
}

pub open spec fn spec_grant_v2_valid(h: PoolGeom, d: AttemptDescriptorV2) -> bool {
    spec_layout_v2_err(h,d) == None
}

pub fn check_geom(h: PoolGeom) -> (ok: bool)
    ensures ok == geometry(h),
{
    h.blocks == 48 && h.block_pages == 8 && h.base_pfn >= 0x100 && h.base_pfn <= MAX_PFN_39-384
}

pub fn block_id(h: PoolGeom, a: PageRange) -> (m: Option<u8>)
    ensures m.is_some() == aligned(h,a), m.is_some() ==> m.unwrap() == block(h,a),
{
    if a.page_count == 0 || a.page_count > 8 || (a.base_pfn as u64) < h.base_pfn { return None; }
    let k = (a.base_pfn as u64 - h.base_pfn)/8;
    if k >= 48 || h.base_pfn + 8*k != a.base_pfn as u64 { None } else { Some(k as u8) }
}

fn check_bounds(g: &AttemptPageGrantV2) -> (ok: bool)
    requires counts(*g),
    ensures ok == bounded(*g),
{
    let mut i = 0usize;
    while i < 4 + g.ro_in_count + g.rw_out_count
        invariant counts(*g), i <= total(*g),
            forall|k: int| 0 <= k < i ==> in_bounds(#[trigger] interval(*g,k)),
        decreases total(*g)-i,
    {
        let a = range_at(g,i).unwrap();
        if a.base_pfn < 0x100 || a.base_pfn as u64 > MAX_PFN_39 - a.page_count as u64 { return false; }
        i += 1;
    }
    true
}

fn check_layout(h: PoolGeom, g: &AttemptPageGrantV2) -> (ok: bool)
    requires counts(*g),
    ensures ok == layout(h,*g),
{
    if !check_geom(h) { return false; }
    let mut i = 0usize;
    while i < 4 + g.ro_in_count + g.rw_out_count
        invariant geometry(h), counts(*g), i <= total(*g),
            forall|k: int| 0 <= k < i ==> shaped(h, #[trigger] interval(*g,k), k),
        decreases total(*g)-i,
    {
        let a = range_at(g,i).unwrap();
        if i < 4 {
            if (a.base_pfn as u64) < h.base_pfn + 384 && (a.base_pfn as u64 >= h.base_pfn
                || h.base_pfn - (a.base_pfn as u64) < a.page_count as u64) { return false; }
        } else if block_id(h,a).is_none() { return false; }
        i += 1;
    }
    true
}

fn ranges_disjoint(g: &AttemptPageGrantV2) -> (ok: bool)
    requires counts(*g), bounded(*g),
    ensures ok == spec_ranges_disjoint(*g),
{
    let n = 4 + g.ro_in_count + g.rw_out_count;
    let mut i = 0usize;
    while i < n
        invariant counts(*g), bounded(*g), i <= n == total(*g),
            forall|x: int,y: int| 0 <= x < i && x < y < n ==> apart(interval(*g,x),interval(*g,y)),
        decreases n-i,
    {
        let a = range_at(g,i).unwrap();
        let mut j = i + 1;
        while j < n
            invariant i < j <= n == total(*g), counts(*g), bounded(*g), a == interval(*g,i as int),
                forall|y: int| i < y < j ==> apart(a, #[trigger] interval(*g,y)),
            decreases n-j,
        {
            let b = range_at(g,j).unwrap();
            if !(a.base_pfn as u64 + a.page_count as u64 <= b.base_pfn as u64 ||
                b.base_pfn as u64 + b.page_count as u64 <= a.base_pfn as u64) { return false; }
            j += 1;
        }
        i += 1;
    }
    true
}

pub fn validate_grant_v2(h: PoolGeom, d: &AttemptDescriptorV2) -> (res: Result<(), PubErrV2>)
    ensures match res { Ok(()) => spec_grant_v2_valid(h,*d), Err(e) => spec_layout_v2_err(h,*d) == Some(e) },
{
    let g = &d.grant;
    if g.dom_id != DOM_V1L { return Err(PubErrV2::InvalidDomain); }
    if g.ro_in_count > MAX_RO_RANGES || g.rw_out_count > MAX_RW_RANGES || g.ro_in_count + g.rw_out_count > 32
        || g.declared_out_count > MAX_DECLARED_OUT || g.declared_out_count > g.rw_out_count
        || g.expected_nrows > 4096 { return Err(PubErrV2::InvalidCount); }
    if !check_bounds(g) { return Err(PubErrV2::InvalidPageBounds); }
    if !check_layout(h,g) { return Err(PubErrV2::RangeShape); }
    if !ranges_disjoint(g) { return Err(PubErrV2::PageOverlap); }
    if d.ro_mask & d.rw_mask != 0 { return Err(PubErrV2::LenMismatch); }
    let mut r = 0usize;
    let mut ro = 0usize;
    let mut rw = 0usize;
    while r < 32
        invariant g == &d.grant, counts(*g), g.dom_id == DOM_V1L, bounded(*g), layout(h,*g),
            spec_ranges_disjoint(*g), r <= 32, ro <= g.ro_in_count, rw <= g.rw_out_count,
            ro == rank(d.ro_mask,r as int), rw == rank(d.rw_mask,r as int),
            forall|k: int| 0 <= k < r ==> len_ok(*d,k),
        decreases 32-r,
    {
        let a = ((d.ro_mask >> (r as u32)) & 1) != 0;
        let b = ((d.rw_mask >> (r as u32)) & 1) != 0;
        let lens = g.region_lens[r] as usize;
        assert(lengths(*d) ==> len_ok(*d,r as int));
        if a || b {
            if a && b {

                return Err(PubErrV2::LenMismatch);
            }
            let rg = if a {
                if ro >= g.ro_in_count { return Err(PubErrV2::LenMismatch); }
                let v = g.ro_in[ro]; ro += 1; v
            } else {
                if rw >= g.rw_out_count { return Err(PubErrV2::LenMismatch); }
                let v = g.rw_out[rw]; rw += 1; v
            };
            if lens > MAX_V1L_ROWS { return Err(PubErrV2::LenMismatch); }
            let pages = pages_for_len(lens,rg.elem);
            if rg.page_count != pages { return Err(PubErrV2::LenMismatch); }
        } else if lens != 0 { return Err(PubErrV2::LenMismatch); }
        assert(len_ok(*d,r as int));
        r += 1;
    }
    if ro != g.ro_in_count || rw != g.rw_out_count { return Err(PubErrV2::LenMismatch); }
    Ok(())
}

pub proof fn lemma_lens_within_pages(d: AttemptDescriptorV2, r: int, i: int)
    requires lengths(d), 0 <= r < 32, marked(d.ro_mask,r) || marked(d.rw_mask,r),
        0 <= i < d.grant.region_lens@[r],
    ensures ({
        let a = mapped_range(d,r);
        let start = used_bytes(i,a.elem);
        &&& 0 <= start && start + elem_bytes(a.elem) <= a.page_count * 4096
        &&& start / 4096 < a.page_count
        &&& start % 4096 + elem_bytes(a.elem) <= 4096
    }),
{
    assert(len_ok(d,r));
    match mapped_range(d,r).elem { ElemType::I64 => {}, ElemType::U32 => {}, ElemType::U8 => {} }
}

pub open spec fn contains_page(rs: Seq<PageRange>, n: int, p: u64) -> bool {
    exists|i: int| 0 <= i < n && inside(#[trigger] rs[i],p)
}

}
