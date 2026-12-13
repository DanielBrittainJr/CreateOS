//! Stage 10A. Metadata only. Physical page contents, mapping and the final
//! hardware pointer swap belong to the HAL. All intervals are half open.
#![no_std]

extern crate beat_pub;
extern crate cap_pt;

use cap_pt::{Rights, MAX_PFN_39, unmapped_rights};
use core::sync::atomic::{AtomicU64, Ordering};
use vstd::prelude::*;

verus! {
pub const DOM_V1L: u16 = 5;
pub const V1L_BLOCK_PAGES: u64 = 8;
pub const V1L_BLOCKS: usize = 28;
// code_pfn is the first frame of a single, contiguous executable interval.
pub const V1L_CODE_SLOTS: usize = 8;
pub const V1L_SNAP_SLOTS: usize = 2;
pub const MAX_DECLARED_OUT: usize = 8;
pub const MAX_RO_RANGES: usize = 8;
pub const MAX_RW_RANGES: usize = 12;
pub const MAX_LOGICAL_REGIONS: usize = 16;
pub const ROWS_PER_PAGE: u64 = 512;
pub const MAX_V1L_ROWS: usize = 4096;
pub const OWNER_FREE: u8 = 0;
pub const OWNER_SNAP0: u8 = 1;
pub const OWNER_SNAP1: u8 = 2;
pub const OWNER_CAND: u8 = 3;

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct PageRange {
    pub base_pfn: u64,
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
    pub code_pfn: u64,
    pub stack_pfn: u64,
    pub ctx_pfn: u64,
    pub scalar_out_pfn: u64,
    pub ro_in: [PageRange; 8],
    pub ro_in_count: usize,
    pub rw_out: [PageRange; 12],
    pub rw_out_count: usize,
    pub declared_out_count: usize,
    // Legacy loop count echoed at exit. Each mapped capacity is independent.
    pub expected_nrows: usize,
    pub region_lens: [usize; 16],
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct AttemptDescriptorV2 {
    pub beat_id: u64,
    pub program_ver: u64,
    pub program_digest: [u8; 32],
    pub base_version: u64,
    pub ro_mask: u16,
    pub rw_mask: u16,
    pub grant: AttemptPageGrantV2,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum PubErrV2 {
    InvalidDomain, InvalidCount, InvalidPageBounds, RangeShape, PageOverlap,
    LenMismatch, BlockBusy, AttemptAlreadyActive, BaseMismatch, VersionOverflow,
    CapNotPending, PinBusy, PinMismatch, NoFreeLeaseSlot, AuthorityContended,
}

pub open spec fn geometry(h: PoolGeom) -> bool {
    h.blocks == 28 && h.block_pages == 8 && h.base_pfn >= beat_pub::KERNEL_RESERVED_TOP_PFN
        && h.base_pfn + 224 <= MAX_PFN_39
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
        PageRange { base_pfn: if i == 0 { g.code_pfn } else if i == 1 { g.ctx_pfn }
            else if i == 2 { g.stack_pfn } else { g.scalar_out_pfn },
            page_count: if i == 0 { V1L_CODE_SLOTS as u16 } else { 1 } }
    } else if i < 4 + g.ro_in_count { g.ro_in@[i-4] }
    else { g.rw_out@[i-4-g.ro_in_count] }
}

pub fn range_at(g: &AttemptPageGrantV2, i: usize) -> (a: Option<PageRange>)
    ensures counts(*g) && i < total(*g) ==> a == Some(interval(*g, i as int)),
{
    if i < 4 {
        Some(PageRange { base_pfn: if i == 0 { g.code_pfn } else if i == 1 { g.ctx_pfn }
            else if i == 2 { g.stack_pfn } else { g.scalar_out_pfn },
            page_count: if i == 0 { V1L_CODE_SLOTS as u16 } else { 1 } })
    } else if i-4 < g.ro_in_count {
        if i-4 < 8 { Some(g.ro_in[i-4]) } else { None }
    } else if i-4-g.ro_in_count < 12 && i-4-g.ro_in_count < g.rw_out_count {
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
    1 <= a.page_count <= 8 && 0 <= block(h,a) < 28 && a.base_pfn == h.base_pfn + 8*block(h,a)
}

pub open spec fn shaped(h: PoolGeom, a: PageRange, i: int) -> bool {
    if i < 4 { a.base_pfn + a.page_count <= h.base_pfn || a.base_pfn >= h.base_pfn + 224 }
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

pub open spec fn marked(mask: u16, r: int) -> bool {
    ((mask >> (r as u16)) & 1u16) != 0
}

pub open spec fn rank(mask: u16, r: int) -> int
    decreases r,
{
    if r <= 0 { 0 } else { rank(mask,r-1) + if marked(mask,r-1) { 1int } else { 0int } }
}

pub open spec fn mapped_range(d: AttemptDescriptorV2, r: int) -> PageRange {
    if marked(d.ro_mask,r) { d.grant.ro_in@[rank(d.ro_mask,r)] }
    else { d.grant.rw_out@[rank(d.rw_mask,r)] }
}

pub open spec fn pages_for(n: usize) -> int {
    if n == 0 { 1 } else { (n + 511) / 512 }
}

// A published view exposes the canonical prefix. The owner table still
// reserves the complete pool block indexed by the unchanged base PFN.
pub open spec fn published_prefix(a: PageRange, n: usize) -> PageRange {
    PageRange { base_pfn: a.base_pfn, page_count: pages_for(n) as u16 }
}

fn pages_for_len(n: usize) -> (pages: u16)
    requires n <= MAX_V1L_ROWS,
    ensures pages == pages_for(n), 1 <= pages <= 8, n <= pages * 512,
{
    if n == 0 { 1 } else { ((n + 511) / 512) as u16 }
}

// Inverse of rank on the set bits. Sparse RO and RW masks use the same order.
pub open spec fn spec_region_of(mask: u16, i: int) -> int {
    choose|r: int| 0 <= r < 16 && marked(mask,r) && rank(mask,r) == i
}

proof fn rank_order(mask: u16, a: int, b: int)
    requires 0 <= a < b <= 16, marked(mask,a),
    ensures rank(mask,a) < rank(mask,b),
    decreases b-a,
{
    if a+1 < b { rank_order(mask,a,b-1); }
}

pub proof fn lemma_region_of(mask: u16, r: int)
    requires 0 <= r < 16, marked(mask,r),
    ensures spec_region_of(mask,rank(mask,r)) == r,
{
    let i = rank(mask,r);
    assert(exists|k: int| 0 <= k < 16 && marked(mask,k) && rank(mask,k) == i);
    let k = spec_region_of(mask,i);
    if k < r { rank_order(mask,k,r); }
    if r < k { rank_order(mask,r,k); }
}

// Total even for malformed ordinals. Index 16 is never a mapped region.
pub fn region_of(mask: u16, i: usize) -> (r: usize)
    ensures r <= 16,
        i < rank(mask,16) ==> r < 16 && marked(mask,r as int)
            && rank(mask,r as int) == i && r == spec_region_of(mask,i as int),
        r == 16 ==> i >= rank(mask,16),
{
    let mut r = 0usize;
    let mut k = 0usize;
    while r < 16
        invariant r <= 16, k <= r, k <= i, k == rank(mask,r as int),
        decreases 16-r,
    {
        if (mask >> (r as u16)) & 1 != 0 {
            if k == i {
                proof { lemma_region_of(mask,r as int); }
                return r;
            }
            k += 1;
        }
        r += 1;
    }
    16
}

pub open spec fn len_ok(d: AttemptDescriptorV2, r: int) -> bool {
    let g = d.grant;
    let lens = g.region_lens@[r];
    if marked(d.ro_mask,r) || marked(d.rw_mask,r) {
        &&& !(marked(d.ro_mask,r) && marked(d.rw_mask,r))
        &&& if marked(d.ro_mask,r) { 0 <= rank(d.ro_mask,r) < g.ro_in_count }
            else { 0 <= rank(d.rw_mask,r) < g.rw_out_count }
        &&& lens <= MAX_V1L_ROWS
        &&& mapped_range(d,r).page_count == pages_for(lens)
        &&& lens <= mapped_range(d,r).page_count * 512
    } else { lens == 0 }
}

pub open spec fn lengths(d: AttemptDescriptorV2) -> bool {
    &&& d.ro_mask & d.rw_mask == 0
    &&& rank(d.ro_mask,16) == d.grant.ro_in_count
    &&& rank(d.rw_mask,16) == d.grant.rw_out_count
    &&& forall|r: int| 0 <= r < 16 ==> len_ok(d,r)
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

fn check_geom(h: PoolGeom) -> (ok: bool)
    ensures ok == geometry(h),
{
    h.blocks == 28 && h.block_pages == 8 && h.base_pfn >= 0x100 && h.base_pfn <= MAX_PFN_39-224
}

fn block_id(h: PoolGeom, a: PageRange) -> (m: Option<u8>)
    requires geometry(h),
    ensures m.is_some() == aligned(h,a), m.is_some() ==> m.unwrap() == block(h,a),
{
    if a.page_count == 0 || a.page_count > 8 || a.base_pfn < h.base_pfn { return None; }
    let k = (a.base_pfn - h.base_pfn)/8;
    if k >= 28 || h.base_pfn + 8*k != a.base_pfn { None } else { Some(k as u8) }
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
        if a.base_pfn < 0x100 || a.base_pfn > MAX_PFN_39 - a.page_count as u64 { return false; }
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
            if a.base_pfn < h.base_pfn + 224 && (a.base_pfn >= h.base_pfn
                || h.base_pfn - a.base_pfn < a.page_count as u64) { return false; }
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
            if !(a.base_pfn + a.page_count as u64 <= b.base_pfn ||
                b.base_pfn + b.page_count as u64 <= a.base_pfn) { return false; }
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
    if g.ro_in_count > 8 || g.rw_out_count > 12 || g.ro_in_count + g.rw_out_count > 16
        || g.declared_out_count > 8 || g.declared_out_count > g.rw_out_count
        || g.expected_nrows > 4096 { return Err(PubErrV2::InvalidCount); }
    if !check_bounds(g) { return Err(PubErrV2::InvalidPageBounds); }
    if !check_layout(h,g) { return Err(PubErrV2::RangeShape); }
    if !ranges_disjoint(g) { return Err(PubErrV2::PageOverlap); }
    if d.ro_mask & d.rw_mask != 0 { return Err(PubErrV2::LenMismatch); }
    let mut r = 0usize;
    let mut ro = 0usize;
    let mut rw = 0usize;
    while r < 16
        invariant g == &d.grant, counts(*g), g.dom_id == DOM_V1L, bounded(*g), layout(h,*g),
            spec_ranges_disjoint(*g), r <= 16, ro <= g.ro_in_count, rw <= g.rw_out_count,
            ro == rank(d.ro_mask,r as int), rw == rank(d.rw_mask,r as int),
            forall|k: int| 0 <= k < r ==> len_ok(*d,k),
        decreases 16-r,
    {
        let a = ((d.ro_mask >> (r as u16)) & 1) != 0;
        let b = ((d.rw_mask >> (r as u16)) & 1) != 0;
        let lens = g.region_lens[r];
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
            if (lens as u64) > (rg.page_count as u64) * 512 { return Err(PubErrV2::LenMismatch); }
            if lens > MAX_V1L_ROWS { return Err(PubErrV2::LenMismatch); }
            let pages = if lens == 0 { 1 } else { (lens + 511) / 512 };
            if rg.page_count as usize != pages { return Err(PubErrV2::LenMismatch); }
        } else if lens != 0 { return Err(PubErrV2::LenMismatch); }
        assert(len_ok(*d,r as int));
        r += 1;
    }
    if ro != g.ro_in_count || rw != g.rw_out_count { return Err(PubErrV2::LenMismatch); }
    Ok(())
}

pub proof fn lemma_lens_within_pages(d: AttemptDescriptorV2, r: int, i: int)
    requires lengths(d), 0 <= r < 16, marked(d.ro_mask,r) || marked(d.rw_mask,r),
        0 <= i < d.grant.region_lens@[r],
    ensures i/512 < mapped_range(d,r).page_count,
{
    assert(len_ok(d,r));
    let n = mapped_range(d,r).page_count as int;
    assert(i < n*512 ==> i/512 < n) by (nonlinear_arith);
}

pub open spec fn contains_page(rs: Seq<PageRange>, n: int, p: u64) -> bool {
    exists|i: int| 0 <= i < n && inside(#[trigger] rs[i],p)
}

fn contains<const N: usize>(rs: &[PageRange; N], n: usize, p: u64) -> (yes: bool)
    requires n <= N,
    ensures yes == contains_page(rs@,n as int,p),
{
    let mut i = 0usize;
    while i < n
        invariant i <= n <= N, !contains_page(rs@,i as int,p),
        decreases n-i,
    {
        let a = rs[i];
        if p >= a.base_pfn && p - a.base_pfn < a.page_count as u64 { return true; }
        i += 1;
    }
    false
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum AttemptPhaseV2 { Pending, Active }

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum ExitV2 {
    Clean { nrows: usize, ncols: usize, scalar: i64 },
    Fault, Interrupted, FuelExhausted,
}

pub struct AttemptCapV2 {
    auth_gen: u64, pub_id: u64, attempt_id: u64,
    geom: PoolGeom, desc: AttemptDescriptorV2, phase: AttemptPhaseV2,
}

pub struct AttemptReceiptV2 {
    auth_gen: u64, pub_id: u64, attempt_id: u64,
    desc: AttemptDescriptorV2, interrupted: bool, fuel_exhausted: bool,
    out_lens: [usize; 8],
    clean: bool, nrows: usize, ncols: usize, scalar_export: i64, retired: bool,
}

fn rights(present: bool, writable: bool, executable: bool) -> (r: Rights)
    ensures r == (Rights { present, user: present, writable, executable, pat_wc: false, pat_uc: false }),
{
    Rights { present, user: present, writable, executable, pat_wc: false, pat_uc: false }
}

impl AttemptCapV2 {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool { spec_grant_v2_valid(self.geom,self.desc) }

    pub closed spec fn spec_auth_gen(self) -> u64 { self.auth_gen }
    pub fn auth_gen(&self) -> (v: u64) ensures v == self.spec_auth_gen() { self.auth_gen }
    pub closed spec fn spec_pub_id(self) -> u64 { self.pub_id }
    pub fn pub_id(&self) -> (v: u64) ensures v == self.spec_pub_id() { self.pub_id }
    pub closed spec fn spec_attempt_id(self) -> u64 { self.attempt_id }
    pub fn attempt_id(&self) -> (v: u64) ensures v == self.spec_attempt_id() { self.attempt_id }
    pub closed spec fn spec_phase(self) -> AttemptPhaseV2 { self.phase }
    pub fn phase(&self) -> (v: AttemptPhaseV2) ensures v == self.spec_phase() { self.phase }
    pub closed spec fn spec_geom(self) -> PoolGeom { self.geom }
    pub fn geom(&self) -> (v: PoolGeom) ensures v == self.spec_geom() { self.geom }
    pub closed spec fn spec_desc(self) -> AttemptDescriptorV2 { self.desc }
    pub open spec fn spec_grant(self) -> AttemptPageGrantV2 { self.spec_desc().grant }
    pub fn desc(&self) -> (d: &AttemptDescriptorV2) ensures *d == self.spec_desc() { &self.desc }
    pub fn grant(&self) -> (g: &AttemptPageGrantV2) ensures *g == self.spec_grant() { &self.desc.grant }

    pub open spec fn spec_planned_ring3_rights(self, p: u64) -> Rights {
        let g = self.spec_grant();
        if inside(interval(g,0),p) {
            Rights { present: true, user: true, writable: false, executable: true, pat_wc: false, pat_uc: false }
        } else if p == g.ctx_pfn || contains_page(g.ro_in@,g.ro_in_count as int,p) {
            Rights { present: true, user: true, writable: false, executable: false, pat_wc: false, pat_uc: false }
        } else if p == g.stack_pfn || p == g.scalar_out_pfn || contains_page(g.rw_out@,g.rw_out_count as int,p) {
            Rights { present: true, user: true, writable: true, executable: false, pat_wc: false, pat_uc: false }
        } else { unmapped_rights() }
    }

    pub open spec fn spec_ring3_rights(self, p: u64) -> Rights {
        if self.spec_phase() == AttemptPhaseV2::Active { self.spec_planned_ring3_rights(p) }
        else { unmapped_rights() }
    }

    pub fn planned_ring3_rights_for_pfn(&self, p: u64) -> (r: Rights)
        ensures r == self.spec_planned_ring3_rights(p),
    {
        proof { use_type_invariant(self); }
        let g = &self.desc.grant;
        if p >= g.code_pfn && p - g.code_pfn < V1L_CODE_SLOTS as u64 { rights(true,false,true) }
        else if p == g.ctx_pfn || contains(&g.ro_in,g.ro_in_count,p) { rights(true,false,false) }
        else if p == g.stack_pfn || p == g.scalar_out_pfn || contains(&g.rw_out,g.rw_out_count,p) {
            rights(true,true,false)
        } else { rights(false,false,false) }
    }

    pub fn ring3_rights_for_pfn(&self, p: u64) -> (r: Rights)
        ensures r == self.spec_ring3_rights(p),
    {
        if matches!(self.phase, AttemptPhaseV2::Active) { self.planned_ring3_rights_for_pfn(p) }
        else { rights(false,false,false) }
    }

    pub fn start_dispatch(&mut self) -> (res: Result<(), PubErrV2>)
        ensures res.is_ok() == (old(self).spec_phase() == AttemptPhaseV2::Pending),
            final(self).spec_phase() == AttemptPhaseV2::Active,
            final(self).spec_desc() == old(self).spec_desc(),
            final(self).spec_geom() == old(self).spec_geom(),
            final(self).spec_auth_gen() == old(self).spec_auth_gen(),
            final(self).spec_pub_id() == old(self).spec_pub_id(),
            final(self).spec_attempt_id() == old(self).spec_attempt_id(),
    {
        proof { use_type_invariant(&*self); }
        if !matches!(self.phase, AttemptPhaseV2::Pending) { return Err(PubErrV2::CapNotPending); }
        self.phase = AttemptPhaseV2::Active;
        Ok(())
    }

    pub fn complete_and_revoke(self, exit: ExitV2, out_lens: [usize; 8]) -> (r: AttemptReceiptV2)
        ensures r.spec_desc() == self.spec_desc(), r.spec_auth_gen() == self.spec_auth_gen(),
            r.spec_pub_id() == self.spec_pub_id(), r.spec_attempt_id() == self.spec_attempt_id(),
            r.spec_out_lens() == out_lens, !r.spec_retired(), r.spec_interrupted() == (exit == ExitV2::Interrupted),
            r.spec_fuel_exhausted() == (exit == ExitV2::FuelExhausted),
            r.spec_clean() == (exit is Clean && self.spec_phase() == AttemptPhaseV2::Active),
            exit is Clean ==> r.spec_nrows() == exit->Clean_nrows && r.spec_ncols() == exit->Clean_ncols
                && r.spec_scalar_export() == exit->Clean_scalar,
    {
        let (active, nrows, ncols, scalar_export) = match exit {
            ExitV2::Clean { nrows, ncols, scalar } => (matches!(self.phase, AttemptPhaseV2::Active), nrows, ncols, scalar),
            _ => (false, 0usize, 0usize, 0i64),
        };
        AttemptReceiptV2 { auth_gen: self.auth_gen, pub_id: self.pub_id, attempt_id: self.attempt_id,
            desc: self.desc, interrupted: matches!(exit, ExitV2::Interrupted), fuel_exhausted: matches!(exit, ExitV2::FuelExhausted),
            clean: active, out_lens, nrows, ncols, scalar_export, retired: false }
    }
}

impl AttemptReceiptV2 {
    pub closed spec fn spec_auth_gen(self) -> u64 { self.auth_gen }
    pub fn auth_gen(&self) -> (v: u64) ensures v == self.spec_auth_gen() { self.auth_gen }
    pub closed spec fn spec_pub_id(self) -> u64 { self.pub_id }
    pub fn pub_id(&self) -> (v: u64) ensures v == self.spec_pub_id() { self.pub_id }
    pub closed spec fn spec_attempt_id(self) -> u64 { self.attempt_id }
    pub fn attempt_id(&self) -> (v: u64) ensures v == self.spec_attempt_id() { self.attempt_id }
    pub closed spec fn spec_clean(self) -> bool { self.clean }
    pub fn clean(&self) -> (v: bool) ensures v == self.spec_clean() { self.clean }
    pub closed spec fn spec_interrupted(self) -> bool { self.interrupted }
    pub fn interrupted(&self) -> (v: bool) ensures v == self.spec_interrupted() { self.interrupted }
    pub closed spec fn spec_fuel_exhausted(self) -> bool { self.fuel_exhausted }
    pub fn fuel_exhausted(&self) -> (v: bool) ensures v == self.spec_fuel_exhausted() { self.fuel_exhausted }
    pub closed spec fn spec_out_lens(self) -> [usize; 8] { self.out_lens }
    pub fn out_lens(&self) -> (a: &[usize; 8]) ensures *a == self.spec_out_lens() { &self.out_lens }
    pub closed spec fn spec_nrows(self) -> usize { self.nrows }
    pub fn nrows(&self) -> (v: usize) ensures v == self.spec_nrows() { self.nrows }
    pub closed spec fn spec_ncols(self) -> usize { self.ncols }
    pub fn ncols(&self) -> (v: usize) ensures v == self.spec_ncols() { self.ncols }
    pub closed spec fn spec_scalar_export(self) -> i64 { self.scalar_export }
    pub fn scalar_export(&self) -> (v: i64) ensures v == self.spec_scalar_export() { self.scalar_export }
    pub closed spec fn spec_retired(self) -> bool { self.retired }
    pub fn retired(&self) -> (v: bool) ensures v == self.spec_retired() { self.retired }
    pub closed spec fn spec_desc(self) -> AttemptDescriptorV2 { self.desc }
    pub fn desc(&self) -> (d: &AttemptDescriptorV2) ensures *d == self.spec_desc() { &self.desc }
    pub open spec fn spec_ring3_rights(self, p: u64) -> Rights { unmapped_rights() }
    pub fn ring3_rights_for_pfn(&self, p: u64) -> (r: Rights)
        ensures r == self.spec_ring3_rights(p),
    {
        rights(false,false,false)
    }
}

pub proof fn lemma_cap_v2_valid(tracked c: &AttemptCapV2)
    ensures spec_grant_v2_valid(c.spec_geom(),c.spec_desc()),
{
    use_type_invariant(c);
}

pub proof fn lemma_cap_v2_wx(tracked c: &AttemptCapV2, p: u64)
    ensures !(c.spec_ring3_rights(p).writable && c.spec_ring3_rights(p).executable),
        !(c.spec_planned_ring3_rights(p).writable && c.spec_planned_ring3_rights(p).executable),
{}

pub proof fn lemma_cap_v2_ro_immutable(tracked c: &AttemptCapV2, p: u64)
    requires p == c.spec_grant().ctx_pfn ||
        contains_page(c.spec_grant().ro_in@,c.spec_grant().ro_in_count as int,p),
    ensures !c.spec_ring3_rights(p).writable, !c.spec_planned_ring3_rights(p).writable,
{}

pub proof fn lemma_cap_v2_kernel_unmapped(tracked c: &AttemptCapV2, p: u64)
    requires p < 0x100 || p >= MAX_PFN_39,
    ensures c.spec_ring3_rights(p) == unmapped_rights(), c.spec_planned_ring3_rights(p) == unmapped_rights(),
{
    lemma_cap_v2_valid(c);
    let g = c.spec_grant();
    assert(in_bounds(interval(g,0)));
    assert(in_bounds(interval(g,1)));
    assert(in_bounds(interval(g,2)));
    assert(in_bounds(interval(g,3)));
    assert forall|i: int| 0 <= i < g.ro_in_count implies !inside(#[trigger] g.ro_in@[i],p) by {
        assert(in_bounds(interval(g,4+i)));
    }
    assert forall|i: int| 0 <= i < g.rw_out_count implies !inside(#[trigger] g.rw_out@[i],p) by {
        assert(in_bounds(interval(g,4+g.ro_in_count+i)));
    }
}

pub proof fn lemma_cap_v2_inactive_unmapped(tracked c: &AttemptCapV2, p: u64)
    requires c.spec_phase() != AttemptPhaseV2::Active,
    ensures c.spec_ring3_rights(p) == unmapped_rights(),
{}

pub proof fn lemma_receipt_v2_unmapped(tracked r: &AttemptReceiptV2, p: u64)
    ensures r.spec_ring3_rights(p) == unmapped_rights(),
{}

// P1-P2. A tag is present exactly at the indices in its list. Painting a
// list into free entries also counts the remaining free blocks.
pub open spec fn listed(xs: Seq<u8>, n: int, m: int) -> bool {
    exists|i: int| 0 <= i < n && #[trigger] xs[i] == m
}

pub open spec fn distinct(xs: Seq<u8>, n: int) -> bool {
    &&& 0 <= n <= xs.len()
    &&& forall|i: int| 0 <= i < n ==> #[trigger] xs[i] < 28
    &&& forall|i: int, j: int| 0 <= i < j < n ==> xs[i] != xs[j]
}


pub open spec fn zeros(a: Seq<u8>, n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else { zeros(a,n-1) + if a[n-1] == 0 { 1int } else { 0int } }
}

proof fn lemma_zero_update(a: Seq<u8>, b: Seq<u8>, i: int, n: int)
    requires a.len() == b.len(), 0 <= i < a.len(), 0 <= n <= a.len(),
        forall|k: int| 0 <= k < a.len() && k != i ==> a[k] == b[k],
    ensures zeros(b,n) == zeros(a,n) + (if i < n && b[i] == 0 { 1int } else { 0int })
        - (if i < n && a[i] == 0 { 1int } else { 0int }),
    decreases n,
{
    if n > 0 { lemma_zero_update(a,b,i,n-1); }
}

proof fn all_free(a: Seq<u8>, n: int)
    requires 0 <= n <= a.len(), forall|k: int| 0 <= k < a.len() ==> a[k] == 0,
    ensures zeros(a,n) == n,
    decreases n,
{
    if n > 0 { all_free(a,n-1); }
}

fn paint<const N: usize>(owner: &mut [u8; 28], xs: &[u8; N], n: u8, tag: u8)
    requires tag != 0, distinct(xs@,n as int),
        forall|m: int| 0 <= m < 28 && listed(xs@,n as int,m) ==> old(owner)@[m] == 0,
    ensures zeros(final(owner)@,28) == zeros(old(owner)@,28)-n,
        forall|m: int| 0 <= m < 28 ==> #[trigger] final(owner)@[m] ==
            (if listed(xs@,n as int,m) { tag } else { old(owner)@[m] }),
{
    let mut i = 0usize;
    while i < n as usize
        invariant tag != 0, i <= n, distinct(xs@,n as int),
            forall|m: int| 0 <= m < 28 && listed(xs@,n as int,m) ==> old(owner)@[m] == 0,
            zeros(owner@,28) == zeros(old(owner)@,28)-i,
            forall|m: int| 0 <= m < 28 ==> #[trigger] owner@[m] ==
                (if listed(xs@,i as int,m) { tag } else { old(owner)@[m] }),
        decreases n-i,
    {
        let m = xs[i] as usize;
        assert(listed(xs@,n as int,m as int));
        assert(!listed(xs@,i as int,m as int));
        let ghost prev = owner@;
        owner[m] = tag;
        proof {
            lemma_zero_update(prev,owner@,m as int,28);
            assert forall|k: int| 0 <= k < 28 implies
                listed(xs@,i+1,k) == (listed(xs@,i as int,k) || k == m) by {}
        }
        i += 1;
    }
}

#[derive(Copy, Clone)]
pub struct SnapViewV2 {
    pub version: u64, pub cursor: u64, pub nblocks: u8, pub blocks: [u8; 8],
    pub out: [PageRange; 8], pub lens: [u32; 8], pub scalar: i64,
}

impl SnapViewV2 {
    pub open spec fn valid(self, h: PoolGeom) -> bool {
        &&& distinct(self.blocks@,self.nblocks as int)
        &&& forall|i: int| 0 <= i < self.nblocks ==> {
            let a = #[trigger] self.out@[i];
            &&& aligned(h,a) && block(h,a) == self.blocks@[i]
            &&& self.lens@[i] <= a.page_count * 512
        }
    }
    pub open spec fn owns(self, m: int) -> bool { listed(self.blocks@,self.nblocks as int,m) }
}

#[derive(Copy, Clone)]
struct Candidate {
    live: bool, blocks: [u8; 12], n: u8,
}

impl Candidate {
    spec fn owns(self, m: int) -> bool { listed(self.blocks@,self.n as int,m) }
    fn empty() -> (c: Self)
        ensures !c.live, c.n == 0,
    {
        Candidate { live: false, blocks: [0; 12], n: 0 }
    }
}

spec fn disjoint_lists(a: SnapViewV2, b: SnapViewV2, c: Candidate) -> bool {
    &&& forall|m: int| a.owns(m) ==> !b.owns(m)
    &&& forall|m: int| c.owns(m) ==> !a.owns(m) && !b.owns(m)
}

spec fn table(o: Seq<u8>, a: SnapViewV2, b: SnapViewV2, c: Candidate, t: u8) -> bool {
    &&& zeros(o,28) == 28 - a.nblocks - b.nblocks - c.n
    &&& forall|m: int| 0 <= m < 28 ==> {
        let v = #[trigger] o[m];
        &&& (v == t) == a.owns(m)
        &&& (v == 3 - t) == b.owns(m)
        &&& (v == OWNER_CAND) == c.owns(m)
        &&& (v == OWNER_FREE) == (!a.owns(m) && !b.owns(m) && !c.owns(m))
    }
}

fn rebuild(a: &SnapViewV2, b: &SnapViewV2, c: &Candidate, t: u8) -> (o: [u8; 28])
    requires 1 <= t <= 2, distinct(a.blocks@,a.nblocks as int), distinct(b.blocks@,b.nblocks as int),
        distinct(c.blocks@,c.n as int), disjoint_lists(*a,*b,*c),
    ensures table(o@,*a,*b,*c,t),
{
    let mut o = [0u8; 28];
    proof { all_free(o@,28); }
    paint(&mut o,&a.blocks,a.nblocks,t);
    assert forall|m: int| 0 <= m < 28 && listed(b.blocks@,b.nblocks as int,m) implies o@[m] == 0 by {
        assert(b.owns(m));
        assert(!a.owns(m));
    }
    paint(&mut o,&b.blocks,b.nblocks,3-t);
    assert forall|m: int| 0 <= m < 28 && listed(c.blocks@,c.n as int,m) implies o@[m] == 0 by { assert(c.owns(m)); }
    paint(&mut o,&c.blocks,c.n,OWNER_CAND);
    assert forall|m: int| 0 <= m < 28 implies {
        let v = #[trigger] o@[m];
        &&& (v == t) == a.owns(m)
        &&& (v == 3 - t) == b.owns(m)
        &&& (v == OWNER_CAND) == c.owns(m)
        &&& (v == OWNER_FREE) == (!a.owns(m) && !b.owns(m) && !c.owns(m))
    } by {}
    o
}

fn empty_view() -> (s: SnapViewV2)
    ensures s.nblocks == 0, s.version == 0, s.cursor == 0,
{
    SnapViewV2 { nblocks: 0, blocks: [0; 8], out: [PageRange { base_pfn: 0, page_count: 0 }; 8],
        lens: [0; 8], version: 0, cursor: 0, scalar: 0 }
}

fn valid_view(h: PoolGeom, s: &SnapViewV2) -> (ok: bool)
    requires geometry(h),
    ensures ok == s.valid(h),
{
    if s.nblocks > 8 { return false; }
    let mut i = 0usize;
    while i < s.nblocks as usize
        invariant geometry(h), i <= s.nblocks <= 8, distinct(s.blocks@,i as int),
            forall|k: int| 0 <= k < i ==> {
                let a = #[trigger] s.out@[k];
                &&& aligned(h,a) && block(h,a) == s.blocks@[k]
                &&& s.lens@[k] <= a.page_count * 512
            },
        decreases s.nblocks-i,
    {
        let a = s.out[i];
        let m = match block_id(h,a) { Some(v) => v, None => return false };
        if m != s.blocks[i] || s.lens[i] > (a.page_count as u32)*512 { return false; }
        let mut j = 0usize;
        while j < i
            invariant j <= i < s.nblocks <= 8, m == s.blocks@[i as int],
                forall|k: int| 0 <= k < j ==> s.blocks@[k] != m,
            decreases i-j,
        {
            if s.blocks[j] == m { return false; }
            j += 1;
        }
        i += 1;
    }
    true
}

// P3-P5. All occupied table entries refer to one slot. While that slot is
// retained no new reader can pin. A pin is a linear token for one table index.
pub struct ReaderPinV2 {
    auth_gen: u64, pub_id: u64, index: usize, slot: u8, version: u64,
}

#[derive(Copy, Clone)]
struct Book {
    geom: PoolGeom,
    current: SnapViewV2, retained: SnapViewV2, active: u8,
    cand: Candidate, attempt_id: u64, auth_gen: u64, pub_id: u64,
    leases: [u8; 8], pinned: u8, nleases: u8,
}

impl Book {
    spec fn valid(self) -> bool {
        &&& geometry(self.geom) && self.auth_gen > 0 && self.pub_id > 0
        &&& 1 <= self.active <= 2 && 1 <= self.pinned <= 2
        &&& self.current.valid(self.geom) && self.retained.valid(self.geom)
        &&& distinct(self.cand.blocks@,self.cand.n as int)
        &&& (!self.cand.live ==> self.cand.n == 0)
        &&& (self.cand.live ==> self.current.version < u64::MAX)
        &&& disjoint_lists(self.current,self.retained,self.cand)
        &&& self.nleases <= 8 && self.nleases == 8 - zeros(self.leases@,8)
        &&& (self.pinned == self.active || self.nleases == 0 ==> self.retained.nblocks == 0)
    }
}

pub struct PublisherV2 {
    book: Book,
    owner: [u8; 28],
}

exec static NEXT_AUTH_V2: AtomicU64 = AtomicU64::new(1);

fn fresh_gen() -> (res: Result<u64,PubErrV2>)
    ensures res.is_ok() ==> res->Ok_0 > 0,
{
    let mut cur = NEXT_AUTH_V2.load(Ordering::Acquire);
    let mut tries = 0u32;
    while tries < 64
        decreases 64-tries,
    {
        if cur == 0 || cur == u64::MAX { return Err(PubErrV2::VersionOverflow); }
        match NEXT_AUTH_V2.compare_exchange(cur,cur+1,Ordering::AcqRel,Ordering::Acquire) {
            Ok(_) => return Ok(cur),
            Err(v) => cur = v,
        }
        tries += 1;
    }
    Err(PubErrV2::AuthorityContended)
}

impl PublisherV2 {
    #[verifier::type_invariant]
    spec fn inv_pool(self) -> bool {
        let b = self.book;
        b.valid() && table(self.owner@,b.current,b.retained,b.cand,b.active)
    }

    pub closed spec fn spec_inv(self) -> bool { self.inv_pool() }
    pub closed spec fn spec_owner(self) -> Seq<u8> { self.owner@ }
    pub closed spec fn spec_active(self) -> SnapViewV2 { self.book.current }
    pub closed spec fn spec_retained(self) -> SnapViewV2 { self.book.retained }
    pub closed spec fn spec_active_tag(self) -> u8 { self.book.active }
    pub closed spec fn spec_cand_live(self) -> bool { self.book.cand.live }
    pub closed spec fn spec_geom(self) -> PoolGeom { self.book.geom }
    pub closed spec fn spec_attempt_id(self) -> u64 { self.book.attempt_id }
    pub closed spec fn spec_pub_id(self) -> u64 { self.book.pub_id }
    pub closed spec fn spec_auth_gen(self) -> u64 { self.book.auth_gen }
    pub closed spec fn spec_leases(self, tag: u8) -> int {
        if self.book.pinned == tag { self.book.nleases as int } else { 0 }
    }
    pub open spec fn spec_free_blocks(self) -> int { zeros(self.spec_owner(),28) }

    fn from_book(b: Book) -> (p: Self)
        requires b.valid(),
        ensures p.book == b, p.inv_pool(),
    {
        let owner = rebuild(&b.current,&b.retained,&b.cand,b.active);
        PublisherV2 { book: b, owner }
    }

    pub fn new(geom: PoolGeom, init_blocks: [u8; 8], init_n: u8, init_out: [PageRange; 8],
        init_lens: [u32; 8]) -> (res: Result<Self,PubErrV2>)
        ensures res.is_ok() ==> ({
            let p = res->Ok_0;
            let a = p.spec_active();
            &&& p.spec_inv() && p.spec_geom() == geom && !p.spec_cand_live()
            &&& a.version == 0 && a.cursor == 0 && a.blocks == init_blocks && a.nblocks == init_n
            &&& a.out == init_out && a.lens == init_lens && p.spec_free_blocks() == 28-init_n
        }),
    {
        if !check_geom(geom) { return Err(PubErrV2::RangeShape); }
        if init_n > 8 { return Err(PubErrV2::InvalidCount); }
        let current = SnapViewV2 { blocks: init_blocks, nblocks: init_n, out: init_out,
            lens: init_lens, scalar: 0, version: 0, cursor: 0 };
        if !valid_view(geom,&current) { return Err(PubErrV2::RangeShape); }
        let auth_gen = match fresh_gen() { Ok(v) => v, Err(e) => return Err(e) };
        let leases = [0u8; 8];
        proof { all_free(leases@,8); }
        let b = Book { geom, current, retained: empty_view(), active: OWNER_SNAP0,
            cand: Candidate::empty(), auth_gen, pub_id: auth_gen, attempt_id: 0,
            leases, pinned: OWNER_SNAP0, nleases: 0 };
        Ok(Self::from_book(b))
    }

    pub fn read_active(&self) -> (s: &SnapViewV2) ensures *s == self.spec_active() { &self.book.current }
    pub fn version(&self) -> (v: u64) ensures v == self.spec_active().version { self.book.current.version }
    pub fn cursor(&self) -> (v: u64) ensures v == self.spec_active().cursor { self.book.current.cursor }
    pub fn nblocks(&self) -> (v: u8) ensures v == self.spec_active().nblocks { self.book.current.nblocks }
    pub fn blocks(&self) -> (v: [u8; 8]) ensures v == self.spec_active().blocks { self.book.current.blocks }
    pub fn out(&self) -> (v: [PageRange; 8]) ensures v == self.spec_active().out { self.book.current.out }
    pub fn auth_gen(&self) -> (v: u64) ensures v == self.spec_auth_gen() { self.book.auth_gen }
    pub fn pub_id(&self) -> (v: u64) ensures v == self.spec_pub_id() { self.book.pub_id }
    pub fn attempt_id(&self) -> (v: u64) ensures v == self.spec_attempt_id() { self.book.attempt_id }

    pub fn free_blocks(&self) -> (n: usize)
        ensures n == self.spec_free_blocks(),
    {
        proof { use_type_invariant(self); }
        28 - self.book.current.nblocks as usize - self.book.retained.nblocks as usize - self.book.cand.n as usize
    }

    pub fn block_owner(&self, m: usize) -> (v: Option<u8>)
        ensures v == if m < 28 { Some(self.spec_owner()[m as int]) } else { None },
    {
        if m < 28 { Some(self.owner[m]) } else { None }
    }
}

// The owner table counts the two snapshots and the entire candidate, including
// scratch. There is no slack in the 8 + 8 + 12 case.
pub proof fn lemma_pool_liveness(tracked p: &PublisherV2, need: usize)
    requires !p.spec_cand_live(), need <= MAX_RW_RANGES,
    ensures 2 * MAX_DECLARED_OUT + MAX_RW_RANGES <= V1L_BLOCKS,
        p.spec_free_blocks() == V1L_BLOCKS - p.spec_active().nblocks - p.spec_retained().nblocks,
        p.spec_free_blocks() >= need,
{
    use_type_invariant(p);
}

pub proof fn lemma_free_capacity(tracked p: &PublisherV2)
    requires !p.spec_cand_live(),
    ensures p.spec_free_blocks() >= 12,
{
    use_type_invariant(p);
}

pub proof fn lemma_single_pinned_slot(tracked p: &PublisherV2)
    ensures p.spec_leases(1) == 0 || p.spec_leases(2) == 0,
        p.spec_leases((3-p.spec_active_tag()) as u8) == 0 ==> p.spec_retained().nblocks == 0,
{
    use_type_invariant(p);
}

pub open spec fn spec_rw_blocks_were_free(p: PublisherV2, g: AttemptPageGrantV2) -> bool {
    forall|i: int| 0 <= i < g.rw_out_count ==>
        p.spec_owner()[block(p.spec_geom(),#[trigger] g.rw_out@[i])] == OWNER_FREE
}

// Ownership alone does not bound the readable prefix of a published block.
pub open spec fn published_input(s: SnapViewV2, rg: PageRange, n: usize) -> bool {
    exists|k: int| 0 <= k < s.nblocks && #[trigger] s.out@[k] == rg && n <= s.lens@[k]
}

fn published_range(s: &SnapViewV2, rg: PageRange, n: usize) -> (ok: bool)
    requires s.nblocks <= 8,
    ensures ok == published_input(*s,rg,n),
{
    let mut k = 0usize;
    while k < s.nblocks as usize
        invariant k <= s.nblocks <= 8,
            forall|j: int| 0 <= j < k ==> #[trigger] s.out@[j] != rg || n > s.lens@[j],
        decreases s.nblocks-k,
    {
        let a = s.out[k];
        if a.base_pfn == rg.base_pfn && a.page_count == rg.page_count && n <= s.lens[k] as usize {
            assert(published_input(*s,rg,n));
            return true;
        }
        k += 1;
    }
    false
}

pub open spec fn spec_ro_blocks_in_active(p: PublisherV2, d: AttemptDescriptorV2) -> bool {
    let g = d.grant;
    forall|i: int| 0 <= i < g.ro_in_count ==>
        p.spec_owner()[block(p.spec_geom(),#[trigger] g.ro_in@[i])] == p.spec_active_tag()
        && published_input(p.spec_active(),g.ro_in@[i],g.region_lens@[spec_region_of(d.ro_mask,i)])
}

// The pool-dependent seventh check follows the six pure layout checks.
// A publisher can also be busy, stale, or out of generation numbers.
pub open spec fn spec_grant_v2_err(p: PublisherV2, d: AttemptDescriptorV2) -> Option<PubErrV2> {
    let e = spec_layout_v2_err(p.spec_geom(),d);
    if e.is_some() { e }
    else if p.spec_cand_live() { Some(PubErrV2::AttemptAlreadyActive) }
    else if p.spec_active().version != d.base_version { Some(PubErrV2::BaseMismatch) }
    else if p.spec_attempt_id() == u64::MAX || p.spec_active().version == u64::MAX { Some(PubErrV2::VersionOverflow) }
    else if !spec_ro_blocks_in_active(p,d) || !spec_rw_blocks_were_free(p,d.grant) {
        Some(PubErrV2::BlockBusy)
    } else { None }
}

// A second alias cannot rescue a nonempty read of an empty column:
// distinct live entries have distinct blocks. Earlier validation errors
// retain their priority, including malformed page counts and stale versions.
pub proof fn lemma_empty_reader_busy(tracked p: &PublisherV2, d: AttemptDescriptorV2, r: int, k: int)
    requires spec_grant_v2_valid(p.spec_geom(),d), !p.spec_cand_live(),
        d.base_version == p.spec_active().version, d.base_version < u64::MAX,
        p.spec_attempt_id() < u64::MAX, 0 <= r < 16, marked(d.ro_mask,r),
        d.grant.region_lens@[r] > 0, 0 <= k < p.spec_active().nblocks,
        p.spec_active().out@[k] == mapped_range(d,r), p.spec_active().lens@[k] == 0,
    ensures spec_grant_v2_err(*p,d) == Some(PubErrV2::BlockBusy),
{
    use_type_invariant(p);
    lemma_region_of(d.ro_mask,r);
    let s = p.spec_active();
    let i = rank(d.ro_mask,r);
    let a = d.grant.ro_in@[i];
    let n = d.grant.region_lens@[r];
    assert(len_ok(d,r));
    if published_input(s,a,n) {
        let j = choose|j: int| 0 <= j < s.nblocks && s.out@[j] == a && n <= s.lens@[j];
        assert(s.blocks@[j] == block(p.spec_geom(),a) && s.blocks@[k] == block(p.spec_geom(),a));
        assert(j == k);
    }
    assert(!spec_ro_blocks_in_active(*p,d));
}

pub closed spec fn candidate_for(p: PublisherV2, d: AttemptDescriptorV2) -> bool {
    let b = p.book;
    &&& d.base_version == b.current.version && b.cand.n == d.grant.rw_out_count
    &&& forall|i: int| 0 <= i < b.cand.n ==> block(b.geom,#[trigger] d.grant.rw_out@[i]) == b.cand.blocks@[i]
}

pub open spec fn spec_begin_v2(p: PublisherV2, q: PublisherV2, d: AttemptDescriptorV2) -> bool {
    &&& p.spec_inv() && q.spec_inv() && !p.spec_cand_live() && q.spec_cand_live()
    &&& p.spec_geom() == q.spec_geom() && candidate_for(q,d)
    &&& p.spec_active_tag() == q.spec_active_tag()
    &&& p.spec_active() == q.spec_active() && p.spec_retained() == q.spec_retained()
    &&& spec_grant_v2_valid(p.spec_geom(),d)
    &&& spec_ro_blocks_in_active(p,d) && spec_rw_blocks_were_free(p,d.grant)
    &&& forall|i: int| 0 <= i < d.grant.rw_out_count ==>
        q.spec_owner()[block(p.spec_geom(),#[trigger] d.grant.rw_out@[i])] == OWNER_CAND
}

proof fn rw_layout(h: PoolGeom, g: AttemptPageGrantV2)
    requires layout(h,g), spec_ranges_disjoint(g),
    ensures forall|i: int| 0 <= i < g.rw_out_count ==> aligned(h,#[trigger] g.rw_out@[i]),
        forall|i: int,j: int| 0 <= i < j < g.rw_out_count ==>
            block(h,g.rw_out@[i]) != block(h,g.rw_out@[j]),
        forall|i: int| 0 <= i < g.ro_in_count ==> aligned(h,#[trigger] g.ro_in@[i]),
{
    assert forall|i: int| 0 <= i < g.ro_in_count implies aligned(h,#[trigger] g.ro_in@[i]) by {
        assert(shaped(h,interval(g,4+i),4+i));
    }
    let k = 4+g.ro_in_count;
    assert forall|i: int| 0 <= i < g.rw_out_count implies aligned(h,#[trigger] g.rw_out@[i]) by {
        assert(shaped(h,interval(g,k+i),k+i));
    }
    assert forall|i: int,j: int| 0 <= i < j < g.rw_out_count implies
        block(h,g.rw_out@[i]) != block(h,g.rw_out@[j]) by {
        assert(apart(interval(g,k+i),interval(g,k+j)));
    }
}

impl PublisherV2 {
    pub fn begin_attempt_v2(&mut self, d: AttemptDescriptorV2) -> (res: Result<AttemptCapV2,PubErrV2>)
        ensures match res {
                Err(e) => *final(self) == *old(self) && spec_grant_v2_err(*old(self),d) == Some(e),
                Ok(_) => spec_grant_v2_err(*old(self),d) == None,
            },
            res.is_ok() ==> ({
                let c = res->Ok_0;
                &&& spec_begin_v2(*old(self),*final(self),d)
                &&& c.spec_desc() == d && c.spec_phase() == AttemptPhaseV2::Pending
                &&& c.spec_geom() == final(self).spec_geom()
                &&& c.spec_auth_gen() == final(self).spec_auth_gen()
                &&& c.spec_pub_id() == final(self).spec_pub_id()
                &&& c.spec_attempt_id() == final(self).spec_attempt_id()
                &&& d.base_version == final(self).spec_active().version
            }),
    {
        proof { use_type_invariant(&*self); }
        let b = self.book;
        let h = b.geom;
        if let Err(e) = validate_grant_v2(h,&d) { return Err(e); }
        if b.cand.live { return Err(PubErrV2::AttemptAlreadyActive); }
        if d.base_version != b.current.version { return Err(PubErrV2::BaseMismatch); }
        if b.attempt_id == u64::MAX || b.current.version == u64::MAX { return Err(PubErrV2::VersionOverflow); }
        let g = &d.grant;
        proof { rw_layout(h,*g); }
        let mut i = 0usize;
        while i < g.ro_in_count
            invariant i <= g.ro_in_count <= 8, *self == *old(self), geometry(h),
                b == self.book, h == b.geom, *g == d.grant, spec_grant_v2_valid(h,d),
                !b.cand.live, d.base_version == b.current.version,
                b.attempt_id != u64::MAX, b.current.version != u64::MAX,
                forall|k: int| 0 <= k < g.ro_in_count ==> aligned(h,#[trigger] g.ro_in@[k]),
                forall|k: int| 0 <= k < i ==> self.owner@[block(h,#[trigger] g.ro_in@[k])] == b.active,
                b.current.nblocks <= 8,
                forall|k: int| 0 <= k < i ==> published_input(b.current,#[trigger] g.ro_in@[k],g.region_lens@[spec_region_of(d.ro_mask,k)]),
            decreases g.ro_in_count-i,
        {
            let m = block_id(h,g.ro_in[i]).unwrap() as usize;
            let region = region_of(d.ro_mask,i);
            if self.owner[m] != b.active || !published_range(&b.current,g.ro_in[i],g.region_lens[region]) {
                return Err(PubErrV2::BlockBusy);
            }
            i += 1;
        }
        let mut blocks = [0u8; 12];
        i = 0;
        while i < g.rw_out_count
            invariant i <= g.rw_out_count <= 12, *self == *old(self), geometry(h),
                b == self.book, h == b.geom, *g == d.grant, spec_grant_v2_valid(h,d),
                !b.cand.live, d.base_version == b.current.version,
                b.attempt_id != u64::MAX, b.current.version != u64::MAX,
                forall|k: int| 0 <= k < g.rw_out_count ==> aligned(h,#[trigger] g.rw_out@[k]),
                forall|k: int| 0 <= k < i ==> blocks@[k] == block(h,#[trigger] g.rw_out@[k]),
                forall|k: int| 0 <= k < i ==> self.owner@[block(h,#[trigger] g.rw_out@[k])] == OWNER_FREE,
            decreases g.rw_out_count-i,
        {
            let m = block_id(h,g.rw_out[i]).unwrap() as usize;
            if self.owner[m] != OWNER_FREE { return Err(PubErrV2::BlockBusy); }
            blocks[i] = m as u8;
            i += 1;
        }
        let cand = Candidate { live: true, blocks, n: g.rw_out_count as u8 };
        let attempt_id = b.attempt_id + 1;
        proof {
            assert forall|x: int,y: int| 0 <= x < y < cand.n implies blocks@[x] != blocks@[y] by {
                assert(block(h,g.rw_out@[x]) != block(h,g.rw_out@[y]));
            }
            assert forall|x: int| 0 <= x < cand.n implies blocks@[x] < 28 by {
                assert(aligned(h,g.rw_out@[x]));
            }
            assert forall|m: int| cand.owns(m) implies !b.current.owns(m) && !b.retained.owns(m) by {
                let k = choose|k: int| 0 <= k < cand.n && blocks@[k] == m;
                assert(self.owner@[block(h,g.rw_out@[k])] == OWNER_FREE);
            }
        }
        *self = Self::from_book(Book { cand, attempt_id, ..b });
        assert forall|k: int| 0 <= k < g.rw_out_count implies
            self.owner@[block(h,#[trigger] g.rw_out@[k])] == OWNER_CAND by {
            assert(cand.owns(block(h,g.rw_out@[k])));
        }
        Ok(AttemptCapV2 { auth_gen: b.auth_gen, pub_id: b.pub_id, attempt_id,
            geom: h, desc: d, phase: AttemptPhaseV2::Pending })
    }
}

pub proof fn lemma_no_snap_block_granted_rw(tracked p: &PublisherV2, tracked q: &PublisherV2,
    d: AttemptDescriptorV2, i: int)
    requires spec_begin_v2(*p,*q,d), 0 <= i < d.grant.rw_out_count,
    ensures !p.spec_active().owns(block(p.spec_geom(),d.grant.rw_out@[i])),
        !p.spec_retained().owns(block(p.spec_geom(),d.grant.rw_out@[i])),
{
    rw_layout(p.spec_geom(),d.grant);
    let m = block(p.spec_geom(),d.grant.rw_out@[i]);
    assert(p.spec_owner()[m] == OWNER_FREE);
}

pub proof fn lemma_ro_block_active(tracked p: &PublisherV2, tracked q: &PublisherV2,
    d: AttemptDescriptorV2, i: int)
    requires spec_begin_v2(*p,*q,d), 0 <= i < d.grant.ro_in_count,
    ensures published_input(p.spec_active(),d.grant.ro_in@[i],d.grant.region_lens@[spec_region_of(d.ro_mask,i)]),
        q.spec_active().owns(block(p.spec_geom(),d.grant.ro_in@[i])),
        q.spec_owner()[block(p.spec_geom(),d.grant.ro_in@[i])] != OWNER_CAND,
{
    rw_layout(p.spec_geom(),d.grant);
    let m = block(p.spec_geom(),d.grant.ro_in@[i]);
    assert(p.spec_owner()[m] == p.spec_active_tag());
    assert(p.spec_active().owns(m));
}

impl PublisherV2 {
    pub fn pin_active(&mut self) -> (res: Result<ReaderPinV2,PubErrV2>)
        ensures res.is_err() ==> *final(self) == *old(self),
            final(self).spec_active() == old(self).spec_active(),
            final(self).spec_retained() == old(self).spec_retained(),
            final(self).spec_owner() == old(self).spec_owner(),
            old(self).spec_leases((3-old(self).spec_active_tag()) as u8) > 0 ==>
                res == Err::<ReaderPinV2,PubErrV2>(PubErrV2::PinBusy),
            res.is_ok() ==> final(self).spec_leases(old(self).spec_active_tag()) ==
                old(self).spec_leases(old(self).spec_active_tag()) + 1,
    {
        proof { use_type_invariant(&*self); }
        let mut b = self.book;
        if b.nleases > 0 && b.pinned != b.active { return Err(PubErrV2::PinBusy); }
        if b.nleases == 8 { return Err(PubErrV2::NoFreeLeaseSlot); }
        let mut i = 0usize;
        while i < 8 && b.leases[i] != 0
            invariant i <= 8, zeros(b.leases@,i as int) == 0,
            decreases 8-i,
        {
            i += 1;
        }
        assert(i < 8);
        let ghost prev = b.leases@;
        b.leases[i] = 1;
        proof { lemma_zero_update(prev,b.leases@,i as int,8); }
        b.nleases += 1;
        b.pinned = b.active;
        self.book = b;
        Ok(ReaderPinV2 { auth_gen: b.auth_gen, pub_id: b.pub_id, index: i,
            slot: b.active, version: b.current.version })
    }

    pub fn read_pinned(&self, pin: &ReaderPinV2) -> (v: Option<&SnapViewV2>)
        ensures v.is_some() ==> *v.unwrap() == self.spec_active() || *v.unwrap() == self.spec_retained(),
    {
        let b = &self.book;
        if pin.auth_gen != b.auth_gen || pin.pub_id != b.pub_id || pin.index >= 8
            || b.leases[pin.index] == 0 || pin.slot != b.pinned { return None; }
        let s = if pin.slot == b.active { &b.current } else { &b.retained };
        if pin.version != s.version { None } else { Some(s) }
    }

    pub fn unpin(&mut self, pin: ReaderPinV2) -> (res: Result<(),(ReaderPinV2,PubErrV2)>)
        ensures res.is_err() ==> *final(self) == *old(self),
            final(self).spec_active() == old(self).spec_active(),
            final(self).spec_cand_live() == old(self).spec_cand_live(),
            res.is_ok() ==> ({
                let t = (3-old(self).spec_active_tag()) as u8;
                &&& (old(self).spec_leases(t) == 1 ==> final(self).spec_retained().nblocks == 0
                    && final(self).spec_free_blocks() == old(self).spec_free_blocks() + old(self).spec_retained().nblocks)
                &&& (old(self).spec_leases(t) != 1 ==> final(self).spec_retained() == old(self).spec_retained())
            }),
    {
        proof { use_type_invariant(&*self); }
        let mut b = self.book;
        if b.nleases == 0 || pin.index >= 8 || b.leases[pin.index] == 0 || self.read_pinned(&pin).is_none() {
            return Err((pin,PubErrV2::PinMismatch));
        }
        let ghost prev = b.leases@;
        b.leases[pin.index] = 0;
        proof { lemma_zero_update(prev,b.leases@,pin.index as int,8); }
        b.nleases -= 1;
        if b.nleases == 0 && b.pinned != b.active { b.retained = empty_view(); }
        *self = Self::from_book(b);
        Ok(())
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum WithholdReasonV2 { Fault, Interrupted, FuelExhausted, Shape }

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum PublishOutcomeV2 { Rejected, Published, Withheld(WithholdReasonV2) }

pub open spec fn output_capacity(d: AttemptDescriptorV2, i: int) -> usize {
    d.grant.region_lens@[spec_region_of(d.rw_mask,i)]
}

pub open spec fn outputs_fit(r: AttemptReceiptV2) -> bool {
    forall|j: int| 0 <= j < r.spec_desc().grant.declared_out_count ==>
        #[trigger] r.spec_out_lens()@[j] <= output_capacity(r.spec_desc(),j)
}

fn check_out_lens(r: &AttemptReceiptV2) -> (ok: bool)
    requires counts(r.spec_desc().grant), lengths(r.spec_desc()),
    ensures ok == outputs_fit(*r),
{
    let g = &r.desc.grant;
    let mut j = 0usize;
    while j < g.declared_out_count
        invariant *g == r.desc.grant, counts(*g), lengths(r.desc), j <= g.declared_out_count,
            forall|i: int| 0 <= i < j ==> #[trigger] r.out_lens@[i] <= output_capacity(r.desc,i),
        decreases g.declared_out_count-j,
    {
        let region = region_of(r.desc.rw_mask,j);
        assert(output_capacity(r.spec_desc(),j as int) == g.region_lens@[region as int]);
        assert(r.spec_out_lens()@[j as int] == r.out_lens@[j as int]);
        if r.out_lens[j] > g.region_lens[region] { return false; }
        j += 1;
    }
    true
}

pub open spec fn publishable(r: AttemptReceiptV2) -> bool {
    let g = r.spec_desc().grant;
    r.spec_clean() && !r.spec_interrupted() && !r.spec_fuel_exhausted()
        && r.spec_nrows() == g.expected_nrows && r.spec_ncols() == g.declared_out_count && outputs_fit(r)
}

pub open spec fn spec_published(p: PublisherV2, q: PublisherV2, r: AttemptReceiptV2) -> bool {
    let a = q.spec_active();
    let g = r.spec_desc().grant;
    &&& q.spec_inv() && !q.spec_cand_live() && publishable(r)
    &&& a.version == p.spec_active().version + 1 && a.cursor == r.spec_desc().beat_id
    &&& a.scalar == r.spec_scalar_export() && a.nblocks == g.declared_out_count
    &&& q.spec_geom() == p.spec_geom()
    &&& (p.spec_leases(p.spec_active_tag()) > 0 ==> q.spec_retained() == p.spec_active())
    &&& (p.spec_leases((3-p.spec_active_tag()) as u8) > 0 ==> q.spec_retained() == p.spec_retained())
    &&& forall|i: int| 0 <= i < a.nblocks ==> {
        &&& #[trigger] a.out@[i] == published_prefix(g.rw_out@[i],r.spec_out_lens()@[i])
        &&& a.lens@[i] == r.spec_out_lens()@[i]
        &&& a.blocks@[i] == block(p.spec_geom(),g.rw_out@[i])
    }
    &&& forall|i: int| g.declared_out_count <= i < g.rw_out_count ==>
        q.spec_owner()[block(p.spec_geom(),#[trigger] g.rw_out@[i])] == OWNER_FREE
}

// Exact policy for every canonical read at a published base. Reading
// the full compacted length always succeeds at this check. No different
// snapshot entry can lend rows to a request past that length.
pub proof fn lemma_compacted_reread(p: PublisherV2, q: PublisherV2, receipt: AttemptReceiptV2,
    j: int, n: usize)
    requires spec_published(p,q,receipt), 0 <= j < q.spec_active().nblocks, n <= MAX_V1L_ROWS,
    ensures ({
        let a = receipt.spec_desc().grant.rw_out@[j];
        let len = receipt.spec_out_lens()@[j];
        let s = q.spec_active();
        &&& s.out@[j].base_pfn == a.base_pfn && s.out@[j].page_count == pages_for(len)
        &&& published_input(s,published_prefix(a,len),len)
        &&& (published_input(s,published_prefix(a,n),n) <==>
            n <= len && pages_for(n) == pages_for(len))
    }),
{
    let a = receipt.spec_desc().grant.rw_out@[j];
    let len = receipt.spec_out_lens()@[j];
    let s = q.spec_active();
    assert(s.out@[j] == published_prefix(a,len));
    assert(len <= MAX_V1L_ROWS);
    assert(published_input(s,published_prefix(a,len),len));
    let b = published_prefix(a,n);
    if published_input(s,b,n) {
        let k = choose|k:int| 0 <= k < s.nblocks && s.out@[k] == b && n <= s.lens@[k];
        assert(s.blocks@[k] == block(q.spec_geom(),b));
        assert(s.blocks@[j] == block(q.spec_geom(),a));
        assert(k == j);
    } else if n <= len && pages_for(n) == pages_for(len) {
        assert(s.out@[j] == b);
        assert(false);
    }
}

pub open spec fn spec_withheld(p: PublisherV2, q: PublisherV2) -> bool {
    &&& q.spec_inv() && !q.spec_cand_live()
    &&& q.spec_active() == p.spec_active() && q.spec_retained() == p.spec_retained()
    &&& q.spec_active_tag() == p.spec_active_tag()
    &&& forall|m: int| 0 <= m < 28 ==> #[trigger] q.spec_owner()[m] ==
        (if p.spec_owner()[m] == OWNER_CAND { OWNER_FREE } else { p.spec_owner()[m] })
}

impl PublisherV2 {
    pub closed spec fn matches_receipt(self, r: AttemptReceiptV2) -> bool {
        let b = self.book;
        let g = r.desc.grant;
        &&& b.cand.live && !r.retired && b.auth_gen == r.auth_gen && b.pub_id == r.pub_id
        &&& b.attempt_id == r.attempt_id && r.desc.base_version == b.current.version
        &&& spec_grant_v2_valid(b.geom,r.desc) && g.rw_out_count == b.cand.n
        &&& forall|i: int| 0 <= i < b.cand.n ==>
            block(b.geom,#[trigger] g.rw_out@[i]) == b.cand.blocks@[i]
    }

    fn matches(&self, r: &AttemptReceiptV2) -> (ok: bool)
        ensures ok == self.matches_receipt(*r),
    {
        proof { use_type_invariant(self); }
        let b = &self.book;
        let g = &r.desc.grant;
        if !b.cand.live || r.retired || b.auth_gen != r.auth_gen || b.pub_id != r.pub_id
            || b.attempt_id != r.attempt_id || r.desc.base_version != b.current.version
            || g.rw_out_count != b.cand.n as usize || validate_grant_v2(b.geom,&r.desc).is_err() {
            return false;
        }
        proof { rw_layout(b.geom,*g); }
        let mut i = 0usize;
        while i < g.rw_out_count
            invariant i <= g.rw_out_count <= 12, g == &r.desc.grant, b == &self.book, geometry(b.geom),
                g.rw_out_count == b.cand.n,
                forall|k: int| 0 <= k < g.rw_out_count ==> aligned(b.geom,#[trigger] g.rw_out@[k]),
                forall|k: int| 0 <= k < i ==> block(b.geom,#[trigger] g.rw_out@[k]) == b.cand.blocks@[k],
            decreases g.rw_out_count-i,
        {
            if block_id(b.geom,g.rw_out[i]).unwrap() != b.cand.blocks[i] { return false; }
            i += 1;
        }
        true
    }

    fn make_view(&self, r: &AttemptReceiptV2) -> (s: SnapViewV2)
        requires self.matches_receipt(*r), outputs_fit(*r),
        ensures s.valid(self.spec_geom()), s.version == self.spec_active().version+1,
            s.cursor == r.spec_desc().beat_id, s.scalar == r.spec_scalar_export(),
            s.nblocks == r.spec_desc().grant.declared_out_count,
            forall|i: int| 0 <= i < s.nblocks ==> {
                &&& #[trigger] s.out@[i] == published_prefix(r.spec_desc().grant.rw_out@[i],r.spec_out_lens()@[i])
                &&& s.lens@[i] == r.spec_out_lens()@[i]
                &&& s.blocks@[i] == self.book.cand.blocks@[i]
            },
    {
        proof { use_type_invariant(self); }
        let b = &self.book;
        let g = &r.desc.grant;
        proof { rw_layout(b.geom,*g); }
        let mut s = empty_view();
        s.version = b.current.version + 1;
        s.cursor = r.desc.beat_id;
        s.scalar = r.scalar_export;
        s.nblocks = g.declared_out_count as u8;
        let mut i = 0usize;
        while i < g.declared_out_count
            invariant *g == r.desc.grant, lengths(r.desc), outputs_fit(*r),
                counts(*g), i <= g.declared_out_count, s.nblocks == g.declared_out_count,
                s.version == b.current.version+1, s.cursor == r.desc.beat_id, s.scalar == r.scalar_export,
                forall|k: int| 0 <= k < i ==> {
                    &&& #[trigger] s.out@[k] == published_prefix(g.rw_out@[k],r.out_lens@[k])
                    &&& s.lens@[k] == r.out_lens@[k]
                    &&& s.blocks@[k] == b.cand.blocks@[k]
                },
            decreases g.declared_out_count-i,
        {
            let ghost prev = s;
            s.blocks[i] = b.cand.blocks[i];
            proof {
                lemma_rw_capacity(r.desc,i as int);
                assert(r.spec_out_lens()@[i as int] <= output_capacity(r.desc,i as int));
                assert(r.out_lens@[i as int] <= MAX_V1L_ROWS);
            }
            s.out[i] = PageRange { base_pfn: g.rw_out[i].base_pfn,
                page_count: pages_for_len(r.out_lens[i]) };
            s.lens[i] = r.out_lens[i] as u32;
            assert forall|k: int| 0 <= k < i+1 implies {
                &&& #[trigger] s.out@[k] == published_prefix(g.rw_out@[k],r.out_lens@[k])
                &&& s.lens@[k] == r.out_lens@[k]
                &&& s.blocks@[k] == b.cand.blocks@[k]
            } by {
                if k < i { assert(prev.out@[k] == published_prefix(g.rw_out@[k],r.out_lens@[k])); }
            }
            i += 1;
        }
        proof {
            assert forall|k: int| 0 <= k < s.nblocks implies {
                let a = #[trigger] s.out@[k];
                &&& aligned(b.geom,a) && block(b.geom,a) == s.blocks@[k]
                &&& s.lens@[k] <= a.page_count * 512
            } by {
                assert(aligned(b.geom,g.rw_out@[k]));
                assert(s.out@[k] == published_prefix(g.rw_out@[k],r.out_lens@[k]));
                assert(s.lens@[k] == r.out_lens@[k]);
                assert(s.blocks@[k] == b.cand.blocks@[k]);
                assert(block(b.geom,g.rw_out@[k]) == b.cand.blocks@[k]);
                lemma_rw_capacity(r.desc,k);
                assert(r.spec_out_lens()@[k] <= output_capacity(r.desc,k));
            }
            assert forall|k: int| 0 <= k < s.nblocks implies {
                &&& #[trigger] s.out@[k] == published_prefix(r.spec_desc().grant.rw_out@[k],r.spec_out_lens()@[k])
                &&& s.lens@[k] == r.spec_out_lens()@[k]
                &&& s.blocks@[k] == self.book.cand.blocks@[k]
            } by {
                assert(k < i);
                assert(s.out@[k] == published_prefix(g.rw_out@[k],r.out_lens@[k]));
                assert(s.lens@[k] == r.out_lens@[k]);
                assert(s.blocks@[k] == b.cand.blocks@[k]);
            }
            assert forall|k: int| 0 <= k < s.nblocks implies s.blocks@[k] == b.cand.blocks@[k] by {
                assert(s.out@[k] == published_prefix(g.rw_out@[k],r.out_lens@[k]));
            }
            assert(s.valid(b.geom));
        }
        s
    }

    fn discard_candidate(&mut self)
        ensures spec_withheld(*old(self),*final(self)),
    {
        proof { use_type_invariant(&*self); }
        let cand = Candidate::empty();
        *self = Self::from_book(Book { cand, ..self.book });
        assert forall|m: int| 0 <= m < 28 implies #[trigger] self.owner@[m] ==
            (if old(self).owner@[m] == OWNER_CAND { OWNER_FREE } else { old(self).owner@[m] }) by {
            assert(!cand.owns(m));
        }
    }

    // Consume only the matching pending token. A refused caller still owns
    // the token and can finish a dispatched attempt through revoke.
    pub fn abort_attempt(&mut self, cap: AttemptCapV2) -> (res: Result<(),AttemptCapV2>)
        ensures res.is_ok() == (cap.spec_phase() == AttemptPhaseV2::Pending
            && old(self).spec_cand_live() && cap.spec_auth_gen() == old(self).spec_auth_gen()
            && cap.spec_pub_id() == old(self).spec_pub_id() && cap.spec_attempt_id() == old(self).spec_attempt_id()),
            res.is_err() ==> *final(self) == *old(self) && res->Err_0 == cap,
            res.is_ok() ==> spec_withheld(*old(self),*final(self)),
    {
        if !matches!(cap.phase, AttemptPhaseV2::Pending) || !self.book.cand.live
            || cap.auth_gen != self.book.auth_gen || cap.pub_id != self.book.pub_id
            || cap.attempt_id != self.book.attempt_id { return Err(cap); }
        self.discard_candidate();
        Ok(())
    }

    pub fn publish_or_withhold_attempt(&mut self, r: AttemptReceiptV2) -> (out: PublishOutcomeV2)
        ensures final(self).spec_inv(),
            (out == PublishOutcomeV2::Rejected) == !old(self).matches_receipt(r),
            out == PublishOutcomeV2::Rejected ==> *final(self) == *old(self),
            (out == PublishOutcomeV2::Published) == (old(self).matches_receipt(r) && publishable(r)),
            out == PublishOutcomeV2::Published ==> spec_published(*old(self),*final(self),r),
            out is Withheld ==> spec_withheld(*old(self),*final(self)),
    {
        match self.commit_attempt_v2(r) {
            Ok(out) => out,
            Err(_) => PublishOutcomeV2::Withheld(WithholdReasonV2::Shape),
        }
    }

    pub fn commit_attempt_v2(&mut self, r: AttemptReceiptV2) -> (res: Result<PublishOutcomeV2,PubErrV2>)
        ensures final(self).spec_inv(),
            (res == Ok(PublishOutcomeV2::Rejected)) == !old(self).matches_receipt(r),
            res == Ok(PublishOutcomeV2::Rejected) ==> *final(self) == *old(self),
            res.is_err() == (old(self).matches_receipt(r) && r.spec_clean() && !outputs_fit(r)),
            res.is_err() ==> res == Err(PubErrV2::LenMismatch) && spec_withheld(*old(self),*final(self)),
            (res == Ok(PublishOutcomeV2::Published)) == (old(self).matches_receipt(r) && publishable(r)),
            res == Ok(PublishOutcomeV2::Published) ==> spec_published(*old(self),*final(self),r),
            res.is_ok() && res->Ok_0 is Withheld ==> spec_withheld(*old(self),*final(self)),
            old(self).matches_receipt(r) && !r.spec_clean() && r.spec_fuel_exhausted() && !r.spec_interrupted()
                ==> res == Ok(PublishOutcomeV2::Withheld(WithholdReasonV2::FuelExhausted)),
    {
        proof { use_type_invariant(&*self); }
        if !self.matches(&r) { return Ok(PublishOutcomeV2::Rejected); }
        let b = self.book;
        let g = &r.desc.grant;
        let cand = Candidate::empty();
        if r.clean && !check_out_lens(&r) {
            self.discard_candidate();
            return Err(PubErrV2::LenMismatch);
        }
        if !r.clean || r.interrupted || r.fuel_exhausted || r.nrows != g.expected_nrows
            || r.ncols != g.declared_out_count {
            self.discard_candidate();
            return Ok(PublishOutcomeV2::Withheld(if r.interrupted { WithholdReasonV2::Interrupted }
                else if r.fuel_exhausted { WithholdReasonV2::FuelExhausted }
                else if !r.clean { WithholdReasonV2::Fault } else { WithholdReasonV2::Shape }));
        }
        let current = self.make_view(&r);
        let keep = b.nleases > 0 && b.pinned != b.active;
        let active = if keep { b.active } else { 3 - b.active };
        let retained = if keep { b.retained } else if b.nleases > 0 { b.current } else { empty_view() };
        proof {
            assert forall|m: int| current.owns(m) implies !retained.owns(m) by {
                let k = choose|k: int| 0 <= k < current.nblocks && current.blocks@[k] == m;
                assert(current.out@[k] == published_prefix(g.rw_out@[k],r.spec_out_lens()@[k]));
                assert(b.cand.owns(m));
            }
        }
        *self = Self::from_book(Book { current, retained, active, cand, ..b });
        assert forall|i: int| g.declared_out_count <= i < g.rw_out_count implies
            self.owner@[block(b.geom,#[trigger] g.rw_out@[i])] == OWNER_FREE by {
            let m = block(b.geom,g.rw_out@[i]);
            assert(b.cand.owns(m));
            if current.owns(m) {
                let k = choose|k: int| 0 <= k < current.nblocks && current.blocks@[k] == m;
                assert(current.out@[k] == published_prefix(g.rw_out@[k],r.spec_out_lens()@[k]));
                assert(b.cand.blocks@[k] != b.cand.blocks@[i]);
            }
            assert(!cand.owns(m));
        }
        // Instantiate both views at the same output index. Do not rely on
        // cross-trigger inference between the candidate and snapshot arrays.
        assert forall|i: int| 0 <= i < current.nblocks implies {
            &&& #[trigger] current.out@[i] == published_prefix(g.rw_out@[i],r.spec_out_lens()@[i])
            &&& current.lens@[i] == r.spec_out_lens()@[i]
            &&& current.blocks@[i] == block(b.geom,g.rw_out@[i])
        } by {
            assert(current.out@[i] == published_prefix(g.rw_out@[i],r.spec_out_lens()@[i]));
            assert(current.blocks@[i] == b.cand.blocks@[i]);
            assert(b.cand.blocks@[i] == block(b.geom,g.rw_out@[i]));
        }
        assert(outputs_fit(r));
        assert(publishable(r));
        assert(spec_published(*old(self),*self,r));
        Ok(PublishOutcomeV2::Published)
    }
}

// Every populated RW entry has a logical region, even for sparse masks.
proof fn rank_index(mask: u16, r: int, i: int) -> (k: int)
    requires 0 <= r <= 16, 0 <= i < rank(mask,r),
    ensures 0 <= k < r, marked(mask,k), rank(mask,k) == i,
    decreases r,
{
    if rank(mask,r-1) == i { r-1 } else { rank_index(mask,r-1,i) }
}

proof fn lemma_rw_capacity(d: AttemptDescriptorV2, i: int)
    requires lengths(d), 0 <= i < d.grant.rw_out_count,
    ensures output_capacity(d,i) <= d.grant.rw_out@[i].page_count * 512,
        output_capacity(d,i) <= MAX_V1L_ROWS,
{
    let k = rank_index(d.rw_mask,16,i);
    lemma_region_of(d.rw_mask,k);
    assert(len_ok(d,k));
}

pub open spec fn same_attempt(p: PublisherV2, r: AttemptReceiptV2) -> bool {
    &&& p.spec_auth_gen() == r.spec_auth_gen() && p.spec_pub_id() == r.spec_pub_id()
    &&& p.spec_attempt_id() == r.spec_attempt_id() && !r.spec_retired()
}

pub proof fn lemma_begin_receipt(p: PublisherV2, q: PublisherV2, r: AttemptReceiptV2)
    requires spec_begin_v2(p,q,r.spec_desc()), same_attempt(q,r),
    ensures q.matches_receipt(r),
{}

pub proof fn lemma_withhold_restores_pool(p: PublisherV2, q: PublisherV2,
    end: PublisherV2, d: AttemptDescriptorV2)
    requires spec_begin_v2(p,q,d), spec_withheld(q,end),
    ensures p.spec_owner() == end.spec_owner(), p.spec_active() == end.spec_active(),
        p.spec_retained() == end.spec_retained(), p.spec_free_blocks() == end.spec_free_blocks(),
{
    assert forall|m: int| 0 <= m < 28 implies p.spec_owner()[m] == end.spec_owner()[m] by {
        assert(!p.book.cand.owns(m));
        assert(!end.book.cand.owns(m));
        assert(p.book.current.owns(m) == end.book.current.owns(m));
        assert(p.book.retained.owns(m) == end.book.retained.owns(m));
    }
    assert(p.spec_owner() =~= end.spec_owner());
}

pub proof fn lemma_publish_preserves_inv(p: PublisherV2, q: PublisherV2, r: AttemptReceiptV2)
    requires spec_published(p,q,r) || spec_withheld(p,q),
    ensures q.spec_inv(), !q.spec_cand_live(), q.spec_free_blocks() >= 12,
        q.spec_leases(1) == 0 || q.spec_leases(2) == 0,
        forall|i: int| 0 <= i < q.spec_active().nblocks ==>
            q.spec_owner()[#[trigger] q.spec_active().blocks@[i] as int] == q.spec_active_tag(),
{
    assert forall|i: int| 0 <= i < q.spec_active().nblocks implies
        q.spec_owner()[#[trigger] q.spec_active().blocks@[i] as int] == q.spec_active_tag() by {
        assert(q.spec_active().owns(q.spec_active().blocks@[i] as int));
    }
}
}

const _: () = assert!(2 * MAX_DECLARED_OUT + MAX_RW_RANGES <= V1L_BLOCKS);
const _: () = assert!(core::mem::size_of::<PageRange>() < 1024);
const _: () = assert!(core::mem::size_of::<PoolGeom>() < 1024);
const _: () = assert!(core::mem::size_of::<AttemptPageGrantV2>() < 1024);
const _: () = assert!(core::mem::size_of::<AttemptDescriptorV2>() < 1024);
const _: () = assert!(core::mem::size_of::<PubErrV2>() < 1024);
const _: () = assert!(core::mem::size_of::<AttemptPhaseV2>() < 1024);
const _: () = assert!(core::mem::size_of::<ExitV2>() < 1024);
const _: () = assert!(core::mem::size_of::<AttemptCapV2>() < 1024);
const _: () = assert!(core::mem::size_of::<AttemptReceiptV2>() < 1024);
const _: () = assert!(core::mem::size_of::<SnapViewV2>() < 1024);
const _: () = assert!(core::mem::size_of::<Candidate>() < 1024);
const _: () = assert!(core::mem::size_of::<ReaderPinV2>() < 1024);
const _: () = assert!(core::mem::size_of::<Book>() < 1024);
const _: () = assert!(core::mem::size_of::<PublisherV2>() < 1024);
const _: () = assert!(core::mem::size_of::<WithholdReasonV2>() < 1024);
const _: () = assert!(core::mem::size_of::<PublishOutcomeV2>() < 1024);
