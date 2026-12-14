//! Stage 10A. Metadata only. Physical page contents, mapping and the final
//! hardware pointer swap belong to the HAL. All intervals are half open.
#![no_std]

extern crate beat_pub_v2_geom;
pub use beat_pub_v2_geom::*;
extern crate cap_pt;

use cap_pt::{Rights, MAX_PFN_39, unmapped_rights};
use core::sync::atomic::{AtomicU64, Ordering};
use vstd::prelude::*;

verus! {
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
        if p >= a.base_pfn as u64 && p - (a.base_pfn as u64) < a.page_count as u64 { return true; }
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
    out_lens: [usize; 16],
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
        if p >= g.code_pfn as u64 && p - (g.code_pfn as u64) < V1L_CODE_SLOTS as u64 { rights(true,false,true) }
        else if p == g.ctx_pfn as u64 || contains(&g.ro_in,g.ro_in_count,p) { rights(true,false,false) }
        else if p == g.stack_pfn as u64 || p == g.scalar_out_pfn as u64 || contains(&g.rw_out,g.rw_out_count,p) {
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

    pub fn complete_and_revoke(self, exit: ExitV2, out_lens: [usize; 16]) -> (r: AttemptReceiptV2)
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
    pub closed spec fn spec_out_lens(self) -> [usize; 16] { self.out_lens }
    pub fn out_lens(&self) -> (a: &[usize; 16]) ensures *a == self.spec_out_lens() { &self.out_lens }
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

// P1-P2. A tag is present exactly at the indices in its list. Painting
// overlapping generations counts a shared block only once.
pub open spec fn listed(xs: Seq<u8>, n: int, m: int) -> bool {
    exists|i: int| 0 <= i < n && #[trigger] xs[i] == m
}

pub open spec fn distinct(xs: Seq<u8>, n: int) -> bool {
    &&& 0 <= n <= xs.len()
    &&& forall|i: int| 0 <= i < n ==> #[trigger] xs[i] < 48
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

fn paint<const N: usize>(owner: &mut [u8; 48], xs: &[u8; N], n: u8, tag: u8)
    requires tag != 0, distinct(xs@,n as int),
    ensures zeros(final(owner)@,48) >= zeros(old(owner)@,48)-n,
        forall|m: int| 0 <= m < 48 ==> #[trigger] final(owner)@[m] ==
            (if listed(xs@,n as int,m) { old(owner)@[m] | tag } else { old(owner)@[m] }),
{
    let mut i = 0usize;
    while i < n as usize
        invariant tag != 0, i <= n, distinct(xs@,n as int),
            zeros(owner@,48) >= zeros(old(owner)@,48)-i,
            forall|m: int| 0 <= m < 48 ==> #[trigger] owner@[m] ==
                (if listed(xs@,i as int,m) { old(owner)@[m] | tag } else { old(owner)@[m] }),
        decreases n-i,
    {
        let m = xs[i] as usize;
        assert(listed(xs@,n as int,m as int));
        assert(!listed(xs@,i as int,m as int));
        let ghost prev = owner@;
        owner[m] = owner[m] | tag;
        proof {
            lemma_zero_update(prev,owner@,m as int,48);
            assert forall|k: int| 0 <= k < 48 implies
                listed(xs@,i+1,k) == (listed(xs@,i as int,k) || k == m) by {}
        }
        i += 1;
    }
}

#[derive(Copy, Clone)]
pub struct SnapViewV2 {
    pub version: u64, pub cursor: u64, pub nblocks: u8, pub blocks: [u8; 16],
    pub out: [PageRange; 16], pub lens: [u32; 16], pub scalar: i64,
}

impl SnapViewV2 {
    pub open spec fn valid(self, h: PoolGeom) -> bool {
        &&& distinct(self.blocks@,self.nblocks as int)
        &&& forall|i: int| 0 <= i < self.nblocks ==> {
            let a = #[trigger] self.out@[i];
            &&& aligned(h,a) && block(h,a) == self.blocks@[i]
            &&& self.lens@[i] <= MAX_V1L_ROWS && used_bytes(self.lens@[i] as int,a.elem) <= a.page_count * 4096
        }
    }
    pub open spec fn owns(self, m: int) -> bool { listed(self.blocks@,self.nblocks as int,m) }
}

#[derive(Copy, Clone)]
struct Candidate {
    live: bool, blocks: [u8; 16], n: u8,
}

impl Candidate {
    spec fn owns(self, m: int) -> bool { listed(self.blocks@,self.n as int,m) }
    fn empty() -> (c: Self)
        ensures !c.live, c.n == 0,
    {
        Candidate { live: false, blocks: [0; 16], n: 0 }
    }
}

spec fn disjoint_lists(a: SnapViewV2, b: SnapViewV2, c: Candidate) -> bool {
    &&& forall|m: int| c.owns(m) ==> !a.owns(m) && !b.owns(m)
}

spec fn table(o: Seq<u8>, a: SnapViewV2, b: SnapViewV2, c: Candidate, t: u8) -> bool {
    &&& zeros(o,48) >= 48 - a.nblocks - b.nblocks - c.n
    &&& forall|m: int| 0 <= m < 48 ==> {
        let v = #[trigger] o[m];
        &&& v == ((if a.owns(m) { t } else { 0u8 })
            | (if b.owns(m) { (3-t) as u8 } else { 0u8 })
            | (if c.owns(m) { BIT_CAND } else { 0u8 }))
        &&& ((v & t) != 0) == a.owns(m)
        &&& ((v & ((3-t) as u8)) != 0) == b.owns(m)
        &&& ((v & BIT_CAND) != 0) == c.owns(m)
        &&& (v == BIT_CAND) == c.owns(m)
        &&& (v == 0) == (!a.owns(m) && !b.owns(m) && !c.owns(m))
    }
}

proof fn mask_bits(t: u8, x: bool, y: bool, z: bool, v: u8)
    requires 1 <= t <= 2, z ==> !x && !y,
        v == (((if x { 0u8 | t } else { 0u8 }) | (if y { (3-t) as u8 } else { 0u8 }))
            | (if z { 4u8 } else { 0u8 })),
    ensures ((v & t) != 0) == x, ((v & ((3-t) as u8)) != 0) == y,
        ((v & BIT_CAND) != 0) == z, (v == BIT_CAND) == z, (v == 0) == (!x && !y && !z),
{
    assert(((v & t) != 0) == x && ((v & ((3-t) as u8)) != 0) == y &&
        ((v & 4u8) != 0) == z && (v == 4) == z && (v == 0) == (!x && !y && !z)) by (bit_vector)
        requires 1 <= t <= 2, z ==> !x && !y,
            v == (((if x { 0u8 | t } else { 0u8 }) | (if y { (3-t) as u8 } else { 0u8 }))
                | (if z { 4u8 } else { 0u8 }));
}

fn rebuild(a: &SnapViewV2, b: &SnapViewV2, c: &Candidate, t: u8) -> (o: [u8; 48])
    requires 1 <= t <= 2, distinct(a.blocks@,a.nblocks as int), distinct(b.blocks@,b.nblocks as int),
        distinct(c.blocks@,c.n as int), disjoint_lists(*a,*b,*c),
    ensures table(o@,*a,*b,*c,t),
{
    let mut o = [0u8; 48];
    proof { all_free(o@,48); }
    let ghost blank = o@;
    paint(&mut o,&a.blocks,a.nblocks,t);
    let ghost first = o@;
    paint(&mut o,&b.blocks,b.nblocks,3-t);
    let ghost second = o@;
    paint(&mut o,&c.blocks,c.n,BIT_CAND);
    assert forall|m: int| 0 <= m < 48 implies {
        let v = #[trigger] o@[m];
        &&& v == ((if a.owns(m) { t } else { 0u8 })
            | (if b.owns(m) { (3-t) as u8 } else { 0u8 })
            | (if c.owns(m) { BIT_CAND } else { 0u8 }))
        &&& ((v & t) != 0) == a.owns(m)
        &&& ((v & ((3-t) as u8)) != 0) == b.owns(m)
        &&& ((v & BIT_CAND) != 0) == c.owns(m)
        &&& (v == BIT_CAND) == c.owns(m)
        &&& (v == 0) == (!a.owns(m) && !b.owns(m) && !c.owns(m))
    } by {
        let v = o@[m];
        assert(0u8 | t == t && t | 0u8 == t) by (bit_vector);
        let u = (3-t) as u8;
        assert(0u8 | u == u && u | 0u8 == u) by (bit_vector);
        assert(0u8 | 4u8 == 4u8) by (bit_vector);
        let w = (if a.owns(m) { t } else { 0u8 }) | (if b.owns(m) { u } else { 0u8 });
        assert(w | 0u8 == w) by (bit_vector);
        assert(blank[m] == 0);
        assert(first[m] == if a.owns(m) { t } else { 0u8 });
        let f = first[m];
        assert((f | 0u8) == f) by (bit_vector);
        assert(second[m] == if b.owns(m) { f | u } else { f });
        assert(second[m] == w);
        assert(v == if c.owns(m) { w | BIT_CAND } else { w });
        mask_bits(t,a.owns(m),b.owns(m),c.owns(m),v);
    }
    o
}

fn empty_view() -> (s: SnapViewV2)
    ensures s.nblocks == 0, s.version == 0, s.cursor == 0,
{
    SnapViewV2 { nblocks: 0, blocks: [0; 16], out: [PageRange { elem: ElemType::I64, base_pfn: 0, page_count: 0 }; 16],
        lens: [0; 16], version: 0, cursor: 0, scalar: 0 }
}

fn valid_view(h: PoolGeom, s: &SnapViewV2) -> (ok: bool)
    requires geometry(h),
    ensures ok == s.valid(h),
{
    if s.nblocks > 16 { return false; }
    let mut i = 0usize;
    while i < s.nblocks as usize
        invariant geometry(h), i <= s.nblocks <= 16, distinct(s.blocks@,i as int),
            forall|k: int| 0 <= k < i ==> {
                let a = #[trigger] s.out@[k];
                &&& aligned(h,a) && block(h,a) == s.blocks@[k]
                &&& s.lens@[k] <= MAX_V1L_ROWS && used_bytes(s.lens@[k] as int,a.elem) <= a.page_count * 4096
            },
        decreases s.nblocks-i,
    {
        let a = s.out[i];
        let m = match block_id(h,a) { Some(v) => v, None => return false };
        if m != s.blocks[i] || s.lens[i] > 4096 || prefix_bytes(s.lens[i] as usize,a.elem) > (a.page_count as usize)*4096 { return false; }
        let mut j = 0usize;
        while j < i
            invariant j <= i < s.nblocks <= 16, m == s.blocks@[i as int],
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
    owner: [u8; 48],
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
    pub open spec fn spec_free_blocks(self) -> int { zeros(self.spec_owner(),48) }

    fn from_book(b: Book) -> (p: Self)
        requires b.valid(),
        ensures p.book == b, p.inv_pool(),
    {
        let owner = rebuild(&b.current,&b.retained,&b.cand,b.active);
        PublisherV2 { book: b, owner }
    }

    pub fn new(geom: PoolGeom, init_blocks: [u8; 16], init_n: u8, init_out: [PageRange; 16],
        init_lens: [u32; 16]) -> (res: Result<Self,PubErrV2>)
        ensures res.is_ok() ==> ({
            let p = res->Ok_0;
            let a = p.spec_active();
            &&& p.spec_inv() && p.spec_geom() == geom && !p.spec_cand_live()
            &&& a.version == 0 && a.cursor == 0 && a.blocks == init_blocks && a.nblocks == init_n
            &&& a.out == init_out && a.lens == init_lens && p.spec_free_blocks() >= 48-init_n
        }),
    {
        if !check_geom(geom) { return Err(PubErrV2::RangeShape); }
        if init_n > 16 { return Err(PubErrV2::InvalidCount); }
        let current = SnapViewV2 { blocks: init_blocks, nblocks: init_n, out: init_out,
            lens: init_lens, scalar: 0, version: 0, cursor: 0 };
        if !valid_view(geom,&current) { return Err(PubErrV2::RangeShape); }
        let auth_gen = match fresh_gen() { Ok(v) => v, Err(e) => return Err(e) };
        let leases = [0u8; 8];
        proof { all_free(leases@,8); }
        let b = Book { geom, current, retained: empty_view(), active: BIT_SNAP0,
            cand: Candidate::empty(), auth_gen, pub_id: auth_gen, attempt_id: 0,
            leases, pinned: BIT_SNAP0, nleases: 0 };
        Ok(Self::from_book(b))
    }

    pub fn read_active(&self) -> (s: &SnapViewV2) ensures *s == self.spec_active() { &self.book.current }
    pub fn version(&self) -> (v: u64) ensures v == self.spec_active().version { self.book.current.version }
    pub fn cursor(&self) -> (v: u64) ensures v == self.spec_active().cursor { self.book.current.cursor }
    pub fn nblocks(&self) -> (v: u8) ensures v == self.spec_active().nblocks { self.book.current.nblocks }
    pub fn blocks(&self) -> (v: [u8; 16]) ensures v == self.spec_active().blocks { self.book.current.blocks }
    pub fn out(&self) -> (v: [PageRange; 16]) ensures v == self.spec_active().out { self.book.current.out }
    pub fn auth_gen(&self) -> (v: u64) ensures v == self.spec_auth_gen() { self.book.auth_gen }
    pub fn pub_id(&self) -> (v: u64) ensures v == self.spec_pub_id() { self.book.pub_id }
    pub fn attempt_id(&self) -> (v: u64) ensures v == self.spec_attempt_id() { self.book.attempt_id }

    pub fn free_blocks(&self) -> (n: usize)
        ensures n == self.spec_free_blocks(),
    {
        proof { use_type_invariant(self); }
        let mut n = 0usize;
        let mut i = 0usize;
        while i < V1L_BLOCKS
            invariant i <= V1L_BLOCKS, n <= i, n == zeros(self.owner@,i as int),
            decreases V1L_BLOCKS-i,
        {
            if self.owner[i] == 0 { n += 1; }
            i += 1;
        }
        n
    }

    pub fn block_owner(&self, m: usize) -> (v: Option<u8>)
        ensures v == if m < 48 { Some(self.spec_owner()[m as int]) } else { None },
    {
        if m < 48 { Some(self.owner[m]) } else { None }
    }
}

// The owner table counts the two snapshots and the entire candidate, including
// scratch. There is no slack in the 16 + 16 + 16 case.
pub proof fn lemma_pool_liveness(tracked p: &PublisherV2, need: usize)
    requires !p.spec_cand_live(), need <= MAX_RW_RANGES,
    ensures 2 * MAX_SNAP_BLOCKS + MAX_RW_RANGES <= V1L_BLOCKS,
        p.spec_free_blocks() >= V1L_BLOCKS - p.spec_active().nblocks - p.spec_retained().nblocks,
        p.spec_free_blocks() >= need,
{
    use_type_invariant(p);
}

pub proof fn lemma_free_capacity(tracked p: &PublisherV2)
    requires !p.spec_cand_live(),
    ensures p.spec_free_blocks() >= 16,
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
        p.spec_owner()[block(p.spec_geom(),#[trigger] g.rw_out@[i])] == 0
}

// Ownership alone does not bound the readable prefix of a published block.
pub open spec fn published_input(s: SnapViewV2, rg: PageRange, n: usize) -> bool {
    exists|k: int| 0 <= k < s.nblocks && #[trigger] s.out@[k] == rg && n <= s.lens@[k]
}

pub proof fn lemma_typed_read(s: SnapViewV2, rg: PageRange, n: usize)
    requires published_input(s,rg,n),
    ensures exists|k: int| 0 <= k < s.nblocks && #[trigger] s.out@[k] == rg
        && s.out@[k].elem == rg.elem && n <= s.lens@[k],
{
    let k = choose|k: int| 0 <= k < s.nblocks && s.out@[k] == rg && n <= s.lens@[k];
    assert(s.out@[k].elem == rg.elem);
}

fn published_range(s: &SnapViewV2, rg: PageRange, n: usize) -> (ok: bool)
    requires s.nblocks <= 16,
    ensures ok == published_input(*s,rg,n),
{
    let mut k = 0usize;
    while k < s.nblocks as usize
        invariant k <= s.nblocks <= 16,
            forall|j: int| 0 <= j < k ==> #[trigger] s.out@[j] != rg || n > s.lens@[j],
        decreases s.nblocks-k,
    {
        let a = s.out[k];
        if a.base_pfn == rg.base_pfn && a.page_count == rg.page_count && matches!((a.elem,rg.elem),(ElemType::I64,ElemType::I64) | (ElemType::U32,ElemType::U32) | (ElemType::U8,ElemType::U8)) && n <= s.lens[k] as usize {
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
        p.spec_owner()[block(p.spec_geom(),#[trigger] g.ro_in@[i])] & p.spec_active_tag() != 0
        && published_input(p.spec_active(),g.ro_in@[i],g.region_lens@[spec_region_of(d.ro_mask,i)] as usize)
}

pub open spec fn carry_ok(s: SnapViewV2, d: AttemptDescriptorV2) -> bool {
    let c = d.carry;
    &&& c.count + d.grant.declared_out_count <= MAX_SNAP_BLOCKS
    &&& forall|i: int| 0 <= i < c.count ==> #[trigger] c.entries@[i].src_out_idx < s.nblocks
    &&& forall|i: int,j: int| 0 <= i < j < c.count ==>
        c.entries@[i].src_out_idx != c.entries@[j].src_out_idx
}

fn check_carry(s: &SnapViewV2, d: &AttemptDescriptorV2) -> (ok: bool)
    ensures ok == carry_ok(*s,*d),
{
    let c = &d.carry;
    if c.count as usize > MAX_SNAP_BLOCKS || d.grant.declared_out_count > MAX_SNAP_BLOCKS - c.count as usize {
        return false;
    }
    let mut i = 0usize;
    while i < c.count as usize
        invariant *c == d.carry, i <= c.count <= 16,
            forall|k: int| 0 <= k < i ==> #[trigger] c.entries@[k].src_out_idx < s.nblocks,
            forall|k: int,l: int| 0 <= k < l < i ==> c.entries@[k].src_out_idx != c.entries@[l].src_out_idx,
        decreases c.count-i,
    {
        let src = c.entries[i].src_out_idx;
        if src >= s.nblocks { return false; }
        let mut j = 0usize;
        while j < i
            invariant *c == d.carry, j <= i < c.count <= 16, src == c.entries@[i as int].src_out_idx,
                forall|k: int| 0 <= k < j ==> #[trigger] c.entries@[k].src_out_idx != src,
            decreases i-j,
        {
            if c.entries[j].src_out_idx == src { return false; }
            j += 1;
        }
        i += 1;
    }
    true
}

// The pool-dependent seventh check follows the six pure layout checks.
// A publisher can also be busy, stale, or out of generation numbers.
pub open spec fn spec_grant_v2_err(p: PublisherV2, d: AttemptDescriptorV2) -> Option<PubErrV2> {
    let e = spec_layout_v2_err(p.spec_geom(),d);
    if p.spec_cand_live() { Some(PubErrV2::AttemptAlreadyActive) }
    else if e.is_some() { e }
    else if p.spec_active().version != d.base_version { Some(PubErrV2::BaseMismatch) }
    else if p.spec_attempt_id() == u64::MAX || p.spec_active().version == u64::MAX { Some(PubErrV2::VersionOverflow) }
    else if !carry_ok(p.spec_active(),d) { Some(PubErrV2::InvalidCount) }
    else if !spec_ro_blocks_in_active(p,d) || !spec_rw_blocks_were_free(p,d.grant) {
        Some(PubErrV2::BlockBusy)
    } else { None }
}

// A second alias cannot rescue a nonempty read of an empty column:
// distinct live entries have distinct blocks. Earlier validation errors
// retain their priority, including malformed page counts and stale versions.
pub proof fn lemma_empty_reader_busy(tracked p: &PublisherV2, d: AttemptDescriptorV2, r: int, k: int)
    requires spec_grant_v2_valid(p.spec_geom(),d), !p.spec_cand_live(), carry_ok(p.spec_active(),d),
        d.base_version == p.spec_active().version, d.base_version < u64::MAX,
        p.spec_attempt_id() < u64::MAX, 0 <= r < 32, marked(d.ro_mask,r),
        d.grant.region_lens@[r] > 0, 0 <= k < p.spec_active().nblocks,
        p.spec_active().out@[k] == mapped_range(d,r), p.spec_active().lens@[k] == 0,
    ensures spec_grant_v2_err(*p,d) == Some(PubErrV2::BlockBusy),
{
    use_type_invariant(p);
    lemma_region_of(d.ro_mask,r);
    let s = p.spec_active();
    let i = rank(d.ro_mask,r);
    let a = d.grant.ro_in@[i];
    let n = d.grant.region_lens@[r] as usize;
    assert(len_ok(d,r));
    if published_input(s,a,n) {
        let j = choose|j: int| 0 <= j < s.nblocks && s.out@[j] == a && n <= s.lens@[j];
        assert(s.blocks@[j] == block(p.spec_geom(),a) && s.blocks@[k] == block(p.spec_geom(),a));
        assert(j == k);
    }
    assert(!spec_ro_blocks_in_active(*p,d));
}

pub proof fn lemma_type_mismatch_busy(tracked p: &PublisherV2, d: AttemptDescriptorV2, r: int, k: int)
    requires spec_grant_v2_valid(p.spec_geom(),d), !p.spec_cand_live(), carry_ok(p.spec_active(),d),
        d.base_version == p.spec_active().version, d.base_version < u64::MAX,
        p.spec_attempt_id() < u64::MAX, 0 <= r < 32, marked(d.ro_mask,r),
        0 <= k < p.spec_active().nblocks,
        p.spec_active().out@[k].base_pfn == mapped_range(d,r).base_pfn,
        p.spec_active().out@[k].elem != mapped_range(d,r).elem,
    ensures spec_grant_v2_err(*p,d) == Some(PubErrV2::BlockBusy),
{
    use_type_invariant(p);
    lemma_region_of(d.ro_mask,r);
    let s = p.spec_active();
    let i = rank(d.ro_mask,r);
    let a = d.grant.ro_in@[i];
    let n = d.grant.region_lens@[r] as usize;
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
    &&& q.spec_attempt_id() == p.spec_attempt_id() + 1
    &&& p.spec_active_tag() == q.spec_active_tag()
    &&& p.spec_active() == q.spec_active() && p.spec_retained() == q.spec_retained()
    &&& spec_grant_v2_valid(p.spec_geom(),d)
    &&& carry_ok(p.spec_active(),d)
    &&& spec_ro_blocks_in_active(p,d) && spec_rw_blocks_were_free(p,d.grant)
    &&& forall|i: int| 0 <= i < d.grant.rw_out_count ==>
        q.spec_owner()[block(p.spec_geom(),#[trigger] d.grant.rw_out@[i])] == BIT_CAND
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
        if b.cand.live { return Err(PubErrV2::AttemptAlreadyActive); }
        if let Err(e) = validate_grant_v2(h,&d) { return Err(e); }
        if d.base_version != b.current.version { return Err(PubErrV2::BaseMismatch); }
        if b.attempt_id == u64::MAX || b.current.version == u64::MAX { return Err(PubErrV2::VersionOverflow); }
        if !check_carry(&b.current,&d) { return Err(PubErrV2::InvalidCount); }
        let g = &d.grant;
        proof { rw_layout(h,*g); }
        let mut i = 0usize;
        while i < g.ro_in_count
            invariant i <= g.ro_in_count <= 16, *self == *old(self), geometry(h),
                b == self.book, h == b.geom, *g == d.grant, spec_grant_v2_valid(h,d),
                !b.cand.live, d.base_version == b.current.version, carry_ok(b.current,d),
                b.attempt_id != u64::MAX, b.current.version != u64::MAX,
                forall|k: int| 0 <= k < g.ro_in_count ==> aligned(h,#[trigger] g.ro_in@[k]),
                forall|k: int| 0 <= k < i ==> self.owner@[block(h,#[trigger] g.ro_in@[k])] & b.active != 0,
                b.current.nblocks <= 16,
                forall|k: int| 0 <= k < i ==> published_input(b.current,#[trigger] g.ro_in@[k],g.region_lens@[spec_region_of(d.ro_mask,k)] as usize),
            decreases g.ro_in_count-i,
        {
            let m = block_id(h,g.ro_in[i]).unwrap() as usize;
            let region = region_of(d.ro_mask,i);
            if self.owner[m] & b.active == 0 || !published_range(&b.current,g.ro_in[i],g.region_lens[region] as usize) {
                return Err(PubErrV2::BlockBusy);
            }
            i += 1;
        }
        let mut blocks = [0u8; 16];
        i = 0;
        while i < g.rw_out_count
            invariant i <= g.rw_out_count <= 16, *self == *old(self), geometry(h),
                b == self.book, h == b.geom, *g == d.grant, spec_grant_v2_valid(h,d),
                !b.cand.live, d.base_version == b.current.version, carry_ok(b.current,d),
                b.attempt_id != u64::MAX, b.current.version != u64::MAX,
                forall|k: int| 0 <= k < g.rw_out_count ==> aligned(h,#[trigger] g.rw_out@[k]),
                forall|k: int| 0 <= k < i ==> blocks@[k] == block(h,#[trigger] g.rw_out@[k]),
                forall|k: int| 0 <= k < i ==> self.owner@[block(h,#[trigger] g.rw_out@[k])] == 0,
            decreases g.rw_out_count-i,
        {
            let m = block_id(h,g.rw_out[i]).unwrap() as usize;
            if self.owner[m] != 0 { return Err(PubErrV2::BlockBusy); }
            blocks[i] = m as u8;
            i += 1;
        }
        let cand = Candidate { live: true, blocks, n: g.rw_out_count as u8 };
        let attempt_id = b.attempt_id + 1;
        proof {
            assert forall|x: int,y: int| 0 <= x < y < cand.n implies blocks@[x] != blocks@[y] by {
                assert(block(h,g.rw_out@[x]) != block(h,g.rw_out@[y]));
            }
            assert forall|x: int| 0 <= x < cand.n implies blocks@[x] < 48 by {
                assert(aligned(h,g.rw_out@[x]));
            }
            assert forall|m: int| cand.owns(m) implies !b.current.owns(m) && !b.retained.owns(m) by {
                let k = choose|k: int| 0 <= k < cand.n && blocks@[k] == m;
                assert(self.owner@[block(h,g.rw_out@[k])] == 0);
            }
        }
        *self = Self::from_book(Book { cand, attempt_id, ..b });
        assert forall|k: int| 0 <= k < g.rw_out_count implies
            self.owner@[block(h,#[trigger] g.rw_out@[k])] == BIT_CAND by {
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
    assert(p.spec_owner()[m] == 0);
}

pub proof fn lemma_ro_block_active(tracked p: &PublisherV2, tracked q: &PublisherV2,
    d: AttemptDescriptorV2, i: int)
    requires spec_begin_v2(*p,*q,d), 0 <= i < d.grant.ro_in_count,
    ensures published_input(p.spec_active(),d.grant.ro_in@[i],d.grant.region_lens@[spec_region_of(d.ro_mask,i)] as usize),
        q.spec_active().owns(block(p.spec_geom(),d.grant.ro_in@[i])),
        q.spec_owner()[block(p.spec_geom(),d.grant.ro_in@[i])] != BIT_CAND,
{
    rw_layout(p.spec_geom(),d.grant);
    let m = block(p.spec_geom(),d.grant.ro_in@[i]);
    assert(p.spec_owner()[m] & p.spec_active_tag() != 0);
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
                    && forall|m: int| 0 <= m < 48 ==> (#[trigger] final(self).spec_owner()[m] == 0
                        <==> old(self).spec_owner()[m] == 0 ||
                            (old(self).spec_retained().owns(m) && !old(self).spec_active().owns(m))))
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
    d.grant.region_lens@[spec_region_of(d.rw_mask,i)] as usize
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
        if r.out_lens[j] > g.region_lens[region] as usize { return false; }
        j += 1;
    }
    true
}

pub open spec fn publishable(r: AttemptReceiptV2) -> bool {
    let g = r.spec_desc().grant;
    r.spec_clean() && !r.spec_interrupted() && !r.spec_fuel_exhausted()
        && r.spec_nrows() == g.expected_nrows && r.spec_ncols() == g.declared_out_count && outputs_fit(r)
}

pub open spec fn carried(old_view: SnapViewV2, new_view: SnapViewV2, d: AttemptDescriptorV2) -> bool {
    let base = d.grant.declared_out_count;
    &&& carry_ok(old_view,d)
    &&& new_view.nblocks == base + d.carry.count
    &&& forall|i: int| 0 <= i < d.carry.count ==> {
        let k = (#[trigger] d.carry.entries@[i]).src_out_idx as int;
        &&& new_view.out@[base+i] == old_view.out@[k]
        &&& new_view.blocks@[base+i] == old_view.blocks@[k]
        &&& new_view.lens@[base+i] == old_view.lens@[k]
    }
}

pub open spec fn spec_published(p: PublisherV2, q: PublisherV2, r: AttemptReceiptV2) -> bool {
    let a = q.spec_active();
    let g = r.spec_desc().grant;
    &&& q.spec_inv() && !q.spec_cand_live() && publishable(r)
    &&& a.version == p.spec_active().version + 1 && a.cursor == r.spec_desc().beat_id
    &&& a.scalar == r.spec_scalar_export() && carried(p.spec_active(),a,r.spec_desc())
    &&& q.spec_geom() == p.spec_geom()
    &&& (p.spec_leases(p.spec_active_tag()) > 0 ==> q.spec_retained() == p.spec_active())
    &&& (p.spec_leases((3-p.spec_active_tag()) as u8) > 0 ==> q.spec_retained() == p.spec_retained())
    &&& forall|i: int| 0 <= i < g.declared_out_count ==> {
        &&& #[trigger] a.out@[i] == published_prefix(g.rw_out@[i],r.spec_out_lens()@[i])
        &&& a.lens@[i] == r.spec_out_lens()@[i]
        &&& a.blocks@[i] == block(p.spec_geom(),g.rw_out@[i])
    }
    &&& forall|i: int| g.declared_out_count <= i < g.rw_out_count ==>
        q.spec_owner()[block(p.spec_geom(),#[trigger] g.rw_out@[i])] == 0
}

// Exact policy for every canonical read at a published base. Reading
// the full compacted length always succeeds at this check. No different
// snapshot entry can lend rows to a request past that length.
pub proof fn lemma_compacted_reread(p: PublisherV2, q: PublisherV2, receipt: AttemptReceiptV2,
    j: int, n: usize)
    requires spec_published(p,q,receipt), 0 <= j < receipt.spec_desc().grant.declared_out_count, n <= MAX_V1L_ROWS,
    ensures ({
        let a = receipt.spec_desc().grant.rw_out@[j];
        let len = receipt.spec_out_lens()@[j];
        let s = q.spec_active();
        &&& s.out@[j].base_pfn == a.base_pfn && s.out@[j].page_count == pages_for(len,a.elem)
        &&& published_input(s,published_prefix(a,len),len)
        &&& (published_input(s,published_prefix(a,n),n) <==>
            n <= len && pages_for(n,a.elem) == pages_for(len,a.elem))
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
    } else if n <= len && pages_for(n,a.elem) == pages_for(len,a.elem) {
        assert(s.out@[j] == b);
        assert(false);
    }
}

pub open spec fn spec_withheld(p: PublisherV2, q: PublisherV2) -> bool {
    &&& q.spec_inv() && !q.spec_cand_live()
    &&& q.spec_active() == p.spec_active() && q.spec_retained() == p.spec_retained()
    &&& q.spec_active_tag() == p.spec_active_tag()
    &&& forall|m: int| 0 <= m < 48 ==> #[trigger] q.spec_owner()[m] ==
        (if p.spec_owner()[m] == BIT_CAND { 0 } else { p.spec_owner()[m] })
}

impl PublisherV2 {
    pub closed spec fn matches_receipt(self, r: AttemptReceiptV2) -> bool {
        let b = self.book;
        let g = r.desc.grant;
        &&& b.cand.live && !r.retired && b.auth_gen == r.auth_gen && b.pub_id == r.pub_id
        &&& b.attempt_id == r.attempt_id && r.desc.base_version == b.current.version
        &&& carry_ok(b.current,r.desc) && spec_grant_v2_valid(b.geom,r.desc) && g.rw_out_count == b.cand.n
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
            || !check_carry(&b.current,&r.desc) || g.rw_out_count != b.cand.n as usize || validate_grant_v2(b.geom,&r.desc).is_err() {
            return false;
        }
        proof { rw_layout(b.geom,*g); }
        let mut i = 0usize;
        while i < g.rw_out_count
            invariant i <= g.rw_out_count <= 16, g == &r.desc.grant, b == &self.book, geometry(b.geom),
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
            s.out[i] = PageRange { elem: g.rw_out[i].elem, base_pfn: g.rw_out[i].base_pfn,
                page_count: pages_for_len(r.out_lens[i],g.rw_out[i].elem) };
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
                &&& s.lens@[k] <= MAX_V1L_ROWS && used_bytes(s.lens@[k] as int,a.elem) <= a.page_count * 4096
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

    // Append the selected immutable suffix. The candidate prefix and old
    // snapshot are disjoint, even when an old block is also pinned.
    fn append_carry(&self, mut s: SnapViewV2, d: &AttemptDescriptorV2) -> (out: SnapViewV2)
        requires s.valid(self.spec_geom()), s.nblocks == d.grant.declared_out_count,
            carry_ok(self.spec_active(),*d),
            forall|k: int| 0 <= k < s.nblocks ==> self.book.cand.owns(#[trigger] s.blocks@[k] as int),
        ensures out.valid(self.spec_geom()), carried(self.spec_active(),out,*d),
            out.version == s.version, out.cursor == s.cursor, out.scalar == s.scalar,
            forall|i: int| 0 <= i < s.nblocks ==> #[trigger] out.out@[i] == s.out@[i]
                && out.lens@[i] == s.lens@[i] && out.blocks@[i] == s.blocks@[i],
    {
        proof { use_type_invariant(self); }
        let old_view = &self.book.current;
        let base = d.grant.declared_out_count;
        let ghost start = s;
        let mut i = 0usize;
        while i < d.carry.count as usize
            invariant base == start.nblocks == d.grant.declared_out_count,
                carry_ok(*old_view,*d), i <= d.carry.count,
                old_view == &self.book.current, self.inv_pool(), s.valid(self.spec_geom()),
                s.version == start.version, s.cursor == start.cursor, s.scalar == start.scalar,
                s.nblocks == base+i,
                forall|k: int| 0 <= k < base ==> self.book.cand.owns(#[trigger] start.blocks@[k] as int),
                forall|k: int| 0 <= k < base ==> #[trigger] s.out@[k] == start.out@[k]
                    && s.lens@[k] == start.lens@[k] && s.blocks@[k] == start.blocks@[k],
                forall|j: int| 0 <= j < i ==> {
                    let k = (#[trigger] d.carry.entries@[j]).src_out_idx as int;
                    &&& s.out@[base+j] == old_view.out@[k] && s.blocks@[base+j] == old_view.blocks@[k]
                    &&& s.lens@[base+j] == old_view.lens@[k]
                },
            decreases d.carry.count-i,
        {
            let src = d.carry.entries[i].src_out_idx as usize;
            let dst = base+i;
            let m = old_view.blocks[src];
            assert(old_view.owns(m as int));
            assert forall|k: int| 0 <= k < dst implies s.blocks@[k] != m by {
                if k < base {
                    assert(s.out@[k] == start.out@[k]);
                    assert(self.book.cand.owns(start.blocks@[k] as int));
                } else {
                    let j = d.carry.entries@[k-base].src_out_idx as int;
                    assert(j != src);
                    assert(s.blocks@[k] == old_view.blocks@[j]);
                    assert(old_view.blocks@[j] != m);
                }
            }
            let ghost prior = s;
            s.blocks[dst] = m;
            s.out[dst] = old_view.out[src];
            s.lens[dst] = old_view.lens[src];
            s.nblocks += 1;
            assert forall|k: int| 0 <= k < s.nblocks implies {
                let a = #[trigger] s.out@[k];
                &&& aligned(self.spec_geom(),a) && block(self.spec_geom(),a) == s.blocks@[k]
                &&& s.lens@[k] <= MAX_V1L_ROWS && used_bytes(s.lens@[k] as int,a.elem) <= a.page_count * 4096
            } by {
                if k < dst { assert(s.out@[k] == prior.out@[k]); }
                else { assert(s.out@[k] == old_view.out@[src as int]); }
            }
            i += 1;
        }
        s
    }

    fn discard_candidate(&mut self)
        ensures spec_withheld(*old(self),*final(self)),
    {
        proof { use_type_invariant(&*self); }
        let cand = Candidate::empty();
        *self = Self::from_book(Book { cand, ..self.book });
        assert forall|m: int| 0 <= m < 48 implies #[trigger] self.owner@[m] ==
            (if old(self).owner@[m] == BIT_CAND { 0 } else { old(self).owner@[m] }) by {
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
        let prefix = self.make_view(&r);
        assert forall|k: int| 0 <= k < prefix.nblocks implies b.cand.owns(#[trigger] prefix.blocks@[k] as int) by {
            assert(prefix.out@[k] == published_prefix(g.rw_out@[k],r.spec_out_lens()@[k]));
            assert(prefix.blocks@[k] == b.cand.blocks@[k]);
        }
        let current = self.append_carry(prefix,&r.desc);
        let keep = b.nleases > 0 && b.pinned != b.active;
        let active = if keep { b.active } else { 3 - b.active };
        let retained = if keep { b.retained } else if b.nleases > 0 { b.current } else { empty_view() };
        *self = Self::from_book(Book { current, retained, active, cand, ..b });
        assert forall|i: int| g.declared_out_count <= i < g.rw_out_count implies
            self.owner@[block(b.geom,#[trigger] g.rw_out@[i])] == 0 by {
            let m = block(b.geom,g.rw_out@[i]);
            assert(b.cand.owns(m));
            if current.owns(m) {
                let k = choose|k: int| 0 <= k < current.nblocks && current.blocks@[k] == m;
                if k < g.declared_out_count {
                    assert(current.out@[k] == prefix.out@[k]);
                    assert(prefix.out@[k] == published_prefix(g.rw_out@[k],r.spec_out_lens()@[k]));
                    assert(b.cand.blocks@[k] != b.cand.blocks@[i]);
                } else {
                    let src = r.desc.carry.entries@[k-g.declared_out_count].src_out_idx as int;
                    assert(b.current.blocks@[src] == m);
                    assert(b.current.owns(m));
                }
            }
            assert(!cand.owns(m));
        }
        // Instantiate both views at the same output index. Do not rely on
        // cross-trigger inference between the candidate and snapshot arrays.
        assert forall|i: int| 0 <= i < g.declared_out_count implies {
            &&& #[trigger] current.out@[i] == published_prefix(g.rw_out@[i],r.spec_out_lens()@[i])
            &&& current.lens@[i] == r.spec_out_lens()@[i]
            &&& current.blocks@[i] == block(b.geom,g.rw_out@[i])
        } by {
            assert(current.out@[i] == published_prefix(g.rw_out@[i],r.spec_out_lens()@[i]));
            assert(prefix.out@[i] == published_prefix(g.rw_out@[i],r.spec_out_lens()@[i]));
            assert(current.blocks@[i] == b.cand.blocks@[i]);
            assert(b.cand.blocks@[i] == block(b.geom,g.rw_out@[i]));
        }
        assert(outputs_fit(r));
        assert(publishable(r));
        assert(spec_published(*old(self),*self,r));
        Ok(PublishOutcomeV2::Published)
    }
}

// A kernel-only reservation. The inner pending authority is private and
// cannot be passed to the Ring 3 dispatcher. Only HAL supplies physical bytes.
pub struct IngressCapV2 { inner: AttemptCapV2 }

impl IngressCapV2 {
    pub closed spec fn descriptor(self) -> AttemptDescriptorV2 { self.inner.desc }
    pub fn desc(&self) -> (d: &AttemptDescriptorV2) ensures *d == self.descriptor() { &self.inner.desc }

    pub closed spec fn bound(self, p: PublisherV2) -> bool { (p.spec_cand_live() && self.inner.auth_gen == p.spec_auth_gen()
            && self.inner.pub_id == p.spec_pub_id() && self.inner.attempt_id == p.spec_attempt_id()
            && self.inner.geom == p.spec_geom()) }
    pub fn bound_to(&self, p: &PublisherV2) -> (ok: bool)
        ensures ok == self.bound(*p),
    {
        let c = &self.inner;
        let h = p.book.geom;
        p.book.cand.live && c.auth_gen == p.book.auth_gen && c.pub_id == p.book.pub_id
            && c.attempt_id == p.book.attempt_id && c.geom.base_pfn == h.base_pfn
            && c.geom.blocks == h.blocks && c.geom.block_pages == h.block_pages
    }
}

impl PublisherV2 {
    pub fn begin_ingress_v2(&mut self, d: AttemptDescriptorV2) -> (res: Result<IngressCapV2,PubErrV2>)
        ensures res.is_err() ==> *final(self) == *old(self),
            old(self).spec_cand_live() ==> res == Err::<IngressCapV2,PubErrV2>(PubErrV2::AttemptAlreadyActive),
            res.is_ok() ==> spec_begin_v2(*old(self),*final(self),d)
                && res->Ok_0.descriptor() == d
                && final(self).spec_attempt_id() == old(self).spec_attempt_id() + 1,
    {
        if self.book.cand.live { return Err(PubErrV2::AttemptAlreadyActive); }
        if d.ro_mask != 0 || d.grant.declared_out_count != d.grant.rw_out_count {
            return Err(PubErrV2::InvalidCount);
        }
        match self.begin_attempt_v2(d) {
            Err(e) => Err(e),
            Ok(inner) => Ok(IngressCapV2 { inner }),
        }
    }

    pub fn abort_ingress_v2(&mut self, cap: IngressCapV2) -> (res: Result<(),IngressCapV2>)
        ensures res.is_ok() ==> spec_withheld(*old(self),*final(self)),
            res.is_err() ==> *final(self) == *old(self) && res->Err_0 == cap,
    {
        match self.abort_attempt(cap.inner) {
            Ok(()) => Ok(()),
            Err(inner) => Err(IngressCapV2 { inner }),
        }
    }

    // Full requested lengths. No start_dispatch, no executable phase.
    fn ingress_receipt(&self, cap: IngressCapV2) -> (r: AttemptReceiptV2)
        requires spec_grant_v2_valid(cap.inner.geom,cap.inner.desc),
        ensures r.spec_desc() == cap.descriptor(), publishable(r),
            forall|j: int| 0 <= j < r.spec_desc().grant.declared_out_count ==>
                #[trigger] r.spec_out_lens()@[j] == output_capacity(r.spec_desc(),j),
    {
        let c = cap.inner;
        let g = &c.desc.grant;
        let mut lens = [0usize; 16];
        let mut j = 0usize;
        while j < g.declared_out_count
            invariant *g == c.desc.grant, counts(*g), lengths(c.desc), j <= g.declared_out_count,
                forall|k: int| 0 <= k < j ==> #[trigger] lens@[k] == output_capacity(c.desc,k),
            decreases g.declared_out_count-j,
        {
            lens[j] = g.region_lens[region_of(c.desc.rw_mask,j)] as usize;
            j += 1;
        }
        AttemptReceiptV2 { auth_gen: c.auth_gen, pub_id: c.pub_id, attempt_id: c.attempt_id,
            desc: c.desc, interrupted: false, fuel_exhausted: false, clean: true, retired: false,
            out_lens: lens, nrows: g.expected_nrows, ncols: g.declared_out_count,
            scalar_export: self.book.current.scalar }
    }

    pub fn commit_ingress_v2(&mut self, cap: IngressCapV2) -> (ok: bool)
        ensures !ok ==> *final(self) == *old(self),
            ok ==> final(self).spec_active().version == old(self).spec_active().version + 1
                && !final(self).spec_cand_live()
                && carried(old(self).spec_active(),final(self).spec_active(),cap.descriptor())
                && (exists|r: AttemptReceiptV2| #[trigger] spec_published(*old(self),*final(self),r)
                    && r.spec_desc() == cap.descriptor()),
    {
        proof { lemma_cap_v2_valid(&cap.inner); }
        let r = self.ingress_receipt(cap);
        let ok = matches!(self.commit_attempt_v2(r),Ok(PublishOutcomeV2::Published));
        assert(ok ==> spec_published(*old(self),*self,r));
        ok
    }

    // The very first reservation seeds version zero, before any reader.
    // Its counter is consumed, so this transition cannot be repeated.
    pub fn commit_initial_ingress_v2(&mut self, cap: IngressCapV2) -> (ok: bool)
        ensures !ok ==> *final(self) == *old(self),
            ok ==> old(self).spec_attempt_id() == 1 && old(self).spec_active().nblocks == 0
                && final(self).spec_active().version == 0 && !final(self).spec_cand_live()
                && final(self).spec_attempt_id() == 1,
    {
        proof { use_type_invariant(&*self); lemma_cap_v2_valid(&cap.inner); }
        let b = self.book;
        if b.attempt_id != 1 || b.current.version != 0 || b.current.nblocks != 0 || b.nleases != 0 {
            return false;
        }
        let r = self.ingress_receipt(cap);
        if !self.matches(&r) { return false; }
        let mut current = self.make_view(&r);
        current.version = 0;
        *self = Self::from_book(Book { current, cand: Candidate::empty(), ..b });
        true
    }
}

// Every populated RW entry has a logical region, even for sparse masks.
proof fn rank_index(mask: u32, r: int, i: int) -> (k: int)
    requires 0 <= r <= 32, 0 <= i < rank(mask,r),
    ensures 0 <= k < r, marked(mask,k), rank(mask,k) == i,
    decreases r,
{
    if rank(mask,r-1) == i { r-1 } else { rank_index(mask,r-1,i) }
}

proof fn lemma_rw_capacity(d: AttemptDescriptorV2, i: int)
    requires lengths(d), 0 <= i < d.grant.rw_out_count,
    ensures used_bytes(output_capacity(d,i) as int,d.grant.rw_out@[i].elem) <= d.grant.rw_out@[i].page_count * 4096,
        output_capacity(d,i) <= MAX_V1L_ROWS,
{
    let k = rank_index(d.rw_mask,32,i);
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
    assert forall|m: int| 0 <= m < 48 implies p.spec_owner()[m] == end.spec_owner()[m] by {
        assert(!p.book.cand.owns(m));
        assert(!end.book.cand.owns(m));
        assert(p.book.current.owns(m) == end.book.current.owns(m));
        assert(p.book.retained.owns(m) == end.book.retained.owns(m));
    }
    assert(p.spec_owner() =~= end.spec_owner());
}

pub proof fn lemma_publish_preserves_inv(p: PublisherV2, q: PublisherV2, r: AttemptReceiptV2)
    requires spec_published(p,q,r) || spec_withheld(p,q),
    ensures q.spec_inv(), !q.spec_cand_live(), q.spec_free_blocks() >= 16,
        q.spec_leases(1) == 0 || q.spec_leases(2) == 0,
        forall|i: int| 0 <= i < q.spec_active().nblocks ==>
            q.spec_owner()[#[trigger] q.spec_active().blocks@[i] as int] & q.spec_active_tag() != 0,
{
    assert forall|i: int| 0 <= i < q.spec_active().nblocks implies
        q.spec_owner()[#[trigger] q.spec_active().blocks@[i] as int] & q.spec_active_tag() != 0 by {
        assert(q.spec_active().owns(q.spec_active().blocks@[i] as int));
    }
}
}

const _: () = assert!(2 * MAX_SNAP_BLOCKS + MAX_RW_RANGES <= V1L_BLOCKS);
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
