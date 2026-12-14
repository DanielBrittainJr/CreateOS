//! Legacy VT-d domain 2. The HAL supplies the actual volatile table words
//! and the pre-registration carve exclusion set. No device identity is inferred
//! from a class code alone.
#![no_std]
extern crate vtd;
extern crate huge_pool;
use huge_pool::{ExclusionTable, HugePool, PoolZone, LIMIT};
use vstd::prelude::*;

verus! {
pub const VTD_NVME_DOMAIN_ID: u16 = 2;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct NvmeBdf { bus: u8, devfn: u8 }
impl NvmeBdf {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.bus != 0 || (self.devfn != 0 && self.devfn != 16 && self.devfn != 248)
    }
    pub closed spec fn id(self) -> (u8,u8) { (self.bus,self.devfn) }
    pub fn bus(self) -> (b:u8) ensures b == self.id().0 { self.bus }
    pub fn devfn(self) -> (d:u8) ensures d == self.id().1 { self.devfn }
    pub fn new(bus:u8, dev:u8, func:u8) -> (r:Option<Self>)
        ensures r.is_some() == (dev < 32 && func < 8 &&
            (bus != 0 || func != 0 || (dev != 0 && dev != 2 && dev != 31))),
            r.is_some() ==> r.unwrap().id().0 == bus && r.unwrap().id().1 == dev*8+func,
    {
        if dev >= 32 || func >= 8 { return None; }
        let devfn = dev*8+func;
        if bus == 0 && (devfn == 0 || devfn == 16 || devfn == 248) { return None; }
        Some(Self {bus,devfn})
    }
}

pub fn encode_nvme_context_entry(pa:u64, levels:u8) -> (r:Option<(u64,u64)>)
    ensures r.is_some() ==> (r.unwrap().0 & 1u64) == 1u64 &&
        ((r.unwrap().0 >> 1u64) & 1u64) == 0u64 &&
        ((r.unwrap().0 >> 2u64) & 3u64) == 0u64 &&
        (r.unwrap().0 & !4095u64) == pa &&
        ((r.unwrap().1 >> 8u64) & 65535u64) == 2u64,
{
    match vtd::encode_igpu_context_entry(pa, VTD_NVME_DOMAIN_ID, levels) {
        None => None,
        Some((lo,hi)) => Some((lo,hi)),
    }
}
pub fn audit_nvme_context_entry(lo:u64, hi:u64, pa:u64, levels:u8) -> (ok:bool)
    ensures ok ==> (lo & 1u64) == 1u64 &&
        ((lo >> 1u64) & 1u64) == 0u64 && ((lo >> 2u64) & 3u64) == 0u64 &&
        (lo & !4095u64) == pa && ((hi >> 8u64) & 65535u64) == 2u64 &&
        (levels==3 || levels==4) && (hi & 7u64)==(if levels==4 {2u64} else {1u64}),
{
    (levels==3 || levels==4) && (hi & 7u64)==(if levels==4 {2u64} else {1u64}) &&
        vtd::audit_igpu_context_entry(lo,hi,pa,VTD_NVME_DOMAIN_ID,levels)
}

pub fn encode_slpt_leaf_4k_ro(pa:u64) -> (r:Option<u64>)
    ensures r.is_some() == (pa != 0 && pa < LIMIT && pa & 4095u64 == 0),
        r.is_some() ==> (r.unwrap() & !4095u64) == pa &&
            (r.unwrap() & 4095u64) == 1u64 && r.unwrap() == pa + 1,
{
    if pa == 0 || pa >= LIMIT || pa & 4095u64 != 0 { return None; }
    let word = pa | 1u64;
    assert((pa & 4095u64 == 0) ==> (((pa | 1u64) & !4095u64) == pa &&
        ((pa | 1u64) & 4095u64) == 1u64 &&
        (pa | 1u64) == add(pa,1u64))) by (bit_vector);
    Some(word)
}
pub fn audit_slpt_leaf_4k_ro(word:u64, pa:u64) -> (ok:bool)
    ensures ok ==> (word & !4095u64) == pa && (word & 4095u64) == 1u64 &&
        word == pa + 1 && pa != 0 && pa < LIMIT,
{
    encode_slpt_leaf_4k_ro(pa) == Some(word)
}

pub fn encode_slpt_leaf_4k_wo(pa:u64) -> (r:Option<u64>)
    ensures r.is_some() == (pa != 0 && pa < LIMIT && pa & 4095u64 == 0),
        r.is_some() ==> (r.unwrap() & !4095u64) == pa &&
            (r.unwrap() & 4095u64) == 2u64 && r.unwrap() == pa + 2,
{
    if pa == 0 || pa >= LIMIT || pa & 4095u64 != 0 { return None; }
    let word = pa | 2u64;
    assert((pa & 4095u64 == 0) ==> (((pa | 2u64) & !4095u64) == pa &&
        ((pa | 2u64) & 4095u64) == 2u64 &&
        (pa | 2u64) == add(pa,2u64))) by (bit_vector);
    Some(word)
}
pub fn audit_slpt_leaf_4k_wo(word:u64, pa:u64) -> (ok:bool)
    ensures ok ==> (word & !4095u64) == pa && (word & 4095u64) == 2u64 &&
        word == pa + 2 && pa != 0 && pa < LIMIT,
{
    encode_slpt_leaf_4k_wo(pa) == Some(word)
}

pub fn encode_slpt_leaf_2m_wo(pa:u64) -> (r:Option<u64>)
    ensures r.is_some() == (pa != 0 && pa < LIMIT && pa & 2097151u64 == 0),
        r.is_some() ==> (r.unwrap() & !2097151u64) == pa &&
            (r.unwrap() & 2097151u64) == 130u64 && r.unwrap() == pa + 130,
{
    if pa == 0 || pa >= LIMIT || pa & 2097151u64 != 0 { return None; }
    let word = pa | 130u64;
    assert((pa & 2097151u64 == 0) ==> (((pa | 130u64) & !2097151u64) == pa &&
        ((pa | 130u64) & 2097151u64) == 130u64 &&
        (pa | 130u64) == add(pa,130u64))) by (bit_vector);
    Some(word)
}
pub fn audit_slpt_leaf_2m_wo(word:u64, pa:u64) -> (ok:bool)
    ensures ok ==> (word & !2097151u64) == pa && (word & 2097151u64) == 130u64 &&
        word == pa + 130 && pa != 0 && pa < LIMIT,
{
    encode_slpt_leaf_2m_wo(pa) == Some(word)
}

pub fn encode_slpt_link_rw(pa:u64) -> (r:Option<u64>)
    ensures r.is_some() == (pa != 0 && pa < LIMIT && pa & 4095u64 == 0),
        r.is_some() ==> (r.unwrap() & !4095u64) == pa &&
            (r.unwrap() & 4095u64) == 3u64 && r.unwrap() == pa + 3,
{
    if pa == 0 || pa >= LIMIT || pa & 4095u64 != 0 { return None; }
    let word = pa | 3u64;
    assert((pa & 4095u64 == 0) ==> (((pa | 3u64) & !4095u64) == pa &&
        ((pa | 3u64) & 4095u64) == 3u64 &&
        (pa | 3u64) == add(pa,3u64))) by (bit_vector);
    Some(word)
}
pub fn audit_slpt_link_rw(word:u64, pa:u64) -> (ok:bool)
    ensures ok ==> (word & !4095u64) == pa && (word & 4095u64) == 3u64 &&
        word == pa + 3 && pa != 0 && pa < LIMIT,
{
    encode_slpt_link_rw(pa) == Some(word)
}


pub open spec fn spec_slpt_pa_4k(l4:u64,l3:u64,l2:u64,l1:u64,off:u64) -> u64 {
    (l4 << 39u64) | (l3 << 30u64) | (l2 << 21u64) | (l1 << 12u64) | off
}

pub proof fn lemma_slpt_index_bijection(l3:u64,l2:u64,l1:u64,off:u64)
    requires l3 < 512, l2 < 512, l1 < 512, off < 4096,
    ensures ({
        let pa = spec_slpt_pa_4k(0,l3,l2,l1,off);
        &&& pa < LIMIT
        &&& pa >> 39u64 == 0
        &&& (pa >> 30u64) & 511u64 == l3
        &&& (pa >> 21u64) & 511u64 == l2
        &&& (pa >> 12u64) & 511u64 == l1
        &&& pa & 4095u64 == off
    }),
{
    let p = spec_slpt_pa_4k(0,l3,l2,l1,off);
    assert(p == ((0u64 << 39u64) | (l3 << 30u64) | (l2 << 21u64) | (l1 << 12u64) | off));
    assert((l3 < 512 && l2 < 512 && l1 < 512 && off < 4096 &&
        p == ((0u64 << 39u64) | (l3 << 30u64) | (l2 << 21u64) | (l1 << 12u64) | off))
        ==> (p < 0x80_0000_0000u64 && p >> 39u64 == 0 &&
             (p >> 30u64) & 511u64 == l3 && (p >> 21u64) & 511u64 == l2 &&
             (p >> 12u64) & 511u64 == l1 && p & 4095u64 == off)) by (bit_vector);
    assert((l3 < 512 && l2 < 512 && l1 < 512 && off < 4096)
        ==> (((l3 << 30u64) | (l2 << 21u64) | (l1 << 12u64) | off) ==
             ((0u64 << 39u64) | (l3 << 30u64) | (l2 << 21u64) | (l1 << 12u64) | off))) by (bit_vector);
}

// One entry of an exhaustively audited table. The physical index is derived
// from its position in the identity tree, independently of the PTE contents.
pub open spec fn queue_input(j:int) -> bool { j == 0 || j == 2 || 4 <= j < 20 }
pub open spec fn leaf_ok(base:u64, count:usize, slot:u64, large:bool, w:u64) -> bool {
    if large {
        if base + 2097152 <= slot < base + (count+1)*2097152 && slot % 2097152 == 0 {
            w == slot + 130 && w & 2097151u64 == 130u64 && w & !2097151u64 == slot
        } else { w == 0 }
    } else {
        if base <= slot < base + 21*4096 && slot % 4096 == 0 {
            let bits:u64 = if queue_input((slot-base)/4096) { 1 } else { 2 };
            w == slot + bits && w & 4095u64 == bits && w & !4095u64 == slot
        } else { w == 0 }
    }
}
pub fn audit_leaf(base:u64, count:usize, slot:u64, large:bool, w:u64) -> (ok:bool)
    ensures ok ==> leaf_ok(base,count,slot,large,w),
{
    if base >= LIMIT || (count != 4 && count != 8) { return false; }
    if large {
        if base + 2097152 <= slot && slot < base + (count as u64+1)*2097152 && slot%2097152 == 0 {
            audit_slpt_leaf_2m_wo(w,slot)
        } else { w == 0 }
    } else if base <= slot && slot < base + 21*4096 && slot%4096 == 0 {
        let j = (slot-base)/4096;
        if j == 0 || j == 2 || (4 <= j && j < 20) {
            audit_slpt_leaf_4k_ro(w,slot)
        } else { audit_slpt_leaf_4k_wo(w,slot) }
    } else { w == 0 }
}

// Pair each root and context entry with the unique bus / devfn that
// selects it. Both words, including every absent entry, are checked.
pub open spec fn pair_ok(i:int, id:NvmeBdf, r:(u64,u64), c:(u64,u64),
                         ctx_pa:u64, top:u64, levels:u8) -> bool {
    &&& if i==id.id().0 {
        r.0 & 1u64 == 1u64 && r.0 & !4095u64 == ctx_pa && r.1==0
    } else { r == (0u64,0u64) }
    &&& if i==id.id().1 {
        c.0 & 1u64 == 1u64 && ((c.0>>1u64)&1u64)==0u64 &&
        ((c.0>>2u64)&3u64)==0u64 && c.0 & !4095u64 == top &&
        ((c.1>>8u64)&65535u64)==2u64 && (levels==3 || levels==4) &&
        (c.1&7u64)==(if levels==4 {2u64} else {1u64})
    } else { c == (0u64,0u64) }
}
pub fn audit_requester_pair(i:u8,id:NvmeBdf,r:(u64,u64),c:(u64,u64),
                            ctx_pa:u64,top:u64,levels:u8) -> (ok:bool)
    ensures ok ==> pair_ok(i as int,id,r,c,ctx_pa,top,levels),
{
    if id.bus()==i {
        if !vtd::audit_root_entry_present(r.0,r.1,ctx_pa) {return false;}
    } else if r.0!=0 || r.1!=0 {return false;}
    if id.devfn()==i {
        audit_nvme_context_entry(c.0,c.1,top,levels)
    } else { c.0==0 && c.1==0 }
}

pub proof fn lemma_slpt_index_2m(l3:u64,l2:u64,off:u64)
    requires l3<512, l2<512, off<2097152,
    ensures ({
        let p=(l3<<30u64)|(l2<<21u64)|off;
        &&& p<LIMIT
        &&& (p>>30u64)&511u64==l3
        &&& (p>>21u64)&511u64==l2
        &&& p&2097151u64==off
    }),
{
    let p=(l3<<30u64)|(l2<<21u64)|off;
    assert((l3<512 && l2<512 && off<2097152 && p==((l3<<30u64)|(l2<<21u64)|off)) ==>
        (p<0x80_0000_0000u64 && (p>>30u64)&511u64==l3 &&
        (p>>21u64)&511u64==l2 && p&2097151u64==off)) by (bit_vector);
}

// Ghost-only view of the five SLPT pages. L2 concatenates the two
// consecutive 512-entry pages. HAL supplies the pages at these physical
// addresses, and compares *every* raw entry, including unused entries.
pub ghost struct Slpt {
    pub levels:u8, pub l4_pa:u64, pub l3_pa:u64, pub l2_pa:u64, pub l1_pa:u64,
    pub l4:Seq<u64>, pub l3:Seq<u64>, pub l2:Seq<u64>, pub l1:Seq<u64>,
}
pub open spec fn link(w:u64,pa:int) -> bool {
    w & 4095u64 == 3u64 && w & !4095u64 == pa
}
pub open spec fn region(base:u64) -> int { (base as int) / 1073741824 }
pub open spec fn bank_slot(base:u64,j:int) -> int {
    region(base)*1073741824 + j*2097152
}
pub open spec fn audited_tree(t:Slpt,base:u64,n:usize) -> bool {
    &&& t.levels==3 || t.levels==4
    &&& t.l4.len()==512 && t.l3.len()==512 && t.l2.len()==1024 && t.l1.len()==512
    &&& forall|j:int| 0<=j<512 ==> (
        if j==0 && t.levels==4 {link(#[trigger] t.l4[j],t.l3_pa as int)}
        else {t.l4[j]==0})
    &&& forall|j:int| 0<=j<512 ==> (
        if region(base)<=j<=(base+n*2097152)/1073741824 {
            link(#[trigger] t.l3[j],t.l2_pa + (j-region(base))*4096)
        } else {t.l3[j]==0})
    &&& forall|j:int| 0<=j<1024 ==> (
        if bank_slot(base,j)==base {link(#[trigger] t.l2[j],t.l1_pa as int)}
        else {leaf_ok(base,n,bank_slot(base,j) as u64,true,t.l2[j])})
    &&& forall|j:int| 0<=j<512 ==>
        leaf_ok(base,n,(base+j*4096) as u64,false,#[trigger] t.l1[j])
}

// Model a walk using presence, the address in the L3 link and the page
// size bit in the L2 word. A zero result means no mapping of that size.
// The theorem also proves which child each traversed link actually names.
pub open spec fn walk(t:Slpt,i4:int,i3:int,i2:int,i1:int,large:bool) -> u64 {
    let bank = ((t.l3[i3] & !4095u64) - t.l2_pa)/4096;
    let j = bank*512+i2;
    if (if t.levels==4 {t.l4[i4]==0} else {i4!=0}) || t.l3[i3]==0 { 0 }
    else if large {
        if t.l2[j] & 128u64 != 0 { t.l2[j] } else { 0 }
    } else {
        if t.l2[j] & 128u64 == 0 && t.l2[j]!=0 { t.l1[i1] } else { 0 }
    }
}
pub open spec fn page_slot(i3:int,i2:int,i1:int,large:bool) -> int {
    i3*1073741824+i2*2097152+(if large {0int} else {i1*4096})
}
proof fn lemma_walk(t:Slpt,base:u64,n:usize,i4:int,i3:int,i2:int,i1:int,large:bool,w:u64)
    requires
        audited_tree(t,base,n), base%2097152==0, n==4 || n==8,
        0<=i4<512, 0<=i3<512, 0<=i2<512, 0<=i1<512,
        w == walk(t,i4,i3,i2,i1,large), w!=0,
    ensures
        i4==0, t.levels==4 ==> link(t.l4[i4],t.l3_pa as int),
        link(t.l3[i3],t.l2_pa + (i3-region(base))*4096),
        0 <= (i3-region(base))*512+i2 < 1024,
        !large ==> link(t.l2[(i3-region(base))*512+i2],t.l1_pa as int),
        leaf_ok(base,n,page_slot(i3,i2,i1,large) as u64,large,w),
{
    assert(t.l3[i3]!=0);
    if t.levels==4 { assert(t.l4[i4]!=0); }
    assert(i4==0);
    assert(region(base)<=i3<=(base+n*2097152)/1073741824);
    assert(i3-region(base)<=1);
    let j=(i3-region(base))*512+i2;
    assert(link(t.l3[i3],t.l2_pa + (i3-region(base))*4096));
    assert(((t.l3[i3] & !4095u64)-t.l2_pa)/4096==i3-region(base));
    assert(t.l2[j]!=0);
    assert(bank_slot(base,j)==i3*1073741824+i2*2097152);
    let p=t.l2[j];
    if bank_slot(base,j)==base {
        assert(link(p,t.l1_pa as int));
        assert((p & 4095u64 == 3u64) ==> p & 128u64 == 0u64) by (bit_vector);
        assert(!large);
        assert(w==t.l1[i1]);
        assert(leaf_ok(base,n,(base+i1*4096) as u64,false,w));
    } else {
        assert(leaf_ok(base,n,bank_slot(base,j) as u64,true,p));
        assert(p & 2097151u64 == 130u64);
        assert((p & 2097151u64 == 130u64) ==> p & 128u64 == 128u64) by (bit_vector);
        assert(large && w==p);
    }
}

// Universal over requester, leaf position, offset and protected chunk. The
// carve exclusion set precedes the data allocator's additional slab-0 exclusion.
pub proof fn theorem_nvme_dma_confinement(
    id:NvmeBdf, roots:Seq<(u64,u64)>, ctx:Seq<(u64,u64)>, bus:u8, devfn:u8,
    ex:ExclusionTable, pool:HugePool, base:u64, count:usize, bytes:u64,
    ctx_pa:u64, top:u64, slot:u64, large:bool, w:u64, off:u64,
    t:Slpt, i4:int, i3:int, i2:int, i1:int,
)
    requires
        roots.len()==256, ctx.len()==256,
        forall|i:int| 0<=i<256 ==> pair_ok(i,id,#[trigger] roots[i],ctx[i],ctx_pa,top,t.levels),
        base % 2097152 == 0, count == 4 || count == 8,
        (count+1)*2097152 < bytes, base + bytes <= LIMIT, ex.clear(base,bytes),
        pool.size() >= count,
        forall|k:usize| k < pool.size() ==>
            (#[trigger] pool.base_at(k) == base + (k+1)*2097152 &&
              (pool.zone_at(k) == PoolZone::DmaStaging) == (k < count)),
        audited_tree(t,base,count), top == (if t.levels==4 { t.l4_pa } else { t.l3_pa }),
        0<=i4<512, 0<=i3<512, 0<=i2<512, 0<=i1<512,
        slot == page_slot(i3,i2,i1,large), w==walk(t,i4,i3,i2,i1,large),
        off < (if large {2097152int} else {4096int}),
    ensures
        roots[id.id().0 as int].0 & 1u64 == 1u64,
        roots[id.id().0 as int].0 & !4095u64 == ctx_pa,
        ctx[id.id().1 as int].0 & !4095u64 == top,
        bus != id.id().0 ==> roots[bus as int].0 & 1u64 == 0u64,
        devfn != id.id().1 ==> ctx[devfn as int].0 & 1u64 == 0u64,
        ctx[id.id().1 as int].0 & 15u64 == 1u64,
        ((ctx[id.id().1 as int].1 >> 8u64) & 65535u64) == 2u64,
        ctx[id.id().1 as int].1 & 7u64 == (if t.levels==4 {2u64} else {1u64}),
        w != 0 ==> ({
            let pa = slot + off;
            &&& i4==0 && (t.levels==4 ==> link(t.l4[i4],t.l3_pa as int))
            &&& link(t.l3[i3],t.l2_pa + (i3-region(base))*4096)
            &&& 0 <= (i3-region(base))*512+i2 < 1024
            &&& !large ==> link(t.l2[(i3-region(base))*512+i2],t.l1_pa as int)
            &&& (w & (if large { !2097151u64 } else { !4095u64 })) == slot
            &&& base <= pa < base + bytes && ex.clear(base,bytes)
            &&& pa < base + 21*4096 || base + 2097152 <= pa
            &&& forall|k:usize| k < pool.size() && pool.zone_at(k) == PoolZone::ProtectedPool ==>
                pa < #[trigger] pool.base_at(k)
            &&& large ==> exists|k:usize| k < count && pool.zone_at(k) == PoolZone::DmaStaging &&
                #[trigger] pool.base_at(k) <= pa < pool.base_at(k) + 2097152
            &&& if !large && queue_input((slot-base)/4096) {
                w & 3u64 == 1u64
            } else { w & 3u64 == 2u64 }
        }),
{
    assert(pair_ok(id.id().0 as int,id,roots[id.id().0 as int],ctx[id.id().0 as int],ctx_pa,top,t.levels));
    assert(pair_ok(id.id().1 as int,id,roots[id.id().1 as int],ctx[id.id().1 as int],ctx_pa,top,t.levels));
    assert(pair_ok(devfn as int,id,roots[devfn as int],ctx[devfn as int],ctx_pa,top,t.levels));
    if bus != id.id().0 { assert(roots[bus as int] == (0u64,0u64)); }
    if devfn != id.id().1 { assert(ctx[devfn as int] == (0u64,0u64)); }
    assert(0u64 & 1u64 == 0u64) by (bit_vector);
    let lo = ctx[id.id().1 as int].0;
    assert((lo & 1u64 == 1u64 && (lo >> 1u64) & 1u64 == 0u64 &&
        (lo >> 2u64) & 3u64 == 0u64) ==> lo & 15u64 == 1u64) by (bit_vector);
    assert((w & 2097151u64 == 130u64 || w & 4095u64 == 2u64) ==> w & 3u64 == 2u64) by (bit_vector);
    assert(w & 4095u64 == 1u64 ==> w & 3u64 == 1u64) by (bit_vector);
    if w != 0 {
        lemma_walk(t,base,count,i4,i3,i2,i1,large,w);
        assert(leaf_ok(base,count,slot,large,w));
    }
    if large && w != 0 {
        let k = ((slot-base)/2097152-1) as usize;
        assert(k < count);
        assert(pool.base_at(k) == slot);
        assert(pool.zone_at(k) == PoolZone::DmaStaging);
    }
    if !large && w != 0 { assert(slot + 4096 <= base + 21*4096); }
}
pub proof fn lemma_nvme_canary()
    ensures spec_slpt_pa_4k(0,1,2,3,4) == 0x40403004u64,
{
    assert(((0u64 << 39u64) | (1u64 << 30u64) | (2u64 << 21u64) |
        (3u64 << 12u64) | 4u64) == 0x40403004u64) by (bit_vector);
}
}
const _: () = assert!(core::mem::size_of::<NvmeBdf>() < 1024);
