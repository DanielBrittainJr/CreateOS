//! Physical allocation metadata. The HAL owns physical I/O, initialization
//! and each returned scrub span until the last volatile store completes.
#![no_std]

use core::sync::atomic::{AtomicU64, Ordering};
use vstd::prelude::*;

verus! {
pub const HUGE_PAGE_BYTES: u64 = 0x20_0000;
pub const HUGE_PAGE_MASK: u64 = 0x1F_FFFF;
pub const HUGE_PAGE_4K_COUNT: u16 = 512;
pub const MAX_POOL_CHUNKS: usize = 256;
pub const MAX_EXCLUSIONS: usize = 24;
pub const MAX_LOW_RAM_PHYS: u64 = 36u64 << 30;
pub const MAX_WORK_CHUNKS_PER_STEP: usize = 4;
pub const MAX_SCRUB_4K_PER_STEP: u16 = 16;
pub const MAX_POOL_PINS: u16 = 64;
pub const LIMIT: u64 = 0x80_0000_0000;

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct PhysRange { pub base: u64, pub len: u64 }

impl PhysRange {
    pub open spec fn valid(self) -> bool {
        self.len > 0 && self.base + self.len <= LIMIT
    }
    pub fn is_valid(&self) -> (b: bool) ensures b == self.valid() {
        self.len > 0 && self.base <= LIMIT && self.len <= LIMIT - self.base
    }
}

pub struct ExclusionTable {
    ranges: [PhysRange; MAX_EXCLUSIONS],
    count: usize,
}

impl ExclusionTable {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.count <= MAX_EXCLUSIONS && forall|k:int| 0 <= k < self.count ==>
            (#[trigger] self.ranges@[k]).valid()
    }
    pub closed spec fn clear(self, base: u64, len: u64) -> bool {
        forall|k:int| 0 <= k < self.count ==> {
            let r = #[trigger] self.ranges@[k];
            r.base + r.len <= base || base + len <= r.base
        }
    }
    pub closed spec fn size(self) -> usize { self.count }

    #[inline(never)]
    pub fn new() -> (ex: Self)
        ensures ex.size() == 0,
    {
        Self { count: 0, ranges: [PhysRange { base: 0, len: 0 }; MAX_EXCLUSIONS] }
    }
    #[inline(never)]
    pub fn add_exclusion(&mut self, r: PhysRange) -> (ok: bool)
        ensures ok == (r.valid() && old(self).size() < MAX_EXCLUSIONS),
            ok ==> final(self).size() == old(self).size() + 1,
            ok ==> forall|a:u64,b:u64| #[trigger] final(self).clear(a,b) ==
            (old(self).clear(a,b) && (r.base + r.len <= a || a + b <= r.base)),
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if !r.is_valid() || self.count >= MAX_EXCLUSIONS { return false; }
        let i = self.count;
        self.ranges[i] = r;
        self.count += 1;
        proof {
            assert forall|a:u64,b:u64| #[trigger] self.clear(a,b) implies
                old(self).clear(a,b) && (r.base + r.len <= a || a + b <= r.base) by {
                assert(self.ranges@[i as int] == r);
                assert forall|k:int| 0 <= k < i implies {
                    let e = #[trigger] old(self).ranges@[k];
                    e.base + e.len <= a || a + b <= e.base
                } by { assert(self.ranges@[k] == old(self).ranges@[k]); }
            }
        }
        true
    }
    #[inline(never)]
    pub fn allows(&self, base: u64, len: u64) -> (ok: bool)
        ensures ok == ((PhysRange {base,len}).valid() && self.clear(base,len)),
    {
        proof { use_type_invariant(self); }
        if !(PhysRange { base, len }).is_valid() { return false; }
        let mut i = 0;
        while i < self.count
            invariant self.inv(), i <= self.count, base + len <= LIMIT,
                forall|k:int| 0 <= k < i ==> {
                    let r = #[trigger] self.ranges@[k];
                    r.base + r.len <= base || base + len <= r.base
                },
            decreases self.count-i,
        {
            let r = self.ranges[i];
            if r.base + r.len > base && base + len > r.base { return false; }
            i += 1;
        }
        true
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum PoolZone { DmaStaging, ProtectedPool }
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum ChunkState {
    Empty, Free, DmaGranted { io_slot: u8 }, AirlockChecking { done_bytes: u32 },
    PublishedRO { gen: u64, pins: u16, valid_bytes: u32 }, Scrubbing { done_4k: u16 },
}
use ChunkState::*;
use PoolZone::*;

#[derive(Copy, Clone)]
struct Chunk { base: u64, zone: PoolZone, state: ChunkState }

// A pin is moved into unpin. No Copy, Clone or public constructor.
pub struct PoolPin { pool_id: u64, idx: usize, gen: u64 }
impl PoolPin {
    pub closed spec fn index(self) -> usize { self.idx }
}
pub struct HugePool {
    pool_id: u64,
    max_ram_phys: u64,
    generation: u64,
    excl: ExclusionTable,
    count: usize,
    chunks: [Chunk; MAX_POOL_CHUNKS],
}

spec fn legal(z: PoolZone, s: ChunkState) -> bool {
    match s {
        Free => true,
        DmaGranted { .. } => z == DmaStaging,
        AirlockChecking { done_bytes } => z == ProtectedPool && done_bytes <= HUGE_PAGE_BYTES,
        PublishedRO { gen, pins, valid_bytes } => z == ProtectedPool && gen > 0
            && pins <= MAX_POOL_PINS && 1 <= valid_bytes <= HUGE_PAGE_BYTES,
        Scrubbing { done_4k } => done_4k < HUGE_PAGE_4K_COUNT,
        Empty => false,
    }
}

spec fn compatible(a: ChunkState, b: ChunkState) -> bool {
    a is DmaGranted && b is DmaGranted ==> a->DmaGranted_io_slot != b->DmaGranted_io_slot
}

spec fn aligned(a: u64) -> bool { a & HUGE_PAGE_MASK == 0 }

proof fn different_pages(a: u64, b: u64)
    requires aligned(a), aligned(b), a != b, a <= MAX_LOW_RAM_PHYS, b <= MAX_LOW_RAM_PHYS,
    ensures a + HUGE_PAGE_BYTES <= b || b + HUGE_PAGE_BYTES <= a,
{
    assert(MAX_LOW_RAM_PHYS == 0x900000000) by (compute);
    assert((a & 0x1fffffu64 == 0 && b & 0x1fffff == 0 && a != b
        && a <= 0x900000000 && b <= 0x900000000) ==>
        ((a as u128) + 0x200000 <= b as u128 || (b as u128) + 0x200000 <= a as u128)) by (bit_vector);
}

spec fn layout(cs: Seq<Chunk>, n: usize, ex: ExclusionTable, top: u64) -> bool {
    &&& n <= MAX_POOL_CHUNKS && top <= MAX_LOW_RAM_PHYS
    &&& forall|i:int| 0 <= i < n ==> {
        let c = #[trigger] cs[i];
        &&& aligned(c.base) && HUGE_PAGE_BYTES <= c.base && c.base + HUGE_PAGE_BYTES <= top
        &&& ex.clear(c.base,HUGE_PAGE_BYTES)
        &&& legal(c.zone,c.state)
    }
    &&& forall|i:int,j:int| 0 <= i < j < n ==> {
        let a = #[trigger] cs[i];
        let b = #[trigger] cs[j];
        &&& a.base + HUGE_PAGE_BYTES <= b.base || b.base + HUGE_PAGE_BYTES <= a.base
        &&& compatible(a.state,b.state)
    }
}

exec static NEXT_POOL: AtomicU64 = AtomicU64::new(1);

impl HugePool {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        layout(self.chunks@,self.count,self.excl,self.max_ram_phys)
        && (self.pool_id == 0 ==> self.count == 0)
    }
    pub closed spec fn valid(self) -> bool { self.inv() }
    pub closed spec fn size(self) -> usize { self.count }
    pub closed spec fn initialized(self) -> bool { self.pool_id != 0 }
    pub closed spec fn zone_at(self, i: usize) -> PoolZone { self.chunks@[i as int].zone }
    pub closed spec fn configured(self, top:u64, ex:ExclusionTable) -> bool {
        self.initialized() && self.max_ram_phys == top && self.excl == ex
    }
    pub closed spec fn state_at(self, i: usize) -> ChunkState {
        if i < self.count { self.chunks@[i as int].state } else { Empty }
    }

    // Compile-time initializer for static storage. No runtime array copy.
    pub exec const EMPTY: Self = Self {
        pool_id: 0, max_ram_phys: 0, generation: 0, count: 0,
        excl: ExclusionTable { count: 0, ranges: [PhysRange {base:0, len:0}; MAX_EXCLUSIONS] },
        chunks: [Chunk { base:0, zone:DmaStaging, state:Empty }; MAX_POOL_CHUNKS],
    };

    #[inline(never)]
    pub fn init_in_place(&mut self, top: u64, excl: ExclusionTable) -> (ok: bool)
        ensures ok ==> !old(self).initialized() && final(self).configured(top,excl)
                    && final(self).size() == 0,
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if self.pool_id != 0 || top > MAX_LOW_RAM_PHYS || top < HUGE_PAGE_BYTES { return false; }
        let id = NEXT_POOL.load(Ordering::Acquire);
        if id == 0 || id == u64::MAX { return false; }
        if NEXT_POOL.compare_exchange(id,id+1,Ordering::AcqRel,Ordering::Acquire).is_err() {
            return false;
        }
        self.pool_id = id;
        self.max_ram_phys = top;
        self.excl = excl;
        true
    }

    #[inline(never)]
    pub fn register(&mut self, base: u64, zone: PoolZone) -> (ok: bool)
        ensures !ok ==> *final(self) == *old(self),
            ok ==> {
                let i = old(self).size();
                &&& final(self).size() == i + 1
                &&& final(self).size() <= i + MAX_WORK_CHUNKS_PER_STEP
                &&& final(self).state_at(i) == Free
                &&& final(self).zone_at(i) == zone && final(self).base_at(i) == base
                &&& forall|j:usize| j < i ==> #[trigger] final(self).state_at(j) == old(self).state_at(j)
                    && final(self).base_at(j) == old(self).base_at(j)
                    && final(self).zone_at(j) == old(self).zone_at(j)
            },
    {
        proof { use_type_invariant(&*self); }
        let n = self.count;
        if self.pool_id == 0 || n == MAX_POOL_CHUNKS || base < HUGE_PAGE_BYTES
            || base & HUGE_PAGE_MASK != 0 || base > self.max_ram_phys
            || self.max_ram_phys - base < HUGE_PAGE_BYTES { return false; }
        if !self.excl.allows(base, HUGE_PAGE_BYTES) { return false; }
        let mut i = 0;
        while i < n
            invariant i <= n <= MAX_POOL_CHUNKS, self.inv(), self.count == n,
                aligned(base), base <= MAX_LOW_RAM_PHYS,
                forall|j:int| 0 <= j < i ==> {
                    let a = #[trigger] self.chunks@[j].base;
                    a + HUGE_PAGE_BYTES <= base || base + HUGE_PAGE_BYTES <= a
                },
            decreases n-i,
        {
            let a = self.chunks[i].base;
            if a == base { return false; }
            proof { different_pages(a,base); }
            i += 1;
        }
        self.chunks[n] = Chunk { base, zone, state: Free };
        self.count += 1;
        true
    }
}

// Each metadata update must discharge this relation on the old and new
// states. In particular Free cannot follow PublishedRO, even with no pins.
spec fn edge(a: ChunkState, b: ChunkState) -> bool {
    match a {
        Empty => b == Free,
        Free => b is DmaGranted || b == (AirlockChecking { done_bytes: 0 }),
        DmaGranted { .. } => b == (Scrubbing { done_4k: 0 }),
        AirlockChecking { done_bytes } => match b {
            AirlockChecking { done_bytes: d } => done_bytes < d,
            PublishedRO { valid_bytes, pins, .. } => valid_bytes == done_bytes && pins == 0,
            _ => b == (Scrubbing { done_4k: 0 }),
        },
        PublishedRO { gen, pins, valid_bytes } => match b {
            PublishedRO { gen: g, pins: p, valid_bytes: n } =>
                g == gen && n == valid_bytes && (p == pins + 1 || pins == p + 1),
            _ => pins == 0 && b == (Scrubbing { done_4k: 0 }),
        },
        Scrubbing { done_4k } => match b {
            Scrubbing { done_4k: d } => done_4k < d <= done_4k + MAX_SCRUB_4K_PER_STEP,
            _ => b == Free && done_4k + MAX_SCRUB_4K_PER_STEP >= HUGE_PAGE_4K_COUNT,
        },
    }
}

impl HugePool {
    pub fn inspect(&self, i: usize) -> (r: Option<(u64, PoolZone, ChunkState)>)
        ensures r.is_some() == (i < self.size()),
            r.is_some() ==> r->Some_0 == (self.base_at(i),self.zone_at(i),self.state_at(i)),
    {
        proof { use_type_invariant(self); }
        if i >= self.count { return None; }
        let c = self.chunks[i];
        Some((c.base,c.zone,c.state))
    }

    fn set_state(&mut self, i: usize, s: ChunkState)
        requires i < old(self).count,
            legal(old(self).chunks@[i as int].zone,s),
            edge(old(self).state_at(i),s),
            forall|j:int| 0 <= j < old(self).count ==>
                compatible(s, #[trigger] old(self).chunks@[j].state),
        ensures final(self).state_at(i) == s, final(self).pool_id == old(self).pool_id,
            final(self).count == old(self).count,
            final(self).generation == old(self).generation,
            forall|j:usize| j != i ==> #[trigger] final(self).state_at(j) == old(self).state_at(j),
    {
        proof { use_type_invariant(&*self); }
        let c = self.chunks[i];
        self.chunks[i] = Chunk { base: c.base, zone: c.zone, state: s };
    }

    pub fn grant(&mut self, i: usize, slot: u8) -> (ok: bool)
        ensures ok ==> final(self).state_at(i) == (DmaGranted { io_slot: slot }),
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if i >= self.count || !matches!(self.chunks[i].zone,DmaStaging)
            || !matches!(self.chunks[i].state,Free) { return false; }
        let s = DmaGranted { io_slot: slot };
        let mut j = 0;
        while j < self.count
            invariant j <= self.count, self.inv(), s == (DmaGranted { io_slot: slot }),
                forall|k:int| 0 <= k < j ==> compatible(s, #[trigger] self.chunks@[k].state),
            decreases self.count-j,
        {
            if let DmaGranted { io_slot } = self.chunks[j].state {
                if io_slot == slot { return false; }
            }
            j += 1;
        }
        self.set_state(i,s);
        true
    }

    pub fn begin_check(&mut self, i: usize) -> (ok: bool)
        ensures ok ==> final(self).state_at(i) == (AirlockChecking { done_bytes: 0 }),
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if i >= self.count || !matches!(self.chunks[i].zone,ProtectedPool)
            || !matches!(self.chunks[i].state,Free) { return false; }
        self.set_state(i,AirlockChecking { done_bytes: 0 });
        true
    }

    pub fn advance_check(&mut self, i: usize, end: u32) -> (ok: bool)
        ensures ok ==> final(self).state_at(i) == (AirlockChecking { done_bytes: end }),
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if i >= self.count || end as u64 > HUGE_PAGE_BYTES { return false; }
        if let AirlockChecking { done_bytes } = self.chunks[i].state {
            if end <= done_bytes { return false; }
            self.set_state(i,AirlockChecking { done_bytes: end });
            return true;
        }
        false
    }

    // Only the built-in producer at this stage. No media digest is
    // authenticated here. An external pack needs the separate airlock.
    pub fn publish_builtin(&mut self, i: usize) -> (ok: bool)
        ensures ok ==> final(self).state_at(i) is PublishedRO,
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if i >= self.count || self.generation == u64::MAX { return false; }
        let n = match self.chunks[i].state {
            AirlockChecking { done_bytes } => done_bytes,
            _ => return false,
        };
        if n == 0 { return false; }
        self.generation += 1;
        let gen = self.generation;
        self.set_state(i,PublishedRO { gen, pins: 0, valid_bytes: n });
        true
    }

    pub fn pin(&mut self, i: usize) -> (pin: Option<PoolPin>)
        ensures pin.is_some() ==> final(self).state_at(i) is PublishedRO
            && final(self).state_at(i)->PublishedRO_pins == old(self).state_at(i)->PublishedRO_pins + 1,
            pin.is_none() ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if i >= self.count { return None; }
        if let PublishedRO { gen, pins, valid_bytes } = self.chunks[i].state {
            if pins >= MAX_POOL_PINS { return None; }
            self.set_state(i,PublishedRO { gen, pins: pins+1, valid_bytes });
            return Some(PoolPin { pool_id: self.pool_id, idx: i, gen });
        }
        None
    }

    pub fn pinned_range(&self, pin: &PoolPin) -> Option<PhysRange> {
        proof { use_type_invariant(self); }
        if pin.pool_id != self.pool_id || pin.idx >= self.count { return None; }
        let c = self.chunks[pin.idx];
        if let PublishedRO { gen, pins, valid_bytes } = c.state {
            if gen == pin.gen && pins > 0 {
                return Some(PhysRange { base:c.base, len:valid_bytes as u64 });
            }
        }
        None
    }

    pub fn unpin(&mut self, pin: PoolPin) -> (res: Result<(), PoolPin>)
        ensures res.is_ok() ==> final(self).state_at(pin.index()) is PublishedRO
            && final(self).state_at(pin.index())->PublishedRO_pins + 1 == old(self).state_at(pin.index())->PublishedRO_pins,
            res.is_err() ==> *final(self) == *old(self) && res->Err_0 == pin,
    {
        proof { use_type_invariant(&*self); }
        let i = pin.idx;
        if pin.pool_id != self.pool_id || i >= self.count { return Err(pin); }
        if let PublishedRO { gen, pins, valid_bytes } = self.chunks[i].state {
            if gen == pin.gen && pins > 0 {
                self.set_state(i,PublishedRO { gen, pins: pins-1, valid_bytes });
                return Ok(());
            }
        }
        Err(pin)
    }

    pub fn begin_reclaim(&mut self, i: usize) -> (ok: bool)
        ensures ok == (old(self).state_at(i) is PublishedRO
            && old(self).state_at(i)->PublishedRO_pins == 0),
            ok ==> old(self).state_at(i) is PublishedRO
            && old(self).state_at(i)->PublishedRO_pins == 0
            && final(self).state_at(i) == (Scrubbing { done_4k: 0 }),
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if i >= self.count { return false; }
        if let PublishedRO { pins, .. } = self.chunks[i].state {
            if pins != 0 { return false; }
            let next = Scrubbing { done_4k: 0 };
            self.set_state(i,next);
            return true;
        }
        false
    }

    pub fn retire(&mut self, i: usize) -> (ok: bool)
        ensures ok ==> (old(self).state_at(i) is DmaGranted || old(self).state_at(i) is AirlockChecking)
            && final(self).state_at(i) == (Scrubbing { done_4k: 0 }),
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if i >= self.count || !matches!(self.chunks[i].state,DmaGranted { .. } | AirlockChecking { .. }) {
            return false;
        }
        self.set_state(i,Scrubbing { done_4k: 0 });
        true
    }

    pub closed spec fn base_at(self, i: usize) -> u64 { self.chunks@[i as int].base }

    pub fn step_scrub(&mut self, i: usize, max_4k: u16) -> (r: Option<(u64,u16)>)
        ensures r.is_some() == (old(self).state_at(i) is Scrubbing && max_4k > 0),
            r.is_none() ==> *final(self) == *old(self),
            r.is_some() ==> {
                let d = old(self).state_at(i)->Scrubbing_done_4k;
                let k = r->Some_0.1;
                &&& old(self).state_at(i) is Scrubbing
                &&& r->Some_0.0 == old(self).base_at(i) + d * 4096
                &&& 0 < k <= max_4k && k <= MAX_SCRUB_4K_PER_STEP && d+k <= HUGE_PAGE_4K_COUNT
                &&& k == max_4k || k == MAX_SCRUB_4K_PER_STEP || d+k == HUGE_PAGE_4K_COUNT
                &&& (final(self).state_at(i) == Free) == (d+k == HUGE_PAGE_4K_COUNT)
                &&& d+k < HUGE_PAGE_4K_COUNT ==> final(self).state_at(i) == (Scrubbing { done_4k: (d+k) as u16 })
            },
    {
        proof { use_type_invariant(&*self); }
        if i >= self.count || max_4k == 0 { return None; }
        let c = self.chunks[i];
        if let Scrubbing { done_4k } = c.state {
            let remaining = HUGE_PAGE_4K_COUNT - done_4k;
            let cap = if max_4k > MAX_SCRUB_4K_PER_STEP { MAX_SCRUB_4K_PER_STEP } else { max_4k };
            let k = if cap > remaining { remaining } else { cap };
            let addr = c.base + (done_4k as u64)*4096;
            let d = done_4k+k;
            self.set_state(i,if d == HUGE_PAGE_4K_COUNT { Free } else { Scrubbing { done_4k:d } });
            return Some((addr,k));
        }
        None
    }
}

// Concrete adjacent pages above a reserved queue page. Check the very
// layout predicate used by inv at every pair of legal lifecycle states.
spec fn witness_layout(d: ChunkState, p: ChunkState) -> bool {
    let q = PhysRange { base: 0, len: 0x400000 };
    let ex = ExclusionTable { count: 1, ranges: [q; MAX_EXCLUSIONS] };
    let cs = Seq::new(MAX_POOL_CHUNKS as nat, |i:int|
        if i == 0 { Chunk {base:0x400000,zone:DmaStaging,state:d} }
        else if i == 1 { Chunk {base:0x600000,zone:ProtectedPool,state:p} }
        else { Chunk {base:0,zone:DmaStaging,state:Empty} });
    ex.inv() && layout(cs,2,ex,0x800000)
}

spec fn scrub_at(j:int) -> ChunkState { Scrubbing {done_4k:(j*16) as u16} }

pub closed spec fn live_example() -> bool {
    let granted = DmaGranted {io_slot:3};
    let checking = AirlockChecking {done_bytes:0};
    let checked = AirlockChecking {done_bytes:4096};
    let published = PublishedRO {gen:1,pins:0,valid_bytes:4096};
    let pinned = PublishedRO {gen:1,pins:1,valid_bytes:4096};
    let scrub = Scrubbing {done_4k:0};
    &&& forall|d:ChunkState,p:ChunkState| legal(DmaStaging,d) && legal(ProtectedPool,p)
        ==> #[trigger] witness_layout(d,p)
    &&& legal(DmaStaging,Free) && legal(DmaStaging,granted)
    &&& legal(ProtectedPool,Free) && legal(ProtectedPool,checking) && legal(ProtectedPool,checked)
    &&& legal(ProtectedPool,published) && legal(ProtectedPool,pinned)
    &&& edge(Empty,Free) && edge(Free,granted) && edge(granted,scrub)
    &&& edge(Free,checking) && edge(checking,checked) && edge(checked,published)
    &&& edge(published,pinned) && edge(pinned,published) && !edge(pinned,scrub)
    &&& edge(published,scrub) && edge(checking,scrub)
    &&& forall|j:int| 0 <= j < 32 ==> {
        let s = #[trigger] scrub_at(j);
        &&& legal(DmaStaging,s) && legal(ProtectedPool,s)
        &&& edge(s,if j == 31 { Free } else { Scrubbing {done_4k:((j+1)*16) as u16} })
    }
}

pub proof fn lemma_huge_pool_non_vacuous()
    ensures live_example(),
{
    assert(0x400000u64 & 0x1fffffu64 == 0 && 0x600000u64 & 0x1fffffu64 == 0) by (bit_vector);
    assert(MAX_LOW_RAM_PHYS == 0x900000000) by (compute);
    assert forall|d:ChunkState,p:ChunkState| legal(DmaStaging,d) && legal(ProtectedPool,p)
        implies #[trigger] witness_layout(d,p) by {}
}
}

const _: () = assert!(core::mem::size_of::<PhysRange>() < 1024);
const _: () = assert!(core::mem::size_of::<ExclusionTable>() < 1024);
const _: () = assert!(core::mem::size_of::<PoolZone>() < 1024);
const _: () = assert!(core::mem::size_of::<ChunkState>() < 1024);
const _: () = assert!(core::mem::size_of::<Chunk>() < 1024);
const _: () = assert!(core::mem::size_of::<PoolPin>() < 1024);
const _: () = assert!(core::mem::size_of::<HugePool>() < 16384);
