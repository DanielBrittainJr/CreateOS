//! CREATEOS12 wire records. Integers and the eight FIPS words are little endian.
//! Bytes enter this boundary after the HAL copies them into private memory.
#![no_std]
extern crate huge_pool;
extern crate sha256;
extern crate sha256_stream;
use huge_pool::{HugePool, ChunkState, PoolZone};
use sha256::{Sha256Digest, spec_sha256};
use sha256_stream::{Sha256Hasher, MAX_HASH_STEP_BYTES};
use vstd::prelude::*;

verus! {
pub const MAX_PACK_BYTES: u64 = 4294967296;
pub const MAX_TILE_BYTES: u32 = 2097152;

pub open spec fn word(b: Seq<u8>, i: int) -> u32 {
    (b[i] as u32) | ((b[i+1] as u32) << 8) | ((b[i+2] as u32) << 16) | ((b[i+3] as u32) << 24)
}
pub open spec fn wide(b: Seq<u8>, i: int) -> u64 {
    (word(b,i) as u64) | ((word(b,i+4) as u64) << 32)
}
fn le(b: &[u8;64], i: usize) -> (n:u32)
    requires i <= 60,
    ensures n == word(b@, i as int),
{
    (b[i] as u32) | ((b[i+1] as u32) << 8) | ((b[i+2] as u32) << 16) | ((b[i+3] as u32) << 24)
}
fn le64(b: &[u8;64], i: usize) -> (n:u64)
    requires i <= 56,
    ensures n == wide(b@, i as int),
{
    (le(b,i) as u64) | ((le(b,i+4) as u64) << 32)
}
pub open spec fn digest_at(b: Seq<u8>, d: Sha256Digest) -> bool {
    forall|i:int| 0 <= i < 8 ==> #[trigger] d.words@[i] == word(b,32+4*i)
}
fn hash_field(b: &[u8;64]) -> (d:Sha256Digest)
    ensures digest_at(b@,d),
{
    let mut w = [0u32;8];
    let mut i = 0;
    while i < 8
        invariant i <= 8, forall|j:int| 0 <= j < i ==> w@[j] == word(b@,32+4*j),
        decreases 8-i,
    {
        w[i] = le(b,32+4*i);
        i += 1;
    }
    Sha256Digest {words:w}
}

#[derive(Copy,Clone)]
pub struct PackHeader {
    pub tile_count: u32, pub total_pack_bytes: u64,
    pub frame_w: u32, pub frame_h: u32, pub manifest_sha256: Sha256Digest,
}
impl PackHeader {
    pub open spec fn manifest_end(self) -> int {
        ((64 + self.tile_count*64 + 4095) / 4096) * 4096
    }
    pub open spec fn valid(self) -> bool {
        &&& 1 <= self.tile_count <= 1024
        &&& self.manifest_end() <= self.total_pack_bytes <= MAX_PACK_BYTES
        &&& self.total_pack_bytes % 4096 == 0
        &&& 1 <= self.frame_w <= 3840 && 1 <= self.frame_h <= 2160
        &&& self.manifest_sha256.is_nonzero_spec()
    }
    fn check(&self) -> (ok:bool)
        ensures ok == self.valid(),
    {
        1 <= self.tile_count && self.tile_count <= 1024
            && (64 + self.tile_count as u64 * 64 + 4095) / 4096 * 4096 <= self.total_pack_bytes
            && self.total_pack_bytes <= MAX_PACK_BYTES && self.total_pack_bytes % 4096 == 0
            && 1 <= self.frame_w && self.frame_w <= 3840 && 1 <= self.frame_h && self.frame_h <= 2160
            && self.manifest_sha256.is_nonzero()
    }
    pub fn parse(b: &[u8;64]) -> (r:Option<Self>)
        ensures r.is_some() ==> {
            let h = r->Some_0;
            &&& word(b@,0) == 0x41455243 && word(b@,4) == 0x534f4554 && word(b@,8) == 0x00013231
            &&& h.tile_count == word(b@,12) && h.total_pack_bytes == wide(b@,16)
            &&& h.frame_w == word(b@,24) && h.frame_h == word(b@,28)
            &&& digest_at(b@,h.manifest_sha256) && h.valid()
        },
    {
        // CREATEOS12 followed by version 1.
        if le(b,0)!=0x41455243 || le(b,4)!=0x534f4554 || le(b,8)!=0x00013231 { return None; }
        let h = Self { tile_count:le(b,12), total_pack_bytes:le64(b,16),
            frame_w:le(b,24), frame_h:le(b,28), manifest_sha256:hash_field(b) };
        if h.check() { Some(h) } else { None }
    }
}

#[derive(Copy,Clone)]
pub struct TileEntry {
    pub byte_offset:u64, pub byte_len:u32, pub kind:u32, pub tile_w:u32, pub tile_h:u32,
    pub reserved:u64, pub sha256:Sha256Digest,
}
impl TileEntry {
    pub open spec fn valid(self, h:PackHeader, prev:u64) -> bool {
        &&& h.valid()
        &&& self.byte_offset % 4096 == 0 && h.manifest_end() <= self.byte_offset
        &&& prev <= self.byte_offset && 1 <= self.byte_len <= MAX_TILE_BYTES
        &&& self.byte_offset + self.byte_len <= h.total_pack_bytes
        &&& 1 <= self.tile_w <= h.frame_w && 1 <= self.tile_h <= h.frame_h
        &&& self.reserved == 0 && self.sha256.is_nonzero_spec()
        &&& 1 <= self.kind <= 3
        &&& self.kind == 1 ==> self.tile_w * self.tile_h * 2 <= self.byte_len
        &&& self.kind == 2 ==> self.tile_w * self.tile_h * 4 <= self.byte_len
        &&& self.kind == 3 ==> self.byte_len >= 16
    }
}

fn pixels(w:u32,h:u32) -> (n:u64)
    requires w <= 3840, h <= 2160,
    ensures n == w*h, n <= 8294400,
{
    assert(w * h <= 8294400) by (nonlinear_arith)
        requires w <= 3840, h <= 2160, 0 <= w, 0 <= h;
    w as u64 * h as u64
}

pub fn validate_tile_entry(h:&PackHeader, b:&[u8;64], prev_end:u64) -> (r:Option<TileEntry>)
    ensures r.is_some() ==> {
        let t = r->Some_0;
        &&& t.valid(*h,prev_end)
        &&& t.byte_offset == wide(b@,0) && t.byte_len == word(b@,8) && t.kind == word(b@,12)
        &&& t.tile_w == word(b@,16) && t.tile_h == word(b@,20) && t.reserved == wide(b@,24)
        &&& digest_at(b@,t.sha256)
    },
{
    let tile = TileEntry { byte_offset:le64(b,0), byte_len:le(b,8), kind:le(b,12),
        tile_w:le(b,16), tile_h:le(b,20), reserved:le64(b,24), sha256:hash_field(b) };
    if !h.check() || tile.tile_w == 0 || tile.tile_w > h.frame_w || tile.tile_h == 0
        || tile.tile_h > h.frame_h || tile.reserved != 0 || !tile.sha256.is_nonzero() { return None; }
    let area = pixels(tile.tile_w,tile.tile_h);
    let len = tile.byte_len as u64;
    if tile.byte_offset % 4096 == 0 && prev_end <= tile.byte_offset
        && (64 + h.tile_count as u64 * 64 + 4095) / 4096 * 4096 <= tile.byte_offset
        && len >= 1 && tile.byte_len <= MAX_TILE_BYTES && tile.byte_offset <= h.total_pack_bytes
        && len <= h.total_pack_bytes - tile.byte_offset
        && ((tile.kind == 1 && area*2 <= len) || (tile.kind == 2 && area*4 <= len)
            || (tile.kind == 3 && len >= 16)) { Some(tile) } else { None }
}

#[derive(Copy,Clone)]
pub struct Step12Cfg {
    pub byte_offset:u64, pub pack_bytes:u64, pub expected_header_sha256:Sha256Digest,
}
impl Step12Cfg {
    pub fn parse(b:&[u8;64]) -> (r:Option<Self>)
        ensures r.is_some() ==> {
            let c = r->Some_0;
            &&& word(b@,0) == 0x32315243 && word(b@,4) == 0x30474643
            &&& word(b@,8) == 0x00013130 && word(b@,12) == 0
            &&& c.byte_offset == wide(b@,16) && c.pack_bytes == wide(b@,24)
            &&& digest_at(b@,c.expected_header_sha256) && c.expected_header_sha256.is_nonzero_spec()
        },
    {
        // CR12CFG001, version 1, reserved word zero.
        if le(b,0)!=0x32315243 || le(b,4)!=0x30474643 || le(b,8)!=0x00013130 || le(b,12)!=0 { return None; }
        let d = hash_field(b);
        if !d.is_nonzero() { return None; }
        Some(Self {byte_offset:le64(b,16), pack_bytes:le64(b,24), expected_header_sha256:d})
    }
}

/// Half-open LBA interval, never a rounded sector count.
pub fn validate_cfg_lba(c:&Step12Cfg, lba:u64, ns_blocks:u64) -> (r:Option<(u64,u64)>)
    ensures r.is_some() ==> {
        &&& lba > 0 && c.byte_offset % lba == 0 && c.pack_bytes % lba == 0
        &&& 4096 <= c.pack_bytes <= MAX_PACK_BYTES && c.pack_bytes % 4096 == 0
        &&& c.byte_offset + c.pack_bytes <= u64::MAX
        &&& r->Some_0.0 == c.byte_offset / lba
        &&& r->Some_0.1 == (c.byte_offset + c.pack_bytes) / (lba as int)
        &&& r->Some_0.0 < r->Some_0.1 <= ns_blocks && c.expected_header_sha256.is_nonzero_spec()
    },
{
    if lba == 0 || c.byte_offset % lba != 0 || c.pack_bytes % lba != 0
        || c.pack_bytes < 4096 || c.pack_bytes > MAX_PACK_BYTES || c.pack_bytes % 4096 != 0
        || c.byte_offset > u64::MAX - c.pack_bytes || !c.expected_header_sha256.is_nonzero() { return None; }
    let start = c.byte_offset / lba;
    let end = (c.byte_offset+c.pack_bytes) / lba;
    if start < end && end <= ns_blocks { Some((start,end)) } else { None }
}

pub fn read_address(start:u64, size:u64, offset:u64, len:u32) -> (r:Option<u64>)
    ensures r.is_some() ==> start <= r->Some_0 && r->Some_0 == start+offset
        && len > 0 && r->Some_0+len <= start+size <= u64::MAX,
{
    if size > u64::MAX-start || len == 0 || offset > size || len as u64 > size-offset { None }
    else { Some(start+offset) }
}

pub struct AirlockSession {
    expected:TileEntry, idx:usize, hasher:Sha256Hasher, bytes_fed:u32,
    accumulated_bytes:Ghost<Seq<u8>>,
}
impl AirlockSession {
    pub closed spec fn bytes(self) -> Seq<u8> { self.accumulated_bytes@ }
    pub closed spec fn index(self) -> usize { self.idx }
    pub closed spec fn tile(self) -> TileEntry { self.expected }
    pub closed spec fn matches_hash(self) -> bool {
        self.bytes().len() == self.expected.byte_len &&
        spec_sha256(self.bytes()) == self.expected.sha256.words@
    }
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.hasher.bytes() == self.bytes() && self.bytes().len() == self.bytes_fed
        &&& self.bytes_fed <= self.expected.byte_len <= MAX_TILE_BYTES
        &&& self.expected.byte_len > 0 && self.expected.sha256.is_nonzero_spec()
    }
    pub fn new(expected:TileEntry, idx:usize) -> (r:Option<Self>)
        ensures r.is_some() ==> r->Some_0.index() == idx && r->Some_0.tile() == expected
            && r->Some_0.bytes() == Seq::<u8>::empty(),
    {
        if expected.byte_len == 0 || expected.byte_len > MAX_TILE_BYTES || !expected.sha256.is_nonzero() { return None; }
        Some(Self {expected, idx, hasher:Sha256Hasher::new(), bytes_fed:0, accumulated_bytes:Ghost(Seq::empty())})
    }
    pub fn feed_step(&mut self, slice:&[u8]) -> (ok:bool)
        ensures ok == (slice.len() <= MAX_HASH_STEP_BYTES &&
                old(self).bytes().len()+slice.len() <= old(self).tile().byte_len),
            ok ==> final(self).bytes() == old(self).bytes()+slice@ && final(self).tile() == old(self).tile()
                && final(self).index() == old(self).index(),
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if slice.len() > MAX_HASH_STEP_BYTES || slice.len() > (self.expected.byte_len-self.bytes_fed) as usize {
            return false;
        }
        let ghost b = self.bytes()+slice@;
        let n = self.bytes_fed;
        let mut tmp = Self {expected:self.expected,idx:self.idx,hasher:Sha256Hasher::new(),
            bytes_fed:0,accumulated_bytes:Ghost(Seq::empty())};
        core::mem::swap(self,&mut tmp);
        let mut h = tmp.hasher;
        let ok = h.update_chunk(slice);
        assert(ok);
        *self = Self {expected:self.expected,idx:self.idx,hasher:h,
            bytes_fed:n+slice.len() as u32,accumulated_bytes:Ghost(b)};
        true
    }

    // None denotes a pool protocol failure. Never treat that as publication.
    // Only a fresh checking chunk can be completed by this consuming call.
    pub fn finish_and_publish(self, pool:&mut HugePool) -> (r:Option<bool>)
        ensures
            r.is_some() ==> old(pool).zone_at(self.index()) == PoolZone::ProtectedPool
                && old(pool).state_at(self.index()) is AirlockChecking,
            r.is_some() ==> (r->Some_0 == self.matches_hash()),
            r == Some(true) ==> final(pool).state_at(self.index()) is PublishedRO,
            r == Some(false) ==> final(pool).state_at(self.index()) == (ChunkState::Scrubbing {done_4k:0}),
            old(pool).state_at(self.index()) is AirlockChecking && r != Some(true)
                ==> !(final(pool).state_at(self.index()) is PublishedRO),
    {
        proof { use_type_invariant(&self); }
        let i = self.idx;
        match pool.inspect(i) {
            Some((_,PoolZone::ProtectedPool,ChunkState::AirlockChecking {done_bytes:0})) => (),
            _ => return None,
        }
        let digest = self.hasher.finalize();
        let good = self.bytes_fed == self.expected.byte_len && digest.eq_digest(&self.expected.sha256);
        if good && pool.advance_check(i,self.bytes_fed) && pool.publish_builtin(i) { return Some(true); }
        if pool.retire(i) && !good { Some(false) } else { None }
    }
}

pub proof fn lemma_pack_canary()
    ensures MAX_TILE_BYTES >= 960*540*2, MAX_HASH_STEP_BYTES == 65536,
{
    assert(960*540*2 <= 2097152);
}
}
