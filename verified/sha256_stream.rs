//! Streaming FIPS 180-4. The private scalar round implementation below is
//! adapted from sha256.rs. Every compressed block refines that crate's spec.
#![no_std]
extern crate sha256;
use sha256::*;
use vstd::prelude::*;

verus! {
pub const MAX_STREAM_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_HASH_STEP_BYTES: usize = 65536;

proof fn word_prefix(a: Seq<u8>, b: Seq<u8>, k: int, t: int)
    requires 0 <= k, (k+1)*64 <= a.len(), a.is_prefix_of(b), 0 <= t < 64,
    ensures spec_block_word(a,k,t) == spec_block_word(b,k,t),
    decreases t,
{
    if t < 16 {
        let i = 64*k + 4*t;
        assert(a[i] == b[i] && a[i+1] == b[i+1] && a[i+2] == b[i+2] && a[i+3] == b[i+3]);
    } else {
        word_prefix(a,b,k,t-2);
        word_prefix(a,b,k,t-7);
        word_prefix(a,b,k,t-15);
        word_prefix(a,b,k,t-16);
    }
}
proof fn rounds_prefix(a: Seq<u8>, b: Seq<u8>, k: int, h: Seq<u32>, t: int)
    requires 0 <= k, (k+1)*64 <= a.len(), a.is_prefix_of(b), h.len() == 8, 0 <= t <= 64,
    ensures spec_compress_rounds(h,a,k,t) == spec_compress_rounds(h,b,k,t),
    decreases t,
{
    if t > 0 {
        rounds_prefix(a,b,k,h,t-1);
        word_prefix(a,b,k,t-1);
    }
}
pub proof fn lemma_blocks_prefix_invariant(a: Seq<u8>, b: Seq<u8>, n: int)
    requires n >= 0, n*64 <= a.len(), a.is_prefix_of(b),
    ensures spec_sha256_blocks(a,n) == spec_sha256_blocks(b,n),
    decreases n,
{
    if n > 0 {
        lemma_blocks_prefix_invariant(a,b,n-1);
        lemma_sha256_blocks_len(a,n-1);
        rounds_prefix(a,b,n-1,spec_sha256_blocks(a,n-1),64);
    }
}
pub proof fn lemma_stream_canary()
    ensures spec_num_blocks(55) == 1, spec_num_blocks(56) == 2,
        spec_num_blocks(4097) == 65, spec_num_blocks(1000000) == 15626,
{}

fn add32(a: u32, b: u32) -> (r: u32)
    ensures
        r == spec_add32(a, b),
{
    a.wrapping_add(b)
}

fn rotr32(x: u32, n: u32) -> (r: u32)
    requires
        0 < n < 32,
    ensures
        r == spec_rotr32(x, n),
{
    (x >> n) | (x << (32u32 - n))
}

fn ch(x: u32, y: u32, z: u32) -> (r: u32)
    ensures
        r == spec_ch(x, y, z),
{
    (x & y) ^ ((!x) & z)
}

fn maj(x: u32, y: u32, z: u32) -> (r: u32)
    ensures
        r == spec_maj(x, y, z),
{
    (x & y) ^ (x & z) ^ (y & z)
}

fn bsig0(x: u32) -> (r: u32)
    ensures
        r == spec_bsig0(x),
{
    rotr32(x, 2u32) ^ rotr32(x, 13u32) ^ rotr32(x, 22u32)
}

fn bsig1(x: u32) -> (r: u32)
    ensures
        r == spec_bsig1(x),
{
    rotr32(x, 6u32) ^ rotr32(x, 11u32) ^ rotr32(x, 25u32)
}

fn ssig0(x: u32) -> (r: u32)
    ensures
        r == spec_ssig0(x),
{
    rotr32(x, 7u32) ^ rotr32(x, 18u32) ^ (x >> 3u32)
}

fn ssig1(x: u32) -> (r: u32)
    ensures
        r == spec_ssig1(x),
{
    rotr32(x, 17u32) ^ rotr32(x, 19u32) ^ (x >> 10u32)
}

fn load_be_u32(b0: u8, b1: u8, b2: u8, b3: u8) -> (w: u32)
    ensures
        w == spec_be_u32(b0, b1, b2, b3),
{
    ((b0 as u32) << 24u32)
        | ((b1 as u32) << 16u32)
        | ((b2 as u32) << 8u32)
        | (b3 as u32)
}


#[inline(never)]
fn compress_block(h_state: &mut [u32; 8], buf: &[u8; 64],
                  Ghost(msg): Ghost<Seq<u8>>, Ghost(blk): Ghost<int>)
    requires 0 <= blk < spec_num_blocks(msg.len() as int),
        forall|i:int| 0 <= i < 64 ==> buf@[i] == spec_padded_byte(msg,64*blk+i),
    ensures final(h_state)@ =~= spec_compress_block(old(h_state)@, msg, blk),
{
    let mut w = [0u32; 64];
    let mut t: usize = 0;
    while t < 16
        invariant
            0 <= t <= 16, blk >= 0,
            forall|i:int| 0 <= i < 64 ==> buf@[i] == spec_padded_byte(msg,64*blk+i),
            forall|j: int| 0 <= j < t ==> w@[j] == spec_block_word(msg, blk, j),
        decreases 16 - t,
    {
        let base: usize = t * 4;
        let b0 = buf[base];
        let b1 = buf[base + 1];
        let b2 = buf[base + 2];
        let b3 = buf[base + 3];
        w[t] = load_be_u32(b0, b1, b2, b3);
        assert(w@[t as int] == spec_block_word(msg, blk, t as int));
        t = t + 1;
    }

    while t < 64
        invariant
            16 <= t <= 64,
            forall|j: int| 0 <= j < t ==> w@[j] == spec_block_word(msg, blk, j),
        decreases 64 - t,
    {
        let s1 = ssig1(w[t - 2]);
        let s0 = ssig0(w[t - 15]);
        w[t] = add32(add32(add32(s1, w[t - 7]), s0), w[t - 16]);
        t = t + 1;
    }

    let mut a = h_state[0];
    let mut b = h_state[1];
    let mut c = h_state[2];
    let mut d = h_state[3];
    let mut e = h_state[4];
    let mut f = h_state[5];
    let mut g = h_state[6];
    let mut h = h_state[7];

    let mut r: usize = 0;
    while r < 64
        invariant
            0 <= r <= 64,
            forall|j: int| 0 <= j < 64 ==> w@[j] == spec_block_word(msg, blk, j),
            (a, b, c, d, e, f, g, h) == spec_compress_rounds(old(h_state)@, msg, blk, r as int),
        decreases 64 - r,
    {
        let t1 = add32(
            add32(
                add32(add32(h, bsig1(e)), ch(e, f, g)),
                SHA256_K[r],
            ),
            w[r],
        );
        let t2 = add32(bsig0(a), maj(a, b, c));
        h = g;
        g = f;
        f = e;
        e = add32(d, t1);
        d = c;
        c = b;
        b = a;
        a = add32(t1, t2);
        r = r + 1;
    }

    h_state[0] = add32(h_state[0], a);
    h_state[1] = add32(h_state[1], b);
    h_state[2] = add32(h_state[2], c);
    h_state[3] = add32(h_state[3], d);
    h_state[4] = add32(h_state[4], e);
    h_state[5] = add32(h_state[5], f);
    h_state[6] = add32(h_state[6], g);
    h_state[7] = add32(h_state[7], h);
}


// One byte can complete at most one block. This is the common data and
// padding transition, including the 63 -> 0 remainder wrap.
fn absorb(h: &mut [u32;8], buf: &mut [u8;64], i: usize, byte: u8, Ghost(m): Ghost<Seq<u8>>)
    requires i < spec_pad_len(m.len() as int),
        old(h)@ == spec_sha256_blocks(m,i as int/64),
        byte == spec_padded_byte(m,i as int),
        forall|j:int| 0 <= j < i as int % 64 ==>
            old(buf)@[j] == spec_padded_byte(m,64*(i as int/64)+j),
    ensures final(h)@ == spec_sha256_blocks(m,(i+1)/64),
        forall|j:int| 0 <= j < (i+1)%64 ==>
            final(buf)@[j] == spec_padded_byte(m,64*((i+1)/64)+j),
{
    let pos = i % 64;
    buf[pos] = byte;
    assert(buf@[pos as int] == byte);
    if pos == 63 {
        assert forall|j:int| 0 <= j < 64 implies
            buf@[j] == spec_padded_byte(m,64*(i as int/64)+j) by {}
        compress_block(h, buf, Ghost(m), Ghost(i as int/64));
        assert((i+1)/64 == i as int/64+1);
    } else {
        assert((i+1)/64 == i as int/64);
        assert((i+1)%64 == pos + 1);
    }
}

fn padding_byte(len: usize, plen: usize, i: usize, Ghost(m): Ghost<Seq<u8>>) -> (b: u8)
    requires len == m.len(), len <= MAX_STREAM_BYTES, len <= i < plen,
        plen == spec_pad_len(m.len() as int),
    ensures b == spec_padded_byte(m,i as int),
{
    if i == len { 0x80u8 } else if i < plen-8 { 0u8 } else {
        let bits = (len as u64)*8;
        let shift = ((plen-1-i)*8) as u64;
        ((bits >> shift) & 0xffu64) as u8
    }
}

pub struct Sha256Hasher {
    state: [u32; 8],
    carry: [u8; 64],
    len: usize,
    stream: Ghost<Seq<u8>>,
}

impl Sha256Hasher {
    pub closed spec fn bytes(self) -> Seq<u8> { self.stream@ }

    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        let m = self.bytes();
        &&& m.len() == self.len
        &&& self.len <= MAX_STREAM_BYTES
        &&& self.state@ == spec_sha256_blocks(m, self.len as int / 64)
        &&& forall|j:int| 0 <= j < self.len as int % 64 ==>
            self.carry@[j] == m[64*(self.len as int/64)+j]
    }

    pub fn new() -> (s: Self)
        ensures s.bytes() == Seq::<u8>::empty(),
    {
        Self { state: SHA256_IV, carry: [0;64], len: 0, stream: Ghost(Seq::empty()) }
    }

    /// Reject oversize input atomically. At most 1024 invocations of compress_block.
    pub fn update_chunk(&mut self, data: &[u8]) -> (ok: bool)
        ensures ok == (data.len() <= MAX_HASH_STEP_BYTES &&
                       old(self).bytes().len() + data.len() <= MAX_STREAM_BYTES),
            ok ==> final(self).bytes() == old(self).bytes() + data@,
            !ok ==> *final(self) == *old(self),
    {
        proof { use_type_invariant(&*self); }
        if data.len() > MAX_HASH_STEP_BYTES || data.len() > MAX_STREAM_BYTES - self.len {
            return false;
        }
        let ghost m = self.bytes() + data@;
        let mut h = self.state;
        let mut buf = self.carry;
        let mut n = self.len;
        let end = n + data.len();
        proof {
            assert(self.bytes().is_prefix_of(m));
            lemma_blocks_prefix_invariant(self.bytes(), m, n as int / 64);
        }
        while n < end
            invariant
                self.len <= n <= end <= MAX_STREAM_BYTES,
                end == self.len + data.len(), m.len() == end,
                m == self.bytes() + data@, self.bytes().len() == self.len,
                h@ == spec_sha256_blocks(m, n as int / 64),
                forall|j:int| 0 <= j < n as int % 64 ==> buf@[j] == spec_padded_byte(m,64*(n as int/64)+j),
            decreases end-n,
        {
            let next = data[n - self.len];
            assert(next == m[n as int]);
            absorb(&mut h, &mut buf, n, next, Ghost(m));
            n += 1;
        }
        *self = Self { state:h, carry:buf, len:end, stream:Ghost(m) };
        true
    }

    pub fn finalize(self) -> (out: Sha256Digest)
        ensures out.words_spec() =~= spec_sha256(self.bytes()),
    {
        hide(spec_compress_block);
        hide(spec_sha256_blocks);
        proof {
            use_type_invariant(&self);
        }
        let ghost m = self.bytes();
        let mut h = self.state;
        let mut buf = self.carry;
        let len = self.len;
        let plen = ((len+72)/64)*64;
        assert(plen as int == spec_pad_len(m.len() as int));
        assert forall|j:int| 0 <= j < len as int % 64 implies
            buf@[j] == spec_padded_byte(m,64*(len as int/64)+j) by {
            assert(64*(len as int/64)+j < len);
        }
        let mut i = len;
        while i < plen
            invariant len == m.len(), len <= MAX_STREAM_BYTES, len <= i <= plen,
                plen == spec_pad_len(m.len() as int), plen % 64 == 0,
                h@ == spec_sha256_blocks(m,i as int/64),
                forall|j:int| 0 <= j < i as int % 64 ==>
                    buf@[j] == spec_padded_byte(m,64*(i as int/64)+j),
            decreases plen-i,
        {
            let byte = padding_byte(len,plen,i,Ghost(m));
            absorb(&mut h, &mut buf, i, byte, Ghost(m));
            i += 1;
        }
        assert(i as int / 64 == spec_num_blocks(m.len() as int));
        Sha256Digest { words:h }
    }
}
} // verus!
const _: () = assert!(core::mem::size_of::<Sha256Hasher>() < 1024);
