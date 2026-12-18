//! NVMe NVM command set. Keep admin and I/O encodings separate even when
//! the low opcode bytes coincide. All lengths exposed to callers are one-based.
#![no_std]
extern crate huge_pool;
use huge_pool::{PhysRange, LIMIT};
use vstd::prelude::*;

verus! {
pub const CHUNK:u64 = 2097152;
pub const DEPTH:u16 = 64;
pub const PRP_BASE:u64 = 4*4096;
pub const PRP_BYTES:u64 = 16*4096;

pub open spec fn address(a:u32,b:u32) -> u64 { (a as u64) | ((b as u64) << 32u64) }
fn addr(a:u32,b:u32) -> (r:u64) ensures r == address(a,b) {
    (a as u64) | ((b as u64) << 32u64)
}
proof fn split(pa:u64)
    ensures address(pa as u32,(pa>>32u64) as u32) == pa,
{
    assert(((pa as u32 as u64) | (((pa>>32u64) as u32 as u64)<<32u64)) == pa) by (bit_vector);
}
fn header(cid:u16, opc:u16) -> (r:u32)
    ensures r as u16 == opc, (r >> 16u32) == cid as u32,
{
    assert(((((cid as u32)<<16u32) | (opc as u32)) as u16 == opc)
        && ((((cid as u32)<<16u32) | (opc as u32)) >> 16u32) == cid as u32) by (bit_vector);
    ((cid as u32)<<16u32) | (opc as u32)
}

pub open spec fn reserved(w:Seq<u32>) -> bool {
    w[2]==0 && w[3]==0 && w[4]==0 && w[5]==0 && w[13]==0 && w[14]==0 && w[15]==0
}
fn zeros(w:&[u32;16]) -> (ok:bool) ensures ok == reserved(w@) {
    w[2]==0 && w[3]==0 && w[4]==0 && w[5]==0 && w[13]==0 && w[14]==0 && w[15]==0
}
pub open spec fn admin_shape(w:Seq<u32>) -> bool {
    let opc = w[0] as u16;
    &&& w[8]==0 && w[9]==0 && w[12]==0
    &&& (opc == 6 && w[11]==0 && ((w[1]==0 && w[10]==1) || (w[1]==1 && w[10]==0)))
        || (opc == 5 && w[1]==0 && w[10]==0x003f0001 && w[11]==1)
        || (opc == 1 && w[1]==0 && w[10]==0x003f0001 && w[11]==0x00010001)
        || (opc == 2 && w[1]==0xffff_ffff && w[10]==0x007f0002 && w[11]==0)
}
fn admin_fields(w:&[u32;16]) -> (ok:bool)
    ensures ok == (reserved(w@) && admin_shape(w@)),
{
    let opc = w[0] as u16;
    zeros(w) && w[8]==0 && w[9]==0 && w[12]==0 && (
        (opc == 6 && w[11]==0 && ((w[1]==0 && w[10]==1) || (w[1]==1 && w[10]==0))) ||
        (opc == 5 && w[1]==0 && w[10]==0x003f0001 && w[11]==1) ||
        (opc == 1 && w[1]==0 && w[10]==0x003f0001 && w[11]==0x00010001) ||
        (opc == 2 && w[1]==0xffff_ffff && w[10]==0x007f0002 && w[11]==0))
}

pub fn audit_admin_sqe(words:&[u32;16], queue_slab:PhysRange, identify_page:u64) -> (ok:bool)
    ensures ok ==> admin_shape(words@) && reserved(words@) &&
        identify_page == queue_slab.base + 81920 &&
        address(words@[6],words@[7]) == queue_slab.base +
            (if words@[0] as u16 == 5 { 12288int } else if words@[0] as u16 == 1 { 8192int } else { 81920int }),
{
    let base = queue_slab.base;
    if !queue_slab.is_valid() || base==0 || queue_slab.len != CHUNK || base%CHUNK!=0 ||
        identify_page != base+81920 || !admin_fields(words) { return false; }
    let opc = words[0] as u16;
    addr(words[6],words[7]) ==
        (if opc==5 { base+12288 } else if opc==1 { base+8192 } else { identify_page })
}

pub enum AdminCommand { IdentifyController, IdentifyNamespace, SmartHealth, CreateIoCq, CreateIoSq }
pub struct AdminSqe { dw:[u32;16] }
impl AdminSqe {
    pub closed spec fn view(self) -> Seq<u32> { self.dw@ }
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        admin_shape(self.dw@) && reserved(self.dw@) &&
        0 < address(self.dw@[6],self.dw@[7]) < LIMIT &&
        address(self.dw@[6],self.dw@[7]) % 4096 == 0
    }
    pub fn words(&self) -> (w:&[u32;16]) ensures admin_shape(w@) && reserved(w@) {
        proof { use_type_invariant(self); }
        &self.dw
    }
    pub fn new(cid:u16, cmd:AdminCommand, slab:PhysRange) -> (r:Option<Self>)
        ensures r.is_some() ==> admin_shape(r.unwrap().view()),
    {
        if !slab.is_valid() || slab.len != CHUNK || slab.base==0 || slab.base%CHUNK!=0 { return None; }
        let (opc,ns,cdw10,cdw11,page):(u16,u32,u32,u32,u64) = match cmd {
            AdminCommand::IdentifyController => (6,0,1,0,20),
            AdminCommand::IdentifyNamespace => (6,1,0,0,20),
            AdminCommand::SmartHealth => (2,0xffff_ffff,0x007f0002,0,20),
            AdminCommand::CreateIoCq => (5,0,0x003f0001,1,3),
            AdminCommand::CreateIoSq => (1,0,0x003f0001,0x00010001,2),
        };
        let pa = slab.base + page*4096;
        proof { split(pa); }
        let dw = [header(cid,opc),ns,0,0,0,0,pa as u32,(pa>>32) as u32,0,0,cdw10,cdw11,0,0,0,0];
        assert(admin_shape(dw@));
        if !admin_fields(&dw) { return None; }
        assert(pa%4096 == 0);
        Some(Self { dw })
    }
}

pub open spec fn io_shape(w:Seq<u32>) -> bool {
    w[0] as u16 == 2 && 0 < w[1] < 0xffff_ffff && w[12] < 4096 && w[6] % 4096 == 0
}
pub struct IoSqe { dw:[u32;16] }
impl IoSqe {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        io_shape(self.dw@) && reserved(self.dw@) &&
            0 < address(self.dw@[6],self.dw@[7]) < LIMIT &&
            address(self.dw@[8],self.dw@[9]) < LIMIT && self.dw@[8] % 4096 == 0
    }
    pub closed spec fn view(self) -> Seq<u32> { self.dw@ }
    pub fn words(&self) -> (w:&[u32;16]) ensures w@ == self.view(), io_shape(w@), reserved(w@) {
        proof { use_type_invariant(self); }
        &self.dw
    }
}
pub fn prp_list_entry(dma_addr:u64, n_pages:u16, idx:u16) -> (r:Option<u64>)
    ensures r.is_some() ==> 3 <= n_pages <= 512 && idx+1 < n_pages &&
        r.unwrap() == dma_addr + (idx+1)*4096 && r.unwrap()+4096 <= LIMIT &&
        r.unwrap() / 2097152 == dma_addr / 2097152,
{
    if dma_addr == 0 || dma_addr >= LIMIT || dma_addr%4096 != 0 ||
        n_pages < 3 || n_pages > 512 || idx >= n_pages-1 ||
        dma_addr%CHUNK + n_pages as u64*4096 > CHUNK { return None; }
    Some(dma_addr + (idx as u64+1)*4096)
}

fn valid_windows(dma:PhysRange, prp:PhysRange) -> (ok:bool)
    ensures ok ==> dma.valid() && dma.len == CHUNK && dma.base % CHUNK == 0 &&
        prp.valid() && prp.len == PRP_BYTES && prp.base%CHUNK == PRP_BASE &&
        prp.base + CHUNK <= dma.base + PRP_BASE && prp.base >= CHUNK,
{
    dma.is_valid() && dma.len == CHUNK && dma.base%CHUNK == 0 &&
        prp.is_valid() && prp.len == PRP_BYTES && prp.base%CHUNK == PRP_BASE &&
        prp.base >= CHUNK && prp.base + CHUNK <= dma.base + PRP_BASE
}

fn check_prps(p:u64,q:u64,n_pages:u16,dma:PhysRange,prp:PhysRange) -> (ok:bool)
    ensures ok ==> 1 <= n_pages <= 512 && dma.base <= p && p + n_pages*4096 <= dma.base+dma.len &&
        p%4096==0 && p>0 && p<LIMIT && q<LIMIT && q%4096==0 &&
        prp.base+CHUNK <= dma.base+PRP_BASE &&
        (n_pages == 1 ==> q == 0) &&
        (n_pages == 2 ==> q == p+4096 && q+4096 <= dma.base+dma.len) &&
        (n_pages > 2 ==> prp.base <= q && q+4096 <= prp.base+prp.len),
{
    if !valid_windows(dma,prp) || n_pages == 0 || n_pages>512 ||
        p < dma.base || p >= dma.base+dma.len || p%4096!=0 || q%4096!=0 { return false; }
    if n_pages == 1 { return q == 0; }
    if n_pages == 2 {
        if p+8192 > dma.base+dma.len { return false; }
        return q == p+4096;
    }
    p+n_pages as u64*4096 <= dma.base+dma.len &&
        q >= prp.base && q <= prp.base+prp.len-4096
}

pub fn build_read_cmd(cid:u16, nsid:u32, ns_total_blocks:u64, block_size:u32, max_xfer_pages:u16,
    lba:u64, num_blocks:u16, dma_addr:u64, dma_win:PhysRange, queue_slab:PhysRange, prp_list_phys:u64)
    -> (res:Option<(IoSqe,u16)>)
    ensures res.is_some() ==> ({
        let (sqe,n) = res.unwrap();
        let w = sqe.view();
        let q = address(w[8],w[9]);
        &&& io_shape(w) && reserved(w) && w[1] == nsid
        &&& 1 <= num_blocks && w[12]+1 == num_blocks && lba+num_blocks <= ns_total_blocks
        &&& address(w[10],w[11]) == lba && address(w[6],w[7]) == dma_addr
        &&& 1 <= n <= max_xfer_pages && n <= 512 && n == (num_blocks*block_size+4095)/4096
        &&& queue_slab.base + queue_slab.len <= dma_win.base <= dma_addr
        &&& dma_addr + n*4096 <= dma_win.base+dma_win.len
        &&& n==1 ==> q==0
        &&& n==2 ==> q==dma_addr+4096 && q+4096 <= dma_win.base+dma_win.len
        &&& n>2 ==> q==prp_list_phys && queue_slab.base+16384 <= q &&
                    q+4096 <= queue_slab.base+81920 && n-1 <= 511
    }),
{
    if num_blocks == 0 { return None; }
    if num_blocks>4096 || nsid==0 || nsid==0xffff_ffff || lba>=ns_total_blocks ||
        num_blocks as u64 > ns_total_blocks-lba || (block_size!=512 && block_size!=4096) ||
        !queue_slab.is_valid() || queue_slab.len!=CHUNK || dma_addr>=LIMIT { return None; }
    let n = ((num_blocks as u32*block_size+4095)/4096) as u16;
    if n > max_xfer_pages { return None; }
    let q = if n==1 {0u64} else if n==2 {dma_addr+4096} else {prp_list_phys};
    let prp = PhysRange {base:queue_slab.base+PRP_BASE,len:PRP_BYTES};
    let nlb = num_blocks - 1;
    if !check_prps(dma_addr,q,n,dma_win,prp) { return None; }
    proof {
        split(dma_addr); split(q); split(lba);
        assert((dma_addr % 4096u64 == 0) ==> (dma_addr as u32)%4096u32 == 0) by (bit_vector);
        assert((q % 4096u64 == 0) ==> (q as u32)%4096u32 == 0) by (bit_vector);
    }
    let dw = [header(cid,0x02),nsid,0,0,0,0,dma_addr as u32,(dma_addr>>32) as u32,
        q as u32,(q>>32) as u32,lba as u32,(lba>>32) as u32,nlb as u32,0,0,0];
    Some((IoSqe { dw },n))
}

// An SQE has no LBADS field. The context-free audit accepts only encodings
// valid for at least one supported sector size. The HAL also checks the actual
// Identify geometry, exact command words and all list entries before ringing.
pub fn audit_io_for_lba(w:&[u32;16], dma:PhysRange, prp:PhysRange, bytes:u32) -> (ok:bool)
    ensures ok ==> io_shape(w@) && reserved(w@) && (bytes==512 || bytes==4096) &&
        dma.base <= address(w@[6],w@[7]) &&
        address(w@[6],w@[7]) + (w@[12]+1)*bytes <= dma.base+dma.len,
{
    if bytes!=512 && bytes!=4096 { return false; }
    if !zeros(w) || w[0] as u16!=2 || w[1]==0 || w[1]==0xffff_ffff || w[12]>=4096 || w[6]%4096!=0 {
        return false;
    }
    let n = (((w[12]+1)*bytes+4095)/4096) as u16;
    check_prps(addr(w[6],w[7]),addr(w[8],w[9]),n,dma,prp)
}
pub fn audit_io_sqe(words:&[u32;16], dma_win:PhysRange, prp_slab:PhysRange) -> (ok:bool)
    ensures ok ==> io_shape(words@) && reserved(words@),
{
    audit_io_for_lba(words,dma_win,prp_slab,512) || audit_io_for_lba(words,dma_win,prp_slab,4096)
}
pub proof fn lemma_nvme_ro_canary()
    ensures forall|w:Seq<u32>| w.len()==16 && #[trigger] io_shape(w) ==> w[0] as u16 == 2,
{}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CqeStep { Empty, ProtocolFault, Complete { cid:u16, status:u16, result:u32 } }

pub fn next_slot(i:u16) -> (r:Option<u16>)
    ensures r.is_some() == (i < 64), r.is_some() ==> r.unwrap() == (i+1)%64,
{
    if i < 64 { Some((i+1)%64) } else { None }
}
pub fn audit_advance(old_tail:u16, new_tail:u16) -> (ok:bool)
    ensures ok == (old_tail < 64 && new_tail == (old_tail+1)%64),
{ next_slot(old_tail) == Some(new_tail) }

struct Ring {
    tail:u16, sq_head:u16, head:u16, phase:bool, limit:u16,
    pending:[bool;8], issued:[u16;8],
}
impl Ring {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.tail < 64 && self.sq_head < 64 && self.head < 64 &&
        (self.limit==1 || self.limit==4 || self.limit==8) &&
        (forall|k:int| 0 <= k < 8 ==> self.issued@[k] < 64) &&
        (forall|k:int| 0 <= k < 8 && self.pending@[k] ==> k < self.limit)
    }
    fn new(limit:u16) -> (ring:Self)
        requires limit==1 || limit==4 || limit==8,
        ensures ring.limit==limit, ring.tail==0, ring.head==0, ring.phase,
    {
        Self { tail:0, sq_head:0, head:0, phase:true, limit, pending:[false;8], issued:[0;8] }
    }
    fn reserve(&mut self,cid:u16) -> (r:Option<u16>)
        ensures r.is_none() ==> *final(self) == *old(self),
            r.is_some() ==> cid < old(self).limit && !old(self).pending@[cid as int] &&
                final(self).pending@[cid as int] && r.unwrap()==old(self).tail &&
                final(self).tail == (old(self).tail+1)%64,
    {
        proof { use_type_invariant(&*self); }
        if cid>=self.limit || self.pending[cid as usize] { return None; }
        let slot = self.tail;
        let next = (slot+1)%64;
        if next==self.sq_head { return None; }
        let mut issued = self.issued;
        let mut pending = self.pending;
        issued[cid as usize] = slot;
        pending[cid as usize] = true;
        assert forall|k:int| 0 <= k < 8 && pending@[k] implies k < self.limit by {
            if k != cid { assert(pending@[k] == self.pending@[k]); }
        }
        assert forall|k:int| 0 <= k < 8 implies issued@[k] < 64 by {
            if k != cid { assert(issued@[k] == self.issued@[k]); }
        }
        *self = Ring { issued, pending, tail:next, head:self.head, sq_head:self.sq_head,
                      limit:self.limit, phase:self.phase };
        Some(slot)
    }
    fn consume(&mut self, qid:u16, dw0:u32, dw2:u32, dw3:u32) -> (r:CqeStep)
        ensures match r {
            CqeStep::Complete {cid,status,result} =>
                cid < old(self).limit && old(self).pending@[cid as int] && !final(self).pending@[cid as int] &&
                final(self).head == (old(self).head+1)%64 &&
                final(self).phase == (if old(self).head == 63 { !old(self).phase } else { old(self).phase }) &&
                final(self).sq_head == (dw2 as u16) && final(self).sq_head < 64 &&
                cid == dw3 as u16 && result == dw0 && status == (dw3 >> 17u32) as u16,
            _ => *final(self) == *old(self),
        },
    {
        proof { use_type_invariant(&*self); }
        if ((dw3>>16)&1 != 0) != self.phase { return CqeStep::Empty; }
        let cid = dw3 as u16;
        let h = dw2 as u16;
        if cid>=self.limit || h>=64 || (dw2>>16)!=qid as u32 || !self.pending[cid as usize] {
            return CqeStep::ProtocolFault;
        }
        let distance = (h+64-self.sq_head)%64;
        let available = (self.tail+64-self.sq_head)%64;
        let posted = (self.issued[cid as usize]+64-self.sq_head)%64;
        if distance>available || (posted<available && posted>=distance) {
            return CqeStep::ProtocolFault;
        }
        let mut pending = self.pending;
        pending[cid as usize] = false;
        assert forall|k:int| 0 <= k < 8 && pending@[k] implies k < self.limit by {
            if k != cid { assert(pending@[k] == self.pending@[k]); }
        }
        let head = (self.head+1)%64;
        *self = Ring { pending, issued:self.issued, tail:self.tail, head, sq_head:h,
            limit:self.limit, phase:if head==0 { !self.phase } else { self.phase } };
        CqeStep::Complete {cid, status:(dw3>>17) as u16, result:dw0}
    }
}
pub struct AdminRing { inner:Ring }
pub struct IoRing { inner:Ring }
impl AdminRing {
    #[inline(never)]
    pub fn new() -> Self { Self {inner:Ring::new(1)} }
    pub fn submit_admin(&mut self,cmd:&AdminSqe) -> Option<u16> {
        self.inner.reserve((cmd.words()[0]>>16) as u16)
    }
    pub fn complete(&mut self,a:u32,b:u32,c:u32) -> CqeStep { self.inner.consume(0,a,b,c) }
    pub fn head(&self) -> u16 { self.inner.head }
    pub fn tail(&self) -> u16 { self.inner.tail }
}
impl IoRing {
    #[inline(never)]
    pub fn new(chunks:u16) -> Option<Self> {
        if chunks!=4 && chunks!=8 { None } else { Some(Self { inner:Ring::new(chunks) }) }
    }
    pub fn submit_io(&mut self,cmd:&IoSqe) -> Option<u16> {
        self.inner.reserve((cmd.words()[0]>>16) as u16)
    }
    pub fn complete(&mut self,a:u32,b:u32,c:u32) -> CqeStep { self.inner.consume(1,a,b,c) }
    pub fn head(&self) -> u16 { self.inner.head }
    pub fn tail(&self) -> u16 { self.inner.tail }
}

pub struct NvmeCap { pub dstrd:u8, pub timeout_ms:u64 }
pub fn parse_nvme_cap(cap:u64) -> Option<NvmeCap> {
    let dstrd = ((cap>>32)&15) as u8;
    let to = ((cap>>24) as u8) as u64;
    if cap&65535 < 63 || (cap>>37)&1 == 0 || (cap>>48)&15 != 0 || dstrd>9 { return None; }
    Some(NvmeCap {dstrd, timeout_ms:if to==0 {500} else {to*500}})
}

#[inline(never)]
pub fn doorbell_offset(qid:u16, cq:bool, dstrd:u8) -> (r:Option<u64>)
    ensures r.is_some() ==> qid <= 1 && dstrd <= 9 && 4096 <= r.unwrap() < 16384 &&
        r.unwrap() == 4096 + (if qid==0 {if cq {1int} else {0int}} else {if cq {3int} else {2int}})*(4u64 << dstrd),
{
    if qid>1 || dstrd>9 { return None; }
    let stride = 4u64 << dstrd;
    assert(dstrd<=9 ==> (4u64 << dstrd) <= 2048u64) by (bit_vector);
    if qid==0 {
        Some(if cq {4096+stride} else {4096})
    } else {
        Some(if cq {4096+3*stride} else {4096+2*stride})
    }
}

#[inline(never)]
pub fn is_allowed_mmio_write_offset(off:u64,dstrd:u8) -> (ok:bool)
    ensures ok ==> (off==0x14 || off==0x24 || off==0x28 || off==0x30 ||
        (dstrd<=9 && (off==4096 || off==4096+(4u64<<dstrd) ||
            off==4096+2*(4u64<<dstrd) || off==4096+3*(4u64<<dstrd)))),
        off==0x20 ==> !ok,
{
    if off==0x14 || off==0x24 || off==0x28 || off==0x30 { return true; }
    if dstrd>9 { return false; }
    let stride = 4u64 << dstrd;
    assert(dstrd<=9 ==> (4u64 << dstrd) <= 2048u64) by (bit_vector);
    off==4096 || off==4096+stride || off==4096+2*stride || off==4096+3*stride
}

pub fn compute_max_transfer_bytes(mdts:u8) -> (n:u32)
    ensures 4096 <= n <= 2097152,
{
    if mdts==0 || mdts>=9 { return 2097152; }
    assert(mdts<9 ==> (4096u32 <= (4096u32 << mdts) && (4096u32 << mdts) <= 2097152u32)) by (bit_vector);
    4096u32 << mdts
}
pub fn parse_lba_bytes(flbas:u8, metadata:u16, lbads:u8) -> Option<u32> {
    if metadata!=0 || flbas>=16 { return None; }
    match lbads { 9=>Some(512), 12=>Some(4096), _=>None }
}
pub fn compute_shutdown_timeout_ms(rtd3e_us:u32) -> (ms:u64)
    ensures ms>=5000, ms*1000 >= rtd3e_us, ms==5000 || (ms-1)*1000 < rtd3e_us,
{
    let delay = (rtd3e_us as u64+999)/1000;
    if delay>5000 {delay} else {5000}
}
}
const _: () = assert!(core::mem::size_of::<AdminCommand>() < 1024);
const _: () = assert!(core::mem::size_of::<AdminSqe>() < 1024);
const _: () = assert!(core::mem::size_of::<IoSqe>() < 1024);
const _: () = assert!(core::mem::size_of::<CqeStep>() < 1024);
const _: () = assert!(core::mem::size_of::<Ring>() < 1024);
const _: () = assert!(core::mem::size_of::<AdminRing>() < 1024);
const _: () = assert!(core::mem::size_of::<IoRing>() < 1024);
const _: () = assert!(core::mem::size_of::<NvmeCap>() < 1024);
