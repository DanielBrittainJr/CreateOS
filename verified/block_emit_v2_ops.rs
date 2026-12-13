//! Stage 11a-2A. Each chunk executes one operation. The context is read-only.
//! Register allocation: R15 = scalar page, R12 = row, R13 = trip count,
//! R10:R11 = indexed bound/base. All Win64 nonvolatile registers are saved.
//! Stack offsets 64 and 72 preserve the context and the incoming RDX.
//! Signed and unsigned conditional moves use SETcc + CMP + CMOVNE, since
//! the locked decoder admits direct CMOV only for equality / inequality.
#![no_std]
extern crate block_ir_v1;
extern crate block_ir_v2;
extern crate block_emit_v1;
extern crate block_emit_v2_isa;
extern crate validator;
extern crate sha256;
use vstd::prelude::*;
use block_ir_v2::{Plan, RowOp, CmpOp, OpV2, decode, permitted, marked, RegionDesc};
use block_ir_v1::{OpV1, BinOpV1, UnOpV1, RedOp, red_identity, region_bit};
use block_emit_v2_isa::{MachInst, Chunk, assemble, encoding, Alu, Shift, Cond};
use block_emit_v2_isa::MachInst::*;
use block_emit_v2_isa::Alu::*;
use block_emit_v2_isa::Cond::*;

verus! {
pub const SCALAR_OFFSET:u32 = 128;
pub const LENGTH_OFFSET:u32 = 136;
pub const REG_OFFSET:u32 = 16;
pub const ACTIVE_OFFSET:u32 = 272;

const A:u8=0;
const C:u8=1;
const D:u8=2;
const BX:u8=3;
const SP:u8=4;
const BP:u8=5;
const SI:u8=6;
const DI:u8=7;
const X:u8=8;
const Y:u8=9;
const LIMIT:u8=10;
const TABLE:u8=11;
const I:u8=12;
const N:u8=13;
const V:u8=14;
const PAGE:u8=15;
fn decode_op(op: OpV2) -> (out: Plan)
    ensures out == decode(op),
{
    match op {
        OpV2::Legacy { op } => match op {
            OpV1::Compact { dst, src, mask, dst_len_reg } => Plan::Filter(dst,src,mask,dst_len_reg),
            OpV1::Scan { dst, src, op, inclusive: false, reverse: false } => Plan::Rows(dst,src,RowOp::Exclusive(op)),
            OpV1::If { .. } | OpV1::Repeat { .. } => Plan::Invalid,
            _ => Plan::Locked(op),
        },
        OpV2::MapUn { dst, src, op } => Plan::Locked(OpV1::MapUn { dst, src, op }),
        OpV2::MapBin { dst, a, b, op } => Plan::Locked(OpV1::MapBin { dst, a, b, op }),
        OpV2::MapCmp { dst, a, b, op } => Plan::Locked(OpV1::MapBin { dst, a, b, op: match op {
            CmpOp::Eq => BinOpV1::Eq, CmpOp::Ne => BinOpV1::Ne, CmpOp::LtS => BinOpV1::LtS,
            CmpOp::LeS => BinOpV1::LeS, CmpOp::LtU => BinOpV1::LtU,
        } }),
        OpV2::Select { dst, cond, t, f } => Plan::Locked(OpV1::MapSelect { dst, cond, t, f }),
        OpV2::Copy { dst, src } => Plan::Locked(OpV1::MapUn { dst, src, op: UnOpV1::Copy }),
        OpV2::Q16Mul { dst, a, b } => Plan::Locked(OpV1::MapBin { dst, a, b, op: BinOpV1::Q16MulWide }),
        OpV2::Reduce { dst_reg, src, op } => Plan::Locked(OpV1::Reduce { dst_reg, src, op }),
        OpV2::Gather { dst, table, idx } => Plan::Locked(OpV1::Gather { dst, table, idx }),
        OpV2::MapConst { dst, val } => Plan::Rows(dst,dst,RowOp::Const(val)),
        OpV2::MapBinImm { dst, src, op, imm } => Plan::Rows(dst,src,RowOp::Immediate(op,imm)),
        OpV2::ShlImm { dst, src, shift } => if shift <= 63 {
            Plan::Rows(dst,src,RowOp::Immediate(BinOpV1::Shl,shift as i64))
        } else { Plan::Invalid },
        OpV2::ShrImm { dst, src, shift } => if shift <= 63 {
            Plan::Rows(dst,src,RowOp::Immediate(BinOpV1::ShrU,shift as i64))
        } else { Plan::Invalid },
        OpV2::SarImm { dst, src, shift } => if shift <= 63 {
            Plan::Rows(dst,src,RowOp::Immediate(BinOpV1::ShrS,shift as i64))
        } else { Plan::Invalid },
        OpV2::Iota { dst } => Plan::Rows(dst,dst,RowOp::Iota),
        OpV2::Scan { dst, src, op } => Plan::Rows(dst,src,RowOp::Exclusive(op)),
        OpV2::Compact { dst, src, pred, dst_len_reg } => Plan::Filter(dst,src,pred,dst_len_reg),
        OpV2::ScatterCombine { dst, idx, val, op } => Plan::Combine(dst,idx,val,op),
        OpV2::ScatterFetchAdd { dst, idx, val, prev_dst } => Plan::Fetch(dst,idx,val,prev_dst),
    }
}

fn visible(mask: u16, r: u8) -> (ok: bool)
    ensures ok == marked(mask,r),
{ r < 16 && (mask & region_bit(r)) != 0 }

fn check_plan(op: Plan, ro: u16, rw: u16) -> (ok: bool)
    ensures ok == permitted(op,ro,rw),
{
    let all = ro | rw;
    match op {
        Plan::Invalid => false,
        Plan::Locked(o) => (block_ir_v1::op_writes_mask(o) & !rw) == 0
            && (block_ir_v1::op_reads_mask(o) & !all) == 0
            && match o { OpV1::SetRegionLen { region, .. } => visible(all,region), _ => true },
        Plan::Rows(d,a,_) => visible(rw,d) && visible(all,a),
        Plan::Filter(d,a,b,r) => visible(rw,d) && visible(all,a) && visible(all,b)
            && d != a && d != b && r < 32,
        Plan::Combine(d,x,v,_) => visible(rw,d) && visible(all,x) && visible(all,v)
            && d != x && d != v,
        Plan::Fetch(d,x,v,p) => visible(rw,d) && visible(all,x) && visible(all,v) && visible(rw,p)
            && d != p && d != x && d != v && p != x && p != v,
    }
}

// The vector of typed instructions is bounded even when an unsupported
// operation or an overflowing expansion is presented. Fail closed at finish.
struct Tape {
    ins:[MachInst;512],
    n:usize,
    bad:bool,
}
spec fn patch(s:Seq<MachInst>,at:usize) -> Seq<MachInst> {
    match s[at as int] {
        Near(c,_)=>s.update(at as int,Near(c,s.len() as usize)),
        _=>s,
    }
}
impl Tape {
    spec fn trace(&self) -> Seq<MachInst> { self.ins@.take(self.n as int) }

    fn new() -> (b:Self) ensures b.n==0, !b.bad, {
        Tape{ins:[Ud2;512],n:0,bad:false}
    }
    fn pos(&self) -> (n:usize) ensures n<=512, !self.bad && self.n<=512 ==> n==self.trace().len(), {
        if self.n>512 {512} else {self.n}
    }
    fn put(&mut self,xs:&[MachInst])
        ensures old(self).bad ==> final(self).bad,
            !final(self).bad ==> old(self).n<=512 && final(self).n==old(self).n+xs.len() && final(self).n<=512 &&
                final(self).ins@.take(final(self).n as int) == old(self).ins@.take(old(self).n as int)+xs@,
    {
        let p=self.n;
        if p>512 || xs.len()>512-p { self.bad=true; return; }
        let mut k=0usize;
        while k<xs.len()
            invariant k<=xs.len(), p==old(self).n, p+xs.len()<=512, self.n==p,
                self.bad==old(self).bad,
                forall|j:int| 0<=j<p ==> #[trigger] self.ins@[j]==old(self).ins@[j],
                forall|j:int| 0<=j<k ==> #[trigger] self.ins@[p+j]==xs@[j],
            decreases xs.len()-k,
        {
            self.ins[p+k]=xs[k];k+=1;
        }
        self.n=p+k;
        assert forall |h:int| 0<=h<self.n implies #[trigger] self.ins@[h]==
            (old(self).ins@.take(p as int)+xs@)[h] by {
            if h>=p {assert(self.ins@[p+(h-p)]==xs@[h-p]);}
        }
        assert(self.ins@.take(self.n as int) =~= old(self).ins@.take(p as int)+xs@);
    }
    fn add1(&mut self,x0:MachInst)
        ensures !final(self).bad ==> (!old(self).bad && old(self).n<=512 && final(self).n<=512
            && final(self).trace()==old(self).trace()+seq![x0]),
    { self.put(&[x0]); }
    fn add2(&mut self,x0:MachInst,x1:MachInst)
        ensures !final(self).bad ==> (!old(self).bad && old(self).n<=512 && final(self).n<=512
            && final(self).trace()==old(self).trace()+seq![x0,x1]),
    { self.put(&[x0,x1]); }
    fn add3(&mut self,x0:MachInst,x1:MachInst,x2:MachInst)
        ensures !final(self).bad ==> (!old(self).bad && old(self).n<=512 && final(self).n<=512
            && final(self).trace()==old(self).trace()+seq![x0,x1,x2]),
    { self.put(&[x0,x1,x2]); }
    fn add4(&mut self,x0:MachInst,x1:MachInst,x2:MachInst,x3:MachInst)
        ensures !final(self).bad ==> (!old(self).bad && old(self).n<=512 && final(self).n<=512
            && final(self).trace()==old(self).trace()+seq![x0,x1,x2,x3]),
    { self.put(&[x0,x1,x2,x3]); }
    fn add5(&mut self,x0:MachInst,x1:MachInst,x2:MachInst,x3:MachInst,x4:MachInst)
        ensures !final(self).bad ==> (!old(self).bad && old(self).n<=512 && final(self).n<=512
            && final(self).trace()==old(self).trace()+seq![x0,x1,x2,x3,x4]),
    { self.put(&[x0,x1,x2,x3,x4]); }
    fn add6(&mut self,x0:MachInst,x1:MachInst,x2:MachInst,x3:MachInst,x4:MachInst,x5:MachInst)
        ensures !final(self).bad ==> (!old(self).bad && old(self).n<=512 && final(self).n<=512
            && final(self).trace()==old(self).trace()+seq![x0,x1,x2,x3,x4,x5]),
    { self.put(&[x0,x1,x2,x3,x4,x5]); }
    fn add7(&mut self,x0:MachInst,x1:MachInst,x2:MachInst,x3:MachInst,x4:MachInst,x5:MachInst,x6:MachInst)
        ensures !final(self).bad ==> (!old(self).bad && old(self).n<=512 && final(self).n<=512
            && final(self).trace()==old(self).trace()+seq![x0,x1,x2,x3,x4,x5,x6]),
    { self.put(&[x0,x1,x2,x3,x4,x5,x6]); }
    fn jump(&mut self,c:Cond) -> (at:usize)
        ensures !final(self).bad ==> (!old(self).bad && old(self).n<=512 && final(self).n<=512
            && at==old(self).trace().len() && final(self).trace()==old(self).trace().push(Near(c,0))),
    {
        let at=self.pos();
        self.put(&[Near(c,0)]);
        assert(old(self).trace()+seq![Near(c,0)] =~= old(self).trace().push(Near(c,0)));
        at
    }
    fn bind(&mut self,at:usize)
        ensures !final(self).bad ==> (!old(self).bad && old(self).n<=512 && final(self).n<=512
            && final(self).trace()==patch(old(self).trace(),at)),
    {
        if at>=self.n || self.n>512 {self.bad=true; return;}
        match self.ins[at] {
            Near(c,_)=>{ self.ins[at]=Near(c,self.n); }
            _=>{self.bad=true;}
        }
        if !self.bad {
            assert(self.trace() =~= patch(old(self).trace(),at));
        }
    }
    fn finish(&self) -> (out:Option<Chunk>)
        ensures out.is_some() ==> !self.bad && self.n<=512 && out.unwrap().image(self.trace()),
    {
        if self.bad || self.n>512 {return None;}
        assemble(vstd::slice::slice_subrange(self.ins.as_slice(),0,self.n))
    }
}

#[verifier::opaque]
spec fn t_prologue(tape:Seq<MachInst>) -> Seq<MachInst> {
    tape+seq![Imm(Sub,SP,80), Stack(true,BX,0), Stack(true,BP,8),
        Stack(true,SI,16), Stack(true,DI,24), Stack(true,I,32), Stack(true,N,40),
        Stack(true,V,48), Stack(true,PAGE,56), Stack(true,C,64), Stack(true,D,72),
        Mem(false,PAGE,C,SCALAR_OFFSET), Rr(Xor,I,I)]
}
fn prologue(b:&mut Tape)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_prologue(old(b).trace())),
{
    reveal(t_prologue);
    b.put(&[Imm(Sub,SP,80), Stack(true,BX,0), Stack(true,BP,8),
        Stack(true,SI,16), Stack(true,DI,24), Stack(true,I,32), Stack(true,N,40),
        Stack(true,V,48), Stack(true,PAGE,56), Stack(true,C,64), Stack(true,D,72),
        Mem(false,PAGE,C,SCALAR_OFFSET), Rr(Xor,I,I)]);
}
spec fn sreg(load:bool,d:u8,r:u8) -> MachInst {
    Mem(!load,d,PAGE,(16+8*r) as u32)
}
fn reg(load:bool,d:u8,r:u8) -> (v:MachInst)
    ensures v==Mem(!load,d,PAGE,(16+8*r) as u32),
{ Mem(!load,d,PAGE,REG_OFFSET+8*(r as u32)) }
#[verifier::opaque]
spec fn t_epilogue(tape:Seq<MachInst>,export:Option<u8>) -> Seq<MachInst> {
    let tape=if let Some(r)=export { tape+seq![sreg(true,A,r),Mem(true,A,PAGE,0)] } else { tape };
    tape+seq![Stack(false,D,72),Stack(false,C,64),Stack(false,PAGE,56),Stack(false,V,48),
        Stack(false,N,40),Stack(false,I,32),Stack(false,DI,24),Stack(false,SI,16),
        Stack(false,BP,8),Stack(false,BX,0),Imm(Add,SP,80),Ud2]
}
fn epilogue(b:&mut Tape,export:Option<u8>)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_epilogue(old(b).trace(),export)),
{
    reveal(t_epilogue);
    if let Some(r)=export {
        b.add2(reg(true,A,r),Mem(true,A,PAGE,0));
    }
    b.put(&[Stack(false,D,72),Stack(false,C,64),Stack(false,PAGE,56),Stack(false,V,48),
        Stack(false,N,40),Stack(false,I,32),Stack(false,DI,24),Stack(false,SI,16),
        Stack(false,BP,8),Stack(false,BX,0),Imm(Add,SP,80),Ud2]);
}
#[verifier::opaque]
spec fn t_ptr(tape:Seq<MachInst>,to:u8,r:u8) -> Seq<MachInst> {
    tape+seq![Mem(false,to,C,(8*r) as u32)]
}
fn ptr(b:&mut Tape,to:u8,r:u8)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_ptr(old(b).trace(),to,r)),
{
    reveal(t_ptr); b.add1(Mem(false,to,C,8*(r as u32))); }

// The last instruction of each clamp restores the context after using CL.
// Keep the semantics of the *selected* condition and move in the proof.
pub open spec fn cc_result(op:MachInst,x:u64,y:u64) -> bool {
    match op { SetB=>x<y, SetL=>(x as i64)<(y as i64), SetE=>x==y, _=>false }
}
pub open spec fn cmov_result(op:MachInst,nonzero:bool,x:u64,y:u64) -> u64 {
    match op {Cmov(ne,_,_)=>if ne==nonzero {y} else {x}, _=>x}
}
pub open spec fn effective(active:u64,cap:u64) -> u64 { if active<cap {active} else {cap} }
pub open spec fn clamp_result(t:Seq<MachInst>,active:u64,cap:u64) -> u64 {
    cmov_result(t[6],cc_result(t[4],cap,active),active,cap)
}
spec fn clamp_template(to:u8,r:u8) -> Seq<MachInst> {
    seq![Mem(false,to,PAGE,(272+8*r) as u32),Mem(false,D,C,(136+8*r) as u32),
        ClearC,Rr(Cmp,D,to),SetB,Imm(Cmp,C,0),Cmov(true,to,D),Stack(false,C,64)]
}
fn clamp_code(to:u8,r:u8) -> (t:[MachInst;8])
    ensures
        t@==clamp_template(to,r),
        t@[1]==Mem(false,D,C,(136+8*r) as u32),
        t@[2]==ClearC, t@[3]==Rr(Cmp,D,to), t@[4]==SetB, t@[5]==Imm(Cmp,C,0),
        t@[6]==Cmov(true,to,D), t@[7]==Stack(false,C,64),
        forall|x:u64,y:u64| #[trigger] clamp_result(t@,x,y)==effective(x,y),
{
    [Mem(false,to,PAGE,ACTIVE_OFFSET+8*(r as u32)),Mem(false,D,C,LENGTH_OFFSET+8*(r as u32)),
        ClearC,Rr(Cmp,D,to),SetB,Imm(Cmp,C,0),Cmov(true,to,D),Stack(false,C,64)]
}
#[verifier::opaque]
spec fn t_bound(tape:Seq<MachInst>,to:u8,r:u8) -> Seq<MachInst> {
    let block=clamp_template(to,r);
    tape+block
}
fn bound(b:&mut Tape,to:u8,r:u8)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_bound(old(b).trace(),to,r)),
{
    reveal(t_bound);
    let block=clamp_code(to,r);
    b.put(&block);
}
#[verifier::opaque]
spec fn t_min_into(tape:Seq<MachInst>,d:u8,s:u8) -> Seq<MachInst> {
    tape+seq![ClearC,Rr(Cmp,s,d),SetB,Imm(Cmp,C,0),Cmov(true,d,s)]
}
fn min_into(b:&mut Tape,d:u8,s:u8)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_min_into(old(b).trace(),d,s)),
{
    reveal(t_min_into);
    b.add5(ClearC,Rr(Cmp,s,d),SetB,Imm(Cmp,C,0),Cmov(true,d,s));
}
fn begin(b:&mut Tape) -> (mark:usize)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && mark==old(b).trace().len()+1
        && final(b).trace()==(old(b).trace()+seq![Rr(Cmp,I,N)]).push(Near(AboveEq,0))),
{
    b.add1(Rr(Cmp,I,N));
    b.jump(AboveEq)
}
#[verifier::opaque]
spec fn t_end(tape:Seq<MachInst>,mark:usize) -> Seq<MachInst> {
    let tape=tape+seq![Imm(Add,I,1),Near(Always,if mark>0 {(mark-1) as usize} else {0usize})];
    patch(tape,mark)
}
fn end(b:&mut Tape,mark:usize)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_end(old(b).trace(),mark)),
{
    reveal(t_end);
    b.add2(Imm(Add,I,1),Near(Always,if mark>0 {mark-1} else {0}));
    b.bind(mark);
}
#[verifier::opaque]
spec fn t_padded(tape:Seq<MachInst>,d:u8,base:u8,n:u8,pad:i64) -> Seq<MachInst> {
    let p=(tape.len() as usize);
    tape+seq![Lit(d,pad),Rr(Cmp,I,n),Short(AboveEq,(p+4) as usize),At(false,d,base,I)]
}
fn padded(b:&mut Tape,d:u8,base:u8,n:u8,pad:i64)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_padded(old(b).trace(),d,base,n,pad)),
{
    reveal(t_padded);
    let p=b.pos();
    b.add4(Lit(d,pad),Rr(Cmp,I,n),Short(AboveEq,p+4),At(false,d,base,I));
}
#[verifier::opaque]
spec fn t_reduce_code(tape:Seq<MachInst>,kind:RedOp,d:u8,s:u8) -> Seq<MachInst> {
    let tape=match kind {
        RedOp::Add=>tape+seq![Rr(Add,d,s)],
        RedOp::Mul=>tape+seq![Mul(d,s)],
        RedOp::Xor=>tape+seq![Rr(Xor,d,s)],
        RedOp::Or=>tape+seq![Rr(Or,d,s)],
        RedOp::And=>tape+seq![Rr(And,d,s)],
        RedOp::MinS=>tape+seq![ClearC,Rr(Cmp,s,d),SetL,Imm(Cmp,C,0),Cmov(true,d,s)],
        RedOp::MaxS=>tape+seq![ClearC,Rr(Cmp,d,s),SetL,Imm(Cmp,C,0),Cmov(true,d,s)],
    };
    tape
}
fn reduce_code(b:&mut Tape,kind:RedOp,d:u8,s:u8)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_reduce_code(old(b).trace(),kind,d,s)),
{
    reveal(t_reduce_code);
    match kind {
        RedOp::Add=>b.add1(Rr(Add,d,s)),
        RedOp::Mul=>b.add1(Mul(d,s)),
        RedOp::Xor=>b.add1(Rr(Xor,d,s)),
        RedOp::Or=>b.add1(Rr(Or,d,s)),
        RedOp::And=>b.add1(Rr(And,d,s)),
        RedOp::MinS=>b.add5(ClearC,Rr(Cmp,s,d),SetL,Imm(Cmp,C,0),Cmov(true,d,s)),
        RedOp::MaxS=>b.add5(ClearC,Rr(Cmp,d,s),SetL,Imm(Cmp,C,0),Cmov(true,d,s)),
    }
}

// Mask lowering. SETcc writes one byte of a fully cleared register. The proof
// uses the condition byte from the real ISA encoder, including for M19.
pub open spec fn flag_byte(code:u8,k:i64,n:u64) -> bool {
    if code==0x92 { (k as u64)<n } else if code==0x9c { k<(n as i64) } else { false }
}
pub proof fn unsigned_hit(k:i64,n:u64)
    requires n<=4096,
    ensures ((k as u64)<n) == (0<=k<n),
{
    assert(n<=4096u64 ==> (((k as u64)<n) == (0i64<=k && k<(n as i64)))) by(bit_vector);
    assert((n as i64) as int==n as int);
}
fn mask_condition() -> (op:MachInst)
    ensures op==SetB, encoding(op,0).data@[0]==0x40,
        forall|k:i64,n:u64| n<=4096 ==> #[trigger] flag_byte(encoding(op,0).data@[2],k,n)==(0<=k<n),
{
    let op=SetB;
    proof {
        reveal(encoding);
        assert forall|k:i64,n:u64| n<=4096 implies
            #[trigger] flag_byte(encoding(op,0).data@[2],k,n)==(0<=k<n) by { unsigned_hit(k,n); }
    }
    op
}
#[verifier::opaque]
spec fn t_masked_index(tape:Seq<MachInst>,save:bool) -> Seq<MachInst> {
    let tape=tape+seq![At(false,A,X,I),ClearC,Rr(Cmp,A,LIMIT),SetB,Imm(Sub,C,1)];
    let tape=if save { tape+seq![Rr(Mov,BX,C)] } else { tape };
    tape+seq![Imm(Xor,C,-1i8),Rr(And,A,C)]
}
fn masked_index(b:&mut Tape,save:bool)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_masked_index(old(b).trace(),save)),
{
    reveal(t_masked_index);
    b.add5(At(false,A,X,I),ClearC,Rr(Cmp,A,LIMIT),mask_condition(),Imm(Sub,C,1));
    if save {b.add1(Rr(Mov,BX,C));}
    b.add2(Imm(Xor,C,-1),Rr(And,A,C));
}
#[verifier::opaque]
spec fn t_fill_tail(tape:Seq<MachInst>,v:i32) -> Seq<MachInst> {
    let tape=tape+seq![Rr(Mov,N,DI)];
    let mark=(tape.len()+1) as usize;
    let tape=(tape+seq![Rr(Cmp,I,N)]).push(Near(AboveEq,0));
    let tape=tape+seq![Put32(Y,I,v)];
    t_end(tape,mark)
}
fn fill_tail(b:&mut Tape,v:i32)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_fill_tail(old(b).trace(),v)),
{
    reveal(t_fill_tail);
    b.add1(Rr(Mov,N,DI));
    let mark=begin(b);
    b.add1(Put32(Y,I,v));
    end(b,mark);
}
spec fn guarded_window(p:usize) -> Seq<MachInst> {
    seq![At(false,A,X,I),Rr(Cmp,A,LIMIT),Short(AboveEq,(p+5) as usize),
            At(false,A,TABLE,A),Short(Always,(p+6) as usize),Lit(A,0)]
}
spec fn gather_load() -> Seq<MachInst> {
    seq![At(false,A,TABLE,A),Rr(And,A,C)]
}
spec fn fetch_write() -> Seq<MachInst> {
    seq![Rr(And,D,C),At(false,BP,TABLE,A),Rr(Add,D,BP),
            At(true,D,TABLE,A),Rr(Or,BP,BX)]
}
spec fn fetch_prev(j:usize) -> Seq<MachInst> {
    seq![Rr(Cmp,I,DI),Short(AboveEq,(j+3) as usize),At(true,BP,Y,I)]
}
spec fn combine_write() -> Seq<MachInst> {
    seq![Imm(Cmp,BX,0),Cmov(true,D,BP),At(true,D,TABLE,A)]
}
#[verifier::opaque]
spec fn t_gather(tape:Seq<MachInst>,d:u8,t:u8,x:u8,guarded:bool) -> Seq<MachInst> {
    let tape=t_ptr(tape,X,x);
    let tape=t_ptr(tape,Y,d);
    let tape=t_ptr(tape,TABLE,t);
    let tape=t_bound(tape,LIMIT,t);
    let tape=t_bound(tape,N,x);
    let tape=t_bound(tape,DI,d);
    let tape=t_min_into(tape,N,DI);
    let tape=tape+seq![Imm(Cmp,LIMIT,0)];
    let empty=(tape.len()) as usize;
    let tape=tape.push(Near(Eq,0));
    let mark=(tape.len()+1) as usize;
    let tape=(tape+seq![Rr(Cmp,I,N)]).push(Near(AboveEq,0));
    let tape=if guarded { let p=(tape.len() as usize);
        tape+guarded_window(p) } else { let tape=t_masked_index(tape,false);
        tape+gather_load() };
    let tape=tape+seq![At(true,A,Y,I)];
    let tape=t_end(tape,mark);
    let tape=patch(tape,empty);
    t_fill_tail(tape,0)
}
fn gather(b:&mut Tape,d:u8,t:u8,x:u8,guarded:bool)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_gather(old(b).trace(),d,t,x,guarded)),
{
    reveal(t_gather);
    ptr(b,X,x);ptr(b,Y,d);ptr(b,TABLE,t);
    bound(b,LIMIT,t);bound(b,N,x);bound(b,DI,d);
    min_into(b,N,DI);
    b.add1(Imm(Cmp,LIMIT,0));
    let empty=b.jump(Eq);
    let mark=begin(b);
    if guarded {
        // Two-sided control. JAE skips the read, materializing zero instead.
        let p=b.pos();
        b.add6(At(false,A,X,I),Rr(Cmp,A,LIMIT),Short(AboveEq,p+5),
            At(false,A,TABLE,A),Short(Always,p+6),Lit(A,0));
    } else {
        masked_index(b,false);
        b.add2(At(false,A,TABLE,A),Rr(And,A,C));
    }
    b.add1(At(true,A,Y,I));
    end(b,mark);
    b.bind(empty);
    fill_tail(b,0);
}

// Fetch may have a previous-value array shorter than the index column.
// Finish the entire indexed RMW before the optional sequential store.
#[verifier::opaque]
spec fn t_scatter(tape:Seq<MachInst>,d:u8,x:u8,v:u8,op:RedOp,prev:Option<u8>,overwrite:bool) -> Seq<MachInst> {
    let tape=t_ptr(tape,X,x);
    let tape=t_ptr(tape,TABLE,d);
    let tape=t_ptr(tape,V,v);
    let tape=t_bound(tape,N,x);
    let tape=t_bound(tape,LIMIT,d);
    let tape=t_bound(tape,SI,v);
    let tape=if let Some(p)=prev { let tape=t_ptr(tape,Y,p);
        t_bound(tape,DI,p) } else { tape };
    let tape=tape+seq![Imm(Cmp,LIMIT,0)];
    let empty=(tape.len()) as usize;
    let tape=tape.push(Near(Eq,0));
    let mark=(tape.len()+1) as usize;
    let tape=(tape+seq![Rr(Cmp,I,N)]).push(Near(AboveEq,0));
    let tape=t_padded(tape,D,V,SI,block_ir_v1::spec_red_identity(op));
    let tape=t_masked_index(tape,true);
    let tape=if prev.is_some() { let tape=tape+fetch_write();
        let j=(tape.len() as usize);
        tape+fetch_prev(j) } else { let tape=tape+seq![At(false,BP,TABLE,A)];
        let tape=if !overwrite { t_reduce_code(tape,op,D,BP) } else { tape };
        tape+combine_write() };
    let tape=t_end(tape,mark);
    let tape=patch(tape,empty);
    if prev.is_some() { t_fill_tail(tape,-1i32) } else { tape }
}
fn scatter(b:&mut Tape,d:u8,x:u8,v:u8,op:RedOp,prev:Option<u8>,overwrite:bool)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_scatter(old(b).trace(),d,x,v,op,prev,overwrite)),
{
    reveal(t_scatter);
    ptr(b,X,x);ptr(b,TABLE,d);ptr(b,V,v);
    bound(b,N,x);bound(b,LIMIT,d);bound(b,SI,v);
    if let Some(p)=prev {ptr(b,Y,p);bound(b,DI,p);}
    b.add1(Imm(Cmp,LIMIT,0));
    let empty=b.jump(Eq);
    let mark=begin(b);
    padded(b,D,V,SI,red_identity(op));
    masked_index(b,true);
    if prev.is_some() {
        b.add5(Rr(And,D,C),At(false,BP,TABLE,A),Rr(Add,D,BP),
            At(true,D,TABLE,A),Rr(Or,BP,BX));
        let j=b.pos();
        b.add3(Rr(Cmp,I,DI),Short(AboveEq,j+3),At(true,BP,Y,I));
    } else {
        b.add1(At(false,BP,TABLE,A));
        if !overwrite {reduce_code(b,op,D,BP);}
        // BX holds the inverse mask even when signed min/max use CL.
        b.add3(Imm(Cmp,BX,0),Cmov(true,D,BP),At(true,D,TABLE,A));
    }
    end(b,mark);
    b.bind(empty);
    if prev.is_some() {fill_tail(b,-1);}
}

pub open spec fn taken(c:Cond,x:u64,y:u64) -> bool {
    match c {
        Eq=>x==y, Ne=>x!=y, Below=>x<y, AboveEq=>x>=y, Always=>true,
        Less=>(x as i64)<(y as i64), Ge=>(x as i64)>=(y as i64),
        Greater=>(x as i64)>(y as i64), Le=>(x as i64)<=(y as i64),
    }
}
spec fn compact_writes(body:Seq<MachInst>,p:usize,flag:u64,count:u64,capacity:u64) -> bool {
    let pass=match body[2] {Short(c,t)=>t==p+5 || !taken(c,flag,0),_=>true};
    let room=match body[4] {Short(c,t)=>t==p+5 || !taken(c,count,capacity),_=>true};
    pass && room && body[6]==At(true,A,Y,D)
}
spec fn compact_template(p:usize) -> Seq<MachInst> {
    seq![At(false,A,V,I),Imm(Cmp,A,0),Short(Eq,(p+8) as usize),Rr(Cmp,D,LIMIT),Short(AboveEq,(p+8) as usize),
        At(false,A,X,I),At(true,A,Y,D),Imm(Add,D,1)]
}
fn compact_body(p:usize) -> (body:[MachInst;8])
    requires p<=512,
    ensures body@==compact_template(p),body@[0]==At(false,A,V,I), body@[1]==Imm(Cmp,A,0),
        body@[2]==Short(Eq,(p+8) as usize),body@[3]==Rr(Cmp,D,LIMIT),
        body@[4]==Short(AboveEq,(p+8) as usize),body@[5]==At(false,A,X,I),
        body@[6]==At(true,A,Y,D),body@[7]==Imm(Add,D,1),
        forall|f:u64,n:u64,c:u64| #[trigger] compact_writes(body@,p,f,n,c)==(f!=0 && n<c),
{
    [At(false,A,V,I),Imm(Cmp,A,0),Short(Eq,p+8),Rr(Cmp,D,LIMIT),Short(AboveEq,p+8),
        At(false,A,X,I),At(true,A,Y,D),Imm(Add,D,1)]
}
#[verifier::opaque]
spec fn t_compact(tape:Seq<MachInst>,d:u8,x:u8,pred:u8,r:u8) -> Seq<MachInst> {
    let tape=t_ptr(tape,X,x);
    let tape=t_ptr(tape,Y,d);
    let tape=t_ptr(tape,V,pred);
    let tape=t_bound(tape,LIMIT,d);
    let tape=t_bound(tape,N,x);
    let tape=t_bound(tape,SI,pred);
    let tape=t_min_into(tape,N,SI);
    let tape=tape+seq![Rr(Xor,D,D)];
    let mark=(tape.len()+1) as usize;
    let tape=(tape+seq![Rr(Cmp,I,N)]).push(Near(AboveEq,0));
    let body=compact_template((tape.len() as usize));
    let tape=tape+body;
    let tape=t_end(tape,mark);
    tape+seq![sreg(false,D,r),Mem(true,D,PAGE,(272+8*d) as u32)]
}
fn compact(b:&mut Tape,d:u8,x:u8,pred:u8,r:u8)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_compact(old(b).trace(),d,x,pred,r)),
{
    reveal(t_compact);
    ptr(b,X,x);ptr(b,Y,d);ptr(b,V,pred);
    bound(b,LIMIT,d);bound(b,N,x);bound(b,SI,pred);
    min_into(b,N,SI);
    b.add1(Rr(Xor,D,D));
    let mark=begin(b);
    let body=compact_body(b.pos());
    b.put(&body);
    end(b,mark);
    b.add2(reg(false,D,r),Mem(true,D,PAGE,ACTIVE_OFFSET+8*(d as u32)));
}
#[verifier::opaque]
spec fn t_reduce(tape:Seq<MachInst>,r:u8,x:u8,op:RedOp) -> Seq<MachInst> {
    let tape=t_ptr(tape,X,x);
    let tape=t_bound(tape,N,x);
    let tape=tape+seq![Lit(D,block_ir_v1::spec_red_identity(op))];
    let mark=(tape.len()+1) as usize;
    let tape=(tape+seq![Rr(Cmp,I,N)]).push(Near(AboveEq,0));
    let tape=tape+seq![At(false,A,X,I)];
    let tape=t_reduce_code(tape,op,D,A);
    let tape=t_end(tape,mark);
    tape+seq![sreg(false,D,r)]
}
fn reduce(b:&mut Tape,r:u8,x:u8,op:RedOp)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_reduce(old(b).trace(),r,x,op)),
{
    reveal(t_reduce);
    ptr(b,X,x);bound(b,N,x);
    b.add1(Lit(D,red_identity(op)));
    let mark=begin(b);
    b.add1(At(false,A,X,I));
    reduce_code(b,op,D,A);
    end(b,mark);
    b.add1(reg(false,D,r));
}
#[verifier::opaque]
spec fn t_scan(tape:Seq<MachInst>,d:u8,x:u8,op:RedOp,inclusive:bool,reverse:bool,reset:bool) -> Seq<MachInst> {
    let tape=t_ptr(tape,X,x);
    let tape=t_ptr(tape,Y,d);
    let tape=t_bound(tape,N,d);
    let tape=t_bound(tape,BX,x);
    let identity=block_ir_v1::spec_red_identity(op);
    let tape=tape+seq![Lit(D,identity)];
    let tape=if reverse { tape+seq![Rr(Mov,I,N)] } else { tape };
    let p=(tape.len() as usize);
    let tape=if reverse { tape+seq![Imm(Cmp,I,0)] } else { tape+seq![Rr(Cmp,I,N)] };
    let exit=(tape.len()) as usize;
    let tape=tape.push(Near(Eq,0));
    let tape=if reverse { tape+seq![Imm(Sub,I,1)] } else { tape };
    let tape=t_padded(tape,A,X,BX,identity);
    let tape=if reset { let q=(tape.len() as usize);
        tape+seq![Rr(Cmp,I,BX),Short(Below,(q+3) as usize),Lit(D,identity)] } else { tape };
    let tape=if !inclusive { tape+seq![At(true,D,Y,I)] } else { tape };
    let tape=t_reduce_code(tape,op,D,A);
    let tape=if inclusive { tape+seq![At(true,D,Y,I)] } else { tape };
    let tape=if !reverse { tape+seq![Imm(Add,I,1)] } else { tape };
    let tape=tape+seq![Near(Always,p)];
    patch(tape,exit)
}
fn scan(b:&mut Tape,d:u8,x:u8,op:RedOp,inclusive:bool,reverse:bool,reset:bool)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_scan(old(b).trace(),d,x,op,inclusive,reverse,reset)),
{
    reveal(t_scan);
    ptr(b,X,x);ptr(b,Y,d);
    bound(b,N,d);bound(b,BX,x);
    let identity=red_identity(op);
    b.add1(Lit(D,identity));
    if reverse {b.add1(Rr(Mov,I,N));}
    let p=b.pos();
    if reverse {b.add1(Imm(Cmp,I,0));} else {b.add1(Rr(Cmp,I,N));}
    let exit=b.jump(Eq);
    if reverse {b.add1(Imm(Sub,I,1));}
    padded(b,A,X,BX,identity);
    if reset {
        let q=b.pos();
        b.add3(Rr(Cmp,I,BX),Short(Below,q+3),Lit(D,identity));
    }
    if !inclusive {b.add1(At(true,D,Y,I));}
    reduce_code(b,op,D,A);
    if inclusive {b.add1(At(true,D,Y,I));}
    if !reverse {b.add1(Imm(Add,I,1));}
    b.add1(Near(Always,p));
    b.bind(exit);
}


// A,D -> A. The low two 32-bit limbs are zero extended and both high
// limbs sign extended. This is the decomposition in the locked V1 lemma.
#[verifier::opaque]
spec fn t_wide(tape:Seq<MachInst>) -> Seq<MachInst> {
    tape+seq![Rr(Mov,BP,A),Bits(Shift::Left,BP,32),Bits(Shift::Right,BP,32),
        Rr(Mov,DI,D),Bits(Shift::Left,DI,32),Bits(Shift::Right,DI,32),
        Bits(Shift::Signed,A,32),Bits(Shift::Signed,D,32),
        Rr(Mov,TABLE,D),Mul(TABLE,A),Bits(Shift::Left,TABLE,48),
        Rr(Mov,LIMIT,DI),Mul(LIMIT,BP),Bits(Shift::Right,LIMIT,16),
        Rr(Add,TABLE,LIMIT),Mul(BP,D),Mul(A,DI),Rr(Add,BP,A),
        Bits(Shift::Left,BP,16),Rr(Mov,A,BP),Rr(Add,A,TABLE)]
}
fn wide(b:&mut Tape)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_wide(old(b).trace())),
{
    reveal(t_wide);
    b.put(&[Rr(Mov,BP,A),Bits(Shift::Left,BP,32),Bits(Shift::Right,BP,32),
        Rr(Mov,DI,D),Bits(Shift::Left,DI,32),Bits(Shift::Right,DI,32),
        Bits(Shift::Signed,A,32),Bits(Shift::Signed,D,32),
        Rr(Mov,TABLE,D),Mul(TABLE,A),Bits(Shift::Left,TABLE,48),
        Rr(Mov,LIMIT,DI),Mul(LIMIT,BP),Bits(Shift::Right,LIMIT,16),
        Rr(Add,TABLE,LIMIT),Mul(BP,D),Mul(A,DI),Rr(Add,BP,A),
        Bits(Shift::Left,BP,16),Rr(Mov,A,BP),Rr(Add,A,TABLE)]);
}
#[verifier::opaque]
spec fn t_negate(tape:Seq<MachInst>,d:u8) -> Seq<MachInst> {
    tape+seq![Imm(Xor,d,-1i8),Imm(Add,d,1)]
}
fn negate(b:&mut Tape,d:u8)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_negate(old(b).trace(),d)),
{
    reveal(t_negate);b.add2(Imm(Xor,d,-1),Imm(Add,d,1));}
#[verifier::opaque]
spec fn t_absolute(tape:Seq<MachInst>,d:u8) -> Seq<MachInst> {
    let p=(tape.len() as usize);
    let tape=tape+seq![Imm(Cmp,d,0),Short(Ge,(p+4) as usize)];
    t_negate(tape,d)
}
fn absolute(b:&mut Tape,d:u8)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_absolute(old(b).trace(),d)),
{
    reveal(t_absolute);
    let p=b.pos();
    b.add2(Imm(Cmp,d,0),Short(Ge,p+4));
    negate(b,d);
}
// Restoring division. At bit j the numerator prefix is at most 2^j-1,
// so the unsigned shifted remainder fits even for a divisor above 2^63.
#[verifier::opaque]
spec fn t_division(tape:Seq<MachInst>,signed:bool,rem:bool) -> Seq<MachInst> {
    let tape=if signed { let tape=tape+seq![Rr(Mov,LIMIT,A)];
        let tape=if !rem { tape+seq![Rr(Xor,LIMIT,D)] } else { tape };
        let tape=t_absolute(tape,A);
        t_absolute(tape,D) } else { tape };
    let tape=tape+seq![Imm(Cmp,D,0)];
    let zero=(tape.len()) as usize;
    let tape=tape.push(Near(Eq,0));
    let tape=tape+seq![Rr(Xor,TABLE,TABLE),Lit(DI,64)];
    let p=(tape.len() as usize);
    let tape=tape+seq![Rr(Mov,BP,A),Bits(Shift::Right,BP,63),Bits(Shift::Left,A,1),
        Bits(Shift::Left,TABLE,1),Rr(Or,TABLE,BP),Rr(Cmp,TABLE,D),
        Short(Below,(p+9) as usize),Rr(Sub,TABLE,D),Imm(Or,A,1),Imm(Sub,DI,1),Short(Ne,p)];
    let tape=if rem { tape+seq![Rr(Mov,A,TABLE)] } else { tape };
    let tape=if signed { let q=(tape.len() as usize);
        let tape=tape+seq![Imm(Cmp,LIMIT,0),Short(Ge,(q+4) as usize)];
        t_negate(tape,A) } else { tape };
    let skip=(tape.len()) as usize;
    let tape=tape.push(Near(Always,0));
    let tape=patch(tape,zero);
    let tape=tape+seq![Rr(Xor,A,A)];
    patch(tape,skip)
}
fn division(b:&mut Tape,signed:bool,rem:bool)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_division(old(b).trace(),signed,rem)),
{
    reveal(t_division);
    if signed {
        b.add1(Rr(Mov,LIMIT,A));
        if !rem {b.add1(Rr(Xor,LIMIT,D));}
        absolute(b,A);absolute(b,D);
    }
    b.add1(Imm(Cmp,D,0));
    let zero=b.jump(Eq);
    b.add2(Rr(Xor,TABLE,TABLE),Lit(DI,64));
    let p=b.pos();
    b.put(&[Rr(Mov,BP,A),Bits(Shift::Right,BP,63),Bits(Shift::Left,A,1),
        Bits(Shift::Left,TABLE,1),Rr(Or,TABLE,BP),Rr(Cmp,TABLE,D),
        Short(Below,p+9),Rr(Sub,TABLE,D),Imm(Or,A,1),Imm(Sub,DI,1),Short(Ne,p)]);
    if rem {b.add1(Rr(Mov,A,TABLE));}
    if signed {
        let q=b.pos();
        b.add2(Imm(Cmp,LIMIT,0),Short(Ge,q+4));
        negate(b,A);
    }
    let skip=b.jump(Always);
    b.bind(zero);
    b.add1(Rr(Xor,A,A));
    b.bind(skip);
}
#[verifier::opaque]
spec fn t_shift_bit(tape:Seq<MachInst>,k:Shift,bit:u8) -> Seq<MachInst> {
    let p=(tape.len() as usize);
    tape+seq![Rr(Mov,C,D),Imm(And,C,bit as i8),Short(Eq,(p+4) as usize),Bits(k,A,bit)]
}
fn shift_bit(b:&mut Tape,k:Shift,bit:u8)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_shift_bit(old(b).trace(),k,bit)),
{
    reveal(t_shift_bit);
    let p=b.pos();
    b.add4(Rr(Mov,C,D),Imm(And,C,bit as i8),Short(Eq,p+4),Bits(k,A,bit));
}
#[verifier::opaque]
spec fn t_shift(tape:Seq<MachInst>,k:Shift,imm:Option<i64>) -> Seq<MachInst> {
    if let Some(s)=imm { tape+seq![Bits(k,A,(s as u8)&63)] } else { let tape=t_shift_bit(tape,k,1);
        let tape=t_shift_bit(tape,k,2);
        let tape=t_shift_bit(tape,k,4);
        let tape=t_shift_bit(tape,k,8);
        let tape=t_shift_bit(tape,k,16);
        t_shift_bit(tape,k,32) }
}
fn shift(b:&mut Tape,k:Shift,imm:Option<i64>)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_shift(old(b).trace(),k,imm)),
{
    reveal(t_shift);
    if let Some(s)=imm {b.add1(Bits(k,A,(s as u8)&63));}
    else {
        // D3 /n is outside the allowlist. Apply just the selected powers.
        shift_bit(b,k,1);
        shift_bit(b,k,2);
        shift_bit(b,k,4);
        shift_bit(b,k,8);
        shift_bit(b,k,16);
        shift_bit(b,k,32);
    }
}
#[verifier::opaque]
spec fn t_binary(tape:Seq<MachInst>,op:BinOpV1,imm:Option<i64>) -> Seq<MachInst> {
    let tape=if let Some(v)=imm { tape+seq![Lit(D,v)] } else { tape };
    let tape=match op {
        BinOpV1::Add=>tape+seq![Rr(Add,A,D)],
        BinOpV1::Sub=>tape+seq![Rr(Sub,A,D)],
        BinOpV1::Mul=>tape+seq![Mul(A,D)],
        BinOpV1::And=>tape+seq![Rr(And,A,D)],
        BinOpV1::Or=>tape+seq![Rr(Or,A,D)],
        BinOpV1::Xor=>tape+seq![Rr(Xor,A,D)],
        BinOpV1::Eq=>tape+seq![ClearC,Rr(Cmp,A,D),SetE,Rr(Mov,A,C)],
        BinOpV1::Ne=>tape+seq![ClearC,Rr(Cmp,A,D),SetE,Imm(Xor,C,1),Rr(Mov,A,C)],
        BinOpV1::LtS=>tape+seq![ClearC,Rr(Cmp,A,D),SetL,Rr(Mov,A,C)],
        BinOpV1::LeS=>tape+seq![ClearC,Rr(Cmp,D,A),SetL,Imm(Xor,C,1),Rr(Mov,A,C)],
        BinOpV1::LtU=>tape+seq![ClearC,Rr(Cmp,A,D),SetB,Rr(Mov,A,C)],
        BinOpV1::MinS=>t_reduce_code(tape,RedOp::MinS,A,D),
        BinOpV1::MaxS=>t_reduce_code(tape,RedOp::MaxS,A,D),
        BinOpV1::Shl=>t_shift(tape,Shift::Left,imm),
        BinOpV1::ShrS=>t_shift(tape,Shift::Signed,imm),
        BinOpV1::ShrU=>t_shift(tape,Shift::Right,imm),
        BinOpV1::DivS=>t_division(tape,true,false),
        BinOpV1::DivU=>t_division(tape,false,false),
        BinOpV1::RemS=>t_division(tape,true,true),
        BinOpV1::RemU=>t_division(tape,false,true),
        BinOpV1::Q16MulWide=>t_wide(tape),
    };
    tape
}
fn binary(b:&mut Tape,op:BinOpV1,imm:Option<i64>)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_binary(old(b).trace(),op,imm)),
{
    reveal(t_binary);
    if let Some(v)=imm { b.add1(Lit(D,v)); }
    match op {
        BinOpV1::Add=>b.add1(Rr(Add,A,D)),
        BinOpV1::Sub=>b.add1(Rr(Sub,A,D)),
        BinOpV1::Mul=>b.add1(Mul(A,D)),
        BinOpV1::And=>b.add1(Rr(And,A,D)),
        BinOpV1::Or=>b.add1(Rr(Or,A,D)),
        BinOpV1::Xor=>b.add1(Rr(Xor,A,D)),
        BinOpV1::Eq=>b.add4(ClearC,Rr(Cmp,A,D),SetE,Rr(Mov,A,C)),
        BinOpV1::Ne=>b.add5(ClearC,Rr(Cmp,A,D),SetE,Imm(Xor,C,1),Rr(Mov,A,C)),
        BinOpV1::LtS=>b.add4(ClearC,Rr(Cmp,A,D),SetL,Rr(Mov,A,C)),
        BinOpV1::LeS=>b.add5(ClearC,Rr(Cmp,D,A),SetL,Imm(Xor,C,1),Rr(Mov,A,C)),
        BinOpV1::LtU=>b.add4(ClearC,Rr(Cmp,A,D),SetB,Rr(Mov,A,C)),
        BinOpV1::MinS=>reduce_code(b,RedOp::MinS,A,D),
        BinOpV1::MaxS=>reduce_code(b,RedOp::MaxS,A,D),
        BinOpV1::Shl=>shift(b,Shift::Left,imm),
        BinOpV1::ShrS=>shift(b,Shift::Signed,imm),
        BinOpV1::ShrU=>shift(b,Shift::Right,imm),
        BinOpV1::DivS=>division(b,true,false),
        BinOpV1::DivU=>division(b,false,false),
        BinOpV1::RemS=>division(b,true,true),
        BinOpV1::RemU=>division(b,false,true),
        BinOpV1::Q16MulWide=>wide(b),
    }
}
#[verifier::opaque]
spec fn t_unary(tape:Seq<MachInst>,op:UnOpV1) -> Seq<MachInst> {
    let tape=match op {
        UnOpV1::Copy=>{ tape },
        UnOpV1::Neg=>t_negate(tape,A),
        UnOpV1::BitNot=>tape+seq![Imm(Xor,A,-1i8)],
        UnOpV1::LogNot=>tape+seq![ClearC,Imm(Cmp,A,0),SetE,Rr(Mov,A,C)],
        UnOpV1::Abs=>t_absolute(tape,A),
        UnOpV1::Popcnt | UnOpV1::BitRev32=>{ let rev=op==UnOpV1::BitRev32;
            let tape=tape+seq![Rr(Xor,D,D),Lit(DI,if rev {32} else {64})];
            let p=(tape.len() as usize);
            let tape=if rev { tape+seq![Bits(Shift::Left,D,1)] } else { tape };
            tape+seq![Rr(Mov,C,A),Imm(And,C,1),Rr(Add,D,C),Bits(Shift::Right,A,1),
                Imm(Sub,DI,1),Short(Ne,p),Rr(Mov,A,D)] },
    };
    tape
}
fn unary(b:&mut Tape,op:UnOpV1)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_unary(old(b).trace(),op)),
{
    reveal(t_unary);
    match op {
        UnOpV1::Copy=>{},
        UnOpV1::Neg=>negate(b,A),
        UnOpV1::BitNot=>b.add1(Imm(Xor,A,-1)),
        UnOpV1::LogNot=>b.add4(ClearC,Imm(Cmp,A,0),SetE,Rr(Mov,A,C)),
        UnOpV1::Abs=>absolute(b,A),
        UnOpV1::Popcnt | UnOpV1::BitRev32=>{
            let rev=matches!(op,UnOpV1::BitRev32);
            b.add2(Rr(Xor,D,D),Lit(DI,if rev {32} else {64}));
            let p=b.pos();
            if rev {b.add1(Bits(Shift::Left,D,1));}
            b.add7(Rr(Mov,C,A),Imm(And,C,1),Rr(Add,D,C),Bits(Shift::Right,A,1),
                Imm(Sub,DI,1),Short(Ne,p),Rr(Mov,A,D));
        }
    }
}
#[verifier::opaque]
spec fn t_rows(tape:Seq<MachInst>,d:u8,x:u8,k:RowOp) -> Seq<MachInst> {
    let tape=match k {
        RowOp::Exclusive(op)=>t_scan(tape,d,x,op,false,false,true),
        _=>{ let tape=t_ptr(tape,Y,d);
            let tape=t_bound(tape,N,d);
            let tape=if let RowOp::Immediate(_,_) = k { let tape=t_ptr(tape,X,x);
                t_bound(tape,BX,x) } else { tape };
            let m=(tape.len()+1) as usize;
            let tape=(tape+seq![Rr(Cmp,I,N)]).push(Near(AboveEq,0));
            let tape=match k {
                RowOp::Const(v)=>tape+seq![Lit(A,v)],
                RowOp::Iota=>tape+seq![Rr(Mov,A,I)],
                RowOp::Immediate(op,v)=>{ let tape=t_padded(tape,A,X,BX,0);
                    t_binary(tape,op,Some(v)) },
                _=>{ tape },
            };
            let tape=tape+seq![At(true,A,Y,I)];
            t_end(tape,m) },
    };
    tape
}
fn rows(b:&mut Tape,d:u8,x:u8,k:RowOp)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_rows(old(b).trace(),d,x,k)),
{
    reveal(t_rows);
    match k {
        RowOp::Exclusive(op)=>scan(b,d,x,op,false,false,true),
        _=>{
            ptr(b,Y,d);bound(b,N,d);
            if let RowOp::Immediate(_,_) = k {ptr(b,X,x);bound(b,BX,x);}
            let m=begin(b);
            match k {
                RowOp::Const(v)=>b.add1(Lit(A,v)),
                RowOp::Iota=>b.add1(Rr(Mov,A,I)),
                RowOp::Immediate(op,v)=>{padded(b,A,X,BX,0);binary(b,op,Some(v));}
                _=>{b.bad=true;}
            }
            b.add1(At(true,A,Y,I));
            end(b,m);
        }
    }
}
#[verifier::opaque]
spec fn t_scalar_access(tape:Seq<MachInst>,region:u8,index:u8,other:u8,load:bool,swap:bool) -> Seq<MachInst> {
    let tape=t_ptr(tape,TABLE,region);
    let tape=t_bound(tape,LIMIT,region);
    let tape=tape+seq![sreg(true,A,index),sreg(true,D,other),Rr(Cmp,A,LIMIT)];
    let skip=(tape.len()) as usize;
    let tape=tape.push(Near(AboveEq,0));
    let tape=if swap { let tape=tape+seq![Rr(Cmp,D,LIMIT)];
        let no_swap=(tape.len()) as usize;
        let tape=tape.push(Near(AboveEq,0));
        let tape=tape+seq![At(false,X,TABLE,A),At(false,Y,TABLE,D),At(true,Y,TABLE,A),At(true,X,TABLE,D)];
        patch(tape,no_swap) } else { if load { tape+seq![At(false,D,TABLE,A)] } else { tape+seq![At(true,D,TABLE,A)] } };
    let tape=patch(tape,skip);
    if load { let p=(tape.len() as usize);
        tape+seq![Short(Below,(p+2) as usize),Rr(Xor,D,D),sreg(false,D,other)] } else { tape }
}
fn scalar_access(b:&mut Tape,region:u8,index:u8,other:u8,load:bool,swap:bool)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_scalar_access(old(b).trace(),region,index,other,load,swap)),
{
    reveal(t_scalar_access);
    ptr(b,TABLE,region);bound(b,LIMIT,region);
    b.add3(reg(true,A,index),reg(true,D,other),Rr(Cmp,A,LIMIT));
    let skip=b.jump(AboveEq);
    if swap {
        b.add1(Rr(Cmp,D,LIMIT));
        let no_swap=b.jump(AboveEq);
        b.add4(At(false,X,TABLE,A),At(false,Y,TABLE,D),At(true,Y,TABLE,A),At(true,X,TABLE,D));
        b.bind(no_swap);
    } else if load {
        b.add1(At(false,D,TABLE,A));
    } else {b.add1(At(true,D,TABLE,A));}
    b.bind(skip);
    if load {
        // MOV preserves the CMP flags. Zero the destination only when OOB.
        let p=b.pos();
        b.add3(Short(Below,p+2),Rr(Xor,D,D),reg(false,D,other));
    }
}
#[verifier::opaque]
spec fn t_select(tape:Seq<MachInst>) -> Seq<MachInst> {
    tape+seq![Imm(Cmp,C,0),Cmov(false,A,D)]
}
fn select(b:&mut Tape)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_select(old(b).trace())),
{
    reveal(t_select);
    b.add2(Imm(Cmp,C,0),Cmov(false,A,D));
}
#[verifier::opaque]
spec fn t_map(tape:Seq<MachInst>,o:OpV1,d:u8) -> Seq<MachInst> {
    let tape=t_ptr(tape,Y,d);
    let tape=t_bound(tape,N,d);
    let tape=match o {
        OpV1::MapUn{src,..}=>{ let tape=t_ptr(tape,X,src);
            t_bound(tape,BX,src) },
        OpV1::MapBin{a,b:z,..}=>{ let tape=t_ptr(tape,X,a);
            let tape=t_bound(tape,BX,a);
            let tape=t_ptr(tape,V,z);
            t_bound(tape,SI,z) },
        OpV1::MapSelect{cond,t,f,..}=>{ let tape=t_ptr(tape,X,t);
            let tape=t_bound(tape,BX,t);
            let tape=t_ptr(tape,V,f);
            let tape=t_bound(tape,SI,f);
            let tape=t_ptr(tape,TABLE,cond);
            t_bound(tape,DI,cond) },
        _=>{ tape },
    };
    let m=(tape.len()+1) as usize;
    let tape=(tape+seq![Rr(Cmp,I,N)]).push(Near(AboveEq,0));
    let tape=match o {
        OpV1::Fill{val_reg,..}=>tape+seq![sreg(true,A,val_reg)],
        OpV1::MapUn{op,..}=>{ let tape=t_padded(tape,A,X,BX,0);
            t_unary(tape,op) },
        OpV1::MapBin{op,..}=>{ let tape=t_padded(tape,A,X,BX,0);
            let tape=t_padded(tape,D,V,SI,0);
            t_binary(tape,op,None) },
        OpV1::MapSelect{..}=>{ let tape=t_padded(tape,A,X,BX,0);
            let tape=t_padded(tape,D,V,SI,0);
            let tape=t_padded(tape,C,TABLE,DI,0);
            t_select(tape) },
        _=>{ tape },
    };
    let tape=tape+seq![At(true,A,Y,I)];
    t_end(tape,m)
}
fn map(b:&mut Tape,o:OpV1,d:u8)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_map(old(b).trace(),o,d)),
{
    reveal(t_map);
    ptr(b,Y,d);bound(b,N,d);
    match o {
        OpV1::MapUn{src,..}=>{ptr(b,X,src);bound(b,BX,src);}
        OpV1::MapBin{a,b:z,..}=>{ptr(b,X,a);bound(b,BX,a);ptr(b,V,z);bound(b,SI,z);}
        OpV1::MapSelect{cond,t,f,..}=>{
            ptr(b,X,t);bound(b,BX,t);ptr(b,V,f);bound(b,SI,f);ptr(b,TABLE,cond);bound(b,DI,cond);
        }
        _=>{}
    }
    let m=begin(b);
    match o {
        OpV1::Fill{val_reg,..}=>b.add1(reg(true,A,val_reg)),
        OpV1::MapUn{op,..}=>{padded(b,A,X,BX,0);unary(b,op);}
        OpV1::MapBin{op,..}=>{padded(b,A,X,BX,0);padded(b,D,V,SI,0);binary(b,op,None);}
        OpV1::MapSelect{..}=>{padded(b,A,X,BX,0);padded(b,D,V,SI,0);padded(b,C,TABLE,DI,0);select(b);}
        _=>{b.bad=true;}
    }
    b.add1(At(true,A,Y,I));
    end(b,m);
}


// Only the pre-existing Legacy instruction. Its V1 certificate requires
// equal active lengths. Clamp again even for independent chunk dispatch.
#[verifier::opaque]
spec fn t_legacy_sort(tape:Seq<MachInst>,key:u8,payload:u8,has_payload:bool,tag:u8) -> Seq<MachInst> {
    let tape=t_ptr(tape,X,key);
    let tape=t_ptr(tape,Y,tag);
    let tape=t_bound(tape,N,key);
    let tape=t_bound(tape,DI,tag);
    let tape=if has_payload { let tape=t_ptr(tape,V,payload);
        t_bound(tape,SI,payload) } else { tape };
    let tape=t_min_into(tape,N,DI);
    let tape=if has_payload { t_min_into(tape,N,SI) } else { tape };
    let m=(tape.len()+1) as usize;
    let tape=(tape+seq![Rr(Cmp,I,N)]).push(Near(AboveEq,0));
    let tape=tape+seq![At(false,A,X,I),Rr(Mov,BX,I)];
    let tape=if has_payload { tape+seq![At(false,D,V,I)] } else { tape };
    let back=(tape.len() as usize);
    let tape=tape+seq![Imm(Cmp,BX,0)];
    let front=(tape.len()) as usize;
    let tape=tape.push(Near(Eq,0));
    let tape=tape+seq![Rr(Mov,LIMIT,BX),Imm(Sub,LIMIT,1),At(false,BP,X,LIMIT),Rr(Cmp,BP,A)];
    let place=(tape.len()) as usize;
    let tape=tape.push(Near(Le,0));
    let tape=tape+seq![At(true,BP,X,BX),At(false,BP,Y,LIMIT),At(true,BP,Y,BX)];
    let tape=if has_payload { tape+seq![At(false,BP,V,LIMIT),At(true,BP,V,BX)] } else { tape };
    let tape=tape+seq![Rr(Mov,BX,LIMIT),Near(Always,back)];
    let tape=patch(tape,front);
    let tape=patch(tape,place);
    let tape=tape+seq![At(true,A,X,BX),At(true,I,Y,BX)];
    let tape=if has_payload { tape+seq![At(true,D,V,BX)] } else { tape };
    t_end(tape,m)
}
fn legacy_sort(b:&mut Tape,key:u8,payload:u8,has_payload:bool,tag:u8)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_legacy_sort(old(b).trace(),key,payload,has_payload,tag)),
{
    reveal(t_legacy_sort);
    ptr(b,X,key);ptr(b,Y,tag);
    bound(b,N,key);bound(b,DI,tag);
    if has_payload {ptr(b,V,payload);bound(b,SI,payload);}
    min_into(b,N,DI);
    if has_payload {min_into(b,N,SI);}
    let m=begin(b);
    b.add2(At(false,A,X,I),Rr(Mov,BX,I));
    if has_payload {b.add1(At(false,D,V,I));}
    let back=b.pos();
    b.add1(Imm(Cmp,BX,0));
    let front=b.jump(Eq);
    b.add4(Rr(Mov,LIMIT,BX),Imm(Sub,LIMIT,1),At(false,BP,X,LIMIT),Rr(Cmp,BP,A));
    let place=b.jump(Le);
    b.add3(At(true,BP,X,BX),At(false,BP,Y,LIMIT),At(true,BP,Y,BX));
    if has_payload {b.add2(At(false,BP,V,LIMIT),At(true,BP,V,BX));}
    b.add2(Rr(Mov,BX,LIMIT),Near(Always,back));
    b.bind(front);b.bind(place);
    b.add2(At(true,A,X,BX),At(true,I,Y,BX));
    if has_payload {b.add1(At(true,D,V,BX));}
    end(b,m);
}

#[verifier::opaque]
spec fn t_legacy(tape:Seq<MachInst>,o:OpV1,guarded:bool) -> Seq<MachInst> {
    let tape=match o {
        OpV1::SetConst{dst,val}=>tape+seq![Lit(A,val),sreg(false,A,dst)],
        OpV1::SetRegionLen{dst,region}=>{ let tape=t_bound(tape,A,region);
            tape+seq![sreg(false,A,dst)] },
        OpV1::SetUn{dst,op,src}=>{ let tape=tape+seq![sreg(true,A,src)];
            let tape=t_unary(tape,op);
            tape+seq![sreg(false,A,dst)] },
        OpV1::SetBin{dst,op,a,b:z}=>{ let tape=tape+seq![sreg(true,A,a),sreg(true,D,z)];
            let tape=t_binary(tape,op,None);
            tape+seq![sreg(false,A,dst)] },
        OpV1::SetBinImm{dst,op,a,imm}=>{ let tape=tape+seq![sreg(true,A,a)];
            let tape=t_binary(tape,op,Some(imm));
            tape+seq![sreg(false,A,dst)] },
        OpV1::SetSelect{dst,cond,t,f}=>{ let tape=tape+seq![sreg(true,C,cond),sreg(true,A,t),sreg(true,D,f)];
            let tape=t_select(tape);
            tape+seq![sreg(false,A,dst)] },
        OpV1::Load{dst,region,idx_reg}=>t_scalar_access(tape,region,idx_reg,dst,true,false),
        OpV1::Store{region,idx_reg,val_reg}=>t_scalar_access(tape,region,idx_reg,val_reg,false,false),
        OpV1::Swap{region,idx_a_reg,idx_b_reg}=>t_scalar_access(tape,region,idx_a_reg,idx_b_reg,false,true),
        OpV1::Fill{dst,..} | OpV1::MapUn{dst,..} | OpV1::MapBin{dst,..} | OpV1::MapSelect{dst,..}=>t_map(tape,o,dst),
        OpV1::Reduce{dst_reg,src,op}=>t_reduce(tape,dst_reg,src,op),
        OpV1::Scan{dst,src,op,inclusive,reverse}=>t_scan(tape,dst,src,op,inclusive,reverse,false),
        OpV1::Gather{dst,table,idx}=>t_gather(tape,dst,table,idx,guarded),
        OpV1::Scatter{dst,idx,val}=>t_scatter(tape,dst,idx,val,RedOp::Add,None,true),
        OpV1::SortBy{key,payload,has_payload,tag}=>t_legacy_sort(tape,key,payload,has_payload,tag),
        _=>{ tape },
    };
    tape
}
fn legacy(b:&mut Tape,o:OpV1,guarded:bool)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_legacy(old(b).trace(),o,guarded)),
{
    reveal(t_legacy);
    match o {
        OpV1::SetConst{dst,val}=>b.add2(Lit(A,val),reg(false,A,dst)),
        OpV1::SetRegionLen{dst,region}=>{bound(b,A,region);b.add1(reg(false,A,dst));}
        OpV1::SetUn{dst,op,src}=>{
            b.add1(reg(true,A,src));unary(b,op);b.add1(reg(false,A,dst));
        }
        OpV1::SetBin{dst,op,a,b:z}=>{
            b.add2(reg(true,A,a),reg(true,D,z));binary(b,op,None);b.add1(reg(false,A,dst));
        }
        OpV1::SetBinImm{dst,op,a,imm}=>{
            b.add1(reg(true,A,a));binary(b,op,Some(imm));b.add1(reg(false,A,dst));
        }
        OpV1::SetSelect{dst,cond,t,f}=>{
            b.add3(reg(true,C,cond),reg(true,A,t),reg(true,D,f));select(b);b.add1(reg(false,A,dst));
        }
        OpV1::Load{dst,region,idx_reg}=>scalar_access(b,region,idx_reg,dst,true,false),
        OpV1::Store{region,idx_reg,val_reg}=>scalar_access(b,region,idx_reg,val_reg,false,false),
        OpV1::Swap{region,idx_a_reg,idx_b_reg}=>scalar_access(b,region,idx_a_reg,idx_b_reg,false,true),
        OpV1::Fill{dst,..} | OpV1::MapUn{dst,..} | OpV1::MapBin{dst,..} | OpV1::MapSelect{dst,..}=>map(b,o,dst),
        OpV1::Reduce{dst_reg,src,op}=>reduce(b,dst_reg,src,op),
        OpV1::Scan{dst,src,op,inclusive,reverse}=>scan(b,dst,src,op,inclusive,reverse,false),
        OpV1::Gather{dst,table,idx}=>gather(b,dst,table,idx,guarded),
        OpV1::Scatter{dst,idx,val}=>scatter(b,dst,idx,val,RedOp::Add,None,true),
        OpV1::SortBy{key,payload,has_payload,tag}=>legacy_sort(b,key,payload,has_payload,tag),
        _=>{b.bad=true;}
    }
}

#[verifier::opaque]
pub closed spec fn machine(k:Plan,export:Option<u8>,guarded:bool) -> Seq<MachInst> {
    let b=t_prologue(Seq::empty());
    let body=match k {
        Plan::Invalid=>b,
        Plan::Locked(o)=>t_legacy(b,o,guarded),
        Plan::Rows(d,x,kind)=>t_rows(b,d,x,kind),
        Plan::Filter(d,x,y,r)=>t_compact(b,d,x,y,r),
        Plan::Combine(d,x,v,kind)=>t_scatter(b,d,x,v,kind,None,false),
        Plan::Fetch(d,x,v,p)=>t_scatter(b,d,x,v,RedOp::Add,Some(p),false),
    };
    t_epilogue(body,export)
}
// Compile a typed plan after checking masks, alias rules and register numbers.
// The zero-length certificate checks static V1 operands only. An invocation
// of legacy SortBy also needs the V1 equal-length premise at execution.
fn compile(op:OpV2,ro:u16,rw:u16,export:Option<u8>,guarded:bool) -> (out:Option<Chunk>)
    ensures out.is_some() ==> ({
        let c=out.unwrap();
        &&& permitted(decode(op),ro,rw) && ro&rw==0
        &&& export.is_some() ==> export.unwrap()<32
        &&& block_emit_v2_isa::accepted(c.bytes())
        &&& c.image(machine(decode(op),export,guarded))
    }),
{
    let k=decode_op(op);
    if ro&rw!=0 || !check_plan(k,ro,rw) {return None;}
    if let Some(r)=export {if r>=32 {return None;}}
    let mut b=Tape::new();
    assert(b.trace() =~= Seq::<MachInst>::empty());
    prologue(&mut b);
    match k {
        Plan::Invalid=>return None,
        Plan::Locked(o)=>{
            let blank=[RegionDesc{offset:0,len:0};16];
            if block_ir_v1::certify_prog_v1_checked(&[o],&blank,0).is_err() {return None;}
            legacy(&mut b,o,guarded);
        }
        Plan::Rows(d,x,kind)=>rows(&mut b,d,x,kind),
        Plan::Filter(d,x,y,r)=>compact(&mut b,d,x,y,r),
        Plan::Combine(d,x,v,kind)=>scatter(&mut b,d,x,v,kind,None,false),
        Plan::Fetch(d,x,v,p)=>scatter(&mut b,d,x,v,RedOp::Add,Some(p),false),
    }
    epilogue(&mut b,export);
    let out=b.finish();
    proof {
        if out.is_some() {
            reveal(machine);
            let c=out.unwrap();
            assert(c.image(b.ins@.take(b.n as int)));
            block_emit_v2_isa::lemma_image(c,b.ins@.take(b.n as int));
        }
    }
    out
}


#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Verdict { Clean, ConditionalJump, Malformed }

fn same(x:&[u8],y:&[u8]) -> (ok:bool) ensures ok==(x@==y@) {
    if x.len()!=y.len() { return false; }
    let mut k=0usize;
    while k<x.len()
        invariant x.len()==y.len(), k<=x.len(),
            forall|j:int| 0<=j<k ==> #[trigger] x@[j]==y@[j],
        decreases x.len()-k,
    {
        if x[k]!=y[k] {return false;}
        k+=1;
    }
    assert(x@ =~= y@);
    true
}

pub open spec fn conditional(b:Seq<u8>) -> bool {
    (b.len()>=1 && 0x70<=b[0]<=0x7f) || (b.len()>=2 && b[0]==15 && 0x80<=b[1]<=0x8f)
}
fn jcc(b:&[u8]) -> (v:bool) ensures v==conditional(b@) {
    (b.len()>=1 && b[0]>=0x70 && b[0]<=0x7f)
        || (b.len()>=2 && b[0]==15 && b[1]>=0x80 && b[1]<=0x8f)
}
fn mask_line(k:usize,x:&[u8],scatter:bool) -> bool {
    match k {
        1=>same(x,&[0x31,0xc9]),
        2=>same(x,&[0x4c,0x39,0xd0]),
        3=>same(x,&[0x40,0x0f,0x92,0xc1]),
        4=>same(x,&[0x48,0x83,0xe9,1]),
        5 if scatter=>same(x,&[0x48,0x89,0xcb]),
        _ if (!scatter && k==5) || (scatter && k==6)=>same(x,&[0x48,0x83,0xf1,0xff]),
        _ if (!scatter && k==6) || (scatter && k==7)=>same(x,&[0x48,0x21,0xc8]),
        _=>true,
    }
}

// Always consume the whole locked-decoder listing. No scan of imms as
// opcodes, supplied offsets, source annotations or empty-window success.
// Require exactly one index load, the matching RMW load/store or Gather,
// and the mask sequence. A real jcc takes precedence over a missing mask.
pub fn s1(c:&Chunk,scatter:bool) -> Verdict {
    let mut k=0usize;
    let mut enter=0usize;
    let mut seen=false;
    let mut loaded=false;
    let mut closed=false;
    let mut good=true;
    let count=c.count();
    if count>512 {return Verdict::Malformed;}
    while k<count
        invariant k<=count<=512,enter<=k,
        decreases count-k,
    {
        let x=match c.instruction(k) {Some(x)=>x,None=>return Verdict::Malformed};
        if same(x,&[0x4b,0x8b,0x04,0xe0]) {
            if seen {return Verdict::Malformed;}
            seen=true;enter=k;
        } else {
            if seen && !closed {
                if jcc(x) {return Verdict::ConditionalJump;}
                if !mask_line(k-enter,x,scatter) {good=false;}
            }
            if same(x,&[0x49,0x8b,0x04,0xc3]) || same(x,&[0x49,0x8b,0x2c,0xc3]) {
                if !seen || loaded || (x.len()!=4) || (scatter!=(x[2]==0x2c)) {return Verdict::Malformed;}
                loaded=true;
                if !scatter {closed=true;}
            }
            if same(x,&[0x49,0x89,0x14,0xc3]) {
                if !loaded || closed || !scatter {return Verdict::Malformed;}
                closed=true;
            }
        }
        k+=1;
    }
    if good && closed {Verdict::Clean} else {Verdict::Malformed}
}

pub fn emit_v2(op:OpV2,ro:u16,rw:u16,export:Option<u8>) -> (out:Option<Chunk>)
    ensures out.is_some() ==> ({
        let c=out.unwrap();
        &&& permitted(decode(op),ro,rw) && ro&rw==0
        &&& export.is_some() ==> export.unwrap()<32
        &&& block_emit_v2_isa::accepted(c.bytes())
        &&& c.image(machine(decode(op),export,false))
    }),
{
    let c=compile(op,ro,rw,export,false)?;
    let check=match decode_op(op) {
        Plan::Locked(OpV1::Gather{..})=>s1(&c,false),
        Plan::Combine(..) | Plan::Fetch(..) | Plan::Locked(OpV1::Scatter{..})=>s1(&c,true),
        _=>Verdict::Clean,
    };
    if matches!(check,Verdict::Clean) {Some(c)} else {None}
}

/// Negative control has a separate API. No production caller can request
/// a branchy lowering using emit_v2.
pub fn branch_control() -> (out:Option<Chunk>)
    ensures out.is_some() ==> block_emit_v2_isa::accepted(out.unwrap().bytes()),
        out.is_some() ==> out.unwrap().image(machine(
            decode(OpV2::Gather{dst:2,table:1,idx:0}),None,true)),
{
    compile(OpV2::Gather{dst:2,table:1,idx:0},3,4,None,true)
}
pub fn s1_witness() -> bool {
    let g=emit_v2(OpV2::Gather{dst:2,table:1,idx:0},3,4,None);
    if g.is_none() {return false;}
    let alt=match branch_control() {Some(c)=>c,None=>return false};
    if !matches!(s1(&alt,false),Verdict::ConditionalJump) {return false;}
    let f=emit_v2(OpV2::ScatterFetchAdd{dst:2,idx:0,val:1,prev_dst:3},3,12,None);
    if f.is_none() {return false;}
    let ops=[RedOp::Add,RedOp::Mul,RedOp::MinS,RedOp::MaxS,RedOp::Xor,RedOp::Or,RedOp::And];
    let mut i=0;
    while i<7
        invariant i<=7,
        decreases 7-i,
    {
        if emit_v2(OpV2::ScatterCombine{dst:2,idx:0,val:1,op:ops[i]},3,4,None).is_none() {return false;}
        i+=1;
    }
    true
}

}

// Refinement boundary: abstract execution of the typed templates. This
// deliberately does not model the MMU, speculation or Windows dispatch.
mod indexed {
use super::*;
use block_ir_v1::{spec_eval_red, spec_red_identity};
use block_ir_v2::{Pair, fits, hit, pair_step, scatter_result, pairs};
verus! {

pub closed spec fn notmask(k:i64,n:usize,save:bool) -> i64 {
    let idiom=t_masked_index(Seq::empty(),save);
    let cc=encoding(idiom[3],0).data@[2];
    let cl=if flag_byte(cc,k,n as u64) {1i64} else {0i64};
    cl.wrapping_sub(1)
}
pub open spec fn mask(k:i64,n:usize,save:bool) -> i64 {
    notmask(k,n,save) ^ -1i64
}
proof fn logic(x:i64)
    ensures x & -1i64==x, x & 0i64==0, x | -1i64 == -1i64, x | 0i64==x,
        0i64 ^ -1i64 == -1i64, -1i64 ^ -1i64 == 0,
{
    assert(x & -1i64==x && x & 0i64==0i64 && x | -1i64 == -1i64 && x | 0i64==x &&
        0i64 ^ -1i64 == -1i64 && -1i64 ^ -1i64 == 0i64) by(bit_vector);
}
pub proof fn lemma_mask(k:i64,n:usize,save:bool)
    requires n<=4096,
    ensures notmask(k,n,save)==if 0<=k<n {0i64} else {-1i64},
        mask(k,n,save)==if 0<=k<n {-1i64} else {0i64},
        k & mask(k,n,save)==if 0<=k<n {k} else {0i64},
        n>0 ==> 0<=(k & mask(k,n,save))<n,
        k==i64::MIN ==> mask(k,n,save)==0,
{
    reveal(t_masked_index);
    assert(t_masked_index(Seq::empty(),save)[3]==SetB);
    assert(encoding(SetB,0).data@[2]==0x92) by {reveal(encoding);}
    unsigned_hit(k,n as u64);
    logic(k);
}
pub(super) open spec fn get(m:Seq<i64>,t:RegionDesc,k:i64,guarded:bool) -> i64 {
    if t.len==0 {0i64}
    else if guarded {
        if taken(AboveEq,k as u64,t.len as u64) {0i64} else {m[t.offset+k]}
    } else {
        let bits=mask(k,t.len,false);
        m[t.offset+(k & bits)] & bits
    }
}
pub(super) proof fn read(m:Seq<i64>,t:RegionDesc,k:i64,guarded:bool)
    requires fits(t,m.len() as int),
    ensures get(m,t,k,guarded)==if hit(k,t) {m[t.offset+k]} else {0i64},
{
    unsigned_hit(k,t.len as u64);
    lemma_mask(k,t.len,false);
    if t.len>0 {logic(m[t.offset+(k & mask(k,t.len,false))]);}
}

// The masked table access is the only read at a hostile address. When
// the target is empty the hoist bypasses that read and all target stores.
pub open spec fn rmw(m:Seq<i64>,d:RegionDesc,p:RegionDesc,o:RedOp,i:int,z:Pair,fetch:bool)
    -> Seq<i64>
{
    let k=z.0;
    let inv=notmask(k,d.len,true);
    let at=d.offset+(k & mask(k,d.len,true));
    if d.len==0 {
        if i<p.len {m.update(p.offset+i,-1i64)} else {m}
    } else {
        let old=m[at];
        let value=if fetch { (z.1 & mask(k,d.len,true)).wrapping_add(old) }
            else { if inv!=0 {old} else {spec_eval_red(o,z.1,old)} };
        let after=m.update(at,value);
        if i<p.len { after.update(p.offset+i,old | inv) } else {after}
    }
}
pub(super) proof fn one(m:Seq<i64>,d:RegionDesc,p:RegionDesc,o:RedOp,i:int,z:Pair,fetch:bool)
    requires fits(d,m.len() as int), fits(p,m.len() as int), i>=0, fetch ==> o==RedOp::Add,
    ensures rmw(m,d,p,o,i,z,fetch)==pair_step(m,d,p,o,i,z),
        !hit(z.0,d) && p.len==0 ==> rmw(m,d,p,o,i,z,fetch)==m,
{
    lemma_mask(z.0,d.len,true);
    if d.len>0 {
        let at=d.offset+(z.0 & mask(z.0,d.len,true));
        logic(m[at]); logic(z.1);
        block_ir_v1::lemma_red_comm(o,z.1,m[at]);
        if !hit(z.0,d) {
            assert(at==d.offset);
            assert(m.update(at,m[at]) =~= m);
        }
    }
}
pub proof fn lemma_oob_slot(m:Seq<i64>,d:RegionDesc,o:RedOp,k:i64,v:i64)
    requires fits(d,m.len() as int), !hit(k,d),
    ensures rmw(m,d,block_ir_v2::empty(),o,0,(k,v),false)==m,
{ one(m,d,block_ir_v2::empty(),o,0,(k,v),false); }

pub(super) open spec fn loop_mem(m:Seq<i64>,d:RegionDesc,p:RegionDesc,o:RedOp,
    x:RegionDesc,v:RegionDesc,n:int,fetch:bool) -> Seq<i64>
    decreases n,
{
    if n<=0 {m} else {
        let pre=loop_mem(m,d,p,o,x,v,n-1,fetch);
        let z=(m[x.offset+n-1],if n<=v.len {m[v.offset+n-1]} else {spec_red_identity(o)});
        rmw(pre,d,p,o,n-1,z,fetch)
    }
}
proof fn loop_eq(m:Seq<i64>,d:RegionDesc,p:RegionDesc,o:RedOp,
    x:RegionDesc,v:RegionDesc,n:int,fetch:bool)
    requires fits(d,m.len() as int), fits(p,m.len() as int), fits(x,m.len() as int),
        fits(v,m.len() as int), 0<=n<=x.len, fetch ==> o==RedOp::Add,
    ensures loop_mem(m,d,p,o,x,v,n,fetch)==block_ir_v2::scatter(m,d,p,o,pairs(m,x,v,o).take(n)),
        loop_mem(m,d,p,o,x,v,n,fetch).len()==m.len(),
    decreases n,
{
    let rows=pairs(m,x,v,o);
    if n>0 {
        loop_eq(m,d,p,o,x,v,n-1,fetch);
        let pre=loop_mem(m,d,p,o,x,v,n-1,fetch);
        assert(rows.take(n).drop_last() =~= rows.take(n-1));
        assert(rows.take(n).last()==rows[n-1]);
        let z=rows[n-1];
        one(pre,d,p,o,n-1,z,fetch);
        if hit(z.0,d) {assert(0<=d.offset+z.0<pre.len());}
    }
}
pub(super) open spec fn execute(m:Seq<i64>,d:RegionDesc,p:RegionDesc,o:RedOp,
    x:RegionDesc,v:RegionDesc,fetch:bool) -> Seq<i64>
{
    let t=loop_mem(m,d,p,o,x,v,x.len as int,fetch);
    Seq::new(t.len(),|j:int| if p.offset+x.len<=j<p.offset+p.len {-1i64} else {t[j]})
}
pub(super) proof fn finish(m:Seq<i64>,d:RegionDesc,p:RegionDesc,o:RedOp,
    x:RegionDesc,v:RegionDesc,fetch:bool)
    requires fits(d,m.len() as int), fits(p,m.len() as int), fits(x,m.len() as int),
        fits(v,m.len() as int), fetch ==> o==RedOp::Add,
    ensures execute(m,d,p,o,x,v,fetch)==scatter_result(m,d,p,x,v,o),
        forall|j:int| x.len<=j<p.len ==> #[trigger] execute(m,d,p,o,x,v,fetch)[p.offset+j]==-1i64,
{
    loop_eq(m,d,p,o,x,v,x.len as int,fetch);
    assert(pairs(m,x,v,o).take(x.len as int) =~= pairs(m,x,v,o));
}
} // verus!
} // indexed

mod prefixes {
use super::*;
use block_ir_v1::{spec_eval_bin, spec_eval_red, spec_red_identity, spec_compact_filtered, spec_fold};
use block_ir_v2::{StateV2, fits, col, replace, cat, compacted, filtered, element, map_result};
verus! {

pub(super) open spec fn kept(a:Seq<i64>,pred:Seq<i64>,cap:usize) -> Seq<i64>
    decreases a.len(),
{
    if a.len()==0 {Seq::empty()} else {
        let i=a.len()-1;
        let out=kept(a.drop_last(),pred,cap);
        if i<pred.len() && compact_writes(compact_template(0),0,pred[i] as u64,out.len() as u64,cap as u64) {
            out.push(a[i])
        } else { out }
    }
}
proof fn filter(a:Seq<i64>,pred:Seq<i64>,cap:usize)
    requires cap<=4096,
    ensures ({
        let out=kept(a,pred,cap);
        let f=spec_compact_filtered(a,pred);
        &&& out.len()<=cap
        &&& out==f.take(if f.len()<cap {f.len() as int} else {cap as int})
    }),
    decreases a.len(),
{
    if a.len()==0 {
        assert(spec_compact_filtered(a,pred).take(0) =~= Seq::<i64>::empty());
        return;
    }
    let i=a.len()-1;
    filter(a.drop_last(),pred,cap);
    let f=spec_compact_filtered(a.drop_last(),pred);
    let out=kept(a.drop_last(),pred,cap);
    let g=spec_compact_filtered(a,pred);
    if i<pred.len() {
        let v=pred[i];
        assert((v as u64==0u64)==(v==0i64)) by(bit_vector);
        assert(compact_writes(compact_template(0),0,v as u64,out.len() as u64,cap as u64)==
            (v!=0 && out.len()<cap));
    }
    if i<pred.len() && pred[i]!=0 {
        assert(g==f.push(a[i]));
        if f.len()<cap {
            assert(out =~= f);
            assert(g.take(g.len() as int) =~= g);
        } else {
            assert(g.take(cap as int) =~= f.take(cap as int));
        }
    }
}
pub(super) open spec fn compact_exec(s:StateV2,d:int,x:int,y:int,r:int) -> StateV2 {
    let dst=s.rs[d];
    let out=kept(col(s.mem,s.rs[x]),col(s.mem,s.rs[y]),dst.len);
    StateV2{mem:Seq::new(s.mem.len(),|j:int|
        if dst.offset<=j<dst.offset+out.len() {out[j-dst.offset]} else {s.mem[j]}),
        regs:s.regs.update(r,out.len() as i64),rs:s.rs.update(d,cat(dst,out.len() as usize))}
}
pub(super) proof fn compact_eq(s:StateV2,d:int,x:int,y:int,r:int)
    requires block_ir_v2::shape(s), 0<=d<16,0<=x<16,0<=y<16,0<=r<32,
    ensures compact_exec(s,d,x,y,r)==filtered(s,d,x,y,r),
        ({
            let a=s.rs[d];
            let z=compact_exec(s,d,x,y,r);
            &&& z.regs[r]==z.rs[d].len && z.rs[d].len<=a.len
            &&& forall|i:int| a.offset+z.rs[d].len<=i<s.mem.len() ==> #[trigger] z.mem[i]==s.mem[i]
        }),
{
    let a=s.rs[d];
    filter(col(s.mem,s.rs[x]),col(s.mem,s.rs[y]),a.len);
    let t=kept(col(s.mem,s.rs[x]),col(s.mem,s.rs[y]),a.len);
    assert(t==compacted(s.mem,a,s.rs[x],s.rs[y]));
    assert(compact_exec(s,d,x,y,r).mem =~= replace(s.mem,a,t));
}

// Operand order and signed high limbs are the ones in t_wide.
pub(super) open spec fn wide_product(a:i64,b:i64) -> i64 {
    let a0=(((a as u64)<<32u64)>>32u64) as i64;
    let b0=(((b as u64)<<32u64)>>32u64) as i64;
    let a1=a>>32i64;
    let b1=b>>32i64;
    let high=((b1.wrapping_mul(a1) as u64)<<48u64) as i64;
    let low=((b0.wrapping_mul(a0) as u64)>>16u64) as i64;
    let cross=((a0.wrapping_mul(b1).wrapping_add(a1.wrapping_mul(b0)) as u64)<<16u64) as i64;
    cross.wrapping_add(high.wrapping_add(low))
}
#[verifier::opaque]
pub(super) open spec fn arithmetic(o:BinOpV1,a:i64,b:i64) -> i64 {
    match o {
        BinOpV1::Add=>a.wrapping_add(b), BinOpV1::Sub=>a.wrapping_sub(b),
        BinOpV1::Mul=>a.wrapping_mul(b),
        BinOpV1::And=>a&b, BinOpV1::Or=>a|b, BinOpV1::Xor=>a^b,
        BinOpV1::Shl=>((a as u64)<<((b as u64)&63u64)) as i64,
        BinOpV1::ShrU=>((a as u64)>>((b as u64)&63u64)) as i64,
        BinOpV1::ShrS=>block_ir_v1::spec_shr_s_i64(a,b),
        BinOpV1::Eq=>if a==b {1i64} else {0i64}, BinOpV1::Ne=>if a==b {0i64} else {1i64},
        BinOpV1::LtS=>if a<b {1i64} else {0i64}, BinOpV1::LeS=>if b<a {0i64} else {1i64},
        BinOpV1::LtU=>if (a as u64)<(b as u64) {1i64} else {0i64},
        BinOpV1::MinS=>if b<a {b} else {a}, BinOpV1::MaxS=>if a<b {b} else {a},
        BinOpV1::Q16MulWide=>wide_product(a,b),
        BinOpV1::DivU=>block_ir_v1::spec_div_u(a,b), BinOpV1::RemU=>block_ir_v1::spec_rem_u(a,b),
        BinOpV1::DivS=>block_ir_v1::spec_div_s(a,b), BinOpV1::RemS=>block_ir_v1::spec_rem_s(a,b),
    }
}
pub(super) proof fn arithmetic_eq(o:BinOpV1,a:i64,b:i64)
    ensures arithmetic(o,a,b)==spec_eval_bin(o,a,b),
{
    reveal(arithmetic);
    if o==BinOpV1::Q16MulWide {block_emit_v1::lemma_q16_mul_wide_limbs_exact(a,b);}
}
pub(super) open spec fn accum(op:RedOp,src:Seq<i64>) -> i64
    decreases src.len(),
{
    if src.len()==0 {spec_red_identity(op)}
    else {
        let a=accum(op,src.drop_last());
        let b=src.last();
        match op {
            RedOp::Add=>a.wrapping_add(b),RedOp::Mul=>a.wrapping_mul(b),
            RedOp::MinS=>if b<a {b} else {a}, RedOp::MaxS=>if a<b {b} else {a},
            RedOp::And=>a&b,RedOp::Or=>a|b,RedOp::Xor=>a^b,
        }
    }
}
pub(super) proof fn accum_eq(o:RedOp,src:Seq<i64>)
    ensures accum(o,src)==spec_fold(o,src),
    decreases src.len(),
{
    if src.len()!=0 {
        accum_eq(o,src.drop_last());
        assert(accum(o,src)==spec_eval_red(o,accum(o,src.drop_last()),src.last()));
    }
}
pub(super) open spec fn word(k:RowOp,src:Seq<i64>,i:int) -> i64 {
    match k {
        RowOp::Const(v)=>v,
        RowOp::Iota=>i as i64,
        RowOp::Immediate(o,v)=>arithmetic(o,if i<src.len() {src[i]} else {0i64},v),
        RowOp::Exclusive(o)=>if i>=src.len() {spec_red_identity(o)} else {accum(o,src.take(i))},
    }
}
pub(super) open spec fn rows_exec(m:Seq<i64>,d:RegionDesc,a:RegionDesc,k:RowOp) -> Seq<i64> {
    replace(m,d,Seq::new(d.len as nat,|i:int| word(k,col(m,a),i)))
}
pub(super) proof fn rows_eq(m:Seq<i64>,d:RegionDesc,a:RegionDesc,k:RowOp)
    requires fits(d,m.len() as int),fits(a,m.len() as int),
    ensures rows_exec(m,d,a,k)==map_result(m,d,a,k),
        forall|i:int,o:RedOp| a.len<=i<d.len && k==RowOp::Exclusive(o) ==>
            #[trigger] rows_exec(m,d,a,k)[d.offset+i]==#[trigger] spec_red_identity(o),
{
    let src=col(m,a);
    assert forall|i:int| 0<=i<d.len implies #[trigger] word(k,src,i)==element(k,src,i) by {
        match k {
            RowOp::Exclusive(o)=>{if i<a.len {accum_eq(o,src.take(i));}}
            RowOp::Immediate(o,v)=>{arithmetic_eq(o,if i<src.len() {src[i]} else {0i64},v);}
            _=>{}
        }
    }
    assert(Seq::new(d.len as nat,|i:int| word(k,src,i)) =~= Seq::new(d.len as nat,|i:int| element(k,src,i)));
}
}
}

mod fixed {
use super::*;
use block_ir_v2::{StateV2, fits, shape, col};
use block_ir_v1::{V1State, spec_step_op, spec_op_wf_indices, spec_reg_get, spec_eval_un};
use super::prefixes::{arithmetic, arithmetic_eq, accum, accum_eq};
verus! {
spec fn padded_row(s:StateV2,x:u8,i:int) -> i64 {
    let a=s.rs[x as int];
    if i<a.len {s.mem[a.offset+i]} else {0i64}
}
spec fn unary_word(op:UnOpV1,v:i64) -> i64 {
    match op {
        UnOpV1::Copy=>v, UnOpV1::BitNot=>!v,
        UnOpV1::LogNot=>if v==0 {1i64} else {0i64},
        UnOpV1::Neg=>0i64.wrapping_sub(v),
        UnOpV1::Abs=>if v<0 {0i64.wrapping_sub(v)} else {v},
        UnOpV1::Popcnt=>block_ir_v1::spec_popcnt_i64(v),
        UnOpV1::BitRev32=>block_ir_v1::spec_bitrev32_i64(v),
    }
}
spec fn row(s:StateV2,o:OpV1,i:int,guarded:bool) -> i64 {
    match o {
        OpV1::MapUn{src,op,..}=>unary_word(op,padded_row(s,src,i)),
        OpV1::MapBin{a,b,op,..}=>arithmetic(op,padded_row(s,a,i),padded_row(s,b,i)),
        OpV1::MapSelect{cond,t,f,..}=>if padded_row(s,cond,i)==0 {padded_row(s,f,i)} else {padded_row(s,t,i)},
        OpV1::Fill{val_reg,..}=>s.regs[val_reg as int],
        OpV1::Gather{table,idx,..}=>if i>=s.rs[idx as int].len {0i64}
            else {indexed::get(s.mem,s.rs[table as int],padded_row(s,idx,i),guarded)},
        OpV1::Scan{src,dst,op,inclusive,reverse}=>{
            let n=s.rs[dst as int].len as int;
            let input=block_ir_v1::spec_scan_input(col(s.mem,s.rs[src as int]),n,op);
            if reverse {accum(op,input.subrange(if inclusive {i} else {i+1},n))}
            else {accum(op,input.take(if inclusive {i+1} else {i}))}
        }
        _=>0i64,
    }
}
spec fn over(s:StateV2,o:OpV1,d:u8,guarded:bool) -> Seq<i64> {
    let a=s.rs[d as int];
    Seq::new(s.mem.len(),|j:int| if a.offset<=j<a.offset+a.len {row(s,o,j-a.offset,guarded)} else {s.mem[j]})
}
spec fn scatter_last(s:StateV2,d:u8,x:u8,v:u8,n:int) -> Seq<i64>
    decreases n,
{
    if n<=0 {s.mem} else {
        let prev=scatter_last(s,d,x,v,n-1);
        let dst=s.rs[d as int];
        let k=padded_row(s,x,n-1);
        if dst.len==0 {prev} else {
            let pos=dst.offset+(k & indexed::mask(k,dst.len,true));
            prev.update(pos,if indexed::notmask(k,dst.len,true)==0 {padded_row(s,v,n-1)} else {prev[pos]})
        }
    }
}
proof fn overwrite(s:StateV2,d:u8,x:u8,v:u8,n:int)
    requires shape(s),d<16,x<16,v<16,0<=n<=s.rs[x as int].len,
    ensures scatter_last(s,d,x,v,n).len()==s.mem.len(),
        scatter_last(s,d,x,v,n)==block_ir_v1::spec_scatter_mem(s.mem,s.rs[d as int],s.rs[x as int],s.rs[v as int],n),
    decreases n,
{
    if n>0 {
        overwrite(s,d,x,v,n-1);
        let prev=scatter_last(s,d,x,v,n-1);
        let dst=s.rs[d as int];
        let k=padded_row(s,x,n-1);
        indexed::lemma_mask(k,dst.len,true);
        if dst.len>0 && !(0<=k<dst.len) {
            assert(prev.update(dst.offset as int,prev[dst.offset as int]) =~= prev);
        }
    }
}
spec fn write(s:StateV2,r:u8,v:i64) -> StateV2 {
    StateV2{regs:s.regs.update(r as int,v),..s}
}
#[verifier::opaque]
pub(super) closed spec fn run(s:StateV2,o:OpV1,guarded:bool) -> StateV2 {
    match o {
        OpV1::MapUn{dst,..} | OpV1::MapBin{dst,..} | OpV1::MapSelect{dst,..} |
        OpV1::Fill{dst,..} | OpV1::Scan{dst,..} | OpV1::Gather{dst,..} =>
            StateV2{mem:over(s,o,dst,guarded),..s},
        OpV1::Reduce{dst_reg,src,op}=>write(s,dst_reg,accum(op,col(s.mem,s.rs[src as int]))),
        OpV1::SetConst{dst,val}=>write(s,dst,val),
        OpV1::SetUn{dst,op,src}=>write(s,dst,unary_word(op,s.regs[src as int])),
        OpV1::SetBin{dst,op,a,b}=>write(s,dst,arithmetic(op,s.regs[a as int],s.regs[b as int])),
        OpV1::SetBinImm{dst,op,a,imm}=>write(s,dst,arithmetic(op,s.regs[a as int],imm)),
        OpV1::SetRegionLen{dst,region}=>write(s,dst,s.rs[region as int].len as i64),
        OpV1::SetSelect{dst,cond,t,f}=>write(s,dst,if s.regs[cond as int]==0 {s.regs[f as int]} else {s.regs[t as int]}),
        OpV1::Load{dst,region,idx_reg}=>{
            let a=s.rs[region as int]; let k=s.regs[idx_reg as int];
            write(s,dst,if (k as u64)<(a.len as u64) {s.mem[a.offset+k]} else {0i64})
        }
        OpV1::Store{region,idx_reg,val_reg}=>{
            let a=s.rs[region as int]; let k=s.regs[idx_reg as int];
            if (k as u64)<(a.len as u64) {StateV2{mem:s.mem.update(a.offset+k,s.regs[val_reg as int]),..s}}
            else {s}
        }
        OpV1::Swap{region,idx_a_reg,idx_b_reg}=>{
            let a=s.rs[region as int];
            let i=s.regs[idx_a_reg as int]; let j=s.regs[idx_b_reg as int];
            if (i as u64)<(a.len as u64) && (j as u64)<(a.len as u64) {
                let x=a.offset+i;let y=a.offset+j;
                StateV2{mem:s.mem.update(x,s.mem[y]).update(y,s.mem[x]),..s}
            } else {s}
        }
        OpV1::Scatter{dst,idx,val}=>StateV2{mem:scatter_last(s,dst,idx,val,s.rs[idx as int].len as int),..s},
        OpV1::SortBy{key,payload,tag,has_payload}=>StateV2{mem:block_ir_v1::spec_sortby_mem(
            s.mem,s.rs[key as int],s.rs[payload as int],s.rs[tag as int],has_payload),..s},
        _=>s,
    }
}
spec fn step(o:OpV1,s:StateV2) -> V1State {
    spec_step_op(o,s.rs,V1State{regs:s.regs,mem:s.mem,fuel_exhausted:false})
}
proof fn column(s:StateV2,o:OpV1,d:u8,guarded:bool)
    requires shape(s),spec_op_wf_indices(o),
        match o {
            OpV1::MapUn{dst,..}|OpV1::MapBin{dst,..}|OpV1::MapSelect{dst,..}|OpV1::Fill{dst,..}
            |OpV1::Scan{dst,..}|OpV1::Gather{dst,..}=>d==dst,
            _=>false,
        },
    ensures over(s,o,d,guarded)==step(o,s).mem,
{
    let dst=s.rs[d as int];
    let m=over(s,o,d,guarded);
    assert forall|j:int| 0<=j<s.mem.len() implies #[trigger] m[j]==step(o,s).mem[j] by {
        if dst.offset<=j<dst.offset+dst.len {
            let i=j-dst.offset;
            match o {
                OpV1::MapBin{a,b,op,..}=>arithmetic_eq(op,padded_row(s,a,i),padded_row(s,b,i)),
                OpV1::Gather{table,idx,..}=>{
                    indexed::read(s.mem,s.rs[table as int],padded_row(s,idx,i),guarded);
                }
                OpV1::Scan{src,op,inclusive,reverse,..}=>{
                    let n=dst.len as int;
                    let input=block_ir_v1::spec_scan_input(col(s.mem,s.rs[src as int]),n,op);
                    if reverse {accum_eq(op,input.subrange(if inclusive {i} else {i+1},n));}
                    else {accum_eq(op,input.take(if inclusive {i+1} else {i}));}
                }
                _=>{}
            }
        }
    }
    assert(m =~= step(o,s).mem);
}
pub(super) proof fn agree(s:StateV2,o:OpV1,guarded:bool)
    requires shape(s),!(o is If),!(o is Repeat),!(o is Compact),block_ir_v2::legacy_result(o,s).0,
    ensures run(s,o,guarded)==block_ir_v2::legacy_result(o,s).1,
{
    reveal(run);
    let code=seq![o];
    assert(block_ir_v1::spec_slice_wf(code,0,1));
    assert(spec_op_wf_indices(o));
    match o {
        OpV1::MapUn{dst,..}|OpV1::MapBin{dst,..}|OpV1::MapSelect{dst,..}|OpV1::Fill{dst,..}
        |OpV1::Scan{dst,..}|OpV1::Gather{dst,..}=>column(s,o,dst,guarded),
        OpV1::SetBin{op,a,b,..}=>arithmetic_eq(op,s.regs[a as int],s.regs[b as int]),
        OpV1::SetBinImm{op,a,imm,..}=>arithmetic_eq(op,s.regs[a as int],imm),
        OpV1::Reduce{src,op,..}=>accum_eq(op,col(s.mem,s.rs[src as int])),
        OpV1::Load{region,idx_reg,..}|OpV1::Store{region,idx_reg,..}=>
            unsigned_hit(s.regs[idx_reg as int],s.rs[region as int].len as u64),
        OpV1::Swap{region,idx_a_reg,idx_b_reg}=>{
            unsigned_hit(s.regs[idx_a_reg as int],s.rs[region as int].len as u64);
            unsigned_hit(s.regs[idx_b_reg as int],s.rs[region as int].len as u64);
        }
        OpV1::Scatter{dst,idx,val}=>overwrite(s,dst,idx,val,s.rs[idx as int].len as int),
        _=>{}
    }
    reveal_with_fuel(block_ir_v1::spec_run_slice,2);
    let t=step(o,s);
    assert(run(s,o,guarded)==(StateV2{mem:t.mem,regs:t.regs,rs:s.rs}));
}
}
}

pub mod refinement {
use super::*;
use block_ir_v2::{LayoutV2, StateV2, shape, planned, spec_step_v2, initial, spec_prefix_v2, legal};
verus! {

/// Projection of an untrusted scalar-page length through the actual clamp
/// template. Capacity and the table's address come from the read-only ctx.
pub closed spec fn projected(active:u64,cap:u64) -> u64 {
    clamp_result(clamp_template(LIMIT,0),active,cap)
}
pub proof fn lemma_clamp(active:u64,cap:u64)
    ensures projected(active,cap)==effective(active,cap),
        projected(active,cap)<=cap,projected(active,cap)<=active,
        active<=cap ==> projected(active,cap)==active,
{
    assert(clamp_template(LIMIT,0)[6]==Cmov(true,LIMIT,D));
}
pub closed spec fn visible_state(l:LayoutV2,m:Seq<i64>,regs:Seq<i64>,active:Seq<u64>) -> StateV2 {
    StateV2 {mem:m,regs,rs:Seq::new(16,|r:int| RegionDesc{offset:l.offsets@[r],
        len:projected(active[r],l.region_lens@[r] as u64) as usize})}
}
pub proof fn lemma_chunk_lengths(l:LayoutV2,m:Seq<i64>,regs:Seq<i64>,active:Seq<u64>)
    requires shape(initial(l,m,regs)), active.len()==16,
    ensures shape(visible_state(l,m,regs,active)),
        forall|r:int| 0<=r<16 ==> ({
            let d=#[trigger] visible_state(l,m,regs,active).rs[r];
            &&& d.offset==l.offsets@[r]
            &&& d.len<=l.region_lens@[r] && d.len<=active[r]
            &&& d.len==active[r] || d.len==l.region_lens@[r]
        }),
{
    let s=initial(l,m,regs);
    let t=visible_state(l,m,regs,active);
    assert forall|r:int| 0<=r<16 implies ({
        let d=#[trigger] t.rs[r];
        &&& d.offset==s.rs[r].offset
        &&& d.len<=s.rs[r].len && d.len<=active[r]
        &&& d.len==active[r] || d.len==s.rs[r].len
    }) by {lemma_clamp(active[r],l.region_lens@[r] as u64);}
    assert forall|i:int,j:int| 0<=i<16 && 0<=j<16 && i!=j implies
        block_ir_v1::spec_regions_disjoint_pair(t.rs[i],t.rs[j]) by {
        assert(block_ir_v1::spec_regions_disjoint_pair(s.rs[i],s.rs[j]));
    }
}

// Operating semantics at the level of whole typed loop templates. The
// caller supplies the exact image, including resolved branch destinations.
// There is no contract here about arbitrary validator-accepted programs.
#[verifier::opaque]
spec fn effect(k:Plan,s:StateV2,guarded:bool) -> StateV2 {
    let a=s.rs;
    match k {
        Plan::Invalid=>s,
        Plan::Locked(o)=>fixed::run(s,o,guarded),
        Plan::Filter(d,x,y,r)=>prefixes::compact_exec(s,d as int,x as int,y as int,r as int),
        Plan::Rows(d,x,kind)=>StateV2{mem:prefixes::rows_exec(s.mem,a[d as int],a[x as int],kind),..s},
        Plan::Combine(d,x,v,op)=>StateV2{mem:indexed::execute(s.mem,a[d as int],block_ir_v2::empty(),
            op,a[x as int],a[v as int],false),..s},
        Plan::Fetch(d,x,v,p)=>StateV2{mem:indexed::execute(s.mem,a[d as int],a[p as int],
            RedOp::Add,a[x as int],a[v as int],true),..s},
    }
}
proof fn agree(k:Plan,s:StateV2,ro:u16,rw:u16,guarded:bool)
    requires shape(s),permitted(k,ro,rw),planned(k,s).0,
        match k {Plan::Locked(o)=>!(o is Compact) && !(o is If) && !(o is Repeat),_=>true},
    ensures effect(k,s,guarded)==planned(k,s).1,
{
    reveal(effect);
    let a=s.rs;
    match k {
        Plan::Invalid=>{},
        Plan::Locked(o)=>fixed::agree(s,o,guarded),
        Plan::Filter(d,x,y,r)=>prefixes::compact_eq(s,d as int,x as int,y as int,r as int),
        Plan::Rows(d,x,kind)=>prefixes::rows_eq(s.mem,a[d as int],a[x as int],kind),
        Plan::Combine(d,x,v,op)=>indexed::finish(s.mem,a[d as int],block_ir_v2::empty(),
            op,a[x as int],a[v as int],false),
        Plan::Fetch(d,x,v,p)=>indexed::finish(s.mem,a[d as int],a[p as int],
            RedOp::Add,a[x as int],a[v as int],true),
    }
}
pub open spec fn export_value(s:StateV2,export:Option<u8>,previous:i64) -> i64 {
    match export {Some(r)=>s.regs[r as int],None=>previous}
}
pub closed spec fn execute_chunk(c:Chunk,k:Plan,s:StateV2,export:Option<u8>,previous:i64,guarded:bool)
    -> Option<(StateV2,i64)>
{
    if c.image(machine(k,export,guarded)) {
        let t=effect(k,s,guarded);
        Some((t,export_value(t,export,previous)))
    } else {None}
}
pub proof fn lemma_chunk_refines(c:Chunk,op:OpV2,s:StateV2,ro:u16,rw:u16,export:Option<u8>,
    previous:i64,guarded:bool)
    requires c.image(machine(decode(op),export,guarded)),shape(s),spec_step_v2(op,s,ro,rw).0,
        export.is_some() ==> export.unwrap()<32,
    ensures block_emit_v2_isa::accepted(c.bytes()),
        execute_chunk(c,decode(op),s,export,previous,guarded)==Some((
            spec_step_v2(op,s,ro,rw).1,export_value(spec_step_v2(op,s,ro,rw).1,export,previous))),
{
    block_emit_v2_isa::lemma_image(c,machine(decode(op),export,guarded));
    agree(decode(op),s,ro,rw,guarded);
}
pub open spec fn chain(chunks:Seq<Chunk>,ops:Seq<OpV2>,exports:Seq<Option<u8>>,s:StateV2,n:int)
    -> (StateV2,i64)
    decreases n,
{
    if n<=0 {(s,0i64)} else {
        let a=chain(chunks,ops,exports,s,n-1);
        execute_chunk(chunks[n-1],decode(ops[n-1]),a.0,exports[n-1],a.1,false).unwrap()
    }
}
pub proof fn lemma_handoff(chunks:Seq<Chunk>,ops:Seq<OpV2>,exports:Seq<Option<u8>>,l:LayoutV2,s:StateV2,n:int)
    requires legal(l,s),chunks.len()==ops.len()==exports.len(),0<=n<=ops.len(),
        spec_prefix_v2(ops,l,s,n).0,
        forall|j:int| 0<=j<n ==> ({
            &&& shape(#[trigger] spec_prefix_v2(ops,l,s,j).1)
            &&& chunks[j].image(machine(decode(ops[j]),exports[j],false))
            &&& exports[j].is_some() ==> exports[j].unwrap()<32
        }),
    ensures chain(chunks,ops,exports,s,n).0==spec_prefix_v2(ops,l,s,n).1,
    decreases n,
{
    if n>0 {
        let a=spec_prefix_v2(ops,l,s,n-1);
        lemma_handoff(chunks,ops,exports,l,s,n-1);
        lemma_chunk_refines(chunks[n-1],ops[n-1],a.1,l.ro_mask,l.rw_mask,exports[n-1],
            chain(chunks,ops,exports,s,n-1).1,false);
    }
}
}
}
pub use indexed::{lemma_mask,lemma_oob_slot};

// Instruction-level checks of the data-dependent microkernels. A base
// denotes a disjoint column descriptor in the ABI. Limits, counters and
// values are concrete 64-bit registers. Branch destinations count decoded
// instructions, related to actual signed byte displacements by the ISA proof.
pub mod row_machine {
use super::*;
use block_ir_v2::{fits,hit};
verus! {
pub ghost struct Cpu {
    pub r:Seq<i64>,
    pub mem:Seq<i64>,
    pub columns:Seq<RegionDesc>,
    pub cmp:Option<(i64,i64)>,
    pub ip:int,
    pub ok:bool,
}

pub open spec fn live(s:Cpu) -> bool {s.ok && s.r.len()==16 && s.columns.len()==16}
spec fn write(s:Cpu,d:u8,value:i64) -> Cpu {
    Cpu{r:s.r.update(d as int,value),..s}
}
spec fn alu(s:Cpu,o:Alu,d:u8,y:i64) -> Cpu {
    let x=s.r[d as int];
    let t=Cpu{cmp:None,..s};
    match o {
        Mov=>write(s,d,y),Cmp=>Cpu{cmp:Some((x,y)),..s},
        Add=>write(t,d,x.wrapping_add(y)),Sub=>write(t,d,x.wrapping_sub(y)),
        Xor=>write(t,d,x^y),And=>write(t,d,x&y),Or=>write(t,d,x|y),
    }
}
spec fn condition(s:Cpu,c:Cond) -> bool {
    let v=s.cmp.unwrap();
    match c {
        Below=>(v.0 as u64)<(v.1 as u64), AboveEq=>(v.0 as u64)>=(v.1 as u64),
        Eq=>v.0==v.1,Ne=>v.0!=v.1,Less=>v.0<v.1,Ge=>v.0>=v.1,Le=>v.0<=v.1,Greater=>v.0>v.1,Always=>true,
    }
}
spec fn set(s:Cpu,c:Cond) -> Cpu {
    let v=(s.r[1] & -256i64) | (if condition(s,c) {1i64} else {0i64});
    write(Cpu{ok:s.ok && s.cmp.is_some(),..s},1,v)
}
spec fn memory(s:Cpu,store:bool,r:u8,b:u8,x:u8) -> Cpu {
    let d=s.columns[b as int];
    let k=s.r[x as int];
    let pos=d.offset+k;
    if !fits(d,s.mem.len() as int) || !hit(k,d) {Cpu{ok:false,..s}}
    else if store {Cpu{mem:s.mem.update(pos,s.r[r as int]),..s}}
    else {write(s,r,s.mem[pos])}
}
#[verifier::opaque]
pub closed spec fn step(s:Cpu,i:MachInst) -> Cpu {
    let t=Cpu{ip:s.ip+1,..s};
    match i {
        Rr(o,d,r)=>alu(t,o,d,s.r[r as int]),
        Imm(o,d,v)=>alu(t,o,d,v as i64),
        Lit(d,v)=>write(t,d,v),
        Mul(d,r)=>write(Cpu{cmp:None,..t},d,s.r[d as int].wrapping_mul(s.r[r as int])),
        Cmov(ne,d,r)=>{
            let u=Cpu{ok:t.ok && s.cmp.is_some(),..t};
            if condition(s,Ne)==ne {write(u,d,s.r[r as int])} else {u}
        }
        ClearC=>write(Cpu{cmp:None,..t},1,0),
        SetB=>set(t,Below),SetE=>set(t,Eq),SetL=>set(t,Less),
        At(store,r,b,x)=>memory(t,store,r,b,x),
        Short(cc,to)|Near(cc,to)=>{
            let taken=cc==Always || condition(s,cc);
            Cpu{ip:if taken {to as int} else {t.ip},ok:s.ok && (cc==Always || s.cmp.is_some()),..t}
        }
        _=>Cpu{ok:false,..t},
    }
}
// Straight-line execution with forward skips. Reaching a position twice or
// encountering a back edge is outside this local row model.
#[verifier::opaque]
pub open spec fn run(s:Cpu,code:Seq<MachInst>,p:int,n:int) -> Cpu
    decreases n,
{
    if n<=0 {s} else {
        let t=run(s,code,p,n-1);
        if t.ip==p+n-1 {step(t,code[n-1])} else {t}
    }
}

spec fn advance(s:Cpu,i:MachInst,p:int) -> Cpu {
    if s.ip==p {step(s,i)} else {s}
}
proof fn steps2(s:Cpu,a:Seq<MachInst>,p:int)
    requires a.len()>=2,
    ensures run(s,a,p,2)==advance(advance(s,a[0],p+0),a[1],p+1),
{ reveal_with_fuel(run,3); }
proof fn steps3(s:Cpu,a:Seq<MachInst>,p:int)
    requires a.len()>=3,
    ensures run(s,a,p,3)==advance(advance(advance(s,a[0],p+0),a[1],p+1),a[2],p+2),
{ reveal_with_fuel(run,4); }
proof fn steps5(s:Cpu,a:Seq<MachInst>,p:int)
    requires a.len()>=5,
    ensures run(s,a,p,5)==advance(advance(advance(advance(advance(s,a[0],p+0),a[1],p+1),a[2],p+2),a[3],p+3),a[4],p+4),
{ reveal_with_fuel(run,6); }
proof fn steps6(s:Cpu,a:Seq<MachInst>,p:int)
    requires a.len()>=6,
    ensures run(s,a,p,6)==advance(advance(advance(advance(advance(advance(s,a[0],p+0),a[1],p+1),a[2],p+2),a[3],p+3),a[4],p+4),a[5],p+5),
{ reveal_with_fuel(run,7); }
proof fn low_byte()
    ensures 0i64 & -256i64 | 1i64==1i64, 0i64 & -256i64 | 0i64==0i64,
{
    assert(0i64 & -256i64 | 1i64==1i64 && 0i64 & -256i64 | 0i64==0i64) by(bit_vector);
}
#[verifier::opaque]
pub closed spec fn mask_end(s:Cpu,save:bool) -> Cpu {
    let ins=t_masked_index(Seq::empty(),save);
    run(s,ins,s.ip,ins.len() as int)
}
pub proof fn mask_exec(s:Cpu,save:bool)
    requires live(s),fits(s.columns[8],s.mem.len() as int),
        hit(s.r[12],s.columns[8]),1<=s.r[10]<=4096,
    ensures ({
        let t=mask_end(s,save);
        let k=s.mem[s.columns[8].offset+s.r[12]];
        let n=s.r[10] as usize;
        &&& live(t) && t.mem==s.mem && t.columns==s.columns
        &&& t.ip==s.ip+(if save {8int} else {7int})
        &&& t.r[0]==(k & indexed::mask(k,n,save)) && 0<=t.r[0]<s.r[10]
        &&& t.r[1]==indexed::mask(k,n,save)
        &&& save ==> t.r[3]==indexed::notmask(k,n,save)
        &&& t.r[2]==s.r[2] && t.r[7]==s.r[7] && t.r[12]==s.r[12]
    }),
{
    reveal(mask_end);
    reveal(t_masked_index);
    reveal_with_fuel(run,9);
    reveal(step);
    low_byte();
    let k=s.mem[s.columns[8].offset+s.r[12]];
    unsigned_hit(k,s.r[10] as u64);
    indexed::lemma_mask(k,s.r[10] as usize,save);
    if save {assert(t_masked_index(Seq::empty(),true).len()==8);}
    else {assert(t_masked_index(Seq::empty(),false).len()==7);}
}

#[verifier::opaque]
pub closed spec fn gather_end(s:Cpu,guarded:bool) -> Cpu {
    if guarded {
        let p=s.ip as usize;
        run(s,guarded_window(p),s.ip,6)
    } else {
        let t=mask_end(s,false);
        run(t,gather_load(),t.ip,2)
    }
}
pub proof fn gather_exec(s:Cpu,guarded:bool)
    requires live(s),fits(s.columns[8],s.mem.len() as int),hit(s.r[12],s.columns[8]),
        fits(s.columns[11],s.mem.len() as int),s.r[10]==s.columns[11].len,s.r[10]>0,
        0<=s.ip<=512,
    ensures ({
        let t=gather_end(s,guarded);
        let k=s.mem[s.columns[8].offset+s.r[12]];
        let a=s.columns[11];
        &&& live(t) && t.mem==s.mem && t.ip==s.ip+(if guarded {6int} else {9int})
        &&& t.r[0]==if hit(k,a) {s.mem[a.offset+k]} else {0i64}
    }),
{
    reveal(gather_end);
    let k=s.mem[s.columns[8].offset+s.r[12]];
    let a=s.columns[11];
    indexed::read(s.mem,a,k,guarded);
    unsigned_hit(k,a.len as u64);
    if !guarded {mask_exec(s,false);}
    reveal(step);
    if guarded {steps6(s,guarded_window(s.ip as usize),s.ip);}
    else {let t=mask_end(s,false);steps2(t,gather_load(),t.ip);}
    assert(gather_end(s,guarded).r[0]==indexed::get(s.mem,a,k,guarded));
}

} // verus!
mod compact_row {
use super::*;
verus! {
#[verifier::opaque]
spec fn guards(s:Cpu) -> Cpu {
    run(s,compact_template(s.ip as usize),s.ip,5)
}
proof fn guard_exec(s:Cpu)
    requires live(s),0<=s.ip<=512,fits(s.columns[14],s.mem.len() as int),
        hit(s.r[12],s.columns[14]),0<=s.r[2]<=s.r[10],
    ensures ({
        let u=guards(s);
        let flag=s.mem[s.columns[14].offset+s.r[12]];
        &&& u.ip==s.ip+(if flag!=0 && s.r[2]<s.r[10] {5int} else {8int})
        &&& live(u) && u.columns==s.columns && u.mem==s.mem
        &&& u.r[2]==s.r[2] && u.r[12]==s.r[12]
    }),
{
    reveal(guards);
    reveal(step);
    steps5(s,compact_template(s.ip as usize),s.ip);
    let flag=s.mem[s.columns[14].offset+s.r[12]];
    if flag!=0 {
        assert(((s.r[2] as u64)<(s.r[10] as u64))==(s.r[2]<s.r[10]));
    }
}
#[verifier::opaque]
pub closed spec fn filter_end(s:Cpu) -> Cpu {
    run(guards(s),compact_template(s.ip as usize).skip(5),s.ip+5,3)
}
pub proof fn compact_exec(s:Cpu)
    requires live(s),0<=s.ip<=512, fits(s.columns[8],s.mem.len() as int),
        fits(s.columns[9],s.mem.len() as int),fits(s.columns[14],s.mem.len() as int),
        hit(s.r[12],s.columns[8]),hit(s.r[12],s.columns[14]),
        0<=s.r[2]<=s.r[10],s.r[10]==s.columns[9].len,
    ensures ({
        let t=filter_end(s);
        let a=s.columns[9];
        let v=s.mem[s.columns[8].offset+s.r[12]];
        let pred=s.mem[s.columns[14].offset+s.r[12]];
        let take=pred!=0 && s.r[2]<s.r[10];
        &&& live(t) && t.ip==s.ip+8
        &&& t.r[2]==s.r[2]+(if take {1int} else {0int})
        &&& t.mem==if take {s.mem.update(a.offset+s.r[2],v)} else {s.mem}
        &&& forall|i:int| a.offset+t.r[2]<=i<s.mem.len() ==> #[trigger] t.mem[i]==s.mem[i]
    }),
{
    reveal(filter_end);
    reveal(step);
    guard_exec(s);
    steps3(guards(s),compact_template(s.ip as usize).skip(5),s.ip+5);
    let t=filter_end(s);
    let pred=s.mem[s.columns[14].offset+s.r[12]];
    let a=s.columns[9];
    if pred==0 || s.r[2]>=s.r[10] {
        assert(t.mem==s.mem);
    } else {
        assert(s.r[2].wrapping_add(1)==s.r[2]+1);
        assert(t.mem==s.mem.update(a.offset+s.r[2],s.mem[s.columns[8].offset+s.r[12]]));
    }
}

}
}
pub use self::compact_row::{compact_exec,filter_end};
mod scatter_row {
use super::*;
verus! {
#[verifier::opaque]
spec fn combined(s:Cpu,o:RedOp) -> Cpu {
    let ins=t_reduce_code(Seq::empty(),o,D,BP);
    run(s,ins,s.ip,ins.len() as int)
}
proof fn arithmetic_red(s:Cpu,o:RedOp)
    requires live(s),o!=RedOp::MinS && o!=RedOp::MaxS,
    ensures ({
        let t=combined(s,o);
        &&& live(t) && t.mem==s.mem && t.columns==s.columns
        &&& t.r[0]==s.r[0] && t.r[3]==s.r[3] && t.r[5]==s.r[5]
        &&& t.r[2]==block_ir_v1::spec_eval_red(o,s.r[2],s.r[5])
        &&& t.ip==s.ip+t_reduce_code(Seq::empty(),o,D,BP).len()
    }),
{
    reveal(combined);
    reveal(step);
    reveal(t_reduce_code);
    reveal_with_fuel(run,2);
}
proof fn signed_red(s:Cpu,o:RedOp)
    requires live(s),o==RedOp::MinS || o==RedOp::MaxS,
    ensures ({
        let t=combined(s,o);
        &&& live(t) && t.mem==s.mem && t.columns==s.columns
        &&& t.r[0]==s.r[0] && t.r[3]==s.r[3] && t.r[5]==s.r[5]
        &&& t.r[2]==block_ir_v1::spec_eval_red(o,s.r[2],s.r[5])
        &&& t.ip==s.ip+t_reduce_code(Seq::empty(),o,D,BP).len()
    }),
{
    reveal(combined);
    reveal(step);
    reveal(t_reduce_code);
    low_byte();
    steps5(s,t_reduce_code(Seq::empty(),o,D,BP),s.ip);
}
proof fn combine_exec(s:Cpu,o:RedOp)
    requires live(s),
    ensures ({
        let t=combined(s,o);
        &&& live(t) && t.mem==s.mem && t.columns==s.columns
        &&& t.r[0]==s.r[0] && t.r[3]==s.r[3] && t.r[5]==s.r[5]
        &&& t.r[2]==block_ir_v1::spec_eval_red(o,s.r[2],s.r[5])
        &&& t.ip==s.ip+t_reduce_code(Seq::empty(),o,D,BP).len()
    }),
{
    if o==RedOp::MinS || o==RedOp::MaxS {signed_red(s,o);} else {arithmetic_red(s,o);}
}
proof fn combine_write_exec(t:Cpu,o:RedOp)
    requires live(t),fits(t.columns[11],t.mem.len() as int),hit(t.r[0],t.columns[11]),
    ensures ({
        let u=combined(step(t,At(false,BP,TABLE,A)),o);
        let w=run(u,combine_write(),u.ip,3);
        let at=t.columns[11].offset+t.r[0];
        &&& live(w)
        &&& w.mem==t.mem.update(at,if t.r[3]!=0 {t.mem[at]} else {block_ir_v1::spec_eval_red(o,t.r[2],t.mem[at])})
    }),
{
    reveal(step);
    let v=step(t,At(false,BP,TABLE,A));
    combine_exec(v,o);
    let u=combined(v,o);
    steps3(u,combine_write(),u.ip);
}
proof fn fetch_write_exec(t:Cpu)
    requires live(t),fits(t.columns[11],t.mem.len() as int),hit(t.r[0],t.columns[11]),
    ensures ({
        let u=run(t,fetch_write(),t.ip,5);
        let at=t.columns[11].offset+t.r[0];
        &&& live(u) && u.columns==t.columns && u.ip==t.ip+5
        &&& u.r[5]==t.mem[at] | t.r[3] && u.r[7]==t.r[7] && u.r[12]==t.r[12]
        &&& u.mem==t.mem.update(at,(t.r[2]&t.r[1]).wrapping_add(t.mem[at]))
    }),
{
    reveal(step);
    steps5(t,fetch_write(),t.ip);
}
proof fn fetch_prev_exec(u:Cpu)
    requires live(u),fits(u.columns[9],u.mem.len() as int),u.columns[9].len==u.r[7],0<=u.ip<=600,0<=u.r[12],
    ensures ({
        let w=run(u,fetch_prev(u.ip as usize),u.ip,3);
        &&& live(w)
        &&& w.mem==if u.r[12]<u.r[7] {u.mem.update(u.columns[9].offset+u.r[12],u.r[5])} else {u.mem}
    }),
{
    reveal(step);
    steps3(u,fetch_prev(u.ip as usize),u.ip);
    unsigned_hit(u.r[12],u.r[7] as u64);
}
#[verifier::opaque]
pub closed spec fn scatter_end(s:Cpu,o:RedOp,fetch:bool) -> Cpu {
    let t=mask_end(s,true);
    if fetch {
        let u=run(t,fetch_write(),t.ip,5);
        run(u,fetch_prev(u.ip as usize),u.ip,3)
    } else {
        let u=combined(step(t,At(false,BP,TABLE,A)),o);
        run(u,combine_write(),u.ip,3)
    }
}

pub proof fn scatter_exec(s:Cpu,o:RedOp,fetch:bool)
    requires live(s),0<=s.ip<=512, fits(s.columns[8],s.mem.len() as int),hit(s.r[12],s.columns[8]),
        fits(s.columns[11],s.mem.len() as int),s.r[10]==s.columns[11].len,s.r[10]>0,
        fetch ==> (o==RedOp::Add && s.r[7]==s.columns[9].len && fits(s.columns[9],s.mem.len() as int)),
    ensures ({
        let t=scatter_end(s,o,fetch);
        let k=s.mem[s.columns[8].offset+s.r[12]];
        let p=if fetch {s.columns[9]} else {block_ir_v2::empty()};
        &&& live(t)
        &&& t.mem==block_ir_v2::pair_step(s.mem,s.columns[11],p,o,s.r[12] as int,(k,s.r[2]))
        &&& !fetch && !hit(k,s.columns[11]) ==> t.mem==s.mem
    }),
{
    reveal(scatter_end);
    mask_exec(s,true);
    let k=s.mem[s.columns[8].offset+s.r[12]];
    let p=if fetch {s.columns[9]} else {block_ir_v2::empty()};
    let d=s.columns[11];
    let t=mask_end(s,true);
    indexed::one(s.mem,d,p,o,s.r[12] as int,(k,s.r[2]),fetch);
    if !fetch { combine_write_exec(t,o); }
    else {
        fetch_write_exec(t);
        fetch_prev_exec(run(t,fetch_write(),t.ip,5));
    }
    assert(scatter_end(s,o,fetch).mem==indexed::rmw(s.mem,d,p,o,s.r[12] as int,(k,s.r[2]),fetch));
}

}
 }
pub use self::scatter_row::{scatter_exec,scatter_end};
}
