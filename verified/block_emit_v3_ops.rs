//! Single straight-line chunks. R15 holds the scalar page, R12 the row,
//! R13 the trip count and R14 the accumulator. R10/R11 are the indexed
//! bound and base. RCX is restored before each row following scalar math.
#![no_std]
extern crate block_ir_v1;
extern crate block_ir_v3;
extern crate block_emit_v3_isa;
extern crate validator_v2;
extern crate validator;
extern crate sha256;
use vstd::prelude::*;
use block_ir_v1::{BinOpV1, UnOpV1, RedOp, red_identity, spec_red_identity};
use block_ir_v3::{LayoutV3,ElemTypeV3,Kernel,Source,Calc,OpV3};
use block_ir_v3::Kernel::*;
use block_ir_v3::ElemTypeV3::*;
use block_emit_v3_isa::{MachInst, Chunk, assemble, Alu, Shift, Cond};
use block_emit_v3_isa::MachInst::*;
use block_emit_v3_isa::Alu::*;
use block_emit_v3_isa::Cond::*;

verus! {
pub const SCALAR_OFFSET:u32 = 128;
pub const LENGTH_OFFSET:u32 = 136;
pub const REG_OFFSET:u32 = 16;
pub const ACTIVE_OFFSET:u32 = 272;

pub const A:u8=0;
pub const C:u8=1;
pub const D:u8=2;
pub const BX:u8=3;
pub const SP:u8=4;
pub const BP:u8=5;
pub const SI:u8=6;
pub const DI:u8=7;
pub const X:u8=8;
pub const Y:u8=9;
pub const LIMIT:u8=10;
pub const TABLE:u8=11;
pub const I:u8=12;
pub const N:u8=13;
pub const V:u8=14;
pub const PAGE:u8=15;
// The vector of typed instructions is bounded even when an unsupported
// operation or an overflowing expansion is presented. Fail closed at finish.
pub struct Tape {
    pub ins:[MachInst;512],
    pub n:usize,
    pub bad:bool,
}
spec fn patch(s:Seq<MachInst>,at:usize) -> Seq<MachInst> {
    match s[at as int] {
        Near(c,_)=>s.update(at as int,Near(c,s.len() as usize)),
        _=>s,
    }
}
impl Tape {
    pub open spec fn trace(&self) -> Seq<MachInst> { self.ins@.take(self.n as int) }

    pub fn new() -> (b:Self) ensures b.n==0, !b.bad, {
        Tape{ins:[Ud2;512],n:0,bad:false}
    }
    pub fn pos(&self) -> (n:usize) ensures n<=512, !self.bad && self.n<=512 ==> n==self.trace().len(), {
        if self.n>512 {512} else {self.n}
    }
    pub fn put(&mut self,xs:&[MachInst])
        ensures old(self).bad ==> final(self).bad,
            !old(self).bad && old(self).n+xs.len()<=512 ==> !final(self).bad,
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
    pub fn add1(&mut self,x0:MachInst)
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
    pub fn finish(&self) -> (out:Option<Chunk>)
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
pub fn reg(load:bool,d:u8,r:u8) -> (v:MachInst)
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
spec fn t_reduce_code(tape:Seq<MachInst>,kind:RedOp,d:u8,s:u8) -> Seq<MachInst> {
    let tape=match kind {
        RedOp::Add=>tape+seq![Rr(Add,d,s)],
        RedOp::Mul=>tape+seq![Mul(d,s)],
        RedOp::Xor=>tape+seq![Rr(Xor,d,s)],
        RedOp::Or=>tape+seq![Rr(Or,d,s)],
        RedOp::And=>tape+seq![Rr(And,d,s)],
        RedOp::MinS=>tape+seq![Rr(Cmp,s,d),MoveIf(Less,d,s)],
        RedOp::MaxS=>tape+seq![Rr(Cmp,s,d),MoveIf(Greater,d,s)],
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
        RedOp::MinS=>b.add2(Rr(Cmp,s,d),MoveIf(Less,d,s)),
        RedOp::MaxS=>b.add2(Rr(Cmp,s,d),MoveIf(Greater,d,s)),
    }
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

pub open spec fn ptr_off(r:u8) -> u32 {
    (if r<16 {8*r} else {136+8*r}) as u32
}
pub open spec fn len_off(r:u8) -> u32 {
    (if r<16 {136+8*r} else {264+8*r}) as u32
}
pub proof fn lemma_ctx(r:u8)
    requires r<32,
    ensures r<16 ==> ptr_off(r)==8*r && len_off(r)==136+8*r,
        r>=16 ==> ptr_off(r)==264+8*(r-16) && len_off(r)==392+8*(r-16),
        ptr_off(r)+8<=len_off(r), len_off(r)+8<=520,
{}
pub fn ptr(r:u8) -> (v:u32) ensures v==ptr_off(r)
{ if r<16 {8*(r as u32)} else {136+8*(r as u32)} }
pub fn len(r:u8) -> (v:u32) ensures v==len_off(r)
{ if r<16 {136+8*(r as u32)} else {264+8*(r as u32)} }
pub open spec fn active_off(r:u8) -> u32 { (272+8*r) as u32 }
pub fn active(r:u8) -> (v:u32) ensures v==active_off(r)
{ ACTIVE_OFFSET + 8*(r as u32) }
pub open spec fn access(l:&LayoutV3,r:u8,store:bool,v:u8,b:u8,x:u8) -> MachInst {
    match block_ir_v3::spec_ty(l,r) {
        I64=>At(store,v,b,x), U32=>Dword(store,v,b,x), U8=>Byte(store,v,b,x),
    }
}
pub fn at(l:&LayoutV3,r:u8,store:bool,v:u8,b:u8,x:u8) -> (a:MachInst)
    ensures a==access(l,r,store,v,b,x),
{
    match block_ir_v3::ty(l,r) {
        I64=>At(store,v,b,x), U32=>Dword(store,v,b,x), U8=>Byte(store,v,b,x),
    }
}

#[verifier::opaque]
spec fn t_bound(tape:Seq<MachInst>,d:u8,r:u8) -> Seq<MachInst> {
    let tape=tape+seq![Mem(false,d,PAGE,active_off(r)),Mem(false,BX,C,len_off(r)),Rr(Cmp,d,BX),MoveIf(AboveEq,d,BX)];
    tape
}
fn bound(b:&mut Tape,d:u8,r:u8)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_bound(old(b).trace(),d,r)),
{
    reveal(t_bound);
    b.add4(Mem(false,d,PAGE,active(r)),Mem(false,BX,C,len(r)),Rr(Cmp,d,BX),MoveIf(AboveEq,d,BX));
}

// A mapped zero-length column still owns one page. Read element zero
// on a miss and replace the value under the same flags. MOV preserves flags.

#[verifier::opaque]
spec fn t_operand(tape:Seq<MachInst>,l:&LayoutV3,d:u8,v:Source,pad:i64) -> Seq<MachInst> {
    let tape=match v {
        Source::Reg(r)=>{
            let tape=tape+seq![sreg(true,d,r)];
            tape
        },
        Source::Imm(x)=>{
            let tape=tape+seq![Lit(d,x)];
            tape
        },
        Source::Len(r)=>{
            let tape=t_bound(tape,d,r);
            tape
        },
        Source::Row=>{
            let tape=tape+seq![Rr(Mov,d,I)];
            tape
        },
        Source::Col(r)=>{
            let tape=t_bound(tape,SI,r);
            let tape=tape+seq![Mem(false,X,C,ptr_off(r)),Lit(BX,0),Rr(Mov,Y,I),Rr(Cmp,I,SI),MoveIf(AboveEq,Y,BX),access(l,r,false,d,X,Y),Lit(BX,pad),MoveIf(AboveEq,d,BX)];
            tape
        },
    };
    tape
}
fn operand(b:&mut Tape,l:&LayoutV3,d:u8,v:Source,pad:i64)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_operand(old(b).trace(),l,d,v,pad)),
{
    reveal(t_operand);
    match v {
        Source::Reg(r)=>{
            b.add1(reg(true,d,r));
        },
        Source::Imm(x)=>{
            b.add1(Lit(d,x));
        },
        Source::Len(r)=>{
            bound(b,d,r);
        },
        Source::Row=>{
            b.add1(Rr(Mov,d,I));
        },
        Source::Col(r)=>{
            bound(b,SI,r);
            b.put(&[Mem(false,X,C,ptr(r)),Lit(BX,0),Rr(Mov,Y,I),Rr(Cmp,I,SI),MoveIf(AboveEq,Y,BX),at(l,r,false,d,X,Y),Lit(BX,pad),MoveIf(AboveEq,d,BX)]);
        },
    };
}

#[verifier::opaque]
spec fn t_output(tape:Seq<MachInst>,l:&LayoutV3,d:u8,v:u8,i:u8) -> Seq<MachInst> {
    let tape=tape+seq![Mem(false,X,C,ptr_off(d)),access(l,d,true,v,X,i)];
    tape
}
fn output(b:&mut Tape,l:&LayoutV3,d:u8,v:u8,i:u8)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_output(old(b).trace(),l,d,v,i)),
{
    reveal(t_output);
    b.add2(Mem(false,X,C,ptr(d)),at(l,d,true,v,X,i));
}

// Open the checked span before either column is fetched. A scatter's
// value column and its index column both use a padded row lookup.
spec fn t_open_window(tape:Seq<MachInst>,r:u8) -> Seq<MachInst> {
    t_bound(tape,LIMIT,r)+seq![Mem(false,TABLE,C,ptr_off(r))]
}
fn open_window(b:&mut Tape,r:u8)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_open_window(old(b).trace(),r)),
{
    bound(b,LIMIT,r);
    b.add1(Mem(false,TABLE,C,ptr(r)));
}

#[verifier::opaque]
spec fn t_indexed(tape:Seq<MachInst>,l:&LayoutV3,r:u8,x:Source) -> Seq<MachInst> {
    let tape=t_operand(tape,l,A,x,-1i64);
    let tape=tape+seq![Lit(BX,0),Rr(Mov,Y,A),Rr(Cmp,A,LIMIT),MoveIf(AboveEq,Y,BX),access(l,r,false,BP,TABLE,Y)];
    tape
}
fn indexed(b:&mut Tape,l:&LayoutV3,r:u8,x:Source)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_indexed(old(b).trace(),l,r,x)),
{
    reveal(t_indexed);
    operand(b,l,A,x,-1i64);
    b.add5(Lit(BX,0),Rr(Mov,Y,A),Rr(Cmp,A,LIMIT),MoveIf(AboveEq,Y,BX),at(l,r,false,BP,TABLE,Y));
}

#[verifier::opaque]
spec fn t_swap(tape:Seq<MachInst>,l:&LayoutV3,r:u8,x:u8,y:u8) -> Seq<MachInst> {
    let tape=t_bound(tape,LIMIT,r);
    let tape=tape+seq![Mem(false,TABLE,C,ptr_off(r)),sreg(true,A,x),sreg(true,D,y),Rr(Mov,X,A),Rr(Mov,Y,D),Lit(BX,0),Rr(Cmp,A,LIMIT),MoveIf(AboveEq,X,BX),MoveIf(AboveEq,Y,BX),Rr(Cmp,D,LIMIT),MoveIf(AboveEq,X,BX),MoveIf(AboveEq,Y,BX),access(l,r,false,A,TABLE,X),access(l,r,false,D,TABLE,Y),access(l,r,true,D,TABLE,X),access(l,r,true,A,TABLE,Y)];
    tape
}
fn swap(b:&mut Tape,l:&LayoutV3,r:u8,x:u8,y:u8)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_swap(old(b).trace(),l,r,x,y)),
{
    reveal(t_swap);
    bound(b,LIMIT,r);
    b.put(&[Mem(false,TABLE,C,ptr(r)),reg(true,A,x),reg(true,D,y),Rr(Mov,X,A),Rr(Mov,Y,D),Lit(BX,0),Rr(Cmp,A,LIMIT),MoveIf(AboveEq,X,BX),MoveIf(AboveEq,Y,BX),Rr(Cmp,D,LIMIT),MoveIf(AboveEq,X,BX),MoveIf(AboveEq,Y,BX),at(l,r,false,A,TABLE,X),at(l,r,false,D,TABLE,Y),at(l,r,true,D,TABLE,X),at(l,r,true,A,TABLE,Y)]);
}

#[verifier::opaque]
spec fn t_scatter(tape:Seq<MachInst>,l:&LayoutV3,d:u8,x:u8,v:Source,op:Option<RedOp>,prev:Option<u8>) -> Seq<MachInst> {
    let tape=t_open_window(tape,d);
    let tape=match op {
        Some(k)=>{
            let tape=t_operand(tape,l,D,v,spec_red_identity(k));
            tape
        },
        None=>{
            let tape=t_operand(tape,l,D,v,0);
            tape
        },
    };
    let tape=t_indexed(tape,l,d,Source::Col(x));
    let tape=if let Some(k)=op {
        let tape=t_reduce_code(tape,k,D,BP);
        tape
    } else {
        tape
    };
    let tape=tape+seq![Rr(Cmp,A,LIMIT),MoveIf(AboveEq,D,BP),access(l,d,true,D,TABLE,Y)];
    let tape=if let Some(p)=prev {
        let tape=tape+seq![Lit(BX,-1i64),MoveIf(AboveEq,BP,BX),Rr(Cmp,I,V)];
        let omit=tape.len() as usize; let tape=tape.push(Near(AboveEq,0));
        let tape=t_output(tape,l,p,BP,I);
        let tape=patch(tape,omit);
        tape
    } else {
        tape
    };
    tape
}
fn scatter(b:&mut Tape,l:&LayoutV3,d:u8,x:u8,v:Source,op:Option<RedOp>,prev:Option<u8>)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_scatter(old(b).trace(),l,d,x,v,op,prev)),
{
    reveal(t_scatter);
    open_window(b,d);
    match op {
        Some(k)=>{
            operand(b,l,D,v,red_identity(k));
        },
        None=>{
            operand(b,l,D,v,0);
        },
    };
    indexed(b,l,d,Source::Col(x));
    if let Some(k)=op {
        reduce_code(b,k,D,BP);
    }
    b.add3(Rr(Cmp,A,LIMIT),MoveIf(AboveEq,D,BP),at(l,d,true,D,TABLE,Y));
    if let Some(p)=prev {
        b.add3(Lit(BX,-1i64),MoveIf(AboveEq,BP,BX),Rr(Cmp,I,V));
        let omit=b.jump(AboveEq);
        output(b,l,p,BP,I);
        b.bind(omit);
    }
}

#[verifier::opaque]
spec fn t_assign(tape:Seq<MachInst>,l:&LayoutV3,vector:bool,d:u8,op:Calc,x:Source,y:Source,z:Source) -> Seq<MachInst> {
    let tape=t_operand(tape,l,A,x,0);
    let tape=match op {
        Calc::One(u)=>{
            let tape=t_unary(tape,u);
            tape
        },
        Calc::Two(k)=>{
            let tape=t_operand(tape,l,D,y,0);
            let tape=t_binary(tape,k,None);
            tape
        },
        Calc::Choose=>{
            let tape=t_operand(tape,l,D,y,0);
            let tape=t_operand(tape,l,BP,z,0);
            let tape=tape+seq![Imm(Cmp,A,0),Cmov(false,D,BP),Rr(Mov,A,D)];
            tape
        },
    };
    let tape=tape+seq![Stack(false,C,64)];
    let tape=if vector {
        let tape=t_output(tape,l,d,A,I);
        tape
    } else {
        let tape=tape+seq![sreg(false,A,d)];
        tape
    };
    tape
}
fn assign(b:&mut Tape,l:&LayoutV3,vector:bool,d:u8,op:Calc,x:Source,y:Source,z:Source)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_assign(old(b).trace(),l,vector,d,op,x,y,z)),
{
    reveal(t_assign);
    operand(b,l,A,x,0);
    match op {
        Calc::One(u)=>{
            unary(b,u);
        },
        Calc::Two(k)=>{
            operand(b,l,D,y,0);
            binary(b,k,None);
        },
        Calc::Choose=>{
            operand(b,l,D,y,0);
            operand(b,l,BP,z,0);
            b.add3(Imm(Cmp,A,0),Cmov(false,D,BP),Rr(Mov,A,D));
        },
    };
    b.add1(Stack(false,C,64));
    if vector {
        output(b,l,d,A,I);
    } else {
        b.add1(reg(false,A,d));
    };
}

#[verifier::opaque]
spec fn t_body(tape:Seq<MachInst>,l:&LayoutV3,k:Kernel) -> Seq<MachInst> {
    let tape=match k {
        Assign(v,d,op,x,y,z)=>{
            let tape=t_assign(tape,l,v,d,op,x,y,z);
            tape
        },
        Compare(d,x,y,op)=>{
            let tape=t_assign(tape,l,true,d,Calc::Two(op),Source::Col(x),Source::Col(y),block_ir_v3::ZERO);
            tape
        },
        Export(r)=>{
            let tape=tape+seq![sreg(true,A,r),Mem(true,A,PAGE,0)];
            tape
        },
        Load(d,t,x)=>{
            let tape=t_open_window(tape,t);
            let tape=t_indexed(tape,l,t,Source::Reg(x));
            let tape=tape+seq![MoveIf(AboveEq,BP,BX),sreg(false,BP,d)];
            tape
        },
        Store(t,x,v)=>{
            let tape=t_open_window(tape,t);
            let tape=t_indexed(tape,l,t,Source::Reg(x));
            let tape=tape+seq![sreg(true,D,v),MoveIf(AboveEq,D,BP),access(l,t,true,D,TABLE,Y)];
            tape
        },
        Exchange(t,x,y)=>{
            let tape=t_swap(tape,l,t,x,y);
            tape
        },
        Read(d,t,x)=>{
            let tape=t_open_window(tape,t);
            let tape=t_indexed(tape,l,t,Source::Col(x));
            let tape=tape+seq![MoveIf(AboveEq,BP,BX)];
            let tape=t_output(tape,l,d,BP,I);
            tape
        },
        Write(d,x,v,op,p)=>{
            let tape=t_scatter(tape,l,d,x,v,op,p);
            tape
        },
        Fold(_,a,op)=>{
            let tape=t_operand(tape,l,A,Source::Col(a),0);
            let tape=t_reduce_code(tape,op,V,A);
            let tape=tape+seq![Stack(false,C,64)];
            tape
        },
        Filter(d,a,mask,_)=>{
            let tape=t_operand(tape,l,D,Source::Col(mask),0);
            let tape=t_operand(tape,l,A,Source::Col(a),0);
            let tape=t_bound(tape,SI,d);
            let tape=tape+seq![Imm(Cmp,D,0)];
            let no=tape.len() as usize; let tape=tape.push(Near(Eq,0));
            let tape=tape+seq![Rr(Cmp,V,SI)];
            let full=tape.len() as usize; let tape=tape.push(Near(AboveEq,0));
            let tape=t_output(tape,l,d,A,V);
            let tape=tape+seq![Imm(Add,V,1)];
            let tape=patch(tape,full);
            let tape=patch(tape,no);
            tape
        },
        Prefix(d,a,op,incl,_)=>{
            let tape=t_operand(tape,l,A,Source::Col(a),spec_red_identity(op));
            let tape=tape+seq![Rr(Mov,D,V)];
            let tape=t_reduce_code(tape,op,V,A);
            let tape=tape+seq![Stack(false,C,64)];
            let tape=if incl {
                let tape=tape+seq![Rr(Mov,D,V)];
                tape
            } else {
                tape
            };
            let tape=tape+seq![Lit(BX,spec_red_identity(op)),Rr(Cmp,I,SI),MoveIf(AboveEq,D,BX)];
            let tape=t_output(tape,l,d,D,I);
            tape
        },
    };
    tape
}
fn body(b:&mut Tape,l:&LayoutV3,k:Kernel)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_body(old(b).trace(),l,k)),
{
    reveal(t_body);
    match k {
        Assign(v,d,op,x,y,z)=>{
            assign(b,l,v,d,op,x,y,z);
        },
        Compare(d,x,y,op)=>{
            assign(b,l,true,d,Calc::Two(op),Source::Col(x),Source::Col(y),block_ir_v3::ZERO);
        },
        Export(r)=>{
            b.add2(reg(true,A,r),Mem(true,A,PAGE,0));
        },
        Load(d,t,x)=>{
            open_window(b,t);
            indexed(b,l,t,Source::Reg(x));
            b.add2(MoveIf(AboveEq,BP,BX),reg(false,BP,d));
        },
        Store(t,x,v)=>{
            open_window(b,t);
            indexed(b,l,t,Source::Reg(x));
            b.add3(reg(true,D,v),MoveIf(AboveEq,D,BP),at(l,t,true,D,TABLE,Y));
        },
        Exchange(t,x,y)=>{
            swap(b,l,t,x,y);
        },
        Read(d,t,x)=>{
            open_window(b,t);
            indexed(b,l,t,Source::Col(x));
            b.add1(MoveIf(AboveEq,BP,BX));
            output(b,l,d,BP,I);
        },
        Write(d,x,v,op,p)=>{
            scatter(b,l,d,x,v,op,p);
        },
        Fold(_,a,op)=>{
            operand(b,l,A,Source::Col(a),0);
            reduce_code(b,op,V,A);
            b.add1(Stack(false,C,64));
        },
        Filter(d,a,mask,_)=>{
            operand(b,l,D,Source::Col(mask),0);
            operand(b,l,A,Source::Col(a),0);
            bound(b,SI,d);
            b.add1(Imm(Cmp,D,0));
            let no=b.jump(Eq);
            b.add1(Rr(Cmp,V,SI));
            let full=b.jump(AboveEq);
            output(b,l,d,A,V);
            b.add1(Imm(Add,V,1));
            b.bind(full);
            b.bind(no);
        },
        Prefix(d,a,op,incl,_)=>{
            operand(b,l,A,Source::Col(a),red_identity(op));
            b.add1(Rr(Mov,D,V));
            reduce_code(b,op,V,A);
            b.add1(Stack(false,C,64));
            if incl {
                b.add1(Rr(Mov,D,V));
            }
            b.add3(Lit(BX,red_identity(op)),Rr(Cmp,I,SI),MoveIf(AboveEq,D,BX));
            output(b,l,d,D,I);
        },
    };
}

#[verifier::opaque]
spec fn t_vector(tape:Seq<MachInst>,l:&LayoutV3,k:Kernel,r:u8,rev:bool) -> Seq<MachInst> {
    let tape=t_bound(tape,N,r);
    let tape=tape+seq![Lit(V,block_ir_v3::spec_start(k))];
    let tape=if let Write(_,_,_,_,Some(p))=k {
        let tape=t_bound(tape,V,p);
        let tape=tape+seq![Rr(Cmp,N,V),MoveIf(Below,N,V)];
        tape
    } else {
        tape
    };
    let tape=if rev {
        let tape=tape+seq![Rr(Mov,I,N)];
        tape
    } else {
        tape
    };
    let top=tape.len() as usize;
    let tape=if rev {
        let tape=tape+seq![Imm(Cmp,I,0)];
        let unused=tape.len() as usize; let tape=tape.push(Near(Eq,0));
        let tape=tape+seq![Imm(Sub,I,1)];
        let tape=t_body(tape,l,k);
        let tape=tape+seq![Near(Always,top)];
        let tape=patch(tape,unused);
        tape
    } else {
        let tape=tape+seq![Rr(Cmp,I,N)];
        let exit=tape.len() as usize; let tape=tape.push(Near(AboveEq,0));
        let tape=t_body(tape,l,k);
        let tape=tape+seq![Imm(Add,I,1),Near(Always,top)];
        let tape=patch(tape,exit);
        tape
    };
    let tape=match k {
        Filter(d,_,_,regno)=>{
            let tape=tape+seq![sreg(false,V,regno),Mem(true,V,PAGE,active_off(d))];
            tape
        },
        Fold(regno,_,_)=>{
            let tape=tape+seq![sreg(false,V,regno)];
            tape
        },
        _=>{
            tape
        },
    };
    tape
}
fn vector(b:&mut Tape,l:&LayoutV3,k:Kernel,r:u8,rev:bool)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_vector(old(b).trace(),l,k,r,rev)),
{
    reveal(t_vector);
    bound(b,N,r);
    b.add1(Lit(V,block_ir_v3::start(k)));
    if let Write(_,_,_,_,Some(p))=k {
        bound(b,V,p);
        b.add2(Rr(Cmp,N,V),MoveIf(Below,N,V));
    }
    if rev {
        b.add1(Rr(Mov,I,N));
    }
    let top=b.pos();
    if rev {
        b.add1(Imm(Cmp,I,0));
        let unused=b.jump(Eq);
        b.add1(Imm(Sub,I,1));
        body(b,l,k);
        b.add1(Near(Always,top));
        b.bind(unused);
    } else {
        b.add1(Rr(Cmp,I,N));
        let exit=b.jump(AboveEq);
        body(b,l,k);
        b.add2(Imm(Add,I,1),Near(Always,top));
        b.bind(exit);
    };
    match k {
        Filter(d,_,_,regno)=>{
            b.add2(reg(false,V,regno),Mem(true,V,PAGE,active(d)));
        },
        Fold(regno,_,_)=>{
            b.add1(reg(false,V,regno));
        },
        _=>{

        },
    };
}

#[verifier::opaque]
pub closed spec fn t_lower(tape:Seq<MachInst>,l:&LayoutV3,k:Kernel) -> Seq<MachInst> {
    let tape=match k {
        Assign(true,r,_,_,_,_) | Compare(r,_,_,_) | Read(r,_,_) | Filter(_,r,_,_) | Fold(_,r,_) | Write(_,r,_,_,_)=>{
            let tape=t_vector(tape,l,k,r,false);
            tape
        },
        Prefix(r,_,_,_,rev)=>{
            let tape=t_vector(tape,l,k,r,rev);
            tape
        },
        _=>{
            let tape=t_body(tape,l,k);
            tape
        },
    };
    tape
}
pub fn lower(b:&mut Tape,l:&LayoutV3,k:Kernel)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==t_lower(old(b).trace(),l,k)),
{
    reveal(t_lower);
    match k {
        Assign(true,r,_,_,_,_) | Compare(r,_,_,_) | Read(r,_,_) | Filter(_,r,_,_) | Fold(_,r,_) | Write(_,r,_,_,_)=>{
            vector(b,l,k,r,false);
        },
        Prefix(r,_,_,_,rev)=>{
            vector(b,l,k,r,rev);
        },
        _=>{
            body(b,l,k);
        },
    };
}

pub closed spec fn machine(l:&LayoutV3,k:Kernel) -> Seq<MachInst> {
    t_epilogue(t_lower(t_prologue(Seq::empty()),l,k),None)
}
fn compile(l:&LayoutV3,o:OpV3) -> (out:Option<Chunk>)
    ensures out.is_some() ==> block_ir_v3::spec_op_wf_v3(l,o)
        && out.unwrap().image(machine(l,block_ir_v3::spec_decode(o)))
        && block_emit_v3_isa::accepted(out.unwrap().bytes()),
{
    if !block_ir_v3::check(l,o) {return None;}
    let mut b=Tape::new();
    assert(b.trace() =~= Seq::<MachInst>::empty());
    prologue(&mut b);
    lower(&mut b,l,block_ir_v3::decode(o));
    epilogue(&mut b,None);
    let out=b.finish();
    proof {
        if out.is_some() {
            reveal(machine);
            block_emit_v3_isa::lemma_image(out.unwrap(),b.trace());
        }
    }
    out
}


// Walk the final, relocated instruction stream. Each window starts at the
// R11 table pointer load and ends at its last memory access (or miss select).
// Require the actual R9 clamp and both R8/R9 pairs for a two-index exchange.
// No search for opcode bytes in immediate or displacement fields.
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Gate { Pass, Invalid, Missing, Branch }

fn windows(k:Kernel) -> u8 {
    match k {
        Load(..)|Read(..)=>1, Store(..)|Write(_,_,_,_,None)=>2,
        Write(_,_,_,_,Some(_))=>3, Exchange(..)=>4,
        Assign(..)|Compare(..)|Prefix(..)|Fold(..)|Filter(..)|Export(..)=>0,
    }
}
fn next_window(ops:&[OpV3],at:usize) -> (out:(usize,u8))
    requires at<=ops.len(),
    ensures out.0<=ops.len(),
{
    let mut i=at;
    while i<ops.len()
        invariant i<=ops.len(),
        decreases ops.len()-i,
    {
        let w=windows(block_ir_v3::decode(ops[i]));
        i+=1;
        if w!=0 {return (i,w);}
    }
    (i,0)
}
pub fn s1_v3(code:&[u8],ops:&[OpV3]) -> Gate {
    if code.len()<2 || code.len()>4096 {return Gate::Invalid;}
    let mut p=0usize;
    let mut cursor=0usize;
    let mut left=0u8;
    let mut kind=0u8;
    let mut cx=0usize;
    let mut cy=0usize;
    let mut term=false;
    while p<code.len()
        invariant p<=code.len()<=4096, cursor<=ops.len(),cx<=p,cy<=p,
        decreases code.len()-p,
    {
        let (n,end,_,target)=match validator_v2::decode_at_v2(code,p) {
            None=>return Gate::Invalid, Some(t)=>t,
        };
        term=end;
        let head=code[p];
        if n==7 && head==0x4c && code[p+1]==0x8b && code[p+2]==0x99 {
            if left!=0 {return Gate::Missing;}
            let (i,k)=next_window(ops,cursor);
            if k==0 {return Gate::Missing;}
            cursor=i; kind=k; left=k; cx=0; cy=0;
        } else if left!=0 {
            if target.is_some() {return Gate::Branch;}
            let cmov=n==4 && code[p+1]==15 && code[p+2]==0x43;
            if cmov && head==0x4c {
                if code[p+3]==0xc3 {cx+=1;}
                if code[p+3]==0xcb {cy+=1;}
            }
            let mem=(n==4 && (code[p+1]==0x89 || code[p+1]==0x8b || code[p+1]==0x88)
                    && code[p+2]&0xc7==4 && code[p+3]&7==3)
                || (n==5 && code[p+1]==15 && code[p+2]==0xb6
                    && code[p+3]&0xc7==4 && code[p+4]&7==3);
            if head&0xf1==0x41 && mem {
                if cy==0 || (kind==4 && (cx<2 || cy<2)) {return Gate::Missing;}
                if left==5 {return Gate::Missing;}
                if kind==1 || (kind==3 && left==2) {left=5;} else {left-=1;}
            } else if left==5 && cmov && head==0x48 && code[p+3]==0xeb {
                left=0;
            }
        }
        p+=n;
    }
    if !term || left!=0 || next_window(ops,cursor).1!=0 {Gate::Missing} else {Gate::Pass}
}

pub fn emit_v3(l:&LayoutV3,o:OpV3) -> (out:Option<Chunk>)
    ensures out.is_some() ==> block_ir_v3::spec_op_wf_v3(l,o)
        && out.unwrap().image(machine(l,block_ir_v3::spec_decode(o))) && block_emit_v3_isa::accepted(out.unwrap().bytes()),
{
    let c=compile(l,o)?;
    if !matches!(s1_v3(c.as_bytes(),&[o]),Gate::Pass) {return None;}
    Some(c)
}



// F4. Abstract row semantics. Arithmetic helpers below share the total
// scalar operations with the reference language. This is not a CPU model.
// Effects record logical changes, so a miss writing the old value to slot
// zero is elided. The concrete no-change case is proved separately.
use block_ir_v3::{Effect, Change, SKIP, REG, EXPORT, spec_addr, spec_norm, spec_ty,
    spec_word, spec_reg, spec_bound, spec_source, spec_cell, spec_store, spec_row,
    spec_decode, spec_finish, spec_start, spec_trips, spec_step_v3};
use block_ir_v1::{spec_eval_red,spec_eval_bin,spec_eval_un};

spec fn cmov(i:MachInst,a:i64,n:usize,keep:i64,take:i64) -> i64 {
    match i {
        MoveIf(AboveEq,_,_)=>if (a as u64)>=n {take} else {keep},
        MoveIf(Below,_,_)=>if (a as u64)<n {take} else {keep},
        _=>keep,
    }
}

proof fn unsigned_range(a:i64,n:usize)
    requires n<=4096,
    ensures ((a as u64)<n) == (0<=a<n), (n as i64) as int==n as int,
{
    let b=n as u64;
    assert(b<=4096u64 ==> (((a as u64)<b) == (0i64<=a && a<(b as i64)))) by(bit_vector);
}

// The data opcode selects the number of low bits to keep. A load and
// the corresponding store have the same effect on a logical column cell.
spec fn bits(i:MachInst,x:i64) -> i64 {
    match i {Byte(..)=>x as u8 as i64,Dword(..)=>x as u32 as i64,At(..)=>x,_=>0i64}
}
proof fn width_rule(l:&LayoutV3,r:u8,store:bool,v:u8,b:u8,x:u8,a:i64)
    ensures bits(access(l,r,store,v,b,x),a)==spec_norm(spec_ty(l,r),a),
        spec_norm(spec_ty(l,r),spec_norm(spec_ty(l,r),a))==spec_norm(spec_ty(l,r),a),
{ match spec_ty(l,r) {I64=>{},U8=>{},U32=>{}} }

#[verifier::opaque]
spec fn masked_load(l:&LayoutV3,m:Seq<i64>,t:u8,src:Source,a:i64,pad:i64) -> i64 {
    let code=t_indexed(Seq::empty(),l,t,src);
    let n=spec_bound(l,m,t);
    let j=cmov(code[code.len()-2],a,n,a,0);
    let value=bits(code.last(),spec_word(m,spec_addr(t,j)));
    cmov(MoveIf(AboveEq,BP,BX),a,n,value,pad)
}

proof fn load_rule(l:&LayoutV3,m:Seq<i64>,t:u8,src:Source,a:i64,pad:i64)
    ensures masked_load(l,m,t,src,a,pad)==spec_cell(l,m,t,a,pad),
{
    reveal(masked_load); reveal(t_indexed);
    unsigned_range(a,spec_bound(l,m,t));
    width_rule(l,t,false,BP,TABLE,Y,spec_word(m,spec_addr(t,a)));
    let code=t_indexed(Seq::empty(),l,t,src);
    assert(code[code.len()-2]==MoveIf(AboveEq,Y,BX));
    assert(code.last()==access(l,t,false,BP,TABLE,Y));
}

#[verifier::opaque]
spec fn masked_write(l:&LayoutV3,m:Seq<i64>,t:u8,a:i64,val:i64) -> Change {
    let n=spec_bound(l,m,t);
    let j=cmov(MoveIf(AboveEq,Y,BX),a,n,a,0);
    let prior=bits(access(l,t,false,BP,TABLE,Y),spec_word(m,spec_addr(t,j)));
    let v=cmov(MoveIf(AboveEq,D,BP),a,n,val,prior);
    if (a as u64)>=n {SKIP} else {(spec_addr(t,j),bits(access(l,t,true,D,TABLE,Y),v))}
}

proof fn write_rule(l:&LayoutV3,m:Seq<i64>,t:u8,a:i64,val:i64)
    ensures masked_write(l,m,t,a,val)==spec_store(l,m,t,a,val),
{
    reveal(masked_write);
    unsigned_range(a,spec_bound(l,m,t));
    width_rule(l,t,true,D,TABLE,Y,val);
}
proof fn lemma_miss_preserves_zero(l:&LayoutV3,t:u8,a:i64,n:usize,prior:i64,val:i64)
    requires n<=4096, a<0 || a>=n,
    ensures cmov(MoveIf(AboveEq,Y,BX),a,n,a,0)==0,
        bits(access(l,t,true,D,TABLE,Y),cmov(MoveIf(AboveEq,D,BP),a,n,val,
            bits(access(l,t,false,BP,TABLE,Y),prior)))==spec_norm(spec_ty(l,t),prior),
{
    unsigned_range(a,n);
    width_rule(l,t,false,BP,TABLE,Y,prior);
    width_rule(l,t,true,D,TABLE,Y,spec_norm(spec_ty(l,t),prior));
}

#[verifier::opaque]
pub closed spec fn pair(l:&LayoutV3,r:u8,x:u8,y:u8,a:i64,b:i64,n:usize) -> (i64,i64) {
    let s=t_swap(Seq::empty(),l,r,x,y);
    let i=s.len()-9;
    let u=cmov(s[i],a,n,a,0);
    let v=cmov(s[i+1],a,n,b,0);
    (cmov(s[i+3],b,n,u,0),cmov(s[i+4],b,n,v,0))
}
pub proof fn lemma_swap_clamps(l:&LayoutV3,r:u8,x:u8,y:u8,a:i64,b:i64,n:usize)
    requires n<=4096,
    ensures pair(l,r,x,y,a,b,n)==if 0<=a<n && 0<=b<n {(a,b)} else {(0i64,0i64)},
{
    reveal(pair); reveal(t_swap);
    unsigned_range(a,n); unsigned_range(b,n);
    let s=t_swap(Seq::empty(),l,r,x,y);
    let i=s.len()-9;
    assert(s[i]==MoveIf(AboveEq,X,BX) && s[i+1]==MoveIf(AboveEq,Y,BX));
    assert(s[i+3]==MoveIf(AboveEq,X,BX) && s[i+4]==MoveIf(AboveEq,Y,BX));
}

spec fn alu(op:Calc,a:i64,b:i64,c:i64) -> i64 {
    match op {
        Calc::Choose=>if a==0 {c} else {b},
        Calc::Two(k)=>spec_eval_bin(k,a,b),
        Calc::One(k)=>spec_eval_un(k,a),
    }
}

// Operation effects after address selection. Prefix and compact carry one
// accumulator. On a missing previous-value row preserve the -1 marker.
#[verifier::opaque]
pub closed spec fn machine_row(l:&LayoutV3,m:Seq<i64>,k:Kernel,i:i64,v:i64) -> Effect {
    match k {
        Assign(vector,d,op,a,b,c)=>{
            let out=alu(op,spec_source(l,m,a,i,0),spec_source(l,m,b,i,0),spec_source(l,m,c,i,0));
            (if vector {spec_store(l,m,d,i,out)} else {((REG+d) as usize,out)},SKIP,v)
        },
        Compare(d,a,b,op)=>(spec_store(l,m,d,i,alu(Calc::Two(op),spec_cell(l,m,a,i,0),
            spec_cell(l,m,b,i,0),0)),SKIP,v),
        Export(r)=>((EXPORT,spec_reg(m,r)),SKIP,v),
        Load(d,t,x)=>(((REG+d) as usize,masked_load(l,m,t,Source::Reg(x),spec_reg(m,x),0)),SKIP,v),
        Read(d,t,x)=>(spec_store(l,m,d,i,masked_load(l,m,t,Source::Col(x),spec_cell(l,m,x,i,-1i64),0)),SKIP,v),
        Store(t,x,r)=>(masked_write(l,m,t,spec_reg(m,x),spec_reg(m,r)),SKIP,v),
        Exchange(t,x,y)=>{
            let a=spec_reg(m,x); let b=spec_reg(m,y); let n=spec_bound(l,m,t);
            let (j,h)=pair(l,t,x,y,a,b,n);
            if (a as u64)>=n || (b as u64)>=n {(SKIP,SKIP,v)}
            else {(spec_store(l,m,t,j,spec_cell(l,m,t,h,0)),spec_store(l,m,t,h,spec_cell(l,m,t,j,0)),v)}
        },
        Write(d,x,val,op,prev)=>{
            let j=spec_cell(l,m,x,i,-1i64);
            let old_value=masked_load(l,m,d,Source::Col(x),j,-1i64);
            let next=match op {
                Some(r)=>spec_eval_red(r,spec_source(l,m,val,i,spec_red_identity(r)),old_value),
                None=>spec_source(l,m,val,i,0),
            };
            let rec=match prev {Some(p)=>spec_store(l,m,p,i,old_value),None=>SKIP};
            (masked_write(l,m,d,j,next),rec,0i64)
        },
        Fold(_,a,op)=>(SKIP,SKIP,spec_eval_red(op,v,spec_cell(l,m,a,i,0))),
        Filter(d,a,b,_)=>{
            if spec_cell(l,m,b,i,0)==0 || v>=spec_bound(l,m,d) as i64 {(SKIP,SKIP,v)}
            else {(spec_store(l,m,d,v,spec_cell(l,m,a,i,0)),SKIP,v.wrapping_add(1))}
        },
        Prefix(d,a,op,incl,rev)=>{
            let j=if rev {(spec_bound(l,m,d) as i64).wrapping_sub(1).wrapping_sub(i)} else {i};
            let z=spec_red_identity(op);
            let next=spec_eval_red(op,v,spec_cell(l,m,a,j,z));
            let out=if incl {next} else {v};
            (spec_store(l,m,d,j,if j<spec_bound(l,m,a) as i64 {out} else {z}),SKIP,next)
        },
    }
}

pub proof fn lemma_row_refines(l:&LayoutV3,m:Seq<i64>,k:Kernel,i:i64,v:i64)
    ensures machine_row(l,m,k,i,v)==spec_row(l,m,k,i,v),
{
    reveal(machine_row); reveal(spec_row);
    match k {
        Load(_,t,x)=>load_rule(l,m,t,Source::Reg(x),spec_reg(m,x),0),
        Read(_,t,x)=>load_rule(l,m,t,Source::Col(x),spec_cell(l,m,x,i,-1i64),0),
        Store(t,x,r)=>write_rule(l,m,t,spec_reg(m,x),spec_reg(m,r)),
        Exchange(t,x,y)=>{
            let n=spec_bound(l,m,t);
            unsigned_range(spec_reg(m,x),n);
            unsigned_range(spec_reg(m,y),n);
            lemma_swap_clamps(l,t,x,y,spec_reg(m,x),spec_reg(m,y),n);
        },
        Write(d,x,val,op,_)=>{
            reveal(block_ir_v3::spec_scatter);
            let j=spec_cell(l,m,x,i,-1i64);
            load_rule(l,m,d,Source::Col(x),j,-1i64);
            let z=spec_cell(l,m,d,j,-1i64);
            if let Some(r)=op {
                let a=spec_source(l,m,val,i,spec_red_identity(r));
                block_ir_v1::lemma_red_comm(r,a,z);
                write_rule(l,m,d,j,spec_eval_red(r,a,z));
            } else {write_rule(l,m,d,j,spec_source(l,m,val,i,0));}
        },
        _=>{},
    }
}

spec fn fold_rows(l:&LayoutV3,m:Seq<i64>,k:Kernel,n:int) -> (Seq<i64>,i64)
    decreases n,
{
    if n<=0 {(m,spec_start(k))} else {
        let (a,v)=fold_rows(l,m,k,n-1);
        let e=machine_row(l,a,k,(n-1) as i64,v);
        (block_ir_v3::apply(a,e),e.2)
    }
}
proof fn compose(l:&LayoutV3,m:Seq<i64>,k:Kernel,n:int)
    ensures fold_rows(l,m,k,n)==block_ir_v3::rows(l,m,k,n),
    decreases n,
{
    if n>0 {
        compose(l,m,k,n-1);
        let (a,v)=fold_rows(l,m,k,n-1);
        lemma_row_refines(l,a,k,(n-1) as i64,v);
    }
}

// The byte image selects a row model, as in F4. No statement here says
// that arbitrary x86 bytes execute like the mathematical fold.
pub closed spec fn row_step(l:&LayoutV3,m:Seq<i64>,o:OpV3) -> Option<Seq<i64>> {
    let k=spec_decode(o);
    if m.len()!=block_ir_v3::WORDS || !block_ir_v3::spec_op_wf_v3(l,o) {None} else {
        let (a,v)=fold_rows(l,m,k,spec_trips(l,m,k) as int);
        Some(block_ir_v3::apply(a,spec_finish(k,v)))
    }
}
pub proof fn lemma_packed_row(l:&LayoutV3,m:Seq<i64>,o:OpV3)
    ensures row_step(l,m,o)==spec_step_v3(l,m,o),
{
    reveal(row_step);
    let k=spec_decode(o);
    compose(l,m,k,spec_trips(l,m,k) as int);
}

pub closed spec fn execute_chunk(c:Chunk,l:&LayoutV3,m:Seq<i64>,k:Kernel) -> Option<Seq<i64>> {
    if !c.image(machine(l,k)) {None} else {
        let (a,v)=fold_rows(l,m,k,spec_trips(l,m,k) as int);
        Some(block_ir_v3::apply(a,spec_finish(k,v)))
    }
}
pub proof fn lemma_chunk_refines(c:Chunk,l:&LayoutV3,m:Seq<i64>,o:OpV3)
    requires m.len()==block_ir_v3::WORDS,block_ir_v3::spec_op_wf_v3(l,o),c.image(machine(l,spec_decode(o))),
    ensures block_emit_v3_isa::accepted(c.bytes()),
        execute_chunk(c,l,m,spec_decode(o))==spec_step_v3(l,m,o),
{
    reveal(execute_chunk);
    block_emit_v3_isa::lemma_image(c,machine(l,spec_decode(o)));
    compose(l,m,spec_decode(o),spec_trips(l,m,spec_decode(o)) as int);
}


impl Tape {
    // Only the prefix is observable through trace. Refill it in place.
    pub fn reset(&mut self,n:usize)
        ensures n<=512 ==> (!final(self).bad && final(self).n==n
                && final(self).trace() =~= Seq::new(n as nat,|_:int|Ud2)),
            n>512 ==> final(self).bad,
    {
        self.bad=n>512;
        self.n=0;
        if self.bad {return;}
        while self.n<n
            invariant !self.bad,self.n<=n<=512,
                forall|j:int| 0<=j<self.n ==> #[trigger] self.ins@[j]==Ud2,
            decreases n-self.n,
        {
            let k=self.n;
            self.ins[k]=Ud2;
            self.n=k+1;
        }
        assert(self.trace() =~= Seq::new(n as nat,|_:int|Ud2));
    }
}

}
