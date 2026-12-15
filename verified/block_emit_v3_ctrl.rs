//! Control lowering on the shared typed tape. Targets are instruction
//! numbers in the final frame. Assembly resolves them only after packing.
#![no_std]
extern crate block_ir_v1;
extern crate block_ir_v3;
extern crate block_emit_v3_isa;
extern crate block_emit_v3_ops;
extern crate validator_v2;
extern crate validator;
extern crate sha256;
use block_ir_v3::{Statement,LayoutV3,SortBy,Repeat,OpV3};
use block_emit_v3_isa::{MachInst,Shift,Alu::*,Cond::*,MachInst::*};
use block_emit_v3_ops::{Tape,A,C,D,SI,DI,X,Y,LIMIT,I,N,V,PAGE,ptr,ptr_off,access,at};
use vstd::prelude::*;

verus! {

// R12 must start at zero even after a vector op or a previous iteration.
pub open spec fn straight(a:Seq<MachInst>,l:&LayoutV3,o:OpV3) -> Seq<MachInst> {
    block_emit_v3_ops::t_lower(a+seq![Rr(Xor,I,I)],l,block_ir_v3::spec_decode(o))
}
fn append_op(b:&mut Tape,l:&LayoutV3,o:OpV3)
    ensures !final(b).bad && final(b).n<=512 ==> (!old(b).bad && old(b).n<=512
        && final(b).trace()==straight(old(b).trace(),l,o)),
{
    b.add1(Rr(Xor,I,I));
    block_emit_v3_ops::lower(b,l,block_ir_v3::decode(o));
}
pub open spec fn body(a:Seq<MachInst>,l:&LayoutV3,p:Seq<OpV3>,j:int) -> Seq<MachInst>
    decreases j,
{
    if j<=0 {a} else {straight(body(a,l,p,j-1),l,p[j-1])}
}

pub open spec fn head(t:Repeat,start:usize,exit:usize) -> Seq<MachInst> {
    seq![Lit(A,t.fuel as i64), Stack(true,A,80),
        Mem(false,A,PAGE,(16+8*t.cond_reg) as u32), Imm(Cmp,A,0), Near(Eq,exit),
        Stack(false,A,80), Imm(Cmp,A,0), Near(Ne,(start+11) as usize),
        Lit(A,1), Mem(true,A,PAGE,8), Near(Always,exit),
        Imm(Sub,A,1), Stack(true,A,80)]
}
// In the absence of a payload the tag supplies a valid length and base.
// Both unused four-instruction payload exchanges are bypassed.
pub closed spec fn heap_code(a:Seq<MachInst>,l:&LayoutV3,s:SortBy) -> Seq<MachInst> {
    let p=a.len() as usize;
    let payload=match s.payload {Some(r)=>r,None=>s.tag};
    a+seq![
        // +0 Reject mismatched dynamic lengths before the first store.
        Mem(false,N,PAGE,block_emit_v3_ops::active_off(s.key)), Mem(false,A,C,block_emit_v3_ops::len_off(s.key)), Rr(Cmp,A,N),
        Near(Below,(p+92) as usize), Mem(false,Y,PAGE,block_emit_v3_ops::active_off(s.tag)), Mem(false,A,C,block_emit_v3_ops::len_off(s.tag)),
        Rr(Cmp,A,Y), Near(Below,(p+92) as usize), Rr(Cmp,N,Y),
        Near(Ne,(p+92) as usize), Mem(false,Y,PAGE,block_emit_v3_ops::active_off(payload)), Mem(false,A,C,block_emit_v3_ops::len_off(payload)),
        Rr(Cmp,A,Y), Near(Below,(p+92) as usize), Rr(Cmp,N,Y),
        Near(Ne,(p+92) as usize), Mem(false,SI,C,ptr_off(s.key)), Mem(false,DI,C,ptr_off(s.tag)),
        Mem(false,X,C,ptr_off(payload)), Rr(Xor,I,I),
        // +20 Write every original index, including index zero at length one.
        Rr(Cmp,I,N), Near(AboveEq,(p+25) as usize), access(l,s.tag,true,I,DI,I),
        Imm(Add,I,1), Near(Always,(p+20) as usize),
        // +25 V is the number of internal nodes still to heapify. N is exclusive.
        Rr(Mov,V,N), Bits(Shift::Right,V,1),
        // +27 During construction, sift --V. Otherwise extract the maximum.
        Imm(Cmp,V,0), Near(Eq,(p+32) as usize), Imm(Sub,V,1),
        Rr(Mov,I,V), Near(Always,(p+49) as usize),
        // +32 Stop at one remaining element. Exchange the root with --N.
        Imm(Cmp,N,1), Near(Le,(p+92) as usize), Imm(Sub,N,1),
        Rr(Xor,I,I), access(l,s.key,false,A,SI,I), access(l,s.key,false,D,SI,N),
        access(l,s.key,true,D,SI,I), access(l,s.key,true,A,SI,N), access(l,s.tag,false,A,DI,I),
        access(l,s.tag,false,D,DI,N), access(l,s.tag,true,D,DI,I), access(l,s.tag,true,A,DI,N),
        if s.payload.is_some() {Rr(Mov,X,X)} else {Near(Always,(p+49) as usize)}, access(l,payload,false,A,X,I), access(l,payload,false,D,X,N),
        access(l,payload,true,D,X,I), access(l,payload,true,A,X,N),
        // +49 Parent I has children Y and LIMIT. A missing right child loses.
        Rr(Mov,Y,I), Rr(Add,Y,Y), Imm(Add,Y,1),
        Rr(Cmp,Y,N), Near(AboveEq,(p+27) as usize), Rr(Mov,LIMIT,Y),
        Imm(Add,LIMIT,1), Rr(Cmp,LIMIT,N), Near(AboveEq,(p+68) as usize),
        // +58 Compare left with right, breaking equal keys by original index.
        access(l,s.key,false,A,SI,Y), access(l,s.key,false,D,SI,LIMIT), Rr(Cmp,A,D),
        Near(Less,(p+67) as usize), Near(Greater,(p+68) as usize), access(l,s.tag,false,A,DI,Y),
        access(l,s.tag,false,D,DI,LIMIT), Rr(Cmp,A,D), Near(Ge,(p+68) as usize),
        // +67 Right is larger.
        Rr(Mov,Y,LIMIT),
        // +68 Stop if the parent dominates the larger child.
        access(l,s.key,false,A,SI,I), access(l,s.key,false,D,SI,Y), Rr(Cmp,A,D),
        Near(Less,(p+77) as usize), Near(Greater,(p+27) as usize), access(l,s.tag,false,A,DI,I),
        access(l,s.tag,false,D,DI,Y), Rr(Cmp,A,D), Near(Ge,(p+27) as usize),
        // +77 Swap all present columns. Continue one level lower.
        access(l,s.key,false,A,SI,I), access(l,s.key,false,D,SI,Y), access(l,s.key,true,D,SI,I),
        access(l,s.key,true,A,SI,Y), access(l,s.tag,false,A,DI,I), access(l,s.tag,false,D,DI,Y),
        access(l,s.tag,true,D,DI,I), access(l,s.tag,true,A,DI,Y), if s.payload.is_some() {Rr(Mov,X,X)} else {Near(Always,(p+90) as usize)},
        access(l,payload,false,A,X,I), access(l,payload,false,D,X,Y), access(l,payload,true,D,X,I),
        access(l,payload,true,A,X,Y),
        // +90 Move down.
        Rr(Mov,I,Y), Near(Always,(p+49) as usize),
    ]
}
fn append_heap(b:&mut Tape,l:&LayoutV3,s:SortBy)
    requires !old(b).bad,old(b).n<=512,
    ensures !final(b).bad ==> final(b).n<=512 && final(b).trace()==heap_code(old(b).trace(),l,s),
{
    let p=b.pos();
    let payload=match s.payload {Some(r)=>r,None=>s.tag};
    b.put(&[
        // +0 Reject mismatched dynamic lengths before the first store.
        Mem(false,N,PAGE,block_emit_v3_ops::active(s.key)), Mem(false,A,C,block_emit_v3_ops::len(s.key)), Rr(Cmp,A,N),
        Near(Below,p+92), Mem(false,Y,PAGE,block_emit_v3_ops::active(s.tag)), Mem(false,A,C,block_emit_v3_ops::len(s.tag)),
        Rr(Cmp,A,Y), Near(Below,p+92), Rr(Cmp,N,Y),
        Near(Ne,p+92), Mem(false,Y,PAGE,block_emit_v3_ops::active(payload)), Mem(false,A,C,block_emit_v3_ops::len(payload)),
        Rr(Cmp,A,Y), Near(Below,p+92), Rr(Cmp,N,Y),
        Near(Ne,p+92), Mem(false,SI,C,ptr(s.key)), Mem(false,DI,C,ptr(s.tag)),
        Mem(false,X,C,ptr(payload)), Rr(Xor,I,I),
        // +20 Write every original index, including index zero at length one.
        Rr(Cmp,I,N), Near(AboveEq,p+25), at(l,s.tag,true,I,DI,I),
        Imm(Add,I,1), Near(Always,p+20),
        // +25 V is the number of internal nodes still to heapify. N is exclusive.
        Rr(Mov,V,N), Bits(Shift::Right,V,1),
        // +27 During construction, sift --V. Otherwise extract the maximum.
        Imm(Cmp,V,0), Near(Eq,p+32), Imm(Sub,V,1),
        Rr(Mov,I,V), Near(Always,p+49),
        // +32 Stop at one remaining element. Exchange the root with --N.
        Imm(Cmp,N,1), Near(Le,p+92), Imm(Sub,N,1),
        Rr(Xor,I,I), at(l,s.key,false,A,SI,I), at(l,s.key,false,D,SI,N),
        at(l,s.key,true,D,SI,I), at(l,s.key,true,A,SI,N), at(l,s.tag,false,A,DI,I),
        at(l,s.tag,false,D,DI,N), at(l,s.tag,true,D,DI,I), at(l,s.tag,true,A,DI,N),
        if s.payload.is_some() {Rr(Mov,X,X)} else {Near(Always,p+49)}, at(l,payload,false,A,X,I), at(l,payload,false,D,X,N),
        at(l,payload,true,D,X,I), at(l,payload,true,A,X,N),
        // +49 Parent I has children Y and LIMIT. A missing right child loses.
        Rr(Mov,Y,I), Rr(Add,Y,Y), Imm(Add,Y,1),
        Rr(Cmp,Y,N), Near(AboveEq,p+27), Rr(Mov,LIMIT,Y),
        Imm(Add,LIMIT,1), Rr(Cmp,LIMIT,N), Near(AboveEq,p+68),
        // +58 Compare left with right, breaking equal keys by original index.
        at(l,s.key,false,A,SI,Y), at(l,s.key,false,D,SI,LIMIT), Rr(Cmp,A,D),
        Near(Less,p+67), Near(Greater,p+68), at(l,s.tag,false,A,DI,Y),
        at(l,s.tag,false,D,DI,LIMIT), Rr(Cmp,A,D), Near(Ge,p+68),
        // +67 Right is larger.
        Rr(Mov,Y,LIMIT),
        // +68 Stop if the parent dominates the larger child.
        at(l,s.key,false,A,SI,I), at(l,s.key,false,D,SI,Y), Rr(Cmp,A,D),
        Near(Less,p+77), Near(Greater,p+27), at(l,s.tag,false,A,DI,I),
        at(l,s.tag,false,D,DI,Y), Rr(Cmp,A,D), Near(Ge,p+27),
        // +77 Swap all present columns. Continue one level lower.
        at(l,s.key,false,A,SI,I), at(l,s.key,false,D,SI,Y), at(l,s.key,true,D,SI,I),
        at(l,s.key,true,A,SI,Y), at(l,s.tag,false,A,DI,I), at(l,s.tag,false,D,DI,Y),
        at(l,s.tag,true,D,DI,I), at(l,s.tag,true,A,DI,Y), if s.payload.is_some() {Rr(Mov,X,X)} else {Near(Always,p+90)},
        at(l,payload,false,A,X,I), at(l,payload,false,D,X,Y), at(l,payload,true,D,X,I),
        at(l,payload,true,A,X,Y),
        // +90 Move down.
        Rr(Mov,I,Y), Near(Always,p+49),
    ]);
    proof {reveal(heap_code);}
}


// R3 is a property of compiler instructions in the scalar/context ABI.
// Every ordinary store uses a data-column base or an aligned scalar slot
// outside the flag. No ordinary edge enters a loop header or a sibling.
pub open spec fn ordinary(i:MachInst,start:int,end:int) -> bool {
    match i {
        Near(_,j)|Short(_,j)=>start<=j<=end,
        Mem(true,_,base,disp)=>base==PAGE && (disp==0 || (16<=disp<=520 && disp%8==0)),
        At(true,_,b,_)|Byte(true,_,b,_)|Dword(true,_,b,_)=>b==SI || b==DI || b==X || b==block_emit_v3_ops::TABLE,
        Put32(..)|PutByte(..)|PutDword(..)|Stack(true,..)|Ud2=>false,
        _=>true,
    }
}
fn ordinary_inst(i:MachInst,start:usize,end:usize) -> (ok:bool)
    ensures ok==ordinary(i,start as int,end as int),
{
    match i {
        Near(_,j)|Short(_,j)=>start<=j && j<=end,
        Mem(true,_,base,disp)=>base==PAGE && (disp==0 || (16<=disp && disp<=520 && disp%8==0)),
        At(true,_,b,_)|Byte(true,_,b,_)|Dword(true,_,b,_)=>b==SI || b==DI || b==X || b==block_emit_v3_ops::TABLE,
        Put32(..)|PutByte(..)|PutDword(..)|Stack(true,..)|Ud2=>false,
        _=>true,
    }
}

pub open spec fn clean(xs:Seq<MachInst>,start:int) -> bool {
    forall|j:int| 0<=j<xs.len() ==> ordinary(#[trigger] xs[j],start,start+xs.len())
}
fn check_body(b:&Tape,start:usize) -> (ok:bool)
    requires start<=b.n<=512,
    ensures ok ==> clean(b.trace().skip(start as int),start as int),
{
    let mut i=start;
    while i<b.n
        invariant start<=i<=b.n<=512,
            forall|j:int| start<=j<i ==> ordinary(#[trigger] b.ins@[j],start as int,b.n as int),
        decreases b.n-i,
    {
        if !ordinary_inst(b.ins[i],start,b.n) {return false;}
        i+=1;
    }
    let ghost xs=b.trace().skip(start as int);
    assert forall|j:int| 0<=j<xs.len() implies ordinary(#[trigger] xs[j],start as int,start+xs.len()) by {
        assert(xs[j]==b.ins@[start+j]);
    }
    true
}

// Padding reserves absolute instruction numbers only. None of it is copied.
pub open spec fn inner_start(s:Statement,start:int) -> int {
    start+if matches!(s,Statement::Loop(_)) {13int} else {0int}
}
pub open spec fn inner(l:&LayoutV3,s:Statement,start:int) -> Seq<MachInst> {
    let a=Seq::new(start as nat,|_:int|Ud2);
    let full=match s {
        Statement::Straight(o)=>straight(a,l,o),
        Statement::Loop(t)=>body(a,l,t.body@,t.body@.len() as int),
        Statement::Sort(t)=>heap_code(a,l,t),
    };
    full.skip(start)
}
pub closed spec fn code(l:&LayoutV3,s:Statement,start:int) -> Seq<MachInst> {
    let xs=inner(l,s,inner_start(s,start));
    match s {
        Statement::Loop(t)=>head(t,start as usize,(start+14+xs.len()) as usize)
            +xs+seq![Near(Always,(start+2) as usize)],
        _=>xs,
    }
}
pub closed spec fn certified(l:&LayoutV3,s:Statement,start:int) -> bool {
    let p=inner_start(s,start);
    let xs=inner(l,s,p);
    block_ir_v3::control_wf(l,s) && 0<=start<=p && xs.len()>0 && clean(xs,p) && start+code(l,s,start).len()<=512
}

// At instruction +9 the only incoming edge is fallthrough from Lit(A,1).
// It follows the nonzero condition and the failed fuel test. The next
// instruction jumps out. No body jump can bypass either test.
pub proof fn lemma_r3(l:&LayoutV3,s:Statement,start:int,j:int)
    requires certified(l,s,start),0<=j<code(l,s,start).len(),
    ensures ({
        let xs=code(l,s,start);
        &&& ((match xs[j] {Mem(true,_,15,8)=>true,_=>false}) <==> (matches!(s,Statement::Loop(_)) && j==9))
        &&& matches!(s,Statement::Loop(_)) ==> (
            xs[4]==Near(Eq,(start+xs.len()) as usize) &&
            xs[6]==Imm(Cmp,A,0) && xs[7]==Near(Ne,(start+11) as usize) &&
            xs[8]==Lit(A,1) && xs[9]==Mem(true,A,PAGE,8) &&
            xs[10]==Near(Always,(start+xs.len()) as usize) &&
            match block_emit_v3_isa::target(xs[j]) {Some(k)=>k==start+2 || k>=start+11,None=>true})
    }),
{
    reveal(certified); reveal(code);
    let p=inner_start(s,start);
    let a=inner(l,s,p);
    let xs=code(l,s,start);
    if let Statement::Loop(t)=s {
        if j<13 {
            assert(xs[j]==head(t,start as usize,(start+xs.len()) as usize)[j]);
        } else if j<13+a.len() {
            assert(xs[j]==a[j-13]);
            assert(ordinary(a[j-13],p,p+a.len()));
        }
    } else {assert(ordinary(a[j],p,p+a.len()));}
}

fn append_body(b:&mut Tape,l:&LayoutV3,t:Repeat)
    requires !old(b).bad,old(b).n<=512,
    ensures !final(b).bad && final(b).n<=512 ==>
        final(b).trace()==body(old(b).trace(),l,t.body@,t.body@.len() as int),
{
    let mut j=0usize;
    while j<t.body.len()
        invariant j<=t.body.len(),
            !b.bad && b.n<=512 ==> b.trace()==body(old(b).trace(),l,t.body@,j as int),
        decreases t.body.len()-j,
    {
        append_op(b,l,t.body[j]);
        if b.bad {return;}
        j+=1;
    }
}

// Construct on a separate tape. Reject the whole statement on overflow.
// Only after checking it do we append the exact, unpadded trace.
pub fn append(b:&mut Tape,l:&LayoutV3,s:Statement) -> (ok:bool)
    ensures ok ==> (!final(b).bad && final(b).n<=512 &&
        certified(l,s,old(b).n as int) &&
        final(b).trace()==old(b).trace()+code(l,s,old(b).n as int)),
{
    proof {reveal(certified);reveal(code);}
    if b.bad || b.n>512 || !block_ir_v3::statement_wf(l,s) {return false;}
    let start=b.n;
    let p=start+if matches!(s,Statement::Loop(_)) {13usize} else {0usize};
    if p>=512 {return false;}
    let mut a=Tape{ins:[Ud2;512],n:p,bad:false};
    assert(a.trace() =~= Seq::new(p as nat,|_:int|Ud2));
    match s {
        Statement::Straight(o)=>append_op(&mut a,l,o),
        Statement::Sort(t)=>append_heap(&mut a,l,t),
        Statement::Loop(t)=>append_body(&mut a,l,t),
    }
    if a.bad || a.n>512 || a.n<=p || !check_body(&a,p) {return false;}
    let xs=vstd::slice::slice_subrange(a.ins.as_slice(),p,a.n);
    assert(xs@ =~= a.trace().skip(p as int));
    assert(xs@==inner(l,s,p as int));
    if let Statement::Loop(t)=s {
        let exit=a.n+1;
        b.put(&[Lit(A,t.fuel as i64), Stack(true,A,80),
            block_emit_v3_ops::reg(true,A,t.cond_reg), Imm(Cmp,A,0), Near(Eq,exit),
            Stack(false,A,80), Imm(Cmp,A,0), Near(Ne,start+11),
            Lit(A,1), Mem(true,A,PAGE,8), Near(Always,exit),
            Imm(Sub,A,1), Stack(true,A,80)]);
        b.put(xs);
        b.add1(Near(Always,start+2));
        if b.bad || b.n>512 {return false;}
        assert(b.trace() =~= old(b).trace()+code(l,s,start as int));
    } else {
        b.put(xs);
        if b.bad || b.n>512 {return false;}
    }
    true
}

pub fn append_into(b:&mut Tape,a:&mut Tape,l:&LayoutV3,s:Statement) -> (ok:bool)
    ensures ok ==> (!final(b).bad && final(b).n<=512 &&
        certified(l,s,old(b).n as int) &&
        final(b).trace()==old(b).trace()+code(l,s,old(b).n as int)),
{
    proof {reveal(certified);reveal(code);}
    if b.bad || b.n>512 || !block_ir_v3::statement_wf(l,s) {return false;}
    let start=b.n;
    let p=start+if matches!(s,Statement::Loop(_)) {13usize} else {0usize};
    if p>=512 {return false;}
    a.reset(p);
    assert(a.trace() =~= Seq::new(p as nat,|_:int|Ud2));
    match s {
        Statement::Straight(o)=>append_op(a,l,o),
        Statement::Sort(t)=>append_heap(a,l,t),
        Statement::Loop(t)=>append_body(a,l,t),
    }
    if a.bad || a.n>512 || a.n<=p || !check_body(a,p) {return false;}
    let xs=vstd::slice::slice_subrange(a.ins.as_slice(),p,a.n);
    assert(xs@ =~= a.trace().skip(p as int));
    assert(xs@==inner(l,s,p as int));
    if let Statement::Loop(t)=s {
        let exit=a.n+1;
        b.put(&[Lit(A,t.fuel as i64), Stack(true,A,80),
            block_emit_v3_ops::reg(true,A,t.cond_reg), Imm(Cmp,A,0), Near(Eq,exit),
            Stack(false,A,80), Imm(Cmp,A,0), Near(Ne,start+11),
            Lit(A,1), Mem(true,A,PAGE,8), Near(Always,exit),
            Imm(Sub,A,1), Stack(true,A,80)]);
        b.put(xs);
        b.add1(Near(Always,start+2));
        if b.bad || b.n>512 {return false;}
        assert(b.trace() =~= old(b).trace()+code(l,s,start as int));
    } else {
        b.put(xs);
        if b.bad || b.n>512 {return false;}
    }
    true
}

}
