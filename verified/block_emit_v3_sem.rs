//! Host-only framing and the F4 refinement boundary. The model selects
//! row effects by image. It does not interpret arbitrary x86 instructions.
#![no_std]
extern crate block_ir_v1;
extern crate block_ir_v3;
extern crate block_emit_v3_isa;
extern crate block_emit_v3_ops;
extern crate block_emit_v3_ctrl;
extern crate validator_v2;
extern crate validator;
extern crate sha256;
use block_ir_v3::{Statement,LayoutV3,OpV3,State};
use block_emit_v3_isa::{MachInst,Chunk,Alu::*,MachInst::*};
use block_emit_v3_ops::{Tape,Gate,BX,BP,C,D,SP,SI,DI,I,N,V,PAGE};
use vstd::prelude::*;

verus! {
pub const SLOTS:usize=8;

// Stack saves are the validator-supported form of Win64 pushes/pops.
// The last word, at rsp+80, belongs exclusively to the Repeat counter.
pub open spec fn entry() -> Seq<MachInst> {
    seq![Imm(Sub,SP,88),Stack(true,BX,0),Stack(true,BP,8),Stack(true,SI,16),
        Stack(true,DI,24),Stack(true,I,32),Stack(true,N,40),Stack(true,V,48),
        Stack(true,PAGE,56),Stack(true,C,64),Stack(true,D,72),Mem(false,PAGE,C,128)]
}
pub open spec fn leave() -> Seq<MachInst> {
    seq![Stack(false,D,72),Stack(false,C,64),Stack(false,PAGE,56),Stack(false,V,48),
        Stack(false,N,40),Stack(false,I,32),Stack(false,DI,24),Stack(false,SI,16),
        Stack(false,BP,8),Stack(false,BX,0),Imm(Add,SP,88),Ud2]
}
fn begin() -> (b:Tape)
    ensures !b.bad,b.n==12,b.trace()==entry(),
{
    let mut b=Tape::new();
    b.put(&[Imm(Sub,SP,88),Stack(true,BX,0),Stack(true,BP,8),Stack(true,SI,16),
        Stack(true,DI,24),Stack(true,I,32),Stack(true,N,40),Stack(true,V,48),
        Stack(true,PAGE,56),Stack(true,C,64),Stack(true,D,72),Mem(false,PAGE,C,128)]);
    assert(b.trace() =~= entry());
    b
}

pub open spec fn prefix(l:&LayoutV3,p:Seq<Statement>,n:int) -> Seq<MachInst>
    decreases n,
{
    if n<=0 {entry()} else {
        let a=prefix(l,p,n-1);
        a+block_emit_v3_ctrl::code(l,p[n-1],a.len() as int)
    }
}
pub open spec fn machine(l:&LayoutV3,p:Seq<Statement>) -> Seq<MachInst> {
    prefix(l,p,p.len() as int)+leave()
}
pub open spec fn valid_prefix(l:&LayoutV3,p:Seq<Statement>,n:int) -> bool
    decreases n,
{
    n<=0 || (valid_prefix(l,p,n-1) && block_emit_v3_ctrl::certified(l,p[n-1],prefix(l,p,n-1).len() as int))
}
pub open spec fn framed(c:&Chunk,l:&LayoutV3,p:Seq<Statement>) -> bool {
    &&& p.len()>0
    &&& c.image(machine(l,p))
    &&& block_emit_v3_isa::accepted(c.bytes())
    &&& valid_prefix(l,p,p.len() as int)
}

// Include every body exactly once in static order. Sort has no clamped
// source operation. Its typed direct indexing uses separate base registers.
pub open spec fn flat(p:Seq<Statement>,n:int) -> Seq<OpV3>
    decreases n,
{
    if n<=0 {Seq::empty()} else {
        let a=flat(p,n-1);
        match p[n-1] {
            Statement::Straight(o)=>a.push(o),
            Statement::Loop(t)=>a+t.body@,
            Statement::Sort(_)=>a,
        }
    }
}
fn extend(a:&mut [OpV3;512],i:usize,x:&[OpV3]) -> (n:usize)
    requires i+x.len()<=512,
    ensures n==i+x.len(),final(a)@.take(n as int)==old(a)@.take(i as int)+x@,
{
    let mut j=0usize;
    while j<x.len()
        invariant j<=x.len(),i+x.len()<=512,
            forall|h:int| 0<=h<i ==> #[trigger] a@[h]==old(a)@[h],
            forall|h:int| 0<=h<j ==> #[trigger] a@[i+h]==x@[h],
        decreases x.len()-j,
    {
        a[i+j]=x[j]; j+=1;
    }
    assert forall|h:int| 0<=h<i+j implies #[trigger] a@[h]==(old(a)@.take(i as int)+x@)[h] by {
        if h>=i {assert(a@[i+(h-i)]==x@[h-i]);}
    }
    assert(a@.take(i+j) =~= old(a)@.take(i as int)+x@);
    i+j
}
pub fn s1_packed(bytes:&[u8],p:&[Statement]) -> Gate {
    let mut a=[OpV3::Const{dst:0,val:0};512];
    let mut n=0usize;
    let mut i=0usize;
    while i<p.len()
        invariant i<=p.len(), n<=512, a@.take(n as int)==flat(p@,i as int),
        decreases p.len()-i,
    {
        match p[i] {
            Statement::Straight(o)=>{
                if n==512 {return Gate::Missing;}
                a[n]=o;
                n+=1;
                assert(a@.take(n as int) =~= flat(p@,i+1));
            },
            Statement::Loop(t)=>{
                if t.body.len()>512-n {return Gate::Missing;}
                n=extend(&mut a,n,t.body);
            },
            Statement::Sort(_)=>{},
        }
        i+=1;
    }
    block_emit_v3_ops::s1_v3(bytes,vstd::slice::slice_subrange(a.as_slice(),0,n))
}

pub fn pack_chunk_v3(l:&LayoutV3,p:&[Statement]) -> (out:Option<Chunk>)
    ensures out.is_some() ==> framed(&out.unwrap(),l,p@),
{
    if p.len()==0 {return None;}
    let mut b=begin();
    let mut i=0usize;
    while i<p.len()
        invariant i<=p.len(),p.len()>0,!b.bad,b.n<=512,b.trace()==prefix(l,p@,i as int),
            valid_prefix(l,p@,i as int),
        decreases p.len()-i,
    {
        if !block_emit_v3_ctrl::append(&mut b,l,p[i]) {return None;}
        assert(valid_prefix(l,p@,i+1));
        assert(b.trace()==prefix(l,p@,i+1));
        i+=1;
    }
    b.put(&[Stack(false,D,72),Stack(false,C,64),Stack(false,PAGE,56),Stack(false,V,48),
        Stack(false,N,40),Stack(false,I,32),Stack(false,DI,24),Stack(false,SI,16),
        Stack(false,BP,8),Stack(false,BX,0),Imm(Add,SP,88),Ud2]);
    let c=b.finish()?;
    proof {block_emit_v3_isa::lemma_image(c,b.trace());}
    if !matches!(s1_packed(c.as_bytes(),p),Gate::Pass) {return None;}
    Some(c)
}

// Plan whole statements using actual packet widths. Every selected slice
// is reconstructed and certified independently, including both frame ends.
fn plan(l:&LayoutV3,p:&[Statement]) -> (n:usize)
    ensures n<=p.len(),
{
    let mut b=begin();
    let mut n=0usize;
    let mut cost=56usize; // ten 5-byte restores, add rsp, ud2
    let mut k=0usize;
    while n<p.len()
        invariant n<=p.len(), !b.bad,b.n<=500, k<=512,cost<=4096,
        decreases p.len()-n,
    {
        if !block_emit_v3_ctrl::append(&mut b,l,p[n]) || b.n>500 {return n;}
        while k<b.n
            invariant n<p.len(),b.n<=500,k<=512,cost<=4096,
            decreases b.n-k,
        {
            let size=block_emit_v3_isa::encode(b.ins[k],0).n;
            if size>4096-cost {return n;}
            cost+=size;
            k+=1;
        }
        n+=1;
    }
    n
}

pub struct Packed {
    pub chunks:[Option<Chunk>;8],
    pub cuts:[usize;9],
    pub count:usize,
}
pub open spec fn covers(v:&Packed,l:&LayoutV3,p:Seq<Statement>,end:int) -> bool {
    &&& v.count<=8 && v.cuts@[0]==0 && v.cuts@[v.count as int]==end
    &&& forall|k:int| 0<=k<v.count ==> ({
        let a=v.cuts@[k] as int;
        let b=v.cuts@[k+1] as int;
        let slot=#[trigger] v.chunks@[k];
        &&& a<b<=p.len() && slot.is_some()
        &&& framed(&slot.unwrap(),l,p.subrange(a,b))
    })
}
pub fn pack_program_v3(l:&LayoutV3,p:&[Statement]) -> (out:Option<Packed>)
    ensures out.is_some() ==> out.unwrap().count>0 && covers(&out.unwrap(),l,p@,p.len() as int),
{
    if p.len()==0 {return None;}
    let mut v=Packed{chunks:[None,None,None,None,None,None,None,None],cuts:[0;9],count:0};
    let mut i=0usize;
    while i<p.len()
        invariant p.len()>0,i<=p.len(),covers(&v,l,p@,i as int), i>0 ==> v.count>0,
        decreases p.len()-i,
    {
        let k=v.count;
        if k>=8 {return None;}
        let n=plan(l,vstd::slice::slice_subrange(p,i,p.len()));
        if n==0 {return None;}
        let c=pack_chunk_v3(l,vstd::slice::slice_subrange(p,i,i+n))?;
        v.chunks[k]=Some(c);
        v.cuts[k+1]=i+n;
        v.count=k+1;
        i+=n;
    }
    Some(v)
}


// F4. Effects of matching images use the proved row model. Repeat control
// and the heap permutation are contracts at this boundary. No x86 loop
// invariant, hardware timing or calling-convention theorem is imported.
spec fn body_rows(l:&LayoutV3,m:Seq<i64>,p:Seq<OpV3>,n:int) -> Seq<i64>
    decreases n,
{
    if n<=0 {m} else {
        block_emit_v3_ops::row_step(l,body_rows(l,m,p,n-1),p[n-1]).unwrap()
    }
}
proof fn body_bridge(l:&LayoutV3,m:Seq<i64>,p:Seq<OpV3>,n:int)
    requires 0<=n<=p.len(),
    ensures body_rows(l,m,p,n)==block_ir_v3::body_prefix(l,m,p,n),
    decreases n,
{
    if n>0 {
        body_bridge(l,m,p,n-1);
        block_emit_v3_ops::lemma_packed_row(l,body_rows(l,m,p,n-1),p[n-1]);
    }
}
spec fn repeat_rows(l:&LayoutV3,m:Seq<i64>,t:block_ir_v3::Repeat,n:int) -> Seq<i64>
    decreases n,
{
    if n<=0 {m} else {
        let a=repeat_rows(l,m,t,n-1);
        if block_ir_v3::spec_reg(a,t.cond_reg)==0 {a}
        else {body_rows(l,a,t.body@,t.body@.len() as int)}
    }
}
proof fn loop_bridge(l:&LayoutV3,m:Seq<i64>,t:block_ir_v3::Repeat,n:int)
    ensures repeat_rows(l,m,t,n)==block_ir_v3::laps(l,m,t,n),
    decreases n,
{
    if n>0 {
        loop_bridge(l,m,t,n-1);
        body_bridge(l,repeat_rows(l,m,t,n-1),t.body@,t.body@.len() as int);
    }
}
spec fn effect(l:&LayoutV3,st:State,s:Statement) -> Option<State> {
    if st.0.len()!=block_ir_v3::WORDS || !block_ir_v3::control_wf(l,s) {None} else {
        match s {
            Statement::Straight(o)=>Some((block_emit_v3_ops::row_step(l,st.0,o).unwrap(),st.1)),
            Statement::Loop(t)=>{
                let a=repeat_rows(l,st.0,t,t.fuel as int);
                Some((a,st.1 || block_ir_v3::spec_reg(a,t.cond_reg)!=0))
            },
            Statement::Sort(t)=>{
                let n=block_ir_v3::spec_bound(l,st.0,t.key);
                if block_ir_v3::sort_shape(l,st.0,t,n) {Some((block_ir_v3::spec_sortby_mem(l,st.0,t,n),st.1))} else {None}
            }
        }
    }
}
spec fn run(l:&LayoutV3,st:State,p:Seq<Statement>,n:int) -> Option<State>
    decreases n,
{
    if n<=0 {Some(st)} else {
        match run(l,st,p,n-1) {None=>None,Some(a)=>effect(l,a,p[n-1])}
    }
}
proof fn bridge(l:&LayoutV3,st:State,p:Seq<Statement>,n:int)
    requires 0<=n<=p.len(),
    ensures run(l,st,p,n)==block_ir_v3::spec_program_v3(l,st,p,n),
    decreases n,
{
    if n>0 {
        bridge(l,st,p,n-1);
        if let Some(a)=run(l,st,p,n-1) {
            match p[n-1] {
                Statement::Straight(o)=>block_emit_v3_ops::lemma_packed_row(l,a.0,o),
                Statement::Loop(t)=>loop_bridge(l,a.0,t,t.fuel as int),
                Statement::Sort(_)=>{},
            }
            assert(effect(l,a,p[n-1])==block_ir_v3::spec_statement_v3(l,a,p[n-1]));
        }
    }
}
pub closed spec fn execute_chunk(c:&Chunk,l:&LayoutV3,st:State,p:Seq<Statement>) -> Option<State> {
    if c.image(machine(l,p)) {run(l,st,p,p.len() as int)} else {None}
}
pub proof fn lemma_chunk_refines(c:&Chunk,l:&LayoutV3,st:State,p:Seq<Statement>)
    requires framed(c,l,p),
    ensures block_emit_v3_isa::accepted(c.bytes()),execute_chunk(c,l,st,p)==block_ir_v3::spec_program_v3(l,st,p,p.len() as int),
{
    reveal(execute_chunk);
    bridge(l,st,p,p.len() as int);
}

proof fn slice_bridge(l:&LayoutV3,st:State,p:Seq<Statement>,a:int,b:int,mid:State)
    requires 0<=a<=b<=p.len(),block_ir_v3::spec_program_v3(l,st,p,a)==Some(mid),
    ensures block_ir_v3::spec_program_v3(l,mid,p.subrange(a,b),b-a)==block_ir_v3::spec_program_v3(l,st,p,b),
    decreases b-a,
{
    if b>a {
        slice_bridge(l,st,p,a,b-1,mid);
        assert(p.subrange(a,b-1).take(b-1-a) =~= p.subrange(a,b).take(b-1-a));
        prefix_agrees(l,mid,p.subrange(a,b-1),p.subrange(a,b),b-1-a);
    }
}
proof fn prefix_agrees(l:&LayoutV3,st:State,p:Seq<Statement>,q:Seq<Statement>,n:int)
    requires 0<=n<=p.len(),n<=q.len(),p.take(n)==q.take(n),
    ensures block_ir_v3::spec_program_v3(l,st,p,n)==block_ir_v3::spec_program_v3(l,st,q,n),
    decreases n,
{
    if n>0 {
        assert(p.take(n-1) =~= q.take(n-1));
        assert(p[n-1]==p.take(n)[n-1]);
        prefix_agrees(l,st,p,q,n-1);
    }
}
pub proof fn lemma_join(v:&Packed,l:&LayoutV3,st:State,p:Seq<Statement>,k:int,mid:State)
    requires covers(v,l,p,p.len() as int),0<=k<v.count,
        block_ir_v3::spec_program_v3(l,st,p,v.cuts@[k] as int)==Some(mid),
    ensures ({
        let a=v.cuts@[k] as int;
        let b=v.cuts@[k+1] as int;
        let c=v.chunks@[k].unwrap();
        &&& block_emit_v3_isa::accepted(c.bytes())
        &&& execute_chunk(&c,l,mid,p.subrange(a,b))==block_ir_v3::spec_program_v3(l,st,p,b)
    }),
{
    let a=v.cuts@[k] as int;
    let b=v.cuts@[k+1] as int;
    lemma_chunk_refines(&v.chunks@[k].unwrap(),l,mid,p.subrange(a,b));
    slice_bridge(l,st,p,a,b,mid);
}


// Lift the per-statement store rule through concatenation. Every index in
// the final listing is covered, including the two shared frame sequences.
pub open spec fn flag_store(i:MachInst) -> bool {
    match i {Mem(true,_,15,8)=>true,_=>false}
}
pub open spec fn from_repeat(l:&LayoutV3,p:Seq<Statement>,n:int,k:int) -> bool
    decreases n,
{
    n>0 && (from_repeat(l,p,n-1,k) ||
        (k==prefix(l,p,n-1).len()+9 && (match p[n-1] {Statement::Loop(_)=>true,_=>false})))
}
proof fn prefix_r3(l:&LayoutV3,p:Seq<Statement>,n:int,k:int)
    requires 0<=n<=p.len(),valid_prefix(l,p,n),0<=k<prefix(l,p,n).len(),
    ensures flag_store(prefix(l,p,n)[k]) ==> from_repeat(l,p,n,k)
        && prefix(l,p,n)[k]==Mem(true,0,PAGE,8) && k>0 && prefix(l,p,n)[k-1]==Lit(0,1),
    decreases n,
{
    if n==0 {
        assert(prefix(l,p,n)==entry());
        assert(!flag_store(entry()[k]));
    } else {
        let a=prefix(l,p,n-1);
        let b=block_emit_v3_ctrl::code(l,p[n-1],a.len() as int);
        assert(prefix(l,p,n)==a+b);
        if k<a.len() {
            prefix_r3(l,p,n-1,k);
        } else {
            block_emit_v3_ctrl::lemma_r3(l,p[n-1],a.len() as int,k-a.len());
            if flag_store(prefix(l,p,n)[k]) {
                assert(k-a.len()==9);
                assert(b[8]==Lit(0,1));
            }
        }
    }
}

pub proof fn lemma_packed_r3(c:Chunk,l:&LayoutV3,p:Seq<Statement>,k:int)
    requires framed(&c,l,p),0<=k<machine(l,p).len(),
    ensures ({
        let a=machine(l,p);
        &&& block_emit_v3_isa::line(c.bytes(),a,c.starts(),k)
        &&& flag_store(a[k]) ==> (from_repeat(l,p,p.len() as int,k)
            && a[k]==Mem(true,0,PAGE,8) && k>0 && a[k-1]==Lit(0,1))
    }),
{
    let n=p.len() as int;
    let a=prefix(l,p,n);
    block_emit_v3_isa::lemma_image(c,machine(l,p));
    if k<a.len() {prefix_r3(l,p,n,k);}
    else {assert(!flag_store(leave()[k-a.len()]));}
}

pub open spec fn framed_raw(bytes:Seq<u8>,pc:Seq<usize>,l:&LayoutV3,p:Seq<Statement>) -> bool {
    &&& p.len()>0 && bytes.len()<=4096
    &&& block_emit_v3_isa::listing(bytes,machine(l,p),pc)
    &&& block_emit_v3_isa::accepted(bytes)
    &&& valid_prefix(l,p,p.len() as int)
}

fn begin_into(b:&mut Tape)
    ensures !final(b).bad,final(b).n==12,final(b).trace()==entry(),
{
    b.reset(0);
    b.put(&[Imm(Sub,SP,88),Stack(true,BX,0),Stack(true,BP,8),Stack(true,SI,16),
        Stack(true,DI,24),Stack(true,I,32),Stack(true,N,40),Stack(true,V,48),
        Stack(true,PAGE,56),Stack(true,C,64),Stack(true,D,72),Mem(false,PAGE,C,128)]);
    assert(b.trace() =~= entry());
}

pub fn s1_packed_with(bytes:&[u8],p:&[Statement],flat:&mut [OpV3;512]) -> Gate {
    let mut n=0usize;
    let mut i=0usize;
    while i<p.len()
        invariant i<=p.len(), n<=512, flat@.take(n as int)==self::flat(p@,i as int),
        decreases p.len()-i,
    {
        match p[i] {
            Statement::Straight(o)=>{
                if n==512 {return Gate::Missing;}
                flat[n]=o;
                n+=1;
                assert(flat@.take(n as int) =~= self::flat(p@,i+1));
            },
            Statement::Loop(t)=>{
                if t.body.len()>512-n {return Gate::Missing;}
                n=extend(flat,n,t.body);
            },
            Statement::Sort(_)=>{},
        }
        i+=1;
    }
    block_emit_v3_ops::s1_v3(bytes,vstd::slice::slice_subrange(flat.as_slice(),0,n))
}

pub fn plan_into(l:&LayoutV3,p:&[Statement],b:&mut Tape,tmp:&mut Tape) -> (n:usize)
    ensures n<=p.len(),
{
    begin_into(b);
    let mut n=0usize;
    let mut cost=56usize; // ten 5-byte restores, add rsp, ud2
    let mut k=0usize;
    while n<p.len()
        invariant n<=p.len(), !b.bad,b.n<=500, k<=512,cost<=4096,
        decreases p.len()-n,
    {
        if !block_emit_v3_ctrl::append_into(b,tmp,l,p[n]) || b.n>500 {return n;}
        while k<b.n
            invariant n<p.len(),b.n<=500,k<=512,cost<=4096,
            decreases b.n-k,
        {
            let size=block_emit_v3_isa::encode(b.ins[k],0).n;
            if size>4096-cost {return n;}
            cost+=size;
            k+=1;
        }
        n+=1;
    }
    n
}

pub fn pack_chunk_into(l:&LayoutV3,p:&[Statement],b:&mut Tape,tmp:&mut Tape,flat:&mut [OpV3;512],
    pc:&mut [usize;513],buf:&mut [u8;4096]) -> (out:Option<(usize,validator::BlockReport)>)
    ensures out.is_some() ==> framed_raw(final(buf)@.take(out.unwrap().0 as int),final(pc)@,l,p@),
{
    if p.len()==0 {return None;}
    begin_into(b);
    let mut i=0usize;
    while i<p.len()
        invariant i<=p.len(),p.len()>0,!b.bad,b.n<=512,b.trace()==prefix(l,p@,i as int),
            valid_prefix(l,p@,i as int),
        decreases p.len()-i,
    {
        if !block_emit_v3_ctrl::append_into(b,tmp,l,p[i]) {return None;}
        i+=1;
    }
    b.put(&[Stack(false,D,72),Stack(false,C,64),Stack(false,PAGE,56),Stack(false,V,48),
        Stack(false,N,40),Stack(false,I,32),Stack(false,DI,24),Stack(false,SI,16),
        Stack(false,BP,8),Stack(false,BX,0),Imm(Add,SP,88),Ud2]);
    if b.bad || b.n>512 {return None;}
    let code=vstd::slice::slice_subrange(b.ins.as_slice(),0,b.n);
    assert(code@ =~= machine(l,p@));
    let (len,rep)=block_emit_v3_isa::assemble_into(code,pc,buf)?;
    let bytes=vstd::slice::slice_subrange(buf.as_slice(),0,len);
    if !matches!(s1_packed_with(bytes,p,flat),Gate::Pass) {return None;}
    Some((len,rep))
}

// A public postcondition cannot name the private row-effect model directly.
// Export its exact value behind a closed spec, without opening the model.
pub mod raw {
    use super::*;

    pub closed spec fn run(l:&LayoutV3,st:State,p:Seq<Statement>,n:int) -> Option<State> {
        super::run(l,st,p,n)
    }

    // The refinement is for the row-effect model selected by the listing.
    pub proof fn lemma_raw_refines(bytes:Seq<u8>,pc:Seq<usize>,l:&LayoutV3,st:State,p:Seq<Statement>)
        requires framed_raw(bytes,pc,l,p),
        ensures run(l,st,p,p.len() as int)==block_ir_v3::spec_program_v3(l,st,p,p.len() as int),
    {
        bridge(l,st,p,p.len() as int);
    }
}
pub use self::raw::lemma_raw_refines;

pub proof fn lemma_raw_r3(bytes:Seq<u8>,pc:Seq<usize>,l:&LayoutV3,p:Seq<Statement>,k:int)
    requires framed_raw(bytes,pc,l,p),0<=k<machine(l,p).len(),
    ensures ({
        let a=machine(l,p);
        &&& block_emit_v3_isa::line(bytes,a,pc,k)
        &&& flag_store(a[k]) ==> (from_repeat(l,p,p.len() as int,k)
            && a[k]==Mem(true,0,PAGE,8) && k>0 && a[k-1]==Lit(0,1))
    }),
{
    let n=p.len() as int;
    let a=prefix(l,p,n);
    if k<a.len() {prefix_r3(l,p,n,k);}
    else {assert(!flag_store(leave()[k-a.len()]));}
}

}
