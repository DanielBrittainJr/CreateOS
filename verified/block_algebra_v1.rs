//! Ordered saturating changes with a visible zero event, and an exact Repeat specialization.
#![no_std]
extern crate block_ir_v1;
use vstd::prelude::*;
verus! {
pub ghost struct Summary {
    pub d: int,
    pub lo: int,
    pub hi: int,
}

pub open spec fn clip(x: int, lo: int, hi: int) -> int {
    if x < lo {lo} else if x > hi {hi} else {x}
}

pub open spec fn apply(a: Summary, x: int) -> int {
    clip(x+a.d, a.lo, a.hi)
}

// Tight endpoints at 0 and h. A constant function always uses zero shift.
pub open spec fn valid(a: Summary, h: int) -> bool {
    &&& 0 <= h
    &&& 0 <= a.lo <= a.hi <= h
    &&& a.d <= a.lo
    &&& a.hi <= h + a.d
    &&& a.lo == a.hi ==> a.d == 0
}

pub open spec fn norm(d: int, lo: int, hi: int) -> Summary {
    Summary { d: if lo == hi {0} else {d}, lo, hi }
}

pub open spec fn event(d: int, h: int) -> Summary {
    norm(d,clip(d,0,h),clip(h+d,0,h))
}

// First a, then b. The output takes the same three slots as either input.
pub open spec fn then(a: Summary, b: Summary) -> Summary {
    norm(a.d + b.d,apply(b,a.lo),apply(b,a.hi))
}

pub proof fn bounded(a: Summary, h: int, x: int)
    requires valid(a,h),
    ensures -h <= a.d <= h, 0 <= apply(a,x) <= h,
        apply(a,0) == a.lo, apply(a,h) == a.hi,
{}

pub proof fn one(d: int, h: int, x: int)
    requires 0 <= h, 0 <= x <= h,
    ensures valid(event(d,h),h), apply(event(d,h),x) == clip(x+d,0,h),
{}

pub proof fn combine(a: Summary, b: Summary, h: int, x: int)
    requires valid(a,h),valid(b,h),0 <= x <= h,
    ensures valid(then(a,b),h),
        apply(then(a,b),x) == apply(b,apply(a,x)),
        -2*h <= a.d+b.d <= 2*h,
{
    bounded(a,h,x);
    bounded(b,h,x);
}

// Canonicality. Equal actions over [0,h] imply exactly the same stored triple.
pub proof fn unique(a: Summary, b: Summary, h: int)
    requires valid(a,h),valid(b,h),
        forall|x:int| 0 <= x <= h ==> #[trigger] apply(a,x) == apply(b,x),
    ensures a == b,
{
    bounded(a,h,0);
    bounded(b,h,0);
    assert(apply(a,0) == apply(b,0));
    assert(apply(a,h) == apply(b,h));
    assert(a.lo == b.lo && a.hi == b.hi);
    if a.lo < a.hi {
        let u = a.lo - a.d;
        let v = a.hi - a.d;
        assert(0 <= u < v <= h);
        assert(apply(a,u) == apply(b,u));
        assert(apply(a,v) == apply(b,v));
        assert(a.d == b.d);
    }
}

pub proof fn identity(a: Summary, h: int)
    requires valid(a,h),
    ensures then(a,event(0,h)) == a, then(event(0,h),a) == a,
{}

pub proof fn assoc(a: Summary, b: Summary, c: Summary, h: int)
    requires valid(a,h),valid(b,h),valid(c,h),
    ensures then(then(a,b),c) == then(a,then(b,c)),
{
    combine(a,b,h,0);
    combine(b,c,h,0);
    combine(then(a,b),c,h,0);
    combine(a,then(b,c),h,0);
    assert forall|x:int| 0 <= x <= h implies
        #[trigger] apply(then(then(a,b),c),x) == apply(then(a,then(b,c)),x) by {
        bounded(a,h,x);
        combine(a,b,h,x);
        combine(b,c,h,apply(a,x));
        combine(then(a,b),c,h,x);
        combine(a,then(b,c),h,x);
    }
    unique(then(then(a,b),c),then(a,then(b,c)),h);
}


pub ghost struct SummaryZ { pub value: Summary, pub z: int }

pub open spec fn wf(a: SummaryZ, h:int) -> bool {
    valid(a.value,h) && 0 <= a.z <= h+1
}
pub open spec fn ident(h:int) -> SummaryZ {
    SummaryZ { value: event(0,h), z:0 }
}
// At cap zero even a positive change lands on zero.
pub open spec fn event_z(d:int, h:int) -> SummaryZ {
    SummaryZ { value: event(d,h), z:if h==0 {1} else {clip(1-d,0,h+1)} }
}
pub open spec fn then_z(a:SummaryZ,b:SummaryZ,h:int) -> SummaryZ {
    let t = if b.z <= a.value.lo {0} else if b.z > a.value.hi {h+1} else {b.z-a.value.d};
    SummaryZ { value: then(a.value,b.value), z: if a.z >= t {a.z} else {t} }
}
pub open spec fn hit(a:SummaryZ,x:int) -> bool { x < a.z }
pub open spec fn equal_hit(a:SummaryZ,b:SummaryZ,h:int) -> bool {
    forall|x:int| 0 <= x <= h ==> (#[trigger] hit(a,x) == hit(b,x))
}
proof fn hit_unique(a:SummaryZ,b:SummaryZ,h:int)
    requires wf(a,h),wf(b,h),equal_hit(a,b,h),
    ensures a.z == b.z,
{
    if a.z < b.z { assert(hit(a,a.z) == hit(b,a.z)); }
    if b.z < a.z { assert(hit(a,b.z) == hit(b,b.z)); }
}
pub open spec fn equal_action(a: Summary, b: Summary, h: int) -> bool {
    forall|x:int| 0 <= x <= h ==> #[trigger] apply(a,x) == apply(b,x)
}
pub proof fn complete(a: Summary, b: Summary, h: int)
    requires valid(a,h), valid(b,h),
    ensures (a == b) <==> equal_action(a,b,h),
{
    if equal_action(a,b,h) { unique(a,b,h); }
}
pub proof fn erases(a: Summary, h: int)
    requires valid(a,h),
    ensures (a.lo == a.hi) <==> (forall|x:int| 0 <= x <= h ==> #[trigger] apply(a,x) == a.lo),
{
    bounded(a,h,h);
}


pub proof fn lemma_clamped_z_unique(a:SummaryZ,b:SummaryZ,h:int)
    requires wf(a,h),wf(b,h),
    ensures (a == b) <==> (equal_action(a.value,b.value,h) && equal_hit(a,b,h)),
{
    complete(a.value,b.value,h);
    if equal_hit(a,b,h) { hit_unique(a,b,h); }
}
proof fn compose(a:SummaryZ,b:SummaryZ,h:int,x:int)
    requires wf(a,h),wf(b,h),0 <= x <= h,
    ensures wf(then_z(a,b,h),h),
        hit(then_z(a,b,h),x) == (hit(a,x) || hit(b,apply(a.value,x))),
        apply(then_z(a,b,h).value,x) == apply(b.value,apply(a.value,x)),
{
    combine(a.value,b.value,h,x);
}
pub proof fn lemma_clamped_z_ident(a:SummaryZ,h:int)
    requires wf(a,h),
    ensures then_z(a,ident(h),h)==a, then_z(ident(h),a,h)==a,
{ identity(a.value,h); }

pub proof fn lemma_clamped_z_assoc(a:SummaryZ,b:SummaryZ,c:SummaryZ,h:int)
    requires wf(a,h),wf(b,h),wf(c,h),
    ensures then_z(then_z(a,b,h),c,h)==then_z(a,then_z(b,c,h),h),
{
    assoc(a.value,b.value,c.value,h);
    let ab=then_z(a,b,h);
    let bc=then_z(b,c,h);
    compose(a,b,h,0);
    compose(b,c,h,0);
    compose(ab,c,h,0);
    compose(a,bc,h,0);
    assert forall|x:int| 0<=x<=h implies
        #[trigger] hit(then_z(ab,c,h),x) == hit(then_z(a,bc,h),x) by {
        bounded(a.value,h,x);
        compose(a,b,h,x);
        compose(b,c,h,apply(a.value,x));
        compose(ab,c,h,x);
        compose(a,bc,h,x);
    }
    hit_unique(then_z(ab,c,h),then_z(a,bc,h),h);
}

pub open spec fn spec_stream_with_zero_hit(s:Seq<i32>, x:int, h:int) -> (int,bool)
    decreases s.len(),
{
    if s.len()==0 {(x,false)}
    else {
        let prev=spec_stream_with_zero_hit(s.drop_last(),x,h);
        let y=clip(prev.0+s.last(),0,h);
        (y,prev.1 || y==0)
    }
}
pub open spec fn summary(s:Seq<i32>,h:int) -> SummaryZ
    decreases s.len(),
{
    if s.len()==0 {ident(h)}
    else {then_z(summary(s.drop_last(),h),event_z(s.last() as int,h),h)}
}
pub proof fn stream(s:Seq<i32>,h:int,x:int)
    requires 0<=x<=h,
    ensures wf(summary(s,h),h),
        spec_stream_with_zero_hit(s,x,h) == (apply(summary(s,h).value,x), hit(summary(s,h),x)),
        0<=spec_stream_with_zero_hit(s,x,h).0<=h,
    decreases s.len(),
{
    reveal_with_fuel(summary,2);
    reveal_with_fuel(spec_stream_with_zero_hit,2);
    if s.len()==0 { one(0,h,x); }
    else {
        let p=s.drop_last();
        stream(p,h,x);
        one(s.last() as int,h,spec_stream_with_zero_hit(p,x,h).0);
        compose(summary(p,h),event_z(s.last() as int,h),h,x);
    }
}

pub proof fn split(s: Seq<i32>, k: int, h: int)
    requires 0 <= k <= s.len(), 0 <= h,
    ensures summary(s,h) == then_z(summary(s.take(k),h),summary(s.skip(k),h),h),
    decreases s.len()-k,
{
    reveal_with_fuel(summary,2);
    stream(s.take(k),h,0);
    if k == s.len() {
        assert(s.take(k) =~= s);
        assert(s.skip(k).len() == 0);
        lemma_clamped_z_ident(summary(s,h),h);
    } else {
        let p = s.drop_last();
        split(p,k,h);
        assert(p.take(k) =~= s.take(k));
        assert(s.skip(k).drop_last() =~= p.skip(k));
        assert(s.skip(k).last() == s.last());
        one(s.last() as int,h,0);
        stream(p.skip(k),h,0);
        lemma_clamped_z_assoc(summary(p.take(k),h),summary(p.skip(k),h),event_z(s.last() as int,h),h);
    }
}


#[derive(Copy,Clone,PartialEq,Eq)]
pub struct ClampedSummaryZ { pub shift:i64, pub lo:i64, pub hi:i64, pub z:i64, pub cap:u32 }
pub open spec fn math(t:ClampedSummaryZ) -> SummaryZ {
    SummaryZ { value: Summary { d:t.shift as int, lo:t.lo as int, hi:t.hi as int }, z:t.z as int }
}
fn clamp64(x:i64, lo:i64, hi:i64) -> (v:i64)
    ensures v as int == clip(x as int,lo as int,hi as int),
{
    if x < lo {lo} else if x > hi {hi} else {x}
}

fn make_event(d:i32,h:u32) -> (t:ClampedSummaryZ)
    ensures t.cap==h, math(t)==event_z(d as int,h as int), wf(math(t),h as int),
{
    let v=d as i64;
    let lo=clamp64(v,0,h as i64);
    let hi=clamp64(h as i64+v,0,h as i64);
    proof { one(d as int,h as int,0); }
    ClampedSummaryZ { shift:if lo==hi {0} else {v},lo,hi,z:if h==0 {1} else {clamp64(1-v,0,h as i64+1)},cap:h }
}

fn chain(a:ClampedSummaryZ,b:ClampedSummaryZ,h:u32) -> (t:ClampedSummaryZ)
    requires wf(math(a),h as int),wf(math(b),h as int),a.cap==h,b.cap==h,
    ensures t.cap==h, math(t)==then_z(math(a),math(b),h as int),wf(math(t),h as int),
{
    proof { compose(math(a),math(b),h as int,0); }
    let lo=clamp64(a.lo+b.shift,b.lo,b.hi);
    let hi=clamp64(a.hi+b.shift,b.lo,b.hi);
    let z=if b.z<=a.lo {0} else if b.z>a.hi {h as i64+1} else {b.z-a.shift};
    ClampedSummaryZ {shift:if lo==hi {0} else {a.shift+b.shift},lo,hi,z:if a.z>=z {a.z} else {z},cap:h}
}

pub fn summarize_clamped_z(s:&[i32],h:u32) -> (t:ClampedSummaryZ)
    ensures t.cap==h, math(t)==summary(s@,h as int),wf(math(t),h as int),
        forall|x:int| 0<=x<=h ==> #[trigger] spec_stream_with_zero_hit(s@,x,h as int)
            == (apply(math(t).value,x),x<t.z),
{
    let mut t=ClampedSummaryZ{shift:0,lo:0,hi:h as i64,z:0,cap:h};
    let mut i=0usize;
    proof { reveal_with_fuel(summary,2); }
    while i<s.len()
        invariant i<=s.len(),t.cap==h,wf(math(t),h as int),math(t)==summary(s@.take(i as int),h as int),
        decreases s.len()-i,
    {
        proof {
            let next=s@.take(i as int+1);
            assert(next.drop_last() =~= s@.take(i as int));
            assert(next.last()==s@[i as int]);
            reveal_with_fuel(summary,2);
            assert(summary(next,h as int)==then_z(math(t),event_z(next.last() as int,h as int),h as int));
        }
        t=chain(t,make_event(s[i],h),h);
        i=i+1;
    }
    proof {
        assert(s@.take(i as int) =~= s@);
        assert forall|x:int| 0<=x<=h implies #[trigger] spec_stream_with_zero_hit(s@,x,h as int)
            == (apply(math(t).value,x),x<t.z) by { stream(s@,h as int,x); }
    }
    t
}

fn same(a:ClampedSummaryZ,b:ClampedSummaryZ) -> (v:bool)
    ensures v <==> math(a).value==math(b).value,
{ a.shift==b.shift && a.lo==b.lo && a.hi==b.hi }

pub fn analyze_clamped_z(a:&[i32],b:&[i32],cap:u32) -> (out:(bool,bool,bool,bool))
    ensures ({
        let h=cap as int;
        let p=summary(a@,h);
        let q=summary(b@,h);
        let pq=then_z(p,q,h);
        let qp=then_z(q,p,h);
        &&& (out.0 <==> equal_action(p.value,q.value,h))
        &&& (out.1 <==> equal_hit(p,q,h))
        &&& (out.2 <==> (equal_action(pq.value,qp.value,h) && equal_hit(pq,qp,h)))
        &&& (out.3 <==> (forall|x:int| 0<=x<=h ==> #[trigger] apply(p.value,x)==p.value.lo))
    }),
{
    let p=summarize_clamped_z(a,cap);
    let q=summarize_clamped_z(b,cap);
    let pq=chain(p,q,cap);
    let qp=chain(q,p,cap);
    proof {
        let h=cap as int;
        complete(math(p).value,math(q).value,h);
        if equal_hit(math(p),math(q),h) { hit_unique(math(p),math(q),h); }
        lemma_clamped_z_unique(math(pq),math(qp),h);
        erases(math(p).value,h);
    }
    (same(p,q),p.z==q.z,same(pq,qp) && pq.z==qp.z,p.lo==p.hi)
}
}

pub mod countdown {
use vstd::prelude::*;
use super::block_ir_v1::{V1State,OpV1,RegionDesc,BinOpV1,spec_step_op,spec_run_repeat,
    spec_run_slice,spec_run_prog,spec_sub_i64};
verus! {

pub open spec fn dec(r:u8) -> OpV1 {
    OpV1::SetBinImm {dst:r,op:BinOpV1::Sub,a:r,imm:1i64}
}

pub open spec fn predicted(st:V1State,r:u8,k:nat) -> V1State {
    let x = st.regs[r as int] as int;
    V1State {mem:st.mem,regs:st.regs.update(r as int,if x>k {(x-k) as i64} else {0i64}),
             fuel_exhausted:st.fuel_exhausted || x>k}
}

proof fn body(prog:Seq<OpV1>,rs:Seq<RegionDesc>,st:V1State,r:u8,b:int)
    requires (r as int)<st.regs.len(), st.regs[r as int]>0,
        0 <= b < prog.len(), prog[b]==dec(r),
    ensures spec_run_slice(prog,rs,st,b,b+1)==(V1State {
        mem:st.mem,regs:st.regs.update(r as int,(st.regs[r as int]-1) as i64),
        fuel_exhausted:st.fuel_exhausted}),
{
    reveal_with_fuel(spec_run_slice,2);
    let x=st.regs[r as int];
    assert(spec_sub_i64(x,1i64)==(x-1) as i64);
    let post=spec_step_op(dec(r),rs,st);
    assert(spec_run_slice(prog,rs,post,b+1,b+1)==post);
}

pub proof fn countdown(prog:Seq<OpV1>,rs:Seq<RegionDesc>,st:V1State,r:u8,b:int,k:nat)
    requires (r as int)<st.regs.len(), st.regs[r as int]>=0,
        0 <= b < prog.len(), prog[b]==dec(r),
    ensures spec_run_repeat(prog,rs,st,b,b+1,r,k)==predicted(st,r,k),
    decreases k,
{
    reveal_with_fuel(spec_run_repeat,1);
    let x=st.regs[r as int];
    if x==0 || k==0 {
        assert(st.regs.update(r as int,x) =~= st.regs);
    } else {
        body(prog,rs,st,r,b);
        let post=spec_run_slice(prog,rs,st,b,b+1);
        countdown(prog,rs,post,r,b,(k-1) as nat);
        assert(predicted(post,r,(k-1) as nat).regs =~= predicted(st,r,k).regs);
    }
}

pub proof fn whole(rs:Seq<RegionDesc>,st:V1State,r:u8,k:u32)
    requires (r as int)<st.regs.len(), st.regs[r as int]>=0,
    ensures
        spec_run_prog(seq![OpV1::Repeat {fuel:k,cond_reg:r,body_len:1},dec(r)],rs,st)
           == predicted(st,r,k as nat),
{
    let p=seq![OpV1::Repeat {fuel:k,cond_reg:r,body_len:1},dec(r)];
    assert(p.len()==2 && p[1]==dec(r));
    countdown(p,rs,st,r,1,k as nat);
    reveal_with_fuel(spec_run_slice,2);
    assert(spec_run_slice(p,rs,predicted(st,r,k as nat),2,2)==predicted(st,r,k as nat));
}

// The executable answer is the projection of the actual IR result.
// A negative initial counter is outside the decreasing-to-zero domain.
pub open spec fn answer(x:i64,k:u32,prev:bool) -> Option<(i64,bool)> {
    if x<0 { None } else { Some((if x>k {(x-k) as i64} else {0i64},prev || x>k)) }
}

pub open spec fn countdown_program(r:u8,k:u32) -> Seq<OpV1> {
    seq![OpV1::Repeat {fuel:k,cond_reg:r,body_len:1},dec(r)]
}

pub proof fn lemma_countdown_answer(rs:Seq<RegionDesc>,st:V1State,r:u8,k:u32)
    requires (r as int)<st.regs.len(), st.regs[r as int]>=0,
    ensures ({
        let post=spec_run_prog(countdown_program(r,k),rs,st);
        answer(st.regs[r as int],k,st.fuel_exhausted)
            == Some((post.regs[r as int],post.fuel_exhausted))
    }),
{
    whole(rs,st,r,k);
}

pub fn eval_countdown_closed(x:i64,fuel:u32,prev_exhausted:bool) -> (v:Option<(i64,bool)>)
    ensures
        v==answer(x,fuel,prev_exhausted),
        forall|rs:Seq<RegionDesc>,st:V1State,r:u8|
            x>=0 && (r as int)<st.regs.len() && st.regs[r as int]==x && st.fuel_exhausted==prev_exhausted ==>
            ({let post=#[trigger] spec_run_prog(countdown_program(r,fuel),rs,st);
                v==Some((post.regs[r as int],post.fuel_exhausted))}),
{
    proof {
        assert forall|rs:Seq<RegionDesc>,st:V1State,r:u8|
            x>=0 && (r as int)<st.regs.len() && st.regs[r as int]==x && st.fuel_exhausted==prev_exhausted
            implies ({let post=#[trigger] spec_run_prog(countdown_program(r,fuel),rs,st);
                answer(x,fuel,prev_exhausted)==Some((post.regs[r as int],post.fuel_exhausted))}) by {
            lemma_countdown_answer(rs,st,r,fuel);
        }
    }
    if x<0 {None}
    else if x>fuel as i64 {Some((x-fuel as i64,true))}
    else {Some((0,prev_exhausted))}
}
}
}
pub use self::countdown::eval_countdown_closed;
