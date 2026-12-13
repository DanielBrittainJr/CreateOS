//! Host-only translation validation. A node denotes a function of the initial
//! state, row count and row index. One table therefore covers every uniform layout.
#![no_std]
extern crate block_ir_v1;
extern crate block_rewrite_v1;
extern crate block_q16_v2;
use block_ir_v1::*;
use block_rewrite_v1::{RwContract, spec_uniform_regions_wf, spec_obs_equiv_v1,
    spec_opt_ro_clean, spec_regs_adjacent, input, local, marked, agree};
use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma2_to64};

verus! {
pub const MAX_RW2_OPS: usize = 128;
// 48 seeds plus at most two nodes for each operation in both passes.
pub const MAX_RW_NODES_V2: usize = 576;
const SLOTS:usize = 48;

#[derive(Copy,Clone,PartialEq,Eq)]
pub struct RwMasks {
    pub ro_input_mask: u16,
    pub obs_mask: u16,
    pub has_obs_reg: bool,
    pub obs_reg: u8,
}

pub open spec fn masks_of(c: RwContract) -> RwMasks {
    RwMasks { ro_input_mask: c.ro_input_mask, obs_mask: c.obs_mask,
        has_obs_reg: c.has_obs_reg, obs_reg: c.obs_reg }
}

#[derive(Copy,Clone,Debug,PartialEq,Eq)]
pub enum RwErrV2 {
    TooLarge, UnsupportedOp, RoWrite, RegLocality,
    ObsRegionMismatch(u8), ObsRegMismatch, NodeOverflow,
}

fn locality(p:&[OpV1],c:&RwMasks) -> (res:Result<(),RwErrV2>)
    ensures res.is_ok() <==> spec_regs_adjacent(p@,c.has_obs_reg,c.obs_reg)
        && spec_opt_ro_clean(p@,c.ro_input_mask),
        res!=Err(RwErrV2::NodeOverflow),
{
    let r=c.obs_reg;
    let has=c.has_obs_reg;
    if has {
        if r>=32 {return Err(RwErrV2::RegLocality);}
        if p.len()>0 && !match p[p.len()-1] {
            OpV1::SetConst{dst,..} => dst==r,
            OpV1::Reduce{dst_reg,..} => dst_reg==r,
            _=>false,
        } {return Err(RwErrV2::RegLocality);}
    }
    let mut i=0usize;
    while i<p.len()
        invariant i<=p.len(),has==c.has_obs_reg,r==c.obs_reg,
            forall|j:int| 0<=j<i ==> #[trigger] local(p@,j,has,r),
            forall|j:int| 0<=j<i ==> (spec_op_writes_mask(#[trigger] p@[j]) & c.ro_input_mask)==0,
        decreases p.len()-i,
    {
        if op_writes_mask(p[i]) & c.ro_input_mask !=0 {return Err(RwErrV2::RoWrite);}
        let ok=match p[i] {
            OpV1::Fill{val_reg,..} => i>0 && (match p[i-1] {
                OpV1::SetConst{dst,..} => dst==val_reg, _=>false }),
            OpV1::SetConst{dst,..} => !(has) || dst!=r || i+1==p.len(),
            OpV1::Reduce{..} => i+1==p.len(),
            _=>true,
        };
        assert(ok == local(p@,i as int,has,r));
        if !ok {return Err(RwErrV2::RegLocality);}
        i=i+1;
    }
    Ok(())
}

// Slots 0..16 hold columns. Slots 16..48 hold scalar registers.
// Splat reads scalar row zero even in the original, non-local program.
#[derive(Copy,Clone,PartialEq,Eq)]
enum RwNode {
    Init(u8), RegInit(u8), Const(i64), Splat(u16), Un(UnOpV1,u16),
    Bin(BinOpV1,u16,u16), Sel(u16,u16,u16), RedAdd(u16),
}
type Val = spec_fn(V1State, nat, int) -> i64;
type Vals = Seq<Val>;
type Ids = [u16;SLOTS];
struct Table {
    nodes:[RwNode;MAX_RW_NODES_V2],
    used:usize,
    vals:Ghost<Vals>,
}
spec fn ready(t:RwNode,l:nat) -> bool {
    match t {
        RwNode::Splat(a) | RwNode::Un(_,a) | RwNode::RedAdd(a) => a<l,
        RwNode::Bin(_,a,b) => a<l && b<l,
        RwNode::Sel(a,b,c) => a<l && b<l && c<l,
        _=>true,
    }
}
spec fn meaning(t:RwNode,v:Vals) -> Val {
    match t {
        RwNode::Init(r) => |s:V1State,n:nat,k:int| s.mem[r*n+k],
        RwNode::RegInit(r) => |s:V1State,n:nat,k:int| s.regs[r as int],
        RwNode::Const(x) => |s:V1State,n:nat,k:int| x,
        RwNode::Splat(a) => {let f=v[a as int]; |s:V1State,n:nat,k:int| f(s,n,0) },
        RwNode::Un(op,a) => {let f=v[a as int]; |s:V1State,n:nat,k:int| spec_eval_un(op,f(s,n,k)) },
        RwNode::Bin(op,a,b) => {
            let f=v[a as int]; let g=v[b as int];
            |s:V1State,n:nat,k:int| spec_eval_bin(op,f(s,n,k),g(s,n,k))
        },
        RwNode::Sel(a,b,c) => {
            let f=v[a as int]; let g=v[b as int]; let h=v[c as int];
            |s:V1State,n:nat,k:int| spec_select_i64(f(s,n,k),g(s,n,k),h(s,n,k))
        },
        RwNode::RedAdd(a) => {
            let f=v[a as int];
            |s:V1State,n:nat,k:int| spec_fold(RedOp::Add,Seq::new(n,|j:int| f(s,n,j)))
        },
    }
}
spec fn extends(v:Vals,w:Vals) -> bool {
    v.len()<=w.len() && forall|i:int| 0<=i<v.len() ==> #[trigger] w[i]==v[i]
}
spec fn sound(t:Table) -> bool {
    &&& t.used==t.vals@.len() && t.used<=MAX_RW_NODES_V2
    &&& forall|i:int| 0<=i<t.used ==> (ready(#[trigger] t.nodes@[i],t.vals@.len())
        && t.vals@[i]==meaning(t.nodes@[i],t.vals@))
}
proof fn stable(t:RwNode,v:Vals,w:Vals)
    requires ready(t,v.len()),extends(v,w),
    ensures ready(t,w.len()),meaning(t,v)==meaning(t,w),
{ match t { RwNode::Splat(_) => {}, RwNode::Un(_,_)=>{}, RwNode::Bin(_,_,_)=>{},
    RwNode::Sel(_,_,_)=>{}, RwNode::RedAdd(_)=>{}, _=>{} } }

fn eq_un(a:UnOpV1,b:UnOpV1) -> (v:bool)
    ensures v <==> a==b,
{
    match a {
        UnOpV1::Copy => matches!(b,UnOpV1::Copy),
        UnOpV1::Neg => matches!(b,UnOpV1::Neg),
        UnOpV1::BitNot => matches!(b,UnOpV1::BitNot),
        UnOpV1::LogNot => matches!(b,UnOpV1::LogNot),
        UnOpV1::Abs => matches!(b,UnOpV1::Abs),
        UnOpV1::Popcnt => matches!(b,UnOpV1::Popcnt),
        UnOpV1::BitRev32 => matches!(b,UnOpV1::BitRev32),
    }
}
fn eq_bin(a:BinOpV1,b:BinOpV1) -> (v:bool)
    ensures v <==> a==b,
{
    match a {
        BinOpV1::Add => matches!(b,BinOpV1::Add),
        BinOpV1::Sub => matches!(b,BinOpV1::Sub),
        BinOpV1::Mul => matches!(b,BinOpV1::Mul),
        BinOpV1::DivS => matches!(b,BinOpV1::DivS),
        BinOpV1::RemS => matches!(b,BinOpV1::RemS),
        BinOpV1::DivU => matches!(b,BinOpV1::DivU),
        BinOpV1::RemU => matches!(b,BinOpV1::RemU),
        BinOpV1::And => matches!(b,BinOpV1::And),
        BinOpV1::Or => matches!(b,BinOpV1::Or),
        BinOpV1::Xor => matches!(b,BinOpV1::Xor),
        BinOpV1::Shl => matches!(b,BinOpV1::Shl),
        BinOpV1::ShrU => matches!(b,BinOpV1::ShrU),
        BinOpV1::ShrS => matches!(b,BinOpV1::ShrS),
        BinOpV1::Eq => matches!(b,BinOpV1::Eq),
        BinOpV1::Ne => matches!(b,BinOpV1::Ne),
        BinOpV1::LtS => matches!(b,BinOpV1::LtS),
        BinOpV1::LeS => matches!(b,BinOpV1::LeS),
        BinOpV1::LtU => matches!(b,BinOpV1::LtU),
        BinOpV1::MinS => matches!(b,BinOpV1::MinS),
        BinOpV1::MaxS => matches!(b,BinOpV1::MaxS),
        BinOpV1::Q16MulWide => matches!(b,BinOpV1::Q16MulWide),
    }
}
fn same_node(a:RwNode,b:RwNode) -> (v:bool)
    ensures v <==> a==b,
{
    match (a,b) {
        (RwNode::Init(i),RwNode::Init(j)) | (RwNode::RegInit(i),RwNode::RegInit(j)) => i==j,
        (RwNode::Const(i),RwNode::Const(j)) => i==j,
        (RwNode::Splat(i),RwNode::Splat(j)) | (RwNode::RedAdd(i),RwNode::RedAdd(j)) => i==j,
        (RwNode::Un(op,i),RwNode::Un(other,j)) => eq_un(op,other) && i==j,
        (RwNode::Bin(op,i,j),RwNode::Bin(other,k,l)) => eq_bin(op,other) && i==k && j==l,
        (RwNode::Sel(i,j,k),RwNode::Sel(l,m,o)) => i==l && j==m && k==o,
        _=>false,
    }
}

// The first occurrence of an interned node is stable across later inserts.
spec fn prefix_of(t:Table,u:Table) -> bool {
    t.used<=u.used && forall|j:int| 0<=j<t.used ==> #[trigger] u.nodes@[j]==t.nodes@[j]
}
spec fn first(t:Table,node:RwNode,id:u16) -> bool {
    &&& id<t.used && t.nodes@[id as int]==node
    &&& forall|j:int| 0<=j<id ==> #[trigger] t.nodes@[j]!=node
}
spec fn sum_key(a:u16,b:u16) -> RwNode {
    if a<=b {RwNode::Bin(BinOpV1::Add,a,b)} else {RwNode::Bin(BinOpV1::Add,b,a)}
}

fn intern(tab:&mut Table,node:RwNode) -> (out:Result<u16,RwErrV2>)
    requires sound(*old(tab)),ready(node,old(tab).vals@.len()),
    ensures sound(*final(tab)),extends(old(tab).vals@,final(tab).vals@),
        prefix_of(*old(tab),*final(tab)),final(tab).used<=old(tab).used+1,
        old(tab).used<MAX_RW_NODES_V2 ==> out.is_ok(),
        out.is_ok() ==> out->Ok_0<final(tab).used
            && final(tab).vals@[out->Ok_0 as int]==meaning(node,old(tab).vals@),
        out.is_ok() ==> first(*final(tab),node,out->Ok_0),
{
    let mut i=0usize;
    while i<tab.used
        invariant i<=tab.used,sound(*tab),*tab==*old(tab),
            forall|j:int| 0<=j<i ==> #[trigger] tab.nodes@[j]!=node,
        decreases tab.used-i,
    {
        if same_node(tab.nodes[i],node) {return Ok(i as u16);}
        i=i+1;
    }
    if i==MAX_RW_NODES_V2 {return Err(RwErrV2::NodeOverflow);}
    tab.nodes[i]=node;
    tab.used=i+1;
    proof {
        let v=tab.vals@;
        tab.vals=Ghost(v.push(meaning(node,v)));
        assert(extends(v,tab.vals@));
        assert forall|j:int| 0<=j<tab.used implies
            ready(#[trigger] tab.nodes@[j],tab.vals@.len()) && tab.vals@[j]==meaning(tab.nodes@[j],tab.vals@)
        by {
            if j<i { assert(tab.nodes@[j]==old(tab).nodes@[j]); }
            stable(tab.nodes@[j],v,tab.vals@);
        }
    }
    Ok(i as u16)
}
}

verus! {
spec fn comm(op:BinOpV1) -> bool {
    matches!(op,BinOpV1::Add|BinOpV1::Mul|BinOpV1::Q16MulWide|BinOpV1::And|BinOpV1::Or|BinOpV1::Xor|BinOpV1::Eq)
}
proof fn swap(op:BinOpV1,a:u16,b:u16,v:Vals)
    requires comm(op),a<v.len(),b<v.len(),
    ensures meaning(RwNode::Bin(op,a,b),v)==meaning(RwNode::Bin(op,b,a),v),
{
    let f=meaning(RwNode::Bin(op,a,b),v);
    let g=meaning(RwNode::Bin(op,b,a),v);
    assert forall|s:V1State,n:nat,k:int| #[trigger] f(s,n,k)==g(s,n,k) by {
        let x=(v[a as int])(s,n,k);
        let y=(v[b as int])(s,n,k);
        match op {
            BinOpV1::Add=>lemma_add_comm(x,y),
            BinOpV1::Mul=>lemma_mul_comm(x,y),
            BinOpV1::Q16MulWide=>lemma_q16_mul_wide_comm(x,y),
            BinOpV1::And=>lemma_and_comm(x,y),
            BinOpV1::Or=>lemma_or_comm(x,y),
            BinOpV1::Xor=>lemma_xor_comm(x,y),
            _=>{},
        }
    }
    assert(f =~= g);
}
proof fn qfold(t:Table,a:u16,b:u16,p:u16)
    requires sound(t),a<t.used,b<t.used,
        (p==a && (t.nodes@[b as int]==RwNode::Const(65536) || t.nodes@[a as int]==RwNode::Const(0)))
        || (p==b && (t.nodes@[a as int]==RwNode::Const(65536) || t.nodes@[b as int]==RwNode::Const(0))),
    ensures t.vals@[p as int]==meaning(RwNode::Bin(BinOpV1::Q16MulWide,a,b),t.vals@),
{
    let f=meaning(RwNode::Bin(BinOpV1::Q16MulWide,a,b),t.vals@);
    let g=t.vals@[p as int];
    assert forall|s:V1State,n:nat,k:int| #[trigger] f(s,n,k)==g(s,n,k) by {
        let x=(t.vals@[a as int])(s,n,k);
        let y=(t.vals@[b as int])(s,n,k);
        lemma_q16_mul_wide_id_right(x);
        lemma_q16_mul_wide_id_left(y);
        lemma_q16_mul_wide_zero_right(x);
        lemma_q16_mul_wide_zero_left(y);
    }
    assert(f =~= g);
}

// Only signed-positive powers with exponents 0 through 15 have an entry.
// In particular a single set bit in the sign position is not a candidate.
spec fn exponent_of(node: RwNode) -> Option<u64> {
    match node {
        RwNode::Const(1) => Some(0),
        RwNode::Const(2) => Some(1),
        RwNode::Const(4) => Some(2),
        RwNode::Const(8) => Some(3),
        RwNode::Const(16) => Some(4),
        RwNode::Const(32) => Some(5),
        RwNode::Const(64) => Some(6),
        RwNode::Const(128) => Some(7),
        RwNode::Const(256) => Some(8),
        RwNode::Const(512) => Some(9),
        RwNode::Const(1024) => Some(10),
        RwNode::Const(2048) => Some(11),
        RwNode::Const(4096) => Some(12),
        RwNode::Const(8192) => Some(13),
        RwNode::Const(16384) => Some(14),
        RwNode::Const(32768) => Some(15),
        _ => None,
    }
}

fn exponent(node: RwNode) -> (out: Option<u64>)
    ensures out.is_some() ==> out->Some_0 < 16
        && node == RwNode::Const(pow2(out->Some_0 as nat) as i64),
        out == exponent_of(node),
{
    proof { lemma2_to64(); }
    match node {
        RwNode::Const(1) => Some(0),
        RwNode::Const(2) => Some(1),
        RwNode::Const(4) => Some(2),
        RwNode::Const(8) => Some(3),
        RwNode::Const(16) => Some(4),
        RwNode::Const(32) => Some(5),
        RwNode::Const(64) => Some(6),
        RwNode::Const(128) => Some(7),
        RwNode::Const(256) => Some(8),
        RwNode::Const(512) => Some(9),
        RwNode::Const(1024) => Some(10),
        RwNode::Const(2048) => Some(11),
        RwNode::Const(4096) => Some(12),
        RwNode::Const(8192) => Some(13),
        RwNode::Const(16384) => Some(14),
        RwNode::Const(32768) => Some(15),
        _ => None,
    }
}

// T_sar. Intern the ordinary shift count and ShrS node, so both programs
// share a key even when the shift was encountered first.
fn intern_sar(tab: &mut Table, x: u16, s: u64) -> (out: Result<u16, RwErrV2>)
    requires sound(*old(tab)), x < old(tab).used, s < 16,
    ensures sound(*final(tab)), extends(old(tab).vals@, final(tab).vals@),
        prefix_of(*old(tab), *final(tab)), final(tab).used <= old(tab).used + 2,
        old(tab).used + 2 <= MAX_RW_NODES_V2 ==> out.is_ok(),
        out.is_ok() ==> out->Ok_0 < final(tab).used && (
            exists|j: u16| first(*final(tab), RwNode::Const((16-s) as i64), j)
                && #[trigger] first(*final(tab), RwNode::Bin(BinOpV1::ShrS, x, j), out->Ok_0)),
{
    let shift = (16 - s) as i64;
    let j = match intern(tab, RwNode::Const(shift)) { Ok(j) => j, Err(e) => return Err(e) };
    let result = intern(tab, RwNode::Bin(BinOpV1::ShrS, x, j));
    proof {
        if result.is_ok() {
            assert(first(*tab, RwNode::Const(shift), j));
            assert(first(*tab, RwNode::Bin(BinOpV1::ShrS, x, j), result->Ok_0));
        }
    }
    result
}

proof fn sar_sound(t: Table, u: Table, x: u16, y: u16, s: u64, id: u16)
    requires sound(t), sound(u), extends(t.vals@,u.vals@), x<t.used, y<t.used,
        s<16, t.nodes@[y as int]==RwNode::Const(pow2(s as nat) as i64),
        exists|j: u16| first(u, RwNode::Const((16-s) as i64), j)
            && #[trigger] first(u, RwNode::Bin(BinOpV1::ShrS, x, j), id),
    ensures u.vals@[id as int] == meaning(RwNode::Bin(BinOpV1::Q16MulWide,x,y),t.vals@),
{
    let j = choose|j: u16| first(u, RwNode::Const((16-s) as i64), j)
        && #[trigger] first(u, RwNode::Bin(BinOpV1::ShrS, x, j), id);
    let f = meaning(RwNode::Bin(BinOpV1::Q16MulWide,x,y),t.vals@);
    let g = u.vals@[id as int];
    assert forall|st:V1State,n:nat,k:int| #[trigger] f(st,n,k) == g(st,n,k) by {
        block_q16_v2::lemma_q16_mul_pow2_sar((t.vals@[x as int])(st,n,k),s);
    }
    assert(f =~= g);
}

// Characterize the canonical form for a column-zero input and a literal.
// This is also a sufficient, independently checkable acceptance condition.
spec fn literal_key(op:BinOpV1, y:i64) -> (BinOpV1,i64) {
    match (op,exponent_of(RwNode::Const(y))) {
        (BinOpV1::Q16MulWide,Some(s)) => (BinOpV1::ShrS,(16-s) as i64),
        _ => (op,y),
    }
}
spec fn named(t:Table,key:(BinOpV1,i64),id:u16) -> bool {
    exists|j:u16| first(t,RwNode::Const(key.1),j)
        && #[trigger] first(t,RwNode::Bin(key.0,0,j),id)
}
spec fn literal_form(p:Seq<OpV1>) -> bool {
    &&& p.len()==3
    &&& match p[0] { OpV1::SetConst{dst:0,val} => val!=65536 && val!=0, _=>false }
    &&& p[1]==(OpV1::Fill{dst:1,val_reg:0})
    &&& match p[2] { OpV1::MapBin{dst:2,a:0,b:1,op} =>
        matches!(op,BinOpV1::Q16MulWide|BinOpV1::ShrS), _=>false }
}
spec fn literal(p:Seq<OpV1>) -> i64 {
    match p[0] { OpV1::SetConst{val,..}=>val, _=>0 }
}
spec fn key_of(p:Seq<OpV1>) -> (BinOpV1,i64) {
    match p[2] { OpV1::MapBin{op,..}=>literal_key(op,literal(p)), _=>(BinOpV1::Add,0) }
}
spec fn lit_step(t:Table,p:Seq<OpV1>,ids:Seq<u16>,i:usize) -> bool {
    &&& i<3 ==> ids[0]==0
    &&& i==1 ==> first(t,RwNode::Const(literal(p)),ids[16])
    &&& i==2 ==> first(t,RwNode::Const(literal(p)),ids[1])
    &&& i==3 ==> named(t,key_of(p),ids[2])
}
fn number(tab:&mut Table,node:RwNode) -> (out:Result<u16,RwErrV2>)
    requires sound(*old(tab)),ready(node,old(tab).vals@.len()),
    ensures sound(*final(tab)),extends(old(tab).vals@,final(tab).vals@),
        prefix_of(*old(tab),*final(tab)),final(tab).used<=old(tab).used+2,
        old(tab).used+2<=MAX_RW_NODES_V2 ==> out.is_ok(),
        out.is_ok() ==> out->Ok_0<final(tab).used
            && final(tab).vals@[out->Ok_0 as int]==meaning(node,old(tab).vals@),
        out.is_ok() ==> match node {
            RwNode::Const(_) => first(*final(tab),node,out->Ok_0),
            RwNode::Splat(a) => old(tab).nodes@[a as int] is Const ==> out->Ok_0==a,
            RwNode::Bin(op,0,b) if matches!(op,BinOpV1::Q16MulWide|BinOpV1::ShrS) =>
                old(tab).nodes@[0]==RwNode::Init(0) ==> match old(tab).nodes@[b as int] {
                    RwNode::Const(y) => (y!=0 && y!=65536 && first(*old(tab),RwNode::Const(y),b))
                        ==> named(*final(tab),literal_key(op,y),out->Ok_0),
                    _=>true,
                },
            RwNode::Un(UnOpV1::Copy,a) => out->Ok_0==a,
            RwNode::Bin(BinOpV1::Add,a,b) => first(*final(tab),sum_key(a,b),out->Ok_0),
            _=>true,
        },
{
    match node {
        RwNode::Un(UnOpV1::Copy,a) => {
            assert(meaning(node,tab.vals@) =~= tab.vals@[a as int]);
            Ok(a)
        },
        RwNode::Splat(a) => {
            if matches!(tab.nodes[a as usize],RwNode::Const(_)) {
                assert(meaning(node,tab.vals@) =~= tab.vals@[a as int]);
                Ok(a)
            } else { intern(tab,node) }
        },
        RwNode::Bin(op,a,b) => {
            // Both operands may be powers. Choosing just the right-hand one
            // would lose commutativity, and zero/identity can also overlap
            // the shift rule. Resolve these overlaps to a literal value.
            if let (RwNode::Const(x), RwNode::Const(y)) =
                (tab.nodes[a as usize], tab.nodes[b as usize]) {
                let both_powers = matches!(op,BinOpV1::Q16MulWide)
                    && exponent(RwNode::Const(x)).is_some() && exponent(RwNode::Const(y)).is_some();
                let shifted_power = matches!(op,BinOpV1::ShrS) && y>=1 && y<=16
                    && (x==0 || x==65536 || exponent(RwNode::Const(x)).is_some());
                if both_powers || shifted_power {
                    let lit = RwNode::Const(eval_bin(op,x,y));
                    assert(meaning(node,tab.vals@) =~= meaning(lit,tab.vals@));
                    return intern(tab,lit);
                }
            }
            if matches!(op,BinOpV1::Q16MulWide) {
                if matches!(tab.nodes[b as usize],RwNode::Const(65536)) || matches!(tab.nodes[a as usize],RwNode::Const(0)) {
                    proof {qfold(*tab,a,b,a);}
                    return Ok(a);
                }
                if matches!(tab.nodes[a as usize],RwNode::Const(65536)) || matches!(tab.nodes[b as usize],RwNode::Const(0)) {
                    proof {qfold(*tab,a,b,b);}
                    return Ok(b);
                }
                if let Some(s) = exponent(tab.nodes[b as usize]) {
                    let out = intern_sar(tab,a,s);
                    proof { if out.is_ok() { sar_sound(*old(tab),*tab,a,b,s,out->Ok_0); } }
                    return out;
                }
                if let Some(s) = exponent(tab.nodes[a as usize]) {
                    proof { swap(op,a,b,tab.vals@); }
                    let out = intern_sar(tab,b,s);
                    proof { if out.is_ok() { sar_sound(*old(tab),*tab,b,a,s,out->Ok_0); } }
                    return out;
                }
            }
            if a>b && matches!(op,BinOpV1::Add|BinOpV1::Mul|BinOpV1::Q16MulWide|BinOpV1::And|BinOpV1::Or|BinOpV1::Xor|BinOpV1::Eq) {
                proof { swap(op,a,b,tab.vals@); }
                intern(tab,RwNode::Bin(op,b,a))
            } else { intern(tab,node) }
        },
        _=>intern(tab,node),
    }
}

spec fn valid_ids(ids:Seq<u16>,v:Vals) -> bool {
    ids.len()==SLOTS && forall|i:int| 0<=i<SLOTS ==> #[trigger] ids[i]<v.len()
}
spec fn initial(i:int) -> RwNode {
    if i<16 {RwNode::Init(i as u8)} else {RwNode::RegInit((i-16) as u8)}
}
spec fn seed_values() -> Vals {
    Seq::new(SLOTS as nat,|i:int| meaning(initial(i),Seq::empty()))
}
spec fn seed_ids() -> Seq<u16> {
    Seq::new(SLOTS as nat,|i:int| i as u16)
}

// These nodes are distinct by construction. Neither pass needs to search
// the table for them, and both start with the same physical-to-symbolic map.
fn start() -> (out:(Table,Ids))
    ensures sound(out.0),out.0.nodes@[0]==RwNode::Init(0),out.0.used==SLOTS,out.0.vals@==seed_values(),out.1@==seed_ids(),
{
    let mut nodes=[RwNode::Init(0);MAX_RW_NODES_V2];
    let mut ids=[0u16;SLOTS];
    let mut i=0usize;
    while i<SLOTS
        invariant i<=SLOTS,forall|j:int| 0<=j<i ==> #[trigger] nodes@[j]==initial(j) && ids@[j]==j,
        decreases SLOTS-i,
    {
        nodes[i]=if i<16 {RwNode::Init(i as u8)} else {RwNode::RegInit((i-16) as u8)};
        ids[i]=i as u16;
        i=i+1;
    }
    proof {
        assert(ids@ =~= seed_ids()) by {
            assert forall|j:int| 0<=j<SLOTS implies #[trigger] ids@[j]==seed_ids()[j] by {
                assert(nodes@[j]==initial(j));
            }
        }
        assert forall|j:int| 0<=j<SLOTS implies ready(#[trigger] nodes@[j],seed_values().len())
            && seed_values()[j]==meaning(nodes@[j],seed_values()) by {
            stable(initial(j),Seq::empty(),seed_values());
        }
    }
    (Table{nodes,used:SLOTS,vals:Ghost(seed_values())},ids)
}
}

verus! {
spec fn plan(op:OpV1,m:Seq<u16>,d:usize,t:RwNode) -> bool {
    match op {
        OpV1::SetConst{dst,val} => dst<32 && d==16+dst && t==RwNode::Const(val),
        OpV1::Fill{dst,val_reg} => dst<16 && val_reg<32 && d==dst && t==RwNode::Splat(m[16+val_reg]),
        OpV1::MapUn{dst,src,op:u} => dst<16 && src<16 && d==dst && t==RwNode::Un(u,m[src as int]),
        OpV1::MapBin{dst,a,b,op:u} => dst<16 && a<16 && b<16 && d==dst && t==RwNode::Bin(u,m[a as int],m[b as int]),
        OpV1::MapSelect{dst,cond,t:x,f} => dst<16 && cond<16 && x<16 && f<16 && d==dst
            && t==RwNode::Sel(m[cond as int],m[x as int],m[f as int]),
        OpV1::Reduce{dst_reg,src,op:RedOp::Add} => dst_reg<32 && src<16 && d==16+dst_reg && t==RwNode::RedAdd(m[src as int]),
        _=>false,
    }
}
// A sufficient condition for acceptance, independent of the semantic proof:
// any number of copies feeding one final Add, observed at its destination.
spec fn is_copy(op:OpV1) -> bool {
    match op {OpV1::MapUn{dst,src,op:UnOpV1::Copy} => dst<16 && src<16,_=>false}
}
spec fn is_add(op:OpV1) -> bool {
    match op {OpV1::MapBin{dst,a,b,op:BinOpV1::Add} => dst<16 && a<16 && b<16,_=>false}
}
spec fn routed(p:Seq<OpV1>) -> bool {
    p.len()>0 && is_add(p.last()) && forall|i:int| 0<=i<p.len()-1 ==> is_copy(#[trigger] p[i])
}
spec fn aliases(p:Seq<OpV1>,i:int) -> Seq<u16>
    decreases i,
{
    if i<=0 {seed_ids()} else {
        let m=aliases(p,i-1);
        match p[i-1] {
            OpV1::MapUn{dst,src,..}=>m.update(dst as int,m[src as int]),
            _=>m,
        }
    }
}
spec fn dst_of(p:Seq<OpV1>) -> int {
    match p.last() {OpV1::MapBin{dst,..}=>dst as int,_=>0}
}
spec fn add_key(p:Seq<OpV1>) -> RwNode {
    let m=aliases(p,p.len()-1);
    match p.last() {OpV1::MapBin{a,b,..}=>sum_key(m[a as int],m[b as int]),_=>RwNode::Init(0)}
}

fn decode(op:OpV1,m:&Ids,Ghost(v):Ghost<Vals>) -> (res:Option<(usize,RwNode)>)
    requires valid_ids(m@,v),
    ensures (match op {
            OpV1::SetConst{dst:0,..} | OpV1::Fill{dst:1,val_reg:0} => true,
            OpV1::MapBin{dst:2,a:0,b:1,op} => matches!(op,BinOpV1::Q16MulWide|BinOpV1::ShrS),
            _=>false,
        }) ==> res.is_some(),
        (is_copy(op) || is_add(op)) ==> res.is_some(),
        res.is_some() ==> ({
        let (d,t)=res->Some_0;
        d<SLOTS && plan(op,m@,d,t) && ready(t,v.len())
    }),
{
    match op {
        OpV1::SetConst{dst,val} if dst<32 => Some((16+dst as usize,RwNode::Const(val))),
        OpV1::Fill{dst,val_reg} if dst<16 && val_reg<32 =>
            Some((dst as usize,RwNode::Splat(m[16+val_reg as usize]))),
        OpV1::MapUn{dst,src,op:u} if dst<16 && src<16
            && matches!(u,UnOpV1::Copy|UnOpV1::Neg|UnOpV1::BitNot|UnOpV1::LogNot) =>
            Some((dst as usize,RwNode::Un(u,m[src as usize]))),
        OpV1::MapBin{dst,a,b,op:u} if dst<16 && a<16 && b<16
            && matches!(u,BinOpV1::Add|BinOpV1::Sub|BinOpV1::Mul|BinOpV1::Q16MulWide|BinOpV1::And
                |BinOpV1::Or|BinOpV1::Xor|BinOpV1::Eq|BinOpV1::LtS|BinOpV1::LtU|BinOpV1::ShrS) =>
            Some((dst as usize,RwNode::Bin(u,m[a as usize],m[b as usize]))),
        OpV1::MapSelect{dst,cond,t:x,f} if dst<16 && cond<16 && x<16 && f<16 =>
            Some((dst as usize,RwNode::Sel(m[cond as usize],m[x as usize],m[f as usize]))),
        OpV1::Reduce{dst_reg,src,op:RedOp::Add} if dst_reg<32 && src<16 =>
            Some((16+dst_reg as usize,RwNode::RedAdd(m[src as usize]))),
        _=>None,
    }
}

spec fn at(st:V1State,n:usize,i:int,k:int) -> i64 {
    if i<16 {st.mem[i*n+k]} else {st.regs[i-16]}
}
spec fn in_slot(n:usize,i:int,k:int) -> bool {
    0<=i<SLOTS && (if i<16 {0<=k<n} else {k==0})
}
spec fn models(m:Seq<u16>,v:Vals,c:RwContract,s:V1State,st:V1State) -> bool {
    &&& st.mem.len()==s.mem.len() && st.regs.len()==MAX_REGS
    &&& st.fuel_exhausted==s.fuel_exhausted
    &&& forall|i:int,k:int| in_slot(c.nrows,i,k) ==>
        #[trigger] at(st,c.nrows,i,k)==(v[m[i] as int])(s,c.nrows as nat,k)
}

proof fn ordered(i:int,j:int,k:int,n:usize)
    requires 0<=i<j,0<=k<n,
    ensures i*n+k<j*n,
{ assert(i*n+k<j*n) by (nonlinear_arith) requires i<j,0<=k<n; }

proof fn layout(c:RwContract,s:V1State,i:int,k:int,d:usize)
    requires input(c,s),0<=i<16,0<=k<c.nrows,d<16,
    ensures 0<=i*c.nrows+k<s.mem.len(),
        (c.regions@[d as int].offset<=i*c.nrows+k<c.regions@[d as int].offset+c.regions@[d as int].len)
            <==> i==d,
{
    let n=c.nrows;
    ordered(i,16,k,n);
    assert(i*n>=0) by (nonlinear_arith) requires 0<=i;
    if i<d { ordered(i,d as int,k,n); }
    if d<i {
        ordered(d as int,i,n-1,n);
        assert(i*n+k>=i*n);
    }
}

proof fn column(c:RwContract,s:V1State,st:V1State,m:Seq<u16>,v:Vals,r:int)
    requires input(c,s),models(m,v,c,s,st),0<=r<16,valid_ids(m,v),
    ensures spec_region_seq(c.regions@,st.mem,r)==Seq::new(c.nrows as nat,|j:int| (v[m[r] as int])(s,c.nrows as nat,j)),
{
    let n=c.nrows;
    let a=spec_region_seq(c.regions@,st.mem,r);
    let b=Seq::new(n as nat,|j:int| (v[m[r] as int])(s,c.nrows as nat,j));
    assert(0<=r*n && r*n+n<=16*n) by (nonlinear_arith) requires 0<=r<16;
    assert(a.len()==n);
    assert forall|k:int| 0<=k<n implies #[trigger] a[k]==b[k] by {
        assert(at(st,n,r,k)==(v[m[r] as int])(s,c.nrows as nat,k));
    }
    assert(a =~= b);
}

proof fn cell(op:OpV1,m:Seq<u16>,v:Vals,d:usize,t:RwNode,c:RwContract,s:V1State,st:V1State,i:int,k:int)
    requires input(c,s),valid_ids(m,v),models(m,v,c,s,st),plan(op,m,d,t),in_slot(c.nrows,i,k),
    ensures at(spec_step_op(op,c.regions@,st),c.nrows,i,k)
        == if i==d {meaning(t,v)(s,c.nrows as nat,k)} else {at(st,c.nrows,i,k)},
{
    let n=c.nrows;
    if i<16 && d<16 {layout(c,s,i,k,d);}
    match op {
        OpV1::SetConst{..}=>{},
        OpV1::Fill{val_reg,..}=>{
            assert(at(st,n,16+val_reg,0)==(v[m[16+val_reg] as int])(s,c.nrows as nat,0));
        },
        OpV1::MapUn{src,..}=>{if i==d {assert(at(st,n,src as int,k)==(v[m[src as int] as int])(s,c.nrows as nat,k));}},
        OpV1::MapBin{a,b,..}=>{if i==d {
            assert(at(st,n,a as int,k)==(v[m[a as int] as int])(s,c.nrows as nat,k));
            assert(at(st,n,b as int,k)==(v[m[b as int] as int])(s,c.nrows as nat,k));
        }},
        OpV1::MapSelect{cond,t:x,f,..}=>{if i==d {
            assert(at(st,n,cond as int,k)==(v[m[cond as int] as int])(s,c.nrows as nat,k));
            assert(at(st,n,x as int,k)==(v[m[x as int] as int])(s,c.nrows as nat,k));
            assert(at(st,n,f as int,k)==(v[m[f as int] as int])(s,c.nrows as nat,k));
        }},
        OpV1::Reduce{src,..}=>{column(c,s,st,m,v,src as int);},
        _=>{},
    }
}

proof fn advance(op:OpV1,m:Seq<u16>,v:Vals,d:usize,t:RwNode,c:RwContract,s:V1State,st:V1State,w:Vals,id:u16)
    requires input(c,s),valid_ids(m,v),models(m,v,c,s,st),plan(op,m,d,t),
        extends(v,w),id<w.len(),w[id as int]==meaning(t,v),
    ensures models(m.update(d as int,id),w,c,s,spec_step_op(op,c.regions@,st)),
{
    let post=spec_step_op(op,c.regions@,st);
    let next=m.update(d as int,id);
    assert forall|i:int,k:int| in_slot(c.nrows,i,k) implies
        #[trigger] at(post,c.nrows,i,k)==(w[next[i] as int])(s,c.nrows as nat,k) by {
        cell(op,m,v,d,t,c,s,st,i,k);
        assert(at(st,c.nrows,i,k)==(v[m[i] as int])(s,c.nrows as nat,k));
    }
}
}

verus! {
spec fn sim(p:Seq<OpV1>,i:int,m:Seq<u16>,v:Vals,c:RwContract,f:spec_fn(V1State)->V1State) -> bool {
    forall|s:V1State| #[trigger] input(c,s) ==> (
        models(m,v,c,s,f(s)) && spec_run_slice(p,c.regions@,f(s),i,p.len() as int)==spec_run_prog(p,c.regions@,s))
}

proof fn sim_next(p:Seq<OpV1>,i:int,m:Seq<u16>,v:Vals,d:usize,t:RwNode,c:RwContract,
    f:spec_fn(V1State)->V1State,w:Vals,id:u16)
    requires 0<=i<p.len(),valid_ids(m,v),sim(p,i,m,v,c,f),plan(p[i],m,d,t),
        extends(v,w),id<w.len(),w[id as int]==meaning(t,v),
    ensures sim(p,i+1,m.update(d as int,id),w,c,|s:V1State| spec_step_op(p[i],c.regions@,f(s))),
{
    assert forall|s:V1State| #[trigger] input(c,s) implies ({
        let st=spec_step_op(p[i],c.regions@,f(s));
        models(m.update(d as int,id),w,c,s,st)
        && spec_run_slice(p,c.regions@,st,i+1,p.len() as int)==spec_run_prog(p,c.regions@,s)
    }) by {
        advance(p[i],m,v,d,t,c,s,f(s),w,id);
        reveal_with_fuel(spec_run_slice,1);
    }
}

spec fn solved(p:Seq<OpV1>,m:Seq<u16>,v:Vals,c:RwContract) -> bool {
    valid_ids(m,v) && forall|s:V1State| #[trigger] input(c,s) ==> models(m,v,c,s,spec_run_prog(p,c.regions@,s))
}


type Prefix = spec_fn(RwContract) -> spec_fn(V1State) -> V1State;
spec fn sim_all(p:Seq<OpV1>,i:int,m:Seq<u16>,v:Vals,f:Prefix) -> bool {
    forall|c:RwContract| #[trigger] sim(p,i,m,v,c,f(c))
}
spec fn solved_all(p:Seq<OpV1>,m:Seq<u16>,v:Vals) -> bool {
    forall|c:RwContract| #[trigger] solved(p,m,v,c)
}

proof fn init_sim(p:Seq<OpV1>,ids:Seq<u16>,v:Vals,c:RwContract)
    requires ids==seed_ids(),extends(seed_values(),v),
    ensures sim(p,0,ids,v,c,|s:V1State| s),
{
    assert forall|s:V1State| #[trigger] input(c,s) implies models(ids,v,c,s,s) by {
        assert forall|j:int,k:int| in_slot(c.nrows,j,k) implies
            #[trigger] at(s,c.nrows,j,k)==(v[ids[j] as int])(s,c.nrows as nat,k) by {
            assert(v[j]==seed_values()[j]);
            stable(initial(j),Seq::empty(),v);
        }
    }
}
fn symbolic(tab:&mut Table,seed:&Ids,p:&[OpV1]) -> (res:Result<Ids,RwErrV2>)
    requires sound(*old(tab)),seed@==seed_ids(),old(tab).nodes@[0]==RwNode::Init(0),
        extends(seed_values(),old(tab).vals@),old(tab).used+2*p.len()<=MAX_RW_NODES_V2,
    ensures sound(*final(tab)),extends(old(tab).vals@,final(tab).vals@),
        prefix_of(*old(tab),*final(tab)),final(tab).used<=old(tab).used+2*p.len(),
        res!=Err(RwErrV2::NodeOverflow),
        final(tab).nodes@[0]==RwNode::Init(0),
        literal_form(p@) ==> res.is_ok() && named(*final(tab),key_of(p@),(res->Ok_0)@[2]),
        routed(p@) ==> res.is_ok() && first(*final(tab),add_key(p@),(res->Ok_0)@[dst_of(p@)]),
        res.is_ok() ==> solved_all(p@,(res->Ok_0)@,final(tab).vals@),
{
    let mut ids=*seed;
    let mut i=0usize;
    let ghost mut f:Prefix=|c:RwContract| |s:V1State| s;
    proof {
        assert forall|c:RwContract| #[trigger] sim(p@,0,ids@,tab.vals@,c,f(c)) by {
            init_sim(p@,ids@,tab.vals@,c);
        }
    }
    while i<p.len()
        invariant i<=p.len(),sound(*tab),extends(old(tab).vals@,tab.vals@),
            prefix_of(*old(tab),*tab),tab.used<=old(tab).used+2*i,old(tab).used+2*p.len()<=MAX_RW_NODES_V2,
            tab.nodes@[0]==RwNode::Init(0),
            literal_form(p@) ==> lit_step(*tab,p@,ids@,i),
            routed(p@) && i<p.len() ==> ids@==aliases(p@,i as int),
            routed(p@) && i==p.len() ==> first(*tab,add_key(p@),ids@[dst_of(p@)]),
            valid_ids(ids@,tab.vals@),sim_all(p@,i as int,ids@,tab.vals@,f),
        decreases p.len()-i,
    {
        let ghost v=tab.vals@;
        assert(routed(p@) ==> (if i+1==p.len() {is_add(p@[i as int])} else {is_copy(p@[i as int])}));
        let (d,t)=match decode(p[i],&ids,Ghost(v)) {Some(z)=>z,None=>return Err(RwErrV2::UnsupportedOp)};
        let id=match number(tab,t) {Ok(id)=>id,Err(e)=>return Err(e)};
        proof {
            let g:Prefix=|c:RwContract| |s:V1State| spec_step_op(p@[i as int],c.regions@,f(c)(s));
            assert forall|c:RwContract| #[trigger] sim(p@,i+1,ids@.update(d as int,id),tab.vals@,c,g(c)) by {
                sim_next(p@,i as int,ids@,v,d,t,c,f(c),tab.vals@,id);
            }
            f=g;
        }
        ids[d]=id;
        proof {
            if routed(p@) {
                if i+1<p.len() {
                    assert(aliases(p@,i as int+1)==ids@);
                } else {
                    assert(first(*tab,add_key(p@),ids@[dst_of(p@)]));
                }
            }
        }
        i=i+1;
    }
    proof {
        assert forall|c:RwContract| #[trigger] solved(p@,ids@,tab.vals@,c) by {
            assert(sim(p@,i as int,ids@,tab.vals@,c,f(c)));
            assert forall|s:V1State| #[trigger] input(c,s) implies
                models(ids@,tab.vals@,c,s,spec_run_prog(p@,c.regions@,s)) by {
                reveal_with_fuel(spec_run_slice,1);
                assert(spec_run_slice(p@,c.regions@,f(c)(s),i as int,i as int)==f(c)(s));
            }
        }
    }
    Ok(ids)
}

spec fn matching(a:Seq<u16>,b:Seq<u16>,c:RwMasks) -> bool {
    &&& c.has_obs_reg ==> a[16+c.obs_reg]==b[16+c.obs_reg]
    &&& forall|j:int| 0<=j<16 && marked(c.obs_mask,j) ==> #[trigger] a[j]==b[j]
}
proof fn finish(p:Seq<OpV1>,q:Seq<OpV1>,a:Seq<u16>,b:Seq<u16>,v:Vals,w:Vals,c:RwContract)
    requires solved(p,a,v,c),solved(q,b,w,c),extends(v,w),matching(a,b,masks_of(c)),
        spec_uniform_regions_wf(c.regions@,c.mem_len as int,c.nrows),c.has_obs_reg ==> c.obs_reg<32,
    ensures spec_obs_equiv_v1(p,q,c),
{
    assert forall|s:V1State| #[trigger] input(c,s) implies
        agree(spec_run_prog(p,c.regions@,s),spec_run_prog(q,c.regions@,s),s,c) by {
        let x=spec_run_prog(p,c.regions@,s);
        let y=spec_run_prog(q,c.regions@,s);
        if c.has_obs_reg {
            let i=16+c.obs_reg;
            assert(at(x,c.nrows,i,0)==(v[a[i] as int])(s,c.nrows as nat,0));
            assert(at(y,c.nrows,i,0)==(w[b[i] as int])(s,c.nrows as nat,0));
        }
        assert forall|r:int| 0<=r<MAX_REGIONS && marked(c.obs_mask,r) implies
            #[trigger] spec_region_seq(c.regions@,x.mem,r)==spec_region_seq(c.regions@,y.mem,r) by {
            column(c,s,x,a,v,r);
            column(c,s,y,b,w,r);
            assert(v[a[r] as int]==w[b[r] as int]);
            assert(spec_region_seq(c.regions@,x.mem,r) =~= spec_region_seq(c.regions@,y.mem,r));
        }
    }
}

fn check_columns(a:&Ids,b:&Ids,mask:u16) -> (out:Result<(),RwErrV2>)
    ensures out!=Err(RwErrV2::NodeOverflow),
        out.is_ok() <==> forall|j:int| 0<=j<16 && marked(mask,j) ==> #[trigger] a@[j]==b@[j],
{
    let mut r=0usize;
    while r<MAX_REGIONS
        invariant r<=MAX_REGIONS,
            forall|j:int| 0<=j<r && marked(mask,j) ==> #[trigger] a@[j]==b@[j],
        decreases MAX_REGIONS-r,
    {
        if ((mask >> (r as u16)) & 1)==1 && a[r]!=b[r] {
            return Err(RwErrV2::ObsRegionMismatch(r as u8));
        }
        r=r+1;
    }
    Ok(())
}

proof fn first_unique(t:Table,u:Table,n:RwNode,a:u16,b:u16)
    requires prefix_of(t,u),first(t,n,a),first(u,n,b),
    ensures a==b,
{
    assert(u.nodes@[a as int]==n);
    if b<a {assert(t.nodes@[b as int]==n);}
}

pub closed spec fn accepts_sum(p:Seq<OpV1>,q:Seq<OpV1>,c:RwMasks) -> bool {
    &&& !c.has_obs_reg && p.len()<=MAX_RW2_OPS && q.len()<=MAX_RW2_OPS
    &&& spec_opt_ro_clean(q,c.ro_input_mask) && spec_regs_adjacent(q,false,c.obs_reg)
    &&& routed(p) && routed(q) && dst_of(p)==dst_of(q) && add_key(p)==add_key(q)
    &&& forall|j:int| 0<=j<16 && #[trigger] marked(c.obs_mask,j) ==> j==dst_of(p)
}


proof fn same_key(t:Table,u:Table,k:(BinOpV1,i64),l:(BinOpV1,i64),a:u16,b:u16)
    requires prefix_of(t,u),named(t,k,a),named(u,l,b),
    ensures (k==l) <==> (a==b),
{
    let i=choose|i:u16| first(t,RwNode::Const(k.1),i)
        && #[trigger] first(t,RwNode::Bin(k.0,0,i),a);
    let j=choose|j:u16| first(u,RwNode::Const(l.1),j)
        && #[trigger] first(u,RwNode::Bin(l.0,0,j),b);
    if k==l {
        first_unique(t,u,RwNode::Const(k.1),i,j);
        first_unique(t,u,RwNode::Bin(k.0,0,i),a,b);
    }
    if a==b {
        assert(u.nodes@[a as int]==t.nodes@[a as int]);
        assert(u.nodes@[i as int]==t.nodes@[i as int]);
    }
}

pub closed spec fn literal_pair(p:Seq<OpV1>,q:Seq<OpV1>,m:RwMasks) -> bool {
    &&& literal_form(p) && literal_form(q)
    &&& !m.has_obs_reg && marked(m.obs_mask,2)
    &&& forall|j:int| 0<=j<16 && #[trigger] marked(m.obs_mask,j) ==> j==2
    &&& spec_opt_ro_clean(q,m.ro_input_mask) && spec_regs_adjacent(q,false,m.obs_reg)
}
pub closed spec fn same_literal_key(p:Seq<OpV1>,q:Seq<OpV1>) -> bool { key_of(p)==key_of(q) }

spec fn certificate(p:Seq<OpV1>,q:Seq<OpV1>,m:RwMasks,a:Seq<u16>,b:Seq<u16>,v:Vals,w:Vals) -> bool {
    solved_all(p,a,v) && solved_all(q,b,w) && extends(v,w) && matching(a,b,m)
}
pub closed spec fn spec_decided_v2(p:Seq<OpV1>,q:Seq<OpV1>,m:RwMasks) -> bool {
    &&& spec_opt_ro_clean(q,m.ro_input_mask) && spec_regs_adjacent(q,m.has_obs_reg,m.obs_reg)
    &&& exists|a:Seq<u16>,b:Seq<u16>,v:Vals,w:Vals| #[trigger] certificate(p,q,m,a,b,v,w)
}

pub proof fn lemma_decide_sound(p:Seq<OpV1>,q:Seq<OpV1>,m:RwMasks,c:RwContract)
    requires spec_decided_v2(p,q,m), masks_of(c)==m,
        spec_uniform_regions_wf(c.regions@,c.mem_len as int,c.nrows),
    ensures spec_obs_equiv_v1(p,q,c),
{
    let (a,b,v,w)=choose|a:Seq<u16>,b:Seq<u16>,v:Vals,w:Vals| #[trigger] certificate(p,q,m,a,b,v,w);
    finish(p,q,a,b,v,w,c);
}

pub fn check_rewrite_v2(orig: &[OpV1], opt: &[OpV1], m: &RwMasks) -> (res: Result<(), RwErrV2>)
    ensures
        res != Err(RwErrV2::NodeOverflow),
        accepts_sum(orig@,opt@,*m) ==> res.is_ok(),
        literal_pair(orig@,opt@,*m) ==> (res.is_ok() <==> same_literal_key(orig@,opt@)),
        res.is_ok() ==> spec_decided_v2(orig@,opt@,*m),
        res.is_ok() ==> spec_opt_ro_clean(opt@,m.ro_input_mask)
            && spec_regs_adjacent(opt@,m.has_obs_reg,m.obs_reg),
        res.is_ok() ==> forall|c:RwContract| #[trigger] masks_of(c)==*m
            && spec_uniform_regions_wf(c.regions@,c.mem_len as int,c.nrows)
            ==> spec_obs_equiv_v1(orig@,opt@,c),
{
    if orig.len()>MAX_RW2_OPS || opt.len()>MAX_RW2_OPS {return Err(RwErrV2::TooLarge);}
    let (mut tab,seed)=start();
    let a=match symbolic(&mut tab,&seed,orig) {Ok(m)=>m,Err(e)=>return Err(e)};
    let ghost v=tab.vals@;
    let ghost mid=tab;
    let b=match symbolic(&mut tab,&seed,opt) {Ok(m)=>m,Err(e)=>return Err(e)};
    if let Err(e)=locality(opt,m) {return Err(e);}
    if m.has_obs_reg && a[16+m.obs_reg as usize]!=b[16+m.obs_reg as usize] {return Err(RwErrV2::ObsRegMismatch);}
    proof {
        if literal_pair(orig@,opt@,*m) {
            same_key(mid,tab,key_of(orig@),key_of(opt@),a@[2],b@[2]);
            assert(matching(a@,b@,*m) <==> same_literal_key(orig@,opt@));
        }
        if accepts_sum(orig@,opt@,*m) {
            let d=dst_of(orig@);
            first_unique(mid,tab,add_key(orig@),a@[d],b@[d]);
            assert(matching(a@,b@,*m));
        }
    }
    if let Err(e)=check_columns(&a,&b,m.obs_mask) {return Err(e);}
    proof {
        if matching(a@,b@,*m) {
            assert(certificate(orig@,opt@,*m,a@,b@,v,tab.vals@));
            assert(spec_decided_v2(orig@,opt@,*m));
            assert forall|c:RwContract| #[trigger] masks_of(c)==*m
                && spec_uniform_regions_wf(c.regions@,c.mem_len as int,c.nrows)
                implies spec_obs_equiv_v1(orig@,opt@,c) by {
                lemma_decide_sound(orig@,opt@,*m,c);
            }
        }
    }
    Ok(())
}
}

verus! {
pub open spec fn witness_contract() -> RwContract {
    RwContract {
        regions:[
            RegionDesc{offset:0,len:1},
            RegionDesc{offset:1,len:1},
            RegionDesc{offset:2,len:1},
            RegionDesc{offset:3,len:1},
            RegionDesc{offset:4,len:1},
            RegionDesc{offset:5,len:1},
            RegionDesc{offset:6,len:1},
            RegionDesc{offset:7,len:1},
            RegionDesc{offset:8,len:1},
            RegionDesc{offset:9,len:1},
            RegionDesc{offset:10,len:1},
            RegionDesc{offset:11,len:1},
            RegionDesc{offset:12,len:1},
            RegionDesc{offset:13,len:1},
            RegionDesc{offset:14,len:1},
            RegionDesc{offset:15,len:1},
        ],
        mem_len:16,nrows:1,ro_input_mask:1,obs_mask:4,has_obs_reg:false,obs_reg:0,
    }
}
spec fn witness_state() -> V1State {
    V1State{mem:Seq::new(16,|i:int| if i==0 {1i64} else {0i64}),
        regs:Seq::new(32,|i:int| 0i64),fuel_exhausted:false}
}
pub open spec fn bad() -> Seq<OpV1> {
    seq![OpV1::MapUn{dst:2,src:0,op:UnOpV1::Copy},OpV1::MapBin{dst:2,a:2,b:2,op:BinOpV1::Add}]
}
pub open spec fn folded() -> Seq<OpV1> {seq![OpV1::MapBin{dst:2,a:0,b:2,op:BinOpV1::Add}]}

proof fn lemma_positive_witness()
    ensures input(witness_contract(),witness_state()),
        spec_obs_equiv_v1(folded(),folded(),witness_contract()),
        spec_opt_ro_clean(folded(),1),spec_regs_adjacent(folded(),false,0),
{
    let c=witness_contract();
    assert forall|r:int| 0<=r<16 implies
        #[trigger] c.regions@[r].offset==r && c.regions@[r].len==1 by {
        if r==0 {assert(c.regions@[0].offset==0 && c.regions@[0].len==1);}
        if r==1 {assert(c.regions@[1].offset==1 && c.regions@[1].len==1);}
        if r==2 {assert(c.regions@[2].offset==2 && c.regions@[2].len==1);}
        if r==3 {assert(c.regions@[3].offset==3 && c.regions@[3].len==1);}
        if r==4 {assert(c.regions@[4].offset==4 && c.regions@[4].len==1);}
        if r==5 {assert(c.regions@[5].offset==5 && c.regions@[5].len==1);}
        if r==6 {assert(c.regions@[6].offset==6 && c.regions@[6].len==1);}
        if r==7 {assert(c.regions@[7].offset==7 && c.regions@[7].len==1);}
        if r==8 {assert(c.regions@[8].offset==8 && c.regions@[8].len==1);}
        if r==9 {assert(c.regions@[9].offset==9 && c.regions@[9].len==1);}
        if r==10 {assert(c.regions@[10].offset==10 && c.regions@[10].len==1);}
        if r==11 {assert(c.regions@[11].offset==11 && c.regions@[11].len==1);}
        if r==12 {assert(c.regions@[12].offset==12 && c.regions@[12].len==1);}
        if r==13 {assert(c.regions@[13].offset==13 && c.regions@[13].len==1);}
        if r==14 {assert(c.regions@[14].offset==14 && c.regions@[14].len==1);}
        if r==15 {assert(c.regions@[15].offset==15 && c.regions@[15].len==1);}
    }
    assert forall|s:V1State| #[trigger] input(c,s) implies
        agree(spec_run_prog(folded(),c.regions@,s),spec_run_prog(folded(),c.regions@,s),s,c) by {
        reveal_with_fuel(spec_run_slice,2);
        assert(folded().len()==1);
    }
    assert(((1u16 << 2u16) & 1u16)==0) by (bit_vector);
}

// Run the real checker. No premises restrict its result or the concrete input.
pub fn witness_copy_add_v2() -> (res:Result<(),RwErrV2>)
    ensures res.is_ok(),
{
    let c=RwMasks{ro_input_mask:1,obs_mask:8,has_obs_reg:false,obs_reg:0};
    let p=[OpV1::MapUn{dst:2,src:0,op:UnOpV1::Copy},OpV1::MapBin{dst:3,a:2,b:1,op:BinOpV1::Add}];
    let q=[OpV1::MapBin{dst:3,a:0,b:1,op:BinOpV1::Add}];
    proof {
        lemma_positive_witness();
        reveal_with_fuel(aliases,2);
        assert(add_key(p@)==add_key(q@));
        assert(((1u16 << 3u16) & 1u16)==0) by (bit_vector);
        assert forall|j:int| 0<=j<16 && #[trigger] marked(c.obs_mask,j) implies j==3 by {
            let r=j as u16;
            assert(((8u16 >> r)&1u16)==1u16 ==> r==3u16) by (bit_vector);
        }
        assert(accepts_sum(p@,q@,c));
    }
    check_rewrite_v2(&p,&q,&c)
}

proof fn witness_step(p:Seq<OpV1>,rs:Seq<RegionDesc>,s:V1State,i:int)
    requires 0<=i<p.len(),(p[i] is MapUn || p[i] is MapBin),
    ensures spec_run_slice(p,rs,s,i,p.len() as int)==
        spec_run_slice(p,rs,spec_step_op(p[i],rs,s),i+1,p.len() as int),
{ reveal_with_fuel(spec_run_slice,1); }

proof fn witness_results(rs:Seq<RegionDesc>,s:V1State)
    requires rs.len()==16,rs[0].offset==0,rs[0].len==1,rs[2].offset==2,rs[2].len==1,
        s.mem.len()==16,s.mem[0]==1,s.mem[2]==0,
    ensures spec_run_prog(bad(),rs,s).mem[2]==2, spec_run_prog(folded(),rs,s).mem[2]==1,
        spec_run_prog(bad(),rs,s).mem.len()==16,spec_run_prog(folded(),rs,s).mem.len()==16,
{
    let mid=spec_step_op(bad()[0],rs,s);
    witness_step(bad(),rs,s,0);
    witness_step(bad(),rs,mid,1);
    witness_step(folded(),rs,s,0);
    reveal_with_fuel(spec_run_slice,1);
    let a=spec_step_op(bad()[1],rs,mid);
    let b=spec_step_op(folded()[0],rs,s);
    assert(spec_run_slice(bad(),rs,a,2,2)==a);
    assert(spec_run_slice(folded(),rs,b,1,1)==b);
    assert(mid.mem[2]==1);
    assert(a.mem[2]==2 && b.mem[2]==1);
}

pub proof fn lemma_copy_fold_bin_bad_not_equiv_v2()
    ensures !spec_obs_equiv_v1(bad(),folded(),witness_contract()),
{
    lemma_positive_witness();
    let s=witness_state();
    let c=witness_contract();
    let a=spec_run_prog(bad(),c.regions@,s);
    let b=spec_run_prog(folded(),c.regions@,s);
    witness_results(c.regions@,s);
    assert(bad().len()==2 && folded().len()==1);
    assert(a.mem[2]==2 && b.mem[2]==1);
    assert(spec_region_seq(c.regions@,a.mem,2)[0]==2);
    assert(spec_region_seq(c.regions@,b.mem,2)[0]==1);
    assert(((4u16 >> 2u16) & 1u16)==1u16) by (bit_vector);
    assert(marked(c.obs_mask,2));
    assert(!agree(a,b,s,c));
}

fn witness_literal(val:i64) -> (res:Result<(),RwErrV2>)
    requires val==8192 || val== -8192,
    ensures res.is_ok() <==> val==8192,
{
    let m=RwMasks{ro_input_mask:1,obs_mask:4,has_obs_reg:false,obs_reg:0};
    let p=[OpV1::SetConst{dst:0,val},OpV1::Fill{dst:1,val_reg:0},
        OpV1::MapBin{dst:2,a:0,b:1,op:BinOpV1::Q16MulWide}];
    let q=[OpV1::SetConst{dst:0,val:3},OpV1::Fill{dst:1,val_reg:0},
        OpV1::MapBin{dst:2,a:0,b:1,op:BinOpV1::ShrS}];
    proof {
        assert(((4u16 >> 2u16) & 1u16)==1u16) by (bit_vector);
        assert forall|j:int| 0<=j<16 && #[trigger] marked(m.obs_mask,j) implies j==2 by {
            let r=j as u16;
            assert(((4u16 >> r)&1u16)==1u16 ==> r==2u16) by (bit_vector);
        }
        assert((0u16 & 1u16)==0 && ((1u16 << 1u16) & 1u16)==0 && ((1u16 << 2u16) & 1u16)==0) by (bit_vector);
        assert forall|i:int| 0<=i<3 implies #[trigger] local(q@,i,false,0) by {
            if i==0 {} else if i==1 {} else {}
        }
        assert forall|i:int| 0<=i<3 implies (spec_op_writes_mask(#[trigger] q@[i]) & 1u16)==0 by {
            if i==0 {} else if i==1 {} else {}
        }
        assert(literal_pair(p@,q@,m));
        assert(same_literal_key(p@,q@) <==> val==8192);
    }
    check_rewrite_v2(&p,&q,&m)
}

pub fn witness_q16_pow2_to_sar() -> (res:Result<(),RwErrV2>)
    ensures res.is_ok(),
{ witness_literal(8192) }

pub fn witness_q16_negpow2_rejects() -> (res:Result<(),RwErrV2>)
    ensures res.is_err(),
{ witness_literal(-8192) }
}
