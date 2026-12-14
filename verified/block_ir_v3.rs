//! Host-only typed semantics. Each logical element occupies one host word.
//! The physical widths apply on every column read and write. The host arena
//! separates regions by construction, including regions with zero capacity.
#![no_std]
extern crate block_ir_v1;
pub use block_ir_v1::{UnOpV1, BinOpV1, RedOp};
use block_ir_v1::{eval_un,eval_bin,eval_red,red_identity,
    spec_eval_un,spec_eval_bin,spec_eval_red,spec_red_identity};
use vstd::prelude::*;

verus! {
pub const R:usize = 32;
pub const MAX_V1L_ROWS:usize = 4096;
pub const REG:usize = 131072;
pub const EXPORT:usize = 131104;
pub const ACTIVE:usize = 131105;
pub const WORDS:usize = 131137;

#[derive(Clone,Copy,PartialEq,Eq)]
pub enum ElemTypeV3 { I64,U32,U8 }
use ElemTypeV3::*;
#[derive(Clone,Copy)]
pub struct LayoutV3 {
    pub elem:[ElemTypeV3;32], pub cap:[u16;32], pub ro:u32, pub rw:u32,
}
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Source { Col(u8), Reg(u8), Imm(i64), Len(u8), Row }
use Source::*;
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Calc { One(UnOpV1), Two(BinOpV1), Choose }
use Calc::*;

#[derive(Clone,Copy)]
pub struct Repeat<'a> { pub cond_reg:u8, pub fuel:u32, pub body:&'a [OpV3] }
#[derive(Clone,Copy,PartialEq,Eq)]
pub struct SortBy { pub key:u8, pub tag:u8, pub payload:Option<u8> }
#[derive(Clone,Copy)]
pub enum Statement<'a> { Straight(OpV3), Loop(Repeat<'a>), Sort(SortBy) }

// Straight-line syntax and canonical row operations. All three derived forms
// lower to the same source operands as their general counterparts.
#[derive(Clone,Copy,PartialEq,Eq)]
#[allow(inconsistent_fields)]
pub enum OpV3 {
    Const { dst:u8, val:i64 },
    Move { dst:u8, src:u8 },
    SetUn { dst:u8, src:u8, op:UnOpV1 },
    SetBin { dst:u8, a:u8, b:u8, op:BinOpV1 },
    SetBinImm { dst:u8, a:u8, imm:i64, op:BinOpV1 },
    SetSelect { dst:u8, cond:u8, t:u8, f:u8 },
    SetRegionLen { dst:u8, region:u8 },
    ExportScalar { src:u8 },
    ScalarLoad { dst:u8, region:u8, idx_reg:u8 },
    ScalarStore { region:u8, idx_reg:u8, val_reg:u8 },
    Swap { region:u8, idx_a_reg:u8, idx_b_reg:u8 },
    Fill { dst:u8, val:Source },
    Copy { dst:u8, src:u8 },
    Iota { dst:u8 },
    MapUn { dst:u8, src:u8, op:UnOpV1 },
    MapBin { dst:u8, a:u8, b:Source, op:BinOpV1 },
    MapBinReg { dst:u8, a:u8, reg:u8, op:BinOpV1 },
    MapBinImm { dst:u8, a:u8, imm:i64, op:BinOpV1 },
    MapCmp { dst:u8, a:u8, b:u8, op:BinOpV1 },
    Select { dst:u8, cond:u8, t:u8, f:u8 },
    Mask { dst:u8, cond:u8, src:u8 },
    Compact { dst:u8, src:u8, mask:u8, dst_len_reg:u8 },
    Scan { dst:u8, src:u8, op:RedOp, inclusive:bool, reverse:bool },
    Reduce { dst_reg:u8, src:u8, op:RedOp },
    Gather { dst:u8, table:u8, idx:u8 },
    Scatter { dst:u8, idx:u8, val:Source },
    ScatterCombine { dst:u8, idx:u8, val:Source, op:RedOp },
    ScatterFetchAdd { dst:u8, idx:u8, val:Source, prev_dst:u8 },
    ScatterAddImm { dst:u8, idx:u8, imm:i64 },
    ScatterFetchAddImm { dst:u8, idx:u8, imm:i64, prev_dst:u8 },
}
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Kernel {
    Assign(bool,u8,Calc,Source,Source,Source), Compare(u8,u8,u8,BinOpV1),
    Export(u8), Load(u8,u8,u8), Store(u8,u8,u8), Exchange(u8,u8,u8),
    Filter(u8,u8,u8,u8), Prefix(u8,u8,RedOp,bool,bool), Fold(u8,u8,RedOp),
    Read(u8,u8,u8), Write(u8,u8,Source,Option<RedOp>,Option<u8>),
}
use Kernel::*;
pub const ZERO:Source = Imm(0);
pub open spec fn spec_decode(o:OpV3) -> Kernel {
    match o {
        OpV3::Const { dst,val } => Assign(false,dst,One(UnOpV1::Copy),Imm(val),ZERO,ZERO),
        OpV3::Move { dst,src } => Assign(false,dst,One(UnOpV1::Copy),Reg(src),ZERO,ZERO),
        OpV3::SetUn { dst,src,op } => Assign(false,dst,One(op),Reg(src),ZERO,ZERO),
        OpV3::SetBin { dst,a,b,op } => Assign(false,dst,Two(op),Reg(a),Reg(b),ZERO),
        OpV3::SetBinImm { dst,a,imm,op } => Assign(false,dst,Two(op),Reg(a),Imm(imm),ZERO),
        OpV3::SetSelect { dst,cond,t,f } => Assign(false,dst,Choose,Reg(cond),Reg(t),Reg(f)),
        OpV3::SetRegionLen { dst,region } => Assign(false,dst,One(UnOpV1::Copy),Len(region),ZERO,ZERO),
        OpV3::ExportScalar { src } => Export(src),
        OpV3::ScalarLoad { dst,region,idx_reg } => Load(dst,region,idx_reg),
        OpV3::ScalarStore { region,idx_reg,val_reg } => Store(region,idx_reg,val_reg),
        OpV3::Swap { region,idx_a_reg,idx_b_reg } => Exchange(region,idx_a_reg,idx_b_reg),
        OpV3::Fill { dst,val } => Assign(true,dst,One(UnOpV1::Copy),val,ZERO,ZERO),
        OpV3::Copy { dst,src } => Assign(true,dst,One(UnOpV1::Copy),Col(src),ZERO,ZERO),
        OpV3::Iota { dst } => Assign(true,dst,One(UnOpV1::Copy),Row,ZERO,ZERO),
        OpV3::MapUn { dst,src,op } => Assign(true,dst,One(op),Col(src),ZERO,ZERO),
        OpV3::MapBin { dst,a,b,op } => Assign(true,dst,Two(op),Col(a),b,ZERO),
        OpV3::MapBinReg { dst,a,reg,op } => Assign(true,dst,Two(op),Col(a),Reg(reg),ZERO),
        OpV3::MapBinImm { dst,a,imm,op } => Assign(true,dst,Two(op),Col(a),Imm(imm),ZERO),
        OpV3::MapCmp { dst,a,b,op } => Compare(dst,a,b,op),
        OpV3::Select { dst,cond,t,f } => Assign(true,dst,Choose,Col(cond),Col(t),Col(f)),
        OpV3::Mask { dst,cond,src } => Assign(true,dst,Choose,Col(cond),Col(src),ZERO),
        OpV3::Compact { dst,src,mask,dst_len_reg } => Filter(dst,src,mask,dst_len_reg),
        OpV3::Scan { dst,src,op,inclusive,reverse } => Prefix(dst,src,op,inclusive,reverse),
        OpV3::Reduce { dst_reg,src,op } => Fold(dst_reg,src,op),
        OpV3::Gather { dst,table,idx } => Read(dst,table,idx),
        OpV3::Scatter { dst,idx,val } => Write(dst,idx,val,None,None),
        OpV3::ScatterCombine { dst,idx,val,op } => Write(dst,idx,val,Some(op),None),
        OpV3::ScatterFetchAdd { dst,idx,val,prev_dst } => Write(dst,idx,val,Some(RedOp::Add),Some(prev_dst)),
        OpV3::ScatterAddImm { dst,idx,imm } => Write(dst,idx,Imm(imm),Some(RedOp::Add),None),
        OpV3::ScatterFetchAddImm { dst,idx,imm,prev_dst } => Write(dst,idx,Imm(imm),Some(RedOp::Add),Some(prev_dst)),
    }
}
pub fn decode(o:OpV3) -> (res:Kernel)
    ensures res == spec_decode(o),
{
    match o {
        OpV3::Const { dst,val } => Assign(false,dst,One(UnOpV1::Copy),Imm(val),ZERO,ZERO),
        OpV3::Move { dst,src } => Assign(false,dst,One(UnOpV1::Copy),Reg(src),ZERO,ZERO),
        OpV3::SetUn { dst,src,op } => Assign(false,dst,One(op),Reg(src),ZERO,ZERO),
        OpV3::SetBin { dst,a,b,op } => Assign(false,dst,Two(op),Reg(a),Reg(b),ZERO),
        OpV3::SetBinImm { dst,a,imm,op } => Assign(false,dst,Two(op),Reg(a),Imm(imm),ZERO),
        OpV3::SetSelect { dst,cond,t,f } => Assign(false,dst,Choose,Reg(cond),Reg(t),Reg(f)),
        OpV3::SetRegionLen { dst,region } => Assign(false,dst,One(UnOpV1::Copy),Len(region),ZERO,ZERO),
        OpV3::ExportScalar { src } => Export(src),
        OpV3::ScalarLoad { dst,region,idx_reg } => Load(dst,region,idx_reg),
        OpV3::ScalarStore { region,idx_reg,val_reg } => Store(region,idx_reg,val_reg),
        OpV3::Swap { region,idx_a_reg,idx_b_reg } => Exchange(region,idx_a_reg,idx_b_reg),
        OpV3::Fill { dst,val } => Assign(true,dst,One(UnOpV1::Copy),val,ZERO,ZERO),
        OpV3::Copy { dst,src } => Assign(true,dst,One(UnOpV1::Copy),Col(src),ZERO,ZERO),
        OpV3::Iota { dst } => Assign(true,dst,One(UnOpV1::Copy),Row,ZERO,ZERO),
        OpV3::MapUn { dst,src,op } => Assign(true,dst,One(op),Col(src),ZERO,ZERO),
        OpV3::MapBin { dst,a,b,op } => Assign(true,dst,Two(op),Col(a),b,ZERO),
        OpV3::MapBinReg { dst,a,reg,op } => Assign(true,dst,Two(op),Col(a),Reg(reg),ZERO),
        OpV3::MapBinImm { dst,a,imm,op } => Assign(true,dst,Two(op),Col(a),Imm(imm),ZERO),
        OpV3::MapCmp { dst,a,b,op } => Compare(dst,a,b,op),
        OpV3::Select { dst,cond,t,f } => Assign(true,dst,Choose,Col(cond),Col(t),Col(f)),
        OpV3::Mask { dst,cond,src } => Assign(true,dst,Choose,Col(cond),Col(src),ZERO),
        OpV3::Compact { dst,src,mask,dst_len_reg } => Filter(dst,src,mask,dst_len_reg),
        OpV3::Scan { dst,src,op,inclusive,reverse } => Prefix(dst,src,op,inclusive,reverse),
        OpV3::Reduce { dst_reg,src,op } => Fold(dst_reg,src,op),
        OpV3::Gather { dst,table,idx } => Read(dst,table,idx),
        OpV3::Scatter { dst,idx,val } => Write(dst,idx,val,None,None),
        OpV3::ScatterCombine { dst,idx,val,op } => Write(dst,idx,val,Some(op),None),
        OpV3::ScatterFetchAdd { dst,idx,val,prev_dst } => Write(dst,idx,val,Some(RedOp::Add),Some(prev_dst)),
        OpV3::ScatterAddImm { dst,idx,imm } => Write(dst,idx,Imm(imm),Some(RedOp::Add),None),
        OpV3::ScatterFetchAddImm { dst,idx,imm,prev_dst } => Write(dst,idx,Imm(imm),Some(RedOp::Add),Some(prev_dst)),
    }
}

pub open spec fn spec_ty(l:&LayoutV3,r:u8) -> ElemTypeV3 {
    if r<32 {l.elem@[r as int]} else {U8}
}
pub fn ty(l:&LayoutV3,r:u8) -> (res:ElemTypeV3)
    ensures res == spec_ty(l,r),
{
    if r<32 {l.elem[r as usize]} else {U8}
}

pub open spec fn spec_readable(l:&LayoutV3,r:u8) -> bool {
    r<32 && l.cap@[r as int]<=4096 && ((l.ro | l.rw) >> (r as u32)) & 1u32 != 0
}
pub fn readable(l:&LayoutV3,r:u8) -> (res:bool)
    ensures res == spec_readable(l,r),
{
    r<32 && l.cap[r as usize]<=4096 && ((l.ro | l.rw) >> (r as u32)) & 1u32 != 0
}

pub open spec fn spec_writable(l:&LayoutV3,r:u8) -> bool {
    spec_readable(l,r) && (l.rw >> (r as u32)) & 1u32 != 0
}
pub fn writable(l:&LayoutV3,r:u8) -> (res:bool)
    ensures res == spec_writable(l,r),
{
    readable(l,r) && (l.rw >> (r as u32)) & 1u32 != 0
}

pub open spec fn spec_index_ok(l:&LayoutV3,r:u8) -> bool {
    spec_readable(l,r) && !matches!(spec_ty(l,r),U8)
}
pub fn index_ok(l:&LayoutV3,r:u8) -> (res:bool)
    ensures res == spec_index_ok(l,r),
{
    readable(l,r) && !matches!(ty(l,r),U8)
}

pub open spec fn spec_legal_source(l:&LayoutV3,v:Source) -> bool {
    match v { Col(x)|Len(x)=>spec_readable(l,x), Reg(x)=>x<32, _=>true }
}
pub fn legal_source(l:&LayoutV3,v:Source) -> (res:bool)
    ensures res == spec_legal_source(l,v),
{
    match v { Col(x)|Len(x)=>readable(l,x), Reg(x)=>x<32, _=>true }
}

pub open spec fn spec_compatible(l:&LayoutV3,d:u8,v:Source,p:Option<u8>) -> bool {
    match v {
        Col(r)=>r!=d && (match p {Some(x)=>x!=r,None=>true}) && matches!((spec_ty(l,d),spec_ty(l,r)),(I64,I64)|(U32,U32)|(U8,U8)),
        Reg(r)=>r<32, Imm(_)=>true, _=>false,
    }
}
pub fn compatible(l:&LayoutV3,d:u8,v:Source,p:Option<u8>) -> (res:bool)
    ensures res == spec_compatible(l,d,v,p),
{
    match v {
        Col(r)=>r!=d && (match p {Some(x)=>x!=r,None=>true}) && matches!((ty(l,d),ty(l,r)),(I64,I64)|(U32,U32)|(U8,U8)),
        Reg(r)=>r<32, Imm(_)=>true, _=>false,
    }
}

#[verifier::opaque]
pub open spec fn spec_permitted(l:&LayoutV3,k:Kernel) -> bool {
    l.ro & l.rw == 0 && match k {
        Assign(vector,d,_,a,b,c)=>(if vector {spec_writable(l,d)} else {d<32})
            && spec_legal_source(l,a) && spec_legal_source(l,b) && spec_legal_source(l,c),
        Compare(d,a,b,op)=>spec_writable(l,d) && spec_readable(l,a) && spec_readable(l,b)
            && matches!(op,BinOpV1::Eq|BinOpV1::Ne|BinOpV1::LtS|BinOpV1::LtU|BinOpV1::LeS),
        Export(r)=>r<32,
        Load(d,t,x)=>d<32 && spec_readable(l,t) && x<32,
        Store(t,x,v)=>spec_writable(l,t) && x<32 && v<32,
        Exchange(t,x,y)=>spec_writable(l,t) && x<32 && y<32,
        Filter(d,a,b,r)=>spec_writable(l,d) && spec_readable(l,a) && spec_readable(l,b) && r<32 && d!=a && d!=b,
        Prefix(d,a,_,_,_)=>spec_writable(l,d) && spec_readable(l,a),
        Fold(r,a,_)=>r<32 && spec_readable(l,a),
        Read(d,t,x)=>spec_writable(l,d) && spec_readable(l,t) && spec_index_ok(l,x) && d!=t && d!=x,
        Write(d,x,v,op,p)=>spec_writable(l,d) && spec_index_ok(l,x) && d!=x
            && spec_legal_source(l,v) && spec_compatible(l,d,v,p) && match p {
                None=>true,
                Some(y)=>spec_writable(l,y) && y!=d && y!=x && matches!(spec_ty(l,y),I64)
                    && !matches!(spec_ty(l,d),U8) && matches!(op,Some(RedOp::Add)),
            },
    }
}
pub fn permitted(l:&LayoutV3,k:Kernel) -> (res:bool)
    ensures res == spec_permitted(l,k),
{
    reveal(spec_permitted);
    l.ro & l.rw == 0 && match k {
        Assign(vector,d,_,a,b,c)=>(if vector {writable(l,d)} else {d<32})
            && legal_source(l,a) && legal_source(l,b) && legal_source(l,c),
        Compare(d,a,b,op)=>writable(l,d) && readable(l,a) && readable(l,b)
            && matches!(op,BinOpV1::Eq|BinOpV1::Ne|BinOpV1::LtS|BinOpV1::LtU|BinOpV1::LeS),
        Export(r)=>r<32,
        Load(d,t,x)=>d<32 && readable(l,t) && x<32,
        Store(t,x,v)=>writable(l,t) && x<32 && v<32,
        Exchange(t,x,y)=>writable(l,t) && x<32 && y<32,
        Filter(d,a,b,r)=>writable(l,d) && readable(l,a) && readable(l,b) && r<32 && d!=a && d!=b,
        Prefix(d,a,_,_,_)=>writable(l,d) && readable(l,a),
        Fold(r,a,_)=>r<32 && readable(l,a),
        Read(d,t,x)=>writable(l,d) && readable(l,t) && index_ok(l,x) && d!=t && d!=x,
        Write(d,x,v,op,p)=>writable(l,d) && index_ok(l,x) && d!=x
            && legal_source(l,v) && compatible(l,d,v,p) && match p {
                None=>true,
                Some(y)=>writable(l,y) && y!=d && y!=x && matches!(ty(l,y),I64)
                    && !matches!(ty(l,d),U8) && matches!(op,Some(RedOp::Add)),
            },
    }
}


pub open spec fn spec_op_wf_v3(l:&LayoutV3,o:OpV3) -> bool { spec_permitted(l,spec_decode(o)) }
pub fn check(l:&LayoutV3,o:OpV3) -> (ok:bool)
    ensures ok == spec_op_wf_v3(l,o),
{ permitted(l,decode(o)) }

pub open spec fn control_wf(l:&LayoutV3,o:Statement) -> bool {
    match o {
        Statement::Straight(k)=>spec_op_wf_v3(l,k),
        Statement::Loop(t)=>t.cond_reg<32 && t.body@.len()>0 && (forall|i:int| 0<=i<t.body@.len() ==> spec_op_wf_v3(l,#[trigger] t.body@[i])),
        Statement::Sort(t)=>l.ro & l.rw==0 && spec_writable(l,t.key) && spec_index_ok(l,t.key)
            && spec_writable(l,t.tag) && spec_index_ok(l,t.tag) && t.key!=t.tag
            && match t.payload {None=>true,Some(x)=>x!=t.key && x!=t.tag && spec_writable(l,x)},
    }
}
pub open spec fn spec_norm(t:ElemTypeV3,x:i64) -> i64 {
    match t {I64=>x,U32=>x as u32 as i64,U8=>x as u8 as i64}
}
pub fn norm(t:ElemTypeV3,x:i64) -> (res:i64)
    ensures res == spec_norm(t,x),
{
    match t {I64=>x,U32=>x as u32 as i64,U8=>x as u8 as i64}
}

pub open spec fn spec_word(m:Seq<i64>,j:usize) -> i64 {
    if j<m.len() {m[j as int]} else {0i64}
}
pub fn word(m:&[i64],j:usize) -> (res:i64)
    ensures res == spec_word(m@,j),
{
    if j<m.len() {m[j]} else {0i64}
}

pub open spec fn spec_reg(m:Seq<i64>,r:u8) -> i64 {
    spec_word(m,(REG+r as usize) as usize)
}
pub fn reg(m:&[i64],r:u8) -> (res:i64)
    ensures res == spec_reg(m@,r),
{
    word(m,(REG+r as usize) as usize)
}

pub open spec fn spec_bound(l:&LayoutV3,m:Seq<i64>,r:u8) -> usize {
    let n=spec_word(m,(ACTIVE+r as usize) as usize) as u64;
    let cap=if r<32 {l.cap@[r as int] as usize} else {0usize};
    if cap>4096 {0usize} else if n<cap as u64 {n as usize} else {cap}
}
pub fn bound(l:&LayoutV3,m:&[i64],r:u8) -> (res:usize)
    ensures res == spec_bound(l,m@,r), res<=4096,
{
    let n=word(m,(ACTIVE+r as usize) as usize) as u64;
    let cap=if r<32 {l.cap[r as usize] as usize} else {0usize};
    if cap>4096 {0usize} else if n<cap as u64 {n as usize} else {cap}
}

pub open spec fn spec_addr(r:u8,j:i64) -> usize {
    if r<32 && j>=0 && j<4096 {(4096*(r as usize)+j as usize) as usize} else {WORDS}
}
pub fn addr(r:u8,j:i64) -> (res:usize)
    ensures res == spec_addr(r,j),
{
    if r<32 && j>=0 && j<4096 {(4096*(r as usize)+j as usize) as usize} else {WORDS}
}

pub open spec fn spec_cell(l:&LayoutV3,m:Seq<i64>,r:u8,j:i64,pad:i64) -> i64 {
    if j>=0 && j<(spec_bound(l,m,r) as i64) {spec_norm(spec_ty(l,r),spec_word(m,spec_addr(r,j)))} else {pad}
}
pub fn cell(l:&LayoutV3,m:&[i64],r:u8,j:i64,pad:i64) -> (res:i64)
    ensures res == spec_cell(l,m@,r,j,pad),
{
    if j>=0 && j<(bound(l,m,r) as i64) {norm(ty(l,r),word(m,addr(r,j)))} else {pad}
}

pub open spec fn spec_source(l:&LayoutV3,m:Seq<i64>,v:Source,i:i64,pad:i64) -> i64 {
    match v {
        Imm(x)=>x, Row=>i, Reg(x)=>spec_reg(m,x), Len(x)=>spec_bound(l,m,x) as i64,
        Col(x)=>spec_cell(l,m,x,i,pad),
    }
}
pub fn source(l:&LayoutV3,m:&[i64],v:Source,i:i64,pad:i64) -> (res:i64)
    ensures res == spec_source(l,m@,v,i,pad),
{
    match v {
        Imm(x)=>x, Row=>i, Reg(x)=>reg(m,x), Len(x)=>bound(l,m,x) as i64,
        Col(x)=>cell(l,m,x,i,pad),
    }
}

pub open spec fn spec_calc(op:Calc,a:i64,b:i64,c:i64) -> i64 {
    match op {
        One(k)=>spec_eval_un(k,a), Two(k)=>spec_eval_bin(k,a,b), Choose=>if a!=0 {b} else {c},
    }
}
pub fn calc(op:Calc,a:i64,b:i64,c:i64) -> (res:i64)
    ensures res == spec_calc(op,a,b,c),
{
    match op {
        One(k)=>eval_un(k,a), Two(k)=>eval_bin(k,a,b), Choose=>if a!=0 {b} else {c},
    }
}

pub open spec fn spec_trips(l:&LayoutV3,m:Seq<i64>,k:Kernel) -> usize {
    match k {
        Assign(true,d,_,_,_,_) | Compare(d,_,_,_) | Prefix(d,_,_,_,_) | Read(d,_,_)=>spec_bound(l,m,d),
        Filter(_,a,_,_) | Fold(_,a,_)=>spec_bound(l,m,a),
        Write(_,x,_,_,p)=>{
            let n=spec_bound(l,m,x);
            let y=match p { Some(r)=>spec_bound(l,m,r),None=>0usize };
            if n>y {n} else {y}
        },
        _=>1usize,
    }
}
pub fn trips(l:&LayoutV3,m:&[i64],k:Kernel) -> (res:usize)
    ensures res == spec_trips(l,m@,k), res<=4096,
{
    match k {
        Assign(true,d,_,_,_,_) | Compare(d,_,_,_) | Prefix(d,_,_,_,_) | Read(d,_,_)=>bound(l,m,d),
        Filter(_,a,_,_) | Fold(_,a,_)=>bound(l,m,a),
        Write(_,x,_,_,p)=>{
            let n=bound(l,m,x);
            let y=match p { Some(r)=>bound(l,m,r),None=>0usize };
            if n>y {n} else {y}
        },
        _=>1usize,
    }
}

pub open spec fn spec_start(k:Kernel) -> i64 {
    match k {Fold(_,_,op)|Prefix(_,_,op,_,_)=>spec_red_identity(op),_=>0i64}
}
pub fn start(k:Kernel) -> (res:i64)
    ensures res == spec_start(k),
{
    match k {Fold(_,_,op)|Prefix(_,_,op,_,_)=>red_identity(op),_=>0i64}
}


// A row may write two cells. WORDS is the omitted-write marker.
pub type Change = (usize,i64);
pub type Effect = (Change,Change,i64);
pub const SKIP:Change = (WORDS,0);
pub open spec fn spec_store(l:&LayoutV3,m:Seq<i64>,d:u8,j:i64,x:i64) -> Change {
    if j>=0 && j<(spec_bound(l,m,d) as i64) { (spec_addr(d,j),spec_norm(spec_ty(l,d),x)) } else {SKIP}
}
pub fn store(l:&LayoutV3,m:&[i64],d:u8,j:i64,x:i64) -> (res:Change)
    ensures res == spec_store(l,m@,d,j,x),
{
    if j>=0 && j<(bound(l,m,d) as i64) { (addr(d,j),norm(ty(l,d),x)) } else {SKIP}
}

#[verifier::opaque]
pub open spec fn spec_scatter(l:&LayoutV3,m:Seq<i64>,d:u8,x:u8,v:Source,op:Option<RedOp>,p:Option<u8>,i:i64) -> Effect {
    let j=spec_cell(l,m,x,i,-1i64);
    let old_value=spec_cell(l,m,d,j,-1i64);
    let pad=match op {Some(k)=>spec_red_identity(k),None=>0i64};
    let a=spec_source(l,m,v,i,pad);
    let value=match op {Some(k)=>spec_eval_red(k,old_value,a),None=>a};
    let prev=match p {Some(r)=>spec_store(l,m,r,i,old_value),None=>SKIP};
    (spec_store(l,m,d,j,value),prev,0i64)
}
pub fn scatter(l:&LayoutV3,m:&[i64],d:u8,x:u8,v:Source,op:Option<RedOp>,p:Option<u8>,i:i64) -> (res:Effect)
    ensures res == spec_scatter(l,m@,d,x,v,op,p,i),
{
    reveal(spec_scatter);
    let j=cell(l,m,x,i,-1i64);
    let old_value=cell(l,m,d,j,-1i64);
    let pad=match op {Some(k)=>red_identity(k),None=>0i64};
    let a=source(l,m,v,i,pad);
    let value=match op {Some(k)=>eval_red(k,old_value,a),None=>a};
    let prev=match p {Some(r)=>store(l,m,r,i,old_value),None=>SKIP};
    (store(l,m,d,j,value),prev,0i64)
}

#[verifier::opaque]
pub open spec fn spec_row(l:&LayoutV3,m:Seq<i64>,k:Kernel,i:i64,acc:i64) -> Effect {
    match k {
        Assign(vector,d,op,a,b,c)=>{
            let v=spec_calc(op,spec_source(l,m,a,i,0),spec_source(l,m,b,i,0),spec_source(l,m,c,i,0));
            (if vector {spec_store(l,m,d,i,v)} else {((REG+d as usize) as usize,v)},SKIP,acc)
        },
        Compare(d,a,b,op)=>(spec_store(l,m,d,i,spec_eval_bin(op,spec_cell(l,m,a,i,0),spec_cell(l,m,b,i,0))),SKIP,acc),
        Export(r)=>((EXPORT,spec_reg(m,r)),SKIP,acc),
        Load(d,t,x)=>(((REG+d as usize) as usize,spec_cell(l,m,t,spec_reg(m,x),0)),SKIP,acc),
        Store(t,x,v)=>(spec_store(l,m,t,spec_reg(m,x),spec_reg(m,v)),SKIP,acc),
        Exchange(t,x,y)=>{
            let a=spec_reg(m,x); let b=spec_reg(m,y); let n=spec_bound(l,m,t) as i64;
            if a>=0 && b>=0 && a<n && b<n {
                (spec_store(l,m,t,a,spec_cell(l,m,t,b,0)),spec_store(l,m,t,b,spec_cell(l,m,t,a,0)),acc)
            } else {(SKIP,SKIP,acc)}
        },
        Filter(d,a,b,_)=>{
            if spec_cell(l,m,b,i,0)!=0 && acc<(spec_bound(l,m,d) as i64) {
                (spec_store(l,m,d,acc,spec_cell(l,m,a,i,0)),SKIP,acc.wrapping_add(1))
            } else {(SKIP,SKIP,acc)}
        },
        Fold(_,a,op)=>(SKIP,SKIP,spec_eval_red(op,acc,spec_cell(l,m,a,i,0))),
        Prefix(d,a,op,incl,rev)=>{
            let j=if rev {(spec_bound(l,m,d) as i64).wrapping_sub(1).wrapping_sub(i)} else {i};
            let z=spec_red_identity(op);
            let next=spec_eval_red(op,acc,spec_cell(l,m,a,j,z));
            (spec_store(l,m,d,j,if j>=spec_bound(l,m,a) as i64 {z} else if incl {next} else {acc}),SKIP,next)
        },
        Read(d,t,x)=>(spec_store(l,m,d,i,spec_cell(l,m,t,spec_cell(l,m,x,i,-1i64),0)),SKIP,acc),
        Write(d,x,v,op,p)=>spec_scatter(l,m,d,x,v,op,p,i),
    }
}
pub fn row(l:&LayoutV3,m:&[i64],k:Kernel,i:i64,acc:i64) -> (res:Effect)
    ensures res == spec_row(l,m@,k,i,acc),
{
    reveal(spec_row);
    match k {
        Assign(vector,d,op,a,b,c)=>{
            let v=calc(op,source(l,m,a,i,0),source(l,m,b,i,0),source(l,m,c,i,0));
            (if vector {store(l,m,d,i,v)} else {((REG+d as usize) as usize,v)},SKIP,acc)
        },
        Compare(d,a,b,op)=>(store(l,m,d,i,eval_bin(op,cell(l,m,a,i,0),cell(l,m,b,i,0))),SKIP,acc),
        Export(r)=>((EXPORT,reg(m,r)),SKIP,acc),
        Load(d,t,x)=>(((REG+d as usize) as usize,cell(l,m,t,reg(m,x),0)),SKIP,acc),
        Store(t,x,v)=>(store(l,m,t,reg(m,x),reg(m,v)),SKIP,acc),
        Exchange(t,x,y)=>{
            let a=reg(m,x); let b=reg(m,y); let n=bound(l,m,t) as i64;
            if a>=0 && b>=0 && a<n && b<n {
                (store(l,m,t,a,cell(l,m,t,b,0)),store(l,m,t,b,cell(l,m,t,a,0)),acc)
            } else {(SKIP,SKIP,acc)}
        },
        Filter(d,a,b,_)=>{
            if cell(l,m,b,i,0)!=0 && acc<(bound(l,m,d) as i64) {
                (store(l,m,d,acc,cell(l,m,a,i,0)),SKIP,acc.wrapping_add(1))
            } else {(SKIP,SKIP,acc)}
        },
        Fold(_,a,op)=>(SKIP,SKIP,eval_red(op,acc,cell(l,m,a,i,0))),
        Prefix(d,a,op,incl,rev)=>{
            let j=if rev {(bound(l,m,d) as i64).wrapping_sub(1).wrapping_sub(i)} else {i};
            let z=red_identity(op);
            let next=eval_red(op,acc,cell(l,m,a,j,z));
            (store(l,m,d,j,if j>=bound(l,m,a) as i64 {z} else if incl {next} else {acc}),SKIP,next)
        },
        Read(d,t,x)=>(store(l,m,d,i,cell(l,m,t,cell(l,m,x,i,-1i64),0)),SKIP,acc),
        Write(d,x,v,op,p)=>scatter(l,m,d,x,v,op,p,i),
    }
}

pub open spec fn spec_finish(k:Kernel,acc:i64) -> Effect {
    match k {
        Filter(d,_,_,r)=>(((REG+r as usize) as usize,acc),((ACTIVE+d as usize) as usize,acc),acc),
        Fold(r,_,_)=>(((REG+r as usize) as usize,acc),SKIP,acc),
        _=>(SKIP,SKIP,acc),
    }
}
pub fn finish(k:Kernel,acc:i64) -> (res:Effect)
    ensures res == spec_finish(k,acc),
{
    match k {
        Filter(d,_,_,r)=>(((REG+r as usize) as usize,acc),((ACTIVE+d as usize) as usize,acc),acc),
        Fold(r,_,_)=>(((REG+r as usize) as usize,acc),SKIP,acc),
        _=>(SKIP,SKIP,acc),
    }
}



pub open spec fn update(m:Seq<i64>,w:Change) -> Seq<i64> {
    if w.0 < m.len() {m.update(w.0 as int,w.1)} else {m}
}
pub open spec fn apply(m:Seq<i64>,e:Effect) -> Seq<i64> { update(update(m,e.0),e.1) }
fn write(m:&mut [i64],w:Change)
    ensures final(m)@==update(old(m)@,w), final(m).len()==old(m).len(),
{ if w.0<m.len() {m[w.0]=w.1;} }

pub open spec fn rows(l:&LayoutV3,m:Seq<i64>,k:Kernel,n:int) -> (Seq<i64>,i64)
    decreases n,
{
    if n<=0 {(m,spec_start(k))} else {
        let (a,v)=rows(l,m,k,n-1);
        let e=spec_row(l,a,k,(n-1) as i64,v);
        (apply(a,e),e.2)
    }
}
pub open spec fn spec_step_v3(l:&LayoutV3,m:Seq<i64>,o:OpV3) -> Option<Seq<i64>> {
    if m.len()!=WORDS || !spec_op_wf_v3(l,o) {None} else {
        let k=spec_decode(o);
        let (a,v)=rows(l,m,k,spec_trips(l,m,k) as int);
        Some(apply(a,spec_finish(k,v)))
    }
}

// Invalid programs leave the arena unchanged. A successful step is exactly
// the ordered fold above, so duplicate scatter indices observe prior writes.
pub fn eval_v3(l:&LayoutV3,m:&mut [i64],o:OpV3) -> (ok:bool)
    ensures ok == spec_step_v3(l,old(m)@,o).is_some(),
        ok ==> Some(final(m)@)==spec_step_v3(l,old(m)@,o),
        !ok ==> final(m)@==old(m)@, final(m).len()==old(m).len(),
{
    if m.len()!=WORDS || !check(l,o) { return false; }
    let k=decode(o);
    let n=trips(l,m,k);
    let mut acc=start(k);
    let mut i=0usize;
    while i<n
        invariant i<=n<=4096, m.len()==WORDS,
            (m@,acc)==rows(l,old(m)@,k,i as int),
        decreases n-i,
    {
        let e=row(l,m,k,i as i64,acc);
        write(m,e.0); write(m,e.1);
        acc=e.2;
        assert((m@,acc)==rows(l,old(m)@,k,i+1));
        i+=1;
    }
    let e=finish(k,acc);
    write(m,e.0); write(m,e.1);
    true
}

pub proof fn lemma_derived(l:&LayoutV3,m:Seq<i64>,d:u8,x:u8,p:u8,r:u8,c:i64,b:BinOpV1)
    ensures
        spec_step_v3(l,m,OpV3::ScatterAddImm{dst:d,idx:x,imm:c})
            ==spec_step_v3(l,m,OpV3::ScatterCombine{dst:d,idx:x,val:Imm(c),op:RedOp::Add}),
        spec_step_v3(l,m,OpV3::ScatterFetchAddImm{dst:d,idx:x,imm:c,prev_dst:p})
            ==spec_step_v3(l,m,OpV3::ScatterFetchAdd{dst:d,idx:x,val:Imm(c),prev_dst:p}),
        spec_step_v3(l,m,OpV3::MapBinReg{dst:d,a:x,reg:r,op:b})
            ==spec_step_v3(l,m,OpV3::MapBin{dst:d,a:x,b:Reg(r),op:b}),
{}

pub proof fn lemma_fetch_roles(l:&LayoutV3,d:u8,x:u8,v:Source,p:u8)
    requires spec_op_wf_v3(l,OpV3::ScatterFetchAdd{dst:d,idx:x,val:v,prev_dst:p}),
    ensures d<32, x<32, p<32, spec_ty(l,p)==I64, spec_ty(l,d)!=U8, spec_ty(l,x)!=U8,
        match v {Col(r)=>spec_ty(l,r)==spec_ty(l,d),_=>true},
{ reveal(spec_permitted); }

pub proof fn lemma_widen(v:i64)
    ensures 0<=spec_norm(U8,v)<=255, 0<=spec_norm(U32,v)<=4294967295,
        spec_norm(U8,v)==v as u8 as i64, spec_norm(U32,v)==v as u32 as i64,
{}

// Reference semantics uses the frozen constructive insertion permutation.
// This is deliberately independent of the emitted bottom-up heap.
use block_ir_v1::{spec_stable_sort_perm, spec_insert_sorted_perm,
    lemma_stable_sort_perm_valid, spec_is_perm, spec_kt_orig_lt};

pub fn sort_wf(l:&LayoutV3,t:SortBy) -> (ok:bool)
    ensures ok==control_wf(l,Statement::Sort(t)),
{
    l.ro & l.rw==0 && writable(l,t.key) && index_ok(l,t.key)
        && writable(l,t.tag) && index_ok(l,t.tag) && t.key!=t.tag
        && match t.payload {None=>true,Some(x)=>x!=t.key && x!=t.tag && writable(l,x)}
}

spec fn indices(p:Seq<usize>,n:int) -> Seq<int> {
    Seq::new(n as nat,|j:int|p[j] as int)
}

// Advance over the prefix preceding x in the frozen insertion definition.
proof fn advance(keys:Seq<i64>,q:Seq<int>,x:int,j:int)
    requires 0<=j<q.len(), spec_insert_sorted_perm(keys,0,q,x)==q.take(j)+spec_insert_sorted_perm(keys,0,q.skip(j),x),
        !spec_kt_orig_lt(keys,0,x,q[j]),
    ensures spec_insert_sorted_perm(keys,0,q,x)==q.take(j+1)+spec_insert_sorted_perm(keys,0,q.skip(j+1),x),
{
    assert(q.skip(j)[0]==q[j]);
    assert(q.skip(j).skip(1) =~= q.skip(j+1));
    assert(q.take(j+1) =~= q.take(j)+seq![q[j]]);
    assert(spec_insert_sorted_perm(keys,0,q.skip(j),x)==seq![q[j]]+spec_insert_sorted_perm(keys,0,q.skip(j+1),x));
    assert(spec_insert_sorted_perm(keys,0,q,x) =~= q.take(j+1)+spec_insert_sorted_perm(keys,0,q.skip(j+1),x));
}

fn insert_index(keys:&[i64;4096],p:&mut [usize;4096],x:usize)
    requires x<4096, indices(old(p)@,x as int)==spec_stable_sort_perm(keys@,0,x as int),
    ensures indices(final(p)@,x+1)==spec_stable_sort_perm(keys@,0,x+1),
{
    let ghost q=indices(old(p)@,x as int);
    let ghost target=spec_insert_sorted_perm(keys@,0,q,x as int);
    proof {
        lemma_stable_sort_perm_valid(keys@,0,x as int);
        reveal(spec_is_perm);
        assert(q.skip(0) =~= q);
        assert(q.take(0)+target =~= target);
    }
    let mut j=0usize;
    let mut found=false;
    while j<x && !found
        invariant found ==> j<x && spec_kt_orig_lt(keys@,0,x as int,q[j as int]),
            target==spec_insert_sorted_perm(keys@,0,q,x as int), j<=x<4096, p@==old(p)@, q==indices(p@,x as int),
            forall |h:int| 0<=h<x ==> 0<=#[trigger] q[h]<x,
            target==q.take(j as int)+spec_insert_sorted_perm(keys@,0,q.skip(j as int),x as int),
        decreases x-j, if found {0int} else {1int},
    {
        assert(q[j as int]==p@[j as int]);
        let y=p[j];
        if keys[x]<keys[y] || (keys[x]==keys[y] && x<y) {
            assert(spec_kt_orig_lt(keys@,0,x as int,q[j as int]));
            found=true;
        } else {
            proof {advance(keys@,q,x as int,j as int);}
            j+=1;
        }
    }
    proof {
        if j<x {
            assert(q.skip(j as int)[0]==q[j as int]);
            assert(spec_kt_orig_lt(keys@,0,x as int,q.skip(j as int)[0]));
        }
        assert(spec_insert_sorted_perm(keys@,0,q.skip(j as int),x as int) =~= seq![x as int]+q.skip(j as int));
        assert(target =~= q.take(j as int)+seq![x as int]+q.skip(j as int));
    }
    let mut k=x;
    while k>j
        invariant j<=k<=x<4096, q==indices(old(p)@,x as int),
            forall|h:int| 0<=h<k ==> #[trigger] p@[h]==q[h],
            forall|h:int| k<h<=x ==> #[trigger] p@[h]==q[h-1],
        decreases k-j,
    {
        p[k]=p[k-1]; k-=1;
    }
    p[j]=x;
    assert(indices(p@,x+1) =~= target);
    assert(spec_stable_sort_perm(keys@,0,x+1)==target);
}

pub open spec fn column(l:&LayoutV3,m:Seq<i64>,r:u8) -> Seq<i64> {
    Seq::new(4096,|i:int|spec_norm(spec_ty(l,r),spec_word(m,spec_addr(r,i as i64))))
}
fn snapshot(l:&LayoutV3,m:&[i64],r:u8,n:usize,out:&mut [i64;4096])
    requires n<=4096,
    ensures forall|i:int| 0<=i<n ==> #[trigger] final(out)@[i]==column(l,m@,r)[i],
{
    let mut j=0usize;
    while j<n
        invariant j<=n<=4096, forall|i:int| 0<=i<j ==> #[trigger] out@[i]==column(l,m@,r)[i],
        decreases n-j,
    {
        out[j]=norm(ty(l,r),word(m,addr(r,j as i64))); j+=1;
    }
}

pub open spec fn reorder(m:Seq<i64>,r:u8,q:Seq<int>,values:Seq<i64>,tag:bool) -> Seq<i64> {
    Seq::new(m.len(),|i:int| {
        let j=i-4096*r;
        if 0<=j<q.len() {if tag {q[j] as i64} else {values[q[j]]}} else {m[i]}
    })
}

fn scatter_column(m:&mut [i64],r:u8,p:&[usize;4096],n:usize,a:&[i64;4096],tag:bool)
    requires old(m).len()==WORDS, r<32,n<=4096,
        forall|j:int| 0<=j<n ==> #[trigger] p@[j]<n,
    ensures final(m)@==reorder(old(m)@,r,indices(p@,n as int),a@,tag),
{
    let mut j=0usize;
    let base=4096*r as usize;
    let ghost result=reorder(old(m)@,r,indices(p@,n as int),a@,tag);
    while j<n
        invariant j<=n<=4096,base==4096*r,r<32,m.len()==WORDS, old(m).len()==WORDS,
            result==reorder(old(m)@,r,indices(p@,n as int),a@,tag),
            forall|h:int| 0<=h<n ==> #[trigger] p@[h]<n,
            forall|i:int| 0<=i<WORDS ==> #[trigger] m@[i]==
                if base<=i<base+j {result[i]} else {old(m)@[i]},
        decreases n-j,
    {
        let idx=p[j];
        let v=if tag {idx as i64} else {a[idx]};
        assert(result[base+j]==v);
        m[base+j]=v; j+=1;
    }
    assert(m@ =~= result);
}

pub open spec fn same_len(l:&LayoutV3,m:Seq<i64>,r:u8,n:usize) -> bool {
    spec_word(m,(ACTIVE+r) as usize)==n && spec_bound(l,m,r)==n
}
fn length_is(l:&LayoutV3,m:&[i64],r:u8,n:usize) -> (ok:bool)
    ensures ok==same_len(l,m@,r,n),
{ word(m,ACTIVE+r as usize)==n as i64 && bound(l,m,r)==n }

pub open spec fn sort_shape(l:&LayoutV3,m:Seq<i64>,s:SortBy,n:usize) -> bool {
    control_wf(l,Statement::Sort(s)) && m.len()==WORDS && n<=4096 &&
    same_len(l,m,s.key,n) && same_len(l,m,s.tag,n) &&
    match s.payload {None=>true,Some(r)=>same_len(l,m,r,n)}
}

// Same three disjoint ranges and original-index permutation as v1
// spec_sortby_mem, on width-normalized input. Other words are preserved.
pub open spec fn spec_sortby_mem(l:&LayoutV3,m:Seq<i64>,s:SortBy,n:usize) -> Seq<i64> {
    let a=column(l,m,s.key);
    let p=spec_stable_sort_perm(a,0,n as int);
    let keys=reorder(m,s.key,p,a,false);
    let tags=reorder(keys,s.tag,p,a,true);
    match s.payload {None=>tags,Some(r)=>reorder(tags,r,p,column(l,m,r),false)}
}

pub fn eval_sort(l:&LayoutV3,m:&mut [i64],s:SortBy) -> (ok:bool)
    ensures ({
        let n=spec_bound(l,old(m)@,s.key);
        &&& ok==sort_shape(l,old(m)@,s,n)
        &&& ok ==> final(m)@==spec_sortby_mem(l,old(m)@,s,n)
        &&& !ok ==> final(m)@==old(m)@
    }),
{
    let n=bound(l,m,s.key);
    if !sort_wf(l,s) || m.len()!=WORDS || !length_is(l,m,s.key,n) ||
        !length_is(l,m,s.tag,n) {return false;}
    if let Some(r)=s.payload {if !length_is(l,m,r,n) {return false;}}
    let mut a=[0i64;4096];
    let mut payload=[0i64;4096];
    snapshot(l,m,s.key,4096,&mut a);
    assert(a@ =~= column(l,m@,s.key));
    if let Some(r)=s.payload {
        snapshot(l,m,r,4096,&mut payload);
        assert(payload@ =~= column(l,m@,r));
    }
    let mut p=[0usize;4096];
    let mut x=0usize;
    assert(indices(p@,0) =~= spec_stable_sort_perm(a@,0,0));
    while x<n
        invariant x<=n<=4096, indices(p@,x as int)==spec_stable_sort_perm(a@,0,x as int),
        decreases n-x,
    {
        insert_index(&a,&mut p,x);
        x+=1;
    }
    proof {
        lemma_stable_sort_perm_valid(a@,0,n as int);
        reveal(spec_is_perm);
        assert forall|j:int| 0<=j<n implies #[trigger] p@[j]<n by {
            assert(spec_stable_sort_perm(a@,0,n as int)[j]==p@[j]);
        }
    }
    scatter_column(m,s.key,&p,n,&a,false);
    scatter_column(m,s.tag,&p,n,&a,true);
    if let Some(r)=s.payload {scatter_column(m,r,&p,n,&payload,false);}
    true
}


pub fn statement_wf(l:&LayoutV3,s:Statement) -> (ok:bool)
    ensures ok==control_wf(l,s),
{
    match s {
        Statement::Straight(o)=>check(l,o),
        Statement::Sort(t)=>sort_wf(l,t),
        Statement::Loop(t)=>{
            if t.cond_reg>=32 || t.body.len()==0 {return false;}
            let mut j=0usize;
            while j<t.body.len()
                invariant s==Statement::Loop(t),j<=t.body.len(),forall|i:int| 0<=i<j ==> spec_op_wf_v3(l,#[trigger] t.body@[i]),
                decreases t.body.len()-j,
            {
                if !check(l,t.body[j]) {
                    assert(!spec_op_wf_v3(l,t.body@[j as int]));
                    assert(!control_wf(l,Statement::Loop(t)));
                    return false;
                }
                j+=1;
            }
            true
        }
    }
}

pub open spec fn body_prefix(l:&LayoutV3,m:Seq<i64>,body:Seq<OpV3>,j:int) -> Seq<i64>
    decreases j,
{
    if j<=0 {m} else {
        let pre=body_prefix(l,m,body,j-1);
        spec_step_v3(l,pre,body[j-1]).unwrap()
    }
}

fn eval_body(l:&LayoutV3,m:&mut [i64],body:&[OpV3])
    requires old(m).len()==WORDS,forall|j:int| 0<=j<body.len() ==> spec_op_wf_v3(l,#[trigger] body@[j]),
    ensures final(m)@==body_prefix(l,old(m)@,body@,body.len() as int),final(m).len()==WORDS,
{
    let mut j=0usize;
    while j<body.len()
        invariant j<=body.len(), m.len()==WORDS, m@==body_prefix(l,old(m)@,body@,j as int),
            forall|i:int| 0<=i<body.len() ==> spec_op_wf_v3(l,#[trigger] body@[i]),
        decreases body.len()-j,
    {
        let ok=eval_v3(l,m,body[j]);
        assert(ok);
        assert(m@==body_prefix(l,old(m)@,body@,j+1));
        j+=1;
    }
}

// A stopped prefix is a fixed point. The last head test still occurs
// after exactly fuel passes, even at zero initial fuel.
pub open spec fn laps(l:&LayoutV3,m:Seq<i64>,t:Repeat,k:int) -> Seq<i64>
    decreases k,
{
    if k<=0 {m} else {
        let pre=laps(l,m,t,k-1);
        if spec_reg(pre,t.cond_reg)==0 {pre}
        else {body_prefix(l,pre,t.body@,t.body@.len() as int)}
    }
}
proof fn stopped(l:&LayoutV3,m:Seq<i64>,t:Repeat,k:int,n:int)
    requires 0<=k<=n, spec_reg(laps(l,m,t,k),t.cond_reg)==0,
    ensures laps(l,m,t,n)==laps(l,m,t,k),
    decreases n-k,
{
    if n>k {stopped(l,m,t,k,n-1);}
}

pub type State=(Seq<i64>,bool);
pub open spec fn spec_repeat(l:&LayoutV3,st:State,t:Repeat) -> State {
    let a=laps(l,st.0,t,t.fuel as int);
    (a,st.1 || spec_reg(a,t.cond_reg)!=0)
}

fn eval_repeat(l:&LayoutV3,m:&mut [i64],flag:bool,t:Repeat) -> (out:bool)
    requires old(m).len()==WORDS,control_wf(l,Statement::Loop(t)),
    ensures (final(m)@,out)==spec_repeat(l,(old(m)@,flag),t),flag ==> out,
{
    let mut remaining=t.fuel;
    loop
        invariant remaining<=t.fuel, m.len()==WORDS, control_wf(l,Statement::Loop(t)),
            m@==laps(l,old(m)@,t,t.fuel-remaining),
        decreases remaining,
    {
        if reg(m,t.cond_reg)==0 {
            proof {stopped(l,old(m)@,t,t.fuel-remaining,t.fuel as int);}
            return flag;
        }
        if remaining==0 {return true;}
        remaining-=1;
        eval_body(l,m,t.body);
        assert(m@==laps(l,old(m)@,t,t.fuel-remaining));
    }
}

pub open spec fn spec_statement_v3(l:&LayoutV3,st:State,s:Statement) -> Option<State> {
    if st.0.len()!=WORDS || !control_wf(l,s) {None} else {
        match s {
            Statement::Straight(o)=>Some((spec_step_v3(l,st.0,o).unwrap(),st.1)),
            Statement::Loop(t)=>Some(spec_repeat(l,st,t)),
            Statement::Sort(t)=>{
                let n=spec_bound(l,st.0,t.key);
                if sort_shape(l,st.0,t,n) {Some((spec_sortby_mem(l,st.0,t,n),st.1))} else {None}
            }
        }
    }
}
pub proof fn lemma_sticky(l:&LayoutV3,st:State,s:Statement,next:State)
    requires spec_statement_v3(l,st,s)==Some(next),
    ensures st.1 ==> next.1, next.1!=st.1 ==> matches!(s,Statement::Loop(_)),
{}

pub fn eval_statement(l:&LayoutV3,m:&mut [i64],flag:bool,s:Statement) -> (out:Option<bool>)
    ensures out.is_some()==spec_statement_v3(l,(old(m)@,flag),s).is_some(),
        out.is_some() ==> Some((final(m)@,out.unwrap()))==spec_statement_v3(l,(old(m)@,flag),s),
        out.is_none() ==> final(m)@==old(m)@,
{
    if m.len()!=WORDS || !statement_wf(l,s) {return None;}
    match s {
        Statement::Straight(o)=>{let ok=eval_v3(l,m,o);assert(ok);Some(flag)},
        Statement::Loop(t)=>Some(eval_repeat(l,m,flag,t)),
        Statement::Sort(t)=>if eval_sort(l,m,t) {Some(flag)} else {None},
    }
}

pub open spec fn spec_program_v3(l:&LayoutV3,st:State,p:Seq<Statement>,n:int) -> Option<State>
    decreases n,
{
    if n<=0 {Some(st)} else {
        match spec_program_v3(l,st,p,n-1) {
            Some(pre)=>spec_statement_v3(l,pre,p[n-1]),
            None=>None,
        }
    }
}
proof fn failed(l:&LayoutV3,st:State,p:Seq<Statement>,j:int,n:int)
    requires 0<=j<=n, spec_program_v3(l,st,p,j).is_none(),
    ensures spec_program_v3(l,st,p,n).is_none(),
    decreases n-j,
{ if j<n {failed(l,st,p,j,n-1);} }

// None invalidates the entire attempt. The arena may contain a valid prefix.
pub fn eval_program_v3(l:&LayoutV3,m:&mut [i64],initial:bool,p:&[Statement]) -> (out:Option<bool>)
    ensures ({
        let expected=spec_program_v3(l,(old(m)@,initial),p@,p.len() as int);
        &&& out.is_some()==expected.is_some()
        &&& out.is_some() ==> Some((final(m)@,out.unwrap()))==expected
        &&& initial && out.is_some() ==> out.unwrap()
    }),
{
    let mut flag=initial;
    let mut i=0usize;
    while i<p.len()
        invariant i<=p.len(), initial ==> flag,
            Some((m@,flag))==spec_program_v3(l,(old(m)@,initial),p@,i as int),
        decreases p.len()-i,
    {
        let ghost before=(m@,flag);
        let f=eval_statement(l,m,flag,p[i]);
        if let Some(next)=f {
            proof {lemma_sticky(l,before,p@[i as int],(m@,next));}
            flag=next;
        } else {
            proof {failed(l,(old(m)@,initial),p@,i+1,p.len() as int);}
            return None;
        }
        i+=1;
    }
    Some(flag)
}


// Compare with the frozen v1 memory function at the actual arena offsets.
// Only live key/payload words are normalized, leaving every tail unchanged.
use block_ir_v1::{RegionDesc,spec_at};

proof fn insert_offset(keys:Seq<i64>,raw:Seq<i64>,base:int,q:Seq<int>,x:int)
    requires 0<=x<keys.len(),0<=base,base+x<raw.len(),
        forall|j:int| 0<=j<=x ==> #[trigger] spec_at(raw,base,j)==keys[j],
        forall|j:int| 0<=j<q.len() ==> 0<=#[trigger] q[j]<x,
    ensures spec_insert_sorted_perm(keys,0,q,x)==spec_insert_sorted_perm(raw,base,q,x),
    decreases q.len(),
{
    if q.len()>0 {
        assert(spec_at(raw,base,x)==keys[x]);
        assert(spec_at(raw,base,q[0])==keys[q[0]]);
        assert(spec_kt_orig_lt(raw,base,x,q[0])==spec_kt_orig_lt(keys,0,x,q[0]));
        assert forall|j:int| 0<=j<q.skip(1).len() implies 0<=#[trigger] q.skip(1)[j]<x by {
            assert(q.skip(1)[j]==q[j+1]);
        }
        insert_offset(keys,raw,base,q.skip(1),x);
    }
}
proof fn permutation_offset(keys:Seq<i64>,raw:Seq<i64>,base:int,n:int)
    requires 0<=n<=keys.len(),0<=base,base+n<=raw.len(),
        forall|j:int| 0<=j<n ==> #[trigger] spec_at(raw,base,j)==keys[j],
    ensures spec_stable_sort_perm(keys,0,n)==spec_stable_sort_perm(raw,base,n),
    decreases n,
{
    if n>0 {
        permutation_offset(keys,raw,base,n-1);
        lemma_stable_sort_perm_valid(keys,0,n-1);
        reveal(spec_is_perm);
        insert_offset(keys,raw,base,spec_stable_sort_perm(keys,0,n-1),n-1);
    }
}
pub open spec fn region(r:u8,n:usize) -> RegionDesc {
    RegionDesc{offset:(4096*r) as usize,len:n}
}
pub open spec fn logical_input(l:&LayoutV3,m:Seq<i64>,s:SortBy,n:usize) -> Seq<i64> {
    Seq::new(m.len(),|i:int| {
        let j=i-4096*s.key;
        if 0<=j<n {column(l,m,s.key)[j]}
        else if let Some(r)=s.payload {
            let k=i-4096*r;
            if 0<=k<n {column(l,m,r)[k]} else {m[i]}
        } else {m[i]}
    })
}
pub proof fn lemma_frozen_sort(l:&LayoutV3,m:Seq<i64>,s:SortBy,n:usize)
    requires sort_shape(l,m,s,n),
    ensures ({
        let r=match s.payload {Some(r)=>r,None=>s.key};
        spec_sortby_mem(l,m,s,n)==block_ir_v1::spec_sortby_mem(logical_input(l,m,s,n),
            region(s.key,n),region(r,n),region(s.tag,n),s.payload.is_some())
    }),
{
    let a=column(l,m,s.key);
    let b=logical_input(l,m,s,n);
    let k=4096*s.key;
    let r=match s.payload {Some(r)=>r,None=>s.key};
    let v=4096*r;
    let t=4096*s.tag;
    assert(0<=k && k+n<=m.len());
    assert(k+n<=t || t+n<=k);
    assert forall|j:int| 0<=j<n implies #[trigger] spec_at(b,k,j)==a[j] by {}
    if s.payload.is_some() {
        assert(v+n<=k || k+n<=v);
        assert(v+n<=t || t+n<=v);
        assert forall|j:int| 0<=j<n implies #[trigger] spec_at(b,v,j)==column(l,m,r)[j] by {}
    }
    permutation_offset(a,b,k,n as int);
    lemma_stable_sort_perm_valid(a,0,n as int);
    reveal(spec_is_perm);
    let q=spec_stable_sort_perm(a,0,n as int);
    let expected=block_ir_v1::spec_sortby_mem(b,region(s.key,n),region(r,n),region(s.tag,n),s.payload.is_some());
    assert forall|i:int| 0<=i<m.len() implies #[trigger] expected[i]==spec_sortby_mem(l,m,s,n)[i] by {
        if k<=i<k+n {
            assert(spec_at(b,k,q[i-k])==a[q[i-k]]);
        } else if t<=i<t+n {
            assert(expected[i]==q[i-t] as i64);
        } else if s.payload.is_some() && v<=i<v+n {
            assert(spec_at(b,v,q[i-v])==column(l,m,r)[q[i-v]]);
        } else {assert(b[i]==m[i]);}
    }
    assert(expected =~= spec_sortby_mem(l,m,s,n));
}

}
