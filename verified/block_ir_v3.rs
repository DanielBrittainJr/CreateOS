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

#[derive(Clone,Copy,PartialEq,Eq)]
pub struct Repeat { pub cond_reg:u8, pub fuel:u32, pub body_len:u16 }
#[derive(Clone,Copy,PartialEq,Eq)]
pub struct SortBy { pub key:u8, pub tag:u8, pub payload:Option<u8> }
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Statement { Straight(OpV3), Loop(Repeat), Sort(SortBy) }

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
        Statement::Loop(t)=>t.cond_reg<32 && t.body_len>0,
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
}
