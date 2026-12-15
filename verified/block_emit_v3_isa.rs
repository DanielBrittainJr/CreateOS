//! Host-only scalar x86-64 encoder and translation checker. Branch operands are
//! instruction numbers. No labels, section lengths or decode boundaries come
//! from the caller. Stage 11b uses the v2 stream rules.
#![no_std]
extern crate validator;
extern crate sha256;
extern crate validator_v2;
use validator::BlockReport;
use validator_v2::{spec_decode_one_insn_v2, spec_stream_valid, spec_stream_is_start,
    spec_stream_branches_aligned, spec_stream_uses_avx2, validate_block_v2};
use vstd::prelude::*;

verus! {
pub const BUDGET: usize = 512;
pub const PAGE: usize = 4096;

#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Alu { Add, Or, And, Sub, Xor, Cmp, Mov }
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Shift { Left, Right, Signed }
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Cond { Below, AboveEq, Eq, Ne, Less, Ge, Le, Greater, Always }

/// Register numbers use the Intel encoding. RSP is only a stack base.
/// Mem is [base + disp32], Stack is [rsp + disp8]. At and Put32 use
/// [base + index * 8]. The bool in memory instructions means store.
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum MachInst {
    // Byte and dword operands use SIB scales one and four.
    Byte(bool,u8,u8,u8), Dword(bool,u8,u8,u8),
    PutByte(u8,u8,u8), PutDword(u8,u8,i32), MoveIf(Cond,u8,u8),
    Rr(Alu,u8,u8), Mul(u8,u8), Cmov(bool,u8,u8),
    Imm(Alu,u8,i8), Bits(Shift,u8,u8), Lit(u8,i64),
    ClearC, SetB, SetL, SetE,
    Mem(bool,u8,u8,u32), Stack(bool,u8,u8),
    At(bool,u8,u8,u8), Put32(u8,u8,i32),
    Near(Cond,usize), Short(Cond,usize), Ud2,
}

pub struct Packet { pub data: [u8;10], pub n: usize }
pub open spec fn packet(p: Packet) -> Seq<u8> { p.data@.take(p.n as int) }

pub open spec fn rr_byte(op:Alu) -> u8 {
    match op { Alu::Add=>0x01, Alu::Or=>0x09, Alu::And=>0x21, Alu::Sub=>0x29,
        Alu::Xor=>0x31, Alu::Cmp=>0x39, Alu::Mov=>0x89 }
}
fn rr_code(op:Alu) -> (x:u8) ensures x == rr_byte(op) {
    match op { Alu::Add=>0x01, Alu::Or=>0x09, Alu::And=>0x21, Alu::Sub=>0x29,
        Alu::Xor=>0x31, Alu::Cmp=>0x39, Alu::Mov=>0x89 }
}
pub open spec fn cc_byte(c:Cond) -> u8 {
    match c { Cond::Below=>2, Cond::AboveEq=>3, Cond::Eq=>4, Cond::Ne=>5,
        Cond::Less=>12, Cond::Ge=>13, Cond::Le=>14, Cond::Greater=>15, Cond::Always=>0 }
}
fn cc_code(c:Cond) -> (x:u8) ensures x == cc_byte(c) {
    match c { Cond::Below=>2, Cond::AboveEq=>3, Cond::Eq=>4, Cond::Ne=>5,
        Cond::Less=>12, Cond::Ge=>13, Cond::Le=>14, Cond::Greater=>15, Cond::Always=>0 }
}
pub open spec fn shift_byte(s:Shift) -> u8 {
    match s { Shift::Left=>0xe0, Shift::Right=>0xe8, Shift::Signed=>0xf8 }
}
fn shift_code(s:Shift) -> (x:u8) ensures x == shift_byte(s) {
    match s { Shift::Left=>0xe0, Shift::Right=>0xe8, Shift::Signed=>0xf8 }
}
pub open spec fn rex(r:u8, x:u8, b:u8) -> u8 {
    0x48u8 | ((r & 8u8) >> 1u8) | ((x & 8u8) >> 2u8) | ((b & 8u8) >> 3u8)
}
fn prefix(r:u8,x:u8,b:u8) -> (z:u8) ensures z == rex(r,x,b) {
    0x48u8 | ((r & 8u8) >> 1u8) | ((x & 8u8) >> 2u8) | ((b & 8u8) >> 3u8)
}
pub open spec fn fields(mode:u8,r:u8,b:u8) -> u8 {
    mode | ((r & 7u8) << 3u8) | (b & 7u8)
}
fn modrm(mode:u8,r:u8,b:u8) -> (z:u8) ensures z == fields(mode,r,b) {
    mode | ((r & 7u8) << 3u8) | (b & 7u8)
}

/// rel is a two's complement displacement from the *next* instruction.
#[verifier::opaque]
pub open spec fn encoding(i:MachInst,rel:u32) -> Packet {
    match i {
        MachInst::Byte(false,r,b,x) => Packet { n:5, data:[rex(r,x,b) & 0x47u8, 0x0f, 0xb6, fields(0,r,4), fields(0,x,b), 0,0,0,0,0] },
        MachInst::Byte(true,r,b,x) => Packet { n:4, data:[rex(r,x,b) & 0x47u8, 0x88, fields(0,r,4), fields(0,x,b), 0,0,0,0,0,0] },
        MachInst::Dword(store,r,b,x) => Packet { n:4, data:[rex(r,x,b) & 0x47u8, if store {0x89} else {0x8b}, fields(0,r,4), fields(0x80,x,b), 0,0,0,0,0,0] },
        MachInst::PutByte(b,x,v) => Packet { n:5, data:[rex(0,x,b) & 0x47u8, 0xc6, 4, fields(0,x,b), v, 0,0,0,0,0] },
        MachInst::PutDword(b,x,v) => Packet { n:8, data:[rex(0,x,b) & 0x47u8, 0xc7, 4, fields(0x80,x,b), v as u8, ((v as u32)>>8) as u8, ((v as u32)>>16) as u8, ((v as u32)>>24) as u8, 0,0] },
        MachInst::MoveIf(c,d,s) => Packet { n:4, data:[rex(d,0,s), 0x0f, 0x40u8 | cc_byte(c), fields(0xc0,d,s), 0,0,0,0,0,0] },
        MachInst::Rr(op,d,s) => Packet { n:3, data:[rex(s,0,d), rr_byte(op), fields(0xc0,s,d), 0, 0, 0, 0, 0, 0, 0] },
        MachInst::Mul(d,s) => Packet { n:4, data:[rex(d,0,s), 0x0f, 0xaf, fields(0xc0,d,s), 0, 0, 0, 0, 0, 0] },
        MachInst::Cmov(ne,d,s) => Packet { n:4, data:[rex(d,0,s), 0x0f, if ne {0x45} else {0x44}, fields(0xc0,d,s), 0, 0, 0, 0, 0, 0] },
        MachInst::Imm(op,d,v) => Packet { n:4, data:[rex(0,0,d), 0x83, 0xc0u8 | (rr_byte(op) & 0x38u8) | (d & 7u8), v as u8, 0, 0, 0, 0, 0, 0] },
        MachInst::Bits(k,d,v) => Packet { n:4, data:[rex(0,0,d), 0xc1, shift_byte(k) | (d & 7u8), v, 0, 0, 0, 0, 0, 0] },
        MachInst::Lit(d,v) => Packet { n:10, data:[rex(0,0,d), 0xb8u8 | (d & 7u8), ((v as u64) >> 0) as u8, ((v as u64) >> 8) as u8, ((v as u64) >> 16) as u8, ((v as u64) >> 24) as u8, ((v as u64) >> 32) as u8, ((v as u64) >> 40) as u8, ((v as u64) >> 48) as u8, ((v as u64) >> 56) as u8] },
        MachInst::ClearC => Packet { n:2, data:[0x31, 0xc9, 0, 0, 0, 0, 0, 0, 0, 0] },
        MachInst::SetB => Packet { n:4, data:[0x40, 0x0f, 0x92, 0xc1, 0, 0, 0, 0, 0, 0] },
        MachInst::SetL => Packet { n:4, data:[0x40, 0x0f, 0x9c, 0xc1, 0, 0, 0, 0, 0, 0] },
        MachInst::SetE => Packet { n:4, data:[0x40, 0x0f, 0x94, 0xc1, 0, 0, 0, 0, 0, 0] },
        MachInst::Mem(store,r,b,v) => Packet { n:7, data:[rex(r,0,b), if store {0x89} else {0x8b}, fields(0x80,r,b), (v >> 0) as u8, (v >> 8) as u8, (v >> 16) as u8, (v >> 24) as u8, 0, 0, 0] },
        MachInst::Stack(store,r,v) => Packet { n:5, data:[rex(r,0,4), if store {0x89} else {0x8b}, fields(0x40,r,4), 0x24, v, 0, 0, 0, 0, 0] },
        MachInst::At(store,r,b,x) => Packet { n:4, data:[rex(r,x,b), if store {0x89} else {0x8b}, fields(0,r,4), fields(0xc0,x,b), 0, 0, 0, 0, 0, 0] },
        MachInst::Put32(b,x,v) => Packet { n:8, data:[rex(0,x,b), 0xc7, 0x04, fields(0xc0,x,b), ((v as u32) >> 0) as u8, ((v as u32) >> 8) as u8, ((v as u32) >> 16) as u8, ((v as u32) >> 24) as u8, 0, 0] },
        MachInst::Near(Cond::Always,_) => Packet { n:5, data:[0xe9, (rel >> 0) as u8, (rel >> 8) as u8, (rel >> 16) as u8, (rel >> 24) as u8, 0, 0, 0, 0, 0] },
        MachInst::Near(c,_) => Packet { n:6, data:[0x0f, 0x80u8 | cc_byte(c), (rel >> 0) as u8, (rel >> 8) as u8, (rel >> 16) as u8, (rel >> 24) as u8, 0, 0, 0, 0] },
        MachInst::Short(Cond::Always,_) => Packet { n:2, data:[0xeb, rel as u8, 0, 0, 0, 0, 0, 0, 0, 0] },
        MachInst::Short(c,_) => Packet { n:2, data:[0x70u8 | cc_byte(c), rel as u8, 0, 0, 0, 0, 0, 0, 0, 0] },
        MachInst::Ud2 => Packet { n:2, data:[0x0f, 0x0b, 0, 0, 0, 0, 0, 0, 0, 0] },
    }
}

pub fn encode(i:MachInst,rel:u32) -> (p:Packet)
    ensures p == encoding(i,rel), 2 <= p.n <= 10,
{
    reveal(encoding);
    match i {
        MachInst::Byte(false,r,b,x) => Packet { n:5, data:[prefix(r,x,b) & 0x47u8, 0x0f, 0xb6, modrm(0,r,4), modrm(0,x,b), 0,0,0,0,0] },
        MachInst::Byte(true,r,b,x) => Packet { n:4, data:[prefix(r,x,b) & 0x47u8, 0x88, modrm(0,r,4), modrm(0,x,b), 0,0,0,0,0,0] },
        MachInst::Dword(store,r,b,x) => Packet { n:4, data:[prefix(r,x,b) & 0x47u8, if store {0x89} else {0x8b}, modrm(0,r,4), modrm(0x80,x,b), 0,0,0,0,0,0] },
        MachInst::PutByte(b,x,v) => Packet { n:5, data:[prefix(0,x,b) & 0x47u8, 0xc6, 4, modrm(0,x,b), v, 0,0,0,0,0] },
        MachInst::PutDword(b,x,v) => Packet { n:8, data:[prefix(0,x,b) & 0x47u8, 0xc7, 4, modrm(0x80,x,b), v as u8, ((v as u32)>>8) as u8, ((v as u32)>>16) as u8, ((v as u32)>>24) as u8, 0,0] },
        MachInst::MoveIf(c,d,s) => Packet { n:4, data:[prefix(d,0,s), 0x0f, 0x40u8 | cc_code(c), modrm(0xc0,d,s), 0,0,0,0,0,0] },
        MachInst::Rr(op,d,s) => Packet { n:3, data:[prefix(s,0,d), rr_code(op), modrm(0xc0,s,d), 0, 0, 0, 0, 0, 0, 0] },
        MachInst::Mul(d,s) => Packet { n:4, data:[prefix(d,0,s), 0x0f, 0xaf, modrm(0xc0,d,s), 0, 0, 0, 0, 0, 0] },
        MachInst::Cmov(ne,d,s) => Packet { n:4, data:[prefix(d,0,s), 0x0f, if ne {0x45} else {0x44}, modrm(0xc0,d,s), 0, 0, 0, 0, 0, 0] },
        MachInst::Imm(op,d,v) => Packet { n:4, data:[prefix(0,0,d), 0x83, 0xc0u8 | (rr_code(op) & 0x38u8) | (d & 7u8), v as u8, 0, 0, 0, 0, 0, 0] },
        MachInst::Bits(k,d,v) => Packet { n:4, data:[prefix(0,0,d), 0xc1, shift_code(k) | (d & 7u8), v, 0, 0, 0, 0, 0, 0] },
        MachInst::Lit(d,v) => Packet { n:10, data:[prefix(0,0,d), 0xb8u8 | (d & 7u8), ((v as u64) >> 0) as u8, ((v as u64) >> 8) as u8, ((v as u64) >> 16) as u8, ((v as u64) >> 24) as u8, ((v as u64) >> 32) as u8, ((v as u64) >> 40) as u8, ((v as u64) >> 48) as u8, ((v as u64) >> 56) as u8] },
        MachInst::ClearC => Packet { n:2, data:[0x31, 0xc9, 0, 0, 0, 0, 0, 0, 0, 0] },
        MachInst::SetB => Packet { n:4, data:[0x40, 0x0f, 0x92, 0xc1, 0, 0, 0, 0, 0, 0] },
        MachInst::SetL => Packet { n:4, data:[0x40, 0x0f, 0x9c, 0xc1, 0, 0, 0, 0, 0, 0] },
        MachInst::SetE => Packet { n:4, data:[0x40, 0x0f, 0x94, 0xc1, 0, 0, 0, 0, 0, 0] },
        MachInst::Mem(store,r,b,v) => Packet { n:7, data:[prefix(r,0,b), if store {0x89} else {0x8b}, modrm(0x80,r,b), (v >> 0) as u8, (v >> 8) as u8, (v >> 16) as u8, (v >> 24) as u8, 0, 0, 0] },
        MachInst::Stack(store,r,v) => Packet { n:5, data:[prefix(r,0,4), if store {0x89} else {0x8b}, modrm(0x40,r,4), 0x24, v, 0, 0, 0, 0, 0] },
        MachInst::At(store,r,b,x) => Packet { n:4, data:[prefix(r,x,b), if store {0x89} else {0x8b}, modrm(0,r,4), modrm(0xc0,x,b), 0, 0, 0, 0, 0, 0] },
        MachInst::Put32(b,x,v) => Packet { n:8, data:[prefix(0,x,b), 0xc7, 0x04, modrm(0xc0,x,b), ((v as u32) >> 0) as u8, ((v as u32) >> 8) as u8, ((v as u32) >> 16) as u8, ((v as u32) >> 24) as u8, 0, 0] },
        MachInst::Near(Cond::Always,_) => Packet { n:5, data:[0xe9, (rel >> 0) as u8, (rel >> 8) as u8, (rel >> 16) as u8, (rel >> 24) as u8, 0, 0, 0, 0, 0] },
        MachInst::Near(c,_) => Packet { n:6, data:[0x0f, 0x80u8 | cc_code(c), (rel >> 0) as u8, (rel >> 8) as u8, (rel >> 16) as u8, (rel >> 24) as u8, 0, 0, 0, 0] },
        MachInst::Short(Cond::Always,_) => Packet { n:2, data:[0xeb, rel as u8, 0, 0, 0, 0, 0, 0, 0, 0] },
        MachInst::Short(c,_) => Packet { n:2, data:[0x70u8 | cc_code(c), rel as u8, 0, 0, 0, 0, 0, 0, 0, 0] },
        MachInst::Ud2 => Packet { n:2, data:[0x0f, 0x0b, 0, 0, 0, 0, 0, 0, 0, 0] },
    }
}

pub open spec fn target(i:MachInst) -> Option<usize> {
    match i { MachInst::Near(_,t) | MachInst::Short(_,t) => Some(t), _ => None }
}

pub open spec fn operands(i:MachInst) -> bool {
    match i {
        MachInst::Rr(_,d,s) | MachInst::Mul(d,s) | MachInst::Cmov(_,d,s) => d<16 && s<16,
        MachInst::Imm(op,d,_) => d<16 && op != Alu::Mov,
        MachInst::Bits(_,d,s) => d<16 && s<64,
        MachInst::Lit(d,_) => d<16,
        MachInst::Mem(_,r,b,_) => r<16 && b<16 && (b & 7u8) != 4,
        MachInst::Stack(_,r,v) => r<16 && v<128,
        MachInst::MoveIf(c,d,s) => d<16 && s<16 && !matches!(c,Cond::Always),
        MachInst::Byte(_,r,b,x) | MachInst::Dword(_,r,b,x) | MachInst::At(_,r,b,x) => r<16 && b<16 && x<16 && x!=4 && (b & 7u8)!=5,
        MachInst::PutByte(b,x,_) | MachInst::PutDword(b,x,_) | MachInst::Put32(b,x,_) => b<16 && x<16 && x!=4 && (b & 7u8)!=5,
        _ => true,
    }
}
fn well_formed(i:MachInst) -> (ok:bool) ensures ok == operands(i) {
    match i {
        MachInst::Rr(_,d,s) | MachInst::Mul(d,s) | MachInst::Cmov(_,d,s) => d<16 && s<16,
        MachInst::Imm(op,d,_) => d<16 && !matches!(op,Alu::Mov),
        MachInst::Bits(_,d,s) => d<16 && s<64,
        MachInst::Lit(d,_) => d<16,
        MachInst::Mem(_,r,b,_) => r<16 && b<16 && (b & 7u8) != 4,
        MachInst::Stack(_,r,v) => r<16 && v<128,
        MachInst::MoveIf(c,d,s) => d<16 && s<16 && !matches!(c,Cond::Always),
        MachInst::Byte(_,r,b,x) | MachInst::Dword(_,r,b,x) | MachInst::At(_,r,b,x) => r<16 && b<16 && x<16 && x!=4 && (b & 7u8)!=5,
        MachInst::PutByte(b,x,_) | MachInst::PutDword(b,x,_) | MachInst::Put32(b,x,_) => b<16 && x<16 && x!=4 && (b & 7u8)!=5,
        _ => true,
    }
}

}

mod decode_proofs {
use super::*;
verus! {
// Concrete decode at arbitrary offsets, including arbitrary surrounding data.
// Keep the ModR/M bit-vector obligations independent of the stream recursion.
proof fn layout(a:u8,b:u8,c:u8)
    ensures
        0x48 <= rex(a,b,c) <= 0x4f,
        (fields(0xc0,a,b) >> 6u8) & 3u8 == 3,
        (fields(0x80,a,b) >> 6u8) & 3u8 == 2, fields(0x80,a,b) & 7u8 == b & 7u8,
        (fields(0x40,a,4) >> 6u8) & 3u8 == 1, fields(0x40,a,4) & 7u8 == 4,
        (fields(0,a,4) >> 6u8) & 3u8 == 0, fields(0,a,4) & 7u8 == 4,
        fields(0xc0,a,b) & 7u8 == b & 7u8,
        0xb8 <= (0xb8u8 | (a & 7u8)) <= 0xbf,
        ((0xc0u8 | (b & 0x38u8) | (a & 7u8)) >> 6u8) & 3u8 == 3,
        (b==0xe0 || b==0xe8 || b==0xf8) ==> ({
            let m = b | (a & 7u8);
            let ext = (m >> 3u8) & 7u8;
            &&& (m & 0xc0u8) == 0xc0u8
            &&& (ext == 4 || ext == 5 || ext == 7)
        }),
{
    assert(0x48u8 <= (0x48u8 | ((a & 8u8) >> 1u8) | ((b & 8u8) >> 2u8) | ((c & 8u8) >> 3u8)) <= 0x4fu8) by(bit_vector);
    assert(((0xc0u8 | ((a & 7u8)<<3u8) | (b & 7u8))>>6u8)&3u8 == 3u8
        && (0xc0u8 | ((a & 7u8)<<3u8) | (b & 7u8))&7u8 == b&7u8
        && ((0x80u8 | ((a & 7u8)<<3u8) | (b & 7u8))>>6u8)&3u8 == 2u8
        && (0x80u8 | ((a & 7u8)<<3u8) | (b & 7u8))&7u8 == b&7u8
        && ((0x40u8 | ((a & 7u8)<<3u8) | (4u8 & 7u8))>>6u8)&3u8 == 1u8
        && (0x40u8 | ((a & 7u8)<<3u8) | (4u8 & 7u8))&7u8 == 4u8
        && ((0u8 | ((a & 7u8)<<3u8) | (4u8 & 7u8))>>6u8)&3u8 == 0u8
        && (0u8 | ((a & 7u8)<<3u8) | (4u8 & 7u8))&7u8 == 4u8) by(bit_vector);
    assert(0xb8u8 <= (0xb8u8 | (a & 7u8)) <= 0xbfu8 &&
        ((0xc0u8 | (b & 0x38u8) | (a & 7u8)) >> 6u8) & 3u8 == 3u8) by(bit_vector);
    assert((b==0xe0u8 || b==0xe8u8 || b==0xf8u8) ==> ({
        let m = b | (a & 7u8);
        let ext = (m >> 3u8) & 7u8;
        &&& (m & 0xc0u8) == 0xc0u8
        &&& (ext == 4u8 || ext == 5u8 || ext == 7u8)
    })) by(bit_vector);
}
pub open spec fn placed(b:Seq<u8>, p:int, q:Packet) -> bool {
    0 <= p && p+q.n <= b.len() && b.len() <= PAGE &&
    forall|j:int| 0 <= j < q.n ==> #[trigger] b[p+j] == q.data@[j]
}

#[verifier::opaque]
pub open spec fn decoded(b:Seq<u8>,p:int,n:int,term:bool,to:Option<int>) -> bool {
    spec_decode_one_insn_v2(b,p) == Some((n,term,false,to))
}
proof fn plain(b:Seq<u8>,p:int,n:int)
    requires 0<=p, p+n<=b.len()<=PAGE, n>=3, 0x48<=b[p]<=0x4f,
        validator::spec_decode_scalar_alu(b,b[p],true,1,p+1,b[p+1]) == Some((n,false,false,None)),
    ensures decoded(b,p,n,false,None),
{ reveal(decoded); }

proof fn data_form(b:Seq<u8>,p:int,q:Packet)
    requires placed(b,p,q), q.n>=3, 0x48<=q.data@[0]<=0x4f,
        ({
            let a=q.data@[1]; let m=q.data@[2];
            let sib=q.data@[3];
            let mode = (m >> 6u8) & 3u8;
            let rm=m & 7u8;
            let op=a==1 || a==9 || a==0x21 || a==0x29 || a==0x31 || a==0x39 || a==0x89 || a==0x8b;
            ||| op && ( (mode==3 && q.n==3)
                || (mode==2 && rm!=4 && q.n==7)
                || (mode==1 && rm==4 && q.n==5)
                || (mode==0 && rm==4 && sib & 7u8 != 5 && q.n==4) )
            ||| a==0x83 && mode==3 && q.n==4
            ||| a==0xc7 && m==4 && sib & 7u8 != 5 && q.n==8
            ||| 0xb8<=a<=0xbf && q.n==10
            ||| a==0x0f && (m==0xaf || m==0x44 || m==0x45) && q.n==4
                && (sib >> 6u8) & 3u8 == 3
            ||| a==0xc1 && q.n==4 && (m & 0xc0u8)==0xc0 && sib<64
                && ((m>>3u8)&7u8==4 || (m>>3u8)&7u8==5 || (m>>3u8)&7u8==7)
        }),
    ensures decoded(b,p,q.n as int,false,None),
{
    assert(b[p+0]==q.data@[0]);
    assert(b[p+1]==q.data@[1]);
    assert(b[p+2]==q.data@[2]);
    if q.n>3 {assert(b[p+3]==q.data@[3]);}
    assert((4u8>>6u8)&3u8 == 0u8 && 4u8&7u8==4u8 && (4u8>>3u8)&7u8==0u8) by(bit_vector);
    plain(b,p,q.n as int);
}

proof fn byte_form(b:Seq<u8>,p:int,q:Packet)
    requires placed(b,p,q),
        (q.n==2 && q.data@[0]==0x31 && q.data@[1]==0xc9)
        || (q.n==4 && q.data@[0]==0x40 && q.data@[1]==15 &&
            (q.data@[2]==0x92 || q.data@[2]==0x9c || q.data@[2]==0x94) && q.data@[3]==0xc1)
        || (q.n==2 && q.data@[0]==15 && q.data@[1]==11 && p+2==b.len()),
    ensures decoded(b,p,q.n as int,q.data@[0]==15,None),
{
    reveal(decoded);
    assert(b[p+0]==q.data@[0]);
    assert(b[p+1]==q.data@[1]);
    assert((0xc9u8>>6u8)&3u8 == 3u8 && 0xc1u8&0xf8u8==0xc0u8) by(bit_vector);
    if q.n==4 { assert(b[p+2]==q.data@[2]); assert(b[p+3]==q.data@[3]); }
}

proof fn narrow(r:u8,x:u8,b:u8)
    ensures 0x40 <= (rex(r,x,b)&0x47u8) <= 0x47,
        (rex(r,x,b)&8u8)!=0, fields(0,x,b)&7u8==b&7u8, fields(0,r,4)<0xc0,
{
    assert(0x40u8 <= ((0x48u8 | ((r & 8u8)>>1u8) | ((x & 8u8)>>2u8) | ((b & 8u8)>>3u8))&0x47u8)<=0x47u8
        && ((0x48u8 | ((r & 8u8)>>1u8) | ((x & 8u8)>>2u8) | ((b & 8u8)>>3u8))&8u8)!=0u8
        && (0u8 | ((x & 7u8)<<3u8) | (b & 7u8))&7u8==b&7u8
        && (0u8 | ((r & 7u8)<<3u8) | (4u8 & 7u8))<0xc0u8) by(bit_vector);
}

proof fn typed_form(b:Seq<u8>,p:int,q:Packet)
    requires placed(b,p,q), 0x40<=q.data@[0]<=0x4f,
        ({
            let a=q.data@[1]; let m=q.data@[2]; let x=q.data@[3];
            let mem= (m>>6u8)&3u8==0 && m&7u8==4 && x&7u8!=5;
            ||| a==15 && m==0xb6 && q.n==5 && (x>>6u8)&3u8==0 && x&7u8==4 && q.data@[4]&7u8!=5
            ||| (a==0x88 || a==0x89 || a==0x8b) && m<0xc0 && mem && q.n==4
            ||| (a==0xc6 && q.n==5 || a==0xc7 && q.n==8) && m==4 && x&7u8!=5
            ||| a==15 && q.n==4 && (x>>6u8)&3u8==3 && q.data@[0]>=0x48 && q.data@[0]&8u8!=0
                && (m==0x42 || m==0x43 || m==0x44 || m==0x45 || m==0x4c || m==0x4d || m==0x4e || m==0x4f)
        }),
    ensures decoded(b,p,q.n as int,false,None),
{
    reveal(decoded);
    reveal(validator_v2::spec_decode_ext_v2);
    assert(b[p+0]==q.data@[0]); assert(b[p+1]==q.data@[1]);
    assert(b[p+2]==q.data@[2]); assert(b[p+3]==q.data@[3]);
    if q.n>=5 { assert(b[p+4]==q.data@[4]); }
    assert((4u8>>6u8)&3u8==0u8 && 4u8&7u8==4u8 && 4u8&0x38u8==0u8 && (4u8>>3u8)&7u8==0u8) by(bit_vector);
    let op=b[p+1];
    if op==15 || op==0x88 || op==0xc6 {
        if op==15 && b[p+2]==0xb6 {
            assert(validator::spec_decode_modrm_tail(b,p+3)==Some(2));
        } else if op==15 {
            assert(validator::spec_decode_modrm_tail(b,p+3)==Some(1));
        } else {assert(validator::spec_decode_modrm_tail(b,p+2)==Some(2));}
        if op==15 && (b[p+2]==0x44 || b[p+2]==0x45) {
            assert(validator::spec_decode_one_insn(b,p)==Some((q.n as int,false,false,None)));
        } else {
            assert(validator::spec_decode_one_insn(b,p).is_none());
            assert(validator_v2::spec_decode_ext_v2(b,p)==Some((q.n as int,false,false,None)));
        }
    } else {
        assert(validator::spec_decode_modrm_tail(b,p+2)==Some(2));
        assert(validator::spec_decode_one_insn(b,p)==Some((q.n as int,false,false,None)));
    }
}

/// Every well-formed, non-branch instruction under validator_v2.
pub proof fn lemma_scalar(i:MachInst,b:Seq<u8>,p:int,rel:u32)
    requires operands(i), target(i).is_none(), placed(b,p,encoding(i,rel)),
        i==MachInst::Ud2 ==> p+2==b.len(),
    ensures decoded(b,p,encoding(i,rel).n as int,i==MachInst::Ud2,None),
{
    reveal(encoding);
    let q=encoding(i,rel);
    match i {
        MachInst::Rr(_,d,s) => { layout(s,0,d);layout(s,d,0); }
        MachInst::Mul(d,s) | MachInst::Cmov(_,d,s) => { layout(d,0,s);layout(d,s,0); }
        MachInst::Imm(op,d,_) => {layout(0,0,d);layout(d,rr_byte(op),0);}
        MachInst::Bits(k,d,_) => {layout(0,0,d);layout(d,shift_byte(k),0);}
        MachInst::Lit(d,_) => {layout(0,0,d);layout(d,0,0);}
        MachInst::Mem(_,r,b,_) => {layout(r,0,b);layout(r,b,0);}
        MachInst::Stack(_,r,_) => {layout(r,0,4);}
        MachInst::MoveIf(c,d,s) => {
            layout(d,0,s); layout(d,s,0); narrow(d,0,s);
            let z = cc_byte(c);
            assert(z==2 || z==3 || z==4 || z==5 || z==12 || z==13 || z==14 || z==15);
            assert((z==2u8 || z==3u8 || z==4u8 || z==5u8 || z==12u8 || z==13u8 || z==14u8 || z==15u8)
                ==> ((0x40u8|z)==0x42u8 || (0x40u8|z)==0x43u8 || (0x40u8|z)==0x44u8 || (0x40u8|z)==0x45u8 ||
                (0x40u8|z)==0x4cu8 || (0x40u8|z)==0x4du8 || (0x40u8|z)==0x4eu8 || (0x40u8|z)==0x4fu8)) by(bit_vector);
            typed_form(b,p,q); return;
        }
        MachInst::Byte(_,r,z,x) | MachInst::Dword(_,r,z,x) => {
            layout(r,x,z); layout(x,z,0); narrow(r,x,z); typed_form(b,p,q); return;
        }
        MachInst::PutByte(z,x,_) | MachInst::PutDword(z,x,_) => {
            layout(x,z,0); narrow(0,x,z); typed_form(b,p,q); return;
        }
        MachInst::At(_,r,b,x) => {layout(r,x,b);layout(x,b,0);}
        MachInst::Put32(b,x,_) => {layout(0,x,b);layout(x,b,0);}
        _ => { byte_form(b,p,q); return; }
    }
    data_form(b,p,q);
}

pub open spec fn width(i:MachInst) -> int { encoding(i,0).n as int }

pub open spec fn delta(t:int,n:int,short:bool) -> u32 {
    if t>=n { (t-n) as u32 } else if short { (256+t-n) as u32 } else { (4294967296int+t-n) as u32 }
}
proof fn relative(b:Seq<u8>,d:int,n:int,t:int,v:u32)
    requires 0 <= d, d+4==n<=b.len()<=PAGE, 0<=t<b.len(), v == delta(t,n,false),
        b[d]==(v>>0) as u8, b[d+1]==(v>>8) as u8, b[d+2]==(v>>16) as u8, b[d+3]==(v>>24) as u8,
    ensures validator::spec_decode_rel32_target(b,d,n)==Some(t),
{
    validator::lemma_decode_rel32_u32_bytes(b,d);
    assert((((v>>0) as u8 as u32) | (((v>>8) as u8 as u32)<<8u32)
        | (((v>>16) as u8 as u32)<<16u32) | (((v>>24) as u8 as u32)<<24u32)) == v) by(bit_vector);
    assert(validator::spec_decode_rel32_u32(b,d)==v);
    if t<n { assert(v as int==4294967296int+t-n); } else { assert(v as int==t-n); }
}

proof fn small_width(i:MachInst)
    requires i is Short || i==MachInst::Ud2,
    ensures width(i)==2, i==MachInst::Ud2 ==>
        encoding(i,0).data@[0]==15 && encoding(i,0).data@[1]==11,
{
    reveal(encoding);
    match i { MachInst::Short(Cond::Always,_)=>{}, MachInst::Short(_,_)=>{}, _=>{} }
}
proof fn branch_short(b:Seq<u8>,p:int,i:MachInst,t:int)
    requires i is Short, 0<=t<b.len(),
        placed(b,p,encoding(i,delta(t,p+width(i),i is Short))),
        i is Short ==> -128<=t-p-2<=127,
    ensures decoded(b,p,width(i),false,Some(t)),
{
    reveal(decoded);
    reveal(encoding);
    let n=p+width(i);
    let v=delta(t,n,i is Short);
    let q=encoding(i,v);
    assert(b[p+0]==q.data@[0]);
    assert(b[p+1]==q.data@[1]);
    if let MachInst::Short(c,_)=i {
        let cc=cc_byte(c);
        assert(cc<16u8 ==> 0x70u8 <= (0x70u8 | cc) <= 0x7fu8) by(bit_vector);
        if t<n {assert(b[p+1] as int==256+t-n);} else {assert(b[p+1] as int==t-n);}
    }
}

proof fn near_decode(b:Seq<u8>,p:int,n:int,t:int)
    requires 0<=p, n<=b.len()<=PAGE, 0<=t<b.len(),
        (n==p+5 && b[p]==0xe9) || (n==p+6 && b[p]==15 && 0x80<=b[p+1]<=0x8f),
        validator::spec_decode_rel32_target(b,n-4,n)==Some(t),
    ensures decoded(b,p,n-p,false,Some(t)),
{
    reveal(decoded);
    if n==p+5 {} else {}
}
// Keep packet layout independent of the stream and displacement arithmetic.
proof fn near_bytes(i:MachInst,v:u32)
    requires i is Near,
    ensures ({
        let q=encoding(i,v);
        let d=width(i)-4;
        &&& width(i)==q.n
        &&& ((d==1 && q.data@[0]==0xe9)
            || (d==2 && q.data@[0]==15 && 0x80<=q.data@[1]<=0x8f))
        &&& q.data@[d]==(v>>0) as u8
        &&& q.data@[d+1]==(v>>8) as u8
        &&& q.data@[d+2]==(v>>16) as u8
        &&& q.data@[d+3]==(v>>24) as u8
    }),
{
    reveal(encoding);
    if let MachInst::Near(c,_)=i {
        if c!=Cond::Always {
            let cc=cc_byte(c);
            assert(cc<16u8 ==> 0x80u8 <= (0x80u8 | cc) <= 0x8fu8) by(bit_vector);
        }
    }
}
proof fn branch_near(b:Seq<u8>,p:int,i:MachInst,t:int)
    requires i is Near, 0<=t<b.len(),
        placed(b,p,encoding(i,delta(t,p+width(i),false))),
    ensures decoded(b,p,width(i),false,Some(t)),
{
    let n=p+width(i);
    let v=delta(t,n,false);
    let q=encoding(i,v);
    let d=width(i)-4;
    near_bytes(i,v);
    assert(b[p+0]==q.data@[0]);
    assert(b[p+1]==q.data@[1]);
    assert(b[p+d]==q.data@[d]);
    assert(b[p+(d+1)]==q.data@[d+1]);
    assert(b[p+(d+2)]==q.data@[d+2]);
    assert(b[p+(d+3)]==q.data@[d+3]);
    relative(b,n-4,n,t,v);
    near_decode(b,p,n,t);
}
proof fn branch(b:Seq<u8>,p:int,i:MachInst,t:int)
    requires target(i).is_some(), 0<=t<b.len(),
        placed(b,p,encoding(i,delta(t,p+width(i),i is Short))),
        i is Short ==> -128<=t-p-2<=127,
    ensures decoded(b,p,width(i),false,Some(t)),
{
    match i {
        MachInst::Short(..)=>branch_short(b,p,i,t),
        MachInst::Near(..)=>branch_near(b,p,i,t),
        _=>{},
    }
}

pub open spec fn line(b:Seq<u8>,a:Seq<MachInst>,pc:Seq<usize>,k:int) -> bool {
    let i=a[k];
    let p=pc[k] as int;
    let n=pc[k+1] as int;
    &&& operands(i)
    &&& 0 <= p < n <= b.len()
    &&& n == p+width(i)
    &&& (i==MachInst::Ud2 <==> k==a.len()-1)
    &&& match target(i) {
        Some(t) => t < a.len() && (i is Short ==> -128<=pc[t as int]-n<=127)
            && placed(b,p,encoding(i,delta(pc[t as int] as int,n,i is Short))),
        None => placed(b,p,encoding(i,0)),
    }
}
pub open spec fn listing(b:Seq<u8>,a:Seq<MachInst>,pc:Seq<usize>) -> bool {
    &&& 2<=b.len()<=PAGE
    &&& 1<=a.len()<=BUDGET
    &&& pc.len()>a.len()
    &&& pc[0]==0 && pc[a.len() as int]==b.len()
    &&& forall|k:int| 0<=k<a.len() ==> #[trigger] line(b,a,pc,k)
}
pub open spec fn destination(i:MachInst,pc:Seq<usize>) -> Option<int> {
    match target(i) {Some(t)=>Some(pc[t as int] as int), None=>None}
}
pub proof fn lemma_decode_line(b:Seq<u8>,a:Seq<MachInst>,pc:Seq<usize>,k:int)
    requires listing(b,a,pc), 0<=k<a.len(),
    ensures line(b,a,pc,k), spec_decode_one_insn_v2(b,pc[k] as int)==
        Some((pc[k+1]-pc[k],k==a.len()-1,false,destination(a[k],pc))),
{
    reveal(decoded);
    assert(line(b,a,pc,k));
    match target(a[k]) {
        Some(t) => { if a[k] is Short { small_width(a[k]); } assert(line(b,a,pc,t as int)); branch(b,pc[k] as int,a[k],pc[t as int] as int); }
        None => { if a[k]==MachInst::Ud2 { small_width(a[k]); }
                  lemma_scalar(a[k],b,pc[k] as int,0); }
    }
}
proof fn start(b:Seq<u8>,a:Seq<MachInst>,pc:Seq<usize>,k:int,t:int)
    requires listing(b,a,pc), 0<=k<=t<a.len(),
    ensures spec_stream_is_start(b,pc[k] as int,pc[t] as int),
    decreases t-k,
{
    lemma_decode_line(b,a,pc,k);
    if k<t {start(b,a,pc,k+1,t);}
}
proof fn walk(b:Seq<u8>,a:Seq<MachInst>,pc:Seq<usize>,k:int)
    requires listing(b,a,pc), 0<=k<a.len(),
    ensures spec_stream_valid(b,pc[k] as int,512-k), spec_stream_branches_aligned(b,pc[k] as int),
        !spec_stream_uses_avx2(b,pc[k] as int),
    decreases a.len()-k,
{
    lemma_decode_line(b,a,pc,k);
    if let Some(t)=target(a[k]) {start(b,a,pc,0,t as int);}
    if k+1<a.len() {
        assert(line(b,a,pc,k+1));
        walk(b,a,pc,k+1);
    } else {
        reveal_with_fuel(spec_stream_uses_avx2,2);
        reveal_with_fuel(spec_stream_branches_aligned,2);
    }
}
pub open spec fn accepted(b:Seq<u8>) -> bool {
    &&& 2<=b.len()<=PAGE
    &&& spec_stream_valid(b,0,512) && spec_stream_branches_aligned(b,0)
    &&& !spec_stream_uses_avx2(b,0)
    &&& b[b.len()-2]==15 && b[b.len()-1]==11
}
/// Independent of runtime validation. Applies to any complete linked listing.
pub proof fn lemma_admission(b:Seq<u8>,a:Seq<MachInst>,pc:Seq<usize>)
    requires listing(b,a,pc),
    ensures accepted(b),
{
    walk(b,a,pc,0);
    let k=a.len()-1;
    assert(line(b,a,pc,k));
    small_width(a[k]);
    assert(b[pc[k]+0]==15);
    assert(b[pc[k]+1]==11);
}


}
}
pub use self::decode_proofs::*;
verus! {
pub struct Chunk {
    buf:[u8;4096],
    pc:[usize;513],
    count:usize,
    len:usize,
    report:BlockReport,
}
impl Chunk {
    pub closed spec fn bytes(&self) -> Seq<u8> { if self.len>4096 { Seq::empty() } else {self.buf@.take(self.len as int)} }
    pub closed spec fn starts(&self) -> Seq<usize> { self.pc@ }
    pub closed spec fn image(&self,a:Seq<MachInst>) -> bool {
        &&& self.count==a.len() && self.len<=4096
        &&& listing(self.bytes(),a,self.starts())
        &&& accepted(self.bytes())
        &&& !self.report.uses_avx2
    }
    pub fn as_bytes(&self) -> (b:&[u8]) ensures b@==self.bytes() {
        if self.len>4096 {return &[];}
        vstd::slice::slice_subrange(self.buf.as_slice(),0,self.len)
    }
    pub fn report(&self) -> BlockReport {self.report}

    /// Only sealed chunks have this API. Return the actual instruction bytes
    /// using boundaries proved equal to spec_decode_one_insn_v2, including jcc.
    pub fn instruction(&self,k:usize) -> (v:Option<&[u8]>)
        ensures forall|a:Seq<MachInst>| #[trigger] self.image(a) && k<a.len() ==> ({
            let p=self.starts()[k as int] as int;
            let n=self.starts()[k+1] as int;
            &&& v.is_some() && v.unwrap()@==self.bytes().subrange(p,n)
            &&& spec_decode_one_insn_v2(self.bytes(),p)==
                Some((n-p,k==a.len()-1,false,destination(a[k as int],self.starts())))
        }),
    {
        proof {
            assert forall|a:Seq<MachInst>| #[trigger] self.image(a) && k<a.len() implies ({
                let p=self.starts()[k as int] as int;
                let n=self.starts()[k+1] as int;
                &&& k<self.count<=512 && 0<=p<n<=self.len<=4096
                &&& self.buf@.subrange(p,n) == self.bytes().subrange(p,n)
                &&& spec_decode_one_insn_v2(self.bytes(),p)==
                    Some((n-p,k==a.len()-1,false,destination(a[k as int],self.starts())))
            }) by {
                lemma_decode_line(self.bytes(),a,self.starts(),k as int);
                let p=self.starts()[k as int] as int;
                let n=self.starts()[k+1] as int;
                assert(self.buf@.subrange(p,n) =~= self.bytes().subrange(p,n));
            }
        }
        if k>=self.count || k>=512 {return None;}
        let p=self.pc[k]; let n=self.pc[k+1];
        if p>=n || n>4096 {return None;}
        Some(vstd::slice::slice_subrange(self.buf.as_slice(),p,n))
    }
    pub fn count(&self) -> (n:usize)
        ensures forall|a:Seq<MachInst>| #[trigger] self.image(a) ==> n==a.len(),
    { self.count }
}

fn emit_one(out:&mut [u8;4096],p:usize,q:&Packet)
    requires 2<=q.n<=10, p+q.n<=4096,
    ensures final(out)@.take(p as int)==old(out)@.take(p as int),
        placed(final(out)@,p as int,*q),
{
    let mut j=0usize;
    while j<q.n
        invariant 2<=q.n<=10, p+q.n<=4096, j<=q.n,
            forall|h:int| 0<=h<p ==> #[trigger] out@[h]==old(out)@[h],
            forall|h:int| 0<=h<j ==> #[trigger] out@[p+h]==q.data@[h],
        decreases q.n-j,
    {
        out[p+j]=q.data[j];
        j+=1;
    }
    assert(out@.take(p as int) =~= old(out)@.take(p as int));
}
proof fn width_constant(i:MachInst,v:u32)
    ensures encoding(i,v).n == width(i), 2<=width(i)<=10,
{
    reveal(encoding);
    match i {
        MachInst::Rr(..)=>{},MachInst::Mul(..)=>{},MachInst::Cmov(..)=>{},MachInst::Imm(..)=>{},
        MachInst::Bits(..)=>{},MachInst::Lit(..)=>{},MachInst::ClearC=>{},MachInst::SetB=>{},
        MachInst::SetE=>{},MachInst::SetL=>{},MachInst::Mem(..)=>{},MachInst::At(..)=>{},
        MachInst::Stack(..)=>{},MachInst::Put32(..)=>{},MachInst::Near(..)=>{},MachInst::Short(..)=>{},
        MachInst::Byte(..)|MachInst::Dword(..)|MachInst::MoveIf(..)|MachInst::PutByte(..)|MachInst::PutDword(..)|MachInst::Ud2=>{},
    }
}
proof fn keep(b:Seq<u8>,c:Seq<u8>,a:Seq<MachInst>,pc:Seq<usize>,k:int,h:int)
    requires line(b,a,pc,k), 0<=k<a.len()<pc.len(), pc[k+1]<=h<=b.len(),
        h<=c.len()<=4096, b.take(h)==c.take(h),
    ensures line(c,a,pc,k),
{
    let i=a[k];
    let n=pc[k+1] as int;
    let v=match target(i) {Some(t)=>delta(pc[t as int] as int,n,i is Short),None=>0u32};
    let q=encoding(i,v);
    width_constant(i,v);
    assert(placed(b,pc[k] as int,q));
    assert forall|j:int| 0<=j<q.n implies #[trigger] c[pc[k]+j]==q.data@[j] by {
        assert(b[pc[k]+j]==q.data@[j]);
        assert(0<=pc[k]+j<h);
        assert(c.take(h)[pc[k]+j]==c[pc[k]+j]);
        assert(b.take(h)[pc[k]+j]==b[pc[k]+j]);
    }
}
pub fn assemble(code:&[MachInst]) -> (out:Option<Chunk>)
    ensures out.is_some() ==> out.unwrap().image(code@),
{
    let m=code.len();
    if m==0 || m>512 { return None; }
    let mut pc=[0usize;513];
    let mut k=0usize;
    while k<m
        invariant 1<=m<=512, m==code.len(), k<=m, pc@[0]==0, pc@[k as int]<=4096,
            forall|j:int| 0<=j<k ==> (#[trigger] pc@[j+1] == pc@[j]+width(code@[j])
                && 2<=width(code@[j])<=10 && pc@[j+1]<=4096 && operands(code@[j])
                && (code@[j]==MachInst::Ud2 <==> j==m-1)),
        decreases m-k,
    {
        let i=code[k];
        if !well_formed(i) || matches!(i,MachInst::Ud2)!=(k==m-1) {return None;}
        let n=pc[k]+encode(i,0).n;
        if n>4096 {return None;}
        pc[k+1]=n;
        k+=1;
    }
    let len=pc[m];
    assert(pc@[(m-1)+1]==pc@[m-1]+width(code@[m-1]));
    if len<2 || len>4096 {return None;}
    let mut buf=[0u8;4096];
    k=0;
    while k<m
        invariant 1<=m<=512, m==code.len(), k<=m, pc@[0]==0, 2<=len<=4096, len==pc@[m as int],
            forall|j:int| 0<=j<m ==> (#[trigger] pc@[j+1] == pc@[j]+width(code@[j])
                && 2<=width(code@[j])<=10 && pc@[j+1]<=4096 && operands(code@[j])
                && (code@[j]==MachInst::Ud2 <==> j==m-1)),
            forall|j:int| 0<=j<k ==> (#[trigger] line(buf@,code@,pc@,j) && pc@[j+1]<=pc@[k as int]),
        decreases m-k,
    {
        let i=code[k];
        let p=pc[k]; let n=pc[k+1];
        let rel=match i {
            MachInst::Near(_,t) | MachInst::Short(_,t) => {
                if t>=m {return None;}
                let dst=pc[t];
                if dst>4096 {return None;}
                let short=matches!(i,MachInst::Short(_,_));
                if short && (dst+128<n || dst>n+127) {return None;}
                if dst>=n { (dst-n) as u32 }
                else if short { (256+dst-n) as u32 }
                else { (4294967296u64+dst as u64-n as u64) as u32 }
            }
            _ => 0u32,
        };
        let q=encode(i,rel);
        proof {width_constant(i,rel);}
        let ghost before=buf@;
        emit_one(&mut buf,p,&q);
        assert(line(buf@,code@,pc@,k as int));
        assert forall|j:int| 0<=j<k+1 implies
            (#[trigger] line(buf@,code@,pc@,j) && pc@[j+1]<=pc@[k+1]) by {
            if j<k { assert(line(before,code@,pc@,j)); keep(before,buf@,code@,pc@,j,p as int); }
        }
        k+=1;
    }
    let b=vstd::slice::slice_subrange(buf.as_slice(),0,len);
    proof {
        assert forall|j:int| 0<=j<m implies #[trigger] line(b@,code@,pc@,j) by {
            assert(b@.take(len as int) =~= buf@.take(len as int));
            assert(line(buf@,code@,pc@,j));
            keep(buf@,b@,code@,pc@,j,len as int);
        }
        lemma_admission(b@,code@,pc@);
    }
    let report=match validate_block_v2(b,512) {
        Ok(r)=>r,
        Err(_)=>{ assert(false); return None; }
    };
    assert(!report.uses_avx2);
    Some(Chunk{buf,pc,count:m,len,report})
}


pub proof fn lemma_image(c:Chunk,a:Seq<MachInst>)
    requires c.image(a),
    ensures accepted(c.bytes()), listing(c.bytes(),a,c.starts()),
{ }

// Reuse caller storage. Only the returned prefix is a listing.
pub fn assemble_into(code:&[MachInst],pc:&mut [usize;513],buf:&mut [u8;4096])
    -> (out:Option<(usize,BlockReport)>)
    ensures out.is_some() ==> ({
        let (len,rep)=out.unwrap();
        &&& 1<=code.len()<=512 && 2<=len<=4096
        &&& listing(final(buf)@.take(len as int),code@,final(pc)@)
        &&& accepted(final(buf)@.take(len as int))
        &&& !rep.uses_avx2
    }),
{
    pc[0]=0;
    let m=code.len();
    if m==0 || m>512 { return None; }
    let mut k=0usize;
    while k<m
        invariant 1<=m<=512, m==code.len(), k<=m, pc@[0]==0, pc@[k as int]<=4096,
            forall|j:int| 0<=j<k ==> (#[trigger] pc@[j+1] == pc@[j]+width(code@[j])
                && 2<=width(code@[j])<=10 && pc@[j+1]<=4096 && operands(code@[j])
                && (code@[j]==MachInst::Ud2 <==> j==m-1)),
        decreases m-k,
    {
        let i=code[k];
        if !well_formed(i) || matches!(i,MachInst::Ud2)!=(k==m-1) {return None;}
        let n=pc[k]+encode(i,0).n;
        if n>4096 {return None;}
        pc[k+1]=n;
        k+=1;
    }
    let len=pc[m];
    assert(pc@[(m-1)+1]==pc@[m-1]+width(code@[m-1]));
    if len<2 || len>4096 {return None;}
    k=0;
    while k<m
        invariant 1<=m<=512, m==code.len(), k<=m, pc@[0]==0, 2<=len<=4096, len==pc@[m as int],
            forall|j:int| 0<=j<m ==> (#[trigger] pc@[j+1] == pc@[j]+width(code@[j])
                && 2<=width(code@[j])<=10 && pc@[j+1]<=4096 && operands(code@[j])
                && (code@[j]==MachInst::Ud2 <==> j==m-1)),
            forall|j:int| 0<=j<k ==> (#[trigger] line(buf@,code@,pc@,j) && pc@[j+1]<=pc@[k as int]),
        decreases m-k,
    {
        let i=code[k];
        let p=pc[k]; let n=pc[k+1];
        let rel=match i {
            MachInst::Near(_,t) | MachInst::Short(_,t) => {
                if t>=m {return None;}
                let dst=pc[t];
                if dst>4096 {return None;}
                let short=matches!(i,MachInst::Short(_,_));
                if short && (dst+128<n || dst>n+127) {return None;}
                if dst>=n { (dst-n) as u32 }
                else if short { (256+dst-n) as u32 }
                else { (4294967296u64+dst as u64-n as u64) as u32 }
            }
            _ => 0u32,
        };
        let q=encode(i,rel);
        proof {width_constant(i,rel);}
        let ghost before=buf@;
        emit_one(buf,p,&q);
        assert(line(buf@,code@,pc@,k as int));
        assert forall|j:int| 0<=j<k+1 implies
            (#[trigger] line(buf@,code@,pc@,j) && pc@[j+1]<=pc@[k+1]) by {
            if j<k { assert(line(before,code@,pc@,j)); keep(before,buf@,code@,pc@,j,p as int); }
        }
        k+=1;
    }
    let b=vstd::slice::slice_subrange(buf.as_slice(),0,len);
    proof {
        assert forall|j:int| 0<=j<m implies #[trigger] line(b@,code@,pc@,j) by {
            assert(b@.take(len as int) =~= buf@.take(len as int));
            assert(line(buf@,code@,pc@,j));
            keep(buf@,b@,code@,pc@,j,len as int);
        }
        lemma_admission(b@,code@,pc@);
    }
    let report=match validate_block_v2(b,512) {
        Ok(r)=>r,
        Err(_)=>{ assert(false); return None; }
    };
    assert(!report.uses_avx2);
    assert(b@ =~= buf@.take(len as int));
    Some((len,report))
}

}
