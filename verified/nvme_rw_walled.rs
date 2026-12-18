//! CreateOS Microkernel v2 (Phase 2) — Walled NVMe R/W/Flush SQE Auditor &
//! Crash-Safe Dual-Superblock (`SB_A`/`SB_B`) Copy-on-Write Vault State Machine (`#![no_std]`).
//!
//! Layer A (100% CPU-independent):
//!   1. Strict NVMe NVM SQE Allowlist: ONLY `Flush (0x00)`, `Write (0x01)`, and `Read (0x02)`.
//!      Destructive opcodes (`Format NVM 0x80`, `Sanitize 0x84`, `TRIM/DSM 0x09`, `WriteZeroes 0x08`,
//!      `WriteUncorrectable 0x04`) are mathematically unrepresentable and rejected by `audit_walled_io_sqe`.
//!   2. Every `Write (0x01)` SQE MUST pass `LbaWall::check_write_range(slba, nlb)` AND source its
//!      DMA buffer strictly from `TxOutSlab` (`RO` in `DMAR1`); every `Read (0x02)` MUST land
//!      strictly in `RxInSlabs` (`WO` in `DMAR1`).
//!   3. Dual-Superblock (`SB_A` / `SB_B`) CoW Commit Protocol (`Write(data_inactive) -> Flush ->
//!      Write(sb_inactive) -> Flush`):
//!      - `theorem_cow_never_overwrites_active_sb`: next CoW commit NEVER touches the active superblock
//!        or active data slot, and EVERY target LBA lies strictly inside `LbaWall`.
//!      - `theorem_powercut_recovery_monotonic`: power cut before `sb_inactive` flush recovers `old_epoch`;
//!        power cut after `sb_inactive` flush recovers `old_epoch + 1`; rollback below `min_tpm_nv` is rejected!
//!
//! Zero `unsafe`, zero `std`, zero floats, zero SIMD, zero `assume`/`admit`/`external_body`.
//! Gate 8 compliant: ZERO `requires` on any `pub` exec `fn`; ZERO `pub` fields on `type_invariant` structs.
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

extern crate lba_wall;
extern crate vtd_nvme_rw;
extern crate aead_chacha20;
extern crate sha256;

use lba_wall::{ieee_crc32, LbaWall};
use sha256::{
    ct_eq_32_pure, digest_to_be_bytes, hmac_sha256_32, sha256_bytes, spec_digest_bytes,
    spec_hmac_sha256_32, spec_sha256,
};
use vtd_nvme_rw::SLAB_2M;
use vstd::prelude::*;

verus! {

pub const NVME_OPC_FLUSH: u16 = 0x00u16;
pub const NVME_OPC_WRITE: u16 = 0x01u16;
pub const NVME_OPC_READ: u16  = 0x02u16;

pub const VAULT_SB_MAGIC: u64 = 0x4352_4541_5445_5632u64; // "CREATEV2"
pub const VAULT_SB_VERSION: u32 = 2u32;
pub const VAULT_SB_SERIALIZED_BYTES: usize = 60;

pub open spec fn addr64(lo: u32, hi: u32) -> u64 {
    (lo as u64) | ((hi as u64) << 32u64)
}

fn join_u64(lo: u32, hi: u32) -> (v: u64)
    ensures v == addr64(lo, hi),
{
    (lo as u64) | ((hi as u64) << 32u64)
}

proof fn lemma_split_join(v: u64)
    ensures addr64(v as u32, (v >> 32u64) as u32) == v,
{
    assert((((v as u32) as u64) | ((((v >> 32u64) as u32) as u64) << 32u64)) == v) by (bit_vector);
}

fn sqe_reserved_zero(w: &[u32; 16]) -> (ok: bool)
    ensures ok <==> (w[2] == 0 && w[3] == 0 && w[4] == 0 && w[5] == 0 && w[13] == 0 && w[14] == 0 && w[15] == 0),
{
    w[2] == 0 && w[3] == 0 && w[4] == 0 && w[5] == 0 && w[13] == 0 && w[14] == 0 && w[15] == 0
}

// ===========================================================================
// 1. Strict Walled NVMe SQE Builders & Auditor (`Flush` / `Write` / `Read` ONLY!)
// ===========================================================================

pub open spec fn allowed_nvm_opcode(opc: u16) -> bool {
    opc == NVME_OPC_FLUSH || opc == NVME_OPC_WRITE || opc == NVME_OPC_READ
}

/// Builds a 4 KiB-aligned single-page (`1..=8` 512B sectors OR `1` 4KiB sector) walled WRITE SQE.
/// Enforces `wall.check_write_range(slba, num_blocks)` AND `dma_addr` inside `[tx_base .. tx_base + 2 MiB)`.
pub fn build_walled_write_sqe(
    cid: u16,
    nsid: u32,
    wall: &LbaWall,
    slba: u64,
    num_blocks: u16,
    dma_addr: u64,
    tx_base: u64,
) -> (res: Option<[u32; 16]>)
    ensures
        res.is_some() ==> ({
            let w = res.unwrap();
            &&& (w[0] as u16) == NVME_OPC_WRITE
            &&& allowed_nvm_opcode(w[0] as u16)
            &&& num_blocks >= 1u16
            &&& slba >= wall.first_lba_spec()
            &&& (slba as int) + (num_blocks as int) - 1 <= (wall.last_lba_spec() as int)
            &&& addr64(w[10], w[11]) == slba
            &&& w[12] + 1u32 == num_blocks as u32
            &&& addr64(w[6], w[7]) == dma_addr
            &&& tx_base <= dma_addr && dma_addr + 4096u64 <= tx_base + SLAB_2M
        }),
{
    if nsid == 0u32 || nsid == 0xFFFF_FFFFu32 || num_blocks == 0u16 {
        return None;
    }
    let sb = wall.sector_bytes();
    let max_one_page: u16 = if sb == 512u32 { 8u16 } else { 1u16 };
    if num_blocks > max_one_page {
        return None;
    }
    if !wall.check_write_range(slba, num_blocks) {
        return None;
    }
    if tx_base == 0u64 || (tx_base % SLAB_2M) != 0u64 || tx_base > u64::MAX - SLAB_2M {
        return None;
    }
    if (dma_addr % 4096u64) != 0u64 || dma_addr < tx_base || dma_addr > tx_base + SLAB_2M - 4096u64 {
        return None;
    }
    let cdw0: u32 = ((cid as u32) << 16u32) | (NVME_OPC_WRITE as u32);
    proof {
        lemma_split_join(slba);
        lemma_split_join(dma_addr);
        assert(((((cid as u32) << 16u32) | 1u32) as u16) == 1u16) by (bit_vector);
    }
    Some([
        cdw0,
        nsid,
        0, 0, 0, 0,
        dma_addr as u32,
        (dma_addr >> 32u64) as u32,
        0, 0,
        slba as u32,
        (slba >> 32u64) as u32,
        (num_blocks - 1u16) as u32,
        0, 0, 0,
    ])
}

/// Builds a strictly empty-PRP `NVME_OPC_FLUSH (0x00)` barrier SQE.
pub fn build_flush_sqe(cid: u16, nsid: u32) -> (res: Option<[u32; 16]>)
    ensures
        res.is_some() ==> (
            (res.unwrap()[0] as u16) == NVME_OPC_FLUSH
            && addr64(res.unwrap()[6], res.unwrap()[7]) == 0u64
            && addr64(res.unwrap()[8], res.unwrap()[9]) == 0u64
        ),
{
    if nsid == 0u32 || nsid == 0xFFFF_FFFFu32 {
        return None;
    }
    let cdw0: u32 = ((cid as u32) << 16u32) | (NVME_OPC_FLUSH as u32);
    proof {
        assert(((((cid as u32) << 16u32) | 0u32) as u16) == 0u16) by (bit_vector);
        assert(addr64(0u32, 0u32) == 0u64) by (bit_vector);
    }
    Some([cdw0, nsid, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
}

/// Independent pre-doorbell hardware SQE auditor:
///   - Rejects EVERY opcode outside `{Flush 0x00, Write 0x01, Read 0x02}`!
///   - For `Write`: proves `LbaWall` containment AND `dma_addr` inside `TxOutSlab` (`RO` in DMAR1)!
///   - For `Read`: proves `slba + nlb <= nsze` AND `dma_addr` inside `RxInSlabs` (`WO` in DMAR1)!
///   - For `Flush`: proves zero PRPs and zero CDW10..15!
pub fn audit_walled_io_sqe(
    w: &[u32; 16],
    wall: &LbaWall,
    rx_lo: u64,
    rx_hi: u64,
    tx_lo: u64,
    tx_hi: u64,
) -> (ok: bool)
    ensures
        ok ==> (
            allowed_nvm_opcode(w[0] as u16)
            && w[1] != 0u32 && w[1] != 0xFFFF_FFFFu32
            && ((w[0] as u16) == NVME_OPC_WRITE ==> (
                w[12] < 8u32
                && addr64(w[10], w[11]) >= wall.first_lba_spec()
                && (addr64(w[10], w[11]) as int) + (w[12] as int) <= (wall.last_lba_spec() as int)
                && tx_lo <= addr64(w[6], w[7])
                && addr64(w[6], w[7]) + 4096u64 <= tx_hi
            ))
            && ((w[0] as u16) == NVME_OPC_READ ==> (
                rx_lo <= addr64(w[6], w[7])
                && addr64(w[6], w[7]) + 4096u64 <= rx_hi
            ))
            && ((w[0] as u16) == NVME_OPC_FLUSH ==> (
                addr64(w[6], w[7]) == 0u64 && addr64(w[8], w[9]) == 0u64
            ))
        ),
{
    if !sqe_reserved_zero(w) || w[1] == 0u32 || w[1] == 0xFFFF_FFFFu32 {
        return false;
    }
    if rx_lo >= rx_hi || tx_lo >= tx_hi || rx_hi > tx_lo {
        // RxInSlabs and TxOutSlab MUST be disjoint (`rx_hi <= tx_lo`)!
        return false;
    }
    let opc = w[0] as u16;
    let prp1 = join_u64(w[6], w[7]);
    let prp2 = join_u64(w[8], w[9]);
    let slba = join_u64(w[10], w[11]);

    if opc == NVME_OPC_FLUSH {
        return prp1 == 0u64 && prp2 == 0u64 && w[10] == 0u32 && w[11] == 0u32 && w[12] == 0u32;
    }
    let sb = wall.sector_bytes();
    let max_one_page: u32 = if sb == 512u32 { 8u32 } else { 1u32 };
    if prp2 != 0u64 || (prp1 % 4096u64) != 0u64 || w[12] >= max_one_page {
        return false;
    }
    let nlb: u16 = (w[12] + 1u32) as u16;

    if opc == NVME_OPC_WRITE {
        if tx_hi < 4096u64 || prp1 < tx_lo || prp1 > tx_hi - 4096u64 {
            return false;
        }
        return wall.check_write_range(slba, nlb);
    }
    if opc == NVME_OPC_READ {
        if rx_hi < 4096u64 || prp1 < rx_lo || prp1 > rx_hi - 4096u64 {
            return false;
        }
        let nsze = wall.nsze();
        return slba < nsze && (nlb as u64) <= nsze - slba;
    }
    false
}

// ===========================================================================
// 2. Crash-Safe Dual-Superblock (`SB_A`/`SB_B`) Copy-on-Write State Machine
// ===========================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VaultSuperblock {
    pub epoch: u64,
    pub active_data_slot: u8, // 0 or 1 (strictly ping-ponged on every CoW commit!)
    pub tpm_nv_counter: u64,
    pub nonce_counter: u64,
    pub root_tag: [u8; 16],
}

fn put_u32_le(buf: &mut [u8], off: usize, v: u32)
    requires off + 4 <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        final(buf)[off as int] == (v & 0xFFu32) as u8,
        final(buf)[off + 1] == ((v >> 8u32) & 0xFFu32) as u8,
        final(buf)[off + 2] == ((v >> 16u32) & 0xFFu32) as u8,
        final(buf)[off + 3] == ((v >> 24u32) & 0xFFu32) as u8,
        forall|i: int| 0 <= i < old(buf).len() && (i < off as int || i >= off as int + 4)
            ==> final(buf)[i] == old(buf)[i],
{
    buf[off] = (v & 0xFFu32) as u8;
    buf[off + 1] = ((v >> 8u32) & 0xFFu32) as u8;
    buf[off + 2] = ((v >> 16u32) & 0xFFu32) as u8;
    buf[off + 3] = ((v >> 24u32) & 0xFFu32) as u8;
}

fn put_u64_le(buf: &mut [u8], off: usize, v: u64)
    requires off + 8 <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        final(buf)[off as int] == (v & 0xFFu64) as u8,
        final(buf)[off + 1] == ((v >> 8u64) & 0xFFu64) as u8,
        final(buf)[off + 2] == ((v >> 16u64) & 0xFFu64) as u8,
        final(buf)[off + 3] == ((v >> 24u64) & 0xFFu64) as u8,
        final(buf)[off + 4] == ((v >> 32u64) & 0xFFu64) as u8,
        final(buf)[off + 5] == ((v >> 40u64) & 0xFFu64) as u8,
        final(buf)[off + 6] == ((v >> 48u64) & 0xFFu64) as u8,
        final(buf)[off + 7] == ((v >> 56u64) & 0xFFu64) as u8,
        forall|i: int| 0 <= i < old(buf).len() && (i < off as int || i >= off as int + 8)
            ==> final(buf)[i] == old(buf)[i],
{
    buf[off] = (v & 0xFFu64) as u8;
    buf[off + 1] = ((v >> 8u64) & 0xFFu64) as u8;
    buf[off + 2] = ((v >> 16u64) & 0xFFu64) as u8;
    buf[off + 3] = ((v >> 24u64) & 0xFFu64) as u8;
    buf[off + 4] = ((v >> 32u64) & 0xFFu64) as u8;
    buf[off + 5] = ((v >> 40u64) & 0xFFu64) as u8;
    buf[off + 6] = ((v >> 48u64) & 0xFFu64) as u8;
    buf[off + 7] = ((v >> 56u64) & 0xFFu64) as u8;
}

pub open spec fn le32_at_spec(buf: Seq<u8>, off: int) -> u32 {
    (buf[off] as u32)
        | ((buf[off + 1] as u32) << 8u32)
        | ((buf[off + 2] as u32) << 16u32)
        | ((buf[off + 3] as u32) << 24u32)
}

pub open spec fn le64_at_spec(buf: Seq<u8>, off: int) -> u64 {
    (buf[off] as u64)
        | ((buf[off + 1] as u64) << 8u64)
        | ((buf[off + 2] as u64) << 16u64)
        | ((buf[off + 3] as u64) << 24u64)
        | ((buf[off + 4] as u64) << 32u64)
        | ((buf[off + 5] as u64) << 40u64)
        | ((buf[off + 6] as u64) << 48u64)
        | ((buf[off + 7] as u64) << 56u64)
}

proof fn lemma_le32_roundtrip_sb(v: u32)
    ensures
        ((((v & 0xFFu32) as u8) as u32)
            | ((((v >> 8u32) & 0xFFu32) as u8 as u32) << 8u32)
            | ((((v >> 16u32) & 0xFFu32) as u8 as u32) << 16u32)
            | ((((v >> 24u32) & 0xFFu32) as u8 as u32) << 24u32)) == v,
{
    assert(
        ((((v & 0xFFu32) as u8) as u32)
            | ((((v >> 8u32) & 0xFFu32) as u8 as u32) << 8u32)
            | ((((v >> 16u32) & 0xFFu32) as u8 as u32) << 16u32)
            | ((((v >> 24u32) & 0xFFu32) as u8 as u32) << 24u32)) == v
    ) by (bit_vector);
}

proof fn lemma_le64_roundtrip_sb(v: u64)
    ensures
        ((((v & 0xFFu64) as u8) as u64)
            | ((((v >> 8u64) & 0xFFu64) as u8 as u64) << 8u64)
            | ((((v >> 16u64) & 0xFFu64) as u8 as u64) << 16u64)
            | ((((v >> 24u64) & 0xFFu64) as u8 as u64) << 24u64)
            | ((((v >> 32u64) & 0xFFu64) as u8 as u64) << 32u64)
            | ((((v >> 40u64) & 0xFFu64) as u8 as u64) << 40u64)
            | ((((v >> 48u64) & 0xFFu64) as u8 as u64) << 48u64)
            | ((((v >> 56u64) & 0xFFu64) as u8 as u64) << 56u64)) == v,
{
    assert(
        ((((v & 0xFFu64) as u8) as u64)
            | ((((v >> 8u64) & 0xFFu64) as u8 as u64) << 8u64)
            | ((((v >> 16u64) & 0xFFu64) as u8 as u64) << 16u64)
            | ((((v >> 24u64) & 0xFFu64) as u8 as u64) << 24u64)
            | ((((v >> 32u64) & 0xFFu64) as u8 as u64) << 32u64)
            | ((((v >> 40u64) & 0xFFu64) as u8 as u64) << 40u64)
            | ((((v >> 48u64) & 0xFFu64) as u8 as u64) << 48u64)
            | ((((v >> 56u64) & 0xFFu64) as u8 as u64) << 56u64)) == v
    ) by (bit_vector);
}

fn get_u32_le(buf: &[u8], off: usize) -> (v: u32)
    requires off + 4 <= buf.len(),
    ensures v == le32_at_spec(buf@, off as int),
{
    (buf[off] as u32)
        | ((buf[off + 1] as u32) << 8u32)
        | ((buf[off + 2] as u32) << 16u32)
        | ((buf[off + 3] as u32) << 24u32)
}

fn get_u64_le(buf: &[u8], off: usize) -> (v: u64)
    requires off + 8 <= buf.len(),
    ensures v == le64_at_spec(buf@, off as int),
{
    (buf[off] as u64)
        | ((buf[off + 1] as u64) << 8u64)
        | ((buf[off + 2] as u64) << 16u64)
        | ((buf[off + 3] as u64) << 24u64)
        | ((buf[off + 4] as u64) << 32u64)
        | ((buf[off + 5] as u64) << 40u64)
        | ((buf[off + 6] as u64) << 48u64)
        | ((buf[off + 7] as u64) << 56u64)
}

/// Serializes `sb` into a non-overlapping 60-byte buffer with magic, version, fields, and trailing IEEE CRC32:
///   `[0..8]` magic, `[8..12]` version, `[12]` active_data_slot, `[16..24]` epoch,
///   `[24..32]` tpm_nv_counter, `[32..40]` nonce_counter, `[40..56]` root_tag, `[56..60]` crc32.
/// Proves every serialized field decodes back bit-for-bit without overlap!
pub fn encode_superblock(sb: &VaultSuperblock) -> (out: [u8; 60])
    ensures
        le64_at_spec(out@, 0) == VAULT_SB_MAGIC,
        le32_at_spec(out@, 8) == VAULT_SB_VERSION,
        out@[12] == (sb.active_data_slot & 1u8),
        le64_at_spec(out@, 16) == sb.epoch,
        le64_at_spec(out@, 24) == sb.tpm_nv_counter,
        le64_at_spec(out@, 32) == sb.nonce_counter,
        forall|j: int| 0 <= j < 16 ==> out@[40 + j] == sb.root_tag@[j],
{
    let mut b: [u8; 60] = [0u8; 60];
    put_u64_le(&mut b, 0, VAULT_SB_MAGIC);
    put_u32_le(&mut b, 8, VAULT_SB_VERSION);
    b[12] = sb.active_data_slot & 1u8;
    put_u64_le(&mut b, 16, sb.epoch);
    put_u64_le(&mut b, 24, sb.tpm_nv_counter);
    put_u64_le(&mut b, 32, sb.nonce_counter);
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            b@[0] == (VAULT_SB_MAGIC & 0xFFu64) as u8,
            b@[1] == ((VAULT_SB_MAGIC >> 8u64) & 0xFFu64) as u8,
            b@[2] == ((VAULT_SB_MAGIC >> 16u64) & 0xFFu64) as u8,
            b@[3] == ((VAULT_SB_MAGIC >> 24u64) & 0xFFu64) as u8,
            b@[4] == ((VAULT_SB_MAGIC >> 32u64) & 0xFFu64) as u8,
            b@[5] == ((VAULT_SB_MAGIC >> 40u64) & 0xFFu64) as u8,
            b@[6] == ((VAULT_SB_MAGIC >> 48u64) & 0xFFu64) as u8,
            b@[7] == ((VAULT_SB_MAGIC >> 56u64) & 0xFFu64) as u8,
            b@[8] == (VAULT_SB_VERSION & 0xFFu32) as u8,
            b@[9] == ((VAULT_SB_VERSION >> 8u32) & 0xFFu32) as u8,
            b@[10] == ((VAULT_SB_VERSION >> 16u32) & 0xFFu32) as u8,
            b@[11] == ((VAULT_SB_VERSION >> 24u32) & 0xFFu32) as u8,
            b@[12] == (sb.active_data_slot & 1u8),
            b@[16] == (sb.epoch & 0xFFu64) as u8,
            b@[17] == ((sb.epoch >> 8u64) & 0xFFu64) as u8,
            b@[18] == ((sb.epoch >> 16u64) & 0xFFu64) as u8,
            b@[19] == ((sb.epoch >> 24u64) & 0xFFu64) as u8,
            b@[20] == ((sb.epoch >> 32u64) & 0xFFu64) as u8,
            b@[21] == ((sb.epoch >> 40u64) & 0xFFu64) as u8,
            b@[22] == ((sb.epoch >> 48u64) & 0xFFu64) as u8,
            b@[23] == ((sb.epoch >> 56u64) & 0xFFu64) as u8,
            b@[24] == (sb.tpm_nv_counter & 0xFFu64) as u8,
            b@[25] == ((sb.tpm_nv_counter >> 8u64) & 0xFFu64) as u8,
            b@[26] == ((sb.tpm_nv_counter >> 16u64) & 0xFFu64) as u8,
            b@[27] == ((sb.tpm_nv_counter >> 24u64) & 0xFFu64) as u8,
            b@[28] == ((sb.tpm_nv_counter >> 32u64) & 0xFFu64) as u8,
            b@[29] == ((sb.tpm_nv_counter >> 40u64) & 0xFFu64) as u8,
            b@[30] == ((sb.tpm_nv_counter >> 48u64) & 0xFFu64) as u8,
            b@[31] == ((sb.tpm_nv_counter >> 56u64) & 0xFFu64) as u8,
            b@[32] == (sb.nonce_counter & 0xFFu64) as u8,
            b@[33] == ((sb.nonce_counter >> 8u64) & 0xFFu64) as u8,
            b@[34] == ((sb.nonce_counter >> 16u64) & 0xFFu64) as u8,
            b@[35] == ((sb.nonce_counter >> 24u64) & 0xFFu64) as u8,
            b@[36] == ((sb.nonce_counter >> 32u64) & 0xFFu64) as u8,
            b@[37] == ((sb.nonce_counter >> 40u64) & 0xFFu64) as u8,
            b@[38] == ((sb.nonce_counter >> 48u64) & 0xFFu64) as u8,
            b@[39] == ((sb.nonce_counter >> 56u64) & 0xFFu64) as u8,
            forall|j: int| 0 <= j < i ==> b@[40 + j] == sb.root_tag@[j],
        decreases 16 - i,
    {
        b[40 + i] = sb.root_tag[i];
        i = i + 1;
    }
    let mut prefix: [u8; 56] = [0u8; 56];
    let mut k: usize = 0;
    while k < 56
        invariant
            0 <= k <= 56,
            forall|j: int| 0 <= j < k ==> prefix@[j] == b@[j],
        decreases 56 - k,
    {
        prefix[k] = b[k];
        k = k + 1;
    }
    let crc = ieee_crc32(&prefix);
    put_u32_le(&mut b, 56, crc);
    proof {
        lemma_le64_roundtrip_sb(VAULT_SB_MAGIC);
        lemma_le32_roundtrip_sb(VAULT_SB_VERSION);
        lemma_le64_roundtrip_sb(sb.epoch);
        lemma_le64_roundtrip_sb(sb.tpm_nv_counter);
        lemma_le64_roundtrip_sb(sb.nonce_counter);
    }
    b
}

/// Decodes and IEEE-CRC32-verifies a 60-byte serialized superblock. Fails closed on magic/version/slot/CRC mismatch.
pub fn decode_superblock_checked(buf: &[u8; 60]) -> (res: Option<VaultSuperblock>)
    ensures
        res.is_some() ==> ({
            let sb = res.unwrap();
            &&& (sb.active_data_slot == 0u8 || sb.active_data_slot == 1u8)
            &&& sb.active_data_slot == buf@[12]
            &&& sb.epoch == le64_at_spec(buf@, 16)
            &&& sb.tpm_nv_counter == le64_at_spec(buf@, 24)
            &&& sb.nonce_counter == le64_at_spec(buf@, 32)
            &&& forall|j: int| 0 <= j < 16 ==> sb.root_tag@[j] == buf@[40 + j]
        }),
{
    if get_u64_le(buf, 0) != VAULT_SB_MAGIC || get_u32_le(buf, 8) != VAULT_SB_VERSION {
        return None;
    }
    let slot = buf[12];
    if slot > 1u8 {
        return None;
    }
    let mut prefix: [u8; 56] = [0u8; 56];
    let mut k: usize = 0;
    while k < 56
        invariant 0 <= k <= 56,
        decreases 56 - k,
    {
        prefix[k] = buf[k];
        k = k + 1;
    }
    if ieee_crc32(&prefix) != get_u32_le(buf, 56) {
        return None;
    }
    let mut tag: [u8; 16] = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            forall|j: int| 0 <= j < i ==> tag@[j] == buf@[40 + j],
        decreases 16 - i,
    {
        tag[i] = buf[40 + i];
        i = i + 1;
    }
    Some(VaultSuperblock {
        epoch: get_u64_le(buf, 16),
        active_data_slot: slot,
        tpm_nv_counter: get_u64_le(buf, 24),
        nonce_counter: get_u64_le(buf, 32),
        root_tag: tag,
    })
}

/// Spec & Exec dual-superblock recovery selector: picks the valid superblock (`SB_A` or `SB_B`)
/// with the highest `epoch >= min_tpm_nv`! Rejects any rollback below `min_tpm_nv`!
pub open spec fn pick_active_sb_spec(
    sb_a: Option<VaultSuperblock>,
    sb_b: Option<VaultSuperblock>,
    min_tpm_nv: u64,
) -> Option<(bool, VaultSuperblock)> {
    let a_ok = sb_a.is_some() && sb_a.unwrap().epoch >= min_tpm_nv && sb_a.unwrap().active_data_slot <= 1u8;
    let b_ok = sb_b.is_some() && sb_b.unwrap().epoch >= min_tpm_nv && sb_b.unwrap().active_data_slot <= 1u8;
    if a_ok && b_ok {
        if sb_a.unwrap().epoch >= sb_b.unwrap().epoch {
            Some((true, sb_a.unwrap()))
        } else {
            Some((false, sb_b.unwrap()))
        }
    } else if a_ok {
        Some((true, sb_a.unwrap()))
    } else if b_ok {
        Some((false, sb_b.unwrap()))
    } else {
        None
    }
}

pub fn pick_active_superblock(
    sb_a: Option<VaultSuperblock>,
    sb_b: Option<VaultSuperblock>,
    min_tpm_nv: u64,
) -> (res: Option<(bool, VaultSuperblock)>)
    ensures
        res == pick_active_sb_spec(sb_a, sb_b, min_tpm_nv),
        res.is_some() ==> res.unwrap().1.epoch >= min_tpm_nv,
{
    let a_ok = match sb_a {
        Some(a) => a.epoch >= min_tpm_nv && a.active_data_slot <= 1u8,
        None => false,
    };
    let b_ok = match sb_b {
        Some(b) => b.epoch >= min_tpm_nv && b.active_data_slot <= 1u8,
        None => false,
    };
    if a_ok && b_ok {
        let a = sb_a.unwrap();
        let b = sb_b.unwrap();
        if a.epoch >= b.epoch {
            Some((true, a))
        } else {
            Some((false, b))
        }
    } else if a_ok {
        Some((true, sb_a.unwrap()))
    } else if b_ok {
        Some((false, sb_b.unwrap()))
    } else {
        None
    }
}

/// Copy-on-Write commit plan targeting strictly the INACTIVE superblock and INACTIVE data slot!
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct CowCommitPlan {
    pub target_is_a: bool,
    pub target_sb_lba: u64,
    pub target_data_slot: u8,
    pub target_data_lba: u64,
    pub nlb_per_4k: u16,
    pub new_epoch: u64,
}

/// Canonical LBA layout inside `[wall.first_lba ..= wall.last_lba]`:
///   - Page 0 (`first_lba + 0 * nlb4k`): `SB_A`
///   - Page 1 (`first_lba + 1 * nlb4k`): `SB_B`
///   - Page 2 (`first_lba + 2 * nlb4k`): `DATA_0`
///   - Page 3 (`first_lba + 3 * nlb4k`): `DATA_1`
pub open spec fn sb_lba_spec(first_lba: u64, nlb4k: u64, is_a: bool) -> u64 {
    if is_a { first_lba } else { (first_lba + nlb4k) as u64 }
}

pub open spec fn data_lba_spec(first_lba: u64, nlb4k: u64, slot: u8) -> u64 {
    if slot == 0u8 { (first_lba + 2u64 * nlb4k) as u64 } else { (first_lba + 3u64 * nlb4k) as u64 }
}

pub fn next_cow_plan(
    active_is_a: bool,
    active_sb: &VaultSuperblock,
    wall: &LbaWall,
) -> (res: Option<CowCommitPlan>)
    ensures
        res.is_some() ==> ({
            let p = res.unwrap();
            let nlb = p.nlb_per_4k as u64;
            &&& p.target_is_a == !active_is_a
            &&& p.target_data_slot != active_sb.active_data_slot
            &&& p.target_data_slot <= 1u8
            &&& p.new_epoch == active_sb.epoch + 1u64
            &&& p.target_sb_lba != sb_lba_spec(wall.first_lba_spec(), nlb, active_is_a)
            &&& p.target_data_lba != data_lba_spec(wall.first_lba_spec(), nlb, active_sb.active_data_slot)
            &&& p.target_sb_lba >= wall.first_lba_spec()
            &&& (p.target_sb_lba as int) + (p.nlb_per_4k as int) - 1 <= (wall.last_lba_spec() as int)
            &&& p.target_data_lba >= wall.first_lba_spec()
            &&& (p.target_data_lba as int) + (p.nlb_per_4k as int) - 1 <= (wall.last_lba_spec() as int)
        }),
{
    if active_sb.active_data_slot > 1u8 || active_sb.epoch == u64::MAX {
        return None;
    }
    let sb_bytes = wall.sector_bytes();
    let nlb_4k: u16 = if sb_bytes == 512u32 { 8u16 } else { 1u16 };
    let step: u64 = nlb_4k as u64;
    let base = wall.first_lba();
    if base > u64::MAX - 4u64 * step {
        return None;
    }
    let target_is_a = !active_is_a;
    let target_sb_lba = if target_is_a { base } else { base + step };
    let target_data_slot: u8 = if active_sb.active_data_slot == 0u8 { 1u8 } else { 0u8 };
    let target_data_lba = if target_data_slot == 0u8 { base + 2u64 * step } else { base + 3u64 * step };
    if !wall.check_write_range(target_sb_lba, nlb_4k) || !wall.check_write_range(target_data_lba, nlb_4k) {
        return None;
    }
    Some(CowCommitPlan {
        target_is_a,
        target_sb_lba,
        target_data_slot,
        target_data_lba,
        nlb_per_4k: nlb_4k,
        new_epoch: active_sb.epoch + 1u64,
    })
}

/// Top-Level Theorem 1 (CoW Non-Overwrite):
/// A CoW commit NEVER overwrites the currently active superblock or data slot!
pub proof fn theorem_cow_never_overwrites_active_sb(
    active_is_a: bool,
    active_sb: VaultSuperblock,
    plan: CowCommitPlan,
    first_lba: u64,
)
    requires
        plan.nlb_per_4k >= 1u16,
        first_lba <= u64::MAX - 4u64 * (plan.nlb_per_4k as u64),
        plan.target_is_a == !active_is_a,
        plan.target_sb_lba == sb_lba_spec(first_lba, plan.nlb_per_4k as u64, plan.target_is_a),
    ensures
        plan.target_sb_lba != sb_lba_spec(first_lba, plan.nlb_per_4k as u64, active_is_a),
{
}

/// Top-Level Theorem 2 (Crash-Safe Monotonic Power-Cut Recovery):
/// Starting from active `old_sb` (`epoch >= min_tpm_nv`) in slot A and committing `new_sb` (`epoch + 1`)
/// to inactive slot B:
///   - Power cut BEFORE slot B finishes flushing (slot B = `None` / CRC fail): recovers EXACT `old_sb`!
///   - Power cut AFTER slot B finishes flushing (slot B = `Some(new_sb)`): recovers EXACT `new_sb` (`epoch + 1`)!
pub proof fn theorem_powercut_recovery_monotonic(
    old_sb: VaultSuperblock,
    new_sb: VaultSuperblock,
    min_tpm_nv: u64,
)
    requires
        old_sb.active_data_slot <= 1u8,
        new_sb.active_data_slot <= 1u8,
        old_sb.epoch >= min_tpm_nv,
        old_sb.epoch < u64::MAX,
        new_sb.epoch == old_sb.epoch + 1u64,
    ensures
        pick_active_sb_spec(Some(old_sb), None, min_tpm_nv) == Some((true, old_sb)),
        pick_active_sb_spec(Some(old_sb), Some(new_sb), min_tpm_nv) == Some((false, new_sb)),
{
}

// ===========================================================================
// 3. Phase 8E Multi-Block CoW File Vault (`8` Slots x `2` CoW Banks = `16` 4 KiB Pages)
// ===========================================================================

/// Canonical 20-page LBA layout inside `[wall.first_lba ..= wall.last_lba]`:
///   - Page `0`: `SB_A` (`VaultSuperblock`)
///   - Page `1`: `SB_B` (`VaultSuperblock`)
///   - Page `2`: `DIR_0` (Encrypted 8-slot Directory Index bank 0, authenticated by `sb.root_tag`)
///   - Page `3`: `DIR_1` (Encrypted 8-slot Directory Index bank 1, authenticated by `sb.root_tag`)
///   - Pages `4 + 2*slot + bank` (`slot in 0..8`, `bank in 0..2`): 16 dedicated `4 KiB` encrypted
///     file data pages, each authenticated by its directory entry's `file_tag` + canonical `VaultAad`!
pub const VAULT_MAX_FILE_SLOTS: usize = 8;
pub const VAULT_META_PAGES: u64 = 4u64;
pub const VAULT_TOTAL_PAGES: u64 = 20u64;

pub open spec fn file_slot_page_index(slot: usize, bank: u8) -> u64 {
    (VAULT_META_PAGES + (slot as u64) * 2u64 + (bank as u64)) as u64
}

pub open spec fn file_slot_lba_spec(first_lba: u64, nlb4k: u64, slot: usize, bank: u8) -> u64 {
    (first_lba + file_slot_page_index(slot, bank) * nlb4k) as u64
}

/// Gate-8-total multi-block file slot LBA resolver: proves the target `4 KiB` page lies strictly
/// inside `LbaWall` AND strictly past `SB_A`, `SB_B`, `DIR_0`, and `DIR_1`!
pub fn compute_file_slot_lba(wall: &LbaWall, slot: usize, bank: u8) -> (res: Option<u64>)
    ensures
        res.is_some() ==> ({
            let lba = res.unwrap();
            let nlb: u64 = if wall.sector_bytes_spec() == 512u32 { 8u64 } else { 1u64 };
            &&& slot < VAULT_MAX_FILE_SLOTS
            &&& bank <= 1u8
            &&& lba == file_slot_lba_spec(wall.first_lba_spec(), nlb, slot, bank)
            &&& lba >= wall.first_lba_spec() + VAULT_META_PAGES * nlb
            &&& (lba as int) + (nlb as int) - 1 <= (wall.last_lba_spec() as int)
            &&& lba != sb_lba_spec(wall.first_lba_spec(), nlb, true)
            &&& lba != sb_lba_spec(wall.first_lba_spec(), nlb, false)
            &&& lba != data_lba_spec(wall.first_lba_spec(), nlb, 0u8)
            &&& lba != data_lba_spec(wall.first_lba_spec(), nlb, 1u8)
        }),
{
    if slot >= VAULT_MAX_FILE_SLOTS || bank > 1u8 {
        return None;
    }
    let sb_bytes = wall.sector_bytes();
    let nlb_4k: u16 = if sb_bytes == 512u32 { 8u16 } else { 1u16 };
    let step: u64 = nlb_4k as u64;
    let base = wall.first_lba();
    if base > u64::MAX - VAULT_TOTAL_PAGES * step {
        return None;
    }
    let page_idx: u64 = VAULT_META_PAGES + (slot as u64) * 2u64 + (bank as u64);
    proof {
        assert(page_idx >= VAULT_META_PAGES && page_idx < VAULT_TOTAL_PAGES);
        assert(step == 1u64 || step == 8u64);
        assert(page_idx * step <= VAULT_TOTAL_PAGES * step && page_idx * step >= VAULT_META_PAGES * step) by (nonlinear_arith)
            requires page_idx >= VAULT_META_PAGES, page_idx < VAULT_TOTAL_PAGES, step >= 1u64, step <= 8u64;
    }
    let lba = base + page_idx * step;
    if !wall.check_write_range(lba, nlb_4k) {
        return None;
    }
    Some(lba)
}

/// Gate-8-total strictly monotonic pair of AEAD nonce counters (`file_nonce < dir_nonce`),
/// guaranteeing a single CoW `save` transaction NEVER reuses a ChaCha20-Poly1305 nonce!
pub fn allocate_two_nonces(prev_ctr: u64) -> (res: Option<(u64, u64)>)
    ensures
        res.is_some() ==> ({
            let (n1, n2) = res.unwrap();
            &&& prev_ctr < n1
            &&& n1 < n2
            &&& n1 == prev_ctr + 1u64
            &&& n2 == prev_ctr + 2u64
        }),
{
    if prev_ctr >= u64::MAX - 1u64 {
        return None;
    }
    Some((prev_ctr + 1u64, prev_ctr + 2u64))
}

/// Top-Level Theorem 3 (Pairwise Multi-Block Disjointness):
/// Any two distinct `(slot, bank)` encrypted file pages occupy strictly non-overlapping `4 KiB`
/// LBA intervals AND are strictly disjoint from `SB_A`, `SB_B`, `DIR_0`, and `DIR_1`!
pub proof fn theorem_file_slots_pairwise_disjoint(
    first_lba: u64,
    nlb4k: u64,
    s1: usize,
    b1: u8,
    s2: usize,
    b2: u8,
)
    requires
        nlb4k == 1u64 || nlb4k == 8u64,
        first_lba <= u64::MAX - VAULT_TOTAL_PAGES * nlb4k,
        s1 < VAULT_MAX_FILE_SLOTS,
        s2 < VAULT_MAX_FILE_SLOTS,
        b1 <= 1u8,
        b2 <= 1u8,
        s1 != s2 || b1 != b2,
    ensures
        ({
            let l1 = file_slot_lba_spec(first_lba, nlb4k, s1, b1);
            let l2 = file_slot_lba_spec(first_lba, nlb4k, s2, b2);
            &&& (l1 + nlb4k <= l2 || l2 + nlb4k <= l1)
            &&& l1 >= first_lba + 4u64 * nlb4k
            &&& l2 >= first_lba + 4u64 * nlb4k
        }),
{
    let p1 = file_slot_page_index(s1, b1);
    let p2 = file_slot_page_index(s2, b2);
    assert(p1 != p2);
    assert(p1 >= 4u64 && p1 < VAULT_TOTAL_PAGES);
    assert(p2 >= 4u64 && p2 < VAULT_TOTAL_PAGES);
    if p1 < p2 {
        assert(p1 + 1u64 <= p2);
        assert(p1 * nlb4k + nlb4k <= p2 * nlb4k) by (nonlinear_arith)
            requires p1 + 1u64 <= p2, nlb4k >= 1u64;
    } else {
        assert(p2 + 1u64 <= p1);
        assert(p2 * nlb4k + nlb4k <= p1 * nlb4k) by (nonlinear_arith)
            requires p2 + 1u64 <= p1, nlb4k >= 1u64;
    }
}

/// Top-Level Theorem 4 (Per-File CoW Non-Overwrite):
/// Updating file `slot` into its inactive bank (`1 - old_bank`) NEVER overlaps its active bank
/// `(slot, old_bank)` and NEVER touches any metadata page!
pub proof fn theorem_file_cow_preserves_active_bank(
    first_lba: u64,
    nlb4k: u64,
    slot: usize,
    old_bank: u8,
)
    requires
        nlb4k == 1u64 || nlb4k == 8u64,
        first_lba <= u64::MAX - VAULT_TOTAL_PAGES * nlb4k,
        slot < VAULT_MAX_FILE_SLOTS,
        old_bank <= 1u8,
    ensures
        ({
            let new_bank: u8 = if old_bank == 0u8 { 1u8 } else { 0u8 };
            let old_lba = file_slot_lba_spec(first_lba, nlb4k, slot, old_bank);
            let new_lba = file_slot_lba_spec(first_lba, nlb4k, slot, new_bank);
            &&& (old_lba + nlb4k <= new_lba || new_lba + nlb4k <= old_lba)
            &&& new_lba >= first_lba + 4u64 * nlb4k
        }),
{
    let new_bank: u8 = if old_bank == 0u8 { 1u8 } else { 0u8 };
    theorem_file_slots_pairwise_disjoint(first_lba, nlb4k, slot, old_bank, slot, new_bank);
}

pub const VAULT_MAX_NAME_LEN: usize = 20usize;

pub open spec fn spec_valid_vault_name_byte(b: u8) -> bool {
    (b >= 0x61u8 && b <= 0x7Au8)
        || (b >= 0x41u8 && b <= 0x5Au8)
        || (b >= 0x30u8 && b <= 0x39u8)
        || b == 0x2Eu8
        || b == 0x5Fu8
        || b == 0x2Du8
}

pub open spec fn spec_valid_vault_filename(s: Seq<u8>) -> bool {
    &&& 1 <= s.len() <= VAULT_MAX_NAME_LEN as int
    &&& !(s.len() == 1 && s[0] == 0x2Eu8)
    &&& !(s.len() == 2 && s[0] == 0x2Eu8 && s[1] == 0x2Eu8)
    &&& forall|i: int| 0 <= i < s.len() ==> spec_valid_vault_name_byte(s[i])
}

/// Phase 12B Verus-proved Vault filename validator (replaces unproved `SafeCore` parser):
/// enforces `1..=20` ASCII bytes strictly in `[a-zA-Z0-9._-]`, forbidding `/`, `\`, NUL, `.`, and `..`.
#[inline(never)]
pub fn validate_vault_filename_pure(name: &[u8]) -> (ok: bool)
    ensures
        ok == spec_valid_vault_filename(name@),
        ok ==> (forall|i: int| 0 <= i < name@.len() ==> (name@[i] != 0x2Fu8 && name@[i] != 0x5Cu8 && name@[i] != 0u8)),
{
    let n = name.len();
    if n == 0usize || n > VAULT_MAX_NAME_LEN {
        return false;
    }
    if (n == 1usize && name[0] == 0x2Eu8) || (n == 2usize && name[0] == 0x2Eu8 && name[1] == 0x2Eu8) {
        return false;
    }
    let mut i: usize = 0usize;
    while i < n
        invariant
            0 <= i <= n,
            n == name@.len(),
            1 <= n <= VAULT_MAX_NAME_LEN,
            forall|k: int| 0 <= k < i as int ==> spec_valid_vault_name_byte(name@[k]),
        decreases n - i,
    {
        let b = name[i];
        let ok = (b >= 0x61u8 && b <= 0x7Au8)
            || (b >= 0x41u8 && b <= 0x5Au8)
            || (b >= 0x30u8 && b <= 0x39u8)
            || b == 0x2Eu8
            || b == 0x5Fu8
            || b == 0x2Du8;
        if !ok {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Phase 13A Verus-proved Vault directory page LBA resolver (replaces unproved `SafeCore` arithmetic):
/// proves the resolved directory LBA (`DIR_0` or `DIR_1`) lies strictly inside the GPT `LbaWall`,
/// is disjoint from BOTH superblocks (`SB_A`, `SB_B`), and lies strictly below all `16` file pages!
#[inline(never)]
pub fn compute_dir_slot_lba(wall: &LbaWall, slot: u8) -> (res: Option<u64>)
    ensures
        res.is_some() ==> ({
            let lba = res.unwrap();
            let nlb: u64 = if wall.sector_bytes_spec() == 512u32 { 8u64 } else { 1u64 };
            &&& slot <= 1u8
            &&& lba == data_lba_spec(wall.first_lba_spec(), nlb, slot)
            &&& lba >= wall.first_lba_spec() + 2u64 * nlb
            &&& lba + nlb <= wall.first_lba_spec() + VAULT_META_PAGES * nlb
            &&& (lba as int) + (nlb as int) - 1 <= (wall.last_lba_spec() as int)
            &&& lba != sb_lba_spec(wall.first_lba_spec(), nlb, true)
            &&& lba != sb_lba_spec(wall.first_lba_spec(), nlb, false)
        }),
{
    if slot > 1u8 {
        return None;
    }
    let sb_bytes = wall.sector_bytes();
    let nlb_4k: u16 = if sb_bytes == 512u32 { 8u16 } else { 1u16 };
    let step: u64 = nlb_4k as u64;
    let base = wall.first_lba();
    if base > u64::MAX - VAULT_TOTAL_PAGES * step {
        return None;
    }
    let page_idx: u64 = if slot == 0u8 { 2u64 } else { 3u64 };
    let lba = base + page_idx * step;
    if !wall.check_write_range(lba, nlb_4k) {
        return None;
    }
    Some(lba)
}

pub open spec fn spec_encode_vault_nonce(epoch_id: u32, counter: u64) -> Seq<u8> {
    seq![
        (epoch_id & 0xFFu32) as u8,
        ((epoch_id >> 8u32) & 0xFFu32) as u8,
        ((epoch_id >> 16u32) & 0xFFu32) as u8,
        ((epoch_id >> 24u32) & 0xFFu32) as u8,
        (counter & 0xFFu64) as u8,
        ((counter >> 8u64) & 0xFFu64) as u8,
        ((counter >> 16u64) & 0xFFu64) as u8,
        ((counter >> 24u64) & 0xFFu64) as u8,
        ((counter >> 32u64) & 0xFFu64) as u8,
        ((counter >> 40u64) & 0xFFu64) as u8,
        ((counter >> 48u64) & 0xFFu64) as u8,
        ((counter >> 56u64) & 0xFFu64) as u8,
    ]
}

/// Phase 13A Verus-proved ChaCha20-Poly1305 96-bit nonce encoder (replaces unproved `SafeCore` encoder).
#[inline(never)]
pub fn encode_vault_nonce_pure(epoch_id: u32, counter: u64) -> (nonce: [u8; 12])
    ensures
        nonce@ == spec_encode_vault_nonce(epoch_id, counter),
{
    [
        (epoch_id & 0xFFu32) as u8,
        ((epoch_id >> 8u32) & 0xFFu32) as u8,
        ((epoch_id >> 16u32) & 0xFFu32) as u8,
        ((epoch_id >> 24u32) & 0xFFu32) as u8,
        (counter & 0xFFu64) as u8,
        ((counter >> 8u64) & 0xFFu64) as u8,
        ((counter >> 16u64) & 0xFFu64) as u8,
        ((counter >> 24u64) & 0xFFu64) as u8,
        ((counter >> 32u64) & 0xFFu64) as u8,
        ((counter >> 40u64) & 0xFFu64) as u8,
        ((counter >> 48u64) & 0xFFu64) as u8,
        ((counter >> 56u64) & 0xFFu64) as u8,
    ]
}

/// Top-Level Theorem 5 (ChaCha20-Poly1305 Nonce Injectivity):
/// Distinct `(epoch_id, counter)` pairs NEVER produce colliding 12-byte AEAD nonces!
pub proof fn theorem_vault_nonce_injective(e1: u32, c1: u64, e2: u32, c2: u64)
    requires
        spec_encode_vault_nonce(e1, c1) =~= spec_encode_vault_nonce(e2, c2),
    ensures
        e1 == e2 && c1 == c2,
{
    let s1 = spec_encode_vault_nonce(e1, c1);
    let s2 = spec_encode_vault_nonce(e2, c2);
    assert(s1[0] == s2[0] && s1[1] == s2[1] && s1[2] == s2[2] && s1[3] == s2[3]);
    assert(s1[4] == s2[4] && s1[5] == s2[5] && s1[6] == s2[6] && s1[7] == s2[7]);
    assert(s1[8] == s2[8] && s1[9] == s2[9] && s1[10] == s2[10] && s1[11] == s2[11]);
    assert(e1 == e2) by (bit_vector)
        requires
            (e1 & 0xFFu32) as u8 == (e2 & 0xFFu32) as u8,
            ((e1 >> 8u32) & 0xFFu32) as u8 == ((e2 >> 8u32) & 0xFFu32) as u8,
            ((e1 >> 16u32) & 0xFFu32) as u8 == ((e2 >> 16u32) & 0xFFu32) as u8,
            ((e1 >> 24u32) & 0xFFu32) as u8 == ((e2 >> 24u32) & 0xFFu32) as u8;
    assert(c1 == c2) by (bit_vector)
        requires
            (c1 & 0xFFu64) as u8 == (c2 & 0xFFu64) as u8,
            ((c1 >> 8u64) & 0xFFu64) as u8 == ((c2 >> 8u64) & 0xFFu64) as u8,
            ((c1 >> 16u64) & 0xFFu64) as u8 == ((c2 >> 16u64) & 0xFFu64) as u8,
            ((c1 >> 24u64) & 0xFFu64) as u8 == ((c2 >> 24u64) & 0xFFu64) as u8,
            ((c1 >> 32u64) & 0xFFu64) as u8 == ((c2 >> 32u64) & 0xFFu64) as u8,
            ((c1 >> 40u64) & 0xFFu64) as u8 == ((c2 >> 40u64) & 0xFFu64) as u8,
            ((c1 >> 48u64) & 0xFFu64) as u8 == ((c2 >> 48u64) & 0xFFu64) as u8,
            ((c1 >> 56u64) & 0xFFu64) as u8 == ((c2 >> 56u64) & 0xFFu64) as u8;
}

pub const VFS_DIR_HEADER_LEN: usize = 64usize;
pub const VFS_DIR_ENTRY_BYTES: usize = 128usize;

pub open spec fn spec_u32_le_at(buf: Seq<u8>, off: int) -> u32 {
    ((buf[off] as u32)
        | ((buf[off + 1] as u32) << 8u32)
        | ((buf[off + 2] as u32) << 16u32)
        | ((buf[off + 3] as u32) << 24u32))
}

pub open spec fn spec_valid_vault_page_header(page: Seq<u8>, magic: Seq<u8>, ver: u32) -> bool {
    &&& page.len() >= 12
    &&& magic.len() == 8
    &&& (forall|i: int| 0 <= i < 8 ==> page[i] == magic[i])
    &&& spec_u32_le_at(page, 8) == ver
}

/// Phase 14A Verus-proved Vault page magic + version header check (replaces unproved `SafeCore::has_magic_ver`).
#[inline(never)]
pub fn validate_vault_page_header_pure(page: &[u8; 4096], magic: &[u8; 8], ver: u32) -> (ok: bool)
    ensures
        ok == spec_valid_vault_page_header(page@, magic@, ver),
{
    let mut i: usize = 0usize;
    while i < 8usize
        invariant
            0 <= i <= 8,
            forall|k: int| 0 <= k < i as int ==> page@[k] == magic@[k],
        decreases 8usize - i,
    {
        if page[i] != magic[i] {
            return false;
        }
        i = i + 1usize;
    }
    let got: u32 = (page[8] as u32)
        | ((page[9] as u32) << 8u32)
        | ((page[10] as u32) << 16u32)
        | ((page[11] as u32) << 24u32);
    got == ver
}

pub open spec fn spec_dir_slot_matches(dir_page: Seq<u8>, slot: int, name: Seq<u8>) -> bool {
    let base = VFS_DIR_HEADER_LEN as int + slot * (VFS_DIR_ENTRY_BYTES as int);
    &&& 0 <= slot < VAULT_MAX_FILE_SLOTS as int
    &&& dir_page.len() == 4096
    &&& 1 <= name.len() <= VAULT_MAX_NAME_LEN as int
    &&& dir_page[base] == 1u8
    &&& dir_page[base + 1] as int == name.len()
    &&& (forall|i: int| 0 <= i < name.len() ==> dir_page[base + 2 + i] == name[i])
}

/// Phase 14A Verus-proved Vault 8-slot directory lookup (replaces unproved `SafeCore::find_dir_entry`):
/// proves returned slot is strictly `< 8`, marked `used == 1`, has exact matching `name_len` (`1..=20`),
/// and byte-identical filename with zero out-of-bounds reads!
#[inline(never)]
pub fn find_dir_slot_by_name_pure(dir_page: &[u8; 4096], name: &[u8]) -> (res: Option<usize>)
    ensures
        res.is_some() ==> spec_dir_slot_matches(dir_page@, res.unwrap() as int, name@),
        res.is_none() ==> (forall|s: int| 0 <= s < VAULT_MAX_FILE_SLOTS as int ==> !spec_dir_slot_matches(dir_page@, s, name@)),
{
    let n = name.len();
    if n == 0usize || n > VAULT_MAX_NAME_LEN {
        return None;
    }
    let mut s: usize = 0usize;
    while s < VAULT_MAX_FILE_SLOTS
        invariant
            0 <= s <= VAULT_MAX_FILE_SLOTS,
            n == name@.len(),
            1 <= n <= VAULT_MAX_NAME_LEN,
            forall|k: int| 0 <= k < s as int ==> !spec_dir_slot_matches(dir_page@, k, name@),
        decreases VAULT_MAX_FILE_SLOTS - s,
    {
        let base: usize = VFS_DIR_HEADER_LEN + s * VFS_DIR_ENTRY_BYTES;
        if dir_page[base] == 1u8 && (dir_page[base + 1usize] as usize) == n {
            let mut i: usize = 0usize;
            let mut eq: bool = true;
            while i < n
                invariant
                    0 <= i <= n,
                    n == name@.len(),
                    1 <= n <= VAULT_MAX_NAME_LEN,
                    s < VAULT_MAX_FILE_SLOTS,
                    base == VFS_DIR_HEADER_LEN + s * VFS_DIR_ENTRY_BYTES,
                    dir_page@[base as int] == 1u8,
                    dir_page@[(base + 1usize) as int] as int == n as int,
                    eq <==> (forall|j: int| 0 <= j < i as int ==> dir_page@[(base + 2usize) as int + j] == name@[j]),
                decreases n - i,
            {
                if dir_page[base + 2usize + i] != name[i] {
                    eq = false;
                }
                i = i + 1usize;
            }
            if eq {
                return Some(s);
            }
        }
        s = s + 1usize;
    }
    None
}

// ===========================================================================
// Phase 15C — Vault v3: Authenticated HMAC-SHA256 Superblocks, Synthetic-IV
// Per-Page Key Derivation (Zero Counter-Based Nonce Reuse), & Tie Rejection
// ===========================================================================

pub const VAULT_SB_V3_MAGIC: u64 = 0x4352_4541_5445_5633u64; // "CREATEV3"
pub const VAULT_SB_V3_VERSION: u32 = 3u32;
pub const VAULT_SB_V3_PAYLOAD_BYTES: usize = 192;
pub const VAULT_SB_V3_BYTES: usize = 224;
pub const VAULT_AAD_V3_BYTES: usize = 48;

pub const VAULT_ROLE_KEYSLOT: u8 = 1u8;
pub const VAULT_ROLE_DIR: u8 = 2u8;
pub const VAULT_ROLE_FILE: u8 = 3u8;

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VaultAadV3 {
    pub version: u32,
    pub vault_id: [u8; 16],
    pub role: u8,
    pub bank: u8,
    pub epoch: u64,
    pub lba: u64,
    pub slot_id: u32,
    pub payload_len: u32,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VaultKeyslotV3 {
    pub epoch: u64,
    pub vault_id: [u8; 16],
    pub kdf_salt: [u8; 16],
    pub wrap_siv: [u8; 32],
    pub wrapped_mk: [u8; 32],
    pub wrap_tag: [u8; 16],
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VaultSuperblockV3 {
    pub epoch: u64,
    pub active_data_slot: u8,
    pub tpm_nv_counter: u64,
    pub vault_id: [u8; 16],
    pub kdf_salt: [u8; 16],
    pub wrap_siv: [u8; 32],
    pub wrapped_mk: [u8; 32],
    pub wrap_tag: [u8; 16],
    pub dir_siv: [u8; 32],
    pub dir_tag: [u8; 16],
}

#[inline(never)]
fn copy_fixed_16(src: &[u8], off: usize) -> (out: [u8; 16])
    requires off + 16 <= src.len(),
    ensures forall|k: int| 0 <= k < 16 ==> out@[k] == src@[off as int + k],
{
    let mut out = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            off + 16 <= src.len(),
            forall|k: int| 0 <= k < i as int ==> out@[k] == src@[off as int + k],
        decreases 16 - i,
    {
        out[i] = src[off + i];
        i = i + 1;
    }
    out
}

#[inline(never)]
fn copy_fixed_32(src: &[u8], off: usize) -> (out: [u8; 32])
    requires off + 32 <= src.len(),
    ensures forall|k: int| 0 <= k < 32 ==> out@[k] == src@[off as int + k],
{
    let mut out = [0u8; 32];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            off + 32 <= src.len(),
            forall|k: int| 0 <= k < i as int ==> out@[k] == src@[off as int + k],
        decreases 32 - i,
    {
        out[i] = src[off + i];
        i = i + 1;
    }
    out
}

#[inline(never)]
fn write_fixed_16(dst: &mut [u8], off: usize, src: &[u8; 16])
    requires off + 16 <= old(dst).len(),
    ensures
        final(dst).len() == old(dst).len(),
        forall|k: int| 0 <= k < 16 ==> final(dst)@[off as int + k] == src@[k],
        forall|j: int| 0 <= j < old(dst).len() && (j < off as int || j >= (off + 16) as int)
            ==> final(dst)@[j] == old(dst)@[j],
{
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            dst.len() == old(dst).len(),
            off + 16 <= dst.len(),
            forall|k: int| 0 <= k < i as int ==> dst@[off as int + k] == src@[k],
            forall|j: int| 0 <= j < dst.len() && (j < off as int || j >= (off + i) as int)
                ==> dst@[j] == old(dst)@[j],
        decreases 16 - i,
    {
        dst[off + i] = src[i];
        i = i + 1;
    }
}

#[inline(never)]
fn write_fixed_32(dst: &mut [u8], off: usize, src: &[u8; 32])
    requires off + 32 <= old(dst).len(),
    ensures
        final(dst).len() == old(dst).len(),
        forall|k: int| 0 <= k < 32 ==> final(dst)@[off as int + k] == src@[k],
        forall|j: int| 0 <= j < old(dst).len() && (j < off as int || j >= (off + 32) as int)
            ==> final(dst)@[j] == old(dst)@[j],
{
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            dst.len() == old(dst).len(),
            off + 32 <= dst.len(),
            forall|k: int| 0 <= k < i as int ==> dst@[off as int + k] == src@[k],
            forall|j: int| 0 <= j < dst.len() && (j < off as int || j >= (off + i) as int)
                ==> dst@[j] == old(dst)@[j],
        decreases 32 - i,
    {
        dst[off + i] = src[i];
        i = i + 1;
    }
}

pub open spec fn encode_aad_v3_spec(a: VaultAadV3) -> Seq<u8> {
    Seq::new(48nat, |i: int| {
        if i < 4 {
            ((a.version >> ((i * 8) as u32)) & 0xFFu32) as u8
        } else if i < 20 {
            a.vault_id@[i - 4]
        } else if i == 20 {
            a.role
        } else if i == 21 {
            a.bank
        } else if i < 24 {
            0u8
        } else if i < 32 {
            ((a.epoch >> (((i - 24) * 8) as u64)) & 0xFFu64) as u8
        } else if i < 40 {
            ((a.lba >> (((i - 32) * 8) as u64)) & 0xFFu64) as u8
        } else if i < 44 {
            ((a.slot_id >> (((i - 40) * 8) as u32)) & 0xFFu32) as u8
        } else {
            ((a.payload_len >> (((i - 44) * 8) as u32)) & 0xFFu32) as u8
        }
    })
}

/// Canonical 48-byte LE encoding binding `(version, vault_id, role, bank, epoch, lba, slot_id, payload_len)`.
pub fn encode_vault_aad_v3(a: &VaultAadV3) -> (out: [u8; 48])
    ensures
        out@ =~= encode_aad_v3_spec(*a),
{
    let mut out = [0u8; 48];
    put_u32_le(&mut out, 0, a.version);
    write_fixed_16(&mut out, 4, &a.vault_id);
    out[20] = a.role;
    out[21] = a.bank;
    out[22] = 0u8;
    out[23] = 0u8;
    put_u64_le(&mut out, 24, a.epoch);
    put_u64_le(&mut out, 32, a.lba);
    put_u32_le(&mut out, 40, a.slot_id);
    put_u32_le(&mut out, 44, a.payload_len);
    proof {
        let av = a.version;
        let asid = a.slot_id;
        let apl = a.payload_len;
        let aep = a.epoch;
        let alba = a.lba;
        assert(((av >> 0u32) & 0xFFu32) as u8 == (av & 0xFFu32) as u8) by (bit_vector);
        assert(((asid >> 0u32) & 0xFFu32) as u8 == (asid & 0xFFu32) as u8) by (bit_vector);
        assert(((apl >> 0u32) & 0xFFu32) as u8 == (apl & 0xFFu32) as u8) by (bit_vector);
        assert(((aep >> 0u64) & 0xFFu64) as u8 == (aep & 0xFFu64) as u8) by (bit_vector);
        assert(((alba >> 0u64) & 0xFFu64) as u8 == (alba & 0xFFu64) as u8) by (bit_vector);
        assert(forall|i: int| 0 <= i < 48 ==> out@[i] == encode_aad_v3_spec(*a)[i]);
    }
    out
}

/// Proves that `encode_aad_v3_spec` is strictly injective over all fields of `VaultAadV3`.
pub proof fn theorem_aad_v3_injective(a: VaultAadV3, b: VaultAadV3)
    requires encode_aad_v3_spec(a) =~= encode_aad_v3_spec(b),
    ensures a == b,
{
    let ea = encode_aad_v3_spec(a);
    let eb = encode_aad_v3_spec(b);
    let av = a.version; let bv = b.version;
    let aep = a.epoch; let bep = b.epoch;
    let alba = a.lba; let blba = b.lba;
    let asid = a.slot_id; let bsid = b.slot_id;
    let apl = a.payload_len; let bpl = b.payload_len;
    assert(ea[0] == eb[0] && ea[1] == eb[1] && ea[2] == eb[2] && ea[3] == eb[3]);
    assert(av == bv) by (bit_vector)
        requires
            ((av >> 0u32) & 0xFFu32) as u8 == ((bv >> 0u32) & 0xFFu32) as u8,
            ((av >> 8u32) & 0xFFu32) as u8 == ((bv >> 8u32) & 0xFFu32) as u8,
            ((av >> 16u32) & 0xFFu32) as u8 == ((bv >> 16u32) & 0xFFu32) as u8,
            ((av >> 24u32) & 0xFFu32) as u8 == ((bv >> 24u32) & 0xFFu32) as u8;
    assert(a.vault_id@ =~= b.vault_id@) by {
        assert forall|k: int| 0 <= k < 16 implies a.vault_id@[k] == b.vault_id@[k] by {
            assert(ea[4 + k] == eb[4 + k]);
        }
    };
    assert(a.role == b.role && a.bank == b.bank) by {
        assert(ea[20] == eb[20] && ea[21] == eb[21]);
    };
    assert(ea[24] == eb[24] && ea[25] == eb[25] && ea[26] == eb[26] && ea[27] == eb[27]
        && ea[28] == eb[28] && ea[29] == eb[29] && ea[30] == eb[30] && ea[31] == eb[31]);
    assert(aep == bep) by (bit_vector)
        requires
            ((aep >> 0u64) & 0xFFu64) as u8 == ((bep >> 0u64) & 0xFFu64) as u8,
            ((aep >> 8u64) & 0xFFu64) as u8 == ((bep >> 8u64) & 0xFFu64) as u8,
            ((aep >> 16u64) & 0xFFu64) as u8 == ((bep >> 16u64) & 0xFFu64) as u8,
            ((aep >> 24u64) & 0xFFu64) as u8 == ((bep >> 24u64) & 0xFFu64) as u8,
            ((aep >> 32u64) & 0xFFu64) as u8 == ((bep >> 32u64) & 0xFFu64) as u8,
            ((aep >> 40u64) & 0xFFu64) as u8 == ((bep >> 40u64) & 0xFFu64) as u8,
            ((aep >> 48u64) & 0xFFu64) as u8 == ((bep >> 48u64) & 0xFFu64) as u8,
            ((aep >> 56u64) & 0xFFu64) as u8 == ((bep >> 56u64) & 0xFFu64) as u8;
    assert(ea[32] == eb[32] && ea[33] == eb[33] && ea[34] == eb[34] && ea[35] == eb[35]
        && ea[36] == eb[36] && ea[37] == eb[37] && ea[38] == eb[38] && ea[39] == eb[39]);
    assert(alba == blba) by (bit_vector)
        requires
            ((alba >> 0u64) & 0xFFu64) as u8 == ((blba >> 0u64) & 0xFFu64) as u8,
            ((alba >> 8u64) & 0xFFu64) as u8 == ((blba >> 8u64) & 0xFFu64) as u8,
            ((alba >> 16u64) & 0xFFu64) as u8 == ((blba >> 16u64) & 0xFFu64) as u8,
            ((alba >> 24u64) & 0xFFu64) as u8 == ((blba >> 24u64) & 0xFFu64) as u8,
            ((alba >> 32u64) & 0xFFu64) as u8 == ((blba >> 32u64) & 0xFFu64) as u8,
            ((alba >> 40u64) & 0xFFu64) as u8 == ((blba >> 40u64) & 0xFFu64) as u8,
            ((alba >> 48u64) & 0xFFu64) as u8 == ((blba >> 48u64) & 0xFFu64) as u8,
            ((alba >> 56u64) & 0xFFu64) as u8 == ((blba >> 56u64) & 0xFFu64) as u8;
    assert(ea[40] == eb[40] && ea[41] == eb[41] && ea[42] == eb[42] && ea[43] == eb[43]);
    assert(asid == bsid) by (bit_vector)
        requires
            ((asid >> 0u32) & 0xFFu32) as u8 == ((bsid >> 0u32) & 0xFFu32) as u8,
            ((asid >> 8u32) & 0xFFu32) as u8 == ((bsid >> 8u32) & 0xFFu32) as u8,
            ((asid >> 16u32) & 0xFFu32) as u8 == ((bsid >> 16u32) & 0xFFu32) as u8,
            ((asid >> 24u32) & 0xFFu32) as u8 == ((bsid >> 24u32) & 0xFFu32) as u8;
    assert(ea[44] == eb[44] && ea[45] == eb[45] && ea[46] == eb[46] && ea[47] == eb[47]);
    assert(apl == bpl) by (bit_vector)
        requires
            ((apl >> 0u32) & 0xFFu32) as u8 == ((bpl >> 0u32) & 0xFFu32) as u8,
            ((apl >> 8u32) & 0xFFu32) as u8 == ((bpl >> 8u32) & 0xFFu32) as u8,
            ((apl >> 16u32) & 0xFFu32) as u8 == ((bpl >> 16u32) & 0xFFu32) as u8,
            ((apl >> 24u32) & 0xFFu32) as u8 == ((bpl >> 24u32) & 0xFFu32) as u8;
    assert(a.vault_id =~= b.vault_id);
}

/// Derives domain-separated subkeys `(K_syn, K_enc, K_sb)` from `(master_key, vault_id)` via HMAC-SHA256.
pub fn derive_vault_subkeys_v3(
    master_key: &[u8; 32],
    vault_id: &[u8; 16],
) -> (res: ([u8; 32], [u8; 32], [u8; 32])) {
    let mut inp = [0u8; 32];
    // Tag prefix: "CreateOS-V3-K" + role byte + 2 zeros + 16-byte vault_id
    let tag: [u8; 13] = [
        0x43, 0x72, 0x65, 0x61, 0x74, 0x65, 0x4F, 0x53,
        0x2D, 0x56, 0x33, 0x2D, 0x4B,
    ];
    let mut i: usize = 0;
    while i < 13
        invariant 0 <= i <= 13,
        decreases 13 - i,
    {
        inp[i] = tag[i];
        i = i + 1;
    }
    write_fixed_16(&mut inp, 16, vault_id);

    inp[13] = 0x01u8; // K_syn
    let k_syn = hmac_sha256_32(master_key, &inp);
    inp[13] = 0x02u8; // K_enc
    let k_enc = hmac_sha256_32(master_key, &inp);
    inp[13] = 0x03u8; // K_sb
    let k_sb = hmac_sha256_32(master_key, &inp);

    let mut z: usize = 0;
    while z < 32
        invariant 0 <= z <= 32,
        decreases 32 - z,
    {
        inp[z] = 0u8;
        z = z + 1;
    }
    (k_syn, k_enc, k_sb)
}

pub open spec fn spec_siv_input_v3(rand16: Seq<u8>, aad: Seq<u8>, pt_hash: Seq<u8>) -> Seq<u8> {
    Seq::new(96nat, |i: int| {
        if i < 16 {
            rand16[i]
        } else if i < 64 {
            aad[i - 16]
        } else {
            pt_hash[i - 64]
        }
    })
}

/// Synthetic-IV per-page key derivation:
///   `S = HMAC-SHA256(K_syn, rand16 || aad[48] || sha256(plaintext)[32])`
///   `K_page = HMAC-SHA256(K_enc, S)`
/// Paired with fixed zero ChaCha20-Poly1305 nonce, eliminating counter-based nonce reuse on crash or rollback.
pub fn derive_siv_and_page_key_v3(
    k_syn: &[u8; 32],
    k_enc: &[u8; 32],
    rand16: &[u8; 16],
    aad: &[u8; 48],
    pt_hash: &[u8; 32],
) -> (res: ([u8; 32], [u8; 32]))
    ensures
        res.0@ =~= spec_hmac_sha256_32(k_syn@, spec_siv_input_v3(rand16@, aad@, pt_hash@)),
        res.1@ =~= spec_hmac_sha256_32(k_enc@, res.0@),
{
    let mut siv_in = [0u8; 96];
    write_fixed_16(&mut siv_in, 0, rand16);
    let mut i: usize = 0;
    while i < 48
        invariant
            0 <= i <= 48,
            forall|k: int| 0 <= k < 16 ==> siv_in@[k] == rand16@[k],
            forall|k: int| 0 <= k < i as int ==> siv_in@[16 + k] == aad@[k],
        decreases 48 - i,
    {
        siv_in[16 + i] = aad[i];
        i = i + 1;
    }
    write_fixed_32(&mut siv_in, 64, pt_hash);
    proof {
        assert(siv_in@ =~= spec_siv_input_v3(rand16@, aad@, pt_hash@));
    }
    let siv = hmac_sha256_32(k_syn, &siv_in);
    let k_page = hmac_sha256_32(k_enc, &siv);
    let mut z: usize = 0;
    while z < 96
        invariant 0 <= z <= 96,
        decreases 96 - z,
    {
        siv_in[z] = 0u8;
        z = z + 1;
    }
    (siv, k_page)
}

/// Derives per-page ChaCha20-Poly1305 key `K_page = HMAC-SHA256(K_enc, S)` for decryption.
pub fn derive_page_key_from_siv_v3(k_enc: &[u8; 32], siv: &[u8; 32]) -> (k_page: [u8; 32])
    ensures
        k_page@ =~= spec_hmac_sha256_32(k_enc@, siv@),
{
    hmac_sha256_32(k_enc, siv)
}

/// Encodes an authenticated Vault v3 superblock (`192 B` payload + `32 B` HMAC-SHA256 under `K_sb`).
pub fn encode_superblock_v3(
    sb: &VaultSuperblockV3,
    sb_slot_bit: u8,
    k_sb: &[u8; 32],
) -> (out: [u8; 224])
    ensures
        out@[192..224] =~= spec_hmac_sha256_32(k_sb@, out@[0..192]),
{
    let mut out = [0u8; 224];
    put_u64_le(&mut out, 0, VAULT_SB_V3_MAGIC);
    put_u32_le(&mut out, 8, VAULT_SB_V3_VERSION);
    out[12] = sb_slot_bit;
    out[13] = sb.active_data_slot;
    out[14] = 0u8;
    out[15] = 0u8;
    put_u64_le(&mut out, 16, sb.epoch);
    put_u64_le(&mut out, 24, sb.tpm_nv_counter);
    write_fixed_16(&mut out, 32, &sb.vault_id);
    write_fixed_16(&mut out, 48, &sb.kdf_salt);
    write_fixed_32(&mut out, 64, &sb.wrap_siv);
    write_fixed_32(&mut out, 96, &sb.wrapped_mk);
    write_fixed_16(&mut out, 128, &sb.wrap_tag);
    write_fixed_32(&mut out, 144, &sb.dir_siv);
    write_fixed_16(&mut out, 176, &sb.dir_tag);
    let payload = &out[..192];
    let mac = hmac_sha256_32(k_sb, payload);
    write_fixed_32(&mut out, 192, &mac);
    proof {
        assert(out@[0..192] =~= payload@);
        assert(out@[192..224] =~= mac@);
    }
    out
}

fn any_nonzero_16(a: &[u8; 16]) -> (ok: bool)
    ensures ok <==> exists|i: int| 0 <= i < 16 && a@[i] != 0u8,
{
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            forall|k: int| 0 <= k < i as int ==> a@[k] == 0u8,
        decreases 16 - i,
    {
        if a[i] != 0u8 {
            return true;
        }
        i = i + 1;
    }
    false
}

/// Extracts keyslot metadata from a `CREATEV3` superblock page so login can run Argon2id and
/// AEAD-unwrap `wrapped_mk` (`wrap_tag` authenticates the keyslot before trusting any superblock).
pub fn decode_keyslot_v3(buf: &[u8; 224], expected_slot_bit: u8) -> (res: Option<VaultKeyslotV3>) {
    if get_u64_le(buf, 0) != VAULT_SB_V3_MAGIC {
        return None;
    }
    if get_u32_le(buf, 8) != VAULT_SB_V3_VERSION {
        return None;
    }
    if buf[12] != expected_slot_bit || buf[13] > 1u8 {
        return None;
    }
    let epoch = get_u64_le(buf, 16);
    if epoch == 0u64 {
        return None;
    }
    let vault_id = copy_fixed_16(buf, 32);
    let kdf_salt = copy_fixed_16(buf, 48);
    if !any_nonzero_16(&vault_id) || !any_nonzero_16(&kdf_salt) {
        return None;
    }
    Some(VaultKeyslotV3 {
        epoch,
        vault_id,
        kdf_salt,
        wrap_siv: copy_fixed_32(buf, 64),
        wrapped_mk: copy_fixed_32(buf, 96),
        wrap_tag: copy_fixed_16(buf, 128),
    })
}

/// Decodes and verifies a Vault v3 superblock strictly under HMAC-SHA256 key `K_sb`.
/// Rejects wrong magic/version, slot swap (`buf[12] != expected_slot_bit`), `epoch == 0`,
/// invalid `active_data_slot > 1`, or ANY 1-bit MAC mismatch.
pub fn decode_superblock_v3_authenticated(
    buf: &[u8; 224],
    expected_slot_bit: u8,
    k_sb: &[u8; 32],
) -> (res: Option<VaultSuperblockV3>)
    ensures
        res.is_some() ==> (
            buf@[192..224] =~= spec_hmac_sha256_32(k_sb@, buf@[0..192])
            && buf@[12] == expected_slot_bit
            && res.unwrap().epoch >= 1u64
            && res.unwrap().active_data_slot <= 1u8
        ),
{
    if get_u64_le(buf, 0) != VAULT_SB_V3_MAGIC {
        return None;
    }
    if get_u32_le(buf, 8) != VAULT_SB_V3_VERSION {
        return None;
    }
    if buf[12] != expected_slot_bit {
        return None;
    }
    let slot = buf[13];
    if slot > 1u8 {
        return None;
    }
    let epoch = get_u64_le(buf, 16);
    if epoch == 0u64 {
        return None;
    }
    let payload = &buf[..192];
    let got_mac = hmac_sha256_32(k_sb, payload);
    let stored_mac = copy_fixed_32(buf, 192);
    if !ct_eq_32_pure(&got_mac, &stored_mac) {
        return None;
    }
    proof {
        assert(buf@[0..192] =~= payload@);
        assert(buf@[192..224] =~= stored_mac@);
    }
    Some(VaultSuperblockV3 {
        epoch,
        active_data_slot: slot,
        tpm_nv_counter: get_u64_le(buf, 24),
        vault_id: copy_fixed_16(buf, 32),
        kdf_salt: copy_fixed_16(buf, 48),
        wrap_siv: copy_fixed_32(buf, 64),
        wrapped_mk: copy_fixed_32(buf, 96),
        wrap_tag: copy_fixed_16(buf, 128),
        dir_siv: copy_fixed_32(buf, 144),
        dir_tag: copy_fixed_16(buf, 176),
    })
}

/// Vault v3 dual-superblock selector with strict tie rejection (`a.epoch == b.epoch => None`)
/// and immediate `epoch >= 1` readability (closes both the copy-A tie bug and the epoch-2 bug).
pub open spec fn pick_active_sb_v3_spec(
    sb_a: Option<VaultSuperblockV3>,
    sb_b: Option<VaultSuperblockV3>,
    min_epoch: u64,
) -> Option<(bool, VaultSuperblockV3)> {
    let a_ok = sb_a.is_some()
        && sb_a.unwrap().epoch >= 1u64
        && sb_a.unwrap().epoch >= min_epoch
        && sb_a.unwrap().active_data_slot <= 1u8;
    let b_ok = sb_b.is_some()
        && sb_b.unwrap().epoch >= 1u64
        && sb_b.unwrap().epoch >= min_epoch
        && sb_b.unwrap().active_data_slot <= 1u8;
    if a_ok && b_ok {
        if sb_a.unwrap().epoch == sb_b.unwrap().epoch {
            None
        } else if sb_a.unwrap().epoch > sb_b.unwrap().epoch {
            Some((true, sb_a.unwrap()))
        } else {
            Some((false, sb_b.unwrap()))
        }
    } else if a_ok {
        Some((true, sb_a.unwrap()))
    } else if b_ok {
        Some((false, sb_b.unwrap()))
    } else {
        None
    }
}

pub fn pick_active_superblock_v3(
    sb_a: Option<VaultSuperblockV3>,
    sb_b: Option<VaultSuperblockV3>,
    min_epoch: u64,
) -> (res: Option<(bool, VaultSuperblockV3)>)
    ensures
        res == pick_active_sb_v3_spec(sb_a, sb_b, min_epoch),
        res.is_some() ==> (res.unwrap().1.epoch >= 1u64 && res.unwrap().1.epoch >= min_epoch),
{
    let a_ok = match sb_a {
        Some(a) => a.epoch >= 1u64 && a.epoch >= min_epoch && a.active_data_slot <= 1u8,
        None => false,
    };
    let b_ok = match sb_b {
        Some(b) => b.epoch >= 1u64 && b.epoch >= min_epoch && b.active_data_slot <= 1u8,
        None => false,
    };
    if a_ok && b_ok {
        let a = sb_a.unwrap();
        let b = sb_b.unwrap();
        if a.epoch == b.epoch {
            None
        } else if a.epoch > b.epoch {
            Some((true, a))
        } else {
            Some((false, b))
        }
    } else if a_ok {
        Some((true, sb_a.unwrap()))
    } else if b_ok {
        Some((false, sb_b.unwrap()))
    } else {
        None
    }
}

/// CoW plan for Vault v3: handles both first commit on an unformatted vault (`None -> SB_A, DATA_0, epoch=1`)
/// and alternating CoW commits (`Some((is_a, sb)) -> !is_a, 1 - slot, epoch + 1`).
pub fn next_cow_plan_v3(
    active: Option<(bool, VaultSuperblockV3)>,
    wall: &LbaWall,
) -> (res: Option<CowCommitPlan>)
    ensures
        res.is_some() ==> ({
            let p = res.unwrap();
            let nlb = p.nlb_per_4k as u64;
            &&& p.target_data_slot <= 1u8
            &&& p.new_epoch >= 1u64
            &&& p.target_sb_lba >= wall.first_lba_spec()
            &&& p.target_sb_lba + nlb - 1 <= wall.last_lba_spec()
            &&& p.target_data_lba >= wall.first_lba_spec()
            &&& p.target_data_lba + nlb - 1 <= wall.last_lba_spec()
            &&& match active {
                None => p.target_is_a && p.target_data_slot == 0u8 && p.new_epoch == 1u64,
                Some((is_a, sb)) =>
                    p.target_is_a == !is_a
                    && p.target_data_slot != sb.active_data_slot
                    && p.new_epoch == sb.epoch + 1u64
                    && p.target_sb_lba != sb_lba_spec(wall.first_lba_spec(), nlb, is_a)
                    && p.target_data_lba != data_lba_spec(wall.first_lba_spec(), nlb, sb.active_data_slot),
            }
        }),
{
    let sb = wall.sector_bytes();
    let nlb_u16: u16 = if sb == 512u32 { 8u16 } else if sb == 4096u32 { 1u16 } else { return None; };
    let nlb = nlb_u16 as u64;
    let first = wall.first_lba();
    let last = wall.last_lba();
    if last < first {
        return None;
    }
    let span = last - first;
    if span < 4u64 * nlb - 1u64 {
        return None;
    }
    match active {
        None => Some(CowCommitPlan {
            target_is_a: true,
            target_sb_lba: first,
            target_data_slot: 0u8,
            target_data_lba: first + 2u64 * nlb,
            nlb_per_4k: nlb_u16,
            new_epoch: 1u64,
        }),
        Some((active_is_a, cur)) => {
            if cur.active_data_slot > 1u8 || cur.epoch == 0u64 || cur.epoch == u64::MAX {
                return None;
            }
            let target_is_a = !active_is_a;
            let target_slot: u8 = if cur.active_data_slot == 0u8 { 1u8 } else { 0u8 };
            let target_sb_lba = if target_is_a { first } else { first + nlb };
            let target_data_lba = if target_slot == 0u8 { first + 2u64 * nlb } else { first + 3u64 * nlb };
            Some(CowCommitPlan {
                target_is_a,
                target_sb_lba,
                target_data_slot: target_slot,
                target_data_lba,
                nlb_per_4k: nlb_u16,
                new_epoch: cur.epoch + 1u64,
            })
        }
    }
}

/// Proves that Vault v3 fails closed on equal-epoch superblock ties (copy A never wins ties).
pub proof fn theorem_v3_tie_rejected(a: VaultSuperblockV3, b: VaultSuperblockV3, min_epoch: u64)
    requires
        a.epoch >= 1u64 && a.epoch >= min_epoch && a.active_data_slot <= 1u8,
        b.epoch == a.epoch && b.active_data_slot <= 1u8,
    ensures
        pick_active_sb_v3_spec(Some(a), Some(b), min_epoch).is_none(),
{
}

/// Proves that a first Vault v3 commit at `epoch == 1` is immediately selectable and readable.
pub proof fn theorem_v3_epoch1_readable(a: VaultSuperblockV3)
    requires
        a.epoch == 1u64 && a.active_data_slot == 0u8,
    ensures
        pick_active_sb_v3_spec(Some(a), None, 0u64) == Some((true, a)),
{
}

pub proof fn lemma_nvme_rw_walled_non_vacuous()
    ensures
        !allowed_nvm_opcode(0x80u16) && !allowed_nvm_opcode(0x84u16) && !allowed_nvm_opcode(0x09u16),
        !spec_valid_vault_name_byte(0x2Fu8),
        !spec_valid_vault_name_byte(0x5Cu8),
        spec_valid_vault_name_byte(0x61u8),
{
}

// ===========================================================================
// 5. Phase 18C — Fail-Closed Hardware Entropy Gate, Multi-Slot Binary `CREATEV4`
//    Keyslot Superblock (`656 B`, 4 × 128 B Keyslots), Z3 `ct_eq_32` MAC Bridge,
//    Last-Slot Wipe Protection, & Crockford Base32 256-Bit Paper Recovery Key
// ===========================================================================

pub const VAULT_SB_V4_MAGIC: u64 = 0x4352_4541_5445_5634u64; // "CREATEV4"
pub const VAULT_SB_V4_VERSION: u32 = 4u32;
pub const VAULT_SB_V4_PAYLOAD_BYTES: usize = 624;
pub const VAULT_SB_V4_BYTES: usize = 656;
pub const VAULT_KEYSLOT_COUNT: usize = 4;
pub const VAULT_KEYSLOT_STRIDE: usize = 128;

pub const KEYSLOT_STATE_EMPTY: u8 = 0u8;
pub const KEYSLOT_STATE_ACTIVE: u8 = 1u8;

pub const KEYSLOT_KIND_NONE: u8 = 0u8;
pub const KEYSLOT_KIND_PASSPHRASE_ARGON2ID: u8 = 1u8;
pub const KEYSLOT_KIND_RECOVERY_256: u8 = 2u8;
pub const KEYSLOT_KIND_FIDO2_HMAC: u8 = 3u8;

pub const KEYSLOT_MIN_ARGON2_M_KIB: u32 = 65_536u32;
pub const KEYSLOT_MIN_ARGON2_T: u16 = 3u16;
pub const KEYSLOT_ARGON2_LANES: u32 = 4u32;

pub const RECOVERY_KEY_DATA_CHARS: usize = 52;
pub const RECOVERY_KEY_CSUM_CHARS: usize = 4;
pub const RECOVERY_KEY_CHARS: usize = 56;
pub const HW_ENTROPY_MIN_KEYGEN_BITS: u16 = 256u16;

// --- 5a. Hardware Entropy Quality & Non-Degenerate Output Validation ---

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct EntropyQuality {
    pub uefi_bits: u16,
    pub cpu_bits: u16,
    pub tpm_bits: u16,
}

pub open spec fn spec_clamp_src_bits(b: u16) -> int {
    if b > 256u16 { 256 } else { b as int }
}

pub open spec fn spec_hw_entropy_bits_total(q: EntropyQuality) -> int {
    spec_clamp_src_bits(q.uefi_bits)
        + spec_clamp_src_bits(q.cpu_bits)
        + spec_clamp_src_bits(q.tpm_bits)
}

/// Checks that a 32-byte hardware RNG buffer is neither all-`0x00` nor all-`0xFF`
/// (catches AMD Zen 2 `RDRAND` all-`0xFF` erratum, Zen 5 `RDSEED` all-`0x00` `CVE-2025-62626`,
/// and stubbed firmware `EFI_RNG_PROTOCOL` implementations!).
#[inline(never)]
pub fn bytes_non_degenerate_32(b: &[u8; 32]) -> (ok: bool)
    ensures
        ok <==> (
            (exists|i: int| 0 <= i < 32 && b@[i] != 0u8)
            && (exists|j: int| 0 <= j < 32 && b@[j] != 0xFFu8)
        ),
{
    let mut any_nz = false;
    let mut any_nff = false;
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            any_nz <==> (exists|k: int| 0 <= k < i as int && b@[k] != 0u8),
            any_nff <==> (exists|k: int| 0 <= k < i as int && b@[k] != 0xFFu8),
        decreases 32 - i,
    {
        if b[i] != 0u8 {
            any_nz = true;
        }
        if b[i] != 0xFFu8 {
            any_nff = true;
        }
        i = i + 1;
    }
    any_nz && any_nff
}

/// Honest per-source-clamped (`<= 256` bits each) hardware entropy sum (`0..=768`).
#[inline(never)]
pub fn hw_entropy_bits_total(q: EntropyQuality) -> (bits: u16)
    ensures
        bits as int == spec_hw_entropy_bits_total(q),
        bits <= 768u16,
{
    let u = if q.uefi_bits > 256u16 { 256u16 } else { q.uefi_bits };
    let c = if q.cpu_bits > 256u16 { 256u16 } else { q.cpu_bits };
    let t = if q.tpm_bits > 256u16 { 256u16 } else { q.tpm_bits };
    u + c + t
}

/// Fail-closed gate required before minting ANY permanent vault Master Key or Paper Recovery Key.
#[inline(never)]
pub fn entropy_sufficient_for_keygen(q: EntropyQuality) -> (ok: bool)
    ensures
        ok <==> spec_hw_entropy_bits_total(q) >= (HW_ENTROPY_MIN_KEYGEN_BITS as int),
        (q.uefi_bits == 0u16 && q.cpu_bits == 0u16 && q.tpm_bits == 0u16) ==> !ok,
{
    hw_entropy_bits_total(q) >= HW_ENTROPY_MIN_KEYGEN_BITS
}

// --- 5b. Multi-Slot Binary `CREATEV4` Keyslot Table & Superblock ---

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VaultKeyslotEntryV4 {
    pub state: u8,
    pub kind: u8,
    pub kdf_t_cost: u16,
    pub kdf_m_kib: u32,
    pub kdf_lanes: u32,
    pub salt: [u8; 32],
    pub wrap_siv: [u8; 32],
    pub wrapped_mk: [u8; 32],
    pub wrap_tag: [u8; 16],
}

impl VaultKeyslotEntryV4 {
    pub fn empty() -> (e: Self)
        ensures e.state == KEYSLOT_STATE_EMPTY && e.kind == KEYSLOT_KIND_NONE,
    {
        VaultKeyslotEntryV4 {
            state: KEYSLOT_STATE_EMPTY,
            kind: KEYSLOT_KIND_NONE,
            kdf_t_cost: 0u16,
            kdf_m_kib: 0u32,
            kdf_lanes: 0u32,
            salt: [0u8; 32],
            wrap_siv: [0u8; 32],
            wrapped_mk: [0u8; 32],
            wrap_tag: [0u8; 16],
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VaultKeyslotsTableV4 {
    pub epoch: u64,
    pub vault_id: [u8; 16],
    pub auth_ok_tpm_ctr: u64,
    pub slots: [VaultKeyslotEntryV4; 4],
    pub legacy_v3: bool,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VaultSuperblockV4 {
    pub epoch: u64,
    pub active_data_slot: u8,
    pub tpm_nv_counter: u64,
    pub vault_id: [u8; 16],
    pub auth_ok_tpm_ctr: u64,
    pub slots: [VaultKeyslotEntryV4; 4],
    pub dir_siv: [u8; 32],
    pub dir_tag: [u8; 16],
}

pub open spec fn spec_bytes_non_degenerate_32(b: Seq<u8>) -> bool {
    b.len() == 32
        && (exists|i: int| 0 <= i < 32 && b[i] != 0u8)
        && (exists|j: int| 0 <= j < 32 && b[j] != 0xFFu8)
}

pub open spec fn spec_keyslot_entry_valid_v4(e: VaultKeyslotEntryV4) -> bool {
    if e.state == KEYSLOT_STATE_EMPTY {
        e.kind == KEYSLOT_KIND_NONE
    } else if e.state == KEYSLOT_STATE_ACTIVE {
        if e.kind == KEYSLOT_KIND_PASSPHRASE_ARGON2ID {
            e.kdf_m_kib >= KEYSLOT_MIN_ARGON2_M_KIB
                && e.kdf_t_cost >= KEYSLOT_MIN_ARGON2_T
                && e.kdf_lanes == KEYSLOT_ARGON2_LANES
                && spec_bytes_non_degenerate_32(e.salt@)
        } else if e.kind == KEYSLOT_KIND_RECOVERY_256 || e.kind == KEYSLOT_KIND_FIDO2_HMAC {
            spec_bytes_non_degenerate_32(e.salt@)
        } else {
            false
        }
    } else {
        false
    }
}

/// Validates one binary keyslot entry: enforces hard Argon2id floor (`m >= 64 MiB, t >= 3, p = 4`)
/// and non-degenerate 32-byte salt on every active slot (zero PBKDF2 / weak-KDF downgrade!).
#[inline(never)]
pub fn keyslot_entry_valid_v4(e: &VaultKeyslotEntryV4) -> (ok: bool)
    ensures
        ok == spec_keyslot_entry_valid_v4(*e),
        (e.state == KEYSLOT_STATE_ACTIVE && e.kind == KEYSLOT_KIND_PASSPHRASE_ARGON2ID && ok) ==> (
            e.kdf_m_kib >= KEYSLOT_MIN_ARGON2_M_KIB
            && e.kdf_t_cost >= KEYSLOT_MIN_ARGON2_T
            && e.kdf_lanes == KEYSLOT_ARGON2_LANES
        ),
{
    if e.state == KEYSLOT_STATE_EMPTY {
        e.kind == KEYSLOT_KIND_NONE
    } else if e.state == KEYSLOT_STATE_ACTIVE {
        if e.kind == KEYSLOT_KIND_PASSPHRASE_ARGON2ID {
            e.kdf_m_kib >= KEYSLOT_MIN_ARGON2_M_KIB
                && e.kdf_t_cost >= KEYSLOT_MIN_ARGON2_T
                && e.kdf_lanes == KEYSLOT_ARGON2_LANES
                && bytes_non_degenerate_32(&e.salt)
        } else if e.kind == KEYSLOT_KIND_RECOVERY_256 || e.kind == KEYSLOT_KIND_FIDO2_HMAC {
            bytes_non_degenerate_32(&e.salt)
        } else {
            false
        }
    } else {
        false
    }
}

pub open spec fn spec_slot_is_active_valid(e: VaultKeyslotEntryV4) -> bool {
    e.state == KEYSLOT_STATE_ACTIVE && spec_keyslot_entry_valid_v4(e)
}

pub open spec fn spec_active_keyslot_count_v4(slots: Seq<VaultKeyslotEntryV4>) -> int {
    (if slots.len() > 0 && spec_slot_is_active_valid(slots[0]) { 1int } else { 0int })
    + (if slots.len() > 1 && spec_slot_is_active_valid(slots[1]) { 1int } else { 0int })
    + (if slots.len() > 2 && spec_slot_is_active_valid(slots[2]) { 1int } else { 0int })
    + (if slots.len() > 3 && spec_slot_is_active_valid(slots[3]) { 1int } else { 0int })
}

#[inline(never)]
pub fn active_keyslot_count_v4(slots: &[VaultKeyslotEntryV4; 4]) -> (cnt: u8)
    ensures
        cnt as int == spec_active_keyslot_count_v4(slots@),
        cnt <= 4u8,
{
    let c0: u8 = if slots[0].state == KEYSLOT_STATE_ACTIVE && keyslot_entry_valid_v4(&slots[0]) { 1u8 } else { 0u8 };
    let c1: u8 = if slots[1].state == KEYSLOT_STATE_ACTIVE && keyslot_entry_valid_v4(&slots[1]) { 1u8 } else { 0u8 };
    let c2: u8 = if slots[2].state == KEYSLOT_STATE_ACTIVE && keyslot_entry_valid_v4(&slots[2]) { 1u8 } else { 0u8 };
    let c3: u8 = if slots[3].state == KEYSLOT_STATE_ACTIVE && keyslot_entry_valid_v4(&slots[3]) { 1u8 } else { 0u8 };
    c0 + c1 + c2 + c3
}

/// Last-Slot Wipe Protection (beats LUKS2): refuses revoking/wiping any keyslot unless at least
/// TWO valid active keyslots exist (guarantees >= 1 working unlock keyslot ALWAYS remains!).
#[inline(never)]
pub fn can_revoke_keyslot_v4(slots: &[VaultKeyslotEntryV4; 4], idx: usize) -> (ok: bool)
    ensures
        ok <==> (
            idx < VAULT_KEYSLOT_COUNT
            && spec_slot_is_active_valid(slots@[idx as int])
            && spec_active_keyslot_count_v4(slots@) >= 2
        ),
        spec_active_keyslot_count_v4(slots@) <= 1 ==> !ok,
{
    if idx >= VAULT_KEYSLOT_COUNT {
        return false;
    }
    if slots[idx].state != KEYSLOT_STATE_ACTIVE || !keyslot_entry_valid_v4(&slots[idx]) {
        return false;
    }
    active_keyslot_count_v4(slots) >= 2u8
}

fn put_u16_le(buf: &mut [u8], off: usize, v: u16)
    requires off + 2 <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        final(buf)@[off as int] == (v & 0xFFu16) as u8,
        final(buf)@[off as int + 1] == ((v >> 8u16) & 0xFFu16) as u8,
        forall|j: int| 0 <= j < old(buf).len() && (j < off as int || j >= (off + 2) as int)
            ==> final(buf)@[j] == old(buf)@[j],
{
    buf[off] = (v & 0xFFu16) as u8;
    buf[off + 1] = ((v >> 8u16) & 0xFFu16) as u8;
}

fn get_u16_le(buf: &[u8], off: usize) -> (v: u16)
    requires off + 2 <= buf.len(),
{
    (buf[off] as u16) | ((buf[off + 1] as u16) << 8u16)
}

pub open spec fn spec_sb_v4_mac(k_sb: Seq<u8>, payload: Seq<u8>) -> Seq<u8> {
    spec_hmac_sha256_32(k_sb, spec_digest_bytes(spec_sha256(payload)))
}

/// Computes `(expected_mac, stored_mac)` for a 656-byte `CREATEV4` superblock using Hash-then-HMAC
/// `HMAC-SHA256(K_sb, SHA-256(buf[0..624]))` so Layer-2 verifies equality via Z3-proved `ct_eq_32`!
#[inline(never)]
pub fn compute_superblock_v4_mac(buf: &[u8; 656], k_sb: &[u8; 32]) -> (pair: ([u8; 32], [u8; 32]))
    ensures
        pair.0@ =~= spec_sb_v4_mac(k_sb@, buf@[0..624]),
        pair.1@ =~= buf@[624..656],
{
    let payload = &buf[..624];
    let digest = sha256_bytes(payload);
    let dbytes = digest_to_be_bytes(&digest);
    let expected = hmac_sha256_32(k_sb, &dbytes);
    let stored = copy_fixed_32(buf, 624);
    proof {
        assert(buf@[0..624] =~= payload@);
        assert(buf@[624..656] =~= stored@);
    }
    (expected, stored)
}

/// Computes `(expected_mac, stored_mac)` for a legacy 224-byte `CREATEV3` superblock so Layer-2
/// verifies equality via Z3-proved `kernel_hal::secret::ct_eq_32`!
#[inline(never)]
pub fn compute_superblock_v3_mac(buf: &[u8; 224], k_sb: &[u8; 32]) -> (pair: ([u8; 32], [u8; 32]))
    ensures
        pair.0@ =~= spec_hmac_sha256_32(k_sb@, buf@[0..192]),
        pair.1@ =~= buf@[192..224],
{
    let payload = &buf[..192];
    let expected = hmac_sha256_32(k_sb, payload);
    let stored = copy_fixed_32(buf, 192);
    proof {
        assert(buf@[0..192] =~= payload@);
        assert(buf@[192..224] =~= stored@);
    }
    (expected, stored)
}

#[inline(never)]
fn encode_slot_v4(dst: &mut [u8], base: usize, e: &VaultKeyslotEntryV4)
    requires base + VAULT_KEYSLOT_STRIDE <= old(dst).len(),
    ensures
        final(dst).len() == old(dst).len(),
        forall|j: int| 0 <= j < old(dst).len() && (j < base as int || j >= (base + VAULT_KEYSLOT_STRIDE) as int)
            ==> final(dst)@[j] == old(dst)@[j],
{
    dst[base] = e.state;
    dst[base + 1] = e.kind;
    put_u16_le(dst, base + 2, e.kdf_t_cost);
    put_u32_le(dst, base + 4, e.kdf_m_kib);
    put_u32_le(dst, base + 8, e.kdf_lanes);
    put_u32_le(dst, base + 12, 0u32);
    write_fixed_32(dst, base + 16, &e.salt);
    write_fixed_32(dst, base + 48, &e.wrap_siv);
    write_fixed_32(dst, base + 80, &e.wrapped_mk);
    write_fixed_16(dst, base + 112, &e.wrap_tag);
}

#[inline(never)]
fn decode_slot_v4(src: &[u8], base: usize) -> (e: VaultKeyslotEntryV4)
    requires base + VAULT_KEYSLOT_STRIDE <= src.len(),
{
    VaultKeyslotEntryV4 {
        state: src[base],
        kind: src[base + 1],
        kdf_t_cost: get_u16_le(src, base + 2),
        kdf_m_kib: get_u32_le(src, base + 4),
        kdf_lanes: get_u32_le(src, base + 8),
        salt: copy_fixed_32(src, base + 16),
        wrap_siv: copy_fixed_32(src, base + 48),
        wrapped_mk: copy_fixed_32(src, base + 80),
        wrap_tag: copy_fixed_16(src, base + 112),
    }
}

/// Encodes an authenticated multi-slot `CREATEV4` superblock (`624 B` payload + `32 B` Hash-then-HMAC).
#[inline(never)]
pub fn encode_superblock_v4(
    sb: &VaultSuperblockV4,
    sb_slot_bit: u8,
    k_sb: &[u8; 32],
) -> (out: [u8; 656])
    ensures
        out@[624..656] =~= spec_sb_v4_mac(k_sb@, out@[0..624]),
{
    let mut out = [0u8; 656];
    put_u64_le(&mut out, 0, VAULT_SB_V4_MAGIC);
    put_u32_le(&mut out, 8, VAULT_SB_V4_VERSION);
    out[12] = sb_slot_bit;
    out[13] = sb.active_data_slot;
    let mut mask: u8 = 0u8;
    if sb.slots[0].state == KEYSLOT_STATE_ACTIVE { mask = mask | 1u8; }
    if sb.slots[1].state == KEYSLOT_STATE_ACTIVE { mask = mask | 2u8; }
    if sb.slots[2].state == KEYSLOT_STATE_ACTIVE { mask = mask | 4u8; }
    if sb.slots[3].state == KEYSLOT_STATE_ACTIVE { mask = mask | 8u8; }
    out[14] = mask;
    out[15] = 0u8;
    put_u64_le(&mut out, 16, sb.epoch);
    put_u64_le(&mut out, 24, sb.tpm_nv_counter);
    write_fixed_16(&mut out, 32, &sb.vault_id);
    put_u64_le(&mut out, 48, sb.auth_ok_tpm_ctr);
    put_u64_le(&mut out, 56, 0u64);
    encode_slot_v4(&mut out, 64, &sb.slots[0]);
    encode_slot_v4(&mut out, 192, &sb.slots[1]);
    encode_slot_v4(&mut out, 320, &sb.slots[2]);
    encode_slot_v4(&mut out, 448, &sb.slots[3]);
    write_fixed_32(&mut out, 576, &sb.dir_siv);
    write_fixed_16(&mut out, 608, &sb.dir_tag);

    let payload = &out[..624];
    let digest = sha256_bytes(payload);
    let dbytes = digest_to_be_bytes(&digest);
    let mac = hmac_sha256_32(k_sb, &dbytes);
    write_fixed_32(&mut out, 624, &mac);
    proof {
        assert(out@[0..624] =~= payload@);
        assert(out@[624..656] =~= mac@);
    }
    out
}

/// Extracts pre-authentication `CREATEV4` keyslot table (requires >= 1 valid active keyslot).
/// `wrap_tag` authenticates the unwrapped `master_key`, and `decode_superblock_v4_with_ct_mac`
/// subsequently verifies the full 624-byte header under `K_sb` via Z3-proved `ct_eq_32`.
#[inline(never)]
pub fn decode_keyslots_v4(buf: &[u8; 656], expected_slot_bit: u8) -> (res: Option<VaultKeyslotsTableV4>)
    ensures
        res.is_some() ==> (
            buf@[12] == expected_slot_bit
            && buf@[13] <= 1u8
            && res.unwrap().epoch >= 1u64
            && spec_active_keyslot_count_v4(res.unwrap().slots@) >= 1
        ),
{
    if get_u64_le(buf, 0) != VAULT_SB_V4_MAGIC || get_u32_le(buf, 8) != VAULT_SB_V4_VERSION {
        return None;
    }
    if buf[12] != expected_slot_bit || buf[13] > 1u8 || buf[14] == 0u8 || (buf[14] & 0xF0u8) != 0u8 {
        return None;
    }
    let epoch = get_u64_le(buf, 16);
    if epoch == 0u64 {
        return None;
    }
    let vault_id = copy_fixed_16(buf, 32);
    if !any_nonzero_16(&vault_id) {
        return None;
    }
    let s0 = decode_slot_v4(buf, 64);
    let s1 = decode_slot_v4(buf, 192);
    let s2 = decode_slot_v4(buf, 320);
    let s3 = decode_slot_v4(buf, 448);
    if !keyslot_entry_valid_v4(&s0) || !keyslot_entry_valid_v4(&s1)
        || !keyslot_entry_valid_v4(&s2) || !keyslot_entry_valid_v4(&s3)
    {
        return None;
    }
    let slots = [s0, s1, s2, s3];
    if active_keyslot_count_v4(&slots) == 0u8 {
        return None;
    }
    Some(VaultKeyslotsTableV4 {
        epoch,
        vault_id,
        auth_ok_tpm_ctr: get_u64_le(buf, 48),
        slots,
        legacy_v3: false,
    })
}

/// Decodes and authenticates a `CREATEV4` superblock, requiring BOTH the caller's Z3-proved
/// `kernel_hal::secret::ct_eq_32` verdict (`mac_ok_ct == true`) AND the exact Hash-then-HMAC check!
#[inline(never)]
pub fn decode_superblock_v4_with_ct_mac(
    buf: &[u8; 656],
    expected_slot_bit: u8,
    k_sb: &[u8; 32],
    mac_ok_ct: bool,
) -> (res: Option<VaultSuperblockV4>)
    ensures
        !mac_ok_ct ==> res.is_none(),
        res.is_some() ==> (
            mac_ok_ct
            && buf@[624..656] =~= spec_sb_v4_mac(k_sb@, buf@[0..624])
            && buf@[12] == expected_slot_bit
            && res.unwrap().epoch >= 1u64
            && res.unwrap().active_data_slot <= 1u8
            && spec_active_keyslot_count_v4(res.unwrap().slots@) >= 1
        ),
{
    if !mac_ok_ct {
        return None;
    }
    let ks = match decode_keyslots_v4(buf, expected_slot_bit) {
        Some(k) => k,
        None => return None,
    };
    let (expected_mac, stored_mac) = compute_superblock_v4_mac(buf, k_sb);
    if !ct_eq_32_pure(&expected_mac, &stored_mac) {
        return None;
    }
    proof {
        assert(buf@[624..656] =~= stored_mac@);
    }
    Some(VaultSuperblockV4 {
        epoch: ks.epoch,
        active_data_slot: buf[13],
        tpm_nv_counter: get_u64_le(buf, 24),
        vault_id: ks.vault_id,
        auth_ok_tpm_ctr: ks.auth_ok_tpm_ctr,
        slots: ks.slots,
        dir_siv: copy_fixed_32(buf, 576),
        dir_tag: copy_fixed_16(buf, 608),
    })
}

pub open spec fn pick_active_sb_v4_spec(
    sb_a: Option<VaultSuperblockV4>,
    sb_b: Option<VaultSuperblockV4>,
    min_epoch: u64,
) -> Option<(bool, VaultSuperblockV4)> {
    let a_ok = sb_a.is_some()
        && sb_a.unwrap().epoch >= 1u64
        && sb_a.unwrap().epoch >= min_epoch
        && sb_a.unwrap().active_data_slot <= 1u8;
    let b_ok = sb_b.is_some()
        && sb_b.unwrap().epoch >= 1u64
        && sb_b.unwrap().epoch >= min_epoch
        && sb_b.unwrap().active_data_slot <= 1u8;
    if a_ok && b_ok {
        if sb_a.unwrap().epoch == sb_b.unwrap().epoch {
            None
        } else if sb_a.unwrap().epoch > sb_b.unwrap().epoch {
            Some((true, sb_a.unwrap()))
        } else {
            Some((false, sb_b.unwrap()))
        }
    } else if a_ok {
        Some((true, sb_a.unwrap()))
    } else if b_ok {
        Some((false, sb_b.unwrap()))
    } else {
        None
    }
}

#[inline(never)]
pub fn pick_active_superblock_v4(
    sb_a: Option<VaultSuperblockV4>,
    sb_b: Option<VaultSuperblockV4>,
    min_epoch: u64,
) -> (res: Option<(bool, VaultSuperblockV4)>)
    ensures
        res == pick_active_sb_v4_spec(sb_a, sb_b, min_epoch),
        res.is_some() ==> (res.unwrap().1.epoch >= 1u64 && res.unwrap().1.epoch >= min_epoch),
{
    let a_ok = match sb_a {
        Some(a) => a.epoch >= 1u64 && a.epoch >= min_epoch && a.active_data_slot <= 1u8,
        None => false,
    };
    let b_ok = match sb_b {
        Some(b) => b.epoch >= 1u64 && b.epoch >= min_epoch && b.active_data_slot <= 1u8,
        None => false,
    };
    if a_ok && b_ok {
        let a = sb_a.unwrap();
        let b = sb_b.unwrap();
        if a.epoch == b.epoch {
            None
        } else if a.epoch > b.epoch {
            Some((true, a))
        } else {
            Some((false, b))
        }
    } else if a_ok {
        Some((true, sb_a.unwrap()))
    } else if b_ok {
        Some((false, sb_b.unwrap()))
    } else {
        None
    }
}

/// CoW plan for Vault v4 (alternating `SB_A`/`SB_B` & `DATA_0`/`DATA_1`, `epoch + 1`).
#[inline(never)]
pub fn next_cow_plan_v4(
    active: Option<(bool, u8, u64)>,
    wall: &LbaWall,
) -> (res: Option<CowCommitPlan>)
    ensures
        res.is_some() ==> ({
            let p = res.unwrap();
            let nlb = p.nlb_per_4k as u64;
            &&& p.target_data_slot <= 1u8
            &&& p.new_epoch >= 1u64
            &&& p.target_sb_lba >= wall.first_lba_spec()
            &&& p.target_sb_lba + nlb - 1 <= wall.last_lba_spec()
            &&& p.target_data_lba >= wall.first_lba_spec()
            &&& p.target_data_lba + nlb - 1 <= wall.last_lba_spec()
            &&& match active {
                None => p.target_is_a && p.target_data_slot == 0u8 && p.new_epoch == 1u64,
                Some((is_a, cur_slot, cur_ep)) =>
                    p.target_is_a == !is_a
                    && p.target_data_slot != cur_slot
                    && p.new_epoch == cur_ep + 1u64,
            }
        }),
{
    let sb = wall.sector_bytes();
    let nlb_u16: u16 = if sb == 512u32 { 8u16 } else if sb == 4096u32 { 1u16 } else { return None; };
    let nlb = nlb_u16 as u64;
    let first = wall.first_lba();
    let last = wall.last_lba();
    if last < first || last - first < 4u64 * nlb - 1u64 {
        return None;
    }
    match active {
        None => Some(CowCommitPlan {
            target_is_a: true,
            target_sb_lba: first,
            target_data_slot: 0u8,
            target_data_lba: first + 2u64 * nlb,
            nlb_per_4k: nlb_u16,
            new_epoch: 1u64,
        }),
        Some((active_is_a, cur_slot, cur_ep)) => {
            if cur_slot > 1u8 || cur_ep == 0u64 || cur_ep == u64::MAX {
                return None;
            }
            let target_is_a = !active_is_a;
            let target_slot: u8 = if cur_slot == 0u8 { 1u8 } else { 0u8 };
            let target_sb_lba = if target_is_a { first } else { first + nlb };
            let target_data_lba = if target_slot == 0u8 { first + 2u64 * nlb } else { first + 3u64 * nlb };
            Some(CowCommitPlan {
                target_is_a,
                target_sb_lba,
                target_data_slot: target_slot,
                target_data_lba,
                nlb_per_4k: nlb_u16,
                new_epoch: cur_ep + 1u64,
            })
        }
    }
}

/// Derives Slot 1 Key Encryption Key (`KEK_rec`) from a 256-bit Paper Recovery Key + 32-byte salt
/// + 16-byte `vault_id` via domain-separated HMAC-SHA256 (`64 B <= MAX_HMAC_MSG_LEN`).
#[inline(never)]
pub fn derive_recovery_kek_v4(
    rk_256: &[u8; 32],
    salt: &[u8; 32],
    vault_id: &[u8; 16],
) -> (kek: [u8; 32]) {
    let mut inp = [0u8; 64];
    let tag: [u8; 16] = [
        0x43, 0x72, 0x65, 0x61, 0x74, 0x65, 0x4F, 0x53,
        0x2D, 0x56, 0x34, 0x2D, 0x52, 0x65, 0x63, 0x3A,
    ]; // "CreateOS-V4-Rec:"
    write_fixed_16(&mut inp, 0, &tag);
    write_fixed_32(&mut inp, 16, salt);
    write_fixed_16(&mut inp, 48, vault_id);
    let kek = hmac_sha256_32(rk_256, &inp);
    let mut z: usize = 0;
    while z < 64
        invariant 0 <= z <= 64,
        decreases 64 - z,
    {
        inp[z] = 0u8;
        z = z + 1;
    }
    kek
}

// --- 5c. Crockford Base32 256-Bit Paper Recovery Key (`52` data + `4` checksum = `56` chars) ---

pub open spec fn spec_b32_encode_5bit(v: u8) -> u8 {
    if v < 10u8 { (b'0' + v) as u8 }
    else if v < 18u8 { (b'a' + (v - 10u8)) as u8 }      // a..h (0..7 -> 10..17)
    else if v < 20u8 { (b'j' + (v - 18u8)) as u8 }      // j,k  (18..19)
    else if v < 22u8 { (b'm' + (v - 20u8)) as u8 }      // m,n  (20..21)
    else if v < 27u8 { (b'p' + (v - 22u8)) as u8 }      // p..t (22..26)
    else { (b'v' + (v - 27u8)) as u8 }                  // v..z (27..31)
}

fn b32_encode_5bit(v: u8) -> (ch: u8)
    requires v < 32u8,
    ensures ch == spec_b32_encode_5bit(v),
{
    if v < 10u8 { b'0' + v }
    else if v < 18u8 { b'a' + (v - 10u8) }
    else if v < 20u8 { b'j' + (v - 18u8) }
    else if v < 22u8 { b'm' + (v - 20u8) }
    else if v < 27u8 { b'p' + (v - 22u8) }
    else { b'v' + (v - 27u8) }
}

fn b32_decode_char(ch: u8) -> (val: u8)
    ensures val <= 32u8,
{
    let lo = if ch >= b'A' && ch <= b'Z' { ch + 32u8 } else { ch };
    if lo >= b'0' && lo <= b'9' { lo - b'0' }
    else if lo >= b'a' && lo <= b'h' { 10u8 + (lo - b'a') }
    else if lo >= b'j' && lo <= b'k' { 18u8 + (lo - b'j') }
    else if lo >= b'm' && lo <= b'n' { 20u8 + (lo - b'm') }
    else if lo >= b'p' && lo <= b't' { 22u8 + (lo - b'p') }
    else if lo >= b'v' && lo <= b'z' { 27u8 + (lo - b'v') }
    else { 32u8 }
}

fn recovery_key_csum20(rk: &[u8; 32]) -> (c20: u32)
    ensures c20 < 0x10_0000u32,
{
    let mut msg = [0u8; 40];
    let pfx: [u8; 8] = [0x43, 0x52, 0x52, 0x4B, 0x43, 0x53, 0x56, 0x34]; // "CRRKCSV4"
    let mut i: usize = 0;
    while i < 8
        invariant 0 <= i <= 8,
        decreases 8 - i,
    {
        msg[i] = pfx[i];
        i = i + 1;
    }
    write_fixed_32(&mut msg, 8, rk);
    let d = sha256_bytes(&msg);
    let w = d.words[0];
    let c20 = w & 0x000F_FFFFu32;
    proof {
        assert((w & 0x000F_FFFFu32) < 0x10_0000u32) by (bit_vector);
    }
    c20
}

/// Encodes a 256-bit Paper Recovery Key as 56 Crockford Base32 chars (`52` payload + `4` 20-bit
/// SHA-256 checksum chars; zero `i/l/o/u` ambiguity; fits cleanly in 64-byte `SecretLease`!).
#[inline(never)]
pub fn encode_recovery_key_v4(rk: &[u8; 32]) -> (out: [u8; 56]) {
    let mut out = [0u8; 56];
    let mut idx: usize = 0;
    while idx < 52
        invariant 0 <= idx <= 52,
        decreases 52 - idx,
    {
        let bit_pos: usize = idx * 5;
        let byte_idx: usize = bit_pos / 8;
        let bit_off: u8 = (bit_pos % 8) as u8;
        let b0: u16 = if byte_idx < 32 { rk[byte_idx] as u16 } else { 0u16 };
        let b1: u16 = if byte_idx + 1 < 32 { rk[byte_idx + 1] as u16 } else { 0u16 };
        let combined: u16 = (b0 << 8u16) | b1;
        let shift: u16 = (11u8 - bit_off) as u16;
        let v5: u8 = ((combined >> shift) & 0x1Fu16) as u8;
        proof {
            assert((((combined >> shift) & 0x1Fu16) as u8) < 32u8) by (bit_vector);
        }
        out[idx] = b32_encode_5bit(v5);
        idx = idx + 1;
    }
    let c20 = recovery_key_csum20(rk);
    let mut ci: usize = 0;
    while ci < 4
        invariant 0 <= ci <= 4,
        decreases 4 - ci,
    {
        let shift: u32 = ((3 - ci) * 5) as u32;
        let v5: u8 = ((c20 >> shift) & 0x1Fu32) as u8;
        proof {
            assert((((c20 >> shift) & 0x1Fu32) as u8) < 32u8) by (bit_vector);
        }
        out[52 + ci] = b32_encode_5bit(v5);
        ci = ci + 1;
    }
    out
}

/// Decodes a Crockford Base32 256-bit Paper Recovery Key (ignoring optional `'-'` / `' '`,
/// case-insensitive) and verifies its 20-bit SHA-256 checksum & 4-bit zero padding.
#[inline(never)]
pub fn decode_recovery_key_v4(input: &[u8]) -> (res: Option<[u8; 32]>) {
    let mut syms = [0u8; 56];
    let mut count: usize = 0;
    let mut i: usize = 0;
    while i < input.len()
        invariant
            0 <= i <= input.len(),
            count <= 56,
            forall|k: int| 0 <= k < count as int ==> syms@[k] < 32u8,
        decreases input.len() - i,
    {
        let ch = input[i];
        if ch != b'-' && ch != b' ' {
            if count >= 56 {
                return None;
            }
            let v = b32_decode_char(ch);
            if v >= 32u8 {
                return None;
            }
            syms[count] = v;
            count = count + 1;
        }
        i = i + 1;
    }
    if count != 56 {
        return None;
    }
    // Enforce trailing 4 padding bits of symbol 51 are strictly zero (canonical encoding!).
    if (syms[51] & 0x0Fu8) != 0u8 {
        return None;
    }
    let mut rk = [0u8; 32];
    let mut bit_buf: u32 = 0u32;
    let mut bit_cnt: u8 = 0u8;
    let mut out_pos: usize = 0;
    let mut s: usize = 0;
    while s < 52
        invariant
            0 <= s <= 52,
            bit_cnt <= 12u8,
            out_pos <= 32,
            forall|k: int| 0 <= k < 56 ==> syms@[k] < 32u8,
        decreases 52 - s,
    {
        bit_buf = ((bit_buf & 0xFFFFu32) << 5u32) | (syms[s] as u32);
        bit_cnt = bit_cnt + 5u8;
        if bit_cnt >= 8u8 {
            bit_cnt = bit_cnt - 8u8;
            if out_pos < 32 {
                let sh: u32 = bit_cnt as u32;
                rk[out_pos] = ((bit_buf >> sh) & 0xFFu32) as u8;
                out_pos = out_pos + 1;
            }
        }
        s = s + 1;
    }
    if out_pos != 32 {
        return None;
    }
    let got_c20: u32 = ((syms[52] as u32) << 15u32)
        | ((syms[53] as u32) << 10u32)
        | ((syms[54] as u32) << 5u32)
        | (syms[55] as u32);
    let exp_c20 = recovery_key_csum20(&rk);
    if got_c20 != exp_c20 {
        let mut z: usize = 0;
        while z < 32
            invariant 0 <= z <= 32,
            decreases 32 - z,
        {
            rk[z] = 0u8;
            z = z + 1;
        }
        return None;
    }
    Some(rk)
}

/// Theorem: Last-slot wipe protection — when only 1 active keyslot exists, revocation is impossible.
pub proof fn theorem_v4_last_slot_protected(slots: Seq<VaultKeyslotEntryV4>, idx: int)
    requires spec_active_keyslot_count_v4(slots) <= 1,
    ensures !(idx >= 0 && idx < VAULT_KEYSLOT_COUNT && spec_active_keyslot_count_v4(slots) >= 2),
{
}

/// Theorem: Zero hardware entropy sources can NEVER pass the fail-closed keygen gate.
pub proof fn theorem_zero_hw_entropy_refuses_keygen()
    ensures
        spec_hw_entropy_bits_total(EntropyQuality { uefi_bits: 0u16, cpu_bits: 0u16, tpm_bits: 0u16 }) == 0,
        !(spec_hw_entropy_bits_total(EntropyQuality { uefi_bits: 0u16, cpu_bits: 0u16, tpm_bits: 0u16 }) >= 256),
        spec_hw_entropy_bits_total(EntropyQuality { uefi_bits: 256u16, cpu_bits: 256u16, tpm_bits: 256u16 }) == 768,
{
}

/// Theorem: Equal-epoch `CREATEV4` superblock ties are strictly rejected.
pub proof fn theorem_v4_tie_rejected(a: VaultSuperblockV4, b: VaultSuperblockV4, min_epoch: u64)
    requires
        a.epoch >= 1u64 && a.epoch >= min_epoch && a.active_data_slot <= 1u8,
        b.epoch == a.epoch && b.active_data_slot <= 1u8,
    ensures
        pick_active_sb_v4_spec(Some(a), Some(b), min_epoch).is_none(),
{
}

} // verus!
