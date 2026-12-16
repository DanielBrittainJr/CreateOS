//! CreateOS Microkernel v2 (Phase 2) — Asymmetric Intel VT-d `DMAR1` R/W SLPT
//! (`RxInSlabs` = `WO`, `TxOutSlab` = `RO`, `ProtectedPool` / `VaultSlab` = `P=0`) (`#![no_std]`).
//!
//! Companion crate to frozen `verified/vtd_nvme.rs` (`0`-byte diff on frozen `vtd_nvme.rs`!).
//! Keeps total VT-d table footprint at `20` pages (`+0` extra pages) while carving the LAST
//! `DmaStaging` `2 MiB` slab (`k == count - 1`) as strictly `RO` (`R=1, W=0, SP=1` -> `pa | 0x81`)
//! for encrypted NVMe WRITE payloads (`TxOutSlab`), keeping slabs `0..count - 1` strictly `WO`
//! (`R=0, W=1, SP=1` -> `pa | 0x82`) for NVMe READ completions (`RxInSlabs`), and proving EVERY
//! `ProtectedPool` / `VaultSlab` page maps to `0` (`P=0`)!
//!
//! Zero `unsafe`, zero `std`, zero floats, zero SIMD, zero `assume`/`admit`/`external_body`.
//! Gate 8 compliant: ZERO `requires` on any `pub` exec `fn`; ZERO `pub` fields on `type_invariant` structs.
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

extern crate vtd;
extern crate huge_pool;

use huge_pool::{HugePool, PoolZone, LIMIT};
use vstd::prelude::*;

verus! {

pub const SLAB_2M: u64 = 2_097_152u64;
pub const SLPT_2M_RO_BITS: u64 = 129u64; // 0x81 = SP(bit7) | R(bit0)
pub const SLPT_2M_WO_BITS: u64 = 130u64; // 0x82 = SP(bit7) | W(bit1)
pub const SLPT_4K_RO_BITS: u64 = 1u64;   // R=1, W=0
pub const SLPT_4K_WO_BITS: u64 = 2u64;   // R=0, W=1

pub fn encode_slpt_leaf_2m_ro(pa: u64) -> (r: Option<u64>)
    ensures
        r.is_some() == (pa != 0u64 && pa < LIMIT && (pa & 2_097_151u64) == 0u64),
        r.is_some() ==> (
            (r.unwrap() & !2_097_151u64) == pa
            && (r.unwrap() & 2_097_151u64) == SLPT_2M_RO_BITS
            && (r.unwrap() & 3u64) == 1u64
            && r.unwrap() == pa + SLPT_2M_RO_BITS
        ),
{
    if pa == 0u64 || pa >= LIMIT || (pa & 2_097_151u64) != 0u64 {
        return None;
    }
    let word = pa | SLPT_2M_RO_BITS;
    assert(
        (pa & 2_097_151u64 == 0u64) ==> (
            ((pa | 129u64) & !2_097_151u64) == pa
            && ((pa | 129u64) & 2_097_151u64) == 129u64
            && ((pa | 129u64) & 3u64) == 1u64
            && (pa | 129u64) == add(pa, 129u64)
        )
    ) by (bit_vector);
    Some(word)
}

pub fn audit_slpt_leaf_2m_ro(word: u64, pa: u64) -> (ok: bool)
    ensures
        ok <==> (
            pa != 0u64 && pa < LIMIT && (pa & 2_097_151u64) == 0u64
            && (word & !2_097_151u64) == pa
            && (word & 2_097_151u64) == SLPT_2M_RO_BITS
            && (word & 3u64) == 1u64
            && word == pa + SLPT_2M_RO_BITS
        ),
{
    match encode_slpt_leaf_2m_ro(pa) {
        Some(expected) => word == expected,
        None => false,
    }
}

pub fn encode_slpt_leaf_2m_wo(pa: u64) -> (r: Option<u64>)
    ensures
        r.is_some() == (pa != 0u64 && pa < LIMIT && (pa & 2_097_151u64) == 0u64),
        r.is_some() ==> (
            (r.unwrap() & !2_097_151u64) == pa
            && (r.unwrap() & 2_097_151u64) == SLPT_2M_WO_BITS
            && (r.unwrap() & 3u64) == 2u64
            && r.unwrap() == pa + SLPT_2M_WO_BITS
        ),
{
    if pa == 0u64 || pa >= LIMIT || (pa & 2_097_151u64) != 0u64 {
        return None;
    }
    let word = pa | SLPT_2M_WO_BITS;
    assert(
        (pa & 2_097_151u64 == 0u64) ==> (
            ((pa | 130u64) & !2_097_151u64) == pa
            && ((pa | 130u64) & 2_097_151u64) == 130u64
            && ((pa | 130u64) & 3u64) == 2u64
            && (pa | 130u64) == add(pa, 130u64)
        )
    ) by (bit_vector);
    Some(word)
}

pub fn audit_slpt_leaf_2m_wo(word: u64, pa: u64) -> (ok: bool)
    ensures
        ok <==> (
            pa != 0u64 && pa < LIMIT && (pa & 2_097_151u64) == 0u64
            && (word & !2_097_151u64) == pa
            && (word & 2_097_151u64) == SLPT_2M_WO_BITS
            && (word & 3u64) == 2u64
            && word == pa + SLPT_2M_WO_BITS
        ),
{
    match encode_slpt_leaf_2m_wo(pa) {
        Some(expected) => word == expected,
        None => false,
    }
}

pub open spec fn is_rx_in_slot(base: u64, count: usize, slot: u64) -> bool {
    (count == 4 || count == 8)
        && (slot as int) >= (base as int) + (SLAB_2M as int)
        && (slot as int) < (base as int) + (count as int) * (SLAB_2M as int)
        && (slot % SLAB_2M == 0u64)
}

pub open spec fn is_tx_out_slot(base: u64, count: usize, slot: u64) -> bool {
    (count == 4 || count == 8)
        && (slot as int) == (base as int) + (count as int) * (SLAB_2M as int)
        && (slot % SLAB_2M == 0u64)
}

pub open spec fn queue_input_rw(j: int) -> bool {
    j == 0 || j == 2 || (4 <= j && j < 20)
}

/// Canonical asymmetric DMAR1 SLPT leaf predicate:
///   - `RxInSlabs` (`base + 2M .. base + count * 2M`): strictly `WO` (`slot | 0x82`)
///   - `TxOutSlab` (`base + count * 2M`): strictly `RO` (`slot | 0x81`)
///   - `QueueSlab` (`base .. base + 21*4K`): `RO` for SQ/PRP lists, `WO` for CQ/Identify
///   - Everything else (`ProtectedPool`, `VaultSlab`, kernel, UEFI): **`0` (`P=0`)!**
pub open spec fn leaf_rw_ok(base: u64, count: usize, slot: u64, large: bool, w: u64) -> bool {
    if large {
        if is_rx_in_slot(base, count, slot) {
            w == slot + SLPT_2M_WO_BITS && (w & 3u64) == 2u64 && (w & !2_097_151u64) == slot
        } else if is_tx_out_slot(base, count, slot) {
            w == slot + SLPT_2M_RO_BITS && (w & 3u64) == 1u64 && (w & !2_097_151u64) == slot
        } else {
            w == 0u64
        }
    } else {
        if (base as int) <= (slot as int) && (slot as int) < (base as int) + 21 * 4096 && slot % 4096u64 == 0u64 {
            let bits: u64 = if queue_input_rw(((slot as int) - (base as int)) / 4096) { SLPT_4K_RO_BITS } else { SLPT_4K_WO_BITS };
            w == slot + bits && (w & 4095u64) == bits && (w & !4095u64) == slot
        } else {
            w == 0u64
        }
    }
}

pub fn encode_leaf_rw(base: u64, count: usize, slot: u64, large: bool) -> (res: Option<u64>)
    ensures
        res.is_some() ==> leaf_rw_ok(base, count, slot, large, res.unwrap()),
{
    if base == 0u64 || base >= LIMIT || (base % SLAB_2M) != 0u64 || (count != 4 && count != 8) {
        return None;
    }
    let rx_end = match base.checked_add((count as u64) * SLAB_2M) {
        Some(v) if v < LIMIT => v,
        _ => return None,
    };
    if large {
        let rx_start = base + SLAB_2M;
        if slot >= rx_start && slot < rx_end && (slot % SLAB_2M) == 0u64 {
            encode_slpt_leaf_2m_wo(slot)
        } else if slot == rx_end && (slot % SLAB_2M) == 0u64 {
            encode_slpt_leaf_2m_ro(slot)
        } else {
            Some(0u64)
        }
    } else {
        if slot >= base && slot < base + 21u64 * 4096u64 && (slot % 4096u64) == 0u64 {
            let j = (slot - base) / 4096u64;
            let bits: u64 = if j == 0u64 || j == 2u64 || (j >= 4u64 && j < 20u64) { 1u64 } else { 2u64 };
            if slot == 0u64 || slot >= LIMIT {
                return None;
            }
            let w = slot | bits;
            assert(
                (slot & 4095u64 == 0u64 && (bits == 1u64 || bits == 2u64)) ==> (
                    ((slot | bits) & !4095u64) == slot
                    && ((slot | bits) & 4095u64) == bits
                    && (slot | bits) == add(slot, bits)
                )
            ) by (bit_vector);
            assert(slot % 4096u64 == 0u64 ==> (slot & 4095u64) == 0u64) by (bit_vector);
            assert((j as int) == ((slot as int) - (base as int)) / 4096);
            Some(w)
        } else {
            Some(0u64)
        }
    }
}

pub fn audit_leaf_rw(base: u64, count: usize, slot: u64, large: bool, w: u64) -> (ok: bool)
    ensures
        ok ==> leaf_rw_ok(base, count, slot, large, w),
{
    match encode_leaf_rw(base, count, slot, large) {
        Some(expected) => w == expected,
        None => false,
    }
}

/// Top-Level Asymmetry Theorem:
/// Under `leaf_rw_ok`, NO `2 MiB` DMA leaf is EVER both readable and writable (`(w & 3) != 3`),
/// `TxOutSlab` is strictly NVMe-`RO` (`(w & 3) == 1`), and `RxInSlabs` are strictly NVMe-`WO` (`(w & 3) == 2`)!
pub proof fn theorem_tx_rx_strictly_asymmetric(base: u64, count: usize, slot: u64, w: u64)
    requires
        leaf_rw_ok(base, count, slot, true, w),
    ensures
        is_tx_out_slot(base, count, slot) ==> ((w & 3u64) == 1u64),
        is_rx_in_slot(base, count, slot) ==> ((w & 3u64) == 2u64),
        (w & 3u64) != 3u64,
{
    assert((0u64 & 3u64) == 0u64) by (bit_vector);
}

/// Top-Level ProtectedPool / VaultSlab Zero-DMA Theorem:
/// Every `ProtectedPool` / `VaultSlab` slab (`k >= count`, `pa == base + (k + 1) * 2 MiB`)
/// maps to `0` (`P=0`) in `DMAR1` — NVMe DMA can NEVER read or write plaintext Vault/Argon2id RAM!
pub proof fn theorem_protected_pool_unmapped_in_dmar1(
    pool: HugePool,
    base: u64,
    count: usize,
    k: usize,
    w: u64,
)
    requires
        count == 4 || count == 8,
        base % SLAB_2M == 0u64,
        k < pool.size(),
        pool.base_at(k) == base + ((k + 1) as u64) * SLAB_2M,
        (pool.zone_at(k) == PoolZone::DmaStaging) == (k < count),
        pool.zone_at(k) == PoolZone::ProtectedPool,
        leaf_rw_ok(base, count, pool.base_at(k), true, w),
    ensures
        w == 0u64,
{
    assert(k >= count);
    let slot = pool.base_at(k);
    assert((slot as int) >= (base as int) + ((count + 1) as int) * (SLAB_2M as int));
    assert(!is_rx_in_slot(base, count, slot));
    assert(!is_tx_out_slot(base, count, slot));
}

pub proof fn lemma_vtd_nvme_rw_non_vacuous()
    ensures (SLPT_2M_RO_BITS & 3u64) == 1u64 && (SLPT_2M_WO_BITS & 3u64) == 2u64,
{
    assert((129u64 & 3u64) == 1u64 && (130u64 & 3u64) == 2u64) by (bit_vector);
}

} // verus!
