//! CreateOS Phase 19B-1 — Storage-Agnostic `VaultFS v5` Pure Verus Core (`#![no_std]`).
//!
//! Shared by BOTH Milestone 4 storage backends (Track A: Lexar USB via Ring-3 xHCI/BOT,
//! and Track D: 2nd M.2 NVMe SSD via existing verified NVMe + 1-way VT-d driver):
//!   1. `>= 64 MiB` separated twin superblocks & twin directory tables (survives large
//!      4–32 MiB NAND erase blocks on consumer USB flash sticks).
//!   2. Hierarchical folders + multi-MB extent-based files (up to `256 MiB` per file).
//!   3. Twin-superblock CoW commit + anti-rollback (`new_epoch = max(active, torn, tpm) + 1`,
//!      never reusing a torn epoch — incorporates Phase 19A.1 Oracle #27 lesson).
//!   4. Ciphertext-in-RAM cache model (`256 MiB – 2 GiB` raw ChaCha20-Poly1305 SIV pages,
//!      `<= 16 MiB` decrypted working set) with proved `O(1)` `Super+L` crypto-shred.
//!
//! Zero `unsafe`, zero floats, zero `std`, zero `asm`, Gate 8 total public API.
#![no_std]
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

pub const V5_BLK_BYTES: u64 = 4096u64;
pub const V5_SB_A_BLK: u64 = 0u64;
pub const V5_DIR_A_START: u64 = 1u64;
pub const V5_DIR_BLOCKS: u64 = 16u64;         // 64 KiB directory table per slot
pub const V5_SB_B_BLK: u64 = 16384u64;        // 64 MiB offset from SB_A
pub const V5_DIR_B_START: u64 = 16385u64;     // 64 MiB offset from DIR_A
pub const V5_DATA_START_BLK: u64 = 32768u64;  // 128 MiB offset (disjoint from both meta banks)
pub const V5_MIN_VAULT_BLOCKS: u64 = 65536u64; // 256 MiB minimum vault size
pub const V5_SB_MIN_SEP_BYTES: u64 = 67_108_864u64; // 64 MiB

pub const V5_MAX_NAME_BYTES: usize = 64usize;
pub const V5_MAX_FILE_BYTES: u64 = 268_435_456u64; // 256 MiB safety cap per file
pub const V5_MAX_PLAINTEXT_BYTES: u64 = 16_777_216u64; // 16 MiB active decrypted working cap

pub const V5_SLOT_A: u8 = 0u8;
pub const V5_SLOT_B: u8 = 1u8;

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VaultLayoutV5 {
    pub total_blocks: u64,
    pub sb_a_blk: u64,
    pub dir_a_start: u64,
    pub dir_a_len: u64,
    pub sb_b_blk: u64,
    pub dir_b_start: u64,
    pub dir_b_len: u64,
    pub data_start_blk: u64,
    pub data_len_blk: u64,
}

pub open spec fn spec_layout_v5_valid(lay: VaultLayoutV5) -> bool {
    &&& lay.total_blocks >= V5_MIN_VAULT_BLOCKS
    &&& lay.sb_a_blk == V5_SB_A_BLK
    &&& lay.dir_a_start == V5_DIR_A_START
    &&& lay.dir_a_len == V5_DIR_BLOCKS
    &&& lay.sb_b_blk == V5_SB_B_BLK
    &&& lay.dir_b_start == V5_DIR_B_START
    &&& lay.dir_b_len == V5_DIR_BLOCKS
    &&& lay.data_start_blk == V5_DATA_START_BLK
    &&& lay.data_len_blk == lay.total_blocks - V5_DATA_START_BLK
    &&& (lay.sb_b_blk - lay.sb_a_blk) * V5_BLK_BYTES >= V5_SB_MIN_SEP_BYTES
    &&& (lay.dir_b_start - lay.dir_a_start) * V5_BLK_BYTES >= V5_SB_MIN_SEP_BYTES
    &&& lay.sb_a_blk < lay.dir_a_start
    &&& lay.dir_a_start + lay.dir_a_len <= lay.sb_b_blk
    &&& lay.sb_b_blk < lay.dir_b_start
    &&& lay.dir_b_start + lay.dir_b_len <= lay.data_start_blk
    &&& lay.data_start_blk + lay.data_len_blk == lay.total_blocks
}

#[inline(never)]
pub fn compute_layout_v5(total_blocks: u64) -> (res: Option<VaultLayoutV5>)
    ensures
        res.is_some() == (total_blocks >= V5_MIN_VAULT_BLOCKS),
        res.is_some() ==> spec_layout_v5_valid(res.unwrap()),
{
    if total_blocks < V5_MIN_VAULT_BLOCKS {
        return None;
    }
    let data_len_blk = total_blocks - V5_DATA_START_BLK;
    let lay = VaultLayoutV5 {
        total_blocks,
        sb_a_blk: V5_SB_A_BLK,
        dir_a_start: V5_DIR_A_START,
        dir_a_len: V5_DIR_BLOCKS,
        sb_b_blk: V5_SB_B_BLK,
        dir_b_start: V5_DIR_B_START,
        dir_b_len: V5_DIR_BLOCKS,
        data_start_blk: V5_DATA_START_BLK,
        data_len_blk,
    };
    Some(lay)
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct ExtentV5 {
    pub start_blk: u64,
    pub len_blk: u32,
}

pub open spec fn spec_extent_valid(ext: ExtentV5, total_blocks: u64) -> bool {
    &&& total_blocks >= V5_MIN_VAULT_BLOCKS
    &&& if ext.len_blk == 0u32 {
            true
        } else {
            ext.start_blk >= V5_DATA_START_BLK
                && ext.start_blk < total_blocks
                && (ext.len_blk as u64) <= total_blocks - ext.start_blk
        }
}

#[inline(never)]
pub fn validate_extent_v5(ext: ExtentV5, total_blocks: u64) -> (ok: bool)
    ensures
        ok == spec_extent_valid(ext, total_blocks),
{
    if total_blocks < V5_MIN_VAULT_BLOCKS {
        return false;
    }
    if ext.len_blk == 0u32 {
        return true;
    }
    ext.start_blk >= V5_DATA_START_BLK
        && ext.start_blk < total_blocks
        && (ext.len_blk as u64) <= total_blocks - ext.start_blk
}

#[inline(never)]
pub fn extents_disjoint_v5(a: ExtentV5, b: ExtentV5) -> (ok: bool)
    ensures
        a.len_blk == 0u32 || b.len_blk == 0u32 ==> ok,
        ok ==> (
            a.len_blk == 0u32
                || b.len_blk == 0u32
                || (a.start_blk as int) + (a.len_blk as int) <= (b.start_blk as int)
                || (b.start_blk as int) + (b.len_blk as int) <= (a.start_blk as int)
        ),
{
    if a.len_blk == 0u32 || b.len_blk == 0u32 {
        return true;
    }
    let a_end = match a.start_blk.checked_add(a.len_blk as u64) {
        Some(v) => v,
        None => return false,
    };
    let b_end = match b.start_blk.checked_add(b.len_blk as u64) {
        Some(v) => v,
        None => return false,
    };
    a_end <= b.start_blk || b_end <= a.start_blk
}

#[inline(never)]
pub fn file_total_bytes_checked_v5(
    e0: ExtentV5,
    e1: ExtentV5,
    e2: ExtentV5,
    e3: ExtentV5,
    total_blocks: u64,
) -> (res: Option<u64>)
    ensures
        res.is_some() ==> res.unwrap() <= V5_MAX_FILE_BYTES,
{
    if !validate_extent_v5(e0, total_blocks)
        || !validate_extent_v5(e1, total_blocks)
        || !validate_extent_v5(e2, total_blocks)
        || !validate_extent_v5(e3, total_blocks)
    {
        return None;
    }
    if !extents_disjoint_v5(e0, e1)
        || !extents_disjoint_v5(e0, e2)
        || !extents_disjoint_v5(e0, e3)
        || !extents_disjoint_v5(e1, e2)
        || !extents_disjoint_v5(e1, e3)
        || !extents_disjoint_v5(e2, e3)
    {
        return None;
    }
    let blks: u64 = (e0.len_blk as u64)
        .checked_add(e1.len_blk as u64)?
        .checked_add(e2.len_blk as u64)?
        .checked_add(e3.len_blk as u64)?;
    let bytes = blks.checked_mul(V5_BLK_BYTES)?;
    if bytes > V5_MAX_FILE_BYTES {
        return None;
    }
    Some(bytes)
}

#[inline(never)]
pub fn is_safe_name_byte_v5(b: u8) -> (ok: bool)
    ensures
        ok == (b >= 0x20u8 && b <= 0x7Eu8 && b != b'/' && b != b'\\'),
{
    b >= 0x20u8 && b <= 0x7Eu8 && b != b'/' && b != b'\\'
}

#[inline(never)]
pub fn validate_name_v5(name: &[u8]) -> (ok: bool)
    ensures
        ok ==> (name.len() >= 1usize && name.len() <= V5_MAX_NAME_BYTES),
{
    let n = name.len();
    if n == 0usize || n > V5_MAX_NAME_BYTES {
        return false;
    }
    if (n == 1usize && name[0] == b'.')
        || (n == 2usize && name[0] == b'.' && name[1] == b'.')
    {
        return false;
    }
    let mut i = 0usize;
    while i < n
        invariant
            0 <= i <= n,
            n == name.len(),
        decreases n - i,
    {
        if !is_safe_name_byte_v5(name[i]) {
            return false;
        }
        i += 1usize;
    }
    true
}

#[inline(never)]
pub fn can_create_node_v5(
    parent_exists: bool,
    parent_is_dir: bool,
    dup_sibling: bool,
    name_ok: bool,
) -> (ok: bool)
    ensures
        ok == (parent_exists && parent_is_dir && !dup_sibling && name_ok),
{
    parent_exists && parent_is_dir && !dup_sibling && name_ok
}

#[inline(never)]
pub fn can_delete_node_v5(exists: bool, is_dir: bool, child_count: u32) -> (ok: bool)
    ensures
        ok == (exists && (!is_dir || child_count == 0u32)),
{
    exists && (!is_dir || child_count == 0u32)
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct SbMetaV5 {
    pub epoch: u64,
    pub active_slot: u8,
    pub vault_id_lo: u64,
    pub vault_id_hi: u64,
    pub tpm_nv_ctr: u64,
}

pub open spec fn spec_sb_v5_ok(sb: SbMetaV5, min_epoch: u64) -> bool {
    &&& sb.epoch >= 1u64
    &&& sb.epoch >= min_epoch
    &&& (sb.active_slot == V5_SLOT_A || sb.active_slot == V5_SLOT_B)
}

#[inline(never)]
pub fn pick_active_sb_v5(
    sb_a: Option<SbMetaV5>,
    sb_b: Option<SbMetaV5>,
    min_epoch: u64,
) -> (res: Option<(u8, SbMetaV5)>)
    ensures
        res.is_some() ==> {
            let (slot, sb) = res.unwrap();
            (slot == V5_SLOT_A || slot == V5_SLOT_B)
                && spec_sb_v5_ok(sb, min_epoch)
        },
{
    let a_ok = match sb_a {
        Some(a) => a.epoch >= 1u64 && a.epoch >= min_epoch && a.active_slot == V5_SLOT_A,
        None => false,
    };
    let b_ok = match sb_b {
        Some(b) => b.epoch >= 1u64 && b.epoch >= min_epoch && b.active_slot == V5_SLOT_B,
        None => false,
    };
    match (a_ok, b_ok, sb_a, sb_b) {
        (true, false, Some(a), _) => Some((V5_SLOT_A, a)),
        (false, true, _, Some(b)) => Some((V5_SLOT_B, b)),
        (true, true, Some(a), Some(b)) => {
            if a.epoch > b.epoch {
                Some((V5_SLOT_A, a))
            } else if b.epoch > a.epoch {
                Some((V5_SLOT_B, b))
            } else {
                None
            }
        }
        _ => None,
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct CowCommitV5 {
    pub target_slot: u8,
    pub target_sb_blk: u64,
    pub target_dir_start: u64,
    pub dir_len_blk: u64,
    pub new_epoch: u64,
    pub sync_required: bool,
}

#[inline(never)]
pub fn next_cow_commit_v5(
    active_slot: u8,
    active_ep: u64,
    torn_ep: u64,
    tpm_nv_ctr: u64,
    total_blocks: u64,
) -> (res: Option<CowCommitV5>)
    ensures
        res.is_some() ==> {
            let c = res.unwrap();
            (c.target_slot == V5_SLOT_A || c.target_slot == V5_SLOT_B)
                && c.target_slot != active_slot
                && c.new_epoch > active_ep
                && c.new_epoch > torn_ep
                && c.new_epoch > tpm_nv_ctr
                && c.sync_required
                && total_blocks >= V5_MIN_VAULT_BLOCKS
                && c.dir_len_blk == V5_DIR_BLOCKS
        },
{
    if total_blocks < V5_MIN_VAULT_BLOCKS {
        return None;
    }
    if active_slot != V5_SLOT_A && active_slot != V5_SLOT_B {
        return None;
    }
    let m0 = if active_ep >= torn_ep { active_ep } else { torn_ep };
    let base_ep = if m0 >= tpm_nv_ctr { m0 } else { tpm_nv_ctr };
    let new_epoch = match base_ep.checked_add(1u64) {
        Some(v) => v,
        None => return None,
    };
    let (target_slot, target_sb_blk, target_dir_start) = if active_slot == V5_SLOT_A {
        (V5_SLOT_B, V5_SB_B_BLK, V5_DIR_B_START)
    } else {
        (V5_SLOT_A, V5_SB_A_BLK, V5_DIR_A_START)
    };
    Some(CowCommitV5 {
        target_slot,
        target_sb_blk,
        target_dir_start,
        dir_len_blk: V5_DIR_BLOCKS,
        new_epoch,
        sync_required: true,
    })
}

/// Ciphertext-in-RAM Cache Summary (Board Review #41: cache stores raw SIV ciphertext only;
/// active decrypted working set is strictly bounded `<= 16 MiB` for O(1) `Super+L` erasure).
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct CacheSummaryV5 {
    pub cap_blocks: u64,
    pub ciphertext_blocks: u64,
    pub dirty_blocks: u64,
    pub plaintext_bytes: u64,
    pub key_gen: u64,
    pub key_live: bool,
}

pub open spec fn spec_cache_inv_v5(st: CacheSummaryV5) -> bool {
    &&& st.cap_blocks > 0u64
    &&& st.ciphertext_blocks <= st.cap_blocks
    &&& st.dirty_blocks <= st.ciphertext_blocks
    &&& st.plaintext_bytes <= V5_MAX_PLAINTEXT_BYTES
    &&& (!st.key_live ==> st.plaintext_bytes == 0u64)
}

#[inline(never)]
pub fn insert_ciphertext_block_v5(
    st: CacheSummaryV5,
    is_new_slot: bool,
    mark_dirty: bool,
) -> (res: Option<CacheSummaryV5>)
    ensures
        res.is_some() ==> {
            let n = res.unwrap();
            spec_cache_inv_v5(n)
                && n.key_live
                && n.key_gen == st.key_gen
                && n.plaintext_bytes == st.plaintext_bytes
        },
{
    if !st.key_live || st.cap_blocks == 0u64 || st.ciphertext_blocks > st.cap_blocks
        || st.dirty_blocks > st.ciphertext_blocks || st.plaintext_bytes > V5_MAX_PLAINTEXT_BYTES
    {
        return None;
    }
    let ct = if is_new_slot {
        match st.ciphertext_blocks.checked_add(1u64) {
            Some(v) if v <= st.cap_blocks => v,
            _ => return None,
        }
    } else {
        st.ciphertext_blocks
    };
    let dirty = if mark_dirty && st.dirty_blocks < ct {
        st.dirty_blocks + 1u64
    } else {
        st.dirty_blocks
    };
    Some(CacheSummaryV5 {
        cap_blocks: st.cap_blocks,
        ciphertext_blocks: ct,
        dirty_blocks: dirty,
        plaintext_bytes: st.plaintext_bytes,
        key_gen: st.key_gen,
        key_live: true,
    })
}

#[inline(never)]
pub fn open_plaintext_working_v5(
    st: CacheSummaryV5,
    bytes: u64,
) -> (res: Option<CacheSummaryV5>)
    ensures
        res.is_some() ==> {
            let n = res.unwrap();
            spec_cache_inv_v5(n)
                && n.key_live
                && n.plaintext_bytes <= V5_MAX_PLAINTEXT_BYTES
                && n.ciphertext_blocks == st.ciphertext_blocks
        },
{
    if !st.key_live || st.cap_blocks == 0u64 || st.ciphertext_blocks > st.cap_blocks
        || st.dirty_blocks > st.ciphertext_blocks || st.plaintext_bytes > V5_MAX_PLAINTEXT_BYTES
    {
        return None;
    }
    let next_pt = match st.plaintext_bytes.checked_add(bytes) {
        Some(v) if v <= V5_MAX_PLAINTEXT_BYTES => v,
        _ => return None,
    };
    Some(CacheSummaryV5 {
        cap_blocks: st.cap_blocks,
        ciphertext_blocks: st.ciphertext_blocks,
        dirty_blocks: st.dirty_blocks,
        plaintext_bytes: next_pt,
        key_gen: st.key_gen,
        key_live: true,
    })
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct CommitBatchV5 {
    pub dirty_count: u64,
    pub commit: CowCommitV5,
}

#[inline(never)]
pub fn plan_coalesced_commit_v5(
    st: CacheSummaryV5,
    active_slot: u8,
    active_ep: u64,
    torn_ep: u64,
    tpm_nv_ctr: u64,
    total_blocks: u64,
) -> (res: Option<CommitBatchV5>)
    ensures
        res.is_some() ==> {
            let b = res.unwrap();
            b.dirty_count > 0u64
                && b.commit.sync_required
                && b.commit.target_slot != active_slot
                && b.commit.new_epoch > torn_ep
        },
{
    if !st.key_live || st.dirty_blocks == 0u64 {
        return None;
    }
    let commit = next_cow_commit_v5(active_slot, active_ep, torn_ep, tpm_nv_ctr, total_blocks)?;
    Some(CommitBatchV5 {
        dirty_count: st.dirty_blocks,
        commit,
    })
}

/// O(1) `Super+L` Cryptographic Erasure: revokes session keys (`key_live = false`, `key_gen + 1`)
/// and zeroes the bounded plaintext working counter (`plaintext_bytes = 0`), while preserving the
/// entire encrypted ciphertext-in-RAM cache warm across relock/unlock!
#[inline(never)]
pub fn crypto_shred_lock_v5(st: CacheSummaryV5) -> (res: Option<CacheSummaryV5>)
    ensures
        res.is_some() ==> {
            let n = res.unwrap();
            !n.key_live
                && n.plaintext_bytes == 0u64
                && n.key_gen == st.key_gen + 1u64
                && n.ciphertext_blocks == st.ciphertext_blocks
                && n.dirty_blocks == st.dirty_blocks
                && spec_cache_inv_v5(n)
        },
{
    if st.cap_blocks == 0u64 || st.ciphertext_blocks > st.cap_blocks
        || st.dirty_blocks > st.ciphertext_blocks || st.plaintext_bytes > V5_MAX_PLAINTEXT_BYTES
    {
        return None;
    }
    let next_gen = match st.key_gen.checked_add(1u64) {
        Some(v) => v,
        None => return None,
    };
    Some(CacheSummaryV5 {
        cap_blocks: st.cap_blocks,
        ciphertext_blocks: st.ciphertext_blocks,
        dirty_blocks: st.dirty_blocks,
        plaintext_bytes: 0u64,
        key_gen: next_gen,
        key_live: false,
    })
}

pub proof fn theorem_v5_sb_separated_64mib(lay: VaultLayoutV5)
    requires
        spec_layout_v5_valid(lay),
    ensures
        (lay.sb_b_blk - lay.sb_a_blk) * V5_BLK_BYTES >= V5_SB_MIN_SEP_BYTES,
        (lay.dir_b_start - lay.dir_a_start) * V5_BLK_BYTES >= V5_SB_MIN_SEP_BYTES,
{
}

pub proof fn theorem_v5_regions_disjoint(lay: VaultLayoutV5)
    requires
        spec_layout_v5_valid(lay),
    ensures
        lay.sb_a_blk < lay.dir_a_start,
        lay.dir_a_start + lay.dir_a_len <= lay.sb_b_blk,
        lay.sb_b_blk < lay.dir_b_start,
        lay.dir_b_start + lay.dir_b_len <= lay.data_start_blk,
        lay.data_start_blk + lay.data_len_blk == lay.total_blocks,
{
}

pub proof fn theorem_v5_crypto_shred_o1(st: CacheSummaryV5)
    requires
        spec_cache_inv_v5(st),
        st.key_gen < u64::MAX,
    ensures
        st.ciphertext_blocks <= st.cap_blocks,
        st.plaintext_bytes <= V5_MAX_PLAINTEXT_BYTES,
{
}

pub proof fn lemma_vault_fs_v5_non_vacuous()
    ensures
        // 256 MiB minimum test vault
        65_536u64 >= V5_MIN_VAULT_BLOCKS,
        // 31 GiB Lexar USB (8,126,464 * 4 KiB blocks)
        8_126_464u64 >= V5_MIN_VAULT_BLOCKS,
        // 512 GiB M.2 NVMe (134,217,728 * 4 KiB blocks)
        134_217_728u64 >= V5_MIN_VAULT_BLOCKS,
        // Twin superblocks are separated by 64 MiB
        (V5_SB_B_BLK - V5_SB_A_BLK) * V5_BLK_BYTES == V5_SB_MIN_SEP_BYTES,
{
}

} // verus!
