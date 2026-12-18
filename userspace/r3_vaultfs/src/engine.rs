//! CreateOS Phase 19B-2 — `#![forbid(unsafe_code)]` Ring-3 `VaultFS v5` Service Engine.
//!
//! Mirrors `verified/vault_fs_v5.rs` (`39` Verus proofs, `5/5` Z3 seeds) 1-for-1 in pure
//! scalar `#![no_std]` Rust (zero panics, zero `core::fmt`, zero SSE2, zero heap).
#![forbid(unsafe_code)]

pub const CMD_TOTAL_BYTES: usize = 256;
pub const OUT_TOTAL_BYTES: usize = 128;

pub const V5_BLK_BYTES: u64 = 4096;
pub const V5_SB_A_BLK: u64 = 0;
pub const V5_DIR_A_START: u64 = 1;
pub const V5_DIR_BLOCKS: u64 = 16;
pub const V5_SB_B_BLK: u64 = 16384;
pub const V5_DIR_B_START: u64 = 16385;
pub const V5_DATA_START_BLK: u64 = 32768;
pub const V5_MIN_VAULT_BLOCKS: u64 = 65536;
pub const V5_MAX_NAME_BYTES: usize = 64;
pub const V5_MAX_FILE_BYTES: u64 = 268_435_456;
pub const V5_MAX_PLAINTEXT_BYTES: u64 = 16_777_216;
pub const V5_SLOT_A: u8 = 0;
pub const V5_SLOT_B: u8 = 1;

pub const OP_LAYOUT_INIT: u32 = 0;
pub const OP_NEXT_COW_COMMIT: u32 = 1;
pub const OP_CHECK_FILE_EXTENTS: u32 = 2;
pub const OP_CHECK_DELETE_NODE: u32 = 3;
pub const OP_CACHE_INSERT_CT: u32 = 4;
pub const OP_CACHE_OPEN_PT: u32 = 5;
pub const OP_CACHE_PLAN_COMMIT: u32 = 6;
pub const OP_CRYPTO_SHRED_LOCK: u32 = 7;

pub const ST_OK: u32 = 0;
pub const ST_ERR_BAD_OP: u32 = 1;
pub const ST_ERR_BOUNDS: u32 = 2;
pub const ST_ERR_NAME: u32 = 3;
pub const ST_ERR_NONEMPTY_DIR: u32 = 4;
pub const ST_ERR_CACHE: u32 = 5;
pub const ST_ERR_KEY_REVOKED: u32 = 6;

#[inline(always)]
fn r_u8(buf: &[u8], off: usize) -> u8 {
    buf.get(off).copied().unwrap_or(0)
}

#[inline(always)]
fn r_u32(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([
        r_u8(buf, off),
        r_u8(buf, off.wrapping_add(1)),
        r_u8(buf, off.wrapping_add(2)),
        r_u8(buf, off.wrapping_add(3)),
    ])
}

#[inline(always)]
fn r_u64(buf: &[u8], off: usize) -> u64 {
    let lo = r_u32(buf, off) as u64;
    let hi = r_u32(buf, off.wrapping_add(4)) as u64;
    lo | (hi << 32)
}

#[inline(always)]
fn w_u8(buf: &mut [u8], off: usize, v: u8) {
    if let Some(slot) = buf.get_mut(off) {
        *slot = v;
    }
}

#[inline(always)]
fn w_u32(buf: &mut [u8], off: usize, v: u32) {
    let b = v.to_le_bytes();
    w_u8(buf, off, b[0]);
    w_u8(buf, off.wrapping_add(1), b[1]);
    w_u8(buf, off.wrapping_add(2), b[2]);
    w_u8(buf, off.wrapping_add(3), b[3]);
}

#[inline(always)]
fn w_u64(buf: &mut [u8], off: usize, v: u64) {
    w_u32(buf, off, v as u32);
    w_u32(buf, off.wrapping_add(4), (v >> 32) as u32);
}

#[inline(always)]
fn extent_valid(start_blk: u64, len_blk: u32, total_blocks: u64) -> bool {
    if total_blocks < V5_MIN_VAULT_BLOCKS {
        return false;
    }
    if len_blk == 0 {
        return true;
    }
    start_blk >= V5_DATA_START_BLK
        && start_blk < total_blocks
        && (len_blk as u64) <= total_blocks - start_blk
}

#[inline(always)]
fn extents_disjoint(a_s: u64, a_l: u32, b_s: u64, b_l: u32) -> bool {
    if a_l == 0 || b_l == 0 {
        return true;
    }
    let Some(a_end) = a_s.checked_add(a_l as u64) else {
        return false;
    };
    let Some(b_end) = b_s.checked_add(b_l as u64) else {
        return false;
    };
    a_end <= b_s || b_end <= a_s
}

#[inline(always)]
fn validate_name(cmd: &[u8], off: usize, len: usize) -> bool {
    if len == 0 || len > V5_MAX_NAME_BYTES {
        return false;
    }
    let b0 = r_u8(cmd, off);
    if (len == 1 && b0 == b'.') || (len == 2 && b0 == b'.' && r_u8(cmd, off.wrapping_add(1)) == b'.') {
        return false;
    }
    let mut i = 0usize;
    while i < len {
        let b = r_u8(cmd, off.wrapping_add(i));
        if b < 0x20 || b > 0x7E || b == b'/' || b == b'\\' {
            return false;
        }
        i = i.wrapping_add(1);
    }
    true
}

#[inline(always)]
fn next_cow_commit(
    active_slot: u8,
    active_ep: u64,
    torn_ep: u64,
    tpm_nv_ctr: u64,
    total_blocks: u64,
) -> Option<(u8, u64, u64, u64)> {
    if total_blocks < V5_MIN_VAULT_BLOCKS || (active_slot != V5_SLOT_A && active_slot != V5_SLOT_B) {
        return None;
    }
    let m0 = if active_ep >= torn_ep { active_ep } else { torn_ep };
    let base = if m0 >= tpm_nv_ctr { m0 } else { tpm_nv_ctr };
    let new_ep = base.checked_add(1)?;
    if active_slot == V5_SLOT_A {
        Some((V5_SLOT_B, V5_SB_B_BLK, V5_DIR_B_START, new_ep))
    } else {
        Some((V5_SLOT_A, V5_SB_A_BLK, V5_DIR_A_START, new_ep))
    }
}

/// Processes one `CMD_VA` command snapshot and writes the structured response to `OUT_VA`.
/// Returns `(status, primary_metric)` passed back to Ring 0 via `int 0x80`.
pub fn process_cmd(cmd: &[u8], out: &mut [u8]) -> (u32, u64) {
    let mut z = 0usize;
    while z < OUT_TOTAL_BYTES {
        w_u8(out, z, 0);
        z = z.wrapping_add(1);
    }
    let op = r_u32(cmd, 0);
    let flags = r_u32(cmd, 4);
    let total_blocks = r_u64(cmd, 8);
    let active_slot = r_u8(cmd, 16);
    let active_ep = r_u64(cmd, 24);
    let torn_ep = r_u64(cmd, 32);
    let tpm_nv_ctr = r_u64(cmd, 40);

    let cap_blocks = r_u64(cmd, 48);
    let ct_blocks = r_u64(cmd, 56);
    let dirty_blocks = r_u64(cmd, 64);
    let pt_bytes = r_u64(cmd, 72);
    let key_gen = r_u64(cmd, 80);
    let key_live = (flags & 1) != 0;

    w_u32(out, 4, op);

    let (status, metric): (u32, u64) = match op {
        OP_LAYOUT_INIT => {
            if total_blocks < V5_MIN_VAULT_BLOCKS {
                (ST_ERR_BOUNDS, 0)
            } else {
                let data_len = total_blocks - V5_DATA_START_BLK;
                w_u64(out, 8, V5_SB_A_BLK);
                w_u64(out, 16, V5_SB_B_BLK);
                w_u64(out, 24, V5_DIR_A_START);
                w_u64(out, 32, V5_DIR_B_START);
                w_u64(out, 40, V5_DATA_START_BLK);
                w_u64(out, 48, data_len);
                (ST_OK, (V5_SB_B_BLK - V5_SB_A_BLK).wrapping_mul(V5_BLK_BYTES))
            }
        }
        OP_NEXT_COW_COMMIT => {
            match next_cow_commit(active_slot, active_ep, torn_ep, tpm_nv_ctr, total_blocks) {
                Some((tslot, tsb, tdir, new_ep)) => {
                    w_u8(out, 56, tslot);
                    w_u8(out, 57, 1); // sync_required = true
                    w_u64(out, 64, tsb);
                    w_u64(out, 72, tdir);
                    w_u64(out, 80, new_ep);
                    (ST_OK, new_ep)
                }
                None => (ST_ERR_BOUNDS, 0),
            }
        }
        OP_CHECK_FILE_EXTENTS => {
            let name_len = r_u32(cmd, 88) as usize;
            if !validate_name(cmd, 96, name_len) {
                (ST_ERR_NAME, 0)
            } else {
                let mut starts = [0u64; 4];
                let mut lens = [0u32; 4];
                let mut i = 0usize;
                let mut ok = true;
                while i < 4 {
                    let base = 160usize.wrapping_add(i.wrapping_mul(16));
                    starts[i] = r_u64(cmd, base);
                    lens[i] = r_u32(cmd, base.wrapping_add(8));
                    if !extent_valid(starts[i], lens[i], total_blocks) {
                        ok = false;
                    }
                    i = i.wrapping_add(1);
                }
                if ok {
                    let mut a = 0usize;
                    while a < 4 {
                        let mut b = a.wrapping_add(1);
                        while b < 4 {
                            if !extents_disjoint(starts[a], lens[a], starts[b], lens[b]) {
                                ok = false;
                            }
                            b = b.wrapping_add(1);
                        }
                        a = a.wrapping_add(1);
                    }
                }
                if !ok {
                    (ST_ERR_BOUNDS, 0)
                } else {
                    let blks = (lens[0] as u64)
                        .checked_add(lens[1] as u64)
                        .and_then(|v| v.checked_add(lens[2] as u64))
                        .and_then(|v| v.checked_add(lens[3] as u64));
                    match blks.and_then(|v| v.checked_mul(V5_BLK_BYTES)) {
                        Some(bytes) if bytes <= V5_MAX_FILE_BYTES => {
                            w_u64(out, 88, bytes);
                            (ST_OK, bytes)
                        }
                        _ => (ST_ERR_BOUNDS, 0),
                    }
                }
            }
        }
        OP_CHECK_DELETE_NODE => {
            let exists = (flags & 2) != 0;
            let is_dir = (flags & 4) != 0;
            let child_count = r_u32(cmd, 92);
            if !exists {
                (ST_ERR_BOUNDS, 0)
            } else if is_dir && child_count != 0 {
                (ST_ERR_NONEMPTY_DIR, child_count as u64)
            } else {
                (ST_OK, 1)
            }
        }
        OP_CACHE_INSERT_CT => {
            if !key_live {
                (ST_ERR_KEY_REVOKED, 0)
            } else if cap_blocks == 0 || ct_blocks > cap_blocks || dirty_blocks > ct_blocks || pt_bytes > V5_MAX_PLAINTEXT_BYTES {
                (ST_ERR_CACHE, 0)
            } else {
                let is_new = (flags & 8) != 0;
                let mark_dirty = (flags & 16) != 0;
                let next_ct = if is_new { ct_blocks.checked_add(1) } else { Some(ct_blocks) };
                match next_ct {
                    Some(ct) if ct <= cap_blocks => {
                        let nd = if mark_dirty && dirty_blocks < ct { dirty_blocks.wrapping_add(1) } else { dirty_blocks };
                        w_u64(out, 96, ct);
                        w_u64(out, 104, nd);
                        w_u64(out, 112, pt_bytes);
                        w_u64(out, 120, key_gen);
                        (ST_OK, ct)
                    }
                    _ => (ST_ERR_CACHE, 0),
                }
            }
        }
        OP_CACHE_OPEN_PT => {
            let add_bytes = r_u64(cmd, 224);
            if !key_live {
                (ST_ERR_KEY_REVOKED, 0)
            } else if cap_blocks == 0 || ct_blocks > cap_blocks || dirty_blocks > ct_blocks || pt_bytes > V5_MAX_PLAINTEXT_BYTES {
                (ST_ERR_CACHE, 0)
            } else {
                match pt_bytes.checked_add(add_bytes) {
                    Some(next_pt) if next_pt <= V5_MAX_PLAINTEXT_BYTES => {
                        w_u64(out, 96, ct_blocks);
                        w_u64(out, 104, dirty_blocks);
                        w_u64(out, 112, next_pt);
                        w_u64(out, 120, key_gen);
                        (ST_OK, next_pt)
                    }
                    _ => (ST_ERR_CACHE, 0),
                }
            }
        }
        OP_CACHE_PLAN_COMMIT => {
            if !key_live {
                (ST_ERR_KEY_REVOKED, 0)
            } else if dirty_blocks == 0 {
                (ST_ERR_CACHE, 0)
            } else {
                match next_cow_commit(active_slot, active_ep, torn_ep, tpm_nv_ctr, total_blocks) {
                    Some((tslot, tsb, tdir, new_ep)) => {
                        w_u8(out, 56, tslot);
                        w_u8(out, 57, 1); // sync_required = true
                        w_u64(out, 64, tsb);
                        w_u64(out, 72, tdir);
                        w_u64(out, 80, new_ep);
                        w_u64(out, 104, dirty_blocks);
                        (ST_OK, dirty_blocks)
                    }
                    None => (ST_ERR_BOUNDS, 0),
                }
            }
        }
        OP_CRYPTO_SHRED_LOCK => {
            if cap_blocks == 0 || ct_blocks > cap_blocks || dirty_blocks > ct_blocks || pt_bytes > V5_MAX_PLAINTEXT_BYTES {
                (ST_ERR_CACHE, 0)
            } else {
                match key_gen.checked_add(1) {
                    Some(next_gen) => {
                        w_u8(out, 58, 0); // key_live = false
                        w_u64(out, 96, ct_blocks); // ciphertext cache kept warm!
                        w_u64(out, 104, dirty_blocks);
                        w_u64(out, 112, 0); // plaintext_bytes = 0!
                        w_u64(out, 120, next_gen);
                        (ST_OK, next_gen)
                    }
                    None => (ST_ERR_CACHE, 0),
                }
            }
        }
        _ => (ST_ERR_BAD_OP, 0),
    };

    w_u32(out, 0, status);
    (status, metric)
}
