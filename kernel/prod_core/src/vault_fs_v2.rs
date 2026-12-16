//! Phase 8D Encrypted NVMe Copy-on-Write File Vault (`#![forbid(unsafe_code)]`).
//!
//! Persists named `engine.block` source files inside the GPT `LbaWall`-bounded CreateOS Vault
//! partition using:
//!   - Verus `lba_wall::LbaWall::verify_gpt_and_mint` re-verified from MBR/GPT on EVERY operation,
//!   - Verus `nvme_rw_walled` dual-superblock (`SB_A`/`SB_B`) atomic ping-pong CoW
//!     (`Write(DATA_inactive) -> Flush -> Write(SB_inactive) -> Flush`),
//!   - Verus `aead_chacha20` RFC 8439 ChaCha20-Poly1305 AEAD with monotonic 96-bit nonces and
//!     canonical `VaultAad` binding `(version, epoch, lba, slot_id, payload_len, flags)`,
//!   - Verus `sha256::sha256_bytes` content digest per saved file,
//!   - Scoped `ProdRuntime::with_prod_nvme_session` (unconditional `SHST=2` shutdown + `NVME_LIVE=0`
//!     + `TxOutSlab` scrub + `.bss` plaintext `CLFLUSH` before returning; strictly read-only on
//!     bare-metal `!allow_write` or Windows-only SSDs with no Vault GPT partition!).
#![forbid(unsafe_code)]

use aead_chacha20::{aead_decrypt_in_place, aead_encrypt_in_place, encode_vault_aad, VaultAad};
use kernel_hal::cpu::clflush_slice;
use kernel_hal::ProdNvmeSession;
use kernel_hal::secret::explicit_zero_slice;
use kernel_hal::types::ProdRuntime;
use lba_wall::LbaWall;
use nvme_rw_walled::{
    build_flush_sqe, build_walled_write_sqe, decode_superblock_checked, encode_superblock,
    next_cow_plan, pick_active_superblock, VaultSuperblock,
};
use sha256::sha256_bytes;

use crate::edit_buf_v2::{EditBuf, EDIT_MAX_COLS, EDIT_MAX_LINES};
use crate::nvme_probe::{mint_session_lba_wall, NVME_DATA_BUF, NVME_READ_BUF, NVME_SB_PAGE};

pub const VAULT_MAX_FILES: usize = 2;
pub const VAULT_MAX_NAME: usize = 20;

const VFS_MAGIC: &[u8; 8] = b"CRVFS001";
const VFS_VERSION: u32 = 1;
const VFS_HEADER_BYTES: usize = 64;
const VFS_SLOT_STRIDE: usize = 1536; // 64 + 2 * 1536 = 3136 <= 4096 B
const VFS_AAD_FLAGS: u64 = 0x0002_0001; // Distinct from boot-probe flags=1
const VFS_NONCE_EPOCH_ID: u32 = 2;      // Distinct from boot-probe epoch_id=1

// Per-slot binary layout inside each 1,536-byte slot:
//   [0]        used (0 or 1)
//   [1]        name_len (1..=20)
//   [2..22]    name bytes
//   [22]       line_count (1..=24)
//   [23]       reserved
//   [24..26]   total_bytes (u16 LE, sum of line lengths)
//   [26..28]   reserved
//   [28..32]   sha_word0 (u32 LE)
//   [32..40]   saved_epoch (u64 LE)
//   [40..64]   line_lens[24]
//   [64..1408] text[24 * 56 = 1344]
const SLOT_OFF_USED: usize = 0;
const SLOT_OFF_NAME_LEN: usize = 1;
const SLOT_OFF_NAME: usize = 2;
const SLOT_OFF_LINE_COUNT: usize = 22;
const SLOT_OFF_TOTAL_BYTES: usize = 24;
const SLOT_OFF_SHA0: usize = 28;
const SLOT_OFF_EPOCH: usize = 32;
const SLOT_OFF_LENS: usize = 40;
const SLOT_OFF_TEXT: usize = 64;

#[derive(Copy, Clone)]
pub struct VaultFileInfo {
    pub used: bool,
    pub name_len: u8,
    pub name: [u8; VAULT_MAX_NAME],
    pub lines: u8,
    pub bytes: u16,
    pub epoch: u64,
    pub sha_word0: u32,
}

impl VaultFileInfo {
    pub const fn empty() -> Self {
        Self {
            used: false,
            name_len: 0,
            name: [0u8; VAULT_MAX_NAME],
            lines: 0,
            bytes: 0,
            epoch: 0,
            sha_word0: 0,
        }
    }

    pub fn name_bytes(&self) -> &[u8] {
        let n = (self.name_len as usize).min(VAULT_MAX_NAME);
        &self.name[..n]
    }
}

#[derive(Copy, Clone)]
pub struct VaultListReceipt {
    pub epoch: u64,
    pub wall_first: u64,
    pub wall_last: u64,
    pub count: usize,
    pub files: [VaultFileInfo; VAULT_MAX_FILES],
}

#[derive(Copy, Clone)]
pub struct VaultOpReceipt {
    pub epoch: u64,
    pub slot: u8,
    pub lines: u8,
    pub bytes: u16,
    pub sha_word0: u32,
}

#[derive(Copy, Clone)]
pub struct VaultErr {
    pub msg: &'static [u8],
}

fn get_u16_le(buf: &[u8], off: usize) -> u16 {
    (buf[off] as u16) | ((buf[off + 1] as u16) << 8)
}

fn put_u16_le(buf: &mut [u8], off: usize, v: u16) {
    let b = v.to_le_bytes();
    buf[off] = b[0];
    buf[off + 1] = b[1];
}

fn get_u32_le(buf: &[u8], off: usize) -> u32 {
    (buf[off] as u32)
        | ((buf[off + 1] as u32) << 8)
        | ((buf[off + 2] as u32) << 16)
        | ((buf[off + 3] as u32) << 24)
}

fn put_u32_le(buf: &mut [u8], off: usize, v: u32) {
    let b = v.to_le_bytes();
    buf[off] = b[0];
    buf[off + 1] = b[1];
    buf[off + 2] = b[2];
    buf[off + 3] = b[3];
}

fn get_u64_le(buf: &[u8], off: usize) -> u64 {
    (buf[off] as u64)
        | ((buf[off + 1] as u64) << 8)
        | ((buf[off + 2] as u64) << 16)
        | ((buf[off + 3] as u64) << 24)
        | ((buf[off + 4] as u64) << 32)
        | ((buf[off + 5] as u64) << 40)
        | ((buf[off + 6] as u64) << 48)
        | ((buf[off + 7] as u64) << 56)
}

fn put_u64_le(buf: &mut [u8], off: usize, v: u64) {
    let b = v.to_le_bytes();
    let mut i = 0usize;
    while i < 8 {
        buf[off + i] = b[i];
        i += 1;
    }
}

/// Deterministic injective 96-bit AEAD nonce matching `aead_chacha20::encode_nonce_spec(2, ctr)`.
fn encode_vfs_nonce(counter: u64) -> [u8; 12] {
    let e = VFS_NONCE_EPOCH_ID.to_le_bytes();
    let c = counter.to_le_bytes();
    [e[0], e[1], e[2], e[3], c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]
}

fn data_lba_for_slot(wall: &LbaWall, slot: u8) -> u64 {
    let step: u64 = if wall.sector_bytes() == 512 { 8 } else { 1 };
    if slot == 0 {
        wall.first_lba() + 2 * step
    } else {
        wall.first_lba() + 3 * step
    }
}

fn read_4k_lba(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    cid: u16,
    slba: u64,
    dst: &mut [u8; 4096],
) -> bool {
    let (rx_lo, _, _, _) = sess.dma_bounds();
    let nlb: u32 = if wall.sector_bytes() == 512 { 8 } else { 1 };
    let sqe: [u32; 16] = [
        ((cid as u32) << 16) | 0x02u32,
        1,
        0,
        0,
        0,
        0,
        rx_lo as u32,
        (rx_lo >> 32) as u32,
        0,
        0,
        slba as u32,
        (slba >> 32) as u32,
        nlb - 1,
        0,
        0,
        0,
    ];
    sess.submit_walled_io(wall, &sqe) && sess.read_rx_bytes(dst)
}

fn read_active_superblock(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    tmp_page: &mut [u8; 4096],
) -> Option<(bool, VaultSuperblock)> {
    let step: u64 = if wall.sector_bytes() == 512 { 8 } else { 1 };
    let lba_a = wall.first_lba();
    let lba_b = lba_a + step;

    let mut sb_bytes = [0u8; 60];
    let dec_a = if read_4k_lba(sess, wall, 30, lba_a, tmp_page) {
        let mut i = 0usize;
        while i < 60 {
            sb_bytes[i] = tmp_page[i];
            i += 1;
        }
        decode_superblock_checked(&sb_bytes)
    } else {
        None
    };

    let dec_b = if read_4k_lba(sess, wall, 31, lba_b, tmp_page) {
        let mut i = 0usize;
        while i < 60 {
            sb_bytes[i] = tmp_page[i];
            i += 1;
        }
        decode_superblock_checked(&sb_bytes)
    } else {
        None
    };
    explicit_zero_slice(&mut sb_bytes);
    pick_active_superblock(dec_a, dec_b, 0)
}

fn is_valid_vfs_header(page: &[u8; 4096]) -> bool {
    let mut i = 0usize;
    while i < 8 {
        if page[i] != VFS_MAGIC[i] {
            return false;
        }
        i += 1;
    }
    get_u32_le(page, 8) == VFS_VERSION
}

fn init_empty_vfs_page(page: &mut [u8; 4096]) {
    explicit_zero_slice(page);
    let mut i = 0usize;
    while i < 8 {
        page[i] = VFS_MAGIC[i];
        i += 1;
    }
    put_u32_le(page, 8, VFS_VERSION);
}

fn read_and_decrypt_vfs_page(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    sb: &VaultSuperblock,
    vmk: &[u8; 32],
    page: &mut [u8; 4096],
) -> bool {
    let data_lba = data_lba_for_slot(wall, sb.active_data_slot);
    if !read_4k_lba(sess, wall, 32, data_lba, page) {
        explicit_zero_slice(page);
        return false;
    }
    let aad = encode_vault_aad(VaultAad {
        version: 2,
        epoch: sb.epoch,
        lba: data_lba,
        slot_id: sb.active_data_slot as u32,
        payload_len: 4096,
        flags: VFS_AAD_FLAGS,
    });
    let nonce = encode_vfs_nonce(sb.nonce_counter);
    if !aead_decrypt_in_place(vmk, &nonce, &aad, page, &sb.root_tag) {
        explicit_zero_slice(page);
        return false;
    }
    if !is_valid_vfs_header(page) {
        explicit_zero_slice(page);
        return false;
    }
    true
}

fn slot_name_matches(page: &[u8; 4096], slot_idx: usize, name: &[u8]) -> bool {
    let base = VFS_HEADER_BYTES + slot_idx * VFS_SLOT_STRIDE;
    if page[base + SLOT_OFF_USED] != 1 {
        return false;
    }
    let nlen = (page[base + SLOT_OFF_NAME_LEN] as usize).min(VAULT_MAX_NAME);
    if nlen != name.len() {
        return false;
    }
    let mut i = 0usize;
    while i < nlen {
        if page[base + SLOT_OFF_NAME + i] != name[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn read_slot_info(page: &[u8; 4096], slot_idx: usize) -> VaultFileInfo {
    let mut info = VaultFileInfo::empty();
    let base = VFS_HEADER_BYTES + slot_idx * VFS_SLOT_STRIDE;
    if page[base + SLOT_OFF_USED] != 1 {
        return info;
    }
    let nlen = (page[base + SLOT_OFF_NAME_LEN] as usize).min(VAULT_MAX_NAME);
    if nlen == 0 {
        return info;
    }
    info.used = true;
    info.name_len = nlen as u8;
    let mut i = 0usize;
    while i < nlen {
        info.name[i] = page[base + SLOT_OFF_NAME + i];
        i += 1;
    }
    info.lines = page[base + SLOT_OFF_LINE_COUNT];
    info.bytes = get_u16_le(page, base + SLOT_OFF_TOTAL_BYTES);
    info.sha_word0 = get_u32_le(page, base + SLOT_OFF_SHA0);
    info.epoch = get_u64_le(page, base + SLOT_OFF_EPOCH);
    info
}

fn pack_edit_into_slot(
    page: &mut [u8; 4096],
    slot_idx: usize,
    name: &[u8],
    edit: &EditBuf,
    epoch: u64,
) -> (u8, u16, u32) {
    let base = VFS_HEADER_BYTES + slot_idx * VFS_SLOT_STRIDE;
    let mut z = 0usize;
    while z < VFS_SLOT_STRIDE {
        page[base + z] = 0;
        z += 1;
    }
    page[base + SLOT_OFF_USED] = 1;
    let nlen = name.len().min(VAULT_MAX_NAME);
    page[base + SLOT_OFF_NAME_LEN] = nlen as u8;
    let mut i = 0usize;
    while i < nlen {
        page[base + SLOT_OFF_NAME + i] = name[i];
        i += 1;
    }
    let lcnt = edit.line_count.min(EDIT_MAX_LINES).max(1);
    page[base + SLOT_OFF_LINE_COUNT] = lcnt as u8;

    let mut total_bytes: u16 = 0;
    let mut r = 0usize;
    while r < lcnt {
        let src = edit.lines[r].as_bytes();
        let clen = src.len().min(EDIT_MAX_COLS);
        page[base + SLOT_OFF_LENS + r] = clen as u8;
        total_bytes = total_bytes.saturating_add(clen as u16);
        let row_off = base + SLOT_OFF_TEXT + r * EDIT_MAX_COLS;
        let mut c = 0usize;
        while c < clen {
            page[row_off + c] = src[c];
            c += 1;
        }
        r += 1;
    }
    // Hash packed line lengths + text bytes with Verus FIPS 180-4 SHA-256!
    let digest = sha256_bytes(&page[base + SLOT_OFF_LENS..base + SLOT_OFF_TEXT + EDIT_MAX_LINES * EDIT_MAX_COLS]);
    let sha0 = digest.words[0];
    put_u16_le(page, base + SLOT_OFF_TOTAL_BYTES, total_bytes);
    put_u32_le(page, base + SLOT_OFF_SHA0, sha0);
    put_u64_le(page, base + SLOT_OFF_EPOCH, epoch);
    (lcnt as u8, total_bytes, sha0)
}

fn unpack_slot_into_edit(page: &[u8; 4096], slot_idx: usize, edit: &mut EditBuf) -> Option<(u8, u16, u32)> {
    let base = VFS_HEADER_BYTES + slot_idx * VFS_SLOT_STRIDE;
    if page[base + SLOT_OFF_USED] != 1 {
        return None;
    }
    let lcnt = page[base + SLOT_OFF_LINE_COUNT] as usize;
    if lcnt == 0 || lcnt > EDIT_MAX_LINES {
        return None;
    }
    let stored_sha0 = get_u32_le(page, base + SLOT_OFF_SHA0);
    let calc = sha256_bytes(&page[base + SLOT_OFF_LENS..base + SLOT_OFF_TEXT + EDIT_MAX_LINES * EDIT_MAX_COLS]);
    if calc.words[0] != stored_sha0 {
        return None;
    }

    edit.scrub_zero();
    let mut total_bytes: u16 = 0;
    let mut r = 0usize;
    while r < lcnt {
        let clen = (page[base + SLOT_OFF_LENS + r] as usize).min(EDIT_MAX_COLS);
        edit.lines[r].len = clen as u8;
        total_bytes = total_bytes.saturating_add(clen as u16);
        let row_off = base + SLOT_OFF_TEXT + r * EDIT_MAX_COLS;
        let mut c = 0usize;
        while c < clen {
            let b = page[row_off + c];
            edit.lines[r].buf[c] = if b >= 0x20 && b <= 0x7E { b } else { b' ' };
            c += 1;
        }
        r += 1;
    }
    edit.line_count = lcnt;
    edit.cur_line = if lcnt > 3 { 3 } else { 0 };
    edit.cur_col = edit.lines[edit.cur_line].len as usize;
    edit.dirty = false;
    edit.err_line = 0;
    Some((lcnt as u8, total_bytes, stored_sha0))
}

fn validate_filename(name: &[u8]) -> bool {
    if name.is_empty() || name.len() > VAULT_MAX_NAME {
        return false;
    }
    let mut i = 0usize;
    while i < name.len() {
        let b = name[i];
        let ok = (b >= b'a' && b <= b'z')
            || (b >= b'A' && b <= b'Z')
            || (b >= b'0' && b <= b'9')
            || b == b'.'
            || b == b'_'
            || b == b'-';
        if !ok {
            return false;
        }
        i += 1;
    }
    true
}

/// Derives the 32-byte session Vault Master Key from a domain separator + auth digest using
/// Verus FIPS 180-4 SHA-256. Unconditionally scrubbed on `Super+L` and `Ctrl+Alt+Delete`.
#[inline(never)]
pub fn derive_session_vmk(auth_digest: &[u8; 32]) -> [u8; 32] {
    let mut input = [0u8; 64];
    let tag = b"CREATEOS-V2-VAULT-FILE-KEY-8D---";
    let mut i = 0usize;
    while i < 32 {
        input[i] = tag[i];
        input[32 + i] = auth_digest[i];
        i += 1;
    }
    let d = sha256_bytes(&input);
    explicit_zero_slice(&mut input);
    let mut key = [0u8; 32];
    let mut w = 0usize;
    while w < 8 {
        let b = d.words[w].to_be_bytes();
        key[w * 4] = b[0];
        key[w * 4 + 1] = b[1];
        key[w * 4 + 2] = b[2];
        key[w * 4 + 3] = b[3];
        w += 1;
    }
    key
}

/// Saves `edit` under `name` into the ChaCha20-Poly1305 AEAD CoW NVMe Vault (`LbaWall` enforced).
#[inline(never)]
pub fn vault_save_file(
    rt: &ProdRuntime,
    vmk: &[u8; 32],
    name: &[u8],
    edit: &EditBuf,
) -> Result<VaultOpReceipt, VaultErr> {
    if !validate_filename(name) {
        return Err(VaultErr { msg: b"bad filename (use a-z 0-9 . _ -, <=20B)" });
    }
    let sess_res = rt.with_prod_nvme_session(|sess| -> Result<VaultOpReceipt, VaultErr> {
        let Some(wall) = mint_session_lba_wall(sess) else {
            return Err(VaultErr { msg: b"no CreateOS vault partition (read-only)" });
        };
        if !sess.allow_write() {
            return Err(VaultErr { msg: b"bare-metal read-only lock active" });
        }
        let (_, _, tx_lo, _) = sess.dma_bounds();

        NVME_DATA_BUF.with(|data_buf| {
            NVME_SB_PAGE.with(|sb_page| {
                NVME_READ_BUF.with(|read_buf| {
                    explicit_zero_slice(data_buf);
                    explicit_zero_slice(sb_page);
                    explicit_zero_slice(read_buf);

                    let (active_is_a, active_sb) = match read_active_superblock(sess, &wall, read_buf) {
                        Some(pair) => pair,
                        None => (
                            true,
                            VaultSuperblock {
                                epoch: 1,
                                active_data_slot: 0,
                                tpm_nv_counter: 1,
                                nonce_counter: 1,
                                root_tag: [0u8; 16],
                            },
                        ),
                    };

                    // Preserve any other saved file slots if current active slot is already a VFS page.
                    if !read_and_decrypt_vfs_page(sess, &wall, &active_sb, vmk, data_buf) {
                        init_empty_vfs_page(data_buf);
                    }

                    let Some(plan) = next_cow_plan(active_is_a, &active_sb, &wall) else {
                        explicit_zero_slice(data_buf);
                        clflush_slice(data_buf);
                        explicit_zero_slice(read_buf);
                        clflush_slice(read_buf);
                        return Err(VaultErr { msg: b"CoW commit plan rejected by LbaWall" });
                    };

                    // Pick matching existing slot or first free slot (overwrite slot 1 if full).
                    let mut target_slot = VAULT_MAX_FILES;
                    let mut s = 0usize;
                    while s < VAULT_MAX_FILES {
                        if slot_name_matches(data_buf, s, name) {
                            target_slot = s;
                            break;
                        }
                        s += 1;
                    }
                    if target_slot == VAULT_MAX_FILES {
                        s = 0;
                        while s < VAULT_MAX_FILES {
                            let base = VFS_HEADER_BYTES + s * VFS_SLOT_STRIDE;
                            if data_buf[base + SLOT_OFF_USED] == 0 {
                                target_slot = s;
                                break;
                            }
                            s += 1;
                        }
                    }
                    if target_slot == VAULT_MAX_FILES {
                        target_slot = VAULT_MAX_FILES - 1;
                    }

                    let (lines, total_bytes, sha0) =
                        pack_edit_into_slot(data_buf, target_slot, name, edit, plan.new_epoch);

                    let new_nonce_ctr = active_sb.nonce_counter.saturating_add(1);
                    let nonce = encode_vfs_nonce(new_nonce_ctr);
                    let aad = encode_vault_aad(VaultAad {
                        version: 2,
                        epoch: plan.new_epoch,
                        lba: plan.target_data_lba,
                        slot_id: plan.target_data_slot as u32,
                        payload_len: 4096,
                        flags: VFS_AAD_FLAGS,
                    });

                    let res = match aead_encrypt_in_place(vmk, &nonce, &aad, data_buf) {
                        Some(tag) => {
                            let w_data_ok = sess.stage_tx_4k(data_buf)
                                && build_walled_write_sqe(
                                    40, 1, &wall, plan.target_data_lba, plan.nlb_per_4k, tx_lo, tx_lo,
                                ).is_some_and(|sqe| sess.submit_walled_io(&wall, &sqe));
                            let _ = sess.scrub_tx_4k();
                            let fl1_ok = w_data_ok
                                && build_flush_sqe(41, 1)
                                    .is_some_and(|sqe| sess.submit_walled_io(&wall, &sqe));

                            let new_sb = VaultSuperblock {
                                epoch: plan.new_epoch,
                                active_data_slot: plan.target_data_slot,
                                tpm_nv_counter: plan.new_epoch,
                                nonce_counter: new_nonce_ctr,
                                root_tag: tag,
                            };
                            let sb_bytes = encode_superblock(&new_sb);
                            let mut k = 0usize;
                            while k < 60 {
                                sb_page[k] = sb_bytes[k];
                                k += 1;
                            }
                            let w_sb_ok = fl1_ok
                                && sess.stage_tx_4k(sb_page)
                                && build_walled_write_sqe(
                                    42, 1, &wall, plan.target_sb_lba, plan.nlb_per_4k, tx_lo, tx_lo,
                                ).is_some_and(|sqe| sess.submit_walled_io(&wall, &sqe));
                            let tx_clean = sess.scrub_tx_4k();
                            let fl2_ok = w_sb_ok
                                && tx_clean
                                && build_flush_sqe(43, 1)
                                    .is_some_and(|sqe| sess.submit_walled_io(&wall, &sqe));
                            if fl2_ok {
                                Ok(VaultOpReceipt {
                                    epoch: plan.new_epoch,
                                    slot: plan.target_data_slot,
                                    lines,
                                    bytes: total_bytes,
                                    sha_word0: sha0,
                                })
                            } else {
                                Err(VaultErr { msg: b"NVMe walled CoW write/flush failed" })
                            }
                        }
                        None => Err(VaultErr { msg: b"ChaCha20-Poly1305 encrypt failed" }),
                    };

                    explicit_zero_slice(data_buf);
                    clflush_slice(data_buf);
                    explicit_zero_slice(sb_page);
                    clflush_slice(sb_page);
                    explicit_zero_slice(read_buf);
                    clflush_slice(read_buf);
                    res
                })
            })
        })
    });

    match sess_res {
        None => Err(VaultErr { msg: b"no NVMe controller attached" }),
        Some((Some(Ok(rec)), true)) => Ok(rec),
        Some((Some(Err(e)), _)) => Err(e),
        Some((_, false)) => Err(VaultErr { msg: b"NVMe clean SHST=2 shutdown failed" }),
        Some((None, _)) => Err(VaultErr { msg: b"NVMe controller init failed" }),
    }
}

/// Lists encrypted files stored in the active CoW NVMe Vault slot (strictly read-only!).
#[inline(never)]
pub fn vault_list_files(rt: &ProdRuntime, vmk: &[u8; 32]) -> Result<VaultListReceipt, VaultErr> {
    let sess_res = rt.with_prod_nvme_session(|sess| -> Result<VaultListReceipt, VaultErr> {
        let Some(wall) = mint_session_lba_wall(sess) else {
            return Err(VaultErr { msg: b"no CreateOS vault partition found" });
        };
        NVME_READ_BUF.with(|read_buf| {
            NVME_DATA_BUF.with(|data_buf| {
                explicit_zero_slice(read_buf);
                explicit_zero_slice(data_buf);

                let mut out = VaultListReceipt {
                    epoch: 0,
                    wall_first: wall.first_lba(),
                    wall_last: wall.last_lba(),
                    count: 0,
                    files: [VaultFileInfo::empty(); VAULT_MAX_FILES],
                };
                if let Some((_is_a, sb)) = read_active_superblock(sess, &wall, read_buf) {
                    out.epoch = sb.epoch;
                    if read_and_decrypt_vfs_page(sess, &wall, &sb, vmk, data_buf) {
                        let mut s = 0usize;
                        while s < VAULT_MAX_FILES {
                            let fi = read_slot_info(data_buf, s);
                            if fi.used {
                                out.files[out.count] = fi;
                                out.count += 1;
                            }
                            s += 1;
                        }
                    }
                }
                explicit_zero_slice(read_buf);
                clflush_slice(read_buf);
                explicit_zero_slice(data_buf);
                clflush_slice(data_buf);
                Ok(out)
            })
        })
    });

    match sess_res {
        None => Err(VaultErr { msg: b"no NVMe controller attached" }),
        Some((Some(Ok(rec)), true)) => Ok(rec),
        Some((Some(Err(e)), _)) => Err(e),
        Some((_, false)) => Err(VaultErr { msg: b"NVMe clean SHST=2 shutdown failed" }),
        Some((None, _)) => Err(VaultErr { msg: b"NVMe controller init failed" }),
    }
}

/// Decrypts & loads `name` from the active CoW NVMe Vault slot directly into `edit` (strictly read-only!).
#[inline(never)]
pub fn vault_load_file(
    rt: &ProdRuntime,
    vmk: &[u8; 32],
    name: &[u8],
    edit: &mut EditBuf,
) -> Result<VaultOpReceipt, VaultErr> {
    if !validate_filename(name) {
        return Err(VaultErr { msg: b"bad filename" });
    }
    let sess_res = rt.with_prod_nvme_session(|sess| -> Result<VaultOpReceipt, VaultErr> {
        let Some(wall) = mint_session_lba_wall(sess) else {
            return Err(VaultErr { msg: b"no CreateOS vault partition found" });
        };
        NVME_READ_BUF.with(|read_buf| {
            NVME_DATA_BUF.with(|data_buf| {
                explicit_zero_slice(read_buf);
                explicit_zero_slice(data_buf);

                let res = match read_active_superblock(sess, &wall, read_buf) {
                    None => Err(VaultErr { msg: b"vault superblock empty" }),
                    Some((_is_a, sb)) => {
                        if !read_and_decrypt_vfs_page(sess, &wall, &sb, vmk, data_buf) {
                            Err(VaultErr { msg: b"vault empty or AEAD tag mismatch" })
                        } else {
                            let mut found = VAULT_MAX_FILES;
                            let mut s = 0usize;
                            while s < VAULT_MAX_FILES {
                                if slot_name_matches(data_buf, s, name) {
                                    found = s;
                                    break;
                                }
                                s += 1;
                            }
                            if found == VAULT_MAX_FILES {
                                Err(VaultErr { msg: b"file not found in vault (try ls)" })
                            } else {
                                match unpack_slot_into_edit(data_buf, found, edit) {
                                    Some((lines, bytes, sha0)) => Ok(VaultOpReceipt {
                                        epoch: sb.epoch,
                                        slot: sb.active_data_slot,
                                        lines,
                                        bytes,
                                        sha_word0: sha0,
                                    }),
                                    None => Err(VaultErr { msg: b"file integrity SHA-256 mismatch" }),
                                }
                            }
                        }
                    }
                };

                explicit_zero_slice(read_buf);
                clflush_slice(read_buf);
                explicit_zero_slice(data_buf);
                clflush_slice(data_buf);
                res
            })
        })
    });

    match sess_res {
        None => Err(VaultErr { msg: b"no NVMe controller attached" }),
        Some((Some(Ok(rec)), true)) => Ok(rec),
        Some((Some(Err(e)), _)) => Err(e),
        Some((_, false)) => Err(VaultErr { msg: b"NVMe clean SHST=2 shutdown failed" }),
        Some((None, _)) => Err(VaultErr { msg: b"NVMe controller init failed" }),
    }
}
