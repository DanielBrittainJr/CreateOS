//! Phase 8E Multi-Block Encrypted NVMe Copy-on-Write File Vault (`#![forbid(unsafe_code)]`).
//!
//! Persists up to `8` named `.block` source files (`32` lines x `64` cols each) inside the GPT
//! `LbaWall`-bounded CreateOS Vault partition using a 20-page 2-level Merkle-AEAD CoW tree:
//!   - Pages `0..2`: `SB_A` / `SB_B` (CRC32-checked `VaultSuperblock` with `root_tag` + `nonce_counter`)
//!   - Pages `2..4`: `DIR_0` / `DIR_1` (ChaCha20-Poly1305 AEAD encrypted 8-slot Directory Index)
//!   - Pages `4..20`: `FILE[0..8][0..2]` (16 dedicated `4 KiB` ChaCha20-Poly1305 AEAD encrypted file
//!     data pages, ping-ponged per file via Verus `nvme_rw_walled::compute_file_slot_lba` and
//!     authenticated by each directory entry's `file_tag` + canonical `VaultAad`!).
//!
//! Commit ordering (`save`): `Write(FILE_inactive) -> Flush -> Write(DIR_inactive) -> Flush ->
//! Write(SB_inactive) -> Flush`, with Verus `allocate_two_nonces` guaranteeing strictly monotonic,
//! distinct ChaCha20-Poly1305 nonces. Power cut at ANY point recovers either the old or new atomic
//! snapshot with zero partial corruption and zero plaintext bytes ever hitting disk!
#![forbid(unsafe_code)]

use aead_chacha20::{aead_decrypt_in_place, aead_encrypt_in_place, encode_vault_aad, VaultAad};
use kernel_hal::cpu::clflush_slice;
use kernel_hal::secret::explicit_zero_slice;
use kernel_hal::types::ProdRuntime;
use kernel_hal::ProdNvmeSession;
use lba_wall::LbaWall;
use nvme_rw_walled::{
    allocate_two_nonces, build_flush_sqe, build_walled_write_sqe, compute_file_slot_lba,
    encode_superblock, next_cow_plan, VaultSuperblock, VAULT_MAX_FILE_SLOTS,
};
use sha256::sha256_bytes;

use crate::edit_buf_v2::{EditBuf, EDIT_MAX_COLS, EDIT_MAX_LINES, EDIT_MAX_NAME};
use crate::nvme_probe::{
    mint_session_lba_wall, read_4k_lba, read_active_superblock, NVME_DATA_BUF, NVME_READ_BUF,
    NVME_SB_PAGE,
};

pub const VAULT_MAX_FILES: usize = VAULT_MAX_FILE_SLOTS; // 8 dedicated CoW file slots
pub const VAULT_MAX_NAME: usize = EDIT_MAX_NAME;         // 20 bytes

const VFS_DIR_MAGIC: &[u8; 8] = b"CRVFS002";
const VFS_DIR_VERSION: u32 = 2;
const VFS_DIR_HEADER_BYTES: usize = 64;
const VFS_DIR_ENTRY_STRIDE: usize = 128; // 64 + 8 * 128 = 1088 <= 4096 B

const VFS_FILE_MAGIC: &[u8; 8] = b"CRFIL002";
const VFS_FILE_VERSION: u32 = 2;
const FILE_OFF_LINES: usize = 12;
const FILE_OFF_BYTES: usize = 16;
const FILE_OFF_SHA0: usize = 20;
const FILE_OFF_LENS: usize = 32; // [32..64] = 32 line lengths
const FILE_OFF_TEXT: usize = 64; // [64..2112] = 32 * 64 chars

const VFS_DIR_AAD_FLAGS: u64 = 0x0002_0001;
const VFS_FILE_AAD_FLAGS: u64 = 0x0002_0002;
const VFS_NONCE_EPOCH_ID: u32 = 2;

// Directory entry layout (128 B per slot in `DIR_0` / `DIR_1`):
//   [0]      used (0 or 1)
//   [1]      name_len (1..=20)
//   [2..22]  name bytes
//   [22]     active_bank (0 or 1)
//   [23]     lines (1..=32)
//   [24..26] total_bytes (u16 LE)
//   [28..32] sha_word0 (u32 LE)
//   [32..40] file_epoch (u64 LE)
//   [40..48] file_nonce_ctr (u64 LE)
//   [48..64] file_tag[16] (Poly1305 AEAD tag authenticating `FILE[slot][active_bank]`)
const ENT_OFF_USED: usize = 0;
const ENT_OFF_NAME_LEN: usize = 1;
const ENT_OFF_NAME: usize = 2;
const ENT_OFF_BANK: usize = 22;
const ENT_OFF_LINES: usize = 23;
const ENT_OFF_BYTES: usize = 24;
const ENT_OFF_SHA0: usize = 28;
const ENT_OFF_EPOCH: usize = 32;
const ENT_OFF_NONCE: usize = 40;
const ENT_OFF_TAG: usize = 48;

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
pub struct VaultRmReceipt {
    pub epoch: u64,
    pub remaining: usize,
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

fn encode_vfs_nonce(counter: u64) -> [u8; 12] {
    let e = VFS_NONCE_EPOCH_ID.to_le_bytes();
    let c = counter.to_le_bytes();
    [e[0], e[1], e[2], e[3], c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]
}

fn dir_lba_for_slot(wall: &LbaWall, slot: u8) -> u64 {
    let step: u64 = if wall.sector_bytes() == 512 { 8 } else { 1 };
    if slot == 0 {
        wall.first_lba() + 2 * step
    } else {
        wall.first_lba() + 3 * step
    }
}

fn has_magic_ver(page: &[u8; 4096], magic: &[u8; 8], ver: u32) -> bool {
    let mut i = 0usize;
    while i < 8 {
        if page[i] != magic[i] {
            return false;
        }
        i += 1;
    }
    get_u32_le(page, 8) == ver
}

fn init_empty_dir_page(page: &mut [u8; 4096]) {
    explicit_zero_slice(page);
    let mut i = 0usize;
    while i < 8 {
        page[i] = VFS_DIR_MAGIC[i];
        i += 1;
    }
    put_u32_le(page, 8, VFS_DIR_VERSION);
}

#[inline(never)]
fn write_4k_and_flush(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    cid_w: u16,
    cid_f: u16,
    lba: u64,
    nlb: u16,
    page: &[u8; 4096],
) -> bool {
    let (_, _, tx_lo, _) = sess.dma_bounds();
    let w_ok = sess.stage_tx_4k(page)
        && build_walled_write_sqe(cid_w, 1, wall, lba, nlb, tx_lo, tx_lo)
            .is_some_and(|sqe| sess.submit_walled_io(wall, &sqe));
    let clean = sess.scrub_tx_4k();
    w_ok && clean
        && build_flush_sqe(cid_f, 1).is_some_and(|sqe| sess.submit_walled_io(wall, &sqe))
}

#[inline(never)]
fn commit_dir_and_sb(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    plan: &nvme_rw_walled::CowCommitPlan,
    dir_nonce_ctr: u64,
    vmk: &[u8; 32],
    dir_page: &mut [u8; 4096],
    sb_page: &mut [u8; 4096],
) -> Result<(), VaultErr> {
    let dir_nonce = encode_vfs_nonce(dir_nonce_ctr);
    let dir_aad = encode_vault_aad(VaultAad {
        version: 2,
        epoch: plan.new_epoch,
        lba: plan.target_data_lba,
        slot_id: plan.target_data_slot as u32,
        payload_len: 4096,
        flags: VFS_DIR_AAD_FLAGS,
    });
    let Some(dir_tag) = aead_encrypt_in_place(vmk, &dir_nonce, &dir_aad, dir_page) else {
        return Err(VaultErr { msg: b"DIR ChaCha20-Poly1305 encrypt failed" });
    };
    if !write_4k_and_flush(sess, wall, 42, 43, plan.target_data_lba, plan.nlb_per_4k, dir_page) {
        return Err(VaultErr { msg: b"NVMe walled DIR write/flush failed" });
    }
    let new_sb = VaultSuperblock {
        epoch: plan.new_epoch,
        active_data_slot: plan.target_data_slot,
        tpm_nv_counter: plan.new_epoch,
        nonce_counter: dir_nonce_ctr,
        root_tag: dir_tag,
    };
    let sb_bytes = encode_superblock(&new_sb);
    explicit_zero_slice(sb_page);
    let mut k = 0usize;
    while k < 60 {
        sb_page[k] = sb_bytes[k];
        k += 1;
    }
    if !write_4k_and_flush(sess, wall, 44, 45, plan.target_sb_lba, plan.nlb_per_4k, sb_page) {
        return Err(VaultErr { msg: b"NVMe walled SB write/flush failed" });
    }
    Ok(())
}

#[inline(never)]
fn read_and_decrypt_dir_page(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    sb: &VaultSuperblock,
    vmk: &[u8; 32],
    page: &mut [u8; 4096],
) -> bool {
    let dir_lba = dir_lba_for_slot(wall, sb.active_data_slot);
    if !read_4k_lba(sess, wall, 32, dir_lba, page) {
        explicit_zero_slice(page);
        return false;
    }
    let aad = encode_vault_aad(VaultAad {
        version: 2,
        epoch: sb.epoch,
        lba: dir_lba,
        slot_id: sb.active_data_slot as u32,
        payload_len: 4096,
        flags: VFS_DIR_AAD_FLAGS,
    });
    let nonce = encode_vfs_nonce(sb.nonce_counter);
    if !aead_decrypt_in_place(vmk, &nonce, &aad, page, &sb.root_tag) {
        explicit_zero_slice(page);
        return false;
    }
    if !has_magic_ver(page, VFS_DIR_MAGIC, VFS_DIR_VERSION) {
        explicit_zero_slice(page);
        return false;
    }
    true
}

fn dir_entry_matches(dir_page: &[u8; 4096], slot_idx: usize, name: &[u8]) -> bool {
    let base = VFS_DIR_HEADER_BYTES + slot_idx * VFS_DIR_ENTRY_STRIDE;
    if dir_page[base + ENT_OFF_USED] != 1 {
        return false;
    }
    let nlen = (dir_page[base + ENT_OFF_NAME_LEN] as usize).min(VAULT_MAX_NAME);
    if nlen != name.len() {
        return false;
    }
    let mut i = 0usize;
    while i < nlen {
        if dir_page[base + ENT_OFF_NAME + i] != name[i] {
            return false;
        }
        i += 1;
    }
    true
}

#[inline(never)]
fn find_dir_entry(dir_page: &[u8; 4096], name: &[u8]) -> Option<usize> {
    let mut s = 0usize;
    while s < VAULT_MAX_FILES {
        if dir_entry_matches(dir_page, s, name) {
            return Some(s);
        }
        s += 1;
    }
    None
}

#[inline(never)]
fn read_dir_file_info(dir_page: &[u8; 4096], slot_idx: usize) -> VaultFileInfo {
    let mut info = VaultFileInfo::empty();
    let base = VFS_DIR_HEADER_BYTES + slot_idx * VFS_DIR_ENTRY_STRIDE;
    if dir_page[base + ENT_OFF_USED] != 1 {
        return info;
    }
    let nlen = (dir_page[base + ENT_OFF_NAME_LEN] as usize).min(VAULT_MAX_NAME);
    if nlen == 0 {
        return info;
    }
    info.used = true;
    info.name_len = nlen as u8;
    let mut i = 0usize;
    while i < nlen {
        info.name[i] = dir_page[base + ENT_OFF_NAME + i];
        i += 1;
    }
    info.lines = dir_page[base + ENT_OFF_LINES];
    info.bytes = get_u16_le(dir_page, base + ENT_OFF_BYTES);
    info.sha_word0 = get_u32_le(dir_page, base + ENT_OFF_SHA0);
    info.epoch = get_u64_le(dir_page, base + ENT_OFF_EPOCH);
    info
}

#[inline(never)]
fn pack_edit_into_file_page(file_page: &mut [u8; 4096], edit: &EditBuf) -> (u8, u16, u32) {
    explicit_zero_slice(file_page);
    let mut i = 0usize;
    while i < 8 {
        file_page[i] = VFS_FILE_MAGIC[i];
        i += 1;
    }
    put_u32_le(file_page, 8, VFS_FILE_VERSION);
    let lcnt = edit.line_count.min(EDIT_MAX_LINES).max(1);
    file_page[FILE_OFF_LINES] = lcnt as u8;

    let mut total_bytes: u16 = 0;
    let mut r = 0usize;
    while r < lcnt {
        let src = edit.lines[r].as_bytes();
        let clen = src.len().min(EDIT_MAX_COLS);
        file_page[FILE_OFF_LENS + r] = clen as u8;
        total_bytes = total_bytes.saturating_add(clen as u16);
        let row_off = FILE_OFF_TEXT + r * EDIT_MAX_COLS;
        let mut c = 0usize;
        while c < clen {
            file_page[row_off + c] = src[c];
            c += 1;
        }
        r += 1;
    }
    let digest = sha256_bytes(&file_page[FILE_OFF_LENS..FILE_OFF_TEXT + EDIT_MAX_LINES * EDIT_MAX_COLS]);
    let sha0 = digest.words[0];
    put_u16_le(file_page, FILE_OFF_BYTES, total_bytes);
    put_u32_le(file_page, FILE_OFF_SHA0, sha0);
    (lcnt as u8, total_bytes, sha0)
}

#[inline(never)]
fn unpack_file_page_into_edit(
    file_page: &[u8; 4096],
    name: &[u8],
    expected_sha0: u32,
    edit: &mut EditBuf,
) -> Option<(u8, u16, u32)> {
    if !has_magic_ver(file_page, VFS_FILE_MAGIC, VFS_FILE_VERSION) {
        return None;
    }
    let lcnt = file_page[FILE_OFF_LINES] as usize;
    if lcnt == 0 || lcnt > EDIT_MAX_LINES {
        return None;
    }
    let stored_sha0 = get_u32_le(file_page, FILE_OFF_SHA0);
    if stored_sha0 != expected_sha0 {
        return None;
    }
    let calc = sha256_bytes(&file_page[FILE_OFF_LENS..FILE_OFF_TEXT + EDIT_MAX_LINES * EDIT_MAX_COLS]);
    if calc.words[0] != stored_sha0 {
        return None;
    }

    edit.scrub_zero();
    edit.set_name(name);
    let mut total_bytes: u16 = 0;
    let mut r = 0usize;
    while r < lcnt {
        let clen = (file_page[FILE_OFF_LENS + r] as usize).min(EDIT_MAX_COLS);
        edit.lines[r].len = clen as u8;
        total_bytes = total_bytes.saturating_add(clen as u16);
        let row_off = FILE_OFF_TEXT + r * EDIT_MAX_COLS;
        let mut c = 0usize;
        while c < clen {
            let b = file_page[row_off + c];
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

#[inline(never)]
pub fn validate_filename(name: &[u8]) -> bool {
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

fn map_sess_res<T>(sess_res: Option<(Option<Result<T, VaultErr>>, bool)>) -> Result<T, VaultErr> {
    match sess_res {
        None => Err(VaultErr { msg: b"no NVMe controller attached" }),
        Some((Some(Ok(rec)), true)) => Ok(rec),
        Some((Some(Err(e)), _)) => Err(e),
        Some((_, false)) => Err(VaultErr { msg: b"NVMe clean SHST=2 shutdown failed" }),
        Some((None, _)) => Err(VaultErr { msg: b"NVMe controller init failed" }),
    }
}

/// Derives the 32-byte session Vault Master Key via Verus FIPS 180-4 SHA-256.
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

/// Saves `edit` under `name` into its dedicated `4 KiB` CoW file bank + atomic encrypted Directory.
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
        NVME_DATA_BUF.with(|file_buf| {
            NVME_SB_PAGE.with(|sb_page| {
                NVME_READ_BUF.with(|dir_buf| {
                    explicit_zero_slice(file_buf);
                    explicit_zero_slice(sb_page);
                    explicit_zero_slice(dir_buf);

                    let res = (|| -> Result<VaultOpReceipt, VaultErr> {
                        let (active_is_a, active_sb) = match read_active_superblock(sess, &wall, dir_buf) {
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

                        if active_sb.epoch >= 3 {
                            if !read_and_decrypt_dir_page(sess, &wall, &active_sb, vmk, dir_buf) {
                                return Err(VaultErr { msg: b"DIR AEAD tag mismatch (disk tampered!)" });
                            }
                        } else {
                            init_empty_dir_page(dir_buf);
                        }

                        let Some(plan) = next_cow_plan(active_is_a, &active_sb, &wall) else {
                            return Err(VaultErr { msg: b"CoW commit plan rejected by LbaWall" });
                        };
                        let Some((file_nonce_ctr, dir_nonce_ctr)) =
                            allocate_two_nonces(active_sb.nonce_counter)
                        else {
                            return Err(VaultErr { msg: b"AEAD nonce counter exhausted" });
                        };

                        // Locate existing file slot or first free slot in `0..8` (fail closed if full!).
                        let (target_slot, new_bank) = match find_dir_entry(dir_buf, name) {
                            Some(idx) => {
                                let base = VFS_DIR_HEADER_BYTES + idx * VFS_DIR_ENTRY_STRIDE;
                                let old_bank = dir_buf[base + ENT_OFF_BANK] & 1u8;
                                (idx, 1u8 - old_bank)
                            }
                            None => {
                                let mut free_idx = VAULT_MAX_FILES;
                                let mut s = 0usize;
                                while s < VAULT_MAX_FILES {
                                    let base = VFS_DIR_HEADER_BYTES + s * VFS_DIR_ENTRY_STRIDE;
                                    if dir_buf[base + ENT_OFF_USED] == 0 {
                                        free_idx = s;
                                        break;
                                    }
                                    s += 1;
                                }
                                if free_idx == VAULT_MAX_FILES {
                                    return Err(VaultErr { msg: b"vault full (8/8 files - run 'rm <file>')" });
                                }
                                (free_idx, 0u8)
                            }
                        };

                        let Some(file_lba) = compute_file_slot_lba(&wall, target_slot, new_bank) else {
                            return Err(VaultErr { msg: b"file LBA rejected by LbaWall" });
                        };

                        // Step 1: Pack & ChaCha20-Poly1305 encrypt dedicated 4 KiB file page -> Flush #1!
                        let (lines, total_bytes, sha0) = pack_edit_into_file_page(file_buf, edit);
                        let file_nonce = encode_vfs_nonce(file_nonce_ctr);
                        let file_aad = encode_vault_aad(VaultAad {
                            version: 2,
                            epoch: plan.new_epoch,
                            lba: file_lba,
                            slot_id: target_slot as u32,
                            payload_len: 4096,
                            flags: VFS_FILE_AAD_FLAGS,
                        });
                        let Some(file_tag) = aead_encrypt_in_place(vmk, &file_nonce, &file_aad, file_buf)
                        else {
                            return Err(VaultErr { msg: b"file ChaCha20-Poly1305 encrypt failed" });
                        };
                        if !write_4k_and_flush(sess, &wall, 40, 41, file_lba, plan.nlb_per_4k, file_buf) {
                            return Err(VaultErr { msg: b"NVMe walled file write/flush failed" });
                        }

                        // Step 2: Update directory entry in `dir_buf` -> Flush #2 (DIR) + Flush #3 (SB)!
                        let base = VFS_DIR_HEADER_BYTES + target_slot * VFS_DIR_ENTRY_STRIDE;
                        let mut z = 0usize;
                        while z < VFS_DIR_ENTRY_STRIDE {
                            dir_buf[base + z] = 0;
                            z += 1;
                        }
                        dir_buf[base + ENT_OFF_USED] = 1;
                        let nlen = name.len().min(VAULT_MAX_NAME);
                        dir_buf[base + ENT_OFF_NAME_LEN] = nlen as u8;
                        let mut i = 0usize;
                        while i < nlen {
                            dir_buf[base + ENT_OFF_NAME + i] = name[i];
                            i += 1;
                        }
                        dir_buf[base + ENT_OFF_BANK] = new_bank;
                        dir_buf[base + ENT_OFF_LINES] = lines;
                        put_u16_le(dir_buf, base + ENT_OFF_BYTES, total_bytes);
                        put_u32_le(dir_buf, base + ENT_OFF_SHA0, sha0);
                        put_u64_le(dir_buf, base + ENT_OFF_EPOCH, plan.new_epoch);
                        put_u64_le(dir_buf, base + ENT_OFF_NONCE, file_nonce_ctr);
                        let mut ti = 0usize;
                        while ti < 16 {
                            dir_buf[base + ENT_OFF_TAG + ti] = file_tag[ti];
                            ti += 1;
                        }

                        commit_dir_and_sb(sess, &wall, &plan, dir_nonce_ctr, vmk, dir_buf, sb_page)?;
                        Ok(VaultOpReceipt {
                            epoch: plan.new_epoch,
                            slot: plan.target_data_slot,
                            lines,
                            bytes: total_bytes,
                            sha_word0: sha0,
                        })
                    })();

                    explicit_zero_slice(file_buf);
                    clflush_slice(file_buf);
                    explicit_zero_slice(sb_page);
                    clflush_slice(sb_page);
                    explicit_zero_slice(dir_buf);
                    clflush_slice(dir_buf);
                    res
                })
            })
        })
    });
    map_sess_res(sess_res)
}

/// Lists encrypted files in the active CoW Directory Index (explicitly errors on DIR AEAD tamper!).
#[inline(never)]
pub fn vault_list_files(rt: &ProdRuntime, vmk: &[u8; 32]) -> Result<VaultListReceipt, VaultErr> {
    let sess_res = rt.with_prod_nvme_session(|sess| -> Result<VaultListReceipt, VaultErr> {
        let Some(wall) = mint_session_lba_wall(sess) else {
            return Err(VaultErr { msg: b"no CreateOS vault partition found" });
        };
        NVME_READ_BUF.with(|dir_buf| {
            explicit_zero_slice(dir_buf);
            let res = (|| -> Result<VaultListReceipt, VaultErr> {
                let mut out = VaultListReceipt {
                    epoch: 0,
                    wall_first: wall.first_lba(),
                    wall_last: wall.last_lba(),
                    count: 0,
                    files: [VaultFileInfo::empty(); VAULT_MAX_FILES],
                };
                if let Some((_is_a, sb)) = read_active_superblock(sess, &wall, dir_buf) {
                    out.epoch = sb.epoch;
                    if sb.epoch >= 3 {
                        if !read_and_decrypt_dir_page(sess, &wall, &sb, vmk, dir_buf) {
                            return Err(VaultErr { msg: b"DIR AEAD tag mismatch (disk tampered!)" });
                        }
                        let mut s = 0usize;
                        while s < VAULT_MAX_FILES {
                            let fi = read_dir_file_info(dir_buf, s);
                            if fi.used {
                                out.files[out.count] = fi;
                                out.count += 1;
                            }
                            s += 1;
                        }
                    }
                }
                Ok(out)
            })();
            explicit_zero_slice(dir_buf);
            clflush_slice(dir_buf);
            res
        })
    });
    map_sess_res(sess_res)
}

/// Decrypts & authenticates both `DIR` and the dedicated `4 KiB` `FILE[slot][bank]` page into `edit`.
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
        NVME_READ_BUF.with(|dir_buf| {
            NVME_DATA_BUF.with(|file_buf| {
                explicit_zero_slice(dir_buf);
                explicit_zero_slice(file_buf);

                let res = (|| -> Result<VaultOpReceipt, VaultErr> {
                    let Some((_is_a, sb)) = read_active_superblock(sess, &wall, dir_buf) else {
                        return Err(VaultErr { msg: b"vault superblock empty" });
                    };
                    if sb.epoch < 3 {
                        return Err(VaultErr { msg: b"vault empty (run 'save' first)" });
                    }
                    if !read_and_decrypt_dir_page(sess, &wall, &sb, vmk, dir_buf) {
                        return Err(VaultErr { msg: b"DIR AEAD tag mismatch (disk tampered!)" });
                    }
                    let Some(slot_idx) = find_dir_entry(dir_buf, name) else {
                        return Err(VaultErr { msg: b"file not found in vault (try ls)" });
                    };
                    let base = VFS_DIR_HEADER_BYTES + slot_idx * VFS_DIR_ENTRY_STRIDE;
                    let bank = dir_buf[base + ENT_OFF_BANK] & 1u8;
                    let file_epoch = get_u64_le(dir_buf, base + ENT_OFF_EPOCH);
                    let file_nonce_ctr = get_u64_le(dir_buf, base + ENT_OFF_NONCE);
                    let expected_sha0 = get_u32_le(dir_buf, base + ENT_OFF_SHA0);
                    let mut file_tag = [0u8; 16];
                    let mut ti = 0usize;
                    while ti < 16 {
                        file_tag[ti] = dir_buf[base + ENT_OFF_TAG + ti];
                        ti += 1;
                    }

                    let Some(file_lba) = compute_file_slot_lba(&wall, slot_idx, bank) else {
                        return Err(VaultErr { msg: b"file LBA outside LbaWall" });
                    };
                    if !read_4k_lba(sess, &wall, 33, file_lba, file_buf) {
                        return Err(VaultErr { msg: b"NVMe file page read failed" });
                    }
                    let file_nonce = encode_vfs_nonce(file_nonce_ctr);
                    let file_aad = encode_vault_aad(VaultAad {
                        version: 2,
                        epoch: file_epoch,
                        lba: file_lba,
                        slot_id: slot_idx as u32,
                        payload_len: 4096,
                        flags: VFS_FILE_AAD_FLAGS,
                    });
                    if !aead_decrypt_in_place(vmk, &file_nonce, &file_aad, file_buf, &file_tag) {
                        return Err(VaultErr { msg: b"file AEAD tag mismatch (disk tampered!)" });
                    }
                    match unpack_file_page_into_edit(file_buf, name, expected_sha0, edit) {
                        Some((lines, bytes, sha0)) => Ok(VaultOpReceipt {
                            epoch: sb.epoch,
                            slot: sb.active_data_slot,
                            lines,
                            bytes,
                            sha_word0: sha0,
                        }),
                        None => Err(VaultErr { msg: b"file integrity SHA-256 mismatch" }),
                    }
                })();

                explicit_zero_slice(dir_buf);
                clflush_slice(dir_buf);
                explicit_zero_slice(file_buf);
                clflush_slice(file_buf);
                res
            })
        })
    });
    map_sess_res(sess_res)
}

/// Atomically removes `name` from the encrypted CoW Directory Index (`DIR_inactive -> Flush -> SB -> Flush`).
#[inline(never)]
pub fn vault_remove_file(
    rt: &ProdRuntime,
    vmk: &[u8; 32],
    name: &[u8],
) -> Result<VaultRmReceipt, VaultErr> {
    if !validate_filename(name) {
        return Err(VaultErr { msg: b"bad filename" });
    }
    let sess_res = rt.with_prod_nvme_session(|sess| -> Result<VaultRmReceipt, VaultErr> {
        let Some(wall) = mint_session_lba_wall(sess) else {
            return Err(VaultErr { msg: b"no CreateOS vault partition (read-only)" });
        };
        if !sess.allow_write() {
            return Err(VaultErr { msg: b"bare-metal read-only lock active" });
        }
        NVME_READ_BUF.with(|dir_buf| {
            NVME_SB_PAGE.with(|sb_page| {
                explicit_zero_slice(dir_buf);
                explicit_zero_slice(sb_page);

                let res = (|| -> Result<VaultRmReceipt, VaultErr> {
                    let Some((active_is_a, active_sb)) = read_active_superblock(sess, &wall, dir_buf) else {
                        return Err(VaultErr { msg: b"vault superblock empty" });
                    };
                    if active_sb.epoch < 3 {
                        return Err(VaultErr { msg: b"vault empty" });
                    }
                    if !read_and_decrypt_dir_page(sess, &wall, &active_sb, vmk, dir_buf) {
                        return Err(VaultErr { msg: b"DIR AEAD tag mismatch (disk tampered!)" });
                    }
                    let Some(slot_idx) = find_dir_entry(dir_buf, name) else {
                        return Err(VaultErr { msg: b"file not found in vault" });
                    };
                    let Some(plan) = next_cow_plan(active_is_a, &active_sb, &wall) else {
                        return Err(VaultErr { msg: b"CoW commit plan rejected by LbaWall" });
                    };
                    let Some((dir_nonce_ctr, _)) = allocate_two_nonces(active_sb.nonce_counter) else {
                        return Err(VaultErr { msg: b"AEAD nonce counter exhausted" });
                    };

                    let base = VFS_DIR_HEADER_BYTES + slot_idx * VFS_DIR_ENTRY_STRIDE;
                    let mut z = 0usize;
                    while z < VFS_DIR_ENTRY_STRIDE {
                        dir_buf[base + z] = 0;
                        z += 1;
                    }
                    let mut remaining = 0usize;
                    let mut s = 0usize;
                    while s < VAULT_MAX_FILES {
                        if dir_buf[VFS_DIR_HEADER_BYTES + s * VFS_DIR_ENTRY_STRIDE + ENT_OFF_USED] == 1 {
                            remaining += 1;
                        }
                        s += 1;
                    }

                    commit_dir_and_sb(sess, &wall, &plan, dir_nonce_ctr, vmk, dir_buf, sb_page)?;
                    Ok(VaultRmReceipt {
                        epoch: plan.new_epoch,
                        remaining,
                    })
                })();

                explicit_zero_slice(dir_buf);
                clflush_slice(dir_buf);
                explicit_zero_slice(sb_page);
                clflush_slice(sb_page);
                res
            })
        })
    });
    map_sess_res(sess_res)
}
