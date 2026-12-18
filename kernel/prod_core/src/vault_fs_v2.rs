//! Multi-Block Encrypted NVMe Copy-on-Write File Vault v3 (`#![forbid(unsafe_code)]`).
//!
//! Phase 15C cryptographic vault design built over Verus-verified `sha256` (SHA-256 + HMAC-SHA256),
//! `aead_chacha20` (ChaCha20-Poly1305), `argon2id_mem` (Argon2id), `lba_wall`, and `nvme_rw_walled`:
//!   - **Entropy pool:** absorbs UEFI `EFI_RNG_PROTOCOL` (captured pre-ExitBootServices), TPM2 PCR0,
//!     and serialized `RDTSC` into a forward-secure SHA-256 pool (`PROD_ENTROPY: uefi_rng=1|0`).
//!   - **Keyslot & master key wrapping (`SB_A` / `SB_B`):** each vault has a random 16-byte `vault_id`,
//!     random 16-byte `kdf_salt`, and random 32-byte `master_key` AEAD-wrapped under
//!     `KEK = Argon2id(passphrase, kdf_salt)`. On enrolled disks, login authenticates directly by
//!     unwrapping the keyslot (no static auth digest needed once enrolled).
//!   - **Synthetic-IV (SIV) per-page keys (ZERO counter-based nonce reuse):**
//!     `S = HMAC-SHA256(K_syn, rand16 || aad_v3[48] || SHA-256(plaintext))`,
//!     `K_page = HMAC-SHA256(K_enc, S)`, ChaCha20-Poly1305 `nonce = [0; 12]`.
//!     Crash, retry, or disk rollback can NEVER reuse a `(key, nonce)` pair on distinct plaintexts.
//!   - **HMAC-SHA256 authenticated dual superblocks (`CREATEV3`, 224 B):** authenticated under `K_sb`
//!     with Verus-proved equal-epoch tie rejection (`a.epoch == b.epoch => None`) and immediate
//!     `epoch >= 1` readability (closes the Phase 14/15B epoch-2 data-loss bug).
//!   - **Commit ordering (`save`):** `Write(FILE_inactive) -> Flush -> Write(DIR_inactive) -> Flush ->
//!     Write(SB_inactive) -> Flush`, with NVMe Command-ID verification on every completion.
//!   - **Fatal-path scrubbing:** all active vault keys live in static `.bss` (`PROD_VAULT_SECRETS`)
//!     and are wiped by `scrub_vault_session_secrets()` on logout, `Super+L`, reboot, panic, or fatal halt.
#![forbid(unsafe_code)]

use aead_chacha20::{
    aead_encrypt_in_place, chacha20_xor_in_place, compute_aead_tag, MAX_AEAD_LEN,
};
use kernel_hal::cpu::{clflush_slice, rdtsc_serialized};
use kernel_hal::secret::{
    ct_eq_16, explicit_zero_option, explicit_zero_slice, hal_scrub_stack_below, take_boot_rng_seed,
    SecretLease,
};
use kernel_hal::types::ProdRuntime;
use kernel_hal::{KCell, ProdNvmeSession, StaticBuf};
use lba_wall::LbaWall;
use nvme_rw_walled::{
    build_flush_sqe, build_walled_write_sqe, compute_dir_slot_lba, compute_file_slot_lba,
    derive_page_key_from_siv_v3, derive_siv_and_page_key_v3, derive_vault_subkeys_v3,
    encode_superblock_v3, encode_vault_aad_v3, find_dir_slot_by_name_pure, next_cow_plan_v3,
    validate_vault_page_header_pure, VaultAadV3, VaultSuperblockV3, VAULT_MAX_FILE_SLOTS,
    VAULT_ROLE_DIR, VAULT_ROLE_FILE, VAULT_ROLE_KEYSLOT, VAULT_SB_V3_BYTES,
};
use sha256::{digest_to_be_bytes, sha256_bytes};

use crate::edit_buf_v2::{EditBuf, EDIT_MAX_COLS, EDIT_MAX_LINES, EDIT_MAX_NAME};
use crate::nvme_probe::{
    mint_session_lba_wall, read_4k_lba, read_active_superblock_v3, read_vault_keyslot,
    KeyslotReadState, SbV3ReadState, NVME_DATA_BUF, NVME_READ_BUF, NVME_SB_PAGE,
};
use crate::vault_probe::derive_vmk_from_lease;

/// Forward-secure 32-byte SHA-256 entropy pool seeded from UEFI `EFI_RNG_PROTOCOL` + TPM + TSC.
static VAULT_ENTROPY_POOL: StaticBuf<32> = StaticBuf::new();
static VAULT_ENTROPY_CTR: KCell<u64> = KCell::new();

/// In-session monotonic epoch floor (prevents mid-session rollback).
static VAULT_MIN_EPOCH: KCell<u64> = KCell::new();
static VAULT_TPM_NV_ACTIVE: KCell<bool> = KCell::new();

/// Active unlocked session vault secrets kept in `.bss` (never on stack) so `prod_fatal_scrub_all`
/// always wipes them on fatal halt, exception, panic, `Super+L`, or reboot.
#[derive(Copy, Clone)]
struct VaultSessionSecrets {
    k_syn: [u8; 32],
    k_enc: [u8; 32],
    k_sb: [u8; 32],
    vault_id: [u8; 16],
    kdf_salt: [u8; 16],
    wrap_siv: [u8; 32],
    wrapped_mk: [u8; 32],
    wrap_tag: [u8; 16],
    from_disk_keyslot: bool,
}

static PROD_VAULT_SECRETS: KCell<VaultSessionSecrets> = KCell::new();
static PROD_VAULT_LIST: KCell<VaultListReceipt> = KCell::new();
static EMPTY_VAULT_LIST_OPT: Option<VaultListReceipt> = Some(VaultListReceipt::empty());

const ZERO_NONCE: [u8; 12] = [0u8; 12];

pub const VAULT_MAX_FILES: usize = VAULT_MAX_FILE_SLOTS; // 8 dedicated CoW file slots
pub const VAULT_MAX_NAME: usize = EDIT_MAX_NAME;         // 20 bytes

const VFS_DIR_MAGIC: &[u8; 8] = b"CRVFS003";
const VFS_DIR_VERSION: u32 = 3;
const VFS_DIR_HEADER_BYTES: usize = 64;
const VFS_DIR_ENTRY_STRIDE: usize = 128; // 64 + 8 * 128 = 1088 <= 4096 B

const VFS_FILE_MAGIC: &[u8; 8] = b"CRFIL003";
const VFS_FILE_VERSION: u32 = 3;
const FILE_OFF_LINES: usize = 12;
const FILE_OFF_BYTES: usize = 16;
const FILE_OFF_SHA0: usize = 20;
const FILE_OFF_LENS: usize = 32; // [32..64] = 32 line lengths
const FILE_OFF_TEXT: usize = 64; // [64..2112] = 32 * 64 chars

// Directory entry layout (128 B per slot in `DIR_0` / `DIR_1`):
//   [0]      used (0 or 1)
//   [1]      name_len (1..=20)
//   [2..22]  name bytes
//   [22]     active_bank (0 or 1)
//   [23]     lines (1..=32)
//   [24..26] total_bytes (u16 LE)
//   [28..32] sha_word0 (u32 LE)
//   [32..40] file_epoch (u64 LE)
//   [40..72] file_siv[32] (Synthetic-IV for `K_page = HMAC-SHA256(K_enc, file_siv)`)
//   [72..88] file_tag[16] (Poly1305 AEAD tag authenticating `FILE[slot][active_bank]`)
const ENT_OFF_USED: usize = 0;
const ENT_OFF_NAME_LEN: usize = 1;
const ENT_OFF_NAME: usize = 2;
const ENT_OFF_BANK: usize = 22;
const ENT_OFF_LINES: usize = 23;
const ENT_OFF_BYTES: usize = 24;
const ENT_OFF_SHA0: usize = 28;
const ENT_OFF_EPOCH: usize = 32;
const ENT_OFF_SIV: usize = 40;
const ENT_OFF_TAG: usize = 72;

#[derive(Copy, Clone)]
pub enum VaultUnlockResult {
    UnlockedFromKeyslot { epoch: u64 },
    UnlockedFreshEnroll,
    UnlockedVaultCorrupt,
    AuthRejected,
}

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

impl VaultListReceipt {
    pub const fn empty() -> Self {
        Self {
            epoch: 0,
            wall_first: 0,
            wall_last: 0,
            count: 0,
            files: [VaultFileInfo::empty(); VAULT_MAX_FILES],
        }
    }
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

fn vault_floor_get() -> u64 {
    VAULT_MIN_EPOCH.with(|slot| slot.unwrap_or(0))
}

fn vault_floor_raise(epoch: u64) {
    VAULT_MIN_EPOCH.with(|slot| {
        let cur = slot.unwrap_or(0);
        *slot = Some(cur.max(epoch));
    });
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

#[inline(never)]
fn zero_flush(buf: &mut [u8]) {
    explicit_zero_slice(buf);
    clflush_slice(buf);
}

#[inline(never)]
fn encode_keyslot_aad(vault_id: [u8; 16]) -> [u8; 48] {
    encode_vault_aad_v3(&VaultAadV3 {
        version: 3,
        vault_id,
        role: VAULT_ROLE_KEYSLOT,
        bank: 0,
        epoch: 0,
        lba: 0,
        slot_id: 0,
        payload_len: 32,
    })
}

#[inline(never)]
fn open_active_sb_and_dir(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    sec: &VaultSessionSecrets,
    dir_buf: &mut [u8; 4096],
    min_ep: u64,
    allow_unformatted: bool,
) -> Result<Option<(bool, VaultSuperblockV3)>, VaultErr> {
    match read_active_superblock_v3(sess, wall, dir_buf, &sec.k_sb, min_ep) {
        SbV3ReadState::Active { is_a, sb } => {
            vault_floor_raise(sb.epoch);
            if !read_and_decrypt_dir_page_v3(sess, wall, &sb, sec, dir_buf) {
                return Err(VaultErr { msg: b"DIR AEAD tag mismatch (disk tampered!)" });
            }
            Ok(Some((is_a, sb)))
        }
        SbV3ReadState::Unformatted => {
            if allow_unformatted {
                init_empty_dir_page(dir_buf);
                Ok(None)
            } else {
                Err(VaultErr { msg: b"vault empty (run 'save' first)" })
            }
        }
        SbV3ReadState::IoOrCorrupt => {
            Err(VaultErr { msg: b"SB I/O error, MAC fail, or tie (refusing overwrite)" })
        }
    }
}

/// Absorbs the one-shot UEFI `EFI_RNG_PROTOCOL` boot seed + 256-bit hardware `TPM2_GetRandom(32)`
/// entropy + TPM2 PCR0 + TSC into the forward-secure entropy pool (`+0` HAL asm).
/// Returns `true` iff firmware provided a non-zero `EFI_RNG_PROTOCOL` seed.
#[inline(never)]
pub fn init_vault_entropy(rt: &ProdRuntime, trep: &kernel_hal::tpm2::Tpm2AemReport) -> bool {
    let mut uefi_seed = [0u8; 32];
    let uefi_ok = take_boot_rng_seed(&mut uefi_seed);
    let t0 = rdtsc_serialized().raw();
    let hz = rt.timer_report().tsc_hz;
    let t1 = rdtsc_serialized().raw();
    let mut inp = [0u8; 96];
    let mut i = 0usize;
    while i < 32 {
        inp[i] = uefi_seed[i];
        i += 1;
    }
    put_u64_le(&mut inp, 32, t0);
    put_u64_le(&mut inp, 40, hz ^ t1);
    put_u64_le(&mut inp, 48, trep.pcr0_prefix as u64);
    put_u64_le(&mut inp, 56, if uefi_ok { 0x5545_4649_524E_4731 } else { 0x4641_4C4C_4241_434B });
    // Mix up to 256 bits of independent hardware TRNG entropy via `TPM2_GetRandom(32)` (0x017B)
    // whenever a CRB TPM 2.0 is ready (eliminates low-entropy fallback when UEFI RNG is absent!).
    if trep.crb_ready {
        let cmd: [u8; 12] = [
            0x80, 0x01,             // TPM_ST_NO_SESSIONS
            0x00, 0x00, 0x00, 0x0C, // commandSize = 12
            0x00, 0x00, 0x01, 0x7B, // TPM_CC_GetRandom
            0x00, 0x20,             // bytesRequested = 32
        ];
        let mut rsp = [0u8; 64];
        if let Ok(n) = rt.tpm2_crb_transact(&cmd, &mut rsp) {
            if n >= 12
                && tpm2_aem::parse_crb_response_header(&rsp[..n])
                    .is_some_and(|h| h.rc == tpm2_aem::TPM2_RC_SUCCESS)
            {
                let got = (u16::from_be_bytes([rsp[10], rsp[11]]) as usize).min(32);
                if 12 + got <= n {
                    let mut ri = 0usize;
                    while ri < got {
                        inp[64 + ri] = rsp[12 + ri];
                        ri += 1;
                    }
                }
            }
        }
        explicit_zero_slice(&mut rsp);
    }
    let d = sha256_bytes(&inp);
    let mut mixed = digest_to_be_bytes(&d);
    VAULT_ENTROPY_POOL.with(|pool| {
        let mut k = 0usize;
        while k < 32 {
            pool[k] = mixed[k];
            k += 1;
        }
    });
    VAULT_ENTROPY_CTR.with(|c| *c = Some(1));
    if trep.nv_counter > 0 {
        vault_floor_raise(trep.nv_counter);
        VAULT_TPM_NV_ACTIVE.with(|f| *f = Some(true));
    } else {
        VAULT_TPM_NV_ACTIVE.with(|f| *f = Some(false));
    }
    explicit_zero_slice(&mut uefi_seed);
    explicit_zero_slice(&mut inp);
    explicit_zero_slice(&mut mixed);
    hal_scrub_stack_below();
    uefi_ok
}

/// Forward-secure 16-byte draw from `VAULT_ENTROPY_POOL` (reseeds pool immediately after draw).
#[inline(never)]
fn vault_next_rand16(domain: u8, extra: u64) -> [u8; 16] {
    let ctr = VAULT_ENTROPY_CTR.with(|c| {
        let v = c.unwrap_or(0).wrapping_add(1);
        *c = Some(v);
        v
    });
    let tsc = rdtsc_serialized().raw();
    let mut out16 = [0u8; 16];
    VAULT_ENTROPY_POOL.with(|pool| {
        let mut inp = [0u8; 64];
        let mut i = 0usize;
        while i < 32 {
            inp[i] = pool[i];
            i += 1;
        }
        put_u64_le(&mut inp, 32, tsc);
        put_u64_le(&mut inp, 40, ctr);
        put_u64_le(&mut inp, 48, extra);
        inp[56] = domain;
        inp[57] = 0x56; // 'V'
        inp[58] = 0x33; // '3'

        // Draw output block
        inp[59] = 0x01;
        let mut out32 = digest_to_be_bytes(&sha256_bytes(&inp));
        let mut j = 0usize;
        while j < 16 {
            out16[j] = out32[j];
            j += 1;
        }
        // Forward-secure pool ratchet
        inp[59] = 0x02;
        let mut next_pool = digest_to_be_bytes(&sha256_bytes(&inp));
        let mut k = 0usize;
        while k < 32 {
            pool[k] = next_pool[k];
            k += 1;
        }
        explicit_zero_slice(&mut inp);
        explicit_zero_slice(&mut out32);
        explicit_zero_slice(&mut next_pool);
    });
    hal_scrub_stack_below();
    out16
}

/// Branchless Z3-proved AEAD open (`kernel_hal::secret::ct_eq_16` — 18 insns, 0 branches)
/// with immediate volatile zeroing + stack scrub so LLVM cannot re-introduce short-circuit
/// Poly1305 tag branches or dead-store-eliminate `otk`/`block0`/`ks[64]`.
#[inline(never)]
fn vault_aead_open_ct(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    buf: &mut [u8],
    tag: &[u8; 16],
) -> bool {
    if aad.len() > MAX_AEAD_LEN || buf.len() > MAX_AEAD_LEN {
        explicit_zero_slice(buf);
        return false;
    }
    let mut expected = compute_aead_tag(key, nonce, aad, buf);
    let tag_ok = ct_eq_16(&expected, tag);
    explicit_zero_slice(&mut expected);
    if !tag_ok {
        explicit_zero_slice(buf);
        hal_scrub_stack_below();
        return false;
    }
    let ok = chacha20_xor_in_place(key, 1, nonce, buf);
    if !ok {
        explicit_zero_slice(buf);
    }
    hal_scrub_stack_below();
    ok
}

/// Volatile-zeroes active session vault subkeys + directory list and irreversibly forward-ratchets
/// `VAULT_ENTROPY_POOL` (destroying pre-lock entropy while keeping post-relock SIV entropy strong).
/// Called on logout, failed auth, and `Super+L`. Full zero-flush runs in `fatal_scrub_vault_secrets`.
#[inline(never)]
pub fn scrub_vault_session_secrets() {
    PROD_VAULT_SECRETS.with(|slot| {
        explicit_zero_option(slot);
    });
    PROD_VAULT_LIST.with(|slot| {
        explicit_zero_option(slot);
    });
    let mut discard = vault_next_rand16(0xEE, 0x5055_5247_454C_4F43);
    explicit_zero_slice(&mut discard);
    VAULT_ENTROPY_POOL.with(|pool| {
        clflush_slice(pool);
    });
    hal_scrub_stack_below();
}

/// Lock-free fatal-exit wipe of vault session subkeys + entropy pool (never deadlocks on fault).
#[inline(never)]
pub fn fatal_scrub_vault_secrets() {
    PROD_VAULT_SECRETS.fatal_zero_raw();
    VAULT_ENTROPY_POOL.fatal_zero_raw();
    PROD_VAULT_LIST.fatal_zero_raw();
}

/// Returns whether the currently unlocked vault session was authenticated via an on-disk `KSL3`
/// keyslot unwrap (`true`) vs. fresh enrollment (`false`).
pub fn vault_is_enrolled_session() -> bool {
    PROD_VAULT_SECRETS.with(|slot| slot.as_ref().is_some_and(|s| s.from_disk_keyslot))
}

fn has_magic_ver(page: &[u8; 4096], magic: &[u8; 8], ver: u32) -> bool {
    validate_vault_page_header_pure(page, magic, ver)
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
fn encrypt_page_siv(
    sec: &VaultSessionSecrets,
    role: u8,
    bank: u8,
    epoch: u64,
    lba: u64,
    slot_id: u32,
    page: &mut [u8; 4096],
) -> Option<([u8; 32], [u8; 16])> {
    let aad = encode_vault_aad_v3(&VaultAadV3 {
        version: 3,
        vault_id: sec.vault_id,
        role,
        bank,
        epoch,
        lba,
        slot_id,
        payload_len: 4096,
    });
    let mut pt_hash = digest_to_be_bytes(&sha256_bytes(page));
    let mut rand16 = vault_next_rand16(role, lba ^ epoch);
    let (siv, mut k_page) = derive_siv_and_page_key_v3(&sec.k_syn, &sec.k_enc, &rand16, &aad, &pt_hash);
    let tag_opt = aead_encrypt_in_place(&k_page, &ZERO_NONCE, &aad, page);
    explicit_zero_slice(&mut k_page);
    explicit_zero_slice(&mut pt_hash);
    explicit_zero_slice(&mut rand16);
    hal_scrub_stack_below();
    tag_opt.map(|tag| (siv, tag))
}

#[inline(never)]
fn decrypt_page_siv(
    sec: &VaultSessionSecrets,
    role: u8,
    bank: u8,
    epoch: u64,
    lba: u64,
    slot_id: u32,
    siv: &[u8; 32],
    tag: &[u8; 16],
    page: &mut [u8; 4096],
) -> bool {
    let aad = encode_vault_aad_v3(&VaultAadV3 {
        version: 3,
        vault_id: sec.vault_id,
        role,
        bank,
        epoch,
        lba,
        slot_id,
        payload_len: 4096,
    });
    let mut k_page = derive_page_key_from_siv_v3(&sec.k_enc, siv);
    let ok = vault_aead_open_ct(&k_page, &ZERO_NONCE, &aad, page, tag);
    explicit_zero_slice(&mut k_page);
    hal_scrub_stack_below();
    ok
}

#[inline(never)]
fn commit_dir_and_sb_v3(
    rt: &ProdRuntime,
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    plan: &nvme_rw_walled::CowCommitPlan,
    sec: &mut VaultSessionSecrets,
    dir_page: &mut [u8; 4096],
    sb_page: &mut [u8; 4096],
) -> Result<(), VaultErr> {
    let Some((dir_siv, dir_tag)) = encrypt_page_siv(
        sec,
        VAULT_ROLE_DIR,
        plan.target_data_slot,
        plan.new_epoch,
        plan.target_data_lba,
        plan.target_data_slot as u32,
        dir_page,
    ) else {
        return Err(VaultErr { msg: b"DIR SIV ChaCha20-Poly1305 encrypt failed" });
    };
    if !write_4k_and_flush(sess, wall, 42, 43, plan.target_data_lba, plan.nlb_per_4k, dir_page) {
        return Err(VaultErr { msg: b"NVMe walled DIR write/flush failed" });
    }
    let new_sb = VaultSuperblockV3 {
        epoch: plan.new_epoch,
        active_data_slot: plan.target_data_slot,
        tpm_nv_counter: plan.new_epoch,
        vault_id: sec.vault_id,
        kdf_salt: sec.kdf_salt,
        wrap_siv: sec.wrap_siv,
        wrapped_mk: sec.wrapped_mk,
        wrap_tag: sec.wrap_tag,
        dir_siv,
        dir_tag,
    };
    let sb_slot_bit: u8 = if plan.target_is_a { 0u8 } else { 1u8 };
    let mut sb_bytes = encode_superblock_v3(&new_sb, sb_slot_bit, &sec.k_sb);
    explicit_zero_slice(sb_page);
    let mut k = 0usize;
    while k < VAULT_SB_V3_BYTES {
        sb_page[k] = sb_bytes[k];
        k += 1;
    }
    explicit_zero_slice(&mut sb_bytes);
    if !write_4k_and_flush(sess, wall, 44, 45, plan.target_sb_lba, plan.nlb_per_4k, sb_page) {
        return Err(VaultErr { msg: b"NVMe walled SB write/flush failed" });
    }
    let tpm_active = VAULT_TPM_NV_ACTIVE.with(|f| f.unwrap_or(false));
    if tpm_active {
        let mut cmd = [0u8; 64];
        let mut rsp = [0u8; 64];
        let mut nv_inc_ok = false;
        if let Some(len) = tpm2_aem::encode_nv_increment(&mut cmd, tpm2_aem::TPM2_NV_COUNTER_INDEX) {
            if let Ok(n) = rt.tpm2_crb_transact(&cmd[..len], &mut rsp) {
                if tpm2_aem::parse_crb_response_header(&rsp[..n])
                    .is_some_and(|h| h.rc == tpm2_aem::TPM2_RC_SUCCESS)
                {
                    nv_inc_ok = true;
                    if let Some(rlen) =
                        tpm2_aem::encode_nv_read(&mut cmd, tpm2_aem::TPM2_NV_COUNTER_INDEX, 8)
                    {
                        if let Ok(rn) = rt.tpm2_crb_transact(&cmd[..rlen], &mut rsp) {
                            if let Some(ctr) = tpm2_aem::parse_nv_read_u64_response(&rsp[..rn]) {
                                if ctr > 0 {
                                    vault_floor_raise(ctr);
                                }
                            }
                        }
                    }
                }
            }
        }
        explicit_zero_slice(&mut cmd);
        explicit_zero_slice(&mut rsp);
        hal_scrub_stack_below();
        if !nv_inc_ok {
            return Err(VaultErr { msg: b"TPM2 NV anti-rollback increment failed" });
        }
    }
    vault_floor_raise(plan.new_epoch);
    sec.from_disk_keyslot = true;
    Ok(())
}

#[inline(never)]
fn read_and_decrypt_dir_page_v3(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    sb: &VaultSuperblockV3,
    sec: &VaultSessionSecrets,
    page: &mut [u8; 4096],
) -> bool {
    let Some(dir_lba) = compute_dir_slot_lba(wall, sb.active_data_slot) else {
        explicit_zero_slice(page);
        return false;
    };
    if !read_4k_lba(sess, wall, 32, dir_lba, page) {
        explicit_zero_slice(page);
        return false;
    }
    if !decrypt_page_siv(
        sec,
        VAULT_ROLE_DIR,
        sb.active_data_slot,
        sb.epoch,
        dir_lba,
        sb.active_data_slot as u32,
        &sb.dir_siv,
        &sb.dir_tag,
        page,
    ) {
        explicit_zero_slice(page);
        return false;
    }
    if !has_magic_ver(page, VFS_DIR_MAGIC, VFS_DIR_VERSION) {
        explicit_zero_slice(page);
        return false;
    }
    true
}

fn find_dir_entry(dir_page: &[u8; 4096], name: &[u8]) -> Option<usize> {
    find_dir_slot_by_name_pure(dir_page, name)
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
    let lcnt = edit.line_count().min(EDIT_MAX_LINES).max(1);
    file_page[FILE_OFF_LINES] = lcnt as u8;

    let mut total_bytes: u16 = 0;
    let mut r = 0usize;
    while r < lcnt {
        let src = edit.line_bytes(r);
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
    session_gen: u64,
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

    let total_bytes = edit.load_vault_page_lines(
        name,
        lcnt,
        file_page,
        FILE_OFF_LENS,
        FILE_OFF_TEXT,
        session_gen,
    );
    Some((lcnt as u8, total_bytes, stored_sha0))
}

#[inline(always)]
pub fn validate_filename(name: &[u8]) -> bool {
    nvme_rw_walled::validate_vault_filename_pure(name)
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

fn with_active_vault_secrets<R>(
    f: impl FnOnce(&mut VaultSessionSecrets) -> Result<R, VaultErr>,
) -> Result<R, VaultErr> {
    PROD_VAULT_SECRETS.with(|slot| match slot.as_mut() {
        Some(sec) => f(sec),
        None => Err(VaultErr { msg: b"vault unavailable or corrupt (refusing overwrite)" }),
    })
}

/// Authenticates the user passphrase against an existing on-disk `CREATEV3` AEAD-wrapped keyslot
/// when present, OR authenticates against the first-boot bootstrap digest on an unformatted/diskless
/// boot and enrolls a fresh random `(vault_id, kdf_salt, master_key)` wrapped under Argon2id `KEK`.
///
/// On `IoOrCorrupt` disks, never overwrites or auto-initializes: leaves `PROD_VAULT_SECRETS = None`.
#[inline(never)]
pub fn unlock_or_enroll_vault(
    rt: &ProdRuntime,
    lease: &SecretLease,
    bootstrap_digest: &[u8; 32],
) -> VaultUnlockResult {
    let res = unlock_or_enroll_vault_inner(rt, lease, bootstrap_digest);
    hal_scrub_stack_below();
    res
}

#[inline(never)]
fn unlock_or_enroll_vault_inner(
    rt: &ProdRuntime,
    lease: &SecretLease,
    bootstrap_digest: &[u8; 32],
) -> VaultUnlockResult {
    PROD_VAULT_SECRETS.with(|slot| explicit_zero_option(slot));

    // Step 1: Strictly read-only inspection of NVMe `SB_A`/`SB_B` for an existing Vault v3 keyslot.
    let ks_state: KeyslotReadState = match rt.with_prod_nvme_session(|sess| -> KeyslotReadState {
        let Some(wall) = mint_session_lba_wall(sess) else {
            return KeyslotReadState::Unformatted;
        };
        NVME_READ_BUF.with(|buf| {
            explicit_zero_slice(buf);
            let st = read_vault_keyslot(sess, &wall, buf);
            zero_flush(buf);
            st
        })
    }) {
        None => KeyslotReadState::Unformatted,
        Some((Some(st), true)) => st,
        Some(_) => KeyslotReadState::IoOrCorrupt,
    };

    match ks_state {
        KeyslotReadState::Present(ks) => {
            // Enrolled vault on disk: authenticate passphrase directly via Argon2id KEK + AEAD unwrap!
            let mut kek = [0u8; 32];
            if !derive_vmk_from_lease(lease, &ks.kdf_salt, &mut kek) {
                explicit_zero_slice(&mut kek);
                return VaultUnlockResult::AuthRejected;
            }
            let keyslot_aad = encode_keyslot_aad(ks.vault_id);
            let (mut ks_syn, mut ks_enc, mut ks_unused) = derive_vault_subkeys_v3(&kek, &ks.vault_id);
            let mut kek_wrap_key = derive_page_key_from_siv_v3(&ks_enc, &ks.wrap_siv);
            explicit_zero_slice(&mut ks_syn);
            explicit_zero_slice(&mut ks_enc);
            explicit_zero_slice(&mut ks_unused);
            let mut mk = ks.wrapped_mk;
            let unwrapped = vault_aead_open_ct(&kek_wrap_key, &ZERO_NONCE, &keyslot_aad, &mut mk, &ks.wrap_tag);
            explicit_zero_slice(&mut kek);
            explicit_zero_slice(&mut kek_wrap_key);
            if !unwrapped {
                explicit_zero_slice(&mut mk);
                return VaultUnlockResult::AuthRejected;
            }
            let (mut k_syn, mut k_enc, mut k_sb) = derive_vault_subkeys_v3(&mk, &ks.vault_id);
            explicit_zero_slice(&mut mk);

            // Verify the HMAC-SHA256 superblock on disk under `k_sb` before trusting epoch/state.
            let min_ep = vault_floor_get();
            let sb_auth = rt.with_prod_nvme_session(|sess| -> Option<u64> {
                let wall = mint_session_lba_wall(sess)?;
                NVME_READ_BUF.with(|buf| {
                    explicit_zero_slice(buf);
                    let res = match read_active_superblock_v3(sess, &wall, buf, &k_sb, min_ep) {
                        SbV3ReadState::Active { sb, .. } => {
                            vault_floor_raise(sb.epoch);
                            Some(sb.epoch)
                        }
                        SbV3ReadState::Unformatted | SbV3ReadState::IoOrCorrupt => None,
                    };
                    zero_flush(buf);
                    res
                })
            });
            let out = match sb_auth {
                Some((Some(Some(epoch)), true)) => {
                    PROD_VAULT_SECRETS.with(|slot| {
                        *slot = Some(VaultSessionSecrets {
                            k_syn,
                            k_enc,
                            k_sb,
                            vault_id: ks.vault_id,
                            kdf_salt: ks.kdf_salt,
                            wrap_siv: ks.wrap_siv,
                            wrapped_mk: ks.wrapped_mk,
                            wrap_tag: ks.wrap_tag,
                            from_disk_keyslot: true,
                        });
                    });
                    VaultUnlockResult::UnlockedFromKeyslot { epoch }
                }
                _ => VaultUnlockResult::UnlockedVaultCorrupt,
            };
            explicit_zero_slice(&mut k_syn);
            explicit_zero_slice(&mut k_enc);
            explicit_zero_slice(&mut k_sb);
            out
        }
        KeyslotReadState::Unformatted => {
            if !lease.verify_sha256_padded_ct(bootstrap_digest) {
                return VaultUnlockResult::AuthRejected;
            }
            let mut vault_id = vault_next_rand16(0xA1, 1);
            vault_id[0] |= 1;
            let mut kdf_salt = vault_next_rand16(0xA2, 2);
            kdf_salt[0] |= 1;
            let mut mk_lo = vault_next_rand16(0xA3, 3);
            let mut mk_hi = vault_next_rand16(0xA4, 4);
            let mut mk = [0u8; 32];
            mk[..16].copy_from_slice(&mk_lo);
            mk[16..].copy_from_slice(&mk_hi);
            explicit_zero_slice(&mut mk_lo);
            explicit_zero_slice(&mut mk_hi);

            let mut kek = [0u8; 32];
            if !derive_vmk_from_lease(lease, &kdf_salt, &mut kek) {
                explicit_zero_slice(&mut mk);
                explicit_zero_slice(&mut kek);
                return VaultUnlockResult::UnlockedVaultCorrupt;
            }
            let keyslot_aad = encode_keyslot_aad(vault_id);
            let mut mk_hash = digest_to_be_bytes(&sha256_bytes(&mk));
            let mut rand16 = vault_next_rand16(VAULT_ROLE_KEYSLOT, 5);
            let (mut ks_syn, mut ks_enc, mut ks_unused) = derive_vault_subkeys_v3(&kek, &vault_id);
            let (wrap_siv, mut kek_wrap_key) =
                derive_siv_and_page_key_v3(&ks_syn, &ks_enc, &rand16, &keyslot_aad, &mk_hash);
            explicit_zero_slice(&mut ks_syn);
            explicit_zero_slice(&mut ks_enc);
            explicit_zero_slice(&mut ks_unused);
            let mut wrapped_mk = mk;
            let wrap_tag_opt = aead_encrypt_in_place(&kek_wrap_key, &ZERO_NONCE, &keyslot_aad, &mut wrapped_mk);
            explicit_zero_slice(&mut kek);
            explicit_zero_slice(&mut kek_wrap_key);
            explicit_zero_slice(&mut mk_hash);
            explicit_zero_slice(&mut rand16);
            hal_scrub_stack_below();

            let Some(wrap_tag) = wrap_tag_opt else {
                explicit_zero_slice(&mut mk);
                return VaultUnlockResult::UnlockedVaultCorrupt;
            };
            let (mut k_syn, mut k_enc, mut k_sb) = derive_vault_subkeys_v3(&mk, &vault_id);
            explicit_zero_slice(&mut mk);
            PROD_VAULT_SECRETS.with(|slot| {
                *slot = Some(VaultSessionSecrets {
                    k_syn,
                    k_enc,
                    k_sb,
                    vault_id,
                    kdf_salt,
                    wrap_siv,
                    wrapped_mk,
                    wrap_tag,
                    from_disk_keyslot: false,
                });
            });
            explicit_zero_slice(&mut k_syn);
            explicit_zero_slice(&mut k_enc);
            explicit_zero_slice(&mut k_sb);
            VaultUnlockResult::UnlockedFreshEnroll
        }
        KeyslotReadState::IoOrCorrupt => {
            if !lease.verify_sha256_padded_ct(bootstrap_digest) {
                return VaultUnlockResult::AuthRejected;
            }
            VaultUnlockResult::UnlockedVaultCorrupt
        }
    }
}

/// Saves `edit` under `name` into its dedicated `4 KiB` CoW file bank + atomic SIV-encrypted Directory
/// + HMAC-SHA256 authenticated Superblock (`epoch = 1` on first save, `epoch + 1` thereafter).
#[inline(never)]
pub fn vault_save_file(
    rt: &ProdRuntime,
    name: &[u8],
    edit: &EditBuf,
) -> Result<VaultOpReceipt, VaultErr> {
    if !validate_filename(name) {
        return Err(VaultErr { msg: b"bad filename (use a-z 0-9 . _ -, <=20B)" });
    }
    let out = with_active_vault_secrets(|sec| {
        let min_ep = vault_floor_get();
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
                            let active_opt = open_active_sb_and_dir(sess, &wall, sec, dir_buf, min_ep, true)?;

                            let Some(plan) = next_cow_plan_v3(active_opt, &wall) else {
                                return Err(VaultErr { msg: b"CoW commit plan rejected by LbaWall" });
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

                            // Step 1: Pack & SIV ChaCha20-Poly1305 encrypt dedicated 4 KiB file page -> Flush #1!
                            let (lines, total_bytes, sha0) = pack_edit_into_file_page(file_buf, edit);
                            let Some((file_siv, file_tag)) = encrypt_page_siv(
                                sec,
                                VAULT_ROLE_FILE,
                                new_bank,
                                plan.new_epoch,
                                file_lba,
                                target_slot as u32,
                                file_buf,
                            ) else {
                                return Err(VaultErr { msg: b"file SIV ChaCha20-Poly1305 encrypt failed" });
                            };
                            if !write_4k_and_flush(sess, &wall, 40, 41, file_lba, plan.nlb_per_4k, file_buf) {
                                return Err(VaultErr { msg: b"NVMe walled file write/flush failed" });
                            }

                            // Step 2: Update directory entry in `dir_buf` -> Flush #2 (DIR) + Flush #3 (HMAC SB)!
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
                            let mut si = 0usize;
                            while si < 32 {
                                dir_buf[base + ENT_OFF_SIV + si] = file_siv[si];
                                si += 1;
                            }
                            let mut ti = 0usize;
                            while ti < 16 {
                                dir_buf[base + ENT_OFF_TAG + ti] = file_tag[ti];
                                ti += 1;
                            }

                            commit_dir_and_sb_v3(rt, sess, &wall, &plan, sec, dir_buf, sb_page)?;
                            Ok(VaultOpReceipt {
                                epoch: plan.new_epoch,
                                slot: plan.target_data_slot,
                                lines,
                                bytes: total_bytes,
                                sha_word0: sha0,
                            })
                        })();

                        zero_flush(file_buf);
                        zero_flush(sb_page);
                        zero_flush(dir_buf);
                        res
                    })
                })
            })
        });
        map_sess_res(sess_res)
    });
    hal_scrub_stack_below();
    out
}

/// Lists encrypted files in the active authenticated CoW Directory Index (any `epoch >= 1`!)
/// into static `.bss` storage and invokes `f(&VaultListReceipt)` with zero stack copies.
#[inline(never)]
pub fn with_vault_list_files<R>(
    rt: &ProdRuntime,
    f: impl FnOnce(&VaultListReceipt) -> R,
) -> Result<R, VaultErr> {
    PROD_VAULT_LIST.init_if_none_from_static(&EMPTY_VAULT_LIST_OPT);
    let fill_res = with_active_vault_secrets(|sec| {
        PROD_VAULT_LIST.with(|slot| {
            let Some(out) = slot.as_mut() else {
                return Err(VaultErr { msg: b"vault list buffer uninitialized" });
            };
            let sess_res = rt.with_prod_nvme_session(|sess| -> Result<(), VaultErr> {
                let Some(wall) = mint_session_lba_wall(sess) else {
                    return Err(VaultErr { msg: b"no CreateOS vault partition found" });
                };
                NVME_READ_BUF.with(|dir_buf| {
                    explicit_zero_slice(dir_buf);
                    let res = (|| -> Result<(), VaultErr> {
                        out.epoch = 0;
                        out.count = 0;
                        out.wall_first = wall.first_lba();
                        out.wall_last = wall.last_lba();
                        let min_ep = vault_floor_get();
                        if let Some((_, sb)) = open_active_sb_and_dir(sess, &wall, sec, dir_buf, min_ep, true)? {
                            out.epoch = sb.epoch;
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
                        Ok(())
                    })();
                    zero_flush(dir_buf);
                    res
                })
            });
            map_sess_res(sess_res)
        })
    });
    hal_scrub_stack_below();
    fill_res?;
    PROD_VAULT_LIST.with(|slot| match slot.as_ref() {
        Some(out) => Ok(f(out)),
        None => Err(VaultErr { msg: b"vault list buffer uninitialized" }),
    })
}

/// Decrypts & authenticates both `DIR` and `FILE[slot][bank]` via SIV per-page keys into `edit`.
#[inline(never)]
pub fn vault_load_file(
    rt: &ProdRuntime,
    name: &[u8],
    edit: &mut EditBuf,
    session_gen: u64,
) -> Result<VaultOpReceipt, VaultErr> {
    if !validate_filename(name) {
        return Err(VaultErr { msg: b"bad filename" });
    }
    let out = with_active_vault_secrets(|sec| {
        let sess_res = rt.with_prod_nvme_session(|sess| -> Result<VaultOpReceipt, VaultErr> {
            let Some(wall) = mint_session_lba_wall(sess) else {
                return Err(VaultErr { msg: b"no CreateOS vault partition found" });
            };
            NVME_READ_BUF.with(|dir_buf| {
                NVME_DATA_BUF.with(|file_buf| {
                    explicit_zero_slice(dir_buf);
                    explicit_zero_slice(file_buf);

                    let min_ep = vault_floor_get();
                    let res = (|| -> Result<VaultOpReceipt, VaultErr> {
                        let Some((_, sb)) = open_active_sb_and_dir(sess, &wall, sec, dir_buf, min_ep, false)? else {
                            return Err(VaultErr { msg: b"vault empty (run 'save' first)" });
                        };
                        let Some(slot_idx) = find_dir_entry(dir_buf, name) else {
                            return Err(VaultErr { msg: b"file not found in vault (try ls)" });
                        };
                        let base = VFS_DIR_HEADER_BYTES + slot_idx * VFS_DIR_ENTRY_STRIDE;
                        let bank = dir_buf[base + ENT_OFF_BANK] & 1u8;
                        let file_epoch = get_u64_le(dir_buf, base + ENT_OFF_EPOCH);
                        let expected_sha0 = get_u32_le(dir_buf, base + ENT_OFF_SHA0);
                        let mut file_siv = [0u8; 32];
                        let mut si = 0usize;
                        while si < 32 {
                            file_siv[si] = dir_buf[base + ENT_OFF_SIV + si];
                            si += 1;
                        }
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
                        if !decrypt_page_siv(
                            sec,
                            VAULT_ROLE_FILE,
                            bank,
                            file_epoch,
                            file_lba,
                            slot_idx as u32,
                            &file_siv,
                            &file_tag,
                            file_buf,
                        ) {
                            return Err(VaultErr { msg: b"file AEAD tag mismatch (disk tampered!)" });
                        }
                        match unpack_file_page_into_edit(file_buf, name, expected_sha0, edit, session_gen) {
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

                    zero_flush(dir_buf);
                    zero_flush(file_buf);
                    res
                })
            })
        });
        map_sess_res(sess_res)
    });
    hal_scrub_stack_below();
    out
}

/// Atomically removes `name` from the encrypted CoW Directory Index (`DIR_inactive -> Flush -> SB -> Flush`).
#[inline(never)]
pub fn vault_remove_file(
    rt: &ProdRuntime,
    name: &[u8],
) -> Result<VaultRmReceipt, VaultErr> {
    if !validate_filename(name) {
        return Err(VaultErr { msg: b"bad filename" });
    }
    let out = with_active_vault_secrets(|sec| {
        let min_ep = vault_floor_get();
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
                        let Some((active_is_a, active_sb)) =
                            open_active_sb_and_dir(sess, &wall, sec, dir_buf, min_ep, false)?
                        else {
                            return Err(VaultErr { msg: b"vault empty" });
                        };
                        let Some(slot_idx) = find_dir_entry(dir_buf, name) else {
                            return Err(VaultErr { msg: b"file not found in vault" });
                        };
                        let Some(plan) = next_cow_plan_v3(Some((active_is_a, active_sb)), &wall) else {
                            return Err(VaultErr { msg: b"CoW commit plan rejected by LbaWall" });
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

                        commit_dir_and_sb_v3(rt, sess, &wall, &plan, sec, dir_buf, sb_page)?;
                        Ok(VaultRmReceipt {
                            epoch: plan.new_epoch,
                            remaining,
                        })
                    })();

                    zero_flush(dir_buf);
                    zero_flush(sb_page);
                    res
                })
            })
        });
        map_sess_res(sess_res)
    });
    hal_scrub_stack_below();
    out
}
