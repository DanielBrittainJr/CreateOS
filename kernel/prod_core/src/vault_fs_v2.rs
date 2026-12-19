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
use kernel_hal::cpu::{clflush_slice, hw_entropy_256, rdtsc_serialized};
use kernel_hal::secret::{
    ct_eq_16, explicit_zero_and_clflush_option, explicit_zero_option, explicit_zero_slice,
    hal_scrub_stack_below, take_boot_rng_seed, SecretLease,
};
use kernel_hal::types::ProdRuntime;
use kernel_hal::{KCell, ProdNvmeSession, StaticBuf};
use lba_wall::LbaWall;
use nvme_rw_walled::{
    build_flush_sqe, build_walled_write_sqe, bytes_non_degenerate_32, can_revoke_keyslot_v4,
    compute_dir_slot_lba, compute_file_slot_lba, derive_page_key_from_siv_v3,
    derive_recovery_kek_v4, derive_siv_and_page_key_v3, derive_vault_subkeys_v3,
    encode_recovery_key_v4, encode_superblock_v4, encode_vault_aad_v3,
    entropy_sufficient_for_keygen, find_dir_slot_by_name_pure, hw_entropy_bits_total,
    next_cow_plan_v4, validate_vault_page_header_pure, EntropyQuality, VaultAadV3,
    VaultKeyslotEntryV4, VaultKeyslotsTableV4, VaultSuperblockV4, KEYSLOT_ARGON2_LANES,
    KEYSLOT_KIND_PASSPHRASE_ARGON2ID, KEYSLOT_KIND_RECOVERY_256, KEYSLOT_MIN_ARGON2_M_KIB,
    KEYSLOT_MIN_ARGON2_T, KEYSLOT_STATE_ACTIVE, RECOVERY_KEY_CHARS, VAULT_MAX_FILE_SLOTS,
    VAULT_ROLE_DIR, VAULT_ROLE_FILE, VAULT_ROLE_KEYSLOT, VAULT_SB_V4_BYTES,
};
use sha256::{digest_to_be_bytes, sha256_bytes};

use crate::edit_buf_v2::{EditBuf, EDIT_MAX_COLS, EDIT_MAX_LINES, EDIT_MAX_NAME};
use crate::nvme_probe::{
    mint_session_lba_wall, read_4k_lba, read_active_superblock_v4, read_vault_keyslot,
    KeyslotReadState, SbV4ReadState, NVME_DATA_BUF, NVME_KS_FB, NVME_KS_PRI, NVME_READ_BUF,
    NVME_SB_ALT, NVME_SB_CUR, NVME_SB_PAGE,
};
use crate::vault_probe::derive_vmk_from_lease;

/// Forward-secure 32-byte SHA-256 entropy pool seeded from UEFI `EFI_RNG_PROTOCOL` + CPU `RDSEED`/`RDRAND` + TPM2.
static VAULT_ENTROPY_POOL: StaticBuf<32> = StaticBuf::new();
static VAULT_ENTROPY_CTR: KCell<u64> = KCell::new();
static VAULT_ENTROPY_INFO: KCell<VaultEntropyInfo> = KCell::new();

/// In-session monotonic epoch floor (prevents mid-session rollback).
static VAULT_MIN_EPOCH: KCell<u64> = KCell::new();
static VAULT_TPM_NV_ACTIVE: KCell<bool> = KCell::new();
/// Phase 19A.1: tracks a verified twin-superblock `DIR` AEAD fallback so:
///   1. Subsequent CoW commits advance past `torn_ep` (never reusing the torn epoch number), and
///   2. Login logs & displays an amber warning (zero silent 1-epoch rollback).
#[derive(Copy, Clone)]
struct DirFallbackState {
    torn_ep: u64,
    active_ep: u64,
    warn_pending: bool,
}
static VAULT_DIR_FALLBACK: KCell<DirFallbackState> = KCell::new();
/// One-time screen display slot for a newly minted 56-char Crockford Base32 Paper Recovery Key
/// (NEVER written to serial; wiped on `clear`, `Super+L`, reboot, or fatal halt!).
static PENDING_RECOVERY_KEY: KCell<[u8; RECOVERY_KEY_CHARS]> = KCell::new();

#[derive(Copy, Clone)]
pub struct VaultEntropyInfo {
    pub uefi_ok: bool,
    pub cpu_ok: bool,
    pub tpm_ok: bool,
    pub hw_bits: u16,
}

#[derive(Copy, Clone)]
pub enum DiskVaultPresence {
    Unformatted,
    Enrolled {
        auth_ok_tpm_ctr: u64,
        epoch: u64,
    },
    IoOrCorrupt,
}

/// Active unlocked session vault secrets kept in `.bss` (never on stack) so `prod_fatal_scrub_all`
/// always wipes them on fatal halt, exception, panic, `Super+L`, or reboot.
/// Raw `master_key` is NEVER retained here after subkey derivation (`k_syn`/`k_enc`/`k_sb`).
#[derive(Copy, Clone)]
struct VaultSessionSecrets {
    k_syn: [u8; 32],
    k_enc: [u8; 32],
    k_sb: [u8; 32],
    vault_id: [u8; 16],
    auth_ok_tpm_ctr: u64,
    slots: [VaultKeyslotEntryV4; 4],
    unlocked_slot: u8,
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
    UnlockedFromKeyslot { epoch: u64, slot_idx: u8 },
    UnlockedFreshEnroll,
    UnlockedVaultCorrupt,
    EntropyUnavailable,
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

fn record_dir_fallback(torn_ep: u64, active_ep: u64) {
    let should_log = VAULT_DIR_FALLBACK.with(|slot| {
        let prev = *slot;
        let same = matches!(prev, Some(st) if st.torn_ep == torn_ep && st.active_ep == active_ep);
        if !same {
            *slot = Some(DirFallbackState { torn_ep, active_ep, warn_pending: true });
            true
        } else {
            false
        }
    });
    if should_log {
        kernel_hal::cpu::log_str("PROD_VAULT_FS: DIR_FALLBACK from_ep=");
        kernel_hal::cpu::log_dec(torn_ep);
        kernel_hal::cpu::log_str(" to_ep=");
        kernel_hal::cpu::log_dec(active_ep);
        kernel_hal::cpu::log_str("\n");
    }
}

fn cow_epoch_base(ep: u64) -> u64 {
    VAULT_DIR_FALLBACK.with(|slot| match *slot {
        Some(st) => ep.max(st.torn_ep),
        None => ep,
    })
}

/// Returns `Some((torn_ep, active_ep))` once after a twin-superblock `DIR` fallback so the
/// unlocked terminal can display a visible warning banner. Retains `torn_ep` until the next
/// committed CoW epoch clears `VAULT_DIR_FALLBACK`.
pub fn take_dir_fallback_warning() -> Option<(u64, u64)> {
    VAULT_DIR_FALLBACK.with(|slot| {
        if let Some(st) = slot.as_mut() {
            if st.warn_pending {
                st.warn_pending = false;
                return Some((st.torn_ep, st.active_ep));
            }
        }
        None
    })
}

fn get_u16_le(buf: &[u8], off: usize) -> u16 {
    let s = &buf[off..off + 2];
    u16::from_le_bytes([s[0], s[1]])
}

fn put_u16_le(buf: &mut [u8], off: usize, v: u16) {
    buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

#[inline(never)]
fn get_u32_le(buf: &[u8], off: usize) -> u32 {
    let s = &buf[off..off + 4];
    u32::from_le_bytes([s[0], s[1], s[2], s[3]])
}

#[inline(never)]
fn put_u32_le(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

#[inline(never)]
fn get_u64_le(buf: &[u8], off: usize) -> u64 {
    let s = &buf[off..off + 8];
    u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]])
}

#[inline(never)]
fn put_u64_le(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

#[inline(never)]
fn zero_flush(buf: &mut [u8]) {
    explicit_zero_slice(buf);
    clflush_slice(buf);
}

#[inline(never)]
fn copy_bytes(dst: &mut [u8], src: &[u8]) {
    let n = dst.len().min(src.len());
    let mut i = 0usize;
    while i < n {
        dst[i] = src[i];
        i += 1;
    }
}

#[inline(never)]
fn encode_keyslot_aad(vault_id: [u8; 16], slot_idx: u8, slot_kind: u8, legacy_v3: bool) -> [u8; 48] {
    encode_vault_aad_v3(&VaultAadV3 {
        version: if legacy_v3 { 3 } else { 4 },
        vault_id,
        role: VAULT_ROLE_KEYSLOT,
        bank: if legacy_v3 { 0 } else { slot_kind },
        epoch: 0,
        lba: 0,
        slot_id: if legacy_v3 { 0 } else { slot_idx as u32 },
        payload_len: 32,
    })
}

#[inline(never)]
fn resolve_cur_or_alt_dir(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    k_enc: &[u8; 32],
    vault_id: &[u8; 16],
    is_a: bool,
    dir_buf: &mut [u8; 4096],
) -> Result<(bool, u8, u64, u64, bool), VaultErr> {
    let cur_meta = NVME_SB_CUR.with(|slot| match slot.as_ref() {
        Some(sb) => {
            let ok = read_and_decrypt_dir_page_raw(sess, wall, sb, k_enc, vault_id, dir_buf);
            Some((ok, sb.active_data_slot, sb.epoch, sb.auth_ok_tpm_ctr, sb.vault_id))
        }
        None => None,
    });
    let Some((cur_ok, cur_slot, sb_ep, sb_ctr, sb_vid)) = cur_meta else {
        return Err(VaultErr { msg: b"SB scratch uninitialized" });
    };
    if cur_ok {
        vault_floor_raise(sb_ep);
        return Ok((is_a, cur_slot, sb_ep, sb_ctr, false));
    }
    // Phase 19A / 19A.1: if newer SB's DIR page failed AEAD (torn power-cut write), try intact
    // older twin SB (strictly >= min_ep, so TPM2 NV anti-rollback stays enforced), record warning,
    // and carry forward `max(sb.auth_ok_tpm_ctr, alt_sb.auth_ok_tpm_ctr)` + `torn_ep`.
    let alt_meta = NVME_SB_ALT.with(|slot| match slot.as_ref() {
        Some(alt_sb) => {
            if alt_sb.vault_id == sb_vid
                && read_and_decrypt_dir_page_raw(sess, wall, alt_sb, k_enc, vault_id, dir_buf)
            {
                Some((alt_sb.active_data_slot, alt_sb.epoch, alt_sb.auth_ok_tpm_ctr))
            } else {
                None
            }
        }
        None => None,
    });
    if let Some((alt_slot, alt_ep, alt_ctr)) = alt_meta {
        vault_floor_raise(alt_ep);
        record_dir_fallback(sb_ep.max(alt_ep), alt_ep);
        return Ok((!is_a, alt_slot, alt_ep, sb_ctr.max(alt_ctr), true));
    }
    Err(VaultErr { msg: b"DIR AEAD tag mismatch (disk tampered!)" })
}

#[inline(never)]
fn open_active_sb_and_dir(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    sec: &VaultSessionSecrets,
    dir_buf: &mut [u8; 4096],
    min_ep: u64,
    allow_unformatted: bool,
) -> Result<Option<(bool, u8, u64)>, VaultErr> {
    match read_active_superblock_v4(sess, wall, dir_buf, &sec.k_sb, min_ep) {
        SbV4ReadState::Active { is_a } => {
            let res = resolve_cur_or_alt_dir(sess, wall, &sec.k_enc, &sec.vault_id, is_a, dir_buf);
            NVME_SB_CUR.with(|s| explicit_zero_and_clflush_option(s));
            NVME_SB_ALT.with(|s| explicit_zero_and_clflush_option(s));
            res.map(|(sel_a, dslot, ep, _, _)| Some((sel_a, dslot, ep)))
        }
        SbV4ReadState::Unformatted => {
            if allow_unformatted {
                init_empty_dir_page(dir_buf);
                Ok(None)
            } else {
                Err(VaultErr { msg: b"vault empty (run 'save' first)" })
            }
        }
        SbV4ReadState::IoOrCorrupt => {
            Err(VaultErr { msg: b"SB I/O error, MAC fail, or tie (refusing overwrite)" })
        }
    }
}

/// Phase 18C Hardware Entropy Conditioning:
///   1. UEFI `EFI_RNG_PROTOCOL` (one-shot boot seed, validated non-degenerate -> 256 bits)
///   2. CPU 64-bit `RDSEED` + `RDRAND` (health-checked against Zen 2/5 errata -> 256 bits)
///   3. Looped `TPM2_GetRandom` (up to 8 calls until full 32 B collected per TPM2 Part 3 §16.1 -> 256 bits)
/// Enforces Verus-proved `entropy_sufficient_for_keygen` (`hw_bits >= 256`) before ANY key minting!
#[inline(never)]
pub fn init_vault_entropy(
    rt: &ProdRuntime,
    trep: &kernel_hal::tpm2::Tpm2AemReport,
) -> VaultEntropyInfo {
    let mut uefi_seed = [0u8; 32];
    let uefi_ok = take_boot_rng_seed(&mut uefi_seed) && bytes_non_degenerate_32(&uefi_seed);
    let mut cpu_seed = [0u8; 32];
    let cpu_bits = hw_entropy_256(&mut cpu_seed);
    let cpu_ok = cpu_bits >= 256 && bytes_non_degenerate_32(&cpu_seed);

    let mut tpm_seed = [0u8; 32];
    let mut tpm_got = 0usize;
    if trep.crb_ready {
        let mut cmd = [0u8; 16];
        let mut rsp = [0u8; 64];
        let mut tries = 0usize;
        while tpm_got < 32 && tries < 8 {
            let need = (32 - tpm_got) as u16;
            if let Some(clen) = tpm2_aem::encode_get_random(&mut cmd, need) {
                if let Ok(rn) = rt.tpm2_crb_transact(&cmd[..clen], &mut rsp) {
                    if let Some(got) =
                        tpm2_aem::parse_get_random_response(&rsp[..rn], &mut tpm_seed[tpm_got..])
                    {
                        tpm_got += got;
                    } else {
                        break;
                    }
                } else {
                    break;
                }
            } else {
                break;
            }
            tries += 1;
        }
        explicit_zero_slice(&mut cmd);
        explicit_zero_slice(&mut rsp);
    }
    let tpm_ok = tpm_got == 32 && bytes_non_degenerate_32(&tpm_seed);

    let eq = EntropyQuality {
        uefi_bits: if uefi_ok { 256 } else { 0 },
        cpu_bits: if cpu_ok { 256 } else { 0 },
        tpm_bits: if tpm_ok { 256 } else { 0 },
    };
    let hw_bits = hw_entropy_bits_total(eq);
    let info = VaultEntropyInfo { uefi_ok, cpu_ok, tpm_ok, hw_bits };
    VAULT_ENTROPY_INFO.with(|slot| *slot = Some(info));

    let t0 = rdtsc_serialized().raw();
    let hz = rt.timer_report().tsc_hz;
    let t1 = rdtsc_serialized().raw();
    let mut inp = [0u8; 128];
    copy_bytes(&mut inp[0..32], &uefi_seed);
    copy_bytes(&mut inp[32..64], &cpu_seed);
    copy_bytes(&mut inp[64..96], &tpm_seed);
    put_u64_le(&mut inp, 96, t0);
    put_u64_le(&mut inp, 104, hz ^ t1);
    put_u64_le(&mut inp, 112, trep.pcr0_prefix as u64);
    put_u64_le(&mut inp, 120, ((hw_bits as u64) << 32) | 0x4352_5634);
    let d = sha256_bytes(&inp);
    let mut mixed = digest_to_be_bytes(&d);
    VAULT_ENTROPY_POOL.with(|pool| copy_bytes(pool, &mixed));
    VAULT_ENTROPY_CTR.with(|c| *c = Some(1));
    if trep.nv_counter > 0 {
        vault_floor_raise(trep.nv_counter);
        VAULT_TPM_NV_ACTIVE.with(|f| *f = Some(true));
    } else {
        VAULT_TPM_NV_ACTIVE.with(|f| *f = Some(false));
    }
    explicit_zero_slice(&mut uefi_seed);
    explicit_zero_slice(&mut cpu_seed);
    explicit_zero_slice(&mut tpm_seed);
    explicit_zero_slice(&mut inp);
    explicit_zero_slice(&mut mixed);
    hal_scrub_stack_below();
    info
}

pub fn vault_entropy_info() -> VaultEntropyInfo {
    VAULT_ENTROPY_INFO.with(|slot| {
        slot.unwrap_or(VaultEntropyInfo {
            uefi_ok: false,
            cpu_ok: false,
            tpm_ok: false,
            hw_bits: 0,
        })
    })
}

pub fn vault_entropy_ready() -> bool {
    let info = vault_entropy_info();
    entropy_sufficient_for_keygen(EntropyQuality {
        uefi_bits: if info.uefi_ok { 256 } else { 0 },
        cpu_bits: if info.cpu_ok { 256 } else { 0 },
        tpm_bits: if info.tpm_ok { 256 } else { 0 },
    })
}

#[inline(never)]
fn tpm_nv_read_u64(rt: &ProdRuntime, idx: u32) -> Option<u64> {
    let mut cmd = [0u8; 64];
    let mut rsp = [0u8; 64];
    let mut out = None;
    if let Some(len) = tpm2_aem::encode_nv_read(&mut cmd, idx, 8) {
        if let Ok(rn) = rt.tpm2_crb_transact(&cmd[..len], &mut rsp) {
            out = tpm2_aem::parse_nv_read_u64_response(&rsp[..rn]);
        }
    }
    explicit_zero_slice(&mut cmd);
    explicit_zero_slice(&mut rsp);
    out
}

#[inline(never)]
fn tpm_nv_inc_and_read(rt: &ProdRuntime, idx: u32) -> Option<u64> {
    let mut cmd = [0u8; 64];
    let mut rsp = [0u8; 64];
    let mut ok = false;
    if let Some(len) = tpm2_aem::encode_nv_increment(&mut cmd, idx) {
        if let Ok(rn) = rt.tpm2_crb_transact(&cmd[..len], &mut rsp) {
            ok = tpm2_aem::parse_crb_response_header(&rsp[..rn])
                .is_some_and(|h| h.rc == tpm2_aem::TPM2_RC_SUCCESS);
        }
    }
    explicit_zero_slice(&mut cmd);
    explicit_zero_slice(&mut rsp);
    if ok { Some(tpm_nv_read_u64(rt, idx).unwrap_or(0)) } else { None }
}

pub fn read_tpm_auth_fail_ctr(rt: &ProdRuntime, trep: &kernel_hal::tpm2::Tpm2AemReport) -> u64 {
    if trep.crb_ready { tpm_nv_read_u64(rt, tpm2_aem::TPM2_NV_AUTH_FAIL_INDEX).unwrap_or(0) } else { 0 }
}

pub fn inc_tpm_auth_fail_ctr(
    rt: &ProdRuntime,
    trep: &kernel_hal::tpm2::Tpm2AemReport,
) -> Option<u64> {
    if trep.crb_ready { tpm_nv_inc_and_read(rt, tpm2_aem::TPM2_NV_AUTH_FAIL_INDEX) } else { None }
}

#[inline(never)]
fn read_keyslots_over_nvme(rt: &ProdRuntime) -> KeyslotReadState {
    match rt.with_prod_nvme_session(|sess| -> KeyslotReadState {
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
    }
}

/// Strictly read-only pre-login inspection of NVMe `SB_A`/`SB_B` (0 disk writes!).
#[inline(never)]
pub fn probe_disk_vault_state(rt: &ProdRuntime) -> DiskVaultPresence {
    let ks_state = read_keyslots_over_nvme(rt);
    let out = match ks_state {
        KeyslotReadState::Unformatted => DiskVaultPresence::Unformatted,
        KeyslotReadState::Present { .. } => NVME_KS_PRI.with(|slot| match slot.as_ref() {
            Some(pri) => DiskVaultPresence::Enrolled {
                auth_ok_tpm_ctr: pri.auth_ok_tpm_ctr,
                epoch: pri.epoch,
            },
            None => DiskVaultPresence::IoOrCorrupt,
        }),
        KeyslotReadState::IoOrCorrupt => DiskVaultPresence::IoOrCorrupt,
    };
    NVME_KS_PRI.with(|s| explicit_zero_option(s));
    NVME_KS_FB.with(|s| explicit_zero_option(s));
    out
}

pub fn scrub_pending_recovery_key() {
    PENDING_RECOVERY_KEY.with(|slot| explicit_zero_option(slot));
}

pub fn peek_pending_recovery_key(out: &mut [u8; RECOVERY_KEY_CHARS]) -> bool {
    PENDING_RECOVERY_KEY.with(|slot| match slot.as_ref() {
        Some(rk) => {
            copy_bytes(out, rk);
            true
        }
        None => false,
    })
}

pub fn vault_status_summary() -> (u8, u8, u16, bool) {
    let hw_bits = vault_entropy_info().hw_bits;
    PROD_VAULT_SECRETS.with(|slot| match slot.as_ref() {
        Some(sec) => {
            let mut mask = 0u8;
            let mut i = 0usize;
            while i < 4 {
                if sec.slots[i].state == KEYSLOT_STATE_ACTIVE {
                    mask |= 1u8 << i;
                }
                i += 1;
            }
            (mask, sec.unlocked_slot, hw_bits, sec.from_disk_keyslot)
        }
        None => (0, 0xFF, hw_bits, false),
    })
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
        copy_bytes(&mut inp[..32], pool);
        put_u64_le(&mut inp, 32, tsc);
        put_u64_le(&mut inp, 40, ctr);
        put_u64_le(&mut inp, 48, extra);
        inp[56] = domain;
        inp[57] = 0x56; // 'V'
        inp[58] = 0x33; // '3'

        // Draw output block
        inp[59] = 0x01;
        let mut out32 = digest_to_be_bytes(&sha256_bytes(&inp));
        copy_bytes(&mut out16, &out32[..16]);
        // Forward-secure pool ratchet
        inp[59] = 0x02;
        let mut next_pool = digest_to_be_bytes(&sha256_bytes(&inp));
        copy_bytes(pool, &next_pool);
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
        explicit_zero_and_clflush_option(slot);
    });
    PROD_VAULT_LIST.with(|slot| {
        explicit_zero_and_clflush_option(slot);
    });
    PENDING_RECOVERY_KEY.with(|slot| {
        explicit_zero_and_clflush_option(slot);
    });
    VAULT_DIR_FALLBACK.with(|slot| {
        explicit_zero_and_clflush_option(slot);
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
    PENDING_RECOVERY_KEY.fatal_zero_raw();
    VAULT_DIR_FALLBACK.fatal_zero_raw();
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
    if !vfs_r3_gate_cow_commit(rt, wall, plan) {
        return Err(VaultErr { msg: b"Dom 8 VaultFS CoW gate rejected" });
    }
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
    let new_sb = VaultSuperblockV4 {
        epoch: plan.new_epoch,
        active_data_slot: plan.target_data_slot,
        tpm_nv_counter: plan.new_epoch,
        vault_id: sec.vault_id,
        auth_ok_tpm_ctr: sec.auth_ok_tpm_ctr,
        slots: sec.slots,
        dir_siv,
        dir_tag,
    };
    let sb_slot_bit: u8 = if plan.target_is_a { 0u8 } else { 1u8 };
    let mut sb_bytes = encode_superblock_v4(&new_sb, sb_slot_bit, &sec.k_sb);
    explicit_zero_slice(sb_page);
    copy_bytes(&mut sb_page[..VAULT_SB_V4_BYTES], &sb_bytes);
    explicit_zero_slice(&mut sb_bytes);
    if !write_4k_and_flush(sess, wall, 44, 45, plan.target_sb_lba, plan.nlb_per_4k, sb_page) {
        return Err(VaultErr { msg: b"NVMe walled SB write/flush failed" });
    }
    if VAULT_TPM_NV_ACTIVE.with(|f| f.unwrap_or(false)) {
        let Some(ctr) = tpm_nv_inc_and_read(rt, tpm2_aem::TPM2_NV_COUNTER_INDEX) else {
            hal_scrub_stack_below();
            return Err(VaultErr { msg: b"TPM2 NV anti-rollback increment failed" });
        };
        if ctr > 0 {
            vault_floor_raise(ctr);
        }
        hal_scrub_stack_below();
    }
    vault_floor_raise(plan.new_epoch);
    VAULT_DIR_FALLBACK.with(|slot| {
        explicit_zero_and_clflush_option(slot);
    });
    sec.from_disk_keyslot = true;
    Ok(())
}

#[inline(never)]
fn read_and_decrypt_dir_page_raw(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    sb: &VaultSuperblockV4,
    k_enc: &[u8; 32],
    vault_id: &[u8; 16],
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
    let aad = encode_vault_aad_v3(&VaultAadV3 {
        version: 3,
        vault_id: *vault_id,
        role: VAULT_ROLE_DIR,
        bank: sb.active_data_slot,
        epoch: sb.epoch,
        lba: dir_lba,
        slot_id: sb.active_data_slot as u32,
        payload_len: 4096,
    });
    let mut k_page = derive_page_key_from_siv_v3(k_enc, &sb.dir_siv);
    let ok = vault_aead_open_ct(&k_page, &ZERO_NONCE, &aad, page, &sb.dir_tag);
    explicit_zero_slice(&mut k_page);
    hal_scrub_stack_below();
    if !ok || !has_magic_ver(page, VFS_DIR_MAGIC, VFS_DIR_VERSION) {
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

#[inline(never)]
fn vault_next_rand32(domain_lo: u8, domain_hi: u8, extra: u64) -> [u8; 32] {
    let mut lo = vault_next_rand16(domain_lo, extra);
    let mut hi = vault_next_rand16(domain_hi, extra.wrapping_add(1));
    let mut out = [0u8; 32];
    copy_bytes(&mut out[..16], &lo);
    copy_bytes(&mut out[16..], &hi);
    explicit_zero_slice(&mut lo);
    explicit_zero_slice(&mut hi);
    out[0] |= 1;
    out[31] &= 0xFE;
    out
}

#[inline(never)]
fn wrap_mk_into_slot_v4(
    mk: &[u8; 32],
    kek: &[u8; 32],
    vault_id: [u8; 16],
    slot_idx: u8,
    kind: u8,
    salt: [u8; 32],
) -> Option<VaultKeyslotEntryV4> {
    let keyslot_aad = encode_keyslot_aad(vault_id, slot_idx, kind, false);
    let mut mk_hash = digest_to_be_bytes(&sha256_bytes(mk));
    let mut rand16 = vault_next_rand16(VAULT_ROLE_KEYSLOT, (slot_idx as u64) + 10);
    let (mut ks_syn, mut ks_enc, mut ks_unused) = derive_vault_subkeys_v3(kek, &vault_id);
    let (wrap_siv, mut kek_wrap_key) =
        derive_siv_and_page_key_v3(&ks_syn, &ks_enc, &rand16, &keyslot_aad, &mk_hash);
    explicit_zero_slice(&mut ks_syn);
    explicit_zero_slice(&mut ks_enc);
    explicit_zero_slice(&mut ks_unused);
    let mut wrapped_mk = *mk;
    let wrap_tag_opt = aead_encrypt_in_place(&kek_wrap_key, &ZERO_NONCE, &keyslot_aad, &mut wrapped_mk);
    explicit_zero_slice(&mut kek_wrap_key);
    explicit_zero_slice(&mut mk_hash);
    explicit_zero_slice(&mut rand16);
    hal_scrub_stack_below();
    let wrap_tag = wrap_tag_opt?;
    let is_pass = kind == KEYSLOT_KIND_PASSPHRASE_ARGON2ID;
    Some(VaultKeyslotEntryV4 {
        state: KEYSLOT_STATE_ACTIVE,
        kind,
        kdf_t_cost: if is_pass { KEYSLOT_MIN_ARGON2_T } else { 0 },
        kdf_m_kib: if is_pass { KEYSLOT_MIN_ARGON2_M_KIB } else { 0 },
        kdf_lanes: if is_pass { KEYSLOT_ARGON2_LANES } else { 0 },
        salt,
        wrap_siv,
        wrapped_mk,
        wrap_tag,
    })
}

#[inline(never)]
fn unwrap_slot_with_kek(
    entry: &VaultKeyslotEntryV4,
    kek: &[u8; 32],
    vault_id: [u8; 16],
    slot_idx: u8,
    legacy_v3: bool,
) -> Option<[u8; 32]> {
    let keyslot_aad = encode_keyslot_aad(vault_id, slot_idx, entry.kind, legacy_v3);
    let (mut ks_syn, mut ks_enc, mut ks_unused) = derive_vault_subkeys_v3(kek, &vault_id);
    let mut kek_wrap_key = derive_page_key_from_siv_v3(&ks_enc, &entry.wrap_siv);
    explicit_zero_slice(&mut ks_syn);
    explicit_zero_slice(&mut ks_enc);
    explicit_zero_slice(&mut ks_unused);
    let mut mk = entry.wrapped_mk;
    let ok = vault_aead_open_ct(&kek_wrap_key, &ZERO_NONCE, &keyslot_aad, &mut mk, &entry.wrap_tag);
    explicit_zero_slice(&mut kek_wrap_key);
    if ok {
        Some(mk)
    } else {
        explicit_zero_slice(&mut mk);
        None
    }
}

#[inline(never)]
fn try_unlock_keyslot_table(
    lease: &SecretLease,
    tbl: &VaultKeyslotsTableV4,
) -> Option<(u8, [u8; 32])> {
    // Pass 1 (instant): Check active 256-bit Paper Recovery Key slots if lease matches Crockford Base32 checksum.
    let mut idx = 0usize;
    while idx < 4 {
        let e = &tbl.slots[idx];
        if e.state == KEYSLOT_STATE_ACTIVE && e.kind == KEYSLOT_KIND_RECOVERY_256 {
            let mut kek = [0u8; 32];
            if lease.derive_recovery_kek_v4(&e.salt, &tbl.vault_id, &mut kek) {
                let mk_opt = unwrap_slot_with_kek(e, &kek, tbl.vault_id, idx as u8, false);
                explicit_zero_slice(&mut kek);
                if let Some(mk) = mk_opt {
                    return Some((idx as u8, mk));
                }
            }
            explicit_zero_slice(&mut kek);
        }
        idx += 1;
    }
    // Pass 2 (64 MiB Argon2id): Check active Passphrase slots (supports both 32B CREATEV4 and 16B legacy CREATEV3).
    idx = 0;
    while idx < 4 {
        let e = &tbl.slots[idx];
        if e.state == KEYSLOT_STATE_ACTIVE && e.kind == KEYSLOT_KIND_PASSPHRASE_ARGON2ID {
            let salt_slice: &[u8] = if tbl.legacy_v3 { &e.salt[..16] } else { &e.salt[..] };
            let mut kek = [0u8; 32];
            let kdf_ok = derive_vmk_from_lease(lease, salt_slice, &mut kek);
            if kdf_ok {
                let mk_opt = unwrap_slot_with_kek(e, &kek, tbl.vault_id, idx as u8, tbl.legacy_v3);
                explicit_zero_slice(&mut kek);
                if let Some(mk) = mk_opt {
                    return Some((idx as u8, mk));
                }
            }
            explicit_zero_slice(&mut kek);
        }
        idx += 1;
    }
    None
}

#[inline(never)]
fn enroll_fresh_vault_v4_inner(
    lease: &SecretLease,
    auth_ok_tpm_ctr: u64,
) -> VaultUnlockResult {
    // Fail-closed hardware entropy gate (`>= 256` bits from UEFI RNG, CPU RDSEED/RDRAND, or TPM2_GetRandom)!
    if !vault_entropy_ready() {
        return VaultUnlockResult::EntropyUnavailable;
    }
    let mut vault_id = vault_next_rand16(0xA1, 1);
    vault_id[0] |= 1;
    let salt0 = vault_next_rand32(0xA2, 0xA3, 2);
    let salt1 = vault_next_rand32(0xA4, 0xA5, 4);
    let mut mk = vault_next_rand32(0xA6, 0xA7, 6);
    let mut rk_256 = vault_next_rand32(0xA8, 0xA9, 8);

    let mut kek0 = [0u8; 32];
    if !derive_vmk_from_lease(lease, &salt0, &mut kek0) {
        explicit_zero_slice(&mut mk);
        explicit_zero_slice(&mut rk_256);
        explicit_zero_slice(&mut kek0);
        return VaultUnlockResult::UnlockedVaultCorrupt;
    }
    let slot0_opt = wrap_mk_into_slot_v4(
        &mk,
        &kek0,
        vault_id,
        0,
        KEYSLOT_KIND_PASSPHRASE_ARGON2ID,
        salt0,
    );
    explicit_zero_slice(&mut kek0);

    let mut kek1 = derive_recovery_kek_v4(&rk_256, &salt1, &vault_id);
    let slot1_opt = wrap_mk_into_slot_v4(
        &mk,
        &kek1,
        vault_id,
        1,
        KEYSLOT_KIND_RECOVERY_256,
        salt1,
    );
    explicit_zero_slice(&mut kek1);

    let (Some(slot0), Some(slot1)) = (slot0_opt, slot1_opt) else {
        explicit_zero_slice(&mut mk);
        explicit_zero_slice(&mut rk_256);
        return VaultUnlockResult::UnlockedVaultCorrupt;
    };

    let rk_chars = encode_recovery_key_v4(&rk_256);
    explicit_zero_slice(&mut rk_256);
    PENDING_RECOVERY_KEY.with(|slot| *slot = Some(rk_chars));

    let (mut k_syn, mut k_enc, mut k_sb) = derive_vault_subkeys_v3(&mk, &vault_id);
    explicit_zero_slice(&mut mk);

    let mut slots = [VaultKeyslotEntryV4::empty(); 4];
    slots[0] = slot0;
    slots[1] = slot1;
    PROD_VAULT_SECRETS.with(|slot| {
        *slot = Some(VaultSessionSecrets {
            k_syn,
            k_enc,
            k_sb,
            vault_id,
            auth_ok_tpm_ctr,
            slots,
            unlocked_slot: 0,
            from_disk_keyslot: false,
        });
    });
    explicit_zero_slice(&mut k_syn);
    explicit_zero_slice(&mut k_enc);
    explicit_zero_slice(&mut k_sb);
    VaultUnlockResult::UnlockedFreshEnroll
}

/// Bare-metal 2-step first-boot owner enrollment entry point (called ONLY after Verus
/// `step_owner_enroll_pure` has verified `len >= 12`, `!bootstrap_digest`, `eq_lease_ct`, & `hw_bits >= 256`).
#[inline(never)]
pub fn enroll_owner_vault_v4(lease: &SecretLease, auth_ok_tpm_ctr: u64) -> VaultUnlockResult {
    PROD_VAULT_SECRETS.with(|slot| explicit_zero_option(slot));
    let res = enroll_fresh_vault_v4_inner(lease, auth_ok_tpm_ctr);
    hal_scrub_stack_below();
    res
}

/// Authenticates the user passphrase or 256-bit Paper Recovery Key against an existing on-disk
/// `CREATEV4` (or legacy `CREATEV3`) keyslot table with automatic twin-superblock fallback.
/// On unformatted disks, permits the deterministic hypervisor test fixture ONLY when
/// `allow_hypervisor_bootstrap == true` (bare metal ALWAYS enforces 2-step `enroll_owner_vault_v4`!).
#[inline(never)]
pub fn unlock_or_enroll_vault(
    rt: &ProdRuntime,
    lease: &SecretLease,
    bootstrap_digest: &[u8; 32],
    auth_ok_tpm_ctr: u64,
    allow_hypervisor_bootstrap: bool,
) -> VaultUnlockResult {
    let res = unlock_or_enroll_vault_inner(
        rt,
        lease,
        bootstrap_digest,
        auth_ok_tpm_ctr,
        allow_hypervisor_bootstrap,
    );
    hal_scrub_stack_below();
    res
}

#[inline(never)]
fn unlock_or_enroll_vault_inner(
    rt: &ProdRuntime,
    lease: &SecretLease,
    bootstrap_digest: &[u8; 32],
    auth_ok_tpm_ctr: u64,
    allow_hypervisor_bootstrap: bool,
) -> VaultUnlockResult {
    PROD_VAULT_SECRETS.with(|slot| explicit_zero_option(slot));
    PENDING_RECOVERY_KEY.with(|slot| explicit_zero_option(slot));

    let ks_state = read_keyslots_over_nvme(rt);

    match ks_state {
        KeyslotReadState::Present { has_fallback } => {
            // Try primary (higher epoch) first; fall back automatically to intact twin on tamper!
            let unlocked = NVME_KS_PRI.with(|s| {
                s.as_ref().and_then(|pri| {
                    try_unlock_keyslot_table(lease, pri).map(|(sidx, mk)| (pri.vault_id, sidx, mk))
                })
            }).or_else(|| {
                if has_fallback {
                    NVME_KS_FB.with(|s| {
                        s.as_ref().and_then(|fb| {
                            try_unlock_keyslot_table(lease, fb).map(|(sidx, mk)| (fb.vault_id, sidx, mk))
                        })
                    })
                } else {
                    None
                }
            });
            NVME_KS_PRI.with(|s| explicit_zero_option(s));
            NVME_KS_FB.with(|s| explicit_zero_option(s));
            let Some((vault_id, slot_idx, mut mk)) = unlocked else {
                return VaultUnlockResult::AuthRejected;
            };
            let (mut k_syn, mut k_enc, mut k_sb) = derive_vault_subkeys_v3(&mk, &vault_id);
            explicit_zero_slice(&mut mk);

            let min_ep = vault_floor_get();
            let sb_res = rt.with_prod_nvme_session(|sess| -> Option<(u64, u64, bool)> {
                let wall = mint_session_lba_wall(sess)?;
                NVME_READ_BUF.with(|buf| {
                    explicit_zero_slice(buf);
                    let picked = match read_active_superblock_v4(sess, &wall, buf, &k_sb, min_ep) {
                        SbV4ReadState::Active { is_a } => {
                            resolve_cur_or_alt_dir(sess, &wall, &k_enc, &vault_id, is_a, buf)
                                .ok()
                                .map(|(_, _, ep, max_ctr, used_alt)| (ep, max_ctr, used_alt))
                        }
                        _ => None,
                    };
                    zero_flush(buf);
                    picked
                })
            });
            let out = match sb_res {
                Some((Some(Some((ep, max_ctr, used_alt))), true)) => {
                    let install = |sb_opt: Option<&VaultSuperblockV4>| match sb_opt {
                        Some(sb) => {
                            PROD_VAULT_SECRETS.with(|slot| {
                                *slot = Some(VaultSessionSecrets {
                                    k_syn,
                                    k_enc,
                                    k_sb,
                                    vault_id: sb.vault_id,
                                    auth_ok_tpm_ctr: auth_ok_tpm_ctr.max(max_ctr),
                                    slots: sb.slots,
                                    unlocked_slot: slot_idx,
                                    from_disk_keyslot: true,
                                });
                            });
                            VaultUnlockResult::UnlockedFromKeyslot { epoch: ep, slot_idx }
                        }
                        None => VaultUnlockResult::UnlockedVaultCorrupt,
                    };
                    if used_alt {
                        NVME_SB_ALT.with(|s| install(s.as_ref()))
                    } else {
                        NVME_SB_CUR.with(|s| install(s.as_ref()))
                    }
                }
                _ => VaultUnlockResult::UnlockedVaultCorrupt,
            };
            NVME_SB_CUR.with(|s| explicit_zero_and_clflush_option(s));
            NVME_SB_ALT.with(|s| explicit_zero_and_clflush_option(s));
            explicit_zero_slice(&mut k_syn);
            explicit_zero_slice(&mut k_enc);
            explicit_zero_slice(&mut k_sb);
            out
        }
        KeyslotReadState::Unformatted => {
            if !allow_hypervisor_bootstrap || !lease.verify_sha256_padded_ct(bootstrap_digest) {
                return VaultUnlockResult::AuthRejected;
            }
            enroll_fresh_vault_v4_inner(lease, auth_ok_tpm_ctr)
        }
        KeyslotReadState::IoOrCorrupt => {
            if !allow_hypervisor_bootstrap || !lease.verify_sha256_padded_ct(bootstrap_digest) {
                return VaultUnlockResult::AuthRejected;
            }
            VaultUnlockResult::UnlockedVaultCorrupt
        }
    }
}

enum VaultNvmeReq<'a> {
    Revoke(usize),
    Save { name: &'a [u8], edit: &'a EditBuf },
    List,
    Load { name: &'a [u8], edit: &'a mut EditBuf, session_gen: u64 },
    Remove(&'a [u8]),
}

enum VaultNvmeOut {
    Epoch(u64),
    Op(VaultOpReceipt),
    Listed,
    Rm(VaultRmReceipt),
}

#[inline(never)]
fn exec_vault_nvme_op(rt: &ProdRuntime, req: VaultNvmeReq<'_>) -> Result<VaultNvmeOut, VaultErr> {
    let need_write = matches!(
        req,
        VaultNvmeReq::Revoke(_) | VaultNvmeReq::Save { .. } | VaultNvmeReq::Remove(_)
    );
    let out = PROD_VAULT_SECRETS.with(|slot| {
        let Some(sec) = slot.as_mut() else {
            return Err(VaultErr { msg: b"vault unavailable or corrupt (refusing overwrite)" });
        };
        if let VaultNvmeReq::Revoke(slot_idx) = req {
            if !can_revoke_keyslot_v4(&sec.slots, slot_idx) {
                return Err(VaultErr { msg: b"refused: cannot wipe last active keyslot" });
            }
        }
        let min_ep = vault_floor_get();
        let sess_res = rt.with_prod_nvme_session(|sess| -> Result<VaultNvmeOut, VaultErr> {
            let Some(wall) = mint_session_lba_wall(sess) else {
                return Err(VaultErr { msg: b"no CreateOS vault partition" });
            };
            if need_write && !sess.allow_write() {
                return Err(VaultErr { msg: b"bare-metal read-only lock active" });
            }
            NVME_READ_BUF.with(|dir_buf| {
                NVME_SB_PAGE.with(|sb_page| {
                    NVME_DATA_BUF.with(|file_buf| {
                        explicit_zero_slice(dir_buf);
                        explicit_zero_slice(sb_page);
                        explicit_zero_slice(file_buf);
                        let res = match req {
                            VaultNvmeReq::Revoke(slot_idx) => (|| -> Result<VaultNvmeOut, VaultErr> {
                                let Some((is_a, dslot, ep)) = open_active_sb_and_dir(sess, &wall, sec, dir_buf, min_ep, false)? else {
                                    return Err(VaultErr { msg: b"vault empty (save first)" });
                                };
                                let Some(plan) = next_cow_plan_v4(Some((is_a, dslot, cow_epoch_base(ep))), &wall) else {
                                    return Err(VaultErr { msg: b"CoW plan rejected" });
                                };
                                let old_slot = sec.slots[slot_idx];
                                sec.slots[slot_idx] = VaultKeyslotEntryV4::empty();
                                if let Err(e) = commit_dir_and_sb_v3(rt, sess, &wall, &plan, sec, dir_buf, sb_page) {
                                    sec.slots[slot_idx] = old_slot;
                                    return Err(e);
                                }
                                Ok(VaultNvmeOut::Epoch(plan.new_epoch))
                            })(),
                            VaultNvmeReq::Save { name, edit } => (|| -> Result<VaultNvmeOut, VaultErr> {
                                let active_opt = open_active_sb_and_dir(sess, &wall, sec, dir_buf, min_ep, true)?
                                    .map(|(is_a, dslot, ep)| (is_a, dslot, cow_epoch_base(ep)));
                                let Some(plan) = next_cow_plan_v4(active_opt, &wall) else {
                                    return Err(VaultErr { msg: b"CoW commit plan rejected by LbaWall" });
                                };
                                let (target_slot, new_bank) = match find_dir_entry(dir_buf, name) {
                                    Some(idx) => {
                                        let old_bank = dir_buf[VFS_DIR_HEADER_BYTES + idx * VFS_DIR_ENTRY_STRIDE + ENT_OFF_BANK] & 1u8;
                                        (idx, 1u8 - old_bank)
                                    }
                                    None => {
                                        let mut free_idx = VAULT_MAX_FILES;
                                        let mut s = 0usize;
                                        while s < VAULT_MAX_FILES {
                                            if dir_buf[VFS_DIR_HEADER_BYTES + s * VFS_DIR_ENTRY_STRIDE + ENT_OFF_USED] == 0 {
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
                                let (lines, total_bytes, sha0) = pack_edit_into_file_page(file_buf, edit);
                                let Some((file_siv, file_tag)) = encrypt_page_siv(
                                    sec, VAULT_ROLE_FILE, new_bank, plan.new_epoch, file_lba, target_slot as u32, file_buf,
                                ) else {
                                    return Err(VaultErr { msg: b"file SIV ChaCha20-Poly1305 encrypt failed" });
                                };
                                if !write_4k_and_flush(sess, &wall, 40, 41, file_lba, plan.nlb_per_4k, file_buf) {
                                    return Err(VaultErr { msg: b"NVMe walled file write/flush failed" });
                                }
                                let base = VFS_DIR_HEADER_BYTES + target_slot * VFS_DIR_ENTRY_STRIDE;
                                explicit_zero_slice(&mut dir_buf[base..base + VFS_DIR_ENTRY_STRIDE]);
                                dir_buf[base + ENT_OFF_USED] = 1;
                                let nlen = name.len().min(VAULT_MAX_NAME);
                                dir_buf[base + ENT_OFF_NAME_LEN] = nlen as u8;
                                copy_bytes(&mut dir_buf[base + ENT_OFF_NAME..base + ENT_OFF_NAME + nlen], name);
                                dir_buf[base + ENT_OFF_BANK] = new_bank;
                                dir_buf[base + ENT_OFF_LINES] = lines;
                                put_u16_le(dir_buf, base + ENT_OFF_BYTES, total_bytes);
                                put_u32_le(dir_buf, base + ENT_OFF_SHA0, sha0);
                                put_u64_le(dir_buf, base + ENT_OFF_EPOCH, plan.new_epoch);
                                copy_bytes(&mut dir_buf[base + ENT_OFF_SIV..base + ENT_OFF_SIV + 32], &file_siv);
                                copy_bytes(&mut dir_buf[base + ENT_OFF_TAG..base + ENT_OFF_TAG + 16], &file_tag);
                                commit_dir_and_sb_v3(rt, sess, &wall, &plan, sec, dir_buf, sb_page)?;
                                Ok(VaultNvmeOut::Op(VaultOpReceipt {
                                    epoch: plan.new_epoch, slot: plan.target_data_slot, lines, bytes: total_bytes, sha_word0: sha0,
                                }))
                            })(),
                            VaultNvmeReq::List => PROD_VAULT_LIST.with(|lslot| {
                                let Some(out) = lslot.as_mut() else {
                                    return Err(VaultErr { msg: b"vault list buffer uninitialized" });
                                };
                                out.epoch = 0;
                                out.count = 0;
                                out.wall_first = wall.first_lba();
                                out.wall_last = wall.last_lba();
                                if let Some((_, _, ep)) = open_active_sb_and_dir(sess, &wall, sec, dir_buf, min_ep, true)? {
                                    out.epoch = ep;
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
                                Ok(VaultNvmeOut::Listed)
                            }),
                            VaultNvmeReq::Load { name, edit, session_gen } => (|| -> Result<VaultNvmeOut, VaultErr> {
                                let Some((_, sb_slot, sb_epoch)) = open_active_sb_and_dir(sess, &wall, sec, dir_buf, min_ep, false)? else {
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
                                copy_bytes(&mut file_siv, &dir_buf[base + ENT_OFF_SIV..base + ENT_OFF_SIV + 32]);
                                let mut file_tag = [0u8; 16];
                                copy_bytes(&mut file_tag, &dir_buf[base + ENT_OFF_TAG..base + ENT_OFF_TAG + 16]);
                                let Some(file_lba) = compute_file_slot_lba(&wall, slot_idx, bank) else {
                                    return Err(VaultErr { msg: b"file LBA outside LbaWall" });
                                };
                                if !read_4k_lba(sess, &wall, 33, file_lba, file_buf) {
                                    return Err(VaultErr { msg: b"NVMe file page read failed" });
                                }
                                if !decrypt_page_siv(
                                    sec, VAULT_ROLE_FILE, bank, file_epoch, file_lba, slot_idx as u32, &file_siv, &file_tag, file_buf,
                                ) {
                                    return Err(VaultErr { msg: b"file AEAD tag mismatch (disk tampered!)" });
                                }
                                match unpack_file_page_into_edit(file_buf, name, expected_sha0, edit, session_gen) {
                                    Some((lines, bytes, sha0)) => Ok(VaultNvmeOut::Op(VaultOpReceipt {
                                        epoch: sb_epoch, slot: sb_slot, lines, bytes, sha_word0: sha0,
                                    })),
                                    None => Err(VaultErr { msg: b"file integrity SHA-256 mismatch" }),
                                }
                            })(),
                            VaultNvmeReq::Remove(name) => (|| -> Result<VaultNvmeOut, VaultErr> {
                                let Some((is_a, dslot, ep)) = open_active_sb_and_dir(sess, &wall, sec, dir_buf, min_ep, false)? else {
                                    return Err(VaultErr { msg: b"vault empty" });
                                };
                                let Some(slot_idx) = find_dir_entry(dir_buf, name) else {
                                    return Err(VaultErr { msg: b"file not found in vault" });
                                };
                                let Some(plan) = next_cow_plan_v4(Some((is_a, dslot, cow_epoch_base(ep))), &wall) else {
                                    return Err(VaultErr { msg: b"CoW commit plan rejected by LbaWall" });
                                };
                                let base = VFS_DIR_HEADER_BYTES + slot_idx * VFS_DIR_ENTRY_STRIDE;
                                explicit_zero_slice(&mut dir_buf[base..base + VFS_DIR_ENTRY_STRIDE]);
                                let mut remaining = 0usize;
                                let mut s = 0usize;
                                while s < VAULT_MAX_FILES {
                                    if dir_buf[VFS_DIR_HEADER_BYTES + s * VFS_DIR_ENTRY_STRIDE + ENT_OFF_USED] == 1 {
                                        remaining += 1;
                                    }
                                    s += 1;
                                }
                                commit_dir_and_sb_v3(rt, sess, &wall, &plan, sec, dir_buf, sb_page)?;
                                Ok(VaultNvmeOut::Rm(VaultRmReceipt { epoch: plan.new_epoch, remaining }))
                            })(),
                        };
                        zero_flush(file_buf);
                        zero_flush(sb_page);
                        zero_flush(dir_buf);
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
    });
    hal_scrub_stack_below();
    out
}

/// Revokes one keyslot (`0..4`) guarded by Verus-proved last-slot wipe protection
/// (`can_revoke_keyslot_v4`: refuses revoking the last working slot!) and commits a new `CREATEV4` SB.
pub fn vault_revoke_keyslot(rt: &ProdRuntime, slot_idx: usize) -> Result<u64, VaultErr> {
    match exec_vault_nvme_op(rt, VaultNvmeReq::Revoke(slot_idx))? {
        VaultNvmeOut::Epoch(ep) => Ok(ep),
        _ => Err(VaultErr { msg: b"vault op mismatch" }),
    }
}

/// Saves `edit` under `name` into its dedicated `4 KiB` CoW file bank + atomic SIV-encrypted Directory
/// + HMAC-SHA256 authenticated Superblock (`epoch = 1` on first save, `epoch + 1` thereafter).
pub fn vault_save_file(
    rt: &ProdRuntime,
    name: &[u8],
    edit: &EditBuf,
) -> Result<VaultOpReceipt, VaultErr> {
    if !validate_filename(name) {
        return Err(VaultErr { msg: b"bad filename (use a-z 0-9 . _ -, <=20B)" });
    }
    match exec_vault_nvme_op(rt, VaultNvmeReq::Save { name, edit })? {
        VaultNvmeOut::Op(rec) => Ok(rec),
        _ => Err(VaultErr { msg: b"vault op mismatch" }),
    }
}

/// Lists encrypted files in the active authenticated CoW Directory Index (any `epoch >= 1`!)
/// into static `.bss` storage and invokes `f(&VaultListReceipt)` with zero stack copies.
#[inline(never)]
pub fn populate_vault_list_files(rt: &ProdRuntime) -> Result<(), VaultErr> {
    PROD_VAULT_LIST.init_if_none_from_static(&EMPTY_VAULT_LIST_OPT);
    let _ = exec_vault_nvme_op(rt, VaultNvmeReq::List)?;
    Ok(())
}

#[inline(never)]
pub fn read_vault_list_meta() -> Option<(u64, u64, u64, usize)> {
    PROD_VAULT_LIST.with(|slot| {
        slot.as_ref().map(|o| (o.epoch, o.wall_first, o.wall_last, o.count))
    })
}

#[inline(never)]
pub fn read_vault_list_entry(idx: usize) -> Option<VaultFileInfo> {
    PROD_VAULT_LIST.with(|slot| {
        slot.as_ref().and_then(|o| o.files.get(idx).copied())
    })
}

/// Decrypts & authenticates both `DIR` and `FILE[slot][bank]` via SIV per-page keys into `edit`.
pub fn vault_load_file(
    rt: &ProdRuntime,
    name: &[u8],
    edit: &mut EditBuf,
    session_gen: u64,
) -> Result<VaultOpReceipt, VaultErr> {
    if !validate_filename(name) {
        return Err(VaultErr { msg: b"bad filename" });
    }
    match exec_vault_nvme_op(rt, VaultNvmeReq::Load { name, edit, session_gen })? {
        VaultNvmeOut::Op(rec) => Ok(rec),
        _ => Err(VaultErr { msg: b"vault op mismatch" }),
    }
}

/// Atomically removes `name` from the encrypted CoW Directory Index (`DIR_inactive -> Flush -> SB -> Flush`).
pub fn vault_remove_file(
    rt: &ProdRuntime,
    name: &[u8],
) -> Result<VaultRmReceipt, VaultErr> {
    if !validate_filename(name) {
        return Err(VaultErr { msg: b"bad filename" });
    }
    match exec_vault_nvme_op(rt, VaultNvmeReq::Remove(name))? {
        VaultNvmeOut::Rm(rec) => Ok(rec),
        _ => Err(VaultErr { msg: b"vault op mismatch" }),
    }
}

#[inline(never)]
fn vfs_r3_pack(words: &[u64; 12], cmd: &mut [u8; 96]) {
    let mut i = 0usize;
    while i < 12 {
        cmd[i * 8..i * 8 + 8].copy_from_slice(&words[i].to_le_bytes());
        i += 1;
    }
}

#[inline(never)]
fn vfs_r3_gate_cow_commit(
    rt: &ProdRuntime,
    wall: &LbaWall,
    plan: &nvme_rw_walled::CowCommitPlan,
) -> bool {
    const DOM_VAULTFS: usize = 8;
    const V5_MIN_BLKS: u64 = 65_536;
    let raw_blks = (wall.last_lba() - wall.first_lba() + 1) / (plan.nlb_per_4k as u64).max(1);
    let total_blks = if raw_blks >= V5_MIN_BLKS { raw_blks } else { V5_MIN_BLKS };
    let prev_ep = plan.new_epoch.saturating_sub(1);
    let mut regs = kernel_hal::prod_kpti::ProdDomainRegs::zeroed();
    if !rt.stage_prod_domain_mp(DOM_VAULTFS, &r3_vaultfs_blob::VAULTFS_R3_BUNDLE, &mut regs) {
        return false;
    }
    let words: [u64; 12] = [1, total_blks, 0, prev_ep, 0, prev_ep, 0, 0, 0, 0, 0, 0];
    let mut cmd = [0u8; 96];
    vfs_r3_pack(&words, &mut cmd);
    let ok = vfs_r3_exec(rt, &mut regs, &cmd)
        && regs.trap_vec() == 0x80
        && regs.rax() == 0
        && regs.rdi() == 0
        && regs.rsi() == plan.new_epoch;
    let scrubbed = rt.scrub_prod_mp_domain(DOM_VAULTFS);
    if ok && scrubbed {
        kernel_hal::cpu::log_str("PROD_R3_VFS_COMMIT: OK dom=8 ep=");
        kernel_hal::cpu::log_dec(plan.new_epoch);
        kernel_hal::cpu::log_str("\n");
        true
    } else {
        false
    }
}

#[inline(never)]
fn vfs_r3_exec(
    rt: &ProdRuntime,
    regs: &mut kernel_hal::prod_kpti::ProdDomainRegs,
    cmd: &[u8; 96],
) -> bool {
    if !rt.write_prod_mp_cmd(8, 0, cmd) {
        return false;
    }
    rt.run_prod_domain(regs);
    true
}

/// Phase 19B-3 Boot-A live probe for unprivileged Ring-3 `Dom 8 (VaultFS v5 Engine)`:
/// Verifies `>= 64 MiB` twin-SB layout (`31 GiB` USB), anti-rollback commit skipping torn
/// `epoch=2`, `O(1)` `Super+L` crypto-shred keeping ciphertext warm, and hardware `U_RO` `#PF 14/7`.
#[inline(never)]
pub fn run_vaultfs_r3_boot_probe(rt: &ProdRuntime) {
    const DOM_VAULTFS: usize = 8;
    const RO_CR2: u64 = hw_seal_v2::R3_MP_BASE_VA + ((hw_seal_v2::R3_MP_CMD_SLOT as u64) << 12);
    let mut regs = kernel_hal::prod_kpti::ProdDomainRegs::zeroed();
    let mut ok = rt.stage_prod_domain_mp(DOM_VAULTFS, &r3_vaultfs_blob::VAULTFS_R3_BUNDLE, &mut regs);

    // Compact `[op, flags, total_blks, slot, act_ep, torn_ep, tpm_ctr, cap, ct, dirty, pt, gen]`
    let mut words = [0u64; 12];
    let mut cmd = [0u8; 96];
    let mut out = [0u32; 32];

    // 1. OP_LAYOUT_INIT (31 GiB USB = 8,126,464 * 4 KiB -> 64 MiB sep)
    words[1] = 8_126_464;
    vfs_r3_pack(&words, &mut cmd);
    ok = ok && vfs_r3_exec(rt, &mut regs, &cmd)
        && regs.trap_vec() == 0x80 && regs.rax() == 0 && regs.rdi() == 0 && regs.rsi() == 67_108_864;

    // 2. OP_NEXT_COW_COMMIT (act_ep=1, torn_ep=2, tpm_ctr=1 -> new_ep=3)
    words[0] = 1; words[3] = 1; words[4] = 2; words[5] = 1;
    vfs_r3_pack(&words, &mut cmd);
    ok = ok && vfs_r3_exec(rt, &mut regs, &cmd)
        && regs.trap_vec() == 0x80 && regs.rax() == 0 && regs.rdi() == 0 && regs.rsi() == 3;

    // 3. OP_CRYPTO_SHRED_LOCK (cap=1024, ct=512, dirty=8, pt=4096, gen=1 -> gen=2, pt=0, ct=512, live=0)
    words = [7 | (1u64 << 32), 0, 0, 0, 0, 0, 1024, 512, 8, 4096, 1, 0];
    vfs_r3_pack(&words, &mut cmd);
    ok = ok && vfs_r3_exec(rt, &mut regs, &cmd)
        && regs.trap_vec() == 0x80 && regs.rax() == 0 && regs.rdi() == 0 && regs.rsi() == 2
        && rt.copy_prod_mp_out_u32(DOM_VAULTFS, 0, &mut out) == 32
        && (out[14] & 0x00FF_0000) == 0 && out[24] == 512 && out[25] == 0
        && out[28] == 0 && out[29] == 0;

    // 4. Hardware U_RO fault probe (`CMD_PROBE_RO_FAULT = 8` -> `#PF vec=14 err=7`)
    words = [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    vfs_r3_pack(&words, &mut cmd);
    ok = ok && vfs_r3_exec(rt, &mut regs, &cmd)
        && regs.trap_vec() == 14 && regs.trap_err() == 7 && regs.trap_cr2() == RO_CR2;

    if !ok || !rt.scrub_prod_mp_domain(DOM_VAULTFS) {
        kernel_hal::cpu::halt_with_fatal("FATAL: Phase 19B-3 Dom 8 VaultFS v5 probe failed\n");
    }
    kernel_hal::cpu::log_str("PROD_R3_VFS: OK dom=8 sep=67108864 next_ep=3 shred_pt=0 ro_pf=14/7\n");
}
