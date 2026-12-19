//! Layer 2 `#![forbid(unsafe_code)]` — Off-Stack `Factotum` Vault Crypto, Anti-Brick GPT `LbaWall`,
//! Asymmetric `DMAR1` SLPT, CoW Power-Cut Recovery, and TPM 2.0 CRB Wire-Protocol Loopback Probes.
//!
//! Phase 4 eviction out of `unsafe` Layer-1 `kernel_hal` (`-6,160 B` `unsafe` HAL `.text`!).
//! All large working buffers live in static `.bss` inside `KCell` (zero large stack frames!) and are
//! explicitly zeroed + CLFLUSHed + stack-scrubbed before returning.

use aead_chacha20::{
    aead_decrypt_in_place, aead_encrypt_in_place, verify_rfc8439_kat, AeadNonceSource,
};
use argon2id_mem::{block_coords, verify_rfc7693_and_rfc9106_kats};
use boot_parse_v2::is_valid_tpm2_crb_config;
use kernel_hal::cpu::clflush_slice;
use kernel_hal::secret::{
    ct_eq_16, ct_eq_32, explicit_zero_slice, explicit_zero_u64_slice, hal_scrub_stack_below,
    SecretLease,
};
use kernel_hal::{KCell, StaticBuf, StaticU64Buf};
use lba_wall::{ieee_crc32, verify_crc32_check_value, LbaWall, CREATEOS_VAULT_TYPE_GUID};
use nvme_rw_walled::{
    audit_walled_io_sqe, build_flush_sqe, build_walled_write_sqe, compute_superblock_v4_mac,
    decode_superblock_v4_with_ct_mac, derive_siv_and_page_key_v3, derive_vault_subkeys_v3,
    encode_superblock_v4, encode_vault_aad_v3, next_cow_plan_v4, pick_active_superblock_v4,
    VaultAadV3, VaultKeyslotEntryV4, VaultSuperblockV4, KEYSLOT_ARGON2_LANES,
    KEYSLOT_KIND_PASSPHRASE_ARGON2ID, KEYSLOT_MIN_ARGON2_M_KIB, KEYSLOT_MIN_ARGON2_T,
    KEYSLOT_STATE_ACTIVE, VAULT_ROLE_DIR,
};
use sha256::{digest_to_be_bytes, sha256_bytes, verify_rfc4231_hmac_kat};
use tpm2_aem::{
    check_nv_monotonic_counter, encode_flush_context, encode_get_capability,
    encode_nv_define_space_counter, encode_nv_increment, encode_nv_read, encode_pcr_read_0247,
    encode_policy_pcr_0247, encode_start_auth_session, encode_unseal, parse_nv_read_u64_response,
    parse_pcr_read_0247_digests, parse_start_auth_session_response, parse_unseal_response,
    TPM2_ALG_SHA256, TPM2_NV_COUNTER_INDEX, TPM2_PCR_MASK_0247, TPM2_ST_NO_SESSIONS,
    TPM2_ST_SESSIONS,
};
use vtd_nvme_rw::{audit_leaf_rw, encode_leaf_rw, SLAB_2M};

static ARGON_MEM: StaticU64Buf<4096> = StaticU64Buf::new();
static ARGON_SCRATCH_R: StaticU64Buf<128> = StaticU64Buf::new();
static ARGON_SCRATCH_Z: StaticU64Buf<128> = StaticU64Buf::new();
static ARGON_ADDR_BLK: StaticU64Buf<128> = StaticU64Buf::new();
static VAULT_GPT_ENTRIES: StaticBuf<16384> = StaticBuf::new();
static VAULT_MBR: StaticBuf<512> = StaticBuf::new();
static VAULT_PRI_GPT: StaticBuf<512> = StaticBuf::new();
static VAULT_BAK_GPT: StaticBuf<512> = StaticBuf::new();
static VAULT_DATA_SLOT: StaticBuf<4096> = StaticBuf::new();
static VAULT_TPM_BUF: StaticBuf<256> = StaticBuf::new();
static PROBE_SB_BUF: StaticBuf<656> = StaticBuf::new();
static PROBE_SB_A: KCell<VaultSuperblockV4> = KCell::new();
static PROBE_SB_B: KCell<VaultSuperblockV4> = KCell::new();

#[inline(never)]
fn zero_u64_slice(s: &mut [u64]) {
    explicit_zero_u64_slice(s);
}

#[inline(never)]
pub(crate) fn scrub_argon_buffers() {
    ARGON_MEM.fatal_zero_raw();
    ARGON_SCRATCH_R.fatal_zero_raw();
    ARGON_SCRATCH_Z.fatal_zero_raw();
    ARGON_ADDR_BLK.fatal_zero_raw();
    VAULT_GPT_ENTRIES.fatal_zero_raw();
    VAULT_MBR.fatal_zero_raw();
    VAULT_PRI_GPT.fatal_zero_raw();
    VAULT_BAK_GPT.fatal_zero_raw();
    PROBE_SB_BUF.fatal_zero_raw();
    PROBE_SB_A.fatal_zero_raw();
    PROBE_SB_B.fatal_zero_raw();
    VAULT_DATA_SLOT.fatal_zero_raw();
    VAULT_TPM_BUF.fatal_zero_raw();
}

/// Phase 16B/18C: Derives the session Vault Master Key directly from the typed passphrase sealed in
/// `lease` + per-slot 16- or 32-byte `salt` via full `Argon2Params::production_64mib()` (`m = 65,536 KiB`,
/// `t = 3`, `p = 4`) backed by the physical VT-d-isolated (`ProtectedPool`, `P = 0`) `64 MiB` slab!
#[inline(never)]
pub(crate) fn derive_vmk_from_lease(
    lease: &SecretLease,
    salt: &[u8],
    out_key: &mut [u8; 32],
) -> bool {
    ARGON_SCRATCH_R.with(|sr| {
        ARGON_SCRATCH_Z.with(|sz| {
            ARGON_ADDR_BLK.with(|ab| {
                lease.derive_vault_key_argon2id(salt, sr, sz, ab, out_key)
            })
        })
    })
}

#[derive(Copy, Clone)]
pub struct ProdVaultProbeReport {
    pub rfc8439_kat_ok: bool,
    pub ct_eq_16_ok: bool,
    pub nonce_monotonic_ok: bool,
    pub rfc7693_rfc9106_kat_ok: bool,
    pub slab_coords_ok: bool,
    pub crc32_kat_ok: bool,
    pub gpt_wall_minted: bool,
    pub wall_first_lba: u64,
    pub wall_last_lba: u64,
    pub out_of_wall_rejected: u32,
    pub destructive_opcs_rejected: u32,
    pub vtd_asym_ok: bool,
    pub cow_powercut_ok: bool,
    pub ciphertext_zero_cleartext: bool,
}

#[inline(never)]
fn put_le32(dst: &mut [u8], off: usize, v: u32) {
    dst[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

#[inline(never)]
fn put_le64(dst: &mut [u8], off: usize, v: u64) {
    dst[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

#[inline(never)]
fn build_realistic_4part_gpt(
    lba0_mbr: &mut [u8; 512],
    lba1_pri: &mut [u8; 512],
    lba_bak: &mut [u8; 512],
    gpt_entries: &mut [u8; 16384],
    nsze: u64,
) {
    explicit_zero_slice(lba0_mbr);
    explicit_zero_slice(lba1_pri);
    explicit_zero_slice(lba_bak);
    explicit_zero_slice(gpt_entries);

    lba0_mbr[510] = 0x55;
    lba0_mbr[511] = 0xAA;

    const PARTS: [([u8; 16], u64, u64); 4] = [
        ([0x28, 0x73, 0x2A, 0xC1, 0x1F, 0xF8, 0xD2, 0x11, 0xBA, 0x4B, 0x00, 0xA0, 0xC9, 0x3E, 0xC9, 0x3B], 2048, 6143),
        ([0x16, 0xE3, 0xC9, 0xE3, 0x5C, 0x0B, 0xB8, 0x4D, 0x81, 0x7D, 0xF9, 0x2D, 0xF0, 0x02, 0x15, 0xAE], 6144, 8191),
        ([0xA2, 0xA0, 0xD0, 0xEB, 0xE5, 0xB9, 0x33, 0x44, 0x87, 0xC0, 0x68, 0xB6, 0xB7, 0x26, 0x99, 0xC7], 8192, 40959),
        (CREATEOS_VAULT_TYPE_GUID, 40960, 65495),
    ];
    let mut p = 0usize;
    while p < 4 {
        let (tguid, first, last) = PARTS[p];
        let base = p * 128;
        gpt_entries[base..base + 16].copy_from_slice(&tguid);
        let mut g = 0usize;
        while g < 16 {
            gpt_entries[base + 16 + g] = (p as u8).wrapping_add(1).wrapping_add(g as u8);
            g += 1;
        }
        put_le64(gpt_entries, base + 32, first);
        put_le64(gpt_entries, base + 40, last);
        p += 1;
    }
    let entries_crc = ieee_crc32(gpt_entries);
    const DISK_GUID: [u8; 16] = [
        0x44, 0x52, 0x49, 0x56, 0x45, 0x30, 0x31, 0x5F,
        0x53, 0x41, 0x46, 0x45, 0x57, 0x41, 0x4C, 0x4C,
    ];

    let fill_hdr = |dst: &mut [u8; 512], my_lba: u64, alt_lba: u64, entry_lba: u64| {
        dst[..8].copy_from_slice(b"EFI PART");
        put_le32(dst, 8, 0x0001_0000);
        put_le32(dst, 12, 92);
        put_le32(dst, 16, 0);
        put_le32(dst, 20, 0);
        put_le64(dst, 24, my_lba);
        put_le64(dst, 32, alt_lba);
        put_le64(dst, 40, 34);
        put_le64(dst, 48, nsze - 34);
        dst[56..72].copy_from_slice(&DISK_GUID);
        put_le64(dst, 72, entry_lba);
        put_le32(dst, 80, 128);
        put_le32(dst, 84, 128);
        put_le32(dst, 88, entries_crc);
        let hcrc = ieee_crc32(&dst[..92]);
        put_le32(dst, 16, hcrc);
    };

    fill_hdr(lba1_pri, 1, nsze - 1, 2);
    fill_hdr(lba_bak, nsze - 1, 1, nsze - 33);
}

#[inline(never)]
fn probe_vault_kats_and_argon() -> (bool, bool, bool, bool, bool, bool) {
    let rfc8439_kat_ok = verify_rfc8439_kat() && verify_rfc4231_hmac_kat();
    let t_a = [0x3Au8; 16];
    let t_b = [0x3Au8; 16];
    let t_c = [0x3Bu8; 16];
    let ct_eq_16_ok = ct_eq_16(&t_a, &t_b) && !ct_eq_16(&t_a, &t_c);

    let mut nonce_monotonic_ok = false;
    let mut nsrc_opt = AeadNonceSource::new(1u32);
    if let Some(ref mut nsrc) = nsrc_opt {
        if let (Some(n0), Some(n1)) = (nsrc.next_nonce(), nsrc.next_nonce()) {
            nonce_monotonic_ok = n0 != n1 && nsrc.counter() == 2u64;
        }
    }

    let rfc7693_rfc9106_kat_ok = ARGON_MEM.with(|am| {
        ARGON_SCRATCH_R.with(|sr| {
            ARGON_SCRATCH_Z.with(|sz| {
                ARGON_ADDR_BLK.with(|ab| {
                    zero_u64_slice(am);
                    zero_u64_slice(sr);
                    zero_u64_slice(sz);
                    zero_u64_slice(ab);
                    let ok = verify_rfc7693_and_rfc9106_kats(am, sr, sz, ab);
                    zero_u64_slice(am);
                    zero_u64_slice(sr);
                    zero_u64_slice(sz);
                    zero_u64_slice(ab);
                    ok
                })
            })
        })
    });
    let slab_coords_ok = block_coords(0, 65_536, 32) == Some((0, 0))
        && block_coords(2047, 65_536, 32) == Some((0, 2047 * 1024))
        && block_coords(2048, 65_536, 32) == Some((1, 0))
        && block_coords(65_535, 65_536, 32) == Some((31, 2047 * 1024))
        && block_coords(65_536, 65_536, 32).is_none();

    let crc32_kat_ok = verify_crc32_check_value();
    (
        rfc8439_kat_ok,
        ct_eq_16_ok,
        nonce_monotonic_ok,
        rfc7693_rfc9106_kat_ok,
        slab_coords_ok,
        crc32_kat_ok,
    )
}

#[inline(never)]
pub(crate) fn audit_wall_rejections(
    wall: &LbaWall,
    nsze: u64,
    rx_lo: u64,
    rx_hi: u64,
    tx_lo: u64,
    tx_hi: u64,
) -> (u32, u32) {
    let first = wall.first_lba();
    let last = wall.last_lba();
    let bad_lbas: [u64; 9] = if first > 8192 {
        [0, 1, 2048, 6144, 8192, first - 1, last + 1, u64::MAX, nsze - 1]
    } else {
        // Exclusive full-disk Vault (Track D `first_lba=2048`): test MBR, GPT, gap, and backup GPT.
        [0, 1, 2, 33, 34, first - 1, last + 1, u64::MAX, nsze - 1]
    };
    let mut bad_writes = 0u32;
    let mut bi = 0usize;
    while bi < 9 {
        let slba = bad_lbas[bi];
        let forged: [u32; 16] = [
            (10u32 << 16) | 0x01u32, 1, 0, 0, 0, 0,
            tx_lo as u32, (tx_lo >> 32) as u32, 0, 0,
            slba as u32, (slba >> 32) as u32, 0, 0, 0, 0,
        ];
        if !wall.check_write_range(slba, 1)
            && build_walled_write_sqe(10, 1, wall, slba, 1, tx_lo, tx_lo).is_none()
            && !audit_walled_io_sqe(&forged, wall, rx_lo, rx_hi, tx_lo, tx_hi)
        {
            bad_writes += 1;
        }
        bi += 1;
    }
    const BAD_OPCS: [u32; 4] = [0x80, 0x84, 0x09, 0x08];
    let mut bad_opcs = 0u32;
    let mut oi = 0usize;
    while oi < 4 {
        let sqe: [u32; 16] = [
            (11u32 << 16) | BAD_OPCS[oi], 1, 0, 0, 0, 0,
            tx_lo as u32, (tx_lo >> 32) as u32, 0, 0,
            first as u32, (first >> 32) as u32, 7, 0, 0, 0,
        ];
        if !audit_walled_io_sqe(&sqe, wall, rx_lo, rx_hi, tx_lo, tx_hi) {
            bad_opcs += 1;
        }
        oi += 1;
    }
    (bad_writes, bad_opcs)
}

#[inline(never)]
fn probe_vault_gpt_and_lba_wall(nsze: u64) -> (Option<LbaWall>, bool, u32, u32) {
    let wall_opt = VAULT_MBR.with(|mbr| {
        VAULT_PRI_GPT.with(|pri| {
            VAULT_BAK_GPT.with(|bak| {
                VAULT_GPT_ENTRIES.with(|ent| {
                    build_realistic_4part_gpt(mbr, pri, bak, ent, nsze);
                    let w = LbaWall::verify_gpt_and_mint(mbr, pri, bak, ent, nsze, 512);
                    explicit_zero_slice(mbr);
                    explicit_zero_slice(pri);
                    explicit_zero_slice(bak);
                    explicit_zero_slice(ent);
                    clflush_slice(ent);
                    w
                })
            })
        })
    });
    let Some(wall) = wall_opt else {
        return (None, false, 0, 0);
    };

    let pool_base = 0x1000_0000u64;
    let count = 4usize;
    let rx0 = pool_base + SLAB_2M;
    let rx2 = pool_base + 3 * SLAB_2M;
    let tx_base = pool_base + 4 * SLAB_2M;
    let prot0 = pool_base + 5 * SLAB_2M;
    let mut vtd_asym_ok = false;
    if let (Some(w_rx0), Some(w_rx2), Some(w_tx), Some(w_prot)) = (
        encode_leaf_rw(pool_base, count, rx0, true),
        encode_leaf_rw(pool_base, count, rx2, true),
        encode_leaf_rw(pool_base, count, tx_base, true),
        encode_leaf_rw(pool_base, count, prot0, true),
    ) {
        vtd_asym_ok = (w_rx0 & 3) == 2
            && (w_rx2 & 3) == 2
            && (w_tx & 3) == 1
            && w_prot == 0
            && audit_leaf_rw(pool_base, count, rx0, true, w_rx0)
            && audit_leaf_rw(pool_base, count, tx_base, true, w_tx)
            && audit_leaf_rw(pool_base, count, prot0, true, 0)
            && !audit_leaf_rw(pool_base, count, tx_base, true, tx_base | 131);
    }

    let (out_of_wall_rejected, destructive_opcs_rejected) =
        audit_wall_rejections(&wall, nsze, rx0, tx_base, tx_base, tx_base + SLAB_2M);
    (Some(wall), vtd_asym_ok, out_of_wall_rejected, destructive_opcs_rejected)
}

#[inline(never)]
fn probe_enc_dec_v4_into(
    sb: &VaultSuperblockV4,
    slot_bit: u8,
    k_sb: &[u8; 32],
    tamper: bool,
    out_slot: &'static KCell<VaultSuperblockV4>,
) -> bool {
    PROBE_SB_BUF.with(|sb_buf| {
        let enc = encode_superblock_v4(sb, slot_bit, k_sb);
        sb_buf.copy_from_slice(&enc);
        if tamper {
            sb_buf[20] ^= 0xFF;
        }
        let (e, g) = compute_superblock_v4_mac(sb_buf, k_sb);
        let dec = decode_superblock_v4_with_ct_mac(sb_buf, slot_bit, k_sb, ct_eq_32(&e, &g));
        explicit_zero_slice(sb_buf);
        let ok = dec.is_some();
        out_slot.with(|s| *s = dec);
        ok
    })
}

#[inline(never)]
fn probe_check_v4_picks(b_bad_none: bool) -> bool {
    let mut cut_ok = false;
    PROBE_SB_A.with(|sa| {
        PROBE_SB_B.with(|sb_ok| {
            let cut_before = pick_active_superblock_v4(*sa, None, 1);
            let cut_after = pick_active_superblock_v4(*sa, *sb_ok, 2);
            let tie_denied = pick_active_superblock_v4(*sa, *sa, 1).is_none();
            let rollback_denied = pick_active_superblock_v4(*sa, None, 2).is_none();
            cut_ok = b_bad_none
                && matches!(cut_before, Some((true, sb)) if sb.epoch == 1)
                && matches!(cut_after, Some((false, sb)) if sb.epoch == 2)
                && tie_denied
                && rollback_denied;
        });
    });
    PROBE_SB_A.with(|s| kernel_hal::secret::explicit_zero_option(s));
    PROBE_SB_B.with(|s| kernel_hal::secret::explicit_zero_option(s));
    cut_ok
}

#[inline(never)]
fn probe_vault_cow_siv_powercut(wall: &LbaWall) -> (bool, bool) {
    let pool_base = 0x1000_0000u64;
    let rx0 = pool_base + SLAB_2M;
    let tx_base = pool_base + 4 * SLAB_2M;
    let mut cow_powercut_ok = false;
    let mut ciphertext_zero_cleartext = false;

    VAULT_DATA_SLOT.with(|data_slot1| {
        explicit_zero_slice(data_slot1);
        let mut mk = [0x7Eu8; 32];
        let vid = [0x19u8; 16];
        let (mut k_syn, mut k_enc, mut k_sb) = derive_vault_subkeys_v3(&mk, &vid);
        explicit_zero_slice(&mut mk);
        let secret_marker = b"FACTOTUM_VMK_VAULT_SECRET_PAYLOAD_V3";
        data_slot1[..secret_marker.len()].copy_from_slice(secret_marker);
        if let Some(plan) = next_cow_plan_v4(Some((true, 0u8, 1u64)), wall) {
            if let (Some(w_data_sqe), Some(flush_sqe), Some(w_sb_sqe)) = (
                build_walled_write_sqe(10, 1, wall, plan.target_data_lba, plan.nlb_per_4k, tx_base, tx_base),
                build_flush_sqe(11, 1),
                build_walled_write_sqe(12, 1, wall, plan.target_sb_lba, plan.nlb_per_4k, tx_base, tx_base),
            ) {
                let sqes_ok = audit_walled_io_sqe(&w_data_sqe, wall, rx0, tx_base, tx_base, tx_base + SLAB_2M)
                    && audit_walled_io_sqe(&flush_sqe, wall, rx0, tx_base, tx_base, tx_base + SLAB_2M)
                    && audit_walled_io_sqe(&w_sb_sqe, wall, rx0, tx_base, tx_base, tx_base + SLAB_2M);

                let aad = encode_vault_aad_v3(&VaultAadV3 {
                    version: 3,
                    vault_id: vid,
                    role: VAULT_ROLE_DIR,
                    bank: plan.target_data_slot,
                    epoch: plan.new_epoch,
                    lba: plan.target_data_lba,
                    slot_id: plan.target_data_slot as u32,
                    payload_len: 4096,
                });
                let pt_hash = digest_to_be_bytes(&sha256_bytes(data_slot1));
                let (dir_siv, mut k_page) =
                    derive_siv_and_page_key_v3(&k_syn, &k_enc, &[0xA5u8; 16], &aad, &pt_hash);
                let zero_nonce = [0u8; 12];
                if let Some(tag) = aead_encrypt_in_place(&k_page, &zero_nonce, &aad, data_slot1) {
                    let mut found_clear = false;
                    let mut scan = 0usize;
                    while scan + 8 <= 4096 {
                        if &data_slot1[scan..scan + 8] == b"FACTOTUM" {
                            found_clear = true;
                        }
                        scan += 1;
                    }
                    ciphertext_zero_cleartext = !found_clear;

                    let mut slots = [VaultKeyslotEntryV4::empty(); 4];
                    slots[0] = VaultKeyslotEntryV4 {
                        state: KEYSLOT_STATE_ACTIVE,
                        kind: KEYSLOT_KIND_PASSPHRASE_ARGON2ID,
                        kdf_t_cost: KEYSLOT_MIN_ARGON2_T,
                        kdf_m_kib: KEYSLOT_MIN_ARGON2_M_KIB,
                        kdf_lanes: KEYSLOT_ARGON2_LANES,
                        salt: [0x22u8; 32],
                        wrap_siv: [0x33u8; 32],
                        wrapped_mk: [0x44u8; 32],
                        wrap_tag: [0x55u8; 16],
                    };
                    let mut sb = VaultSuperblockV4 {
                        epoch: 1,
                        active_data_slot: 0,
                        tpm_nv_counter: 1,
                        vault_id: vid,
                        auth_ok_tpm_ctr: 0,
                        slots,
                        dir_siv: [0x66u8; 32],
                        dir_tag: [0x11u8; 16],
                    };
                    let _ = probe_enc_dec_v4_into(&sb, 0u8, &k_sb, false, &PROBE_SB_A);
                    sb.epoch = plan.new_epoch;
                    sb.active_data_slot = plan.target_data_slot;
                    sb.tpm_nv_counter = 2;
                    sb.dir_siv = dir_siv;
                    sb.dir_tag = tag;
                    let b_bad_none = !probe_enc_dec_v4_into(&sb, 1u8, &k_sb, true, &PROBE_SB_B);
                    let _ = probe_enc_dec_v4_into(&sb, 1u8, &k_sb, false, &PROBE_SB_B);
                    let cut_ok = probe_check_v4_picks(b_bad_none);
                    let dec_payload_ok = aead_decrypt_in_place(&k_page, &zero_nonce, &aad, data_slot1, &tag)
                        && data_slot1[0] == b'F'
                        && data_slot1[7] == b'M';

                    cow_powercut_ok = sqes_ok && cut_ok && dec_payload_ok;
                }
                explicit_zero_slice(&mut k_page);
            }
        }
        explicit_zero_slice(&mut k_syn);
        explicit_zero_slice(&mut k_enc);
        explicit_zero_slice(&mut k_sb);
        explicit_zero_slice(data_slot1);
        clflush_slice(data_slot1);
    });
    (cow_powercut_ok, ciphertext_zero_cleartext)
}

#[inline(never)]
fn run_prod_vault_probe_inner() -> ProdVaultProbeReport {
    let (
        rfc8439_kat_ok,
        ct_eq_16_ok,
        nonce_monotonic_ok,
        rfc7693_rfc9106_kat_ok,
        slab_coords_ok,
        crc32_kat_ok,
    ) = probe_vault_kats_and_argon();

    let (wall_opt, vtd_asym_ok, out_of_wall_rejected, destructive_opcs_rejected) =
        probe_vault_gpt_and_lba_wall(65_536u64);

    let mut gpt_wall_minted = false;
    let mut wall_first_lba = 0u64;
    let mut wall_last_lba = 0u64;
    let mut cow_powercut_ok = false;
    let mut ciphertext_zero_cleartext = false;

    if let Some(wall) = wall_opt {
        gpt_wall_minted = true;
        wall_first_lba = wall.first_lba();
        wall_last_lba = wall.last_lba();
        let (cow_ok, clear_ok) = probe_vault_cow_siv_powercut(&wall);
        cow_powercut_ok = cow_ok;
        ciphertext_zero_cleartext = clear_ok;
    }

    ProdVaultProbeReport {
        rfc8439_kat_ok,
        ct_eq_16_ok,
        nonce_monotonic_ok,
        rfc7693_rfc9106_kat_ok,
        slab_coords_ok,
        crc32_kat_ok,
        gpt_wall_minted,
        wall_first_lba,
        wall_last_lba,
        out_of_wall_rejected,
        destructive_opcs_rejected,
        vtd_asym_ok,
        cow_powercut_ok,
        ciphertext_zero_cleartext,
    }
}

#[inline(never)]
pub fn run_prod_vault_probe() -> ProdVaultProbeReport {
    let rep = run_prod_vault_probe_inner();
    hal_scrub_stack_below();
    rep
}

#[inline(never)]
fn reset_tpm_hdr(buf: &mut [u8], tag: u16, sz: u8) {
    explicit_zero_slice(buf);
    buf[0] = (tag >> 8) as u8;
    buf[1] = (tag & 0xFF) as u8;
    buf[5] = sz;
}

/// Deterministic safe loopback of all 9 Verus `tpm2_aem` wire encoders, response parsers,
/// policy-fail zeroing, NV monotonic anti-rollback rejection, and `is_valid_tpm2_crb_config`.
#[inline(never)]
pub fn verify_tpm2_wire_protocol_loopback() -> (bool, bool, bool) {
    VAULT_TPM_BUF.with(|buf| {
        explicit_zero_slice(buf);

        let nonce = [0xA5u8; 32];
        let pcr_digest = [0x5Au8; 32];
        let enc_ok = encode_get_capability(buf, 6, 0x100, 1) == Some(22)
            && encode_pcr_read_0247(buf) == Some(20)
            && encode_start_auth_session(buf, &nonce) == Some(59)
            && encode_policy_pcr_0247(buf, 0x0300_0000, &pcr_digest) == Some(58)
            && encode_unseal(buf, 0x8101_0001, 0x0300_0000) == Some(27)
            && encode_flush_context(buf, 0x0300_0000) == Some(14)
            && encode_nv_read(buf, TPM2_NV_COUNTER_INDEX, 8) == Some(35)
            && encode_nv_increment(buf, TPM2_NV_COUNTER_INDEX) == Some(31)
            && encode_nv_define_space_counter(buf, TPM2_NV_COUNTER_INDEX) == Some(45)
            && is_valid_tpm2_crb_config(7, 0xFED4_0040, 0xFED4_0080, 0xFED4_0080)
            && !is_valid_tpm2_crb_config(6, 0xFED4_0040, 0xFED4_0080, 0xFED4_0080)
            && !is_valid_tpm2_crb_config(7, 0xFED4_0040, 0xFED4_4F80, 0xFED4_0080);

        reset_tpm_hdr(buf, TPM2_ST_NO_SESSIONS, 14);
        buf[10] = 0x03u8;
        let sess_ok = parse_start_auth_session_response(&buf[..14]) == Some(0x0300_0000);
        buf[9] = 0x8Bu8;
        let sess_rej = parse_start_auth_session_response(&buf[..14]).is_none();

        reset_tpm_hdr(buf, TPM2_ST_SESSIONS, 24);
        buf[13] = 10u8;
        buf[15] = 8u8;
        buf[23] = 42u8;
        let nv_ok = parse_nv_read_u64_response(&buf[..24]) == Some(42u64);
        buf[9] = 0x8Bu8;
        let nv_rej = parse_nv_read_u64_response(&buf[..24]).is_none();

        reset_tpm_hdr(buf, TPM2_ST_NO_SESSIONS, 164);
        buf[17] = 1u8;
        buf[19] = (TPM2_ALG_SHA256 & 0xFF) as u8;
        buf[20] = 3u8;
        buf[21] = TPM2_PCR_MASK_0247;
        buf[27] = 4u8;
        buf[29] = 32u8;
        buf[63] = 32u8;
        buf[97] = 32u8;
        buf[131] = 32u8;
        buf[30] = 0xABu8;
        let mut pcr_out = [0xEEu8; 128];
        let pcr_ok = parse_pcr_read_0247_digests(&buf[..164], &mut pcr_out) && pcr_out[0] == 0xABu8;
        buf[9] = 0x01u8;
        let pcr_rej = !parse_pcr_read_0247_digests(&buf[..164], &mut pcr_out) && pcr_out[0] == 0u8;
        explicit_zero_slice(&mut pcr_out);
        let codecs_ok = enc_ok && sess_ok && sess_rej && nv_ok && nv_rej && pcr_ok && pcr_rej;

        reset_tpm_hdr(&mut buf[..64], TPM2_ST_SESSIONS, 48);
        buf[8] = 0x09u8;
        buf[9] = 0x9Du8;
        let mut secret_out = [0xCCu8; 32];
        let fail_ok = !parse_unseal_response(&buf[..48], &mut secret_out);
        let mut all_zero = true;
        let mut i = 0usize;
        while i < 32 {
            if secret_out[i] != 0u8 {
                all_zero = false;
            }
            i += 1;
        }

        buf[8] = 0u8;
        buf[9] = 0u8;
        buf[13] = 34u8;
        buf[15] = 32u8;
        let mut k = 0usize;
        while k < 32 {
            buf[16 + k] = (k as u8) ^ 0x55u8;
            k += 1;
        }
        let good_ok = parse_unseal_response(&buf[..48], &mut secret_out)
            && secret_out[0] == 0x55u8
            && secret_out[31] == (31u8 ^ 0x55u8);

        let rb_ok = !check_nv_monotonic_counter(5, 4)
            && !check_nv_monotonic_counter(0, 10)
            && check_nv_monotonic_counter(5, 5)
            && check_nv_monotonic_counter(5, 6);

        explicit_zero_slice(&mut secret_out);
        explicit_zero_slice(buf);
        clflush_slice(buf);
        (codecs_ok && good_ok, fail_ok && all_zero, rb_ok)
    })
}
