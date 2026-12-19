//! Layer 2 `#![forbid(unsafe_code)]` — Live PCIe NVMe Anti-Brick GPT `LbaWall` & Strictly
//! Read-Only Pre-Login Boot Probe (`StaticBuf` zero-`.data` `.bss` buffers, `0` stack bloat!).
//!
//! Phase 15C hardening:
//!   - Pre-login boot probe NEVER writes to disk (`writes_issued == 0`, `flush_count == 0`) on ANY
//!     disk state (`Unformatted`, `Present`, or `IoOrCorrupt`).
//!   - Exercises 66 consecutive walled reads across the 64-slot IOCQ phase wraparound (`1 -> 0`)
//!     and hardware Command-ID verification with zero disk writes.
//!   - Exposes tri-state `KeyslotReadState` (`Present` / `Unformatted` / `IoOrCorrupt`) and
//!     HMAC-SHA256 authenticated `SbV3ReadState` (`Active` / `Unformatted` / `IoOrCorrupt`) for
//!     post-login Vault v3 operations in `vault_fs_v2.rs`.
#![forbid(unsafe_code)]

use kernel_hal::cpu::clflush_slice;
use kernel_hal::secret::{ct_eq_32, explicit_zero_slice};
use kernel_hal::types::ProdRuntime;
use kernel_hal::{KCell, ProdNvmeSession, StaticBuf};
use lba_wall::LbaWall;
use nvme_rw_walled::{
    compute_superblock_v3_mac, compute_superblock_v4_mac, decode_keyslot_v3, decode_keyslots_v4,
    decode_superblock_v3_authenticated, decode_superblock_v4_with_ct_mac,
    pick_active_superblock_v4, VaultKeyslotEntryV4, VaultKeyslotsTableV4, VaultSuperblockV4,
    KEYSLOT_ARGON2_LANES, KEYSLOT_KIND_PASSPHRASE_ARGON2ID, KEYSLOT_MIN_ARGON2_M_KIB, KEYSLOT_MIN_ARGON2_T, KEYSLOT_STATE_ACTIVE, VAULT_SB_V3_BYTES,
    VAULT_SB_V4_BYTES,
};

static NVME_MBR: StaticBuf<512> = StaticBuf::new();
static NVME_PRI_GPT: StaticBuf<512> = StaticBuf::new();
static NVME_BAK_GPT: StaticBuf<512> = StaticBuf::new();
static NVME_GPT_ENTRIES: StaticBuf<16384> = StaticBuf::new();
pub(crate) static NVME_DATA_BUF: StaticBuf<4096> = StaticBuf::new();
pub(crate) static NVME_SB_PAGE: StaticBuf<4096> = StaticBuf::new();
pub(crate) static NVME_READ_BUF: StaticBuf<4096> = StaticBuf::new();
pub(crate) static NVME_KS_PRI: KCell<VaultKeyslotsTableV4> = KCell::new();
pub(crate) static NVME_KS_FB: KCell<VaultKeyslotsTableV4> = KCell::new();
pub(crate) static NVME_SB_CUR: KCell<VaultSuperblockV4> = KCell::new();
pub(crate) static NVME_SB_ALT: KCell<VaultSuperblockV4> = KCell::new();

#[inline(never)]
pub(crate) fn scrub_nvme_buffers() {
    NVME_MBR.fatal_zero_raw();
    NVME_PRI_GPT.fatal_zero_raw();
    NVME_BAK_GPT.fatal_zero_raw();
    NVME_GPT_ENTRIES.fatal_zero_raw();
    NVME_DATA_BUF.fatal_zero_raw();
    NVME_SB_PAGE.fatal_zero_raw();
    NVME_READ_BUF.fatal_zero_raw();
    NVME_KS_PRI.fatal_zero_raw();
    NVME_KS_FB.fatal_zero_raw();
    NVME_SB_CUR.fatal_zero_raw();
    NVME_SB_ALT.fatal_zero_raw();
}

/// Reads MBR + primary/backup GPT headers + partition table strictly read-only into `RxInSlabs`
/// and mints a verified `LbaWall` (scrubbing & CLFLUSHing all GPT scratch pages before returning).
#[inline(never)]
pub(crate) fn mint_session_lba_wall(sess: &mut ProdNvmeSession) -> Option<LbaWall> {
    if sess.lba_bytes() != 512 || sess.nsze() < 65_536 {
        return None;
    }
    NVME_MBR.with(|mbr| {
        NVME_PRI_GPT.with(|pri| {
            NVME_BAK_GPT.with(|bak| {
                NVME_GPT_ENTRIES.with(|ent| {
                    explicit_zero_slice(mbr);
                    explicit_zero_slice(pri);
                    explicit_zero_slice(bak);
                    explicit_zero_slice(ent);
                    let r0 = sess.read_bytes(0, mbr);
                    let r1 = r0 && sess.read_bytes(512, pri);
                    let r2 = r1 && sess.read_bytes(1024, ent);
                    let r3 = r2 && sess.read_bytes((sess.nsze() - 1) * 512, bak);
                    let w = if r3 {
                        let multi_ok = !kernel_hal::pci::nvme_multi_disk()
                            || lba_wall::disk_is_exclusive_vault(
                                lba_wall::summarize_gpt_for_selection(ent, 128, sess.nsze()),
                            );
                        if !multi_ok {
                            None
                        } else {
                            match LbaWall::verify_gpt_and_mint(mbr, pri, bak, ent, sess.nsze(), 512) {
                                Some(wall) if sess.bind_verified_wall(&wall) => Some(wall),
                                _ => None,
                            }
                        }
                    } else {
                        None
                    };
                    explicit_zero_slice(mbr);
                    explicit_zero_slice(pri);
                    explicit_zero_slice(bak);
                    explicit_zero_slice(ent);
                    clflush_slice(ent);
                    w
                })
            })
        })
    })
}

/// Reads a single 4 KiB page inside the verified `LbaWall` via `NVME_OPC_READ` (`0x02`).
#[inline(never)]
pub(crate) fn read_4k_lba(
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

fn page_is_all_zero(page: &[u8; 4096]) -> bool {
    let mut i = 0usize;
    while i < 4096 {
        if page[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// Explicit 3-way unauthenticated keyslot read status (full tables live in `.bss`
/// `NVME_KS_PRI` / `NVME_KS_FB` so stack frames stay tiny — zero `__chkstk`!).
#[derive(Copy, Clone)]
pub(crate) enum KeyslotReadState {
    Present { has_fallback: bool },
    Unformatted,
    IoOrCorrupt,
}

/// Explicit 3-way Z3-`ct_eq_32` authenticated superblock read status (decoded `VaultSuperblockV4`
/// lives in `.bss` `NVME_SB_CUR` so stack frames stay tiny!).
#[derive(Copy, Clone)]
pub(crate) enum SbV4ReadState {
    Active { is_a: bool },
    Unformatted,
    IoOrCorrupt,
}

#[inline(never)]
fn make_v3_slots(salt16: [u8; 16], wrap_siv: [u8; 32], wrapped_mk: [u8; 32], wrap_tag: [u8; 16]) -> [VaultKeyslotEntryV4; 4] {
    let mut salt = [0u8; 32];
    salt[..16].copy_from_slice(&salt16);
    let mut slots = [VaultKeyslotEntryV4::empty(); 4];
    slots[0] = VaultKeyslotEntryV4 {
        state: KEYSLOT_STATE_ACTIVE,
        kind: KEYSLOT_KIND_PASSPHRASE_ARGON2ID,
        kdf_t_cost: KEYSLOT_MIN_ARGON2_T,
        kdf_m_kib: KEYSLOT_MIN_ARGON2_M_KIB,
        kdf_lanes: KEYSLOT_ARGON2_LANES,
        salt,
        wrap_siv,
        wrapped_mk,
        wrap_tag,
    };
    slots
}

#[inline(never)]
fn decode_page_keyslots_any(page: &[u8; 4096], slot_bit: u8) -> Option<VaultKeyslotsTableV4> {
    if let Ok(r4) = <&[u8; VAULT_SB_V4_BYTES]>::try_from(&page[..VAULT_SB_V4_BYTES]) {
        if let Some(ks4) = decode_keyslots_v4(r4, slot_bit) {
            return Some(ks4);
        }
    }
    if let Ok(r3) = <&[u8; VAULT_SB_V3_BYTES]>::try_from(&page[..VAULT_SB_V3_BYTES]) {
        if let Some(ks) = decode_keyslot_v3(r3, slot_bit) {
            return Some(VaultKeyslotsTableV4 {
                epoch: ks.epoch,
                vault_id: ks.vault_id,
                auth_ok_tpm_ctr: 0,
                slots: make_v3_slots(ks.kdf_salt, ks.wrap_siv, ks.wrapped_mk, ks.wrap_tag),
                legacy_v3: true,
            });
        }
    }
    None
}

#[inline(never)]
fn decode_page_sb_ct_any(
    page: &[u8; 4096],
    slot_bit: u8,
    k_sb: &[u8; 32],
) -> Option<VaultSuperblockV4> {
    if let Ok(r4) = <&[u8; VAULT_SB_V4_BYTES]>::try_from(&page[..VAULT_SB_V4_BYTES]) {
        let (mut exp4, mut got4) = compute_superblock_v4_mac(r4, k_sb);
        let mac_ok4 = ct_eq_32(&exp4, &got4);
        explicit_zero_slice(&mut exp4);
        explicit_zero_slice(&mut got4);
        if mac_ok4 {
            if let Some(sb4) = decode_superblock_v4_with_ct_mac(r4, slot_bit, k_sb, true) {
                return Some(sb4);
            }
        }
    }
    if let Ok(r3) = <&[u8; VAULT_SB_V3_BYTES]>::try_from(&page[..VAULT_SB_V3_BYTES]) {
        let (mut exp3, mut got3) = compute_superblock_v3_mac(r3, k_sb);
        let mac_ok3 = ct_eq_32(&exp3, &got3);
        explicit_zero_slice(&mut exp3);
        explicit_zero_slice(&mut got3);
        if mac_ok3 {
            if let Some(sb) = decode_superblock_v3_authenticated(r3, slot_bit, k_sb) {
                return Some(VaultSuperblockV4 {
                    epoch: sb.epoch,
                    active_data_slot: sb.active_data_slot,
                    tpm_nv_counter: sb.tpm_nv_counter,
                    vault_id: sb.vault_id,
                    auth_ok_tpm_ctr: 0,
                    slots: make_v3_slots(sb.kdf_salt, sb.wrap_siv, sb.wrapped_mk, sb.wrap_tag),
                    dir_siv: sb.dir_siv,
                    dir_tag: sb.dir_tag,
                });
            }
        }
    }
    None
}

/// Strictly read-only inspection of `SB_A` / `SB_B` for Vault v4 (or legacy v3) keyslots.
/// Returns highest-epoch copy as `primary` plus intact twin as `fallback` (closes unauthenticated
/// header corruption DoS); fails closed (`IoOrCorrupt`) on I/O error, tie, or unknown non-zero bytes.
#[inline(never)]
pub(crate) fn read_vault_keyslot(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    tmp_page: &mut [u8; 4096],
) -> KeyslotReadState {
    NVME_KS_PRI.with(|s| kernel_hal::secret::explicit_zero_option(s));
    NVME_KS_FB.with(|s| kernel_hal::secret::explicit_zero_option(s));
    let step: u64 = if wall.sector_bytes() == 512 { 8 } else { 1 };
    let lba_a = wall.first_lba();
    let lba_b = lba_a + step;

    if !read_4k_lba(sess, wall, 30, lba_a, tmp_page) {
        return KeyslotReadState::IoOrCorrupt;
    }
    let a_zero = page_is_all_zero(tmp_page);
    let ks_a = decode_page_keyslots_any(tmp_page, 0u8);

    if !read_4k_lba(sess, wall, 31, lba_b, tmp_page) {
        return KeyslotReadState::IoOrCorrupt;
    }
    let b_zero = page_is_all_zero(tmp_page);
    let ks_b = decode_page_keyslots_any(tmp_page, 1u8);

    match (ks_a, ks_b) {
        (Some(a), Some(b)) => {
            if a.epoch == b.epoch {
                KeyslotReadState::IoOrCorrupt
            } else if a.epoch > b.epoch {
                NVME_KS_PRI.with(|s| *s = Some(a));
                NVME_KS_FB.with(|s| *s = Some(b));
                KeyslotReadState::Present { has_fallback: true }
            } else {
                NVME_KS_PRI.with(|s| *s = Some(b));
                NVME_KS_FB.with(|s| *s = Some(a));
                KeyslotReadState::Present { has_fallback: true }
            }
        }
        (Some(a), None) => {
            NVME_KS_PRI.with(|s| *s = Some(a));
            KeyslotReadState::Present { has_fallback: false }
        }
        (None, Some(b)) => {
            NVME_KS_PRI.with(|s| *s = Some(b));
            KeyslotReadState::Present { has_fallback: false }
        }
        (None, None) => {
            if a_zero && b_zero {
                KeyslotReadState::Unformatted
            } else {
                KeyslotReadState::IoOrCorrupt
            }
        }
    }
}

/// Strictly read-only Z3-`ct_eq_32` HMAC-SHA256 authenticated dual-superblock selector (`SB_A` / `SB_B`).
/// Rejects forged MACs, slot swaps, rollbacks below `min_epoch_floor`, equal-epoch ties,
/// and never conflates I/O error or corruption with `Unformatted`!
#[inline(never)]
pub(crate) fn read_active_superblock_v4(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    tmp_page: &mut [u8; 4096],
    k_sb: &[u8; 32],
    min_epoch_floor: u64,
) -> SbV4ReadState {
    NVME_SB_CUR.with(|s| kernel_hal::secret::explicit_zero_and_clflush_option(s));
    NVME_SB_ALT.with(|s| kernel_hal::secret::explicit_zero_and_clflush_option(s));
    let step: u64 = if wall.sector_bytes() == 512 { 8 } else { 1 };
    let lba_a = wall.first_lba();
    let lba_b = lba_a + step;

    if !read_4k_lba(sess, wall, 30, lba_a, tmp_page) {
        return SbV4ReadState::IoOrCorrupt;
    }
    let a_zero = page_is_all_zero(tmp_page);
    let dec_a = decode_page_sb_ct_any(tmp_page, 0u8, k_sb);

    if !read_4k_lba(sess, wall, 31, lba_b, tmp_page) {
        return SbV4ReadState::IoOrCorrupt;
    }
    let b_zero = page_is_all_zero(tmp_page);
    let dec_b = decode_page_sb_ct_any(tmp_page, 1u8, k_sb);

    match pick_active_superblock_v4(dec_a, dec_b, min_epoch_floor) {
        Some((is_a, sb)) => {
            NVME_SB_CUR.with(|s| *s = Some(sb));
            // Phase 19A: retain intact older twin superblock for DIR AEAD fallback (power-cut torn DIR)!
            let alt = if is_a { dec_b } else { dec_a };
            if let Some(alt_sb) = alt {
                if alt_sb.epoch >= min_epoch_floor {
                    NVME_SB_ALT.with(|s| *s = Some(alt_sb));
                }
            }
            SbV4ReadState::Active { is_a }
        }
        None => {
            if a_zero && b_zero && min_epoch_floor == 0 {
                SbV4ReadState::Unformatted
            } else {
                SbV4ReadState::IoOrCorrupt
            }
        }
    }
}

#[derive(Copy, Clone)]
pub struct ProdNvmeProbeReport {
    pub present: bool,
    pub identified: bool,
    pub read_only_mode: bool,
    pub existing_vault_preserved: bool,
    pub existing_epoch: u64,
    pub writes_issued: u32,
    pub nsze: u64,
    pub lba_bytes: u32,
    pub unsafe_shdn: u64,
    pub gpt_wall_minted: bool,
    pub wall_first_lba: u64,
    pub wall_last_lba: u64,
    pub bad_writes_rejected: u32,
    pub bad_opcs_rejected: u32,
    pub wrap_reads_ok: bool,
    pub flush_count: u32,
    pub tx_scrubbed: bool,
    pub shutdown_ok: bool,
}

const EMPTY_NVME_REP: ProdNvmeProbeReport = ProdNvmeProbeReport {
    present: false,
    identified: false,
    read_only_mode: false,
    existing_vault_preserved: false,
    existing_epoch: 0,
    writes_issued: 0,
    nsze: 0,
    lba_bytes: 0,
    unsafe_shdn: 0,
    gpt_wall_minted: false,
    wall_first_lba: 0,
    wall_last_lba: 0,
    bad_writes_rejected: 0,
    bad_opcs_rejected: 0,
    wrap_reads_ok: false,
    flush_count: 0,
    tx_scrubbed: false,
    shutdown_ok: false,
};

/// Strictly read-only pre-login PCIe NVMe boot probe (`0` disk writes ever!).
/// Verifies GPT `LbaWall` minting, out-of-wall/opcode audit rejections, read-only keyslot state,
/// 66-read IOCQ phase wraparound (`1 -> 0`) + Command-ID verification, and clean `SHST=2` shutdown.
#[inline(never)]
pub fn run_prod_nvme_probe(rt: &ProdRuntime) -> ProdNvmeProbeReport {
    let mut rep = EMPTY_NVME_REP;

    let sess_res = rt.with_prod_nvme_session(|sess| {
        rep.present = true;
        rep.identified = true;
        rep.nsze = sess.nsze();
        rep.lba_bytes = sess.lba_bytes();
        rep.unsafe_shdn = sess.unsafe_shdn();

        if sess.lba_bytes() != 512 || sess.nsze() < 65_536 {
            rep.read_only_mode = true;
            return;
        }

        // Strictly read-only MBR + GPT header/entries read into `RxInSlabs` (`WO 0x82`)
        let Some(wall) = mint_session_lba_wall(sess) else {
            // Windows-only SSD (no `CREATEOS_VAULT_TYPE_GUID`): strictly read-only, 0 writes!
            rep.read_only_mode = true;
            return;
        };

        rep.gpt_wall_minted = true;
        rep.wall_first_lba = wall.first_lba();
        rep.wall_last_lba = wall.last_lba();

        if !sess.allow_write() {
            // Bare-metal `Boot A` double-lock: ZERO writes ever on bare metal!
            rep.read_only_mode = true;
            return;
        }

        let (rx_lo, rx_hi, tx_lo, tx_hi) = sess.dma_bounds();
        let (bw, bo) = crate::vault_probe::audit_wall_rejections(
            &wall, sess.nsze(), rx_lo, rx_hi, tx_lo, tx_hi,
        );
        rep.bad_writes_rejected = bw;
        rep.bad_opcs_rejected = bo;

        // Phase 15C: Strictly read-only pre-login inspection + 66-read IOCQ phase-wrap & CID test!
        // ZERO disk writes before user authentication regardless of Unformatted/Present/IoOrCorrupt.
        NVME_READ_BUF.with(|read_buf| {
            explicit_zero_slice(read_buf);
            match read_vault_keyslot(sess, &wall, read_buf) {
                KeyslotReadState::Present { .. } => {
                    rep.existing_vault_preserved = true;
                    rep.existing_epoch = NVME_KS_PRI.with(|s| s.as_ref().map(|p| p.epoch).unwrap_or(0));
                }
                KeyslotReadState::Unformatted | KeyslotReadState::IoOrCorrupt => {}
            }
            NVME_KS_PRI.with(|s| kernel_hal::secret::explicit_zero_option(s));
            NVME_KS_FB.with(|s| kernel_hal::secret::explicit_zero_option(s));
            let mut wrap_ok = true;
            let mut wrap_i = 0u16;
            while wrap_i < 66 {
                if !read_4k_lba(sess, &wall, 100 + wrap_i, wall.first_lba(), read_buf) {
                    wrap_ok = false;
                    break;
                }
                wrap_i += 1;
            }
            rep.wrap_reads_ok = wrap_ok;
            rep.tx_scrubbed = sess.scrub_tx_4k();
            explicit_zero_slice(read_buf);
            clflush_slice(read_buf);
        });
    });

    if let Some((_inner, shdn_ok)) = sess_res {
        rep.present = true;
        rep.shutdown_ok = shdn_ok;
    }
    rep
}
