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
use kernel_hal::secret::explicit_zero_slice;
use kernel_hal::types::ProdRuntime;
use kernel_hal::{ProdNvmeSession, StaticBuf};
use lba_wall::LbaWall;
use nvme_rw_walled::{
    audit_walled_io_sqe, build_walled_write_sqe, decode_keyslot_v3,
    decode_superblock_v3_authenticated, pick_active_superblock_v3, VaultKeyslotV3,
    VaultSuperblockV3, VAULT_SB_V3_BYTES,
};

static NVME_MBR: StaticBuf<512> = StaticBuf::new();
static NVME_PRI_GPT: StaticBuf<512> = StaticBuf::new();
static NVME_BAK_GPT: StaticBuf<512> = StaticBuf::new();
static NVME_GPT_ENTRIES: StaticBuf<16384> = StaticBuf::new();
pub(crate) static NVME_DATA_BUF: StaticBuf<4096> = StaticBuf::new();
pub(crate) static NVME_SB_PAGE: StaticBuf<4096> = StaticBuf::new();
pub(crate) static NVME_READ_BUF: StaticBuf<4096> = StaticBuf::new();

#[inline(never)]
pub(crate) fn scrub_nvme_buffers() {
    NVME_MBR.fatal_zero_raw();
    NVME_PRI_GPT.fatal_zero_raw();
    NVME_BAK_GPT.fatal_zero_raw();
    NVME_GPT_ENTRIES.fatal_zero_raw();
    NVME_DATA_BUF.fatal_zero_raw();
    NVME_SB_PAGE.fatal_zero_raw();
    NVME_READ_BUF.fatal_zero_raw();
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
                        match LbaWall::verify_gpt_and_mint(mbr, pri, bak, ent, sess.nsze(), 512) {
                            Some(wall) if sess.bind_verified_wall(&wall) => Some(wall),
                            _ => None,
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

/// Explicit 3-way unauthenticated keyslot read state (used BEFORE key derivation at login;
/// `wrap_tag` authenticates the keyslot via AEAD unwrap before any superblock is trusted).
#[derive(Copy, Clone)]
pub(crate) enum KeyslotReadState {
    Present(VaultKeyslotV3),
    Unformatted,
    IoOrCorrupt,
}

/// Explicit 3-way HMAC-SHA256 authenticated Vault v3 superblock read state.
#[derive(Copy, Clone)]
pub(crate) enum SbV3ReadState {
    Active {
        is_a: bool,
        sb: VaultSuperblockV3,
    },
    Unformatted,
    IoOrCorrupt,
}

/// Strictly read-only inspection of `SB_A` / `SB_B` for Vault v3 keyslot parameters.
/// Fails closed (`IoOrCorrupt`) on NVMe read error, equal-epoch tie, or non-zero unknown bytes.
#[inline(never)]
pub(crate) fn read_vault_keyslot(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    tmp_page: &mut [u8; 4096],
) -> KeyslotReadState {
    let step: u64 = if wall.sector_bytes() == 512 { 8 } else { 1 };
    let lba_a = wall.first_lba();
    let lba_b = lba_a + step;

    if !read_4k_lba(sess, wall, 30, lba_a, tmp_page) {
        return KeyslotReadState::IoOrCorrupt;
    }
    let a_zero = page_is_all_zero(tmp_page);
    let Ok(sb_ref_a): Result<&[u8; VAULT_SB_V3_BYTES], _> = tmp_page[..VAULT_SB_V3_BYTES].try_into() else {
        return KeyslotReadState::IoOrCorrupt;
    };
    let ks_a = decode_keyslot_v3(sb_ref_a, 0u8);

    if !read_4k_lba(sess, wall, 31, lba_b, tmp_page) {
        return KeyslotReadState::IoOrCorrupt;
    }
    let b_zero = page_is_all_zero(tmp_page);
    let Ok(sb_ref_b): Result<&[u8; VAULT_SB_V3_BYTES], _> = tmp_page[..VAULT_SB_V3_BYTES].try_into() else {
        return KeyslotReadState::IoOrCorrupt;
    };
    let ks_b = decode_keyslot_v3(sb_ref_b, 1u8);

    match (ks_a, ks_b) {
        (Some(a), Some(b)) => {
            if a.epoch == b.epoch {
                KeyslotReadState::IoOrCorrupt
            } else if a.epoch > b.epoch {
                KeyslotReadState::Present(a)
            } else {
                KeyslotReadState::Present(b)
            }
        }
        (Some(a), None) => KeyslotReadState::Present(a),
        (None, Some(b)) => KeyslotReadState::Present(b),
        (None, None) => {
            if a_zero && b_zero {
                KeyslotReadState::Unformatted
            } else {
                KeyslotReadState::IoOrCorrupt
            }
        }
    }
}

/// Strictly read-only HMAC-SHA256 authenticated dual-superblock selector (`SB_A` / `SB_B`).
/// Rejects forged MACs, slot swaps, rollbacks below `min_epoch_floor`, equal-epoch ties,
/// and never conflates I/O error or corruption with `Unformatted`!
#[inline(never)]
pub(crate) fn read_active_superblock_v3(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    tmp_page: &mut [u8; 4096],
    k_sb: &[u8; 32],
    min_epoch_floor: u64,
) -> SbV3ReadState {
    let step: u64 = if wall.sector_bytes() == 512 { 8 } else { 1 };
    let lba_a = wall.first_lba();
    let lba_b = lba_a + step;

    if !read_4k_lba(sess, wall, 30, lba_a, tmp_page) {
        return SbV3ReadState::IoOrCorrupt;
    }
    let a_zero = page_is_all_zero(tmp_page);
    let Ok(sb_ref_a): Result<&[u8; VAULT_SB_V3_BYTES], _> = tmp_page[..VAULT_SB_V3_BYTES].try_into() else {
        return SbV3ReadState::IoOrCorrupt;
    };
    let dec_a = decode_superblock_v3_authenticated(sb_ref_a, 0u8, k_sb);

    if !read_4k_lba(sess, wall, 31, lba_b, tmp_page) {
        return SbV3ReadState::IoOrCorrupt;
    }
    let b_zero = page_is_all_zero(tmp_page);
    let Ok(sb_ref_b): Result<&[u8; VAULT_SB_V3_BYTES], _> = tmp_page[..VAULT_SB_V3_BYTES].try_into() else {
        return SbV3ReadState::IoOrCorrupt;
    };
    let dec_b = decode_superblock_v3_authenticated(sb_ref_b, 1u8, k_sb);

    match pick_active_superblock_v3(dec_a, dec_b, min_epoch_floor) {
        Some((is_a, sb)) => SbV3ReadState::Active { is_a, sb },
        None => {
            if a_zero && b_zero && min_epoch_floor == 0 {
                SbV3ReadState::Unformatted
            } else {
                SbV3ReadState::IoOrCorrupt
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

/// Strictly read-only pre-login PCIe NVMe boot probe (`0` disk writes ever!).
/// Verifies GPT `LbaWall` minting, out-of-wall/opcode audit rejections, read-only keyslot state,
/// 66-read IOCQ phase wraparound (`1 -> 0`) + Command-ID verification, and clean `SHST=2` shutdown.
#[inline(never)]
pub fn run_prod_nvme_probe(rt: &ProdRuntime) -> ProdNvmeProbeReport {
    let mut rep = ProdNvmeProbeReport {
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

        let bad_lbas: [u64; 9] = [
            0, 1, 2048, 6144, 8192,
            rep.wall_first_lba - 1,
            rep.wall_last_lba + 1,
            u64::MAX,
            sess.nsze() - 1,
        ];
        let mut bi = 0usize;
        while bi < 9 {
            let slba = bad_lbas[bi];
            let forged: [u32; 16] = [
                (10u32 << 16) | 0x01u32, 1, 0, 0, 0, 0,
                tx_lo as u32, (tx_lo >> 32) as u32, 0, 0,
                slba as u32, (slba >> 32) as u32, 0, 0, 0, 0,
            ];
            if !wall.check_write_range(slba, 1)
                && build_walled_write_sqe(10, 1, &wall, slba, 1, tx_lo, tx_lo).is_none()
                && !audit_walled_io_sqe(&forged, &wall, rx_lo, rx_hi, tx_lo, tx_hi)
            {
                rep.bad_writes_rejected += 1;
            }
            bi += 1;
        }
        let bad_opcs: [u32; 4] = [0x80, 0x84, 0x09, 0x08];
        let mut oi = 0usize;
        while oi < 4 {
            let forged: [u32; 16] = [
                (11u32 << 16) | bad_opcs[oi], 1, 0, 0, 0, 0,
                tx_lo as u32, (tx_lo >> 32) as u32, 0, 0,
                rep.wall_first_lba as u32, (rep.wall_first_lba >> 32) as u32, 7, 0, 0, 0,
            ];
            if !audit_walled_io_sqe(&forged, &wall, rx_lo, rx_hi, tx_lo, tx_hi) {
                rep.bad_opcs_rejected += 1;
            }
            oi += 1;
        }

        // Phase 15C: Strictly read-only pre-login inspection + 66-read IOCQ phase-wrap & CID test!
        // ZERO disk writes before user authentication regardless of Unformatted/Present/IoOrCorrupt.
        NVME_READ_BUF.with(|read_buf| {
            explicit_zero_slice(read_buf);
            match read_vault_keyslot(sess, &wall, read_buf) {
                KeyslotReadState::Present(ks) => {
                    rep.existing_vault_preserved = true;
                    rep.existing_epoch = ks.epoch;
                }
                KeyslotReadState::Unformatted | KeyslotReadState::IoOrCorrupt => {}
            }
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
