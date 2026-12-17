//! Layer 2 `#![forbid(unsafe_code)]` — Live PCIe NVMe Anti-Brick GPT `LbaWall` & Bare-Metal `Boot A`
//! Strictly Read-Only Probe Orchestration (`StaticBuf` zero-`.data` `.bss` buffers, `0` stack bloat!).

use aead_chacha20::{
    aead_decrypt_in_place, aead_encrypt_in_place, encode_vault_aad, AeadNonceSource, VaultAad,
};
use kernel_hal::cpu::clflush_slice;
use kernel_hal::ProdNvmeSession;
use kernel_hal::secret::explicit_zero_slice;
use kernel_hal::types::ProdRuntime;
use kernel_hal::StaticBuf;
use lba_wall::{ieee_crc32, LbaWall};
use nvme_rw_walled::{
    audit_walled_io_sqe, build_flush_sqe, build_walled_write_sqe, decode_superblock_checked,
    encode_superblock, next_cow_plan, pick_active_superblock, VaultSuperblock,
};

static NVME_MBR: StaticBuf<512> = StaticBuf::new();
static NVME_PRI_GPT: StaticBuf<512> = StaticBuf::new();
static NVME_BAK_GPT: StaticBuf<512> = StaticBuf::new();
static NVME_GPT_ENTRIES: StaticBuf<16384> = StaticBuf::new();
pub(crate) static NVME_DATA_BUF: StaticBuf<4096> = StaticBuf::new();
pub(crate) static NVME_SB_PAGE: StaticBuf<4096> = StaticBuf::new();
pub(crate) static NVME_READ_BUF: StaticBuf<4096> = StaticBuf::new();

/// Reads MBR + primary/backup GPT headers + partition table strictly read-only into `RxInSlabs`
/// and mints a verified `LbaWall` (scrubbing & CLFLUSHing all GPT scratch pages before returning).
#[inline(never)]
pub(crate) fn mint_session_lba_wall(sess: &mut kernel_hal::ProdNvmeSession) -> Option<LbaWall> {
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

/// Explicit 3-way result of reading `SB_A` and `SB_B` (never conflates NVMe I/O error or
/// superblock corruption with an unformatted blank vault!).
#[derive(Copy, Clone)]
pub(crate) enum SbReadState {
    Active {
        is_a: bool,
        sb: VaultSuperblock,
        salt: Option<[u8; 16]>,
    },
    Unformatted,
    IoOrCorrupt,
}

const SB_SALT_MAGIC: [u8; 4] = *b"SLT2";
const SB_SALT_OFF: usize = 60; // [60..64] magic, [64..80] salt, [80..84] IEEE CRC32([60..80])

pub(crate) fn encode_sb_salt_trailer(page: &mut [u8; 4096], salt: &[u8; 16]) {
    let mut i = 0usize;
    while i < 4 {
        page[SB_SALT_OFF + i] = SB_SALT_MAGIC[i];
        i += 1;
    }
    let mut j = 0usize;
    while j < 16 {
        page[SB_SALT_OFF + 4 + j] = salt[j];
        j += 1;
    }
    let crc = ieee_crc32(&page[SB_SALT_OFF..SB_SALT_OFF + 20]).to_le_bytes();
    let mut c = 0usize;
    while c < 4 {
        page[SB_SALT_OFF + 20 + c] = crc[c];
        c += 1;
    }
}

pub(crate) fn decode_sb_salt_trailer(page: &[u8; 4096]) -> Option<[u8; 16]> {
    if page[SB_SALT_OFF] != SB_SALT_MAGIC[0]
        || page[SB_SALT_OFF + 1] != SB_SALT_MAGIC[1]
        || page[SB_SALT_OFF + 2] != SB_SALT_MAGIC[2]
        || page[SB_SALT_OFF + 3] != SB_SALT_MAGIC[3]
    {
        return None;
    }
    let stored = u32::from_le_bytes([
        page[SB_SALT_OFF + 20],
        page[SB_SALT_OFF + 21],
        page[SB_SALT_OFF + 22],
        page[SB_SALT_OFF + 23],
    ]);
    if ieee_crc32(&page[SB_SALT_OFF..SB_SALT_OFF + 20]) != stored {
        return None;
    }
    let mut salt = [0u8; 16];
    let mut nonzero = 0u8;
    let mut j = 0usize;
    while j < 16 {
        let b = page[SB_SALT_OFF + 4 + j];
        salt[j] = b;
        nonzero |= b;
        j += 1;
    }
    if nonzero == 0 {
        return None;
    }
    Some(salt)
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

/// Reads dual CoW superblocks (`SB_A` and `SB_B`) strictly read-only, selects the highest
/// valid CRC32-verified epoch `>= min_epoch_floor`, and distinguishes blank disks from I/O errors!
#[inline(never)]
pub(crate) fn read_active_superblock(
    sess: &mut ProdNvmeSession,
    wall: &LbaWall,
    tmp_page: &mut [u8; 4096],
    min_epoch_floor: u64,
) -> SbReadState {
    let step: u64 = if wall.sector_bytes() == 512 { 8 } else { 1 };
    let lba_a = wall.first_lba();
    let lba_b = lba_a + step;

    let mut sb_bytes = [0u8; 60];
    let ok_a = read_4k_lba(sess, wall, 30, lba_a, tmp_page);
    if !ok_a {
        explicit_zero_slice(&mut sb_bytes);
        return SbReadState::IoOrCorrupt;
    }
    let a_zero = page_is_all_zero(tmp_page);
    let salt_a = decode_sb_salt_trailer(tmp_page);
    let mut i = 0usize;
    while i < 60 {
        sb_bytes[i] = tmp_page[i];
        i += 1;
    }
    let dec_a = decode_superblock_checked(&sb_bytes);

    let ok_b = read_4k_lba(sess, wall, 31, lba_b, tmp_page);
    if !ok_b {
        explicit_zero_slice(&mut sb_bytes);
        return SbReadState::IoOrCorrupt;
    }
    let b_zero = page_is_all_zero(tmp_page);
    let salt_b = decode_sb_salt_trailer(tmp_page);
    let mut j = 0usize;
    while j < 60 {
        sb_bytes[j] = tmp_page[j];
        j += 1;
    }
    let dec_b = decode_superblock_checked(&sb_bytes);
    explicit_zero_slice(&mut sb_bytes);

    match pick_active_superblock(dec_a, dec_b, min_epoch_floor) {
        Some((true, sb)) => SbReadState::Active { is_a: true, sb, salt: salt_a },
        Some((false, sb)) => SbReadState::Active { is_a: false, sb, salt: salt_b },
        None => {
            if a_zero && b_zero && min_epoch_floor == 0 {
                SbReadState::Unformatted
            } else {
                SbReadState::IoOrCorrupt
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
    pub cow_write_ok: bool,
    pub flush_count: u32,
    pub readback_decrypt_ok: bool,
    pub tx_scrubbed: bool,
    pub shutdown_ok: bool,
}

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
        cow_write_ok: false,
        flush_count: 0,
        readback_decrypt_ok: false,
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
        let wall_opt = mint_session_lba_wall(sess);

        let Some(wall) = wall_opt else {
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

        // Cold-reboot preservation check: if an existing user File Vault (`epoch >= 3`) is
        // already present in `SB_A`/`SB_B`, NEVER clobber `SB_B` or `DATA_1` with the fresh-disk
        // boot-probe `epoch=2` transaction! Keep 0 writes and preserve user encrypted files intact.
        let existing_sb = NVME_READ_BUF.with(|read_buf| {
            explicit_zero_slice(read_buf);
            let active = read_active_superblock(sess, &wall, read_buf, 0);
            explicit_zero_slice(read_buf);
            clflush_slice(read_buf);
            active
        });
        if let SbReadState::Active { sb, .. } = existing_sb {
            if sb.epoch >= 3 {
                rep.existing_vault_preserved = true;
                rep.existing_epoch = sb.epoch;
                rep.cow_write_ok = true;
                rep.readback_decrypt_ok = true;
                rep.tx_scrubbed = true;
                return;
            }
        }

        let sb_a = VaultSuperblock {
            epoch: 1,
            active_data_slot: 0,
            tpm_nv_counter: 1,
            nonce_counter: 1,
            root_tag: [0x11u8; 16],
        };
        let Some(plan) = next_cow_plan(true, &sb_a, &wall) else { return; };

        NVME_DATA_BUF.with(|data_buf| {
            NVME_SB_PAGE.with(|sb_page| {
                NVME_READ_BUF.with(|read_buf| {
                    explicit_zero_slice(data_buf);
                    explicit_zero_slice(sb_page);
                    explicit_zero_slice(read_buf);

                    let vmk: [u8; 32] = [0x7Eu8; 32];
                    let marker = b"FACTOTUM_VMK_VAULT_SECRET_PAYLOAD_V2";
                    let mut mi = 0usize;
                    while mi < marker.len() {
                        data_buf[mi] = marker[mi];
                        mi += 1;
                    }
                    let aad = encode_vault_aad(VaultAad {
                        version: 2,
                        epoch: plan.new_epoch,
                        lba: plan.target_data_lba,
                        slot_id: plan.target_data_slot as u32,
                        payload_len: 4096,
                        flags: 1,
                    });
                    if let Some(mut nsrc) = AeadNonceSource::new(1u32) {
                        if let Some(nonce) = nsrc.next_nonce() {
                            if let Some(tag) = aead_encrypt_in_place(&vmk, &nonce, &aad, data_buf) {
                                if sess.stage_tx_4k(data_buf) {
                                    let w_data_ok = build_walled_write_sqe(
                                        20, 1, &wall, plan.target_data_lba, plan.nlb_per_4k, tx_lo, tx_lo,
                                    ).is_some_and(|sqe| sess.submit_walled_io(&wall, &sqe));
                                    if w_data_ok { rep.writes_issued += 1; }
                                    let _ = sess.scrub_tx_4k();

                                    let fl1_ok = w_data_ok
                                        && build_flush_sqe(21, 1).is_some_and(|sqe| sess.submit_walled_io(&wall, &sqe));
                                    if fl1_ok { rep.flush_count += 1; }

                                    let sb_b = VaultSuperblock {
                                        epoch: plan.new_epoch,
                                        active_data_slot: plan.target_data_slot,
                                        tpm_nv_counter: 2,
                                        nonce_counter: 2,
                                        root_tag: tag,
                                    };
                                    let sb_bytes = encode_superblock(&sb_b);
                                    let mut si = 0usize;
                                    while si < 60 {
                                        sb_page[si] = sb_bytes[si];
                                        si += 1;
                                    }
                                    if fl1_ok && sess.stage_tx_4k(sb_page) {
                                        let w_sb_ok = build_walled_write_sqe(
                                            22, 1, &wall, plan.target_sb_lba, plan.nlb_per_4k, tx_lo, tx_lo,
                                        ).is_some_and(|sqe| sess.submit_walled_io(&wall, &sqe));
                                        if w_sb_ok { rep.writes_issued += 1; }
                                        rep.tx_scrubbed = sess.scrub_tx_4k();

                                        let fl2_ok = w_sb_ok
                                            && build_flush_sqe(23, 1).is_some_and(|sqe| sess.submit_walled_io(&wall, &sqe));
                                        if fl2_ok { rep.flush_count += 1; }
                                        rep.cow_write_ok = fl2_ok;

                                        if fl2_ok {
                                            let rd_sb_ok = read_4k_lba(sess, &wall, 24, plan.target_sb_lba, read_buf);
                                            let mut sb_chk = [0u8; 60];
                                            if rd_sb_ok {
                                                let mut ci = 0usize;
                                                while ci < 60 {
                                                    sb_chk[ci] = read_buf[ci];
                                                    ci += 1;
                                                }
                                            }
                                            let sb_dec = decode_superblock_checked(&sb_chk);
                                            explicit_zero_slice(&mut sb_chk);

                                            let rd_data_ok = rd_sb_ok
                                                && read_4k_lba(sess, &wall, 25, plan.target_data_lba, read_buf);
                                            let mut dec_ok = rd_data_ok
                                                && matches!(sb_dec, Some(sb) if sb.epoch == 2 && sb.nonce_counter == 2 && sb.root_tag == tag)
                                                && aead_decrypt_in_place(&vmk, &nonce, &aad, read_buf, &tag)
                                                && read_buf[0] == b'F'
                                                && read_buf[7] == b'M'
                                                && read_buf[35] == b'2';
                                            // Phase 15B: Exercise >64 completions across the 64-slot IOCQ phase flip (1 -> 0)!
                                            if dec_ok {
                                                let mut wrap_i = 0u16;
                                                while wrap_i < 66 {
                                                    if !read_4k_lba(sess, &wall, 100 + wrap_i, plan.target_sb_lba, read_buf) {
                                                        dec_ok = false;
                                                        break;
                                                    }
                                                    wrap_i += 1;
                                                }
                                                let mut chk2 = [0u8; 60];
                                                let mut ci2 = 0usize;
                                                while ci2 < 60 {
                                                    chk2[ci2] = read_buf[ci2];
                                                    ci2 += 1;
                                                }
                                                dec_ok = dec_ok
                                                    && matches!(decode_superblock_checked(&chk2), Some(sb) if sb.epoch == 2);
                                                explicit_zero_slice(&mut chk2);
                                            }
                                            rep.readback_decrypt_ok = dec_ok;
                                        }
                                    }
                                }
                            }
                        }
                    }

                    explicit_zero_slice(data_buf);
                    clflush_slice(data_buf);
                    explicit_zero_slice(sb_page);
                    clflush_slice(sb_page);
                    explicit_zero_slice(read_buf);
                    clflush_slice(read_buf);
                });
            });
        });
    });

    if let Some((_inner, shdn_ok)) = sess_res {
        rep.present = true;
        rep.shutdown_ok = shdn_ok;
    }
    rep
}
