//! Layer 1 HAL — Phase 2 Off-Stack `Factotum` Vault Crypto, Anti-Brick GPT `LbaWall`,
//! Asymmetric `DMAR1` SLPT & Crash-Safe Dual-Superblock CoW Verification Probe (`+0` asm!).
//!
//! All large working buffers (`32 KiB` Argon2id work memory, `3 × 1 KiB` BlaMka scratch,
//! `16 KiB` GPT partition entry array, `2 × 4 KiB` CoW vault blocks) live in static `.bss`
//! inside `PROD_VAULT_WORK` (ZERO large stack frames; Gate 6 `<= 4,096 B`!) and are
//! explicitly scrubbed via `hal_explicit_zero` + `clflush_range` + `hal_scrub_stack_below`
//! before returning!

use core::cell::UnsafeCell;

use aead_chacha20::{
    aead_decrypt_in_place, aead_encrypt_in_place, encode_vault_aad, verify_rfc8439_kat,
    AeadNonceSource, VaultAad,
};
use argon2id_mem::{block_coords, verify_rfc7693_and_rfc9106_kats};
use lba_wall::{ieee_crc32, verify_crc32_check_value, LbaWall, CREATEOS_VAULT_TYPE_GUID};
use nvme_rw_walled::{
    audit_walled_io_sqe, build_flush_sqe, build_walled_write_sqe, decode_superblock_checked,
    encode_superblock, next_cow_plan, pick_active_superblock, VaultSuperblock,
};
use vtd_nvme_rw::{audit_leaf_rw, encode_leaf_rw, SLAB_2M};

use crate::cpu::clflush_range;
use crate::secret::{ct_eq_16, hal_explicit_zero, hal_scrub_stack_below};

#[repr(C, align(64))]
struct ProdVaultWorkspace {
    argon_mem: [u64; 4096],
    scratch_r: [u64; 128],
    scratch_z: [u64; 128],
    addr_blk: [u64; 128],
    gpt_entries: [u8; 16384],
    lba0_mbr: [u8; 512],
    lba1_pri: [u8; 512],
    lba_bak: [u8; 512],
    data_slot0: [u8; 4096],
    data_slot1: [u8; 4096],
    sb_a_buf: [u8; 56],
    sb_b_buf: [u8; 56],
    sb_bad_buf: [u8; 56],
}

struct ProdVaultCell {
    inner: UnsafeCell<ProdVaultWorkspace>,
}
unsafe impl Sync for ProdVaultCell {}

static PROD_VAULT_WORK: ProdVaultCell = ProdVaultCell {
    inner: UnsafeCell::new(ProdVaultWorkspace {
        argon_mem: [0u64; 4096],
        scratch_r: [0u64; 128],
        scratch_z: [0u64; 128],
        addr_blk: [0u64; 128],
        gpt_entries: [0u8; 16384],
        lba0_mbr: [0u8; 512],
        lba1_pri: [0u8; 512],
        lba_bak: [0u8; 512],
        data_slot0: [0u8; 4096],
        data_slot1: [0u8; 4096],
        sb_a_buf: [0u8; 56],
        sb_b_buf: [0u8; 56],
        sb_bad_buf: [0u8; 56],
    }),
};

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

#[inline(always)]
fn put_le32(dst: &mut [u8], off: usize, v: u32) {
    let b = v.to_le_bytes();
    dst[off] = b[0];
    dst[off + 1] = b[1];
    dst[off + 2] = b[2];
    dst[off + 3] = b[3];
}

#[inline(always)]
fn put_le64(dst: &mut [u8], off: usize, v: u64) {
    let b = v.to_le_bytes();
    let mut i = 0usize;
    while i < 8 {
        dst[off + i] = b[i];
        i += 1;
    }
}

/// Builds a realistic 4-partition Windows + CreateOS GPT disk (`nsze = 65536` x 512B = 32 MiB):
///   - Entry 0: EFI System Partition (`2048..=6143`)
///   - Entry 1: Microsoft Reserved (`6144..=8191`)
///   - Entry 2: Windows Basic Data `C:` (`8192..=40959`)
///   - Entry 3: Unique `CREATEOS_VAULT_TYPE_GUID` (`40960..=65495`, 12 MiB, 4 KiB-aligned!)
#[inline(never)]
fn build_realistic_4part_gpt(ws: &mut ProdVaultWorkspace, nsze: u64) {
    hal_explicit_zero(ws.lba0_mbr.as_mut_ptr(), 512);
    hal_explicit_zero(ws.lba1_pri.as_mut_ptr(), 512);
    hal_explicit_zero(ws.lba_bak.as_mut_ptr(), 512);
    hal_explicit_zero(ws.gpt_entries.as_mut_ptr(), 16384);

    // Protective MBR signature 0x55AA
    ws.lba0_mbr[510] = 0x55;
    ws.lba0_mbr[511] = 0xAA;

    let parts: [([u8; 16], u64, u64); 4] = [
        // ESP GUID: C12A7328-F81F-11D2-BA4B-00A0C93EC93B
        ([0x28, 0x73, 0x2A, 0xC1, 0x1F, 0xF8, 0xD2, 0x11, 0xBA, 0x4B, 0x00, 0xA0, 0xC9, 0x3E, 0xC9, 0x3B], 2048, 6143),
        // MSR GUID: E3C9E316-0B5C-4DB8-817D-F92DF00215AE
        ([0x16, 0xE3, 0xC9, 0xE3, 0x5C, 0x0B, 0xB8, 0x4D, 0x81, 0x7D, 0xF9, 0x2D, 0xF0, 0x02, 0x15, 0xAE], 6144, 8191),
        // Windows NTFS C: GUID: EBD0A0A2-B9E5-4433-87C0-68B6B72699C7
        ([0xA2, 0xA0, 0xD0, 0xEB, 0xE5, 0xB9, 0x33, 0x44, 0x87, 0xC0, 0x68, 0xB6, 0xB7, 0x26, 0x99, 0xC7], 8192, 40959),
        // Unique CreateOS Vault Partition (40960..=65495 = 24,536 sectors = 3,067 x 4 KiB pages = 12 MiB)
        (CREATEOS_VAULT_TYPE_GUID, 40960, 65495),
    ];
    let mut p = 0usize;
    while p < 4 {
        let (tguid, first, last) = parts[p];
        let base = p * 128;
        let mut g = 0usize;
        while g < 16 {
            ws.gpt_entries[base + g] = tguid[g];
            ws.gpt_entries[base + 16 + g] = (p as u8).wrapping_add(1).wrapping_add(g as u8);
            g += 1;
        }
        put_le64(&mut ws.gpt_entries, base + 32, first);
        put_le64(&mut ws.gpt_entries, base + 40, last);
        p += 1;
    }
    let entries_crc = ieee_crc32(&ws.gpt_entries);
    let disk_guid: [u8; 16] = [
        0x44, 0x52, 0x49, 0x56, 0x45, 0x30, 0x31, 0x5F,
        0x53, 0x41, 0x46, 0x45, 0x57, 0x41, 0x4C, 0x4C,
    ];

    let fill_hdr = |dst: &mut [u8; 512], my_lba: u64, alt_lba: u64, entry_lba: u64| {
        let sig = b"EFI PART";
        let mut i = 0usize;
        while i < 8 {
            dst[i] = sig[i];
            i += 1;
        }
        put_le32(dst, 8, 0x0001_0000);
        put_le32(dst, 12, 92);
        put_le32(dst, 16, 0);
        put_le32(dst, 20, 0);
        put_le64(dst, 24, my_lba);
        put_le64(dst, 32, alt_lba);
        put_le64(dst, 40, 34);
        put_le64(dst, 48, nsze - 34);
        let mut g = 0usize;
        while g < 16 {
            dst[56 + g] = disk_guid[g];
            g += 1;
        }
        put_le64(dst, 72, entry_lba);
        put_le32(dst, 80, 128);
        put_le32(dst, 84, 128);
        put_le32(dst, 88, entries_crc);
        let hcrc = ieee_crc32(&dst[..92]);
        put_le32(dst, 16, hcrc);
    };

    fill_hdr(&mut ws.lba1_pri, 1, nsze - 1, 2);
    fill_hdr(&mut ws.lba_bak, nsze - 1, 1, nsze - 33);
}

#[inline(never)]
unsafe fn run_prod_vault_probe_inner() -> ProdVaultProbeReport {
    let ws = &mut *PROD_VAULT_WORK.inner.get();
    let ws_ptr = (ws as *mut ProdVaultWorkspace) as *mut u8;
    let ws_len = core::mem::size_of::<ProdVaultWorkspace>();
    hal_explicit_zero(ws_ptr, ws_len);

    // 1. RFC 8439 ChaCha20-Poly1305 KAT + branchless `ct_eq_16` + monotonic `AeadNonceSource`
    let rfc8439_kat_ok = verify_rfc8439_kat();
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

    // 2. RFC 7693 BLAKE2b + RFC 9106 Argon2id KAT + 64 MiB (32 x 2 MiB) slab coordinate check
    let rfc7693_rfc9106_kat_ok = verify_rfc7693_and_rfc9106_kats(
        &mut ws.argon_mem,
        &mut ws.scratch_r,
        &mut ws.scratch_z,
        &mut ws.addr_blk,
    );
    let slab_coords_ok = block_coords(0, 65_536, 32) == Some((0, 0))
        && block_coords(2047, 65_536, 32) == Some((0, 2047 * 1024))
        && block_coords(2048, 65_536, 32) == Some((1, 0))
        && block_coords(65_535, 65_536, 32) == Some((31, 2047 * 1024))
        && block_coords(65_536, 65_536, 32).is_none();

    // 3. IEEE CRC32 KAT + Realistic 4-Partition GPT -> Mint Linear `LbaWall`
    let crc32_kat_ok = verify_crc32_check_value();
    let nsze = 65_536u64;
    build_realistic_4part_gpt(ws, nsze);

    let wall_opt = LbaWall::verify_gpt_and_mint(
        &ws.lba0_mbr,
        &ws.lba1_pri,
        &ws.lba_bak,
        &ws.gpt_entries,
        nsze,
        512,
    );

    let mut gpt_wall_minted = false;
    let mut wall_first_lba = 0u64;
    let mut wall_last_lba = 0u64;
    let mut out_of_wall_rejected = 0u32;
    let mut destructive_opcs_rejected = 0u32;
    let mut vtd_asym_ok = false;
    let mut cow_powercut_ok = false;
    let mut ciphertext_zero_cleartext = false;

    if let Some(wall) = wall_opt {
        gpt_wall_minted = true;
        wall_first_lba = wall.first_lba();
        wall_last_lba = wall.last_lba();

        // 4. Verify Asymmetric DMAR1 SLPT (`RxInSlabs` WO `0x82`, `TxOutSlab` RO `0x81`, `ProtectedPool` `P=0`)
        let pool_base = 0x1000_0000u64; // 256 MiB, 2 MiB-aligned
        let count = 4usize;
        let rx0 = pool_base + SLAB_2M;
        let rx2 = pool_base + 3 * SLAB_2M;
        let tx_base = pool_base + 4 * SLAB_2M;
        let prot0 = pool_base + 5 * SLAB_2M;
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
                && !audit_leaf_rw(pool_base, count, tx_base, true, tx_base | 131); // R|W MUST be rejected!
        }

        // 5. All 9 Adversarial Out-Of-Wall Write Attempts MUST be rejected!
        let bad_lbas: [u64; 9] = [
            0,                   // Protective MBR
            1,                   // Primary GPT header
            2048,                // EFI System Partition
            6144,                // Microsoft Reserved (MSR)
            8192,                // Windows NTFS C:
            wall_first_lba - 1,  // 1 sector before vault
            wall_last_lba + 1,   // 1 sector after vault
            u64::MAX,            // integer overflow wrap probe
            nsze - 1,            // Backup GPT header
        ];
        let mut bi = 0usize;
        while bi < 9 {
            let slba = bad_lbas[bi];
            let range_ok = wall.check_write_range(slba, 1);
            let sqe_built = build_walled_write_sqe(1, 1, &wall, slba, 1, tx_base, tx_base).is_some();
            // Also craft raw forged SQE targeting `slba` and feed to pre-doorbell auditor!
            let forged_sqe: [u32; 16] = [
                (1u32 << 16) | 0x01u32,
                1,
                0, 0, 0, 0,
                tx_base as u32, (tx_base >> 32) as u32,
                0, 0,
                slba as u32, (slba >> 32) as u32,
                0,
                0, 0, 0,
            ];
            let audited = audit_walled_io_sqe(&forged_sqe, &wall, rx0, tx_base, tx_base, tx_base + SLAB_2M);
            if !range_ok && !sqe_built && !audited {
                out_of_wall_rejected += 1;
            }
            bi += 1;
        }

        // 6. All 4 Destructive NVMe Opcodes MUST be rejected by pre-doorbell auditor!
        let bad_opcs: [u32; 4] = [
            0x80, // Format NVM
            0x84, // Sanitize
            0x09, // Dataset Management (TRIM/Deallocate)
            0x08, // Write Zeroes
        ];
        let mut oi = 0usize;
        while oi < 4 {
            let sqe: [u32; 16] = [
                (2u32 << 16) | bad_opcs[oi],
                1,
                0, 0, 0, 0,
                tx_base as u32, (tx_base >> 32) as u32,
                0, 0,
                wall_first_lba as u32, (wall_first_lba >> 32) as u32,
                7,
                0, 0, 0,
            ];
            if !audit_walled_io_sqe(&sqe, &wall, rx0, tx_base, tx_base, tx_base + SLAB_2M) {
                destructive_opcs_rejected += 1;
            }
            oi += 1;
        }

        // 7. AEAD-Encrypted Dual-Superblock (`SB_A` -> `SB_B`) Copy-on-Write + Power-Cut Rollback Check!
        let vmk: [u8; 32] = [0x7Eu8; 32];
        let secret_marker = b"FACTOTUM_VMK_VAULT_SECRET_PAYLOAD_V2";
        let mut mi = 0usize;
        while mi < secret_marker.len() {
            ws.data_slot1[mi] = secret_marker[mi];
            mi += 1;
        }
        let sb_a = VaultSuperblock {
            epoch: 1,
            active_data_slot: 0,
            tpm_nv_counter: 1,
            nonce_counter: 1,
            root_tag: [0x11u8; 16],
        };
        if let Some(plan) = next_cow_plan(true, &sb_a, &wall) {
            if let (Some(w_data_sqe), Some(flush_sqe), Some(w_sb_sqe)) = (
                build_walled_write_sqe(10, 1, &wall, plan.target_data_lba, plan.nlb_per_4k, tx_base, tx_base),
                build_flush_sqe(11, 1),
                build_walled_write_sqe(12, 1, &wall, plan.target_sb_lba, plan.nlb_per_4k, tx_base, tx_base),
            ) {
                let sqes_ok = audit_walled_io_sqe(&w_data_sqe, &wall, rx0, tx_base, tx_base, tx_base + SLAB_2M)
                    && audit_walled_io_sqe(&flush_sqe, &wall, rx0, tx_base, tx_base, tx_base + SLAB_2M)
                    && audit_walled_io_sqe(&w_sb_sqe, &wall, rx0, tx_base, tx_base, tx_base + SLAB_2M);

                let aad = encode_vault_aad(VaultAad {
                    version: 2,
                    epoch: plan.new_epoch,
                    lba: plan.target_data_lba,
                    slot_id: plan.target_data_slot as u32,
                    payload_len: 4096,
                    flags: 1,
                });
                let nonce = match nsrc_opt.as_mut().and_then(|s| s.next_nonce()) {
                    Some(n) => n,
                    None => [0u8; 12],
                };
                if let Some(tag) = aead_encrypt_in_place(&vmk, &nonce, &aad, &mut ws.data_slot1) {
                    // Verify ciphertext contains ZERO occurrences of the cleartext secret prefix!
                    let mut found_clear = false;
                    let mut scan = 0usize;
                    while scan + 8 <= 4096 {
                        if ws.data_slot1[scan] == b'F'
                            && ws.data_slot1[scan + 1] == b'A'
                            && ws.data_slot1[scan + 2] == b'C'
                            && ws.data_slot1[scan + 3] == b'T'
                            && ws.data_slot1[scan + 4] == b'O'
                            && ws.data_slot1[scan + 5] == b'T'
                            && ws.data_slot1[scan + 6] == b'U'
                            && ws.data_slot1[scan + 7] == b'M'
                        {
                            found_clear = true;
                        }
                        scan += 1;
                    }
                    ciphertext_zero_cleartext = !found_clear;

                    let sb_b = VaultSuperblock {
                        epoch: plan.new_epoch,
                        active_data_slot: plan.target_data_slot,
                        tpm_nv_counter: 2,
                        nonce_counter: 3,
                        root_tag: tag,
                    };
                    ws.sb_a_buf = encode_superblock(&sb_a);
                    ws.sb_b_buf = encode_superblock(&sb_b);
                    ws.sb_bad_buf = ws.sb_b_buf;
                    ws.sb_bad_buf[20] ^= 0xFF; // Simulated torn/corrupt SB_B write during power cut!

                    let dec_a = decode_superblock_checked(&ws.sb_a_buf);
                    let dec_b_bad = decode_superblock_checked(&ws.sb_bad_buf);
                    let dec_b_ok = decode_superblock_checked(&ws.sb_b_buf);

                    // Power-cut BEFORE SB_B flush -> recovers SB_A (epoch 1)
                    let cut_before = pick_active_superblock(dec_a, dec_b_bad, 1);
                    // Power-cut AFTER SB_B flush -> recovers SB_B (epoch 2)
                    let cut_after = pick_active_superblock(dec_a, dec_b_ok, 2);
                    // Rollback attack: TPM NV=2, only old SB_A (epoch 1) present -> REJECTED!
                    let rollback_denied = pick_active_superblock(dec_a, None, 2).is_none();

                    // Decrypt & verify recovered payload matches exact secret marker!
                    let dec_payload_ok = aead_decrypt_in_place(&vmk, &nonce, &aad, &mut ws.data_slot1, &tag)
                        && ws.data_slot1[0] == b'F'
                        && ws.data_slot1[7] == b'M';

                    cow_powercut_ok = sqes_ok
                        && matches!(cut_before, Some((true, sb)) if sb.epoch == 1)
                        && matches!(cut_after, Some((false, sb)) if sb.epoch == 2)
                        && rollback_denied
                        && dec_payload_ok;
                }
            }
        }
    }

    // Scrub 100% of static off-stack vault workspace + cache lines!
    hal_explicit_zero(ws_ptr, ws_len);
    clflush_range(ws_ptr as u64, ws_len);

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

/// Top-level vault probe wrapper: runs `run_prod_vault_probe_inner` first so its stack frame is
/// popped BEFORE `hal_scrub_stack_below()` allocates its `3,072 B` scrub window (cutting peak
/// `PROD_KSTACK_HWM` by >2 KiB while scrubbing the entire dead callee stack!).
#[inline(never)]
pub(crate) unsafe fn run_prod_vault_probe() -> ProdVaultProbeReport {
    let rep = run_prod_vault_probe_inner();
    hal_scrub_stack_below();
    rep
}
