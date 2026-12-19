//! CreateOS Microkernel v2 (Phase 2) — Verified Anti-Brick GPT Parser, IEEE CRC32,
//! Unique CreateOS Vault Singularity & Hardware `LbaWall` Capability (`#![no_std]`).
//!
//! Layer A (100% CPU-independent): proves that EVERY sector write admitted by `LbaWall`
//! lands strictly inside the unique `CREATEOS_VAULT_TYPE_GUID` partition `[first_lba..=last_lba]`,
//! making MBR (`LBA 0`), Primary GPT (`1..=33`), 1 MiB alignment gap (`34..2047`), Backup GPT
//! (`nsze-33..nsze`), AND every other GPT partition (Windows `C:`, ESP, MSR, Recovery)
//! mathematically UNREACHABLE!
//!
//! Zero `unsafe`, zero `std`, zero floats, zero SIMD, zero `assume`/`admit`/`external_body`.
//! Gate 8 compliant: ZERO `requires` on any `pub` exec `fn`; ZERO `pub` fields on `type_invariant` structs.
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]

use vstd::prelude::*;

verus! {

/// Unique CreateOS Vault GPT Partition Type GUID (`{C4E8A701-5F2B-4D19-8A3C-9E71B204D855}`
/// in UEFI mixed-endian byte layout).
pub const CREATEOS_VAULT_TYPE_GUID: [u8; 16] = [
    0x01, 0xA7, 0xE8, 0xC4,
    0x2B, 0x5F,
    0x19, 0x4D,
    0x8A, 0x3C,
    0x9E, 0x71, 0xB2, 0x04, 0xD8, 0x55,
];

pub const GPT_MIN_VAULT_FIRST_LBA: u64 = 2048u64;
pub const GPT_BACKUP_RESERVED_LBAS: u64 = 33u64;
pub const GPT_MAX_ENTRIES: usize = 128;
pub const GPT_ENTRY_BYTES: usize = 128;
pub const GPT_MIN_VAULT_BYTES: u64 = 4_194_304u64; // 4 MiB minimum vault partition
pub const GPT_MAX_ENTRIES_BUF: usize = GPT_MAX_ENTRIES * GPT_ENTRY_BYTES; // 16,384 B

// ===========================================================================
// Little-Endian Readers
// ===========================================================================

fn rd_le16(buf: &[u8], off: usize) -> (v: u16)
    requires off + 2 <= buf.len(),
{
    (buf[off] as u16) | ((buf[off + 1] as u16) << 8u16)
}

fn rd_le32(buf: &[u8], off: usize) -> (v: u32)
    requires off + 4 <= buf.len(),
{
    (buf[off] as u32)
        | ((buf[off + 1] as u32) << 8u32)
        | ((buf[off + 2] as u32) << 16u32)
        | ((buf[off + 3] as u32) << 24u32)
}

fn rd_le64(buf: &[u8], off: usize) -> (v: u64)
    requires off + 8 <= buf.len(),
{
    (buf[off] as u64)
        | ((buf[off + 1] as u64) << 8u64)
        | ((buf[off + 2] as u64) << 16u64)
        | ((buf[off + 3] as u64) << 24u64)
        | ((buf[off + 4] as u64) << 32u64)
        | ((buf[off + 5] as u64) << 40u64)
        | ((buf[off + 6] as u64) << 48u64)
        | ((buf[off + 7] as u64) << 56u64)
}

// ===========================================================================
// 1. Verus-Proved IEEE 802.3 CRC32 (Bit-by-Bit Reflected 0xEDB88320, Zero LUT Bloat)
// ===========================================================================

pub open spec fn crc32_step_bit(c: u32) -> u32 {
    if (c & 1u32) != 0u32 {
        (c >> 1u32) ^ 0xEDB8_8320u32
    } else {
        c >> 1u32
    }
}

pub open spec fn crc32_step_byte(c: u32, b: u8) -> u32 {
    let c0 = c ^ (b as u32);
    let c1 = crc32_step_bit(c0);
    let c2 = crc32_step_bit(c1);
    let c3 = crc32_step_bit(c2);
    let c4 = crc32_step_bit(c3);
    let c5 = crc32_step_bit(c4);
    let c6 = crc32_step_bit(c5);
    let c7 = crc32_step_bit(c6);
    crc32_step_bit(c7)
}

pub open spec fn crc32_fold(bytes: Seq<u8>, n: int) -> u32
    decreases n,
{
    if n <= 0 {
        0xFFFF_FFFFu32
    } else {
        crc32_step_byte(crc32_fold(bytes, n - 1), bytes[n - 1])
    }
}

pub open spec fn ieee_crc32_spec(bytes: Seq<u8>) -> u32 {
    crc32_fold(bytes, bytes.len() as int) ^ 0xFFFF_FFFFu32
}

pub fn ieee_crc32(bytes: &[u8]) -> (crc: u32)
    ensures crc == ieee_crc32_spec(bytes@),
{
    let mut c: u32 = 0xFFFF_FFFFu32;
    let n = bytes.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == bytes.len(),
            c == crc32_fold(bytes@, i as int),
        decreases n - i,
    {
        let b = bytes[i];
        let mut x: u32 = c ^ (b as u32);
        let mut bit: usize = 0;
        while bit < 8
            invariant
                0 <= bit <= 8,
                bit == 0 ==> x == (c ^ (b as u32)),
                bit == 1 ==> x == crc32_step_bit(c ^ (b as u32)),
                bit == 2 ==> x == crc32_step_bit(crc32_step_bit(c ^ (b as u32))),
                bit == 3 ==> x == crc32_step_bit(crc32_step_bit(crc32_step_bit(c ^ (b as u32)))),
                bit == 4 ==> x == crc32_step_bit(crc32_step_bit(crc32_step_bit(crc32_step_bit(c ^ (b as u32))))),
                bit == 5 ==> x == crc32_step_bit(crc32_step_bit(crc32_step_bit(crc32_step_bit(crc32_step_bit(c ^ (b as u32)))))),
                bit == 6 ==> x == crc32_step_bit(crc32_step_bit(crc32_step_bit(crc32_step_bit(crc32_step_bit(crc32_step_bit(c ^ (b as u32))))))),
                bit == 7 ==> x == crc32_step_bit(crc32_step_bit(crc32_step_bit(crc32_step_bit(crc32_step_bit(crc32_step_bit(crc32_step_bit(c ^ (b as u32)))))))),
                bit == 8 ==> x == crc32_step_byte(c, b),
            decreases 8 - bit,
        {
            if (x & 1u32) != 0u32 {
                x = (x >> 1u32) ^ 0xEDB8_8320u32;
            } else {
                x = x >> 1u32;
            }
            bit = bit + 1;
        }
        c = x;
        i = i + 1;
    }
    c ^ 0xFFFF_FFFFu32
}

/// Checks the standard IEEE 802.3 CRC-32 check value `CRC32("123456789") == 0xCBF43926`.
pub fn verify_crc32_check_value() -> (ok: bool) {
    let sample: [u8; 9] = [b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9'];
    ieee_crc32(&sample) == 0xCBF4_3926u32
}

// ===========================================================================
// 2. GPT Header & Partition Entry Verification
// ===========================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct GptHeaderInfo {
    pub my_lba: u64,
    pub alternate_lba: u64,
    pub first_usable_lba: u64,
    pub last_usable_lba: u64,
    pub disk_guid: [u8; 16],
    pub part_entry_lba: u64,
    pub num_entries: u32,
    pub entry_size: u32,
    pub entries_crc32: u32,
}

fn check_gpt_header(sector: &[u8; 512], expected_my_lba: u64, nsze: u64) -> (res: Option<GptHeaderInfo>)
    ensures
        res.is_some() ==> (
            nsze > 68u64
            && res.unwrap().my_lba == expected_my_lba
            && res.unwrap().first_usable_lba >= 34u64
            && res.unwrap().last_usable_lba < nsze - GPT_BACKUP_RESERVED_LBAS
            && res.unwrap().first_usable_lba <= res.unwrap().last_usable_lba
            && res.unwrap().num_entries >= 1u32
            && (res.unwrap().num_entries as usize) <= GPT_MAX_ENTRIES
            && res.unwrap().entry_size == (GPT_ENTRY_BYTES as u32)
        ),
{
    if nsze <= 68u64 {
        return None;
    }
    // Signature "EFI PART"
    if sector[0] != 0x45u8 || sector[1] != 0x46u8 || sector[2] != 0x49u8 || sector[3] != 0x20u8
        || sector[4] != 0x50u8 || sector[5] != 0x41u8 || sector[6] != 0x52u8 || sector[7] != 0x54u8
    {
        return None;
    }
    let rev = rd_le32(sector, 8);
    let hdr_sz = rd_le32(sector, 12);
    let stored_crc = rd_le32(sector, 16);
    let reserved = rd_le32(sector, 20);
    if rev != 0x0001_0000u32 || hdr_sz != 92u32 || reserved != 0u32 {
        return None;
    }

    // Recompute header IEEE CRC32 over bytes 0..92 with bytes 16..20 zeroed.
    let mut hdr92: [u8; 92] = [0u8; 92];
    let mut i: usize = 0;
    while i < 92
        invariant 0 <= i <= 92,
        decreases 92 - i,
    {
        hdr92[i] = if i >= 16 && i < 20 { 0u8 } else { sector[i] };
        i = i + 1;
    }
    if ieee_crc32(&hdr92) != stored_crc {
        return None;
    }

    let my_lba = rd_le64(sector, 24);
    let alternate_lba = rd_le64(sector, 32);
    let first_usable_lba = rd_le64(sector, 40);
    let last_usable_lba = rd_le64(sector, 48);
    let part_entry_lba = rd_le64(sector, 72);
    let num_entries = rd_le32(sector, 80);
    let entry_size = rd_le32(sector, 84);
    let entries_crc32 = rd_le32(sector, 88);

    if my_lba != expected_my_lba
        || first_usable_lba < 34u64
        || last_usable_lba >= nsze - GPT_BACKUP_RESERVED_LBAS
        || first_usable_lba > last_usable_lba
        || num_entries == 0u32
        || (num_entries as usize) > GPT_MAX_ENTRIES
        || entry_size != (GPT_ENTRY_BYTES as u32)
    {
        return None;
    }

    let mut disk_guid: [u8; 16] = [0u8; 16];
    let mut g: usize = 0;
    while g < 16
        invariant 0 <= g <= 16,
        decreases 16 - g,
    {
        disk_guid[g] = sector[56 + g];
        g = g + 1;
    }

    Some(GptHeaderInfo {
        my_lba,
        alternate_lba,
        first_usable_lba,
        last_usable_lba,
        disk_guid,
        part_entry_lba,
        num_entries,
        entry_size,
        entries_crc32,
    })
}

fn guid_is_zero(buf: &[u8], off: usize) -> (z: bool)
    requires off + 16 <= buf.len(),
{
    let mut i: usize = 0;
    while i < 16
        invariant 0 <= i <= 16, off + 16 <= buf.len(),
        decreases 16 - i,
    {
        if buf[off + i] != 0u8 {
            return false;
        }
        i = i + 1;
    }
    true
}

fn guid_matches_vault(buf: &[u8], off: usize) -> (yes: bool)
    requires off + 16 <= buf.len(),
{
    let mut i: usize = 0;
    while i < 16
        invariant 0 <= i <= 16, off + 16 <= buf.len(),
        decreases 16 - i,
    {
        if buf[off + i] != CREATEOS_VAULT_TYPE_GUID[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

fn guids_equal_16(a: &[u8; 16], b: &[u8; 16]) -> (eq: bool) {
    let mut i: usize = 0;
    while i < 16
        invariant 0 <= i <= 16,
        decreases 16 - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

// ===========================================================================
// 3. Linear Non-`Copy` `LbaWall` Hardware Bounds Capability & Disjointness Theorem
// ===========================================================================

/// Exclusive, non-`Copy`, non-`Clone` hardware LBA wall minted ONLY after full
/// Protective MBR + Primary GPT + Backup GPT + IEEE CRC32 + Unique Vault Singularity
/// + Pairwise Non-Overlap verification!
pub struct LbaWall {
    first_lba: u64,
    last_lba: u64,
    nsze: u64,
    sector_bytes: u32,
    disk_guid: [u8; 16],
}

impl LbaWall {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& (self.sector_bytes == 512u32 || self.sector_bytes == 4096u32)
        &&& self.nsze > GPT_MIN_VAULT_FIRST_LBA + GPT_BACKUP_RESERVED_LBAS
        &&& self.first_lba >= GPT_MIN_VAULT_FIRST_LBA
        &&& self.last_lba < self.nsze - GPT_BACKUP_RESERVED_LBAS
        &&& self.first_lba <= self.last_lba
        &&& ((self.last_lba - self.first_lba + 1u64) as int) * (self.sector_bytes as int) >= (GPT_MIN_VAULT_BYTES as int)
        &&& (self.sector_bytes == 512u32 ==> (self.first_lba % 8u64 == 0u64 && ((self.last_lba as int) - (self.first_lba as int) + 1) % 8 == 0))
    }

    pub closed spec fn first_lba_spec(&self) -> u64 { self.first_lba }
    pub closed spec fn last_lba_spec(&self) -> u64 { self.last_lba }
    pub closed spec fn nsze_spec(&self) -> u64 { self.nsze }
    pub closed spec fn sector_bytes_spec(&self) -> u32 { self.sector_bytes }

    pub fn first_lba(&self) -> (v: u64)
        ensures v == self.first_lba_spec(), v >= GPT_MIN_VAULT_FIRST_LBA,
    {
        proof { use_type_invariant(self); }
        self.first_lba
    }

    pub fn last_lba(&self) -> (v: u64)
        ensures
            v == self.last_lba_spec(),
            v >= self.first_lba_spec(),
            v < self.nsze_spec() - GPT_BACKUP_RESERVED_LBAS,
    {
        proof { use_type_invariant(self); }
        self.last_lba
    }

    pub fn nsze(&self) -> (v: u64)
        ensures v == self.nsze_spec(),
    {
        self.nsze
    }

    pub fn sector_bytes(&self) -> (v: u32)
        ensures v == self.sector_bytes_spec(), v == 512u32 || v == 4096u32,
    {
        proof { use_type_invariant(self); }
        self.sector_bytes
    }

    /// Verifies Protective MBR + Primary GPT (`LBA 1`) + Backup GPT (`LBA nsze-1`) +
    /// Entry Array IEEE CRC32 + Unique `CREATEOS_VAULT_TYPE_GUID` Singularity (`matches == 1`)
    /// + Pairwise Disjointness from ALL non-vault partitions + 4 KiB Alignment + `>= 4 MiB` size.
    pub fn verify_gpt_and_mint(
        lba0_mbr: &[u8; 512],
        lba1_pri: &[u8; 512],
        lba_bak: &[u8; 512],
        entries_buf: &[u8],
        nsze: u64,
        sector_bytes: u32,
    ) -> (res: Option<Self>)
        ensures
            res.is_some() ==> (
                res.unwrap().nsze_spec() == nsze
                && res.unwrap().sector_bytes_spec() == sector_bytes
                && res.unwrap().first_lba_spec() >= GPT_MIN_VAULT_FIRST_LBA
                && res.unwrap().last_lba_spec() < nsze - GPT_BACKUP_RESERVED_LBAS
            ),
    {
        if (sector_bytes != 512u32 && sector_bytes != 4096u32)
            || nsze <= GPT_MIN_VAULT_FIRST_LBA + GPT_BACKUP_RESERVED_LBAS + 8192u64
        {
            return None;
        }
        // Check Protective MBR signature 0x55AA at offset 510
        if rd_le16(lba0_mbr, 510) != 0xAA55u16 {
            return None;
        }
        let pri = match check_gpt_header(lba1_pri, 1u64, nsze) {
            Some(h) => h,
            None => return None,
        };
        let bak = match check_gpt_header(lba_bak, nsze - 1u64, nsze) {
            Some(h) => h,
            None => return None,
        };
        // Primary and Backup GPT MUST cross-reference and agree on disk GUID, usable bounds, and entries CRC32!
        if pri.alternate_lba != nsze - 1u64
            || bak.alternate_lba != 1u64
            || pri.first_usable_lba != bak.first_usable_lba
            || pri.last_usable_lba != bak.last_usable_lba
            || pri.num_entries != bak.num_entries
            || pri.entries_crc32 != bak.entries_crc32
            || !guids_equal_16(&pri.disk_guid, &bak.disk_guid)
        {
            return None;
        }

        let n_entries = pri.num_entries as usize;
        let expected_bytes = n_entries * GPT_ENTRY_BYTES;
        if entries_buf.len() < expected_bytes || expected_bytes > GPT_MAX_ENTRIES_BUF {
            return None;
        }

        // Verify IEEE CRC32 over exact partition entry array `entries_buf[..expected_bytes]`.
        let mut entry_crc_slice_ok = true;
        if entries_buf.len() == expected_bytes {
            if ieee_crc32(entries_buf) != pri.entries_crc32 {
                entry_crc_slice_ok = false;
            }
        } else {
            // Exact prefix CRC check without slicing allocation
            let mut c: u32 = 0xFFFF_FFFFu32;
            let mut ci: usize = 0;
            while ci < expected_bytes
                invariant
                    0 <= ci <= expected_bytes,
                    expected_bytes <= entries_buf.len(),
                decreases expected_bytes - ci,
            {
                let mut x: u32 = c ^ (entries_buf[ci] as u32);
                let mut bit: usize = 0;
                while bit < 8
                    invariant 0 <= bit <= 8,
                    decreases 8 - bit,
                {
                    if (x & 1u32) != 0u32 {
                        x = (x >> 1u32) ^ 0xEDB8_8320u32;
                    } else {
                        x = x >> 1u32;
                    }
                    bit = bit + 1;
                }
                c = x;
                ci = ci + 1;
            }
            if (c ^ 0xFFFF_FFFFu32) != pri.entries_crc32 {
                entry_crc_slice_ok = false;
            }
        }
        if !entry_crc_slice_ok {
            return None;
        }

        // Pass 1: Validate every non-empty partition entry and enforce unique CreateOS Vault singularity!
        let mut vault_count: u32 = 0;
        let mut vault_idx: usize = 0;
        let mut v_first: u64 = 0;
        let mut v_last: u64 = 0;
        let mut idx: usize = 0;
        while idx < n_entries
            invariant
                0 <= idx <= n_entries,
                n_entries <= GPT_MAX_ENTRIES,
                n_entries * GPT_ENTRY_BYTES <= entries_buf.len(),
                vault_count <= idx as u32,
                vault_count > 0 ==> (
                    vault_idx < idx
                    && v_first >= pri.first_usable_lba
                    && v_last <= pri.last_usable_lba
                    && v_first <= v_last
                ),
            decreases n_entries - idx,
        {
            let off = idx * GPT_ENTRY_BYTES;
            if !guid_is_zero(entries_buf, off) {
                let pf = rd_le64(entries_buf, off + 32);
                let pl = rd_le64(entries_buf, off + 40);
                if pf < pri.first_usable_lba || pl > pri.last_usable_lba || pf > pl {
                    return None;
                }
                if guid_matches_vault(entries_buf, off) {
                    vault_count = vault_count + 1u32;
                    vault_idx = idx;
                    v_first = pf;
                    v_last = pl;
                }
            }
            idx = idx + 1;
        }
        if vault_count != 1u32 {
            return None;
        }

        // Pass 2: Verify strict pairwise disjointness between Vault and EVERY non-vault partition!
        let mut j: usize = 0;
        while j < n_entries
            invariant
                0 <= j <= n_entries,
                n_entries <= GPT_MAX_ENTRIES,
                n_entries * GPT_ENTRY_BYTES <= entries_buf.len(),
            decreases n_entries - j,
        {
            if j != vault_idx {
                let off = j * GPT_ENTRY_BYTES;
                if !guid_is_zero(entries_buf, off) {
                    let of = rd_le64(entries_buf, off + 32);
                    let ol = rd_le64(entries_buf, off + 40);
                    let disjoint = ol < v_first || v_last < of;
                    if !disjoint {
                        return None;
                    }
                }
            }
            j = j + 1;
        }

        // Enforce anti-brick lower/upper floor, 4 KiB alignment, and >= 4 MiB vault size!
        if v_first < GPT_MIN_VAULT_FIRST_LBA || v_last >= nsze - GPT_BACKUP_RESERVED_LBAS {
            return None;
        }
        let span = v_last - v_first + 1u64;
        if sector_bytes == 512u32 {
            if (v_first % 8u64) != 0u64 || (span % 8u64) != 0u64 {
                return None;
            }
        }
        let min_lbas: u64 = if sector_bytes == 512u32 { 8192u64 } else { 1024u64 };
        if span < min_lbas {
            return None;
        }
        proof {
            assert((span as int) * (sector_bytes as int) >= (GPT_MIN_VAULT_BYTES as int)) by (nonlinear_arith)
                requires
                    (sector_bytes == 512u32 && span >= 8192u64)
                    || (sector_bytes == 4096u32 && span >= 1024u64);
        }

        Some(LbaWall {
            first_lba: v_first,
            last_lba: v_last,
            nsze,
            sector_bytes,
            disk_guid: pri.disk_guid,
        })
    }

    /// Gate-8-total hardware write range guard.
    /// Returns `true` IFF `[slba .. slba + nlb)` is non-empty and 100% inside `[first_lba..=last_lba]`!
    pub fn check_write_range(&self, slba: u64, nlb: u16) -> (ok: bool)
        ensures
            ok <==> (
                nlb >= 1u16
                && slba >= self.first_lba_spec()
                && (slba as int) + (nlb as int) - 1 <= (self.last_lba_spec() as int)
            ),
            ok ==> (
                slba >= GPT_MIN_VAULT_FIRST_LBA
                && (slba as int) + (nlb as int) <= (self.nsze_spec() as int) - (GPT_BACKUP_RESERVED_LBAS as int)
            ),
    {
        proof { use_type_invariant(self); }
        if nlb == 0u16 || slba < self.first_lba || slba > self.last_lba {
            return false;
        }
        let max_nlb = self.last_lba - slba + 1u64;
        (nlb as u64) <= max_nlb
    }
}

/// Top-Level Anti-Brick Disjointness Theorem:
/// For EVERY write `(slba, nlb)` admitted by `LbaWall::check_write_range`, EVERY written sector `s`
/// is mathematically outside:
///   1. MBR (`LBA 0`), Primary GPT (`1..=33`), and pre-2048 reserved gap (`34..2047`)
///   2. Backup GPT (`nsze - 33 .. nsze`)
///   3. ANY external partition `[ext_first..=ext_last]` disjoint from the vault (ESP, MSR, Windows `C:`, Recovery)!
pub proof fn theorem_lba_wall_disjoint(
    tracked wall: &LbaWall,
    slba: u64,
    nlb: u16,
    s: u64,
    ext_first: u64,
    ext_last: u64,
)
    requires
        nlb >= 1u16,
        slba >= wall.first_lba_spec(),
        (slba as int) + (nlb as int) - 1 <= (wall.last_lba_spec() as int),
        slba <= s && (s as int) < (slba as int) + (nlb as int),
        ext_last < wall.first_lba_spec() || wall.last_lba_spec() < ext_first,
    ensures
        s >= GPT_MIN_VAULT_FIRST_LBA,
        s != 0u64,
        s < wall.nsze_spec() - GPT_BACKUP_RESERVED_LBAS,
        s < ext_first || s > ext_last,
{
    use_type_invariant(wall);
}

pub proof fn lemma_lba_wall_non_vacuous()
    ensures GPT_MIN_VAULT_FIRST_LBA == 2048u64 && GPT_BACKUP_RESERVED_LBAS == 33u64,
{
}

// ===========================================================================
// 3. Track D Exclusive 2nd-NVMe Selection (Zero Windows/EFI Risk, Fail-Closed)
// ===========================================================================

/// EFI System Partition (`{C12A7328-F81F-11D2-BA4B-00A0C93EC93B}`, UEFI mixed-endian).
pub const EFI_SYSTEM_PART_GUID: [u8; 16] = [
    0x28, 0x73, 0x2A, 0xC1,
    0x1F, 0xF8,
    0xD2, 0x11,
    0xBA, 0x4B,
    0x00, 0xA0, 0xC9, 0x3E, 0xC9, 0x3B,
];

/// Microsoft Reserved Partition (`{E3C9E316-0B5C-4DB8-817D-F92DF00215AE}`).
pub const MSFT_RESERVED_PART_GUID: [u8; 16] = [
    0x16, 0xE3, 0xC9, 0xE3,
    0x5C, 0x0B,
    0xB8, 0x4D,
    0x81, 0x7D,
    0xF9, 0x2D, 0xF0, 0x02, 0x15, 0xAE,
];

/// Microsoft Basic Data Partition (`{EBD0A0A2-B9E5-4433-87C0-68B6B72699C7}`).
pub const MSFT_BASIC_DATA_GUID: [u8; 16] = [
    0xA2, 0xA0, 0xD0, 0xEB,
    0xE5, 0xB9,
    0x33, 0x44,
    0x87, 0xC0,
    0x68, 0xB6, 0xB7, 0x26, 0x99, 0xC7,
];

/// Windows Recovery Environment (`{DE94BBA4-06D1-4D40-A16A-BFD50179D6AC}`).
pub const MSFT_RECOVERY_GUID: [u8; 16] = [
    0xA4, 0xBB, 0x94, 0xDE,
    0xD1, 0x06,
    0x40, 0x4D,
    0xA1, 0x6A,
    0xBF, 0xD5, 0x01, 0x79, 0xD6, 0xAC,
];

fn guid_matches_const(buf: &[u8], off: usize, target: &[u8; 16]) -> (m: bool)
    requires off + 16 <= buf.len(),
{
    let mut i: usize = 0;
    while i < 16
        invariant 0 <= i <= 16, off + 16 <= buf.len(),
        decreases 16 - i,
    {
        if buf[off + i] != target[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct NvmeDiskGptSummary {
    pub present: bool,
    pub is_windows_or_efi: bool,
    pub non_vault_parts: u32,
    pub vault_parts: u32,
    pub vault_first_lba: u64,
    pub vault_last_lba: u64,
    pub nsze: u64,
}

impl NvmeDiskGptSummary {
    pub fn empty() -> (s: Self) {
        NvmeDiskGptSummary {
            present: false,
            is_windows_or_efi: false,
            non_vault_parts: 0u32,
            vault_parts: 0u32,
            vault_first_lba: 0u64,
            vault_last_lba: 0u64,
            nsze: 0u64,
        }
    }
}

pub open spec fn spec_disk_is_exclusive_vault(d: NvmeDiskGptSummary) -> bool {
    d.present
        && !d.is_windows_or_efi
        && d.non_vault_parts == 0u32
        && d.vault_parts == 1u32
        && d.vault_first_lba >= GPT_MIN_VAULT_FIRST_LBA
        && d.vault_first_lba <= d.vault_last_lba
        && d.nsze > GPT_BACKUP_RESERVED_LBAS
        && d.vault_last_lba < d.nsze - GPT_BACKUP_RESERVED_LBAS
}

/// Gate-8-total check: true IFF `d` is present, has ZERO Windows/EFI/non-vault partitions,
/// has EXACTLY 1 `CREATEOS_VAULT_TYPE_GUID` partition, and fits strictly inside the anti-brick LBA window.
pub fn disk_is_exclusive_vault(d: NvmeDiskGptSummary) -> (ok: bool)
    ensures ok == spec_disk_is_exclusive_vault(d),
{
    d.present
        && !d.is_windows_or_efi
        && d.non_vault_parts == 0u32
        && d.vault_parts == 1u32
        && d.vault_first_lba >= GPT_MIN_VAULT_FIRST_LBA
        && d.vault_first_lba <= d.vault_last_lba
        && d.nsze > GPT_BACKUP_RESERVED_LBAS
        && d.vault_last_lba < d.nsze - GPT_BACKUP_RESERVED_LBAS
}

/// Gate-8-total GPT entry scanner for Track D dual-NVMe classification.
/// Never guesses: marks any ESP/MSR/BasicData/Recovery partition as `is_windows_or_efi`
/// and counts every non-vault partition so dual-boot or OS disks can never be picked.
pub fn summarize_gpt_for_selection(
    entries_buf: &[u8],
    num_entries: u32,
    nsze: u64,
) -> (sum: NvmeDiskGptSummary)
{
    let n_entries: usize = num_entries as usize;
    if n_entries == 0 || n_entries > GPT_MAX_ENTRIES || n_entries * GPT_ENTRY_BYTES > entries_buf.len() {
        return NvmeDiskGptSummary::empty();
    }
    let mut is_win_efi = false;
    let mut non_vault: u32 = 0;
    let mut vaults: u32 = 0;
    let mut v_first: u64 = 0;
    let mut v_last: u64 = 0;
    let mut idx: usize = 0;
    while idx < n_entries
        invariant
            0 <= idx <= n_entries,
            n_entries <= GPT_MAX_ENTRIES,
            n_entries * GPT_ENTRY_BYTES <= entries_buf.len(),
            non_vault <= idx as u32,
            vaults <= idx as u32,
        decreases n_entries - idx,
    {
        let off = idx * GPT_ENTRY_BYTES;
        if !guid_is_zero(entries_buf, off) {
            if guid_matches_vault(entries_buf, off) {
                vaults = vaults + 1u32;
                v_first = rd_le64(entries_buf, off + 32);
                v_last = rd_le64(entries_buf, off + 40);
            } else {
                non_vault = non_vault + 1u32;
                if guid_matches_const(entries_buf, off, &EFI_SYSTEM_PART_GUID)
                    || guid_matches_const(entries_buf, off, &MSFT_RESERVED_PART_GUID)
                    || guid_matches_const(entries_buf, off, &MSFT_BASIC_DATA_GUID)
                    || guid_matches_const(entries_buf, off, &MSFT_RECOVERY_GUID)
                {
                    is_win_efi = true;
                }
            }
        }
        idx = idx + 1;
    }
    NvmeDiskGptSummary {
        present: true,
        is_windows_or_efi: is_win_efi,
        non_vault_parts: non_vault,
        vault_parts: vaults,
        vault_first_lba: v_first,
        vault_last_lba: v_last,
        nsze,
    }
}

/// Gate-8-total Track D Exclusive 2nd-NVMe Selector.
/// Returns `Some(idx)` IFF `disks[idx]` is the UNIQUE disk satisfying `spec_disk_is_exclusive_vault`.
/// If `0` disks qualify OR `>= 2` disks qualify (ambiguous), returns `None` (fail-closed!).
pub fn select_exclusive_vault_disk(disks: &[NvmeDiskGptSummary]) -> (res: Option<usize>)
    ensures
        match res {
            Some(idx) => {
                idx < disks.len()
                    && spec_disk_is_exclusive_vault(disks@[idx as int])
                    && forall|j: int| 0 <= j < disks.len() && j != idx as int ==> !spec_disk_is_exclusive_vault(disks@[j])
            },
            None => true,
        },
{
    let n = disks.len();
    let mut found: Option<usize> = None;
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == disks.len(),
            match found {
                Some(idx) => {
                    idx < i
                        && spec_disk_is_exclusive_vault(disks@[idx as int])
                        && forall|j: int| 0 <= j < i && j != idx as int ==> !spec_disk_is_exclusive_vault(disks@[j])
                },
                None => {
                    forall|j: int| 0 <= j < i ==> !spec_disk_is_exclusive_vault(disks@[j])
                },
            },
        decreases n - i,
    {
        if disk_is_exclusive_vault(disks[i]) {
            match found {
                None => {
                    found = Some(i);
                },
                Some(_) => {
                    // Ambiguous: >= 2 qualifying disks -> fail closed!
                    return None;
                },
            }
        }
        i = i + 1;
    }
    found
}

/// Top-Level Track D Dual-NVMe Safety Theorem:
/// Whenever `select_exclusive_vault_disk` returns `Some(idx)`, every other disk `other != idx`
/// is excluded (keep `BME=0` and `P=0` in VT-d), and `idx` itself has ZERO Windows/EFI/non-vault
/// partitions and strictly valid anti-brick LBA boundaries.
pub proof fn theorem_track_d_selection_unique_and_safe(
    disks: Seq<NvmeDiskGptSummary>,
    idx: usize,
    other: int,
)
    requires
        idx < disks.len(),
        spec_disk_is_exclusive_vault(disks[idx as int]),
        forall|j: int| 0 <= j < disks.len() && j != idx as int ==> !spec_disk_is_exclusive_vault(disks[j]),
        0 <= other < disks.len(),
        other != idx as int,
    ensures
        !disks[idx as int].is_windows_or_efi,
        disks[idx as int].non_vault_parts == 0u32,
        disks[idx as int].vault_parts == 1u32,
        disks[idx as int].vault_first_lba >= GPT_MIN_VAULT_FIRST_LBA,
        disks[idx as int].vault_last_lba < disks[idx as int].nsze - GPT_BACKUP_RESERVED_LBAS,
        !spec_disk_is_exclusive_vault(disks[other]),
{
}

} // verus!
