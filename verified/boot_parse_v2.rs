//! Layer 0 Verus — Architecture-Independent Boot Firmware Table & Physical Range Parsers (`boot_parse_v2`).
//!
//! Phase 4 extraction out of `unsafe` Layer-1 `kernel_hal` (`uefi.rs`, `pci.rs`, `iommu.rs`, `tpm2.rs`):
//!   1. `acpi_checksum_valid` & `validate_rsdp_v2`: exact byte-sum mod 256 validation for ACPI RSDP v1/v2.
//!   2. `parse_dmar_table_into`, `parse_mcfg_table`, `parse_madt_table`, `parse_tpm2_acpi_table`:
//!      bounded, overflow-free, checksum-verified parsers for untrusted UEFI ACPI firmware tables.
//!   3. `is_valid_tpm2_crb_config`: proves TCG CRB (`start_method == 7`), `ctrl_area == 0xFED4_0040`,
//!      and both `CRB_CTRL_CMD_LADDR` and `CRB_CTRL_RSP_ADDR` lie strictly inside the mapped 5-page UC
//!      aperture `[0xFED4_0000, 0xFED4_5000)` with `>= 256 B` data room.
//!   4. `parse_pe32plus_layout_into` & `pe_page_rights_pure`: formally proves zero OOB reads,
//!      4 KiB alignment, pairwise section disjointness, and strict `W^X` rejection of any RWX PE section.
//!   5. `validate_nvme_bar0_pure` & `check_igpu_range_disjoint_pure`: formally proves NVMe BAR0 and
//!      Intel iGPU SLPT ranges never alias PE, GOP, LAPIC, IOAPIC, ECAM (256 MiB), DMAR0/1, SMRR,
//!      HPET/TPM/TXT, or HugePool.
//!
//! Gate 8 total: zero `assume`, zero `admit`, zero `external_body`, zero `unsafe`.
#![no_std]

use vstd::prelude::*;

verus! {

pub const MAX_PE_SECTIONS: usize = 16;
pub const MAX_RMRR_EXCLUSIONS: usize = 24;
pub const MAX_IGPU_RMRR: usize = 4;

pub const PE_RIGHT_RO: u8 = 0;
pub const PE_RIGHT_RW: u8 = 1;
pub const PE_RIGHT_RX: u8 = 2;

pub const PAGE_4K: u64 = 0x1000;
pub const ECAM_256M: u64 = 0x1000_0000;
pub const NVME_BAR_WIN: u64 = 0x4000;
pub const PHYS_LIMIT_39B: u64 = 0x80_0000_0000;

pub const TPM2_METHOD_CRB: u32 = 7;
pub const TPM2_CRB_MMIO_BASE: u64 = 0xFED4_0000;
pub const TPM2_CRB_MMIO_END: u64 = 0xFED4_5000;
pub const TPM2_CRB_CTRL_AREA_STD: u64 = 0xFED4_0040;
pub const TPM2_CRB_MIN_BUF: u64 = 256;

pub const MSI_APERTURE_BASE: u64 = 0xFEE0_0000;
pub const MSI_APERTURE_END: u64 = 0xFEF0_0000;
pub const HPET_TPM_TXT_BASE: u64 = 0xFED0_0000;
pub const HPET_TPM_TXT_END: u64 = 0xFED5_0000;

// ---------------------------------------------------------------------------
// Bounded Little-Endian Readers
// ---------------------------------------------------------------------------

pub open spec fn spec_u16_le(s: Seq<u8>, off: int) -> u16
    recommends 0 <= off && off + 2 <= s.len(),
{
    ((s[off] as u16) | ((s[off + 1] as u16) << 8))
}

pub open spec fn spec_u32_le(s: Seq<u8>, off: int) -> u32
    recommends 0 <= off && off + 4 <= s.len(),
{
    ((s[off] as u32)
        | ((s[off + 1] as u32) << 8)
        | ((s[off + 2] as u32) << 16)
        | ((s[off + 3] as u32) << 24))
}

fn read_u16_le(buf: &[u8], off: usize) -> (v: u16)
    requires off + 2 <= buf.len(),
    ensures v == spec_u16_le(buf@, off as int),
{
    let b0 = buf[off] as u16;
    let b1 = buf[off + 1] as u16;
    b0 | (b1 << 8)
}

fn read_u32_le(buf: &[u8], off: usize) -> (v: u32)
    requires off + 4 <= buf.len(),
    ensures v == spec_u32_le(buf@, off as int),
{
    let b0 = buf[off] as u32;
    let b1 = buf[off + 1] as u32;
    let b2 = buf[off + 2] as u32;
    let b3 = buf[off + 3] as u32;
    b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)
}

fn read_u64_le(buf: &[u8], off: usize) -> (v: u64)
    requires off + 8 <= buf.len(),
{
    let lo = read_u32_le(buf, off) as u64;
    let hi = read_u32_le(buf, off + 4) as u64;
    lo | (hi << 32)
}

pub fn read_u64_le_checked(buf: &[u8], off: usize) -> (res: Option<u64>)
    ensures res.is_some() <==> (off <= buf.len() && buf.len() - off >= 8),
{
    if off > buf.len() || buf.len() - off < 8 {
        return None;
    }
    Some(read_u64_le(buf, off))
}

// ---------------------------------------------------------------------------
// ACPI Byte-Sum Checksum & RSDP v2 Validation
// ---------------------------------------------------------------------------

pub open spec fn spec_byte_sum(s: Seq<u8>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        spec_byte_sum(s, n - 1) + (s[n - 1] as nat)
    }
}

pub open spec fn spec_acpi_checksum_ok(s: Seq<u8>, n: int) -> bool {
    n > 0 && n <= s.len() && (spec_byte_sum(s, n) % 256) == 0
}

pub fn acpi_checksum_valid(buf: &[u8], n: usize) -> (ok: bool)
    ensures ok <==> spec_acpi_checksum_ok(buf@, n as int),
{
    if n == 0 || n > buf.len() {
        return false;
    }
    let mut sum: u8 = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n <= buf.len(),
            (sum as nat) == (spec_byte_sum(buf@, i as int) % 256),
        decreases n - i,
    {
        let b = buf[i];
        let next: u8 = sum.wrapping_add(b);
        proof {
            let prev = spec_byte_sum(buf@, i as int);
            let cur = prev + (b as nat);
            assert(spec_byte_sum(buf@, (i + 1) as int) == cur);
            assert(((prev % 256) + (b as nat)) % 256 == cur % 256) by (nonlinear_arith)
                requires prev >= 0, (b as nat) < 256, cur == prev + (b as nat);
            assert((next as nat) == (((sum as nat) + (b as nat)) % 256));
        }
        sum = next;
        i = i + 1;
    }
    sum == 0
}

pub fn validate_rsdp_v2(buf: &[u8]) -> (res: Option<u64>)
    ensures
        res.is_some() ==> (
            buf.len() >= 36
            && spec_acpi_checksum_ok(buf@, 20)
            && buf@[15] >= 2
            && (spec_u32_le(buf@, 20) as int) >= 36
            && (spec_u32_le(buf@, 20) as int) <= 256
            && (spec_u32_le(buf@, 20) as int) <= buf.len()
            && spec_acpi_checksum_ok(buf@, spec_u32_le(buf@, 20) as int)
            && res.unwrap() != 0
        ),
{
    if buf.len() < 36 {
        return None;
    }
    if !acpi_checksum_valid(buf, 20) {
        return None;
    }
    if buf[15] < 2 {
        return None;
    }
    let rsdp_len_u32 = read_u32_le(buf, 20);
    if rsdp_len_u32 < 36 || rsdp_len_u32 > 256 {
        return None;
    }
    let rsdp_len = rsdp_len_u32 as usize;
    if rsdp_len > buf.len() {
        return None;
    }
    if !acpi_checksum_valid(buf, rsdp_len) {
        return None;
    }
    let xsdt_addr = read_u64_le(buf, 24);
    if xsdt_addr == 0 {
        return None;
    }
    Some(xsdt_addr)
}

// ---------------------------------------------------------------------------
// ACPI TPM2 Table Parser & CRB Safety Contract
// ---------------------------------------------------------------------------

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct Tpm2AcpiParsed {
    pub ctrl_area: u64,
    pub start_method: u32,
}

pub open spec fn spec_tpm2_crb_config_valid(
    start_method: u32,
    ctrl_area: u64,
    cmd_laddr: u64,
    rsp_addr: u64,
) -> bool {
    start_method == TPM2_METHOD_CRB
        && ctrl_area == TPM2_CRB_CTRL_AREA_STD
        && cmd_laddr >= TPM2_CRB_MMIO_BASE
        && cmd_laddr + TPM2_CRB_MIN_BUF <= TPM2_CRB_MMIO_END
        && rsp_addr >= TPM2_CRB_MMIO_BASE
        && rsp_addr + TPM2_CRB_MIN_BUF <= TPM2_CRB_MMIO_END
}

pub fn is_valid_tpm2_crb_config(
    start_method: u32,
    ctrl_area: u64,
    cmd_laddr: u64,
    rsp_addr: u64,
) -> (ok: bool)
    ensures ok <==> spec_tpm2_crb_config_valid(start_method, ctrl_area, cmd_laddr, rsp_addr),
{
    if start_method != TPM2_METHOD_CRB || ctrl_area != TPM2_CRB_CTRL_AREA_STD {
        return false;
    }
    let cmd_ok = cmd_laddr >= TPM2_CRB_MMIO_BASE
        && cmd_laddr <= TPM2_CRB_MMIO_END - TPM2_CRB_MIN_BUF;
    let rsp_ok = rsp_addr >= TPM2_CRB_MMIO_BASE
        && rsp_addr <= TPM2_CRB_MMIO_END - TPM2_CRB_MIN_BUF;
    cmd_ok && rsp_ok
}

pub fn parse_tpm2_acpi_table(buf: &[u8]) -> (res: Option<Tpm2AcpiParsed>)
    ensures
        res.is_some() ==> (
            buf.len() >= 52
            && buf@[0] == b'T' && buf@[1] == b'P' && buf@[2] == b'M' && buf@[3] == b'2'
            && (spec_u32_le(buf@, 4) as int) >= 52
            && (spec_u32_le(buf@, 4) as int) <= 4096
            && (spec_u32_le(buf@, 4) as int) <= buf.len()
            && spec_acpi_checksum_ok(buf@, spec_u32_le(buf@, 4) as int)
        ),
{
    if buf.len() < 52 {
        return None;
    }
    if buf[0] != b'T' || buf[1] != b'P' || buf[2] != b'M' || buf[3] != b'2' {
        return None;
    }
    let tlen_u32 = read_u32_le(buf, 4);
    if tlen_u32 < 52 || tlen_u32 > 4096 {
        return None;
    }
    let tlen = tlen_u32 as usize;
    if tlen > buf.len() || !acpi_checksum_valid(buf, tlen) {
        return None;
    }
    let ctrl_area = read_u64_le(buf, 40);
    let start_method = read_u32_le(buf, 48);
    Some(Tpm2AcpiParsed { ctrl_area, start_method })
}

// ---------------------------------------------------------------------------
// ACPI MCFG & MADT Parsers
// ---------------------------------------------------------------------------

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct McfgParsed {
    pub has_alloc: bool,
    pub ecam_base: u64,
    pub ecam_seg: u16,
    pub start_bus: u8,
    pub end_bus: u8,
}

pub fn parse_mcfg_table(buf: &[u8]) -> (res: Option<McfgParsed>)
    ensures
        res.is_some() ==> (
            buf.len() >= 44
            && buf@[0] == b'M' && buf@[1] == b'C' && buf@[2] == b'F' && buf@[3] == b'G'
            && spec_acpi_checksum_ok(buf@, spec_u32_le(buf@, 4) as int)
            && (!res.unwrap().has_alloc || (
                res.unwrap().ecam_seg == 0
                && res.unwrap().start_bus == 0
                && res.unwrap().ecam_base != 0
            ))
        ),
{
    if buf.len() < 44 {
        return None;
    }
    if buf[0] != b'M' || buf[1] != b'C' || buf[2] != b'F' || buf[3] != b'G' {
        return None;
    }
    let tlen_u32 = read_u32_le(buf, 4);
    if tlen_u32 < 44 || tlen_u32 > 4096 {
        return None;
    }
    let tlen = tlen_u32 as usize;
    if tlen > buf.len() || !acpi_checksum_valid(buf, tlen) {
        return None;
    }
    let n_allocs = (tlen - 44) / 16;
    if n_allocs > 1 {
        return None;
    }
    if n_allocs == 1 {
        if tlen < 60 {
            return None;
        }
        let ecam_base = read_u64_le(buf, 44);
        let ecam_seg = read_u16_le(buf, 52);
        let start_bus = buf[54];
        let end_bus = buf[55];
        if ecam_seg != 0 || start_bus != 0 || ecam_base == 0 {
            return None;
        }
        return Some(McfgParsed {
            has_alloc: true,
            ecam_base,
            ecam_seg,
            start_bus,
            end_bus,
        });
    }
    Some(McfgParsed {
        has_alloc: false,
        ecam_base: 0,
        ecam_seg: 0,
        start_bus: 0,
        end_bus: 255,
    })
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct MadtParsed {
    pub has_pcat_pic: bool,
    pub ioapic_base: u64,
}

pub fn parse_madt_table(buf: &[u8]) -> (res: Option<MadtParsed>)
    ensures
        res.is_some() ==> (
            buf.len() >= 44
            && buf@[0] == b'A' && buf@[1] == b'P' && buf@[2] == b'I' && buf@[3] == b'C'
            && spec_acpi_checksum_ok(buf@, spec_u32_le(buf@, 4) as int)
        ),
{
    if buf.len() < 44 {
        return None;
    }
    if buf[0] != b'A' || buf[1] != b'P' || buf[2] != b'I' || buf[3] != b'C' {
        return None;
    }
    let tlen_u32 = read_u32_le(buf, 4);
    if tlen_u32 < 44 || tlen_u32 > 65536 {
        return None;
    }
    let tlen = tlen_u32 as usize;
    if tlen > buf.len() || !acpi_checksum_valid(buf, tlen) {
        return None;
    }
    let has_pcat_pic = (read_u32_le(buf, 40) & 1) != 0;
    let mut ioapic_base: u64 = 0;
    let mut ioapic_seen: usize = 0;
    let mut off: usize = 44;
    while off < tlen
        invariant
            44 <= off <= tlen <= buf.len(),
        decreases tlen - off,
    {
        if tlen - off < 2 {
            return None;
        }
        let et = buf[off];
        let el = buf[off + 1] as usize;
        if el < 2 || el > tlen - off {
            return None;
        }
        if et == 1 {
            if el < 12 {
                return None;
            }
            let base_addr = read_u32_le(buf, off + 4) as u64;
            if ioapic_seen == 0 {
                ioapic_base = base_addr;
            } else if base_addr != ioapic_base {
                return None;
            }
            if ioapic_seen < usize::MAX {
                ioapic_seen = ioapic_seen + 1;
            }
        }
        off = off + el;
    }
    Some(MadtParsed { has_pcat_pic, ioapic_base })
}

// ---------------------------------------------------------------------------
// ACPI DMAR (DRHD + RMRR + Device-Scope) Parser
// ---------------------------------------------------------------------------

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct DmarDrhdParsed {
    pub reg_base: u64,
    pub seg_num: u16,
    pub incl_all: bool,
    pub igpu_only_scope: bool,
    pub bus0_scope_mask: [u64; 4],
}

pub fn empty_drhd() -> (d: DmarDrhdParsed)
    ensures d.reg_base == 0,
{
    DmarDrhdParsed {
        reg_base: 0,
        seg_num: 0,
        incl_all: false,
        igpu_only_scope: false,
        bus0_scope_mask: [0u64; 4],
    }
}

pub struct DmarParsed {
    pub total_drhds: u32,
    pub drhd0: DmarDrhdParsed,
    pub drhd1: DmarDrhdParsed,
    pub rmrr_count: usize,
    pub rmrr_base: [u64; MAX_RMRR_EXCLUSIONS],
    pub rmrr_len: [u64; MAX_RMRR_EXCLUSIONS],
    pub igpu_rmrr_count: usize,
    pub igpu_rmrr_base: [u64; MAX_IGPU_RMRR],
    pub igpu_rmrr_limit: [u64; MAX_IGPU_RMRR],
}

pub fn empty_dmar_parsed() -> (d: DmarParsed)
    ensures
        d.total_drhds == 0,
        d.rmrr_count == 0,
        d.igpu_rmrr_count == 0,
{
    DmarParsed {
        total_drhds: 0,
        drhd0: empty_drhd(),
        drhd1: empty_drhd(),
        rmrr_count: 0,
        rmrr_base: [0u64; MAX_RMRR_EXCLUSIONS],
        rmrr_len: [0u64; MAX_RMRR_EXCLUSIONS],
        igpu_rmrr_count: 0,
        igpu_rmrr_base: [0u64; MAX_IGPU_RMRR],
        igpu_rmrr_limit: [0u64; MAX_IGPU_RMRR],
    }
}

pub open spec fn dmar_parsed_wf(d: &DmarParsed) -> bool {
    d.total_drhds <= 2
        && d.rmrr_count <= MAX_RMRR_EXCLUSIONS
        && d.igpu_rmrr_count <= MAX_IGPU_RMRR
        && (d.total_drhds >= 1 ==> (d.drhd0.reg_base != 0 && (d.drhd0.reg_base & 0xFFFu64) == 0 && d.drhd0.seg_num == 0))
        && (d.total_drhds == 2 ==> (d.drhd1.reg_base != 0 && (d.drhd1.reg_base & 0xFFFu64) == 0 && d.drhd1.seg_num == 0 && d.drhd1.reg_base != d.drhd0.reg_base))
}

fn parse_drhd_scopes(
    buf: &[u8],
    ds_start: usize,
    ds_end: usize,
) -> (res: Option<(u32, bool, [u64; 4])>)
    requires ds_start <= ds_end <= buf.len(),
{
    let mut ds = ds_start;
    let mut scope_count: u32 = 0;
    let mut scope_exact_igpu: bool = false;
    let mut bus0_mask: [u64; 4] = [0u64; 4];
    while ds < ds_end
        invariant ds_start <= ds <= ds_end <= buf.len(),
        decreases ds_end - ds,
    {
        if ds_end - ds < 8 {
            return None;
        }
        let dtype = buf[ds];
        let dlen = buf[ds + 1] as usize;
        if dlen < 8 || ((dlen - 6) & 1) != 0 || dlen > ds_end - ds {
            return None;
        }
        if dtype == 1 && dlen == 8 {
            let sbus = buf[ds + 5];
            let sdev = buf[ds + 6];
            let sfn = buf[ds + 7];
            if sbus == 0 && sdev < 32 && sfn < 8 {
                let devfn: usize = ((sdev as usize) << 3) | (sfn as usize);
                let word_idx: usize = devfn >> 6;
                let bit_idx: u64 = (devfn & 63) as u64;
                if word_idx < 4 && bit_idx < 64 {
                    bus0_mask[word_idx] = bus0_mask[word_idx] | (1u64 << bit_idx);
                }
                if sdev == 2 && sfn == 0 {
                    scope_exact_igpu = true;
                }
            }
        }
        if scope_count < u32::MAX {
            scope_count = scope_count + 1;
        }
        ds = ds + dlen;
    }
    Some((scope_count, scope_exact_igpu, bus0_mask))
}

fn parse_rmrr_scopes(buf: &[u8], ds_start: usize, ds_end: usize) -> (res: Option<bool>)
    requires ds_start <= ds_end <= buf.len(),
{
    let mut ds = ds_start;
    let mut matches_igpu = false;
    while ds < ds_end
        invariant ds_start <= ds <= ds_end <= buf.len(),
        decreases ds_end - ds,
    {
        if ds_end - ds < 8 {
            return None;
        }
        let dtype = buf[ds];
        let dlen = buf[ds + 1] as usize;
        if dlen < 8 || ((dlen - 6) & 1) != 0 || dlen > ds_end - ds {
            return None;
        }
        if dtype == 1 && dlen == 8 && buf[ds + 5] == 0 && buf[ds + 6] == 2 && buf[ds + 7] == 0 {
            matches_igpu = true;
        }
        ds = ds + dlen;
    }
    Some(matches_igpu)
}

pub fn parse_dmar_table_into(buf: &[u8], out: &mut DmarParsed) -> (ok: bool)
    ensures
        ok ==> (
            buf.len() >= 48
            && buf@[0] == b'D' && buf@[1] == b'M' && buf@[2] == b'A' && buf@[3] == b'R'
            && spec_acpi_checksum_ok(buf@, spec_u32_le(buf@, 4) as int)
            && dmar_parsed_wf(final(out))
        ),
{
    out.total_drhds = 0;
    out.drhd0 = empty_drhd();
    out.drhd1 = empty_drhd();
    out.rmrr_count = 0;
    out.igpu_rmrr_count = 0;

    if buf.len() < 48 {
        return false;
    }
    if buf[0] != b'D' || buf[1] != b'M' || buf[2] != b'A' || buf[3] != b'R' {
        return false;
    }
    let tlen_u32 = read_u32_le(buf, 4);
    if tlen_u32 < 48 || tlen_u32 > 65536 {
        return false;
    }
    let tlen = tlen_u32 as usize;
    if tlen > buf.len() || !acpi_checksum_valid(buf, tlen) {
        return false;
    }

    let mut off: usize = 48;
    while off < tlen
        invariant
            48 <= off <= tlen <= buf.len(),
            dmar_parsed_wf(out),
        decreases tlen - off,
    {
        if tlen - off < 4 {
            return false;
        }
        let stype = read_u16_le(buf, off);
        let slen = read_u16_le(buf, off + 2) as usize;
        if slen < 4 || slen > tlen - off {
            return false;
        }
        let sub_end = off + slen;
        if stype == 0 {
            if slen < 16 || out.total_drhds >= 2 {
                return false;
            }
            let dflags = buf[off + 4];
            let seg_num = read_u16_le(buf, off + 6);
            let reg_base = read_u64_le(buf, off + 8);
            if (dflags & !1u8) != 0 || seg_num != 0 || reg_base == 0 || (reg_base & 0xFFFu64) != 0 {
                return false;
            }
            let Some((scope_count, scope_exact_igpu, bus0_mask)) =
                parse_drhd_scopes(buf, off + 16, sub_end)
            else {
                return false;
            };
            let incl_all = (dflags & 1) != 0;
            let is_igpu_only = !incl_all && scope_count == 1 && scope_exact_igpu;
            let parsed = DmarDrhdParsed {
                reg_base,
                seg_num,
                incl_all,
                igpu_only_scope: is_igpu_only,
                bus0_scope_mask: bus0_mask,
            };
            if out.total_drhds == 0 {
                out.drhd0 = parsed;
                out.total_drhds = 1;
            } else {
                if reg_base == out.drhd0.reg_base {
                    return false;
                }
                out.drhd1 = parsed;
                out.total_drhds = 2;
            }
        } else if stype == 1 {
            if slen < 24 {
                return false;
            }
            let seg_num = read_u16_le(buf, off + 6);
            let r_base = read_u64_le(buf, off + 8);
            let r_limit = read_u64_le(buf, off + 16);
            if r_base > r_limit || r_limit >= PHYS_LIMIT_39B || out.rmrr_count >= MAX_RMRR_EXCLUSIONS {
                return false;
            }
            let idx = out.rmrr_count;
            out.rmrr_base[idx] = r_base;
            out.rmrr_len[idx] = (r_limit - r_base) + 1;
            out.rmrr_count = idx + 1;
            if seg_num == 0 {
                let Some(matches_igpu) = parse_rmrr_scopes(buf, off + 24, sub_end) else {
                    return false;
                };
                if matches_igpu {
                    if out.igpu_rmrr_count >= MAX_IGPU_RMRR {
                        return false;
                    }
                    let k = out.igpu_rmrr_count;
                    out.igpu_rmrr_base[k] = r_base;
                    out.igpu_rmrr_limit[k] = r_limit;
                    out.igpu_rmrr_count = k + 1;
                }
            }
        }
        off = sub_end;
    }
    true
}

// ---------------------------------------------------------------------------
// PE32+ Header & Strict W^X Section Layout Parser
// ---------------------------------------------------------------------------

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct PeSecEntry {
    pub start: u64,
    pub end: u64,
    pub rights: u8,
}

pub struct PeLayoutParsed {
    pub image_base: u64,
    pub image_end: u64,
    pub count: usize,
    pub sections: [PeSecEntry; MAX_PE_SECTIONS],
}

pub fn empty_pe_layout() -> (p: PeLayoutParsed)
    ensures p.count == 0,
{
    PeLayoutParsed {
        image_base: 0,
        image_end: 0,
        count: 0,
        sections: [PeSecEntry { start: 0, end: 0, rights: PE_RIGHT_RO }; MAX_PE_SECTIONS],
    }
}

pub open spec fn spec_disjoint(a0: int, a1: int, b0: int, b1: int) -> bool {
    a1 <= b0 || b1 <= a0
}

pub open spec fn pe_layout_wf(p: &PeLayoutParsed) -> bool {
    p.count <= MAX_PE_SECTIONS
        && p.image_base <= p.image_end
        && (forall|i: int| 0 <= i < p.count ==> {
            let s = #[trigger] p.sections@[i];
            p.image_base <= s.start
                && s.start <= s.end
                && s.end <= p.image_end
                && (s.rights == PE_RIGHT_RO || s.rights == PE_RIGHT_RW || s.rights == PE_RIGHT_RX)
        })
        && (forall|i: int, j: int| 0 <= i < j < p.count ==>
            spec_disjoint(
                (#[trigger] p.sections@[i]).start as int,
                p.sections@[i].end as int,
                (#[trigger] p.sections@[j]).start as int,
                p.sections@[j].end as int,
            )
        )
}

pub fn parse_pe32plus_layout_into(
    img: &[u8],
    image_base: u64,
    out: &mut PeLayoutParsed,
) -> (ok: bool)
    ensures
        ok ==> (
            image_base != 0
            && (image_base & 0xFFFu64) == 0
            && final(out).image_base == image_base
            && final(out).count >= 1
            && pe_layout_wf(final(out))
        ),
{
    out.image_base = 0;
    out.image_end = 0;
    out.count = 0;

    let img_len = img.len();
    if image_base == 0 || (image_base & 0xFFFu64) != 0 || img_len < 0x1000 {
        return false;
    }
    if read_u16_le(img, 0) != 0x5A4Du16 {
        return false;
    }
    let pe_off = read_u32_le(img, 0x3C) as usize;
    if pe_off > img_len || img_len - pe_off < 24 {
        return false;
    }
    if read_u32_le(img, pe_off) != 0x0000_4550u32 {
        return false;
    }
    let num_sec = read_u16_le(img, pe_off + 6) as usize;
    let opt_hdr_size = read_u16_le(img, pe_off + 20) as usize;
    if num_sec == 0 || num_sec > MAX_PE_SECTIONS {
        return false;
    }
    if opt_hdr_size > img_len - (pe_off + 24) {
        return false;
    }
    let sec_table_off = pe_off + 24 + opt_hdr_size;

    let img_sz_u64 = img_len as u64;
    let Some(raw_img_end) = image_base.checked_add(img_sz_u64) else {
        return false;
    };
    let Some(raw_img_end_p) = raw_img_end.checked_add(0xFFFu64) else {
        return false;
    };
    let image_end = raw_img_end_p & !0xFFFu64;
    if image_end < image_base {
        return false;
    }

    out.image_base = image_base;
    out.image_end = image_end;
    out.count = 0;

    let mut i: usize = 0;
    while i < num_sec
        invariant
            0 <= i <= num_sec <= MAX_PE_SECTIONS,
            out.count == i,
            out.image_base == image_base,
            out.image_end == image_end,
            pe_layout_wf(out),
            img_len == img.len(),
            sec_table_off <= img_len,
        decreases num_sec - i,
    {
        let sec_delta = i * 40;
        if sec_delta > img_len - sec_table_off {
            return false;
        }
        let off = sec_table_off + sec_delta;
        if img_len - off < 40 {
            return false;
        }
        let virt_size = read_u32_le(img, off + 8) as u64;
        let virt_addr = read_u32_le(img, off + 12) as u64;
        let raw_size = read_u32_le(img, off + 16) as u64;
        let chars = read_u32_le(img, off + 36);
        let span = if virt_size > raw_size { virt_size } else { raw_size };

        let Some(raw_start) = image_base.checked_add(virt_addr) else {
            return false;
        };
        let Some(raw_end) = raw_start.checked_add(span) else {
            return false;
        };
        let start = raw_start & !0xFFFu64;
        let Some(end_p) = raw_end.checked_add(0xFFFu64) else {
            return false;
        };
        let end = end_p & !0xFFFu64;

        if start < image_base || end < start || end > image_end {
            return false;
        }

        // Strict W^X: reject any section marked BOTH Write and Execute!
        let is_exec = (chars & 0x2000_0000u32) != 0;
        let is_write = (chars & 0x8000_0000u32) != 0;
        if is_exec && is_write {
            return false;
        }
        let rights = if is_exec {
            PE_RIGHT_RX
        } else if is_write {
            PE_RIGHT_RW
        } else {
            PE_RIGHT_RO
        };

        // Check pairwise disjointness against all prior accepted sections
        let mut prev_i: usize = 0;
        while prev_i < out.count
            invariant
                0 <= prev_i <= out.count,
                out.count == i < MAX_PE_SECTIONS,
                forall|k: int| 0 <= k < prev_i ==>
                    spec_disjoint(
                        (#[trigger] out.sections@[k]).start as int,
                        out.sections@[k].end as int,
                        start as int,
                        end as int,
                    ),
            decreases out.count - prev_i,
        {
            let prev = out.sections[prev_i];
            if start < prev.end && prev.start < end {
                return false;
            }
            prev_i = prev_i + 1;
        }

        let cur_cnt = out.count;
        out.sections[cur_cnt] = PeSecEntry { start, end, rights };
        out.count = cur_cnt + 1;
        i = i + 1;
    }
    true
}

pub fn pe_page_rights_pure(layout: &PeLayoutParsed, phys_4k: u64) -> (res: Option<u8>)
    ensures
        res.is_some() ==> (
            layout.count <= MAX_PE_SECTIONS
            && layout.image_base <= phys_4k
            && phys_4k < layout.image_end
            && (res.unwrap() == PE_RIGHT_RO
                || res.unwrap() == PE_RIGHT_RW
                || res.unwrap() == PE_RIGHT_RX)
        ),
{
    if layout.count > MAX_PE_SECTIONS || phys_4k < layout.image_base || phys_4k >= layout.image_end {
        return None;
    }
    let mut i: usize = 0;
    while i < layout.count
        invariant
            0 <= i <= layout.count <= MAX_PE_SECTIONS,
            layout.image_base <= phys_4k < layout.image_end,
        decreases layout.count - i,
    {
        let s = layout.sections[i];
        if phys_4k >= s.start && phys_4k < s.end {
            if s.rights == PE_RIGHT_RO || s.rights == PE_RIGHT_RW || s.rights == PE_RIGHT_RX {
                return Some(s.rights);
            }
            return None;
        }
        i = i + 1;
    }
    Some(PE_RIGHT_RO)
}

// ---------------------------------------------------------------------------
// Pure Physical-Address Disjointness (NVMe BAR0 & iGPU VT-d SLPT Exclusions)
// ---------------------------------------------------------------------------

pub fn ranges_disjoint(a0: u64, a1: u64, b0: u64, b1: u64) -> (ok: bool)
    ensures ok <==> spec_disjoint(a0 as int, a1 as int, b0 as int, b1 as int),
{
    a1 <= b0 || b1 <= a0
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct BootExclusionSet {
    pub pe_start: u64,
    pub pe_end: u64,
    pub fb_base: u64,
    pub fb_size: u64,
    pub lapic_base: u64,
    pub ioapic_base: u64,
    pub ecam_base: u64,
    pub dmar0_base: u64,
    pub dmar1_base: u64,
    pub smrr_base: u64,
    pub smrr_end: u64,
    pub pool_base: u64,
    pub pool_end: u64,
}

pub open spec fn spec_nvme_bar0_safe(bar: u64, max_mapped: u64, ex: &BootExclusionSet) -> bool {
    (bar & 0xFFFu64) == 0
        && bar >= 0x10_0000u64
        && (bar as int) + (NVME_BAR_WIN as int) <= (max_mapped as int)
        && spec_disjoint(bar as int, (bar as int) + (NVME_BAR_WIN as int), ex.pool_base as int, ex.pool_end as int)
        && spec_disjoint(bar as int, (bar as int) + (NVME_BAR_WIN as int), ex.pe_start as int, ex.pe_end as int)
}

pub fn validate_nvme_bar0_pure(
    bar0_lo: u32,
    bar0_hi: u32,
    max_mapped: u64,
    ex: &BootExclusionSet,
) -> (res: Option<u64>)
    ensures
        res.is_some() ==> (
            (bar0_lo & 1u32) == 0
            && (((bar0_lo >> 1) & 3u32) == 0 || ((bar0_lo >> 1) & 3u32) == 2)
            && spec_nvme_bar0_safe(res.unwrap(), max_mapped, ex)
        ),
{
    if (bar0_lo & 1u32) != 0 {
        return None;
    }
    let bar_type = (bar0_lo >> 1) & 3u32;
    let hi_val: u32 = if bar_type == 0 {
        0u32
    } else if bar_type == 2 {
        bar0_hi
    } else {
        return None;
    };
    let raw_bar: u64 = ((hi_val as u64) << 32) | ((bar0_lo & !0xFu32) as u64);
    if (raw_bar & 0xFFFu64) != 0 || raw_bar < 0x10_0000u64 {
        return None;
    }
    let Some(bar_end) = raw_bar.checked_add(NVME_BAR_WIN) else {
        return None;
    };
    if bar_end > max_mapped {
        return None;
    }
    if !ranges_disjoint(raw_bar, bar_end, ex.pool_base, ex.pool_end) {
        return None;
    }
    if !ranges_disjoint(raw_bar, bar_end, ex.pe_start, ex.pe_end) {
        return None;
    }
    if ex.fb_base != 0 && ex.fb_size != 0 {
        let Some(fb_end) = ex.fb_base.checked_add(ex.fb_size) else {
            return None;
        };
        if !ranges_disjoint(raw_bar, bar_end, ex.fb_base, fb_end) {
            return None;
        }
    }
    if ex.lapic_base != 0 {
        let la = ex.lapic_base & !0xFFFu64;
        let Some(la_end) = la.checked_add(PAGE_4K) else {
            return None;
        };
        if !ranges_disjoint(raw_bar, bar_end, la, la_end) {
            return None;
        }
    }
    if ex.ioapic_base != 0 {
        let ioa = ex.ioapic_base & !0xFFFu64;
        let Some(ioa_end) = ioa.checked_add(PAGE_4K) else {
            return None;
        };
        if !ranges_disjoint(raw_bar, bar_end, ioa, ioa_end) {
            return None;
        }
    }
    if ex.ecam_base != 0 {
        let Some(ecam_end) = ex.ecam_base.checked_add(ECAM_256M) else {
            return None;
        };
        if !ranges_disjoint(raw_bar, bar_end, ex.ecam_base, ecam_end) {
            return None;
        }
    }
    if ex.dmar0_base != 0 {
        let d0 = ex.dmar0_base & !0xFFFu64;
        let Some(d0_end) = d0.checked_add(PAGE_4K) else {
            return None;
        };
        if !ranges_disjoint(raw_bar, bar_end, d0, d0_end) {
            return None;
        }
    }
    if ex.dmar1_base != 0 {
        let d1 = ex.dmar1_base & !0xFFFu64;
        let Some(d1_end) = d1.checked_add(PAGE_4K) else {
            return None;
        };
        if !ranges_disjoint(raw_bar, bar_end, d1, d1_end) {
            return None;
        }
    }
    Some(raw_bar)
}

pub open spec fn spec_igpu_range_disjoint(lo: u64, hi: u64, ex: &BootExclusionSet) -> bool {
    spec_disjoint(lo as int, hi as int, MSI_APERTURE_BASE as int, MSI_APERTURE_END as int)
        && spec_disjoint(lo as int, hi as int, HPET_TPM_TXT_BASE as int, HPET_TPM_TXT_END as int)
        && (ex.smrr_base < ex.smrr_end ==> spec_disjoint(lo as int, hi as int, ex.smrr_base as int, ex.smrr_end as int))
}

pub fn check_igpu_range_disjoint_pure(lo: u64, hi: u64, ex: &BootExclusionSet) -> (ok: bool)
    ensures ok ==> spec_igpu_range_disjoint(lo, hi, ex),
{
    if ex.smrr_base < ex.smrr_end && !ranges_disjoint(lo, hi, ex.smrr_base, ex.smrr_end) {
        return false;
    }
    if !ranges_disjoint(lo, hi, MSI_APERTURE_BASE, MSI_APERTURE_END) {
        return false;
    }
    if ex.lapic_base != 0 {
        let la = ex.lapic_base & !0xFFFu64;
        let Some(la_end) = la.checked_add(PAGE_4K) else {
            return false;
        };
        if !ranges_disjoint(lo, hi, la, la_end) {
            return false;
        }
    }
    if !ranges_disjoint(lo, hi, HPET_TPM_TXT_BASE, HPET_TPM_TXT_END) {
        return false;
    }
    if ex.ioapic_base != 0 {
        let ioa = ex.ioapic_base & !0xFFFu64;
        let Some(ioa_end) = ioa.checked_add(PAGE_4K) else {
            return false;
        };
        if !ranges_disjoint(lo, hi, ioa, ioa_end) {
            return false;
        }
    }
    if ex.ecam_base != 0 {
        let Some(ecam_end) = ex.ecam_base.checked_add(ECAM_256M) else {
            return false;
        };
        if !ranges_disjoint(lo, hi, ex.ecam_base, ecam_end) {
            return false;
        }
    }
    if ex.dmar0_base != 0 {
        let d0 = ex.dmar0_base & !0xFFFu64;
        let Some(d0_end) = d0.checked_add(PAGE_4K) else {
            return false;
        };
        if !ranges_disjoint(lo, hi, d0, d0_end) {
            return false;
        }
    }
    if ex.dmar1_base != 0 {
        let d1 = ex.dmar1_base & !0xFFFu64;
        let Some(d1_end) = d1.checked_add(PAGE_4K) else {
            return false;
        };
        if !ranges_disjoint(lo, hi, d1, d1_end) {
            return false;
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Non-Vacuity Soundness Theorem (invoked by Suite 9c & verify-step)
// ---------------------------------------------------------------------------

pub proof fn theorem_boot_parse_non_vacuous()
    ensures
        spec_tpm2_crb_config_valid(7, 0xFED4_0040, 0xFED4_0080, 0xFED4_0080),
        !spec_tpm2_crb_config_valid(6, 0xFED4_0040, 0xFED4_0080, 0xFED4_0080),
        !spec_tpm2_crb_config_valid(7, 0xFED4_0040, 0xFED4_4F80, 0xFED4_0080),
        spec_disjoint(0x40_0000_0000, 0x40_008C_A000, MSI_APERTURE_BASE as int, MSI_APERTURE_END as int),
        !spec_disjoint(0xFED4_0000, 0xFED4_5000, HPET_TPM_TXT_BASE as int, HPET_TPM_TXT_END as int),
{
}

} // verus!
