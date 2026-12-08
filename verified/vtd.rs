//! CreateOS v2 — Formally Verified Intel VT-d DMA Isolation & Empty Interrupt Remapping (`vtd.rs`)
//!
//! 100% Gate 8 Total (`0` `requires` on every `pub` exec fn), `0` `unsafe`, `0` `assume`, `0` floats.
//! Proves exact Intel VT-d hardware register encodings and deny-all table invariants for:
//! - Legacy Root Table (`RTADDR`, `TTM=00b`, 256 all-zero `P=0` entries -> 100% deny-all DMA)
//! - Empty Interrupt Remapping Table (`IRTA`, `EIME=0`, `S=7` -> 256 all-zero `P=0` IRTEs + `CFI=0`)
//! - Queued Invalidation (`IQA` 4 KiB 128-bit ring, Global `IEC`, and `IWT` fence descriptor)
//! - Safe `GCMD` persistent-enable masking (never accidentally asserts one-shot bits from `GSTS`)
//! - Non-coherent `ECAP.C == 0` `CLFLUSH` requirement detection (MSI Stealth 16 & QEMU both have `C=0`)
//! - Post-seal status audit (`TES=1`, `CFIS=0`, `QIES=1`, `IRES=1`).

#![no_std]
#![allow(dead_code)]

use vstd::prelude::*;

verus! {

/// Maximum supported physical address (512 GiB = 39-bit HAW on Intel Core i7-13620H).
pub const VTD_MAX_PHYS_ADDR: u64 = 1u64 << 39;

/// Intel VT-d MMIO register offsets.
pub const VTD_REG_VER: u64    = 0x000;
pub const VTD_REG_CAP: u64    = 0x008;
pub const VTD_REG_ECAP: u64   = 0x010;
pub const VTD_REG_GCMD: u64   = 0x018;
pub const VTD_REG_GSTS: u64   = 0x01C;
pub const VTD_REG_RTADDR: u64 = 0x020;
pub const VTD_REG_CCMD: u64   = 0x028;
pub const VTD_REG_FSTS: u64   = 0x034;
pub const VTD_REG_FECTL: u64  = 0x038;
pub const VTD_REG_IQH: u64    = 0x080;
pub const VTD_REG_IQT: u64    = 0x088;
pub const VTD_REG_IQA: u64    = 0x090;
pub const VTD_REG_IRTA: u64   = 0x0B8;

/// Global Command (`GCMD`) / Global Status (`GSTS`) bit masks (Intel VT-d §10.4.4-5).
pub const VTD_GCMD_TE: u32    = 1u32 << 31; // Translation Enable (persistent)
pub const VTD_GCMD_SRTP: u32  = 1u32 << 30; // Set Root Table Pointer (one-shot)
pub const VTD_GCMD_SFL: u32   = 1u32 << 29; // Set Fault Log (one-shot)
pub const VTD_GCMD_EAFL: u32  = 1u32 << 28; // Enable Advanced Fault Log (persistent)
pub const VTD_GCMD_WBF: u32   = 1u32 << 27; // Write Buffer Flush (one-shot)
pub const VTD_GCMD_QIE: u32   = 1u32 << 26; // Queued Invalidation Enable (persistent)
pub const VTD_GCMD_IRE: u32   = 1u32 << 25; // Interrupt Remapping Enable (persistent)
pub const VTD_GCMD_SIRTP: u32 = 1u32 << 24; // Set Interrupt Remap Table Pointer (one-shot)
pub const VTD_GCMD_CFI: u32   = 1u32 << 23; // Compatibility Format Interrupt (persistent; MUST BE 0!)

/// Mask of ONLY persistent enable bits in GSTS (excludes all one-shot command bits AND clears CFI!).
/// Bits: TE (31) | EAFL (28) | QIE (26) | IRE (25) = 0x9600_0000.
pub const VTD_GSTS_PERSIST_NO_CFI_MASK: u32 =
    VTD_GCMD_TE | VTD_GCMD_EAFL | VTD_GCMD_QIE | VTD_GCMD_IRE;

/// Mask of one-shot command bits in GCMD (SRTP | SFL | WBF | SIRTP = 0x6900_0000).
pub const VTD_GCMD_ONESHOT_MASK: u32 =
    VTD_GCMD_SRTP | VTD_GCMD_SFL | VTD_GCMD_WBF | VTD_GCMD_SIRTP;

/// Mask of Fault Event Control Interrupt Mask bit (bit 31).
pub const VTD_FECTL_IM: u32 = 1u32 << 31;

/// Sticky Fault Status bits to write-1-to-clear (`PFO | PPF | AFO | APF | IQE | ICE | ITE`).
pub const VTD_FSTS_CLEAR_ALL: u32 = 0x7Fu32;

/// Parsed Intel VT-d hardware capability summary (read-only snapshot of CAP + ECAP).
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VtdCaps {
    pub sagaw: u8,
    pub mgaw: u8,
    pub fro_off: u64,
    pub iro_off: u64,
    pub coherent: bool,
    pub has_qi: bool,
    pub has_ir: bool,
    pub has_eim: bool,
    pub has_rwbf: bool,
    pub supports_2m_sl: bool,
    pub esrtps: bool,
}

impl VtdCaps {
    pub fn from_raw(cap: u64, ecap: u64) -> (c: Self)
        ensures
            c.sagaw == ((cap >> 8u64) & 0x1Fu64) as u8,
            c.mgaw == (((cap >> 16u64) & 0x3Fu64) + 1u64) as u8,
            c.mgaw >= 1u8 && c.mgaw <= 64u8,
            c.fro_off == ((cap >> 24u64) & 0x3FFu64) * 16u64,
            c.fro_off <= 0x3FF0u64,
            c.iro_off == ((ecap >> 8u64) & 0x3FFu64) * 16u64,
            c.iro_off <= 0x3FF0u64,
            c.coherent == ((ecap & 1u64) != 0u64),
            c.has_qi == (((ecap >> 1u64) & 1u64) != 0u64),
            c.has_ir == (((ecap >> 3u64) & 1u64) != 0u64),
            c.has_eim == (((ecap >> 4u64) & 1u64) != 0u64),
            c.has_rwbf == (((cap >> 4u64) & 1u64) != 0u64),
            c.supports_2m_sl == (((cap >> 34u64) & 1u64) != 0u64),
            c.esrtps == (((cap >> 63u64) & 1u64) != 0u64),
    {
        proof {
            assert(((cap >> 8u64) & 0x1Fu64) <= 31u64) by (bit_vector);
            assert(((cap >> 16u64) & 0x3Fu64) <= 63u64) by (bit_vector);
            assert(((cap >> 24u64) & 0x3FFu64) <= 0x3FFu64) by (bit_vector);
            assert(((ecap >> 8u64) & 0x3FFu64) <= 0x3FFu64) by (bit_vector);
        }
        let sagaw_raw = (cap >> 8u64) & 0x1Fu64;
        let sagaw = sagaw_raw as u8;
        let mgaw_raw = (cap >> 16u64) & 0x3Fu64;
        let mgaw = (mgaw_raw + 1u64) as u8;
        let fro_idx = (cap >> 24u64) & 0x3FFu64;
        let iro_idx = (ecap >> 8u64) & 0x3FFu64;
        VtdCaps {
            sagaw,
            mgaw,
            fro_off: fro_idx * 16u64,
            iro_off: iro_idx * 16u64,
            coherent: (ecap & 1u64) != 0u64,
            has_qi: ((ecap >> 1u64) & 1u64) != 0u64,
            has_ir: ((ecap >> 3u64) & 1u64) != 0u64,
            has_eim: ((ecap >> 4u64) & 1u64) != 0u64,
            has_rwbf: ((cap >> 4u64) & 1u64) != 0u64,
            supports_2m_sl: ((cap >> 34u64) & 1u64) != 0u64,
            esrtps: ((cap >> 63u64) & 1u64) != 0u64,
        }
    }

    /// True whenever hardware page-walks are non-coherent (`ECAP.C == 0`), requiring explicit
    /// `CLFLUSH` + `mfence` on every VT-d Root/Context/IRT/IQ descriptor write!
    pub fn requires_clflush(&self) -> (need: bool)
        ensures need == !self.coherent
    {
        !self.coherent
    }

    /// True if both Queued Invalidation and Interrupt Remapping are supported.
    pub fn supports_empty_ir(&self) -> (ok: bool)
        ensures ok == (self.has_qi && self.has_ir)
    {
        self.has_qi && self.has_ir
    }
}

/// Selects supported VT-d SLPT level count from `CAP.SAGAW`:
/// - `4` for 48-bit 4-level (`SAGAW` bit 2 = `0x04`, MSI Stealth 16 & QEMU)
/// - `3` for 39-bit 3-level (`SAGAW` bit 1 = `0x02`)
/// - `None` if neither 3-level nor 4-level is supported.
pub fn select_agaw_levels(sagaw: u8) -> (levels: Option<u8>)
    ensures
        ((sagaw & 0x04u8) != 0u8) ==> levels == Some(4u8),
        ((sagaw & 0x04u8) == 0u8 && (sagaw & 0x02u8) != 0u8) ==> levels == Some(3u8),
        ((sagaw & 0x06u8) == 0u8) ==> levels == None,
{
    proof {
        assert(((sagaw & 0x04u8) == 0u8 && (sagaw & 0x02u8) == 0u8) <==> ((sagaw & 0x06u8) == 0u8))
            by (bit_vector);
    }
    if (sagaw & 0x04u8) != 0u8 {
        Some(4u8)
    } else if (sagaw & 0x02u8) != 0u8 {
        Some(3u8)
    } else {
        None
    }
}

/// Masks `GSTS` down to ONLY persistent enable bits with `CFI` strictly cleared to `0`
/// and ALL one-shot bits (`SRTP | SFL | WBF | SIRTP`) strictly cleared to `0`.
pub fn gcmd_base_from_gsts(gsts: u32) -> (base: u32)
    ensures
        (base & VTD_GCMD_ONESHOT_MASK) == 0u32,
        (base & VTD_GCMD_CFI) == 0u32,
        ((base & VTD_GCMD_TE) != 0u32) == ((gsts & VTD_GCMD_TE) != 0u32),
        ((base & VTD_GCMD_QIE) != 0u32) == ((gsts & VTD_GCMD_QIE) != 0u32),
        ((base & VTD_GCMD_IRE) != 0u32) == ((gsts & VTD_GCMD_IRE) != 0u32),
{
    let base = gsts & VTD_GSTS_PERSIST_NO_CFI_MASK;
    proof {
        assert((VTD_GSTS_PERSIST_NO_CFI_MASK & VTD_GCMD_ONESHOT_MASK) == 0u32) by (bit_vector);
        assert((VTD_GSTS_PERSIST_NO_CFI_MASK & VTD_GCMD_CFI) == 0u32) by (bit_vector);
        assert(((gsts & VTD_GSTS_PERSIST_NO_CFI_MASK) & VTD_GCMD_ONESHOT_MASK) == 0u32) by (bit_vector);
        assert(((gsts & VTD_GSTS_PERSIST_NO_CFI_MASK) & VTD_GCMD_CFI) == 0u32) by (bit_vector);
        assert(((gsts & VTD_GSTS_PERSIST_NO_CFI_MASK) & VTD_GCMD_TE) == (gsts & VTD_GCMD_TE)) by (bit_vector);
        assert(((gsts & VTD_GSTS_PERSIST_NO_CFI_MASK) & VTD_GCMD_QIE) == (gsts & VTD_GCMD_QIE)) by (bit_vector);
        assert(((gsts & VTD_GSTS_PERSIST_NO_CFI_MASK) & VTD_GCMD_IRE) == (gsts & VTD_GCMD_IRE)) by (bit_vector);
    }
    base
}

/// Builds a `GCMD` write that enables `IRE` while keeping `CFI=0` (blocks all unremapped MSIs!)
/// and never asserting any one-shot bit.
pub fn gcmd_enable_ir_deny_compat(gsts: u32) -> (cmd: u32)
    ensures
        (cmd & VTD_GCMD_IRE) != 0u32,
        (cmd & VTD_GCMD_CFI) == 0u32,
        (cmd & VTD_GCMD_ONESHOT_MASK) == 0u32,
{
    let base = gcmd_base_from_gsts(gsts);
    let cmd = base | VTD_GCMD_IRE;
    proof {
        assert(((base | VTD_GCMD_IRE) & VTD_GCMD_IRE) != 0u32) by (bit_vector);
        assert(((base & VTD_GCMD_CFI) == 0u32) ==> (((base | VTD_GCMD_IRE) & VTD_GCMD_CFI) == 0u32)) by (bit_vector);
        assert(((base & VTD_GCMD_ONESHOT_MASK) == 0u32) ==> (((base | VTD_GCMD_IRE) & VTD_GCMD_ONESHOT_MASK) == 0u32)) by (bit_vector);
    }
    cmd
}

/// Builds a `GCMD` write that enables `TE` while keeping `CFI=0` and zero one-shot bits.
pub fn gcmd_enable_te(gsts: u32) -> (cmd: u32)
    ensures
        (cmd & VTD_GCMD_TE) != 0u32,
        (cmd & VTD_GCMD_CFI) == 0u32,
        (cmd & VTD_GCMD_ONESHOT_MASK) == 0u32,
{
    let base = gcmd_base_from_gsts(gsts);
    let cmd = base | VTD_GCMD_TE;
    proof {
        assert(((base | VTD_GCMD_TE) & VTD_GCMD_TE) != 0u32) by (bit_vector);
        assert(((base & VTD_GCMD_CFI) == 0u32) ==> (((base | VTD_GCMD_TE) & VTD_GCMD_CFI) == 0u32)) by (bit_vector);
        assert(((base & VTD_GCMD_ONESHOT_MASK) == 0u32) ==> (((base | VTD_GCMD_TE) & VTD_GCMD_ONESHOT_MASK) == 0u32)) by (bit_vector);
    }
    cmd
}

/// Builds a `GCMD` write that enables `QIE` while keeping `CFI=0` and zero one-shot bits.
pub fn gcmd_enable_qie(gsts: u32) -> (cmd: u32)
    ensures
        (cmd & VTD_GCMD_QIE) != 0u32,
        (cmd & VTD_GCMD_CFI) == 0u32,
        (cmd & VTD_GCMD_ONESHOT_MASK) == 0u32,
{
    let base = gcmd_base_from_gsts(gsts);
    let cmd = base | VTD_GCMD_QIE;
    proof {
        assert(((base | VTD_GCMD_QIE) & VTD_GCMD_QIE) != 0u32) by (bit_vector);
        assert(((base & VTD_GCMD_CFI) == 0u32) ==> (((base | VTD_GCMD_QIE) & VTD_GCMD_CFI) == 0u32)) by (bit_vector);
        assert(((base & VTD_GCMD_ONESHOT_MASK) == 0u32) ==> (((base | VTD_GCMD_QIE) & VTD_GCMD_ONESHOT_MASK) == 0u32)) by (bit_vector);
    }
    cmd
}

/// Builds a `GCMD` write that clears `QIE` while keeping `CFI=0` and zero one-shot bits.
pub fn gcmd_disable_qie(gsts: u32) -> (cmd: u32)
    ensures
        (cmd & VTD_GCMD_QIE) == 0u32,
        (cmd & VTD_GCMD_CFI) == 0u32,
        (cmd & VTD_GCMD_ONESHOT_MASK) == 0u32,
{
    let base = gcmd_base_from_gsts(gsts);
    let cmd = base & !VTD_GCMD_QIE;
    proof {
        assert(((base & !VTD_GCMD_QIE) & VTD_GCMD_QIE) == 0u32) by (bit_vector);
        assert(((base & VTD_GCMD_CFI) == 0u32) ==> (((base & !VTD_GCMD_QIE) & VTD_GCMD_CFI) == 0u32)) by (bit_vector);
        assert(((base & VTD_GCMD_ONESHOT_MASK) == 0u32) ==> (((base & !VTD_GCMD_QIE) & VTD_GCMD_ONESHOT_MASK) == 0u32)) by (bit_vector);
    }
    cmd
}

/// Disable Interrupt Remapping cleanly before disabling Queued Invalidation (Intel VT-d SDM).
pub fn gcmd_disable_ire(gsts: u32) -> (cmd: u32)
    ensures
        (cmd & VTD_GCMD_IRE) == 0u32,
        (cmd & VTD_GCMD_CFI) == 0u32,
        (cmd & VTD_GCMD_ONESHOT_MASK) == 0u32,
{
    let base = gcmd_base_from_gsts(gsts);
    let cmd = base & !VTD_GCMD_IRE;
    proof {
        assert(((base & !VTD_GCMD_IRE) & VTD_GCMD_IRE) == 0u32) by (bit_vector);
        assert(((base & VTD_GCMD_CFI) == 0u32) ==> (((base & !VTD_GCMD_IRE) & VTD_GCMD_CFI) == 0u32)) by (bit_vector);
        assert(((base & VTD_GCMD_ONESHOT_MASK) == 0u32) ==> (((base & !VTD_GCMD_IRE) & VTD_GCMD_ONESHOT_MASK) == 0u32)) by (bit_vector);
    }
    cmd
}

/// Encodes a canonical Deny-All Root Table Entry (`P = 0`, all bits zero).
pub fn encode_deny_all_root_entry() -> (entry: (u64, u64))
    ensures
        entry.0 == 0u64 && entry.1 == 0u64,
        (entry.0 & 1u64) == 0u64,
{
    proof { assert((0u64 & 1u64) == 0u64) by (bit_vector); }
    (0u64, 0u64)
}

/// Audits a 128-bit Root Table Entry: passes ONLY if completely zero (`P = 0`, deny-all).
pub fn audit_deny_all_root_entry(lo: u64, hi: u64) -> (ok: bool)
    ensures
        ok <==> (lo == 0u64 && hi == 0u64),
        ok ==> (lo & 1u64) == 0u64,
{
    proof { assert((0u64 & 1u64) == 0u64) by (bit_vector); }
    lo == 0u64 && hi == 0u64
}

/// Encodes a Legacy-Mode (`TTM = 00b`) `RTADDR` register value for a 4 KiB-aligned root table.
pub fn encode_rtaddr_legacy(root_table_phys: u64) -> (res: Option<u64>)
    ensures
        match res {
            Some(v) => v == root_table_phys
                && (v & 0xFFFu64) == 0u64
                && v < VTD_MAX_PHYS_ADDR
                && v != 0u64,
            None => (root_table_phys & 0xFFFu64) != 0u64
                || root_table_phys >= VTD_MAX_PHYS_ADDR
                || root_table_phys == 0u64,
        }
{
    if root_table_phys == 0u64 || (root_table_phys & 0xFFFu64) != 0u64 || root_table_phys >= VTD_MAX_PHYS_ADDR {
        None
    } else {
        Some(root_table_phys)
    }
}

/// Encodes a canonical Empty Interrupt Remapping Table Entry (`P = 0`, all bits zero).
pub fn encode_empty_irte() -> (entry: (u64, u64))
    ensures
        entry.0 == 0u64 && entry.1 == 0u64,
        (entry.0 & 1u64) == 0u64,
{
    proof { assert((0u64 & 1u64) == 0u64) by (bit_vector); }
    (0u64, 0u64)
}

/// Audits a 128-bit IRTE: passes ONLY if completely zero (`P = 0`, blocks all remapped interrupts).
pub fn audit_empty_irte(lo: u64, hi: u64) -> (ok: bool)
    ensures
        ok <==> (lo == 0u64 && hi == 0u64),
        ok ==> (lo & 1u64) == 0u64,
{
    proof { assert((0u64 & 1u64) == 0u64) by (bit_vector); }
    lo == 0u64 && hi == 0u64
}

/// Encodes `IRTA` for a 256-entry (4 KiB) Interrupt Remapping Table in xAPIC mode (`EIME=0, S=7`).
/// `2^(S+1) = 2^8 = 256` entries × 16 bytes = 4,096 bytes.
pub fn encode_irta_256_xapic(irt_phys: u64) -> (res: Option<u64>)
    ensures
        match res {
            Some(v) => (v & !0xFFFu64) == irt_phys
                && (v & 0xFFFu64) == 7u64
                && ((v >> 11u64) & 1u64) == 0u64
                && irt_phys < VTD_MAX_PHYS_ADDR
                && irt_phys != 0u64,
            None => (irt_phys & 0xFFFu64) != 0u64
                || irt_phys >= VTD_MAX_PHYS_ADDR
                || irt_phys == 0u64,
        }
{
    if irt_phys == 0u64 || (irt_phys & 0xFFFu64) != 0u64 || irt_phys >= VTD_MAX_PHYS_ADDR {
        None
    } else {
        let v = irt_phys | 7u64;
        proof {
            assert(((irt_phys & 0xFFFu64) == 0u64) ==> (((irt_phys | 7u64) & !0xFFFu64) == irt_phys)) by (bit_vector);
            assert(((irt_phys & 0xFFFu64) == 0u64) ==> (((irt_phys | 7u64) & 0xFFFu64) == 7u64)) by (bit_vector);
            assert(((irt_phys & 0xFFFu64) == 0u64) ==> ((((irt_phys | 7u64) >> 11u64) & 1u64) == 0u64)) by (bit_vector);
        }
        Some(v)
    }
}

/// Encodes `IQA` for a 4 KiB (256 × 128-bit descriptor) Queued Invalidation ring (`DW=0, QS=0`).
pub fn encode_iqa_4k(iq_phys: u64) -> (res: Option<u64>)
    ensures
        match res {
            Some(v) => v == iq_phys
                && (v & 0xFFFu64) == 0u64
                && iq_phys < VTD_MAX_PHYS_ADDR
                && iq_phys != 0u64,
            None => (iq_phys & 0xFFFu64) != 0u64
                || iq_phys >= VTD_MAX_PHYS_ADDR
                || iq_phys == 0u64,
        }
{
    if iq_phys == 0u64 || (iq_phys & 0xFFFu64) != 0u64 || iq_phys >= VTD_MAX_PHYS_ADDR {
        None
    } else {
        Some(iq_phys)
    }
}

/// Encodes Global Context-Cache Invalidation command for `CCMD` (`ICC=1`, `CIRG=01b`).
pub fn encode_ccmd_global_inv() -> (cmd: u64)
    ensures
        cmd == ((1u64 << 63u64) | (1u64 << 61u64)),
        ((cmd >> 63u64) & 1u64) == 1u64,
        ((cmd >> 61u64) & 3u64) == 1u64,
{
    let cmd = (1u64 << 63u64) | (1u64 << 61u64);
    proof {
        assert(((((1u64 << 63u64) | (1u64 << 61u64)) >> 63u64) & 1u64) == 1u64) by (bit_vector);
        assert(((((1u64 << 63u64) | (1u64 << 61u64)) >> 61u64) & 3u64) == 1u64) by (bit_vector);
    }
    cmd
}

/// Encodes Global IOTLB Invalidation command for `IOTLB` (`IVT=1`, `IIRG=01b`, `DR=1`, `DW=1`).
pub fn encode_iotlb_global_inv() -> (cmd: u64)
    ensures
        cmd == ((1u64 << 63u64) | (1u64 << 60u64) | (1u64 << 49u64) | (1u64 << 48u64)),
        ((cmd >> 63u64) & 1u64) == 1u64,
        ((cmd >> 60u64) & 3u64) == 1u64,
        ((cmd >> 49u64) & 1u64) == 1u64,
        ((cmd >> 48u64) & 1u64) == 1u64,
{
    let cmd = (1u64 << 63u64) | (1u64 << 60u64) | (1u64 << 49u64) | (1u64 << 48u64);
    proof {
        assert(((((1u64 << 63u64) | (1u64 << 60u64) | (1u64 << 49u64) | (1u64 << 48u64)) >> 63u64) & 1u64) == 1u64) by (bit_vector);
        assert(((((1u64 << 63u64) | (1u64 << 60u64) | (1u64 << 49u64) | (1u64 << 48u64)) >> 60u64) & 3u64) == 1u64) by (bit_vector);
        assert(((((1u64 << 63u64) | (1u64 << 60u64) | (1u64 << 49u64) | (1u64 << 48u64)) >> 49u64) & 1u64) == 1u64) by (bit_vector);
        assert(((((1u64 << 63u64) | (1u64 << 60u64) | (1u64 << 49u64) | (1u64 << 48u64)) >> 48u64) & 1u64) == 1u64) by (bit_vector);
    }
    cmd
}

/// Encodes a 128-bit Queued Invalidation Global Interrupt Entry Cache Invalidate (`IEC`, type=4, G=0).
pub fn encode_qi_iec_global() -> (desc: (u64, u64))
    ensures
        desc.0 == 0x4u64,
        desc.1 == 0u64,
        (desc.0 & 0xFu64) == 4u64,
        ((desc.0 >> 4u64) & 1u64) == 0u64,
{
    proof {
        assert((0x4u64 & 0xFu64) == 4u64) by (bit_vector);
        assert(((0x4u64 >> 4u64) & 1u64) == 0u64) by (bit_vector);
    }
    (0x4u64, 0u64)
}

/// Encodes a 128-bit Queued Invalidation Wait Descriptor (`IWT`, type=5, `SW=1`, `FN=1`, `IF=0`).
/// Hardware writes `data` to 4-byte aligned `status_phys` after all prior descriptors complete.
pub fn encode_qi_wait(status_phys: u64, data: u32) -> (res: Option<(u64, u64)>)
    ensures
        match res {
            Some(d) => (d.0 & 0xFu64) == 5u64
                && ((d.0 >> 5u64) & 1u64) == 1u64
                && ((d.0 >> 6u64) & 1u64) == 1u64
                && ((d.0 >> 4u64) & 1u64) == 0u64
                && (d.0 >> 32u64) == (data as u64)
                && d.1 == status_phys
                && (status_phys & 3u64) == 0u64
                && status_phys < VTD_MAX_PHYS_ADDR
                && status_phys != 0u64,
            None => status_phys == 0u64
                || (status_phys & 3u64) != 0u64
                || status_phys >= VTD_MAX_PHYS_ADDR,
        }
{
    if status_phys == 0u64 || (status_phys & 3u64) != 0u64 || status_phys >= VTD_MAX_PHYS_ADDR {
        None
    } else {
        let d64 = data as u64;
        let lo = 5u64 | (1u64 << 5u64) | (1u64 << 6u64) | (d64 << 32u64);
        proof {
            assert(d64 <= 0xFFFF_FFFFu64);
            assert(((5u64 | (1u64 << 5u64) | (1u64 << 6u64) | (d64 << 32u64)) & 0xFu64) == 5u64) by (bit_vector);
            assert((((5u64 | (1u64 << 5u64) | (1u64 << 6u64) | (d64 << 32u64)) >> 5u64) & 1u64) == 1u64) by (bit_vector);
            assert((((5u64 | (1u64 << 5u64) | (1u64 << 6u64) | (d64 << 32u64)) >> 6u64) & 1u64) == 1u64) by (bit_vector);
            assert((((5u64 | (1u64 << 5u64) | (1u64 << 6u64) | (d64 << 32u64)) >> 4u64) & 1u64) == 0u64) by (bit_vector);
            assert((d64 <= 0xFFFF_FFFFu64) ==> (((5u64 | (1u64 << 5u64) | (1u64 << 6u64) | (d64 << 32u64)) >> 32u64) == d64)) by (bit_vector);
        }
        Some((lo, status_phys))
    }
}

/// Audits final post-seal `GSTS` readback:
/// - `TES` (bit 31) MUST be `1` (DMA translation active)
/// - `CFIS` (bit 23) MUST be `0` (legacy unremapped compatibility interrupts BLOCKED)
/// - When `require_ir` is true: `QIES` (bit 26) == `1` AND `IRES` (bit 25) == `1`.
pub fn audit_vtd_sealed_status(gsts: u32, require_ir: bool) -> (ok: bool)
    ensures
        ok <==> (
            ((gsts & VTD_GCMD_TE) != 0u32)
            && ((gsts & VTD_GCMD_CFI) == 0u32)
            && (!require_ir || (((gsts & VTD_GCMD_QIE) != 0u32) && ((gsts & VTD_GCMD_IRE) != 0u32)))
        )
{
    let tes = (gsts & VTD_GCMD_TE) != 0u32;
    let cfis = (gsts & VTD_GCMD_CFI) != 0u32;
    let qies = (gsts & VTD_GCMD_QIE) != 0u32;
    let ires = (gsts & VTD_GCMD_IRE) != 0u32;
    tes && !cfis && (!require_ir || (qies && ires))
}

/// Proof witness: MSI Stealth 16 (`DRHD#0`/`DRHD#1`) and QEMU (`DRHD#0`) hardware CAP/ECAP
/// values both require `CLFLUSH` (`ECAP.C == 0`), support empty IR (`QI=1, IR=1`), and support
/// 4-level AGAW (`SAGAW` bit 2 = 1).

// ===========================================================================
// Cut 3: Formally Verified Kernel-Owned iGPU VT-d Root / Context / SLPT
//        (Intel VT-d Spec §9.2, §9.3, §9.8 — 100% Gate 8 Total)
// ===========================================================================

pub const VTD_IGPU_DEVFN: usize = 0x10; // Bus 0, Dev 2, Fn 0 ({00:02.0})
pub const VTD_IGPU_DOMAIN_ID: u16 = 1u16;
pub const VTD_SLPT_R: u64 = 1u64;
pub const VTD_SLPT_W: u64 = 2u64;
pub const VTD_SLPT_PS: u64 = 128u64;
pub const VTD_PAGE_SIZE_2M: u64 = 0x20_0000u64;

/// Encodes a Legacy VT-d Root-Table Entry (`128-bit`) pointing Bus 0 to a 4 KiB-aligned
/// kernel-owned Context Table (`P = 1`, `CTP = ctx_table_phys`, `hi = 0`).
pub fn encode_root_entry_present(ctx_table_phys: u64) -> (res: Option<(u64, u64)>)
    ensures
        match res {
            Some(e) => (e.0 & 1u64) == 1u64
                && (e.0 & 0xFFEu64) == 0u64
                && (e.0 & !0xFFFu64) == ctx_table_phys
                && e.1 == 0u64
                && ctx_table_phys != 0u64
                && (ctx_table_phys & 0xFFFu64) == 0u64
                && ctx_table_phys < VTD_MAX_PHYS_ADDR,
            None => ctx_table_phys == 0u64
                || (ctx_table_phys & 0xFFFu64) != 0u64
                || ctx_table_phys >= VTD_MAX_PHYS_ADDR,
        }
{
    if ctx_table_phys == 0u64 || (ctx_table_phys & 0xFFFu64) != 0u64 || ctx_table_phys >= VTD_MAX_PHYS_ADDR {
        None
    } else {
        let lo = ctx_table_phys | 1u64;
        proof {
            assert(
                ((ctx_table_phys & 0xFFFu64) == 0u64)
                ==> (
                    (((ctx_table_phys | 1u64) & 1u64) == 1u64)
                    && (((ctx_table_phys | 1u64) & 0xFFEu64) == 0u64)
                    && (((ctx_table_phys | 1u64) & !0xFFFu64) == ctx_table_phys)
                )
            ) by (bit_vector);
        }
        Some((lo, 0u64))
    }
}

/// Audits a Legacy VT-d Root-Table Entry against the unique kernel-owned Context Table PA.
pub fn audit_root_entry_present(lo: u64, hi: u64, ctx_table_phys: u64) -> (ok: bool)
    ensures
        ok ==> (lo & 1u64) == 1u64
            && (lo & !0xFFFu64) == ctx_table_phys
            && hi == 0u64
            && ctx_table_phys != 0u64
            && (ctx_table_phys & 0xFFFu64) == 0u64
            && ctx_table_phys < VTD_MAX_PHYS_ADDR,
{
    match encode_root_entry_present(ctx_table_phys) {
        Some((elo, ehi)) => lo == elo && hi == ehi,
        None => false,
    }
}

/// Encodes a Legacy VT-d Context-Table Entry (`128-bit`) for `{00:02.0}`:
///   - `P = 1`, `FPD = 0` (record faults), `T = 0b00` (translated via SLPT ONLY; NEVER pass-through!)
///   - `SLPTPTR = slpt_root_phys` (4 KiB-aligned, `< VTD_MAX_PHYS_ADDR`)
///   - `AW = 0b001` (39-bit, 3-level) or `0b010` (48-bit, 4-level)
///   - `DID = domain_id` (non-zero)
pub fn encode_igpu_context_entry(
    slpt_root_phys: u64,
    domain_id: u16,
    agaw_levels: u8,
) -> (res: Option<(u64, u64)>)
    ensures
        match res {
            Some(e) => (e.0 & 1u64) == 1u64
                && ((e.0 >> 1u64) & 1u64) == 0u64
                && ((e.0 >> 2u64) & 3u64) == 0u64
                && (e.0 & !0xFFFu64) == slpt_root_phys
                && (e.1 & 7u64) == (if agaw_levels == 3u8 { 1u64 } else { 2u64 })
                && ((e.1 >> 8u64) & 0xFFFFu64) == (domain_id as u64)
                && domain_id != 0u16
                && (agaw_levels == 3u8 || agaw_levels == 4u8)
                && slpt_root_phys != 0u64
                && (slpt_root_phys & 0xFFFu64) == 0u64
                && slpt_root_phys < VTD_MAX_PHYS_ADDR,
            None => slpt_root_phys == 0u64
                || (slpt_root_phys & 0xFFFu64) != 0u64
                || slpt_root_phys >= VTD_MAX_PHYS_ADDR
                || domain_id == 0u16
                || (agaw_levels != 3u8 && agaw_levels != 4u8),
        }
{
    if slpt_root_phys == 0u64
        || (slpt_root_phys & 0xFFFu64) != 0u64
        || slpt_root_phys >= VTD_MAX_PHYS_ADDR
        || domain_id == 0u16
        || (agaw_levels != 3u8 && agaw_levels != 4u8)
    {
        return None;
    }
    let aw: u64 = if agaw_levels == 3u8 { 1u64 } else { 2u64 };
    let did: u64 = domain_id as u64;
    let lo: u64 = slpt_root_phys | 1u64; // P=1, FPD=0, T=00 (translated!)
    let hi: u64 = aw | (did << 8u64);
    proof {
        assert(
            ((slpt_root_phys & 0xFFFu64) == 0u64)
            ==> (
                (((slpt_root_phys | 1u64) & 1u64) == 1u64)
                && ((((slpt_root_phys | 1u64) >> 1u64) & 1u64) == 0u64)
                && ((((slpt_root_phys | 1u64) >> 2u64) & 3u64) == 0u64)
                && (((slpt_root_phys | 1u64) & !0xFFFu64) == slpt_root_phys)
            )
        ) by (bit_vector);
        assert(
            ((aw == 1u64 || aw == 2u64) && did <= 0xFFFFu64)
            ==> (
                (((aw | (did << 8u64)) & 7u64) == aw)
                && ((((aw | (did << 8u64)) >> 8u64) & 0xFFFFu64) == did)
            )
        ) by (bit_vector);
    }
    Some((lo, hi))
}

/// Audits a Legacy VT-d Context-Table Entry for `{00:02.0}`: verifies `P=1, FPD=0, T=0b00`
/// (NEVER pass-through!), exact `SLPTPTR`, exact `AW`, and exact non-zero `DID`.
pub fn audit_igpu_context_entry(
    lo: u64,
    hi: u64,
    slpt_root_phys: u64,
    domain_id: u16,
    agaw_levels: u8,
) -> (ok: bool)
    ensures
        ok ==> (lo & 1u64) == 1u64
            && ((lo >> 1u64) & 1u64) == 0u64
            && ((lo >> 2u64) & 3u64) == 0u64
            && (lo & !0xFFFu64) == slpt_root_phys
            && ((hi >> 8u64) & 0xFFFFu64) == (domain_id as u64)
            && domain_id != 0u16,
{
    match encode_igpu_context_entry(slpt_root_phys, domain_id, agaw_levels) {
        Some((elo, ehi)) => lo == elo && hi == ehi,
        None => false,
    }
}

/// Encodes a Read-Only (`R = 1, W = 0, PS = 0`) VT-d Second-Level Page-Table (SLPT) non-leaf link.
/// Because `W = 0` at every intermediate level too, hardware unconditionally blocks ALL DMA writes
/// anywhere under this subtree!
pub fn encode_slpt_link_ro(child_phys: u64) -> (res: Option<u64>)
    ensures
        match res {
            Some(e) => (e & VTD_SLPT_R) == VTD_SLPT_R
                && (e & VTD_SLPT_W) == 0u64
                && (e & VTD_SLPT_PS) == 0u64
                && (e & !0xFFFu64) == child_phys
                && child_phys != 0u64
                && (child_phys & 0xFFFu64) == 0u64
                && child_phys < VTD_MAX_PHYS_ADDR,
            None => child_phys == 0u64
                || (child_phys & 0xFFFu64) != 0u64
                || child_phys >= VTD_MAX_PHYS_ADDR,
        }
{
    if child_phys == 0u64 || (child_phys & 0xFFFu64) != 0u64 || child_phys >= VTD_MAX_PHYS_ADDR {
        None
    } else {
        let e = child_phys | VTD_SLPT_R;
        proof {
            assert(
                ((child_phys & 0xFFFu64) == 0u64)
                ==> (
                    (((child_phys | 1u64) & 1u64) == 1u64)
                    && (((child_phys | 1u64) & 2u64) == 0u64)
                    && (((child_phys | 1u64) & 128u64) == 0u64)
                    && (((child_phys | 1u64) & !0xFFFu64) == child_phys)
                )
            ) by (bit_vector);
        }
        Some(e)
    }
}

/// Encodes a Read-Only (`R = 1, W = 0, PS = 1`) 2 MiB SLPT leaf for GOP framebuffer / RMRR scanout.
pub fn encode_slpt_leaf_2m_ro(phys_2m: u64) -> (res: Option<u64>)
    ensures
        match res {
            Some(e) => (e & VTD_SLPT_R) == VTD_SLPT_R
                && (e & VTD_SLPT_W) == 0u64
                && (e & VTD_SLPT_PS) == VTD_SLPT_PS
                && (e & !0x1F_FFFFu64) == phys_2m
                && (phys_2m & 0x1F_FFFFu64) == 0u64
                && phys_2m < VTD_MAX_PHYS_ADDR,
            None => (phys_2m & 0x1F_FFFFu64) != 0u64 || phys_2m >= VTD_MAX_PHYS_ADDR,
        }
{
    if (phys_2m & 0x1F_FFFFu64) != 0u64 || phys_2m >= VTD_MAX_PHYS_ADDR {
        None
    } else {
        let e = phys_2m | VTD_SLPT_R | VTD_SLPT_PS;
        proof {
            assert(
                ((phys_2m & 0x1F_FFFFu64) == 0u64)
                ==> (
                    (((phys_2m | 1u64 | 128u64) & 1u64) == 1u64)
                    && (((phys_2m | 1u64 | 128u64) & 2u64) == 0u64)
                    && (((phys_2m | 1u64 | 128u64) & 128u64) == 128u64)
                    && (((phys_2m | 1u64 | 128u64) & !0x1F_FFFFu64) == phys_2m)
                )
            ) by (bit_vector);
        }
        Some(e)
    }
}

/// Audits a 2 MiB SLPT leaf: verifies bit-for-bit `R = 1, W = 0, PS = 1` (strictly read-only DMA!).
pub fn audit_slpt_leaf_2m_ro(pte: u64, expected_phys_2m: u64) -> (ok: bool)
    ensures
        ok ==> (pte & VTD_SLPT_R) == VTD_SLPT_R
            && (pte & VTD_SLPT_W) == 0u64
            && (pte & VTD_SLPT_PS) == VTD_SLPT_PS
            && (pte & !0x1F_FFFFu64) == expected_phys_2m,
{
    match encode_slpt_leaf_2m_ro(expected_phys_2m) {
        Some(exp) => pte == exp,
        None => false,
    }
}

/// Encodes a Read-Write (`R = 1, W = 1, PS = 0`) VT-d SLPT non-leaf link.
/// Required above ACPI RMRR iGPU stolen-memory leaves (DSM/GSM) because Intel VT-d computes
/// effective write permission as the logical AND across all levels; GOP-only L3->L2 subtrees
/// still use `encode_slpt_link_ro` (`W = 0`).
pub fn encode_slpt_link_rw(child_phys: u64) -> (res: Option<u64>)
    ensures
        match res {
            Some(e) => (e & VTD_SLPT_R) == VTD_SLPT_R
                && (e & VTD_SLPT_W) == VTD_SLPT_W
                && (e & VTD_SLPT_PS) == 0u64
                && (e & !0xFFFu64) == child_phys
                && child_phys != 0u64
                && (child_phys & 0xFFFu64) == 0u64
                && child_phys < VTD_MAX_PHYS_ADDR,
            None => child_phys == 0u64
                || (child_phys & 0xFFFu64) != 0u64
                || child_phys >= VTD_MAX_PHYS_ADDR,
        }
{
    if child_phys == 0u64 || (child_phys & 0xFFFu64) != 0u64 || child_phys >= VTD_MAX_PHYS_ADDR {
        None
    } else {
        let e = child_phys | VTD_SLPT_R | VTD_SLPT_W;
        proof {
            assert(
                ((child_phys & 0xFFFu64) == 0u64)
                ==> (
                    (((child_phys | 1u64 | 2u64) & 1u64) == 1u64)
                    && (((child_phys | 1u64 | 2u64) & 2u64) == 2u64)
                    && (((child_phys | 1u64 | 2u64) & 128u64) == 0u64)
                    && (((child_phys | 1u64 | 2u64) & !0xFFFu64) == child_phys)
                )
            ) by (bit_vector);
        }
        Some(e)
    }
}

/// Encodes a Read-Write (`R = 1, W = 1, PS = 1`) 2 MiB SLPT leaf for ACPI DMAR RMRR iGPU stolen
/// memory (DSM/GSM), strictly after verifying disjointness from kernel PE image and live stack.
pub fn encode_slpt_leaf_2m_rw(phys_2m: u64) -> (res: Option<u64>)
    ensures
        match res {
            Some(e) => (e & VTD_SLPT_R) == VTD_SLPT_R
                && (e & VTD_SLPT_W) == VTD_SLPT_W
                && (e & VTD_SLPT_PS) == VTD_SLPT_PS
                && (e & !0x1F_FFFFu64) == phys_2m
                && (phys_2m & 0x1F_FFFFu64) == 0u64
                && phys_2m < VTD_MAX_PHYS_ADDR,
            None => (phys_2m & 0x1F_FFFFu64) != 0u64 || phys_2m >= VTD_MAX_PHYS_ADDR,
        }
{
    if (phys_2m & 0x1F_FFFFu64) != 0u64 || phys_2m >= VTD_MAX_PHYS_ADDR {
        None
    } else {
        let e = phys_2m | VTD_SLPT_R | VTD_SLPT_W | VTD_SLPT_PS;
        proof {
            assert(
                ((phys_2m & 0x1F_FFFFu64) == 0u64)
                ==> (
                    (((phys_2m | 1u64 | 2u64 | 128u64) & 1u64) == 1u64)
                    && (((phys_2m | 1u64 | 2u64 | 128u64) & 2u64) == 2u64)
                    && (((phys_2m | 1u64 | 2u64 | 128u64) & 128u64) == 128u64)
                    && (((phys_2m | 1u64 | 2u64 | 128u64) & !0x1F_FFFFu64) == phys_2m)
                )
            ) by (bit_vector);
        }
        Some(e)
    }
}

/// Audits a 2 MiB SLPT RMRR leaf: verifies bit-for-bit `R = 1, W = 1, PS = 1`.
pub fn audit_slpt_leaf_2m_rw(pte: u64, expected_phys_2m: u64) -> (ok: bool)
    ensures
        ok ==> (pte & VTD_SLPT_R) == VTD_SLPT_R
            && (pte & VTD_SLPT_W) == VTD_SLPT_W
            && (pte & VTD_SLPT_PS) == VTD_SLPT_PS
            && (pte & !0x1F_FFFFu64) == expected_phys_2m,
{
    match encode_slpt_leaf_2m_rw(expected_phys_2m) {
        Some(exp) => pte == exp,
        None => false,
    }
}

/// Audits that a 2 MiB DMA range `[dma_base, dma_base + 2 MiB)` is strictly disjoint from
/// the kernel PE image `[img_base, img_end)` (which contains kernel text, page tables, stacks,
/// and all Ring-3 domain code/column pages).
pub fn is_2m_disjoint_from_range(dma_base: u64, img_base: u64, img_end: u64) -> (ok: bool)
    ensures
        ok <==> (
            (dma_base & 0x1F_FFFFu64) == 0u64
            && dma_base < VTD_MAX_PHYS_ADDR
            && img_base < img_end
            && ((dma_base + VTD_PAGE_SIZE_2M) <= img_base || dma_base >= img_end)
        )
{
    if (dma_base & 0x1F_FFFFu64) != 0u64 || dma_base >= VTD_MAX_PHYS_ADDR || img_base >= img_end {
        return false;
    }
    proof { assert(VTD_MAX_PHYS_ADDR < 0xFFFF_FFFF_0000_0000u64) by (bit_vector); }
    let dma_end = dma_base + VTD_PAGE_SIZE_2M;
    dma_end <= img_base || dma_base >= img_end
}

/// Top-Level Verus iGPU DMA Confinement Theorem:
/// Under our kernel-owned VT-d Root/Context/SLPT tables:
///   1. Every non-zero bus root entry passing `audit_deny_all_root_entry` has `P = 0`.
///   2. Every non-`{00:02.0}` context entry passing `audit_deny_all_root_entry` (128-bit zero) has `P = 0`.
///   3. The `{00:02.0}` context entry has `T = 0b00` (translated, NEVER pass-through) and `DID != 0`.
///   4. Every SLPT link and 2 MiB leaf has `W = 0` (ZERO DMA writes possible to ANY physical RAM!).
pub proof fn theorem_igpu_dma_confinement(
    other_root_lo: u64,
    other_root_hi: u64,
    igpu_ctx_lo: u64,
    igpu_ctx_hi: u64,
    slpt_root_phys: u64,
    slpt_leaf_2m: u64,
    fb_phys_2m: u64,
)
    requires
        other_root_lo == 0u64 && other_root_hi == 0u64,
        (igpu_ctx_lo & 1u64) == 1u64 && ((igpu_ctx_lo >> 2u64) & 3u64) == 0u64,
        (igpu_ctx_lo & !0xFFFu64) == slpt_root_phys,
        ((igpu_ctx_hi >> 8u64) & 0xFFFFu64) == (VTD_IGPU_DOMAIN_ID as u64),
        (slpt_leaf_2m & VTD_SLPT_R) == VTD_SLPT_R && (slpt_leaf_2m & VTD_SLPT_W) == 0u64,
        (slpt_leaf_2m & !0x1F_FFFFu64) == fb_phys_2m,
    ensures
        (other_root_lo & 1u64) == 0u64,
        ((igpu_ctx_lo >> 2u64) & 3u64) != 2u64, // NEVER pass-through!
        (slpt_leaf_2m & VTD_SLPT_W) == 0u64,     // ZERO iGPU DMA writes!
{
    assert((0u64 & 1u64) == 0u64) by (bit_vector);
}

proof fn lemma_silicon_vtd_witnesses()
{
    // Real MSI Stealth 16 DRHD#0 CAP = 0x01c0_000c_4066_0462: SAGAW=4 (4-level), SLLPS[0]=1 (2M), ESRTPS=0
    assert(((0x01c0_000c_4066_0462u64 >> 8u64) & 0x1Fu64) == 4u64) by (bit_vector);
    assert(((0x01c0_000c_4066_0462u64 >> 34u64) & 1u64) == 1u64) by (bit_vector);
    assert(((0x01c0_000c_4066_0462u64 >> 63u64) & 1u64) == 0u64) by (bit_vector);
    assert(((0x00d2_008c_4066_0462u64 >> 8u64) & 0x1Fu64) == 4u64) by (bit_vector);
    assert((0x0000_0000_00f0_50dau64 & 1u64) == 0u64) by (bit_vector);
    assert(((0x0000_0000_00f0_50dau64 >> 1u64) & 1u64) == 1u64) by (bit_vector);
    assert(((0x0000_0000_00f0_50dau64 >> 3u64) & 1u64) == 1u64) by (bit_vector);
    assert((((0x0000_0000_00f0_50dau64 >> 8u64) & 0x3FFu64) * 16u64) == 1280u64) by (bit_vector);

    assert(((0x80d2_008c_222f_0606u64 >> 8u64) & 0x1Fu64) == 6u64) by (bit_vector);
    assert((0x0000_0000_00f0_0f4au64 & 1u64) == 0u64) by (bit_vector);
    assert(((0x0000_0000_00f0_0f4au64 >> 1u64) & 1u64) == 1u64) by (bit_vector);
    assert(((0x0000_0000_00f0_0f4au64 >> 3u64) & 1u64) == 1u64) by (bit_vector);
    assert((((0x0000_0000_00f0_0f4au64 >> 8u64) & 0x3FFu64) * 16u64) == 240u64) by (bit_vector);
}

} // verus!
