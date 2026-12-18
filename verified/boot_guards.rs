//! CreateOS v2 — Formally Verified Boot CPU Guards, T8 Control-Reg Pin,
//! GDT/TSS/IDT/LAPIC Encoders, Rate-Agnostic Rational Beat Clock,
//! Ring-3 Exit Classifier, Torn-Column State Machine, and Quarantine Logic.
//!
//! 100% Verus-proved `#![no_std]` pure Rust:
//!   - ZERO `unsafe`, ZERO `assume`, ZERO `external_body`, ZERO floats
//!   - 100% Gate 8 total public API (ZERO `requires` on any `pub` exec fn)

#![no_std]

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// 1. Hardware Control Register Bits & Boot CPU Guards [Intel SDM Vol. 3A]
// ---------------------------------------------------------------------------
pub const CR0_PE: u64 = 1u64 << 0;
pub const CR0_MP: u64 = 1u64 << 1;
pub const CR0_EM: u64 = 1u64 << 2;
pub const CR0_TS: u64 = 1u64 << 3;
pub const CR0_NE: u64 = 1u64 << 5;
pub const CR0_WP: u64 = 1u64 << 16;
pub const CR0_NW: u64 = 1u64 << 29;
pub const CR0_CD: u64 = 1u64 << 30;
pub const CR0_PG: u64 = 1u64 << 31;

pub const CR4_TSD: u64 = 1u64 << 2;
pub const CR4_PAE: u64 = 1u64 << 5;
pub const CR4_PGE: u64 = 1u64 << 7;
pub const CR4_PCE: u64 = 1u64 << 8;
pub const CR4_OSFXSR: u64 = 1u64 << 9;
pub const CR4_OSXMMEXCPT: u64 = 1u64 << 10;
pub const CR4_UMIP: u64 = 1u64 << 11;
pub const CR4_LA57: u64 = 1u64 << 12;
pub const CR4_VMXE: u64 = 1u64 << 13;
pub const CR4_SMXE: u64 = 1u64 << 14;
pub const CR4_FSGSBASE: u64 = 1u64 << 16;
pub const CR4_PCIDE: u64 = 1u64 << 17;
pub const CR4_OSXSAVE: u64 = 1u64 << 18;
pub const CR4_SMEP: u64 = 1u64 << 20;
pub const CR4_SMAP: u64 = 1u64 << 21;
pub const CR4_CET: u64 = 1u64 << 23;
pub const CR4_PKS: u64 = 1u64 << 24;
pub const CR4_FRED: u64 = 1u64 << 32;

pub const EFER_SCE: u64 = 1u64 << 0;
pub const EFER_LME: u64 = 1u64 << 8;
pub const EFER_LMA: u64 = 1u64 << 10;
pub const EFER_NXE: u64 = 1u64 << 11;

/// MXCSR: all 6 FP exceptions masked (0x1F80) + FTZ (bit 15 = 0x8000) + DAZ (bit 6 = 0x0040).
/// [Manual: Intel SDM Vol. 1 Table 10-1; Decision #3: FTZ/DAZ ON from Day 1]
pub const MXCSR_CREATEOS_V2: u32 = 0x9FC0u32;

/// Sealed 7-entry GDT selectors (limit = 55 bytes = 7 * 8 - 1):
///   slot 0 (0x00): Null
///   slot 1 (0x08): Ring-0 64-bit Code
///   slot 2 (0x10): Ring-0 64-bit Data
///   slot 3..4 (0x18): 16-byte 64-bit Available TSS
///   slot 5 (0x28 | RPL3 = 0x2B): Ring-3 64-bit Data
///   slot 6 (0x30 | RPL3 = 0x33): Ring-3 64-bit Code
pub const GDT_KERNEL_CS: u16 = 0x08;
pub const GDT_KERNEL_DS: u16 = 0x10;
pub const GDT_TSS_SEL: u16 = 0x18;
pub const GDT_USER_DS: u16 = 0x2B;
pub const GDT_USER_CS: u16 = 0x33;
pub const GDT_SEALED_SLOTS: usize = 7;
pub const GDT_SEALED_LIMIT: u16 = 55;
pub const GDT_MAX_SLOTS: usize = 32;

pub const VEC_BEAT_TIMER: u8 = 0x40;
pub const VEC_SPURIOUS: u8 = 0xFF;

pub const QUARANTINE_THRESHOLD: u8 = 3;

/// Canonical Ring-3 Exit-by-Fault sentinel address (512 GiB = PML4[1], always unmapped).
pub const RING3_EXIT_GUARD_VA: u64 = 0x0000_0080_0000_0000u64;
/// Exact x86-64 #PF error code for Ring-3 instruction fetch of an unmapped guard page:
/// P=0 (bit 0), W/R=0 (bit 1), U/S=1 (bit 2), RSVD=0 (bit 3), I/D=1 (bit 4) => 0x14.
pub const PF_EXIT_EXACT_ERR: u64 = 0x14u64;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum BootGuardErr {
    Cr0NotPagedOrProtected,
    Cr4UnsupportedLA57,
    Cr4UnsupportedPCIDE,
    Cr4UnsupportedCET,
    Cr4UnsupportedPKS,
    Cr4UnsupportedFRED,
    EferNotLongMode,
    MissingInvariantTscOnBareMetal,
    MissingTscDeadlineOnBareMetal,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum TimerMode {
    TscDeadline,
    LapicOneShotVmFallback,
}

/// Validates UEFI handoff CPU registers & timer capabilities.
/// On bare metal (`!is_hypervisor`), strictly requires Invariant TSC + TSC-Deadline.
/// On VMs (`is_hypervisor`), permits LAPIC One-Shot fallback when QEMU TCG lacks TSC-Deadline.
#[inline(never)]
pub fn check_boot_cpu_guards(
    cr0: u64,
    cr4: u64,
    efer: u64,
    has_inv_tsc: bool,
    has_tsc_deadline: bool,
    is_hypervisor: bool,
) -> (res: Result<TimerMode, BootGuardErr>)
    ensures
        match res {
            Ok(mode) => {
                &&& (cr0 & CR0_PE) != 0
                &&& (cr0 & CR0_PG) != 0
                &&& (cr4 & CR4_LA57) == 0
                &&& (cr4 & CR4_PCIDE) == 0
                &&& (cr4 & CR4_CET) == 0
                &&& (cr4 & CR4_PKS) == 0
                &&& (cr4 & CR4_FRED) == 0
                &&& (efer & EFER_LME) != 0
                &&& (efer & EFER_LMA) != 0
                &&& (!is_hypervisor ==> (has_inv_tsc && has_tsc_deadline && mode == TimerMode::TscDeadline))
                &&& (mode == TimerMode::TscDeadline ==> has_tsc_deadline)
                &&& (mode == TimerMode::LapicOneShotVmFallback ==> (is_hypervisor && !has_tsc_deadline))
            }
            Err(_) => true,
        }
{
    if (cr0 & CR0_PE) == 0 || (cr0 & CR0_PG) == 0 {
        return Err(BootGuardErr::Cr0NotPagedOrProtected);
    }
    if (cr4 & CR4_LA57) != 0 {
        return Err(BootGuardErr::Cr4UnsupportedLA57);
    }
    if (cr4 & CR4_PCIDE) != 0 {
        return Err(BootGuardErr::Cr4UnsupportedPCIDE);
    }
    if (cr4 & CR4_CET) != 0 {
        return Err(BootGuardErr::Cr4UnsupportedCET);
    }
    if (cr4 & CR4_PKS) != 0 {
        return Err(BootGuardErr::Cr4UnsupportedPKS);
    }
    if (cr4 & CR4_FRED) != 0 {
        return Err(BootGuardErr::Cr4UnsupportedFRED);
    }
    if (efer & EFER_LME) == 0 || (efer & EFER_LMA) == 0 {
        return Err(BootGuardErr::EferNotLongMode);
    }
    if !is_hypervisor {
        if !has_inv_tsc {
            return Err(BootGuardErr::MissingInvariantTscOnBareMetal);
        }
        if !has_tsc_deadline {
            return Err(BootGuardErr::MissingTscDeadlineOnBareMetal);
        }
        return Ok(TimerMode::TscDeadline);
    }
    if has_tsc_deadline {
        Ok(TimerMode::TscDeadline)
    } else {
        Ok(TimerMode::LapicOneShotVmFallback)
    }
}

/// Whole-register T8 control register pin (total, 0 `requires`).
/// Computes exact sealed `(CR0, CR4, EFER)` values:
/// - `CR0`: preserves `PE, PG`; sets `WP=1, MP=1, NE=1`, clears `NW=0, CD=0`.
///   - When `!allow_avx2`: pins `EM=1, TS=1` (hardware traps any SSE/x87/AVX as `#UD`/`#NM`).
///   - When `allow_avx2`: clears `EM=0, TS=0`.
/// - `CR4`: pins `PAE=1, TSD=1` (blocks Ring-3 RDTSC/RDTSCP), clears `PGE=0` (KPTI),
///   `PCE=0` (blocks Ring-3 RDPMC), `VMXE=0, SMXE=0, FSGSBASE=0, LA57=0, PCIDE=0, CET=0, PKS=0, FRED=0`;
///   enables `SMEP`/`SMAP`/`UMIP` iff supported by CPUID;
///   pins `OSFXSR/OSXMMEXCPT/OSXSAVE` to `0` when `!allow_avx2`, or `1` when `allow_avx2`.
/// - `EFER`: preserves `LME, LMA`; sets `NXE=1`; clears `SCE=0` (disables SYSCALL/SYSRET).
pub fn compute_t8_control_regs(
    cr0: u64,
    cr4: u64,
    efer: u64,
    has_smep: bool,
    has_smap: bool,
    has_umip: bool,
    allow_avx2: bool,
) -> (res: Result<(u64, u64, u64), BootGuardErr>)
    ensures
        match res {
            Ok(out) => {
                // CR0 invariants
                &&& (out.0 & CR0_PE) != 0
                &&& (out.0 & CR0_PG) != 0
                &&& (out.0 & CR0_WP) != 0
                &&& (out.0 & CR0_MP) != 0
                &&& (out.0 & CR0_NE) != 0
                &&& (out.0 & CR0_NW) == 0
                &&& (out.0 & CR0_CD) == 0
                &&& (!allow_avx2 ==> ((out.0 & CR0_EM) != 0 && (out.0 & CR0_TS) != 0))
                &&& (allow_avx2 ==> ((out.0 & CR0_EM) == 0 && (out.0 & CR0_TS) == 0))
                // CR4 invariants
                &&& (out.1 & CR4_PAE) != 0
                &&& (out.1 & CR4_TSD) != 0
                &&& (out.1 & CR4_PGE) == 0
                &&& (out.1 & CR4_PCE) == 0
                &&& (out.1 & CR4_VMXE) == 0
                &&& (out.1 & CR4_SMXE) == 0
                &&& (out.1 & CR4_FSGSBASE) == 0
                &&& (out.1 & CR4_LA57) == 0
                &&& (out.1 & CR4_PCIDE) == 0
                &&& (out.1 & CR4_CET) == 0
                &&& (out.1 & CR4_PKS) == 0
                &&& (out.1 & CR4_FRED) == 0
                &&& (((out.1 & CR4_SMEP) != 0) == has_smep)
                &&& (((out.1 & CR4_SMAP) != 0) == has_smap)
                &&& (((out.1 & CR4_UMIP) != 0) == has_umip)
                &&& (!allow_avx2 ==> (
                    (out.1 & CR4_OSFXSR) == 0
                    && (out.1 & CR4_OSXMMEXCPT) == 0
                    && (out.1 & CR4_OSXSAVE) == 0
                ))
                &&& (allow_avx2 ==> (
                    (out.1 & CR4_OSFXSR) != 0
                    && (out.1 & CR4_OSXMMEXCPT) != 0
                    && (out.1 & CR4_OSXSAVE) != 0
                ))
                // EFER invariants
                &&& (out.2 & EFER_LME) != 0
                &&& (out.2 & EFER_LMA) != 0
                &&& (out.2 & EFER_NXE) != 0
                &&& (out.2 & EFER_SCE) == 0
            }
            Err(_) => true,
        }
{
    if (cr0 & CR0_PE) == 0 || (cr0 & CR0_PG) == 0 {
        return Err(BootGuardErr::Cr0NotPagedOrProtected);
    }
    if (cr4 & CR4_LA57) != 0 {
        return Err(BootGuardErr::Cr4UnsupportedLA57);
    }
    if (cr4 & CR4_PCIDE) != 0 {
        return Err(BootGuardErr::Cr4UnsupportedPCIDE);
    }
    if (cr4 & CR4_CET) != 0 {
        return Err(BootGuardErr::Cr4UnsupportedCET);
    }
    if (cr4 & CR4_PKS) != 0 {
        return Err(BootGuardErr::Cr4UnsupportedPKS);
    }
    if (cr4 & CR4_FRED) != 0 {
        return Err(BootGuardErr::Cr4UnsupportedFRED);
    }
    if (efer & EFER_LME) == 0 || (efer & EFER_LMA) == 0 {
        return Err(BootGuardErr::EferNotLongMode);
    }

    let cr0_base = (cr0 & !(CR0_EM | CR0_TS | CR0_NW | CR0_CD)) | CR0_WP | CR0_MP | CR0_NE;
    let new_cr0 = if allow_avx2 {
        cr0_base
    } else {
        cr0_base | CR0_EM | CR0_TS
    };

    let cr4_clear = CR4_PGE
        | CR4_PCE
        | CR4_OSFXSR
        | CR4_OSXMMEXCPT
        | CR4_UMIP
        | CR4_LA57
        | CR4_VMXE
        | CR4_SMXE
        | CR4_FSGSBASE
        | CR4_PCIDE
        | CR4_OSXSAVE
        | CR4_SMEP
        | CR4_SMAP
        | CR4_CET
        | CR4_PKS
        | CR4_FRED;
    let smep_bit = if has_smep { CR4_SMEP } else { 0u64 };
    let smap_bit = if has_smap { CR4_SMAP } else { 0u64 };
    let umip_bit = if has_umip { CR4_UMIP } else { 0u64 };
    let simd_bits = if allow_avx2 { CR4_OSFXSR | CR4_OSXMMEXCPT | CR4_OSXSAVE } else { 0u64 };
    let new_cr4 = (cr4 & !cr4_clear) | CR4_PAE | CR4_TSD | smep_bit | smap_bit | umip_bit | simd_bits;

    let new_efer = (efer & !EFER_SCE) | EFER_NXE;

    assert(
        (new_cr0 & CR0_PE) != 0
        && (new_cr0 & CR0_PG) != 0
        && (new_cr0 & CR0_WP) != 0
        && (new_cr0 & CR0_MP) != 0
        && (new_cr0 & CR0_NE) != 0
        && (new_cr0 & CR0_NW) == 0
        && (new_cr0 & CR0_CD) == 0
        && (!allow_avx2 ==> ((new_cr0 & CR0_EM) != 0 && (new_cr0 & CR0_TS) != 0))
        && (allow_avx2 ==> ((new_cr0 & CR0_EM) == 0 && (new_cr0 & CR0_TS) == 0))
    ) by (bit_vector)
        requires
            (cr0 & CR0_PE) != 0,
            (cr0 & CR0_PG) != 0,
            cr0_base == (((cr0 & !(CR0_EM | CR0_TS | CR0_NW | CR0_CD)) | CR0_WP | CR0_MP | CR0_NE)),
            allow_avx2 ==> (new_cr0 == cr0_base),
            !allow_avx2 ==> (new_cr0 == (cr0_base | CR0_EM | CR0_TS));

    assert(
        (new_cr4 & CR4_PAE) != 0
        && (new_cr4 & CR4_TSD) != 0
        && (new_cr4 & CR4_PGE) == 0
        && (new_cr4 & CR4_PCE) == 0
        && (new_cr4 & CR4_VMXE) == 0
        && (new_cr4 & CR4_SMXE) == 0
        && (new_cr4 & CR4_FSGSBASE) == 0
        && (new_cr4 & CR4_LA57) == 0
        && (new_cr4 & CR4_PCIDE) == 0
        && (new_cr4 & CR4_CET) == 0
        && (new_cr4 & CR4_PKS) == 0
        && (new_cr4 & CR4_FRED) == 0
        && (((new_cr4 & CR4_SMEP) != 0) == has_smep)
        && (((new_cr4 & CR4_SMAP) != 0) == has_smap)
        && (((new_cr4 & CR4_UMIP) != 0) == has_umip)
        && (!allow_avx2 ==> (
            (new_cr4 & CR4_OSFXSR) == 0
            && (new_cr4 & CR4_OSXMMEXCPT) == 0
            && (new_cr4 & CR4_OSXSAVE) == 0
        ))
        && (allow_avx2 ==> (
            (new_cr4 & CR4_OSFXSR) != 0
            && (new_cr4 & CR4_OSXMMEXCPT) != 0
            && (new_cr4 & CR4_OSXSAVE) != 0
        ))
    ) by (bit_vector)
        requires
            cr4_clear == (CR4_PGE | CR4_PCE | CR4_OSFXSR | CR4_OSXMMEXCPT | CR4_UMIP
                | CR4_LA57 | CR4_VMXE | CR4_SMXE | CR4_FSGSBASE | CR4_PCIDE
                | CR4_OSXSAVE | CR4_SMEP | CR4_SMAP | CR4_CET | CR4_PKS | CR4_FRED),
            has_smep ==> (smep_bit == CR4_SMEP),
            !has_smep ==> (smep_bit == 0u64),
            has_smap ==> (smap_bit == CR4_SMAP),
            !has_smap ==> (smap_bit == 0u64),
            has_umip ==> (umip_bit == CR4_UMIP),
            !has_umip ==> (umip_bit == 0u64),
            allow_avx2 ==> (simd_bits == (CR4_OSFXSR | CR4_OSXMMEXCPT | CR4_OSXSAVE)),
            !allow_avx2 ==> (simd_bits == 0u64),
            new_cr4 == (((cr4 & !cr4_clear) | CR4_PAE | CR4_TSD | smep_bit | smap_bit | umip_bit | simd_bits));

    assert(
        (new_efer & EFER_LME) != 0
        && (new_efer & EFER_LMA) != 0
        && (new_efer & EFER_NXE) != 0
        && (new_efer & EFER_SCE) == 0
    ) by (bit_vector)
        requires
            (efer & EFER_LME) != 0,
            (efer & EFER_LMA) != 0,
            new_efer == ((efer & !EFER_SCE) | EFER_NXE);

    Ok((new_cr0, new_cr4, new_efer))
}

/// Legacy M2a control-reg helper, now 100% total (0 `requires`).
pub fn compute_m2a_control_regs(
    cr0: u64,
    cr4: u64,
    efer: u64,
) -> (res: Result<(u64, u64, u64), BootGuardErr>)
    ensures
        match res {
            Ok(out) => {
                &&& (out.0 & CR0_PE) != 0
                &&& (out.0 & CR0_PG) != 0
                &&& (out.0 & CR0_NE) != 0
                &&& (out.0 & CR0_EM) == 0
                &&& (out.0 & CR0_TS) == 0
                &&& (out.0 & CR0_NW) == 0
                &&& (out.0 & CR0_CD) == 0
                &&& (((cr0 & CR0_WP) != 0) ==> ((out.0 & CR0_WP) != 0))
                &&& (out.1 & CR4_PGE) == 0
                &&& (out.1 & CR4_OSFXSR) != 0
                &&& (out.1 & CR4_OSXMMEXCPT) != 0
                &&& (out.1 & CR4_LA57) == 0
                &&& (out.1 & CR4_PCIDE) == 0
                &&& (out.1 & CR4_CET) == 0
                &&& (out.1 & CR4_PKS) == 0
                &&& (out.1 & CR4_FRED) == 0
                &&& (out.2 & EFER_LME) != 0
                &&& (out.2 & EFER_LMA) != 0
                &&& (out.2 & EFER_NXE) != 0
            }
            Err(_) => true,
        }
{
    if (cr0 & CR0_PE) == 0 || (cr0 & CR0_PG) == 0 {
        return Err(BootGuardErr::Cr0NotPagedOrProtected);
    }
    if (cr4 & CR4_LA57) != 0 {
        return Err(BootGuardErr::Cr4UnsupportedLA57);
    }
    if (cr4 & CR4_PCIDE) != 0 {
        return Err(BootGuardErr::Cr4UnsupportedPCIDE);
    }
    if (cr4 & CR4_CET) != 0 {
        return Err(BootGuardErr::Cr4UnsupportedCET);
    }
    if (cr4 & CR4_PKS) != 0 {
        return Err(BootGuardErr::Cr4UnsupportedPKS);
    }
    if (cr4 & CR4_FRED) != 0 {
        return Err(BootGuardErr::Cr4UnsupportedFRED);
    }
    if (efer & EFER_LME) == 0 || (efer & EFER_LMA) == 0 {
        return Err(BootGuardErr::EferNotLongMode);
    }

    let clear_cr0 = !(CR0_EM | CR0_TS | CR0_NW | CR0_CD);
    let new_cr0 = (cr0 & clear_cr0) | CR0_NE;
    let new_cr4 = (cr4 & !CR4_PGE) | CR4_OSFXSR | CR4_OSXMMEXCPT;
    let new_efer = efer | EFER_NXE;
    assert(
        (new_cr0 & CR0_PE) != 0
        && (new_cr0 & CR0_PG) != 0
        && (new_cr0 & CR0_NE) != 0
        && (new_cr0 & CR0_EM) == 0
        && (new_cr0 & CR0_TS) == 0
        && (new_cr0 & CR0_NW) == 0
        && (new_cr0 & CR0_CD) == 0
        && (((cr0 & CR0_WP) != 0) ==> ((new_cr0 & CR0_WP) != 0))
    ) by (bit_vector)
        requires
            (cr0 & CR0_PE) != 0,
            (cr0 & CR0_PG) != 0,
            new_cr0 == ((cr0 & !(CR0_EM | CR0_TS | CR0_NW | CR0_CD)) | CR0_NE);

    assert(
        (new_cr4 & CR4_PGE) == 0
        && (new_cr4 & CR4_OSFXSR) != 0
        && (new_cr4 & CR4_OSXMMEXCPT) != 0
        && (new_cr4 & CR4_LA57) == 0
        && (new_cr4 & CR4_PCIDE) == 0
        && (new_cr4 & CR4_CET) == 0
        && (new_cr4 & CR4_PKS) == 0
        && (new_cr4 & CR4_FRED) == 0
    ) by (bit_vector)
        requires
            (cr4 & CR4_LA57) == 0,
            (cr4 & CR4_PCIDE) == 0,
            (cr4 & CR4_CET) == 0,
            (cr4 & CR4_PKS) == 0,
            (cr4 & CR4_FRED) == 0,
            new_cr4 == ((cr4 & !CR4_PGE) | CR4_OSFXSR | CR4_OSXMMEXCPT);

    assert(
        (new_efer & EFER_LME) != 0
        && (new_efer & EFER_LMA) != 0
        && (new_efer & EFER_NXE) != 0
    ) by (bit_vector)
        requires
            (efer & EFER_LME) != 0,
            (efer & EFER_LMA) != 0,
            new_efer == (efer | EFER_NXE);

    Ok((new_cr0, new_cr4, new_efer))
}

// ---------------------------------------------------------------------------
// 2. GDT, 64-bit TSS, and IDT Descriptor Encoders [Manual: Intel SDM Vol. 3A]
// ---------------------------------------------------------------------------

/// 64-bit Ring-0 flat code segment descriptor (P=1, DPL=0, S=1, Exec/Read, L=1, D=0).
pub fn encode_gdt_code64() -> (d: u64)
    ensures
        ((d >> 47) & 1) == 1,     // Present
        ((d >> 45) & 3) == 0,     // DPL = 0
        ((d >> 44) & 1) == 1,     // Code/Data (S=1)
        ((d >> 40) & 0xF) == 0xB, // Exec/Read + Accessed (RO-GDT safe)
        ((d >> 53) & 1) == 1,     // L = 1 (64-bit)
        ((d >> 54) & 1) == 0,     // D = 0 (mandatory when L=1)
{
    let d: u64 = 0x00AF_9B00_0000_FFFFu64;
    assert(
        ((d >> 47) & 1) == 1
        && ((d >> 45) & 3) == 0
        && ((d >> 44) & 1) == 1
        && ((d >> 40) & 0xF) == 0xB
        && ((d >> 53) & 1) == 1
        && ((d >> 54) & 1) == 0
    ) by (bit_vector) requires d == 0x00AF_9B00_0000_FFFFu64;
    d
}

/// 64-bit Ring-0 flat data segment descriptor (P=1, DPL=0, S=1, Read/Write).
pub fn encode_gdt_data64() -> (d: u64)
    ensures
        ((d >> 47) & 1) == 1,     // Present
        ((d >> 45) & 3) == 0,     // DPL = 0
        ((d >> 44) & 1) == 1,     // Code/Data (S=1)
        ((d >> 40) & 0xF) == 0x3, // Read/Write + Accessed (RO-GDT safe)
{
    let d: u64 = 0x00CF_9300_0000_FFFFu64;
    assert(
        ((d >> 47) & 1) == 1
        && ((d >> 45) & 3) == 0
        && ((d >> 44) & 1) == 1
        && ((d >> 40) & 0xF) == 0x3
    ) by (bit_vector) requires d == 0x00CF_9300_0000_FFFFu64;
    d
}

/// 64-bit Ring-3 flat data segment descriptor (P=1, DPL=3, S=1, Read/Write, slot 5 -> 0x2B).
pub fn encode_gdt_user_data64() -> (d: u64)
    ensures
        ((d >> 47) & 1) == 1,     // Present
        ((d >> 45) & 3) == 3,     // DPL = 3
        ((d >> 44) & 1) == 1,     // Code/Data (S=1)
        ((d >> 40) & 0xF) == 0x3, // Read/Write + Accessed (RO-GDT safe)
{
    let d: u64 = 0x00CF_F300_0000_FFFFu64;
    assert(
        ((d >> 47) & 1) == 1
        && ((d >> 45) & 3) == 3
        && ((d >> 44) & 1) == 1
        && ((d >> 40) & 0xF) == 0x3
    ) by (bit_vector) requires d == 0x00CF_F300_0000_FFFFu64;
    d
}

/// 64-bit Ring-3 flat code segment descriptor (P=1, DPL=3, S=1, Exec/Read, L=1, D=0, slot 6 -> 0x33).
pub fn encode_gdt_user_code64() -> (d: u64)
    ensures
        ((d >> 47) & 1) == 1,     // Present
        ((d >> 45) & 3) == 3,     // DPL = 3
        ((d >> 44) & 1) == 1,     // Code/Data (S=1)
        ((d >> 40) & 0xF) == 0xB, // Exec/Read + Accessed (RO-GDT safe)
        ((d >> 53) & 1) == 1,     // L = 1 (64-bit)
        ((d >> 54) & 1) == 0,     // D = 0
{
    let d: u64 = 0x00AF_FB00_0000_FFFFu64;
    assert(
        ((d >> 47) & 1) == 1
        && ((d >> 45) & 3) == 3
        && ((d >> 44) & 1) == 1
        && ((d >> 40) & 0xF) == 0xB
        && ((d >> 53) & 1) == 1
        && ((d >> 54) & 1) == 0
    ) by (bit_vector) requires d == 0x00AF_FB00_0000_FFFFu64;
    d
}

/// Computes temporary GDT alias slot for UEFI's initial `CS` selector so `lgdt`
/// never faults before `retfq` reloads `GDT_KERNEL_CS` (`0x08`).
/// Slots 0..=6 are reserved for the sealed GDT:
/// Null(0), KCode(1), KData(2), TSS(3..4), UData(5), UCode(6).
/// After `retfq`, kernel zeroes the alias slot and reloads `lgdt` with `GDT_SEALED_LIMIT` (55).
#[inline(never)]
pub fn gdt_uefi_cs_alias_slot(uefi_cs: u16) -> (slot: Option<usize>)
    ensures
        match slot {
            Some(s) => s >= GDT_SEALED_SLOTS && s < GDT_MAX_SLOTS && (s * 8) == (uefi_cs as usize),
            None => true,
        }
{
    if (uefi_cs & 7) != 0 {
        return None;
    }
    let idx = (uefi_cs >> 3) as usize;
    if idx >= GDT_SEALED_SLOTS && idx < GDT_MAX_SLOTS {
        assert((idx * 8) == (uefi_cs as usize)) by (bit_vector)
            requires (uefi_cs & 7) == 0, idx == (uefi_cs >> 3) as usize;
        Some(idx)
    } else {
        None
    }
}

pub open spec fn decode_tss_base(lo: u64, hi: u64) -> u64 {
    ((lo >> 16) & 0xFFFFu64)
        | (((lo >> 32) & 0xFFu64) << 16)
        | (((lo >> 56) & 0xFFu64) << 24)
        | ((hi & 0xFFFF_FFFFu64) << 32)
}

pub open spec fn decode_tss_limit(lo: u64) -> u64 {
    (lo & 0xFFFFu64) | (((lo >> 48) & 0xFu64) << 16)
}

/// Encodes a 16-byte 64-bit Available TSS system segment descriptor (Type=0x9, P=1, DPL=0, S=0).
/// Total (0 `requires`): returns `None` iff `limit > 0xF_FFFF`.
#[inline(never)]
pub fn encode_tss_desc(base: u64, limit: u32) -> (desc: Option<(u64, u64)>)
    ensures
        match desc {
            Some(d) => {
                &&& limit <= 0xF_FFFFu32
                &&& decode_tss_base(d.0, d.1) == base
                &&& decode_tss_limit(d.0) == (limit as u64)
                &&& ((d.0 >> 40) & 0xF) == 0x9 // Available 64-bit TSS
                &&& ((d.0 >> 44) & 1) == 0     // System descriptor (S=0)
                &&& ((d.0 >> 45) & 3) == 0     // DPL = 0
                &&& ((d.0 >> 47) & 1) == 1     // Present
                &&& (d.1 >> 32) == 0           // Upper 32 bits reserved = 0
            }
            None => limit > 0xF_FFFFu32,
        }
{
    if limit > 0xF_FFFFu32 {
        return None;
    }
    let lim = limit as u64;
    let lo: u64 = (lim & 0xFFFFu64)
        | ((base & 0xFFFFu64) << 16)
        | (((base >> 16) & 0xFFu64) << 32)
        | (0x89u64 << 40) // P=1, DPL=0, S=0, Type=9
        | (((lim >> 16) & 0xFu64) << 48)
        | (((base >> 24) & 0xFFu64) << 56);
    let hi: u64 = base >> 32;

    assert(
        decode_tss_base(lo, hi) == base
        && decode_tss_limit(lo) == lim
        && ((lo >> 40) & 0xF) == 0x9
        && ((lo >> 44) & 1) == 0
        && ((lo >> 45) & 3) == 0
        && ((lo >> 47) & 1) == 1
        && (hi >> 32) == 0
    ) by (bit_vector)
        requires
            lim <= 0xF_FFFFu64,
            lo == ((lim & 0xFFFFu64)
                | ((base & 0xFFFFu64) << 16)
                | (((base >> 16) & 0xFFu64) << 32)
                | (0x89u64 << 40)
                | (((lim >> 16) & 0xFu64) << 48)
                | (((base >> 24) & 0xFFu64) << 56)),
            hi == (base >> 32);

    Some((lo, hi))
}

pub open spec fn decode_idt_handler(lo: u64, hi: u64) -> u64 {
    (lo & 0xFFFFu64)
        | (((lo >> 48) & 0xFFFFu64) << 16)
        | ((hi & 0xFFFF_FFFFu64) << 32)
}

/// Encodes a 16-byte 64-bit IDT interrupt gate (`Type=0xE`, P=1, DPL=0, clears IF on entry).
/// Total (0 `requires`): returns `None` iff `ist > 7`.
#[inline(never)]
pub fn encode_idt_interrupt_gate(handler: u64, selector: u16, ist: u8) -> (gate: Option<(u64, u64)>)
    ensures
        match gate {
            Some(g) => {
                &&& ist <= 7
                &&& decode_idt_handler(g.0, g.1) == handler
                &&& ((g.0 >> 16) & 0xFFFFu64) == (selector as u64)
                &&& ((g.0 >> 32) & 7u64) == (ist as u64)
                &&& ((g.0 >> 40) & 0xFFu64) == 0x8Eu64 // P=1, DPL=0, S=0, Type=0xE
                &&& (g.1 >> 32) == 0
            }
            None => ist > 7,
        }
{
    if ist > 7 {
        return None;
    }
    let lo: u64 = (handler & 0xFFFFu64)
        | ((selector as u64) << 16)
        | ((ist as u64) << 32)
        | (0x8Eu64 << 40)
        | (((handler >> 16) & 0xFFFFu64) << 48);
    let hi: u64 = handler >> 32;

    assert(
        decode_idt_handler(lo, hi) == handler
        && ((lo >> 16) & 0xFFFFu64) == (selector as u64)
        && ((lo >> 32) & 7u64) == (ist as u64)
        && ((lo >> 40) & 0xFFu64) == 0x8Eu64
        && (hi >> 32) == 0
    ) by (bit_vector)
        requires
            (ist as u64) <= 7u64,
            (selector as u64) <= 0xFFFFu64,
            lo == ((handler & 0xFFFFu64)
                | ((selector as u64) << 16)
                | ((ist as u64) << 32)
                | (0x8Eu64 << 40)
                | (((handler >> 16) & 0xFFFFu64) << 48)),
            hi == (handler >> 32);

    Some((lo, hi))
}

// ---------------------------------------------------------------------------
// 3. Dynamic IA32_APIC_BASE & LAPIC LVT Encoders [Manual: Intel SDM Vol. 3A §10]
// ---------------------------------------------------------------------------
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct ApicBaseInfo {
    pub phys_base: u64,
    pub is_bsp: bool,
    pub is_x2apic: bool,
    pub is_enabled: bool,
}

#[inline(never)]
pub fn parse_apic_base(msr_val: u64) -> (info: ApicBaseInfo)
    ensures
        (info.phys_base & 0xFFFu64) == 0,
        info.is_bsp == (((msr_val >> 8) & 1u64) != 0),
        info.is_x2apic == (((msr_val >> 10) & 1u64) != 0),
        info.is_enabled == (((msr_val >> 11) & 1u64) != 0),
{
    let phys_base = msr_val & 0xFFFF_FFFF_FFFF_F000u64;
    assert((phys_base & 0xFFFu64) == 0) by (bit_vector)
        requires phys_base == (msr_val & 0xFFFF_FFFF_FFFF_F000u64);
    ApicBaseInfo {
        phys_base,
        is_bsp: ((msr_val >> 8) & 1u64) != 0,
        is_x2apic: ((msr_val >> 10) & 1u64) != 0,
        is_enabled: ((msr_val >> 11) & 1u64) != 0,
    }
}

pub fn encode_lvt_masked(vector: u8) -> (v: u32)
    ensures
        ((v >> 16) & 1u32) == 1,
        (v & 0xFFu32) == (vector as u32),
{
    let v = (1u32 << 16) | (vector as u32);
    assert(((v >> 16) & 1u32) == 1 && (v & 0xFFu32) == (vector as u32)) by (bit_vector)
        requires (vector as u32) <= 0xFFu32, v == ((1u32 << 16) | (vector as u32));
    v
}

/// Encodes LVT Timer in TSC-Deadline mode (bits 18:17 = 10b, unmasked, vector >= 32).
/// Total (0 `requires`): returns `None` iff `vector < 32`.
pub fn encode_lvt_tsc_deadline(vector: u8) -> (res: Option<u32>)
    ensures
        match res {
            Some(v) => {
                &&& vector >= 32
                &&& ((v >> 17) & 3u32) == 2u32
                &&& ((v >> 16) & 1u32) == 0u32
                &&& (v & 0xFFu32) == (vector as u32)
            }
            None => vector < 32,
        }
{
    if vector < 32 {
        return None;
    }
    let v = (2u32 << 17) | (vector as u32);
    assert(
        ((v >> 17) & 3u32) == 2u32
        && ((v >> 16) & 1u32) == 0u32
        && (v & 0xFFu32) == (vector as u32)
    ) by (bit_vector)
        requires (vector as u32) <= 0xFFu32, v == ((2u32 << 17) | (vector as u32));
    Some(v)
}

/// Encodes LVT Timer in One-Shot mode (bits 18:17 = 00b, unmasked, vector >= 32).
/// Total (0 `requires`): returns `None` iff `vector < 32`.
pub fn encode_lvt_oneshot(vector: u8) -> (res: Option<u32>)
    ensures
        match res {
            Some(v) => {
                &&& vector >= 32
                &&& ((v >> 17) & 3u32) == 0u32
                &&& ((v >> 16) & 1u32) == 0u32
                &&& (v & 0xFFu32) == (vector as u32)
            }
            None => vector < 32,
        }
{
    if vector < 32 {
        return None;
    }
    let v = vector as u32;
    assert(
        ((v >> 17) & 3u32) == 0u32
        && ((v >> 16) & 1u32) == 0u32
        && (v & 0xFFu32) == (vector as u32)
    ) by (bit_vector)
        requires (vector as u32) <= 0xFFu32, v == (vector as u32);
    Some(v)
}

/// Encodes LAPIC Spurious Interrupt Vector Register (APIC SW Enable bit 8 = 1).
/// Total (0 `requires`): returns `None` iff `spurious_vec < 32`.
pub fn encode_lapic_svr(spurious_vec: u8) -> (res: Option<u32>)
    ensures
        match res {
            Some(v) => {
                &&& spurious_vec >= 32
                &&& ((v >> 8) & 1u32) == 1u32
                &&& (v & 0xFFu32) == (spurious_vec as u32)
            }
            None => spurious_vec < 32,
        }
{
    if spurious_vec < 32 {
        return None;
    }
    let v = (1u32 << 8) | (spurious_vec as u32);
    assert(((v >> 8) & 1u32) == 1u32 && (v & 0xFFu32) == (spurious_vec as u32)) by (bit_vector)
        requires (spurious_vec as u32) <= 0xFFu32, v == ((1u32 << 8) | (spurious_vec as u32));
    Some(v)
}

// ---------------------------------------------------------------------------
// 4. Rate-Agnostic Rational Beat Clock (Zero Drift, Zero Floats, Zero u128 div)
// ---------------------------------------------------------------------------
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum RateErr {
    ZeroParam,
    ProductOverflow,
    SubTickPeriod,
}

/// Exact rational beat rate `num / den` Hz on a crystal TSC of `tsc_hz` Hz.
/// Examples: `60/1` Hz, `144/1` Hz (MSI Stealth 16 panel), `60000/1001` Hz (NTSC),
/// `48000/64` Hz (750 Hz audio), `1000/1` Hz (1 kHz control).
/// Stores exact Euclidean division `(q, r)` of `(tsc_hz * den) / num`.
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct Rate {
    num: u64,
    den: u64,
    tsc_hz: u64,
    q: u64,
    r: u64,
}

impl Rate {
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        &&& self.num > 0
        &&& self.den > 0
        &&& self.tsc_hz > 0
        &&& self.q >= 1
        &&& self.r < self.num
        &&& (self.tsc_hz as int) * (self.den as int)
            == (self.q as int) * (self.num as int) + (self.r as int)
    }

    pub closed spec fn num_spec(&self) -> int { self.num as int }
    pub closed spec fn den_spec(&self) -> int { self.den as int }
    pub closed spec fn tsc_hz_spec(&self) -> int { self.tsc_hz as int }
    pub closed spec fn q_spec(&self) -> int { self.q as int }
    pub closed spec fn r_spec(&self) -> int { self.r as int }

    /// Constructs a validated rational rate `num / den` Hz.
    pub fn new(num: u64, den: u64, tsc_hz: u64) -> (res: Result<Rate, RateErr>)
        ensures
            match res {
                Ok(rate) => {
                    &&& rate.num_spec() == num as int
                    &&& rate.den_spec() == den as int
                    &&& rate.tsc_hz_spec() == tsc_hz as int
                    &&& rate.q_spec() >= 1
                    &&& 0 <= rate.r_spec() < rate.num_spec()
                    &&& (tsc_hz as int) * (den as int)
                        == rate.q_spec() * (num as int) + rate.r_spec()
                }
                Err(_) => true,
            }
    {
        if num == 0 || den == 0 || tsc_hz == 0 {
            return Err(RateErr::ZeroParam);
        }
        let prod = match tsc_hz.checked_mul(den) {
            Some(p) => p,
            None => return Err(RateErr::ProductOverflow),
        };
        let q = prod / num;
        let r = prod % num;
        if q == 0 {
            return Err(RateErr::SubTickPeriod);
        }
        assert(
            (tsc_hz as int) * (den as int) == (q as int) * (num as int) + (r as int)
            && (r as int) < (num as int)
        ) by (nonlinear_arith)
            requires
                num > 0,
                prod == (tsc_hz as int) * (den as int),
                q == prod / num,
                r == prod % num;
        Ok(Rate { num, den, tsc_hz, q, r })
    }

    pub fn num(&self) -> (v: u64)
        ensures v as int == self.num_spec(), v > 0
    {
        proof { use_type_invariant(self); }
        self.num
    }

    pub fn den(&self) -> (v: u64)
        ensures v as int == self.den_spec(), v > 0
    {
        proof { use_type_invariant(self); }
        self.den
    }

    pub fn tsc_hz(&self) -> (v: u64)
        ensures v as int == self.tsc_hz_spec(), v > 0
    {
        proof { use_type_invariant(self); }
        self.tsc_hz
    }

    pub fn base_ticks(&self) -> (v: u64)
        ensures v as int == self.q_spec(), v >= 1
    {
        proof { use_type_invariant(self); }
        self.q
    }

    pub fn remainder(&self) -> (v: u64)
        ensures v as int == self.r_spec(), v < self.num_spec()
    {
        proof { use_type_invariant(self); }
        self.r
    }
}

/// Running-remainder drift-free beat clock over any rational `Rate`.
/// Proves exact floor equality at every beat `n`:
///   `(deadline - t0) * num + rem == n * tsc_hz * den` with `0 <= rem < num`,
///   so `deadline == t0 + floor(n * tsc_hz * den / num)` (< 1 TSC tick error forever,
///   zero division in the hot path!).
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct BeatClock {
    rate: Rate,
    t0: u64,
    beat_idx: u64,
    deadline: u64,
    rem: u64,
}

impl BeatClock {
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        &&& self.deadline >= self.t0
        &&& (self.rem as int) < self.rate.num_spec()
        &&& ((self.deadline as int) - (self.t0 as int)) * self.rate.num_spec() + (self.rem as int)
            == (self.beat_idx as int) * self.rate.tsc_hz_spec() * self.rate.den_spec()
    }

    pub closed spec fn t0_spec(&self) -> int { self.t0 as int }
    pub closed spec fn beat_idx_spec(&self) -> int { self.beat_idx as int }
    pub closed spec fn deadline_spec(&self) -> int { self.deadline as int }
    pub closed spec fn rem_spec(&self) -> int { self.rem as int }
    pub closed spec fn rate_spec(&self) -> Rate { self.rate }

    pub fn new(rate: Rate, t0: u64) -> (c: Self)
        ensures
            c.t0_spec() == t0 as int,
            c.beat_idx_spec() == 0,
            c.deadline_spec() == t0 as int,
            c.rem_spec() == 0,
            c.rate_spec() == rate,
    {
        proof {
            use_type_invariant(&rate);
            assert(0int * rate.tsc_hz_spec() * rate.den_spec() == 0) by (nonlinear_arith);
            assert(((t0 as int) - (t0 as int)) * rate.num_spec() + 0int == 0) by (nonlinear_arith);
        }
        BeatClock {
            rate,
            t0,
            beat_idx: 0,
            deadline: t0,
            rem: 0,
        }
    }

    pub fn current_deadline(&self) -> (d: u64)
        ensures d as int == self.deadline_spec()
    {
        self.deadline
    }

    pub fn beat_index(&self) -> (n: u64)
        ensures n as int == self.beat_idx_spec()
    {
        self.beat_idx
    }

    /// Advances by 1 beat with exact running remainder (zero division, zero drift).
    /// Returns `Some(new_deadline)` with proved exact rational relation:
    /// `(new_deadline - t0) * num + rem == (old_beat + 1) * tsc_hz * den` and `0 <= rem < num`.
    pub fn step(&mut self) -> (res: Option<u64>)
        ensures
            match res {
                Some(dl) => {
                    &&& dl as int == final(self).deadline_spec()
                    &&& final(self).beat_idx_spec() == old(self).beat_idx_spec() + 1
                    &&& final(self).t0_spec() == old(self).t0_spec()
                    &&& final(self).rate_spec() == old(self).rate_spec()
                    &&& (dl as int) >= (old(self).deadline_spec() + old(self).rate_spec().q_spec())
                    &&& (dl as int) <= (old(self).deadline_spec() + old(self).rate_spec().q_spec() + 1)
                    &&& ((dl as int) - final(self).t0_spec()) * final(self).rate_spec().num_spec()
                        + final(self).rem_spec()
                        == final(self).beat_idx_spec()
                           * final(self).rate_spec().tsc_hz_spec()
                           * final(self).rate_spec().den_spec()
                    &&& 0 <= final(self).rem_spec() < final(self).rate_spec().num_spec()
                }
                None => *final(self) == *old(self),
            }
    {
        proof {
            use_type_invariant(&*self);
            use_type_invariant(&self.rate);
        }
        let num = self.rate.num;
        let r = self.rate.r;
        let gap = num.wrapping_sub(r);
        let (carry, new_rem): (u64, u64) = if self.rem >= gap {
            (1u64, self.rem.wrapping_sub(gap))
        } else {
            (0u64, self.rem.wrapping_add(r))
        };
        let delta = match self.rate.q.checked_add(carry) {
            Some(d) => d,
            None => return None,
        };
        let new_dl = match self.deadline.checked_add(delta) {
            Some(d) => d,
            None => return None,
        };
        let new_idx = match self.beat_idx.checked_add(1u64) {
            Some(i) => i,
            None => return None,
        };

        assert(
            ((new_dl as int) - (self.t0 as int)) * (num as int) + (new_rem as int)
            == (new_idx as int) * (self.rate.tsc_hz as int) * (self.rate.den as int)
            && (new_rem as int) < (num as int)
        ) by (nonlinear_arith)
            requires
                num > 0,
                r < num,
                self.rem < num,
                (self.rate.tsc_hz as int) * (self.rate.den as int)
                    == (self.rate.q as int) * (num as int) + (r as int),
                ((self.deadline as int) - (self.t0 as int)) * (num as int) + (self.rem as int)
                    == (self.beat_idx as int) * (self.rate.tsc_hz as int) * (self.rate.den as int),
                gap == num - r,
                (self.rem >= gap) ==> (carry == 1u64 && new_rem == self.rem - gap),
                (self.rem < gap) ==> (carry == 0u64 && new_rem == self.rem + r),
                (delta as int) == (self.rate.q as int) + (carry as int),
                (new_dl as int) == (self.deadline as int) + (delta as int),
                (new_idx as int) == (self.beat_idx as int) + 1;

        *self = BeatClock {
            rate: self.rate,
            t0: self.t0,
            beat_idx: new_idx,
            deadline: new_dl,
            rem: new_rem,
        };
        Some(new_dl)
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct MonotonicClock {
    pub last_tsc: u64,
}

impl MonotonicClock {
    pub fn new(initial_tsc: u64) -> (c: Self)
        ensures
            c.last_tsc == initial_tsc,
    {
        MonotonicClock { last_tsc: initial_tsc }
    }

    /// Monotonic clamp: returned timestamp never moves backwards even under VM jitter.
    pub fn observe(&mut self, raw_tsc: u64) -> (now: u64)
        ensures
            now >= old(self).last_tsc,
            now >= raw_tsc,
            final(self).last_tsc == now,
    {
        if raw_tsc > self.last_tsc {
            self.last_tsc = raw_tsc;
        }
        self.last_tsc
    }
}

/// Exact integer ticks per 60 Hz beat (`tsc_hz / 60`). Total (0 `requires`).
pub fn beat_ticks_60hz(tsc_hz: u64) -> (res: Option<u64>)
    ensures
        match res {
            Some(ticks) => tsc_hz >= 60 && ticks == tsc_hz / 60 && ticks >= 1,
            None => tsc_hz < 60,
        }
{
    if tsc_hz < 60 {
        None
    } else {
        Some(tsc_hz / 60)
    }
}

/// Drift-free beat deadline: `t0 + beat_index * beat_ticks` (checked for overflow).
pub fn beat_target_tsc(t0: u64, beat_index: u64, beat_ticks: u64) -> (res: Option<u64>)
    ensures
        match res {
            Some(target) => (target as int) == (t0 as int) + (beat_index as int) * (beat_ticks as int),
            None => (t0 as int) + (beat_index as int) * (beat_ticks as int) > (u64::MAX as int),
        }
{
    match beat_index.checked_mul(beat_ticks) {
        Some(offset) => t0.checked_add(offset),
        None => None,
    }
}

// ---------------------------------------------------------------------------
// 5. Total Ring-3 Exit-by-Fault Classifier & Torn-Column State Machine
// ---------------------------------------------------------------------------
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum ExitClass {
    /// Clean Ring-3 completion (`ud2` `#UD` at final 2 bytes for validator-admitted blocks,
    /// or legacy guard-VA `#PF` for the pinned beat block) within deadline.
    CleanExit,
    /// Clean Ring-3 completion past deadline with SMI observed.
    CleanExitOverrunSmi,
    /// Clean Ring-3 completion past deadline with zero SMI (block blame).
    CleanExitOverrunBlock,
    /// Ring-3 preempted by LAPIC Beat Timer (`VEC_BEAT_TIMER`) with SMI observed.
    PreemptOverrunSmi,
    /// Ring-3 preempted by LAPIC Beat Timer (`VEC_BEAT_TIMER`) with zero SMI (block blame).
    PreemptOverrunBlock,
    /// Any Ring-3 exception/fault other than clean exit or timer preemption -> instant quarantine.
    Ring3FaultQuarantine(u8),
    /// Any Ring-0 (kernel) exception -> fatal fail-closed halt.
    KernelBugHalt(u8),
}

pub open spec fn is_clean_exit_sig(vec: u8, err: u64, cs: u16, rip: u64, cr2: u64) -> bool {
    vec == 14u8
    && (cs & 3u16) == 3u16
    && rip == RING3_EXIT_GUARD_VA
    && cr2 == RING3_EXIT_GUARD_VA
    && err == PF_EXIT_EXACT_ERR
}

/// Total Ring-3 exit classifier (0 `requires`).
/// Proves that `CleanExit` is ONLY returned on exact Exit-by-Fault instruction fetch
/// at `0x80_0000_0000` from CPL=3 with `err == 0x14` (`I/D=1, U/S=1, P=0, W/R=0, RSVD=0`)
/// and `now_tsc <= deadline_tsc`. Data reads/writes to `0x80_0000_0000` (`err != 0x14`)
/// are strictly classified as `Ring3FaultQuarantine(14)`.
pub fn classify_exit(
    vec: u8,
    err: u64,
    cs: u16,
    rip: u64,
    cr2: u64,
    smi_delta: u64,
    now_tsc: u64,
    deadline_tsc: u64,
) -> (cls: ExitClass)
    ensures
        (cls == ExitClass::CleanExit) <==> (
            is_clean_exit_sig(vec, err, cs, rip, cr2) && now_tsc <= deadline_tsc
        ),
        (cls == ExitClass::CleanExitOverrunSmi) <==> (
            is_clean_exit_sig(vec, err, cs, rip, cr2) && now_tsc > deadline_tsc && smi_delta > 0
        ),
        (cls == ExitClass::CleanExitOverrunBlock) <==> (
            is_clean_exit_sig(vec, err, cs, rip, cr2) && now_tsc > deadline_tsc && smi_delta == 0
        ),
        ((cs & 3u16) != 3u16) <==> (cls == ExitClass::KernelBugHalt(vec)),
        // Data access to exit guard (I/D == 0 -> err != 0x14) is NEVER a clean exit
        ((cs & 3u16) == 3u16 && vec == 14u8 && err != PF_EXIT_EXACT_ERR)
            ==> (cls == ExitClass::Ring3FaultQuarantine(14u8)),
{
    if (cs & 3u16) != 3u16 {
        return ExitClass::KernelBugHalt(vec);
    }
    if vec == 14u8
        && rip == RING3_EXIT_GUARD_VA
        && cr2 == RING3_EXIT_GUARD_VA
        && err == PF_EXIT_EXACT_ERR
    {
        if now_tsc <= deadline_tsc {
            ExitClass::CleanExit
        } else if smi_delta > 0 {
            ExitClass::CleanExitOverrunSmi
        } else {
            ExitClass::CleanExitOverrunBlock
        }
    } else if vec == VEC_BEAT_TIMER {
        if smi_delta > 0 {
            ExitClass::PreemptOverrunSmi
        } else {
            ExitClass::PreemptOverrunBlock
        }
    } else {
        ExitClass::Ring3FaultQuarantine(vec)
    }
}

/// Classifies a Ring-3 exit for `validator.rs`-admitted blocks whose sole allowed
/// terminator is `ud2` (`0x0F 0x0B` -> `#UD` vec=6, err=0, CPL=3) at the exact final
/// 2 bytes of the block (`rip == expected_ud2_rip`). Eliminates writable-stack `ret`
/// gadget smuggling completely (Fable 5.2 C1).
/// Total (0 `requires`).
pub fn classify_exit_ud2(
    vec: u8,
    err: u64,
    cs: u16,
    rip: u64,
    expected_ud2_rip: u64,
    smi_delta: u64,
    done_tsc: u64,
    deadline_tsc: u64,
) -> (cls: ExitClass)
    ensures
        ((cs & 3u16) != 3u16) <==> (cls == ExitClass::KernelBugHalt(vec)),
        (cls == ExitClass::CleanExit) <==> (
            (cs & 3u16) == 3u16
            && vec == 6u8 && err == 0u64
            && expected_ud2_rip != 0u64 && rip == expected_ud2_rip
            && done_tsc <= deadline_tsc
        ),
        (cls == ExitClass::CleanExitOverrunSmi) <==> (
            (cs & 3u16) == 3u16
            && vec == 6u8 && err == 0u64
            && expected_ud2_rip != 0u64 && rip == expected_ud2_rip
            && done_tsc > deadline_tsc && smi_delta > 0u64
        ),
        (cls == ExitClass::CleanExitOverrunBlock) <==> (
            (cs & 3u16) == 3u16
            && vec == 6u8 && err == 0u64
            && expected_ud2_rip != 0u64 && rip == expected_ud2_rip
            && done_tsc > deadline_tsc && smi_delta == 0u64
        ),
        ((cs & 3u16) == 3u16 && vec == VEC_BEAT_TIMER && smi_delta > 0u64) ==> cls == ExitClass::PreemptOverrunSmi,
        ((cs & 3u16) == 3u16 && vec == VEC_BEAT_TIMER && smi_delta == 0u64) ==> cls == ExitClass::PreemptOverrunBlock,
        ((cs & 3u16) == 3u16 && !(vec == 6u8 && err == 0u64 && expected_ud2_rip != 0u64 && rip == expected_ud2_rip) && vec != VEC_BEAT_TIMER)
            ==> cls == ExitClass::Ring3FaultQuarantine(vec),
{
    if (cs & 3u16) != 3u16 {
        return ExitClass::KernelBugHalt(vec);
    }
    if vec == 6u8
        && err == 0u64
        && expected_ud2_rip != 0u64
        && rip == expected_ud2_rip
    {
        if done_tsc <= deadline_tsc {
            ExitClass::CleanExit
        } else if smi_delta > 0u64 {
            ExitClass::CleanExitOverrunSmi
        } else {
            ExitClass::CleanExitOverrunBlock
        }
    } else if vec == VEC_BEAT_TIMER {
        if smi_delta > 0u64 {
            ExitClass::PreemptOverrunSmi
        } else {
            ExitClass::PreemptOverrunBlock
        }
    } else {
        ExitClass::Ring3FaultQuarantine(vec)
    }
}

/// Torn-column protection state machine for a domain's owned output column.
/// Total (0 `requires` on every `pub` method via `#[verifier::type_invariant]`).
/// Proves downstream readers NEVER see torn partial writes after a fault or preemption.
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct DomainColState {
    valid_beat: u64,
    has_valid: bool,
    torn: bool,
}

impl DomainColState {
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        // When torn is true, has_valid MUST be false (fail-closed!)
        self.torn ==> !self.has_valid
    }

    pub closed spec fn is_torn_spec(&self) -> bool { self.torn }
    pub closed spec fn has_valid_spec(&self) -> bool { self.has_valid }
    pub closed spec fn valid_beat_spec(&self) -> u64 { self.valid_beat }

    pub fn new() -> (s: Self)
        ensures
            !s.is_torn_spec(),
            !s.has_valid_spec(),
    {
        DomainColState {
            valid_beat: 0,
            has_valid: false,
            torn: false,
        }
    }

    /// Called immediately before entering Ring 3: marks column torn (unreadable).
    pub fn begin_beat(&mut self)
        ensures
            final(self).is_torn_spec(),
            !final(self).has_valid_spec(),
    {
        self.has_valid = false;
        self.torn = true;
    }

    /// Called ONLY on `ExitClass::CleanExit`: publishes `beat` as valid & untorn.
    pub fn commit_clean(&mut self, beat: u64)
        ensures
            !final(self).is_torn_spec(),
            final(self).has_valid_spec(),
            final(self).valid_beat_spec() == beat,
    {
        *self = DomainColState {
            valid_beat: beat,
            has_valid: true,
            torn: false,
        };
    }

    /// Called on preemption/overrun/fault: keeps column torn & unreadable until zeroed.
    pub fn mark_torn(&mut self)
        ensures
            final(self).is_torn_spec(),
            !final(self).has_valid_spec(),
    {
        self.has_valid = false;
        self.torn = true;
    }

    /// Called after kernel zeroes the column page on overrun/quarantine reset.
    pub fn reset_after_zero(&mut self)
        ensures
            !final(self).is_torn_spec(),
            !final(self).has_valid_spec(),
    {
        *self = DomainColState {
            valid_beat: 0,
            has_valid: false,
            torn: false,
        };
    }

    pub fn is_torn(&self) -> (t: bool)
        ensures t == self.is_torn_spec()
    {
        self.torn
    }

    pub fn can_read_same_beat(&self, beat: u64) -> (ok: bool)
        ensures
            ok <==> (!self.is_torn_spec() && self.has_valid_spec() && self.valid_beat_spec() == beat),
            self.is_torn_spec() ==> !ok,
    {
        proof { use_type_invariant(self); }
        !self.torn && self.has_valid && self.valid_beat == beat
    }

    pub fn can_read_prev_beat(&self, beat: u64) -> (ok: bool)
        ensures
            ok <==> (
                !self.is_torn_spec()
                && self.has_valid_spec()
                && beat > 0
                && self.valid_beat_spec() == (beat - 1) as u64
            ),
            self.is_torn_spec() ==> !ok,
    {
        proof { use_type_invariant(self); }
        !self.torn && self.has_valid && beat > 0 && self.valid_beat == beat.wrapping_sub(1)
    }
}

// ---------------------------------------------------------------------------
// 6. Option-A Overrun / SMI Blame Filter / n=3 Quarantine Machine (100% Total)
// ---------------------------------------------------------------------------
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum BeatOutcome {
    OnTime,
    MachineSmiShed,
    BlockOverrunShed,
    BlockQuarantined,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct BlockHealth {
    consecutive_non_smi_overruns: u8,
    quarantined: bool,
    total_non_smi_overruns: u64,
    total_smi_overruns: u64,
}

impl BlockHealth {
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        self.quarantined == (self.consecutive_non_smi_overruns >= QUARANTINE_THRESHOLD)
        && self.consecutive_non_smi_overruns <= QUARANTINE_THRESHOLD
    }

    pub closed spec fn quarantined_spec(&self) -> bool { self.quarantined }
    pub closed spec fn streak_spec(&self) -> u8 { self.consecutive_non_smi_overruns }

    pub fn new() -> (h: Self)
        ensures
            !h.quarantined_spec(),
            h.streak_spec() == 0,
    {
        BlockHealth {
            consecutive_non_smi_overruns: 0,
            quarantined: false,
            total_non_smi_overruns: 0,
            total_smi_overruns: 0,
        }
    }

    pub fn is_admissible(&self) -> (ok: bool)
        ensures
            ok == !self.quarantined_spec(),
    {
        proof { use_type_invariant(self); }
        !self.quarantined
    }

    pub fn is_quarantined(&self) -> (q: bool)
        ensures q == self.quarantined_spec()
    {
        self.quarantined
    }

    pub fn consecutive_non_smi_overruns(&self) -> (n: u8)
        ensures n == self.streak_spec(), n <= QUARANTINE_THRESHOLD
    {
        proof { use_type_invariant(self); }
        self.consecutive_non_smi_overruns
    }

    pub fn total_non_smi_overruns(&self) -> u64 { self.total_non_smi_overruns }
    pub fn total_smi_overruns(&self) -> u64 { self.total_smi_overruns }

    /// Immediately quarantines a block (e.g., on any Ring-3 fault).
    pub fn quarantine_now(&mut self)
        ensures
            final(self).quarantined_spec(),
            final(self).streak_spec() == QUARANTINE_THRESHOLD,
    {
        *self = BlockHealth {
            consecutive_non_smi_overruns: QUARANTINE_THRESHOLD,
            quarantined: true,
            total_non_smi_overruns: self.total_non_smi_overruns,
            total_smi_overruns: self.total_smi_overruns,
        };
    }

    /// Option-A overrun + `MSR_SMI_COUNT` blame filter + `n=3` Quarantine transition.
    /// Total (0 `requires`): once quarantined, stays permanently quarantined.
    pub fn record_outcome(
        &mut self,
        elapsed_tsc: u64,
        budget_tsc: u64,
        smi_delta: u64,
    ) -> (out: BeatOutcome)
        ensures
            old(self).quarantined_spec() ==> (
                out == BeatOutcome::BlockQuarantined
                && final(self).quarantined_spec()
            ),
            (!old(self).quarantined_spec() && elapsed_tsc <= budget_tsc) ==> (
                out == BeatOutcome::OnTime
                && !final(self).quarantined_spec()
                && final(self).streak_spec() == 0
            ),
            (!old(self).quarantined_spec() && elapsed_tsc > budget_tsc && smi_delta > 0) ==> (
                out == BeatOutcome::MachineSmiShed
                && !final(self).quarantined_spec()
                && final(self).streak_spec() == old(self).streak_spec()
            ),
            (!old(self).quarantined_spec() && elapsed_tsc > budget_tsc && smi_delta == 0) ==> (
                final(self).streak_spec() == old(self).streak_spec() + 1
                && (final(self).streak_spec() >= QUARANTINE_THRESHOLD
                    ==> (final(self).quarantined_spec() && out == BeatOutcome::BlockQuarantined))
                && (final(self).streak_spec() < QUARANTINE_THRESHOLD
                    ==> (!final(self).quarantined_spec() && out == BeatOutcome::BlockOverrunShed))
            ),
    {
        proof { use_type_invariant(&*self); }
        if self.quarantined {
            return BeatOutcome::BlockQuarantined;
        }
        if elapsed_tsc <= budget_tsc {
            self.consecutive_non_smi_overruns = 0;
            BeatOutcome::OnTime
        } else if smi_delta > 0 {
            self.total_smi_overruns = self.total_smi_overruns.wrapping_add(1);
            BeatOutcome::MachineSmiShed
        } else {
            let next_total = self.total_non_smi_overruns.wrapping_add(1);
            let next_streak = self.consecutive_non_smi_overruns.wrapping_add(1);
            let next_q = next_streak >= QUARANTINE_THRESHOLD;
            *self = BlockHealth {
                consecutive_non_smi_overruns: next_streak,
                quarantined: next_q,
                total_non_smi_overruns: next_total,
                total_smi_overruns: self.total_smi_overruns,
            };
            if next_q {
                BeatOutcome::BlockQuarantined
            } else {
                BeatOutcome::BlockOverrunShed
            }
        }
    }
}

/// Proof check: MSI Stealth 16's exact 2,918,400,000 Hz crystal TSC at 60/1, 144/1,
/// 60000/1001 (NTSC 59.94 fps), and 48000/64 (750 Hz audio).
proof fn lemma_laptop_rates_exact()
    ensures
        2_918_400_000u64 / 60u64 == 48_640_000u64,
        2_918_400_000u64 % 60u64 == 0u64,
        2_918_400_000u64 / 144u64 == 20_266_666u64,
        2_918_400_000u64 % 144u64 == 96u64,
        (2_918_400_000int * 1001int) / 60_000int == 48_688_640int,
        (2_918_400_000int * 1001int) % 60_000int == 0int,
        (2_918_400_000int * 64int) / 48_000int == 3_891_200int,
        (2_918_400_000int * 64int) % 48_000int == 0int,
{
}


// ---------------------------------------------------------------------------
// 1b. Intel IA32_SPEC_CTRL (MSR 0x48) & Gate 9 Platform Assurance Policy
//     [Intel SDM Vol. 4 Table 2-2; INTEL-SA-01083 (RFDS), INTEL-SA-01247 (BPI)]
// ---------------------------------------------------------------------------
pub const SPEC_CTRL_IBRS: u64 = 1u64 << 0;
pub const SPEC_CTRL_SSBD: u64 = 1u64 << 2;
/// Bit 5 is RRSBA_DIS_U (user-mode); supervisor mitigation MUST use bit 6!
pub const SPEC_CTRL_RRSBA_DIS_U: u64 = 1u64 << 5;
/// Bit 6 is RRSBA_DIS_S (supervisor-mode) [Intel SDM Vol. 4].
pub const SPEC_CTRL_RRSBA_DIS_S: u64 = 1u64 << 6;
/// Bit 10 is BHI_DIS_S (supervisor-mode branch history injection control).
pub const SPEC_CTRL_BHI_DIS_S: u64 = 1u64 << 10;

pub const ARCH_CAP_IBRS_ALL: u64 = 1u64 << 1;
pub const ARCH_CAP_SSB_NO: u64 = 1u64 << 4;
pub const ARCH_CAP_PBRSB_NO: u64 = 1u64 << 24;
pub const ARCH_CAP_RFDS_NO: u64 = 1u64 << 27;
pub const ARCH_CAP_RFDS_CLEAR: u64 = 1u64 << 28;

pub const CPUID_7_0_EDX_MD_CLEAR: u32 = 1u32 << 10;
pub const CPUID_7_0_EDX_HYBRID: u32 = 1u32 << 15;
pub const CPUID_7_0_EDX_IBRS_IBPB: u32 = 1u32 << 26;
pub const CPUID_7_0_EDX_ARCH_CAP: u32 = 1u32 << 29;
pub const CPUID_7_0_EDX_SSBD: u32 = 1u32 << 31;

pub const CPUID_7_2_EDX_RRSBA_CTRL: u32 = 1u32 << 2;
pub const CPUID_7_2_EDX_BHI_CTRL: u32 = 1u32 << 4;

pub const INTEL_CORE_TYPE_PCORE: u32 = 0x40;
/// Raptor Lake-H (i7-13620H) CPUID.01H.EAX signature family/model mask & base (0x000B_06Ax).
pub const INTEL_RPL_H_SIG_MASK: u32 = 0x0FFF_FFF0;
pub const INTEL_RPL_H_SIG_BASE: u32 = 0x000B_06A0;
/// May 2025 INTEL-SA-01247 / CVE-2024-45332 (Branch Privilege Injection) microcode floor for RPL-H.
pub const INTEL_RPL_H_MIN_UCODE_BPI: u32 = 0x4128;

/// Computes the exact `IA32_SPEC_CTRL` (MSR 0x48) bitmask with machine-checked bit positions.
/// Guarantees `RRSBA_DIS_S` is bit 6 (never bit 5 `RRSBA_DIS_U`), `SSBD` is bit 2 iff
/// `has_ssbd && !has_ssb_no`, `BHI_DIS_S` is bit 10, and zero reserved bits are set.
pub fn compute_spec_ctrl_mask(
    has_ibrs_ibpb: bool,
    has_rrsba_ctrl: bool,
    has_bhi_ctrl: bool,
    has_ssbd: bool,
    has_ssb_no: bool,
) -> (mask: u64)
    ensures
        !has_ibrs_ibpb ==> mask == 0u64,
        has_ibrs_ibpb ==> (mask & SPEC_CTRL_IBRS) != 0u64,
        (mask & SPEC_CTRL_RRSBA_DIS_U) == 0u64,
        ((mask & SPEC_CTRL_RRSBA_DIS_S) != 0u64) <==> (has_ibrs_ibpb && has_rrsba_ctrl),
        ((mask & SPEC_CTRL_BHI_DIS_S) != 0u64) <==> (has_ibrs_ibpb && has_bhi_ctrl),
        ((mask & SPEC_CTRL_SSBD) != 0u64) <==> (has_ibrs_ibpb && has_ssbd && !has_ssb_no),
        (mask & !(SPEC_CTRL_IBRS | SPEC_CTRL_SSBD | SPEC_CTRL_RRSBA_DIS_S | SPEC_CTRL_BHI_DIS_S)) == 0u64,
{
    if !has_ibrs_ibpb {
        assert(
            (0u64 & SPEC_CTRL_RRSBA_DIS_U) == 0u64
            && (0u64 & SPEC_CTRL_RRSBA_DIS_S) == 0u64
            && (0u64 & SPEC_CTRL_BHI_DIS_S) == 0u64
            && (0u64 & SPEC_CTRL_SSBD) == 0u64
            && (0u64 & !(SPEC_CTRL_IBRS | SPEC_CTRL_SSBD | SPEC_CTRL_RRSBA_DIS_S | SPEC_CTRL_BHI_DIS_S)) == 0u64
        ) by (bit_vector);
        return 0u64;
    }
    let want_ssbd = has_ssbd && !has_ssb_no;
    let b_ibrs: u64 = SPEC_CTRL_IBRS;
    let b_ssbd: u64 = if want_ssbd { SPEC_CTRL_SSBD } else { 0u64 };
    let b_rrsba: u64 = if has_rrsba_ctrl { SPEC_CTRL_RRSBA_DIS_S } else { 0u64 };
    let b_bhi: u64 = if has_bhi_ctrl { SPEC_CTRL_BHI_DIS_S } else { 0u64 };
    let mask = b_ibrs | b_ssbd | b_rrsba | b_bhi;
    assert(
        (mask & SPEC_CTRL_IBRS) != 0u64
        && (mask & SPEC_CTRL_RRSBA_DIS_U) == 0u64
        && (((mask & SPEC_CTRL_RRSBA_DIS_S) != 0u64) <==> has_rrsba_ctrl)
        && (((mask & SPEC_CTRL_BHI_DIS_S) != 0u64) <==> has_bhi_ctrl)
        && (((mask & SPEC_CTRL_SSBD) != 0u64) <==> want_ssbd)
        && (mask & !(SPEC_CTRL_IBRS | SPEC_CTRL_SSBD | SPEC_CTRL_RRSBA_DIS_S | SPEC_CTRL_BHI_DIS_S)) == 0u64
    ) by (bit_vector)
        requires
            b_ibrs == SPEC_CTRL_IBRS,
            b_ssbd == (if want_ssbd { SPEC_CTRL_SSBD } else { 0u64 }),
            b_rrsba == (if has_rrsba_ctrl { SPEC_CTRL_RRSBA_DIS_S } else { 0u64 }),
            b_bhi == (if has_bhi_ctrl { SPEC_CTRL_BHI_DIS_S } else { 0u64 }),
            mask == (b_ibrs | b_ssbd | b_rrsba | b_bhi);
    mask
}

/// Gate 9 MVP — Verified runtime platform security policy report.
/// Separates mandatory bare-metal admission walls (`mandatory_ok`) from advisory
/// BIOS microcode revision telemetry (`ucode_bpi_ok`) and explicitly evaluates
/// RFDS applicability (`rfds_no`, `rfds_clear`, `rfds_ecore_ok`, `rfds_policy_ok`).
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct PlatformAssurance {
    pub is_rpl_h: bool,
    pub ibrs_ok: bool,
    pub md_clear_ok: bool,
    pub pcore_ok: bool,
    pub rfds_no: bool,
    pub rfds_clear: bool,
    pub rfds_ecore_ok: bool,
    pub rfds_policy_ok: bool,
    pub bhi_ok: bool,
    pub ucode_present: bool,
    pub smrr_ok: bool,
    pub ucode_bpi_ok: bool,
    pub mandatory_ok: bool,
}

/// Gate 9 MVP total platform policy checker (0 `requires`).
/// On bare metal (`!is_hv`):
///   - Requires persistent eIBRS (`IBRS_IBPB && IBRS_ALL`), `MD_CLEAR` (mandatory `VERW`),
///     P-core BSP (`0x40`) on hybrid silicon, valid RFDS policy (P-core BSP OR `RFDS_NO` OR
///     `RFDS_CLEAR && MD_CLEAR`), `RRSBA_DIS_S + BHI_DIS_S` on Raptor Lake-H, non-zero
///     microcode revision from Intel SDM §9.11.7 `MSR 0x8B` handshake, and valid 32-bit
///     aligned SMRR (`IA32_SMRR_PHYSBASE`/`PHYSMASK` bits `[31:12]`) so SMRAM/TSEG cannot
///     be silently skipped during VT-d RMRR exclusion.
///   - Evaluates `ucode_bpi_ok` (`ucode_rev >= 0x4128` on Raptor Lake-H) for `CVE-2024-45332`
///     (Branch Privilege Injection) telemetry without bricking un-flashed BIOS machines.
pub fn check_platform_assurance(
    cpu_sig: u32,
    ucode_rev: u32,
    arch_cap: u64,
    has_arch_cap: bool,
    cp7_0_edx: u32,
    cp7_2_edx: u32,
    bsp_core_type: u32,
    smrr_valid: bool,
    is_hv: bool,
) -> (rep: PlatformAssurance)
    ensures
        rep.is_rpl_h == ((cpu_sig & INTEL_RPL_H_SIG_MASK) == INTEL_RPL_H_SIG_BASE),
        rep.rfds_no == (has_arch_cap && ((arch_cap & ARCH_CAP_RFDS_NO) != 0u64)),
        rep.rfds_clear == (has_arch_cap && ((arch_cap & ARCH_CAP_RFDS_CLEAR) != 0u64)),
        rep.rfds_ecore_ok == (rep.rfds_no || (rep.rfds_clear && ((cp7_0_edx & CPUID_7_0_EDX_MD_CLEAR) != 0u32))),
        rep.smrr_ok == (is_hv || smrr_valid),
        rep.mandatory_ok == (
            rep.ibrs_ok
            && rep.md_clear_ok
            && rep.pcore_ok
            && rep.rfds_policy_ok
            && rep.bhi_ok
            && rep.ucode_present
            && rep.smrr_ok
        ),
        (!is_hv && rep.mandatory_ok) ==> (
            ((cp7_0_edx & CPUID_7_0_EDX_IBRS_IBPB) != 0u32)
            && has_arch_cap
            && ((arch_cap & ARCH_CAP_IBRS_ALL) != 0u64)
            && ((cp7_0_edx & CPUID_7_0_EDX_MD_CLEAR) != 0u32)
            && ucode_rev != 0u32
            && smrr_valid
            && (((cp7_0_edx & CPUID_7_0_EDX_HYBRID) != 0u32) ==> bsp_core_type == INTEL_CORE_TYPE_PCORE)
            && (rep.is_rpl_h ==> (
                ((cp7_2_edx & CPUID_7_2_EDX_RRSBA_CTRL) != 0u32)
                && ((cp7_2_edx & CPUID_7_2_EDX_BHI_CTRL) != 0u32)
            ))
        ),
        (!is_hv && rep.is_rpl_h) ==> (rep.ucode_bpi_ok == (ucode_rev >= INTEL_RPL_H_MIN_UCODE_BPI)),
        is_hv ==> (rep.mandatory_ok && rep.ucode_bpi_ok && rep.smrr_ok),
{
    let is_rpl_h = (cpu_sig & INTEL_RPL_H_SIG_MASK) == INTEL_RPL_H_SIG_BASE;
    let has_ibrs_ibpb = (cp7_0_edx & CPUID_7_0_EDX_IBRS_IBPB) != 0u32;
    let has_md_clear = (cp7_0_edx & CPUID_7_0_EDX_MD_CLEAR) != 0u32;
    let is_hybrid = (cp7_0_edx & CPUID_7_0_EDX_HYBRID) != 0u32;
    let has_ibrs_all = has_arch_cap && ((arch_cap & ARCH_CAP_IBRS_ALL) != 0u64);
    let has_rrsba_ctrl = (cp7_2_edx & CPUID_7_2_EDX_RRSBA_CTRL) != 0u32;
    let has_bhi_ctrl = (cp7_2_edx & CPUID_7_2_EDX_BHI_CTRL) != 0u32;

    let rfds_no = has_arch_cap && ((arch_cap & ARCH_CAP_RFDS_NO) != 0u64);
    let rfds_clear = has_arch_cap && ((arch_cap & ARCH_CAP_RFDS_CLEAR) != 0u64);
    let rfds_ecore_ok = rfds_no || (rfds_clear && has_md_clear);

    let ibrs_ok = is_hv || (has_ibrs_ibpb && has_ibrs_all);
    let md_clear_ok = is_hv || has_md_clear;
    let pcore_ok = is_hv || !is_hybrid || bsp_core_type == INTEL_CORE_TYPE_PCORE;
    // RFDS affects Gracemont E-cores (0x20), not Golden/Raptor Cove P-cores (0x40).
    // On hybrid P-core BSP, P-core immunity applies; on any non-P-core, require RFDS_NO or (RFDS_CLEAR && MD_CLEAR).
    let rfds_policy_ok = is_hv || (is_hybrid && bsp_core_type == INTEL_CORE_TYPE_PCORE) || rfds_ecore_ok;
    let bhi_ok = is_hv || !is_rpl_h || (has_rrsba_ctrl && has_bhi_ctrl);
    let ucode_present = is_hv || ucode_rev != 0u32;
    let smrr_ok = is_hv || smrr_valid;
    let ucode_bpi_ok = is_hv || !is_rpl_h || ucode_rev >= INTEL_RPL_H_MIN_UCODE_BPI;
    let mandatory_ok = ibrs_ok && md_clear_ok && pcore_ok && rfds_policy_ok && bhi_ok && ucode_present && smrr_ok;

    PlatformAssurance {
        is_rpl_h,
        ibrs_ok,
        md_clear_ok,
        pcore_ok,
        rfds_no,
        rfds_clear,
        rfds_ecore_ok,
        rfds_policy_ok,
        bhi_ok,
        ucode_present,
        smrr_ok,
        ucode_bpi_ok,
        mandatory_ok,
    }
}

/// Non-vacuity witness: bit 6 is RRSBA_DIS_S, bit 5 (RRSBA_DIS_U) stays 0, and
/// bit 2 (SSBD) + bit 10 (BHI_DIS_S) + bit 0 (IBRS) combine cleanly.
proof fn lemma_spec_ctrl_bits_witness()
    ensures
        SPEC_CTRL_IBRS == 0x001u64,
        SPEC_CTRL_SSBD == 0x004u64,
        SPEC_CTRL_RRSBA_DIS_U == 0x020u64,
        SPEC_CTRL_RRSBA_DIS_S == 0x040u64,
        SPEC_CTRL_BHI_DIS_S == 0x400u64,
        ((SPEC_CTRL_IBRS | SPEC_CTRL_SSBD | SPEC_CTRL_RRSBA_DIS_S | SPEC_CTRL_BHI_DIS_S) & SPEC_CTRL_RRSBA_DIS_U) == 0u64,
{
    assert(
        SPEC_CTRL_IBRS == 0x001u64
        && SPEC_CTRL_SSBD == 0x004u64
        && SPEC_CTRL_RRSBA_DIS_U == 0x020u64
        && SPEC_CTRL_RRSBA_DIS_S == 0x040u64
        && SPEC_CTRL_BHI_DIS_S == 0x400u64
        && ((SPEC_CTRL_IBRS | SPEC_CTRL_SSBD | SPEC_CTRL_RRSBA_DIS_S | SPEC_CTRL_BHI_DIS_S) & SPEC_CTRL_RRSBA_DIS_U) == 0u64
    ) by (bit_vector);
}

/// Proof check: MXCSR_CREATEOS_V2 sets FTZ (bit 15), DAZ (bit 6), and masks all 6 FP exceptions.
proof fn lemma_mxcsr_bits()
    ensures
        ((MXCSR_CREATEOS_V2 >> 6) & 1u32) == 1u32,
        ((MXCSR_CREATEOS_V2 >> 7) & 0x3Fu32) == 0x3Fu32,
        ((MXCSR_CREATEOS_V2 >> 15) & 1u32) == 1u32,
{
    assert(
        ((MXCSR_CREATEOS_V2 >> 6) & 1u32) == 1u32
        && ((MXCSR_CREATEOS_V2 >> 7) & 0x3Fu32) == 0x3Fu32
        && ((MXCSR_CREATEOS_V2 >> 15) & 1u32) == 1u32
    ) by (bit_vector);
}

} // verus!
