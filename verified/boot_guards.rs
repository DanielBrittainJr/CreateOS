//! CreateOS v2 — M2a Formally Verified Boot Guards, Descriptor Encoders,
//! LAPIC LVT Encoders, and Option-A 60 Hz Beat Scheduler.
//!
//! 100% Verus-proved `#![no_std]` pure Rust:
//!   - Zero `unsafe`
//!   - Zero `assume` / `admit` / `external_body`
//!   - Zero floating-point types
//!   - Verified by `verus-core` and linked directly into the UEFI x86-64 kernel.

#![no_std]

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// 1. Hardware Control Register Bit Masks [Manual: Intel SDM Vol. 3A]
// ---------------------------------------------------------------------------
pub const CR0_PE: u64 = 1u64 << 0;
pub const CR0_EM: u64 = 1u64 << 2;
pub const CR0_TS: u64 = 1u64 << 3;
pub const CR0_NE: u64 = 1u64 << 5;
pub const CR0_WP: u64 = 1u64 << 16;
pub const CR0_NW: u64 = 1u64 << 29;
pub const CR0_CD: u64 = 1u64 << 30;
pub const CR0_PG: u64 = 1u64 << 31;

pub const CR4_PGE: u64 = 1u64 << 7;
pub const CR4_OSFXSR: u64 = 1u64 << 9;
pub const CR4_OSXMMEXCPT: u64 = 1u64 << 10;
pub const CR4_LA57: u64 = 1u64 << 12;
pub const CR4_PCIDE: u64 = 1u64 << 17;
pub const CR4_CET: u64 = 1u64 << 23;
pub const CR4_PKS: u64 = 1u64 << 24;
pub const CR4_FRED: u64 = 1u64 << 32;

pub const EFER_LME: u64 = 1u64 << 8;
pub const EFER_LMA: u64 = 1u64 << 10;
pub const EFER_NXE: u64 = 1u64 << 11;

/// MXCSR: all 6 FP exceptions masked (0x1F80) + FTZ (bit 15 = 0x8000) + DAZ (bit 6 = 0x0040).
/// [Manual: Intel SDM Vol. 1 Table 10-1; Decision #3: FTZ/DAZ ON from Day 1]
pub const MXCSR_CREATEOS_V2: u32 = 0x9FC0u32;

pub const GDT_KERNEL_CS: u16 = 0x08;
pub const GDT_KERNEL_DS: u16 = 0x10;
pub const GDT_TSS_SEL: u16 = 0x18;
pub const GDT_MAX_SLOTS: usize = 32;

pub const VEC_BEAT_TIMER: u8 = 0x40;
pub const VEC_SPURIOUS: u8 = 0xFF;

pub const QUARANTINE_THRESHOLD: u8 = 3;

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

/// Computes target M2a `CR0`, `CR4`, `EFER` values after guards pass:
/// - Sets `CR0.NE = 1` while preserving `PE`, `PG`, `WP`.
/// - Sets `CR4.OSFXSR = 1, CR4.OSXMMEXCPT = 1`, clears `CR4.PGE = 0`, keeps `LA57/CET/PKS/FRED = 0`.
/// - Sets `EFER.NXE = 1` while preserving `LME`, `LMA`.
pub fn compute_m2a_control_regs(cr0: u64, cr4: u64, efer: u64) -> (out: (u64, u64, u64))
    requires
        (cr0 & CR0_PE) != 0,
        (cr0 & CR0_PG) != 0,
        (cr4 & CR4_LA57) == 0,
        (cr4 & CR4_PCIDE) == 0,
        (cr4 & CR4_CET) == 0,
        (cr4 & CR4_PKS) == 0,
        (cr4 & CR4_FRED) == 0,
        (efer & EFER_LME) != 0,
        (efer & EFER_LMA) != 0,
    ensures
        (out.0 & CR0_PE) != 0,
        (out.0 & CR0_PG) != 0,
        (out.0 & CR0_NE) != 0,
        (out.0 & CR0_EM) == 0,
        (out.0 & CR0_TS) == 0,
        (out.0 & CR0_NW) == 0,
        (out.0 & CR0_CD) == 0,
        ((cr0 & CR0_WP) != 0) ==> ((out.0 & CR0_WP) != 0),
        (out.1 & CR4_PGE) == 0,
        (out.1 & CR4_OSFXSR) != 0,
        (out.1 & CR4_OSXMMEXCPT) != 0,
        (out.1 & CR4_LA57) == 0,
        (out.1 & CR4_PCIDE) == 0,
        (out.1 & CR4_CET) == 0,
        (out.1 & CR4_PKS) == 0,
        (out.1 & CR4_FRED) == 0,
        (out.2 & EFER_LME) != 0,
        (out.2 & EFER_LMA) != 0,
        (out.2 & EFER_NXE) != 0,
{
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

    (new_cr0, new_cr4, new_efer)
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
        ((d >> 40) & 0xF) == 0xA, // Exec/Read
        ((d >> 53) & 1) == 1,     // L = 1 (64-bit)
        ((d >> 54) & 1) == 0,     // D = 0 (mandatory when L=1)
{
    let d: u64 = 0x00AF_9A00_0000_FFFFu64;
    assert(
        ((d >> 47) & 1) == 1
        && ((d >> 45) & 3) == 0
        && ((d >> 44) & 1) == 1
        && ((d >> 40) & 0xF) == 0xA
        && ((d >> 53) & 1) == 1
        && ((d >> 54) & 1) == 0
    ) by (bit_vector) requires d == 0x00AF_9A00_0000_FFFFu64;
    d
}

/// 64-bit Ring-0 flat data segment descriptor (P=1, DPL=0, S=1, Read/Write).
pub fn encode_gdt_data64() -> (d: u64)
    ensures
        ((d >> 47) & 1) == 1,     // Present
        ((d >> 45) & 3) == 0,     // DPL = 0
        ((d >> 44) & 1) == 1,     // Code/Data (S=1)
        ((d >> 40) & 0xF) == 0x2, // Read/Write
{
    let d: u64 = 0x00CF_9200_0000_FFFFu64;
    assert(
        ((d >> 47) & 1) == 1
        && ((d >> 45) & 3) == 0
        && ((d >> 44) & 1) == 1
        && ((d >> 40) & 0xF) == 0x2
    ) by (bit_vector) requires d == 0x00CF_9200_0000_FFFFu64;
    d
}

/// Computes temporary GDT alias slot for UEFI's initial `CS` selector so `lgdt`
/// never faults before `retfq` reloads `GDT_KERNEL_CS` (`0x08`).
/// Slots 0..=4 are reserved for: Null (0), Kernel CS (1), Kernel DS (2), TSS (3..4).
pub fn gdt_uefi_cs_alias_slot(uefi_cs: u16) -> (slot: Option<usize>)
    ensures
        match slot {
            Some(s) => s >= 5 && s < GDT_MAX_SLOTS && (s * 8) == (uefi_cs as usize),
            None => true,
        }
{
    if (uefi_cs & 7) != 0 {
        return None;
    }
    let idx = (uefi_cs >> 3) as usize;
    if idx >= 5 && idx < GDT_MAX_SLOTS {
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
pub fn encode_tss_desc(base: u64, limit: u32) -> (desc: (u64, u64))
    requires
        limit <= 0xF_FFFFu32,
    ensures
        decode_tss_base(desc.0, desc.1) == base,
        decode_tss_limit(desc.0) == (limit as u64),
        ((desc.0 >> 40) & 0xF) == 0x9, // Available 64-bit TSS
        ((desc.0 >> 44) & 1) == 0,     // System descriptor (S=0)
        ((desc.0 >> 45) & 3) == 0,     // DPL = 0
        ((desc.0 >> 47) & 1) == 1,     // Present
        (desc.1 >> 32) == 0,           // Upper 32 bits reserved = 0
{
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

    (lo, hi)
}

pub open spec fn decode_idt_handler(lo: u64, hi: u64) -> u64 {
    (lo & 0xFFFFu64)
        | (((lo >> 48) & 0xFFFFu64) << 16)
        | ((hi & 0xFFFF_FFFFu64) << 32)
}

/// Encodes a 16-byte 64-bit IDT interrupt gate (`Type=0xE`, P=1, DPL=0, clears IF on entry).
pub fn encode_idt_interrupt_gate(handler: u64, selector: u16, ist: u8) -> (gate: (u64, u64))
    requires
        ist <= 7,
    ensures
        decode_idt_handler(gate.0, gate.1) == handler,
        ((gate.0 >> 16) & 0xFFFFu64) == (selector as u64),
        ((gate.0 >> 32) & 7u64) == (ist as u64),
        ((gate.0 >> 40) & 0xFFu64) == 0x8Eu64, // P=1, DPL=0, S=0, Type=0xE
        (gate.1 >> 32) == 0,
{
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

    (lo, hi)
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
pub fn encode_lvt_tsc_deadline(vector: u8) -> (v: u32)
    requires
        vector >= 32,
    ensures
        ((v >> 17) & 3u32) == 2u32,
        ((v >> 16) & 1u32) == 0u32,
        (v & 0xFFu32) == (vector as u32),
{
    let v = (2u32 << 17) | (vector as u32);
    assert(
        ((v >> 17) & 3u32) == 2u32
        && ((v >> 16) & 1u32) == 0u32
        && (v & 0xFFu32) == (vector as u32)
    ) by (bit_vector)
        requires (vector as u32) <= 0xFFu32, v == ((2u32 << 17) | (vector as u32));
    v
}

/// Encodes LVT Timer in One-Shot mode (bits 18:17 = 00b, unmasked, vector >= 32).
pub fn encode_lvt_oneshot(vector: u8) -> (v: u32)
    requires
        vector >= 32,
    ensures
        ((v >> 17) & 3u32) == 0u32,
        ((v >> 16) & 1u32) == 0u32,
        (v & 0xFFu32) == (vector as u32),
{
    let v = vector as u32;
    assert(
        ((v >> 17) & 3u32) == 0u32
        && ((v >> 16) & 1u32) == 0u32
        && (v & 0xFFu32) == (vector as u32)
    ) by (bit_vector)
        requires (vector as u32) <= 0xFFu32, v == (vector as u32);
    v
}

/// Encodes LAPIC Spurious Interrupt Vector Register (APIC SW Enable bit 8 = 1).
pub fn encode_lapic_svr(spurious_vec: u8) -> (v: u32)
    requires
        spurious_vec >= 32,
    ensures
        ((v >> 8) & 1u32) == 1u32,
        (v & 0xFFu32) == (spurious_vec as u32),
{
    let v = (1u32 << 8) | (spurious_vec as u32);
    assert(((v >> 8) & 1u32) == 1u32 && (v & 0xFFu32) == (spurious_vec as u32)) by (bit_vector)
        requires (spurious_vec as u32) <= 0xFFu32, v == ((1u32 << 8) | (spurious_vec as u32));
    v
}

// ---------------------------------------------------------------------------
// 4. Drift-Free 60 Hz Beat Clock & Option-A Overrun/SMI/Quarantine Machine
// ---------------------------------------------------------------------------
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

/// Exact integer ticks per 60 Hz beat (`tsc_hz / 60`).
pub fn beat_ticks_60hz(tsc_hz: u64) -> (ticks: u64)
    requires
        tsc_hz >= 60,
    ensures
        ticks == tsc_hz / 60,
        ticks >= 1,
{
    tsc_hz / 60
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

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum BeatOutcome {
    OnTime,
    MachineSmiShed,
    BlockOverrunShed,
    BlockQuarantined,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct BlockHealth {
    pub consecutive_non_smi_overruns: u8,
    pub quarantined: bool,
    pub total_non_smi_overruns: u64,
    pub total_smi_overruns: u64,
}

impl BlockHealth {
    pub open spec fn wf(&self) -> bool {
        self.quarantined == (self.consecutive_non_smi_overruns >= QUARANTINE_THRESHOLD)
        && self.consecutive_non_smi_overruns <= QUARANTINE_THRESHOLD
    }

    pub fn new() -> (h: Self)
        ensures
            h.wf(),
            !h.quarantined,
            h.consecutive_non_smi_overruns == 0,
    {
        BlockHealth {
            consecutive_non_smi_overruns: 0,
            quarantined: false,
            total_non_smi_overruns: 0,
            total_smi_overruns: 0,
        }
    }

    pub fn is_admissible(&self) -> (ok: bool)
        requires
            self.wf(),
        ensures
            ok == !self.quarantined,
    {
        !self.quarantined
    }

    /// Option-A overrun + `MSR_SMI_COUNT` blame filter + `n=3` Quarantine transition.
    pub fn record_outcome(
        &mut self,
        elapsed_tsc: u64,
        budget_tsc: u64,
        smi_delta: u64,
    ) -> (out: BeatOutcome)
        requires
            old(self).wf(),
            !old(self).quarantined,
        ensures
            final(self).wf(),
            // On-time execution resets consecutive non-SMI overrun streak and never quarantines
            (elapsed_tsc <= budget_tsc) ==> (
                out == BeatOutcome::OnTime
                && !final(self).quarantined
                && final(self).consecutive_non_smi_overruns == 0
            ),
            // SMI-attributed overrun sheds the beat but NEVER penalizes or quarantines the block
            (elapsed_tsc > budget_tsc && smi_delta > 0) ==> (
                out == BeatOutcome::MachineSmiShed
                && !final(self).quarantined
                && final(self).consecutive_non_smi_overruns == old(self).consecutive_non_smi_overruns
            ),
            // Non-SMI overrun increments streak and quarantines on the 3rd consecutive fault
            (elapsed_tsc > budget_tsc && smi_delta == 0) ==> (
                final(self).consecutive_non_smi_overruns == old(self).consecutive_non_smi_overruns + 1
                && (final(self).consecutive_non_smi_overruns >= QUARANTINE_THRESHOLD
                    ==> (final(self).quarantined && out == BeatOutcome::BlockQuarantined))
                && (final(self).consecutive_non_smi_overruns < QUARANTINE_THRESHOLD
                    ==> (!final(self).quarantined && out == BeatOutcome::BlockOverrunShed))
            ),
    {
        if elapsed_tsc <= budget_tsc {
            self.consecutive_non_smi_overruns = 0;
            BeatOutcome::OnTime
        } else if smi_delta > 0 {
            self.total_smi_overruns = self.total_smi_overruns.wrapping_add(1);
            BeatOutcome::MachineSmiShed
        } else {
            self.total_non_smi_overruns = self.total_non_smi_overruns.wrapping_add(1);
            self.consecutive_non_smi_overruns = self.consecutive_non_smi_overruns.wrapping_add(1);
            if self.consecutive_non_smi_overruns >= QUARANTINE_THRESHOLD {
                self.quarantined = true;
                BeatOutcome::BlockQuarantined
            } else {
                BeatOutcome::BlockOverrunShed
            }
        }
    }
}

/// Proof check: MSI Stealth 16's exact 2,918,400,000 Hz crystal TSC divides cleanly at 60 Hz.
proof fn lemma_laptop_60hz_exact()
    ensures
        2_918_400_000u64 / 60u64 == 48_640_000u64,
        2_918_400_000u64 % 60u64 == 0u64,
{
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
