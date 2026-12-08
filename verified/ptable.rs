//! CreateOS v2 — M2b Formally Verified 4-Level x86-64 Page-Table Encoder & Auditor (`ptable.rs`).
//!
//! 100% Verus-proved `#![no_std]` pure Rust:
//!   - ZERO `unsafe`, ZERO `assume`, ZERO `external_body`, ZERO floats
//!   - 100% Gate 8 total public API (ZERO `requires` on any `pub` exec fn)
//!
//! Formally enforces:
//!   - T1 (Strict W^X): No present leaf is simultaneously writable and executable.
//!   - T2 (Exclusive Write Isolation): Non-owner callers get Unmapped (`P=0`) on column pages.
//!   - T3 (Non-Exec MMIO/GOP): UC (MMIO) and WC (GOP framebuffer) pages are NEVER executable.
//!   - Supervisor-Only (`U/S=0`), Non-Global (`G=0`), Pre-Accessed (`A=1`, `D=1` on writable).
//!   - Exact `IA32_PAT` slot selection (`PAT_CREATEOS_V2 = 0x0007_0406_0007_0106`).

#![no_std]

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// 1. Hardware Page-Table & PAT Constants [Intel SDM Vol. 3A §4.5, §11.12]
// ---------------------------------------------------------------------------
pub const PAGE_SIZE_4K: u64 = 4096;
pub const PAGE_SIZE_2M: u64 = 2 * 1024 * 1024;
pub const PAGE_OFFSET_MASK_4K: u64 = 0xFFF;
pub const PAGE_OFFSET_MASK_2M: u64 = 0x1F_FFFF;
pub const ECAM_SIZE_256M: u64 = 256 * 1024 * 1024;

/// Physical address limit matching Intel i7-13620H 39-bit HAW (512 GiB).
pub const MAX_PHYS_ADDR: u64 = 1u64 << 39;
pub const PHYS_ADDR_MASK_4K: u64 = 0x000F_FFFF_FFFF_F000u64;
pub const PHYS_ADDR_MASK_2M: u64 = 0x000F_FFFF_FFE0_0000u64;

pub const PTE_P: u64 = 1u64 << 0;   // Present
pub const PTE_RW: u64 = 1u64 << 1;  // Read/Write
pub const PTE_US: u64 = 1u64 << 2;  // User/Supervisor
pub const PTE_PWT: u64 = 1u64 << 3; // Page-level Write-Through (PAT index bit 0)
pub const PTE_PCD: u64 = 1u64 << 4; // Page-level Cache Disable (PAT index bit 1)
pub const PTE_A: u64 = 1u64 << 5;   // Accessed (pre-set to 1 at all 4 levels)
pub const PTE_D: u64 = 1u64 << 6;   // Dirty (pre-set to 1 on writable leaves)
pub const PTE_PS: u64 = 1u64 << 7;  // Page Size (1 for 2 MiB leaf PDE; 0 for 4 KiB PTE / table link)
pub const PTE_G: u64 = 1u64 << 8;   // Global (MUST be 0; CR4.PGE=0)
pub const PTE_XD: u64 = 1u64 << 63; // Execute Disable (NX)
pub const PTE_RESERVED_HIGH_MASK: u64 = 0x7FF0_0000_0000_0000u64; // bits 52..62
pub const PTE_2M_MBZ_MASK: u64 = 0x001F_F000u64; // 2 MiB PDE PAT bit (12) + MBZ bits 13..20

/// IA32_PAT value for CreateOS v2:
///   Slot 0 (PWT=0, PCD=0, PAT=0): 0x06 = WB (normal RAM)
///   Slot 1 (PWT=1, PCD=0, PAT=0): 0x01 = WC (GOP framebuffer)
///   Slot 2 (PWT=0, PCD=1, PAT=0): 0x07 = UC-
///   Slot 3 (PWT=1, PCD=1, PAT=0): 0x00 = UC (LAPIC/IOAPIC/ECAM/DMAR MMIO)
pub const PAT_CREATEOS_V2: u64 = 0x0007_0406_0007_0106u64;

pub const PAT_TYPE_UC: u8 = 0x00;
pub const PAT_TYPE_WC: u8 = 0x01;
pub const PAT_TYPE_WB: u8 = 0x06;

pub open spec fn pat_slot_byte(pat: u64, slot: u64) -> u64 {
    (pat >> (slot * 8)) & 0xFFu64
}

proof fn lemma_pat_createos_v2_slots()
    ensures
        pat_slot_byte(PAT_CREATEOS_V2, 0) == PAT_TYPE_WB as u64,
        pat_slot_byte(PAT_CREATEOS_V2, 1) == PAT_TYPE_WC as u64,
        pat_slot_byte(PAT_CREATEOS_V2, 3) == PAT_TYPE_UC as u64,
{
    assert(
        ((PAT_CREATEOS_V2 >> 0) & 0xFFu64) == 0x06u64
        && ((PAT_CREATEOS_V2 >> 8) & 0xFFu64) == 0x01u64
        && ((PAT_CREATEOS_V2 >> 24) & 0xFFu64) == 0x00u64
    ) by (bit_vector);
}

// ---------------------------------------------------------------------------
// 2. Types & Spec Predicates for Page Table Entries
// ---------------------------------------------------------------------------
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum MemType {
    Wb, // Slot 0: PWT=0, PCD=0
    Wc, // Slot 1: PWT=1, PCD=0
    Uc, // Slot 3: PWT=1, PCD=1
}

/// W^X-by-construction page rights: simultaneous Write + Execute is unrepresentable.
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum PageRights {
    Unmapped,
    ReadOnly,
    ReadWrite,
    ReadExec,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum BlockPhase {
    Loading,   // ReadWrite, XD=1 (code being copied in)
    Executing, // ReadExec,  R/W=0, XD=0 (sealed against writes under CR0.WP=1)
}

pub open spec fn entry_present(e: u64) -> bool { (e & PTE_P) != 0 }
pub open spec fn entry_writable(e: u64) -> bool { (e & PTE_RW) != 0 }
pub open spec fn entry_user(e: u64) -> bool { (e & PTE_US) != 0 }
pub open spec fn entry_accessed(e: u64) -> bool { (e & PTE_A) != 0 }
pub open spec fn entry_dirty(e: u64) -> bool { (e & PTE_D) != 0 }
pub open spec fn entry_ps(e: u64) -> bool { (e & PTE_PS) != 0 }
pub open spec fn entry_exec(e: u64) -> bool { (e & PTE_XD) == 0 }

pub open spec fn memtype_bits(mt: MemType) -> u64 {
    match mt {
        MemType::Wb => 0u64,
        MemType::Wc => PTE_PWT,
        MemType::Uc => PTE_PWT | PTE_PCD,
    }
}

pub open spec fn memtype_pat_slot(mt: MemType) -> u64 {
    let bits = memtype_bits(mt);
    let pwt = (bits >> 3) & 1u64;
    let pcd = (bits >> 4) & 1u64;
    (pwt + 2u64 * pcd) as u64
}

pub open spec fn entry_memtype_matches(e: u64, mt: MemType) -> bool {
    (e & (PTE_PWT | PTE_PCD)) == memtype_bits(mt)
}

proof fn lemma_memtype_bits_select_pat_slots()
    ensures
        memtype_pat_slot(MemType::Wb) == 0u64
            && pat_slot_byte(PAT_CREATEOS_V2, memtype_pat_slot(MemType::Wb)) == PAT_TYPE_WB as u64,
        memtype_pat_slot(MemType::Wc) == 1u64
            && pat_slot_byte(PAT_CREATEOS_V2, memtype_pat_slot(MemType::Wc)) == PAT_TYPE_WC as u64,
        memtype_pat_slot(MemType::Uc) == 3u64
            && pat_slot_byte(PAT_CREATEOS_V2, memtype_pat_slot(MemType::Uc)) == PAT_TYPE_UC as u64,
{
    lemma_pat_createos_v2_slots();
    assert(((0u64 >> 3) & 1u64) == 0u64 && ((0u64 >> 4) & 1u64) == 0u64) by (bit_vector);
    assert(((PTE_PWT >> 3) & 1u64) == 1u64 && ((PTE_PWT >> 4) & 1u64) == 0u64) by (bit_vector);
    assert((((PTE_PWT | PTE_PCD) >> 3) & 1u64) == 1u64 && (((PTE_PWT | PTE_PCD) >> 4) & 1u64) == 1u64) by (bit_vector);
}

/// Security invariant for every leaf (4 KiB or 2 MiB) page table entry.
pub open spec fn leaf_wf(e: u64, rights: PageRights, mt: MemType) -> bool {
    match rights {
        PageRights::Unmapped => e == 0,
        PageRights::ReadOnly => {
            &&& entry_present(e)
            &&& !entry_writable(e)
            &&& !entry_exec(e)
            &&& !entry_user(e)
            &&& entry_accessed(e)
            &&& entry_memtype_matches(e, mt)
        }
        PageRights::ReadWrite => {
            &&& entry_present(e)
            &&& entry_writable(e)
            &&& !entry_exec(e)
            &&& !entry_user(e)
            &&& entry_accessed(e)
            &&& entry_dirty(e)
            &&& entry_memtype_matches(e, mt)
        }
        PageRights::ReadExec => {
            &&& mt == MemType::Wb
            &&& entry_present(e)
            &&& !entry_writable(e)
            &&& entry_exec(e)
            &&& !entry_user(e)
            &&& entry_accessed(e)
            &&& entry_memtype_matches(e, MemType::Wb)
        }
    }
}

proof fn lemma_zero_entry()
    ensures
        (0u64 & PTE_P) == 0,
        (0u64 & PTE_RW) == 0,
        (0u64 & PTE_US) == 0,
        (0u64 & PTE_PS) == 0,
        (0u64 & PTE_A) == 0,
        (0u64 & PTE_D) == 0,
        (0u64 & PTE_XD) == 0,
        (0u64 & !(PTE_PWT | PTE_PCD)) == 0,
{
    assert(
        (0u64 & PTE_P) == 0
        && (0u64 & PTE_RW) == 0
        && (0u64 & PTE_US) == 0
        && (0u64 & PTE_PS) == 0
        && (0u64 & PTE_A) == 0
        && (0u64 & PTE_D) == 0
        && (0u64 & PTE_XD) == 0
        && (0u64 & !(PTE_PWT | PTE_PCD)) == 0
    ) by (bit_vector);
}

/// Global W^X + Supervisor-Only + Pre-Accessed + Non-Exec MMIO/GOP theorem on any `leaf_wf` entry.
pub proof fn theorem_leaf_security(e: u64, rights: PageRights, mt: MemType)
    requires
        leaf_wf(e, rights, mt),
    ensures
        // T1: W^X — no present leaf is both writable and executable
        entry_present(e) ==> !(entry_writable(e) && entry_exec(e)),
        // Supervisor-Only — U/S == 0 on every entry
        !entry_user(e),
        // Pre-Accessed — A == 1 on every present leaf; D == 1 on every writable leaf
        entry_present(e) ==> entry_accessed(e),
        (entry_present(e) && entry_writable(e)) ==> entry_dirty(e),
        // T3: MMIO (UC) and GOP (WC) leaves are NEVER executable
        (entry_present(e) && mt != MemType::Wb) ==> !entry_exec(e),
{
    lemma_zero_entry();
}

// ---------------------------------------------------------------------------
// 3. Bit-Exact 4-Level Entry Encoders (100% Gate 8 Total — 0 `requires`)
// ---------------------------------------------------------------------------

/// Encodes an upper-level table pointer (PML4E, PDPTE, or non-leaf PDE):
/// `P=1, R/W=1, U/S=0, A=1, PS=0, XD=0`, 4 KiB-aligned child table physical address < 512 GiB.
/// Total (0 `requires`): returns `None` iff misaligned or `>= MAX_PHYS_ADDR`.
pub fn encode_table_link(child_table_phys: u64) -> (res: Option<u64>)
    ensures
        match res {
            Some(e) => {
                &&& (child_table_phys & 0xFFFu64) == 0
                &&& child_table_phys < MAX_PHYS_ADDR
                &&& entry_present(e)
                &&& entry_writable(e)
                &&& !entry_user(e)
                &&& entry_accessed(e)
                &&& !entry_ps(e)
                &&& entry_exec(e)
                &&& (e & PHYS_ADDR_MASK_4K) == child_table_phys
            }
            None => (child_table_phys & 0xFFFu64) != 0 || child_table_phys >= MAX_PHYS_ADDR,
        }
{
    if (child_table_phys & 0xFFFu64) != 0 || child_table_phys >= MAX_PHYS_ADDR {
        return None;
    }
    let e = child_table_phys | PTE_P | PTE_RW | PTE_A;
    assert(
        (e & PTE_P) != 0
        && (e & PTE_RW) != 0
        && (e & PTE_US) == 0
        && (e & PTE_A) != 0
        && (e & PTE_PS) == 0
        && (e & PTE_XD) == 0
        && (e & PHYS_ADDR_MASK_4K) == child_table_phys
    ) by (bit_vector)
        requires
            (child_table_phys & 0xFFFu64) == 0,
            child_table_phys < (1u64 << 39),
            e == (child_table_phys | PTE_P | PTE_RW | PTE_A);
    Some(e)
}

fn memtype_flags(mt: MemType) -> (f: u64)
    ensures
        f == memtype_bits(mt),
        (f & !(PTE_PWT | PTE_PCD)) == 0,
{
    match mt {
        MemType::Wb => {
            proof { lemma_zero_entry(); }
            0u64
        }
        MemType::Wc => {
            assert((PTE_PWT & !(PTE_PWT | PTE_PCD)) == 0) by (bit_vector);
            PTE_PWT
        }
        MemType::Uc => {
            assert(((PTE_PWT | PTE_PCD) & !(PTE_PWT | PTE_PCD)) == 0) by (bit_vector);
            PTE_PWT | PTE_PCD
        }
    }
}

/// Encodes a 4 KiB leaf PTE enforcing W^X, U/S=0, A=1, D=1 (writable), and exact PAT memory type.
/// Total (0 `requires`): returns `None` if misaligned, `>= MAX_PHYS_ADDR`, or `ReadExec && mt != Wb`.
pub fn encode_leaf_4k(phys: u64, rights: PageRights, mt: MemType) -> (res: Option<u64>)
    ensures
        match res {
            Some(e) => {
                &&& (phys & 0xFFFu64) == 0
                &&& phys < MAX_PHYS_ADDR
                &&& (rights == PageRights::ReadExec ==> mt == MemType::Wb)
                &&& leaf_wf(e, rights, mt)
                &&& !entry_ps(e)
                &&& (entry_present(e) ==> (e & PHYS_ADDR_MASK_4K) == phys)
            }
            None => {
                (phys & 0xFFFu64) != 0
                || phys >= MAX_PHYS_ADDR
                || (rights == PageRights::ReadExec && mt != MemType::Wb)
            }
        }
{
    if (phys & 0xFFFu64) != 0 || phys >= MAX_PHYS_ADDR {
        return None;
    }
    let mf = memtype_flags(mt);
    match rights {
        PageRights::Unmapped => {
            proof { lemma_zero_entry(); }
            Some(0u64)
        }
        PageRights::ReadOnly => {
            let e = phys | PTE_P | PTE_A | PTE_XD | mf;
            assert(
                (e & PTE_P) != 0
                && (e & PTE_RW) == 0
                && (e & PTE_US) == 0
                && (e & PTE_A) != 0
                && (e & PTE_PS) == 0
                && (e & PTE_XD) != 0
                && (e & (PTE_PWT | PTE_PCD)) == mf
                && (e & PHYS_ADDR_MASK_4K) == phys
            ) by (bit_vector)
                requires
                    (phys & 0xFFFu64) == 0,
                    phys < (1u64 << 39),
                    (mf & !(PTE_PWT | PTE_PCD)) == 0,
                    e == (phys | PTE_P | PTE_A | PTE_XD | mf);
            Some(e)
        }
        PageRights::ReadWrite => {
            let e = phys | PTE_P | PTE_RW | PTE_A | PTE_D | PTE_XD | mf;
            assert(
                (e & PTE_P) != 0
                && (e & PTE_RW) != 0
                && (e & PTE_US) == 0
                && (e & PTE_A) != 0
                && (e & PTE_D) != 0
                && (e & PTE_PS) == 0
                && (e & PTE_XD) != 0
                && (e & (PTE_PWT | PTE_PCD)) == mf
                && (e & PHYS_ADDR_MASK_4K) == phys
            ) by (bit_vector)
                requires
                    (phys & 0xFFFu64) == 0,
                    phys < (1u64 << 39),
                    (mf & !(PTE_PWT | PTE_PCD)) == 0,
                    e == (phys | PTE_P | PTE_RW | PTE_A | PTE_D | PTE_XD | mf);
            Some(e)
        }
        PageRights::ReadExec => {
            match mt {
                MemType::Wb => {}
                MemType::Wc | MemType::Uc => return None,
            }
            let e = phys | PTE_P | PTE_A;
            assert(
                (e & PTE_P) != 0
                && (e & PTE_RW) == 0
                && (e & PTE_US) == 0
                && (e & PTE_A) != 0
                && (e & PTE_PS) == 0
                && (e & PTE_XD) == 0
                && (e & (PTE_PWT | PTE_PCD)) == 0
                && (e & PHYS_ADDR_MASK_4K) == phys
            ) by (bit_vector)
                requires
                    (phys & 0xFFFu64) == 0,
                    phys < (1u64 << 39),
                    e == (phys | PTE_P | PTE_A);
            Some(e)
        }
    }
}

/// Encodes a 2 MiB leaf PDE enforcing W^X, U/S=0, A=1, D=1 (writable), PS=1, and exact PAT type.
/// Total (0 `requires`): returns `None` if misaligned, `>= MAX_PHYS_ADDR`, or `ReadExec && mt != Wb`.
pub fn encode_leaf_2m(phys_2m: u64, rights: PageRights, mt: MemType) -> (res: Option<u64>)
    ensures
        match res {
            Some(e) => {
                &&& (phys_2m & PAGE_OFFSET_MASK_2M) == 0
                &&& phys_2m < MAX_PHYS_ADDR
                &&& (rights == PageRights::ReadExec ==> mt == MemType::Wb)
                &&& leaf_wf(e, rights, mt)
                &&& (entry_present(e) ==> entry_ps(e))
                &&& (entry_present(e) ==> (e & PHYS_ADDR_MASK_2M) == phys_2m)
            }
            None => {
                (phys_2m & PAGE_OFFSET_MASK_2M) != 0
                || phys_2m >= MAX_PHYS_ADDR
                || (rights == PageRights::ReadExec && mt != MemType::Wb)
            }
        }
{
    if (phys_2m & PAGE_OFFSET_MASK_2M) != 0 || phys_2m >= MAX_PHYS_ADDR {
        return None;
    }
    let mf = memtype_flags(mt);
    match rights {
        PageRights::Unmapped => {
            proof { lemma_zero_entry(); }
            Some(0u64)
        }
        PageRights::ReadOnly => {
            let e = phys_2m | PTE_P | PTE_A | PTE_PS | PTE_XD | mf;
            assert(
                (e & PTE_P) != 0
                && (e & PTE_RW) == 0
                && (e & PTE_US) == 0
                && (e & PTE_A) != 0
                && (e & PTE_PS) != 0
                && (e & PTE_XD) != 0
                && (e & (PTE_PWT | PTE_PCD)) == mf
                && (e & PHYS_ADDR_MASK_2M) == phys_2m
            ) by (bit_vector)
                requires
                    (phys_2m & 0x1F_FFFFu64) == 0,
                    phys_2m < (1u64 << 39),
                    (mf & !(PTE_PWT | PTE_PCD)) == 0,
                    e == (phys_2m | PTE_P | PTE_A | PTE_PS | PTE_XD | mf);
            Some(e)
        }
        PageRights::ReadWrite => {
            let e = phys_2m | PTE_P | PTE_RW | PTE_A | PTE_D | PTE_PS | PTE_XD | mf;
            assert(
                (e & PTE_P) != 0
                && (e & PTE_RW) != 0
                && (e & PTE_US) == 0
                && (e & PTE_A) != 0
                && (e & PTE_D) != 0
                && (e & PTE_PS) != 0
                && (e & PTE_XD) != 0
                && (e & (PTE_PWT | PTE_PCD)) == mf
                && (e & PHYS_ADDR_MASK_2M) == phys_2m
            ) by (bit_vector)
                requires
                    (phys_2m & 0x1F_FFFFu64) == 0,
                    phys_2m < (1u64 << 39),
                    (mf & !(PTE_PWT | PTE_PCD)) == 0,
                    e == (phys_2m | PTE_P | PTE_RW | PTE_A | PTE_D | PTE_PS | PTE_XD | mf);
            Some(e)
        }
        PageRights::ReadExec => {
            match mt {
                MemType::Wb => {}
                MemType::Wc | MemType::Uc => return None,
            }
            let e = phys_2m | PTE_P | PTE_A | PTE_PS;
            assert(
                (e & PTE_P) != 0
                && (e & PTE_RW) == 0
                && (e & PTE_US) == 0
                && (e & PTE_A) != 0
                && (e & PTE_PS) != 0
                && (e & PTE_XD) == 0
                && (e & (PTE_PWT | PTE_PCD)) == 0
                && (e & PHYS_ADDR_MASK_2M) == phys_2m
            ) by (bit_vector)
                requires
                    (phys_2m & 0x1F_FFFFu64) == 0,
                    phys_2m < (1u64 << 39),
                    e == (phys_2m | PTE_P | PTE_A | PTE_PS);
            Some(e)
        }
    }
}

// ---------------------------------------------------------------------------
// 4. 4-Level Address Indexing Helpers (Identity Map VA == PA < 512 GiB)
// ---------------------------------------------------------------------------
pub fn pml4_index(va: u64) -> (idx: usize)
    ensures
        idx < 512,
        idx == ((va >> 39) & 0x1FFu64) as usize,
{
    let idx = ((va >> 39) & 0x1FFu64) as usize;
    assert(((va >> 39) & 0x1FFu64) < 512u64) by (bit_vector);
    idx
}

pub fn pdpt_index(va: u64) -> (idx: usize)
    ensures
        idx < 512,
        idx == ((va >> 30) & 0x1FFu64) as usize,
{
    let idx = ((va >> 30) & 0x1FFu64) as usize;
    assert(((va >> 30) & 0x1FFu64) < 512u64) by (bit_vector);
    idx
}

pub fn pd_index(va: u64) -> (idx: usize)
    ensures
        idx < 512,
        idx == ((va >> 21) & 0x1FFu64) as usize,
{
    let idx = ((va >> 21) & 0x1FFu64) as usize;
    assert(((va >> 21) & 0x1FFu64) < 512u64) by (bit_vector);
    idx
}

pub fn pt_index(va: u64) -> (idx: usize)
    ensures
        idx < 512,
        idx == ((va >> 12) & 0x1FFu64) as usize,
{
    let idx = ((va >> 12) & 0x1FFu64) as usize;
    assert(((va >> 12) & 0x1FFu64) < 512u64) by (bit_vector);
    idx
}

// ---------------------------------------------------------------------------
// 5. Hardware-Wall Ownership & Runtime Rights Transitions (T1, T2, T3)
// ---------------------------------------------------------------------------

/// Computes exact 4 KiB PTE for a block code page across Loading (RW, XD=1) vs Executing (RX, R/W=0).
/// Total (0 `requires`): returns `None` if misaligned or `>= MAX_PHYS_ADDR`.
pub fn encode_block_code_pte(phys: u64, phase: BlockPhase) -> (res: Option<u64>)
    ensures
        match res {
            Some(e) => {
                &&& (phys & 0xFFFu64) == 0
                &&& phys < MAX_PHYS_ADDR
                &&& match phase {
                    BlockPhase::Loading => leaf_wf(e, PageRights::ReadWrite, MemType::Wb),
                    BlockPhase::Executing => leaf_wf(e, PageRights::ReadExec, MemType::Wb),
                }
                &&& (entry_present(e) ==> !(entry_writable(e) && entry_exec(e)))
            }
            None => (phys & 0xFFFu64) != 0 || phys >= MAX_PHYS_ADDR,
        }
{
    match phase {
        BlockPhase::Loading => encode_leaf_4k(phys, PageRights::ReadWrite, MemType::Wb),
        BlockPhase::Executing => encode_leaf_4k(phys, PageRights::ReadExec, MemType::Wb),
    }
}

/// Computes exact 4 KiB PTE for a per-owner column page while `active_caller` is executing.
/// Total (0 `requires`): returns `None` if misaligned or `>= MAX_PHYS_ADDR`.
pub fn encode_column_pte_for_caller(
    phys: u64,
    page_owner: u16,
    active_caller: u16,
    write_grant: bool,
) -> (res: Option<u64>)
    ensures
        match res {
            Some(e) => {
                &&& (phys & 0xFFFu64) == 0
                &&& phys < MAX_PHYS_ADDR
                &&& ((page_owner != active_caller) ==> (e == 0 && !entry_present(e)))
                &&& ((page_owner == active_caller && write_grant)
                        ==> leaf_wf(e, PageRights::ReadWrite, MemType::Wb))
                &&& ((page_owner == active_caller && !write_grant)
                        ==> leaf_wf(e, PageRights::ReadOnly, MemType::Wb))
                &&& (entry_present(e) ==> !entry_exec(e))
            }
            None => (phys & 0xFFFu64) != 0 || phys >= MAX_PHYS_ADDR,
        }
{
    if page_owner != active_caller {
        proof { lemma_zero_entry(); }
        encode_leaf_4k(phys, PageRights::Unmapped, MemType::Wb)
    } else if write_grant {
        encode_leaf_4k(phys, PageRights::ReadWrite, MemType::Wb)
    } else {
        encode_leaf_4k(phys, PageRights::ReadOnly, MemType::Wb)
    }
}

/// Complete hardware security & identity specification for a leaf entry at virtual address `expected_pa`.
pub open spec fn leaf_audit_spec(expected_pa: u64, is_2m: bool, e: u64) -> bool {
    if e == 0u64 {
        true
    } else {
        &&& entry_present(e)
        &&& !entry_user(e)
        &&& (e & PTE_G) == 0u64
        &&& entry_accessed(e)
        &&& !(entry_writable(e) && entry_exec(e))
        &&& (entry_writable(e) ==> entry_dirty(e))
        // Non-WB (MMIO / WC framebuffer) pages are NEVER executable!
        &&& ((e & (PTE_PWT | PTE_PCD)) != 0u64 ==> !entry_exec(e))
        // High reserved bits (52..62) are zero
        &&& (e & PTE_RESERVED_HIGH_MASK) == 0u64
        // Exact VA == PA identity mapping within 39-bit HAW, zero PAT bit & zero MBZ bits
        &&& expected_pa < MAX_PHYS_ADDR
        &&& if is_2m {
            &&& entry_ps(e)
            &&& (e & PTE_2M_MBZ_MASK) == 0u64
            &&& (expected_pa & PAGE_OFFSET_MASK_2M) == 0u64
            &&& (e & PHYS_ADDR_MASK_2M) == expected_pa
        } else {
            &&& !entry_ps(e) // bit 7 is PAT_4K on 4 KiB PTE -> MUST be 0 (slots 0..3 only)
            &&& (expected_pa & 0xFFFu64) == 0u64
            &&& (e & PHYS_ADDR_MASK_4K) == expected_pa
        }
    }
}

/// Complete bidirectional runtime page-table leaf auditor (callable on every leaf before CR3 load).
pub fn audit_leaf_entry(expected_pa: u64, is_2m: bool, e: u64) -> (ok: bool)
    ensures
        ok <==> leaf_audit_spec(expected_pa, is_2m, e),
{
    if e == 0 {
        return true;
    }
    if (e & PTE_P) == 0 {
        return false;
    }
    if (e & PTE_US) != 0 || (e & PTE_G) != 0 {
        return false;
    }
    if (e & PTE_A) == 0 {
        return false;
    }
    let writable = (e & PTE_RW) != 0;
    let executable = (e & PTE_XD) == 0;
    if writable && executable {
        return false;
    }
    if writable && (e & PTE_D) == 0 {
        return false;
    }
    if (e & (PTE_PWT | PTE_PCD)) != 0 && executable {
        return false;
    }
    if (e & PTE_RESERVED_HIGH_MASK) != 0 {
        return false;
    }
    if expected_pa >= MAX_PHYS_ADDR {
        return false;
    }
    if is_2m {
        if (e & PTE_PS) == 0 || (e & PTE_2M_MBZ_MASK) != 0 {
            return false;
        }
        if (expected_pa & PAGE_OFFSET_MASK_2M) != 0 || (e & PHYS_ADDR_MASK_2M) != expected_pa {
            return false;
        }
    } else {
        if (e & PTE_PS) != 0 {
            return false;
        }
        if (expected_pa & 0xFFFu64) != 0 || (e & PHYS_ADDR_MASK_4K) != expected_pa {
            return false;
        }
    }
    true
}

pub open spec fn page_in_range_spec(phys: u64, base: u64, size: u64) -> bool {
    size > 0 && phys >= base && (phys as int) < (base as int) + (size as int)
}

/// Checks whether a 4 KiB physical page falls inside `[base, base + size)`.
pub fn page_in_range(phys: u64, base: u64, size: u64) -> (inside: bool)
    ensures
        inside <==> page_in_range_spec(phys, base, size),
{
    if size == 0 || phys < base {
        return false;
    }
    match base.checked_add(size) {
        Some(end) => phys < end,
        None => true,
    }
}

pub open spec fn is_mmio_page_spec(
    phys_4k: u64,
    lapic_base: u64,
    ioapic_base: u64,
    ecam_base: u64,
    dmar0_base: u64,
    dmar1_base: u64,
) -> bool {
    (lapic_base != 0 && page_in_range_spec(phys_4k, lapic_base, PAGE_SIZE_4K))
    || (ioapic_base != 0 && page_in_range_spec(phys_4k, ioapic_base, PAGE_SIZE_4K))
    || (dmar0_base != 0 && page_in_range_spec(phys_4k, dmar0_base, PAGE_SIZE_4K))
    || (dmar1_base != 0 && page_in_range_spec(phys_4k, dmar1_base, PAGE_SIZE_4K))
    || (ecam_base != 0 && page_in_range_spec(phys_4k, ecam_base, ECAM_SIZE_256M))
}

/// Classifies the exact hardware memory type (UC / WC / WB) for any 4 KiB identity-mapped page.
/// Proves complete 3-way classification: MMIO (`UC`) > GOP framebuffer (`WC`) > normal RAM (`WB`).
pub fn classify_page_memtype(
    phys_4k: u64,
    fb_base: u64,
    fb_size: u64,
    lapic_base: u64,
    ioapic_base: u64,
    ecam_base: u64,
    dmar0_base: u64,
    dmar1_base: u64,
) -> (mt: MemType)
    ensures
        is_mmio_page_spec(phys_4k, lapic_base, ioapic_base, ecam_base, dmar0_base, dmar1_base)
            ==> mt == MemType::Uc,
        (!is_mmio_page_spec(phys_4k, lapic_base, ioapic_base, ecam_base, dmar0_base, dmar1_base)
            && fb_base != 0 && page_in_range_spec(phys_4k, fb_base, fb_size))
            ==> mt == MemType::Wc,
        (!is_mmio_page_spec(phys_4k, lapic_base, ioapic_base, ecam_base, dmar0_base, dmar1_base)
            && !(fb_base != 0 && page_in_range_spec(phys_4k, fb_base, fb_size)))
            ==> mt == MemType::Wb,
{
    if lapic_base != 0 && page_in_range(phys_4k, lapic_base, PAGE_SIZE_4K) {
        return MemType::Uc;
    }
    if ioapic_base != 0 && page_in_range(phys_4k, ioapic_base, PAGE_SIZE_4K) {
        return MemType::Uc;
    }
    if dmar0_base != 0 && page_in_range(phys_4k, dmar0_base, PAGE_SIZE_4K) {
        return MemType::Uc;
    }
    if dmar1_base != 0 && page_in_range(phys_4k, dmar1_base, PAGE_SIZE_4K) {
        return MemType::Uc;
    }
    if ecam_base != 0 && page_in_range(phys_4k, ecam_base, ECAM_SIZE_256M) {
        return MemType::Uc;
    }
    if fb_base != 0 && fb_size != 0 && page_in_range(phys_4k, fb_base, fb_size) {
        return MemType::Wc;
    }
    MemType::Wb
}

} // verus!
