//! Single-core EL1 identity mapping. No heap, firmware calls or device I/O here.
use crate::{
    bench,
    mmu::{Layout, Tables, MAIR},
    read_sctlr_el1, LogBuf,
};
use core::arch::asm;

static mut TABLES: Tables = Tables::new();
pub const MCI: u64 = 1 | 4 | (1 << 12);
const WXN: u64 = 1 << 19;
// 32-bit VA space, 32-bit output, 4 KiB TG0, inner-shareable WB-WA table walks.
// Disable TTBR1 walks, give its unused fields legal encodings (4 KiB TG1).
const TCR: u64 = 32 | (1 << 8) | (1 << 10) | (3 << 12) | (32 << 16) | (1 << 23) | (2 << 30);

macro_rules! pc {
    ($name:literal) => {{
        let addr:usize;
        unsafe { asm!(concat!("adrp {0}, ",$name),concat!("add {0}, {0}, :lo12:",$name),
                      out(reg) addr,options(nostack,nomem,preserves_flags)); }
        addr
    }}
}
fn layout(qemu: bool) -> Layout {
    Layout {
        base: pc!("_image_header"),
        ro: pc!("__ro_start"),
        rw: pc!("__rw_start"),
        guard: pc!("__stack_guard"),
        end: pc!("__image_end"),
        qemu,
    }
}

// Force a real EL1 stage-1 walk. PAR.F reports faults. Do not actually
// write text/rodata or touch the unmapped stack page.
fn walk(va: usize, write: bool) -> u64 {
    let out: u64;
    unsafe {
        if write {
            asm!("at s1e1w, {0}", in(reg) va, options(nostack));
        } else {
            asm!("at s1e1r, {0}", in(reg) va, options(nostack));
        }
        asm!("isb","mrs {0}, par_el1",out(reg) out,options(nostack));
    }
    out
}
fn walk_ok(addr: usize, attr: u64, writable: bool) -> bool {
    let r = walk(addr, false);
    let w = walk(addr, true);
    let matches = |x: u64| {
        x & 1 == 0 && x & 0x0000_ffff_ffff_f000 == (addr as u64 & !4095) && x >> 56 == attr
    };
    matches(r) && if writable { matches(w) } else { w & 1 != 0 }
}

pub fn disjoint_fdt(qemu: bool, pa: u64, bytes: u32) -> bool {
    crate::mmu::reserved_clear(layout(qemu), pa as usize, bytes as usize)
}

pub fn enable(log: &mut LogBuf, base: u64, qemu: bool) -> bool {
    let l = layout(qemu);
    let mut sp: usize;
    let original = read_sctlr_el1();
    unsafe {
        asm!("mov {0}, sp",out(reg) sp,options(nomem,nostack,preserves_flags));
    }
    if original & MCI != 0
        || l.base as u64 != base
        || pc!("__stack_bottom") != l.guard + 4096
        || sp < l.guard + 4096
        || sp > l.end
        || pc!("__stack_top") != l.end
    {
        return false;
    }
    // BSS has been cleared, interrupts are masked, no secondary CPUs started.
    let tables = unsafe { &mut *core::ptr::addr_of_mut!(TABLES) };
    let p = tables as *mut Tables as usize;
    if p < l.rw
        || p + core::mem::size_of::<Tables>() > l.guard
        || !tables.build(l)
        || !tables.audit(l)
    {
        return false;
    }
    let root = tables.root();
    if root < p || root + 4096 > p + core::mem::size_of::<Tables>() || root & 4095 != 0 {
        return false;
    }
    log.value(b"ro_start", l.ro as u64);
    log.value(b"rw_start", l.rw as u64);
    log.value(b"stack_guard", l.guard as u64);
    log.value(b"image_end", l.end as u64);
    log.push_bytes(b"preflight_wx=1\n");
    let new_sctlr = original | MCI | WXN;
    // Entry requires the loader to have cleaned the Image to PoC. Prior local
    // writes were uncached. Drop any stale lines for exclusively owned pages.
    // No intervening stack access before the context switch completes.
    unsafe {
        asm!(
            "dsb sy",
            "mrs x9, ctr_el0","ubfx x9, x9, #16, #4","mov x10, #4","lsl x9, x10, x9",
            "mov x10, {begin}",
            "2: dc ivac, x10","add x10, x10, x9","cmp x10, {end}","b.lo 2b",
            "dsb sy","ic iallu","dsb sy","isb",
            "msr mair_el1, {mair}","msr tcr_el1, {tcr}",
            "msr ttbr1_el1, xzr","msr ttbr0_el1, {ttbr}",
            "isb","dsb sy","tlbi vmalle1","dsb sy","isb",
            "msr sctlr_el1, {sctlr}","isb",
            begin=in(reg) l.base,end=in(reg) l.end,mair=in(reg) MAIR,tcr=in(reg) TCR,
            ttbr=in(reg) root,sctlr=in(reg) new_sctlr,out("x9") _,out("x10") _,options(nostack));
    }
    let (mair, tcr, ttbr): (u64, u64, u64);
    unsafe {
        asm!("mrs {0}, mair_el1","mrs {1}, tcr_el1","mrs {2}, ttbr0_el1",
        out(reg) mair,out(reg) tcr,out(reg) ttbr,options(nostack));
    }
    let actual = read_sctlr_el1();
    log.value(b"sctlr_on", actual);
    log.value(b"mair", mair);
    log.value(b"tcr", tcr);
    log.value(b"ttbr0", ttbr);
    if actual & (MCI | WXN) != MCI | WXN
        || mair != MAIR
        || tcr != TCR
        || ttbr != root as u64
        || !tables.audit(l)
    {
        return false;
    }
    log.push_bytes(b"wx_audit=1\n");
    let fb = if qemu { bench::MOCK } else { bench::FB };
    // AT doesn't issue a bus transaction to an absent peripheral on virt.
    let pass = walk_ok(l.base, 0xff, false)
        && walk_ok(l.ro, 0xff, false)
        && walk_ok(l.rw, 0xff, true)
        && walk_ok(root, 0xff, true)
        && walk(l.guard, false) & 1 == 1
        && walk(l.guard, true) & 1 == 1
        && walk_ok(l.guard + 4096, 0xff, true)
        && walk_ok(l.end - 1, 0xff, true)
        && walk_ok(fb, 0x44, true)
        && walk_ok(fb + bench::BYTES - 1, 0x44, true)
        && walk_ok(0xffec7000, 0x44, true)
        && walk_ok(0xfffc6fff, 0x44, true)
        && walk_ok(if qemu { 0x48000000 } else { 0xf0000000 }, 0xff, true)
        && walk_ok(0xffec5000, 0xff, true)
        && walk_ok(if qemu { 0x09000000 } else { 0x0ae05000 }, 0x00, true);
    log.value(b"at_audit", pass as u64);
    pass
}

// The only cacheable writes with M=1 are within the image's RW range and
// stacks. Clean and invalidate all of these to PoC by VA, skipping the
// guard. Device/NC stores drain with DSB SY. No stack store is possible
// between the clean and clearing M/C/I, even on a compiler spill.
#[inline(never)]
pub fn disable() -> u64 {
    let old = read_sctlr_el1();
    if old & 1 != 0 {
        let l = layout(false);
        unsafe {
            asm!(
                "dsb sy",
                "mrs x9, ctr_el0","ubfx x9, x9, #16, #4","mov x10, #4","lsl x9, x10, x9",
                "mov x10, {rw}",
                "2: dc civac, x10","add x10, x10, x9","cmp x10, {guard}","b.lo 2b",
                "add x10, {guard}, #4096",
                "3: dc civac, x10","add x10, x10, x9","cmp x10, {end}","b.lo 3b",
                "dsb sy","isb","msr sctlr_el1, {off}","isb",
                "tlbi vmalle1","dsb sy","isb","ic iallu","dsb sy","isb",
                "msr ttbr0_el1, xzr","isb",
                rw=in(reg) l.rw,guard=in(reg) l.guard,end=in(reg) l.end,
                off=in(reg) (old & !(MCI|WXN)),out("x9") _,out("x10") _,options(nostack)
            );
        }
    }
    read_sctlr_el1()
}
