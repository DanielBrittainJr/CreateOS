//! Dual privilege single-core EL1 identity mapping. No heap, firmware calls or device I/O here.
use crate::{
    mmu::{Layout, Tables, MAIR},
    read_sctlr_el1, LogBuf,
};
use core::arch::asm;

#[link_section = ".boot_tables"]
static mut TABLES: Tables = Tables::new();
pub const MCI: u64 = 1 | 4 | (1 << 12);
const USER_CONTROLS: u64 = (1 << 9) | (1 << 15) | (1 << 26);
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
        user: pc!("__user_start"),
        ug: pc!("__user_guard"),
        guard: pc!("__stack_guard"),
        end: pc!("__image_end"),
        qemu,
    }
}

// Force a real EL1 stage-1 walk. PAR.F reports faults. Do not actually
// write text/rodata or touch the unmapped stack page.
fn walk(va: usize, write: bool, user: bool) -> u64 {
    let out: u64;
    unsafe {
        if user && write {
            asm!("at s1e0w, {0}", in(reg) va, options(nostack));
        } else if user {
            asm!("at s1e0r, {0}", in(reg) va, options(nostack));
        } else if write {
            asm!("at s1e1w, {0}", in(reg) va, options(nostack));
        } else {
            asm!("at s1e1r, {0}", in(reg) va, options(nostack));
        }
        asm!("isb","mrs {0}, par_el1",out(reg) out,options(nostack));
    }
    out
}
// Record successful R/W translations as bits 0,1 (EL1), 2,3 (EL0).
// PAR attributes and page address must both match, even for read-only pages.
fn probe(log: &mut LogBuf, label: &[u8], va: usize, attr: u64, want: u64) -> bool {
    let mut mask = 0;
    for i in 0..4 {
        let par = walk(va, i & 1 != 0, i & 2 != 0);
        if par & 1 == 0 {
            if par & 0x0000_ffff_ffff_f000 != (va as u64 & !4095) || par >> 56 != attr {
                log.value(b"bad_par", par);
                return false;
            }
            mask |= 1 << i;
        }
    }
    log.value(label, mask);
    mask == want
}

pub fn user_area() -> (usize, usize, usize) {
    (
        pc!("__user_bottom"),
        pc!("__user_canvas"),
        pc!("__image_end"),
    )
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
        || sp > pc!("__stack_top")
        || pc!("__stack_top") != l.ug
        || pc!("__user_top") != l.ug + 0x11000
        || pc!("__user_canvas") + 0x100000 != l.end
        || l.end - l.base > 0x200000
    {
        return false;
    }
    // BSS has been cleared, interrupts are masked, no secondary CPUs started.
    let tables = unsafe { &mut *core::ptr::addr_of_mut!(TABLES) };
    let p = tables as *mut Tables as usize;
    if p != l.guard - 0x1b000
        || p < l.rw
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
    let new_sctlr = (original | MCI | WXN) & !USER_CONTROLS;
    log.value(b"user_text", l.user as u64);
    log.value(b"user_guard", l.ug as u64);
    log.value(b"user_canvas", pc!("__user_canvas") as u64);
    unsafe {
        asm!(
            "msr cpacr_el1, xzr",
            "msr cntkctl_el1, xzr",
            "isb",
            options(nostack)
        );
    }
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
    let ctl: u64;
    unsafe {
        asm!("mrs {0},cntkctl_el1",out(reg)ctl,options(nostack));
    }
    log.value(b"cntkctl", ctl);
    if actual & USER_CONTROLS != 0 || ctl != 0 {
        return false;
    }
    let fb = if qemu { 0x44000000 } else { crate::screen::FB };
    let mut pass = true;
    macro_rules! check {
        ($label:literal,$va:expr,$attr:expr,$mask:expr) => {
            pass &= probe(log, $label, $va, $attr, $mask)
        };
    }
    check!(b"at_ktext", l.base, 255, 1);
    check!(b"at_kro", l.ro, 255, 1);
    check!(b"at_krw", l.rw, 255, 3);
    check!(b"at_tables", root, 255, 1);
    check!(b"at_kguard", l.guard, 0, 0);
    check!(b"at_kstack", l.ug - 1, 255, 3);
    check!(b"at_utext", l.user, 255, 5);
    check!(b"at_uguard", l.ug, 0, 0);
    check!(b"at_ustack", l.ug + 4096, 255, 15);
    check!(b"at_canvas", l.ug + 0x11000, 255, 15);
    check!(b"at_canvas_end", l.end - 1, 255, 15);
    check!(b"at_fb", fb, 0x44, 3);
    check!(b"at_fb_end", fb + 1920 * 1080 * 4 - 1, 0x44, 3);
    check!(b"at_oled", 0xfd617000, 0x44, 3);
    check!(b"at_ramoops", 0xffec7000, 0x44, 3);
    check!(b"at_pmsg", 0xfffc6fff, 0x44, 3);
    check!(
        b"at_fdt",
        if qemu { 0x48000000 } else { 0xf0000000 },
        255,
        3
    );
    check!(b"at_coreboot", 0xffec5000, 255, 3);
    check!(b"at_mmio", if qemu { 0x09000000 } else { 0x0ae05000 }, 0, 3);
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
                "4: dc civac, x10","add x10, x10, x9","cmp x10, {ug}","b.lo 4b",
                "add x10, {ug}, #4096",
                "3: dc civac, x10","add x10, x10, x9","cmp x10, {end}","b.lo 3b",
                "dsb sy","isb","msr sctlr_el1, {off}","isb",
                "tlbi vmalle1","dsb sy","isb","ic iallu","dsb sy","isb",
                "msr ttbr0_el1, xzr","isb",
                rw=in(reg) l.rw,guard=in(reg) l.guard,ug=in(reg) l.ug,end=in(reg) l.end,
                off=in(reg) (old & !(MCI|WXN)),out("x9") _,out("x10") _,out("x11") _,out("x12") _,options(nostack)
            );
        }
    }
    read_sctlr_el1()
}
