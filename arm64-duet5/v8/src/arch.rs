//! Dual privilege multicore EL1 identity mapping. No heap, firmware calls or device I/O here.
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
        a: pc!("__user_a"),
        b: pc!("__user_b"),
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

pub fn secret(asid: usize) -> usize {
    if asid == 1 {
        pc!("__secret_a")
    } else {
        pc!("__secret_b")
    }
}
pub fn canvas(asid: usize) -> usize {
    secret(asid) + 4096
}
pub fn cpu_ptr(i: usize) -> usize {
    pc!("PER_CPU") + i * 4096
}
pub fn slot() -> usize {
    let p: usize;
    unsafe { asm!("mrs {},tpidr_el1",out(reg)p,options(nostack,nomem,preserves_flags)) }
    p.wrapping_sub(cpu_ptr(0)) >> 12
}
#[repr(C, align(128))]
struct Map([u64; 16]);
#[no_mangle]
#[link_section = ".boot_map"]
static mut BOOT_MAP: Map = Map([0; 16]);
pub const STRIDE: usize = 0x15000;
pub fn ttbr() -> u64 {
    let p: u64;
    unsafe { asm!("mrs {},ttbr0_el1",out(reg)p,options(nostack)) }
    p
}
pub fn tag(asid: usize) -> u64 {
    let index = match asid {
        1 => 13,
        2 => 14,
        _ => 0,
    };
    let boot = pc!("BOOT_MAP") as *const u64;
    unsafe { core::ptr::read_volatile(boot.add(index)) }
}
#[no_mangle]
#[inline(never)]
pub fn switch_root(asid: usize) {
    let value = tag(asid);
    unsafe { asm!("dsb ish","msr ttbr0_el1, {}","isb",in(reg)value,options(nostack)) }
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
        || pc!("__guard_a") != l.guard + 0xa4000
        || pc!("__guard_b") != l.guard + 0x12e000
        || pc!("BOOT_MAP") != l.guard - 0x5000
        || cpu_ptr(8) > l.guard - 0x1b000
        || cpu_ptr(0) < l.rw
        || slot() != 0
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
    let root = tables.root(0);
    if root < p || root + 4096 > p + core::mem::size_of::<Tables>() || root & 4095 != 0 {
        return false;
    }
    log.value(b"ro_start", l.ro as u64);
    log.value(b"rw_start", l.rw as u64);
    log.value(b"stack_guard", l.guard as u64);
    log.value(b"image_end", l.end as u64);
    log.push_bytes(b"preflight_wx=1\n");
    let new_sctlr = (original | MCI | WXN) & !USER_CONTROLS;
    let mut data = [0; 16];
    data[..5].copy_from_slice(&[root as u64, MAIR, TCR, pc!("_vectors") as u64, base]);
    for i in 0..8 {
        data[5 + i] = (l.guard + 0x11000 + STRIDE * i) as u64;
    }
    for i in 1..=2 {
        let r = tables.root(i);
        if r < p || r + 4096 > p + core::mem::size_of::<Tables>() || r & 4095 != 0 || r == root {
            return false;
        }
        data[12 + i] = (r as u64) | ((i as u64) << 48);
    }
    if tables.root(1) == tables.root(2) {
        return false;
    }
    log.value(b"ttbr_a", data[13]);
    log.value(b"ttbr_b", data[14]);
    log.value(b"user_a", l.a as u64);
    log.value(b"user_b", l.b as u64);
    log.value(b"canvas_a", canvas(1) as u64);
    log.value(b"canvas_b", canvas(2) as u64);
    log.value(b"per_cpu", cpu_ptr(0) as u64);
    let user_start = pc!("__guard_a");
    unsafe {
        core::ptr::write_volatile(core::ptr::addr_of_mut!(BOOT_MAP), Map(data));
        // The NOLOAD stacks and process pages are cleared before the first user entry.
        core::ptr::write_bytes(user_start as *mut u8, 0, 0x114000);
    }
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
    let cp: u64;
    unsafe { asm!("mrs {},cpacr_el1",out(reg)cp,options(nostack)) }
    log.value(b"cpacr", cp);
    if cp != 0 || tcr & ((1 << 36) | (1 << 22)) != 0 {
        return false;
    }
    let fb = if qemu { 0x44000000 } else { crate::screen::FB };
    let mut all = true;
    for id in 0..3 {
        switch_root(id);
        let mut pass = self::ttbr() == tag(id);
        log.value(b"audit_asid", id as u64);
        macro_rules! check {
            ($key:literal,$va:expr,$attr:expr,$want:expr) => {
                pass &= probe(log, $key, $va, $attr, $want)
            };
        }
        check!(b"at_ktext", l.base, 255, 1);
        check!(b"at_kro", l.ro, 255, 1);
        check!(b"at_krw", l.rw, 255, 3);
        check!(b"at_tables", root, 255, 1);
        check!(b"at_root_a", tables.root(1), 255, 1);
        check!(b"at_root_b", tables.root(2), 255, 1);
        check!(b"at_handoff", pc!("BOOT_MAP"), 255, 1);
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
        check!(b"at_mmio", if qemu { 0x09000000 } else { 0x0ae05000 }, 0, 3);
        check!(b"at_coreboot", 0xffec5000, 255, 3);
        for i in 0..8 {
            let g = l.guard + STRIDE * i;
            check!(b"at_kguard", g, 0, 0);
            check!(b"at_kstack", g + 4096, 255, 3);
            check!(b"at_cpu", cpu_ptr(i), 255, 3);
        }
        for owner in 1..=2 {
            let rw = if owner == id { 15 } else { 3 };
            check!(
                b"at_utext",
                if owner == 1 { l.a } else { l.b },
                255,
                if owner == id { 5 } else { 1 }
            );
            check!(b"at_uguard", secret(owner) - 0x9000, 0, 0);
            check!(b"at_ustack", secret(owner) - 1, 255, rw);
            check!(b"at_secret", secret(owner), 255, rw);
            check!(b"at_canvas", canvas(owner), 255, rw);
            check!(b"at_canvas_end", canvas(owner) + 0x7ffff, 255, rw);
        }
        let mut label = *b"at_a0_ok";
        label[4] += id as u8;
        log.value(&label, pass as u64);
        all &= pass;
    }
    switch_root(0);
    log.value(b"at_audit", all as u64);
    all
}
pub fn secondary_ok(i: usize) -> bool {
    if !(1..8).contains(&i) || slot() != i || ttbr() != tag(0) {
        return false;
    }
    let l = layout(false);
    let g = l.guard + i * STRIDE;
    let (m, t, v, sp, cp, ck): (u64, u64, usize, usize, u64, u64);
    unsafe {
        asm!("mrs {0},mair_el1","mrs {1},tcr_el1","mrs {2},vbar_el1","mov {3},sp","mrs {4},cpacr_el1","mrs {5},cntkctl_el1",out(reg)m,out(reg)t,out(reg)v,out(reg)sp,out(reg)cp,out(reg)ck,options(nostack))
    }
    m == MAIR
        && t == TCR
        && v == pc!("_vectors")
        && (g + 4096..=g + 0x11000).contains(&sp)
        && cp | ck == 0
        && read_sctlr_el1() & (MCI | WXN | USER_CONTROLS) == MCI | WXN
        && walk(g, false, false) & 1 == 1
        && walk(g, true, false) & 1 == 1
        && walk(g + 4096, true, false) & 1 == 0
        && walk(l.base, true, false) & 1 == 1
        && walk(l.a, false, true) & 1 == 1
        && walk(l.b, false, true) & 1 == 1
        && walk(ttbr() as usize, true, false) & 1 == 1
}
pub fn clean_range(start: usize, len: usize) {
    let stride = line_size();
    let mut a = start;
    while a < start + len {
        unsafe { asm!("dc civac, {}",in(reg)a,options(nostack)) }
        a += stride;
    }
    unsafe { asm!("dsb sy", options(nostack)) }
}
fn line_size() -> usize {
    let ctr: usize;
    unsafe { asm!("mrs {},ctr_el0",out(reg)ctr,options(nostack)) }
    4 << ((ctr >> 16) & 15)
}
fn ranges(clean: bool) {
    let l = layout(false);
    let step = line_size();
    let mut a = l.rw;
    for i in 0..11 {
        let limit = match i {
            8 => pc!("__guard_a"),
            9 => pc!("__guard_b"),
            10 => l.end,
            _ => l.guard + i * STRIDE,
        };
        while a < limit {
            unsafe {
                if clean {
                    asm!("dc civac, {}",in(reg)a,options(nostack))
                } else {
                    asm!("dc cvac, {}",in(reg)a,options(nostack))
                }
            }
            a += step
        }
        a = limit + 4096;
    }
    unsafe { asm!("dsb sy", "isb", options(nostack)) }
}
pub fn publish() {
    ranges(false)
}
// Repeat the active kernel stack clean after the last Rust call. No stores
// or spills between that final pass and switching off translation.
#[inline(never)]
pub fn disable() -> u64 {
    let old = read_sctlr_el1();
    if old & 1 != 0 {
        switch_root(0);
        ranges(true);
        let bottom = pc!("__stack_bottom");
        let top = pc!("__stack_top");
        unsafe {
            asm!(
            "dsb sy","mov x9,{bottom}",
            "2: dc civac,x9","add x9,x9,{step}","cmp x9,{top}","b.lo 2b",
            "dsb sy","isb","msr sctlr_el1,{off}","isb",
            "tlbi vmalle1","dsb sy","isb","ic iallu","dsb sy","isb","msr ttbr0_el1,xzr","isb",
            bottom=in(reg)bottom,top=in(reg)top,
            step=in(reg)line_size(),off=in(reg)(old&!(MCI|WXN)),out("x9") _,options(nostack))
        }
    }
    read_sctlr_el1()
}
