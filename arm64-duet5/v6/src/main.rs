#![no_std]
#![no_main]

use core::arch::{asm, global_asm};
use core::panic::PanicInfo;
use core::ptr::{read_volatile, write_volatile};

// ARM64 Linux Image header + position-independent EL2->EL1 startup + VBAR_EL1 vectors.
global_asm!(
    r#"
.section .text.boot.header, "ax"
.global _image_header
_image_header:
    b _start
    .word 0
    .quad 0
    .quad __image_size
    .quad 0x0A
    .quad 0
    .quad 0
    .quad 0
    .ascii "ARM\x64"
    .word 0

.section .text.boot, "ax"
.global _start
_start:
    // Save FDT physical address from Depthcharge / QEMU (x0)
    mov x19, x0

    // Mask all interrupts (D, A, I, F)
    msr daifset, #0xf

    // Capture entry exception level (1, 2, or 3)
    mrs x20, CurrentEL
    lsr x20, x20, #2
    and x20, x20, #3

    // Zero .bss (8-byte aligned by linker.ld)
    adrp x1, __bss_start
    add  x1, x1, :lo12:__bss_start
    adrp x2, __bss_end
    add  x2, x2, :lo12:__bss_end
1:
    cmp x1, x2
    b.hs 2f
    str xzr, [x1], #8
    b 1b
2:

    // Compute 16-byte aligned stack top PC-relatively
    adrp x2, __stack_top
    add  x2, x2, :lo12:__stack_top

    // If entered at EL2, configure clean AArch64 EL1 handoff and eret to _el1_entry
    // x22=1 on direct EL1 entry. At EL2 require readback before EL1 can use ICC_*.
    mov x22, #1
    cmp x20, #2
    b.ne _already_el1

    mov x22, #0
    mrs x21, sctlr_el2

    // HCR_EL2.RW = 1 (AArch64 at EL1, all traps off)
    mov x3, #(1 << 31)
    msr hcr_el2, x3

    isb
    // ICC_SRE_EL2.SRE | Enable. #9 is not an A64 bitmask immediate.
    mrs x3, id_aa64pfr0_el1
    ubfx x3, x3, #24, #4
    cbz x3, 3f
    mrs x3, S3_4_C12_C9_5
    orr x3, x3, #1
    orr x3, x3, #8
    msr S3_4_C12_C9_5, x3
    isb
    mrs x3, S3_4_C12_C9_5
    tbz x3, #0, 3f
    tbz x3, #3, 3f
    msr S3_4_C12_C11_0, xzr
    isb
    mrs x3, S3_4_C12_C11_0
    tbnz x3, #0, 3f
    mov x22, #1
3:
    // Allow EL1 access to physical counter/timer
    mov x3, #3
    msr cnthctl_el2, x3
    msr cntvoff_el2, xzr

    // Disable FP/SIMD traps to EL2
    msr cptr_el2, xzr

    // Clean SCTLR_EL1 (RES1 bits, MMU off, caches off, little-endian)
    movz x3, #0x0800
    movk x3, #0x30d0, lsl #16
    msr sctlr_el1, x3

    // Set EL1 stack pointer
    msr sp_el1, x2

    // SPSR_EL2 = EL1h (0b0101) with D,A,I,F masked (0x3c5)
    mov x3, #0x3c5
    msr spsr_el2, x3

    // Return address = _el1_entry
    adr x3, _el1_entry
    msr elr_el2, x3
    isb
    eret

_already_el1:
    mov x21, #0
    mov sp, x2

_el1_entry:
    msr tpidr_el1, xzr
    isb
    // Install VBAR_EL1 vector table
    adrp x3, _vectors
    add  x3, x3, :lo12:_vectors
    msr vbar_el1, x3
    isb

    // Compute actual physical load base of _image_header
    adrp x3, _image_header
    add  x3, x3, :lo12:_image_header

    mov x0, x19   // fdt_pa
    mov x1, x20   // entry_el
    mov x2, x21   // sctlr_el2
    // x3 = load_base
    mov x4, x22   // GIC system-register handoff
    bl rust_main

_hang:
    wfe
    b _hang

.balign 2048
.global _vectors
_vectors:
    // Current EL with SP0
    b _vec_common
    .balign 128
    b _vec_common
    .balign 128
    b _vec_common
    .balign 128
    b _vec_common
    // Current EL with SPx
    .balign 128
    b _vec_common
    .balign 128
    .global _irq_slot
_irq_slot:
    b _vec_irq
    .balign 128
    b _vec_common
    .balign 128
    b _vec_common
    // Lower EL AArch64
    .balign 128
    b _vec_common
    .balign 128
    b _vec_common
    .balign 128
    b _vec_common
    .balign 128
    b _vec_common
    // Lower EL AArch32
    .balign 128
    b _vec_common
    .balign 128
    b _vec_common
    .balign 128
    b _vec_common
    .balign 128
    b _vec_common

_vec_common:
    adrp x9, __fault_top
    add x9, x9, :lo12:__fault_top
    mrs x0,tpidr_el1
    and x0, x0, #7
    mov x10, #0x15
    mul x10, x0, x10
    add x9,x9,x10,lsl #12
    mov sp,x9
    cbnz x0,secondary_fault
    mrs x0, esr_el1
    mrs x1, elr_el1
    mrs x2, far_el1
    bl rust_fault_handler
    b _hang
"#
);

// Hardware constants (verified against QEMU virt + Duet 5 Homestar live probe & upstream sources)
const QEMU_PL011_BASE: usize = 0x0900_0000;

const HOMESTAR_COREBOOT_TABLE_FALLBACK: u64 = 0xFFEC_5000;
const HOMESTAR_RAMOOPS_CONSOLE: usize = 0xFFF4_7000; // 0xFFEC7000 + 0x80000 (verified Linux 6.6 ram.c)
const HOMESTAR_RAMOOPS_PMSG: usize = 0xFFF8_7000; // 0xFFEC7000 + 0xC0000 (double insurance!)
const PERSISTENT_RAM_SIG: u32 = 0x4347_4244; // "DBGC"

mod anim;
mod arch;
mod board;
mod dispatch;
mod irq;
mod mmu;
mod screen;
mod smp;
use screen::Io;
static SMP_STARTED: AtomicBool = AtomicBool::new(false);
use core::sync::atomic::{AtomicBool, AtomicU32, Ordering};

const _: () = assert!(
    screen::FB == anim::FB
        && screen::STRIDE * screen::HEIGHT == anim::BYTES
        && screen::WIDTH * 4 == screen::STRIDE
);
static PANEL_ACTIVE: AtomicBool = AtomicBool::new(false);
static OLD_COUNT: AtomicU32 = AtomicU32::new(0);
static FAULTING: AtomicBool = AtomicBool::new(false);

fn stage(log: &mut LogBuf, qemu: bool, msg: &[u8]) {
    log.push_bytes(msg);
    if !qemu {
        write_ramoops_console(log.as_slice());
    }
}
fn start(log: &mut LogBuf, base: u64, g: board::Gic) -> bool {
    let init = read_sctlr_el1();
    log.value(b"sctlr_before", init);
    if init & arch::MCI != 0 {
        return false;
    }
    stage(log, g.qemu, b"stage=enable_mmu\n");
    if !arch::enable(log, base, g.qemu) {
        return false;
    }
    stage(log, g.qemu, b"stage=irq_proof\n");
    let passed = irq::prove(g, read_cntfrq_el0(), log);
    if !passed {
        stage(log, g.qemu, b"stage=irq_failed\n");
        return false;
    }
    log.value(b"cpu0_mmu_ok", 1);
    log.value(b"cpu0_midr_el1", read_midr_el1());
    log.value(b"cpu0_mpidr_el1", read_mpidr_el1());
    stage(log, g.qemu, b"stage=irq_verified\n");
    // WFI is reachable only here, after this boot's delivered timer proof.
    let ok = irq::sleep_proof(read_cntfrq_el0(), log);
    stage(log, g.qemu, b"stage=wfi_returned\n");
    ok
}
fn finish(log: &mut LogBuf) -> bool {
    log.value(b"sctlr_before_teardown", read_sctlr_el1());
    let clean = irq::shutdown();
    log.value(b"irq_shutdown_ok", clean as u64);
    let daif: u64;
    unsafe {
        asm!("mrs {0}, daif",out(reg) daif,options(nostack));
    }
    log.value(b"irqs_masked", (daif >> 7) & 1);
    log.value(b"irq_final_count", irq::count());
    irq::final_stats(log);
    let off = arch::disable();
    log.value(b"sctlr_off", off);
    clean && off & arch::MCI == 0 && (daif & 128) != 0
}

// QEMU virt has no MDP. Exercise the exact dirty-write loop against NC
// scratch memory at 60 Hz using local deadlines while timer IRQs are live.
fn run_virtual(log: &mut LogBuf, base: u64, g: board::Gic, t: board::Topology) -> bool {
    if !start(log, base, g) {
        return false;
    }
    let hz = read_cntfrq_el0();
    SMP_STARTED.store(true, Ordering::Release);
    let mask = smp::start(g, t, hz, log);
    let mut team = dispatch::Team::new(anim::MOCK, mask, hz);
    let ran = mask == (1 << t.n) - 1 && team.benchmark(log) && virt_demo(log, &mut team);
    let lanes = team.report(log);
    let off = smp::stop(log);
    SMP_STARTED.store(false, Ordering::Release);
    ran && lanes && off
}
fn virt_demo(log: &mut LogBuf, team: &mut dispatch::Team) -> bool {
    let hz = read_cntfrq_el0();
    if hz == 0 || !unsafe { anim::paint(anim::MOCK, team.mask) } {
        return false;
    }
    let t0 = read_cntpct_el0();
    let initial = irq::count();
    for n in 1..=360u32 {
        let deadline = hz * n as u64 / 60;
        while read_cntpct_el0().wrapping_sub(t0) < deadline {
            unsafe {
                asm!("yield", options(nomem, nostack, preserves_flags));
            }
        }
        if !team.frame(n) {
            return false;
        }
    }
    let count = irq::count().wrapping_sub(initial);
    log.value(b"virt_render_steps", 360);
    log.value(b"virt_render_irqs", count);
    log.value(b"virt_render_ticks", read_cntpct_el0().wrapping_sub(t0));
    log.value(b"sctlr_after_anim", read_sctlr_el1());
    count >= 20 && read_sctlr_el1() & arch::MCI == arch::MCI
}
impl LogBuf {
    fn value(&mut self, label: &[u8], v: u64) {
        self.push_bytes(label);
        self.push_byte(b'=');
        self.push_hex64(v);
        self.push_byte(b'\n');
    }
}
struct Physical<'a> {
    log: &'a mut LogBuf,
    base: u64,
    g: board::Gic,
    irq_ready: bool,
    topo: board::Topology,
    team: Option<dispatch::Team>,
    off: bool,
}
impl screen::Io for Physical<'_> {
    fn read(&mut self, addr: usize) -> u32 {
        unsafe { read_volatile(addr as *const u32) }
    }
    fn write(&mut self, addr: usize, v: u32) {
        unsafe {
            write_volatile(addr as *mut u32, v);
        }
        dsb_sy();
    }
    fn wait_ms(&mut self, ms: u64) {
        delay_ticks(19200 * ms)
    }
    fn mark(&mut self, label: &[u8], v: u32) {
        self.log.value(label, v as u64)
    }
    fn checkpoint(&mut self) {
        self.log.value(b"ticks", read_cntpct_el0());
        write_ramoops_console(self.log.as_slice())
    }
    fn stamp(&mut self) -> u64 {
        let t;
        unsafe {
            asm!("dsb sy","isb","mrs {0}, cntpct_el0","isb",out(reg)t,options(nostack));
        }
        t
    }
    fn metric(&mut self, label: &[u8], value: u64) {
        self.log.value(label, value)
    }
    fn paint(&mut self) -> bool {
        self.irq_ready = start(self.log, self.base, self.g);
        if !self.irq_ready {
            return false;
        }
        let hz = read_cntfrq_el0();
        self.log.push_bytes(b"stage=smp_start\n");
        self.checkpoint();
        SMP_STARTED.store(true, Ordering::Release);
        let mask = smp::start(self.g, self.topo, hz, self.log);
        self.log.value(b"render_mask", mask as u64);
        self.log
            .value(b"smp_degraded", (mask != (1 << self.topo.n) - 1) as u64);
        self.checkpoint();
        let mut team = dispatch::Team::new(anim::FB, mask, hz);
        let valid = team.benchmark(self.log);
        self.team = Some(team);
        valid && unsafe { anim::paint(anim::FB, mask) }
    }
    fn draw(&mut self, n: u32) -> bool {
        self.team.as_mut().is_some_and(|t| t.frame(n))
    }
    fn retire(&mut self) {
        if let Some(t) = self.team.take() {
            let lanes = t.report(self.log);
            self.off = smp::stop(self.log) && lanes;
            SMP_STARTED.store(false, Ordering::Release);
            self.checkpoint();
        }
    }
    fn interrupts(&mut self) -> u64 {
        irq::count()
    }
    fn irq_lost(&mut self) {
        irq::heartbeat_timeout(self.log);
    }
    fn relax(&mut self) {
        unsafe {
            asm!("yield", options(nomem, nostack, preserves_flags));
        }
    }
    fn arm_cleanup(&mut self, c: u32) {
        OLD_COUNT.store(c, Ordering::Relaxed);
        PANEL_ACTIVE.store(true, Ordering::Release);
    }
    fn disarm_cleanup(&mut self) {
        PANEL_ACTIVE.store(false, Ordering::Release)
    }
}

// Emergency cleanup only after the guarded display setup began. A nested
// fault must not recursively try the same device or reuse the fault stack.
fn emergency_panel_off() {
    if PANEL_ACTIVE.load(Ordering::Acquire) {
        PANEL_ACTIVE.store(false, Ordering::Release);
        fn write(p: usize, v: u32) {
            unsafe { write_volatile(p as *mut u32, v) }
            dsb_sy();
        }
        write(screen::ENABLE + 4, 0);
        delay_ticks(25 * 19200);
        write(screen::TIMING, 0);
        delay_ticks(25 * 19200);
        write(screen::DSI, 0);
        write(screen::COUNT_EN, OLD_COUNT.load(Ordering::Relaxed));
        delay_ticks(130 * 19200);
        write(screen::SUPPLY + 4, 0);
        delay_ticks(550 * 19200);
    }
}

const PSCI_SYSTEM_OFF: u64 = 0x8400_0008;
const PSCI_SYSTEM_RESET: u64 = 0x8400_0009;
const PSCI_SYSTEM_RESET2: u64 = 0x8400_0012;

// Global platform flag so fault handler knows where to report safely
// 0 = unknown, 1 = qemu_virt, 2 = homestar
static mut PLATFORM_KIND: u64 = 0;
static mut QEMU_HVC: bool = false;

struct LogBuf<const N: usize = 12288> {
    buf: [u8; N],
    len: usize,
}

impl<const N: usize> LogBuf<N> {
    const fn new() -> Self {
        Self {
            buf: [0; N],
            len: 0,
        }
    }

    fn push_byte(&mut self, b: u8) {
        if self.len < self.buf.len() {
            self.buf[self.len] = b;
            self.len += 1;
        }
    }

    fn push_bytes(&mut self, s: &[u8]) {
        let mut i = 0;
        while i < s.len() {
            self.push_byte(s[i]);
            i += 1;
        }
    }

    fn push_hex64(&mut self, val: u64) {
        self.push_bytes(b"0x");
        let mut shift = 60i32;
        while shift >= 0 {
            let nib = ((val >> (shift as u32)) & 0xF) as u8;
            let ch = if nib < 10 {
                b'0' + nib
            } else {
                b'a' + (nib - 10)
            };
            self.push_byte(ch);
            shift -= 4;
        }
    }

    fn push_u64(&mut self, mut val: u64) {
        if val == 0 {
            self.push_byte(b'0');
            return;
        }
        let mut tmp = [0u8; 20];
        let mut n = 0usize;
        while val > 0 && n < tmp.len() {
            tmp[n] = b'0' + (val % 10) as u8;
            val /= 10;
            n += 1;
        }
        while n > 0 {
            n -= 1;
            self.push_byte(tmp[n]);
        }
    }

    fn as_slice(&self) -> &[u8] {
        &self.buf[..self.len]
    }
}

#[inline(always)]
unsafe fn read_u8(addr: usize) -> u8 {
    read_volatile(addr as *const u8)
}

#[inline(always)]
unsafe fn read_be32_unaligned(addr: usize) -> u32 {
    let b0 = read_u8(addr) as u32;
    let b1 = read_u8(addr + 1) as u32;
    let b2 = read_u8(addr + 2) as u32;
    let b3 = read_u8(addr + 3) as u32;
    (b0 << 24) | (b1 << 16) | (b2 << 8) | b3
}

#[inline(always)]
unsafe fn read_le32_unaligned(addr: usize) -> u32 {
    let b0 = read_u8(addr) as u32;
    let b1 = read_u8(addr + 1) as u32;
    let b2 = read_u8(addr + 2) as u32;
    let b3 = read_u8(addr + 3) as u32;
    b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)
}

#[inline(always)]
unsafe fn read_le64_unaligned(addr: usize) -> u64 {
    let lo = read_le32_unaligned(addr) as u64;
    let hi = read_le32_unaligned(addr + 4) as u64;
    lo | (hi << 32)
}

#[inline(always)]
fn dsb_sy() {
    unsafe {
        asm!("dsb sy", options(nostack, preserves_flags));
    }
}

#[inline(always)]
fn read_current_el() -> u64 {
    let val: u64;
    unsafe {
        asm!("mrs {}, CurrentEL", out(reg) val, options(nomem, nostack, preserves_flags));
    }
    (val >> 2) & 3
}

#[inline(always)]
fn read_sctlr_el1() -> u64 {
    let val: u64;
    unsafe {
        asm!("mrs {}, sctlr_el1", out(reg) val, options(nomem, nostack, preserves_flags));
    }
    val
}

#[inline(always)]
fn read_midr_el1() -> u64 {
    let val: u64;
    unsafe {
        asm!("mrs {}, midr_el1", out(reg) val, options(nomem, nostack, preserves_flags));
    }
    val
}

#[inline(always)]
fn read_mpidr_el1() -> u64 {
    let val: u64;
    unsafe {
        asm!("mrs {}, mpidr_el1", out(reg) val, options(nomem, nostack, preserves_flags));
    }
    val
}

#[inline(always)]
fn read_cntfrq_el0() -> u64 {
    let val: u64;
    unsafe {
        asm!("mrs {}, cntfrq_el0", out(reg) val, options(nomem, nostack, preserves_flags));
    }
    val
}

#[inline(always)]
fn read_cntpct_el0() -> u64 {
    let val: u64;
    unsafe {
        asm!("isb; mrs {}, cntpct_el0", out(reg) val, options(nomem, nostack, preserves_flags));
    }
    val
}

fn delay_ticks(ticks: u64) {
    let start = read_cntpct_el0();
    while read_cntpct_el0().wrapping_sub(start) < ticks {
        unsafe {
            asm!("yield", options(nomem, nostack, preserves_flags));
        }
    }
}

fn pl011_write_bytes(data: &[u8]) {
    let mut i = 0;
    while i < data.len() {
        unsafe {
            // Wait while TXFF (bit 5 of UARTFR at +0x18) is set
            while (read_volatile((QEMU_PL011_BASE + 0x18) as *const u32) & (1 << 5)) != 0 {}
            write_volatile(QEMU_PL011_BASE as *mut u32, data[i] as u32);
        }
        i += 1;
    }
}

fn write_prz(base: usize, max_zone_bytes: usize, data: &[u8]) {
    let max_bytes = max_zone_bytes - 16;
    let n = if data.len() > max_bytes {
        max_bytes
    } else {
        data.len()
    };
    unsafe {
        let dst = base + 12;
        let mut i = 0;
        while i < n {
            write_volatile((dst + i) as *mut u8, data[i]);
            i += 1;
        }
        dsb_sy();
        write_volatile((base + 4) as *mut u32, n as u32);
        write_volatile((base + 8) as *mut u32, n as u32);
        dsb_sy();
        write_volatile(base as *mut u32, PERSISTENT_RAM_SIG);
        dsb_sy();
    }
}

fn write_ramoops_console(data: &[u8]) {
    write_prz(HOMESTAR_RAMOOPS_CONSOLE, 0x40000, data);
    write_prz(HOMESTAR_RAMOOPS_PMSG, 0x20000, data);
}

fn psci_hvc(func_id: u64) -> ! {
    unsafe {
        asm!(
            "mov x0, {0}",
            "mov x1, #0",
            "mov x2, #0",
            "mov x3, #0",
            "hvc #0",
            in(reg) func_id,
            options(noreturn)
        );
    }
}

fn psci_smc(func_id: u64) -> ! {
    unsafe {
        asm!(
            "mov x0, {0}",
            "mov x1, #0",
            "mov x2, #0",
            "mov x3, #0",
            "smc #0",
            in(reg) func_id,
            options(noreturn)
        );
    }
}

fn psci_warm_then_cold_reset() -> ! {
    if read_sctlr_el1() & 1 != 0 {
        arch::disable();
    }
    dsb_sy();
    // Try PSCI 1.1 SYSTEM_RESET2 (architectural warm reset = 0) first to preserve ramoops,
    // then fall back to PSCI 0.2 SYSTEM_RESET if SYSTEM_RESET2 returns an error.
    unsafe {
        asm!(
            "mov x0, {0}",
            "mov x1, #0",
            "mov x2, #0",
            "mov x3, #0",
            "smc #0",
            in(reg) PSCI_SYSTEM_RESET2,
            out("x0") _,
            out("x1") _,
            out("x2") _,
            out("x3") _,
            options(nostack)
        );
    }
    psci_smc(PSCI_SYSTEM_RESET);
}

// Byte-safe substring search inside an FDT region (avoids any alignment fault when MMU is off)
unsafe fn mem_contains(base: usize, len: usize, needle: &[u8]) -> bool {
    if needle.is_empty() || len < needle.len() {
        return false;
    }
    let end = len - needle.len();
    let mut i = 0usize;
    while i <= end {
        let mut matched = true;
        let mut j = 0usize;
        while j < needle.len() {
            if read_u8(base + i + j) != needle[j] {
                matched = false;
                break;
            }
            j += 1;
        }
        if matched {
            return true;
        }
        i += 1;
    }
    false
}

struct FdtSummary {
    valid: bool,
    magic: u32,
    totalsize: u32,
    platform: u64, // 0=unknown, 1=qemu_virt, 2=homestar
}

fn inspect_fdt(fdt_pa: u64) -> FdtSummary {
    if fdt_pa == 0 || fdt_pa < 0x1000 {
        return FdtSummary {
            valid: false,
            magic: 0,
            totalsize: 0,
            platform: 0,
        };
    }
    unsafe {
        let base = fdt_pa as usize;
        let magic = read_be32_unaligned(base);
        let totalsize = read_be32_unaligned(base + 4);
        if magic != 0xd00d_feed || totalsize < 40 || totalsize > 4 * 1024 * 1024 {
            return FdtSummary {
                valid: false,
                magic,
                totalsize,
                platform: 0,
            };
        }
        let scan_len = totalsize as usize;
        let is_homestar = mem_contains(base, scan_len, b"google,homestar")
            || mem_contains(base, scan_len, b"google,homestar-rev5");
        let is_virt = !is_homestar && mem_contains(base, scan_len, b"linux,dummy-virt");

        let platform = if is_homestar {
            2
        } else if is_virt {
            1
        } else {
            0
        };
        FdtSummary {
            valid: true,
            magic,
            totalsize,
            platform,
        }
    }
}

struct CorebootFb {
    found: bool,
    table_addr: u64,
    phys: u64,
    x_res: u32,
    y_res: u32,
    bytes_per_line: u32,
    bpp: u8,
}

fn find_coreboot_fb(start_addr: u64) -> CorebootFb {
    let mut addr = start_addr;
    let mut hops = 0u32;
    while hops < 4 && addr == HOMESTAR_COREBOOT_TABLE_FALLBACK {
        hops += 1;
        unsafe {
            let base = addr as usize;
            let sig0 = read_u8(base);
            let sig1 = read_u8(base + 1);
            let sig2 = read_u8(base + 2);
            let sig3 = read_u8(base + 3);
            if !(sig0 == b'L' && sig1 == b'B' && sig2 == b'I' && sig3 == b'O') {
                break;
            }
            let hdr_bytes = read_le32_unaligned(base + 4) as usize;
            let tbl_bytes = read_le32_unaligned(base + 12) as usize;
            let entries = read_le32_unaligned(base + 20);
            if hdr_bytes < 24 || tbl_bytes == 0 || hdr_bytes + tbl_bytes > 0x2000 {
                break;
            }
            let mut off = hdr_bytes;
            let limit = hdr_bytes + tbl_bytes;
            let mut forwarded: u64 = 0;
            let mut idx = 0u32;
            while idx < entries && off + 8 <= limit {
                let tag = read_le32_unaligned(base + off);
                let size = read_le32_unaligned(base + off + 4) as usize;
                if size < 8 || off + size > limit {
                    break;
                }
                if tag == 0x0012 && size >= 29 {
                    // LB_TAG_FRAMEBUFFER
                    let phys = read_le64_unaligned(base + off + 8);
                    let x_res = read_le32_unaligned(base + off + 16);
                    let y_res = read_le32_unaligned(base + off + 20);
                    let bpl = read_le32_unaligned(base + off + 24);
                    let bpp = read_u8(base + off + 28);
                    return CorebootFb {
                        found: true,
                        table_addr: addr,
                        phys,
                        x_res,
                        y_res,
                        bytes_per_line: bpl,
                        bpp,
                    };
                } else if tag == 0x0011 && size >= 16 {
                    // LB_TAG_FORWARD
                    forwarded = read_le64_unaligned(base + off + 8);
                }
                off += size;
                idx += 1;
            }
            if forwarded != 0 && forwarded != addr {
                addr = forwarded;
            } else {
                break;
            }
        }
    }
    CorebootFb {
        found: false,
        table_addr: addr,
        phys: 0,
        x_res: 0,
        y_res: 0,
        bytes_per_line: 0,
        bpp: 0,
    }
}

#[no_mangle]
pub extern "C" fn rust_fault_handler(esr: u64, elr: u64, far: u64) -> ! {
    unsafe {
        asm!("msr daifset, #0xf", "isb", options(nostack));
    }
    let slot: usize;
    unsafe {
        asm!("mrs {0},tpidr_el1",out(reg)slot,options(nostack));
    }
    if slot != 0 {
        smp::secondary_fault(slot)
    }
    // Boot PE, DAIF masked. Exclusive read-modify-write is unsafe with MMU off.
    if FAULTING.load(Ordering::Relaxed) {
        psci_warm_then_cold_reset()
    }
    FAULTING.store(true, Ordering::Relaxed);
    let mut log = LogBuf::<512>::new();
    log.push_bytes(b"CREATEOS_DUET5_V6_FAULT esr=");
    log.push_hex64(esr);
    log.push_bytes(b" elr=");
    log.push_hex64(elr);
    log.push_bytes(b" far=");
    log.push_hex64(far);
    log.push_bytes(b"\n");
    let kind = unsafe { PLATFORM_KIND };
    if SMP_STARTED.load(Ordering::Acquire) {
        smp::emergency_stop();
    }
    if kind == 1 {
        pl011_write_bytes(log.as_slice());
        irq::shutdown();
        arch::disable();
        if unsafe { QEMU_HVC } {
            psci_hvc(PSCI_SYSTEM_OFF)
        } else {
            psci_smc(PSCI_SYSTEM_OFF)
        }
    } else if kind == 2 {
        write_ramoops_console(log.as_slice());
        emergency_panel_off();
        irq::shutdown();
        arch::disable();
        psci_warm_then_cold_reset();
    }
    loop {
        unsafe {
            asm!("wfe");
        }
    }
}

#[no_mangle]
pub extern "C" fn rust_main(
    fdt_pa: u64,
    entry_el: u64,
    sctlr_el2: u64,
    load_base: u64,
    gic_handoff: u64,
) -> ! {
    // Reject an unexpected placement before probing memory or any I/O.
    let virt = load_base == 0x4020_0000 && fdt_pa == 0x4800_0000;
    let homestar = load_base == 0x8000_0000 && fdt_pa == 0xf000_0000;
    if !virt && !homestar {
        psci_smc(PSCI_SYSTEM_RESET)
    }
    let fdt = inspect_fdt(fdt_pa);
    if !fdt.valid
        || !arch::disjoint_fdt(virt, fdt_pa, fdt.totalsize)
        || (virt && fdt.platform != 1)
        || (homestar && fdt.platform != 2)
    {
        psci_smc(PSCI_SYSTEM_RESET)
    }

    unsafe {
        PLATFORM_KIND = if fdt.platform == 1 { 1 } else { 0 };
    }

    let cur_el = read_current_el();
    let sctlr_el1 = read_sctlr_el1();
    let midr = read_midr_el1();
    let mpidr = read_mpidr_el1();
    let cntfrq = read_cntfrq_el0();
    let t0 = read_cntpct_el0();

    let mut log = LogBuf::new();
    log.push_bytes(b"=== CREATEOS DUET5 DISPLAY V6 ===\n");
    log.push_bytes(b"platform=");
    if fdt.platform == 2 {
        log.push_bytes(b"homestar-duet5");
    } else if fdt.platform == 1 {
        log.push_bytes(b"qemu-virt");
    } else {
        log.push_bytes(b"unknown");
    }
    log.push_bytes(b"\nload_base=");
    log.push_hex64(load_base);
    log.push_bytes(b"\nfdt_pa=");
    log.push_hex64(fdt_pa);
    log.push_bytes(b" fdt_valid=");
    log.push_u64(if fdt.valid { 1 } else { 0 });
    log.push_bytes(b" fdt_magic=");
    log.push_hex64(fdt.magic as u64);
    log.push_bytes(b" fdt_size=");
    log.push_u64(fdt.totalsize as u64);
    log.push_bytes(b"\nentry_el=");
    log.push_u64(entry_el);
    log.push_bytes(b" current_el=");
    log.push_u64(cur_el);
    log.push_bytes(b" el2_to_el1_ok=");
    log.push_u64(if entry_el == 2 && cur_el == 1 { 1 } else { 0 });
    log.push_bytes(b"\nsctlr_el2=");
    log.push_hex64(sctlr_el2);
    log.push_bytes(b" sctlr_el1=");
    log.push_hex64(sctlr_el1);
    log.push_bytes(b"\nmidr_el1=");
    log.push_hex64(midr);
    log.push_bytes(b" mpidr_el1=");
    log.push_hex64(mpidr);
    log.push_bytes(b"\ncntfrq_hz=");
    log.push_u64(cntfrq);
    log.push_bytes(b" cntpct_t0=");
    log.push_u64(t0);
    log.push_bytes(b"\n");

    let tree = unsafe { core::slice::from_raw_parts(fdt_pa as *const u8, fdt.totalsize as usize) };
    log.value(b"gic_handoff_ok", gic_handoff);
    let info = board::inspect(tree).unwrap_or_default();
    // Honor the method on /psci, never an unrelated string elsewhere in the tree.
    let method = info.psci_is_hvc.unwrap_or(false);
    unsafe {
        QEMU_HVC = virt && method;
    }
    log.value(b"psci_is_hvc", method as u64);
    log.value(b"topology_ok", info.topology.is_some() as u64);
    if fdt.platform == 1 {
        let ok = match (info.gic, info.topology) {
            (Some(g), Some(t))
                if g.qemu && cur_el == 1 && gic_handoff == 1 && (mpidr & 0xff00ffffff) == 0 =>
            {
                run_virtual(&mut log, load_base, g, t)
            }
            _ => false,
        };
        let clean = finish(&mut log);
        if ok && clean {
            log.push_bytes(b"CREATEOS_DUET5_V6_QEMU_PASS\n");
        } else {
            log.push_bytes(b"CREATEOS_DUET5_V6_QEMU_FAIL\n");
        }
        pl011_write_bytes(log.as_slice());
        if method {
            psci_hvc(PSCI_SYSTEM_OFF);
        } else {
            psci_smc(PSCI_SYSTEM_OFF);
        }
    }

    if fdt.platform == 2 && fdt.valid && fdt.totalsize <= 0x20_0000 && fdt_pa == 0xf000_0000 {
        // The compiled DTB contains neither board identification nor the RAM log.
        // The real firmware must supply both during the transfer of control.

        if !info.telemetry() {
            psci_warm_then_cold_reset();
        }
        unsafe {
            PLATFORM_KIND = 2;
        }
        log.value(b"nodes", info.nodes as u64);
        log.value(b"panel_tree_match", info.display() as u64);
        log.push_bytes(b"stage=board_checked\n");
        write_ramoops_console(log.as_slice());
        let fb = find_coreboot_fb(HOMESTAR_COREBOOT_TABLE_FALLBACK);
        log.value(b"cb_addr", fb.table_addr);
        log.value(b"cb_fb", fb.phys);
        log.value(b"pitch", fb.bytes_per_line as u64);
        let status = if !info.display() {
            b"skip_panel_tree" as &[u8]
        } else if read_midr_el1() != 0x51df805e
            || cntfrq != 19_200_000
            || cur_el != 1
            || load_base != 0x8000_0000
        {
            b"skip_platform"
        } else if gic_handoff != 1 {
            b"skip_gic_handoff"
        } else if !fb.found
            || fb.table_addr != HOMESTAR_COREBOOT_TABLE_FALLBACK
            || !screen::suitable_buffer(fb.x_res, fb.y_res, fb.bytes_per_line, fb.bpp, fb.phys)
        {
            b"skip_geometry"
        } else if info.topology.is_none() || mpidr & 0xff00ffffff != 0 {
            b"skip_topology"
        } else if let Some(g) = info.gic.filter(|g| !g.qemu) {
            log.push_bytes(b"stage=probe_display\n");
            write_ramoops_console(log.as_slice());
            let mut hw = Physical {
                log: &mut log,
                base: load_base,
                g,
                irq_ready: false,
                topo: info.topology.unwrap(),
                team: None,
                off: true,
            };
            let status = screen::run(&mut hw);
            hw.retire();
            if !hw.off {
                b"smp_teardown_failed" as &[u8]
            } else if !hw.irq_ready && status == b"skip_readback" {
                b"skip_irq_or_mmu" as &[u8]
            } else {
                status
            }
        } else {
            b"skip_gic_tree" as &[u8]
        };
        let clean = finish(&mut log);
        let status = if clean {
            status
        } else {
            b"teardown_failed" as &[u8]
        };
        log.push_bytes(b"v6_result=");
        log.push_bytes(status);
        log.push_bytes(b"\nvisible=external_check_required\n");
        log.value(b"elapsed_ticks", read_cntpct_el0().wrapping_sub(t0));
        log.push_bytes(b"CREATEOS_DUET5_V6_RETURN\n");
        write_ramoops_console(log.as_slice());
        psci_warm_then_cold_reset();
    }
    psci_smc(PSCI_SYSTEM_RESET);
}

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    if unsafe { PLATFORM_KIND } != 0 {
        rust_fault_handler(u64::MAX, 0, 0);
    }
    loop {
        unsafe {
            asm!("wfe");
        }
    }
}
