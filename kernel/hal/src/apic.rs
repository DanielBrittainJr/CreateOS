//! Layer 1 HAL — Legacy 8259 PIC / IOAPIC mask, LAPIC timer calibration, and beat wait primitives.

use core::arch::asm;
use core::ptr;

use boot_guards::{
    encode_lapic_svr, encode_lvt_masked, encode_lvt_oneshot, encode_lvt_tsc_deadline,
    MonotonicClock, Rate, TimerMode, VEC_BEAT_TIMER, VEC_SPURIOUS,
};

use crate::cpu::{cpu_pause, drain_irr_pulse, fatal_halt, inb, mfence, outb, rdmsr, rdtsc, wrmsr};
use crate::kpti::KPTI_ENTRY_STACK;
use crate::paging::set_4k_pte_and_invlpg;
use crate::types::TimerInitReport;
use crate::uefi::AcpiInfo;

#[no_mangle]
pub static mut BEAT_FIRED: u64 = 0;
#[no_mangle]
pub static mut BEAT_IRQ_COUNT: u64 = 0;
#[no_mangle]
pub static mut APIC_PHYS_BASE: u64 = 0xFEE0_0000;
#[no_mangle]
pub static mut APIC_IS_X2: u32 = 0;
#[no_mangle]
pub static mut DRAINING_IRR: u32 = 0;
#[no_mangle]
pub static mut DRAINED_IRQ_COUNT: u64 = 0;


// ---------------------------------------------------------------------------
// Dynamic LAPIC (xAPIC MMIO & x2APIC MSR) + IOAPIC + PIC Masking
// ---------------------------------------------------------------------------
pub(crate) unsafe fn lapic_read(reg_off: u32) -> u32 {
    if ptr::read_volatile(ptr::addr_of!(APIC_IS_X2)) != 0 {
        rdmsr(0x800u32.wrapping_add(reg_off >> 4)) as u32
    } else {
        let base = ptr::read_volatile(ptr::addr_of!(APIC_PHYS_BASE));
        ptr::read_volatile((base.wrapping_add(reg_off as u64)) as *const u32)
    }
}

pub(crate) unsafe fn lapic_write(reg_off: u32, val: u32) {
    if ptr::read_volatile(ptr::addr_of!(APIC_IS_X2)) != 0 {
        wrmsr(0x800u32.wrapping_add(reg_off >> 4), val as u64);
    } else {
        let base = ptr::read_volatile(ptr::addr_of!(APIC_PHYS_BASE));
        ptr::write_volatile((base.wrapping_add(reg_off as u64)) as *mut u32, val);
    }
}

pub(crate) unsafe fn mask_8259_pic() {
    outb(0xA1, 0xFF);
    outb(0x21, 0xFF);
}

pub(crate) unsafe fn mask_ioapic(ioapic_base: u64) -> u32 {
    if ioapic_base == 0 {
        return 0;
    }
    let regsel = ioapic_base as *mut u32;
    let iowin = (ioapic_base.wrapping_add(0x10)) as *mut u32;
    ptr::write_volatile(regsel, 0x01);
    let ver = ptr::read_volatile(iowin);
    let max_redir = (ver >> 16) & 0xFF;
    let mut i = 0u32;
    while i <= max_redir {
        let reg_lo = 0x10u32.wrapping_add(i << 1);
        ptr::write_volatile(regsel, reg_lo);
        let cur = ptr::read_volatile(iowin);
        ptr::write_volatile(iowin, cur | (1u32 << 16));
        i = i.wrapping_add(1);
    }
    max_redir.wrapping_add(1)
}

pub(crate) unsafe fn calibrate_pit_10ms() -> (u64, u64) {
    let spk = inb(0x61);
    outb(0x61, (spk & 0xFD) | 0x01);
    outb(0x43, 0xB0);
    outb(0x42, (11932u16 & 0xFF) as u8);
    outb(0x42, (11932u16 >> 8) as u8);

    lapic_write(0x3E0, 0x3); // divide by 16
    lapic_write(0x320, encode_lvt_masked(0xFE));
    lapic_write(0x380, 0xFFFF_FFFF);
    let t0 = rdtsc();
    while (inb(0x61) & 0x20) == 0 {
        cpu_pause();
    }
    let t1 = rdtsc();
    let apic_rem = lapic_read(0x390);
    lapic_write(0x380, 0);

    let tsc_delta = t1.wrapping_sub(t0);
    let apic_delta = 0xFFFF_FFFFu32.wrapping_sub(apic_rem) as u64;
    let tsc_hz = if tsc_delta > 0 { tsc_delta.wrapping_mul(100) } else { 1_000_000_000 };
    let apic_hz = if apic_delta > 0 { apic_delta.wrapping_mul(100) } else { 62_500_000 };
    (tsc_hz, apic_hz)
}


pub(crate) unsafe fn lapic_eoi_now() {
    if ptr::read_volatile(ptr::addr_of!(APIC_IS_X2)) != 0 {
        wrmsr(0x80B, 0);
    } else {
        let base = ptr::read_volatile(ptr::addr_of!(APIC_PHYS_BASE));
        ptr::write_volatile((base.wrapping_add(0xB0)) as *mut u32, 0);
    }
}


pub(crate) unsafe fn init_lapic_and_timers(
    acpi: &AcpiInfo,
    apic_phys_base: u64,
    is_x2apic: bool,
    timer_mode: TimerMode,
    crystal_tsc_hz: u64,
) -> (TimerInitReport, Rate) {
    if acpi.has_pcat_pic {
        mask_8259_pic();
    }
    let ioapic_masked = mask_ioapic(acpi.ioapic_base);
    if acpi.ioapic_base != 0 {
        if !set_4k_pte_and_invlpg(acpi.ioapic_base & !0xFFFu64, 0) {
            fatal_halt("FATAL: failed to unmap IOAPIC MMIO page\n");
        }
    }

    let masked_lvt = encode_lvt_masked(0xFE);
    let lapic_ver = lapic_read(0x30);
    let max_lvt = (lapic_ver >> 16) & 0xFF;
    lapic_write(0x320, masked_lvt);
    lapic_write(0x330, masked_lvt);
    lapic_write(0x340, masked_lvt);
    lapic_write(0x350, masked_lvt);
    lapic_write(0x360, masked_lvt);
    lapic_write(0x370, masked_lvt);
    if max_lvt >= 6 {
        lapic_write(0x2F0, masked_lvt);
    }
    lapic_write(0x080, 0);
    lapic_write(0x280, 0);
    lapic_write(0x280, 0);
    let svr = match encode_lapic_svr(VEC_SPURIOUS) {
        Some(v) => v,
        None => fatal_halt("FATAL: encode_lapic_svr failed\n"),
    };
    lapic_write(0x0F0, svr);

    let (tsc_hz, lapic_hz) = if timer_mode == TimerMode::TscDeadline && crystal_tsc_hz >= 60 {
        (crystal_tsc_hz, 0u64)
    } else {
        let (pit_tsc, pit_lapic) = calibrate_pit_10ms();
        let final_tsc = if crystal_tsc_hz >= 60 { crystal_tsc_hz } else { pit_tsc };
        (final_tsc, pit_lapic)
    };
    let beat_rate = match Rate::new(60, 1, tsc_hz) {
        Ok(r) => r,
        Err(_) => fatal_halt("FATAL: Rate::new(60, 1, tsc_hz) failed\n"),
    };
    let beat_ticks = beat_rate.base_ticks();

    if timer_mode == TimerMode::TscDeadline {
        let lvt = match encode_lvt_tsc_deadline(VEC_BEAT_TIMER) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_lvt_tsc_deadline failed\n"),
        };
        lapic_write(0x320, lvt);
        if !is_x2apic {
            mfence();
        }
        wrmsr(0x6E0, 0);
    } else {
        let lvt = match encode_lvt_oneshot(VEC_BEAT_TIMER) {
            Some(v) => v,
            None => fatal_halt("FATAL: encode_lvt_oneshot failed\n"),
        };
        lapic_write(0x3E0, 0x3);
        lapic_write(0x320, lvt);
        lapic_write(0x380, 0);
    }

    ptr::write_volatile(ptr::addr_of_mut!(DRAINING_IRR), 1);
    drain_irr_pulse();
    ptr::write_volatile(ptr::addr_of_mut!(DRAINING_IRR), 0);
    ptr::write_volatile(ptr::addr_of_mut!(BEAT_FIRED), 0);
    ptr::write_volatile(ptr::addr_of_mut!(BEAT_IRQ_COUNT), 0);
    ptr::write_volatile((ptr::addr_of_mut!(KPTI_ENTRY_STACK.0) as *mut u8).add(16) as *mut u64, 0);

    (
        TimerInitReport {
            apic_phys_base,
            ioapic_masked,
            beat_ticks,
            beat_rem: beat_rate.remainder(),
            tsc_hz,
            lapic_hz,
        },
        beat_rate,
    )
}

pub(crate) unsafe fn wait_until_beat_target(
    clock: &mut MonotonicClock,
    target: u64,
    timer_mode: TimerMode,
    is_x2apic: bool,
    tsc_hz: u64,
    lapic_hz: u64,
) {
    if timer_mode == TimerMode::TscDeadline {
        wrmsr(0x6E0, 0);
        if !is_x2apic { mfence(); }
    } else {
        lapic_write(0x380, 0);
    }
    ptr::write_volatile(ptr::addr_of_mut!(DRAINING_IRR), 1);
    drain_irr_pulse();
    ptr::write_volatile(ptr::addr_of_mut!(DRAINING_IRR), 0);
    ptr::write_volatile(ptr::addr_of_mut!(BEAT_FIRED), 0);

    let now_pre = clock.observe(rdtsc());
    if now_pre < target {
        if timer_mode == TimerMode::TscDeadline {
            if !is_x2apic { mfence(); }
            wrmsr(0x6E0, target);
        } else {
            let rem_tsc = target.wrapping_sub(now_pre);
            let mut apic_cnt = if tsc_hz > 0 { (rem_tsc.wrapping_mul(lapic_hz)) / tsc_hz } else { 1 };
            if apic_cnt == 0 { apic_cnt = 1; }
            if apic_cnt > 0xFFFF_FFFF { apic_cnt = 0xFFFF_FFFF; }
            lapic_write(0x380, apic_cnt as u32);
        }
        while ptr::read_volatile(ptr::addr_of!(BEAT_FIRED)) == 0 {
            asm!("sti", "hlt", "cli", options(nomem, nostack));
        }
        while clock.observe(rdtsc()) < target {
            cpu_pause();
        }
    }
}

pub(crate) unsafe fn read_beat_irq_count() -> u64 {
    ptr::read_volatile(ptr::addr_of!(BEAT_IRQ_COUNT))
}

pub(crate) unsafe fn read_spurious_irq_count() -> u64 {
    ptr::read_volatile((ptr::addr_of!(KPTI_ENTRY_STACK.0) as *const u8).add(16) as *const u64)
}
