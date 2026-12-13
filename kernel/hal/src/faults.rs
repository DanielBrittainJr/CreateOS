//! Layer 1 HAL — Isolated `#[cfg(plant_*)]` negative planted-fault triggers.
//!
//! Keeping all 6 hardware-fault test triggers inside `kernel_hal` keeps `kernel_core`
//! 100% `#![forbid(unsafe_code)]` even in planted-fault QEMU builds.

#[allow(unused_imports)]
use core::ptr;

#[allow(unused_imports)]
use crate::cpu::{halt_forever, maybe_qemu_shutdown, serial_str};
#[allow(unused_imports)]
use crate::kpti::{KPTI_CLEAN_XSAVE_PAGE, KPTI_GDT_PAGE};
#[allow(unused_imports)]
use crate::paging::{BLOCK_CODE_PAGE, COL_B_PAGE};

#[inline(always)]
pub(crate) unsafe fn maybe_trigger_gdt_ro_fault() {
    #[cfg(plant_gdt_ro_fault)]
    {
        serial_str("PLANT_GDT_RO_FAULT: attempting illegal write to sealed S_RO GDT...\n");
        ptr::write_volatile(ptr::addr_of!(KPTI_GDT_PAGE) as *mut u64, 0xDEAD_BEEF);
        serial_str("PLANT_GDT_RO_FAULT: UNEXPECTED_SURVIVAL\n");
        maybe_qemu_shutdown();
        halt_forever();
    }
}

#[inline(always)]
pub(crate) unsafe fn maybe_trigger_dmar_fault(_dmar0_base: u64) {
    #[cfg(plant_dmar_fault)]
    {
        serial_str("PLANT_DMAR_FAULT: attempting Ring-0 read of post-seal unmapped DMAR0...\n");
        let _leak = ptr::read_volatile(_dmar0_base as *const u32);
        serial_str("PLANT_DMAR_FAULT: UNEXPECTED_SURVIVAL\n");
        maybe_qemu_shutdown();
        halt_forever();
    }
}

#[inline(always)]
pub(crate) unsafe fn maybe_trigger_ecam_fault(_ecam_base: u64) {
    #[cfg(plant_ecam_fault)]
    {
        serial_str("PLANT_ECAM_FAULT: attempting post-seal ECAM read...\n");
        let _leak = ptr::read_volatile(_ecam_base as *const u32);
        serial_str("PLANT_ECAM_FAULT: UNEXPECTED_SURVIVAL\n");
        maybe_qemu_shutdown();
        halt_forever();
    }
}

#[inline(always)]
pub(crate) unsafe fn maybe_trigger_wp_fault() {
    #[cfg(plant_wp_fault)]
    {
        let block_phys = ptr::addr_of!(BLOCK_CODE_PAGE) as u64;
        serial_str("PLANT_WP_FAULT: attempting illegal ring-0 write to RX BLOCK_CODE_PAGE...\n");
        ptr::write_volatile(block_phys as *mut u8, 0x90);
        serial_str("PLANT_WP_FAULT: UNEXPECTED_SURVIVAL\n");
        maybe_qemu_shutdown();
        halt_forever();
    }
}

#[inline(always)]
pub(crate) unsafe fn maybe_trigger_col_isolation_fault() {
    #[cfg(plant_col_isolation_fault)]
    {
        let col_b_phys = ptr::addr_of!(COL_B_PAGE) as u64;
        serial_str("PLANT_COL_ISOLATION_FAULT: attempting cross-caller read of unmapped COL_B...\n");
        let _leak = ptr::read_volatile(col_b_phys as *const u64);
        serial_str("PLANT_COL_ISOLATION_FAULT: UNEXPECTED_SURVIVAL\n");
        maybe_qemu_shutdown();
        halt_forever();
    }
}

#[inline(always)]
pub(crate) unsafe fn maybe_trigger_xsave_ro_fault() {
    #[cfg(plant_xsave_ro_fault)]
    {
        let xsave_ptr = (*ptr::addr_of_mut!(KPTI_CLEAN_XSAVE_PAGE)).0.as_mut_ptr();
        serial_str("PLANT_XSAVE_RO_FAULT: attempting illegal Ring-0 clear of S_RO XSAVE scrub latch (+0xFF8)...\n");
        ptr::write_volatile(xsave_ptr.add(0xFF8) as *mut u64, 0u64);
        serial_str("PLANT_XSAVE_RO_FAULT: UNEXPECTED_SURVIVAL\n");
        maybe_qemu_shutdown();
        halt_forever();
    }
}

#[inline(always)]
pub(crate) unsafe fn maybe_trigger_cache_fault(_pa: u64) {
    #[cfg(plant_v1l_cache_fault)]
    {
        serial_str("PLANT_V1L_CACHE_FAULT: supervisor write to installed cache[0]\n");
        ptr::write_volatile(_pa as *mut u8, 0xcc);
        serial_str("PLANT_V1L_CACHE_FAULT: UNEXPECTED_SURVIVAL\n");
        maybe_qemu_shutdown();
        halt_forever();
    }
}
