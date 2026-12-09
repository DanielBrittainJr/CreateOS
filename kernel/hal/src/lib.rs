//! Layer 1 HAL (`kernel_hal`) — Sole crate permitted `unsafe` and `asm!` (Rule E8).
//!
//! Depends ONLY on Layer 0 Verus-proved crates (`boot_guards`, `ptable`, `cap_pt`, `vtd`, `validator`).
//! Cannot import `kernel_core` or `kernel`. Exposes only safe typed handles and linear
//! affine boot typestates to `#![forbid(unsafe_code)]` `kernel_core`.

#![no_std]

extern crate boot_guards;
extern crate cap_pt;
extern crate ptable;
extern crate sched;
extern crate sha256;
extern crate sys_gov;
extern crate validator;
extern crate vtd;

use core::ptr;

mod apic;
pub mod cpu;
mod faults;
mod kpti;
pub mod paging;
pub mod pci;
mod ring3;
pub mod types;
pub mod uefi;
mod iommu;

#[allow(suspicious_runtime_symbol_definitions)]
#[no_mangle]
pub unsafe extern "C" fn memset(dst: *mut u8, val: i32, n: usize) -> *mut u8 {
    let mut i = 0usize;
    while i < n {
        ptr::write_volatile(dst.add(i), val as u8);
        i = i.wrapping_add(1);
    }
    dst
}

#[allow(suspicious_runtime_symbol_definitions)]
#[no_mangle]
pub unsafe extern "C" fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8 {
    let mut i = 0usize;
    while i < n {
        ptr::write_volatile(dst.add(i), ptr::read(src.add(i)));
        i = i.wrapping_add(1);
    }
    dst
}

#[allow(suspicious_runtime_symbol_definitions)]
#[no_mangle]
pub unsafe extern "C" fn memcmp(a: *const u8, b: *const u8, n: usize) -> i32 {
    let mut i = 0usize;
    while i < n {
        let x = ptr::read(a.add(i));
        let y = ptr::read(b.add(i));
        if x != y {
            return (x as i32) - (y as i32);
        }
        i = i.wrapping_add(1);
    }
    0
}
