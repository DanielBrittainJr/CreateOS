//! Layer 3 Entry (`kernel_prod`) — Thin UEFI entry trampoline into `#![forbid(unsafe_code)]`
//! `kernel_prod_core::boot::run_prod_kernel` (`createos-prod.efi`).

#![no_std]
#![no_main]

extern crate kernel_hal;
extern crate kernel_prod_core;

use core::ffi::c_void;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    kernel_hal::cpu::panic_halt()
}

#[no_mangle]
pub static _fltused: i32 = 0;

/// Unreachable MSVC unwind personality stub (stripped by `/OPT:REF`; `panic=abort`).
#[no_mangle]
pub extern "C" fn __CxxFrameHandler3() -> ! {
    kernel_hal::cpu::shutdown_or_halt()
}

#[no_mangle]
pub extern "efiapi" fn efi_main(image_handle: *mut c_void, st_raw: *mut c_void) -> usize {
    let boot = unsafe { kernel_hal::uefi::acquire_boot(image_handle, st_raw) };
    kernel_prod_core::boot::run_prod_kernel(boot)
}
