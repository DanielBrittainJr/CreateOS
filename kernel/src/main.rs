//! Layer 3 Entry (`kernel`) — Thin UEFI binary entry trampoline into `kernel_core::boot::run_kernel`.
//!
//! Start reading here: `efi_main` acquires the single-use `UefiBoot` linear typestate from
//! `kernel_hal::uefi` and hands control immediately to `#![forbid(unsafe_code)]` `kernel_core`.

#![no_std]
#![no_main]

extern crate kernel_core;
extern crate kernel_hal;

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
    kernel_core::boot::run_kernel(boot)
}
