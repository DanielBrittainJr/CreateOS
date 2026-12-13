//! Layer 1 HAL (`kernel_hal`) — Sole crate permitted `unsafe` and `asm!` (Rule E8).
//!
//! Depends ONLY on Layer 0 Verus-proved crates (`boot_guards`, `ptable`, `cap_pt`, `vtd`, `validator`).
//! Cannot import `kernel_core` or `kernel`. Exposes only safe typed handles and linear
//! affine boot typestates to `#![forbid(unsafe_code)]` `kernel_core`.

#![no_std]

extern crate boot_guards;
extern crate beat_pub;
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

// The pinned MSVC libcore packages all panic paths in one object. Its bounds
// diagnostic brings in an SSE formatter even though our panic handler ignores
// the message. Resolve these divergent Rust ABI calls here, with identical
// caller-location passing and the same terminal panic_halt. A new unresolved
// path pulling that object in must fail the link, never allow duplicate symbols.
#[export_name = "_RNvNtCs7uUmbfRqPp3_4core9panicking18panic_bounds_check"]
#[track_caller]
#[cold]
pub fn bounds_halt(_index: usize, _len: usize) -> ! { cpu::panic_halt() }
#[export_name = "_RNvNtCs7uUmbfRqPp3_4core6option13unwrap_failed"]
#[track_caller]
#[cold]
pub fn unwrap_halt() -> ! { cpu::panic_halt() }
#[export_name = "_RNvNtCs7uUmbfRqPp3_4core9panicking5panic"]
#[track_caller]
#[cold]
pub fn panic_str_halt(_msg: &'static str) -> ! { cpu::panic_halt() }
#[export_name = "_RNvNtNtCs7uUmbfRqPp3_4core9panicking11panic_const24panic_const_add_overflow"]
#[track_caller]
#[cold]
pub fn add_halt() -> ! { cpu::panic_halt() }
#[export_name = "_RNvNtNtCs7uUmbfRqPp3_4core9panicking11panic_const24panic_const_mul_overflow"]
#[track_caller]
#[cold]
pub fn mul_halt() -> ! { cpu::panic_halt() }
#[export_name = "_RNvNtNtCs7uUmbfRqPp3_4core9panicking11panic_const24panic_const_shl_overflow"]
#[track_caller]
#[cold]
pub fn shl_halt() -> ! { cpu::panic_halt() }
#[export_name = "_RNvNtNtCs7uUmbfRqPp3_4core9panicking11panic_const24panic_const_sub_overflow"]
#[track_caller]
#[cold]
pub fn sub_halt() -> ! { cpu::panic_halt() }
#[export_name = "_RNvNtNtCs7uUmbfRqPp3_4core9panicking11panic_const28panic_const_async_fn_resumed"]
#[track_caller]
#[cold]
pub fn resumed_halt() -> ! { cpu::panic_halt() }

use core::cell::UnsafeCell;
use core::mem::MaybeUninit;
use core::sync::atomic::{AtomicBool, Ordering};

/// Boot-only storage. Non-reentrant, never entered by interrupt handlers.
pub struct KCell<T> {
    held: AtomicBool,
    // Option<T>::None can have a nonzero niche. Delay initialization so
    // even those cells live in the zero-filled .bss part of the image.
    initialized: AtomicBool,
    value: UnsafeCell<MaybeUninit<Option<T>>>,
}

// Access is exclusive under the acquire/release lock, including initialization.
unsafe impl<T: Send> Sync for KCell<T> {}

impl<T> KCell<T> {
    pub const fn new() -> Self {
        Self { held: AtomicBool::new(false), initialized: AtomicBool::new(false),
               value: UnsafeCell::new(MaybeUninit::zeroed()) }
    }

    #[inline(always)]
    pub fn with<R>(&'static self, f: impl FnOnce(&mut Option<T>) -> R) -> R {
        while self.held.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
            core::hint::spin_loop();
        }
        // The closure cannot retain the borrow. Kernel panics abort.
        let value = unsafe { &mut *self.value.get() };
        if !self.initialized.load(Ordering::Relaxed) {
            value.write(None);
            self.initialized.store(true, Ordering::Relaxed);
        }
        let result = f(unsafe { value.assume_init_mut() });
        self.held.store(false, Ordering::Release);
        result
    }
}

#[repr(C, align(16))]
struct InitSpace([u8; 4096]);
static INIT_SPACE: KCell<MaybeUninit<InitSpace>> = KCell::new();

/// Poll a two-phase initializer synchronously. Its saved locals live in
/// static storage across the yield. There is no scheduler or heap here.
#[inline(always)]
pub fn run_static_init<F: core::future::Future<Output = ()>>(init: F) {
    const {
        assert!(core::mem::size_of::<F>() <= core::mem::size_of::<InitSpace>());
        assert!(core::mem::align_of::<F>() <= core::mem::align_of::<InitSpace>());
    }
    INIT_SPACE.with(|space| {
        let dst = space.get_or_insert_with(MaybeUninit::uninit).as_mut_ptr().cast::<F>();
        let mut cx = core::task::Context::from_waker(core::task::Waker::noop());
        // Size and alignment checked above. The KCell borrow is exclusive
        // through both polls and drop. No pinned value ever moves or escapes.
        unsafe {
            dst.write(init);
            let mut job = core::pin::Pin::new_unchecked(&mut *dst);
            if job.as_mut().poll(&mut cx).is_ready() || job.as_mut().poll(&mut cx).is_pending() {
                cpu::fatal_halt("FATAL: static init must yield exactly once\n");
            }
            ptr::drop_in_place(dst);
        }
    });
}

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
    // Compiler-generated aggregate copies can include uninitialized padding.
    let d = dst.cast::<MaybeUninit<u8>>();
    let s = src.cast::<MaybeUninit<u8>>();
    let mut i = 0usize;
    while i < n {
        ptr::write_volatile(d.add(i), ptr::read(s.add(i)));
        i = i.wrapping_add(1);
    }
    dst
}

#[allow(suspicious_runtime_symbol_definitions)]
#[no_mangle]
pub unsafe extern "C" fn memmove(dst: *mut u8, src: *const u8, n: usize) -> *mut u8 {
    let d = dst.cast::<MaybeUninit<u8>>();
    let s = src.cast::<MaybeUninit<u8>>();
    for offset in 0..n {
        let i = if dst as usize > src as usize { n - 1 - offset } else { offset };
        ptr::write_volatile(d.add(i), ptr::read(s.add(i)));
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
