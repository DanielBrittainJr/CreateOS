//! Layer 1 HAL (`kernel_hal`) — Sole crate permitted `unsafe` and `asm!` (Rule E8).
//!
//! Depends ONLY on Layer 0 Verus-proved crates (`boot_guards`, `ptable`, `cap_pt`, `vtd`, `validator`, `validator_v2`).
//! Cannot import `kernel_core` or `kernel`. Exposes only safe typed handles and linear
//! affine boot typestates to `#![forbid(unsafe_code)]` `kernel_core`.

#![no_std]

extern crate boot_guards;
extern crate boot_parse_v2;
extern crate beat_pub;
extern crate cap_pt;
extern crate ptable;
extern crate sched;
extern crate sha256;
extern crate sys_gov;
extern crate validator;
extern crate validator_v2;
extern crate vtd;
extern crate huge_pool;
extern crate vtd_nvme;
extern crate nvme_ro;
extern crate sha256_stream;
extern crate airlock_pack;
extern crate auth_fsm;
extern crate membrane_cap;
extern crate noninterference_lock;
extern crate shadow_fb;
extern crate nuc_policy_v2;
extern crate aead_chacha20;
extern crate argon2id_mem;
extern crate tpm2_aem;
extern crate lba_wall;
extern crate vtd_nvme_rw;
extern crate nvme_rw_walled;
extern crate pci_seal_v2;
extern crate hw_seal_v2;
extern crate prod_display_v2;

use core::ptr;

mod apic;
pub mod cpu;
mod faults;
mod kpti;
mod patrol;
pub mod paging;
pub mod pci;
mod ring3;
pub mod types;
pub mod uefi;
mod iommu;
mod nvme;
pub use nvme::ProdNvmeSession;
mod fb;
pub mod kbd;
pub mod secret;
pub mod prod_kpti;
pub mod tpm2;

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
#[export_name = "_RNvNtNtCs7uUmbfRqPp3_4core9panicking11panic_const24panic_const_shr_overflow"]
#[track_caller]
#[cold]
pub fn shr_halt() -> ! { cpu::panic_halt() }
#[export_name = "_RNvNtNtCs7uUmbfRqPp3_4core9panicking11panic_const24panic_const_sub_overflow"]
#[track_caller]
#[cold]
pub fn sub_halt() -> ! { cpu::panic_halt() }
#[export_name = "_RNvNtNtCs7uUmbfRqPp3_4core9panicking11panic_const28panic_const_async_fn_resumed"]
#[track_caller]
#[cold]
pub fn resumed_halt() -> ! { cpu::panic_halt() }
#[export_name = "_RNvNtNtCs7uUmbfRqPp3_4core5slice5index16slice_index_fail"]
#[track_caller]
#[cold]
pub fn slice_index_halt(_start: usize, _end: usize, _len: usize) -> ! { cpu::panic_halt() }
#[export_name = "_RNvNvNtCs7uUmbfRqPp3_4core5slice20copy_from_slice_impl17len_mismatch_fail"]
#[track_caller]
#[cold]
pub fn slice_length_halt(_src: usize, _dst: usize) -> ! { cpu::panic_halt() }
#[export_name = "_RNvNtNtCs7uUmbfRqPp3_4core9panicking11panic_const23panic_const_div_by_zero"]
#[track_caller]
#[cold]
pub fn div_zero_halt() -> ! { cpu::panic_halt() }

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
    // Const construction only, including the Option tag. The static
    // initializer is emitted in the image without a runtime T temporary.
    pub(crate) const fn populated(value: T) -> Self {
        Self { held: AtomicBool::new(false), initialized: AtomicBool::new(true),
               value: UnsafeCell::new(MaybeUninit::new(Some(value))) }
    }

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

/// Zero-initialized `.bss` byte workspace with exclusive borrow lock (`0 B` `.data`, `0 B` stack copy).
pub struct StaticBuf<const N: usize> {
    held: AtomicBool,
    buf: UnsafeCell<[u8; N]>,
}
unsafe impl<const N: usize> Sync for StaticBuf<N> {}

impl<const N: usize> StaticBuf<N> {
    pub const fn new() -> Self {
        Self { held: AtomicBool::new(false), buf: UnsafeCell::new([0u8; N]) }
    }
    #[inline(always)]
    pub fn with<R>(&'static self, f: impl FnOnce(&mut [u8; N]) -> R) -> R {
        while self.held.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
            core::hint::spin_loop();
        }
        let res = f(unsafe { &mut *self.buf.get() });
        self.held.store(false, Ordering::Release);
        res
    }
}

/// Zero-initialized `.bss` `u64` workspace with exclusive borrow lock (`0 B` `.data`, `0 B` stack copy).
pub struct StaticU64Buf<const N: usize> {
    held: AtomicBool,
    buf: UnsafeCell<[u64; N]>,
}
unsafe impl<const N: usize> Sync for StaticU64Buf<N> {}

impl<const N: usize> StaticU64Buf<N> {
    pub const fn new() -> Self {
        Self { held: AtomicBool::new(false), buf: UnsafeCell::new([0u64; N]) }
    }
    #[inline(always)]
    pub fn with<R>(&'static self, f: impl FnOnce(&mut [u64; N]) -> R) -> R {
        while self.held.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
            core::hint::spin_loop();
        }
        let res = f(unsafe { &mut *self.buf.get() });
        self.held.store(false, Ordering::Release);
        res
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

// Freestanding RAM routines. Volatile accesses keep the loops from being
// lowered back to calls to these symbols. The caller supplies n valid bytes
// per range, writable at dst and readable at src, with no concurrent access.
#[allow(suspicious_runtime_symbol_definitions)]
#[no_mangle]
pub unsafe extern "C" fn memset(dst: *mut u8, val: i32, mut n: usize) -> *mut u8 {
    let b = val as u8;
    let mut d = dst;
    while n != 0 && d.addr() & 7 != 0 {
        ptr::write_volatile(d, b);
        d = d.add(1);
        n -= 1;
    }
    let word = u64::from_ne_bytes([b; 8]);
    while n >= 8 {
        ptr::write_volatile(d.cast::<u64>(), word);
        d = d.add(8);
        n -= 8;
    }
    while n != 0 {
        ptr::write_volatile(d, b);
        d = d.add(1);
        n -= 1;
    }
    dst
}

// With at least one aligned unit remaining, advance both cursors together.
// Backward cursors start one past the range, so decrement before accessing.
// MaybeUninit preserves aggregate padding without assuming it is initialized.
#[inline(always)]
unsafe fn copy_unit<T: Copy>(backward: bool, d: &mut *mut u8, s: &mut *const u8) {
    let width = core::mem::size_of::<T>();
    if backward {
        *d = d.sub(width);
        *s = s.sub(width);
    }
    let value = ptr::read_volatile(s.cast::<MaybeUninit<T>>());
    ptr::write_volatile(d.cast::<MaybeUninit<T>>(), value);
    if !backward {
        *d = d.add(width);
        *s = s.add(width);
    }
}

#[inline(always)]
unsafe fn copy_volatile(backward: bool, mut d: *mut u8, mut s: *const u8, mut n: usize) {
    if n == 0 { return; }
    if backward {
        d = d.add(n);
        s = s.add(n);
    }
    // Keep `memcpy`/`memmove` leaf functions (no call-frame/shadow-space stack bloat!)
    // and check the common 8-byte aligned fast path before the byte-alignment prologue.
    if (d.addr() ^ s.addr()) & 7 == 0 {
        if d.addr() & 7 != 0 {
            while n != 0 && d.addr() & 7 != 0 {
                copy_unit::<u8>(backward, &mut d, &mut s);
                n -= 1;
            }
        }
        while n >= 8 {
            copy_unit::<u64>(backward, &mut d, &mut s);
            n -= 8;
        }
    }
    while n != 0 {
        copy_unit::<u8>(backward, &mut d, &mut s);
        n -= 1;
    }
}

#[allow(suspicious_runtime_symbol_definitions)]
#[no_mangle]
pub unsafe extern "C" fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8 {
    // memcpy requires non-overlapping ranges.
    copy_volatile(false, dst, src, n);
    dst
}

#[allow(suspicious_runtime_symbol_definitions)]
#[no_mangle]
pub unsafe extern "C" fn memmove(dst: *mut u8, src: *const u8, n: usize) -> *mut u8 {
    // Start at the high end when a write could clobber an unread higher byte;
    // otherwise reuse `memcpy` directly so forward copy loops are not duplicated.
    if dst.addr() <= src.addr() {
        return memcpy(dst, src, n);
    }
    copy_volatile(true, dst, src, n);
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
