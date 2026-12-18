//! Layer 1 HAL — Constant-Time Comparison, Explicit Volatile Zeroing, Cache-Line Flush,
//! Salted 4096-Round KDF & Secret Vault (`+0` asm!).
//!
//! Defends against:
//!   - LLVM `LibFunc_memset` dead-store elimination (`hal_explicit_zero` is NOT named `memset`)
//!   - Stacked/Tree Borrows aliasing UB (pure raw pointer arithmetic via `UnsafeCell::get`)
//!   - Stack secret residue from `sha256::w`, `digest`, `padded`, `iter_buf`, `got`
//!     (explicitly zeroing all 4 buffers + `hal_scrub_stack_below` `>= 3,072 B` `.pdata`)
//!   - Cache-line retention (`clflush_range` after volatile zeroing of `SECRET_VAULT`)
//!   - Timing oracles & compiler branch insertion (`ct_eq_32`, verified branchless by Gate 5c)
//!   - Weak single-pass hashes (domain-separated salted `4,096`-round iterated SHA-256 KDF)
//!   - Secret escape into `kernel_core` (`SecretLease` never returns raw secret slices)
//!   - Panic/exception/shutdown secret survival (`hal_scrub_all_secret_cells` on every exit path)

use core::cell::UnsafeCell;
use core::hint::black_box;
use core::ptr;
use core::sync::atomic::{compiler_fence, AtomicBool, AtomicU64, AtomicUsize, Ordering};

pub const SECRET_SLOT_BYTES: usize = 128;
pub const MAX_PASSWORD_BYTES: usize = 64;
const SECRET_SLOT_COUNT: usize = 4;
pub const KDF_ITERS: u32 = 4096;

const KDF_DOMAIN: &[u8; 21] = b"CreateOS-S18-Auth-v2:";
const KDF_ROUND_TAG: &[u8; 12] = b"CreateOS-KDF";
const KDF_SALT: [u8; 16] = [
    0x93, 0x4a, 0x1f, 0xe8, 0x72, 0xc5, 0x0b, 0x6d,
    0x3e, 0xa9, 0x54, 0x81, 0xd0, 0x27, 0xf6, 0x4c,
];

/// Volatile explicit zeroing primitive NOT named `memset` (immune to LLVM `LibFunc_memset` DSE).
/// Uses one minimal byte loop (`black_box` prevents unrolling) so Gate 5c symbolically proves
/// full `[dst, dst + n)` zeroing over EVERY compiled instruction in Z3 `QF_BV`.
#[no_mangle]
#[inline(never)]
pub extern "C" fn hal_explicit_zero(dst: *mut u8, n: usize) {
    if dst.is_null() || n == 0 {
        compiler_fence(Ordering::SeqCst);
        return;
    }
    let mut i: usize = 0;
    unsafe {
        while i < n {
            ptr::write_volatile(dst.add(i), 0u8);
            i = black_box(i.wrapping_add(1));
        }
    }
    compiler_fence(Ordering::SeqCst);
}

/// Safe slice wrapper over `hal_explicit_zero`.
#[inline(always)]
pub fn explicit_zero_slice(buf: &mut [u8]) {
    hal_explicit_zero(buf.as_mut_ptr(), buf.len());
}

/// Safe `u64` slice wrapper over `hal_explicit_zero` (anti-DSE for Argon2id scratch slabs).
#[inline(always)]
pub fn explicit_zero_u64_slice(buf: &mut [u64]) {
    hal_explicit_zero(buf.as_mut_ptr().cast::<u8>(), buf.len().saturating_mul(8));
}

/// Phase 15A safe volatile zeroing of any `Option<T>` static `.bss` cell (`+0` asm, zero UB):
/// drops the inner value first (`*slot = None`), volatile-zeros every payload + padding byte
/// via `hal_explicit_zero`, and restores a valid `None` via `ptr::write`.
#[inline(always)]
pub fn explicit_zero_option<T>(slot: &mut Option<T>) {
    *slot = None;
    let p = (slot as *mut Option<T>).cast::<u8>();
    hal_explicit_zero(p, core::mem::size_of::<Option<T>>());
    unsafe {
        ptr::write(slot as *mut Option<T>, None);
    }
}

/// Phase 19A cold-boot-hardened wipe: volatile-zeroes AND `clflush`es every byte of an
/// `Option<T>` static `.bss` cell to physical DRAM (`+0` asm, calls Z3-proved `hal_zero_and_clflush_raw`).
#[inline(always)]
pub fn explicit_zero_and_clflush_option<T>(slot: &mut Option<T>) {
    *slot = None;
    let p = (slot as *mut Option<T>).cast::<u8>();
    unsafe {
        hal_zero_and_clflush_raw(p, core::mem::size_of::<Option<T>>());
        ptr::write(slot as *mut Option<T>, None);
    }
}

/// Phase 19A cold-boot-hardened wipe of any `u64` slice (`+0` asm, volatile-zero + `clflush` + `mfence`).
#[inline(always)]
pub fn explicit_zero_and_clflush_u64_slice(buf: &mut [u64]) {
    hal_zero_and_clflush_raw(buf.as_mut_ptr().cast::<u8>(), buf.len().saturating_mul(8));
}

/// Scrubs >= 3,072 bytes of kernel stack frame below the caller (`sha256::w`, auth scratch).
/// Audited post-link by Gate 5c (`.pdata` unwind size in `[3072, 4096]` B + calls `hal_explicit_zero`
/// with length `>= 0xc00`).
#[no_mangle]
#[inline(never)]
pub extern "C" fn hal_scrub_stack_below() {
    let mut wipe = [0u8; 3072];
    let p = black_box(wipe.as_mut_ptr());
    hal_explicit_zero(p, 3072);
    black_box(p);
}

/// Strict branchless constant-time 32-byte digest comparison (`0` `jcc`/`jmp`/`loop`,
/// `0` `div`/`bsf`/`bsr`, `0` `call`, `0` SIMD/x87 — verified post-link on `BOOTX64.EFI` by Gate 5c!).
#[no_mangle]
#[inline(never)]
pub extern "C" fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let ap = black_box(a.as_ptr());
    let bp = black_box(b.as_ptr());
    let mut diff: u64 = 0;
    unsafe {
        let a0 = ptr::read_unaligned(ap.add(0) as *const u64);
        let b0 = ptr::read_unaligned(bp.add(0) as *const u64);
        diff |= a0 ^ b0;

        let a1 = ptr::read_unaligned(ap.add(8) as *const u64);
        let b1 = ptr::read_unaligned(bp.add(8) as *const u64);
        diff |= a1 ^ b1;

        let a2 = ptr::read_unaligned(ap.add(16) as *const u64);
        let b2 = ptr::read_unaligned(bp.add(16) as *const u64);
        diff |= a2 ^ b2;

        let a3 = ptr::read_unaligned(ap.add(24) as *const u64);
        let b3 = ptr::read_unaligned(bp.add(24) as *const u64);
        diff |= a3 ^ b3;
    }
    black_box(diff) == 0
}

/// Strict branchless constant-time 16-byte Poly1305 AEAD tag comparison (`0` `jcc`/`jmp`/`loop`,
/// `0` `div`/`bsf`/`bsr`, `0` `call`, `0` SIMD/x87 — verified post-link by Gate 5c v2!).
#[no_mangle]
#[inline(never)]
pub extern "C" fn ct_eq_16(a: &[u8; 16], b: &[u8; 16]) -> bool {
    let ap = black_box(a.as_ptr());
    let bp = black_box(b.as_ptr());
    let mut diff: u64 = 0;
    unsafe {
        let a0 = ptr::read_unaligned(ap.add(0) as *const u64);
        let b0 = ptr::read_unaligned(bp.add(0) as *const u64);
        diff |= a0 ^ b0;

        let a1 = ptr::read_unaligned(ap.add(8) as *const u64);
        let b1 = ptr::read_unaligned(bp.add(8) as *const u64);
        diff |= a1 ^ b1;
    }
    black_box(diff) == 0
}

#[repr(C, align(64))]
struct SecretVault {
    slots: UnsafeCell<[[u8; SECRET_SLOT_BYTES]; SECRET_SLOT_COUNT]>,
}

unsafe impl Sync for SecretVault {}

static SECRET_VAULT: SecretVault = SecretVault {
    slots: UnsafeCell::new([[0u8; SECRET_SLOT_BYTES]; SECRET_SLOT_COUNT]),
};

static SLOT_IN_USE: [AtomicBool; SECRET_SLOT_COUNT] = [
    AtomicBool::new(false),
    AtomicBool::new(false),
    AtomicBool::new(false),
    AtomicBool::new(false),
];

/// Pure raw pointer provenance into `SECRET_VAULT` (ZERO `&`/`&mut` aliasing UB!).
#[inline(always)]
unsafe fn slot_base_ptr_fast(slot: usize) -> *mut u8 {
    SECRET_VAULT.slots.get().cast::<u8>().add(slot << 7)
}

#[inline(always)]
unsafe fn slot_base_ptr(slot: usize) -> *mut u8 {
    SECRET_VAULT.slots.get().cast::<u8>().add(slot * SECRET_SLOT_BYTES)
}

/// Unconditional lock-free wipe + cache-line flush of EVERY static secret vault slot
/// (safe inside `panic_halt`, `fatal_halt`, `kernel_exception_halt`, `shutdown_or_halt`,
/// and the Step 18 `R3` atomic lock barrier).
#[no_mangle]
#[inline(never)]
pub extern "C" fn hal_scrub_all_secret_cells() {
    let base = SECRET_VAULT.slots.get().cast::<u8>();
    let total = SECRET_SLOT_BYTES * SECRET_SLOT_COUNT;
    hal_explicit_zero(base, total);
    unsafe {
        crate::cpu::clflush_range(base as u64, total);
    }
}

// Phase 15C: One-shot UEFI RNG seed slot + Layer-2 fatal-path scrub callback (registered by
// `kernel_prod_core` at boot so panics, exceptions, `fatal_halt`, and `bare_metal_reboot_cf9`
// wipe `session_vmk`, editor text, NVMe buffers, and Argon2id RAM before halting/resetting).
#[repr(C, align(64))]
struct BootRngCell {
    bytes: UnsafeCell<[u8; 32]>,
}
unsafe impl Sync for BootRngCell {}

static BOOT_RNG_SEED: BootRngCell = BootRngCell {
    bytes: UnsafeCell::new([0u8; 32]),
};
static BOOT_RNG_VALID: AtomicBool = AtomicBool::new(false);
static FATAL_SCRUB_HOOK: AtomicUsize = AtomicUsize::new(0);
static FATAL_SCRUB_RUNNING: AtomicBool = AtomicBool::new(false);

// Phase 16B: Physical 64 MiB VT-d-isolated (`ProtectedPool`, `P = 0`) Argon2id slab registry.
pub const ARGON2_64MIB_BYTES: usize = 65_536 * 1024;
pub const ARGON2_64MIB_WORDS: usize = 65_536 * 128;
static ARGON2_SLAB_PHYS: AtomicU64 = AtomicU64::new(0);
static ARGON2_SLAB_BYTES: AtomicUsize = AtomicUsize::new(0);
static ARGON2_SLAB_BUSY: AtomicBool = AtomicBool::new(false);
static ARGON2_SLAB_DIRTY: AtomicBool = AtomicBool::new(false);

pub(crate) fn register_argon2_64m_slab(base: u64, bytes: usize) {
    if base != 0 && (base & 0x1F_FFFF) == 0 && bytes >= ARGON2_64MIB_BYTES {
        ARGON2_SLAB_PHYS.store(base, Ordering::Release);
        ARGON2_SLAB_BYTES.store(bytes, Ordering::Release);
    }
}

#[inline(always)]
pub fn argon2_64m_slab_info() -> (u64, usize) {
    (
        ARGON2_SLAB_PHYS.load(Ordering::Acquire),
        ARGON2_SLAB_BYTES.load(Ordering::Acquire),
    )
}

#[inline(never)]
fn hal_scrub_argon2_64m_slab_force() {
    let pa = ARGON2_SLAB_PHYS.load(Ordering::Acquire);
    let bytes = ARGON2_SLAB_BYTES.load(Ordering::Acquire);
    if pa == 0 || bytes < ARGON2_64MIB_BYTES {
        ARGON2_SLAB_DIRTY.store(false, Ordering::Release);
        return;
    }
    let ptr = pa as *mut u64;
    let mut i = 0usize;
    unsafe {
        while i < ARGON2_64MIB_WORDS {
            ptr::write_volatile(ptr.add(i), 0u64);
            if (i & 7) == 7 {
                crate::cpu::clflush_line(ptr.add(i & !7) as u64);
            }
            i = i.wrapping_add(1);
        }
        crate::cpu::mfence();
    }
    compiler_fence(Ordering::SeqCst);
    ARGON2_SLAB_DIRTY.store(false, Ordering::Release);
}

/// Non-generic helper combining `hal_explicit_zero` + `clflush_range` (avoids per-callsite
/// monomorphization bloat while keeping `hal_scrub_all_secret_cells` / `scrub_now` inline for Z3).
#[inline(never)]
pub(crate) fn hal_zero_and_clflush_raw(p: *mut u8, len: usize) {
    hal_explicit_zero(p, len);
    unsafe {
        crate::cpu::clflush_range(p as u64, len);
    }
}

pub(crate) unsafe fn store_boot_rng_seed(seed: &[u8; 32], valid: bool) {
    ptr::copy_nonoverlapping(seed.as_ptr(), BOOT_RNG_SEED.bytes.get().cast::<u8>(), 32);
    BOOT_RNG_VALID.store(valid, Ordering::Release);
}

/// Consumes the 32-byte UEFI `EFI_RNG_PROTOCOL` boot seed once and immediately scrubs the HAL cell.
#[inline(never)]
pub fn take_boot_rng_seed(out: &mut [u8; 32]) -> bool {
    let valid = BOOT_RNG_VALID.swap(false, Ordering::AcqRel);
    let src = BOOT_RNG_SEED.bytes.get().cast::<u8>();
    if valid {
        unsafe { ptr::copy_nonoverlapping(src, out.as_mut_ptr(), 32); }
    } else {
        hal_explicit_zero(out.as_mut_ptr(), 32);
    }
    hal_zero_and_clflush_raw(src, 32);
    valid
}

/// Registers Layer-2's fatal/reboot secret scrubber (`prod_fatal_scrub_all`).
pub fn register_fatal_scrub_hook(hook: fn()) {
    FATAL_SCRUB_HOOK.store(hook as usize, Ordering::Release);
}

/// Runs the registered Layer-2 fatal scrub hook once (re-entrancy guarded) and wipes `BOOT_RNG_SEED`.
#[inline(never)]
pub(crate) fn hal_run_fatal_scrub_hook() {
    let src = BOOT_RNG_SEED.bytes.get().cast::<u8>();
    BOOT_RNG_VALID.store(false, Ordering::Release);
    hal_zero_and_clflush_raw(src, 32);
    crate::types::PROD_SESSION_KBD.fatal_zero_raw();
    unsafe {
        crate::prod_kpti::fatal_scrub_prod_kpti_memory();
    }
    if ARGON2_SLAB_DIRTY.load(Ordering::Acquire) {
        hal_scrub_argon2_64m_slab_force();
    }
    if FATAL_SCRUB_RUNNING.swap(true, Ordering::AcqRel) {
        return;
    }
    let addr = FATAL_SCRUB_HOOK.load(Ordering::Acquire);
    if addr != 0 {
        let f: fn() = unsafe { core::mem::transmute(addr) };
        f();
    }
}

/// Dedicated unmangled constant-time 4,096-round salted KDF + `ct_eq_32` verification entry point
/// audited post-link by Gate 5c for per-buffer `hal_explicit_zero` retention (`padded`, `iter_buf`,
/// `digest`, `got`), `ct_eq_32`, and `hal_scrub_stack_below`!
#[no_mangle]
#[inline(never)]
pub extern "C" fn hal_verify_passphrase_ct(
    slot: usize,
    len: usize,
    expected_digest: &[u8; 32],
) -> bool {
    if slot >= SECRET_SLOT_COUNT || len > MAX_PASSWORD_BYTES {
        hal_scrub_stack_below();
        return false;
    }
    let mut padded = [0u8; SECRET_SLOT_BYTES];
    let mut i = 0usize;
    while i < 21 {
        padded[i] = KDF_DOMAIN[i];
        i += 1;
    }
    padded[21] = (len & 0xFF) as u8;
    padded[22] = 0x5Au8;
    padded[23] = 0xA5u8;

    let slot_ptr = unsafe { slot_base_ptr(slot) as *const u8 };
    let mut k = 0usize;
    while k < MAX_PASSWORD_BYTES {
        let raw = unsafe { ptr::read_volatile(slot_ptr.add(k)) };
        // Branchless mask: 0xFF when k < len, 0x00 otherwise.
        let mask = ((k < len) as u8).wrapping_neg();
        padded[24 + k] = raw & mask;
        k += 1;
    }
    let mut s = 0usize;
    while s < 16 {
        padded[88 + s] = KDF_SALT[s];
        s += 1;
    }

    let mut digest = sha256::sha256_bytes(&padded);
    let mut got = [0u8; 32];
    let mut iter_buf = [0u8; 64];
    let mut r = 0u32;
    while r < KDF_ITERS {
        let mut w = 0usize;
        while w < 8 {
            let be = digest.words[w].to_be_bytes();
            iter_buf[w * 4] = be[0];
            iter_buf[w * 4 + 1] = be[1];
            iter_buf[w * 4 + 2] = be[2];
            iter_buf[w * 4 + 3] = be[3];
            w += 1;
        }
        let mut si = 0usize;
        while si < 16 {
            iter_buf[32 + si] = KDF_SALT[si];
            si += 1;
        }
        let r_le = r.to_le_bytes();
        iter_buf[48] = r_le[0];
        iter_buf[49] = r_le[1];
        iter_buf[50] = r_le[2];
        iter_buf[51] = r_le[3];
        let mut ti = 0usize;
        while ti < 12 {
            iter_buf[52 + ti] = KDF_ROUND_TAG[ti];
            ti += 1;
        }
        digest = sha256::sha256_bytes(&iter_buf);
        r += 1;
    }
    let mut w = 0usize;
    while w < 8 {
        let be = digest.words[w].to_be_bytes();
        got[w * 4] = be[0];
        got[w * 4 + 1] = be[1];
        got[w * 4 + 2] = be[2];
        got[w * 4 + 3] = be[3];
        w += 1;
    }

    let matched = ct_eq_32(&got, expected_digest);

    // Destroy EVERY local secret-derived buffer in THIS frame (padded, iter_buf, digest, got),
    // THEN scrub 3,072 B of callee stack below (sha256::w & ct_eq_32)!
    hal_explicit_zero(padded.as_mut_ptr(), padded.len());
    hal_explicit_zero(iter_buf.as_mut_ptr(), iter_buf.len());
    hal_explicit_zero(
        ptr::addr_of_mut!(digest).cast::<u8>(),
        core::mem::size_of::<sha256::Sha256Digest>(),
    );
    hal_explicit_zero(got.as_mut_ptr(), got.len());
    hal_scrub_stack_below();
    matched
}

#[inline(never)]
unsafe fn copy_slot_masked_64(slot: usize, len: usize, dp: *mut u8) {
    let slot_ptr = slot_base_ptr(slot) as *const u8;
    let mut k = 0usize;
    while k < MAX_PASSWORD_BYTES {
        let raw = ptr::read_volatile(slot_ptr.add(k));
        let mask = ((k < len) as u8).wrapping_neg();
        *dp.add(k) = raw & mask;
        k = black_box(k.wrapping_add(1));
    }
}

/// Phase 16B/18C: Derives the 32-byte Vault Master Key directly from the typed passphrase sealed in
/// `SECRET_VAULT[slot]` plus a per-slot 16- or 32-byte `salt` via verified `argon2id_mem` using the
/// full RFC 9106 production profile (`Argon2Params::production_64mib()`: `m = 65,536 KiB = 64 MiB`,
/// `t = 3`, `p = 4`) backed by the VT-d-isolated (`ProtectedPool`, `P = 0`) physical `64 MiB` slab.
/// Audited post-link by Gate 5c for anti-DSE `hal_explicit_zero` + `hal_scrub_stack_below`.
#[no_mangle]
#[inline(never)]
pub extern "C" fn hal_derive_vault_key_argon2id(
    slot: usize,
    len: usize,
    salt_ptr: *const u8,
    salt_len: usize,
    scratch_r: &mut [u64; 128],
    scratch_z: &mut [u64; 128],
    addr_blk: &mut [u64; 128],
    out_key: &mut [u8; 32],
) -> bool {
    hal_explicit_zero(out_key.as_mut_ptr(), out_key.len());
    if slot >= SECRET_SLOT_COUNT
        || len == 0
        || len > MAX_PASSWORD_BYTES
        || salt_ptr.is_null()
        || (salt_len != 16 && salt_len != 32)
    {
        hal_scrub_stack_below();
        return false;
    }
    let pa = ARGON2_SLAB_PHYS.load(Ordering::Acquire);
    let slab_bytes = ARGON2_SLAB_BYTES.load(Ordering::Acquire);
    if pa == 0 || (pa & 0x1F_FFFF) != 0 || slab_bytes < ARGON2_64MIB_BYTES {
        hal_scrub_stack_below();
        return false;
    }
    if ARGON2_SLAB_BUSY
        .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
        .is_err()
    {
        hal_scrub_stack_below();
        return false;
    }
    let salt = unsafe { core::slice::from_raw_parts(salt_ptr, salt_len) };
    // Constant-length 96-byte SHA-256 pre-hash eliminates both the variable `pwd.len()` loop and
    // the discrete `|P| >= 45` BLAKE2b block-compression jump inside Argon2id H_0 (`I(|P|; T) = 0`)!
    let mut pre = [0u8; 96];
    let pre_tag = b"CreateOS-Argon2id-PreHash-v1:\x00\x00";
    unsafe {
        ptr::copy_nonoverlapping(pre_tag.as_ptr(), pre.as_mut_ptr(), 31);
        *pre.as_mut_ptr().add(31) = len as u8;
        copy_slot_masked_64(slot, len, pre.as_mut_ptr().add(32));
    }
    let mut fixed_pwd = sha256::digest_to_be_bytes(&sha256::sha256_bytes(&pre));
    hal_explicit_zero(pre.as_mut_ptr(), pre.len());
    ARGON2_SLAB_DIRTY.store(true, Ordering::Release);
    let slab_mem = unsafe { core::slice::from_raw_parts_mut(pa as *mut u64, ARGON2_64MIB_WORDS) };
    let params = argon2id_mem::Argon2Params::production_64mib();
    let ok = argon2id_mem::argon2id_compute_full(
        &params,
        &fixed_pwd,
        salt,
        &[],
        b"CreateOS-VMK-Argon2id-v3-64M",
        slab_mem,
        scratch_r,
        scratch_z,
        addr_blk,
        out_key,
    );
    if !ok {
        hal_explicit_zero(out_key.as_mut_ptr(), out_key.len());
    }
    hal_scrub_argon2_64m_slab_force();
    hal_explicit_zero(pa as *mut u8, 4096);
    ARGON2_SLAB_BUSY.store(false, Ordering::Release);
    hal_explicit_zero(fixed_pwd.as_mut_ptr(), fixed_pwd.len());
    hal_explicit_zero(scratch_r.as_mut_ptr().cast::<u8>(), scratch_r.len() * 8);
    hal_explicit_zero(scratch_z.as_mut_ptr().cast::<u8>(), scratch_z.len() * 8);
    hal_explicit_zero(addr_blk.as_mut_ptr().cast::<u8>(), addr_blk.len() * 8);
    hal_scrub_stack_below();
    ok
}

/// Exclusive, non-Copy, non-Clone handle to one fixed-address HAL secret vault slot.
/// Safe `kernel_core` code can NEVER extract raw secret bytes; dropping or locking scrubs via
/// `hal_explicit_zero` + `clflush_range` + `hal_scrub_stack_below`.
pub struct SecretLease {
    slot: usize,
    len: usize,
}

impl SecretLease {
    #[inline(never)]
    pub fn acquire() -> Option<Self> {
        let mut i = 0usize;
        while i < SECRET_SLOT_COUNT {
            if unsafe { &*SLOT_IN_USE.as_ptr().add(i) }
                .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
                .is_ok()
            {
                let base = unsafe { slot_base_ptr_fast(i) };
                hal_zero_and_clflush_raw(base, SECRET_SLOT_BYTES);
                return Some(Self { slot: i, len: 0 });
            }
            i = i.wrapping_add(1);
        }
        None
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(never)]
    pub fn push_byte(&mut self, b: u8) -> bool {
        if self.len >= MAX_PASSWORD_BYTES {
            return false;
        }
        unsafe {
            let p = slot_base_ptr_fast(self.slot).add(self.len);
            ptr::write_volatile(p, b);
        }
        self.len = self.len.wrapping_add(1);
        true
    }

    #[inline(never)]
    pub fn pop_byte(&mut self) -> bool {
        if self.len == 0 {
            return false;
        }
        self.len = self.len.wrapping_sub(1);
        unsafe {
            let p = slot_base_ptr_fast(self.slot).add(self.len);
            ptr::write_volatile(p, 0u8);
            crate::cpu::clflush_line(p as u64);
        }
        compiler_fence(Ordering::SeqCst);
        true
    }

    #[no_mangle]
    #[inline(never)]
    pub fn scrub_now(&mut self) {
        let base = unsafe { slot_base_ptr(self.slot) };
        hal_explicit_zero(base, SECRET_SLOT_BYTES);
        unsafe {
            crate::cpu::clflush_range(base as u64, SECRET_SLOT_BYTES);
        }
        self.len = 0;
    }

    /// Constant-length salted 4,096-round KDF verification against `expected_digest`.
    #[inline(never)]
    pub fn verify_sha256_padded_ct(&self, expected_digest: &[u8; 32]) -> bool {
        hal_verify_passphrase_ct(self.slot, self.len, expected_digest)
    }

    /// Derives a 32-byte Vault Master Key directly from the typed passphrase held in this lease
    /// plus `salt` (`16` or `32` bytes) via verified `argon2id_mem` (`production_64mib` on the
    /// physical `64 MiB` slab), scrubbing all temporary buffers and the `64 MiB` slab before returning.
    #[inline(always)]
    pub fn derive_vault_key_argon2id(
        &self,
        salt: &[u8],
        scratch_r: &mut [u64; 128],
        scratch_z: &mut [u64; 128],
        addr_blk: &mut [u64; 128],
        out_key: &mut [u8; 32],
    ) -> bool {
        hal_derive_vault_key_argon2id(
            self.slot,
            self.len,
            salt.as_ptr(),
            salt.len(),
            scratch_r,
            scratch_z,
            addr_blk,
            out_key,
        )
    }

    /// Zero-copy O(1) swap of two HAL secret slots (for 2-step blind bare-metal enrollment).
    #[inline(always)]
    pub fn swap_with(&mut self, other: &mut SecretLease) {
        core::mem::swap(&mut self.slot, &mut other.slot);
        core::mem::swap(&mut self.len, &mut other.len);
    }

    /// Constant-time equality check of two sealed `SecretLease` slots using Z3-proved `ct_eq_32`
    /// directly in place on static `SECRET_VAULT` slots (`0` stack copies, `0` bytes leave HAL!).
    #[inline(never)]
    pub fn eq_lease_ct(&self, other: &SecretLease) -> bool {
        unsafe {
            let ap = slot_base_ptr_fast(self.slot) as *const u8;
            let bp = slot_base_ptr_fast(other.slot) as *const u8;
            let lo = ct_eq_32(&*(ap as *const [u8; 32]), &*(bp as *const [u8; 32]));
            let hi = ct_eq_32(&*(ap.add(32) as *const [u8; 32]), &*(bp.add(32) as *const [u8; 32]));
            lo & hi & (self.len == other.len)
        }
    }

    /// Attempts to decode a 56-char Crockford Base32 256-bit Paper Recovery Key sealed in this
    /// lease and derive `KEK_rec = HMAC-SHA256(rk_256, "CreateOS-V4-Rec:" || salt || vault_id)`.
    /// Decodes directly from `SECRET_VAULT` (zero stack copy of input); scrubs temp key & stack!
    #[inline(never)]
    pub fn derive_recovery_kek_v4(
        &self,
        salt: &[u8; 32],
        vault_id: &[u8; 16],
        out_kek: &mut [u8; 32],
    ) -> bool {
        let slice = unsafe { core::slice::from_raw_parts(slot_base_ptr_fast(self.slot), self.len) };
        let ok = if let Some(mut rk) = nvme_rw_walled::decode_recovery_key_v4(slice) {
            *out_kek = nvme_rw_walled::derive_recovery_kek_v4(&rk, salt, vault_id);
            hal_explicit_zero(rk.as_mut_ptr(), rk.len());
            true
        } else {
            false
        };
        hal_scrub_stack_below();
        ok
    }
}

impl Drop for SecretLease {
    fn drop(&mut self) {
        self.scrub_now();
        unsafe { (&*SLOT_IN_USE.as_ptr().add(self.slot)).store(false, Ordering::Release); }
    }
}
