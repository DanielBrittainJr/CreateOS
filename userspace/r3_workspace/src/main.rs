//! CreateOS Phase 19A — Unprivileged Ring-3 `Dom 7 (Workspace Compositor)` Entry Stub.
//!
//! Runs strictly at `CPL=3, CS=0x33` inside isolated KPTI `PML4[7]` backed by its own
//! disjoint `512 KiB` (`128`-page) slice of the `8 MiB` physical RAM arena (`P=0` in VT-d):
//!   - `.text`  : `U_RX` (`R=1, W=0, X=1`)
//!   - `.rdata` : `U_RO + NX` (`R=1, W=0, X=0`, holds `10x18` 4-bit AA font & cursor bitmaps)
//!   - `.bss`   : `U_RW + NX` (`R=1, W=1, X=0`)
//!   - `CMD_VA` : `0x0000_0100_0003_E000` (`13` pages = `53,248 B` `U_RO + NX`, Ring-0 snapshot)
//!   - `OUT_VA` : `0x0000_0100_0008_0000` (`64` pages = `256 KiB` `U_RW + NX` = `65,536 u32` pixels)
//!
//! Zero framebuffer MMIO, zero keyboard/HID, zero secrets, zero TPM, zero NVMe!
#![no_std]
#![no_main]

mod glyphs;
mod render;

use core::arch::asm;
use core::ffi::c_void;
use core::panic::PanicInfo;
use core::ptr;

const CMD_VA: usize = 0x0000_0100_0003_E000;
const OUT_VA: usize = 0x0000_0100_0008_0000;
const CODE_VA: usize = 0x0000_0100_0000_1000;
const GUARD_VA: usize = 0x0000_0100_0000_0000;

const CMD_RENDER_BAND: u32 = 0;
const CMD_PROBE_WX_FAULT: u32 = 1;    // Deliberate W^X write to U_RX `.text` -> `#PF err=7`
const CMD_PROBE_RO_FAULT: u32 = 2;    // Deliberate write to U_RO `CMD_VA` -> `#PF err=7`
const CMD_PROBE_GUARD_FAULT: u32 = 3; // Deliberate write to P=0 guard page -> `#PF err=6`

#[inline(always)]
unsafe fn sys_yield_beat(pixels: u64, digest: u64) {
    asm!(
        "int 0x80",
        in("rax") 0u64,
        in("rdi") pixels,
        in("rsi") digest,
        lateout("rax") _,
        lateout("rdi") _,
        lateout("rsi") _,
        options(nostack),
    );
}

#[no_mangle]
pub unsafe extern "C" fn workspace_entry() -> ! {
    let cmd_bytes = core::slice::from_raw_parts(CMD_VA as *const u8, render::CMD_TOTAL_BYTES);
    let out_pixels = core::slice::from_raw_parts_mut(OUT_VA as *mut u32, render::OUT_MAX_PIXELS);

    loop {
        let cmd_op = ptr::read_volatile(CMD_VA as *const u32);
        if cmd_op == CMD_PROBE_WX_FAULT {
            ptr::write_volatile(CODE_VA as *mut u64, 0xDEAD_BEEF_CAFE_BABEu64);
        } else if cmd_op == CMD_PROBE_RO_FAULT {
            ptr::write_volatile(CMD_VA as *mut u32, 0xBAD0_C0DEu32);
        } else if cmd_op == CMD_PROBE_GUARD_FAULT {
            ptr::write_volatile(GUARD_VA as *mut u64, 0x1337_C0DEu64);
        } else if cmd_op == CMD_RENDER_BAND {
            let (px_count, digest) = render::render_workspace_band(cmd_bytes, out_pixels);
            sys_yield_beat(px_count as u64, digest as u64);
            continue;
        }
        sys_yield_beat(0, 0);
    }
}

#[no_mangle]
pub static _fltused: i32 = 0;

#[no_mangle]
pub unsafe extern "C" fn memset(dst: *mut c_void, val: i32, n: usize) -> *mut c_void {
    let p = dst as *mut u8;
    let mut i = 0usize;
    let b = val as u8;
    while i < n {
        ptr::write_volatile(p.add(i), b);
        i = i.wrapping_add(1);
    }
    dst
}

#[no_mangle]
pub unsafe extern "C" fn memcpy(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void {
    let d = dst as *mut u8;
    let s = src as *const u8;
    let mut i = 0usize;
    while i < n {
        ptr::write_volatile(d.add(i), ptr::read_volatile(s.add(i)));
        i = i.wrapping_add(1);
    }
    dst
}

#[no_mangle]
pub unsafe extern "C" fn memcmp(a: *const c_void, b: *const c_void, n: usize) -> i32 {
    let pa = a as *const u8;
    let pb = b as *const u8;
    let mut i = 0usize;
    while i < n {
        let va = ptr::read_volatile(pa.add(i));
        let vb = ptr::read_volatile(pb.add(i));
        if va != vb {
            return (va as i32) - (vb as i32);
        }
        i = i.wrapping_add(1);
    }
    0
}

#[no_mangle]
pub extern "C" fn __CxxFrameHandler3() -> ! {
    loop {
        unsafe { asm!("ud2", options(noreturn)) }
    }
}

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    loop {
        unsafe { asm!("ud2", options(noreturn)) }
    }
}
