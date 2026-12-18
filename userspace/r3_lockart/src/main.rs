//! CreateOS Phase 18D — Unprivileged Ring-3 `Dom 2 (LockArt)` Entry Stub.
//!
//! Runs strictly at `CPL=3, CS=0x33` inside isolated KPTI `PML4[2]`:
//!   - `.text`  : `U_RX` (`R=1, W=0, X=1`)
//!   - `.rdata` : `U_RO + NX` (`R=1, W=0, X=0`)
//!   - `.bss`   : `U_RW + NX` (`R=1, W=1, X=0`, holds `STORM: LockStormState`)
//!   - `CMD_VA` : `0x0000_0100_0003_E000` (`U_RO + NX`, Ring-0 -> Ring-3 command words)
//!   - `OUT_VA` : `0x0000_0100_0008_0000` (`U_RW + NX`, `12` pages = `48 KiB` = `6,144 u64` cells)
//!
//! Zero keyboard/HID, zero secrets, zero framebuffer MMIO, zero NVMe, zero TPM!
#![no_std]
#![no_main]

mod storm;

use core::arch::asm;
use core::ffi::c_void;
use core::panic::PanicInfo;
use core::ptr;

const CMD_VA: usize = 0x0000_0100_0003_E000;
const OUT_VA: usize = 0x0000_0100_0008_0000;
const CODE_VA: usize = 0x0000_0100_0000_1000;

const CMD_RESET_RENDER: u32 = 0;
const CMD_STEP_RENDER: u32 = 1;
const CMD_PROBE_WX_FAULT: u32 = 2; // Deliberate Boot-A W^X self-test (MUST trap #PF err=7!)
const CMD_PROBE_RO_FAULT: u32 = 3; // Deliberate Boot-A U_RO cmd-page write test (MUST trap #PF err=7!)

static mut STORM: storm::LockStormState = storm::LockStormState::zeroed();

#[inline(always)]
unsafe fn sys_yield_beat(tick: u64, cells: u64) {
    asm!(
        "int 0x80",
        in("rax") 0u64,
        in("rdi") tick,
        in("rsi") cells,
        lateout("rax") _,
        lateout("rdi") _,
        lateout("rsi") _,
        options(nostack),
    );
}

#[no_mangle]
pub unsafe extern "C" fn lockart_entry() -> ! {
    let cmd_ptr = CMD_VA as *const u32;
    let out_cells = &mut *(OUT_VA as *mut [u64; storm::MAX_CELLS]);
    let st = &mut *ptr::addr_of_mut!(STORM);

    loop {
        let cmd = ptr::read_volatile(cmd_ptr.add(0));
        let sw = ptr::read_volatile(cmd_ptr.add(1));
        let sh = ptr::read_volatile(cmd_ptr.add(2));
        let seed = ptr::read_volatile(cmd_ptr.add(3));
        let is_hyp = ptr::read_volatile(cmd_ptr.add(4)) != 0;

        if cmd == CMD_PROBE_WX_FAULT {
            // Attempt illegal Ring-3 write into our own U_RX `.text` page -> hardware `#PF (err=7)`!
            ptr::write_volatile(CODE_VA as *mut u64, 0xDEAD_BEEF_CAFE_BABEu64);
        } else if cmd == CMD_PROBE_RO_FAULT {
            // Attempt illegal Ring-3 write into U_RO `CMD_VA` page -> hardware `#PF (err=7)`!
            ptr::write_volatile(CMD_VA as *mut u32, 0xBAD0_C0DEu32);
        } else if cmd == CMD_RESET_RENDER {
            st.reset(sw, sh, seed, is_hyp);
        } else if cmd == CMD_STEP_RENDER {
            st.step_frame(sw, sh);
        }

        let cells = st.render_grid(sw, sh, out_cells);
        sys_yield_beat(st.tick as u64, cells as u64);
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
