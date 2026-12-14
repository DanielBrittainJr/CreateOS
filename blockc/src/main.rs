//! CreateOS Milestone 2 — `blockc` Verified Block Compiler CLI & Silicon Harness.
//!
//! Links directly against the Verus-verified `block_ir`, `validator`, and `block_emit`
//! crates (zero re-implementation!). Compiles pure mathematical `BlockIr` graphs,
//! validates emitted x86-64 bytes through the verified Ring-3 allowlist validator,
//! executes the real emitted machine code on Windows x64 silicon via W^X
//! `VirtualAlloc(PAGE_READWRITE)` -> `VirtualProtect(PAGE_EXECUTE_READ)` trampoline,
//! differentially verifies bit-for-bit against `block_ir::interp_block`, and runs an
//! honest multi-regime A/B silicon benchmark.

extern crate beat_pub;
extern crate block_emit;
extern crate block_emit_v1;
extern crate block_ir;
extern crate block_ir_v1;
extern crate block_ir_v2;
extern crate block_emit_v2_isa;
extern crate block_emit_v2_ops;
extern crate validator;
extern crate sha256;

mod ast;
mod cli;
mod lang_tests;
mod lexer;
mod lower;
mod lower_v1;
mod rewrite_v1;
mod bench_v1;
mod rung3;
mod kernel_blobs;
mod parser;
mod resolve;
mod run_v1;
mod span;
mod v1_tests;
mod v2_tests;
mod v2;
mod v3;

use block_emit::{
    compile_fused_adjacent_x86, emit_block_x86, emit_block_x86_with_plan, fallback_plan,
    plan_registers, validate_reg_plan, AllocLoc, EmittedBlock, RegId, RegPlan,
};
use block_ir::{
    blocks_equiv_after_opt, check_edit_needs_reverify, fuse_adjacent_in_beat, interp_block,
    optimize_block, BlockIr, ExprNode, FusionReject, IrReject, TableState, MAX_COLS, MAX_NODES,
    MAX_ROWS,
};
use std::env;
use std::ffi::c_void;
use std::fs;
use std::hint::black_box;
use std::process::Command;
use std::ptr;
use std::time::Instant;
use validator::{validate_block, ValidateErr, MAX_BLOCK_INSNS};

// ============================================================================
// Windows W^X Executable Page Mapping (isolated to host test/bench runner;
// verified crates remain 100% safe, 0 unsafe, 0 std!)
// ============================================================================

#[cfg(windows)]
mod win_exec {
    use super::*;

    const MEM_COMMIT: u32 = 0x1000;
    const MEM_RESERVE: u32 = 0x2000;
    const MEM_RELEASE: u32 = 0x8000;
    const PAGE_READONLY: u32 = 0x02;
    const PAGE_READWRITE: u32 = 0x04;
    const PAGE_EXECUTE_READ: u32 = 0x20;

    // Win64 MEMORY_BASIC_INFORMATION. The protection field is at byte 36.
    #[repr(C)]
    struct MemoryBasicInformation {
        base_address: *mut c_void,
        allocation_base: *mut c_void,
        allocation_protect: u32,
        partition_id: u16,
        region_size: usize,
        state: u32,
        protect: u32,
        kind: u32,
    }

    const _: () = assert!(std::mem::offset_of!(MemoryBasicInformation, protect) == 36);

    #[link(name = "kernel32")]
    extern "system" {
        fn VirtualAlloc(
            lp_address: *mut c_void,
            dw_size: usize,
            fl_allocation_type: u32,
            fl_protect: u32,
        ) -> *mut c_void;
        fn VirtualProtect(
            lp_address: *mut c_void,
            dw_size: usize,
            fl_new_protect: u32,
            lpfl_old_protect: *mut u32,
        ) -> i32;
        fn VirtualQuery(address: *const c_void, info: *mut MemoryBasicInformation, len: usize) -> usize;
        fn SetErrorMode(mode: u32) -> u32;
        fn VirtualFree(lp_address: *mut c_void, dw_size: usize, dw_free_type: u32) -> i32;
        fn GetCurrentProcess() -> *mut c_void;
        fn GetCurrentThread() -> *mut c_void;
        fn GetSystemCpuSetInformation(
            information: *mut c_void,
            capacity: u32,
            returned: *mut u32,
            process: *mut c_void,
            flags: u32,
        ) -> i32;
        fn SetThreadAffinityMask(h_thread: *mut c_void, dw_thread_affinity_mask: usize) -> usize;
        fn FlushInstructionCache(
            h_process: *mut c_void,
            lp_base_address: *const c_void,
            dw_size: usize,
        ) -> i32;
    }

    // WinNT.h SYSTEM_CPU_SET_INFORMATION, variable-sized records. Use only
    // group 0 on this single-group host, with no changes to process priority.
    pub fn pin_benchmark() -> Result<(u8, u8), String> {
        let mut len = 0u32;
        // SAFETY: Windows accepts a null buffer on the size query. The second
        // call receives aligned storage for at least the advertised byte count.
        let mut buf = unsafe {
            GetSystemCpuSetInformation(ptr::null_mut(), 0, &mut len, GetCurrentProcess(), 0);
            if len == 0 { return Err("CPU set size unavailable".into()); }
            let mut words = vec![0u64; (len as usize).div_ceil(8)];
            if GetSystemCpuSetInformation(words.as_mut_ptr().cast(), len, &mut len, GetCurrentProcess(), 0) == 0 {
                return Err("CPU set query failed".into());
            }
            words.into_iter().flat_map(u64::to_le_bytes).collect::<Vec<_>>()
        };
        buf.truncate(len as usize);
        let mut rest = buf.as_slice();
        let mut cpus = Vec::new();
        while rest.len() >= 8 {
            let size = u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize;
            if size < 8 || size > rest.len() { return Err("invalid CPU set record".into()); }
            let (info, tail) = rest.split_at(size);
            rest = tail;
            if size >= 20 && info[4..8] == [0; 4] && info[12..14] == [0; 2] {
                let (id, class, flags) = (info[14], info[18], info[19]);
                if id < 64 && flags & 9 == 0 && flags & 6 != 2 { cpus.push((class, id)); }
            }
        }
        cpus.sort_by_key(|&(class, id)| std::cmp::Reverse((class, id)));
        for (class, id) in cpus {
            // SAFETY: the mask refers to one enumerated logical processor.
            if unsafe { SetThreadAffinityMask(GetCurrentThread(), 1usize << id) } != 0 {
                return Ok((id, class));
            }
        }
        Err("no available CPU for the benchmark".into())
    }

    pub fn pin_to_pcore0() -> bool {
        unsafe { SetThreadAffinityMask(GetCurrentThread(), 1usize) != 0 }
    }

    pub type BlockFn = unsafe extern "win64" fn(*mut u64, usize);
    pub type V1BlockFn = unsafe extern "win64" fn(*const AttemptCtxV1, usize);

    // VirtualProtect reports the previous flags. Query the mapped page
    // afterwards so an unexpected protection always stops dispatch.
    fn protect_page(mem: *mut c_void, mode: u32) -> Result<(), String> {
        let mut old = 0;
        let mut info: MemoryBasicInformation = unsafe { std::mem::zeroed() };
        let size = std::mem::size_of_val(&info);
        unsafe {
            if VirtualProtect(mem, 4096, mode, &mut old) == 0 {
                return Err(format!("VirtualProtect({mode:#x}) failed: {}", std::io::Error::last_os_error()));
            }
            if VirtualQuery(mem, &mut info, size) != size {
                return Err(format!("VirtualQuery failed: {}", std::io::Error::last_os_error()));
            }
        }
        if info.protect != mode {
            return Err(format!("VirtualQuery returned protection {:#x}, expected {mode:#x}", info.protect));
        }
        Ok(())
    }

    // VirtualAlloc provides page alignment for both the data and the context.
    // A page can be refreshed only with an exclusive borrow between dispatches.
    struct DataPage(*mut c_void);

    impl DataPage {
        fn new() -> Result<Self, String> {
            let mem = unsafe {
                VirtualAlloc(ptr::null_mut(), 4096, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE)
            };
            if mem.is_null() {
                return Err("VirtualAlloc failed for v1 data page".into());
            }
            Ok(Self(mem))
        }

        fn replace<T>(&mut self, data: &[T]) -> Result<(), String> {
            let bytes = std::mem::size_of_val(data);
            if bytes > 4096 {
                return Err(format!("v1 data exceeds 4 KiB page: {bytes} bytes"));
            }
            protect_page(self.0, PAGE_READWRITE)?;
            // SAFETY: the exclusive page has room for the entire slice.
            // Copying raw bytes also preserves the context's alignment padding.
            unsafe {
                ptr::copy_nonoverlapping(data.as_ptr().cast::<u8>(), self.0.cast(), bytes);
            }
            protect_page(self.0, PAGE_READONLY)
        }
    }

    impl Drop for DataPage {
        fn drop(&mut self) {
            unsafe { VirtualFree(self.0, 0, MEM_RELEASE); }
        }
    }

    pub struct RoPageBuf {
        page: DataPage,
        len: usize,
    }

    impl RoPageBuf {
        pub fn from_i64_slice(data: &[i64]) -> Result<Self, String> {
            let mut buf = Self { page: DataPage::new()?, len: 0 };
            buf.replace(data)?;
            Ok(buf)
        }

        pub fn replace(&mut self, data: &[i64]) -> Result<(), String> {
            self.page.replace(data)?;
            self.len = data.len();
            Ok(())
        }

        pub fn as_ptr(&self) -> *const i64 {
            self.page.0.cast()
        }

        pub fn as_slice(&self) -> &[i64] {
            unsafe { std::slice::from_raw_parts(self.as_ptr(), self.len) }
        }
    }

    pub struct RoCtxPage {
        page: DataPage,
    }

    impl RoCtxPage {
        pub fn from_ctx(ctx: &AttemptCtxV1) -> Result<Self, String> {
            let mut page = Self { page: DataPage::new()? };
            page.refresh(ctx)?;
            Ok(page)
        }

        pub fn refresh(&mut self, ctx: &AttemptCtxV1) -> Result<(), String> {
            self.page.replace(std::slice::from_ref(ctx))
        }

        pub fn as_ref(&self) -> &AttemptCtxV1 {
            unsafe { &*self.page.0.cast::<AttemptCtxV1>() }
        }
    }

    // Isolated child only. No handler or probe is installed during normal dispatch.
    pub(super) mod ro_trap {
        use super::*;
        use std::sync::atomic::{AtomicUsize, Ordering};

        static EXPECTED_RO_ADDR: AtomicUsize = AtomicUsize::new(0);

        #[repr(C)]
        struct ExceptionPointers {
            record: *const ExceptionRecord,
            context: *mut c_void,
        }

        #[repr(C)]
        struct ExceptionRecord {
            code: u32,
            flags: u32,
            nested: *const ExceptionRecord,
            address: *mut c_void,
            number_parameters: u32,
            information: [usize; 15],
        }

        const _: () = assert!(std::mem::offset_of!(ExceptionRecord, information) == 32);

        #[link(name = "kernel32")]
        extern "system" {
            fn AddVectoredExceptionHandler(
                first: u32,
                handler: unsafe extern "system" fn(*mut ExceptionPointers) -> i32,
            ) -> *mut c_void;
            fn RemoveVectoredExceptionHandler(handle: *mut c_void) -> u32;
            fn ExitProcess(code: u32) -> !;
        }

        unsafe extern "system" fn on_exception(info: *mut ExceptionPointers) -> i32 {
            // Windows supplies a live EXCEPTION_RECORD. Read only populated
            // parameters. No formatting, allocation or unwinding in the VEH.
            unsafe {
                let record = (*info).record;
                if (*record).code == 0xc000_0005
                    && (*record).number_parameters >= 2
                    && (*record).information[0] == 1
                    && (*record).information[1] == EXPECTED_RO_ADDR.load(Ordering::Acquire)
                {
                    ExitProcess(0x524f_0001);
                }
            }
            0 // EXCEPTION_CONTINUE_SEARCH
        }

        pub fn run(args: &[String]) -> Result<(), String> {
            unsafe { SetErrorMode(0x0001 | 0x0002); }
            let refreshed = match args {
                [mode] if mode == "fresh" => false,
                [mode] if mode == "refreshed" => true,
                _ => return Err("expected __test-ro-trap fresh|refreshed".into()),
            };

            // Win64 leaf: mov qword ptr [rcx], 1; ret. The argument is an
            // integer address. Rust never dereferences the read-only target for a store.
            const STORE: [u8; 8] = [0x48, 0xc7, 0x01, 0x01, 0x00, 0x00, 0x00, 0xc3];
            let code = DataPage::new()?;
            unsafe { ptr::copy_nonoverlapping(STORE.as_ptr(), code.0.cast(), STORE.len()); }
            protect_page(code.0, PAGE_EXECUTE_READ)?;
            let probe: unsafe extern "win64" fn(usize) = unsafe {
                if FlushInstructionCache(GetCurrentProcess(), code.0, STORE.len()) == 0 {
                    return Err("FlushInstructionCache failed for RO probe".into());
                }
                std::mem::transmute(code.0)
            };

            // The very same code must first change a zero-filled writable page.
            let rw = DataPage::new()?;
            protect_page(rw.0, PAGE_READWRITE)?;
            unsafe {
                probe(rw.0 as usize);
                if rw.0.cast::<u64>().read() != 1 {
                    return Err("probe failed to write the writable control page".into());
                }
            }

            let mut page = RoPageBuf::from_i64_slice(&[7])?;
            if refreshed {
                page.replace(&[9, 10])?;
            }
            let addr = page.as_ptr() as usize;
            EXPECTED_RO_ADDR.store(addr, Ordering::Release);
            unsafe {
                let handle = AddVectoredExceptionHandler(1, on_exception);
                if handle.is_null() {
                    return Err("AddVectoredExceptionHandler failed for RO probe".into());
                }
                probe(addr);
                RemoveVectoredExceptionHandler(handle);
            }
            Err("write to PAGE_READONLY unexpectedly succeeded".into())
        }
    }

    /// Page-aligned Read-Only `AttemptCtx` passed in `RCX` to compiled Ring-3 IR v1 blocks
    /// (exact byte layout proven in `verified/block_emit_v1.rs`: `region_ptrs[0..16]` at
    /// `0..128`, `scalar_out_ptr` at offset `128`).
    ///
    /// Host Win64 Trampoline ABI Qualification:
    ///   - Emitted blocks are verified scalar-only (`!uses_avx2`), leaf routines with zero nested
    ///     `call` instructions, zero callee-saved register clobbers (volatile `RAX/RCX/R8/R9/R10/R11`
    ///     only), and balanced `sub rsp, 304` / `add rsp, 304` preserving entry `RSP`.
    ///   - Because the emitted body never invokes Win64 callees or aligned SSE/AVX instructions
    ///     and never raises unwindable exceptions, it does not register a Windows `.pdata` SEH
    ///     unwind table or re-align `RSP` by an extra 8 bytes on entry.
    #[repr(C, align(4096))]
    pub struct AttemptCtxV1 {
        pub region_ptrs: [u64; block_ir_v1::MAX_REGIONS],
        pub scalar_out_ptr: u64,
    }

    /// The test caller owns every region and the scalar page through return.
    /// Only trusted test-generated op streams may be dispatched here.
    pub unsafe fn execute_v2(chunk: &block_emit_v2_isa::Chunk, ctx: &crate::v2_tests::AttemptCtxV1L)
        -> Result<(), String>
    {
        if chunk.count() != chunk.report().insn_count {
            return Err("V2 instruction count mismatch".into());
        }
        unsafe { execute_v2_bytes(chunk.as_bytes(), &chunk.report(), ctx) }
    }

    /// As above, only for compiler-owned code and live disjoint host fixtures.
    pub unsafe fn execute_v2_bytes(bytes: &[u8], expected: &validator::BlockReport,
        ctx: &crate::v2_tests::AttemptCtxV1L) -> Result<(), String>
    {
        let report = validate_block(bytes, 512).map_err(|e| fmt_val_err(e).to_string())?;
        if report.uses_avx2 || report.byte_len != bytes.len() || report != *expected
            || !report.sha256.eq_digest(&expected.sha256) || !bytes.ends_with(&[15, 11])
            || !(2..=4096).contains(&bytes.len()) {
            return Err("V2 block failed independent validation".into());
        }
        unsafe { run_fixture(bytes,ctx) }
    }

    // Caller owns all referenced allocations until return. Only locally
    // emitted and independently validated fixtures may use this trampoline.
    pub unsafe fn execute_v3(bytes:&[u8],ctx:&[u64;65])->Result<(),String>{
        let r=validator_v2::validate_block_v2(bytes,512).map_err(|_|"V3 admission")?;
        if r.byte_len!=bytes.len() || !bytes.ends_with(&[15,11]) || bytes.len()>4096 {
            return Err("V3 fixture shape".into());
        }
        unsafe { run_fixture(bytes,ctx) }
    }

    unsafe fn run_fixture<T>(bytes:&[u8],ctx:&T)->Result<(),String>{
        let mut arg = DataPage::new()?;
        arg.replace(std::slice::from_ref(ctx))?;
        let page = DataPage::new()?;
        // Same leaf trampoline as V1. Only the exit trap changes in this copy.
        unsafe {
            let dst = page.0.cast::<u8>();
            ptr::copy_nonoverlapping(bytes.as_ptr(), dst, bytes.len() - 2);
            dst.add(bytes.len() - 2).write(0xc3);
            protect_page(page.0, PAGE_EXECUTE_READ)?;
            if FlushInstructionCache(GetCurrentProcess(), page.0, bytes.len() - 1) == 0 {
                return Err("V2 FlushInstructionCache failed".into());
            }
            let call: unsafe extern "win64" fn(*const T, u64)
                = std::mem::transmute(page.0);
            call(arg.0.cast(), 0xfeed_f00d_dead_beef);
        }
        Ok(())
    }

    pub struct ExecV1Block {
        ptr: *mut c_void,
        func: V1BlockFn,
        pub ring3_bytes: usize,
        pub insn_count: usize,
    }

    impl ExecV1Block {
        /// Validates `eb` through `validator::validate_block`, verifies exact length, insn count,
        /// digest, SHA-256, scalar-only (`!uses_avx2`), and trailing Ring-3 `0F 0B` (`ud2`), then
        /// maps an executable W^X host 4 KiB page swapping the final 2-byte `ud2` for 1-byte `ret`.
        pub fn from_emitted(eb: &block_emit_v1::EmittedV1Block) -> Result<Self, String> {
            let bytes = eb.as_bytes();
            let report = validate_block(bytes, MAX_BLOCK_INSNS)
                .map_err(|e| format!("validator rejected emitted v1 block: {}", fmt_val_err(e)))?;

            if report.byte_len != eb.len() {
                return Err(format!("v1 byte_len mismatch: report={} eb={}", report.byte_len, eb.len()));
            }
            if report.insn_count != eb.insn_count() {
                return Err(format!("v1 insn_count mismatch: report={} eb={}", report.insn_count, eb.insn_count()));
            }
            if report.digest != eb.digest() {
                return Err(format!("v1 digest mismatch: report={:#018x} eb={:#018x}", report.digest, eb.digest()));
            }
            if !report.sha256.eq_digest(&eb.sha256()) {
                return Err("v1 sha256 mismatch vs validator report".into());
            }
            if report.uses_avx2 {
                return Err("unexpected AVX2 flag on Ring-3 v1 scalar block".into());
            }
            if bytes.len() < 2 || bytes[bytes.len() - 2] != 0x0F || bytes[bytes.len() - 1] != 0x0B {
                return Err("emitted v1 block does not end with Ring-3 ud2 (0F 0B)".into());
            }
            if std::mem::offset_of!(AttemptCtxV1, region_ptrs) != 0
                || std::mem::offset_of!(AttemptCtxV1, scalar_out_ptr)
                    != block_emit_v1::ATTEMPT_CTX_SCALAR_OUT_OFF as usize
            {
                return Err("AttemptCtxV1 ABI layout mismatch".into());
            }

            let host_len = bytes.len() - 1;
            let alloc_size = 4096usize;
            if host_len > alloc_size {
                return Err(format!("emitted v1 block too large for 4KB page: {host_len}"));
            }

            unsafe {
                let mem = VirtualAlloc(
                    ptr::null_mut(),
                    alloc_size,
                    MEM_COMMIT | MEM_RESERVE,
                    PAGE_READWRITE,
                );
                if mem.is_null() {
                    return Err("VirtualAlloc(PAGE_READWRITE) failed for v1 block".into());
                }
                let dst = mem as *mut u8;
                ptr::copy_nonoverlapping(bytes.as_ptr(), dst, bytes.len() - 2);
                *dst.add(bytes.len() - 2) = 0xC3; // ret

                if let Err(err) = protect_page(mem, PAGE_EXECUTE_READ) {
                    VirtualFree(mem, 0, MEM_RELEASE);
                    return Err(err);
                }
                if FlushInstructionCache(GetCurrentProcess(), mem, host_len) == 0 {
                    VirtualFree(mem, 0, MEM_RELEASE);
                    return Err("FlushInstructionCache failed for v1 block".into());
                }

                let func: V1BlockFn = std::mem::transmute(mem);
                Ok(Self {
                    ptr: mem,
                    func,
                    ring3_bytes: bytes.len(),
                    insn_count: report.insn_count,
                })
            }
        }

        #[inline(always)]
        pub unsafe fn call_raw(&self, ctx: &AttemptCtxV1, nrows: usize) {
            (self.func)(ctx as *const AttemptCtxV1, nrows);
        }
    }

    impl Drop for ExecV1Block {
        fn drop(&mut self) {
            unsafe {
                let _ = VirtualFree(self.ptr, 0, MEM_RELEASE);
            }
        }
    }

    pub struct ExecBlock {
        ptr: *mut c_void,
        func: BlockFn,
        pub ring3_bytes: usize,
        pub insn_count: usize,
    }

    impl ExecBlock {
        /// Validates `eb` through the verified `validator::validate_block`, verifies the
        /// trailing `0F 0B` (`ud2`) Ring-3 exit trap, and maps an executable W^X host page
        /// containing the exact emitted prologue + loop + ALU body + epilogue with the
        /// final 2-byte Ring-3 `#UD` trap replaced by a 1-byte host `ret` (`0xC3`).
        pub fn from_emitted(eb: &EmittedBlock) -> Result<Self, String> {
            let bytes = eb.as_bytes();
            let report = validate_block(bytes, MAX_BLOCK_INSNS)
                .map_err(|e| format!("validator rejected emitted block: {}", fmt_val_err(e)))?;

            if report.byte_len != eb.len() {
                return Err(format!(
                    "byte_len mismatch: report={} eb={}",
                    report.byte_len,
                    eb.len()
                ));
            }
            if report.insn_count != eb.insn_count() {
                return Err(format!(
                    "insn_count mismatch: report={} eb={}",
                    report.insn_count,
                    eb.insn_count()
                ));
            }
            if report.digest != eb.digest() {
                return Err(format!(
                    "digest mismatch: report={:#018x} eb={:#018x}",
                    report.digest,
                    eb.digest()
                ));
            }
            if report.uses_avx2 {
                return Err("unexpected AVX2 flag on scalar block".into());
            }
            if bytes.len() < 2 || bytes[bytes.len() - 2] != 0x0F || bytes[bytes.len() - 1] != 0x0B {
                return Err("emitted block does not end with Ring-3 ud2 (0F 0B)".into());
            }

            let host_len = bytes.len() - 1; // drop 2-byte ud2, append 1-byte ret (0xC3)
            let alloc_size = 4096usize;
            if host_len > alloc_size {
                return Err(format!("emitted block too large for 4KB page: {host_len}"));
            }

            unsafe {
                let mem = VirtualAlloc(
                    ptr::null_mut(),
                    alloc_size,
                    MEM_COMMIT | MEM_RESERVE,
                    PAGE_READWRITE,
                );
                if mem.is_null() {
                    return Err("VirtualAlloc(PAGE_READWRITE) failed".into());
                }
                let dst = mem as *mut u8;
                ptr::copy_nonoverlapping(bytes.as_ptr(), dst, bytes.len() - 2);
                *dst.add(bytes.len() - 2) = 0xC3; // ret

                let mut old_prot: u32 = 0;
                if VirtualProtect(mem, alloc_size, PAGE_EXECUTE_READ, &mut old_prot) == 0 {
                    VirtualFree(mem, 0, MEM_RELEASE);
                    return Err("VirtualProtect(PAGE_EXECUTE_READ) failed".into());
                }
                if FlushInstructionCache(GetCurrentProcess(), mem, host_len) == 0 {
                    VirtualFree(mem, 0, MEM_RELEASE);
                    return Err("FlushInstructionCache failed".into());
                }

                let func: BlockFn = std::mem::transmute(mem);
                Ok(Self {
                    ptr: mem,
                    func,
                    ring3_bytes: bytes.len(),
                    insn_count: report.insn_count,
                })
            }
        }

        #[inline(always)]
        pub fn call(&self, table: &mut [[u64; MAX_ROWS]; MAX_COLS], nrows: usize) {
            assert!(nrows <= MAX_ROWS);
            unsafe {
                (self.func)(table.as_mut_ptr() as *mut u64, nrows);
            }
        }
    }

    impl Drop for ExecBlock {
        fn drop(&mut self) {
            unsafe {
                let _ = VirtualFree(self.ptr, 0, MEM_RELEASE);
            }
        }
    }
}

#[cfg(not(windows))]
compile_error!("blockc host silicon runner targets Windows x86-64");

use win_exec::ExecBlock;
pub(crate) use win_exec::{AttemptCtxV1, ExecV1Block, RoCtxPage, RoPageBuf};

// ============================================================================
// Formatting & IR Builders
// ============================================================================

fn fmt_val_err(e: ValidateErr) -> &'static str {
    match e {
        ValidateErr::Empty => "Empty",
        ValidateErr::TooLarge => "TooLarge",
        ValidateErr::BudgetZero => "BudgetZero",
        ValidateErr::BudgetTooLarge => "BudgetTooLarge",
        ValidateErr::TooManyInsns => "TooManyInsns",
        ValidateErr::DisallowedInsn => "DisallowedInsn",
        ValidateErr::InvalidBranchTarget => "InvalidBranchTarget",
        ValidateErr::MissingTerminator => "MissingTerminator",
        ValidateErr::Avx2Disabled => "Avx2Disabled",
        ValidateErr::VersionOverflow => "VersionOverflow",
    }
}

fn fmt_ir_reject(e: IrReject) -> &'static str {
    match e {
        IrReject::EmptyOrOverflowNodes => "EmptyOrOverflowNodes",
        IrReject::InvalidWriteCol => "InvalidWriteCol",
        IrReject::ReadWriteOverlap => "ReadWriteOverlap",
        IrReject::UnauthorizedFootprint => "UnauthorizedFootprint",
        IrReject::InvalidNodeRef => "InvalidNodeRef",
        IrReject::UnauthorizedReadCol => "UnauthorizedReadCol",
        IrReject::InvalidShiftImm => "InvalidShiftImm",
    }
}

fn fmt_fusion_reject(e: FusionReject) -> &'static str {
    match e {
        FusionReject::DomainMismatch => "DomainMismatch",
        FusionReject::CapMismatch => "CapMismatch",
        FusionReject::WriteColCollision => "WriteColCollision",
        FusionReject::NotDataDependent => "NotDataDependent",
        FusionReject::IntermediateObserved => "IntermediateObserved",
        FusionReject::SelfCycleReadWrite => "SelfCycleReadWrite",
        FusionReject::NodeCapacityExceeded => "NodeCapacityExceeded",
        FusionReject::InvalidBeatIndex => "InvalidBeatIndex",
    }
}

fn fmt_node(n: ExprNode) -> String {
    match n {
        ExprNode::Const(v) => format!("Const({v:#x})"),
        ExprNode::ReadCol(c) => format!("ReadCol({c})"),
        ExprNode::Add(a, b) => format!("Add(%{a}, %{b})"),
        ExprNode::Sub(a, b) => format!("Sub(%{a}, %{b})"),
        ExprNode::Mul(a, b) => format!("Mul(%{a}, %{b})"),
        ExprNode::Xor(a, b) => format!("Xor(%{a}, %{b})"),
        ExprNode::And(a, b) => format!("And(%{a}, %{b})"),
        ExprNode::Or(a, b) => format!("Or(%{a}, %{b})"),
        ExprNode::Shl(a, imm) => format!("Shl(%{a}, {imm})"),
        ExprNode::Shr(a, imm) => format!("Shr(%{a}, {imm})"),
        ExprNode::Sar(a, imm) => format!("Sar(%{a}, {imm})"),
        ExprNode::Eq(a, b) => format!("Eq(%{a}, %{b})"),
        ExprNode::Lt(a, b) => format!("Lt(%{a}, %{b})"),
        ExprNode::Slt(a, b) => format!("Slt(%{a}, %{b})"),
        ExprNode::Select(c, t, f) => format!("Select(%{c}, %{t}, %{f})"),
    }
}

fn make_block(
    list: &[ExprNode],
    read_mask: u8,
    write_col: u8,
    domain_id: u8,
    cap_mask: u8,
) -> Result<BlockIr, IrReject> {
    let mut nodes = [ExprNode::Const(0); MAX_NODES];
    for (i, &n) in list.iter().enumerate() {
        if i < MAX_NODES {
            nodes[i] = n;
        }
    }
    BlockIr::new(nodes, list.len(), read_mask, write_col, domain_id, cap_mask)
}

fn print_block_ir(label: &str, b: &BlockIr) {
    println!(
        "  [{label}] nodes={} read_mask={:#04x} write_col={} domain={} cap={:#04x}",
        b.node_count(),
        b.read_mask(),
        b.write_col(),
        b.domain_id(),
        b.cap_mask()
    );
    for i in 0..b.node_count() {
        if let Some(n) = b.node_at(i) {
            println!("    %{i:02} = {}", fmt_node(n));
        }
    }
}

// ============================================================================
// Guarded 4096-byte Table + Deterministic Edge-Case Generator
// ============================================================================

const CANARY: u64 = 0xA55A_5AA5_C33C_3CC3;

#[repr(C, align(64))]
struct GuardedTable {
    pre_guard: [u64; 8],
    cols: [[u64; MAX_ROWS]; MAX_COLS],
    post_guard: [u64; 8],
}

impl GuardedTable {
    pub(crate) fn new_zeroed() -> Self {
        Self {
            pre_guard: [CANARY; 8],
            cols: [[0u64; MAX_ROWS]; MAX_COLS],
            post_guard: [CANARY; 8],
        }
    }

    fn new_seeded(seed: u64) -> Self {
        let mut t = Self {
            pre_guard: [CANARY; 8],
            cols: [[0u64; MAX_ROWS]; MAX_COLS],
            post_guard: [CANARY; 8],
        };
        let edge_vals: [u64; 12] = [
            0,
            1,
            2,
            3,
            7,
            u64::MAX,
            u64::MAX - 1,
            0x8000_0000_0000_0000,
            0x7FFF_FFFF_FFFF_FFFF,
            0xFFFF_FFFF_0000_0000,
            0x0000_0000_FFFF_FFFF,
            0xDEAD_BEEF_CAFE_BABE,
        ];
        let mut x = seed ^ 0x9E37_79B9_7F4A_7C15;
        for c in 0..MAX_COLS {
            for r in 0..MAX_ROWS {
                if r < edge_vals.len() {
                    t.cols[c][r] = edge_vals[(r + c) % edge_vals.len()];
                } else {
                    // xorshift64*
                    x ^= x >> 12;
                    x ^= x << 25;
                    x ^= x >> 27;
                    t.cols[c][r] = x.wrapping_mul(0x2545_F491_4F6C_DD1D);
                }
            }
        }
        t
    }

    fn check_guards(&self) -> Result<(), String> {
        for (i, &v) in self.pre_guard.iter().enumerate() {
            if v != CANARY {
                return Err(format!("pre-guard canary[{i}] corrupted: {v:#018x}"));
            }
        }
        for (i, &v) in self.post_guard.iter().enumerate() {
            if v != CANARY {
                return Err(format!("post-guard canary[{i}] corrupted: {v:#018x}"));
            }
        }
        Ok(())
    }

    fn to_verified_table(&self, nrows: usize) -> TableState {
        let mut ts = TableState::new(nrows).expect("nrows <= 64");
        for c in 0..MAX_COLS {
            for r in 0..MAX_ROWS {
                assert!(ts.set(c, r, self.cols[c][r]));
            }
        }
        ts
    }
}

fn diff_check_single(name: &str, b: &BlockIr, nrows: usize, seed: u64) -> Result<ExecBlock, String> {
    let eb = emit_block_x86(b);
    diff_check_emitted(name, b, &eb, nrows, seed)
}

fn diff_check_emitted(
    name: &str,
    b: &BlockIr,
    eb: &EmittedBlock,
    nrows: usize,
    seed: u64,
) -> Result<ExecBlock, String> {
    let exec = ExecBlock::from_emitted(eb)?;

    let mut hw = GuardedTable::new_seeded(seed);
    let orig = hw.cols;
    let mut ref_ts = hw.to_verified_table(nrows);

    // 1. Run verified Verus interpreter
    let _ops = interp_block(b, &mut ref_ts);

    // 2. Run REAL emitted x86-64 machine code on live CPU
    exec.call(&mut hw.cols, nrows);

    // 3. Check guard canaries (zero out-of-bounds stores!)
    hw.check_guards()?;

    // 4. Check bit-for-bit equality across ALL 8 cols x 64 rows
    let wcol = b.write_col() as usize;
    for c in 0..MAX_COLS {
        for r in 0..MAX_ROWS {
            let got = hw.cols[c][r];
            let exp = ref_ts.get(c, r).unwrap();
            if got != exp {
                return Err(format!(
                    "[{name} nrows={nrows}] MISMATCH col={c} row={r}: hw={got:#018x} interp={exp:#018x}"
                ));
            }
            if c != wcol && got != orig[c][r] {
                return Err(format!(
                    "[{name} nrows={nrows}] FRAME VIOLATION col={c} != write_col={wcol} modified!"
                ));
            }
            if r >= nrows && got != orig[c][r] {
                return Err(format!(
                    "[{name} nrows={nrows}] OOB ROW VIOLATION row={r} >= nrows modified!"
                ));
            }
        }
    }
    Ok(exec)
}

// ============================================================================
// Standard Benchmark & Test Pipelines
// ============================================================================

/// Workload 1: Algebraic + Boolean redundancies + adjacent beat fusion.
///   A: col1 = (((col0 + 3) + 7) * 1) ^ 0
///   B: col2 = ((col1 * 3) + (col3 & !0)) ^ (col3 ^ col3)
fn build_workload1() -> (BlockIr, BlockIr) {
    let a = make_block(
        &[
            ExprNode::ReadCol(0),        // %0 = col0
            ExprNode::Const(3),          // %1 = 3
            ExprNode::Add(0, 1),         // %2 = col0 + 3
            ExprNode::Const(7),          // %3 = 7
            ExprNode::Add(2, 3),         // %4 = (col0 + 3) + 7
            ExprNode::Const(1),          // %5 = 1
            ExprNode::Mul(4, 5),         // %6 = ((col0 + 3) + 7) * 1
            ExprNode::Const(0),          // %7 = 0
            ExprNode::Xor(6, 7),         // %8 = (((col0 + 3) + 7) * 1) ^ 0
        ],
        0b0000_0001, // reads col0
        1,           // writes col1
        1,
        0b0000_1111,
    )
    .ok().expect("workload1 A wf");

    let b = make_block(
        &[
            ExprNode::ReadCol(1),        // %0 = col1
            ExprNode::Const(3),          // %1 = 3
            ExprNode::Mul(0, 1),         // %2 = col1 * 3
            ExprNode::ReadCol(3),        // %3 = col3
            ExprNode::Const(u64::MAX),   // %4 = !0
            ExprNode::And(3, 4),         // %5 = col3 & !0
            ExprNode::Add(2, 5),         // %6 = (col1 * 3) + (col3 & !0)
            ExprNode::Xor(3, 3),         // %7 = col3 ^ col3  (== 0!)
            ExprNode::Xor(6, 7),         // %8 = %6 ^ 0
        ],
        0b0000_1010, // reads col1, col3
        2,           // writes col2
        1,
        0b0000_1111,
    )
    .ok().expect("workload1 B wf");

    (a, b)
}

/// Workload 2: Already-minimal blocks (ZERO algebraic fluff — pure fusion isolation!).
///   A: col1 = (col0 * 5) + 17
///   B: col2 = (col1 ^ col3) + col4
fn build_workload2() -> (BlockIr, BlockIr) {
    let a = make_block(
        &[
            ExprNode::ReadCol(0), // %0 = col0
            ExprNode::Const(5),   // %1 = 5
            ExprNode::Mul(0, 1),  // %2 = col0 * 5
            ExprNode::Const(17),  // %3 = 17
            ExprNode::Add(2, 3),  // %4 = (col0 * 5) + 17
        ],
        0b0000_0001, // reads col0
        1,           // writes col1
        1,
        0b0001_1111,
    )
    .ok().expect("workload2 A wf");

    let b = make_block(
        &[
            ExprNode::ReadCol(1), // %0 = col1
            ExprNode::ReadCol(3), // %1 = col3
            ExprNode::Xor(0, 1),  // %2 = col1 ^ col3
            ExprNode::ReadCol(4), // %3 = col4
            ExprNode::Add(2, 3),  // %4 = (col1 ^ col3) + col4
        ],
        0b0001_1010, // reads col1, col3, col4
        2,           // writes col2
        1,
        0b0001_1111,
    )
    .ok().expect("workload2 B wf");

    (a, b)
}

// ============================================================================
// Subcommand 1: `verify` — Exhaustive Live Silicon Differential Verification
// ============================================================================

fn cmd_verify() -> Result<(), String> {
    v2_tests::run()?;
    v2::verify()?;
    v3::verify(true)?;
    for mode in [false, true] {
        if !block_ir_v2::lemma_ir_v2_non_vacuous_grid(mode)
            || !block_ir_v2::lemma_ir_v2_non_vacuous_oob(mode)
        {
            return Err(format!("IR V2 grid or invalid target failed, mode={mode}"));
        }
    }
    if !block_ir_v2::lemma_ir_v2_non_vacuous_compact()
        || !block_ir_v2::lemma_ir_v2_non_vacuous_scan()
        || !block_ir_v2::lemma_ir_v2_non_vacuous_short_val()
    {
        return Err("IR V2 compaction, prefix scan or short value failed".into());
    }
    println!("[PASS] IR V2 host witnesses 4096/256/0, uniform and clustered slots, OOB/empty, Compact, Scan, short val");
    println!("=== [blockc verify] Live x86-64 Silicon Differential & Negative Verification ===");

    // 1. All 6 ops + Const + ReadCol + wrapping edge stress
    let all_ops = make_block(
        &[
            ExprNode::ReadCol(0),                   // %0 = col0
            ExprNode::ReadCol(1),                   // %1 = col1
            ExprNode::Add(0, 1),                    // %2 = col0 + col1 (wrapping)
            ExprNode::Sub(2, 0),                    // %3 = (col0 + col1) - col0
            ExprNode::Const(0x1234_5678_9ABC_DEF1), // %4 = 64-bit imm
            ExprNode::Mul(3, 4),                    // %5 = %3 * imm64 (wrapping)
            ExprNode::ReadCol(2),                   // %6 = col2
            ExprNode::Xor(5, 6),                    // %7 = %5 ^ col2
            ExprNode::ReadCol(3),                   // %8 = col3
            ExprNode::And(7, 8),                    // %9 = %7 & col3
            ExprNode::ReadCol(4),                   // %10 = col4
            ExprNode::Or(9, 10),                    // %11 = %9 | col4
        ],
        0b0001_1111, // reads cols 0..=4
        7,           // writes col7
        2,
        0b1001_1111,
    )
    .map_err(|e| format!("all_ops build failed: {}", fmt_ir_reject(e)))?;

    let const_only = make_block(
        &[ExprNode::Const(0xFEED_FACE_DEAD_BEEF)],
        0,
        5,
        1,
        1u8 << 5,
    )
    .map_err(|e| format!("const_only failed: {}", fmt_ir_reject(e)))?;

    let sub_wrap = make_block(
        &[
            ExprNode::ReadCol(0),
            ExprNode::ReadCol(1),
            ExprNode::Sub(0, 1),
            ExprNode::Mul(2, 2),
        ],
        0b0011,
        6,
        1,
        0b0100_0011,
    )
    .map_err(|e| format!("sub_wrap failed: {}", fmt_ir_reject(e)))?;

    // Full MAX_NODES = 32 chain (exercises stack slot 31, disp32 = 248 > 127)
    let mut nodes32: Vec<ExprNode> = Vec::with_capacity(MAX_NODES);
    nodes32.push(ExprNode::ReadCol(0));
    nodes32.push(ExprNode::ReadCol(1));
    nodes32.push(ExprNode::Const(0x9E37_79B9_7F4A_7C15));
    for i in 3..MAX_NODES {
        let a = (i - 1) as u8;
        let b = (i - 2) as u8;
        let nd = match i % 5 {
            0 => ExprNode::Add(a, b),
            1 => ExprNode::Xor(a, b),
            2 => ExprNode::Sub(a, b),
            3 => ExprNode::Or(a, b),
            _ => ExprNode::Mul(a, 2),
        };
        nodes32.push(nd);
    }
    let max32 = make_block(&nodes32, 0b0011, 7, 1, 0b1000_0011)
        .map_err(|e| format!("max32 failed: {}", fmt_ir_reject(e)))?;

    let (w1_a, w1_b) = build_workload1();
    let w1_opt_a = optimize_block(&w1_a);
    let w1_opt_b = optimize_block(&w1_b);
    let (w1_fused, eb_w1_compiled) = compile_fused_adjacent_x86(&[w1_a, w1_b], 0, 1u8 << 2, 0)
        .map_err(|e| format!("w1 compile_fused_adjacent_x86 failed: {}", fmt_fusion_reject(e)))?;
    assert_eq!(eb_w1_compiled.as_bytes(), emit_block_x86(&w1_fused).as_bytes());

    let (w2_a, w2_b) = build_workload2();
    let (w2_fused, eb_w2_compiled) = compile_fused_adjacent_x86(&[w2_a, w2_b], 0, 1u8 << 2, 0)
        .map_err(|e| format!("w2 compile_fused_adjacent_x86 failed: {}", fmt_fusion_reject(e)))?;
    assert_eq!(eb_w2_compiled.as_bytes(), emit_block_x86(&w2_fused).as_bytes());

    let cases: [(&str, &BlockIr); 9] = [
        ("all_6_ops_imm64", &all_ops),
        ("const_only", &const_only),
        ("sub_mul_wrap", &sub_wrap),
        ("max32_slot31_disp248", &max32),
        ("w1_a_unopt", &w1_a),
        ("w1_opt_a", &w1_opt_a),
        ("w1_fused_ab", &w1_fused),
        ("w2_a_min", &w2_a),
        ("w2_fused_ab", &w2_fused),
    ];

    let mut total_hw_runs = 0usize;
    for (name, blk) in cases {
        for &nrows in &[0usize, 1, 7, 63, 64] {
            let seed = (nrows as u64).wrapping_mul(0x517C_C1B7_2722_0A95) ^ (total_hw_runs as u64);
            let _ = diff_check_single(name, blk, nrows, seed)?;
            total_hw_runs += 1;
        }
    }
    println!(
        "  [PASS] {total_hw_runs}/{} live x86-64 hardware runs matched block_ir::interp_block bit-for-bit (0 canary/frame/OOB violations).",
        cases.len() * 5
    );

    // 2. Algebraic optimization equivalence on live silicon
    assert!(blocks_equiv_after_opt(&w1_a, &w1_opt_a));
    assert!(blocks_equiv_after_opt(&w1_b, &w1_opt_b));
    let ex_a = ExecBlock::from_emitted(&emit_block_x86(&w1_a))?;
    let ex_opt_a = ExecBlock::from_emitted(&emit_block_x86(&w1_opt_a))?;
    let mut t1 = GuardedTable::new_seeded(0x1111);
    let mut t2 = GuardedTable::new_seeded(0x1111);
    ex_a.call(&mut t1.cols, 64);
    ex_opt_a.call(&mut t2.cols, 64);
    assert_eq!(t1.cols, t2.cols, "opt(A) hardware output diverged from A");
    println!(
        "  [PASS] optimize_block equivalence: w1_a ({} nodes, {}B) -> w1_opt_a ({} nodes, {}B), bit-identical on silicon.",
        w1_a.node_count(),
        ex_a.ring3_bytes,
        w1_opt_a.node_count(),
        ex_opt_a.ring3_bytes
    );

    // 3. Multi-beat observational equivalence on live silicon: [A, B] vs [fused(A, B)]
    let ex_w1_b = ExecBlock::from_emitted(&emit_block_x86(&w1_b))?;
    let ex_w1_f = ExecBlock::from_emitted(&emit_block_x86(&w1_fused))?;
    for &beats in &[1usize, 3, 5] {
        let mut sep = GuardedTable::new_seeded(0x2222 + beats as u64);
        let mut fus = GuardedTable::new_seeded(0x2222 + beats as u64);
        for _ in 0..beats {
            ex_a.call(&mut sep.cols, 64);
            ex_w1_b.call(&mut sep.cols, 64);
            ex_w1_f.call(&mut fus.cols, 64);
        }
        for c in 0..MAX_COLS {
            if c == w1_a.write_col() as usize {
                continue; // private dead intermediate col1
            }
            if sep.cols[c] != fus.cols[c] {
                return Err(format!(
                    "multi-beat ({beats} beats) fusion divergence on observable col {c}!"
                ));
            }
        }
    }
    println!(
        "  [PASS] Multi-beat observational equivalence (1/3/5 beats) on live silicon: all 7 observable cols bit-identical."
    );

    // 4. Verified incremental edit-impact check (check_edit_needs_reverify)
    let must_same = check_edit_needs_reverify(&w1_b, &w1_a, &w1_opt_a);
    assert!(!must_same, "semantically equivalent edit should early-cutoff (false)");
    let w1_a_changed = make_block(
        &[
            ExprNode::ReadCol(0),
            ExprNode::Const(11), // changes constant so consumer output differs!
            ExprNode::Add(0, 1),
        ],
        0b0001,
        1,
        1,
        0b1111,
    )
    .ok().expect("w1_a_changed wf");
    let must_diff = check_edit_needs_reverify(&w1_b, &w1_a, &w1_a_changed);
    assert!(must_diff, "semantically changed upstream edit MUST require reverify (true)");
    println!("  [PASS] check_edit_needs_reverify: equiv edit -> false (early cutoff), changed edit -> true (invalidated).");

    // 5. Negative / Adversarial Tests (IR, Fusion, Validator Tamper)
    let bad_overlap = make_block(&[ExprNode::ReadCol(1)], 0b0010, 1, 1, 0b0010);
    assert!(matches!(bad_overlap, Err(IrReject::ReadWriteOverlap)));

    let bad_cap = make_block(&[ExprNode::ReadCol(0)], 0b0001, 1, 1, 0b0010); // col0 not in cap!
    assert!(matches!(bad_cap, Err(IrReject::UnauthorizedFootprint)));

    // Exported observer reads A.write_col (col1) -> MUST reject fusion!
    let rej_exported = fuse_adjacent_in_beat(&[w1_a, w1_b], 0, 1u8 << 1, 0);
    assert!(matches!(rej_exported, Err(FusionReject::IntermediateObserved)));

    // Third block C in beat reads col1 -> MUST reject fusion via derive_system_context!
    let c_reader = make_block(&[ExprNode::ReadCol(1)], 0b0010, 4, 1, 0b0001_0010).ok().unwrap();
    let rej_third = fuse_adjacent_in_beat(&[w1_a, w1_b, c_reader], 0, 1u8 << 2, 0);
    assert!(matches!(rej_third, Err(FusionReject::IntermediateObserved)));

    // Cross-domain fusion MUST reject!
    let b_other_dom = make_block(
        &[ExprNode::ReadCol(1)],
        0b0010,
        2,
        2, // domain 2 != domain 1
        0b1111,
    )
    .ok()
    .unwrap();
    let rej_dom = fuse_adjacent_in_beat(&[w1_a, b_other_dom], 0, 1u8 << 2, 0);
    assert!(matches!(rej_dom, Err(FusionReject::DomainMismatch)));

    // Validator tamper checks on real emitted bytes!
    let eb_clean = emit_block_x86(&w1_fused);
    let mut tampered_syscall = eb_clean.as_bytes().to_vec();
    tampered_syscall[7] = 0x0F;
    tampered_syscall[8] = 0x05; // syscall
    assert!(validate_block(&tampered_syscall, MAX_BLOCK_INSNS).is_err());

    let mut tampered_cli = eb_clean.as_bytes().to_vec();
    tampered_cli[7] = 0xFA; // cli
    assert!(validate_block(&tampered_cli, MAX_BLOCK_INSNS).is_err());

    let mut tampered_no_ud2 = eb_clean.as_bytes().to_vec();
    let n = tampered_no_ud2.len();
    tampered_no_ud2[n - 2] = 0x90;
    tampered_no_ud2[n - 1] = 0x90;
    assert!(validate_block(&tampered_no_ud2, MAX_BLOCK_INSNS) == Err(ValidateErr::MissingTerminator));

    // Targeted adversarial validator checks for all 6 newly admitted x86-64 opcode families:
    // (1) rel32 jmp landing INSIDE a 10-byte movabs immediate (offset 5 -> target 7, mid-imm!)
    let mut smuggle_movabs: Vec<u8> = vec![
        0xE9, 0x02, 0x00, 0x00, 0x00,
        0x48, 0xB8, 0x0F, 0x05, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90,
        0x0F, 0x0B,
    ];
    assert!(validate_block(&smuggle_movabs, MAX_BLOCK_INSNS) == Err(ValidateErr::InvalidBranchTarget));
    // (2) rel32 jcc target == code.len() (1 byte past end -> OOB)
    let jcc_oob: Vec<u8> = vec![
        0x0F, 0x83, 0x02, 0x00, 0x00, 0x00,
        0x0F, 0x0B,
    ];
    assert!(validate_block(&jcc_oob, MAX_BLOCK_INSNS) == Err(ValidateErr::DisallowedInsn));
    // (3) REX + E9 (48 E9 ...) rejected
    let rex_jmp: Vec<u8> = vec![0x48, 0xE9, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x0B];
    assert!(validate_block(&rex_jmp, MAX_BLOCK_INSNS).is_err());
    // (4) Legacy 66 prefix + E9 rejected
    let pfx66_jmp: Vec<u8> = vec![0x66, 0xE9, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x0B];
    assert!(validate_block(&pfx66_jmp, MAX_BLOCK_INSNS).is_err());
    // (5) Non-W REX (41 B8 ...) rejected (movabs r64 requires REX.W 48..4F)
    let non_w_movabs: Vec<u8> = vec![0x41, 0xB8, 1, 2, 3, 4, 5, 6, 7, 8, 0x0F, 0x0B];
    assert!(validate_block(&non_w_movabs, MAX_BLOCK_INSNS).is_err());
    // (6) Bare 0F AF C2 without REX rejected
    let bare_imul: Vec<u8> = vec![0x0F, 0xAF, 0xC2, 0x0F, 0x0B];
    assert!(validate_block(&bare_imul, MAX_BLOCK_INSNS).is_err());
    // Verify repairing (1) to jump to ud2 (offset 15 = +10) IS accepted!
    smuggle_movabs[1] = 0x0A;
    assert!(validate_block(&smuggle_movabs, MAX_BLOCK_INSNS).is_ok());

    println!(
        "  [PASS] All adversarial negative checks passed (IR overlap/cap, fusion observer/3rd-block/domain, validator syscall/cli/missing-ud2 + 6 new-opcode checks)."
    );

    // ========================================================================
    // Stage B1 CompCert-style Register Allocation: Hostile, Spill, Anti-Dep Sub
    // ========================================================================
    let pair_sub = make_block(
        &[
            ExprNode::ReadCol(0), // %0
            ExprNode::ReadCol(1), // %1
            ExprNode::Sub(0, 1),  // %2 = col0 - col1
        ],
        0b0011,
        2,
        1,
        0b0111,
    )
    .map_err(|e| format!("pair_sub failed: {}", fmt_ir_reject(e)))?;

    // (H1) Hostile: live-value register collision (%0 and %1 both in Rax while both live for %2)
    let mut hostile_reg_coll = RegPlan {
        loc: [AllocLoc::Reg(RegId::Rax); MAX_NODES],
        num_spills: 0,
    };
    hostile_reg_coll.loc[0] = AllocLoc::Reg(RegId::Rax);
    hostile_reg_coll.loc[1] = AllocLoc::Reg(RegId::Rax);
    hostile_reg_coll.loc[2] = AllocLoc::Reg(RegId::Rax);
    assert!(!validate_reg_plan(&pair_sub, &hostile_reg_coll));
    assert!(emit_block_x86_with_plan(&pair_sub, &hostile_reg_coll).is_none());

    // (H2) Hostile: live-value spill collision (%0 and %1 both in Spill(0))
    let mut hostile_spill_coll = RegPlan {
        loc: [AllocLoc::Reg(RegId::Rax); MAX_NODES],
        num_spills: 1,
    };
    hostile_spill_coll.loc[0] = AllocLoc::Spill(0);
    hostile_spill_coll.loc[1] = AllocLoc::Spill(0);
    hostile_spill_coll.loc[2] = AllocLoc::Reg(RegId::Rax);
    assert!(!validate_reg_plan(&pair_sub, &hostile_spill_coll));
    assert!(emit_block_x86_with_plan(&pair_sub, &hostile_spill_coll).is_none());

    // (H3) Hostile: OOB spill slot (Spill(0) when num_spills == 0)
    let mut hostile_oob_zero = RegPlan {
        loc: [AllocLoc::Reg(RegId::Rax); MAX_NODES],
        num_spills: 0,
    };
    hostile_oob_zero.loc[0] = AllocLoc::Spill(0);
    hostile_oob_zero.loc[1] = AllocLoc::Reg(RegId::Rdx);
    hostile_oob_zero.loc[2] = AllocLoc::Reg(RegId::Rax);
    assert!(!validate_reg_plan(&pair_sub, &hostile_oob_zero));
    assert!(emit_block_x86_with_plan(&pair_sub, &hostile_oob_zero).is_none());

    // (H4) Hostile: OOB spill slot (Spill(32) >= MAX_NODES)
    let mut hostile_oob_32 = RegPlan {
        loc: [AllocLoc::Reg(RegId::Rax); MAX_NODES],
        num_spills: 32,
    };
    hostile_oob_32.loc[0] = AllocLoc::Spill(32);
    hostile_oob_32.loc[1] = AllocLoc::Reg(RegId::Rdx);
    hostile_oob_32.loc[2] = AllocLoc::Reg(RegId::Rax);
    assert!(!validate_reg_plan(&pair_sub, &hostile_oob_32));
    assert!(emit_block_x86_with_plan(&pair_sub, &hostile_oob_32).is_none());

    // (H5) Hostile: num_spills > MAX_NODES
    let hostile_too_many = RegPlan {
        loc: [AllocLoc::Reg(RegId::Rax); MAX_NODES],
        num_spills: (MAX_NODES as u8) + 1,
    };
    assert!(!validate_reg_plan(&pair_sub, &hostile_too_many));
    assert!(emit_block_x86_with_plan(&pair_sub, &hostile_too_many).is_none());

    // (S1) Anti-dependent Sub(a, b) with custom valid RegPlans on live x86-64 silicon:
    // Case A: dst == b_loc (Reg(Rax)), a_loc == Reg(Rdx)
    let mut anti_sub_reg = RegPlan {
        loc: [AllocLoc::Reg(RegId::Rax); MAX_NODES],
        num_spills: 0,
    };
    anti_sub_reg.loc[0] = AllocLoc::Reg(RegId::Rdx);
    anti_sub_reg.loc[1] = AllocLoc::Reg(RegId::Rax);
    anti_sub_reg.loc[2] = AllocLoc::Reg(RegId::Rax);
    assert!(validate_reg_plan(&pair_sub, &anti_sub_reg));
    let eb_anti_reg = emit_block_x86_with_plan(&pair_sub, &anti_sub_reg)
        .ok_or_else(|| "anti_sub_reg unexpectedly None".to_string())?;
    // Case B: dst == b_loc (Reg(R11)), a_loc == Spill(0)
    let mut anti_sub_spill_a = RegPlan {
        loc: [AllocLoc::Reg(RegId::Rax); MAX_NODES],
        num_spills: 1,
    };
    anti_sub_spill_a.loc[0] = AllocLoc::Spill(0);
    anti_sub_spill_a.loc[1] = AllocLoc::Reg(RegId::R11);
    anti_sub_spill_a.loc[2] = AllocLoc::Reg(RegId::R11);
    assert!(validate_reg_plan(&pair_sub, &anti_sub_spill_a));
    let eb_anti_spill_a = emit_block_x86_with_plan(&pair_sub, &anti_sub_spill_a)
        .ok_or_else(|| "anti_sub_spill_a unexpectedly None".to_string())?;
    // Case C: dst == Spill(0), a_loc == Spill(0), b_loc == Spill(1)
    let mut anti_sub_all_spill = RegPlan {
        loc: [AllocLoc::Reg(RegId::Rax); MAX_NODES],
        num_spills: 2,
    };
    anti_sub_all_spill.loc[0] = AllocLoc::Spill(0);
    anti_sub_all_spill.loc[1] = AllocLoc::Spill(1);
    anti_sub_all_spill.loc[2] = AllocLoc::Spill(0);
    assert!(validate_reg_plan(&pair_sub, &anti_sub_all_spill));
    let eb_anti_all_spill = emit_block_x86_with_plan(&pair_sub, &anti_sub_all_spill)
        .ok_or_else(|| "anti_sub_all_spill unexpectedly None".to_string())?;

    for &nrows in &[0usize, 1, 7, 63, 64] {
        let seed = 0xB100_0000u64 ^ (nrows as u64);
        let _ = diff_check_emitted("anti_sub_reg", &pair_sub, &eb_anti_reg, nrows, seed)?;
        let _ = diff_check_emitted("anti_sub_spill_a", &pair_sub, &eb_anti_spill_a, nrows, seed + 1)?;
        let _ = diff_check_emitted("anti_sub_all_spill", &pair_sub, &eb_anti_all_spill, nrows, seed + 2)?;
    }

    // (S2) Spill-pressure DAG: 6 simultaneously live values (> 3 allocatable GPRs)
    // Exercises real stack frame (sub rsp, 256 / add rsp, 256), spill stores, memory-operand ALU,
    // and spill-slot reuse, verified bit-exact on live x86-64 silicon!
    let spill_dag = make_block(
        &[
            ExprNode::ReadCol(0), // %0 live until %11
            ExprNode::ReadCol(1), // %1 live until %10
            ExprNode::ReadCol(2), // %2 live until %9
            ExprNode::ReadCol(3), // %3 live until %12
            ExprNode::ReadCol(4), // %4 live until %7
            ExprNode::ReadCol(5), // %5 live until %6
            ExprNode::Sub(5, 4),  // %6 = c5 - c4
            ExprNode::Mul(6, 4),  // %7 = (c5 - c4) * c4
            ExprNode::Xor(7, 3),  // %8
            ExprNode::Add(8, 2),  // %9
            ExprNode::Or(9, 1),   // %10
            ExprNode::Sub(0, 10), // %11 = c0 - %10
            ExprNode::And(11, 3), // %12 (re-reads %3 -> extends %3 liveness across whole DAG!)
        ],
        0b0011_1111,
        6,
        1,
        0b0111_1111,
    )
    .map_err(|e| format!("spill_dag failed: {}", fmt_ir_reject(e)))?;
    let spill_plan = plan_registers(&spill_dag);
    assert!(
        validate_reg_plan(&spill_dag, &spill_plan),
        "plan_registers produced invalid plan for spill_dag"
    );
    assert!(
        spill_plan.num_spills >= 3,
        "expected >= 3 spills for 6-live DAG, got {}",
        spill_plan.num_spills
    );
    for &nrows in &[0usize, 1, 7, 63, 64] {
        let _ = diff_check_single("spill_dag_6live", &spill_dag, nrows, 0x5B11_0000 ^ (nrows as u64))?;
    }

    // (S3) Apples-to-apples fallback_plan (stack-slot) vs emit_block_x86 (Stage B1 regalloc)
    let mut regalloc_summary = Vec::new();
    for (label, blk) in [
        ("w1_fused", &w1_fused),
        ("w2_fused", &w2_fused),
        ("spill_dag", &spill_dag),
    ] {
        let fb = fallback_plan(blk);
        assert!(validate_reg_plan(blk, &fb));
        let eb_stack = emit_block_x86_with_plan(blk, &fb)
            .ok_or_else(|| format!("fallback_plan emit failed for {label}"))?;
        let eb_reg = emit_block_x86(blk);
        assert!(
            eb_reg.as_bytes().len() < eb_stack.as_bytes().len(),
            "{label}: regalloc ({}B) should be strictly smaller than stack-slot ({}B)",
            eb_reg.as_bytes().len(),
            eb_stack.as_bytes().len()
        );
        let _ = diff_check_emitted(&format!("{label}_stack_fb"), blk, &eb_stack, 64, 0xCAFE_1234)?;
        let _ = diff_check_emitted(&format!("{label}_regalloc"), blk, &eb_reg, 64, 0xCAFE_1234)?;
        regalloc_summary.push(format!(
            "{label}: {}B -> {}B",
            eb_stack.as_bytes().len(),
            eb_reg.as_bytes().len()
        ));
    }
    println!(
        "  [PASS] Stage B1 RegAlloc verified: 5/5 hostile RegPlans rejected, 3 anti-dep Sub plans + 6-live spill DAG (spills={}) bit-exact on silicon, stack->reg ({}).",
        spill_plan.num_spills,
        regalloc_summary.join(", ")
    );

    // -------------------------------------------------------------------------
    // 7. Stage B2 Deterministic Fixed-Point Core: Adversarial Validator + Silicon
    // -------------------------------------------------------------------------
    println!("[7/7] Verifying Stage B2 Deterministic Fixed-Point Core (Validator + Edge-Case Silicon + Black Hole Orbit)...");

    // (A) Adversarial validator rejection cases for new B2 instruction encodings
    let hostile_b2: [(&str, &[u8]); 8] = [
        ("rol_rax_1 (C1 /0 rotate forbidden)", &[0x48, 0xC1, 0xC0, 0x01, 0x0F, 0x0B]),
        ("shl32_eax_1 (non-REX.W C1)", &[0xC1, 0xE0, 0x01, 0x0F, 0x0B]),
        ("shl_mem (C1 mod!=11 memory operand)", &[0x48, 0xC1, 0x20, 0x01, 0x0F, 0x0B]),
        ("shl_rax_64 (C1 /4 imm8==64 noncanonical)", &[0x48, 0xC1, 0xE0, 0x40, 0x0F, 0x0B]),
        ("sar_rax_255 (C1 /7 imm8==255 noncanonical)", &[0x48, 0xC1, 0xF8, 0xFF, 0x0F, 0x0B]),
        ("sete_mem (0F 94 mod!=11 memory operand)", &[0x40, 0x0F, 0x94, 0x00, 0x0F, 0x0B]),
        ("sete_bad_reg (0F 94 reg!=0)", &[0x40, 0x0F, 0x94, 0xC8, 0x0F, 0x0B]),
        ("cmov32_eax_edx (non-REX.W cmov)", &[0x0F, 0x44, 0xC2, 0x0F, 0x0B]),
    ];
    for (label, raw) in &hostile_b2 {
        match validate_block(raw, MAX_BLOCK_INSNS) {
            Err(ValidateErr::DisallowedInsn) => {}
            _ => {
                return Err(format!(
                    "Stage B2 hostile stream `{label}` expected DisallowedInsn, got unexpected result"
                ));
            }
        }
    }

    // (B) Gate 8 BlockIr::new must reject shift imm >= 64
    for (label, bad_node) in [
        ("Shl(_, 64)", ExprNode::Shl(0, 64)),
        ("Shr(_, 64)", ExprNode::Shr(0, 64)),
        ("Sar(_, 255)", ExprNode::Sar(0, 255)),
    ] {
        match make_block(&[ExprNode::ReadCol(0), bad_node], 0b0000_0001, 1, 1, 0b0000_0011) {
            Err(IrReject::InvalidShiftImm) => {}
            _ => {
                return Err(format!(
                    "Gate 8 BlockIr::new `{label}` expected InvalidShiftImm, got unexpected result"
                ));
            }
        }
    }

    // (C) Live x86-64 silicon edge-case differential test for all 7 B2 ops
    //     (includes i64::MIN, i64::MAX, -1, 0, 1, u64::MAX, imm=0, imm=63,
    //      spilled Cmp & Select, and aliasing dst==c / dst==t / dst==f)
    let b2_edge_block = make_block(
        &[
            ExprNode::ReadCol(0),          // %0 = a
            ExprNode::ReadCol(1),          // %1 = b
            ExprNode::ReadCol(2),          // %2 = c
            ExprNode::ReadCol(3),          // %3 = d
            ExprNode::Sar(0, 63),          // %4 = sign mask of a
            ExprNode::Shl(1, 0),           // %5 = b << 0
            ExprNode::Shr(0, 16),          // %6 = a >> 16
            ExprNode::Sar(0, 16),          // %7 = a >>> 16
            ExprNode::Eq(0, 1),            // %8 = (a == b)
            ExprNode::Lt(0, 1),            // %9 = (a <_u b)
            ExprNode::Slt(0, 1),           // %10 = (a <_s b)
            ExprNode::Select(8, 2, 3),     // %11 = select(a==b, c, d)
            ExprNode::Select(9, 4, 5),     // %12 = select(a<_u b, %4, %5)
            ExprNode::Select(10, 6, 7),    // %13 = select(a<_s b, %6, %7)
            ExprNode::Xor(11, 12),         // %14
            ExprNode::Add(14, 13),         // %15
        ],
        0b0000_1111,
        4,
        1,
        0b0001_1111,
    )
    .map_err(|e| format!("b2_edge_block failed: {}", fmt_ir_reject(e)))?;

    // Test both register-allocated and all-spill fallback plans on hostile edge rows!
    let b2_fb = fallback_plan(&b2_edge_block);
    let eb_b2_reg = emit_block_x86(&b2_edge_block);
    let eb_b2_fb = emit_block_x86_with_plan(&b2_edge_block, &b2_fb)
        .ok_or_else(|| "b2_edge_block fallback emit failed".to_string())?;
    let eb_b2_opt = emit_block_x86(&optimize_block(&b2_edge_block));

    let edge_vals: [u64; 8] = [
        0,
        1,
        2,
        0x7FFF_FFFF_FFFF_FFFF, // i64::MAX
        0x8000_0000_0000_0000, // i64::MIN
        0x8000_0000_0000_0001, // i64::MIN + 1
        0xFFFF_FFFF_FFFF_FFFE, // -2
        0xFFFF_FFFF_FFFF_FFFF, // -1 / u64::MAX
    ];
    let mut edge_table = GuardedTable::new_seeded(0xB2B2_0001);
    for row in 0..MAX_ROWS {
        edge_table.cols[0][row] = edge_vals[row % 8];
        edge_table.cols[1][row] = edge_vals[(row / 8) % 8];
        edge_table.cols[2][row] = 0x1111_0000_0000_0000u64.wrapping_add(row as u64);
        edge_table.cols[3][row] = 0x2222_0000_0000_0000u64.wrapping_sub(row as u64);
    }
    let mut expected_edge = edge_table.to_verified_table(MAX_ROWS);
    let _ = interp_block(&b2_edge_block, &mut expected_edge);
    for (tag, eb) in [
        ("b2_edge_regalloc", &eb_b2_reg),
        ("b2_edge_fallback_spill", &eb_b2_fb),
        ("b2_edge_opt", &eb_b2_opt),
    ] {
        let exec = ExecBlock::from_emitted(eb)?;
        let mut t = GuardedTable {
            pre_guard: edge_table.pre_guard,
            cols: edge_table.cols,
            post_guard: edge_table.post_guard,
        };
        exec.call(&mut t.cols, MAX_ROWS);
        t.check_guards()?;
        for c in 0..MAX_COLS {
            for r in 0..MAX_ROWS {
                let exp = expected_edge.get(c, r).unwrap();
                if t.cols[c][r] != exp {
                    return Err(format!(
                        "{tag} mismatch at col={c} row={r}: silicon={:#x} interp={:#x}",
                        t.cols[c][r], exp
                    ));
                }
            }
        }
    }

    // Also test Select aliasing: dst == t_loc, dst == f_loc, dst == c_loc explicitly
    let sel_alias_blk = make_block(
        &[
            ExprNode::ReadCol(0),
            ExprNode::ReadCol(1),
            ExprNode::ReadCol(2),
            ExprNode::Select(0, 1, 2),
        ],
        0b0000_0111,
        3,
        1,
        0b0000_1111,
    )
    .map_err(|e| format!("sel_alias_blk failed: {}", fmt_ir_reject(e)))?;
    for (tag, dst_reg) in [
        ("sel_alias_dst_eq_c", RegId::Rax),
        ("sel_alias_dst_eq_t", RegId::Rdx),
        ("sel_alias_dst_eq_f", RegId::R11),
    ] {
        let mut p = RegPlan {
            loc: [AllocLoc::Reg(RegId::Rax); MAX_NODES],
            num_spills: 0,
        };
        p.loc[0] = AllocLoc::Reg(RegId::Rax);
        p.loc[1] = AllocLoc::Reg(RegId::Rdx);
        p.loc[2] = AllocLoc::Reg(RegId::R11);
        p.loc[3] = AllocLoc::Reg(dst_reg);
        let eb = emit_block_x86_with_plan(&sel_alias_blk, &p)
            .ok_or_else(|| format!("{tag} plan rejected unexpectedly"))?;
        let _ = diff_check_emitted(tag, &sel_alias_blk, &eb, 64, 0x5E1E_C700)?;
    }

    println!(
        "  [PASS] Stage B2 Deterministic Fixed-Point Core verified: 8/8 hostile B2 encodings rejected, 3/3 shift>=64 Gate 8 rejects, all 7 ops (regalloc {}B / opt {}B / spill {}B) + 3 Select-alias plans bit-exact across 64 signed/unsigned edge rows on silicon.",
        eb_b2_reg.as_bytes().len(),
        eb_b2_opt.as_bytes().len(),
        eb_b2_fb.as_bytes().len(),
    );
    Ok(())
}

// ============================================================================
// Subcommand 2: `inspect` — IR + Emitted Bytes + Validator + LLVM Disassembly
// ============================================================================

fn format_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 3);
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        out.push_str(&format!("{b:02x}"));
    }
    out
}

fn wrap_elf64_x86_64(code: &[u8]) -> Vec<u8> {
    // Minimal valid ELF64 ET_REL object with 3 sections: NULL, .text, .shstrtab
    let shstrtab: &[u8] = b"\0.text\0.shstrtab\0";
    let text_off = 64u64;
    let text_size = code.len() as u64;
    let strtab_off = text_off + text_size;
    let strtab_size = shstrtab.len() as u64;
    let shoff_raw = strtab_off + strtab_size;
    let shoff = (shoff_raw + 7) & !7;

    let mut elf = Vec::with_capacity(shoff as usize + 3 * 64);
    // ELF64 header (64 bytes)
    elf.extend_from_slice(&[
        0x7f, b'E', b'L', b'F', 2, 1, 1, 0, // ELF64, LE, v1, SysV
        0, 0, 0, 0, 0, 0, 0, 0,
    ]);
    elf.extend_from_slice(&1u16.to_le_bytes()); // e_type = ET_REL
    elf.extend_from_slice(&62u16.to_le_bytes()); // e_machine = EM_X86_64
    elf.extend_from_slice(&1u32.to_le_bytes()); // e_version
    elf.extend_from_slice(&0u64.to_le_bytes()); // e_entry
    elf.extend_from_slice(&0u64.to_le_bytes()); // e_phoff
    elf.extend_from_slice(&shoff.to_le_bytes()); // e_shoff
    elf.extend_from_slice(&0u32.to_le_bytes()); // e_flags
    elf.extend_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf.extend_from_slice(&0u16.to_le_bytes()); // e_phentsize
    elf.extend_from_slice(&0u16.to_le_bytes()); // e_phnum
    elf.extend_from_slice(&64u16.to_le_bytes()); // e_shentsize
    elf.extend_from_slice(&3u16.to_le_bytes()); // e_shnum
    elf.extend_from_slice(&2u16.to_le_bytes()); // e_shstrndx = 2
    // .text + .shstrtab + padding
    elf.extend_from_slice(code);
    elf.extend_from_slice(shstrtab);
    while (elf.len() as u64) < shoff {
        elf.push(0);
    }
    // Section 0: NULL (64 bytes)
    elf.extend_from_slice(&[0u8; 64]);
    // Section 1: .text (SHT_PROGBITS=1, SHF_ALLOC|SHF_EXECINSTR=6)
    elf.extend_from_slice(&1u32.to_le_bytes()); // sh_name = ".text"
    elf.extend_from_slice(&1u32.to_le_bytes()); // sh_type = SHT_PROGBITS
    elf.extend_from_slice(&6u64.to_le_bytes()); // sh_flags = AX
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_addr
    elf.extend_from_slice(&text_off.to_le_bytes());
    elf.extend_from_slice(&text_size.to_le_bytes());
    elf.extend_from_slice(&0u32.to_le_bytes()); // sh_link
    elf.extend_from_slice(&0u32.to_le_bytes()); // sh_info
    elf.extend_from_slice(&16u64.to_le_bytes()); // sh_addralign
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_entsize
    // Section 2: .shstrtab (SHT_STRTAB=3)
    elf.extend_from_slice(&7u32.to_le_bytes()); // sh_name = ".shstrtab"
    elf.extend_from_slice(&3u32.to_le_bytes()); // sh_type = SHT_STRTAB
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_flags
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_addr
    elf.extend_from_slice(&strtab_off.to_le_bytes());
    elf.extend_from_slice(&strtab_size.to_le_bytes());
    elf.extend_from_slice(&0u32.to_le_bytes());
    elf.extend_from_slice(&0u32.to_le_bytes());
    elf.extend_from_slice(&1u64.to_le_bytes());
    elf.extend_from_slice(&0u64.to_le_bytes());
    elf
}

fn try_disasm_with_objdump(bytes: &[u8], expected_insns: usize) -> Result<(), String> {
    let Ok(objdump) = env::var("CREATEOS_OBJDUMP") else {
        return Ok(());
    };
    let tmp = env::temp_dir().join(format!("createos_blockc_inspect_{}.o", std::process::id()));
    fs::write(&tmp, wrap_elf64_x86_64(bytes))
        .map_err(|e| format!("failed to write temp ELF {}: {e}", tmp.display()))?;
    let out = Command::new(&objdump)
        .args(["-d", "--x86-asm-syntax=intel", &tmp.to_string_lossy()])
        .output()
        .map_err(|e| format!("failed to run llvm-objdump: {e}"))?;
    let _ = fs::remove_file(&tmp);
    if !out.status.success() {
        return Err(format!("llvm-objdump failed with status {}", out.status));
    }
    println!("  --- Independent LLVM x86-64 Disassembly (llvm-objdump) ---");
    let text = String::from_utf8_lossy(&out.stdout);
    let mut llvm_offsets: Vec<usize> = Vec::new();
    let mut last_mnem = String::new();
    for line in text.lines() {
        if line.contains(':') && !line.contains("file format") && !line.contains("Disassembly") {
            println!("    {line}");
            let trimmed = line.trim_start();
            if let Some(colon) = trimmed.find(':') {
                let hex_off = &trimmed[..colon];
                if !hex_off.is_empty() && hex_off.chars().all(|c| c.is_ascii_hexdigit()) {
                    if let Ok(off) = usize::from_str_radix(hex_off, 16) {
                        llvm_offsets.push(off);
                        last_mnem = trimmed[colon + 1..].trim().to_string();
                    }
                }
            }
        }
    }
    if llvm_offsets.len() != expected_insns {
        return Err(format!(
            "llvm-objdump decoded {} instructions, expected {expected_insns} from verified validator!",
            llvm_offsets.len()
        ));
    }
    if llvm_offsets.first().copied() != Some(0) || llvm_offsets.last().copied() != Some(bytes.len() - 2) {
        return Err(format!(
            "llvm-objdump boundary mismatch: first={:?}, last={:?}, expected 0..{}",
            llvm_offsets.first(),
            llvm_offsets.last(),
            bytes.len() - 2
        ));
    }
    if !last_mnem.contains("ud2") {
        return Err(format!("llvm-objdump final instruction was not ud2: {last_mnem}"));
    }
    println!(
        "  [PASS] llvm-objdump verified exact {} instruction boundaries (0..={}, final=ud2).",
        llvm_offsets.len(),
        bytes.len() - 2
    );
    Ok(())
}

fn cmd_inspect() -> Result<(), String> {
    println!("=== [blockc inspect] Verified Compilation Pipeline (IR -> Opt -> Fuse -> x86-64) ===");
    let (a, b) = build_workload1();
    let opt_a = optimize_block(&a);
    let opt_b = optimize_block(&b);
    let fused_raw = fuse_adjacent_in_beat(&[a, b], 0, 1u8 << 2, 0)
        .map_err(|e| format!("fusion failed: {}", fmt_fusion_reject(e)))?;
    let fused_opt = optimize_block(&fused_raw);

    print_block_ir("A (unopt)", &a);
    print_block_ir("B (unopt)", &b);
    print_block_ir("opt(A)", &opt_a);
    print_block_ir("opt(B)", &opt_b);
    print_block_ir("fused_raw(A, B)", &fused_raw);
    print_block_ir("opt(fused(A, B))", &fused_opt);

    let eb_a = emit_block_x86(&a);
    let eb_b = emit_block_x86(&b);
    let eb_oa = emit_block_x86(&opt_a);
    let eb_ob = emit_block_x86(&opt_b);
    let eb_fr = emit_block_x86(&fused_raw);
    let eb_fo = emit_block_x86(&fused_opt);

    println!("\n  Codegen & Validator Summary (Workload 1):");
    println!(
        "    Separate Unopt (A + B)    : {} + {} = {} bytes, {} + {} = {} insns (digests {:#018x}, {:#018x})",
        eb_a.len(),
        eb_b.len(),
        eb_a.len() + eb_b.len(),
        eb_a.insn_count(),
        eb_b.insn_count(),
        eb_a.insn_count() + eb_b.insn_count(),
        eb_a.digest(),
        eb_b.digest()
    );
    println!(
        "    Separate Opt (optA + optB): {} + {} = {} bytes, {} + {} = {} insns",
        eb_oa.len(),
        eb_ob.len(),
        eb_oa.len() + eb_ob.len(),
        eb_oa.insn_count(),
        eb_ob.insn_count(),
        eb_oa.insn_count() + eb_ob.insn_count()
    );
    println!(
        "    Fused Raw (AB)            : {} bytes, {} insns (digest {:#018x})",
        eb_fr.len(),
        eb_fr.insn_count(),
        eb_fr.digest()
    );
    println!(
        "    Fused + Opt (opt(AB))     : {} bytes, {} insns (digest {:#018x})",
        eb_fo.len(),
        eb_fo.insn_count(),
        eb_fo.digest()
    );
    println!("    Fused + Opt x86-64 hex ({}B): {}", eb_fo.len(), format_hex(eb_fo.as_bytes()));
    try_disasm_with_objdump(eb_fo.as_bytes(), eb_fo.insn_count())?;
    Ok(())
}

// ============================================================================
// Subcommand 3: `bench` — Honest Multi-Regime Silicon A/B Benchmark
// ============================================================================

#[derive(Clone, Copy)]
struct Stats {
    median_ns: f64,
    ci_lo_ns: f64,
    ci_hi_ns: f64,
    min_ns: f64,
    max_ns: f64,
}

/// Exact distribution-free order statistics for `n = 15` trials:
///   median = s[7], exact 96.48% binomial CI (also exact exclusive-quartile IQR) = [s[3], s[11]],
///   range = [s[0], s[14]].
fn summarize_ns(mut samples: Vec<f64>) -> Stats {
    samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = samples.len();
    assert_eq!(n, 15, "summarize_ns expects 15 trials for exact 96.48% CI order statistics");
    Stats {
        median_ns: samples[7],
        ci_lo_ns: samples[3],
        ci_hi_ns: samples[11],
        min_ns: samples[0],
        max_ns: samples[14],
    }
}

fn table_col_checksum(tiles: &[[[u64; MAX_ROWS]; MAX_COLS]], col: usize) -> u64 {
    let mut acc = 0u64;
    for t in tiles {
        for r in 0..MAX_ROWS {
            acc = acc.wrapping_add(t[col][r].rotate_left((r & 63) as u32));
        }
    }
    acc
}

fn bench_l1_single_tile(
    label: &str,
    a: &BlockIr,
    b: &BlockIr,
    fused_raw: &BlockIr,
    fused_opt: &BlockIr,
) -> Result<(), String> {
    let opt_a = optimize_block(a);
    let opt_b = optimize_block(b);
    let ex_a = ExecBlock::from_emitted(&emit_block_x86(a))?;
    let ex_b = ExecBlock::from_emitted(&emit_block_x86(b))?;
    let ex_oa = ExecBlock::from_emitted(&emit_block_x86(&opt_a))?;
    let ex_ob = ExecBlock::from_emitted(&emit_block_x86(&opt_b))?;
    let ex_fr = ExecBlock::from_emitted(&emit_block_x86(fused_raw))?;
    let ex_fo = ExecBlock::from_emitted(&emit_block_x86(fused_opt))?;

    let iters = 150_000usize;
    let trials = 15usize;
    // Keep 64-byte alignment on all 4 working tables (no stack-copy alignment loss!)
    let init = GuardedTable::new_seeded(0x7777);
    let mut t_sep = GuardedTable::new_seeded(0x7777);
    let mut t_opt = GuardedTable::new_seeded(0x7777);
    let mut t_fr = GuardedTable::new_seeded(0x7777);
    let mut t_fo = GuardedTable::new_seeded(0x7777);

    // Symmetric warmup of ALL 4 variants
    for _ in 0..10_000 {
        ex_a.call(&mut t_sep.cols, 64);
        ex_b.call(&mut t_sep.cols, 64);
        ex_oa.call(&mut t_opt.cols, 64);
        ex_ob.call(&mut t_opt.cols, 64);
        ex_fr.call(&mut t_fr.cols, 64);
        ex_fo.call(&mut t_fo.cols, 64);
    }

    let mut sep_ns = Vec::with_capacity(trials);
    let mut opt_ns = Vec::with_capacity(trials);
    let mut fr_ns = Vec::with_capacity(trials);
    let mut fo_ns = Vec::with_capacity(trials);

    for trial in 0..trials {
        let order = match trial % 4 {
            0 => [0, 1, 2, 3],
            1 => [3, 2, 1, 0],
            2 => [1, 3, 0, 2],
            _ => [2, 0, 3, 1],
        };
        for slot in order {
            match slot {
                0 => {
                    t_sep.cols = init.cols;
                    let t0 = Instant::now();
                    for _ in 0..iters {
                        ex_a.call(black_box(&mut t_sep.cols), 64);
                        ex_b.call(black_box(&mut t_sep.cols), 64);
                    }
                    sep_ns.push(t0.elapsed().as_nanos() as f64 / iters as f64);
                }
                1 => {
                    t_opt.cols = init.cols;
                    let t0 = Instant::now();
                    for _ in 0..iters {
                        ex_oa.call(black_box(&mut t_opt.cols), 64);
                        ex_ob.call(black_box(&mut t_opt.cols), 64);
                    }
                    opt_ns.push(t0.elapsed().as_nanos() as f64 / iters as f64);
                }
                2 => {
                    t_fr.cols = init.cols;
                    let t0 = Instant::now();
                    for _ in 0..iters {
                        ex_fr.call(black_box(&mut t_fr.cols), 64);
                    }
                    fr_ns.push(t0.elapsed().as_nanos() as f64 / iters as f64);
                }
                _ => {
                    t_fo.cols = init.cols;
                    let t0 = Instant::now();
                    for _ in 0..iters {
                        ex_fo.call(black_box(&mut t_fo.cols), 64);
                    }
                    fo_ns.push(t0.elapsed().as_nanos() as f64 / iters as f64);
                }
            }
        }
    }

    let wcol = b.write_col() as usize;
    assert_eq!(t_sep.cols[wcol], t_opt.cols[wcol], "{label}: L1 opt-sep output diverged!");
    assert_eq!(t_sep.cols[wcol], t_fr.cols[wcol], "{label}: L1 fused-raw output diverged!");
    assert_eq!(t_sep.cols[wcol], t_fo.cols[wcol], "{label}: L1 fused-opt output diverged!");

    let s_sep = summarize_ns(sep_ns);
    let s_opt = summarize_ns(opt_ns);
    let s_fr = summarize_ns(fr_ns);
    let s_fo = summarize_ns(fo_ns);
    println!("\n  [Regime A: L1-Resident 4 KB Single Tile, 64 rows, {iters} beats x {trials} P-core-pinned trials] — {label}");
    println!(
        "    Separate Unopt (A; B)    [{:>3}B, {:>2} insns]: med {:>6.1} ns  96.5% CI [{:>5.1}, {:>5.1}]  range [{:>5.1}, {:>5.1}]",
        ex_a.ring3_bytes + ex_b.ring3_bytes,
        ex_a.insn_count + ex_b.insn_count,
        s_sep.median_ns, s_sep.ci_lo_ns, s_sep.ci_hi_ns, s_sep.min_ns, s_sep.max_ns
    );
    println!(
        "    Separate Opt (optA; optB)[{:>3}B, {:>2} insns]: med {:>6.1} ns  96.5% CI [{:>5.1}, {:>5.1}]  range [{:>5.1}, {:>5.1}]  [{:.2}x vs unopt]",
        ex_oa.ring3_bytes + ex_ob.ring3_bytes,
        ex_oa.insn_count + ex_ob.insn_count,
        s_opt.median_ns, s_opt.ci_lo_ns, s_opt.ci_hi_ns, s_opt.min_ns, s_opt.max_ns,
        s_sep.median_ns / s_opt.median_ns
    );
    println!(
        "    Fused Raw (AB)           [{:>3}B, {:>2} insns]: med {:>6.1} ns  96.5% CI [{:>5.1}, {:>5.1}]  range [{:>5.1}, {:>5.1}]  [{:.2}x vs unopt]",
        ex_fr.ring3_bytes,
        ex_fr.insn_count,
        s_fr.median_ns, s_fr.ci_lo_ns, s_fr.ci_hi_ns, s_fr.min_ns, s_fr.max_ns,
        s_sep.median_ns / s_fr.median_ns
    );
    println!(
        "    Fused + Opt (opt(AB))    [{:>3}B, {:>2} insns]: med {:>6.1} ns  96.5% CI [{:>5.1}, {:>5.1}]  range [{:>5.1}, {:>5.1}]  [{:.2}x vs unopt, {:.2}x vs opt-sep]",
        ex_fo.ring3_bytes,
        ex_fo.insn_count,
        s_fo.median_ns, s_fo.ci_lo_ns, s_fo.ci_hi_ns, s_fo.min_ns, s_fo.max_ns,
        s_sep.median_ns / s_fo.median_ns,
        s_opt.median_ns / s_fo.median_ns
    );
    Ok(())
}

fn bench_dram_multi_tile(
    label: &str,
    a: &BlockIr,
    b: &BlockIr,
    fused_raw: &BlockIr,
    fused_opt: &BlockIr,
    num_tiles: usize,
) -> Result<(), String> {
    let opt_a = optimize_block(a);
    let opt_b = optimize_block(b);
    let ex_a = ExecBlock::from_emitted(&emit_block_x86(a))?;
    let ex_b = ExecBlock::from_emitted(&emit_block_x86(b))?;
    let ex_oa = ExecBlock::from_emitted(&emit_block_x86(&opt_a))?;
    let ex_ob = ExecBlock::from_emitted(&emit_block_x86(&opt_b))?;
    let ex_fr = ExecBlock::from_emitted(&emit_block_x86(fused_raw))?;
    let ex_fo = ExecBlock::from_emitted(&emit_block_x86(fused_opt))?;

    let total_mb = (num_tiles * MAX_COLS * MAX_ROWS * 8) as f64 / (1024.0 * 1024.0);
    let trials = 15usize;

    // Allocate > L3 working set (e.g. 16384 tiles = 64 MB)
    let mut base = vec![[[0u64; MAX_ROWS]; MAX_COLS]; num_tiles];
    for (ti, tile) in base.iter_mut().enumerate() {
        let s = (ti as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(1);
        for c in 0..MAX_COLS {
            for r in 0..MAX_ROWS {
                tile[c][r] = s.wrapping_add((c as u64) * 131 + (r as u64) * 17);
            }
        }
    }

    let mut tiles_2pass = base.clone();
    let mut tiles_opt_loc = base.clone();
    let mut tiles_fr = base.clone();
    let mut tiles_fo = base;

    // Symmetric warmup of ALL 4 arrays + code pages
    for t in tiles_2pass.iter_mut() { ex_a.call(t, 64); ex_b.call(t, 64); }
    for t in tiles_opt_loc.iter_mut() { ex_oa.call(t, 64); ex_ob.call(t, 64); }
    for t in tiles_fr.iter_mut() { ex_fr.call(t, 64); }
    for t in tiles_fo.iter_mut() { ex_fo.call(t, 64); }

    let mut pass2_ns = Vec::with_capacity(trials);
    let mut opt_loc_ns = Vec::with_capacity(trials);
    let mut fr_ns = Vec::with_capacity(trials);
    let mut fo_ns = Vec::with_capacity(trials);

    for trial in 0..trials {
        let order = match trial % 4 {
            0 => [0, 1, 2, 3],
            1 => [3, 2, 1, 0],
            2 => [1, 3, 0, 2],
            _ => [2, 0, 3, 1],
        };
        for slot in order {
            match slot {
                0 => {
                    // Separate 2-pass across full array (stage A pass, then stage B pass -> spills L3; synthetic batching regime, not single-4KB OS beat)
                    let t0 = Instant::now();
                    for t in tiles_2pass.iter_mut() { ex_a.call(black_box(t), 64); }
                    for t in tiles_2pass.iter_mut() { ex_b.call(black_box(t), 64); }
                    pass2_ns.push(t0.elapsed().as_nanos() as f64 / num_tiles as f64);
                }
                1 => {
                    // Separate Opt tile-local (optA then optB per tile -> eliminates algebraic bloat, still writes 512 B/tile dead col1 = 8 MiB dirty writebacks)
                    let t0 = Instant::now();
                    for t in tiles_opt_loc.iter_mut() {
                        ex_oa.call(black_box(t), 64);
                        ex_ob.call(black_box(t), 64);
                    }
                    opt_loc_ns.push(t0.elapsed().as_nanos() as f64 / num_tiles as f64);
                }
                2 => {
                    // Fused Raw single-pass (skips dead col1 writes completely, unoptimized nodes)
                    let t0 = Instant::now();
                    for t in tiles_fr.iter_mut() { ex_fr.call(black_box(t), 64); }
                    fr_ns.push(t0.elapsed().as_nanos() as f64 / num_tiles as f64);
                }
                _ => {
                    // Fused + Opt single-pass (skips dead col1 writes + optimized nodes)
                    let t0 = Instant::now();
                    for t in tiles_fo.iter_mut() { ex_fo.call(black_box(t), 64); }
                    fo_ns.push(t0.elapsed().as_nanos() as f64 / num_tiles as f64);
                }
            }
        }
    }

    let wcol = b.write_col() as usize;
    let chk_2p = table_col_checksum(&tiles_2pass, wcol);
    let chk_opt = table_col_checksum(&tiles_opt_loc, wcol);
    let chk_fr = table_col_checksum(&tiles_fr, wcol);
    let chk_fo = table_col_checksum(&tiles_fo, wcol);
    assert_eq!(chk_2p, chk_opt, "{label}: 64MB opt tile-local checksum diverged!");
    assert_eq!(chk_2p, chk_fr, "{label}: 64MB fused-raw checksum diverged!");
    assert_eq!(chk_2p, chk_fo, "{label}: 64MB fused-opt checksum diverged!");

    let s_2p = summarize_ns(pass2_ns);
    let s_opt = summarize_ns(opt_loc_ns);
    let s_fr = summarize_ns(fr_ns);
    let s_fo = summarize_ns(fo_ns);

    println!(
        "\n  [Regime B: Multi-Tile Batch > L3 ({num_tiles} tiles = {total_mb:.1} MB, {trials} P-core-pinned trials)] — {label}"
    );
    println!(
        "    Separate Unopt 2-Pass (A; B) : med {:>6.1} ns/tile  96.5% CI [{:>5.1}, {:>5.1}]  range [{:>5.1}, {:>5.1}]",
        s_2p.median_ns, s_2p.ci_lo_ns, s_2p.ci_hi_ns, s_2p.min_ns, s_2p.max_ns
    );
    println!(
        "    Separate Opt Tile-Local      : med {:>6.1} ns/tile  96.5% CI [{:>5.1}, {:>5.1}]  range [{:>5.1}, {:>5.1}]  [{:.2}x vs 2-pass]",
        s_opt.median_ns, s_opt.ci_lo_ns, s_opt.ci_hi_ns, s_opt.min_ns, s_opt.max_ns,
        s_2p.median_ns / s_opt.median_ns
    );
    println!(
        "    Fused Raw Single-Pass (AB)   : med {:>6.1} ns/tile  96.5% CI [{:>5.1}, {:>5.1}]  range [{:>5.1}, {:>5.1}]  [{:.2}x vs 2-pass, {:.2}x vs opt-local]",
        s_fr.median_ns, s_fr.ci_lo_ns, s_fr.ci_hi_ns, s_fr.min_ns, s_fr.max_ns,
        s_2p.median_ns / s_fr.median_ns,
        s_opt.median_ns / s_fr.median_ns
    );
    println!(
        "    Fused + Opt Single-Pass      : med {:>6.1} ns/tile  96.5% CI [{:>5.1}, {:>5.1}]  range [{:>5.1}, {:>5.1}]  [{:.2}x vs 2-pass, {:.2}x vs opt-local]",
        s_fo.median_ns, s_fo.ci_lo_ns, s_fo.ci_hi_ns, s_fo.min_ns, s_fo.max_ns,
        s_2p.median_ns / s_fo.median_ns,
        s_opt.median_ns / s_fo.median_ns
    );
    println!("    Verified col{wcol} checksum across all {num_tiles} tiles: {chk_fo:#018x} (bit-identical across all 4 variants).");
    Ok(())
}

fn cmd_bench() -> Result<(), String> {
    let pinned = win_exec::pin_to_pcore0();
    println!("=== [blockc bench] Honest Multi-Regime x86-64 Silicon A/B Benchmark ===");
    println!("  NOTE: Host call/ret harness (not Ring-3 KPTI #UD), Stage B1 Verus-verified RegAlloc (RAX/RDX/R11 + R10 scratch + stack spill), P-core 0 affinity={pinned}.");
    let (w1_a, w1_b) = build_workload1();
    let w1_fused_raw = fuse_adjacent_in_beat(&[w1_a, w1_b], 0, 1u8 << 2, 0)
        .map_err(|e| format!("w1 fusion failed: {}", fmt_fusion_reject(e)))?;
    let (w1_fused_opt, _) = compile_fused_adjacent_x86(&[w1_a, w1_b], 0, 1u8 << 2, 0)
        .map_err(|e| format!("w1 compile_fused_adjacent_x86 failed: {}", fmt_fusion_reject(e)))?;

    let (w2_a, w2_b) = build_workload2();
    let w2_fused_raw = fuse_adjacent_in_beat(&[w2_a, w2_b], 0, 1u8 << 2, 0)
        .map_err(|e| format!("w2 fusion failed: {}", fmt_fusion_reject(e)))?;
    let (w2_fused_opt, _) = compile_fused_adjacent_x86(&[w2_a, w2_b], 0, 1u8 << 2, 0)
        .map_err(|e| format!("w2 compile_fused_adjacent_x86 failed: {}", fmt_fusion_reject(e)))?;

    // Workload 1: Algebraic + Boolean folding + Fusion (4-row full factorization)
    bench_l1_single_tile("Workload 1 (Algebraic + Boolean + Fusion)", &w1_a, &w1_b, &w1_fused_raw, &w1_fused_opt)?;
    bench_dram_multi_tile("Workload 1 (Algebraic + Boolean + Fusion)", &w1_a, &w1_b, &w1_fused_raw, &w1_fused_opt, 16_384)?;

    // Workload 2: Already-minimal A & B (0 algebraic bloat — pure fusion isolation!)
    bench_l1_single_tile("Workload 2 (Already-Minimal — Pure Fusion Isolation)", &w2_a, &w2_b, &w2_fused_raw, &w2_fused_opt)?;
    bench_dram_multi_tile("Workload 2 (Already-Minimal — Pure Fusion Isolation)", &w2_a, &w2_b, &w2_fused_raw, &w2_fused_opt, 16_384)?;

    Ok(())
}
fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let sub = args.first().map(|s| s.as_str()).unwrap_or("all");
    let rest = if args.len() > 1 { &args[1..] } else { &[] };

    let res = match sub {
        "verify" => cmd_verify()
            .and_then(|_| {
                println!();
                lang_tests::run_all_lang_tests()
            })
            .and_then(|_| {
                println!();
                v1_tests::run_all_v1_tests()
            }),
        "test-lang" => lang_tests::run_all_lang_tests(),
        "test-v1" => v1_tests::run_all_v1_tests(),
        "__test-ro-trap" => win_exec::ro_trap::run(rest),
        "check" => cli::cmd_check(rest),
        "dump" => cli::cmd_dump(rest),
        "compile" => cli::cmd_compile(rest),
        "run" => cli::cmd_run(rest),
        "run-v1" => cli::cmd_run_v1(rest),
        "bench-v1" => bench_v1::run(rest),
        "time-check" => rung3::time_check(rest),
        "emit-kernel-blobs" => kernel_blobs::emit(rest),
        "emit-kernel-tables" => match rest {
            [v1,v2,v3,tiles] if [v1,v2,v3,tiles].into_iter().collect::<std::collections::BTreeSet<_>>().len()==4 =>
                kernel_blobs::emit(std::slice::from_ref(v1)).and_then(|_|v2::emit(std::slice::from_ref(v2)))
                    .and_then(|_|v3::emit(v3)).and_then(|_|v3::emit_soldiers(tiles)),
            [v1,v2,v3] if v1!=v2 && v1!=v3 && v2!=v3 => kernel_blobs::emit(std::slice::from_ref(v1))
                .and_then(|_|v2::emit(std::slice::from_ref(v2))).and_then(|_|v3::emit(v3)),
            [v1, v2] if v1 != v2 => kernel_blobs::emit(std::slice::from_ref(v1))
                .and_then(|_| v2::emit(std::slice::from_ref(v2))),
            _ => Err("emit-kernel-tables <v1.rs> <v2.rs> [v3.rs [soldiers.rs]] requires distinct outputs".into()),
        },
        "emit-v2-blobs" => v2::emit(rest),
        "compile-v2" => v2::compile_file(rest),
        "compile-v3" => v3::file(rest),
        "emit-soldiers" => match rest {
            [path] => v3::emit_soldiers(path),
            _ => Err("emit-soldiers <table.rs>".into()),
        },
        "check-v3" => v3::verify(false),
        "emit-v3-blobs" => match rest {
            [path] => v3::emit(path),
            _ => Err("emit-v3-blobs <table.rs>".into()),
        },
        "glass" => cli::cmd_glass(rest),
        "trace" => cli::cmd_trace(rest),
        "inspect" => cmd_inspect(),
        "bench" => cmd_bench(),
        "all" => cmd_verify()
            .and_then(|_| {
                println!();
                lang_tests::run_all_lang_tests()
            })
            .and_then(|_| {
                println!();
                v1_tests::run_all_v1_tests()
            })
            .and_then(|_| {
                println!();
                cmd_inspect()
            })
            .and_then(|_| {
                println!();
                cmd_bench()
            }),
        other => Err(format!(
            "unknown blockc subcommand `{other}` (expected: verify | test-lang | test-v1 | check | dump | compile | compile-v2 | compile-v3 | check-v3 | emit-v3-blobs | emit-soldiers | run | run-v1 | bench-v1 | time-check | emit-kernel-blobs | emit-v2-blobs | emit-kernel-tables | glass | trace | inspect | bench | all)"
        )),
    };

    if let Err(e) = res {
        eprintln!("BLOCKC ERROR: {e}");
        std::process::exit(1);
    }
}
