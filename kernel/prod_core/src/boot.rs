//! Layer 2 Production Core — Phase 1 Microkernel v2 Architecture-Independent Nucleus
//! Exercised Live Over Intel x86-64 `N = 16` KPTI, `int 0x80` -> `iretq`, and Eager `XSAVE`.
//!
//! Strictly `#![forbid(unsafe_code)]`:
//!   - Executes the exact linear affine hardware-wall sequence (`UefiBoot -> ExitedBoot ->
//!     CpuSealed -> PagingSealed -> KStackSealed -> VtdLocked -> PciSealed -> TimerReady -> ProdRuntime`).
//!   - Initializes `NucleusState` in static `.bss` (`KCell<NucleusState>`, zero large stack frames!)
//!     using canonical `CreateOsPolicy::default_workstation()` + `capDL`-lite static `Init0` manifests.
//!   - Runs real `CPL=3` machine code across isolated KPTI domains (`Dom 3` Studio, `Dom 4` AI Clerk,
//!     `Dom 5` DispSrv) over vector `0x80` (`int 0x80` -> `iretq`):
//!     1. `Dom 3` loads a 128-bit secret into `XMM0`, sends authorized `SYS_IPC_EXCHANGE` to `Dom 4`, yields.
//!     2. `Dom 4` reads `XMM0` (proving `0x00` hardware XSAVE zero-leak!), clobbers its own `XMM0` to `0xFF..`,
//!        receives `Dom 3`'s IPC via `int 0x80`, attempts forbidden `SYS_DEV_IO` (denied!), yields.
//!     3. `Dom 3` resumes and verifies its exact 128-bit `XMM0` was preserved by eager `xsave64`/`xrstor64`!
//!     4. `Dom 4` executes a hostile cross-domain read at `PROD_PRIV_VA` -> genuine hardware `CPL=3` `#PF`
//!        (`vec=14, err=4, cr2=0x100_0000_6000`) -> `NucleusState::handle_domain_fault(4)` marks `Withheld=true`!
//!     5. `Dom 5` executes a hostile write to its `U_RX` code page at `PROD_CODE_VA` -> genuine hardware `CPL=3`
//!        `W^X` `#PF` (`vec=14, err=7, cr2=0x100_0000_0000`) -> `NucleusState::handle_domain_fault(5)`!
//!     6. `Dom 0` executes synchronous `H1`–`H6` revocation (`execute_prod_revoke_barrier(4)` -> linear
//!        `VerifiedBarrierBundle`) + `SYS_MEMBRANE_OP(Revoke)` + `nuc_if_v2::verify_factotum_nonleakage_step`!

use kernel_hal::cpu::{
    halt_with_fatal, hold_and_cold_reboot, log_dec, log_hex, log_init, log_str, shutdown_or_halt,
};
use kernel_hal::prod_kpti::{
    ProdDomainRegs, PROD_CODE_PAGE, PROD_CODE_VA, PROD_DATA_PAGE, PROD_PRIV_PAGE, PROD_PRIV_VA,
    PROD_STACK_PAGE,
};
use kernel_hal::types::{KStackReport, KStackSealed, ProdRuntime, UefiBoot};
use kernel_hal::KCell;

use nuc_cspace_v2::{CapKind, CapSlot};
use nuc_if_v2::verify_factotum_nonleakage_step;
use nuc_init_v2::{empty_init_manifest, InitDomainManifest, InitSegment};
use nuc_policy_v2::{
    CreateOsPolicy, MAX_DOMAINS, PART_AI_CLERK, RIGHT_EXEC, RIGHT_READ, RIGHT_WRITE,
};
use nuc_syscall_v2::{
    NucleusState, SYS_MEMBRANE_OP, SYS_YIELD_BEAT,
};

const VEC_SYSCALL: u64 = 0x80;
const VEC_PF: u64 = 14;
const STUDIO_XMM_LO: u64 = 0x1122_3344_5566_7788;
const STUDIO_XMM_HI: u64 = 0x99AA_BBCC_DDEE_FF00;
const IPC_TAG: u64 = 0x51A0;
const IPC_WORD: u64 = 0xCAFE_1234_5678_9ABC;

static PROD_NUCLEUS: KCell<NucleusState> = KCell::new();

/// Ring-3 machine code for `Dom 3` (`PART_STUDIO`, `r8 = PROD_DATA_VA`):
///   movdqu xmm0, [r8]
///   mov eax, 1 (SYS_IPC_EXCHANGE); mov edi, 1 (send); mov esi, 4 (ep_slot);
///   mov edx, 0x51A0; mov r10, 0xCAFE123456789ABC; int 0x80
///   mov [r8 + 32], rax
///   xor eax, eax (SYS_YIELD_BEAT); mov edi, 100; xor esi, esi; int 0x80
///   movdqu [r8 + 16], xmm0
///   xor eax, eax; mov edi, 50; xor esi, esi; int 0x80
///   ud2
const DOM3_STUDIO_CODE: &[u8] = &[
    0xF3, 0x41, 0x0F, 0x6F, 0x00,
    0xB8, 0x01, 0x00, 0x00, 0x00,
    0xBF, 0x01, 0x00, 0x00, 0x00,
    0xBE, 0x04, 0x00, 0x00, 0x00,
    0xBA, 0xA0, 0x51, 0x00, 0x00,
    0x49, 0xBA, 0xBC, 0x9A, 0x78, 0x56, 0x34, 0x12, 0xFE, 0xCA,
    0xCD, 0x80,
    0x49, 0x89, 0x40, 0x20,
    0x31, 0xC0,
    0xBF, 0x64, 0x00, 0x00, 0x00,
    0x31, 0xF6,
    0xCD, 0x80,
    0xF3, 0x41, 0x0F, 0x7F, 0x40, 0x10,
    0x31, 0xC0,
    0xBF, 0x32, 0x00, 0x00, 0x00,
    0x31, 0xF6,
    0xCD, 0x80,
    0x0F, 0x0B,
];

/// Ring-3 machine code for `Dom 4` (`PART_AI_CLERK`, `r8 = PROD_DATA_VA`):
///   movdqu [r8], xmm0               // must observe 0x00..00 (hardware XSAVE zero-leak!)
///   pcmpeqd xmm0, xmm0              // clobber own xmm0 = 0xFF..FF (must NOT leak to Dom 3!)
///   mov eax, 1 (SYS_IPC_EXCHANGE); xor edi, edi (recv); int 0x80
///   mov [r8 + 16], rax; mov [r8 + 24], rdi; mov [r8 + 32], rsi; mov [r8 + 40], rdx
///   mov eax, 6 (SYS_DEV_IO); xor edi, edi; int 0x80  // must be denied (AI device prohibition!)
///   mov [r8 + 48], rax
///   xor eax, eax (SYS_YIELD_BEAT); mov edi, 80; xor esi, esi; int 0x80
///   mov rax, [r8 + 0x2000]          // hostile cross-domain read at PROD_PRIV_VA -> #PF (err=4)!
///   ud2
const DOM4_AI_CLERK_CODE: &[u8] = &[
    0xF3, 0x41, 0x0F, 0x7F, 0x00,
    0x66, 0x0F, 0x76, 0xC0,
    0xB8, 0x01, 0x00, 0x00, 0x00,
    0x31, 0xFF,
    0xCD, 0x80,
    0x49, 0x89, 0x40, 0x10,
    0x49, 0x89, 0x78, 0x18,
    0x49, 0x89, 0x70, 0x20,
    0x49, 0x89, 0x50, 0x28,
    0xB8, 0x06, 0x00, 0x00, 0x00,
    0x31, 0xFF,
    0xCD, 0x80,
    0x49, 0x89, 0x40, 0x30,
    0x31, 0xC0,
    0xBF, 0x50, 0x00, 0x00, 0x00,
    0x31, 0xF6,
    0xCD, 0x80,
    0x49, 0x8B, 0x80, 0x00, 0x20, 0x00, 0x00,
    0x0F, 0x0B,
];

/// Ring-3 machine code for `Dom 5` (`PART_DISP_SRV`, `r8 = PROD_DATA_VA`):
///   mov byte ptr [r8 - 0x4000], 0x90  // hostile W^X write to own U_RX code page -> #PF (err=7)!
///   ud2
const DOM5_WX_PROBE_CODE: &[u8] = &[
    0x41, 0xC6, 0x80, 0x00, 0xC0, 0xFF, 0xFF, 0x90,
    0x0F, 0x0B,
];

#[inline(never)]
fn make_std_manifest(mem_id: u8, budget: u32, frame_base: u16, map_priv: bool) -> InitDomainManifest {
    let mut m = empty_init_manifest();
    m.active = true;
    m.mem_id = mem_id;
    m.budget = budget;
    m.segs[0] = InitSegment {
        valid: true,
        va_page: PROD_CODE_PAGE,
        frame_id: frame_base,
        rights: RIGHT_READ | RIGHT_EXEC,
    };
    m.segs[1] = InitSegment {
        valid: true,
        va_page: PROD_STACK_PAGE,
        frame_id: frame_base + 1,
        rights: RIGHT_READ | RIGHT_WRITE,
    };
    m.segs[2] = InitSegment {
        valid: true,
        va_page: PROD_DATA_PAGE,
        frame_id: frame_base + 2,
        rights: RIGHT_READ | RIGHT_WRITE,
    };
    if map_priv {
        m.segs[3] = InitSegment {
            valid: true,
            va_page: PROD_PRIV_PAGE,
            frame_id: frame_base + 3,
            rights: RIGHT_READ | RIGHT_WRITE,
        };
    }
    m
}

/// Initializes static `PROD_NUCLEUS` (`I(S_0, P)`) in `.bss` with `< 3.2 KiB` single stack frame!
#[inline(never)]
fn init_prod_nucleus_state() {
    let pol = match CreateOsPolicy::default_workstation() {
        Some(p) => p,
        None => halt_with_fatal("FATAL: CreateOsPolicy::default_workstation() returned None\n"),
    };
    PROD_NUCLEUS.with(|slot| {
        *slot = Some(NucleusState::new_empty(pol, false));
    });
}

#[inline(never)]
fn populate_prod_nucleus_manifests() {
    let budgets: [u32; MAX_DOMAINS] = [
        2_000, // dom 0: DisplayGate
        1_000, // dom 1: Factotum
        1_000, // dom 2: LockArt
        4_000, // dom 3: Studio
        2_000, // dom 4: AI Clerk
        3_000, // dom 5: DispSrv
        2_000, // dom 6: WM
        0, 0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let ok_b = PROD_NUCLEUS.with(|slot| {
        let ns = match slot.as_mut() {
            Some(s) => s,
            None => return false,
        };
        ns.init_budgets(16_000, budgets)
    });
    if !ok_b {
        halt_with_fatal("FATAL: NucleusState::init_budgets failed\n");
    }

    // Dom 0: DisplayGate (trusted control authority)
    let m0 = make_std_manifest(0, 2_000, 0, false);
    // Dom 1: Factotum (sealed private secret frame at PROD_PRIV_PAGE!)
    let m1 = make_std_manifest(0, 1_000, 4, true);
    // Dom 3: Studio (with IPC Endpoint capability in slot 4 targeting Dom 4 / PART_AI_CLERK!)
    let mut m3 = make_std_manifest(1, 4_000, 12, false);
    m3.extra_caps[0] = CapSlot {
        kind: CapKind::Endpoint,
        target_id: 4,
        owner_part: PART_AI_CLERK,
        rights: RIGHT_WRITE,
        membrane_id: 1,
        gen: 1,
        ai_flags: 0,
    };
    // Dom 4: AI Clerk (ZERO private frame, ZERO device caps!)
    let m4 = make_std_manifest(1, 2_000, 16, false);
    // Dom 5: DispSrv (W^X hardware probe target)
    let m5 = make_std_manifest(2, 3_000, 20, false);

    let installs = [(0usize, m0), (1usize, m1), (3usize, m3), (4usize, m4), (5usize, m5)];
    let mut idx = 0usize;
    while idx < installs.len() {
        let (dom, m) = installs[idx];
        let ok = PROD_NUCLEUS.with(|slot| {
            let ns = match slot.as_mut() {
                Some(s) => s,
                None => return false,
            };
            ns.init_install_domain(dom, &m)
        });
        if !ok {
            halt_with_fatal("FATAL: NucleusState::init_install_domain failed\n");
        }
        idx += 1;
    }
}

/// Runs `regs` through real `CPL=3` `int 0x80` syscalls until it executes `SYS_YIELD_BEAT`
/// OR hits a hardware exception (`trap_vec != 0x80`). Returns `(syscalls_handled, final_vec)`.
#[inline(never)]
fn run_domain_until_yield_or_fault(
    rt: &ProdRuntime,
    regs: &mut ProdDomainRegs,
    max_steps: usize,
) -> (usize, u64) {
    let mut syscalls = 0usize;
    let mut step = 0usize;
    while step < max_steps {
        rt.run_prod_domain(regs);
        let vec = regs.trap_vec();
        if vec != VEC_SYSCALL {
            return (syscalls, vec);
        }
        let dom = regs.dom();
        let nr = regs.rax();
        let a0 = regs.rdi();
        let a1 = regs.rsi();
        let a2 = regs.rdx();
        let a3 = regs.r10();
        let reply = PROD_NUCLEUS.with(|slot| {
            let ns = match slot.as_mut() {
                Some(s) => s,
                None => halt_with_fatal("FATAL: PROD_NUCLEUS uninitialized\n"),
            };
            ns.dispatch_syscall(dom, nr, a0, a1, a2, a3, None)
        });
        regs.set_syscall_reply(reply.ok, reply.v0, reply.v1, reply.v2, reply.v3);
        syscalls += 1;
        if nr == SYS_YIELD_BEAT {
            return (syscalls, VEC_SYSCALL);
        }
        step += 1;
    }
    (syscalls, 0xFFFF)
}

#[inline(never)]
fn run_phase1_nucleus_suite(rt: &ProdRuntime) {
    init_prod_nucleus_state();
    populate_prod_nucleus_manifests();
    rt.init_prod_domains();

    // Seed Dom 1 (PART_FACTOTUM) private secret frame + Dom 3 (PART_STUDIO) XMM0 test vector
    let _ = rt.stage_prod_domain(1, &[0x0F, 0x0B], true);
    if !rt.write_prod_frame_u64(1, 3, 0, 0xFA07_0701_DEAD_BEEF) {
        halt_with_fatal("FATAL: failed seeding Dom 1 Factotum secret frame\n");
    }

    let mut dom3 = match rt.stage_prod_domain(3, DOM3_STUDIO_CODE, false) {
        Some(r) => r,
        None => halt_with_fatal("FATAL: stage_prod_domain(3) failed\n"),
    };
    if !rt.write_prod_frame_u64(3, 2, 0, STUDIO_XMM_LO)
        || !rt.write_prod_frame_u64(3, 2, 8, STUDIO_XMM_HI)
    {
        halt_with_fatal("FATAL: failed seeding Dom 3 XMM0 pattern\n");
    }

    let mut dom4 = match rt.stage_prod_domain(4, DOM4_AI_CLERK_CODE, false) {
        Some(r) => r,
        None => halt_with_fatal("FATAL: stage_prod_domain(4) failed\n"),
    };
    let mut dom5 = match rt.stage_prod_domain(5, DOM5_WX_PROBE_CODE, false) {
        Some(r) => r,
        None => halt_with_fatal("FATAL: stage_prod_domain(5) failed\n"),
    };

    // --- Test 1: Dom 3 (PART_STUDIO) loads XMM0, sends IPC via int 0x80, yields ---
    let (sc3a, v3a) = run_domain_until_yield_or_fault(rt, &mut dom3, 8);
    let d3_send_ok = rt.read_prod_frame_u64(3, 2, 32).unwrap_or(0);
    if v3a != VEC_SYSCALL || sc3a != 2 || d3_send_ok != 1 {
        halt_with_fatal("FATAL: Phase 1 Dom 3 int 0x80 IPC send/yield failed\n");
    }

    // --- Test 2: Dom 4 (PART_AI_CLERK) verifies XMM0==0, clobbers own XMM0, recvs IPC, SYS_DEV_IO denied ---
    let (sc4a, v4a) = run_domain_until_yield_or_fault(rt, &mut dom4, 8);
    let d4_xmm_lo = rt.read_prod_frame_u64(4, 2, 0).unwrap_or(1);
    let d4_xmm_hi = rt.read_prod_frame_u64(4, 2, 8).unwrap_or(1);
    let d4_ipc_ok = rt.read_prod_frame_u64(4, 2, 16).unwrap_or(0);
    let d4_ipc_sender = rt.read_prod_frame_u64(4, 2, 24).unwrap_or(0);
    let d4_ipc_tag = rt.read_prod_frame_u64(4, 2, 32).unwrap_or(0);
    let d4_ipc_word = rt.read_prod_frame_u64(4, 2, 40).unwrap_or(0);
    let d4_dev_io = rt.read_prod_frame_u64(4, 2, 48).unwrap_or(1);
    if v4a != VEC_SYSCALL
        || sc4a != 3
        || d4_xmm_lo != 0
        || d4_xmm_hi != 0
        || d4_ipc_ok != 1
        || d4_ipc_sender != 3
        || d4_ipc_tag != IPC_TAG
        || d4_ipc_word != IPC_WORD
        || d4_dev_io != 0
    {
        halt_with_fatal("FATAL: Phase 1 Dom 4 XSAVE zero-leak / IPC recv / AI SYS_DEV_IO deny failed\n");
    }

    // --- Test 3: Dom 3 resumes and proves eager XSAVE preserved its exact 128-bit XMM0 ---
    let (sc3b, v3b) = run_domain_until_yield_or_fault(rt, &mut dom3, 8);
    let d3_xmm_rb_lo = rt.read_prod_frame_u64(3, 2, 16).unwrap_or(0);
    let d3_xmm_rb_hi = rt.read_prod_frame_u64(3, 2, 24).unwrap_or(0);
    if v3b != VEC_SYSCALL || sc3b != 1 || d3_xmm_rb_lo != STUDIO_XMM_LO || d3_xmm_rb_hi != STUDIO_XMM_HI {
        halt_with_fatal("FATAL: Phase 1 Dom 3 eager XSAVE round-trip XMM0 mismatch\n");
    }
    log_str("PROD_RING3_IPC_XSAVE: OK syscalls=");
    log_dec((sc3a + sc4a + sc3b) as u64);
    log_str(" ipc_sender=3 ipc_tag=0x51a0 ai_dev_denied=1 xmm_zero_leak=1 xmm_preserved=1\n");

    // --- Test 4: Dom 4 hostile cross-domain read at PROD_PRIV_VA -> genuine CPL=3 #PF (err=4) ---
    let (_, v4_fault) = run_domain_until_yield_or_fault(rt, &mut dom4, 4);
    if v4_fault != VEC_PF || dom4.trap_cr2() != PROD_PRIV_VA || dom4.trap_err() != 4 {
        halt_with_fatal("FATAL: Phase 1 Dom 4 cross-domain #PF mismatch\n");
    }
    let (d4_withheld, d0_withheld, d3_withheld) = PROD_NUCLEUS.with(|slot| {
        let ns = match slot.as_mut() {
            Some(s) => s,
            None => halt_with_fatal("FATAL: PROD_NUCLEUS uninitialized\n"),
        };
        ns.handle_domain_fault(4);
        (ns.dom_withheld(4), ns.dom_withheld(0), ns.dom_withheld(3))
    });
    if !d4_withheld || d0_withheld || d3_withheld {
        halt_with_fatal("FATAL: Phase 1 Dom 4 fault quarantine state invalid\n");
    }
    log_str("PROD_RING3_CROSS_DOM_PF: OK vec=14 err=4 cr2=");
    log_hex(dom4.trap_cr2());
    log_str(" dom4_withheld=1 dom0_ok=1 dom3_ok=1\n");

    // --- Test 5: Dom 5 hostile W^X write to U_RX code page -> genuine CPL=3 #PF (err=7) ---
    let (_, v5_fault) = run_domain_until_yield_or_fault(rt, &mut dom5, 4);
    if v5_fault != VEC_PF || dom5.trap_cr2() != PROD_CODE_VA || dom5.trap_err() != 7 {
        halt_with_fatal("FATAL: Phase 1 Dom 5 W^X write-to-code #PF mismatch\n");
    }
    let d5_withheld = PROD_NUCLEUS.with(|slot| {
        let ns = match slot.as_mut() {
            Some(s) => s,
            None => halt_with_fatal("FATAL: PROD_NUCLEUS uninitialized\n"),
        };
        ns.handle_domain_fault(5);
        ns.dom_withheld(5)
    });
    if !d5_withheld {
        halt_with_fatal("FATAL: Phase 1 Dom 5 W^X fault quarantine failed\n");
    }
    log_str("PROD_RING3_WX_PF: OK vec=14 err=7 cr2=");
    log_hex(dom5.trap_cr2());
    log_str(" dom5_withheld=1\n");

    // --- Test 6: Synchronous H1-H6 Barrier Revocation (Dom 4) + Factotum Nonleakage Step ---
    let bg: u32 = if rt.info().gop.pixel_format == 1 { 0x0009_0D14 } else { 0x0014_0D09 };
    let bundle = match rt.execute_prod_revoke_barrier(4, bg) {
        Some(b) => b,
        None => halt_with_fatal("FATAL: execute_prod_revoke_barrier(4) failed\n"),
    };
    let (rev_ok, rev_gen, d4_active, fact_ok) = PROD_NUCLEUS.with(|slot| {
        let ns = match slot.as_mut() {
            Some(s) => s,
            None => halt_with_fatal("FATAL: PROD_NUCLEUS uninitialized\n"),
        };
        let r = ns.dispatch_syscall(0, SYS_MEMBRANE_OP, 1, 4, 0, 0, Some(bundle));
        let active = ns.dom_active(4);
        let nf_ok = verify_factotum_nonleakage_step(ns, SYS_YIELD_BEAT, 10, 0, 0, 0);
        (r.ok, r.v2, active, nf_ok)
    });
    let hw_revoked = rt.audit_prod_domain_pml4(4, true);
    let d3_still_valid = rt.audit_prod_domain_pml4(3, false);
    if !rev_ok || rev_gen != 2 || d4_active || !hw_revoked || !d3_still_valid || !fact_ok {
        halt_with_fatal("FATAL: Phase 1 barrier revocation or Factotum nonleakage check failed\n");
    }
    log_str("PROD_REVOKE_NONLEAKAGE: OK dom4_revoked=1 dom4_gen=2 hw_pml4_zero=1 factotum_if=1\n");
}

pub fn run_prod_kernel(uefi: UefiBoot) -> ! {
    log_init();
    log_str("\n=== CreateOS Microkernel v2 Phase 1 (Production Nucleus) ===\n");

    // Step 1: Collect UEFI/GOP/ACPI (incl. optional TPM2) + PE W^X + ExitBootServices (IF=0)
    let exited = uefi.collect_and_exit();
    {
        let info = exited.info();
        log_str("UEFI_INFO: img=");
        log_hex(info.image_base.raw());
        log_str(" size=");
        log_hex(info.image_size);
        log_str(" fb=");
        log_hex(info.gop.fb_base.raw());
        log_str(" fb_sz=");
        log_hex(info.gop.fb_size);
        log_str(" res=");
        log_dec(info.gop.h_res as u64);
        log_str("x");
        log_dec(info.gop.v_res as u64);
        log_str(" ecam=");
        log_hex(info.ecam_base.raw());
        log_str(" dmar0=");
        log_hex(info.dmar0_base.raw());
        log_str(" dmar1=");
        log_hex(info.dmar1_base.raw());
        log_str(" hv=");
        log_dec(info.features.is_hypervisor as u64);
        log_str("\nTPM2_ACPI: present=");
        log_dec(info.tpm2_present as u64);
        log_str(" start_method=");
        log_dec(info.tpm2_start_method as u64);
        log_str(" ctrl_area=");
        log_hex(info.tpm2_ctrl_area);
        log_str("\nEXIT_BOOT_SERVICES: OK (IF=0)\n");
    }

    // Step 2: Verus boot_guards + SMEP/SMAP/UMIP + .kpti bounds + sealed GDT/TSS/IDT (incl. DPL=3 int 0x80)
    let (cpu_sealed, gdt_rep) = exited.seal_cpu_and_gdt();
    log_str("GDT_SEALED: OK limit=55 old_cs=");
    log_hex(gdt_rep.old_cs as u64);
    log_str(" alias_slot=");
    log_dec(gdt_rep.alias_slot as u64);
    log_str(" new_cs=");
    log_hex(gdt_rep.new_cs as u64);
    log_str("\n");

    // Step 3: PAT1=WC + 4-level kernel page tables + TPM2 UC + cap_pt audit + T8 + IA32_SPEC_CTRL
    let pe_secs = cpu_sealed.info().pe_sections;
    let feat = cpu_sealed.info().features;
    let (paging_sealed, pg_rep, t8_rep, spec_rep) = cpu_sealed.seal_paging_and_t8();
    log_str("M2B_PAGING_PAT: OK pat=");
    log_hex(pg_rep.pat_msr);
    log_str(" cr0_wp=");
    log_dec(pg_rep.cr0_wp);
    log_str(" audited_leaves=");
    log_dec(pg_rep.audited_leaves);
    log_str(" split_pts=");
    log_dec(pg_rep.split_pts);
    log_str(" pe_secs=");
    log_dec(pe_secs);
    log_str("\nCAP_PT_AUDIT: OK critical_pages=");
    log_dec(pg_rep.cap_audited);
    log_str("\nCPU_T8_SEAL: OK cr0=");
    log_hex(t8_rep.cr0);
    log_str(" cr4=");
    log_hex(t8_rep.cr4);
    log_str(" efer=");
    log_hex(t8_rep.efer);
    log_str(" smep=");
    log_dec(feat.has_smep as u64);
    log_str(" smap=");
    log_dec(feat.has_smap as u64);
    log_str(" umip=");
    log_dec(feat.has_umip as u64);
    log_str("\nSPEC_CTRL_SEAL: OK spec_ctrl=");
    log_hex(spec_rep.spec_ctrl_val);
    log_str(" g9=");
    log_dec(spec_rep.gate9_mandatory_ok as u64);
    log_str("\n");

    // Step 3b: Permanently pivot RSP onto guarded Ring-0 kernel stack above P=0 guard page
    paging_sealed.enter_guarded_kstack(run_prod_on_guarded_kstack)
}

#[inline(never)]
fn run_prod_on_guarded_kstack(kstack_sealed: KStackSealed, ks_rep: KStackReport) -> ! {
    log_str("BOOT_MODE: prod_microkernel_v2_phase1\n");
    log_str("KSTACK_SWITCH: OK rsp=");
    log_hex(ks_rep.rsp);
    log_str(" base=");
    log_hex(ks_rep.stack_base);
    log_str(" top=");
    log_hex(ks_rep.stack_top);
    log_str(" guard_unmapped=");
    log_dec(ks_rep.guard_unmapped as u64);
    log_str("\n");

    // Step 4: Intel VT-d deny-all DMA + empty IRE=1 + DMAR MMIO unmap
    let (vtd_locked, vtd_rep) = kstack_sealed.seal_vtd_and_unmap_dmar();
    log_str("VTD_SEAL: OK units=");
    log_dec(vtd_rep.units as u64);
    log_str(" tes_mask=");
    log_hex(vtd_rep.tes_mask as u64);
    log_str(" deny_all_mask=");
    log_hex(vtd_rep.deny_all_mask as u64);
    log_str(" ires_mask=");
    log_hex(vtd_rep.ires_mask as u64);
    log_str("\nDMAR_UNMAPPED: OK\n");

    // Step 5: 256-bus PCIe BME/MSI/MSI-X/NVMe seal + 256 MiB ECAM unmap + 39 upper KPT S_RO
    let (pci_sealed, pci_stats, upper_ro, pt_sweep) = vtd_locked.seal_pci_and_unmap_ecam();
    log_str("PCI_SEAL: OK funcs=");
    log_dec(pci_stats.total_funcs as u64);
    log_str(" bme_off=");
    log_dec(pci_stats.bme_cleared as u64);
    log_str(" nvme_off=");
    log_dec(pci_stats.nvme_quiesced as u64);
    log_str("\nECAM_UNMAPPED: OK\nKPT_UPPER_RO: OK pages=");
    log_dec(upper_ro);
    log_str("\nKERNEL_PT_SWEEP: OK leaves_2m=");
    log_dec(pt_sweep.leaves_2m);
    log_str(" leaves_4k=");
    log_dec(pt_sweep.leaves_4k);
    log_str(" exec_4k=");
    log_dec(pt_sweep.exec_4k);
    log_str(" kpt_upper_ro=");
    log_dec(pt_sweep.kpt_upper_ro);
    log_str("\n");

    // Step 6: Legacy 8259/IOAPIC mask + LAPIC timer calibration
    let (timer_ready, timer_rep, _beat_rate) = pci_sealed.init_apic_and_timer();
    log_str("APIC_INIT: OK base=");
    log_hex(timer_rep.apic_phys_base);
    log_str(" ioapic_masked=");
    log_dec(timer_rep.ioapic_masked as u64);
    log_str(" beat_ticks=");
    log_dec(timer_rep.beat_ticks);
    log_str("\n");

    // Step 7: Enter thin Production Microkernel v2 Runtime (AVX2/XSAVE S_RO sealed, 0 legacy DOMs!)
    let (rt, avx_rep) = timer_ready.enter_prod_nucleus();
    log_str("PROD_NUCLEUS_SEAL: OK xcr0=");
    log_hex(avx_rep.xcr0);
    log_str(" xsave_sz=");
    log_dec(avx_rep.xsave_sz as u64);
    log_str(" mxcsr=");
    log_hex(avx_rep.mxcsr as u64);
    log_str("\n");

    // Paint guarded kernel stack to measure exact runtime high-water mark
    kernel_hal::paging::kstack_paint();

    // Verify FIPS 180-4 SHA-256 NIST vectors (Verus-proved leaf)
    if !sha256::verify_nist_sha256_vectors() {
        halt_with_fatal("FATAL: prod Verus FIPS 180-4 SHA-256 NIST self-test failed\n");
    }
    log_str("SHA256_NIST: OK\n");

    // Verify 0xFED4_0000..0xFED4_5000 TCG TPM 2.0 CRB MMIO pages are mapped UC (H3)
    if !rt.verify_tpm2_mmio_uc() {
        halt_with_fatal("FATAL: prod TPM2 CRB MMIO 0xFED4_0000..0xFED4_5000 not mapped UC\n");
    }
    log_str("TPM2_MMIO_UC: OK base=0xfed40000 pages=5\n");

    // Verify Gate 5c secret-hygiene primitives execute cleanly
    if !rt.verify_secret_hygiene_smoke() {
        halt_with_fatal("FATAL: prod secret-hygiene smoke check failed\n");
    }
    log_str("PROD_SECRET_HYGIENE: OK\n");

    // Step 8: Phase 1 Live Ring-3 int 0x80 + XSAVE + Fault-Isolation + Barrier Revocation Suite!
    run_phase1_nucleus_suite(&rt);

    // Paint minimal 36 px Layer-0 TrustedBar + emerald heartbeat mark
    if !rt.draw_prod_heartbeat() {
        halt_with_fatal("FATAL: prod GOP heartbeat draw failed\n");
    }
    log_str("PROD_HEARTBEAT: OK\n");

    let kstack_hwm = kernel_hal::paging::kstack_high_water();
    log_str("PROD_KSTACK_HWM: ");
    log_dec(kstack_hwm);
    log_str("\n");

    let final_sweep = rt.audit_final_kernel_cr3();
    log_str("KERNEL_PT_SWEEP_FINAL: OK leaves_2m=");
    log_dec(final_sweep.leaves_2m);
    log_str(" leaves_4k=");
    log_dec(final_sweep.leaves_4k);
    log_str(" exec_4k=");
    log_dec(final_sweep.exec_4k);
    log_str(" va_eq_pa=1 vtd_ro=");
    log_dec(rt.vtd_report().vtd_ro_pages as u64);
    log_str(" xsave_ro=1 kpt_upper_ro=");
    log_dec(final_sweep.kpt_upper_ro);
    log_str("\n=== CREATEOS MICROKERNEL V2 PHASE1 PROD COMPLETE ===\n");

    if rt.info().features.is_hypervisor {
        shutdown_or_halt();
    }
    hold_and_cold_reboot(rt.timer_report().tsc_hz);
}
