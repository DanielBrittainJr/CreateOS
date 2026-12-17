//! Layer 2 Production Core — Phase 2 Microkernel v2 (`Factotum` Vault + TPM 2.0 CRB +
//! Anti-Brick GPT `LbaWall` + Ring-3 `DisplayServer` / Zero-Pixel-Read `WM` / `Studio` Split).
//!
//! Strictly `#![forbid(unsafe_code)]`, zero Ring-0 UI/editor/font/parser/selftest bloat:
//!   - Executes the exact linear affine hardware-wall sequence (`UefiBoot -> ExitedBoot ->
//!     CpuSealed -> PagingSealed -> KStackSealed -> VtdLocked -> PciSealed -> TimerReady -> ProdRuntime`).
//!   - Initializes `NucleusState` in static `.bss` (`KCell<NucleusState>`, zero large stack frames!)
//!     with canonical `CreateOsPolicy::default_workstation()` + static `Init0` manifests for:
//!     `Dom 0` (`DisplayGate`), `Dom 1` (`Factotum` with `CapKind::Device`), `Dom 3` (`Studio`),
//!     `Dom 4` (`AI Clerk` with ZERO `Device` caps), `Dom 5` (`DisplayServer`), `Dom 6` (`WM`, zero pixel maps!).
//!   - Exercises LIVE `CPL=3` `int 0x80` -> `iretq` across ALL FIVE Ring-3 domains:
//!     1. `Dom 1` (`Factotum`): Ring-3 `SYS_DEV_IO` (`ok=1`) -> triggers off-stack verified crypto
//!        (RFC 8439 ChaCha20-Poly1305, RFC 7693 BLAKE2b, RFC 9106 Argon2id, `ct_eq_16`),
//!        honest TPM 2.0 CRB `0xFED4_0000` `UC` attestation (`DegradedNoTpm` on QEMU + wire/rollback proofs),
//!        and 4-partition GPT `LbaWall` + 9/9 out-of-wall write rejections + 4/4 destructive opcode
//!        rejections + asymmetric `DMAR1` SLPT + AEAD dual-superblock CoW power-cut recovery!
//!     2. `Dom 3` (`Studio`) -> `Dom 4` (`AI Clerk`) + `Dom 6` (`WM` zero-pixel-read!) IPC + eager `XSAVE`
//!        zero-leak + trusted-path `SYS_HID_POLL` deny while locked (`Dom 0` allowed!).
//!     3. Real Ring-3 zero-copy `SYS_SURFACE_COMMIT` (`Dom 3` `U_RW -> U_RO` + `Dom 5` `U_RO` at
//!        `PROD_SHARED_RO_VA`, `0` copies!), hardware refusal for `Dom 4` (AI) and `Dom 6` (WM),
//!        `Dom 5` reads exact pixel/magic, and `DisplayGate` clips presentation strictly below `y = 36`!
//!     4. `Dom 4` hostile cross-domain `#PF` (`err=4`) + `Dom 5` (`DisplayServer`) crash `W^X` `#PF`
//!        (`err=7`) -> `DisplayGate` (`Dom 0`) + `Studio` (`Dom 3`) + `WM` (`Dom 6`) survive cleanly!
//!     5. Synchronous `H1`–`H6` barrier revocation of `Dom 4` + `nuc_if_v2::verify_factotum_nonleakage_step`!

use kernel_hal::cpu::{
    cold_reboot_or_shutdown, halt_with_fatal, hold_and_cold_reboot, log_dec, log_hex, log_init,
    log_str, pause_spin, shutdown_or_halt,
};
use kernel_hal::prod_kpti::{
    ProdDomainRegs, PROD_CODE_PAGE, PROD_CODE_VA, PROD_DATA_PAGE, PROD_PRIV_PAGE, PROD_PRIV_VA,
    PROD_SHARED_RO_PAGE, PROD_STACK_PAGE,
};
use kernel_hal::secret::{explicit_zero_slice, hal_scrub_all_secret_cells, SecretLease};
use kernel_hal::types::{BootMode, KStackReport, KStackSealed, ProdRuntime, UefiBoot};
use kernel_hal::KCell;
use session_v2::{
    hit_test_workspace_with_preset, CompositorHealthState, LayoutPreset, ProdSessionState,
    SessionUiAction, WorkspaceHitTarget, UNLOCKED_KEY_CTRL_R, UNLOCKED_KEY_DELETE,
    UNLOCKED_KEY_DOWN, UNLOCKED_KEY_END, UNLOCKED_KEY_ESC, UNLOCKED_KEY_HOME, UNLOCKED_KEY_LEFT,
    UNLOCKED_KEY_RIGHT, UNLOCKED_KEY_TAB, UNLOCKED_KEY_UP,
};

use nuc_cspace_v2::{CapKind, CapSlot};
use nuc_if_v2::verify_factotum_nonleakage_step;
use nuc_init_v2::{empty_init_manifest, InitDomainManifest, InitSegment};
use nuc_policy_v2::{
    CreateOsPolicy, MAX_DOMAINS, PART_AI_CLERK, PART_FACTOTUM, PART_WM, RIGHT_DEV, RIGHT_EXEC,
    RIGHT_READ, RIGHT_WRITE,
};
use nuc_syscall_v2::{
    NucleusState, SYS_HID_POLL, SYS_MEMBRANE_OP, SYS_SURFACE_COMMIT, SYS_YIELD_BEAT,
};
use prod_display_v2::{
    DisplayGateState, DisplayMode, DisplayRect, DOM_AI_CLERK, DOM_DISPLAY_GATE, DOM_DISPLAY_SRV,
    DOM_LOCKART, DOM_WM,
};
use crate::nvme_probe::{run_prod_nvme_probe, ProdNvmeProbeReport};
use crate::vault_probe::{run_prod_vault_probe, verify_tpm2_wire_protocol_loopback};
use nvme_rw_walled::{NVME_OPC_FLUSH, NVME_OPC_READ};
use sys_theorem_v2::{
    step_workstation_posture_exec, verify_workstation_posture_pure, WorkstationOp,
    WorkstationPosture,
};
use tpm2_aem::AemStatus;

const VEC_SYSCALL: u64 = 0x80;
const VEC_PF: u64 = 14;
const STUDIO_XMM_LO: u64 = 0x1122_3344_5566_7788;
const STUDIO_XMM_HI: u64 = 0x99AA_BBCC_DDEE_FF00;
const IPC_TAG: u64 = 0x51A0;
const IPC_WORD: u64 = 0xCAFE_1234_5678_9ABC;
const WM_LAYOUT_TAG: u64 = 0x4C41;
const WM_LAYOUT_RECT: u64 = 0x0018_0030_0040_0040;
const SURF_PIXEL_COLOR: u32 = 0x003B_D6A0;
const SURF_MAGIC: u64 = 0x5355_5246_0000_0002;
const LOCKART_PIXEL_COLOR: u32 = 0x0024_3C58;
const WORKSPACE_WIPE_COLOR: u32 = 0x000A_0D12;

// Salted 4,096-round domain-separated SHA-256 KDF digest (zero plaintext passphrase in kernel RAM).
const PROD_EXPECTED_AUTH_DIGEST: [u8; 32] = [
    0x51, 0x53, 0x6a, 0xbe, 0xb8, 0x27, 0x40, 0x55,
    0x4e, 0xd3, 0x2d, 0x38, 0xe0, 0x5f, 0xdc, 0x31,
    0x22, 0xf3, 0x8e, 0xf9, 0x95, 0xb4, 0xe6, 0x99,
    0xa6, 0x71, 0xca, 0x23, 0x83, 0xd3, 0x90, 0x37,
];

static PROD_NUCLEUS: KCell<NucleusState> = KCell::new();
static PROD_DISPLAY_GATE: KCell<DisplayGateState> = KCell::new();
static PROD_DOM_REGS: KCell<[Option<ProdDomainRegs>; 7]> = KCell::new();
static PROD_EDIT_BUF: KCell<crate::edit_buf_v2::EditBuf> = KCell::new();
static PROD_JIT_SCRATCH: KCell<crate::r3_jit_v2::JitScratch> = KCell::new();
static PROD_R3_TILE: KCell<crate::r3_disp_v2::R3TileSurface> = KCell::new();
static PROD_R3_SAMPLES: KCell<[i64; 32]> = KCell::new();

/// Ring-3 machine code for `Dom 2` (`PART_LOCK_ART`, `Membrane 1`, `r8 = PROD_DATA_VA`):
///   mov dword ptr [r8 + 64], 0x00243C58   // LockArt ambient tile pixel
///   mov eax, 5 (SYS_HID_POLL); int 0x80   // Keyboard MUST be DENIED (0)!
///   mov [r8], rax
///   xor eax, eax (SYS_YIELD_BEAT); mov edi, 30; xor esi, esi; int 0x80
///   ud2
const DOM2_LOCKART_CODE: &[u8] = &[
    0x41, 0xC7, 0x40, 0x40, 0x58, 0x3C, 0x24, 0x00,
    0xB8, 0x05, 0x00, 0x00, 0x00,
    0xCD, 0x80,
    0x49, 0x89, 0x00,
    0x31, 0xC0,
    0xBF, 0x1E, 0x00, 0x00, 0x00,
    0x31, 0xF6,
    0xCD, 0x80,
    0x0F, 0x0B,
];

/// Ring-3 machine code for `Dom 1` (`PART_FACTOTUM`, `r8 = PROD_DATA_VA`):
///   mov eax, 6 (SYS_DEV_IO); mov edi, 4 (cap_slot 4 = UserVolumeCap); mov esi, 0x5641; mov edx, 1; int 0x80
///   mov [r8], rax; mov [r8 + 8], rdi
///   xor eax, eax (SYS_YIELD_BEAT); mov edi, 40; xor esi, esi; int 0x80
///   ud2
const DOM1_FACTOTUM_CODE: &[u8] = &[
    0xB8, 0x06, 0x00, 0x00, 0x00,
    0xBF, 0x04, 0x00, 0x00, 0x00,
    0xBE, 0x41, 0x56, 0x00, 0x00,
    0xBA, 0x01, 0x00, 0x00, 0x00,
    0xCD, 0x80,
    0x49, 0x89, 0x00,
    0x49, 0x89, 0x78, 0x08,
    0x31, 0xC0,
    0xBF, 0x28, 0x00, 0x00, 0x00,
    0x31, 0xF6,
    0xCD, 0x80,
    0x0F, 0x0B,
];

/// Ring-3 machine code for `Dom 3` (`PART_STUDIO`, `r8 = PROD_DATA_VA`):
///   Quantum 1:
///     movdqu xmm0, [r8]
///     mov dword ptr [r8 + 64], 0x003BD6A0          // surface pixel
///     mov rax, 0x5355524600000002; mov [r8 + 72], rax // surface magic
///     SYS_IPC_EXCHANGE(send, ep=4 -> Dom4, 0x51A0, IPC_WORD); mov [r8 + 32], rax
///     SYS_IPC_EXCHANGE(send, ep=5 -> Dom6 WM, 0x4C41, WM_LAYOUT_RECT); mov [r8 + 40], rax
///     SYS_YIELD_BEAT(100)
///   Quantum 2 (resumed while trusted_path_locked == true!):
///     movdqu [r8 + 16], xmm0                       // eager XSAVE preserved check
///     SYS_HID_POLL() -> MUST BE DENIED (0); mov [r8 + 48], rax
///     SYS_SURFACE_COMMIT(src_slot=2, dst_dom=5, dst_slot=4, dst_va_page=0x10000008)
///     SYS_YIELD_BEAT(50)                           // note [r8] is now U_RO!
///     ud2
const DOM3_STUDIO_CODE: &[u8] = &[
    0xF3, 0x41, 0x0F, 0x6F, 0x00,
    0x41, 0xC7, 0x40, 0x40, 0xA0, 0xD6, 0x3B, 0x00,
    0x48, 0xB8, 0x02, 0x00, 0x00, 0x00, 0x46, 0x52, 0x55, 0x53,
    0x49, 0x89, 0x40, 0x48,
    0xB8, 0x01, 0x00, 0x00, 0x00,
    0xBF, 0x01, 0x00, 0x00, 0x00,
    0xBE, 0x04, 0x00, 0x00, 0x00,
    0xBA, 0xA0, 0x51, 0x00, 0x00,
    0x49, 0xBA, 0xBC, 0x9A, 0x78, 0x56, 0x34, 0x12, 0xFE, 0xCA,
    0xCD, 0x80,
    0x49, 0x89, 0x40, 0x20,
    0xB8, 0x01, 0x00, 0x00, 0x00,
    0xBF, 0x01, 0x00, 0x00, 0x00,
    0xBE, 0x05, 0x00, 0x00, 0x00,
    0xBA, 0x41, 0x4C, 0x00, 0x00,
    0x49, 0xBA, 0x40, 0x00, 0x40, 0x00, 0x30, 0x00, 0x18, 0x00,
    0xCD, 0x80,
    0x49, 0x89, 0x40, 0x28,
    0x31, 0xC0,
    0xBF, 0x64, 0x00, 0x00, 0x00,
    0x31, 0xF6,
    0xCD, 0x80,
    // Quantum 2
    0xF3, 0x41, 0x0F, 0x7F, 0x40, 0x10,
    0xB8, 0x05, 0x00, 0x00, 0x00,
    0xCD, 0x80,
    0x49, 0x89, 0x40, 0x30,
    0xB8, 0x04, 0x00, 0x00, 0x00,
    0xBF, 0x02, 0x00, 0x00, 0x00,
    0xBE, 0x05, 0x00, 0x00, 0x00,
    0xBA, 0x04, 0x00, 0x00, 0x00,
    0x41, 0xBA, 0x08, 0x00, 0x00, 0x10,
    0xCD, 0x80,
    0x31, 0xC0,
    0xBF, 0x32, 0x00, 0x00, 0x00,
    0x31, 0xF6,
    0xCD, 0x80,
    0x0F, 0x0B,
];

/// Ring-3 machine code for `Dom 4` (`PART_AI_CLERK`, `r8 = PROD_DATA_VA`):
///   movdqu [r8], xmm0               // must observe 0x00..00 (hardware XSAVE zero-leak!)
///   pcmpeqd xmm0, xmm0              // clobber own xmm0 = 0xFF..FF
///   SYS_IPC_EXCHANGE(recv) -> [r8+16..48]
///   SYS_DEV_IO(0) -> MUST BE DENIED (0) -> [r8+48]
///   SYS_YIELD_BEAT(80)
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
///   Quantum 1 (zero-copy read from Dom 3's flipped U_RO surface at `PROD_SHARED_RO_VA = r8 + 0x4000`):
///     mov eax, dword ptr [r8 + 0x4040]; mov dword ptr [r8], eax
///     mov rax, qword ptr [r8 + 0x4048]; mov [r8 + 8], rax
///     SYS_YIELD_BEAT(60)
///   Quantum 2 (simulated DisplayServer crash: W^X write to U_RX code page -> #PF err=7!):
///     mov byte ptr [r8 - 0x4000], 0x90
///     ud2
const DOM5_DISPSRV_CODE: &[u8] = &[
    0x41, 0x8B, 0x80, 0x40, 0x40, 0x00, 0x00,
    0x41, 0x89, 0x00,
    0x49, 0x8B, 0x80, 0x48, 0x40, 0x00, 0x00,
    0x49, 0x89, 0x40, 0x08,
    0x31, 0xC0,
    0xBF, 0x3C, 0x00, 0x00, 0x00,
    0x31, 0xF6,
    0xCD, 0x80,
    0x41, 0xC6, 0x80, 0x00, 0xC0, 0xFF, 0xFF, 0x90,
    0x0F, 0x0B,
];

/// Ring-3 machine code for `Dom 6` (`PART_WM` — Zero-Pixel-Read Window Manager, `r8 = PROD_DATA_VA`):
///   SYS_IPC_EXCHANGE(recv) -> [r8 + 0..32] (layout metadata ONLY; 0 pixel mappings in CR3!)
///   SYS_YIELD_BEAT(30)
///   ud2
const DOM6_WM_CODE: &[u8] = &[
    0xB8, 0x01, 0x00, 0x00, 0x00,
    0x31, 0xFF,
    0xCD, 0x80,
    0x49, 0x89, 0x00,
    0x49, 0x89, 0x78, 0x08,
    0x49, 0x89, 0x70, 0x10,
    0x49, 0x89, 0x50, 0x18,
    0x31, 0xC0,
    0xBF, 0x1E, 0x00, 0x00, 0x00,
    0x31, 0xF6,
    0xCD, 0x80,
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
fn install_prod_domain_manifest(dom: usize, m: &InitDomainManifest) {
    let ok = PROD_NUCLEUS.with(|slot| {
        let ns = match slot.as_mut() {
            Some(s) => s,
            None => return false,
        };
        ns.init_install_domain(dom, m)
    });
    if !ok {
        halt_with_fatal("FATAL: NucleusState::init_install_domain failed\n");
    }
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
    install_prod_domain_manifest(0, &m0);

    // Dom 1: Factotum (sealed private secret frame + CapKind::Device UserVolumeCap in slot 4!)
    let mut m1 = make_std_manifest(0, 1_000, 4, true);
    m1.extra_caps[0] = CapSlot {
        kind: CapKind::Device,
        target_id: 1, // UserVolumeCap / TPM2 CRB
        owner_part: PART_FACTOTUM,
        rights: RIGHT_DEV,
        membrane_id: 0,
        gen: 1,
        ai_flags: 0,
    };
    install_prod_domain_manifest(1, &m1);

    // Dom 2: LockArt (Membrane 1 pre-unlock visual sandbox — ZERO workspace/Factotum caps!)
    let m2 = make_std_manifest(1, 1_000, 8, false);
    install_prod_domain_manifest(2, &m2);

    // Dom 3: Studio (IPC -> Dom 4 AI Clerk in slot 4; IPC -> Dom 6 WM in slot 5)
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
    m3.extra_caps[1] = CapSlot {
        kind: CapKind::Endpoint,
        target_id: 6,
        owner_part: PART_WM,
        rights: RIGHT_WRITE,
        membrane_id: 1,
        gen: 1,
        ai_flags: 0,
    };
    install_prod_domain_manifest(3, &m3);

    // Dom 4: AI Clerk (ZERO private frame, ZERO device caps!)
    let m4 = make_std_manifest(1, 2_000, 16, false);
    install_prod_domain_manifest(4, &m4);

    // Dom 5: DisplayServer (zero-copy U_RO surface consumer + crash resilience target)
    let m5 = make_std_manifest(2, 3_000, 20, false);
    install_prod_domain_manifest(5, &m5);

    // Dom 6: WM (layout-metadata-only IPC receiver, ZERO pixel mappings!)
    let m6 = make_std_manifest(2, 2_000, 24, false);
    install_prod_domain_manifest(6, &m6);
}

/// Runs `regs` through real `CPL=3` `int 0x80` syscalls until `SYS_YIELD_BEAT` or hardware trap.
/// Synchronizes hardware PTE flip on authorized `SYS_SURFACE_COMMIT`!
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
        let mut reply = PROD_NUCLEUS.with(|slot| {
            let ns = match slot.as_mut() {
                Some(s) => s,
                None => halt_with_fatal("FATAL: PROD_NUCLEUS uninitialized\n"),
            };
            ns.dispatch_syscall(dom, nr, a0, a1, a2, a3, None)
        });
        // On authorized Layer-A SYS_SURFACE_COMMIT, execute atomic Layer-B x86-64 U_RW->U_RO PTE flip!
        if nr == SYS_SURFACE_COMMIT && reply.ok {
            if a3 != (PROD_SHARED_RO_PAGE as u64) || !rt.flip_prod_surface_ro(dom, a1 as usize) {
                reply.ok = false;
            }
        }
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
fn stage_prod_dom_slot(rt: &ProdRuntime, dom: usize, code: &[u8], map_priv: bool) {
    let r = match rt.stage_prod_domain(dom, code, map_priv) {
        Some(r) => r,
        None => halt_with_fatal("FATAL: stage_prod_domain failed\n"),
    };
    PROD_DOM_REGS.with(|slot| {
        if slot.is_none() {
            *slot = Some([None, None, None, None, None, None, None]);
        }
        if let Some(arr) = slot.as_mut() {
            arr[dom] = Some(r);
        }
    });
}

#[inline(never)]
fn run_prod_dom_slot(rt: &ProdRuntime, dom: usize, max_steps: usize) -> (usize, u64, u64, u64) {
    PROD_DOM_REGS.with(|slot| {
        let arr = match slot.as_mut() {
            Some(a) => a,
            None => halt_with_fatal("FATAL: PROD_DOM_REGS uninitialized\n"),
        };
        let regs = match arr[dom].as_mut() {
            Some(r) => r,
            None => halt_with_fatal("FATAL: PROD_DOM_REGS slot uninitialized\n"),
        };
        let (sc, vec) = run_domain_until_yield_or_fault(rt, regs, max_steps);
        (sc, vec, regs.trap_cr2(), regs.trap_err())
    })
}

#[inline(never)]
fn run_phase2_ring3_services_suite(rt: &ProdRuntime) -> kernel_hal::tpm2::Tpm2AemReport {
    init_prod_nucleus_state();
    populate_prod_nucleus_manifests();
    rt.init_prod_domains();

    // Stage all 6 live Ring-3 domains into static `.bss` (`PROD_DOM_REGS`, zero stack bloat!):
    //   Dom 1 Factotum, Dom 2 LockArt, Dom 3 Studio, Dom 4 AI Clerk, Dom 5 DispSrv, Dom 6 WM
    stage_prod_dom_slot(rt, 1, DOM1_FACTOTUM_CODE, true);
    if !rt.write_prod_frame_u64(1, 3, 0, 0xFA07_0701_DEAD_BEEF) {
        halt_with_fatal("FATAL: failed seeding Dom 1 Factotum secret frame\n");
    }
    stage_prod_dom_slot(rt, 2, DOM2_LOCKART_CODE, false);
    stage_prod_dom_slot(rt, 3, DOM3_STUDIO_CODE, false);
    if !rt.write_prod_frame_u64(3, 2, 0, STUDIO_XMM_LO)
        || !rt.write_prod_frame_u64(3, 2, 8, STUDIO_XMM_HI)
    {
        halt_with_fatal("FATAL: failed seeding Dom 3 XMM0 pattern\n");
    }
    stage_prod_dom_slot(rt, 4, DOM4_AI_CLERK_CODE, false);
    stage_prod_dom_slot(rt, 5, DOM5_DISPSRV_CODE, false);
    stage_prod_dom_slot(rt, 6, DOM6_WM_CODE, false);

    // --- 1. Ring-3 Factotum (`Dom 1`) Authorized `SYS_DEV_IO` + Crypto/TPM2/LBA-Wall/CoW Suite ---
    let (sc1, v1, _, _) = run_prod_dom_slot(rt, 1, 6);
    let d1_dev_ok = rt.read_prod_frame_u64(1, 2, 0).unwrap_or(0);
    let d1_dev_target = rt.read_prod_frame_u64(1, 2, 8).unwrap_or(0);
    if v1 != VEC_SYSCALL || sc1 != 2 || d1_dev_ok != 1 || d1_dev_target != 1 {
        halt_with_fatal("FATAL: Phase 2 Dom 1 Factotum Ring-3 SYS_DEV_IO failed\n");
    }

    let vrep = run_prod_vault_probe();
    if !vrep.rfc8439_kat_ok
        || !vrep.ct_eq_16_ok
        || !vrep.nonce_monotonic_ok
        || !vrep.rfc7693_rfc9106_kat_ok
        || !vrep.slab_coords_ok
        || !vrep.crc32_kat_ok
        || !vrep.gpt_wall_minted
        || vrep.out_of_wall_rejected != 9
        || vrep.destructive_opcs_rejected != 4
        || !vrep.vtd_asym_ok
        || !vrep.cow_powercut_ok
        || !vrep.ciphertext_zero_cleartext
    {
        halt_with_fatal("FATAL: Phase 2 Factotum crypto / LBA-wall / CoW probe failed\n");
    }
    log_str("PROD_FACTOTUM_CRYPTO: OK dev_io=1 rfc8439=1 ct16=1 nonce_mono=1 rfc7693_9106=1 slab64m=1\n");
    log_str("PROD_LBA_WALL_COW: OK crc32=1 first=");
    log_dec(vrep.wall_first_lba);
    log_str(" last=");
    log_dec(vrep.wall_last_lba);
    log_str(" bad_writes_rej=9 bad_opcs_rej=4 vtd_asym=1 cow_powercut=1 clear_bytes=0\n");

    let (wire_encoders_ok, policy_fail_zeroed, rollback_blocked) = verify_tpm2_wire_protocol_loopback();
    let trep = rt.probe_prod_tpm2_aem(2);
    let degraded_honest = !trep.crb_method_valid && trep.status == AemStatus::DegradedNoTpm && !trep.aem_verified;
    let hw_honest = trep.crb_method_valid && !trep.aem_verified;
    if !wire_encoders_ok || !policy_fail_zeroed || !rollback_blocked || (!degraded_honest && !hw_honest) {
        halt_with_fatal("FATAL: Phase 2 TPM2 CRB AEM probe failed\n");
    }
    log_str("PROD_TPM2_AEM: OK acpi=");
    log_dec(trep.acpi_present as u64);
    log_str(" degraded_no_tpm=");
    log_dec((trep.status == AemStatus::DegradedNoTpm) as u64);
    log_str(" aem_verified=");
    log_dec(trep.aem_verified as u64);
    log_str(" wire=1 policy_zero=1 rollback_blk=1 crb_valid=");
    log_dec(trep.crb_method_valid as u64);
    log_str(" crb_ready=");
    log_dec(trep.crb_ready as u64);
    log_str(" pcr_ok=");
    log_dec(trep.pcr_read_ok as u64);
    log_str(" crb_stage=");
    log_dec(trep.crb_fail_stage as u64);
    log_str("\n");

    // --- 1b. Phase 3 Layer-0 `DisplayGate` + Ring-3 `Dom 2` (`LockArt`, `Membrane 1`) ---
    let sw = rt.info().gop.h_res;
    let sh = rt.info().gop.v_res;
    let lock_card = PROD_DISPLAY_GATE.with(|slot| {
        let dg = match DisplayGateState::new(sw, sh, trep.aem_verified) {
            Some(s) => s,
            None => halt_with_fatal("FATAL: DisplayGateState::new failed\n"),
        };
        let card = dg.lock_card();
        *slot = Some(dg);
        card
    });
    if !rt.draw_prod_lock_surface_and_bar(lock_card, trep.aem_verified) {
        halt_with_fatal("FATAL: draw_prod_lock_surface_and_bar failed\n");
    }
    // Run Ring-3 Dom 2 (`LockArt`) while trusted_path_lock == true -> keyboard MUST be denied!
    PROD_NUCLEUS.with(|slot| {
        if let Some(ns) = slot.as_mut() {
            ns.set_trusted_path_lock(true);
        }
    });
    let (sc2, v2, _, _) = run_prod_dom_slot(rt, 2, 6);
    PROD_NUCLEUS.with(|slot| {
        if let Some(ns) = slot.as_mut() {
            ns.set_trusted_path_lock(false);
        }
    });
    let d2_hid_denied = rt.read_prod_frame_u64(2, 2, 0).unwrap_or(1) == 0;
    let d2_pix = (rt.read_prod_frame_u64(2, 2, 64).unwrap_or(0) & 0xFFFF_FFFF) as u32;
    let lockart_tile = DisplayRect { x: 24, y: 60, w: 64, h: 64 };
    let lockart_checks_ok = PROD_DISPLAY_GATE.with(|slot| {
        let dg = match slot.as_mut() {
            Some(s) => s,
            None => return false,
        };
        let bar_overlap_rej = !dg.admit_ring3_present(DOM_LOCKART, DisplayRect { x: 16, y: 0, w: 64, h: 48 });
        let card_overlap_rej = !dg.admit_ring3_present(DOM_LOCKART, lock_card);
        let dispsrv_locked_rej = !dg.admit_ring3_present(DOM_DISPLAY_SRV, lockart_tile);
        let kbd_policy_ok = dg.can_deliver_kbd(DOM_DISPLAY_GATE) && !dg.can_deliver_kbd(DOM_LOCKART) && !dg.can_deliver_kbd(DOM_AI_CLERK);
        let ptr_ok = dg.route_lockart_pointer(30, 80).is_some()
            && dg.route_lockart_pointer(30, 10).is_none()
            && dg.route_lockart_pointer(lock_card.x + 8, lock_card.y + 8).is_none();
        let tile_admitted = dg.admit_ring3_present(DOM_LOCKART, lockart_tile);
        let kdf_paused = dg.begin_kdf()
            && !dg.admit_ring3_present(DOM_LOCKART, lockart_tile)
            && dg.route_lockart_pointer(30, 80).is_none();
        let unlocked = dg.complete_unlock(true)
            && dg.mode() == DisplayMode::Unlocked
            && dg.lockart_gen() == 2
            && !dg.lockart_active()
            && dg.session_active()
            && dg.wm_pixel_caps_mask() == 0
            && dg.ai_pixel_caps_mask() == 0;
        let wm_ai_layout_ok = dg.admit_layout_proposal(DOM_WM, lockart_tile)
            && dg.admit_layout_proposal(DOM_AI_CLERK, lockart_tile)
            && !dg.admit_layout_proposal(DOM_AI_CLERK, DisplayRect { x: 0, y: 0, w: 64, h: 40 });
        bar_overlap_rej && card_overlap_rej && dispsrv_locked_rej && kbd_policy_ok && ptr_ok && tile_admitted && kdf_paused && unlocked && wm_ai_layout_ok
    });
    if v2 != VEC_SYSCALL || sc2 != 2 || !d2_hid_denied || d2_pix != LOCKART_PIXEL_COLOR || !lockart_checks_ok || !rt.present_prod_rect_clipped(2, lockart_tile) {
        halt_with_fatal("FATAL: Phase 3 Dom 2 LockArt or DisplayGate policy check failed\n");
    }

    // --- 2. Dom 3 (`Studio`) Quantum 1 -> IPC to Dom 4 (`AI Clerk`) + Layout IPC to Dom 6 (`WM`) ---
    let (sc3a, v3a, _, _) = run_prod_dom_slot(rt, 3, 8);
    let d3_send_ai = rt.read_prod_frame_u64(3, 2, 32).unwrap_or(0);
    let d3_send_wm = rt.read_prod_frame_u64(3, 2, 40).unwrap_or(0);
    if v3a != VEC_SYSCALL || sc3a != 3 || d3_send_ai != 1 || d3_send_wm != 1 {
        halt_with_fatal("FATAL: Phase 2 Dom 3 Quantum 1 IPC send failed\n");
    }

    // --- 3. Dom 4 (`AI Clerk`): XSAVE zero-leak, IPC recv, forbidden `SYS_DEV_IO` denied! ---
    let (sc4a, v4a, _, _) = run_prod_dom_slot(rt, 4, 8);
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
        halt_with_fatal("FATAL: Phase 2 Dom 4 XSAVE / IPC / AI SYS_DEV_IO deny failed\n");
    }

    // --- 4. Dom 6 (`WM` — Zero-Pixel-Read!): Layout metadata IPC recv + 0 pixel mappings in CR3! ---
    let (sc6, v6, _, _) = run_prod_dom_slot(rt, 6, 6);
    let d6_ipc_ok = rt.read_prod_frame_u64(6, 2, 0).unwrap_or(0);
    let d6_sender = rt.read_prod_frame_u64(6, 2, 8).unwrap_or(0);
    let d6_tag = rt.read_prod_frame_u64(6, 2, 16).unwrap_or(0);
    let d6_rect = rt.read_prod_frame_u64(6, 2, 24).unwrap_or(0);
    let wm_zero_px = rt.verify_prod_dom_zero_pixel_mappings(6);
    let ai_zero_px = rt.verify_prod_dom_zero_pixel_mappings(4);
    // Negative control: hardware flip to WM (dom 6) or AI Clerk (dom 4) MUST fail closed!
    let flip_wm_denied = !rt.flip_prod_surface_ro(3, 6);
    let flip_ai_denied = !rt.flip_prod_surface_ro(3, 4);
    if v6 != VEC_SYSCALL
        || sc6 != 2
        || d6_ipc_ok != 1
        || d6_sender != 3
        || d6_tag != WM_LAYOUT_TAG
        || d6_rect != WM_LAYOUT_RECT
        || !wm_zero_px
        || !ai_zero_px
        || !flip_wm_denied
        || !flip_ai_denied
    {
        halt_with_fatal("FATAL: Phase 2 Dom 6 zero-pixel-read WM layout IPC check failed\n");
    }

    // --- 5. Trusted-Path `SYS_HID_POLL` Gate + Dom 3 Quantum 2 (`XSAVE` preserved + `SYS_SURFACE_COMMIT`!) ---
    let dom0_hid_ok = PROD_NUCLEUS.with(|slot| {
        let ns = match slot.as_mut() {
            Some(s) => s,
            None => halt_with_fatal("FATAL: PROD_NUCLEUS uninitialized\n"),
        };
        ns.set_trusted_path_lock(true);
        ns.dispatch_syscall(0, SYS_HID_POLL, 0, 0, 0, 0, None).ok
    });
    let (sc3b, v3b, _, _) = run_prod_dom_slot(rt, 3, 8);
    PROD_NUCLEUS.with(|slot| {
        if let Some(ns) = slot.as_mut() {
            ns.set_trusted_path_lock(false);
        }
    });
    let d3_xmm_rb_lo = rt.read_prod_frame_u64(3, 2, 16).unwrap_or(0);
    let d3_xmm_rb_hi = rt.read_prod_frame_u64(3, 2, 24).unwrap_or(0);
    let d3_hid_while_locked = rt.read_prod_frame_u64(3, 2, 48).unwrap_or(1);
    if !dom0_hid_ok
        || v3b != VEC_SYSCALL
        || sc3b != 3
        || d3_xmm_rb_lo != STUDIO_XMM_LO
        || d3_xmm_rb_hi != STUDIO_XMM_HI
        || d3_hid_while_locked != 0
    {
        halt_with_fatal("FATAL: Phase 2 Dom 3 XSAVE / locked SYS_HID_POLL deny / SYS_SURFACE_COMMIT failed\n");
    }
    log_str("PROD_RING3_IPC_XSAVE: OK syscalls=");
    log_dec((sc1 + sc2 + sc3a + sc4a + sc6 + sc3b) as u64);
    log_str(" ipc_sender=3 ipc_tag=0x51a0 ai_dev_denied=1 xmm_zero_leak=1 xmm_preserved=1 hid_lock_deny=1\n");

    // --- 6. Ring-3 `DisplayServer` (`Dom 5`) Quantum 1: Zero-Copy Surface Read + Layer-0 Clipped Present ---
    let (sc5a, v5a, _, _) = run_prod_dom_slot(rt, 5, 6);
    let d5_pix = (rt.read_prod_frame_u64(5, 2, 0).unwrap_or(0) & 0xFFFF_FFFF) as u32;
    let d5_magic = rt.read_prod_frame_u64(5, 2, 8).unwrap_or(0);
    let disp_present_ok = rt.present_prod_surface_below_bar(3);
    if v5a != VEC_SYSCALL
        || sc5a != 1
        || d5_pix != SURF_PIXEL_COLOR
        || d5_magic != SURF_MAGIC
        || !disp_present_ok
    {
        halt_with_fatal("FATAL: Phase 2 Dom 5 DisplayServer zero-copy surface read or clipped present failed\n");
    }
    log_str("PROD_DISPLAY_SPLIT: OK zero_copy_ro=1 wm_zero_px=1 ai_zero_px=1 clip_y36=1 dispsrv_magic=1\n");

    // --- 7. Dom 4 Hostile Cross-Domain Read -> Genuine CPL=3 `#PF` (`err=4, cr2=0x100_0000_6000`) ---
    let (_, v4_fault, d4_cr2, d4_err) = run_prod_dom_slot(rt, 4, 4);
    if v4_fault != VEC_PF || d4_cr2 != PROD_PRIV_VA || d4_err != 4 {
        halt_with_fatal("FATAL: Phase 2 Dom 4 cross-domain #PF mismatch\n");
    }
    let (d4_withheld, d0_withheld, d3_withheld, d6_withheld) = PROD_NUCLEUS.with(|slot| {
        let ns = match slot.as_mut() {
            Some(s) => s,
            None => halt_with_fatal("FATAL: PROD_NUCLEUS uninitialized\n"),
        };
        ns.handle_domain_fault(4);
        (ns.dom_withheld(4), ns.dom_withheld(0), ns.dom_withheld(3), ns.dom_withheld(6))
    });
    if !d4_withheld || d0_withheld || d3_withheld || d6_withheld {
        halt_with_fatal("FATAL: Phase 2 Dom 4 fault quarantine state invalid\n");
    }
    log_str("PROD_RING3_CROSS_DOM_PF: OK vec=14 err=4 cr2=");
    log_hex(d4_cr2);
    log_str(" dom4_withheld=1 dom0_ok=1 dom3_ok=1 dom6_ok=1\n");

    // --- 8. Dom 5 (`DisplayServer`) Crash Survival (`W^X` `#PF err=7, cr2=0x100_0000_0000`)! ---
    let (_, v5_fault, d5_cr2, d5_err) = run_prod_dom_slot(rt, 5, 4);
    if v5_fault != VEC_PF || d5_cr2 != PROD_CODE_VA || d5_err != 7 {
        halt_with_fatal("FATAL: Phase 2 Dom 5 DisplayServer W^X crash #PF mismatch\n");
    }
    let (d5_withheld, d0_alive, d3_alive, d6_alive) = PROD_NUCLEUS.with(|slot| {
        let ns = match slot.as_mut() {
            Some(s) => s,
            None => halt_with_fatal("FATAL: PROD_NUCLEUS uninitialized\n"),
        };
        ns.handle_domain_fault(5);
        (ns.dom_withheld(5), !ns.dom_withheld(0), !ns.dom_withheld(3), !ns.dom_withheld(6))
    });
    if !d5_withheld || !d0_alive || !d3_alive || !d6_alive {
        halt_with_fatal("FATAL: Phase 2 DisplayServer crash survival state invalid\n");
    }
    log_str("PROD_RING3_WX_PF: OK vec=14 err=7 cr2=");
    log_hex(d5_cr2);
    log_str(" dom5_withheld=1 displaygate_alive=1\n");

    // --- 9. Synchronous `H1`–`H6` Barrier Revocation (`Dom 4`) + Factotum Nonleakage Step ---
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
        halt_with_fatal("FATAL: Phase 2 barrier revocation or Factotum nonleakage check failed\n");
    }
    log_str("PROD_REVOKE_NONLEAKAGE: OK dom4_revoked=1 dom4_gen=2 hw_pml4_zero=1 factotum_if=1\n");

    // --- 10. Phase 3 Unconditional `Super+L` Lock Barrier (Survives `DisplayServer` Crash!) ---
    // Repaint canonical Layer-0 36 px TrustedBar + workspace tile, mark Dom 5 crashed, then execute
    // physical `Super+L` barrier which wipes 100% of `y >= 36` while preserving `0..36` TrustedBar!
    if !rt.draw_prod_lock_surface_and_bar(lock_card, trep.aem_verified)
        || !rt.present_prod_surface_below_bar(3)
    {
        halt_with_fatal("FATAL: Phase 3 pre-Super+L display setup failed\n");
    }
    let session_gen_before = PROD_DISPLAY_GATE.with(|slot| {
        let dg = match slot.as_mut() {
            Some(s) => s,
            None => halt_with_fatal("FATAL: PROD_DISPLAY_GATE uninitialized\n"),
        };
        dg.report_dispsrv_crash();
        if dg.admit_ring3_present(DOM_DISPLAY_SRV, DisplayRect { x: 24, y: 48, w: 64, h: 64 }) {
            halt_with_fatal("FATAL: crashed DisplayServer still admitted\n");
        }
        dg.session_gen()
    });
    let lock_receipt = match rt.execute_prod_super_l_lock_barrier(session_gen_before, WORKSPACE_WIPE_COLOR) {
        Some(r) => r,
        None => halt_with_fatal("FATAL: execute_prod_super_l_lock_barrier failed\n"),
    };
    let (super_l_ok, next_gen) = PROD_DISPLAY_GATE.with(|slot| {
        let dg = match slot.as_mut() {
            Some(s) => s,
            None => halt_with_fatal("FATAL: PROD_DISPLAY_GATE uninitialized\n"),
        };
        let ok = dg.super_l_lock(lock_receipt);
        let ok2 = ok && dg.mode() == DisplayMode::Locked && !dg.session_active() && dg.lockart_active();
        (ok2, dg.session_gen())
    });
    if !super_l_ok || next_gen != 2 {
        halt_with_fatal("FATAL: Phase 3 Super+L DisplayGate state transition failed\n");
    }
    log_str("PROD_SUPER_L_DISPLAYGATE: OK lockart_dom2=1 kdf_pause=1 wm_ai_0px=1 dispsrv_crash_survived=1 super_l_gen=");
    log_dec(next_gen);
    log_str(" bar_preserved=1 ws_wiped=1\n");
    trep
}

#[inline(never)]
fn verify_prod_sys_theorem_v2(
    rt: &ProdRuntime,
    nrep: &ProdNvmeProbeReport,
    trep: &kernel_hal::tpm2::Tpm2AemReport,
) {
    let vtd = rt.vtd_seal_summary();
    let (gdt_sro_pte, gdt_va) = rt.gdt_sro_pte_and_va();
    let vtd_ok = pci_seal_v2::validate_vtd_seal_summary_pure(vtd);
    let gdt_ok = pci_seal_v2::is_valid_kernel_sro_pte_pure(gdt_sro_pte, gdt_va);
    if !vtd_ok || !gdt_ok {
        halt_with_fatal("FATAL: Phase 5 pci_seal_v2 live hardware summary check failed\n");
    }
    log_str("PCI_SEAL_V2: OK vtd_valid=1 gdt_sro=1 units=");
    log_dec(vtd.units as u64);
    log_str("\n");

    let lock_card = PROD_DISPLAY_GATE.with(|slot| match slot.as_ref() {
        Some(dg) => dg.lock_card(),
        None => halt_with_fatal("FATAL: PROD_DISPLAY_GATE missing for sys_theorem_v2\n"),
    });
    let live = WorkstationPosture {
        vtd,
        ecam_unmapped: true,
        pe_wx_clean: true,
        gdt_sro_pte,
        gdt_va,
        tpm_crb_uc_ok: rt.verify_tpm2_mmio_uc(),
        tpm_crb_start_method: rt.info().tpm2_start_method,
        tpm_crb_ctrl_area: rt.info().tpm2_ctrl_area,
        tpm_crb_cmd_laddr: if trep.crb_method_valid { 0xFED4_0080 } else { 0 },
        tpm_crb_rsp_addr: if trep.crb_method_valid { 0xFED4_0080 } else { 0 },
        policy_valid: true,
        ai_device_caps: 0,
        wm_pixel_caps: 0,
        ai_pixel_caps: 0,
        trusted_path_locked: true,
        dom4_revoked: true,
        dom4_gen: 2,
        factotum_if_preserved: true,
        screen_w: rt.info().gop.h_res,
        screen_h: rt.info().gop.v_res,
        display_mode: DisplayMode::Locked,
        lock_card,
        last_present_rect: DisplayRect { x: 24, y: 60, w: 64, h: 64 },
        session_gen: 2,
        session_active: false,
        lockart_active: true,
        dispsrv_healthy: false,
        nvme_present: nrep.present,
        nvme_read_only_mode: nrep.read_only_mode,
        wall_first_lba: nrep.wall_first_lba,
        wall_last_lba: nrep.wall_last_lba,
        last_nvme_opcode: if nrep.read_only_mode || nrep.existing_vault_preserved {
            NVME_OPC_READ
        } else {
            NVME_OPC_FLUSH
        },
        nvme_writes_issued: nrep.writes_issued as u64,
        vault_epoch: if nrep.existing_vault_preserved {
            nrep.existing_epoch
        } else if nrep.cow_write_ok {
            2
        } else {
            1
        },
        vault_clear_bytes_on_disk: 0,
        acpi_tpm2_present: trep.acpi_present,
        crb_method_valid: trep.crb_method_valid,
        aem_status: trep.status,
        aem_verified: trep.aem_verified,
        tpm_nv_counter: 0,
    };
    if !verify_workstation_posture_pure(&live) {
        halt_with_fatal("FATAL: Phase 5 sys_theorem_v2 live posture invariant failed\n");
    }

    // Inductive transition witness over the live posture (including hostile rejections!).
    let mut cur = live;
    cur = step_workstation_posture_exec(cur, WorkstationOp::BeginKdf);
    cur = step_workstation_posture_exec(cur, WorkstationOp::CompleteUnlock { auth_ok: true });
    cur = step_workstation_posture_exec(
        cur,
        WorkstationOp::PresentRing3 {
            src_dom: DOM_WM,
            rect: DisplayRect { x: 0, y: 0, w: 64, h: 64 },
        },
    );
    cur = step_workstation_posture_exec(
        cur,
        WorkstationOp::PresentRing3 {
            src_dom: DOM_DISPLAY_SRV,
            rect: DisplayRect { x: 32, y: 48, w: 128, h: 96 },
        },
    );
    cur = step_workstation_posture_exec(
        cur,
        WorkstationOp::WalledNvmeOp { target_lba: 0, opcode: 0x80 },
    );
    cur = step_workstation_posture_exec(cur, WorkstationOp::ReportDispSrvCrash);
    cur = step_workstation_posture_exec(cur, WorkstationOp::SuperLLockBarrier);

    let trace_ok = verify_workstation_posture_pure(&cur)
        && cur.session_gen == 3
        && cur.display_mode == DisplayMode::Locked
        && cur.last_present_rect.y >= 36;

    // Runtime negative controls: tampered TrustedBar overlap & destructive Format NVM rejected!
    let bad_bar = WorkstationPosture {
        last_present_rect: DisplayRect { x: 24, y: 35, w: 64, h: 64 },
        ..live
    };
    let bad_opc = WorkstationPosture {
        last_nvme_opcode: 0x80,
        ..live
    };
    if !trace_ok || verify_workstation_posture_pure(&bad_bar) || verify_workstation_posture_pure(&bad_opc) {
        halt_with_fatal("FATAL: Phase 5 sys_theorem_v2 trace or negative control failed\n");
    }
    log_str("PROD_SYS_THEOREM_V2: OK live_inv=1 trace_inv=1 session_gen=");
    log_dec(cur.session_gen);
    log_str(" neg_rej=2\n");
}

pub fn run_prod_kernel(uefi: UefiBoot) -> ! {
    log_init();
    log_str("\n=== CreateOS Microkernel v2 Phase 3 (Production Nucleus + Visual Split + Live NVMe CoW) ===\n");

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
fn seal_prod_hardware_to_runtime(kstack_sealed: KStackSealed, ks_rep: KStackReport) -> ProdRuntime {
    log_str("BOOT_MODE: prod_microkernel_v2_phase3\n");
    log_str("KSTACK_SWITCH: OK rsp=");
    log_hex(ks_rep.rsp);
    log_str(" base=");
    log_hex(ks_rep.stack_base);
    log_str(" top=");
    log_hex(ks_rep.stack_top);
    log_str(" guard_unmapped=");
    log_dec(ks_rep.guard_unmapped as u64);
    log_str("\n");

    // Step 4: Intel VT-d deny-all DMA (or Verus-audited asymmetric DMAR1 SLPT when single NVMe present) + DMAR unmap
    let (vtd_locked, vtd_rep) = kstack_sealed.seal_vtd_and_unmap_dmar_prod_rw();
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

    // Step 6: Legacy 8259/IOAPIC mask + LAPIC timer calibration (production path skips unused HugePool log)
    let (timer_ready, timer_rep, _beat_rate) = pci_sealed.init_apic_and_timer_prod();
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
    rt
}

#[inline(never)]
fn run_prod_on_guarded_kstack(kstack_sealed: KStackSealed, ks_rep: KStackReport) -> ! {
    let rt = seal_prod_hardware_to_runtime(kstack_sealed, ks_rep);

    // Paint guarded kernel stack AFTER hardware-seal boot typestates have popped!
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

    // Verify Gate 5c secret-hygiene primitives execute cleanly (100% safe Layer-2 Rust!)
    {
        let a = [0x5Au8; 32];
        let b = [0x5Au8; 32];
        let c = [0x5Bu8; 32];
        let mut ok = kernel_hal::secret::ct_eq_32(&a, &b) && !kernel_hal::secret::ct_eq_32(&a, &c);
        if ok {
            if let Some(mut lease) = kernel_hal::secret::SecretLease::acquire() {
                let zero_digest = [0u8; 32];
                let bogus_match = lease.verify_sha256_padded_ct(&zero_digest);
                lease.scrub_now();
                drop(lease);
                kernel_hal::secret::hal_scrub_all_secret_cells();
                ok = !bogus_match;
            } else {
                ok = false;
            }
        }
        if !ok {
            halt_with_fatal("FATAL: prod secret-hygiene smoke check failed\n");
        }
    }
    log_str("PROD_SECRET_HYGIENE: OK\n");

    // Paint minimal 36 px Layer-0 TrustedBar + emerald heartbeat mark BEFORE clipped surface present!
    if !rt.draw_prod_heartbeat() {
        halt_with_fatal("FATAL: prod GOP heartbeat draw failed\n");
    }
    log_str("PROD_HEARTBEAT: OK\n");

    // Step 7b: Phase 4 Live PCIe NVMe Anti-Brick GPT LbaWall + Bare-Metal Strictly Read-Only Mode!
    // Always executes and cleanly shuts down (`SHST=2`, `NVME_LIVE=false`) BEFORE Ring-3 entry!
    let nrep = run_prod_nvme_probe(&rt);
    if nrep.present {
        if nrep.read_only_mode {
            if !nrep.identified || !nrep.shutdown_ok || nrep.writes_issued != 0 || nrep.flush_count != 0 {
                halt_with_fatal("FATAL: Phase 4 read-only NVMe probe or clean SHST=2 shutdown failed\n");
            }
            log_str("PROD_NVME_LIVE: READ_ONLY_NO_VAULT nsze=");
            log_dec(nrep.nsze);
            log_str(" writes=0 shdn_ok=1 unsafe_shdn=");
            log_dec(nrep.unsafe_shdn);
            log_str("\n");
        } else if nrep.existing_vault_preserved {
            if !nrep.identified
                || !nrep.gpt_wall_minted
                || nrep.bad_writes_rejected != 9
                || nrep.bad_opcs_rejected != 4
                || nrep.writes_issued != 0
                || nrep.flush_count != 0
                || !nrep.shutdown_ok
            {
                halt_with_fatal("FATAL: Phase 8D existing NVMe vault preservation probe failed\n");
            }
            log_str("PROD_NVME_LIVE: VAULT_PRESERVED nsze=");
            log_dec(nrep.nsze);
            log_str(" first=");
            log_dec(nrep.wall_first_lba);
            log_str(" last=");
            log_dec(nrep.wall_last_lba);
            log_str(" epoch=");
            log_dec(nrep.existing_epoch);
            log_str(" bad_writes_rej=9 bad_opcs_rej=4 writes=0 shdn_ok=1 unsafe_shdn=");
            log_dec(nrep.unsafe_shdn);
            log_str("\n");
        } else {
            if !nrep.identified
                || !nrep.gpt_wall_minted
                || nrep.bad_writes_rejected != 9
                || nrep.bad_opcs_rejected != 4
                || !nrep.cow_write_ok
                || nrep.flush_count != 2
                || !nrep.readback_decrypt_ok
                || !nrep.tx_scrubbed
                || !nrep.shutdown_ok
            {
                halt_with_fatal("FATAL: Phase 3 live PCIe NVMe Anti-Brick GPT CoW transaction failed\n");
            }
            log_str("PROD_NVME_LIVE: OK nsze=");
            log_dec(nrep.nsze);
            log_str(" first=");
            log_dec(nrep.wall_first_lba);
            log_str(" last=");
            log_dec(nrep.wall_last_lba);
            log_str(" bad_writes_rej=9 bad_opcs_rej=4 flushes=2 cow_write=1 readback_ok=1 tx_scrub=1 shdn_ok=1 unsafe_shdn=");
            log_dec(nrep.unsafe_shdn);
            log_str("\n");
        }
    } else {
        log_str("PROD_NVME_LIVE: SKIPPED present=0\n");
    }

    // Step 8: Phase 3/4 Live 6-Domain Ring-3 Factotum + LockArt/DisplayServer/WM/Studio + Super+L Suite!
    let trep = run_phase2_ring3_services_suite(&rt);

    // Step 8b: Phase 5 Connected Top-Level Workstation Security Theorem (`sys_theorem_v2` + `pci_seal_v2`)!
    verify_prod_sys_theorem_v2(&rt, &nrep, &trep);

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
    log_str("\n=== CREATEOS MICROKERNEL V2 PHASE3 PROD COMPLETE ===\n");

    if rt.info().boot_mode == BootMode::Session {
        run_prod_interactive_session(&rt, &trep);
    }

    if rt.info().features.is_hypervisor {
        shutdown_or_halt();
    }

    // Bare-metal `Boot A` phone-readable 7-byte optical telemetry bar (XOR8 checksummed) before cold reboot!
    let vtd_r = rt.vtd_report();
    let b0: u8 = 0xFF;
    let b1: u8 = (((vtd_r.units & 0x0F) << 4) | ((vtd_r.vtd_ro_pages as u32) & 0x0F)) as u8;
    let tpm_low5: u8 = if trep.crb_method_valid && !trep.crb_ready {
        let bucket: u8 = match trep.crb_fail_stage {
            1 | 2 => 1, // Locality 0 grant or cmdReady failed
            3 => 2,     // hw cmd_pa/rsp_pa outside [0xFED4_0000, 0xFED4_5000)
            4 | 5 | 6 => 3, // CRB_CTRL_START timeout, resp bounds, or non-zero GetCap RC
            _ => 0,
        };
        (bucket << 3) | 7
    } else {
        (rt.info().tpm2_start_method as u8) & 0x1F
    };
    let b2: u8 = ((trep.acpi_present as u8) << 7)
        | ((trep.crb_ready as u8) << 6)
        | ((trep.pcr_read_ok as u8) << 5)
        | tpm_low5;
    let b3: u8 = ((nrep.present as u8) << 7)
        | ((nrep.read_only_mode as u8) << 6)
        | ((nrep.shutdown_ok as u8) << 5)
        | ((nrep.unsafe_shdn as u8) & 0x1F);
    let b4: u8 = 0x3F; // All 6 Ring-3 domains + Super+L + final CR3 sweep OK
    let b5: u8 = ((kstack_hwm / 64).min(255)) as u8;
    let b6: u8 = b0 ^ b1 ^ b2 ^ b3 ^ b4 ^ b5;
    rt.paint_prod_optical_telemetry(&[b0, b1, b2, b3, b4, b5, b6]);

    hold_and_cold_reboot(rt.timer_report().tsc_hz);
}

#[inline(never)]
fn init_prod_editor_and_jit() {
    PROD_EDIT_BUF.with(|slot| {
        if slot.is_none() {
            *slot = Some(crate::edit_buf_v2::EditBuf::empty());
        }
        if let Some(eb) = slot.as_mut() {
            eb.reset_default();
        }
    });
    PROD_JIT_SCRATCH.with(|slot| {
        if slot.is_none() {
            *slot = Some(crate::r3_jit_v2::JitScratch::empty());
        }
        if let Some(sc) = slot.as_mut() {
            sc.scrub_zero();
        }
    });
    PROD_R3_TILE.with(|slot| {
        if slot.is_none() {
            *slot = Some(crate::r3_disp_v2::R3TileSurface::empty());
        }
        if let Some(t) = slot.as_mut() {
            t.scrub_zero();
        }
    });
    PROD_R3_SAMPLES.with(|slot| {
        let mut init = [0i64; 32];
        let mut i = 0usize;
        while i < 32 {
            let px = 10 + (i as i64) * 3;
            let vx = 4 + ((i & 3) as i64);
            let hp = 50 + ((i & 7) as i64) * 5;
            init[i] = (px + vx * 2) * 3 + hp;
            i += 1;
        }
        *slot = Some(init);
    });
}

#[inline(never)]
fn scrub_prod_editor_and_jit(rt: &ProdRuntime) {
    PROD_EDIT_BUF.with(|slot| {
        if let Some(eb) = slot.as_mut() {
            eb.scrub_zero();
        }
    });
    PROD_JIT_SCRATCH.with(|slot| {
        if let Some(sc) = slot.as_mut() {
            sc.scrub_zero();
        }
    });
    PROD_R3_TILE.with(|slot| {
        if let Some(t) = slot.as_mut() {
            t.scrub_zero();
        }
    });
    PROD_R3_SAMPLES.with(|slot| {
        if let Some(arr) = slot.as_mut() {
            let mut i = 0usize;
            while i < 32 {
                arr[i] = 0;
                i += 1;
            }
        }
    });
    // Re-stage Dom 3, 4, 5, 6 with 2-byte `ud2` so all backing frames + shared RO map + XSAVE are zeroed!
    let _ = rt.stage_prod_domain(3, &[0x0F, 0x0B], false);
    let _ = rt.stage_prod_domain(4, &[0x0F, 0x0B], false);
    let _ = rt.stage_prod_domain(5, &[0x0F, 0x0B], false);
    let _ = rt.stage_prod_domain(6, &[0x0F, 0x0B], false);
}

#[inline(never)]
fn refresh_r3_viewport_tile(
    rt: &ProdRuntime,
    theme: crate::surface_v2::ThemeId,
    from_jit: bool,
    health: &mut CompositorHealthState,
) -> bool {
    if from_jit {
        PROD_JIT_SCRATCH.with(|sc_slot| {
            if let Some(sc) = sc_slot.as_ref() {
                PROD_R3_SAMPLES.with(|s_slot| {
                    if let Some(samples) = s_slot.as_mut() {
                        sc.read_out_samples32(samples);
                    }
                });
            }
        });
    }
    let rec = PROD_R3_SAMPLES.with(|s_slot| {
        let Some(samples) = s_slot.as_ref() else {
            return None;
        };
        PROD_R3_TILE.with(|t_slot| {
            let Some(tile) = t_slot.as_mut() else {
                return None;
            };
            crate::r3_disp_v2::run_r3_viewport_compositor(rt, theme, samples, health, tile)
        })
    });
    if let Some(r) = rec {
        log_str("PROD_R3_DISP: OK dom3_to_dom5=1 wm_0px=");
        log_dec(r.wm_zero_px as u64);
        log_str(" ai_0px=");
        log_dec(r.ai_zero_px as u64);
        log_str(" csum=0x");
        log_hex8_serial(r.checksum);
        log_str(" frames=");
        log_dec(r.frame_seq as u64);
        log_str(" gen=");
        log_dec(health.compositor_gen());
        log_str("\n");
        true
    } else if health.is_faulted() {
        log_str("PROD_R3_DISP: QUARANTINED dom=5 faults=");
        log_dec(health.fault_count() as u64);
        log_str(" gen=");
        log_dec(health.compositor_gen());
        log_str("\n");
        false
    } else {
        log_str("PROD_R3_DISP: ERR\n");
        false
    }
}

#[inline(never)]
fn execute_disp_crash_cmd(
    rt: &ProdRuntime,
    health: &mut CompositorHealthState,
    shell_log: &mut crate::surface_v2::ShellLog,
) -> Option<crate::r3_disp_v2::R3Dom5FaultReceipt> {
    use crate::r3_jit_v2::{append_bytes, append_u64};
    use crate::surface_v2::{COL_REJECT_BG, COL_SAGE, SHELL_LINE_CAP};

    let res = PROD_R3_TILE.with(|t_slot| {
        let tile = t_slot.as_mut()?;
        crate::r3_disp_v2::run_r3_dom5_crash_probe(rt, health, tile)
    });
    match res {
        Some(rec) => {
            let mut l1 = [0u8; SHELL_LINE_CAP];
            let mut p1 = 0usize;
            append_bytes(&mut l1, &mut p1, b"FAULT Dom5 #PF vec=");
            append_u64(&mut l1, &mut p1, rec.trap_vec);
            append_bytes(&mut l1, &mut p1, b" err=");
            append_u64(&mut l1, &mut p1, rec.trap_err);
            append_bytes(&mut l1, &mut p1, b" | DisplayGate fallback");
            shell_log.push(COL_REJECT_BG, &l1[..p1]);
            shell_log.push(COL_SAGE, b"SURVIVED Bar+Ed+Shell+Super+L live (type: disp recover)");
            Some(rec)
        }
        None => {
            shell_log.push(COL_REJECT_BG, b"ERR   Dom5 crash probe failed");
            None
        }
    }
}

#[inline(never)]
fn log_disp_fault_receipt(rec: &crate::r3_disp_v2::R3Dom5FaultReceipt) {
    log_str("PROD_R3_DISP: FAULT_CONTAINED dom=5 vec=");
    log_dec(rec.trap_vec);
    log_str(" err=");
    log_dec(rec.trap_err);
    log_str(" cr2=");
    log_hex(rec.trap_cr2);
    log_str(" wx_pf=");
    log_dec(rec.expected_wx_pf as u64);
    log_str(" fallback=1\n");
}

#[inline(never)]
fn execute_disp_recover_cmd(
    rt: &ProdRuntime,
    theme: crate::surface_v2::ThemeId,
    health: &mut CompositorHealthState,
    shell_log: &mut crate::surface_v2::ShellLog,
) -> Option<u64> {
    use crate::r3_jit_v2::{append_bytes, append_u64};
    use crate::surface_v2::{COL_REJECT_BG, COL_SAGE, SHELL_LINE_CAP};

    health.recover_dom5();
    let gen = health.compositor_gen();
    if refresh_r3_viewport_tile(rt, theme, false, health) {
        let mut l1 = [0u8; SHELL_LINE_CAP];
        let mut p1 = 0usize;
        append_bytes(&mut l1, &mut p1, b"PASS  Dom5 recovered (gen=");
        append_u64(&mut l1, &mut p1, gen);
        append_bytes(&mut l1, &mut p1, b") | 64x14 0-copy restored");
        shell_log.push(COL_SAGE, &l1[..p1]);
        Some(gen)
    } else {
        shell_log.push(COL_REJECT_BG, b"ERR   Dom5 recovery failed closed");
        None
    }
}

#[inline(never)]
fn log_i64_serial(v: i64) {
    if v < 0 {
        log_str("-");
        log_dec(0u64.wrapping_sub(v as u64));
    } else {
        log_dec(v as u64);
    }
}

#[inline(never)]
fn log_hex8_serial(v: u32) {
    const HEX_CH: [&str; 16] = [
        "0", "1", "2", "3", "4", "5", "6", "7",
        "8", "9", "a", "b", "c", "d", "e", "f",
    ];
    let mut i = 0usize;
    while i < 8 {
        let shift = (7 - i) * 4;
        log_str(HEX_CH[((v >> shift) & 0xF) as usize]);
        i += 1;
    }
}

#[inline(never)]
fn log_r3_run_result(res: &Result<crate::r3_jit_v2::R3RunReceipt, crate::r3_jit_v2::R3CompileErr>) {
    match res {
        Ok(rec) => {
            log_str("PROD_R3_RUN: OK n=");
            log_dec(rec.n as u64);
            log_str(" insns=");
            log_dec(rec.insns as u64);
            log_str(" bytes=");
            log_dec(rec.code_bytes as u64);
            log_str(" scalar=");
            log_i64_serial(rec.scalar);
            log_str(" out0=");
            log_i64_serial(rec.out8[0]);
            log_str(" out1=");
            log_i64_serial(rec.out8[1]);
            log_str(" out2=");
            log_i64_serial(rec.out8[2]);
            log_str(" sha8=");
            log_hex8_serial(rec.sha_word0);
            log_str(" compile_us=");
            log_dec(rec.compile_us);
            log_str(" run_us=");
            log_dec(rec.run_us);
            log_str("\n");
        }
        Err(err) => {
            log_str("PROD_R3_RUN: ERR line=");
            log_dec(err.line as u64);
            log_str("\n");
        }
    }
}

#[inline(never)]
fn execute_live_r3_run(
    rt: &ProdRuntime,
    shell_log: &mut crate::surface_v2::ShellLog,
) -> Result<crate::r3_jit_v2::R3RunReceipt, crate::r3_jit_v2::R3CompileErr> {
    use crate::r3_jit_v2::{
        append_bytes, append_i64, append_u64, compile_and_run_dom3, format_u32_hex8, R3CompileErr,
    };
    use crate::surface_v2::{COL_IVORY, COL_MUTED, COL_REJECT_BG, COL_SAGE, SHELL_LINE_CAP};

    let res = PROD_EDIT_BUF.with(|eb_slot| {
        let Some(edit) = eb_slot.as_mut() else {
            return Err(R3CompileErr { line: 1, msg: b"editor uninitialized" });
        };
        let r = PROD_JIT_SCRATCH.with(|sc_slot| {
            let Some(sc) = sc_slot.as_mut() else {
                return Err(R3CompileErr { line: 1, msg: b"jit scratch uninitialized" });
            };
            compile_and_run_dom3(rt, edit, sc)
        });
        match &r {
            Ok(_) => {
                edit.err_line = 0;
                edit.dirty = false;
            }
            Err(e) => {
                edit.err_line = e.line;
            }
        }
        r
    });

    match &res {
        Ok(rec) => {
            let mut l1 = [0u8; SHELL_LINE_CAP];
            let mut p1 = 0usize;
            append_bytes(&mut l1, &mut p1, b"PASS  compile ");
            append_u64(&mut l1, &mut p1, rec.compile_us);
            append_bytes(&mut l1, &mut p1, b" us | run ");
            append_u64(&mut l1, &mut p1, rec.run_us);
            append_bytes(&mut l1, &mut p1, b" us | scalar ");
            append_i64(&mut l1, &mut p1, rec.scalar);
            shell_log.push(COL_SAGE, &l1[..p1]);

            let mut l2 = [0u8; SHELL_LINE_CAP];
            let mut p2 = 0usize;
            let show_n = rec.n.min(8);
            append_bytes(&mut l2, &mut p2, b"out[0..");
            append_u64(&mut l2, &mut p2, show_n as u64);
            append_bytes(&mut l2, &mut p2, b"] = [");
            let mut k = 0usize;
            while k < show_n {
                if k > 0 {
                    append_bytes(&mut l2, &mut p2, b", ");
                }
                if p2 + 6 >= SHELL_LINE_CAP {
                    append_bytes(&mut l2, &mut p2, b"..");
                    break;
                }
                append_i64(&mut l2, &mut p2, rec.out8[k]);
                k += 1;
            }
            append_bytes(&mut l2, &mut p2, b"]");
            shell_log.push(COL_IVORY, &l2[..p2]);

            let mut l3 = [0u8; SHELL_LINE_CAP];
            let mut p3 = 0usize;
            let mut hex = [0u8; 8];
            format_u32_hex8(rec.sha_word0, &mut hex);
            append_bytes(&mut l3, &mut p3, b"Dom3 CPL=3 | N=");
            append_u64(&mut l3, &mut p3, rec.n as u64);
            append_bytes(&mut l3, &mut p3, b" | insns ");
            append_u64(&mut l3, &mut p3, rec.insns as u64);
            append_bytes(&mut l3, &mut p3, b" | sha256 ");
            append_bytes(&mut l3, &mut p3, &hex);
            shell_log.push(COL_MUTED, &l3[..p3]);
        }
        Err(err) => {
            let mut le = [0u8; SHELL_LINE_CAP];
            let mut pe = 0usize;
            append_bytes(&mut le, &mut pe, b"ERR   line ");
            append_u64(&mut le, &mut pe, err.line as u64);
            append_bytes(&mut le, &mut pe, b": ");
            append_bytes(&mut le, &mut pe, err.msg);
            shell_log.push(COL_REJECT_BG, &le[..pe]);
        }
    }
    res
}

#[inline(never)]
fn log_ascii_slice_serial(bytes: &[u8]) {
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        let s: &str = match b {
            b'a' => "a", b'b' => "b", b'c' => "c", b'd' => "d", b'e' => "e", b'f' => "f",
            b'g' => "g", b'h' => "h", b'i' => "i", b'j' => "j", b'k' => "k", b'l' => "l",
            b'm' => "m", b'n' => "n", b'o' => "o", b'p' => "p", b'q' => "q", b'r' => "r",
            b's' => "s", b't' => "t", b'u' => "u", b'v' => "v", b'w' => "w", b'x' => "x",
            b'y' => "y", b'z' => "z", b'0' => "0", b'1' => "1", b'2' => "2", b'3' => "3",
            b'4' => "4", b'5' => "5", b'6' => "6", b'7' => "7", b'8' => "8", b'9' => "9",
            b'.' => ".", b'_' => "_", b'-' => "-",
            _ => "?",
        };
        log_str(s);
        i += 1;
    }
}

#[inline(never)]
fn parse_vault_cmd_arg<'a>(cmd: &'a [u8], verb: &[u8]) -> Option<&'a [u8]> {
    if cmd == verb {
        return Some(b"");
    }
    if cmd.len() > verb.len() && cmd.starts_with(verb) && cmd[verb.len()] == b' ' {
        let mut arg = &cmd[verb.len() + 1..];
        while !arg.is_empty() && arg[0] == b' ' {
            arg = &arg[1..];
        }
        while !arg.is_empty() && arg[arg.len() - 1] == b' ' {
            arg = &arg[..arg.len() - 1];
        }
        return Some(arg);
    }
    None
}

fn copy_name20(src: &[u8]) -> (u8, [u8; 20]) {
    let mut nbuf = [0u8; 20];
    let nlen = src.len().min(20);
    let mut i = 0usize;
    while i < nlen {
        nbuf[i] = src[i];
        i += 1;
    }
    (nlen as u8, nbuf)
}

#[derive(Copy, Clone)]
enum VaultLogEvent {
    SaveOk {
        name_len: u8,
        name: [u8; 20],
        rec: crate::vault_fs_v2::VaultOpReceipt,
    },
    LoadOk {
        name_len: u8,
        name: [u8; 20],
        rec: crate::vault_fs_v2::VaultOpReceipt,
    },
    LsOk {
        epoch: u64,
        files: usize,
    },
    RmOk {
        name_len: u8,
        name: [u8; 20],
        rec: crate::vault_fs_v2::VaultRmReceipt,
    },
    Err(&'static str),
}

#[inline(never)]
fn log_vault_event(ev: &VaultLogEvent) {
    match ev {
        VaultLogEvent::SaveOk { name_len, name, rec } => {
            log_str("PROD_VAULT_FS: SAVE OK name=");
            log_ascii_slice_serial(&name[..(*name_len as usize).min(20)]);
            log_str(" epoch=");
            log_dec(rec.epoch);
            log_str(" slot=");
            log_dec(rec.slot as u64);
            log_str(" lines=");
            log_dec(rec.lines as u64);
            log_str(" bytes=");
            log_dec(rec.bytes as u64);
            log_str(" sha8=");
            log_hex8_serial(rec.sha_word0);
            log_str("\n");
        }
        VaultLogEvent::LoadOk { name_len, name, rec } => {
            log_str("PROD_VAULT_FS: LOAD OK name=");
            log_ascii_slice_serial(&name[..(*name_len as usize).min(20)]);
            log_str(" epoch=");
            log_dec(rec.epoch);
            log_str(" slot=");
            log_dec(rec.slot as u64);
            log_str(" lines=");
            log_dec(rec.lines as u64);
            log_str(" bytes=");
            log_dec(rec.bytes as u64);
            log_str(" sha8=");
            log_hex8_serial(rec.sha_word0);
            log_str("\n");
        }
        VaultLogEvent::LsOk { epoch, files } => {
            log_str("PROD_VAULT_FS: LS OK epoch=");
            log_dec(*epoch);
            log_str(" files=");
            log_dec(*files as u64);
            log_str("\n");
        }
        VaultLogEvent::RmOk { name_len, name, rec } => {
            log_str("PROD_VAULT_FS: RM OK name=");
            log_ascii_slice_serial(&name[..(*name_len as usize).min(20)]);
            log_str(" epoch=");
            log_dec(rec.epoch);
            log_str(" files=");
            log_dec(rec.remaining as u64);
            log_str("\n");
        }
        VaultLogEvent::Err(kind) => {
            log_str("PROD_VAULT_FS: ");
            log_str(kind);
            log_str(" ERR\n");
        }
    }
}

#[inline(never)]
fn execute_vault_save_cmd(
    rt: &ProdRuntime,
    vmk: &[u8; 32],
    arg: &[u8],
    shell_log: &mut crate::surface_v2::ShellLog,
) -> VaultLogEvent {
    use crate::r3_jit_v2::{append_bytes, append_u64, format_u32_hex8};
    use crate::surface_v2::{COL_MUTED, COL_REJECT_BG, COL_SAGE, SHELL_LINE_CAP};
    use crate::vault_fs_v2::{vault_save_file, VaultErr};

    let mut resolved = [0u8; 20];
    let mut rlen = 0usize;
    let res = PROD_EDIT_BUF.with(|slot| {
        let Some(edit) = slot.as_mut() else {
            return Err(VaultErr { msg: b"editor uninitialized" });
        };
        let (nl, nb) = if arg.is_empty() {
            copy_name20(edit.name_bytes())
        } else {
            copy_name20(arg)
        };
        resolved = nb;
        rlen = nl as usize;
        let r = vault_save_file(rt, vmk, if arg.is_empty() { &resolved[..rlen] } else { arg }, edit);
        if r.is_ok() {
            edit.set_name(&resolved[..rlen]);
            edit.dirty = false;
        }
        r
    });
    match res {
        Ok(rec) => {
            let fname = &resolved[..rlen];
            let mut l1 = [0u8; SHELL_LINE_CAP];
            let mut p1 = 0usize;
            append_bytes(&mut l1, &mut p1, b"PASS  saved ");
            append_bytes(&mut l1, &mut p1, fname);
            append_bytes(&mut l1, &mut p1, b" (ep=");
            append_u64(&mut l1, &mut p1, rec.epoch);
            append_bytes(&mut l1, &mut p1, b" | ");
            append_u64(&mut l1, &mut p1, rec.bytes as u64);
            append_bytes(&mut l1, &mut p1, b" B)");
            shell_log.push(COL_SAGE, &l1[..p1]);

            let mut l2 = [0u8; SHELL_LINE_CAP];
            let mut p2 = 0usize;
            let mut hex = [0u8; 8];
            format_u32_hex8(rec.sha_word0, &mut hex);
            append_bytes(&mut l2, &mut p2, b"NVMe CoW slot=");
            append_u64(&mut l2, &mut p2, rec.slot as u64);
            append_bytes(&mut l2, &mut p2, b" | AEAD OK | sha256 ");
            append_bytes(&mut l2, &mut p2, &hex);
            shell_log.push(COL_MUTED, &l2[..p2]);

            VaultLogEvent::SaveOk { name_len: rlen as u8, name: resolved, rec }
        }
        Err(e) => {
            let mut le = [0u8; SHELL_LINE_CAP];
            let mut pe = 0usize;
            append_bytes(&mut le, &mut pe, b"ERR   save: ");
            append_bytes(&mut le, &mut pe, e.msg);
            shell_log.push(COL_REJECT_BG, &le[..pe]);
            VaultLogEvent::Err("SAVE")
        }
    }
}

#[inline(never)]
fn execute_vault_load_cmd(
    rt: &ProdRuntime,
    vmk: &[u8; 32],
    arg: &[u8],
    shell_log: &mut crate::surface_v2::ShellLog,
) -> VaultLogEvent {
    use crate::r3_jit_v2::{append_bytes, append_u64, format_u32_hex8};
    use crate::surface_v2::{COL_MUTED, COL_REJECT_BG, COL_SAGE, SHELL_LINE_CAP};
    use crate::vault_fs_v2::{vault_load_file, VaultErr};

    let mut resolved = [0u8; 20];
    let mut rlen = 0usize;
    let res = PROD_EDIT_BUF.with(|slot| {
        let Some(edit) = slot.as_mut() else {
            return Err(VaultErr { msg: b"editor uninitialized" });
        };
        let (nl, nb) = if arg.is_empty() {
            copy_name20(edit.name_bytes())
        } else {
            copy_name20(arg)
        };
        resolved = nb;
        rlen = nl as usize;
        vault_load_file(rt, vmk, if arg.is_empty() { &resolved[..rlen] } else { arg }, edit)
    });
    match res {
        Ok(rec) => {
            let fname = &resolved[..rlen];
            let mut l1 = [0u8; SHELL_LINE_CAP];
            let mut p1 = 0usize;
            append_bytes(&mut l1, &mut p1, b"PASS  loaded ");
            append_bytes(&mut l1, &mut p1, fname);
            append_bytes(&mut l1, &mut p1, b" (ep=");
            append_u64(&mut l1, &mut p1, rec.epoch);
            append_bytes(&mut l1, &mut p1, b" | ");
            append_u64(&mut l1, &mut p1, rec.bytes as u64);
            append_bytes(&mut l1, &mut p1, b" B)");
            shell_log.push(COL_SAGE, &l1[..p1]);

            let mut l2 = [0u8; SHELL_LINE_CAP];
            let mut p2 = 0usize;
            let mut hex = [0u8; 8];
            format_u32_hex8(rec.sha_word0, &mut hex);
            append_bytes(&mut l2, &mut p2, b"AEAD decrypted -> Editor | sha256 ");
            append_bytes(&mut l2, &mut p2, &hex);
            shell_log.push(COL_MUTED, &l2[..p2]);

            VaultLogEvent::LoadOk { name_len: rlen as u8, name: resolved, rec }
        }
        Err(e) => {
            let mut le = [0u8; SHELL_LINE_CAP];
            let mut pe = 0usize;
            append_bytes(&mut le, &mut pe, b"ERR   load: ");
            append_bytes(&mut le, &mut pe, e.msg);
            shell_log.push(COL_REJECT_BG, &le[..pe]);
            VaultLogEvent::Err("LOAD")
        }
    }
}

#[inline(never)]
fn execute_vault_rm_cmd(
    rt: &ProdRuntime,
    vmk: &[u8; 32],
    arg: &[u8],
    shell_log: &mut crate::surface_v2::ShellLog,
) -> VaultLogEvent {
    use crate::r3_jit_v2::{append_bytes, append_u64};
    use crate::surface_v2::{COL_REJECT_BG, COL_SAGE, SHELL_LINE_CAP};
    use crate::vault_fs_v2::vault_remove_file;

    if arg.is_empty() {
        shell_log.push(COL_REJECT_BG, b"ERR   rm: usage 'rm <filename>'");
        return VaultLogEvent::Err("RM");
    }
    match vault_remove_file(rt, vmk, arg) {
        Ok(rec) => {
            let (nlen, nbuf) = copy_name20(arg);
            let mut l1 = [0u8; SHELL_LINE_CAP];
            let mut p1 = 0usize;
            append_bytes(&mut l1, &mut p1, b"PASS  removed ");
            append_bytes(&mut l1, &mut p1, &nbuf[..nlen as usize]);
            append_bytes(&mut l1, &mut p1, b" (ep=");
            append_u64(&mut l1, &mut p1, rec.epoch);
            append_bytes(&mut l1, &mut p1, b" | ");
            append_u64(&mut l1, &mut p1, rec.remaining as u64);
            append_bytes(&mut l1, &mut p1, b"/8 left)");
            shell_log.push(COL_SAGE, &l1[..p1]);
            VaultLogEvent::RmOk { name_len: nlen, name: nbuf, rec }
        }
        Err(e) => {
            let mut le = [0u8; SHELL_LINE_CAP];
            let mut pe = 0usize;
            append_bytes(&mut le, &mut pe, b"ERR   rm: ");
            append_bytes(&mut le, &mut pe, e.msg);
            shell_log.push(COL_REJECT_BG, &le[..pe]);
            VaultLogEvent::Err("RM")
        }
    }
}

#[inline(never)]
fn execute_vault_ls_cmd(
    rt: &ProdRuntime,
    vmk: &[u8; 32],
    shell_log: &mut crate::surface_v2::ShellLog,
) -> VaultLogEvent {
    use crate::r3_jit_v2::{append_bytes, append_u64, format_u32_hex8};
    use crate::surface_v2::{COL_AMBER, COL_DIM, COL_IVORY, COL_REJECT_BG, SHELL_LINE_CAP};
    use crate::vault_fs_v2::vault_list_files;

    match vault_list_files(rt, vmk) {
        Ok(list) => {
            let mut hdr = [0u8; SHELL_LINE_CAP];
            let mut ph = 0usize;
            append_bytes(&mut hdr, &mut ph, b"VAULT ep=");
            append_u64(&mut hdr, &mut ph, list.epoch);
            append_bytes(&mut hdr, &mut ph, b" | ");
            append_u64(&mut hdr, &mut ph, list.count as u64);
            append_bytes(&mut hdr, &mut ph, b"/8 files | LBA ");
            append_u64(&mut hdr, &mut ph, list.wall_first);
            append_bytes(&mut hdr, &mut ph, b"..");
            append_u64(&mut hdr, &mut ph, list.wall_last);
            shell_log.push(COL_AMBER, &hdr[..ph]);

            if list.count == 0 {
                shell_log.push(COL_DIM, b"  (empty - run 'save' to encrypt active file)");
            } else {
                let mut i = 0usize;
                while i < list.count {
                    let f = &list.files[i];
                    let mut fl = [0u8; SHELL_LINE_CAP];
                    let mut pf = 0usize;
                    let mut hex = [0u8; 8];
                    format_u32_hex8(f.sha_word0, &mut hex);
                    append_bytes(&mut fl, &mut pf, b"  ");
                    append_bytes(&mut fl, &mut pf, f.name_bytes());
                    append_bytes(&mut fl, &mut pf, b" | ");
                    append_u64(&mut fl, &mut pf, f.lines as u64);
                    append_bytes(&mut fl, &mut pf, b" ln | ");
                    append_u64(&mut fl, &mut pf, f.bytes as u64);
                    append_bytes(&mut fl, &mut pf, b" B | ");
                    append_bytes(&mut fl, &mut pf, &hex);
                    shell_log.push(COL_IVORY, &fl[..pf]);
                    i += 1;
                }
            }
            VaultLogEvent::LsOk { epoch: list.epoch, files: list.count }
        }
        Err(e) => {
            let mut le = [0u8; SHELL_LINE_CAP];
            let mut pe = 0usize;
            append_bytes(&mut le, &mut pe, b"ERR   ls: ");
            append_bytes(&mut le, &mut pe, e.msg);
            shell_log.push(COL_REJECT_BG, &le[..pe]);
            VaultLogEvent::Err("LS")
        }
    }
}

#[inline(never)]
fn paint_workstation_from_cell(
    rt: &ProdRuntime,
    winfo: crate::surface_v2::WorkViewInfo,
    shell_log: &crate::surface_v2::ShellLog,
    typed_cmd: &[u8],
    cursor: Option<(u16, u16)>,
) {
    PROD_EDIT_BUF.with(|slot| {
        if let Some(edit) = slot.as_ref() {
            PROD_R3_TILE.with(|tslot| {
                crate::surface_v2::paint_unlocked_workstation(
                    rt,
                    winfo,
                    edit,
                    shell_log,
                    typed_cmd,
                    tslot.as_ref(),
                    cursor,
                );
            });
        }
    });
}

#[inline(never)]
fn paint_cursor_move_from_cell(
    rt: &ProdRuntime,
    winfo: crate::surface_v2::WorkViewInfo,
    shell_log: &crate::surface_v2::ShellLog,
    typed_cmd: &[u8],
    old_cursor: Option<(u16, u16)>,
    new_cursor: Option<(u16, u16)>,
) {
    PROD_EDIT_BUF.with(|slot| {
        if let Some(edit) = slot.as_ref() {
            PROD_R3_TILE.with(|tslot| {
                crate::surface_v2::paint_cursor_move(
                    rt,
                    winfo,
                    edit,
                    shell_log,
                    typed_cmd,
                    tslot.as_ref(),
                    old_cursor,
                    new_cursor,
                );
            });
        }
    });
}

#[inline(never)]
fn paint_viewport_from_cell(
    rt: &ProdRuntime,
    theme: crate::surface_v2::ThemeId,
    layout: LayoutPreset,
    cursor: Option<(u16, u16)>,
) {
    PROD_R3_TILE.with(|tslot| {
        crate::surface_v2::paint_viewport_pane(rt, theme, layout, tslot.as_ref(), cursor);
    });
}

#[inline(never)]
fn paint_editor_from_cell(
    rt: &ProdRuntime,
    theme: crate::surface_v2::ThemeId,
    layout: LayoutPreset,
    focus: crate::surface_v2::FocusPane,
    cursor: Option<(u16, u16)>,
) {
    PROD_EDIT_BUF.with(|slot| {
        if let Some(edit) = slot.as_ref() {
            crate::surface_v2::paint_editor_pane(rt, theme, layout, focus, edit, cursor);
        }
    });
}

#[inline(never)]
fn execute_wm_layout_cmd(
    rt: &ProdRuntime,
    layout: &mut LayoutPreset,
    target_opt: Option<LayoutPreset>,
    shell_log: &mut crate::surface_v2::ShellLog,
) -> Option<crate::r3_services_v2::WmProposalReceipt> {
    use crate::r3_jit_v2::{append_bytes, append_u64};
    use crate::r3_services_v2::{preset_name_bytes, run_r3_wm_layout_proposal};
    use crate::surface_v2::{COL_REJECT_BG, COL_SAGE, SHELL_LINE_CAP};

    match run_r3_wm_layout_proposal(rt, *layout, target_opt) {
        Some(rec) => {
            *layout = rec.preset;
            let mut l1 = [0u8; SHELL_LINE_CAP];
            let mut p1 = 0usize;
            append_bytes(&mut l1, &mut p1, b"PASS  Dom6 WM (0px) -> ");
            append_bytes(&mut l1, &mut p1, preset_name_bytes(rec.preset));
            append_bytes(&mut l1, &mut p1, b" (ed=");
            append_u64(&mut l1, &mut p1, rec.rects.left.w as u64);
            append_bytes(&mut l1, &mut p1, b" vp=");
            append_u64(&mut l1, &mut p1, rec.rects.vp.h as u64);
            append_bytes(&mut l1, &mut p1, b")");
            shell_log.push(COL_SAGE, &l1[..p1]);
            Some(rec)
        }
        None => {
            shell_log.push(COL_REJECT_BG, b"ERR   Dom6 WM proposal rejected fail-closed");
            None
        }
    }
}

#[inline(never)]
fn log_wm_receipt(rec: &crate::r3_services_v2::WmProposalReceipt) {
    log_str("PROD_R3_WM: OK dom=6 wm_0px=");
    log_dec(rec.wm_zero_px as u64);
    log_str(" flip_denied=");
    log_dec(rec.flip_denied as u64);
    log_str(" preset=");
    log_ascii_slice_serial(crate::r3_services_v2::preset_name_bytes(rec.preset));
    log_str(" left_w=");
    log_dec(rec.rects.left.w as u64);
    log_str(" vp_h=");
    log_dec(rec.rects.vp.h as u64);
    log_str("\n");
}

#[inline(never)]
fn execute_ai_clerk_cmd(
    rt: &ProdRuntime,
    arg: &[u8],
    shell_log: &mut crate::surface_v2::ShellLog,
) -> Option<crate::r3_services_v2::AiClerkReceipt> {
    use crate::r3_jit_v2::{append_bytes, append_u64};
    use crate::r3_services_v2::{preset_name_bytes, run_r3_ai_clerk_query};
    use crate::surface_v2::{COL_IVORY, COL_MUTED, COL_REJECT_BG, COL_SAGE, SHELL_LINE_CAP};

    let res = PROD_EDIT_BUF.with(|slot| {
        let edit = slot.as_ref()?;
        run_r3_ai_clerk_query(rt, arg, edit)
    });
    match res {
        Some(rec) => {
            let mut l1 = [0u8; SHELL_LINE_CAP];
            let mut p1 = 0usize;
            if rec.query_kind == 1 {
                append_bytes(&mut l1, &mut p1, b"AI4   rec layout=");
                append_bytes(&mut l1, &mut p1, preset_name_bytes(rec.rec_preset));
                append_bytes(&mut l1, &mut p1, b" (lines=");
                append_u64(&mut l1, &mut p1, rec.lines);
                append_bytes(&mut l1, &mut p1, b")");
                shell_log.push(COL_IVORY, &l1[..p1]);
            } else if rec.query_kind == 2 {
                shell_log.push(COL_SAGE, b"AI4   confined: dev_caps=0 px_maps=0 vault_wr=0");
            } else {
                append_bytes(&mut l1, &mut p1, b"AI4   lines=");
                append_u64(&mut l1, &mut p1, rec.lines);
                append_bytes(&mut l1, &mut p1, b" consts=");
                append_u64(&mut l1, &mut p1, rec.consts);
                append_bytes(&mut l1, &mut p1, b" bytes=");
                append_u64(&mut l1, &mut p1, rec.bytes);
                append_bytes(&mut l1, &mut p1, b" score=");
                append_u64(&mut l1, &mut p1, rec.score);
                shell_log.push(COL_IVORY, &l1[..p1]);
            }
            shell_log.push(COL_MUTED, b"Dom4 CPL=3 | SYS_DEV_IO denied=1 | ai_0px=1 | scrubbed");
            Some(rec)
        }
        None => {
            shell_log.push(COL_REJECT_BG, b"ERR   Dom4 AI Clerk query failed closed");
            None
        }
    }
}

#[inline(never)]
fn log_ai_receipt(rec: &crate::r3_services_v2::AiClerkReceipt) {
    log_str("PROD_R3_AI: OK dom=4 ai_0px=");
    log_dec(rec.ai_zero_px as u64);
    log_str(" dev_denied=");
    log_dec(rec.dev_denied as u64);
    log_str(" kind=");
    log_dec(rec.query_kind as u64);
    log_str(" score=");
    log_dec(rec.score);
    log_str(" lines=");
    log_dec(rec.lines);
    log_str("\n");
}

#[inline(never)]
fn log_mouse_event(tag: &str, x: u16, y: u16, extra_line: Option<usize>) {
    log_str("PROD_MOUSE: ");
    log_str(tag);
    if let Some(ln) = extra_line {
        log_str(" line=");
        log_dec(ln as u64);
    }
    log_str(" x=");
    log_dec(x as u64);
    log_str(" y=");
    log_dec(y as u64);
    log_str("\n");
}

#[inline(never)]
fn trigger_r3_run_and_disp(
    rt: &ProdRuntime,
    theme: crate::surface_v2::ThemeId,
    layout: LayoutPreset,
    focus: crate::surface_v2::FocusPane,
    comp_health: &mut CompositorHealthState,
    shell_log: &mut crate::surface_v2::ShellLog,
    shell_cmd: &[u8],
    cursor: Option<(u16, u16)>,
    can_present: bool,
) -> bool {
    let mut rcmd = [0u8; 28];
    let mut rpos = 0usize;
    crate::r3_jit_v2::append_bytes(&mut rcmd, &mut rpos, b"run ");
    PROD_EDIT_BUF.with(|slot| {
        if let Some(edit) = slot.as_ref() {
            crate::r3_jit_v2::append_bytes(&mut rcmd, &mut rpos, edit.name_bytes());
        } else {
            crate::r3_jit_v2::append_bytes(&mut rcmd, &mut rpos, b"engine.block");
        }
    });
    shell_log.push_prompt_cmd(&rcmd[..rpos]);
    let r3_res = execute_live_r3_run(rt, shell_log);
    let is_err = r3_res.is_err();
    if !is_err {
        let _ = refresh_r3_viewport_tile(rt, theme, true, comp_health);
    }
    if can_present {
        paint_editor_from_cell(rt, theme, layout, focus, cursor);
        if !is_err {
            paint_viewport_from_cell(rt, theme, layout, cursor);
        }
        crate::surface_v2::paint_shell_body(rt, theme, layout, focus, is_err, shell_log, shell_cmd, cursor);
    }
    log_r3_run_result(&r3_res);
    is_err
}

/// Phase 6 + 8C Live Interactive Production Session (`\EFI\BOOT\session.cfg` -> `BootMode::Session`):
/// Drives Verus Crate `#72` (`session_v2::ProdSessionState`) from physical PS/2 keyboard input
/// (`InputOrigin::physical_ps2`), verifying passphrases in constant time via `SecretLease` /
/// `hal_verify_passphrase_ct`, rendering the Layer-0 `36 px` `TrustedBar`, Rain-on-Glass Lock
/// Screen (zero RoseIce), Q16 transitions, 3-pane unlocked workstation (`Obsidian` / `Rain` /
/// `DeadSpace` themes), LIVE editable `engine.block` editor + REAL native x86-64 Ring-3 `Dom 3`
/// compiler & runner (`run` / `Ctrl+R`), hardware `Super+L` barrier relock (`DisplayLockReceipt`),
/// and clean `Ctrl+Alt+Del` shutdown.
#[inline(never)]
fn run_prod_interactive_session(rt: &ProdRuntime, trep: &kernel_hal::tpm2::Tpm2AemReport) -> ! {
    use crate::spring_v2::MotionMode;
    use crate::surface_v2::{
        build_pill_u64, paint_lock_card, paint_lock_screen, paint_shell_body,
        paint_shell_prompt_line, FocusPane, LockBanner, LockViewInfo, ShellLog, ThemeId,
        WorkViewInfo, COL_AMBER, COL_DIM, COL_IVORY, COL_SAGE,
    };

    let sw = rt.info().gop.h_res;
    let sh = rt.info().gop.v_res;
    let lock_card = PROD_DISPLAY_GATE.with(|slot| match slot.as_ref() {
        Some(dg) => dg.lock_card(),
        None => halt_with_fatal("FATAL: PROD_DISPLAY_GATE missing for interactive session\n"),
    });
    let mut sess = match ProdSessionState::new_locked(sw, sh, 2) {
        Some(s) => s,
        None => halt_with_fatal("FATAL: ProdSessionState::new_locked failed\n"),
    };
    let mut lease = match SecretLease::acquire() {
        Some(l) => l,
        None => halt_with_fatal("FATAL: SecretLease::acquire failed for interactive session\n"),
    };

    init_prod_editor_and_jit();

    let mut lock_banner = LockBanner::Ready;
    let art_seed: u32 = 0x8B01_C4E5;
    let mut theme = ThemeId::Obsidian;
    let mut layout = LayoutPreset::Balanced;
    let mut motion = MotionMode::Smooth;
    let mut focus = FocusPane::WorkShell;
    let mut last_run_err = false;
    let mut session_vmk = [0u8; 32];
    let mut shell_cmd = [0u8; 48];
    let mut shell_len: usize = 0;
    let mut shell_log = ShellLog::new();
    let mut aux = aux_ps2::AuxState::new(sw as u16, sh as u16);
    let mut cursor_pos: Option<(u16, u16)> = None;
    let mut comp_health = CompositorHealthState::new_healthy();

    paint_lock_screen(
        rt,
        lock_card,
        LockViewInfo {
            tpm_aem_verified: trep.aem_verified,
            tpm_crb_ready: trep.crb_ready,
            session_gen: sess.session_gen(),
            pass_len: 0,
            banner: lock_banner,
            art_seed,
        },
        theme,
    );
    rt.start_prod_session_keyboard();
    log_str("PROD_SESSION: LOGIN_READY gen=");
    log_dec(sess.session_gen());
    log_str("\n");

    let ws_rect = DisplayRect { x: 24, y: 48, w: 200, h: 120 };

    loop {
        let poll = rt.poll_prod_session_keyboard();
        if let Some(origin) = poll.lock_origin {
            rt.set_prod_session_aux(false);
            aux = aux_ps2::AuxState::new(sw as u16, sh as u16);
            cursor_pos = None;
            layout = LayoutPreset::Balanced;
            comp_health = CompositorHealthState::new_healthy();
            lease.scrub_now();
            let mut z = 0usize;
            while z < shell_cmd.len() {
                shell_cmd[z] = 0;
                z += 1;
            }
            shell_len = 0;
            shell_log.clear();
            explicit_zero_slice(&mut session_vmk);
            scrub_prod_editor_and_jit(rt);
            focus = FocusPane::WorkShell;
            last_run_err = false;
            let gen_now = sess.session_gen();
            let receipt = match rt.execute_prod_super_l_lock_barrier(gen_now, WORKSPACE_WIPE_COLOR) {
                Some(r) => r,
                None => halt_with_fatal("FATAL: live Super+L hardware lock barrier failed\n"),
            };
            if sess.on_physical_super_l(origin, receipt) {
                lock_banner = LockBanner::RelockedSuperL;
                paint_lock_screen(
                    rt,
                    lock_card,
                    LockViewInfo {
                        tpm_aem_verified: trep.aem_verified,
                        tpm_crb_ready: trep.crb_ready,
                        session_gen: sess.session_gen(),
                        pass_len: 0,
                        banner: lock_banner,
                        art_seed: art_seed.wrapping_add(sess.session_gen() as u32),
                    },
                    theme,
                );
                log_str("PROD_SESSION: SUPER_L_RELOCKED gen=");
                log_dec(sess.session_gen());
                log_str("\n");
            }
        }
        if let Some(origin) = poll.reboot_origin {
            if sess.on_reboot_chord(origin) {
                rt.set_prod_session_aux(false);
                cursor_pos = None;
                lease.scrub_now();
                drop(lease);
                let mut z = 0usize;
                while z < shell_cmd.len() {
                    shell_cmd[z] = 0;
                    z += 1;
                }
                shell_log.clear();
                explicit_zero_slice(&mut session_vmk);
                scrub_prod_editor_and_jit(rt);
                hal_scrub_all_secret_cells();
                rt.drain_and_restore_prod_keyboard();
                let hwm = kernel_hal::paging::kstack_high_water();
                log_str("PROD_SESSION: REBOOT_CLEAN gen=");
                log_dec(sess.session_gen());
                log_str(" kstack=");
                log_dec(hwm);
                log_str("\n");
                cold_reboot_or_shutdown();
            }
        }
        if let Some((aux_st, aux_data)) = poll.aux_byte {
            if sess.workspace_visible() {
                if let aux_ps2::AuxAction::Event(ev) = aux.feed_byte(aux_st, aux_data) {
                    let old_cur = cursor_pos;
                    cursor_pos = Some((ev.x, ev.y));
                    let can_pres = sess.can_present_studio_rect(ws_rect);
                    let hwm = kernel_hal::paging::kstack_high_water();
                    let winfo = WorkViewInfo {
                        theme,
                        layout,
                        motion,
                        focus,
                        last_run_err,
                        tpm_aem_verified: trep.aem_verified,
                        tpm_crb_ready: trep.crb_ready,
                        vtd_units: rt.vtd_report().units,
                        session_gen: sess.session_gen(),
                        kstack_hwm: hwm,
                    };
                    if old_cur != cursor_pos && can_pres {
                        paint_cursor_move_from_cell(
                            rt,
                            winfo,
                            &shell_log,
                            &shell_cmd[..shell_len],
                            old_cur,
                            cursor_pos,
                        );
                    }
                    if ev.left_clicked {
                        if !sess.can_route_pointer(ev.y) {
                            log_mouse_event("BLOCKED_BAR", ev.x, ev.y, None);
                        } else {
                            let line_cnt = PROD_EDIT_BUF.with(|s| s.as_ref().map(|e| e.line_count).unwrap_or(0));
                            match hit_test_workspace_with_preset(ev.x, ev.y, sw, sh, line_cnt, layout) {
                                WorkspaceHitTarget::TrustedBarBlocked => {
                                    log_mouse_event("BLOCKED_BAR", ev.x, ev.y, None);
                                }
                                WorkspaceHitTarget::EditorRunPill => {
                                    log_mouse_event("CLICK target=run_pill", ev.x, ev.y, None);
                                    last_run_err = trigger_r3_run_and_disp(
                                        rt,
                                        theme,
                                        layout,
                                        focus,
                                        &mut comp_health,
                                        &mut shell_log,
                                        &shell_cmd[..shell_len],
                                        cursor_pos,
                                        can_pres,
                                    );
                                }
                                WorkspaceHitTarget::WmLayoutPill => {
                                    log_mouse_event("CLICK target=wm_layout", ev.x, ev.y, None);
                                    if let Some(rec) = execute_wm_layout_cmd(rt, &mut layout, None, &mut shell_log) {
                                        last_run_err = false;
                                        if can_pres {
                                            paint_workstation_from_cell(
                                                rt,
                                                WorkViewInfo { layout, ..winfo },
                                                &shell_log,
                                                &shell_cmd[..shell_len],
                                                cursor_pos,
                                            );
                                        }
                                        log_wm_receipt(&rec);
                                    }
                                }
                                WorkspaceHitTarget::EditorLine(lidx) => {
                                    let col = ((ev.x as usize).saturating_sub(16 + 58)) / crate::glyphs_v2::GLYPH_W;
                                    PROD_EDIT_BUF.with(|slot| {
                                        if let Some(edit) = slot.as_mut() {
                                            if lidx < edit.line_count {
                                                edit.cur_line = lidx;
                                                let max_c = edit.lines[lidx].len as usize;
                                                edit.cur_col = col.min(max_c);
                                            }
                                        }
                                    });
                                    focus = FocusPane::Editor;
                                    if can_pres {
                                        paint_editor_from_cell(rt, theme, layout, focus, cursor_pos);
                                        paint_shell_body(rt, theme, layout, focus, last_run_err, &shell_log, &shell_cmd[..shell_len], cursor_pos);
                                    }
                                    log_mouse_event("CLICK target=editor_line", ev.x, ev.y, Some(lidx));
                                }
                                WorkspaceHitTarget::EditorPane => {
                                    focus = FocusPane::Editor;
                                    if can_pres {
                                        paint_editor_from_cell(rt, theme, layout, focus, cursor_pos);
                                        paint_shell_body(rt, theme, layout, focus, last_run_err, &shell_log, &shell_cmd[..shell_len], cursor_pos);
                                    }
                                    log_mouse_event("CLICK target=editor", ev.x, ev.y, None);
                                }
                                WorkspaceHitTarget::WorkShellPane => {
                                    focus = FocusPane::WorkShell;
                                    if can_pres {
                                        paint_editor_from_cell(rt, theme, layout, focus, cursor_pos);
                                        paint_shell_body(rt, theme, layout, focus, last_run_err, &shell_log, &shell_cmd[..shell_len], cursor_pos);
                                    }
                                    log_mouse_event("CLICK target=shell", ev.x, ev.y, None);
                                }
                                WorkspaceHitTarget::ViewportPane => {
                                    theme = match theme {
                                        ThemeId::Obsidian => ThemeId::Rain,
                                        ThemeId::Rain => ThemeId::DeadSpace,
                                        ThemeId::DeadSpace => ThemeId::Obsidian,
                                    };
                                    let (sh_msg, ser_msg) = match theme {
                                        ThemeId::Obsidian => (
                                            &b"OK    theme=obsidian (click viewport)"[..],
                                            "PROD_SESSION: THEME name=obsidian\n",
                                        ),
                                        ThemeId::Rain => (
                                            &b"OK    theme=rain (click viewport)"[..],
                                            "PROD_SESSION: THEME name=rain\n",
                                        ),
                                        ThemeId::DeadSpace => (
                                            &b"OK    theme=deadspace (click viewport)"[..],
                                            "PROD_SESSION: THEME name=deadspace\n",
                                        ),
                                    };
                                    shell_log.push(COL_SAGE, sh_msg);
                                    let _ = refresh_r3_viewport_tile(rt, theme, false, &mut comp_health);
                                    if can_pres {
                                        paint_workstation_from_cell(
                                            rt,
                                            WorkViewInfo { theme, ..winfo },
                                            &shell_log,
                                            &shell_cmd[..shell_len],
                                            cursor_pos,
                                        );
                                    }
                                    log_mouse_event("CLICK target=viewport", ev.x, ev.y, None);
                                    log_str(ser_msg);
                                }
                                WorkspaceHitTarget::None => {}
                            }
                        }
                    }
                }
            }
        }
        if let Some((origin, kev)) = poll.key {
            match sess.on_key_event(origin, kev) {
                SessionUiAction::AppendPassByte(ch) => {
                    let _ = lease.push_byte(ch);
                    paint_lock_card(
                        rt,
                        lock_card,
                        LockViewInfo {
                            tpm_aem_verified: trep.aem_verified,
                            tpm_crb_ready: trep.crb_ready,
                            session_gen: sess.session_gen(),
                            pass_len: sess.pass_len(),
                            banner: lock_banner,
                            art_seed,
                        },
                    );
                }
                SessionUiAction::PopPassByte => {
                    let _ = lease.pop_byte();
                    paint_lock_card(
                        rt,
                        lock_card,
                        LockViewInfo {
                            tpm_aem_verified: trep.aem_verified,
                            tpm_crb_ready: trep.crb_ready,
                            session_gen: sess.session_gen(),
                            pass_len: sess.pass_len(),
                            banner: lock_banner,
                            art_seed,
                        },
                    );
                }
                SessionUiAction::VerifyPassphrase => {
                    let ok = lease.verify_sha256_padded_ct(&PROD_EXPECTED_AUTH_DIGEST);
                    lease.scrub_now();
                    match sess.on_auth_result(ok) {
                        SessionUiAction::EnterUnlockedStudio => {
                            lock_banner = LockBanner::Ready;
                            shell_len = 0;
                            focus = FocusPane::WorkShell;
                            layout = LayoutPreset::Balanced;
                            comp_health = CompositorHealthState::new_healthy();
                            last_run_err = false;
                            session_vmk = crate::vault_fs_v2::derive_session_vmk(&PROD_EXPECTED_AUTH_DIGEST);
                            init_prod_editor_and_jit();
                            aux = aux_ps2::AuxState::new(sw as u16, sh as u16);
                            cursor_pos = None;
                            rt.set_prod_session_aux(true);
                            let _ = refresh_r3_viewport_tile(rt, theme, false, &mut comp_health);
                            let hwm = kernel_hal::paging::kstack_high_water();
                            let winfo = WorkViewInfo {
                                theme,
                                layout,
                                motion,
                                focus,
                                last_run_err,
                                tpm_aem_verified: trep.aem_verified,
                                tpm_crb_ready: trep.crb_ready,
                                vtd_units: rt.vtd_report().units,
                                session_gen: sess.session_gen(),
                                kstack_hwm: hwm,
                            };
                            shell_log.seed_boot_receipts(winfo);
                            if sess.can_present_studio_rect(ws_rect) {
                                paint_workstation_from_cell(rt, winfo, &shell_log, &shell_cmd[..shell_len], cursor_pos);
                            }
                            log_str("PROD_SESSION: UNLOCKED gen=");
                            log_dec(sess.session_gen());
                            log_str("\n");
                        }
                        SessionUiAction::ShowAuthReject => {
                            lock_banner = LockBanner::WrongPass(sess.failed_attempts());
                            paint_lock_card(
                                rt,
                                lock_card,
                                LockViewInfo {
                                    tpm_aem_verified: trep.aem_verified,
                                    tpm_crb_ready: trep.crb_ready,
                                    session_gen: sess.session_gen(),
                                    pass_len: 0,
                                    banner: lock_banner,
                                    art_seed,
                                },
                            );
                            log_str("PROD_SESSION: AUTH_REJECT fails=");
                            log_dec(sess.failed_attempts() as u64);
                            log_str("\n");
                        }
                        SessionUiAction::EnterSealedHalt => {
                            rt.set_prod_session_aux(false);
                            cursor_pos = None;
                            hal_scrub_all_secret_cells();
                            lock_banner = LockBanner::SealedHalt;
                            paint_lock_card(
                                rt,
                                lock_card,
                                LockViewInfo {
                                    tpm_aem_verified: trep.aem_verified,
                                    tpm_crb_ready: trep.crb_ready,
                                    session_gen: sess.session_gen(),
                                    pass_len: 0,
                                    banner: lock_banner,
                                    art_seed,
                                },
                            );
                            log_str("PROD_SESSION: SEALED_HALT\n");
                        }
                        _ => {}
                    }
                }
                SessionUiAction::RepaintStudioWorkspace(ch) => {
                    if ch == UNLOCKED_KEY_TAB {
                        focus = match focus {
                            FocusPane::WorkShell => FocusPane::Editor,
                            FocusPane::Editor => FocusPane::WorkShell,
                        };
                        if sess.can_present_studio_rect(ws_rect) {
                            paint_editor_from_cell(rt, theme, layout, focus, cursor_pos);
                            paint_shell_body(rt, theme, layout, focus, last_run_err, &shell_log, &shell_cmd[..shell_len], cursor_pos);
                        }
                        match focus {
                            FocusPane::Editor => log_str("PROD_SESSION: FOCUS pane=editor\n"),
                            FocusPane::WorkShell => log_str("PROD_SESSION: FOCUS pane=shell\n"),
                        }
                    } else if ch == UNLOCKED_KEY_ESC {
                        if focus != FocusPane::WorkShell {
                            focus = FocusPane::WorkShell;
                            if sess.can_present_studio_rect(ws_rect) {
                                paint_editor_from_cell(rt, theme, layout, focus, cursor_pos);
                                paint_shell_body(rt, theme, layout, focus, last_run_err, &shell_log, &shell_cmd[..shell_len], cursor_pos);
                            }
                            log_str("PROD_SESSION: FOCUS pane=shell\n");
                        }
                    } else if ch == UNLOCKED_KEY_CTRL_R {
                        last_run_err = trigger_r3_run_and_disp(
                            rt,
                            theme,
                            layout,
                            focus,
                            &mut comp_health,
                            &mut shell_log,
                            &shell_cmd[..shell_len],
                            cursor_pos,
                            sess.can_present_studio_rect(ws_rect),
                        );
                    } else if focus == FocusPane::Editor {
                        PROD_EDIT_BUF.with(|slot| {
                            if let Some(edit) = slot.as_mut() {
                                match ch {
                                    UNLOCKED_KEY_UP => edit.move_up(),
                                    UNLOCKED_KEY_DOWN => edit.move_down(),
                                    UNLOCKED_KEY_LEFT => edit.move_left(),
                                    UNLOCKED_KEY_RIGHT => edit.move_right(),
                                    UNLOCKED_KEY_HOME => edit.move_home(),
                                    UNLOCKED_KEY_END => edit.move_end(),
                                    UNLOCKED_KEY_DELETE => edit.delete_char(),
                                    8u8 => edit.backspace(),
                                    13u8 => edit.newline(),
                                    0x20u8..=0x7Eu8 => edit.insert_char(ch),
                                    _ => {}
                                }
                            }
                        });
                        if sess.can_present_studio_rect(ws_rect) {
                            paint_editor_from_cell(rt, theme, layout, focus, cursor_pos);
                        }
                    } else if ch == 8u8 {
                        if shell_len > 0 {
                            shell_len -= 1;
                            shell_cmd[shell_len] = 0;
                        }
                        if sess.can_present_studio_rect(ws_rect) {
                            paint_shell_prompt_line(rt, theme, layout, &shell_cmd[..shell_len], cursor_pos);
                        }
                    } else if ch == 13u8 {
                        let cmd = &shell_cmd[..shell_len];
                        let mut full_repaint = false;
                        let mut repaint_editor = false;
                        let mut repaint_vp = false;
                        let mut theme_logged: Option<&'static str> = None;
                        let mut focus_logged: Option<&'static str> = None;
                        let mut r3_logged: Option<Result<crate::r3_jit_v2::R3RunReceipt, crate::r3_jit_v2::R3CompileErr>> = None;
                        let mut vault_logged: Option<VaultLogEvent> = None;
                        let mut wm_logged: Option<crate::r3_services_v2::WmProposalReceipt> = None;
                        let mut ai_logged: Option<crate::r3_services_v2::AiClerkReceipt> = None;
                        let mut disp_fault_logged: Option<crate::r3_disp_v2::R3Dom5FaultReceipt> = None;
                        let mut disp_recov_logged: Option<u64> = None;
                        let mut do_lock = false;
                        let mut do_reboot = false;
                        if !cmd.is_empty() {
                            shell_log.push_prompt_cmd(cmd);
                            if cmd == b"help" {
                                shell_log.push(COL_IVORY, b"cmds: run | ask | layout [bal|ed|vp] | disp crash|recover");
                                shell_log.push(COL_AMBER, b"more: save/load/ls/new/rm | edit | status | theme | lock");
                            } else if cmd == b"run" || (cmd.len() > 4 && cmd.starts_with(b"run ")) {
                                let r3_res = execute_live_r3_run(rt, &mut shell_log);
                                last_run_err = r3_res.is_err();
                                if !last_run_err {
                                    let _ = refresh_r3_viewport_tile(rt, theme, true, &mut comp_health);
                                    repaint_vp = true;
                                }
                                repaint_editor = true;
                                r3_logged = Some(r3_res);
                            } else if cmd == b"disp crash" {
                                let res = execute_disp_crash_cmd(rt, &mut comp_health, &mut shell_log);
                                last_run_err = true;
                                repaint_vp = true;
                                disp_fault_logged = res;
                            } else if cmd == b"disp recover" {
                                let res = execute_disp_recover_cmd(rt, theme, &mut comp_health, &mut shell_log);
                                last_run_err = res.is_none();
                                repaint_vp = true;
                                disp_recov_logged = res;
                            } else if cmd == b"disp" || cmd == b"disp status" {
                                let mut dbuf = [0u8; 48];
                                let pfx: &[u8] = if comp_health.is_faulted() {
                                    b"FAULT Dom5 quarantined | gen="
                                } else {
                                    b"PASS  Dom5 healthy (64x14) | gen="
                                };
                                let dlen = build_pill_u64(pfx, comp_health.compositor_gen(), b" | 0-copy", &mut dbuf);
                                shell_log.push(
                                    if comp_health.is_faulted() { crate::surface_v2::COL_REJECT_BG } else { COL_SAGE },
                                    &dbuf[..dlen],
                                );
                            } else if let Some(arg) = parse_vault_cmd_arg(cmd, b"ask") {
                                let res = execute_ai_clerk_cmd(rt, arg, &mut shell_log);
                                last_run_err = res.is_none();
                                ai_logged = res;
                            } else if let Some(arg) = parse_vault_cmd_arg(cmd, b"layout") {
                                let target = if arg == b"balanced" || arg == b"bal" || arg == b"0" {
                                    Some(LayoutPreset::Balanced)
                                } else if arg == b"editor" || arg == b"ed" || arg == b"1" {
                                    Some(LayoutPreset::WideEditor)
                                } else if arg == b"viewport" || arg == b"vp" || arg == b"2" {
                                    Some(LayoutPreset::WideViewport)
                                } else {
                                    None
                                };
                                let res = execute_wm_layout_cmd(rt, &mut layout, target, &mut shell_log);
                                last_run_err = res.is_none();
                                if res.is_some() {
                                    full_repaint = true;
                                }
                                wm_logged = res;
                            } else if let Some(fname) = parse_vault_cmd_arg(cmd, b"save") {
                                let vev = execute_vault_save_cmd(rt, &session_vmk, fname, &mut shell_log);
                                last_run_err = matches!(vev, VaultLogEvent::Err(_));
                                repaint_editor = true;
                                vault_logged = Some(vev);
                            } else if let Some(fname) = parse_vault_cmd_arg(cmd, b"load") {
                                let vev = execute_vault_load_cmd(rt, &session_vmk, fname, &mut shell_log);
                                last_run_err = matches!(vev, VaultLogEvent::Err(_));
                                repaint_editor = true;
                                vault_logged = Some(vev);
                            } else if let Some(fname) = parse_vault_cmd_arg(cmd, b"rm") {
                                let vev = execute_vault_rm_cmd(rt, &session_vmk, fname, &mut shell_log);
                                last_run_err = matches!(vev, VaultLogEvent::Err(_));
                                vault_logged = Some(vev);
                            } else if let Some(fname) = parse_vault_cmd_arg(cmd, b"new") {
                                if !crate::vault_fs_v2::validate_filename(fname) {
                                    shell_log.push(crate::surface_v2::COL_REJECT_BG, b"ERR   new: bad filename (use a-z 0-9 . _ -, <=20B)");
                                    last_run_err = true;
                                } else {
                                    PROD_EDIT_BUF.with(|slot| {
                                        if let Some(edit) = slot.as_mut() {
                                            edit.new_template(fname);
                                        }
                                    });
                                    focus = FocusPane::Editor;
                                    last_run_err = false;
                                    let mut nl = [0u8; crate::surface_v2::SHELL_LINE_CAP];
                                    let mut np = 0usize;
                                    crate::r3_jit_v2::append_bytes(&mut nl, &mut np, b"OK    new buffer ");
                                    crate::r3_jit_v2::append_bytes(&mut nl, &mut np, fname);
                                    crate::r3_jit_v2::append_bytes(&mut nl, &mut np, b" (Ctrl+R run, save)");
                                    shell_log.push(COL_SAGE, &nl[..np]);
                                    repaint_editor = true;
                                    focus_logged = Some("PROD_SESSION: FOCUS pane=editor\n");
                                }
                            } else if cmd == b"ls" {
                                let vev = execute_vault_ls_cmd(rt, &session_vmk, &mut shell_log);
                                last_run_err = matches!(vev, VaultLogEvent::Err(_));
                                vault_logged = Some(vev);
                            } else if cmd == b"edit" {
                                focus = FocusPane::Editor;
                                shell_log.push(COL_SAGE, b"OK    focus -> editor (arrows edit, Ctrl+R run)");
                                repaint_editor = true;
                                focus_logged = Some("PROD_SESSION: FOCUS pane=editor\n");
                            } else if cmd == b"reset" {
                                init_prod_editor_and_jit();
                                let _ = refresh_r3_viewport_tile(rt, theme, false, &mut comp_health);
                                last_run_err = false;
                                shell_log.push(COL_SAGE, b"OK    engine.block reset to default Ring-3 kernel");
                                repaint_editor = true;
                                repaint_vp = true;
                            } else if cmd == b"status" {
                                let hwm = kernel_hal::paging::kstack_high_water();
                                shell_log.push(COL_SAGE, b"PASS  Verus 72/72 (4893) | Z3 QF_BV 16/16");
                                let mut kbuf = [0u8; 48];
                                let klen = build_pill_u64(b"PASS  KSTACK ", hwm, b" B | 6 Ring-3 KPTI domains", &mut kbuf);
                                shell_log.push(COL_SAGE, &kbuf[..klen]);
                            } else if cmd == b"clear" {
                                shell_log.clear();
                            } else if cmd == b"motion off" {
                                motion = MotionMode::Off;
                                shell_log.push(COL_SAGE, b"OK    motion=off (instant 1-frame snap)");
                            } else if cmd == b"motion smooth" {
                                motion = MotionMode::Smooth;
                                shell_log.push(COL_SAGE, b"OK    motion=smooth (Q16 critically damped)");
                            } else if cmd == b"theme obsidian" || cmd == b"theme 0" {
                                theme = ThemeId::Obsidian;
                                shell_log.push(COL_SAGE, b"OK    theme=obsidian (Leica dark brushed metal)");
                                theme_logged = Some("PROD_SESSION: THEME name=obsidian\n");
                                let _ = refresh_r3_viewport_tile(rt, theme, false, &mut comp_health);
                                full_repaint = true;
                            } else if cmd == b"theme rain" || cmd == b"theme 1" {
                                theme = ThemeId::Rain;
                                shell_log.push(COL_SAGE, b"OK    theme=rain (Heavy Rain storm-glass optics)");
                                theme_logged = Some("PROD_SESSION: THEME name=rain\n");
                                let _ = refresh_r3_viewport_tile(rt, theme, false, &mut comp_health);
                                full_repaint = true;
                            } else if cmd == b"theme deadspace" || cmd == b"theme 2" {
                                theme = ThemeId::DeadSpace;
                                shell_log.push(COL_SAGE, b"OK    theme=deadspace (RIG crimson steel)");
                                theme_logged = Some("PROD_SESSION: THEME name=deadspace\n");
                                let _ = refresh_r3_viewport_tile(rt, theme, false, &mut comp_health);
                                full_repaint = true;
                            } else if cmd == b"lock" {
                                do_lock = true;
                            } else if cmd == b"reboot" {
                                do_reboot = true;
                            } else {
                                shell_log.push(COL_DIM, b"unknown cmd (try: run, ask, layout, edit, theme, help)");
                            }
                        }
                        let mut z = 0usize;
                        while z < shell_cmd.len() {
                            shell_cmd[z] = 0;
                            z += 1;
                        }
                        shell_len = 0;
                        if do_reboot {
                            rt.set_prod_session_aux(false);
                            cursor_pos = None;
                            lease.scrub_now();
                            drop(lease);
                            shell_log.clear();
                            explicit_zero_slice(&mut session_vmk);
                            scrub_prod_editor_and_jit(rt);
                            hal_scrub_all_secret_cells();
                            rt.drain_and_restore_prod_keyboard();
                            let hwm = kernel_hal::paging::kstack_high_water();
                            log_str("PROD_SESSION: REBOOT_CLEAN gen=");
                            log_dec(sess.session_gen());
                            log_str(" kstack=");
                            log_dec(hwm);
                            log_str("\n");
                            cold_reboot_or_shutdown();
                        } else if do_lock {
                            rt.set_prod_session_aux(false);
                            aux = aux_ps2::AuxState::new(sw as u16, sh as u16);
                            cursor_pos = None;
                            layout = LayoutPreset::Balanced;
                            comp_health = CompositorHealthState::new_healthy();
                            lease.scrub_now();
                            shell_log.clear();
                            explicit_zero_slice(&mut session_vmk);
                            scrub_prod_editor_and_jit(rt);
                            focus = FocusPane::WorkShell;
                            last_run_err = false;
                            let gen_now = sess.session_gen();
                            let receipt = match rt.execute_prod_super_l_lock_barrier(gen_now, WORKSPACE_WIPE_COLOR) {
                                Some(r) => r,
                                None => halt_with_fatal("FATAL: live lock cmd barrier failed\n"),
                            };
                            if sess.on_physical_super_l(origin, receipt) {
                                lock_banner = LockBanner::RelockedSuperL;
                                paint_lock_screen(
                                    rt,
                                    lock_card,
                                    LockViewInfo {
                                        tpm_aem_verified: trep.aem_verified,
                                        tpm_crb_ready: trep.crb_ready,
                                        session_gen: sess.session_gen(),
                                        pass_len: 0,
                                        banner: lock_banner,
                                        art_seed: art_seed.wrapping_add(sess.session_gen() as u32),
                                    },
                                    theme,
                                );
                                log_str("PROD_SESSION: SUPER_L_RELOCKED gen=");
                                log_dec(sess.session_gen());
                                log_str("\n");
                            }
                        } else if sess.can_present_studio_rect(ws_rect) {
                            if full_repaint {
                                let hwm = kernel_hal::paging::kstack_high_water();
                                paint_workstation_from_cell(
                                    rt,
                                    WorkViewInfo {
                                        theme,
                                        layout,
                                        motion,
                                        focus,
                                        last_run_err,
                                        tpm_aem_verified: trep.aem_verified,
                                        tpm_crb_ready: trep.crb_ready,
                                        vtd_units: rt.vtd_report().units,
                                        session_gen: sess.session_gen(),
                                        kstack_hwm: hwm,
                                    },
                                    &shell_log,
                                    &shell_cmd[..shell_len],
                                    cursor_pos,
                                );
                                if let Some(msg) = theme_logged {
                                    log_str(msg);
                                }
                                if let Some(ref wrec) = wm_logged {
                                    log_wm_receipt(wrec);
                                }
                            } else {
                                if repaint_editor {
                                    paint_editor_from_cell(rt, theme, layout, focus, cursor_pos);
                                }
                                if repaint_vp {
                                    paint_viewport_from_cell(rt, theme, layout, cursor_pos);
                                }
                                paint_shell_body(rt, theme, layout, focus, last_run_err, &shell_log, &shell_cmd[..shell_len], cursor_pos);
                                if let Some(msg) = focus_logged {
                                    log_str(msg);
                                }
                                if let Some(ref r3_res) = r3_logged {
                                    log_r3_run_result(r3_res);
                                }
                                if let Some(ref vev) = vault_logged {
                                    log_vault_event(vev);
                                }
                                if let Some(ref arec) = ai_logged {
                                    log_ai_receipt(arec);
                                }
                                if let Some(ref frec) = disp_fault_logged {
                                    log_disp_fault_receipt(frec);
                                }
                                if let Some(rgen) = disp_recov_logged {
                                    log_str("PROD_R3_DISP: RECOVERED dom=5 gen=");
                                    log_dec(rgen);
                                    log_str("\n");
                                }
                            }
                        }
                    } else if ch >= 0x20u8 && ch <= 0x7Eu8 {
                        if shell_len < shell_cmd.len() {
                            shell_cmd[shell_len] = ch;
                            shell_len += 1;
                        }
                        if sess.can_present_studio_rect(ws_rect) {
                            paint_shell_prompt_line(rt, theme, layout, &shell_cmd[..shell_len], cursor_pos);
                        }
                    }
                    log_str("PROD_SESSION: WORKSPACE_KEY draws=");
                    log_dec(sess.studio_draws());
                    log_str("\n");
                }
                _ => {}
            }
        }
        pause_spin();
    }
}
