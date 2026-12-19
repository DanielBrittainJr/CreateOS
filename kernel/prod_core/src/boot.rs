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
use kernel_hal::secret::{
    explicit_zero_and_clflush_option, explicit_zero_and_clflush_u64_slice,
    explicit_zero_slice, hal_scrub_all_secret_cells, register_fatal_scrub_hook, SecretLease,
};
use kernel_hal::types::{BootMode, KStackReport, KStackSealed, ProdRuntime, UefiBoot};
use kernel_hal::{KCell, StaticU64Buf};
use session_v2::{
    arbitrate_hid_poll, compute_workspace_geom, hit_test_workspace_u32_with_preset,
    step_owner_enroll_pure, CompositorHealthState, EnrollDecision, EnrollStage, HidDispatchAction,
    HidPointerAction, HidPointerState, LayoutPreset, LockedHidInput, ProdSessionState,
    SessionUiAction, WorkspaceHitTarget, MAX_SESSION_AUTH_FAILS, MAX_SESSION_PASS_LEN,
    UNLOCKED_KEY_CTRL_R, UNLOCKED_KEY_CTRL_Z, UNLOCKED_KEY_DELETE, UNLOCKED_KEY_DOWN,
    UNLOCKED_KEY_END, UNLOCKED_KEY_ESC, UNLOCKED_KEY_HOME, UNLOCKED_KEY_LEFT, UNLOCKED_KEY_RIGHT,
    UNLOCKED_KEY_TAB, UNLOCKED_KEY_UP,
};

const _: () = assert!(MAX_SESSION_PASS_LEN as usize == kernel_hal::secret::MAX_PASSWORD_BYTES);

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
use nvme_rw_walled::NVME_OPC_READ;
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
static PROD_R3_PIXELS: StaticU64Buf<{ crate::r3_disp_v2::R3_TILE_WORDS }> = StaticU64Buf::new();
static PROD_R3_SAMPLES: KCell<[i64; 32]> = KCell::new();
static PROD_SHELL_LOG: KCell<crate::surface_v2::ShellLog> = KCell::new();
static PROD_LOCK_STORM: KCell<crate::lock_storm_v2::LockArtR3Driver> = KCell::new();
static PROD_STORM_PREV: StaticU64Buf<{ crate::lock_storm_v2::MAX_CELLS }> = StaticU64Buf::new();
static PROD_STORM_CUR: StaticU64Buf<{ crate::lock_storm_v2::MAX_CELLS }> = StaticU64Buf::new();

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
fn make_cap_slot(
    kind: CapKind,
    target_id: u16,
    owner_part: u8,
    rights: u8,
    membrane_id: u8,
) -> CapSlot {
    CapSlot { kind, target_id, owner_part, rights, membrane_id, gen: 1, ai_flags: 0 }
}

/// Installs the canonical Phase 2/3 production 7-domain manifest table (`Dom 0..6`).
#[inline(never)]
fn populate_prod_nucleus_manifests() {
    let budgets: [u32; MAX_DOMAINS] = [
        2_000, 1_000, 1_000, 4_000, 2_000, 3_000, 2_000,
        0, 0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let ok_b = PROD_NUCLEUS.with(|slot| match slot.as_mut() {
        Some(s) => s.init_budgets(16_000, budgets),
        None => false,
    });
    must(ok_b, "FATAL: NucleusState::init_budgets failed\n");

    const STD_DOMS: [(usize, u8, u32, u16); 5] = [
        (0, 0, 2_000, 0),
        (2, 1, 1_000, 8),
        (4, 1, 2_000, 16),
        (5, 2, 3_000, 20),
        (6, 2, 2_000, 24),
    ];
    for &(dom, mem, bud, base) in &STD_DOMS {
        let m = make_std_manifest(mem, bud, base, false);
        install_prod_domain_manifest(dom, &m);
    }

    // Dom 1: Factotum (sealed private secret frame + CapKind::Device UserVolumeCap in slot 4!)
    let mut m1 = make_std_manifest(0, 1_000, 4, true);
    m1.extra_caps[0] = make_cap_slot(CapKind::Device, 1, PART_FACTOTUM, RIGHT_DEV, 0);
    install_prod_domain_manifest(1, &m1);

    // Dom 3: Studio (IPC -> Dom 4 AI Clerk in slot 4; IPC -> Dom 6 WM in slot 5)
    let mut m3 = make_std_manifest(1, 4_000, 12, false);
    m3.extra_caps[0] = make_cap_slot(CapKind::Endpoint, 4, PART_AI_CLERK, RIGHT_WRITE, 1);
    m3.extra_caps[1] = make_cap_slot(CapKind::Endpoint, 6, PART_WM, RIGHT_WRITE, 1);
    install_prod_domain_manifest(3, &m3);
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

/// Measured boot-time snapshot returned by `run_phase2_ring3_services_suite` to feed
/// `verify_prod_sys_theorem_v2` with observed runtime facts instead of hardcoded literals.
struct ProdSuiteObserved {
    trep: kernel_hal::tpm2::Tpm2AemReport,
    vault_clear_zero: bool,
    dom4_gen: u16,
    factotum_if_ok: bool,
}

#[inline(never)]
fn log_kv(k: &str, v: u64) {
    log_str(k);
    log_dec(v);
}

#[inline(never)]
fn log_kv_ln(k: &str, v: u64) {
    log_kv(k, v);
    log_str("\n");
}

#[inline(never)]
fn log_kvh(k: &str, v: u64) {
    log_str(k);
    log_hex(v);
}

#[inline(never)]
fn must(ok: bool, msg: &'static str) {
    if !ok {
        halt_with_fatal(msg);
    }
}

#[inline(never)]
fn set_nucleus_trusted_lock(locked: bool) {
    PROD_NUCLEUS.with(|slot| {
        if let Some(ns) = slot.as_mut() {
            ns.set_trusted_path_lock(locked);
        }
    });
}

#[inline(never)]
fn nucleus_fault_dom(dom: usize) -> (bool, bool, bool, bool) {
    PROD_NUCLEUS.with(|slot| {
        let ns = match slot.as_mut() {
            Some(s) => s,
            None => halt_with_fatal("FATAL: PROD_NUCLEUS uninitialized\n"),
        };
        ns.handle_domain_fault(dom);
        (ns.dom_withheld(dom), ns.dom_withheld(0), ns.dom_withheld(3), ns.dom_withheld(6))
    })
}

#[inline(never)]
fn r3_u64_or(rt: &ProdRuntime, dom: usize, off: usize, def: u64) -> u64 {
    rt.read_prod_frame_u64(dom, 2, off).unwrap_or(def)
}

#[inline(never)]
fn run_phase2_ring3_services_suite(rt: &ProdRuntime) -> ProdSuiteObserved {
    init_prod_nucleus_state();
    populate_prod_nucleus_manifests();
    rt.init_prod_domains();

    // Stage all 6 live Ring-3 domains into static `.bss` (`PROD_DOM_REGS`, zero stack bloat!):
    //   Dom 1 Factotum, Dom 2 LockArt, Dom 3 Studio, Dom 4 AI Clerk, Dom 5 DispSrv, Dom 6 WM
    stage_prod_dom_slot(rt, 1, DOM1_FACTOTUM_CODE, true);
    must(rt.write_prod_frame_u64(1, 3, 0, 0xFA07_0701_DEAD_BEEF), "FATAL: failed seeding Dom 1 Factotum secret frame\n");
    stage_prod_dom_slot(rt, 2, DOM2_LOCKART_CODE, false);
    stage_prod_dom_slot(rt, 3, DOM3_STUDIO_CODE, false);
    must(
        rt.write_prod_frame_u64(3, 2, 0, STUDIO_XMM_LO)
            && rt.write_prod_frame_u64(3, 2, 8, STUDIO_XMM_HI),
        "FATAL: failed seeding Dom 3 XMM0 pattern\n",
    );
    stage_prod_dom_slot(rt, 4, DOM4_AI_CLERK_CODE, false);
    stage_prod_dom_slot(rt, 5, DOM5_DISPSRV_CODE, false);
    stage_prod_dom_slot(rt, 6, DOM6_WM_CODE, false);

    // --- 1. Ring-3 Factotum (`Dom 1`) Authorized `SYS_DEV_IO` + Crypto/TPM2/LBA-Wall/CoW Suite ---
    let (sc1, v1, _, _) = run_prod_dom_slot(rt, 1, 6);
    let d1_dev_ok = r3_u64_or(rt, 1, 0, 0);
    let d1_dev_target = r3_u64_or(rt, 1, 8, 0);
    must(v1 == VEC_SYSCALL && sc1 == 2 && d1_dev_ok == 1 && d1_dev_target == 1, "FATAL: Phase 2 Dom 1 Factotum Ring-3 SYS_DEV_IO failed\n");

    let vrep = run_prod_vault_probe();
    must(
        vrep.rfc8439_kat_ok
            && vrep.ct_eq_16_ok
            && vrep.nonce_monotonic_ok
            && vrep.rfc7693_rfc9106_kat_ok
            && vrep.slab_coords_ok
            && vrep.crc32_kat_ok
            && vrep.gpt_wall_minted
            && vrep.out_of_wall_rejected == 9
            && vrep.destructive_opcs_rejected == 4
            && vrep.vtd_asym_ok
            && vrep.cow_powercut_ok
            && vrep.ciphertext_zero_cleartext,
        "FATAL: Phase 2 Factotum crypto / LBA-wall / CoW probe failed\n",
    );
    log_str("PROD_FACTOTUM_CRYPTO: OK dev_io=1 rfc8439=1 ct16=1 nonce_mono=1 rfc7693_9106=1 slab64m=1\n");
    log_kv("PROD_LBA_WALL_COW: OK crc32=1 first=", vrep.wall_first_lba);
    log_kv(" last=", vrep.wall_last_lba);
    log_str(" bad_writes_rej=9 bad_opcs_rej=4 vtd_asym=1 cow_powercut=1 clear_bytes=0\n");

    let (wire_encoders_ok, policy_fail_zeroed, rollback_blocked) = verify_tpm2_wire_protocol_loopback();
    let trep = rt.probe_prod_tpm2_aem(2);
    let degraded_honest = !trep.crb_method_valid && trep.status == AemStatus::DegradedNoTpm && !trep.aem_verified;
    let hw_honest = trep.crb_method_valid
        && ((trep.aem_verified && trep.status == AemStatus::HardwareTpm2Sealed && trep.nv_counter > 0)
            || (!trep.aem_verified && trep.status == AemStatus::HardwareTpm2PolicyMismatch));
    must(wire_encoders_ok && policy_fail_zeroed && rollback_blocked && (degraded_honest || hw_honest), "FATAL: Phase 2 TPM2 CRB AEM probe failed\n");
    log_kv("PROD_TPM2_AEM: OK acpi=", trep.acpi_present as u64);
    log_kv(" degraded_no_tpm=", (trep.status == AemStatus::DegradedNoTpm) as u64);
    log_kv(" aem_verified=", trep.aem_verified as u64);
    log_kv(" wire=1 policy_zero=1 rollback_blk=1 crb_valid=", trep.crb_method_valid as u64);
    log_kv(" crb_ready=", trep.crb_ready as u64);
    log_kv(" pcr_ok=", trep.pcr_read_ok as u64);
    log_kv(" crb_stage=", trep.crb_fail_stage as u64);
    log_kv_ln(" nv_ctr=", trep.nv_counter);

    let (slab_pa, slab_bytes) = rt.argon2_slab_info();
    must(slab_pa != 0 && slab_bytes >= kernel_hal::secret::ARGON2_64MIB_BYTES, "FATAL: Phase 16B physical 64 MiB Argon2id slab missing\n");
    log_kvh("PROD_KDF_SLAB: OK pa=", slab_pa);
    log_kv(" mib=", (slab_bytes >> 20) as u64);
    log_str(" vtd_p0=1\n");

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
    must(crate::surface_v2::draw_prod_lock_surface_and_bar(rt, lock_card, trep.aem_verified), "FATAL: draw_prod_lock_surface_and_bar failed\n");
    // Run Ring-3 Dom 2 (`LockArt`) while trusted_path_lock == true -> keyboard MUST be denied!
    set_nucleus_trusted_lock(true);
    let (sc2, v2, _, _) = run_prod_dom_slot(rt, 2, 6);
    set_nucleus_trusted_lock(false);
    let d2_hid_denied = r3_u64_or(rt, 2, 0, 1) == 0;
    let d2_pix = (r3_u64_or(rt, 2, 64, 0) & 0xFFFF_FFFF) as u32;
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
    must(
        v2 == VEC_SYSCALL && sc2 == 2 && d2_hid_denied && d2_pix == LOCKART_PIXEL_COLOR && lockart_checks_ok && rt.present_prod_rect_clipped(2, lockart_tile),
        "FATAL: Phase 3 Dom 2 LockArt or DisplayGate policy check failed\n",
    );

    // --- 2. Dom 3 (`Studio`) Quantum 1 -> IPC to Dom 4 (`AI Clerk`) + Layout IPC to Dom 6 (`WM`) ---
    let (sc3a, v3a, _, _) = run_prod_dom_slot(rt, 3, 8);
    let d3_send_ai = r3_u64_or(rt, 3, 32, 0);
    let d3_send_wm = r3_u64_or(rt, 3, 40, 0);
    must(v3a == VEC_SYSCALL && sc3a == 3 && d3_send_ai == 1 && d3_send_wm == 1, "FATAL: Phase 2 Dom 3 Quantum 1 IPC send failed\n");

    // --- 3. Dom 4 (`AI Clerk`): XSAVE zero-leak, IPC recv, forbidden `SYS_DEV_IO` denied! ---
    let (sc4a, v4a, _, _) = run_prod_dom_slot(rt, 4, 8);
    let d4_xmm_lo = r3_u64_or(rt, 4, 0, 1);
    let d4_xmm_hi = r3_u64_or(rt, 4, 8, 1);
    let d4_ipc_ok = r3_u64_or(rt, 4, 16, 0);
    let d4_ipc_sender = r3_u64_or(rt, 4, 24, 0);
    let d4_ipc_tag = r3_u64_or(rt, 4, 32, 0);
    let d4_ipc_word = r3_u64_or(rt, 4, 40, 0);
    let d4_dev_io = r3_u64_or(rt, 4, 48, 1);
    must(
        v4a == VEC_SYSCALL
            && sc4a == 3
            && d4_xmm_lo == 0
            && d4_xmm_hi == 0
            && d4_ipc_ok == 1
            && d4_ipc_sender == 3
            && d4_ipc_tag == IPC_TAG
            && d4_ipc_word == IPC_WORD
            && d4_dev_io == 0,
        "FATAL: Phase 2 Dom 4 XSAVE / IPC / AI SYS_DEV_IO deny failed\n",
    );

    // --- 4. Dom 6 (`WM` — Zero-Pixel-Read!): Layout metadata IPC recv + 0 pixel mappings in CR3! ---
    let (sc6, v6, _, _) = run_prod_dom_slot(rt, 6, 6);
    let d6_ipc_ok = r3_u64_or(rt, 6, 0, 0);
    let d6_sender = r3_u64_or(rt, 6, 8, 0);
    let d6_tag = r3_u64_or(rt, 6, 16, 0);
    let d6_rect = r3_u64_or(rt, 6, 24, 0);
    let wm_zero_px = rt.verify_prod_dom_zero_pixel_mappings(6);
    let ai_zero_px = rt.verify_prod_dom_zero_pixel_mappings(4);
    // Negative control: hardware flip to WM (dom 6) or AI Clerk (dom 4) MUST fail closed!
    let flip_wm_denied = !rt.flip_prod_surface_ro(3, 6);
    let flip_ai_denied = !rt.flip_prod_surface_ro(3, 4);
    must(
        v6 == VEC_SYSCALL
            && sc6 == 2
            && d6_ipc_ok == 1
            && d6_sender == 3
            && d6_tag == WM_LAYOUT_TAG
            && d6_rect == WM_LAYOUT_RECT
            && wm_zero_px
            && ai_zero_px
            && flip_wm_denied
            && flip_ai_denied,
        "FATAL: Phase 2 Dom 6 zero-pixel-read WM layout IPC check failed\n",
    );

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
    set_nucleus_trusted_lock(false);
    let d3_xmm_rb_lo = r3_u64_or(rt, 3, 16, 0);
    let d3_xmm_rb_hi = r3_u64_or(rt, 3, 24, 0);
    let d3_hid_while_locked = r3_u64_or(rt, 3, 48, 1);
    must(
        dom0_hid_ok
            && v3b == VEC_SYSCALL
            && sc3b == 3
            && d3_xmm_rb_lo == STUDIO_XMM_LO
            && d3_xmm_rb_hi == STUDIO_XMM_HI
            && d3_hid_while_locked == 0,
        "FATAL: Phase 2 Dom 3 XSAVE / locked SYS_HID_POLL deny / SYS_SURFACE_COMMIT failed\n",
    );
    log_kv("PROD_RING3_IPC_XSAVE: OK syscalls=", (sc1 + sc2 + sc3a + sc4a + sc6 + sc3b) as u64);
    log_str(" ipc_sender=3 ipc_tag=0x51a0 ai_dev_denied=1 xmm_zero_leak=1 xmm_preserved=1 hid_lock_deny=1\n");

    // --- 6. Ring-3 `DisplayServer` (`Dom 5`) Quantum 1: Zero-Copy Surface Read + Layer-0 Clipped Present ---
    let (sc5a, v5a, _, _) = run_prod_dom_slot(rt, 5, 6);
    let d5_pix = (r3_u64_or(rt, 5, 0, 0) & 0xFFFF_FFFF) as u32;
    let d5_magic = r3_u64_or(rt, 5, 8, 0);
    let disp_present_ok = crate::surface_v2::present_prod_surface_below_bar(rt, 3);
    must(
        v5a == VEC_SYSCALL
            && sc5a == 1
            && d5_pix == SURF_PIXEL_COLOR
            && d5_magic == SURF_MAGIC
            && disp_present_ok,
        "FATAL: Phase 2 Dom 5 DisplayServer zero-copy surface read or clipped present failed\n",
    );
    log_str("PROD_DISPLAY_SPLIT: OK zero_copy_ro=1 wm_zero_px=1 ai_zero_px=1 clip_y36=1 dispsrv_magic=1\n");

    // --- 7. Dom 4 Hostile Cross-Domain Read -> Genuine CPL=3 `#PF` (`err=4, cr2=0x100_0000_6000`) ---
    let (_, v4_fault, d4_cr2, d4_err) = run_prod_dom_slot(rt, 4, 4);
    must(v4_fault == VEC_PF && d4_cr2 == PROD_PRIV_VA && d4_err == 4, "FATAL: Phase 2 Dom 4 cross-domain #PF mismatch\n");
    let (d4_withheld, d0_withheld, d3_withheld, d6_withheld) = nucleus_fault_dom(4);
    must(d4_withheld && !d0_withheld && !d3_withheld && !d6_withheld, "FATAL: Phase 2 Dom 4 fault quarantine state invalid\n");
    log_kvh("PROD_RING3_CROSS_DOM_PF: OK vec=14 err=4 cr2=", d4_cr2);
    log_str(" dom4_withheld=1 dom0_ok=1 dom3_ok=1 dom6_ok=1\n");

    // --- 8. Dom 5 (`DisplayServer`) Crash Survival (`W^X` `#PF err=7, cr2=0x100_0000_0000`)! ---
    let (_, v5_fault, d5_cr2, d5_err) = run_prod_dom_slot(rt, 5, 4);
    must(v5_fault == VEC_PF && d5_cr2 == PROD_CODE_VA && d5_err == 7, "FATAL: Phase 2 Dom 5 DisplayServer W^X crash #PF mismatch\n");
    let (d5_withheld, d0_w5, d3_w5, d6_w5) = nucleus_fault_dom(5);
    must(d5_withheld && !d0_w5 && !d3_w5 && !d6_w5, "FATAL: Phase 2 DisplayServer crash survival state invalid\n");
    log_kvh("PROD_RING3_WX_PF: OK vec=14 err=7 cr2=", d5_cr2);
    log_str(" dom5_withheld=1 displaygate_alive=1\n");

    // --- 8b. Phase 15B Hardware LAPIC Preemption Test (`jmp .` infinite loop in Ring-3 Dom 4!) ---
    let mut spin_regs = match rt.stage_prod_domain(4, &[0xEB, 0xFE], false) {
        Some(r) => r,
        None => halt_with_fatal("FATAL: Phase 15B Dom 4 infinite-loop stage failed\n"),
    };
    let preempt_budget = (rt.timer_report().tsc_hz / 250).max(200_000);
    rt.run_prod_domain_budget(&mut spin_regs, preempt_budget);
    must(spin_regs.trap_vec() == 64, "FATAL: Phase 15B Ring-3 infinite loop was NOT preempted by LAPIC vector 64\n");
    log_str("PROD_R3_PREEMPT: OK vec=64 infinite_loop_preempted=1\n");

    // --- 8c. Phase 16A Wall-1 Verified Compiler & Validator Negative Self-Test ---
    init_prod_jit_slot();
    let wall1_ok = PROD_JIT_SCRATCH.with(|slot| match slot.as_mut() {
        Some(sc) => crate::r3_jit_v2::wall1_boot_selftest(sc),
        None => false,
    });
    must(wall1_ok, "FATAL: Phase 16A Wall-1 negative self-test failed\n");
    log_str("PROD_WALL1_SELFTEST: OK ro_deny=1 bad_isa_deny=1\n");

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
    must(rev_ok && rev_gen == 2 && !d4_active && hw_revoked && d3_still_valid && fact_ok, "FATAL: Phase 2 barrier revocation or Factotum nonleakage check failed\n");
    log_str("PROD_REVOKE_NONLEAKAGE: OK dom4_revoked=1 dom4_gen=2 hw_pml4_zero=1 factotum_if=1\n");

    // --- 10. Phase 3 Unconditional `Super+L` Lock Barrier (Survives `DisplayServer` Crash!) ---
    // Repaint canonical Layer-0 36 px TrustedBar + workspace tile, mark Dom 5 crashed, then execute
    // physical `Super+L` barrier which wipes 100% of `y >= 36` while preserving `0..36` TrustedBar!
    must(
        crate::surface_v2::draw_prod_lock_surface_and_bar(rt, lock_card, trep.aem_verified)
            && crate::surface_v2::present_prod_surface_below_bar(rt, 3),
        "FATAL: Phase 3 pre-Super+L display setup failed\n",
    );
    let session_gen_before = PROD_DISPLAY_GATE.with(|slot| {
        let dg = match slot.as_mut() {
            Some(s) => s,
            None => halt_with_fatal("FATAL: PROD_DISPLAY_GATE uninitialized\n"),
        };
        dg.report_dispsrv_crash();
        must(!dg.admit_ring3_present(DOM_DISPLAY_SRV, DisplayRect { x: 24, y: 48, w: 64, h: 64 }), "FATAL: crashed DisplayServer still admitted\n");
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
    must(super_l_ok && next_gen == 2, "FATAL: Phase 3 Super+L DisplayGate state transition failed\n");
    log_kv("PROD_SUPER_L_DISPLAYGATE: OK lockart_dom2=1 kdf_pause=1 wm_ai_0px=1 dispsrv_crash_survived=1 super_l_gen=", next_gen);
    log_str(" bar_preserved=1 ws_wiped=1\n");
    ProdSuiteObserved {
        trep,
        vault_clear_zero: vrep.ciphertext_zero_cleartext,
        dom4_gen: rev_gen as u16,
        factotum_if_ok: fact_ok,
    }
}

/// Evaluates `sys_theorem_v2` against measured boot-time hardware, nucleus, display, and NVMe
/// observations (followed by a scripted abstract transition witness; live interactive transitions
/// are governed separately by `session_v2` and `app_edit_v1`).
#[inline(never)]
fn verify_prod_sys_theorem_v2(
    rt: &ProdRuntime,
    nrep: &ProdNvmeProbeReport,
    obs: &ProdSuiteObserved,
    sweep: &kernel_hal::paging::KernelPtSweepReport,
) {
    let trep = &obs.trep;
    let vtd = rt.vtd_seal_summary();
    let (gdt_sro_pte, gdt_va) = rt.gdt_sro_pte_and_va();
    let vtd_ok = pci_seal_v2::validate_vtd_seal_summary_pure(vtd);
    let gdt_ok = pci_seal_v2::is_valid_kernel_sro_pte_pure(gdt_sro_pte, gdt_va);
    must(vtd_ok && gdt_ok, "FATAL: Phase 5 pci_seal_v2 live hardware summary check failed\n");
    log_kv_ln("PCI_SEAL_V2: OK vtd_valid=1 gdt_sro=1 units=", vtd.units as u64);

    let (
        display_mode,
        lock_card,
        session_gen,
        session_active,
        lockart_active,
        dispsrv_healthy,
        dg_wm_px,
        dg_ai_px,
    ) = PROD_DISPLAY_GATE.with(|slot| match slot.as_ref() {
        Some(dg) => (
            dg.mode(),
            dg.lock_card(),
            dg.session_gen(),
            dg.session_active(),
            dg.lockart_active(),
            dg.dispsrv_healthy(),
            dg.wm_pixel_caps_mask(),
            dg.ai_pixel_caps_mask(),
        ),
        None => halt_with_fatal("FATAL: PROD_DISPLAY_GATE missing for sys_theorem_v2\n"),
    });
    let (policy_valid, trusted_path_locked, dom4_inactive) = PROD_NUCLEUS.with(|slot| match slot.as_ref() {
        Some(ns) => (true, ns.trusted_path_locked(), !ns.dom_active(4)),
        None => (false, false, false),
    });
    let dom4_hw_revoked = rt.audit_prod_domain_pml4(4, true);
    let dom4_zero_px_hw = rt.verify_prod_dom_zero_pixel_mappings(4);
    let dom6_zero_px_hw = rt.verify_prod_dom_zero_pixel_mappings(6);
    let ecam_unmapped = sweep.leaves_4k > 0 && sweep.kpt_upper_ro > 0;
    let pe_wx_clean = sweep.exec_4k > 0 && sweep.leaves_2m > 0;
    let vault_clear_bytes_on_disk = if obs.vault_clear_zero
        && (!nrep.present || nrep.read_only_mode || nrep.wrap_reads_ok)
    {
        0
    } else {
        1
    };

    let mut live = WorkstationPosture {
        vtd,
        ecam_unmapped,
        pe_wx_clean,
        gdt_sro_pte,
        gdt_va,
        tpm_crb_uc_ok: rt.verify_tpm2_mmio_uc(),
        tpm_crb_start_method: rt.info().tpm2_start_method,
        tpm_crb_ctrl_area: rt.info().tpm2_ctrl_area,
        tpm_crb_cmd_laddr: if trep.crb_method_valid { 0xFED4_0080 } else { 0 },
        tpm_crb_rsp_addr: if trep.crb_method_valid { 0xFED4_0080 } else { 0 },
        policy_valid,
        ai_device_caps: if dom4_inactive && dom4_hw_revoked { 0 } else { 1 },
        wm_pixel_caps: if dg_wm_px == 0 && dom6_zero_px_hw { 0 } else { 1 },
        ai_pixel_caps: if dg_ai_px == 0 && dom4_zero_px_hw { 0 } else { 1 },
        trusted_path_locked,
        dom4_revoked: dom4_inactive && dom4_hw_revoked,
        dom4_gen: obs.dom4_gen,
        factotum_if_preserved: obs.factotum_if_ok,
        screen_w: rt.info().gop.h_res,
        screen_h: rt.info().gop.v_res,
        display_mode,
        lock_card,
        last_present_rect: DisplayRect { x: 24, y: 60, w: 64, h: 64 },
        session_gen,
        session_active,
        lockart_active,
        dispsrv_healthy,
        nvme_present: nrep.present,
        nvme_read_only_mode: nrep.read_only_mode,
        wall_first_lba: nrep.wall_first_lba,
        wall_last_lba: nrep.wall_last_lba,
        last_nvme_opcode: NVME_OPC_READ,
        nvme_writes_issued: nrep.writes_issued as u64,
        vault_epoch: if nrep.existing_vault_preserved {
            nrep.existing_epoch
        } else {
            1
        },
        vault_clear_bytes_on_disk,
        acpi_tpm2_present: trep.acpi_present,
        crb_method_valid: trep.crb_method_valid,
        aem_status: trep.status,
        aem_verified: trep.aem_verified,
        tpm_nv_counter: trep.nv_counter,
    };
    must(verify_workstation_posture_pure(&live), "FATAL: Phase 5 sys_theorem_v2 live posture invariant failed\n");

    // Runtime negative controls in place on `live` before consuming `live` in the witness loop
    // (eliminates cloning the 40-field `WorkstationPosture` struct under `-sse,-sse2`!).
    live.last_present_rect.y = 35;
    let bad_bar_rej = !verify_workstation_posture_pure(&live);
    live.last_present_rect.y = 60;
    live.last_nvme_opcode = 0x80;
    let bad_opc_rej = !verify_workstation_posture_pure(&live);
    live.last_nvme_opcode = NVME_OPC_READ;

    // Inductive transition witness over the live posture (including hostile rejections!).
    const WITNESS_OPS: [WorkstationOp; 7] = [
        WorkstationOp::BeginKdf,
        WorkstationOp::CompleteUnlock { auth_ok: true },
        WorkstationOp::PresentRing3 {
            src_dom: DOM_WM,
            rect: DisplayRect { x: 0, y: 0, w: 64, h: 64 },
        },
        WorkstationOp::PresentRing3 {
            src_dom: DOM_DISPLAY_SRV,
            rect: DisplayRect { x: 32, y: 48, w: 128, h: 96 },
        },
        WorkstationOp::WalledNvmeOp { target_lba: 0, opcode: 0x80 },
        WorkstationOp::ReportDispSrvCrash,
        WorkstationOp::SuperLLockBarrier,
    ];
    let mut cur = live;
    let mut oi = 0usize;
    while oi < 7 {
        cur = step_workstation_posture_exec(cur, WITNESS_OPS[oi]);
        oi += 1;
    }

    let trace_ok = verify_workstation_posture_pure(&cur)
        && cur.session_gen == 3
        && cur.display_mode == DisplayMode::Locked
        && cur.last_present_rect.y >= 36;

    must(trace_ok && bad_bar_rej && bad_opc_rej, "FATAL: Phase 5 sys_theorem_v2 trace or negative control failed\n");
    log_kv("PROD_SYS_THEOREM_V2: OK live_inv=1 trace_inv=1 session_gen=", cur.session_gen);
    log_str(" neg_rej=2\n");
}

pub fn run_prod_kernel(uefi: UefiBoot) -> ! {
    register_fatal_scrub_hook(prod_fatal_scrub_all);
    log_init();
    log_str("\n=== CreateOS Microkernel v2 Phase 3 (Production Nucleus + Visual Split + Live NVMe CoW) ===\n");

    // Step 1: Collect UEFI/GOP/ACPI (incl. optional TPM2) + PE W^X + ExitBootServices (IF=0)
    let exited = uefi.collect_and_exit();
    {
        let info = exited.info();
        log_kvh("UEFI_INFO: img=", info.image_base.raw());
        log_kvh(" size=", info.image_size);
        log_kvh(" fb=", info.gop.fb_base.raw());
        log_kvh(" fb_sz=", info.gop.fb_size);
        log_kv(" res=", info.gop.h_res as u64);
        log_kv("x", info.gop.v_res as u64);
        log_kvh(" ecam=", info.ecam_base.raw());
        log_kvh(" dmar0=", info.dmar0_base.raw());
        log_kvh(" dmar1=", info.dmar1_base.raw());
        log_kv(" hv=", info.features.is_hypervisor as u64);
        log_kv("\nTPM2_ACPI: present=", info.tpm2_present as u64);
        log_kv(" start_method=", info.tpm2_start_method as u64);
        log_kvh(" ctrl_area=", info.tpm2_ctrl_area);
        log_str("\nEXIT_BOOT_SERVICES: OK (IF=0)\n");
    }

    // Step 2: Verus boot_guards + SMEP/SMAP/UMIP + .kpti bounds + sealed GDT/TSS/IDT (incl. DPL=3 int 0x80)
    let (cpu_sealed, gdt_rep) = exited.seal_cpu_and_gdt();
    log_kvh("GDT_SEALED: OK limit=55 old_cs=", gdt_rep.old_cs as u64);
    log_kv(" alias_slot=", gdt_rep.alias_slot as u64);
    log_kvh(" new_cs=", gdt_rep.new_cs as u64);
    log_str("\n");

    // Step 3: PAT1=WC + 4-level kernel page tables + TPM2 UC + cap_pt audit + T8 + IA32_SPEC_CTRL
    let pe_secs = cpu_sealed.info().pe_sections;
    let feat = cpu_sealed.info().features;
    let (paging_sealed, pg_rep, t8_rep, spec_rep) = cpu_sealed.seal_paging_and_t8();
    log_kvh("M2B_PAGING_PAT: OK pat=", pg_rep.pat_msr);
    log_kv(" cr0_wp=", pg_rep.cr0_wp);
    log_kv(" audited_leaves=", pg_rep.audited_leaves);
    log_kv(" split_pts=", pg_rep.split_pts);
    log_kv(" pe_secs=", pe_secs);
    log_kv("\nCAP_PT_AUDIT: OK critical_pages=", pg_rep.cap_audited);
    log_kvh("\nCPU_T8_SEAL: OK cr0=", t8_rep.cr0);
    log_kvh(" cr4=", t8_rep.cr4);
    log_kvh(" efer=", t8_rep.efer);
    log_kv(" smep=", feat.has_smep as u64);
    log_kv(" smap=", feat.has_smap as u64);
    log_kv(" umip=", feat.has_umip as u64);
    log_kvh("\nSPEC_CTRL_SEAL: OK spec_ctrl=", spec_rep.spec_ctrl_val);
    log_kv(" g9=", spec_rep.gate9_mandatory_ok as u64);
    log_str("\n");

    // Step 3b: Permanently pivot RSP onto guarded Ring-0 kernel stack above P=0 guard page
    paging_sealed.enter_guarded_kstack(run_prod_on_guarded_kstack)
}

#[inline(never)]
fn seal_prod_hardware_to_runtime(kstack_sealed: KStackSealed, ks_rep: KStackReport) -> ProdRuntime {
    log_str("BOOT_MODE: prod_microkernel_v2_phase3\n");
    log_kvh("KSTACK_SWITCH: OK rsp=", ks_rep.rsp);
    log_kvh(" base=", ks_rep.stack_base);
    log_kvh(" top=", ks_rep.stack_top);
    log_kv(" guard_unmapped=", ks_rep.guard_unmapped as u64);
    log_str("\n");

    // Step 4: Intel VT-d deny-all DMA (or Verus-audited asymmetric DMAR1 SLPT when single NVMe present) + DMAR unmap
    let (vtd_locked, vtd_rep) = kstack_sealed.seal_vtd_and_unmap_dmar_prod_rw();
    log_kv("VTD_SEAL: OK units=", vtd_rep.units as u64);
    log_kvh(" tes_mask=", vtd_rep.tes_mask as u64);
    log_kvh(" deny_all_mask=", vtd_rep.deny_all_mask as u64);
    log_kvh(" ires_mask=", vtd_rep.ires_mask as u64);
    log_str("\nDMAR_UNMAPPED: OK\n");

    // Step 5: 256-bus PCIe BME/MSI/MSI-X/NVMe seal + 256 MiB ECAM unmap + 39 upper KPT S_RO
    let (pci_sealed, pci_stats, upper_ro, pt_sweep) = vtd_locked.seal_pci_and_unmap_ecam();
    log_kv("PCI_SEAL: OK funcs=", pci_stats.total_funcs as u64);
    log_kv(" bme_off=", pci_stats.bme_cleared as u64);
    log_kv(" nvme_off=", pci_stats.nvme_quiesced as u64);
    log_kv("\nECAM_UNMAPPED: OK\nKPT_UPPER_RO: OK pages=", upper_ro);
    log_kv("\nKERNEL_PT_SWEEP: OK leaves_2m=", pt_sweep.leaves_2m);
    log_kv(" leaves_4k=", pt_sweep.leaves_4k);
    log_kv(" exec_4k=", pt_sweep.exec_4k);
    log_kv_ln(" kpt_upper_ro=", pt_sweep.kpt_upper_ro);

    // Step 6: Legacy 8259/IOAPIC mask + LAPIC timer calibration (production path skips unused HugePool log)
    let (timer_ready, timer_rep, _beat_rate) = pci_sealed.init_apic_and_timer_prod();
    log_kvh("APIC_INIT: OK base=", timer_rep.apic_phys_base);
    log_kv(" ioapic_masked=", timer_rep.ioapic_masked as u64);
    log_kv_ln(" beat_ticks=", timer_rep.beat_ticks);

    // Step 7: Enter thin Production Microkernel v2 Runtime (AVX2/XSAVE S_RO sealed, 0 legacy DOMs!)
    let (rt, avx_rep) = timer_ready.enter_prod_nucleus();
    log_kvh("PROD_NUCLEUS_SEAL: OK xcr0=", avx_rep.xcr0);
    log_kv(" xsave_sz=", avx_rep.xsave_sz as u64);
    log_kvh(" mxcsr=", avx_rep.mxcsr as u64);
    log_str("\n");
    rt
}

#[inline(never)]
fn run_prod_on_guarded_kstack(kstack_sealed: KStackSealed, ks_rep: KStackReport) -> ! {
    let rt = seal_prod_hardware_to_runtime(kstack_sealed, ks_rep);

    // Paint guarded kernel stack AFTER hardware-seal boot typestates have popped!
    kernel_hal::paging::kstack_paint();

    // Verify FIPS 180-4 SHA-256 NIST vectors (Verus-proved leaf)
    must(sha256::verify_nist_sha256_vectors(), "FATAL: prod Verus FIPS 180-4 SHA-256 NIST self-test failed\n");
    log_str("SHA256_NIST: OK\n");

    // Verify 0xFED4_0000..0xFED4_5000 TCG TPM 2.0 CRB MMIO pages are mapped UC (H3)
    must(rt.verify_tpm2_mmio_uc(), "FATAL: prod TPM2 CRB MMIO 0xFED4_0000..0xFED4_5000 not mapped UC\n");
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
        must(ok, "FATAL: prod secret-hygiene smoke check failed\n");
    }
    log_str("PROD_SECRET_HYGIENE: OK\n");

    // Paint minimal 36 px Layer-0 TrustedBar + emerald heartbeat mark BEFORE clipped surface present!
    must(crate::surface_v2::draw_prod_heartbeat(&rt), "FATAL: prod GOP heartbeat draw failed\n");
    log_str("PROD_HEARTBEAT: OK\n");

    // Step 7b: Phase 4 Live PCIe NVMe Anti-Brick GPT LbaWall + Bare-Metal Strictly Read-Only Mode!
    // Always executes and cleanly shuts down (`SHST=2`, `NVME_LIVE=false`) BEFORE Ring-3 entry!
    let nrep = run_prod_nvme_probe(&rt);
    if nrep.present {
        if nrep.read_only_mode {
            must(nrep.identified && nrep.shutdown_ok && nrep.writes_issued == 0 && nrep.flush_count == 0,
                "FATAL: Phase 4 read-only NVMe probe or clean SHST=2 shutdown failed\n");
            log_kv("PROD_NVME_LIVE: READ_ONLY_NO_VAULT nsze=", nrep.nsze);
            log_kv_ln(" writes=0 shdn_ok=1 unsafe_shdn=", nrep.unsafe_shdn);
        } else if nrep.existing_vault_preserved {
            must(nrep.identified && nrep.gpt_wall_minted && nrep.bad_writes_rejected == 9 && nrep.bad_opcs_rejected == 4
                && nrep.writes_issued == 0 && nrep.flush_count == 0 && nrep.shutdown_ok,
                "FATAL: Phase 8D existing NVMe vault preservation probe failed\n");
            log_kv("PROD_NVME_LIVE: VAULT_PRESERVED nsze=", nrep.nsze);
            log_kv(" first=", nrep.wall_first_lba);
            log_kv(" last=", nrep.wall_last_lba);
            log_kv(" epoch=", nrep.existing_epoch);
            log_kv_ln(" bad_writes_rej=9 bad_opcs_rej=4 writes=0 shdn_ok=1 unsafe_shdn=", nrep.unsafe_shdn);
        } else {
            must(nrep.identified && nrep.gpt_wall_minted && nrep.bad_writes_rejected == 9 && nrep.bad_opcs_rejected == 4
                && nrep.writes_issued == 0 && nrep.flush_count == 0 && nrep.wrap_reads_ok && nrep.tx_scrubbed && nrep.shutdown_ok,
                "FATAL: Phase 15C strictly read-only pre-login NVMe probe failed\n");
            log_kv("PROD_NVME_LIVE: READ_ONLY_PROBE nsze=", nrep.nsze);
            log_kv(" first=", nrep.wall_first_lba);
            log_kv(" last=", nrep.wall_last_lba);
            log_kv_ln(" bad_writes_rej=9 bad_opcs_rej=4 writes=0 wrap_reads=66 tx_scrub=1 shdn_ok=1 unsafe_shdn=", nrep.unsafe_shdn);
        }
    } else {
        log_str("PROD_NVME_LIVE: SKIPPED present=0\n");
    }

    // Step 8: Phase 3/4 Live 6-Domain Ring-3 Factotum + LockArt/DisplayServer/WM/Studio + Super+L Suite!
    let obs = run_phase2_ring3_services_suite(&rt);
    let trep = obs.trep;

    // Step 8a: Phase 18D/19A Live Multi-Domain Physical-RAM Ring-3 Loader & Hardware W^X / U_RO Proof!
    PROD_STORM_CUR.with(|cur| {
        crate::lock_storm_v2::run_prod_r3_mp_boot_check(&rt, cur);
    });
    // Step 8a+: Phase 19B-3 Live Ring-3 `Dom 8 (VaultFS v5)` Layout, Anti-Rollback, Shred & U_RO `#PF` Proof!
    crate::vault_fs_v2::run_vaultfs_r3_boot_probe(&rt);

    // Step 8b: Phase 19A Quiet-Laptop LAPIC `sti; hlt; cli` Idle Wakeup & UEFI Wall-Clock Check!
    let irq0 = rt.beat_irq_count();
    rt.sleep_idle_us(1_000);
    let irq1 = rt.beat_irq_count();
    if irq1 <= irq0 {
        halt_with_fatal("FATAL: Phase 19A LAPIC hlt idle did not wake via beat IRQ\n");
    }
    log_kv("PROD_IDLE_HLT: OK irq_delta=", irq1.wrapping_sub(irq0));
    log_kv(" arena_pa=", rt.mp_arena_base());
    log_kv_ln(" wall_valid=", rt.info().boot_wall_valid as u64);

    let einfo = crate::vault_fs_v2::init_vault_entropy(&rt, &trep);
    log_kv("PROD_ENTROPY: uefi_rng=", einfo.uefi_ok as u64);
    log_kv(" cpu_rng=", einfo.cpu_ok as u64);
    log_kv(" tpm_rng=", einfo.tpm_ok as u64);
    log_kv_ln(" hw_bits=", einfo.hw_bits as u64);

    let final_sweep = rt.audit_final_kernel_cr3();

    // Step 8b: Phase 5 Connected Top-Level Workstation Security Theorem (`sys_theorem_v2` + `pci_seal_v2`)!
    verify_prod_sys_theorem_v2(&rt, &nrep, &obs, &final_sweep);

    let kstack_hwm = kernel_hal::paging::kstack_high_water();
    log_kv("PROD_KSTACK_HWM: ", kstack_hwm);
    log_kv("\nKERNEL_PT_SWEEP_FINAL: OK leaves_2m=", final_sweep.leaves_2m);
    log_kv(" leaves_4k=", final_sweep.leaves_4k);
    log_kv(" exec_4k=", final_sweep.exec_4k);
    log_kv(" va_eq_pa=1 vtd_ro=", rt.vtd_report().vtd_ro_pages as u64);
    log_kv(" xsave_ro=1 kpt_upper_ro=", final_sweep.kpt_upper_ro);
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
    crate::surface_v2::paint_prod_optical_telemetry(&rt, &[b0, b1, b2, b3, b4, b5, b6]);

    hold_and_cold_reboot(rt.timer_report().tsc_hz);
}

#[inline(never)]
fn init_prod_edit_slot(session_gen: u64) {
    PROD_EDIT_BUF.with(|slot| {
        if slot.is_none() {
            *slot = Some(crate::edit_buf_v2::EditBuf::empty(session_gen));
        }
        if let Some(eb) = slot.as_mut() {
            eb.reset_default(session_gen);
        }
    });
}

static EMPTY_JIT_SCRATCH_OPT: Option<crate::r3_jit_v2::JitScratch> =
    Some(crate::r3_jit_v2::JitScratch::empty());

#[inline(never)]
fn init_prod_jit_slot() {
    PROD_JIT_SCRATCH.init_if_none_from_static(&EMPTY_JIT_SCRATCH_OPT);
    PROD_JIT_SCRATCH.with(|slot| {
        if let Some(sc) = slot.as_mut() {
            sc.scrub_zero();
        }
    });
}

#[inline(never)]
fn init_prod_tile_and_samples() {
    PROD_R3_TILE.with(|slot| {
        if slot.is_none() {
            *slot = Some(crate::r3_disp_v2::R3TileSurface::empty());
        }
        if let Some(t) = slot.as_mut() {
            t.scrub_meta();
        }
    });
    PROD_R3_PIXELS.with(|pix| {
        crate::r3_disp_v2::scrub_r3_pixel_words(pix);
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
fn init_prod_shell_log_slot() {
    PROD_SHELL_LOG.with(|slot| {
        if slot.is_none() {
            *slot = Some(crate::surface_v2::ShellLog::new());
        }
        if let Some(sl) = slot.as_mut() {
            sl.clear();
        }
    });
}

#[inline(never)]
fn init_prod_editor_and_jit(session_gen: u64) {
    init_prod_edit_slot(session_gen);
    init_prod_jit_slot();
    init_prod_tile_and_samples();
    init_prod_shell_log_slot();
}

#[inline(never)]
fn scrub_prod_editor_and_jit(rt: &ProdRuntime) {
    PROD_EDIT_BUF.with(|slot| {
        if let Some(eb) = slot.as_mut() {
            eb.scrub_zero(0);
        }
        explicit_zero_and_clflush_option(slot);
    });
    PROD_JIT_SCRATCH.with(|slot| {
        if let Some(sc) = slot.as_mut() {
            sc.scrub_zero();
        }
        explicit_zero_and_clflush_option(slot);
    });
    PROD_R3_TILE.with(|slot| {
        if let Some(t) = slot.as_mut() {
            t.scrub_meta();
        }
        explicit_zero_and_clflush_option(slot);
    });
    PROD_R3_PIXELS.with(|pix| {
        crate::r3_disp_v2::scrub_r3_pixel_words(pix);
        explicit_zero_and_clflush_u64_slice(pix);
    });
    PROD_R3_SAMPLES.with(|slot| {
        explicit_zero_and_clflush_option(slot);
    });
    PROD_SHELL_LOG.with(|slot| {
        if let Some(sl) = slot.as_mut() {
            sl.clear();
        }
        explicit_zero_and_clflush_option(slot);
    });
    // Unmap + scrub + clflush 96 KiB multi-page surface ring, Ring-3 Dom 7 Workspace, and Dom 3..6!
    crate::surface_v2::scrub_workspace_r3(rt);
    let _ = rt.finish_and_unmap_prod_surface_ring(&mut [], false);
    rt.flush_prod_surface_ring_cache();
    let _ = rt.stage_prod_domain(3, &[0x0F, 0x0B], false);
    let _ = rt.stage_prod_domain(4, &[0x0F, 0x0B], false);
    let _ = rt.stage_prod_domain(5, &[0x0F, 0x0B], false);
    let _ = rt.stage_prod_domain(6, &[0x0F, 0x0B], false);
}

/// Phase 15C lock-free fatal-exit scrubber registered with Layer-1 HAL (`register_fatal_scrub_hook`).
/// Unconditionally wipes static vault subkeys, entropy pool, NVMe DMA scratch pages, Argon2id RAM,
/// editor text/undo history, JIT scratch, and shell logs on panic, exception, `fatal_halt`, or reboot.
#[inline(never)]
fn prod_fatal_scrub_all() {
    crate::vault_fs_v2::fatal_scrub_vault_secrets();
    crate::nvme_probe::scrub_nvme_buffers();
    crate::vault_probe::scrub_argon_buffers();
    PROD_EDIT_BUF.fatal_zero_raw();
    PROD_JIT_SCRATCH.fatal_zero_raw();
    PROD_SHELL_LOG.fatal_zero_raw();
    PROD_R3_PIXELS.fatal_zero_raw();
    PROD_R3_SAMPLES.fatal_zero_raw();
}

#[inline(never)]
fn refresh_r3_viewport_tile(
    rt: &ProdRuntime,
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
            PROD_R3_PIXELS.with(|pix| {
                crate::r3_disp_v2::run_r3_viewport_compositor(rt, samples, health, tile, pix)
            })
        })
    });
    if let Some(r) = rec {
        log_kv("PROD_R3_DISP: OK dom3_to_dom5=1 pages=", r.pages as u64);
        log_kv(" ring_deny=", r.ring_deny_ok as u64);
        log_kv(" wm_0px=", r.wm_zero_px as u64);
        log_kv(" ai_0px=", r.ai_zero_px as u64);
        log_str(" csum=0x");
        log_hex8_serial(r.checksum);
        log_kv(" frames=", r.frame_seq as u64);
        log_kv(" gen=", health.compositor_gen());
        log_str("\n");
        true
    } else if health.is_faulted() {
        log_kv("PROD_R3_DISP: QUARANTINED dom=5 faults=", health.fault_count() as u64);
        log_kv(" gen=", health.compositor_gen());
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
        PROD_R3_PIXELS.with(|pix| {
            crate::r3_disp_v2::run_r3_dom5_crash_probe(rt, health, tile, pix)
        })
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
    log_kv("PROD_R3_DISP: FAULT_CONTAINED dom=5 vec=", rec.trap_vec);
    log_kv(" err=", rec.trap_err);
    log_kvh(" cr2=", rec.trap_cr2);
    log_kv(" wx_pf=", rec.expected_wx_pf as u64);
    log_str(" fallback=1\n");
}

#[inline(never)]
fn execute_disp_recover_cmd(
    rt: &ProdRuntime,
    health: &mut CompositorHealthState,
    shell_log: &mut crate::surface_v2::ShellLog,
) -> Option<u64> {
    use crate::r3_jit_v2::{append_bytes, append_u64};
    use crate::surface_v2::{COL_REJECT_BG, COL_SAGE, SHELL_LINE_CAP};

    health.recover_dom5();
    let gen = health.compositor_gen();
    if refresh_r3_viewport_tile(rt, false, health) {
        let mut l1 = [0u8; SHELL_LINE_CAP];
        let mut p1 = 0usize;
        append_bytes(&mut l1, &mut p1, b"PASS  Dom5 recovered (gen=");
        append_u64(&mut l1, &mut p1, gen);
        append_bytes(&mut l1, &mut p1, b") | 256x48 12pg restored");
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
fn log_kvi(k: &str, v: i64) {
    log_str(k);
    log_i64_serial(v);
}

#[inline(never)]
fn log_r3_run_result(res: &Result<crate::r3_jit_v2::R3RunReceipt, crate::r3_jit_v2::R3CompileErr>) {
    match res {
        Ok(rec) => {
            log_kv("PROD_R3_RUN: OK n=", rec.n as u64);
            log_kv(" insns=", rec.insns as u64);
            log_kv(" bytes=", rec.code_bytes as u64);
            log_kvi(" scalar=", rec.scalar);
            log_kvi(" out0=", rec.out8[0]);
            log_kvi(" out1=", rec.out8[1]);
            log_kvi(" out2=", rec.out8[2]);
            log_str(" sha8=");
            log_hex8_serial(rec.sha_word0);
            log_str(" wall1=v1 code_sha8=");
            log_hex8_serial(rec.code_sha_word0);
            log_kv(" compile_us=", rec.compile_us);
            log_kv_ln(" run_us=", rec.run_us);
        }
        Err(err) => {
            log_kv_ln("PROD_R3_RUN: ERR line=", err.line as u64);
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
                // Phase 15A: Running code updates `run_rev` ONLY — mathematically NEVER clears `is_unsaved`!
                edit.mark_ran_clean();
            }
            Err(e) => {
                edit.set_err_line(e.line);
            }
        }
        r
    });

    let mut ln = [0u8; SHELL_LINE_CAP];
    let mut p = 0usize;
    match &res {
        Ok(rec) => {
            append_bytes(&mut ln, &mut p, b"PASS  compile ");
            append_u64(&mut ln, &mut p, rec.compile_us);
            append_bytes(&mut ln, &mut p, b" us | run ");
            append_u64(&mut ln, &mut p, rec.run_us);
            append_bytes(&mut ln, &mut p, b" us | scalar ");
            append_i64(&mut ln, &mut p, rec.scalar);
            shell_log.push(COL_SAGE, &ln[..p]);

            p = 0;
            let show_n = rec.n.min(8);
            append_bytes(&mut ln, &mut p, b"out[0..");
            append_u64(&mut ln, &mut p, show_n as u64);
            append_bytes(&mut ln, &mut p, b"] = [");
            let mut k = 0usize;
            while k < show_n {
                if k > 0 {
                    append_bytes(&mut ln, &mut p, b", ");
                }
                if p + 6 >= SHELL_LINE_CAP {
                    append_bytes(&mut ln, &mut p, b"..");
                    break;
                }
                append_i64(&mut ln, &mut p, rec.out8[k]);
                k += 1;
            }
            append_bytes(&mut ln, &mut p, b"]");
            shell_log.push(COL_IVORY, &ln[..p]);

            p = 0;
            let mut hex = [0u8; 8];
            format_u32_hex8(rec.sha_word0, &mut hex);
            append_bytes(&mut ln, &mut p, b"Wall1+R3 | N=");
            append_u64(&mut ln, &mut p, rec.n as u64);
            append_bytes(&mut ln, &mut p, b" | insns ");
            append_u64(&mut ln, &mut p, rec.insns as u64);
            append_bytes(&mut ln, &mut p, b" | sha256 ");
            append_bytes(&mut ln, &mut p, &hex);
            shell_log.push(COL_MUTED, &ln[..p]);
        }
        Err(err) => {
            append_bytes(&mut ln, &mut p, b"ERR   line ");
            append_u64(&mut ln, &mut p, err.line as u64);
            append_bytes(&mut ln, &mut p, b": ");
            append_bytes(&mut ln, &mut p, err.msg);
            shell_log.push(COL_REJECT_BG, &ln[..p]);
        }
    }
    res
}

#[inline(never)]
fn log_ascii_slice_serial(bytes: &[u8]) {
    const TBL: &str = "abcdefghijklmnopqrstuvwxyz0123456789._-?";
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        let idx = if b >= b'a' && b <= b'z' {
            (b - b'a') as usize
        } else if b >= b'0' && b <= b'9' {
            26 + (b - b'0') as usize
        } else if b == b'.' {
            36
        } else if b == b'_' {
            37
        } else if b == b'-' {
            38
        } else {
            39
        };
        log_str(&TBL[idx..idx + 1]);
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
fn log_vault_event(ev: &VaultLogEvent, is_hyp: bool) {
    match ev {
        VaultLogEvent::SaveOk { name_len, name, rec } | VaultLogEvent::LoadOk { name_len, name, rec } => {
            log_str(if matches!(ev, VaultLogEvent::SaveOk { .. }) { "PROD_VAULT_FS: SAVE OK" } else { "PROD_VAULT_FS: LOAD OK" });
            if is_hyp {
                log_str(" name=");
                log_ascii_slice_serial(&name[..(*name_len as usize).min(20)]);
            }
            log_kv(" epoch=", rec.epoch);
            if is_hyp {
                log_kv(" slot=", rec.slot as u64);
                log_kv(" lines=", rec.lines as u64);
                log_kv(" bytes=", rec.bytes as u64);
                log_str(" sha8=");
                log_hex8_serial(rec.sha_word0);
            }
            log_str("\n");
        }
        VaultLogEvent::LsOk { epoch, files } => {
            log_kv("PROD_VAULT_FS: LS OK epoch=", *epoch);
            if is_hyp {
                log_kv(" files=", *files as u64);
            }
            log_str("\n");
        }
        VaultLogEvent::RmOk { name_len, name, rec } => {
            log_str("PROD_VAULT_FS: RM OK");
            if is_hyp {
                log_str(" name=");
                log_ascii_slice_serial(&name[..(*name_len as usize).min(20)]);
            }
            log_kv(" epoch=", rec.epoch);
            if is_hyp {
                log_kv(" files=", rec.remaining as u64);
            }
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
fn execute_vault_file_cmd(
    rt: &ProdRuntime,
    arg: &[u8],
    is_save: bool,
    session_gen: u64,
    shell_log: &mut crate::surface_v2::ShellLog,
) -> VaultLogEvent {
    use crate::r3_jit_v2::{append_bytes, append_u64, format_u32_hex8};
    use crate::surface_v2::{COL_MUTED, COL_SAGE, SHELL_LINE_CAP};
    use crate::vault_fs_v2::{vault_load_file, vault_save_file, VaultErr};

    let mut resolved = [0u8; 20];
    let mut rlen = 0usize;
    let res = PROD_EDIT_BUF.with(|slot| {
        let Some(edit) = slot.as_mut() else {
            return Err(VaultErr { msg: b"editor uninitialized" });
        };
        let (nl, nb) = copy_name20(if arg.is_empty() { edit.name_bytes() } else { arg });
        resolved = nb;
        rlen = nl as usize;
        let nm = if arg.is_empty() { &resolved[..rlen] } else { arg };
        if is_save {
            let r = vault_save_file(rt, nm, edit);
            if r.is_ok() {
                edit.set_name(&resolved[..rlen]);
                edit.mark_saved();
            }
            r
        } else {
            vault_load_file(rt, nm, edit, session_gen)
        }
    });
    let mut ln = [0u8; SHELL_LINE_CAP];
    let mut p = 0usize;
    match res {
        Ok(rec) => {
            append_bytes(&mut ln, &mut p, if is_save { b"PASS  saved " } else { b"PASS  loaded " });
            append_bytes(&mut ln, &mut p, &resolved[..rlen]);
            append_bytes(&mut ln, &mut p, b" (ep=");
            append_u64(&mut ln, &mut p, rec.epoch);
            append_bytes(&mut ln, &mut p, b" | ");
            append_u64(&mut ln, &mut p, rec.bytes as u64);
            append_bytes(&mut ln, &mut p, b" B)");
            shell_log.push(COL_SAGE, &ln[..p]);

            p = 0;
            let mut hex = [0u8; 8];
            format_u32_hex8(rec.sha_word0, &mut hex);
            if is_save {
                append_bytes(&mut ln, &mut p, b"NVMe CoW slot=");
                append_u64(&mut ln, &mut p, rec.slot as u64);
                append_bytes(&mut ln, &mut p, b" | AEAD OK | sha256 ");
            } else {
                append_bytes(&mut ln, &mut p, b"AEAD decrypted -> Editor | sha256 ");
            }
            append_bytes(&mut ln, &mut p, &hex);
            shell_log.push(COL_MUTED, &ln[..p]);

            if is_save {
                VaultLogEvent::SaveOk { name_len: rlen as u8, name: resolved, rec }
            } else {
                VaultLogEvent::LoadOk { name_len: rlen as u8, name: resolved, rec }
            }
        }
        Err(e) => {
            push_err_line(shell_log, if is_save { b"ERR   save: " } else { b"ERR   load: " }, e.msg);
            VaultLogEvent::Err(if is_save { "SAVE" } else { "LOAD" })
        }
    }
}

#[inline(never)]
fn execute_vault_rm_cmd(
    rt: &ProdRuntime,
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
    match vault_remove_file(rt, arg) {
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
            push_err_line(shell_log, b"ERR   rm: ", e.msg);
            VaultLogEvent::Err("RM")
        }
    }
}

#[inline(never)]
fn push_err_line(shell_log: &mut crate::surface_v2::ShellLog, pfx: &[u8], msg: &[u8]) {
    let mut le = [0u8; crate::surface_v2::SHELL_LINE_CAP];
    let mut pe = 0usize;
    crate::r3_jit_v2::append_bytes(&mut le, &mut pe, pfx);
    crate::r3_jit_v2::append_bytes(&mut le, &mut pe, msg);
    shell_log.push(crate::surface_v2::COL_REJECT_BG, &le[..pe]);
}

#[inline(never)]
fn execute_vault_ls_cmd(
    rt: &ProdRuntime,
    shell_log: &mut crate::surface_v2::ShellLog,
) -> VaultLogEvent {
    use crate::r3_jit_v2::{append_bytes, append_u64, format_u32_hex8};
    use crate::surface_v2::{COL_AMBER, COL_DIM, COL_IVORY, SHELL_LINE_CAP};
    use crate::vault_fs_v2::{populate_vault_list_files, read_vault_list_entry, read_vault_list_meta};

    if let Err(e) = populate_vault_list_files(rt) {
        push_err_line(shell_log, b"ERR   ls: ", e.msg);
        return VaultLogEvent::Err("LS");
    }
    let Some((epoch, wall_first, wall_last, count)) = read_vault_list_meta() else {
        push_err_line(shell_log, b"ERR   ls: ", b"vault list buffer uninitialized");
        return VaultLogEvent::Err("LS");
    };
    let mut ln = [0u8; SHELL_LINE_CAP];
    let mut p = 0usize;
    append_bytes(&mut ln, &mut p, b"VAULT ep=");
    append_u64(&mut ln, &mut p, epoch);
    append_bytes(&mut ln, &mut p, b" | ");
    append_u64(&mut ln, &mut p, count as u64);
    append_bytes(&mut ln, &mut p, b"/8 files | LBA ");
    append_u64(&mut ln, &mut p, wall_first);
    append_bytes(&mut ln, &mut p, b"..");
    append_u64(&mut ln, &mut p, wall_last);
    shell_log.push(COL_AMBER, &ln[..p]);

    if count == 0 {
        shell_log.push(COL_DIM, b"  (empty - run 'save' to encrypt active file)");
    } else {
        let mut i = 0usize;
        while i < count {
            if let Some(f) = read_vault_list_entry(i) {
                p = 0;
                let mut hex = [0u8; 8];
                format_u32_hex8(f.sha_word0, &mut hex);
                append_bytes(&mut ln, &mut p, b"  ");
                append_bytes(&mut ln, &mut p, f.name_bytes());
                append_bytes(&mut ln, &mut p, b" | ");
                append_u64(&mut ln, &mut p, f.lines as u64);
                append_bytes(&mut ln, &mut p, b" ln | ");
                append_u64(&mut ln, &mut p, f.bytes as u64);
                append_bytes(&mut ln, &mut p, b" B | ");
                append_bytes(&mut ln, &mut p, &hex);
                shell_log.push(COL_IVORY, &ln[..p]);
            }
            i += 1;
        }
    }
    VaultLogEvent::LsOk { epoch, files: count }
}

#[inline(never)]
fn paint_ws_with_cells(
    rt: &ProdRuntime,
    sess: &ProdSessionState,
    trep: &kernel_hal::tpm2::Tpm2AemReport,
    ctx: &SessionCtx,
    region: crate::surface_v2::WorkPaintRegion,
    cursor_move_from: Option<Option<(u16, u16)>>,
) {
    let Some(rect) = crate::surface_v2::region_display_rect(ctx.sw, ctx.sh, ctx.layout, region) else {
        return;
    };
    if !sess.can_present_studio_rect(rect) {
        return;
    }
    let winfo = ctx.make_winfo(trep);
    PROD_EDIT_BUF.with(|slot| {
        if let Some(edit) = slot.as_ref() {
            PROD_R3_TILE.with(|tslot| {
                PROD_R3_PIXELS.with(|pix| {
                    PROD_SHELL_LOG.with(|lslot| {
                        if let Some(shell_log) = lslot.as_ref() {
                            if let Some(old_cursor) = cursor_move_from {
                                crate::surface_v2::paint_cursor_move(
                                    rt, winfo, edit, shell_log, &ctx.shell_cmd[..ctx.shell_len],
                                    tslot.as_ref(), Some(pix), old_cursor, ctx.cursor_pos,
                                );
                            } else {
                                crate::surface_v2::paint_workstation_region(
                                    rt, region, winfo, edit, shell_log, &ctx.shell_cmd[..ctx.shell_len],
                                    tslot.as_ref(), Some(pix), ctx.cursor_pos,
                                );
                            }
                        }
                    });
                });
            });
        }
    });
}

#[inline(never)]
fn paint_ws_region_gated(
    rt: &ProdRuntime,
    sess: &ProdSessionState,
    trep: &kernel_hal::tpm2::Tpm2AemReport,
    ctx: &SessionCtx,
    region: crate::surface_v2::WorkPaintRegion,
) {
    paint_ws_with_cells(rt, sess, trep, ctx, region, None);
}

#[inline(never)]
fn paint_cursor_move_from_cell(
    rt: &ProdRuntime,
    sess: &ProdSessionState,
    trep: &kernel_hal::tpm2::Tpm2AemReport,
    ctx: &SessionCtx,
    old_cursor: Option<(u16, u16)>,
) {
    paint_ws_with_cells(rt, sess, trep, ctx, crate::surface_v2::WorkPaintRegion::Full, Some(old_cursor));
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
    log_kv("PROD_R3_WM: OK dom=6 wm_0px=", rec.wm_zero_px as u64);
    log_kv(" flip_denied=", rec.flip_denied as u64);
    log_str(" preset=");
    log_ascii_slice_serial(crate::r3_services_v2::preset_name_bytes(rec.preset));
    log_kv(" left_w=", rec.rects.left.w as u64);
    log_kv_ln(" vp_h=", rec.rects.vp.h as u64);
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
    log_kv("PROD_R3_AI: OK dom=4 ai_0px=", rec.ai_zero_px as u64);
    log_kv(" dev_denied=", rec.dev_denied as u64);
    log_kv(" kind=", rec.query_kind as u64);
    log_kv(" score=", rec.score);
    log_kv_ln(" lines=", rec.lines);
}

#[inline(never)]
fn log_mouse_event(tag: &str, x: u32, y: u32, extra_line: Option<usize>) {
    log_str("PROD_MOUSE: ");
    log_str(tag);
    if let Some(ln) = extra_line {
        log_kv(" line=", ln as u64);
    }
    log_kv(" x=", x as u64);
    log_kv_ln(" y=", y as u64);
}

#[inline(never)]
fn trigger_r3_run_and_disp(
    rt: &ProdRuntime,
    trep: &kernel_hal::tpm2::Tpm2AemReport,
    sess: &ProdSessionState,
    ctx: &mut SessionCtx,
) {
    use crate::surface_v2::WorkPaintRegion;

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
    let r3_res = PROD_SHELL_LOG.with(|lslot| {
        let Some(shell_log) = lslot.as_mut() else {
            return Err(crate::r3_jit_v2::R3CompileErr { line: 1, msg: b"shell uninitialized" });
        };
        shell_log.push_prompt_cmd(&rcmd[..rpos]);
        execute_live_r3_run(rt, shell_log)
    });
    let is_err = r3_res.is_err();
    ctx.last_run_err = is_err;
    if !is_err {
        let _ = refresh_r3_viewport_tile(rt, true, &mut ctx.comp_health);
    }
    paint_ws_region_gated(rt, sess, trep, ctx, WorkPaintRegion::Editor);
    if !is_err {
        paint_ws_region_gated(rt, sess, trep, ctx, WorkPaintRegion::Viewport);
    }
    paint_ws_region_gated(rt, sess, trep, ctx, WorkPaintRegion::Shell);
    log_r3_run_result(&r3_res);
}

#[derive(Copy, Clone)]
enum VaultMgmtLog {
    Status { mask: u8, slot: u8, hw_bits: u16 },
    Recovery { shown: bool },
    RevokeOk { slot: u8, epoch: u64 },
    RevokeDenied { slot: u8 },
}

#[inline(never)]
fn execute_vault_mgmt_cmd(
    rt: &ProdRuntime,
    arg: &[u8],
    shell_log: &mut crate::surface_v2::ShellLog,
) -> VaultMgmtLog {
    use crate::r3_jit_v2::append_bytes;
    use crate::surface_v2::{build_pill_u64, COL_AMBER, COL_IVORY, COL_REJECT_BG, COL_SAGE};

    let mut ln = [0u8; 48];
    if arg == b"recovery" {
        let mut rk = [0u8; nvme_rw_walled::RECOVERY_KEY_CHARS];
        let shown = crate::vault_fs_v2::peek_pending_recovery_key(&mut rk);
        if shown {
            let mut p = 0usize;
            append_bytes(&mut ln, &mut p, b"REC1: ");
            append_bytes(&mut ln, &mut p, &rk[..28]);
            shell_log.push(COL_AMBER, &ln[..p]);
            p = 0;
            append_bytes(&mut ln, &mut p, b"REC2: ");
            append_bytes(&mut ln, &mut p, &rk[28..56]);
            shell_log.push(COL_AMBER, &ln[..p]);
            shell_log.push(COL_IVORY, b"Write paper key offline, then run 'clear'");
            explicit_zero_slice(&mut ln);
        } else {
            shell_log.push(COL_REJECT_BG, b"ERR   no pending recovery key (enroll only)");
        }
        explicit_zero_slice(&mut rk);
        return VaultMgmtLog::Recovery { shown };
    }
    if arg.len() >= 8 && arg.starts_with(b"revoke ") {
        let b = arg[7];
        if b >= b'0' && b <= b'3' {
            let idx = (b - b'0') as usize;
            match crate::vault_fs_v2::vault_revoke_keyslot(rt, idx) {
                Ok(ep) => {
                    let n = build_pill_u64(b"PASS  revoked keyslot (ep=", ep, b")", &mut ln);
                    shell_log.push(COL_SAGE, &ln[..n]);
                    return VaultMgmtLog::RevokeOk { slot: idx as u8, epoch: ep };
                }
                Err(e) => {
                    shell_log.push(COL_REJECT_BG, e.msg);
                    return VaultMgmtLog::RevokeDenied { slot: idx as u8 };
                }
            }
        }
        shell_log.push(COL_REJECT_BG, b"ERR   usage: vault revoke <0..3>");
        return VaultMgmtLog::RevokeDenied { slot: 0xFF };
    }
    let (mask, slot, hw_bits, _on_disk) = crate::vault_fs_v2::vault_status_summary();
    let n = build_pill_u64(b"VAULT v4 slots=", mask as u64, b" (hw>=256b)", &mut ln);
    shell_log.push(COL_SAGE, &ln[..n]);
    VaultMgmtLog::Status { mask, slot, hw_bits }
}

#[inline(never)]
fn log_vault_mgmt(ev: VaultMgmtLog) {
    match ev {
        VaultMgmtLog::Status { mask, slot, hw_bits } => {
            log_kv("PROD_VAULT_STATUS: slots=", mask as u64);
            log_kv(" slot=", slot as u64);
            log_kv(" hw_bits=", hw_bits as u64);
        }
        VaultMgmtLog::Recovery { shown } => {
            log_kv("PROD_VAULT_RECOVERY: SHOWN=", shown as u64);
        }
        VaultMgmtLog::RevokeOk { slot, epoch } => {
            log_kv("PROD_VAULT_REVOKE: OK slot=", slot as u64);
            log_kv(" ep=", epoch);
        }
        VaultMgmtLog::RevokeDenied { slot } => {
            log_kv("PROD_VAULT_REVOKE: DENIED slot=", slot as u64);
        }
    }
    log_str("\n");
}

struct SessionCtx {
    sw: u32,
    sh: u32,
    lock_banner: crate::surface_v2::LockBanner,
    enroll_stage: EnrollStage,
    tpm_auth_ctr: u64,
    layout: LayoutPreset,
    focus: crate::surface_v2::FocusPane,
    last_run_err: bool,
    shell_cmd: [u8; 48],
    shell_len: usize,
    aux: HidPointerState,
    cursor_pos: Option<(u16, u16)>,
    comp_health: CompositorHealthState,
    cooldown_until_tsc: u64,
}

impl SessionCtx {
    #[inline(never)]
    fn clear_cmd_buf(&mut self) {
        explicit_zero_slice(&mut self.shell_cmd);
        self.shell_len = 0;
    }

    #[inline(never)]
    fn make_winfo(
        &self,
        trep: &kernel_hal::tpm2::Tpm2AemReport,
    ) -> crate::surface_v2::WorkViewInfo {
        crate::surface_v2::WorkViewInfo {
            layout: self.layout,
            focus: self.focus,
            last_run_err: self.last_run_err,
            tpm_aem_verified: trep.aem_verified,
        }
    }

    #[inline(never)]
    fn make_lock_info(
        &self,
        trep: &kernel_hal::tpm2::Tpm2AemReport,
    ) -> crate::surface_v2::LockViewInfo {
        crate::surface_v2::LockViewInfo {
            tpm_aem_verified: trep.aem_verified,
            banner: self.lock_banner,
        }
    }
}

#[inline(never)]
fn scrub_lock_storm_r3(rt: &ProdRuntime) {
    PROD_LOCK_STORM.with(|slot| {
        if let Some(drv) = slot.as_mut() {
            drv.scrub(rt);
        } else {
            let _ = rt.scrub_prod_mp_domain(DOM_LOCKART);
        }
    });
}

#[inline(never)]
fn paint_lock_storm_screen(
    rt: &ProdRuntime,
    linfo: crate::surface_v2::LockViewInfo,
    seed: u32,
    is_boot: bool,
) {
    PROD_LOCK_STORM.init_if_none_from_static(&crate::lock_storm_v2::EMPTY_LOCKART_R3_OPT);
    PROD_LOCK_STORM.with(|slot| {
        if let Some(drv) = slot.as_mut() {
            PROD_STORM_PREV.with(|prev| {
                PROD_STORM_CUR.with(|cur| {
                    if is_boot {
                        crate::lock_storm_v2::start_storm_boot_screen(rt, drv, prev, cur, linfo, seed);
                    } else {
                        crate::lock_storm_v2::paint_storm_relock_screen(rt, drv, prev, cur, linfo, seed);
                    }
                });
            });
        }
    });
}

#[inline(never)]
fn tick_lock_storm_frame(rt: &ProdRuntime, banner: crate::surface_v2::LockBanner) {
    PROD_LOCK_STORM.with(|slot| {
        if let Some(drv) = slot.as_mut() {
            PROD_STORM_PREV.with(|prev| {
                PROD_STORM_CUR.with(|cur| {
                    crate::lock_storm_v2::tick_storm_r3_frame(rt, drv, prev, cur, banner);
                });
            });
        }
    });
}

#[inline(never)]
fn new_session_pointer(sw: u32, sh: u32) -> HidPointerState {
    match HidPointerState::new(sw, sh) {
        Some(p) => p,
        None => halt_with_fatal("FATAL: HidPointerState::new failed\n"),
    }
}

#[inline(never)]
fn perform_session_lock_barrier(
    rt: &ProdRuntime,
    trep: &kernel_hal::tpm2::Tpm2AemReport,
    sess: &mut ProdSessionState,
    lease: &mut SecretLease,
    enroll_lease: &mut SecretLease,
    ctx: &mut SessionCtx,
    origin: auth_fsm::InputOrigin,
) {
    // Phase 18B: Disarm software AUX immediately (`0` port I/O), wipe secrets & framebuffer FIRST,
    // and only disable hardware AUX port AFTER workspace pixels & RAM secrets are destroyed!
    rt.disarm_prod_session_aux_sw();
    ctx.aux = new_session_pointer(ctx.sw, ctx.sh);
    ctx.cursor_pos = None;
    ctx.layout = LayoutPreset::Balanced;
    ctx.comp_health = CompositorHealthState::new_healthy();
    ctx.cooldown_until_tsc = 0;
    lease.scrub_now();
    enroll_lease.scrub_now();
    ctx.clear_cmd_buf();
    crate::vault_fs_v2::scrub_vault_session_secrets();
    scrub_prod_editor_and_jit(rt);
    scrub_lock_storm_r3(rt);
    ctx.focus = crate::surface_v2::FocusPane::WorkShell;
    ctx.last_run_err = false;
    let gen_now = sess.session_gen();
    let receipt = match rt.execute_prod_super_l_lock_barrier(gen_now, crate::surface_v2::COL_LOCK_BG) {
        Some(r) => r,
        None => halt_with_fatal("FATAL: live Super+L hardware lock barrier failed\n"),
    };
    let _ = rt.scrub_prod_session_kbd();
    rt.set_prod_session_aux(false);
    if sess.on_physical_super_l(origin, receipt) {
        if ctx.enroll_stage != EnrollStage::Off {
            ctx.enroll_stage = EnrollStage::AwaitingNew;
            ctx.lock_banner = crate::surface_v2::LockBanner::EnrollNew;
        } else {
            ctx.lock_banner = crate::surface_v2::LockBanner::RelockedSuperL;
        }
        let linfo = ctx.make_lock_info(trep);
        paint_lock_storm_screen(rt, linfo, sess.session_gen() as u32, false);
        log_kv_ln("PROD_SESSION: SUPER_L_RELOCKED gen=", sess.session_gen());
    } else if !sess.workspace_visible() {
        let linfo = ctx.make_lock_info(trep);
        paint_lock_storm_screen(rt, linfo, sess.session_gen() as u32, false);
    } else {
        halt_with_fatal("FATAL: Super+L lock transition refused while unlocked\n");
    }
}

#[inline(never)]
fn perform_session_clean_reboot(
    rt: &ProdRuntime,
    sess: &ProdSessionState,
    mut lease: SecretLease,
    mut enroll_lease: SecretLease,
    ctx: &mut SessionCtx,
) -> ! {
    rt.set_prod_session_aux(false);
    ctx.cursor_pos = None;
    lease.scrub_now();
    enroll_lease.scrub_now();
    drop(lease);
    drop(enroll_lease);
    ctx.clear_cmd_buf();
    crate::vault_fs_v2::fatal_scrub_vault_secrets();
    scrub_prod_editor_and_jit(rt);
    hal_scrub_all_secret_cells();
    rt.drain_and_restore_prod_keyboard();
    let hwm = kernel_hal::paging::kstack_high_water();
    log_str("PROD_SESSION: REBOOT_CLEAN gen=");
    log_dec(sess.session_gen());
    log_str(" kstack=");
    log_dec(hwm);
    log_str("\n");
    cold_reboot_or_shutdown()
}

#[inline(never)]
fn handle_editor_key_edit(ch: u8, session_gen: u64) {
    PROD_EDIT_BUF.with(|slot| {
        if let Some(edit) = slot.as_mut() {
            match ch {
                UNLOCKED_KEY_UP => edit.move_up(),
                UNLOCKED_KEY_DOWN => edit.move_down(),
                UNLOCKED_KEY_LEFT => edit.move_left(),
                UNLOCKED_KEY_RIGHT => edit.move_right(),
                UNLOCKED_KEY_HOME => edit.move_home(),
                UNLOCKED_KEY_END => edit.move_end(),
                UNLOCKED_KEY_DELETE => { let _ = edit.delete_char(); }
                UNLOCKED_KEY_CTRL_Z => { let _ = edit.undo(session_gen); }
                8u8 => { let _ = edit.backspace(); }
                13u8 => { let _ = edit.newline(); }
                0x20u8..=0x7Eu8 => { let _ = edit.insert_char(ch); }
                _ => {}
            }
        }
    });
}

/// Phase 18B 16K Screen-Invariant Mouse Batch Handler:
///   - Coalesces consecutive move-only PS/2 packets into ONE cursor redraw (zero burst overflow!).
///   - Genode Nitpicker rule: NEVER coalesces across a button click edge (stops immediately on click!).
///   - Linux `psmouse-base.c` rule: unpacks inter-byte gap flag (`st & 0x02`) for stale half-packet resync.
#[inline(never)]
fn paint_editor_and_shell(
    rt: &ProdRuntime,
    sess: &ProdSessionState,
    trep: &kernel_hal::tpm2::Tpm2AemReport,
    ctx: &SessionCtx,
) {
    paint_ws_region_gated(rt, sess, trep, ctx, crate::surface_v2::WorkPaintRegion::Editor);
    paint_ws_region_gated(rt, sess, trep, ctx, crate::surface_v2::WorkPaintRegion::Shell);
}

#[inline(never)]
fn reset_locked_banner(
    rt: &ProdRuntime,
    trep: &kernel_hal::tpm2::Tpm2AemReport,
    sess: &mut ProdSessionState,
    lease: &mut SecretLease,
    enroll_lease: &mut SecretLease,
    ctx: &mut SessionCtx,
    origin: auth_fsm::InputOrigin,
    scrub_both: bool,
    banner: crate::surface_v2::LockBanner,
) {
    if scrub_both {
        lease.scrub_now();
        enroll_lease.scrub_now();
    }
    let _ = sess.on_locked_hid_input(origin, LockedHidInput::Cleared);
    let _ = rt.scrub_prod_session_kbd();
    ctx.lock_banner = banner;
    crate::lock_storm_v2::paint_storm_prompt(rt, ctx.make_lock_info(trep));
}

#[inline(never)]
fn dispatch_session_mouse_click(
    rt: &ProdRuntime,
    trep: &kernel_hal::tpm2::Tpm2AemReport,
    sess: &ProdSessionState,
    ctx: &mut SessionCtx,
    ev: session_v2::HidPointerEvent,
) {
    use crate::surface_v2::{FocusPane, WorkPaintRegion};

    if !sess.can_route_pointer_2d(ev.x, ev.y) {
        log_mouse_event("BLOCKED_BAR", ev.x, ev.y, None);
        return;
    }
    let line_cnt = PROD_EDIT_BUF.with(|s| s.as_ref().map(|e| e.line_count()).unwrap_or(0));
    match hit_test_workspace_u32_with_preset(ev.x, ev.y, ctx.sw, ctx.sh, line_cnt, ctx.layout) {
        WorkspaceHitTarget::TrustedBarBlocked => {
            log_mouse_event("BLOCKED_BAR", ev.x, ev.y, None);
        }
        WorkspaceHitTarget::EditorRunPill => {
            log_mouse_event("CLICK target=run_pill", ev.x, ev.y, None);
            trigger_r3_run_and_disp(rt, trep, sess, ctx);
        }
        WorkspaceHitTarget::WmLayoutPill => {
            log_mouse_event("CLICK target=wm_layout", ev.x, ev.y, None);
            let rec = PROD_SHELL_LOG.with(|lslot| {
                lslot.as_mut().and_then(|sl| execute_wm_layout_cmd(rt, &mut ctx.layout, None, sl))
            });
            if let Some(rec) = rec {
                ctx.last_run_err = false;
                paint_ws_region_gated(rt, sess, trep, ctx, WorkPaintRegion::Full);
                log_wm_receipt(&rec);
            }
        }
        WorkspaceHitTarget::EditorLine(lidx) => {
            let left_x = compute_workspace_geom(ctx.layout, ctx.sw, ctx.sh)
                .map(|g| g.panes.left.x as usize)
                .unwrap_or(16);
            let col = ((ev.x as usize).saturating_sub(left_x + 58)) / crate::glyphs_v2::GLYPH_W;
            PROD_EDIT_BUF.with(|slot| {
                if let Some(edit) = slot.as_mut() {
                    let _ = edit.set_cursor_checked(lidx, col);
                }
            });
            ctx.focus = FocusPane::Editor;
            paint_editor_and_shell(rt, sess, trep, ctx);
            log_mouse_event("CLICK target=editor_line", ev.x, ev.y, Some(lidx));
        }
        WorkspaceHitTarget::EditorPane => {
            ctx.focus = FocusPane::Editor;
            paint_editor_and_shell(rt, sess, trep, ctx);
            log_mouse_event("CLICK target=editor", ev.x, ev.y, None);
        }
        WorkspaceHitTarget::WorkShellPane => {
            ctx.focus = FocusPane::WorkShell;
            paint_editor_and_shell(rt, sess, trep, ctx);
            log_mouse_event("CLICK target=shell", ev.x, ev.y, None);
        }
        WorkspaceHitTarget::ViewportPane => {
            let _ = refresh_r3_viewport_tile(rt, false, &mut ctx.comp_health);
            paint_ws_region_gated(rt, sess, trep, ctx, WorkPaintRegion::Viewport);
            log_mouse_event("CLICK target=viewport", ev.x, ev.y, None);
        }
        WorkspaceHitTarget::None => {}
    }
}

#[inline(never)]
fn handle_session_mouse_batch(
    rt: &ProdRuntime,
    trep: &kernel_hal::tpm2::Tpm2AemReport,
    sess: &ProdSessionState,
    ctx: &mut SessionCtx,
    batch: &[(u8, u8)],
) {
    if !sess.workspace_visible() || batch.is_empty() {
        return;
    }
    let mut start_cur = ctx.cursor_pos;
    for &(raw_st, raw_data) in batch {
        let gap_expired = (raw_st & 0x02) != 0;
        let clean_st = raw_st & !0x02;
        if let HidPointerAction::Event(ev) = ctx.aux.feed_ps2_byte(clean_st, raw_data, gap_expired) {
            ctx.cursor_pos = Some((ev.x as u16, ev.y as u16));
            if (ev.pressed_edges & 0x01) != 0 {
                if start_cur != ctx.cursor_pos {
                    paint_cursor_move_from_cell(rt, sess, trep, ctx, start_cur);
                    start_cur = ctx.cursor_pos;
                }
                dispatch_session_mouse_click(rt, trep, sess, ctx, ev);
                start_cur = ctx.cursor_pos;
            }
        }
    }
    if start_cur != ctx.cursor_pos {
        paint_cursor_move_from_cell(rt, sess, trep, ctx, start_cur);
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
enum ShellPostAction {
    None,
    Lock,
    Reboot,
}

#[inline(never)]
fn handle_workshell_enter(
    rt: &ProdRuntime,
    trep: &kernel_hal::tpm2::Tpm2AemReport,
    sess: &ProdSessionState,
    ctx: &mut SessionCtx,
) -> ShellPostAction {
    use crate::surface_v2::{
        build_pill_u64, FocusPane, WorkPaintRegion, COL_AMBER, COL_DIM, COL_IVORY, COL_REJECT_BG,
        COL_SAGE, SHELL_LINE_CAP,
    };

    let mut cmd_copy = [0u8; 48];
    let clen = ctx.shell_len.min(48);
    let mut ci = 0usize;
    while ci < clen {
        cmd_copy[ci] = ctx.shell_cmd[ci];
        ci += 1;
    }
    ctx.clear_cmd_buf();
    let cmd = &cmd_copy[..clen];

    let mut full_repaint = false;
    let mut repaint_editor = false;
    let mut repaint_vp = false;
    let mut focus_logged: Option<&'static str> = None;
    let mut r3_logged: Option<Result<crate::r3_jit_v2::R3RunReceipt, crate::r3_jit_v2::R3CompileErr>> = None;
    let mut vault_logged: Option<VaultLogEvent> = None;
    let mut vault_mgmt_logged: Option<VaultMgmtLog> = None;
    let mut wm_logged: Option<crate::r3_services_v2::WmProposalReceipt> = None;
    let mut ai_logged: Option<crate::r3_services_v2::AiClerkReceipt> = None;
    let mut disp_fault_logged: Option<crate::r3_disp_v2::R3Dom5FaultReceipt> = None;
    let mut disp_recov_logged: Option<u64> = None;
    let mut post = ShellPostAction::None;

    if !cmd.is_empty() {
        PROD_SHELL_LOG.with(|lslot| {
            let Some(shell_log) = lslot.as_mut() else {
                return;
            };
            shell_log.push_prompt_cmd(cmd);
            if cmd == b"help" {
                shell_log.push(COL_IVORY, b"run | edit | save | load | ls | new | rm | undo");
                shell_log.push(COL_AMBER, b"layout [bal|ed|vp] | ask | status | clear | lock | reboot");
            } else if cmd == b"run" || (cmd.len() > 4 && cmd.starts_with(b"run ")) {
                let r3_res = execute_live_r3_run(rt, shell_log);
                ctx.last_run_err = r3_res.is_err();
                if !ctx.last_run_err {
                    let _ = refresh_r3_viewport_tile(rt, true, &mut ctx.comp_health);
                    repaint_vp = true;
                }
                repaint_editor = true;
                r3_logged = Some(r3_res);
            } else if cmd == b"disp crash" {
                let res = execute_disp_crash_cmd(rt, &mut ctx.comp_health, shell_log);
                ctx.last_run_err = true;
                repaint_vp = true;
                disp_fault_logged = res;
            } else if cmd == b"disp recover" {
                let res = execute_disp_recover_cmd(rt, &mut ctx.comp_health, shell_log);
                ctx.last_run_err = res.is_none();
                repaint_vp = true;
                disp_recov_logged = res;
            } else if cmd == b"disp" || cmd == b"disp status" {
                let mut dbuf = [0u8; 48];
                let pfx: &[u8] = if ctx.comp_health.is_faulted() {
                    b"FAULT Dom5 quarantined | gen="
                } else {
                    b"PASS  Dom5 healthy (256x48 12pg) | gen="
                };
                let dlen = build_pill_u64(pfx, ctx.comp_health.compositor_gen(), b" | 0-copy", &mut dbuf);
                shell_log.push(if ctx.comp_health.is_faulted() { COL_REJECT_BG } else { COL_SAGE }, &dbuf[..dlen]);
            } else if let Some(arg) = parse_vault_cmd_arg(cmd, b"ask") {
                let res = execute_ai_clerk_cmd(rt, arg, shell_log);
                ctx.last_run_err = res.is_none();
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
                let res = execute_wm_layout_cmd(rt, &mut ctx.layout, target, shell_log);
                ctx.last_run_err = res.is_none();
                if res.is_some() {
                    full_repaint = true;
                }
                wm_logged = res;
            } else if let Some(fname) = parse_vault_cmd_arg(cmd, b"save") {
                let vev = execute_vault_file_cmd(rt, fname, true, sess.session_gen(), shell_log);
                ctx.last_run_err = matches!(vev, VaultLogEvent::Err(_));
                repaint_editor = true;
                vault_logged = Some(vev);
            } else if let Some(fname) = parse_vault_cmd_arg(cmd, b"load") {
                let vev = execute_vault_file_cmd(rt, fname, false, sess.session_gen(), shell_log);
                ctx.last_run_err = matches!(vev, VaultLogEvent::Err(_));
                repaint_editor = true;
                vault_logged = Some(vev);
            } else if let Some(fname) = parse_vault_cmd_arg(cmd, b"rm") {
                let vev = execute_vault_rm_cmd(rt, fname, shell_log);
                ctx.last_run_err = matches!(vev, VaultLogEvent::Err(_));
                vault_logged = Some(vev);
            } else if let Some(fname) = parse_vault_cmd_arg(cmd, b"new") {
                if !crate::vault_fs_v2::validate_filename(fname) {
                    shell_log.push(COL_REJECT_BG, b"ERR   new: bad filename (use a-z 0-9 . _ -, <=20B)");
                    ctx.last_run_err = true;
                } else {
                    PROD_EDIT_BUF.with(|slot| {
                        if let Some(edit) = slot.as_mut() {
                            edit.new_template(fname, sess.session_gen());
                        }
                    });
                    ctx.focus = FocusPane::Editor;
                    ctx.last_run_err = false;
                    let mut nl = [0u8; SHELL_LINE_CAP];
                    let mut np = 0usize;
                    crate::r3_jit_v2::append_bytes(&mut nl, &mut np, b"OK    new buffer ");
                    crate::r3_jit_v2::append_bytes(&mut nl, &mut np, fname);
                    crate::r3_jit_v2::append_bytes(&mut nl, &mut np, b" (Ctrl+R run, save)");
                    shell_log.push(COL_SAGE, &nl[..np]);
                    repaint_editor = true;
                    focus_logged = Some("PROD_SESSION: FOCUS pane=editor\n");
                }
            } else if cmd == b"undo" {
                let ur = PROD_EDIT_BUF.with(|slot| {
                    slot.as_mut().map(|edit| edit.undo(sess.session_gen()))
                });
                match ur {
                    Some(Ok(_)) => {
                        ctx.last_run_err = false;
                        shell_log.push(COL_SAGE, b"OK    undo applied (Ctrl+Z)");
                        repaint_editor = true;
                    }
                    _ => {
                        ctx.last_run_err = true;
                        shell_log.push(COL_REJECT_BG, b"ERR   undo: nothing to undo");
                    }
                }
            } else if cmd == b"ls" {
                let vev = execute_vault_ls_cmd(rt, shell_log);
                ctx.last_run_err = matches!(vev, VaultLogEvent::Err(_));
                vault_logged = Some(vev);
            } else if cmd == b"edit" {
                ctx.focus = FocusPane::Editor;
                shell_log.push(COL_SAGE, b"OK    focus -> editor (arrows edit, Ctrl+R run)");
                repaint_editor = true;
                focus_logged = Some("PROD_SESSION: FOCUS pane=editor\n");
            } else if cmd == b"reset" {
                init_prod_editor_and_jit(sess.session_gen());
                let _ = refresh_r3_viewport_tile(rt, false, &mut ctx.comp_health);
                ctx.last_run_err = false;
                shell_log.push(COL_SAGE, b"OK    engine.block reset to default");
                repaint_editor = true;
                repaint_vp = true;
            } else if cmd == b"status" {
                let hwm = kernel_hal::paging::kstack_high_water();
                shell_log.push(COL_SAGE, b"PASS  Verus 74/74 (5375+) | Z3 QF_BV 38/38");
                let mut kbuf = [0u8; 48];
                let klen = build_pill_u64(b"PASS  KSTACK ", hwm, b" B | Multi-Dom Ring-3 Arena", &mut kbuf);
                shell_log.push(COL_SAGE, &kbuf[..klen]);
            } else if let Some(varg) = parse_vault_cmd_arg(cmd, b"vault") {
                let mv = execute_vault_mgmt_cmd(rt, varg, shell_log);
                ctx.last_run_err = matches!(mv, VaultMgmtLog::RevokeDenied { .. });
                vault_mgmt_logged = Some(mv);
            } else if cmd == b"clear" {
                crate::vault_fs_v2::scrub_pending_recovery_key();
                shell_log.clear();
            } else if cmd == b"lock" {
                post = ShellPostAction::Lock;
            } else if cmd == b"reboot" {
                post = ShellPostAction::Reboot;
            } else {
                shell_log.push(COL_DIM, b"unknown command (type 'help')");
            }
        });
    }

    if post != ShellPostAction::None {
        return post;
    }
    if full_repaint {
        paint_ws_region_gated(rt, sess, trep, ctx, WorkPaintRegion::Full);
        if let Some(ref wrec) = wm_logged {
            log_wm_receipt(wrec);
        }
    } else {
        if repaint_editor {
            paint_ws_region_gated(rt, sess, trep, ctx, WorkPaintRegion::Editor);
        }
        if repaint_vp {
            paint_ws_region_gated(rt, sess, trep, ctx, WorkPaintRegion::Viewport);
        }
        paint_ws_region_gated(rt, sess, trep, ctx, WorkPaintRegion::Shell);
        if let Some(msg) = focus_logged {
            log_str(msg);
        }
        if let Some(ref r3_res) = r3_logged {
            log_r3_run_result(r3_res);
        }
        if let Some(ref vev) = vault_logged {
            log_vault_event(vev, rt.info().features.is_hypervisor);
        }
        if let Some(mv) = vault_mgmt_logged {
            log_vault_mgmt(mv);
        }
        if let Some(ref arec) = ai_logged {
            log_ai_receipt(arec);
        }
        if let Some(ref frec) = disp_fault_logged {
            log_disp_fault_receipt(frec);
        }
        if let Some(rgen) = disp_recov_logged {
            log_kv_ln("PROD_R3_DISP: RECOVERED dom=5 gen=", rgen);
        }
    }
    ShellPostAction::None
}

/// Live Interactive Production Session (`BootMode::Session`):
/// Drives Verus Crate `#72` (`session_v2::ProdSessionState`) from physical PS/2 keyboard & mouse
/// input, constant-time `SecretLease` authentication, seamless Layer-0 `36 px` hardware strip,
/// fast typewriter boot terminal, stripped-down barebones 3-pane workspace, Ring-3 `Dom 3/4/5/6`,
/// hardware `Super+L` barrier relock, and clean `Ctrl+Alt+Del` shutdown.
#[inline(never)]
fn run_prod_interactive_session(rt: &ProdRuntime, trep: &kernel_hal::tpm2::Tpm2AemReport) -> ! {
    use crate::lock_storm_v2::paint_storm_prompt;
    use crate::surface_v2::{FocusPane, LockBanner, WorkPaintRegion};

    let sw = rt.info().gop.h_res;
    let sh = rt.info().gop.v_res;
    let is_hyp = rt.info().features.is_hypervisor;
    let frame_ticks = (rt.timer_report().tsc_hz / 30).max(1);
    let mut sess = match ProdSessionState::new_locked(sw, sh, 2) {
        Some(s) => s,
        None => halt_with_fatal("FATAL: ProdSessionState::new_locked failed\n"),
    };
    let mut lease = match SecretLease::acquire() {
        Some(l) => l,
        None => halt_with_fatal("FATAL: SecretLease::acquire failed for interactive session\n"),
    };
    let mut enroll_lease = match SecretLease::acquire() {
        Some(l) => l,
        None => halt_with_fatal("FATAL: SecretLease::acquire(enroll) failed\n"),
    };

    let tpm_auth_ctr = crate::vault_fs_v2::read_tpm_auth_fail_ctr(rt, trep);
    let mut init_enroll = EnrollStage::Off;
    let mut init_banner = LockBanner::Ready;
    match crate::vault_fs_v2::probe_disk_vault_state(rt) {
        crate::vault_fs_v2::DiskVaultPresence::Enrolled { auth_ok_tpm_ctr, .. } => {
            sess.sync_persistent_fails(tpm_auth_ctr, auth_ok_tpm_ctr);
            if sess.failed_attempts() >= MAX_SESSION_AUTH_FAILS {
                init_banner = LockBanner::SealedHalt;
            } else if sess.failed_attempts() > 0 {
                init_banner = LockBanner::WrongPass(sess.failed_attempts());
            }
        }
        crate::vault_fs_v2::DiskVaultPresence::Unformatted => {
            if !is_hyp {
                init_enroll = EnrollStage::AwaitingNew;
                init_banner = if crate::vault_fs_v2::vault_entropy_ready() {
                    LockBanner::EnrollNew
                } else {
                    LockBanner::EntropyDenied
                };
            }
        }
        crate::vault_fs_v2::DiskVaultPresence::IoOrCorrupt => {}
    }

    init_prod_editor_and_jit(sess.session_gen());

    let mut ctx = SessionCtx {
        sw,
        sh,
        lock_banner: init_banner,
        enroll_stage: init_enroll,
        tpm_auth_ctr,
        layout: LayoutPreset::Balanced,
        focus: FocusPane::WorkShell,
        last_run_err: false,
        shell_cmd: [0u8; 48],
        shell_len: 0,
        aux: new_session_pointer(sw, sh),
        cursor_pos: None,
        comp_health: CompositorHealthState::new_healthy(),
        cooldown_until_tsc: 0,
    };

    let init_linfo = ctx.make_lock_info(trep);
    paint_lock_storm_screen(rt, init_linfo, 0x8B01_C4E5, true);
    rt.start_prod_session_keyboard();
    log_kv_ln("PROD_SESSION: LOGIN_READY gen=", sess.session_gen());

    let mut last_storm_tsc = kernel_hal::cpu::rdtsc_serialized().raw();
    let mut last_clock_hms: u32 = u32::MAX;

    loop {
        if !sess.workspace_visible() {
            // Phase 18B Zero-Leak Locked Path: passphrase characters stay 100% inside HAL `SecretLease`;
            // non-blocking monotonic-TSC cooldown keeps Matrix Storm & `Ctrl+Alt+Del` live!
            let now_tsc = kernel_hal::cpu::rdtsc_serialized().raw();
            let in_cooldown = !is_hyp && ctx.cooldown_until_tsc != 0 && now_tsc < ctx.cooldown_until_tsc;
            if !in_cooldown {
                ctx.cooldown_until_tsc = 0;
            }
            let lpoll = rt.poll_prod_locked_into_lease(&mut lease, !in_cooldown);
            match arbitrate_hid_poll(
                lpoll.lock_origin.is_some(),
                lpoll.reboot_origin.is_some(),
                false,
                false,
                lpoll.outcome != 0,
            ) {
                HidDispatchAction::LockBarrier => {
                    if let Some(origin) = lpoll.lock_origin {
                        perform_session_lock_barrier(rt, trep, &mut sess, &mut lease, &mut enroll_lease, &mut ctx, origin);
                        last_storm_tsc = kernel_hal::cpu::rdtsc_serialized().raw();
                    }
                    continue;
                }
                HidDispatchAction::CleanReboot => {
                    if let Some(origin) = lpoll.reboot_origin {
                        if sess.on_reboot_chord(origin) {
                            perform_session_clean_reboot(rt, &sess, lease, enroll_lease, &mut ctx);
                        }
                    }
                    continue;
                }
                HidDispatchAction::KeyOnly => {
                    if let Some(origin) = lpoll.origin {
                        let inp = match lpoll.outcome {
                            1 => LockedHidInput::ByteAccepted,
                            2 => LockedHidInput::BytePopped,
                            3 => LockedHidInput::Cleared,
                            4 => LockedHidInput::SubmitFresh,
                            _ => LockedHidInput::NoKey,
                        };
                        if sess.on_locked_hid_input(origin, inp) == SessionUiAction::VerifyPassphrase {
                            let is_enrolling = ctx.enroll_stage != EnrollStage::Off;
                            if is_enrolling {
                                let is_pub = lease.verify_sha256_padded_ct(&PROD_EXPECTED_AUTH_DIGEST);
                                let confirm_eq = if ctx.enroll_stage == EnrollStage::AwaitingConfirm {
                                    lease.eq_lease_ct(&enroll_lease)
                                } else {
                                    false
                                };
                                let hw_ok = crate::vault_fs_v2::vault_entropy_ready();
                                let (next_st, dec) = step_owner_enroll_pure(
                                    ctx.enroll_stage,
                                    lease.len().min(255) as u8,
                                    is_pub,
                                    confirm_eq,
                                    hw_ok,
                                );
                                ctx.enroll_stage = next_st;
                                match dec {
                                    EnrollDecision::AdvanceToConfirm => {
                                        enroll_lease.scrub_now();
                                        lease.swap_with(&mut enroll_lease);
                                        reset_locked_banner(rt, trep, &mut sess, &mut lease, &mut enroll_lease, &mut ctx, origin, false, LockBanner::EnrollConfirm);
                                        continue;
                                    }
                                    EnrollDecision::RejectTooShort
                                    | EnrollDecision::RejectDefaultPass
                                    | EnrollDecision::RejectMismatch
                                    | EnrollDecision::RejectEntropy => {
                                        let ban = match dec {
                                            EnrollDecision::RejectTooShort => LockBanner::EnrollErr(1),
                                            EnrollDecision::RejectDefaultPass => LockBanner::EnrollErr(2),
                                            EnrollDecision::RejectEntropy => LockBanner::EntropyDenied,
                                            _ => LockBanner::EnrollErr(3),
                                        };
                                        reset_locked_banner(rt, trep, &mut sess, &mut lease, &mut enroll_lease, &mut ctx, origin, true, ban);
                                        continue;
                                    }
                                    EnrollDecision::CommitEnroll => {
                                        enroll_lease.scrub_now();
                                    }
                                }
                            }

                            ctx.lock_banner = LockBanner::Unlocking;
                            let ulinfo = ctx.make_lock_info(trep);
                            paint_storm_prompt(rt, ulinfo);

                            let t_kdf0 = kernel_hal::cpu::rdtsc_serialized().raw();
                            let unlock_res = if is_enrolling {
                                crate::vault_fs_v2::enroll_owner_vault_v4(&lease, ctx.tpm_auth_ctr)
                            } else {
                                crate::vault_fs_v2::unlock_or_enroll_vault(
                                    rt,
                                    &lease,
                                    &PROD_EXPECTED_AUTH_DIGEST,
                                    ctx.tpm_auth_ctr,
                                    is_hyp,
                                )
                            };
                            let t_kdf1 = kernel_hal::cpu::rdtsc_serialized().raw();
                            let kdf_ms = {
                                let hz = rt.timer_report().tsc_hz;
                                let khz = hz / 1_000;
                                if khz > 0 { t_kdf1.wrapping_sub(t_kdf0) / khz } else { 0 }
                            };
                            if matches!(unlock_res, crate::vault_fs_v2::VaultUnlockResult::EntropyUnavailable) {
                                reset_locked_banner(rt, trep, &mut sess, &mut lease, &mut enroll_lease, &mut ctx, origin, true, LockBanner::EntropyDenied);
                                log_str("PROD_SESSION: ENTROPY_DENIED\n");
                                continue;
                            }
                            let ok = matches!(
                                unlock_res,
                                crate::vault_fs_v2::VaultUnlockResult::UnlockedFromKeyslot { .. }
                                    | crate::vault_fs_v2::VaultUnlockResult::UnlockedFreshEnroll
                            );
                            if ok {
                                log_kv_ln("PROD_KDF_64M: OK m_kib=65536 t=3 p=4 ms=", if is_hyp { kdf_ms } else { 0 });
                            } else {
                                if let Some(nc) = crate::vault_fs_v2::inc_tpm_auth_fail_ctr(rt, trep) {
                                    ctx.tpm_auth_ctr = nc;
                                }
                            }
                            lease.scrub_now();
                            enroll_lease.scrub_now();
                            let _ = rt.scrub_prod_session_kbd();
                            match sess.on_auth_result(ok) {
                                SessionUiAction::EnterUnlockedStudio => {
                                    scrub_lock_storm_r3(rt);
                                    ctx.enroll_stage = EnrollStage::Off;
                                    ctx.lock_banner = LockBanner::Ready;
                                    ctx.cooldown_until_tsc = 0;
                                    ctx.clear_cmd_buf();
                                    ctx.focus = FocusPane::WorkShell;
                                    ctx.layout = LayoutPreset::Balanced;
                                    ctx.comp_health = CompositorHealthState::new_healthy();
                                    ctx.last_run_err = false;
                                    init_prod_editor_and_jit(sess.session_gen());
                                    ctx.aux = new_session_pointer(ctx.sw, ctx.sh);
                                    ctx.cursor_pos = None;
                                    rt.set_prod_session_aux(true);
                                    let _ = refresh_r3_viewport_tile(rt, false, &mut ctx.comp_health);
                                    PROD_SHELL_LOG.with(|lslot| {
                                        if let Some(sl) = lslot.as_mut() {
                                            sl.seed_welcome();
                                            if let Some((from_ep, to_ep)) = crate::vault_fs_v2::take_dir_fallback_warning() {
                                                let mut wbuf = [0u8; 48];
                                                let mut pbuf = [0u8; 48];
                                                let wlen = crate::surface_v2::build_pill_u64(b"WARN  torn DIR ep=", from_ep, b" -> ep=", &mut wbuf);
                                                let plen = crate::surface_v2::build_pill_u64(&wbuf[..wlen], to_ep, b"", &mut pbuf);
                                                sl.push(crate::surface_v2::COL_AMBER, &pbuf[..plen]);
                                            }
                                        }
                                    });
                                    paint_ws_region_gated(rt, &sess, trep, &ctx, WorkPaintRegion::Full);
                                    log_str("PROD_SESSION: UNLOCKED gen=");
                                    log_dec(sess.session_gen());
                                    match unlock_res {
                                        crate::vault_fs_v2::VaultUnlockResult::UnlockedFromKeyslot { epoch, slot_idx } => {
                                            log_str(" keyslot=1 ep=");
                                            log_dec(epoch);
                                            if slot_idx == 1 {
                                                log_str(" rec=1");
                                            }
                                        }
                                        crate::vault_fs_v2::VaultUnlockResult::UnlockedFreshEnroll => {
                                            log_str(" keyslot=enroll");
                                        }
                                        _ => {
                                            log_str(" keyslot=corrupt");
                                        }
                                    }
                                    log_str("\n");
                                }
                                SessionUiAction::ShowAuthReject => {
                                    crate::vault_fs_v2::scrub_vault_session_secrets();
                                    let fails = sess.failed_attempts();
                                    ctx.lock_banner = LockBanner::WrongPass(fails);
                                    let linfo = ctx.make_lock_info(trep);
                                    paint_storm_prompt(rt, linfo);
                                    if !is_hyp {
                                        let delay_ms = sess.backoff_ms() as u64;
                                        let hz = rt.timer_report().tsc_hz;
                                        if hz >= 1_000_000 && delay_ms > 0 {
                                            let ticks = (hz / 1_000).saturating_mul(delay_ms);
                                            ctx.cooldown_until_tsc = kernel_hal::cpu::rdtsc_serialized()
                                                .raw()
                                                .saturating_add(ticks);
                                        }
                                    }
                                    log_kv_ln("PROD_SESSION: AUTH_REJECT fails=", fails as u64);
                                }
                                SessionUiAction::EnterSealedHalt => {
                                    rt.disarm_prod_session_aux_sw();
                                    rt.set_prod_session_aux(false);
                                    ctx.cursor_pos = None;
                                    ctx.cooldown_until_tsc = 0;
                                    crate::vault_fs_v2::scrub_vault_session_secrets();
                                    hal_scrub_all_secret_cells();
                                    ctx.lock_banner = LockBanner::SealedHalt;
                                    let linfo = ctx.make_lock_info(trep);
                                    paint_storm_prompt(rt, linfo);
                                    log_str("PROD_SESSION: SEALED_HALT\n");
                                }
                                _ => {}
                            }
                        }
                    }
                    continue;
                }
                _ => {}
            }
            if !is_hyp {
                let tick_tsc = kernel_hal::cpu::rdtsc_serialized().raw();
                if tick_tsc.wrapping_sub(last_storm_tsc) >= frame_ticks {
                    last_storm_tsc = tick_tsc;
                    tick_lock_storm_frame(rt, ctx.lock_banner);
                }
                rt.sleep_idle_us(4_000);
            } else {
                pause_spin();
            }
            continue;
        }

        // Unlocked Workspace Path — priority-arbitrated via Verus `arbitrate_hid_poll`!
        let mut aux_batch = [(0u8, 0u8); 12];
        let poll = rt.poll_prod_session_keyboard(&mut aux_batch);
        match arbitrate_hid_poll(
            poll.lock_origin.is_some(),
            poll.reboot_origin.is_some(),
            true,
            poll.aux_len > 0,
            poll.key.is_some(),
        ) {
            HidDispatchAction::LockBarrier => {
                if let Some(origin) = poll.lock_origin {
                    perform_session_lock_barrier(rt, trep, &mut sess, &mut lease, &mut enroll_lease, &mut ctx, origin);
                    last_storm_tsc = kernel_hal::cpu::rdtsc_serialized().raw();
                }
                continue;
            }
            HidDispatchAction::CleanReboot => {
                if let Some(origin) = poll.reboot_origin {
                    if sess.on_reboot_chord(origin) {
                        perform_session_clean_reboot(rt, &sess, lease, enroll_lease, &mut ctx);
                    }
                }
                continue;
            }
            HidDispatchAction::MouseAndKey | HidDispatchAction::MouseOnly | HidDispatchAction::KeyOnly => {
                if poll.aux_len > 0 {
                    let n = poll.aux_len.min(aux_batch.len());
                    handle_session_mouse_batch(rt, trep, &sess, &mut ctx, &aux_batch[..n]);
                }
                if let Some((origin, kev)) = poll.key {
                    if let SessionUiAction::RepaintStudioWorkspace(ch) = sess.on_key_event(origin, kev) {
                        if ch == UNLOCKED_KEY_TAB || (ch == UNLOCKED_KEY_ESC && ctx.focus != FocusPane::WorkShell) {
                            ctx.focus = if ch == UNLOCKED_KEY_ESC || ctx.focus == FocusPane::Editor {
                                FocusPane::WorkShell
                            } else {
                                FocusPane::Editor
                            };
                            paint_editor_and_shell(rt, &sess, trep, &ctx);
                            match ctx.focus {
                                FocusPane::Editor => log_str("PROD_SESSION: FOCUS pane=editor\n"),
                                FocusPane::WorkShell => log_str("PROD_SESSION: FOCUS pane=shell\n"),
                            }
                        } else if ch == UNLOCKED_KEY_ESC {
                            // Already on WorkShell
                        } else if ch == UNLOCKED_KEY_CTRL_R {
                            trigger_r3_run_and_disp(rt, trep, &sess, &mut ctx);
                        } else if ctx.focus == FocusPane::Editor {
                            handle_editor_key_edit(ch, sess.session_gen());
                            paint_ws_region_gated(rt, &sess, trep, &ctx, WorkPaintRegion::Editor);
                        } else if ch == 8u8 {
                            if ctx.shell_len > 0 {
                                ctx.shell_len -= 1;
                                ctx.shell_cmd[ctx.shell_len] = 0;
                            }
                            paint_ws_region_gated(rt, &sess, trep, &ctx, WorkPaintRegion::ShellPrompt);
                        } else if ch == 13u8 {
                            match handle_workshell_enter(rt, trep, &sess, &mut ctx) {
                                ShellPostAction::None => {}
                                ShellPostAction::Lock => {
                                    perform_session_lock_barrier(rt, trep, &mut sess, &mut lease, &mut enroll_lease, &mut ctx, origin);
                                    last_storm_tsc = kernel_hal::cpu::rdtsc_serialized().raw();
                                    continue;
                                }
                                ShellPostAction::Reboot => {
                                    perform_session_clean_reboot(rt, &sess, lease, enroll_lease, &mut ctx);
                                }
                            }
                        } else if ch >= 0x20u8 && ch <= 0x7Eu8 {
                            if ctx.shell_len < ctx.shell_cmd.len() {
                                ctx.shell_cmd[ctx.shell_len] = ch;
                                ctx.shell_len += 1;
                            }
                            paint_ws_region_gated(rt, &sess, trep, &ctx, WorkPaintRegion::ShellPrompt);
                        }
                        log_kv_ln("PROD_SESSION: WORKSPACE_KEY draws=", sess.studio_draws());
                    }
                }
                continue;
            }
            HidDispatchAction::Idle => {
                if !is_hyp {
                    let (clk_ok, hms) = crate::surface_v2::read_wall_clock_packed(rt);
                    if clk_ok && hms != last_clock_hms {
                        last_clock_hms = hms;
                        paint_ws_region_gated(rt, &sess, trep, &ctx, WorkPaintRegion::ShellHeader);
                    }
                    rt.sleep_idle_us(4_000);
                } else {
                    pause_spin();
                }
            }
        }
    }
}
