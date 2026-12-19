//! Layer 2 Production Core (`kernel_prod_core`) — `#![forbid(unsafe_code)]` Microkernel v2 Workstation.
//!
//! Links Verus-verified nucleus, session, display-gate, LBA-wall, AEAD/Argon2id memory-safety,
//! SHA-256, editor (`app_foundation_v1`, `app_edit_v1`), and Ring-3 compiler/validator
//! (`block_ir_v1`, `block_emit_v1`, `validator`) crates, alongside unverified safe-Rust
//! Ring-0 workstation UI (`surface_v2`, `glyphs_v2`), NVMe CoW vault orchestration
//! (`vault_fs_v2`), and the live workstation compiler driver (`r3_jit_v2`: safe-Rust text-to-`OpV1`
//! lowering fronted by Verus-proved Wall 1 `block_emit_v1` + `validator::validate_block` and
//! executed under Wall 2 Ring-3 KPTI + W^X + LAPIC preemption + VT-d).
//! Contains zero `Mode::Verify` test harnesses and zero legacy `DOM1`/`DOM2`/`V1`/`V1L` domains.

#![no_std]
#![forbid(unsafe_code)]

extern crate aead_chacha20;
extern crate app_edit_v1;
extern crate app_foundation_v1;
extern crate argon2id_mem;
extern crate auth_fsm;
extern crate aux_ps2;
extern crate block_emit_v1;
extern crate block_ir_v1;
extern crate boot_guards;
extern crate boot_parse_v2;
extern crate hw_seal_v2;
extern crate kbd_ps2;
extern crate kernel_hal;
extern crate lba_wall;
extern crate noninterference_lock;
extern crate nuc_cspace_v2;
extern crate nuc_if_v2;
extern crate nuc_init_v2;
extern crate nuc_ipc_sched_v2;
extern crate nuc_policy_v2;
extern crate nuc_syscall_v2;
extern crate nuc_vspace_v2;
extern crate nvme_rw_walled;
extern crate pci_seal_v2;
extern crate prod_display_v2;
extern crate r3_lockart_blob;
extern crate r3_vaultfs_blob;
extern crate r3_workspace_blob;
extern crate session_v2;
extern crate sha256;
extern crate sys_theorem_v2;
extern crate tpm2_aem;
extern crate validator;
extern crate vtd_nvme_rw;

pub mod boot;
pub mod edit_buf_v2;
pub mod glyphs_v2;
pub mod lock_storm_v2;
pub mod nvme_probe;
pub mod r3_disp_v2;
pub mod r3_jit_v2;
pub mod r3_services_v2;
pub mod surface_v2;
pub mod vault_fs_v2;
pub mod vault_probe;
