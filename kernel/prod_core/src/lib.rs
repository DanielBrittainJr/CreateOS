//! Layer 2 Production Core (`kernel_prod_core`) — Thin `#![forbid(unsafe_code)]` Microkernel v2 Nucleus.
//!
//! Zero Ring-0 UI, zero editor/studio/console, zero font tables, zero `blang_v3_front` parser,
//! zero `Mode::Verify` test harnesses, and zero legacy `DOM1`/`DOM2`/`V1`/`V1L` domains.
//! Links ONLY `kernel_hal`, `boot_guards`, `sha256`, and the 7 architecture-independent Phase-1
//! Verus Nucleus crates (`nuc_policy_v2` .. `nuc_if_v2`).

#![no_std]
#![forbid(unsafe_code)]

extern crate boot_guards;
extern crate kernel_hal;
extern crate sha256;
extern crate nuc_policy_v2;
extern crate nuc_cspace_v2;
extern crate nuc_vspace_v2;
extern crate nuc_ipc_sched_v2;
extern crate nuc_init_v2;
extern crate nuc_syscall_v2;
extern crate nuc_if_v2;
extern crate tpm2_aem;

pub mod boot;
