//! Layer 2 Production Core (`kernel_prod_core`) — Thin `#![forbid(unsafe_code)]` Microkernel v2 Nucleus.
//!
//! Zero Ring-0 UI, zero editor/studio/console, zero font tables, zero `blang_v3_front` parser,
//! zero `Mode::Verify` test harnesses, and zero legacy `DOM1`/`DOM2`/`V1`/`V1L` domains.
//! Links ONLY `kernel_hal`, `boot_guards`, and `sha256` (Phase 0 baseline).

#![no_std]
#![forbid(unsafe_code)]

extern crate boot_guards;
extern crate kernel_hal;
extern crate sha256;

pub mod boot;
