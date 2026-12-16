//! Layer 2 Core (`kernel_core`) — 100% Safe Rust orchestration (`#![forbid(unsafe_code)]`).
//!
//! Compiled with `rustc -F unsafe-code` AND scanned by Gate 2 (`0` unsafe, `0` asm, `0` static mut).
//! Calls Layer 0 Verus-proved crates and Layer 1 `kernel_hal` strictly through affine typestates
//! and unforgeable `ValidatedDom1Slot` capability tokens.

#![no_std]
#![forbid(unsafe_code)]

extern crate auth_fsm;
extern crate aux_ps2;
extern crate boot_guards;
extern crate beat_pub;
extern crate block_ir_v1;
extern crate kernel_hal;
extern crate membrane_cap;
extern crate noninterference_lock;
extern crate sched;
extern crate sha256;
extern crate shadow_fb;
extern crate slots;
extern crate ui_view_proj;
extern crate validator;

pub mod beat;
pub mod blang_v3_front;
mod beat_v1;
mod beat_v1l;
mod beat_v1_blobs;
#[allow(dead_code)]
mod beat_v1l_flagship_blobs;
pub mod boot;
mod console;
mod console_font;
pub mod login;
pub mod selftest;
pub mod spring;
mod studio;
mod studio_fonts;
