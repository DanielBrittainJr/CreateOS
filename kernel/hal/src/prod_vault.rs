//! Phase 4: Zero-MMIO Factotum vault crypto, GPT LbaWall, and CoW self-test orchestration
//! was evicted from `unsafe` Layer-1 `kernel_hal` into `#![forbid(unsafe_code)]` Layer-2
//! `kernel_prod_core::vault_probe` (reclaiming 5,248 B of `unsafe` HAL `.text`).
