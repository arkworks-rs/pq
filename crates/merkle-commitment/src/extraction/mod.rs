//! Monomorphic entry points for formal extraction (hax / Charon / Aeneas).
//!
//! Nothing here is used by the library. Each submodule fixes one tree
//! configuration and restates the tree loops for it without the generic
//! `LayerBackend` machinery, calling the library's own vertex hasher,
//! separator and per-level opening and reconstruction functions. Tests check
//! that every entry point agrees with the generic library API.

#[cfg(feature = "sha256")]
pub mod sha256_arity2;
