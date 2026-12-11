//! Monomorphic entry points for formal extraction (hax / Charon / Aeneas).
//!
//! The arity-2 scenario fixes one tree
//! configuration and restates the tree loops for it without the generic
//! `LayerBackend` machinery, calling the library's own vertex hasher,
//! separator and per-level opening and reconstruction functions. Tests check
//! that every entry point agrees with the generic library API.

#[cfg(feature = "sha256")]
pub mod sha256_arity2;

/// Extraction roots for the production SHA-256 tree and its generic algorithms.
#[cfg(hax)]
pub mod direct {
    use crate::hashers::sha256_byte_layout::{collection::Layer, Digest, Sha256Config};
    use crate::{CommitOutput, Opening, Trapdoor, TreeError};
    use alloc::vec::Vec;

    pub fn commit(
        config: &Sha256Config,
        message: &Layer,
    ) -> Result<CommitOutput<Vec<Digest>, (), Layer>, TreeError> {
        config.tree()?.commit_direct(message)
    }

    pub fn open(
        config: &Sha256Config,
        message: Vec<Digest>,
        trapdoor: &Trapdoor<(), Layer>,
        query: &[usize],
    ) -> Result<Opening<Vec<Digest>, (), Layer>, TreeError> {
        config.tree()?.open_direct(message, trapdoor, query)
    }

    pub fn verify(
        config: &Sha256Config,
        cap: &Vec<Digest>,
        len: usize,
        query: &[usize],
        opening: &Opening<Vec<Digest>, (), Layer>,
    ) -> Result<bool, TreeError> {
        Ok(config.tree()?.verify_direct(cap, len, query, opening))
    }
}
