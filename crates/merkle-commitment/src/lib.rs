#![no_std]
// The README is the crate documentation; `cargo test` compiles its example.
#![cfg_attr(feature = "blake3", doc = include_str!("../README.md"))]

extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

/// Backend contract connecting tree algorithms to generated collections.
/// Tree configuration and application-supplied components.
pub mod core;
#[cfg(feature = "sha256")]
#[doc(hidden)]
pub mod extraction;
pub mod hashers;
mod macros; // not pub bc already using "macro_export"
#[cfg(test)]
mod tests;
pub mod tree;

pub use self::core::adapter::LayerAdapter;
pub use self::core::floorplan::Floorplan;
pub use self::core::hasher::{
    InternalLayerHasher, InternalRangeHasher, LeafLayerHasher, LeafRangeHasher,
};
pub use self::core::layer_backend::{CapVerifier, LayerBackend};
pub use self::core::leaf_layer::{BasedLeafLayer, DirectLeafLayer};
pub use self::core::placement::{
    hash_cost, min_hashes, MinHashes, NeverCarry, PlacementInputs, PlacementOracle,
};
pub use self::core::separator::{separator_len_bytes, Separator};
pub use tree::output::{CommitOutput, Trapdoor};
pub use tree::{Opening, Tree, TreeError};
