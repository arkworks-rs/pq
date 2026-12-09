//! CPU-specific equivalents of `ark-hashers`: the same types, by name and by
//! digest, implementing the same `BatchCompression` trait.

#[cfg(feature = "blake3")]
pub mod blake3;
#[cfg(feature = "sha256")]
pub mod sha256;
