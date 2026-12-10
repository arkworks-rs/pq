//! Ready-made hashers: the byte layout of a vertex and a leaf for each hash
//! function, and one-call tree configurations. The hash functions themselves
//! are in `ark-hashers` (portable) and `ark-hardware` (CPU-specific).

#[cfg(feature = "blake3")]
pub mod blake3_byte_layout;
#[cfg(feature = "sha256")]
pub mod sha256_byte_layout;
#[cfg(feature = "sha256")]
pub mod sha256_reference;
#[cfg(any(feature = "sha256", feature = "blake3"))]
mod staging;

/// Arity of a uniform ready-made tree.
#[cfg(any(feature = "sha256", feature = "blake3"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arity {
    Two,
    Four,
    Eight,
}

/// The leaf adapter of the ready-made hiding trees: symbols are hashed as
/// they are.
#[cfg(any(feature = "sha256", feature = "blake3"))]
#[derive(Clone, Copy, Debug, Default)]
pub struct Rows<const SYMBOL: usize>;

#[cfg(any(feature = "sha256", feature = "blake3"))]
impl<const SYMBOL: usize> crate::LayerAdapter for Rows<SYMBOL> {
    type Input = [[u8; SYMBOL]];
    type Output = alloc::vec::Vec<[u8; SYMBOL]>;
    fn adapt_layer(&self, input: &[[u8; SYMBOL]]) -> alloc::vec::Vec<[u8; SYMBOL]> {
        input.to_vec()
    }
}
