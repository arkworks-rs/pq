//! Hashers for `ark-mc` built on third-party hash crates, so
//! that tree overhead can be compared with other libraries on one hash.
//!
//! The byte layout is the library's (`separator ‖ children ‖ zero padding`,
//! 83-byte separator). `Plain` hashes that string in one call. `Mid` absorbs
//! the first 64 separator bytes (`pid ‖ sid`, constant for a tree) once per
//! layer and resumes from that state for every vertex; the digest is the same.

use ark_mc::{InternalLayerHasher, Separator};
use core::fmt::Debug;
use core::marker::PhantomData;

#[cfg(all(target_arch = "x86_64", target_feature = "sha", target_feature = "sse4.1"))]
mod ni;
#[cfg(all(target_arch = "x86_64", target_feature = "sha", target_feature = "sse4.1"))]
pub use ni::Ni;

pub const SEP: usize = 83;
pub type Digest = [u8; 32];
const MAX_ARITY: usize = 8;

pub trait Hash32: Copy + Default + Debug + 'static {
    type State: Clone;
    fn hash(bytes: &[u8]) -> Digest;
    fn absorb(prefix: &[u8]) -> Self::State;
    fn finish(state: &Self::State, tail: &[u8]) -> Digest;
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Sha2;
impl Hash32 for Sha2 {
    type State = sha2::Sha256;
    #[inline]
    fn hash(bytes: &[u8]) -> Digest {
        use sha2::Digest as _;
        sha2::Sha256::digest(bytes).into()
    }
    #[inline]
    fn absorb(prefix: &[u8]) -> Self::State {
        use sha2::Digest as _;
        sha2::Sha256::new_with_prefix(prefix)
    }
    #[inline]
    fn finish(state: &Self::State, tail: &[u8]) -> Digest {
        use sha2::Digest as _;
        state.clone().chain_update(tail).finalize().into()
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct B3;
impl Hash32 for B3 {
    type State = blake3::Hasher;
    #[inline]
    fn hash(bytes: &[u8]) -> Digest {
        *blake3::hash(bytes).as_bytes()
    }
    #[inline]
    fn absorb(prefix: &[u8]) -> Self::State {
        let mut h = blake3::Hasher::new();
        h.update(prefix);
        h
    }
    #[inline]
    fn finish(state: &Self::State, tail: &[u8]) -> Digest {
        let mut h = state.clone();
        h.update(tail);
        *h.finalize().as_bytes()
    }
}

/// Encodes each vertex on the stack and hashes it in one call.
#[derive(Clone, Copy, Debug, Default)]
pub struct Plain<H, const ARITY: usize>(PhantomData<H>);

/// Resumes every vertex from the state after `pid ‖ sid`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Mid<H, const ARITY: usize>(PhantomData<H>);

impl<H: Hash32, const ARITY: usize> InternalLayerHasher<SEP> for Plain<H, ARITY> {
    type Input = [Digest];
    type Output = Vec<Digest>;
    fn arity(&self) -> usize {
        ARITY
    }
    fn hash_layer(&self, separator: &Separator<'_, SEP>, input: &[Digest]) -> Vec<Digest> {
        let len = SEP + 32 * ARITY;
        let mut out = Vec::with_capacity(input.len().div_ceil(ARITY));
        for (index, children) in input.chunks(ARITY).enumerate() {
            let mut buf = [0u8; SEP + 32 * MAX_ARITY];
            buf[..SEP].copy_from_slice(&separator.for_node(index, children.len()));
            buf[SEP..SEP + 32 * children.len()].copy_from_slice(children.as_flattened());
            out.push(H::hash(&buf[..len]));
        }
        out
    }
}

impl<H: Hash32, const ARITY: usize> InternalLayerHasher<SEP> for Mid<H, ARITY> {
    type Input = [Digest];
    type Output = Vec<Digest>;
    fn arity(&self) -> usize {
        ARITY
    }
    fn hash_layer(&self, separator: &Separator<'_, SEP>, input: &[Digest]) -> Vec<Digest> {
        const TAIL: usize = SEP - 64;
        let len = TAIL + 32 * ARITY;
        let state = H::absorb(&separator.for_node(0, 1)[..64]);
        let mut out = Vec::with_capacity(input.len().div_ceil(ARITY));
        for (index, children) in input.chunks(ARITY).enumerate() {
            let mut buf = [0u8; TAIL + 32 * MAX_ARITY];
            buf[..TAIL].copy_from_slice(&separator.for_node(index, children.len())[64..]);
            buf[TAIL..TAIL + 32 * children.len()].copy_from_slice(children.as_flattened());
            out.push(H::finish(&state, &buf[..len]));
        }
        out
    }
}

/// Stamps out a collection and a one-call configuration for one hasher family.
#[macro_export]
macro_rules! family {
    ($name:ident, $node:ident, $hash:ty) => {
        pub mod $name {
            use ark_mc::tree::{Tree, TreeError};
            use ark_mc::{DirectLeafLayer, Floorplan, MinHashes, Separator};
            use $crate::{Digest, SEP};
            pub type Binary = $crate::$node<$hash, 2>;
            pub type Quaternary = $crate::$node<$hash, 4>;
            pub type Octal = $crate::$node<$hash, 8>;
            ark_mc::layer_collections! {
                #[derive(Clone, Copy, Debug, Default)]
                pub mod collection<SEP> {
                    alphabets { Digests: [u8; 32] }
                    hashers { binary: Binary, quaternary: Quaternary, octal: Octal }
                    adapters {}
                }
            }
            pub use collection::Layer;
            impl From<Layer> for Vec<Digest> {
                fn from(layer: Layer) -> Self {
                    let Layer::Digests(values) = layer;
                    values
                }
            }
            pub struct Config {
                collection: collection::Collection,
                floorplan: Floorplan<collection::AdapterKey, collection::HasherKey>,
                prefix: [u8; SEP],
                cap_width: usize,
            }
            pub type T<'a> =
                Tree<'a, SEP, collection::Collection, DirectLeafLayer<Vec<Digest>>, MinHashes>;
            impl Config {
                pub fn new(arity: usize, depth: usize, cap_width: usize) -> Self {
                    let hasher = match arity {
                        2 => collection::HasherKey::binary,
                        4 => collection::HasherKey::quaternary,
                        8 => collection::HasherKey::octal,
                        _ => panic!("arity"),
                    };
                    Self {
                        collection: collection::Collection::default(),
                        floorplan: Floorplan::new(vec![
                            (collection::AdapterKey::Identity, hasher);
                            depth
                        ]),
                        prefix: Separator::prefix(&[1u8; 32], &[2u8; 32]).unwrap(),
                        cap_width,
                    }
                }
                pub fn tree(&self) -> Result<T<'_>, TreeError> {
                    Tree::direct(
                        self.cap_width,
                        &self.collection,
                        &self.floorplan,
                        MinHashes,
                        self.prefix,
                    )
                }
            }
        }
    };
}

family!(sha2_plain, Plain, crate::Sha2);
family!(sha2_mid, Mid, crate::Sha2);
family!(b3_plain, Plain, crate::B3);
family!(b3_mid, Mid, crate::B3);
#[cfg(all(target_arch = "x86_64", target_feature = "sha", target_feature = "sse4.1"))]
family!(sha_ni4, Ni, crate::Sha2);

#[cfg(test)]
mod tests {
    use super::*;
    use ark_mc::hashers::sha256_byte_layout::{Arity, Sha256Config};

    fn message(n: usize) -> Vec<Digest> {
        (0..n).map(|i| [i as u8; 32]).collect()
    }

    /// The third-party-hash trees compute the same cap as the library's own.
    #[test]
    fn same_commitment_as_library() {
        for (arity, a, depth) in [(Arity::Two, 2, 7), (Arity::Four, 4, 4), (Arity::Eight, 8, 3)] {
            for n in [1usize, 2, 3, 5, 77, 100, 127, 128] {
                let m = message(n);
                let lib = Sha256Config::new(&[1; 32], &[2; 32], arity, depth, 1);
                let want = lib
                    .tree()
                    .unwrap()
                    .commit_direct::<Vec<Digest>>(&m.clone().into())
                    .unwrap()
                    .commitment;
                let c = sha2_plain::Config::new(a, depth, 1);
                let got = c
                    .tree()
                    .unwrap()
                    .commit_direct::<Vec<Digest>>(&sha2_plain::Layer::Digests(m.clone()))
                    .unwrap()
                    .commitment;
                assert_eq!(got, want);
                let c = sha2_mid::Config::new(a, depth, 1);
                let got = c
                    .tree()
                    .unwrap()
                    .commit_direct::<Vec<Digest>>(&sha2_mid::Layer::Digests(m.clone()))
                    .unwrap()
                    .commitment;
                assert_eq!(got, want);
                #[cfg(all(target_arch = "x86_64", target_feature = "sha", target_feature = "sse4.1"))]
                {
                    let c = sha_ni4::Config::new(a, depth, 1);
                    let got = c
                        .tree()
                        .unwrap()
                        .commit_direct::<Vec<Digest>>(&sha_ni4::Layer::Digests(m.clone()))
                        .unwrap()
                        .commitment;
                    assert_eq!(got, want);
                }
            }
        }
    }
}
