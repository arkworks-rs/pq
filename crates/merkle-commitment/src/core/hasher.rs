// hashes an entire leaf layer.
pub trait LeafLayerHasher<const SEP_LEN_BYTES: usize> {
    type InputLayer;
    type OutputLayer;
    type Salt;

    fn hash_layer(
        &self,
        separator: &crate::Separator<'_, SEP_LEN_BYTES>,
        input: &Self::InputLayer,
        salts: &[Self::Salt],
    ) -> Self::OutputLayer;

    /// The longest message whose leaf positions this hasher can encode. A
    /// tree built with this hasher refuses longer messages.
    fn max_message_len(&self) -> usize {
        usize::MAX
    }

    /// Whether `input` is a layer this hasher can hash. A tree refuses a
    /// message whose adapted layer is not, with `TreeError::LeafInput`, and
    /// rejects an opening whose values are not.
    fn accepts(&self, _input: &Self::InputLayer) -> bool {
        true
    }
}

// hashes an entire internal layer.
pub trait InternalLayerHasher<const SEP_LEN_BYTES: usize> {
    type Input: ?Sized;
    type Output;

    fn arity(&self) -> usize;
    fn hash_layer(
        &self,
        separator: &crate::Separator<'_, SEP_LEN_BYTES>,
        input: &Self::Input,
    ) -> Self::Output;

    /// The longest message whose vertex positions this hasher can encode;
    /// every vertex index is below the message length. A tree that uses this
    /// hasher at some level refuses longer messages.
    fn max_message_len(&self) -> usize {
        usize::MAX
    }
}

/// A leaf hasher that can hash any contiguous run of leaves into memory the
/// caller owns, so leaves can be hashed while they are produced.
///
/// Position `i` of `symbols` is leaf `separator.index(i)`; pass
/// `separator.starting_at(first)` for a run that starts at leaf `first`.
/// The digests must equal those `hash_layer` gives the same leaves.
pub trait LeafRangeHasher<const SEP_LEN_BYTES: usize>: LeafLayerHasher<SEP_LEN_BYTES> {
    type Symbol;
    type Digest;

    fn hash_leaves_into(
        &self,
        separator: &crate::Separator<'_, SEP_LEN_BYTES>,
        symbols: &[Self::Symbol],
        salts: &[Self::Salt],
        out: &mut [Self::Digest],
    );
}

/// An internal hasher that can hash a contiguous run of vertices into memory
/// the caller owns. `children` holds the children of vertices
/// `separator.index(0)`, `separator.index(1)`, …; only the last may be ragged.
pub trait InternalRangeHasher<const SEP_LEN_BYTES: usize>:
    InternalLayerHasher<SEP_LEN_BYTES>
{
    type Child;
    type Digest;

    fn hash_vertices_into(
        &self,
        separator: &crate::Separator<'_, SEP_LEN_BYTES>,
        children: &[Self::Child],
        out: &mut [Self::Digest],
    );
}

#[cfg(test)]
pub(crate) mod tests {
    //! Test fixtures: thin names for the library's SHA-256 hashers.
    use crate::hashers::sha256_byte_layout::{Sha256Node, Sha256SaltedLeaf, SEPARATOR_LEN};
    use crate::{InternalLayerHasher, LeafLayerHasher};
    use alloc::vec::Vec;

    /// Salted leaf over 16-byte symbols with 16-byte salts.
    #[derive(Clone, Copy, Debug, Default)]
    pub(crate) struct TestLLHasher;
    impl LeafLayerHasher<SEPARATOR_LEN> for TestLLHasher {
        type InputLayer = Vec<[u8; 16]>;
        type OutputLayer = Vec<[u8; 32]>;
        type Salt = [u8; 16];
        fn hash_layer(
            &self,
            separator: &crate::Separator<'_, SEPARATOR_LEN>,
            input: &Vec<[u8; 16]>,
            salts: &[[u8; 16]],
        ) -> Vec<[u8; 32]> {
            Sha256SaltedLeaf::<16, 16, 115>.hash_layer(separator, input, salts)
        }
    }

    #[derive(Clone, Copy, Debug, Default)]
    pub(crate) struct TestILHasherArity2;
    impl InternalLayerHasher<SEPARATOR_LEN> for TestILHasherArity2 {
        type Input = [[u8; 32]];
        type Output = Vec<[u8; 32]>;
        fn arity(&self) -> usize {
            2
        }
        fn hash_layer(
            &self,
            separator: &crate::Separator<'_, SEPARATOR_LEN>,
            input: &[[u8; 32]],
        ) -> Vec<[u8; 32]> {
            Sha256Node::<2, 147>.hash_layer(separator, input)
        }
    }

    #[derive(Clone, Copy, Debug, Default)]
    pub(crate) struct TestILHasherArity3;
    impl InternalLayerHasher<SEPARATOR_LEN> for TestILHasherArity3 {
        type Input = [[u8; 32]];
        type Output = Vec<[u8; 32]>;
        fn arity(&self) -> usize {
            3
        }
        fn hash_layer(
            &self,
            separator: &crate::Separator<'_, SEPARATOR_LEN>,
            input: &[[u8; 32]],
        ) -> Vec<[u8; 32]> {
            Sha256Node::<3, 179>.hash_layer(separator, input)
        }
    }
}
