use crate::{
    core::layer_backend::LayerBackend,
    tree::{Tree, TreeError},
    BasedLeafLayer, CommitOutput, DirectLeafLayer, LayerAdapter, LeafLayerHasher, PlacementOracle,
    Separator, Trapdoor,
};
use alloc::vec::Vec;

impl<'a, const N: usize, B: LayerBackend<N>, M, P: PlacementOracle>
    Tree<'a, N, B, DirectLeafLayer<M>, P>
{
    /// Commit to `message` directly: its symbols are the bottom level's arrivals.
    ///
    /// Only a tree with a direct leaf layer has this method. A based tree
    /// hashes its symbols under the leaf hasher first:
    ///
    /// ```compile_fail
    /// use ark_mc::hashers::sha256_byte_layout::{Digest, Sha256BasedConfig, Sha256SaltedLeaf};
    /// let config = Sha256BasedConfig::<Sha256SaltedLeaf<16, 16, 115>, 16>::arity2(
    ///     &[1; 32], &[2; 32], 3, 1, Sha256SaltedLeaf,
    /// );
    /// let tree = config.tree().unwrap();
    /// let leaves: Vec<Digest> = vec![[0; 32]; 8];
    /// let _ = tree.commit_direct::<Vec<Digest>>(&leaves.into());
    /// ```
    pub fn commit_direct<Cap: TryFrom<B::Layer>>(
        &self,
        message: &B::Layer,
    ) -> Result<CommitOutput<Cap, (), B::Layer>, TreeError> {
        self.commit_above(message, Vec::new())
    }
}

impl<'a, const N: usize, B: LayerBackend<N>, Leaf, P: PlacementOracle> Tree<'a, N, B, Leaf, P> {
    /// Commit to `message` given the internal layers of the bottom
    /// `lower.len()` levels, bottom level first, which the caller already
    /// hashed (for instance per block, while the block was in cache). They are
    /// moved into the trapdoor. None of those levels may promote leftovers,
    /// and each layer must have the width the shape gives it.
    fn commit_above<Cap: TryFrom<B::Layer>>(
        &self,
        message: &B::Layer,
        mut lower: Vec<B::Layer>,
    ) -> Result<CommitOutput<Cap, (), B::Layer>, TreeError> {
        let message_len = self.layer_backend.layer_len(message);
        let flags = self
            .placement_for(message_len)
            .ok_or(TreeError::InvalidPlacement)?;
        let depth = self.floorplan.depth();
        if lower.len() > depth {
            return Err(TreeError::Trapdoor);
        }
        let shape = self.shape(&flags, message_len);
        let layer_len = lower_width(self.layer_backend, &lower, &flags, &shape, message_len)?;
        let mut layers = Vec::with_capacity(depth);
        layers.append(&mut lower);
        let layers = hash_levels(
            self.layer_backend,
            self.floorplan.levels(),
            &self.arities,
            &self.separator_prefix,
            message,
            message_len,
            &flags,
            layer_len,
            layers,
        )?;
        let trapdoor = Trapdoor {
            salts: Vec::new(),
            layers,
        };
        let top = trapdoor
            .layers
            .last()
            .ok_or(TreeError::EmptyFloorplan)?
            .clone();
        let commitment = Cap::try_from(top).map_err(|_| TreeError::CommitmentLayer)?;
        Ok(CommitOutput {
            commitment,
            trapdoor,
        })
    }
}

impl<'a, const N: usize, B: LayerBackend<N>, A, H, P: PlacementOracle>
    Tree<'a, N, B, BasedLeafLayer<'a, A, H>, P>
{
    /// Hash every message symbol under the leaf pair, then commit to the leaf digests.
    pub fn commit_based<M, Cap>(
        &self,
        message: &[M],
        salts: &[H::Salt],
    ) -> Result<CommitOutput<Cap, H::Salt, B::Layer>, TreeError>
    where
        A: LayerAdapter<Input = [M], Output = H::InputLayer>,
        H: LeafLayerHasher<N>,
        H::OutputLayer: Into<B::Layer>,
        H::Salt: Clone,
        Cap: TryFrom<B::Layer>,
    {
        if salts.len() != message.len() {
            return Err(TreeError::LengthMismatch);
        }
        if !self.is_valid_placement(message.len()) {
            return Err(TreeError::InvalidPlacement);
        }
        let leaves = self.hash_leaf_layer(message, salts)?;
        self.commit_leaf_digests(leaves, salts.to_vec())
    }

    /// As `commit_based`, with one fresh salt per symbol drawn from `rng`.
    /// The length and placement are checked before anything is sampled or
    /// allocated, and the salts are moved into the trapdoor. A failure of
    /// `rng` is returned as [`TreeError::Randomness`].
    #[cfg(feature = "rand")]
    pub(crate) fn commit_with_fresh_salts<M, Cap, R, const SALT: usize>(
        &self,
        message: &[M],
        rng: &mut R,
    ) -> Result<CommitOutput<Cap, [u8; SALT], B::Layer>, TreeError>
    where
        A: LayerAdapter<Input = [M], Output = H::InputLayer>,
        H: LeafLayerHasher<N, Salt = [u8; SALT]>,
        H::OutputLayer: Into<B::Layer>,
        Cap: TryFrom<B::Layer>,
        R: rand_core::TryCryptoRng + ?Sized,
    {
        if !self.is_valid_placement(message.len()) {
            return Err(TreeError::InvalidPlacement);
        }
        let mut salts = Vec::with_capacity(message.len());
        for _ in 0..message.len() {
            let mut salt = [0u8; SALT];
            rng.try_fill_bytes(&mut salt)
                .map_err(|_| TreeError::Randomness)?;
            salts.push(salt);
        }
        let leaves = self.hash_leaf_layer(message, &salts)?;
        self.commit_leaf_digests(leaves, salts)
    }

    /// The leaf layer of `message` under `salts` (one per symbol), checked
    /// to have one digest per symbol.
    fn hash_leaf_layer<M>(&self, message: &[M], salts: &[H::Salt]) -> Result<B::Layer, TreeError>
    where
        A: LayerAdapter<Input = [M], Output = H::InputLayer>,
        H: LeafLayerHasher<N>,
        H::OutputLayer: Into<B::Layer>,
    {
        let inputs = self.leaf_layer.adapter().adapt_layer(message);
        if !self.leaf_layer.hasher().accepts(&inputs) {
            return Err(TreeError::LeafInput);
        }
        let separator =
            Separator::for_layer(&self.separator_prefix, message.len(), self.depth() as u16);
        let leaves = self
            .leaf_layer
            .hasher()
            .hash_layer(&separator, &inputs, salts)
            .into();
        if self.layer_backend.layer_len(&leaves) != message.len() {
            return Err(TreeError::HasherOutput {
                level: self.depth(),
            });
        }
        Ok(leaves)
    }

    /// The separator of the leaf layer for a message of `message_len` symbols.
    pub fn leaf_separator(&self, message_len: usize) -> Separator<'static, N> {
        Separator::for_layer(&self.separator_prefix, message_len, self.depth() as u16)
    }

    /// Hash leaves `first .. first + symbols.len()` of a message of
    /// `message_len` symbols into `out`.
    ///
    /// This is the streaming entry: call it for each block of leaves as the
    /// block is produced, from any thread, then pass the filled digest layer
    /// to [`Self::commit_leaf_digests`]. No adapter runs and nothing is copied.
    pub fn hash_leaves_into(
        &self,
        message_len: usize,
        first: usize,
        symbols: &[H::Symbol],
        salts: &[H::Salt],
        out: &mut [H::Digest],
    ) -> Result<(), TreeError>
    where
        H: crate::LeafRangeHasher<N>,
    {
        let end = first.checked_add(symbols.len());
        if salts.len() != symbols.len()
            || out.len() != symbols.len()
            || end.is_none_or(|end| end > message_len)
        {
            return Err(TreeError::LengthMismatch);
        }
        if !self.is_valid_placement(message_len) {
            return Err(TreeError::InvalidPlacement);
        }
        let separator = self.leaf_separator(message_len).starting_at(first);
        self.leaf_layer
            .hasher()
            .hash_leaves_into(&separator, symbols, salts, out);
        Ok(())
    }

    /// As `commit_based`, for a leaf hasher that reads the symbols in place:
    /// no adapter runs and the message is not copied.
    pub fn commit_symbols<Cap>(
        &self,
        symbols: &[H::Symbol],
        salts: &[H::Salt],
    ) -> Result<CommitOutput<Cap, H::Salt, B::Layer>, TreeError>
    where
        H: crate::LeafRangeHasher<N>,
        H::Digest: Clone + Default,
        H::Salt: Clone,
        Vec<H::Digest>: Into<B::Layer>,
        Cap: TryFrom<B::Layer>,
    {
        let mut leaves = alloc::vec![H::Digest::default(); symbols.len()];
        self.hash_leaves_into(symbols.len(), 0, symbols, salts, &mut leaves)?;
        self.commit_leaf_digests(leaves.into(), salts.to_vec())
    }

    /// Commit to a leaf-digest layer the caller already computed, taking
    /// ownership of it and of the salts: neither is copied.
    ///
    /// `leaves[i]` must be the leaf hasher's digest of symbol `i` under
    /// [`Self::leaf_separator`] of `leaves.len()`, as [`Self::hash_leaves_into`]
    /// and `commit_based` compute it; otherwise the openings will not verify.
    pub fn commit_leaf_digests<Cap>(
        &self,
        leaves: B::Layer,
        salts: Vec<H::Salt>,
    ) -> Result<CommitOutput<Cap, H::Salt, B::Layer>, TreeError>
    where
        H: LeafLayerHasher<N>,
        Cap: TryFrom<B::Layer>,
    {
        if salts.len() != self.layer_backend.layer_len(&leaves) {
            return Err(TreeError::LengthMismatch);
        }
        self.commit_leaf_digests_above(leaves, Vec::new(), salts)
    }

    /// The separator of internal level `level` (0 is the top) for a message
    /// of `message_len` symbols.
    pub fn level_separator(&self, message_len: usize, level: usize) -> Separator<'static, N> {
        Separator::for_layer(&self.separator_prefix, message_len, level as u16)
    }

    /// As [`Self::commit_leaf_digests`], for a caller that has also hashed
    /// the bottom `lower.len()` internal levels itself (bottom level first),
    /// for instance block by block while each block's leaf digests were in
    /// cache. The layers are moved into the trapdoor; only the levels above
    /// them are hashed here. `lower[t]` must hold the digests of level
    /// `depth - 1 - t` under [`Self::level_separator`]; none of those levels
    /// may promote leftovers.
    pub fn commit_leaf_digests_above<Cap>(
        &self,
        leaves: B::Layer,
        lower: Vec<B::Layer>,
        salts: Vec<H::Salt>,
    ) -> Result<CommitOutput<Cap, H::Salt, B::Layer>, TreeError>
    where
        H: LeafLayerHasher<N>,
        Cap: TryFrom<B::Layer>,
    {
        if salts.len() != self.layer_backend.layer_len(&leaves) {
            return Err(TreeError::LengthMismatch);
        }
        let CommitOutput {
            commitment,
            trapdoor,
        } = self.commit_above(&leaves, lower)?;
        let mut layers = Vec::with_capacity(trapdoor.layers.len() + 1);
        layers.push(leaves);
        layers.extend(trapdoor.layers);
        Ok(CommitOutput {
            commitment,
            trapdoor: Trapdoor { salts, layers },
        })
    }
}

fn lower_width<const N: usize, B: LayerBackend<N>>(
    backend: &B,
    lower: &[B::Layer],
    flags: &[bool],
    shape: &[(usize, usize)],
    message_len: usize,
) -> Result<usize, TreeError> {
    let depth = shape.len();
    let mut layer_len = message_len;
    let mut done = 0;
    while done < lower.len() {
        let layer = &lower[done];
        let level = depth - 1 - done;
        if flags[level] || backend.layer_len(layer) != shape[level].1 {
            return Err(TreeError::Trapdoor);
        }
        layer_len = shape[level].1;
        done += 1;
    }
    Ok(layer_len)
}

#[allow(
    clippy::too_many_arguments,
    reason = "a plain function rather than a struct of arguments, the form the Lean extraction models"
)]
fn hash_levels<const N: usize, B: LayerBackend<N>>(
    backend: &B,
    levels: &[(B::AdapterKey, B::HasherKey)],
    arities: &[usize],
    prefix: &[u8; N],
    message: &B::Layer,
    message_len: usize,
    flags: &[bool],
    mut layer_len: usize,
    mut layers: Vec<B::Layer>,
) -> Result<Vec<B::Layer>, TreeError> {
    let mut carried = None;
    let mut level = levels.len() - layers.len();
    while level > 0 {
        level -= 1;
        let arrivals = super::tree::arrivals_at(&carried, &layers, message);
        let (adapter, hasher) = levels[level];
        let separator = Separator::for_layer(prefix, message_len, level as u16);
        let arity = arities[level];
        let carry = flags[level];
        let remainder = layer_len % arity;
        let hashed_len = if carry {
            layer_len - remainder
        } else {
            layer_len
        };
        let digests =
            backend.adapt_and_hash_range(adapter, hasher, arrivals, 0..hashed_len, &separator);
        let parent_count = hashed_len / arity + usize::from(hashed_len % arity != 0);
        if backend.layer_len(&digests) != parent_count {
            return Err(TreeError::HasherOutput { level });
        }
        let next = if carry && remainder > 0 {
            Some(backend.append_tail(digests.clone(), arrivals, hashed_len))
        } else {
            None
        };
        layers.push(digests);
        carried = next;
        layer_len = parent_count + if carry { remainder } else { 0 };
    }
    Ok(layers)
}

#[cfg(test)]
mod tests {
    use crate::core::floorplan::tests::SID;
    use crate::core::floorplan::tests::{collections, separator_prefix, SEP_LEN_BYTES};
    use crate::tree::output::CommitOutput;
    use crate::tree::tree::tests::{mixed_floorplan, test_tree};
    use crate::Floorplan;
    use crate::{DirectLeafLayer, InternalLayerHasher, LayerBackend, Separator, Tree};
    use alloc::vec::Vec;

    #[test]
    fn commits_mixed_bytes_below_field_above() {
        let collections = collections();
        let floorplan = mixed_floorplan();
        let msg = alloc::vec![[1u8; 32]; 5];

        let tree = test_tree(&floorplan, &collections, crate::NeverCarry, 1, &SID);
        let CommitOutput {
            commitment: root,
            trapdoor: td,
        } = tree.commit_direct::<Vec<[u8; 32]>>(&(msg).into()).unwrap();

        let sizes: Vec<usize> = td.layers.iter().map(|layer| layer.len()).collect();
        assert_eq!(sizes, alloc::vec![2, 1]); // bottom 2 vertices, root 1
        let _root: Vec<[u8; 32]> = root;
    }

    // n=5 over arities (2,3) with carry-below-root: the bottom leftover carries
    // to the root layer, which then can't close into one vertex — commit refuses
    // instead of publishing a root that binds only part of the message.
    #[test]
    fn refuses_a_placement_that_dangles_leftovers() {
        let collections = collections();
        let floorplan = mixed_floorplan();
        let msg = alloc::vec![[1u8; 32]; 5];

        let tree = test_tree(&floorplan, &collections, |layer: usize| layer != 0, 1, &SID);
        assert_eq!(
            tree.commit_direct::<Vec<[u8; 32]>>(&(msg).into()).err(),
            Some(crate::tree::TreeError::InvalidPlacement)
        );
    }

    // Beyond-capacity messages are rejected by the validity gate.
    #[test]
    fn refuses_a_message_beyond_capacity() {
        let collections = collections();
        let floorplan = mixed_floorplan();
        // capacity = 2 * 3 = 6
        let msg = alloc::vec![[1u8; 32]; 7];

        let tree = test_tree(&floorplan, &collections, crate::NeverCarry, 1, &SID);
        assert_eq!(
            tree.commit_direct::<Vec<[u8; 32]>>(&(msg).into()).err(),
            Some(crate::tree::TreeError::InvalidPlacement)
        );
    }

    // The commitment path hashes through `adapt_and_hash_range`: Identity must
    // reach the hasher with the caller's own buffer, at the requested range.
    mod range_dispatch {
        use super::*;
        use alloc::{rc::Rc, vec::Vec};
        use core::cell::Cell;

        struct BorrowCheckingHasher {
            expected: *const [u8; 32],
        }
        impl InternalLayerHasher<SEP_LEN_BYTES> for BorrowCheckingHasher {
            type Input = [[u8; 32]];
            type Output = Vec<[u8; 32]>;
            fn arity(&self) -> usize {
                2
            }
            fn hash_layer(
                &self,
                separator: &Separator<'_, SEP_LEN_BYTES>,
                input: &Self::Input,
            ) -> Self::Output {
                assert_eq!(
                    input.as_ptr(),
                    self.expected,
                    "Identity must borrow the original buffer"
                );
                assert_eq!(input.len(), 2);
                assert_eq!(
                    separator.for_node(0, 2),
                    Separator::<SEP_LEN_BYTES>::for_layer(&separator_prefix(), 2, 0).for_node(0, 2)
                );
                alloc::vec![[7; 32]]
            }
        }
        crate::layer_collections! {
            mod identity_only<SEP_LEN_BYTES> {
                alphabets { Bytes32: [u8; 32] }
                hashers { check: BorrowCheckingHasher }
                adapters {}
            }
        }

        #[test]
        fn identity_hands_the_hasher_the_original_buffer() {
            let input = alloc::vec![[1; 32], [2; 32]];
            let collection = identity_only::Collection::new(BorrowCheckingHasher {
                expected: input.as_ptr(),
            });
            let arrivals = identity_only::Layer::Bytes32(input);
            let result = collection.adapt_and_hash_range(
                identity_only::AdapterKey::Identity,
                identity_only::HasherKey::check,
                &arrivals,
                0..arrivals.len(),
                &Separator::for_layer(&separator_prefix(), 2, 0),
            );
            assert_eq!(result, identity_only::Layer::Bytes32(alloc::vec![[7; 32]]));
        }

        #[derive(Debug, PartialEq, Eq)]
        struct Symbol {
            value: usize,
            copies: Rc<Cell<usize>>,
        }
        impl Clone for Symbol {
            fn clone(&self) -> Self {
                self.copies.set(self.copies.get() + 1);
                Self {
                    value: self.value,
                    copies: self.copies.clone(),
                }
            }
        }
        struct Hash;
        impl InternalLayerHasher<SEP_LEN_BYTES> for Hash {
            type Input = [Symbol];
            type Output = Vec<Symbol>;
            fn arity(&self) -> usize {
                2
            }
            fn hash_layer(
                &self,
                _: &Separator<'_, SEP_LEN_BYTES>,
                input: &[Symbol],
            ) -> Vec<Symbol> {
                input
                    .chunks(2)
                    .map(|chunk| Symbol {
                        value: chunk.iter().map(|x| x.value).sum(),
                        copies: chunk[0].copies.clone(),
                    })
                    .collect()
            }
        }
        struct Double;
        impl crate::LayerAdapter for Double {
            type Input = [Symbol];
            type Output = Vec<Symbol>;
            fn adapt_layer(&self, input: &[Symbol]) -> Vec<Symbol> {
                input
                    .iter()
                    .map(|x| Symbol {
                        value: 2 * x.value,
                        copies: x.copies.clone(),
                    })
                    .collect()
            }
        }
        crate::layer_collections! {
            mod family<SEP_LEN_BYTES> {
                alphabets { Symbols: Symbol }
                hashers { hash: Hash }
                adapters { double: Double }
            }
        }

        #[test]
        fn no_carry_commit_copies_only_the_published_cap() {
            let copies = Rc::new(Cell::new(0));
            let message: Vec<_> = (1..=8)
                .map(|value| Symbol {
                    value,
                    copies: copies.clone(),
                })
                .collect();
            let c = family::Collection::new(Hash, Double);
            let plan = Floorplan::new(
                alloc::vec![(family::AdapterKey::Identity, family::HasherKey::hash); 3],
            );
            let tree = Tree::<_, _, DirectLeafLayer<Vec<Symbol>>, _>::direct(
                1,
                &c,
                &plan,
                crate::NeverCarry,
                separator_prefix(),
            )
            .unwrap();
            let output = tree
                .commit_direct::<family::Layer>(&(message).into())
                .unwrap();
            assert_eq!(
                copies.get(),
                1,
                "only the cap is duplicated between commitment and trapdoor"
            );
            let family::Layer::Symbols(root) = output.commitment;
            assert_eq!(root[0].value, 36);
        }

        #[test]
        fn range_dispatch_borrows_identity_and_limits_custom_adapters() {
            let copies = Rc::new(Cell::new(0));
            let arrivals = family::Layer::Symbols(
                (1..=5)
                    .map(|value| Symbol {
                        value,
                        copies: copies.clone(),
                    })
                    .collect(),
            );
            let c = family::Collection::new(Hash, Double);
            for (adapter, expected) in [
                (family::AdapterKey::Identity, 5),
                (family::AdapterKey::double, 10),
            ] {
                let family::Layer::Symbols(output) = c.adapt_and_hash_range(
                    adapter,
                    family::HasherKey::hash,
                    &arrivals,
                    1..3,
                    &Separator::for_layer(&[0; SEP_LEN_BYTES], 2, 0),
                );
                assert_eq!(output.len(), 1);
                assert_eq!(output[0].value, expected);
                assert_eq!(
                    copies.get(),
                    0,
                    "input range must be borrowed before adaptation"
                );
            }
        }
    }
}
