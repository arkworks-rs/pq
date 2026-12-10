use alloc::vec::Vec;

use crate::core::layer_backend::LayerBackend;

#[derive(Debug)]
pub struct Floorplan<AdapterKey, HasherKey> {
    levels: Vec<(AdapterKey, HasherKey)>,
}

impl<AdapterKey: Clone, HasherKey: Clone> Clone for Floorplan<AdapterKey, HasherKey> {
    fn clone(&self) -> Self {
        let mut levels = Vec::with_capacity(self.levels.len());
        let mut i = 0;
        while i < self.levels.len() {
            levels.push((self.levels[i].0.clone(), self.levels[i].1.clone()));
            i += 1;
        }
        Self { levels }
    }
}

impl<AdapterKey, HasherKey> Floorplan<AdapterKey, HasherKey> {
    pub fn new(levels: Vec<(AdapterKey, HasherKey)>) -> Self {
        Self { levels }
    }

    pub fn depth(&self) -> usize {
        self.levels.len()
    }

    pub fn is_empty(&self) -> bool {
        self.levels.is_empty()
    }

    pub fn levels(&self) -> &[(AdapterKey, HasherKey)] {
        &self.levels
    }
}

impl<AdapterKey: Copy, HasherKey: Copy> Floorplan<AdapterKey, HasherKey> {
    pub fn arity<const SEP_LEN_BYTES: usize, Collections>(
        &self,
        collections: &Collections,
        level_index: usize,
    ) -> usize
    where
        Collections: LayerBackend<SEP_LEN_BYTES, HasherKey = HasherKey>,
    {
        collections.arity(self.levels[level_index].1)
    }

    pub fn capacity<const SEP_LEN_BYTES: usize, Collections>(
        &self,
        collections: &Collections,
    ) -> usize
    where
        Collections: LayerBackend<SEP_LEN_BYTES, HasherKey = HasherKey>,
    {
        let mut capacity = 1usize;
        let mut i = 0;
        while i < self.levels.len() {
            capacity = capacity.saturating_mul(collections.arity(self.levels[i].1));
            i += 1;
        }
        capacity
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::Floorplan;
    use crate::core::adapter::tests::{
        BinaryField128, BinaryField128ToBytesAdapter, BytesToBinaryField128Adapter,
    };
    use crate::core::hasher::tests::{TestILHasherArity2, TestILHasherArity3};
    use crate::core::layer_backend::LayerBackend;
    use crate::core::separator::{separator_len_bytes, Separator};
    use crate::tree::output::CommitOutput;
    use crate::tree::TreeError;
    use crate::Tree;
    use alloc::vec::Vec;

    pub(crate) const LAMBDA_BYTES: usize = 16;
    pub(crate) const TWO_LAMBDA_BYTES: usize = 2 * LAMBDA_BYTES;
    pub(crate) const SEP_LEN_BYTES: usize = separator_len_bytes(LAMBDA_BYTES);
    pub(crate) const PID: [u8; TWO_LAMBDA_BYTES] = [7; TWO_LAMBDA_BYTES];
    pub(crate) const SID: [u8; TWO_LAMBDA_BYTES] = [9; TWO_LAMBDA_BYTES];

    /// Only for constructor rejection tests: this member must never execute.
    pub(crate) struct RequiresBytes16;
    impl crate::LayerAdapter for RequiresBytes16 {
        type Input = [[u8; 16]];
        type Output = Vec<[u8; 16]>;
        fn adapt_layer(&self, _: &Self::Input) -> Self::Output {
            panic!("constructor validation must not execute the adapter")
        }
    }

    // Two byte hashers use the built-in Identity key. Custom adapters below
    // exercise incompatible boundaries.
    crate::layer_collections! {
        pub(crate) mod test_collections<SEP_LEN_BYTES> {
            // TODO: we want to find a way to generate this
            alphabets {
                Bytes32: [u8; 32],
                BinaryField128: BinaryField128,
                Bytes16: [u8; 16],
            }
            hashers {
                arity2: TestILHasherArity2,
                arity3: TestILHasherArity3,
            }
            adapters {
                bytes_to_binary_field_128: BytesToBinaryField128Adapter,
                binary_field_128_to_bytes: BinaryField128ToBytesAdapter,
                requires_bytes16: RequiresBytes16,
            }
        }
    }
    pub(crate) use test_collections::{AdapterKey, HasherKey, Layer};

    impl TryFrom<Layer> for Vec<[u8; 32]> {
        type Error = Layer;
        fn try_from(layer: Layer) -> Result<Self, Layer> {
            match layer {
                Layer::Bytes32(values) => Ok(values),
                other => Err(other),
            }
        }
    }

    pub(crate) fn collections() -> test_collections::Collection {
        test_collections::Collection::new(
            TestILHasherArity2,
            TestILHasherArity3,
            BytesToBinaryField128Adapter,
            BinaryField128ToBytesAdapter,
            RequiresBytes16,
        )
    }

    /// A realistic production floorplan: 22 arity-2 levels, capacity 2^22.
    pub(crate) fn test_floorplan() -> Floorplan<AdapterKey, HasherKey> {
        Floorplan::new(alloc::vec![
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
        ])
    }

    pub(crate) fn separator_prefix() -> [u8; SEP_LEN_BYTES] {
        Separator::prefix(&PID, &SID).unwrap()
    }

    #[test]
    fn sanity_floorplan() {
        let collections = collections();
        let floorplan = test_floorplan();

        assert_eq!(floorplan.depth(), 22);
        assert!((0..22).all(|j| floorplan.arity(&collections, j) == 2));
        assert_eq!(floorplan.capacity(&collections), 1 << 22);

        // A message need not fill the floorplan: 5 leaves fold to width 1 after
        // three levels, and the remaining levels hash a single child apiece.
        let msg = alloc::vec![[1u8; 32]; 5];
        let tree =
            Tree::<SEP_LEN_BYTES, _, crate::DirectLeafLayer<alloc::vec::Vec<[u8; 32]>>, _>::direct(
                1,
                &collections,
                &floorplan,
                crate::NeverCarry,
                separator_prefix(),
            )
            .expect("test floorplan is well formed");
        let CommitOutput {
            commitment: root,
            trapdoor: td,
        } = tree.commit_direct::<Vec<[u8; 32]>>(&(msg).into()).unwrap();

        assert_eq!(td.layers.len(), 22);
        assert!(td.layers.iter().all(|layer| !layer.is_empty()));
        assert_eq!(root.len(), 1);
    }

    // Compatibility is derived from the members' types, never declared: the
    // 32-byte identity adapters are well formed with both byte hashers; the
    // recoders are not. An empty layer answers it at no cost.
    #[test]
    fn compatibility_is_derived_from_member_types() {
        let c = collections();
        let arrivals = Layer::Bytes32(Vec::new());
        for adapter in [AdapterKey::Identity] {
            for hasher in [HasherKey::arity2, HasherKey::arity3] {
                assert!(c
                    .is_well_formed_tree(
                        &Floorplan::new(alloc::vec![(adapter, hasher)]),
                        &crate::NeverCarry,
                        arrivals.clone()
                    )
                    .is_ok());
            }
        }
        for adapter in [
            AdapterKey::bytes_to_binary_field_128,
            AdapterKey::binary_field_128_to_bytes,
            AdapterKey::requires_bytes16,
        ] {
            for hasher in [HasherKey::arity2, HasherKey::arity3] {
                assert!(!c
                    .is_well_formed_tree(
                        &Floorplan::new(alloc::vec![(adapter, hasher)]),
                        &crate::NeverCarry,
                        arrivals.clone()
                    )
                    .is_ok());
            }
        }
    }

    // One level end to end: the arrivals reach the adapter in its own input
    // type and the digests come back tagged as the level's hasher.
    #[test]
    fn adapt_and_hash_dispatch_by_key() {
        let c = collections();
        let digests: Vec<[u8; 32]> = (0..6u8).map(|i| [i; 32]).collect();
        let arrivals = Layer::Bytes32(digests.clone());
        let separator = Separator::<SEP_LEN_BYTES>::for_layer(&separator_prefix(), 2, 0);

        let hashed = c.adapt_and_hash_range(
            AdapterKey::Identity,
            HasherKey::arity2,
            &arrivals,
            0..digests.len(),
            &separator,
        );
        assert_eq!(
            hashed,
            Layer::Bytes32(
                crate::core::hasher::InternalLayerHasher::<SEP_LEN_BYTES>::hash_layer(
                    c.arity2(),
                    &separator,
                    &digests,
                )
            )
        );

        // A 16-byte adapter cannot take 32-byte digests.
        assert!(!c
            .is_well_formed_tree(
                &Floorplan::new(alloc::vec![(
                    AdapterKey::requires_bytes16,
                    HasherKey::arity2
                )]),
                &crate::NeverCarry,
                arrivals,
            )
            .is_ok());
    }

    // A floorplan's capacity is per-root; a tree's counts its whole cap row.
    #[test]
    fn tree_capacity_counts_every_root_in_the_cap() {
        let collections = collections();
        let floorplan = Floorplan::new(alloc::vec![
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity3),
        ]);
        assert_eq!(floorplan.capacity(&collections), 6);

        for cap_width in [1usize, 2, 3] {
            let tree = Tree::<
                SEP_LEN_BYTES,
                _,
                crate::DirectLeafLayer<alloc::vec::Vec<[u8; 32]>>,
                _,
            >::direct(
                cap_width,
                &collections,
                &floorplan,
                crate::NeverCarry,
                separator_prefix(),
            )
            .expect("test floorplan is well formed");
            assert_eq!(tree.capacity(), cap_width * 6);
            // The gate admits exactly up to it.
            assert!(tree.is_valid_placement(cap_width * 6));
            assert!(!tree.is_valid_placement(cap_width * 6 + 1));
        }
    }

    // Well-formedness folds an empty layer through the floorplan exactly as
    // commit will, so it reads the placement too, and names the bad level.
    #[test]
    fn well_formedness_folds_an_empty_layer_through_every_level() {
        let c = collections();
        let floorplan = Floorplan::new(alloc::vec![
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity3),
            (AdapterKey::Identity, HasherKey::arity3),
        ]);
        let _tree =
            Tree::<SEP_LEN_BYTES, _, crate::DirectLeafLayer<alloc::vec::Vec<[u8; 32]>>, _>::direct(
                1,
                &c,
                &floorplan,
                crate::NeverCarry,
                separator_prefix(),
            )
            .expect("test floorplan is well formed");
        let _carrying = Tree::<
            SEP_LEN_BYTES,
            _,
            crate::DirectLeafLayer<alloc::vec::Vec<[u8; 32]>>,
            _,
        >::direct(1, &c, &floorplan, |j: usize| j == 1, separator_prefix())
        .expect("test floorplan is well formed");

        let bad = Floorplan::new(alloc::vec![
            (AdapterKey::requires_bytes16, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
        ]);
        assert!(matches!(
            Tree::<SEP_LEN_BYTES, _, crate::DirectLeafLayer<alloc::vec::Vec<[u8; 32]>>, _>::direct(
                1,
                &c,
                &bad,
                crate::NeverCarry,
                separator_prefix()
            ),
            Err(TreeError::IllFormed { level: 0 })
        ));
    }

    // Nothing declares compatible pairs; construction rejects an ill-formed
    // floorplan before hashing anything.
    #[test]
    fn tree_construction_rejects_an_ill_formed_floorplan() {
        let collections = collections();
        let floorplan = Floorplan::new(alloc::vec![
            (AdapterKey::requires_bytes16, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
        ]);
        assert!(matches!(
            Tree::<SEP_LEN_BYTES, _, crate::DirectLeafLayer<alloc::vec::Vec<[u8; 32]>>, _>::direct(
                1,
                &collections,
                &floorplan,
                crate::NeverCarry,
                separator_prefix(),
            ),
            Err(TreeError::IllFormed { level: 0 })
        ));
    }

    // Two families in one module: every generated name is relative to its
    // collection, so nothing collides.
    mod two_families {
        use super::RequiresBytes16;
        use crate::core::hasher::tests::{TestILHasherArity2, TestILHasherArity3};
        use crate::core::layer_backend::LayerBackend;
        use crate::core::separator::separator_len_bytes;

        const SEP_LEN_BYTES: usize = separator_len_bytes(16);

        crate::layer_collections! {
            pub(crate) mod wide<SEP_LEN_BYTES> {
                alphabets { Bytes32: [u8; 32] }
                hashers { arity2: TestILHasherArity2 }
                adapters {}
            }
        }
        crate::layer_collections! {
            pub(crate) mod narrow<SEP_LEN_BYTES> {
                alphabets { Bytes32: [u8; 32], Bytes16: [u8; 16] }
                hashers { arity3: TestILHasherArity3 }
                adapters { requires_bytes16: RequiresBytes16 }
            }
        }

        #[test]
        fn each_family_derives_its_own_pairs() {
            let wide = wide::Collection::new(TestILHasherArity2);
            let arrivals = wide::Layer::Bytes32(alloc::vec::Vec::new());
            assert!(wide
                .is_well_formed_tree(
                    &crate::Floorplan::new(alloc::vec![(
                        wide::AdapterKey::Identity,
                        wide::HasherKey::arity2
                    )]),
                    &crate::NeverCarry,
                    arrivals,
                )
                .is_ok());

            // 16-byte adapter fed 32-byte digests: derived as incompatible.
            let narrow = narrow::Collection::new(TestILHasherArity3, RequiresBytes16);
            let arrivals = narrow::Layer::Bytes32(alloc::vec::Vec::new());
            assert!(!narrow
                .is_well_formed_tree(
                    &crate::Floorplan::new(alloc::vec![(
                        narrow::AdapterKey::requires_bytes16,
                        narrow::HasherKey::arity3
                    )]),
                    &crate::NeverCarry,
                    arrivals,
                )
                .is_ok());
        }
    }
}
