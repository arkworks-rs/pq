use crate::core::layer_backend::LayerBackend;
use crate::core::placement::PlacementInputs;
use crate::{BasedLeafLayer, DirectLeafLayer, Floorplan, PlacementOracle};
use crate::{LayerAdapter, LeafLayerHasher};
use alloc::vec::Vec;

/// Why a tree could not be configured, or a commitment or opening not produced.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TreeError {
    /// The floorplan has no levels.
    EmptyFloorplan,
    /// A level's adapter, hasher or carry does not accept its arrivals.
    IllFormed { level: usize },
    /// The message length is zero, exceeds capacity or the tree's maximum
    /// message length, an arity is outside `1..=255`, the depth is 65 535 or
    /// more, or the placement leaves more top digests than the cap width.
    InvalidPlacement,
    /// The queried indices are empty, unsorted, repeated, or out of range.
    InvalidQuery,
    /// The number of salts or opened values does not match.
    LengthMismatch,
    /// A hasher returned a layer of the wrong length.
    HasherOutput { level: usize },
    /// The leaf hasher does not accept the message's symbols: for instance a
    /// row of another length than the tree's.
    LeafInput,
    /// The top layer is not of the requested commitment type.
    CommitmentLayer,
    /// The trapdoor does not belong to a message of this length under this tree.
    Trapdoor,
    /// The separator length is not twice the id length plus nineteen bytes.
    SeparatorLength,
    /// The random number generator failed to produce salts.
    Randomness,
}

/// Whether `flags` (index 0 the top level) is a valid placement for a message
/// of `message_len` symbols: the checks of the document's "valid placement".
#[doc(hidden)]
pub fn valid_placement(
    cap_width: usize,
    arities: &[usize],
    flags: &[bool],
    message_len: usize,
) -> bool {
    let d = arities.len();
    if cap_width < 1 || message_len < 1 || flags.len() != d {
        return false;
    }
    // a depth-0 tree is not allowed, and the top level always closes
    if d < 1 || flags[0] {
        return false;
    }
    // the layer field of the separator is sixteen bits wide
    if d >= u16::MAX as usize {
        return false;
    }
    let mut num_arriving_items = message_len;
    let mut j = d;
    let mut valid = true;
    while j > 0 && valid {
        j -= 1;
        let a = arities[j];
        // the count field of the separator is eight bits wide
        if a < 1 || a > u8::MAX as usize {
            valid = false;
        } else {
            let remainder = num_arriving_items % a;
            num_arriving_items = num_arriving_items / a
                + if flags[j] {
                    remainder
                } else {
                    usize::from(remainder > 0)
                };
        }
    }
    valid && num_arriving_items <= cap_width
}

/// A configured Merkle tree backed by a layer backend's operations.
/// Stores configuration; committed nodes are returned separately in the trapdoor.
pub struct Tree<'a, const N: usize, B: LayerBackend<N>, LeafLayer, Placement> {
    pub(crate) cap_width: usize,
    pub(crate) layer_backend: &'a B,
    pub(crate) floorplan: &'a Floorplan<B::AdapterKey, B::HasherKey>,
    pub(crate) leaf_layer: LeafLayer,
    pub(crate) placement: Placement,
    pub(crate) separator_prefix: [u8; N],
    /// Arity of every level; index 0 is the top level.
    pub(crate) arities: Vec<usize>,
    /// Whether each level's leftovers may be promoted unchanged.
    pub(crate) carry_allowed: Vec<bool>,
    /// The longest message every hasher of the floorplan, and the leaf hasher
    /// of a based tree, can encode the positions of (every vertex index is
    /// below the message length), lowered by `with_max_message_len`.
    pub(crate) max_message_len: usize,
}

impl<'a, const N: usize, B: LayerBackend<N>, LeafLayer, Placement>
    Tree<'a, N, B, LeafLayer, Placement>
where
    Placement: PlacementOracle,
{
    pub fn depth(&self) -> usize {
        self.floorplan.depth()
    }

    pub fn arity(&self, level_index: usize) -> usize {
        self.arities[level_index]
    }

    pub fn cap_width(&self) -> usize {
        self.cap_width
    }

    // cap width * product of arity of all layers
    pub fn capacity(&self) -> usize {
        self.cap_width
            .saturating_mul(self.floorplan.capacity(self.layer_backend))
    }

    /// The carry flag of every level for a message of this length, index 0
    /// being the top level, or `None` if the placement is not valid for it.
    pub fn placement_for(&self, message_len: usize) -> Option<Vec<bool>> {
        if message_len > self.max_message_len {
            return None;
        }
        let flags = self.placement.resolve(
            &PlacementInputs {
                arities: &self.arities,
                carry_allowed: &self.carry_allowed,
                cap_width: self.cap_width,
            },
            message_len,
        );
        if valid_placement(self.cap_width, &self.arities, &flags, message_len) {
            Some(flags)
        } else {
            None
        }
    }

    /// The same tree, refusing messages longer than `max` symbols: commit and
    /// open return [`TreeError::InvalidPlacement`] and verification returns
    /// `false`. For hashers that encode a vertex index in fewer than 8 bytes.
    pub fn with_max_message_len(mut self, max: usize) -> Self {
        self.max_message_len = core::cmp::min(self.max_message_len, max);
        self
    }

    pub fn max_message_len(&self) -> usize {
        self.max_message_len
    }

    pub fn is_valid_placement(&self, message_len: usize) -> bool {
        self.placement_for(message_len).is_some()
    }

    /// Arrival width and vertex count of every level for a message of this
    /// length, index 0 being the top level.
    pub(crate) fn shape(&self, flags: &[bool], message_len: usize) -> Vec<(usize, usize)> {
        layer_shape(&self.arities, flags, message_len)
    }
}

fn layer_shape(arities: &[usize], flags: &[bool], message_len: usize) -> Vec<(usize, usize)> {
    let d = arities.len();
    let mut shape = alloc::vec![(0, 0); d];
    let mut width = message_len;
    let mut j = d;
    while j > 0 {
        j -= 1;
        let a = arities[j];
        let remainder = width % a;
        let vertices = width / a + usize::from(remainder > 0 && !flags[j]);
        shape[j] = (width, vertices);
        width = vertices + if flags[j] { remainder } else { 0 };
    }
    shape
}

impl<'a, const N: usize, B: LayerBackend<N>, MessageLayer, Placement>
    Tree<'a, N, B, DirectLeafLayer<MessageLayer>, Placement>
where
    MessageLayer: Default + Into<B::Layer>,
    Placement: PlacementOracle,
{
    /// Creates a tree whose input is used directly as the leaf layer.
    pub fn direct(
        cap_width: usize,
        layer_backend: &'a B,
        floorplan: &'a Floorplan<B::AdapterKey, B::HasherKey>,
        placement: Placement,
        separator_prefix: [u8; N],
    ) -> Result<Self, TreeError> {
        if floorplan.is_empty() {
            return Err(TreeError::EmptyFloorplan);
        }
        // The level field of the separator is sixteen bits wide, and no
        // placement is valid for this depth; refuse before any per-level work.
        if floorplan.depth() >= u16::MAX as usize {
            return Err(TreeError::InvalidPlacement);
        }
        if let Err(level) =
            layer_backend.is_well_formed_tree(floorplan, &placement, MessageLayer::default().into())
        {
            return Err(TreeError::IllFormed { level });
        }
        let (arities, carry_allowed, max_message_len) =
            direct_levels::<N, B, MessageLayer>(layer_backend, floorplan);
        Ok(Self {
            cap_width,
            layer_backend,
            floorplan,
            leaf_layer: DirectLeafLayer::new(),
            placement,
            separator_prefix,
            arities,
            carry_allowed,
            max_message_len,
        })
    }
}

impl<'a, const N: usize, B: LayerBackend<N>, LeafAdapter, LeafHasher, Placement>
    Tree<'a, N, B, BasedLeafLayer<'a, LeafAdapter, LeafHasher>, Placement>
where
    Placement: PlacementOracle,
    LeafAdapter: LayerAdapter<Output = LeafHasher::InputLayer>,
    LeafHasher: LeafLayerHasher<N>,
    LeafHasher::OutputLayer: Default + Into<B::Layer>,
{
    /// Creates a tree that adapts and hashes its input into the leaf layer.
    /// The leaf hasher's output is the internal tree's message layer.
    pub fn based(
        adapter: &'a LeafAdapter,
        cap_width: usize,
        layer_backend: &'a B,
        floorplan: &'a Floorplan<B::AdapterKey, B::HasherKey>,
        hasher: &'a LeafHasher,
        placement: Placement,
        separator_prefix: [u8; N],
    ) -> Result<Self, TreeError> {
        let internal: Tree<'a, N, B, DirectLeafLayer<LeafHasher::OutputLayer>, Placement> =
            Tree::direct(
                cap_width,
                layer_backend,
                floorplan,
                placement,
                separator_prefix,
            )?;
        Ok(Self {
            cap_width: internal.cap_width,
            layer_backend: internal.layer_backend,
            floorplan: internal.floorplan,
            leaf_layer: BasedLeafLayer::new(adapter, hasher),
            placement: internal.placement,
            separator_prefix: internal.separator_prefix,
            arities: internal.arities,
            carry_allowed: internal.carry_allowed,
            max_message_len: core::cmp::min(internal.max_message_len, hasher.max_message_len()),
        })
    }
}

fn direct_levels<const N: usize, B: LayerBackend<N>, M: Default + Into<B::Layer>>(
    layer_backend: &B,
    floorplan: &Floorplan<B::AdapterKey, B::HasherKey>,
) -> (Vec<usize>, Vec<bool>, usize) {
    let promotable = layer_backend.promotable_levels(floorplan, M::default().into());
    level_shapes(layer_backend, floorplan, &promotable)
}

/// Arities, promotion flags and the message-length limit, one pass from the
/// top. Separate from `direct_levels` so that its loop does not mention `M`.
fn level_shapes<const N: usize, B: LayerBackend<N>>(
    layer_backend: &B,
    floorplan: &Floorplan<B::AdapterKey, B::HasherKey>,
    promotable: &[bool],
) -> (Vec<usize>, Vec<bool>, usize) {
    let d = floorplan.depth();
    let mut arities = Vec::with_capacity(d);
    let mut carry_allowed = Vec::with_capacity(d);
    // Only the hashers the floorplan uses limit the message length.
    let mut max_message_len = usize::MAX;
    let mut level = 0;
    while level < d {
        arities.push(floorplan.arity(layer_backend, level));
        let (_, hasher) = floorplan.levels()[level];
        max_message_len = core::cmp::min(max_message_len, layer_backend.max_message_len(hasher));
        // The top level never promotes.
        carry_allowed.push(level > 0 && promotable[level]);
        level += 1;
    }
    (arities, carry_allowed, max_message_len)
}

/// Arrivals at a level: the promoted tail with its digests, the last completed
/// layer, or the message at the bottom of the tree.
pub(super) fn arrivals_at<'a, L>(
    carried: &'a Option<L>,
    completed: &'a [L],
    message: &'a L,
) -> &'a L {
    match carried {
        Some(layer) => layer,
        None => match completed.last() {
            Some(layer) => layer,
            None => message,
        },
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::core::floorplan::tests::{
        collections, separator_prefix, test_collections, AdapterKey, HasherKey, PID, SEP_LEN_BYTES,
        TWO_LAMBDA_BYTES,
    };
    use crate::core::hasher::tests::TestLLHasher;
    use crate::core::placement::PlacementOracle;
    use crate::core::separator::Separator;
    use alloc::vec::Vec;

    pub(crate) fn mixed_floorplan() -> Floorplan<AdapterKey, HasherKey> {
        Floorplan::new(alloc::vec![
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity3),
        ])
    }

    pub(crate) fn deep_mixed_floorplan() -> Floorplan<AdapterKey, HasherKey> {
        Floorplan::new(alloc::vec![
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity3),
            (AdapterKey::Identity, HasherKey::arity3),
        ])
    }

    /// The previous `direct_levels`: one `is_well_formed_tree` call per
    /// level, each over the whole floorplan.
    fn old_direct_levels<const N: usize, B: LayerBackend<N>, M: Default + Into<B::Layer>>(
        layer_backend: &B,
        floorplan: &Floorplan<B::AdapterKey, B::HasherKey>,
    ) -> (Vec<usize>, Vec<bool>) {
        let d = floorplan.depth();
        let mut arities = Vec::new();
        let mut carry_allowed = Vec::new();
        for level in 0..d {
            arities.push(floorplan.arity(layer_backend, level));
            let mut only_here = alloc::vec![false; d];
            only_here[level] = true;
            let only_here: &[bool] = &only_here;
            carry_allowed.push(
                level > 0
                    && layer_backend
                        .is_well_formed_tree(floorplan, &only_here, M::default().into())
                        .is_ok(),
            );
        }
        (arities, carry_allowed)
    }

    #[test]
    fn direct_levels_agrees_with_the_previous_implementation() {
        let collections = collections();
        let plans = [
            crate::core::floorplan::tests::test_floorplan(),
            mixed_floorplan(),
            deep_mixed_floorplan(),
            Floorplan::new(alloc::vec![(AdapterKey::Identity, HasherKey::arity3)]),
        ];
        for plan in &plans {
            let (arities, carry, max) =
                direct_levels::<SEP_LEN_BYTES, _, Vec<[u8; 32]>>(&collections, plan);
            let (old_arities, old_carry) =
                old_direct_levels::<SEP_LEN_BYTES, _, Vec<[u8; 32]>>(&collections, plan);
            assert_eq!((arities, carry), (old_arities, old_carry));
            assert_eq!(max, usize::MAX);
        }
        // 32-byte items arrive at the bottom level and 16-byte digests leave
        // it, so that level cannot promote; the one above it can.
        let collection = shrinking::Collection::new(Shrink, Small);
        let plan = Floorplan::new(alloc::vec![
            (shrinking::AdapterKey::Identity, shrinking::HasherKey::small),
            (shrinking::AdapterKey::Identity, shrinking::HasherKey::small),
            (
                shrinking::AdapterKey::Identity,
                shrinking::HasherKey::shrink
            ),
        ]);
        let new = direct_levels::<SEP_LEN_BYTES, _, Vec<[u8; 32]>>(&collection, &plan);
        let old = old_direct_levels::<SEP_LEN_BYTES, _, Vec<[u8; 32]>>(&collection, &plan);
        assert_eq!((new.0, new.1.clone()), old);
        assert_eq!(new.1, [false, true, false]);
    }

    /// Hashers for construction tests only: they never run.
    struct Shrink;
    impl crate::InternalLayerHasher<SEP_LEN_BYTES> for Shrink {
        type Input = [[u8; 32]];
        type Output = Vec<[u8; 16]>;
        fn arity(&self) -> usize {
            2
        }
        fn hash_layer(&self, _: &Separator<'_, SEP_LEN_BYTES>, _: &[[u8; 32]]) -> Vec<[u8; 16]> {
            panic!("construction must not hash")
        }
    }
    struct Small;
    impl crate::InternalLayerHasher<SEP_LEN_BYTES> for Small {
        type Input = [[u8; 16]];
        type Output = Vec<[u8; 16]>;
        fn arity(&self) -> usize {
            2
        }
        fn hash_layer(&self, _: &Separator<'_, SEP_LEN_BYTES>, _: &[[u8; 16]]) -> Vec<[u8; 16]> {
            panic!("construction must not hash")
        }
    }
    crate::layer_collections! {
        mod shrinking<SEP_LEN_BYTES> {
            alphabets { Bytes32: [u8; 32], Bytes16: [u8; 16] }
            hashers { shrink: Shrink, small: Small }
            adapters {}
        }
    }

    #[test]
    fn a_floorplan_too_deep_for_the_separator_is_refused() {
        let collections = collections();
        let deep = Floorplan::new(alloc::vec![
            (AdapterKey::Identity, HasherKey::arity2);
            u16::MAX as usize
        ]);
        let tree = Tree::<SEP_LEN_BYTES, _, DirectLeafLayer<Vec<[u8; 32]>>, _>::direct(
            1,
            &collections,
            &deep,
            crate::NeverCarry,
            separator_prefix(),
        );
        assert_eq!(tree.err(), Some(TreeError::InvalidPlacement));
        let deepest = Floorplan::new(alloc::vec![
            (AdapterKey::Identity, HasherKey::arity2);
            u16::MAX as usize - 1
        ]);
        let tree = Tree::<SEP_LEN_BYTES, _, DirectLeafLayer<Vec<[u8; 32]>>, _>::direct(
            1,
            &collections,
            &deepest,
            crate::NeverCarry,
            separator_prefix(),
        )
        .unwrap();
        assert!(tree.is_valid_placement(1));
    }

    pub(crate) fn msg(n: usize, base: u8) -> Vec<[u8; 32]> {
        (0..n).map(|i| [i as u8 + base; 32]).collect()
    }

    pub(crate) fn test_tree<'a, Placement: PlacementOracle>(
        floorplan: &'a Floorplan<AdapterKey, HasherKey>,
        collections: &'a test_collections::Collection,
        placement: Placement,
        cap_width: usize,
        session_id: &[u8; TWO_LAMBDA_BYTES],
    ) -> Tree<
        'a,
        SEP_LEN_BYTES,
        test_collections::Collection,
        DirectLeafLayer<Vec<[u8; 32]>>,
        Placement,
    > {
        Tree::direct(
            cap_width,
            collections,
            floorplan,
            placement,
            Separator::prefix(&PID, session_id).unwrap(),
        )
        .expect("test floorplan is well formed")
    }

    /// A fixed-width salted SHA-256 leaf hasher producing the collection output layer, plus the
    /// identity adapter — the minimal `BasedLeafLayer` fixture.
    pub(crate) struct Sha256Leaf;
    impl LeafLayerHasher<SEP_LEN_BYTES> for Sha256Leaf {
        type InputLayer = Vec<[u8; 16]>;
        type OutputLayer = Vec<[u8; 32]>;
        type Salt = [u8; 16];
        fn hash_layer(
            &self,
            separator_for_node: &Separator<'_, SEP_LEN_BYTES>,
            inputs: &Vec<[u8; 16]>,
            salts: &[[u8; 16]],
        ) -> Vec<[u8; 32]> {
            TestLLHasher.hash_layer(separator_for_node, inputs, salts)
        }
    }
    pub(crate) struct LeafId;
    impl LayerAdapter for LeafId {
        type Input = [[u8; 16]];
        type Output = Vec<[u8; 16]>;
        fn adapt_layer(&self, input: &[[u8; 16]]) -> Vec<[u8; 16]> {
            input.to_vec()
        }
    }

    pub(crate) fn based_test_tree<'a, Placement: PlacementOracle>(
        floorplan: &'a Floorplan<AdapterKey, HasherKey>,
        collections: &'a test_collections::Collection,
        placement: Placement,
        cap_width: usize,
        session_id: &[u8; TWO_LAMBDA_BYTES],
    ) -> Tree<
        'a,
        SEP_LEN_BYTES,
        test_collections::Collection,
        BasedLeafLayer<'a, LeafId, Sha256Leaf>,
        Placement,
    > {
        Tree::based(
            &LeafId,
            cap_width,
            collections,
            floorplan,
            &Sha256Leaf,
            placement,
            Separator::prefix(&PID, session_id).unwrap(),
        )
        .expect("test floorplan is well formed")
    }

    // Both test hashers emit Vec<[u8; 32]>: one alphabet. The tex permits promoting
    // arity-3 digests into an arity-2 layer (same alphabet, adapter injective on
    // the union). Member-indexed `Layer` refuses.
    #[test]
    fn promotion_across_two_hashers_of_the_same_alphabet() {
        let c = collections();
        let floorplan = Floorplan::new(alloc::vec![
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity2),
            (AdapterKey::Identity, HasherKey::arity3),
        ]);
        let tree = Tree::<83, _, DirectLeafLayer<Vec<[u8; 32]>>, _>::direct(
            1,
            &c,
            &floorplan,
            |j: usize| j == 1,
            separator_prefix(),
        )
        .expect("the same-alphabet floorplan is well formed");
        let _ = tree;
    }

    #[test]
    fn direct_rejects_an_incompatible_message_type_at_construction() {
        let c = collections();
        let floorplan = Floorplan::new(alloc::vec![(AdapterKey::Identity, HasherKey::arity2),]);
        let result = Tree::<83, _, DirectLeafLayer<Vec<[u8; 16]>>, _>::direct(
            1,
            &c,
            &floorplan,
            crate::NeverCarry,
            separator_prefix(),
        );
        assert!(matches!(result, Err(TreeError::IllFormed { level: 0 })));
    }

    #[test]
    fn based_rejects_an_incompatible_leaf_output_at_construction() {
        use crate::core::floorplan::tests::RequiresBytes16;

        struct WrongOutput;
        impl LeafLayerHasher<SEP_LEN_BYTES> for WrongOutput {
            type InputLayer = Vec<[u8; 16]>;
            type OutputLayer = Vec<[u8; 16]>;
            type Salt = ();
            fn hash_layer(
                &self,
                _: &Separator<'_, SEP_LEN_BYTES>,
                _: &Self::InputLayer,
                _: &[()],
            ) -> Self::OutputLayer {
                panic!("construction must not hash")
            }
        }
        let c = collections();
        let floorplan = Floorplan::new(alloc::vec![(AdapterKey::Identity, HasherKey::arity2),]);
        let result = Tree::based(
            &RequiresBytes16,
            1,
            &c,
            &floorplan,
            &WrongOutput,
            crate::NeverCarry,
            separator_prefix(),
        );
        assert!(matches!(result, Err(TreeError::IllFormed { level: 0 })));
    }

    mod type_validation {
        use super::*;

        struct Adapter;
        impl LayerAdapter for Adapter {
            type Input = [[u8; 32]];
            type Output = Vec<[u8; 32]>;
            fn adapt_layer(&self, _: &Self::Input) -> Self::Output {
                panic!("construction must not adapt")
            }
        }
        struct Hasher;
        impl crate::InternalLayerHasher<SEP_LEN_BYTES> for Hasher {
            type Input = [[u8; 32]];
            type Output = Vec<[u8; 32]>;
            fn arity(&self) -> usize {
                2
            }
            fn hash_layer(
                &self,
                _: &Separator<'_, SEP_LEN_BYTES>,
                _: &Self::Input,
            ) -> Self::Output {
                panic!("construction must not hash")
            }
        }
        impl LeafLayerHasher<SEP_LEN_BYTES> for Hasher {
            type InputLayer = Vec<[u8; 32]>;
            type OutputLayer = Vec<[u8; 32]>;
            type Salt = ();
            fn hash_layer(
                &self,
                _: &Separator<'_, SEP_LEN_BYTES>,
                _: &Self::InputLayer,
                _: &[()],
            ) -> Self::OutputLayer {
                panic!("construction must not hash")
            }
        }
        crate::layer_collections! {
            mod type_only<SEP_LEN_BYTES> {
                alphabets { Bytes32: [u8; 32] }
                hashers { hash: Hasher }
                adapters { adapt: Adapter }
            }
        }

        #[test]
        fn constructors_validate_types_without_executing_members() {
            let c = type_only::Collection::new(Hasher, Adapter);
            let floorplan = Floorplan::new(alloc::vec![(
                type_only::AdapterKey::adapt,
                type_only::HasherKey::hash
            ),]);
            assert!(Tree::<83, _, DirectLeafLayer<Vec<[u8; 32]>>, _>::direct(
                1,
                &c,
                &floorplan,
                crate::NeverCarry,
                separator_prefix(),
            )
            .is_ok());
            assert!(Tree::based(
                &Adapter,
                1,
                &c,
                &floorplan,
                &Hasher,
                crate::NeverCarry,
                separator_prefix(),
            )
            .is_ok());
        }
    }
}
