use crate::core::{floorplan::Floorplan, placement::PlacementOracle, separator::Separator};

/// Bounds on an adapter key. Naming them separately lets the Lean extractor
/// distinguish its trait fields from the identical bounds on a hasher key.
pub trait AdapterKeyBounds: Copy + PartialEq {}
impl<T: Copy + PartialEq> AdapterKeyBounds for T {}

/// Connects the tree algorithm to configured adapters and hashers.
/// Generated implementations validate wiring and dispatch hashing calls.
pub trait LayerBackend<const N: usize>: CapVerifier<Self::Layer, Self::Layer> {
    type AdapterKey: AdapterKeyBounds;
    type HasherKey: Copy + PartialEq;
    type Layer: Clone;

    /// Select proof nodes and advance query indices across one level whose
    /// arrivals are `input` followed by `tail` (the items the level below
    /// promoted), and whose own stored digest layer is `digests`. Returns the
    /// siblings, the items this level promotes, and the next indices.
    /// Inputs and digests must come from a validated tree and its trapdoor.
    fn select_siblings(
        &self,
        input: &Self::Layer,
        tail: &Option<Self::Layer>,
        digests: &Self::Layer,
        tracked: &[usize],
        arity: usize,
        carry: bool,
    ) -> (Self::Layer, Option<Self::Layer>, alloc::vec::Vec<usize>);
    /// Reconstruct queried parents, returning `None` for malformed proof data.
    #[allow(clippy::too_many_arguments)]
    fn reconstruct_parents(
        &self,
        adapter: Self::AdapterKey,
        hasher: Self::HasherKey,
        items: &Self::Layer,
        proof: &Self::Layer,
        indices: &[usize],
        width: usize,
        carry: bool,
        separator: &crate::Separator<'_, N>,
    ) -> Option<(Self::Layer, alloc::vec::Vec<usize>, usize)>;

    /// Number of nodes in the layer.
    fn layer_len(&self, layer: &Self::Layer) -> usize;

    /// Append the source tail, preserving the destination's allocation where possible.
    /// Panics on incompatible alphabets or an out-of-bounds start.
    /// Tree construction validates carry compatibility.
    fn append_tail(
        &self,
        destination: Self::Layer,
        source: &Self::Layer,
        start: usize,
    ) -> Self::Layer;

    fn arity(&self, hasher: Self::HasherKey) -> usize;
    /// The longest message the hasher can encode the positions of
    /// ([`crate::InternalLayerHasher::max_message_len`]).
    fn max_message_len(&self, hasher: Self::HasherKey) -> usize;
    /// For each level of a well-formed floorplan (index 0 the top), whether
    /// its output alphabet equals the alphabet arriving at it, so that items
    /// can be promoted past it unchanged. One bottom-up pass.
    fn promotable_levels(
        &self,
        plan: &Floorplan<Self::AdapterKey, Self::HasherKey>,
        input: Self::Layer,
    ) -> alloc::vec::Vec<bool>;
    fn is_well_formed_tree<P: PlacementOracle>(
        &self,
        plan: &Floorplan<Self::AdapterKey, Self::HasherKey>,
        placement: &P,
        input: Self::Layer,
    ) -> Result<(), usize>;
    fn adapt_and_hash_range(
        &self,
        adapter: Self::AdapterKey,
        hasher: Self::HasherKey,
        arrivals: &Self::Layer,
        range: core::ops::Range<usize>,
        separator: &Separator<'_, N>,
    ) -> Self::Layer;
}

/// Compare reconstructed queried roots with a borrowed commitment.
/// The cap can be a native vector, slice or the generated layer enum.
pub trait CapVerifier<Cap: ?Sized, Layer> {
    fn verify_cap(&self, cap: &Cap, computed: &Layer, indices: &[usize], width: usize) -> bool;
}
