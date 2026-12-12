/* Types emitted by `layer_collections!`. */

#[doc(hidden)]
#[macro_export]
macro_rules! __collection_struct {
    ($(#[$meta:meta])* hashers { $( $hasher:ident : $hasher_ty:ty ),+ $(,)? } adapters { $( $adapter:ident : $adapter_ty:ty ),* $(,)? }) => {
        $(#[$meta])* pub struct Collection { $( $hasher: $hasher_ty, )+ $( $adapter: $adapter_ty, )* }
        #[allow(dead_code)] impl Collection {
            pub fn new($( $hasher: $hasher_ty, )+ $( $adapter: $adapter_ty, )*) -> Self { Self { $( $hasher, )+ $( $adapter, )* } }
            $( pub fn $hasher(&self) -> &$hasher_ty { &self.$hasher } )+
            $( pub fn $adapter(&self) -> &$adapter_ty { &self.$adapter } )*
        }
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __collection_keys {
    (hashers { $( $hasher:ident ),+ $(,)? } adapters { $( $adapter:ident ),* $(,)? }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)] #[allow(non_camel_case_types, dead_code)]
        pub enum HasherKey { $( $hasher ),+ }
        #[derive(Clone, Copy, Debug, PartialEq, Eq)] #[allow(non_camel_case_types, dead_code)]
        pub enum AdapterKey {
            /// Hash the arrivals directly, without allocating or copying an adapter output.
            Identity,
            $( $adapter ),*
        }
    };
}

/// Generates one `Layer` variant per alphabet. Associated types on adapters
/// and hashers select a variant through these private conversion traits.
#[doc(hidden)]
#[macro_export]
macro_rules! __collection_layers {
    (alphabets { $( $alphabet:ident : $alphabet_ty:ty ),+ $(,)? }) => {
        extern crate alloc;

        #[derive(Clone, Debug, PartialEq, Eq)]
        #[allow(non_camel_case_types, dead_code)]
        pub enum Layer { $( $alphabet(alloc::vec::Vec<$alphabet_ty>), )+ }

        #[derive(Clone, Copy)]
        pub enum LayerRef<'a> { $( $alphabet(&'a [$alphabet_ty]), )+ }
        impl<'a> From<&'a Layer> for LayerRef<'a> {
            fn from(layer: &'a Layer) -> Self { layer.as_layer_ref() }
        }
        #[allow(dead_code)]
        impl Layer {
            pub fn len(&self) -> usize { LayerRef::from(self).len() }
            pub fn is_empty(&self) -> bool { self.len() == 0 }
        }
        #[allow(dead_code)]
        impl Layer {
            fn as_layer_ref(&self) -> LayerRef<'_> {
                match self { $( Layer::$alphabet(v) => LayerRef::$alphabet(v), )+ }
            }
            fn slice(&self, range: core::ops::Range<usize>) -> LayerRef<'_> {
                match self { $( Layer::$alphabet(v) => LayerRef::$alphabet(&v[range]), )+ }
            }
        }
        impl LayerRef<'_> {
            fn len(self) -> usize { match self { $( Self::$alphabet(v) => v.len(), )+ } }
        }
        $(
            impl From<alloc::vec::Vec<$alphabet_ty>> for Layer {
                fn from(values: alloc::vec::Vec<$alphabet_ty>) -> Self { Self::$alphabet(values) }
            }
            impl<'a> From<&'a alloc::vec::Vec<$alphabet_ty>> for LayerRef<'a> {
                fn from(values: &'a alloc::vec::Vec<$alphabet_ty>) -> Self { Self::$alphabet(values) }
            }
            impl<'a> From<&'a [$alphabet_ty]> for LayerRef<'a> {
                fn from(values: &'a [$alphabet_ty]) -> Self { Self::$alphabet(values) }
            }
        )+

    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __collection_impl {
    (sep $sep:ident alphabets { $( $alphabet:ident : $alphabet_ty:ty ),+ $(,)? } hashers { $( $hasher:ident : $hasher_ty:ty ),+ $(,)? } adapters { $( $adapter:ident : $adapter_ty:ty ),* $(,)? }) => {
        #[allow(unused_variables)]
        fn hash_input<H>(c: &Collection, adapter: AdapterKey, hasher: &H, input: LayerRef<'_>, separator: &$crate::Separator<'_, $sep>) -> Option<H::Output>
        where H: $crate::core::hasher::InternalLayerHasher<$sep>, H::Input: LayerInput {
            #[allow(unused_variables)]
            let output: Layer;
            let adapted = match adapter {
                AdapterKey::Identity => input,
                $( AdapterKey::$adapter => {
                    output = <$adapter_ty as $crate::core::adapter::LayerAdapter>::adapt_layer(&c.$adapter, <$adapter_ty as $crate::core::adapter::LayerAdapter>::Input::borrow_layer(input)?).into();
                    LayerRef::from(&output)
                } )*
            };
            Some(hasher.hash_layer(separator, H::Input::borrow_layer(adapted)?))
        }
        impl<Cap: ?Sized> $crate::core::layer_backend::CapVerifier<Cap, Layer> for Collection
        where for<'a> LayerRef<'a>: From<&'a Cap> {
            fn verify_cap(&self, cap: &Cap, computed: &Layer, indices: &[usize], width: usize) -> bool {
                borrow_layers_as_slices!(
                    LayerRef::from(cap),
                    computed.as_layer_ref(),
                    |a, b| $crate::tree::verify::verify_cap(a, b, indices, width),
                    else false
                )
            }
        }
        // Aeneas cannot end this borrowed Option through `?` before reusing arrivals.
        #[allow(clippy::question_mark)]
        fn checked_output(adapter: AdapterKey, hasher: HasherKey, arrivals: &Layer, carry: bool) -> Option<Layer> {
                    #[allow(unused_variables)]
                    let output: Layer;
                    let adapted = match adapter {
                        AdapterKey::Identity => arrivals,
                        $( AdapterKey::$adapter => {
                            if <<$adapter_ty as $crate::LayerAdapter>::Input as LayerInput>::borrow_layer(arrivals.into()).is_none() { return None; }
                            output = <<$adapter_ty as $crate::LayerAdapter>::Output as Default>::default().into();
                            &output
                        } )*
                    };
                    if !match hasher { $( HasherKey::$hasher => <<$hasher_ty as $crate::InternalLayerHasher<$sep>>::Input as LayerInput>::borrow_layer(adapted.into()).is_some(), )+ } {
                        return None;
                    }
                    let next = match hasher { $( HasherKey::$hasher => <<$hasher_ty as $crate::InternalLayerHasher<$sep>>::Output as Default>::default().into(), )+ };
                    if carry {
                        #[allow(unreachable_patterns)]
                        let compatible = match (&next, arrivals) { $( (Layer::$alphabet(_), Layer::$alphabet(_)) => true, )+ _ => false };
                        if !compatible { return None; }
                    }
            Some(next)
        }
        // Opening selects proof nodes from the arrivals, which are `input`
        // followed by the promoted `tail` of the level below; both share the
        // element type, which a validated carry guarantees.
        // `unwrap` rather than `expect`: a message string becomes Aeneas's
        // `toStr`, whose length proof uses `native_decide`.
        #[allow(clippy::unwrap_used, reason = "validated carry preserves the alphabet")]
        fn open_input<T: Clone>(
            input: &[T],
            tail: &Option<Layer>,
            digests: &Layer,
            tracked: &[usize],
            arity: usize,
            carry: bool,
        ) -> (Layer, Option<Layer>, alloc::vec::Vec<usize>)
        where
            alloc::vec::Vec<T>: Into<Layer>,
            [T]: LayerInput,
        {
            let tail_items = match tail {
                Some(layer) => borrow_layer_as_slice_like(input, layer.as_layer_ref()).unwrap(),
                None => &input[0..0],
            };
            let (siblings, carried, indices) = $crate::tree::open::select_siblings(
                input, tail_items, digests.len(), tracked, arity, carry,
            );
            let carried = match carried {
                Some(items) => Some(items.into()),
                None => None,
            };
            (siblings.into(), carried, indices)
        }

        // Verification reconstructs parents, so it also binds the concrete
        // hasher: the typed loop needs `H::Output = Vec<U>` to be known.
        #[allow(clippy::too_many_arguments)]
        fn reconstruct_with_hasher<T: Clone, U: Clone, H>(
            collections: &Collection,
            adapter: AdapterKey,
            hasher: &H,
            items: &[T],
            proof: &[T],
            indices: &[usize],
            width: usize,
            carry: bool,
            separator: &$crate::Separator<'_, $sep>,
        ) -> Option<(Layer, alloc::vec::Vec<usize>, usize)>
        where
            H: $crate::InternalLayerHasher<$sep, Output = alloc::vec::Vec<U>>,
            H::Input: LayerInput,
            [U]: LayerInput,
            alloc::vec::Vec<U>: Into<Layer>,
            for<'b> LayerRef<'b>: From<&'b [T]>,
        {
            let carried_items = <[U] as LayerInput>::borrow_layer(LayerRef::from(items));
            let (values, indices, width) = $crate::tree::verify::reconstruct_parents(
                items,
                proof,
                carried_items,
                indices,
                width,
                hasher.arity(),
                carry,
                |windows, parents| {
                    hash_input(
                        collections,
                        adapter,
                        hasher,
                        LayerRef::from(windows),
                        &separator.for_queried(parents),
                    )
                },
            )?;
            Some((values.into(), indices, width))
        }

        #[allow(clippy::too_many_arguments)]
        fn reconstruct<T: Clone>(
            collections: &Collection,
            adapter: AdapterKey,
            hasher: HasherKey,
            items: &[T],
            proof: &[T],
            indices: &[usize],
            width: usize,
            carry: bool,
            separator: &$crate::Separator<'_, $sep>,
        ) -> Option<(Layer, alloc::vec::Vec<usize>, usize)>
        where
            for<'b> LayerRef<'b>: From<&'b [T]>,
        {
            match hasher {
                $( HasherKey::$hasher => reconstruct_with_hasher(
                    collections, adapter, &collections.$hasher,
                    items, proof, indices, width, carry, separator,
                ), )+
            }
        }

        #[allow(dead_code)]
        impl Collection {
            fn select_siblings_dispatch(&self, arrivals: &Layer, tail: &Option<Layer>, digests: &Layer, tracked: &[usize], arity: usize, carry: bool) -> (Layer, Option<Layer>, alloc::vec::Vec<usize>) {
                borrow_layer_as_slice!(arrivals.as_layer_ref(), |values| open_input(
                    values, tail, digests, tracked, arity, carry
                ))
            }
            #[allow(clippy::too_many_arguments)]
            fn reconstruct_parents_dispatch(&self, adapter: AdapterKey, hasher: HasherKey, items: &Layer, proof: &Layer, indices: &[usize], width: usize, carry: bool, separator: &$crate::Separator<'_, $sep>) -> Option<(Layer, alloc::vec::Vec<usize>, usize)> {
                borrow_layers_as_slices!(
                    items.as_layer_ref(),
                    proof.as_layer_ref(),
                    |values, proof| reconstruct(self, adapter, hasher, values, proof, indices, width, carry, separator),
                    else None
                )
            }
        }

        impl $crate::core::layer_backend::LayerBackend<$sep> for Collection {
            type AdapterKey = AdapterKey;
            type HasherKey = HasherKey;
            type Layer = Layer;
            fn select_siblings(&self, input: &Layer, tail: &Option<Layer>, digests: &Layer, tracked: &[usize], arity: usize, carry: bool) -> (Layer, Option<Layer>, alloc::vec::Vec<usize>) {
                self.select_siblings_dispatch(input, tail, digests, tracked, arity, carry)
            }
            fn reconstruct_parents(&self, adapter: AdapterKey, hasher: HasherKey, items: &Layer, proof: &Layer, indices: &[usize], width: usize, carry: bool, separator: &$crate::Separator<'_, $sep>) -> Option<(Layer, alloc::vec::Vec<usize>, usize)> {
                self.reconstruct_parents_dispatch(adapter, hasher, items, proof, indices, width, carry, separator)
            }
            fn layer_len(&self, layer: &Layer) -> usize { layer.len() }
            fn append_tail(&self, destination: Layer, source: &Layer, start: usize) -> Layer {
                #[allow(unreachable_patterns)]
                match (destination, source) {
                    $( (Layer::$alphabet(mut destination), Layer::$alphabet(source)) => {
                        destination.extend_from_slice(&source[start..]);
                        Layer::$alphabet(destination)
                    }, )+
                    _ => panic!("validated carry preserves the alphabet"),
                }
            }
            fn arity(&self, hasher: HasherKey) -> usize { match hasher { $( HasherKey::$hasher => <$hasher_ty as $crate::core::hasher::InternalLayerHasher<$sep>>::arity(&self.$hasher), )+ } }
            fn max_message_len(&self, hasher: HasherKey) -> usize { match hasher { $( HasherKey::$hasher => <$hasher_ty as $crate::core::hasher::InternalLayerHasher<$sep>>::max_message_len(&self.$hasher), )+ } }
            fn is_well_formed_tree<Placement>(&self, floorplan: &$crate::core::floorplan::Floorplan<AdapterKey, HasherKey>, placement: &Placement, mut arrivals: Layer) -> Result<(), usize>
            where Placement: $crate::core::placement::PlacementOracle {
                if floorplan.is_empty() { return Err(0); }
                let mut level = floorplan.depth();
                let mut error = None;
                while level > 0 && error.is_none() {
                    level -= 1;
                    let (adapter, hasher) = floorplan.levels()[level];
                    match checked_output(adapter, hasher, &arrivals, placement.place(level)) {
                        Some(next) => arrivals = next,
                        None => error = Some(level),
                    }
                }
                match error { Some(level) => Err(level), None => Ok(()) }
            }
            // `checked_output` with `carry` set succeeds exactly when the level
            // is well formed and its output alphabet equals its arrivals'; the
            // next arrivals do not depend on `carry`.
            fn promotable_levels(&self, floorplan: &$crate::core::floorplan::Floorplan<AdapterKey, HasherKey>, mut arrivals: Layer) -> alloc::vec::Vec<bool> {
                let d = floorplan.depth();
                let mut promotable = alloc::vec![false; d];
                let mut level = d;
                let mut well_formed = true;
                while level > 0 && well_formed {
                    level -= 1;
                    let (adapter, hasher) = floorplan.levels()[level];
                    match checked_output(adapter, hasher, &arrivals, true) {
                        Some(next) => {
                            promotable[level] = true;
                            arrivals = next;
                        }
                        None => match checked_output(adapter, hasher, &arrivals, false) {
                            Some(next) => arrivals = next,
                            None => well_formed = false,
                        },
                    }
                }
                promotable
            }
            // A well-formed tree reaches each hasher only with its adapter's
            // alphabet. `unwrap` rather than `expect`: a message string
            // becomes Aeneas's `toStr`, whose length proof uses `native_decide`.
            #[allow(clippy::unwrap_used, reason = "well-formed layers always reach their adapter and hasher")]
            fn adapt_and_hash_range(&self, adapter: AdapterKey, hasher: HasherKey, arrivals: &Layer, range: core::ops::Range<usize>, separator: &$crate::Separator<'_, $sep>) -> Layer {
                let input = arrivals.slice(range);
                match hasher {
                    $( HasherKey::$hasher => hash_input(self, adapter, &self.$hasher, input, separator)
                        .unwrap().into(), )+
                }
            }
        }
    };
}

/*
    THE MACRO: Given the protocol's hashers and adapters, writes a module:
    - `Collection`: one struct holding every member, with `new` and accessors
    - `HasherKey`, `AdapterKey`: one variant per member
    - `Layer`: one variant per declared alphabet — the erased layer
    - the impl of LayerBackend for `Collection`

    const SEP_LEN_BYTES: usize = 83;

    crate::layer_collections! {
        pub(crate) mod test_collections<SEP_LEN_BYTES> {
            alphabets { Bytes32: [u8; 32] }
            hashers { sha256x2: Sha256x2, sha256x3: Sha256x3 }
            adapters {}
        }
    }

    Nothing declares which adapter feeds which hasher. Each alphabet is named
    once; associated input/output types select it. A wrong alphabet is
    rejected before either member runs.

    One name per invocation, everything else relative to it, so any number of
    collections can share a module. Member names must be distinct across the
    two lists. `Identity` is reserved as a built-in adapter key; it bypasses
    adaptation and sends the arrivals directly to the hasher.

    Collection wiring lives here; `borrow_layer_as_slice.rs` turns a `Layer`
    back into the typed slices these bodies call the tree algorithms with.
    -z-tech
*/

#[macro_export]
macro_rules! layer_collections {
    (
        $(#[$meta:meta])*
        $vis:vis mod $name:ident < $sep_len_bytes:ident > {
            alphabets { $( $alphabet:ident : $alphabet_ty:ty ),+ $(,)? }
            hashers { $( $hasher:ident : $hasher_ty:ty ),+ $(,)? }
            adapters { $( $adapter:ident : $adapter_ty:ty ),* $(,)? }
        }
    ) => {
        // Items are `pub` so the module's own visibility is the collection's;
        // the member types may be narrower, which is the caller's business.
        #[allow(unreachable_pub, private_interfaces, private_bounds)]
        $vis mod $name {
            #[allow(unused_imports)]
            use super::*;

            $crate::__collection_struct! {
                $(#[$meta])*
                hashers { $( $hasher : $hasher_ty ),+ }
                adapters { $( $adapter : $adapter_ty ),* }
            }

            $crate::__collection_keys! {
                hashers { $( $hasher ),+ }
                adapters { $( $adapter ),* }
            }

            $crate::__collection_layers! {
                alphabets { $( $alphabet : $alphabet_ty ),+ }
            }

            $crate::__collection_borrow_layer_as_slice! {
                $ alphabets { $( $alphabet : $alphabet_ty ),+ }
            }

            $crate::__collection_impl! {
                sep $sep_len_bytes
                alphabets { $( $alphabet : $alphabet_ty ),+ }
                hashers { $( $hasher : $hasher_ty ),+ }
                adapters { $( $adapter : $adapter_ty ),* }
            }
        }
    };
}
