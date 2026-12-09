/* Turning the generated `Layer` enum back into typed slices.

   `Layer` has one variant per declared alphabet, so every path from an erased
   layer to a concrete `&[T]` is a match over variants that do not exist until
   `layer_collections!` expands. The element type differs per arm, so nothing
   can return the slice: the body has to run inside the arm. These two forms
   write that match once. */

#[doc(hidden)]
#[macro_export]
macro_rules! __collection_borrow_layer_as_slice {
    // `$d` carries a literal `$` so the emitted macros can bind their own
    // metavariables inside this one's expansion.
    ($d:tt alphabets { $( $alphabet:ident : $alphabet_ty:ty ),+ $(,)? }) => {
        /// Selects the slice inside a layer whose alphabet is `Self`.
        trait LayerInput {
            fn borrow_layer<'a>(layer: LayerRef<'a>) -> Option<&'a Self>;
        }
        $(
            impl LayerInput for [$alphabet_ty] {
                fn borrow_layer<'a>(layer: LayerRef<'a>) -> Option<&'a Self> {
                    #[allow(unreachable_patterns)]
                    match layer { LayerRef::$alphabet(v) => Some(v), _ => None }
                }
            }
        )+

        /// Run the body on the slice inside one layer, whatever its alphabet.
        macro_rules! borrow_layer_as_slice {
            ($d layer:expr, |$d values:ident| $d body:expr) => {
                match $d layer { $( LayerRef::$alphabet($d values) => $d body, )+ }
            };
        }

        /// Borrow a layer as the same alphabet as `witness`, `None` if it differs.
        /// Lets an arm that has a slice but no name for its element type ask
        /// whether a second layer carries that same alphabet.
        #[allow(dead_code)]
        fn borrow_layer_as_slice_like<'a, T>(witness: &[T], layer: LayerRef<'a>) -> Option<&'a [T]>
        where
            [T]: LayerInput,
        {
            let _ = witness;
            <[T] as LayerInput>::borrow_layer(layer)
        }

        /// Run the body on two layers that share an alphabet, else `otherwise`.
        macro_rules! borrow_layers_as_slices {
            ($d a:expr, $d b:expr, |$d x:ident, $d y:ident| $d body:expr, else $d otherwise:expr) => {{
                #[allow(unreachable_patterns)]
                match ($d a, $d b) {
                    $( (LayerRef::$alphabet($d x), LayerRef::$alphabet($d y)) => $d body, )+
                    _ => $d otherwise,
                }
            }};
        }
    };
}
