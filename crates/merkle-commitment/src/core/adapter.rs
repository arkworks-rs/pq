// adapts an entire layer
pub trait LayerAdapter {
    type Input: ?Sized;
    type Output;
    fn adapt_layer(&self, input: &Self::Input) -> Self::Output;
}

#[cfg(test)]
#[allow(unexpected_cfgs)]
pub(crate) mod tests {
    use super::LayerAdapter;
    use alloc::{vec, vec::Vec};
    pub(crate) use crate::tests::fields::BinaryField128;

    pub(crate) struct BytesToBinaryField128Adapter;
    impl LayerAdapter for BytesToBinaryField128Adapter {
        type Input = [[u8; 16]];
        type Output = Vec<BinaryField128>;
        fn adapt_layer(&self, input: &[[u8; 16]]) -> Vec<BinaryField128> {
            input
                .iter() // ::from_bytes
                .map(|bytes| BinaryField128::from_bytes(bytes).unwrap())
                .collect()
        }
    }

    pub(crate) struct BinaryField128ToBytesAdapter;
    impl LayerAdapter for BinaryField128ToBytesAdapter {
        type Input = [BinaryField128];
        type Output = Vec<[u8; 16]>;
        fn adapt_layer(&self, input: &[BinaryField128]) -> Vec<[u8; 16]> {
            input.iter().map(|value| value.to_bytes()).collect()
        }
    }

    #[test]
    fn sanity_bytes_to_binary_field() {
        let bytes = [
            0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128.to_be_bytes(),
            0xfedc_ba98_7654_3210_0123_4567_89ab_cdefu128.to_be_bytes(),
        ];

        assert_eq!(
            BytesToBinaryField128Adapter.adapt_layer(&bytes),
            vec![
                BinaryField128::new(0x0123_4567_89ab_cdef_fedc_ba98_7654_3210),
                BinaryField128::new(0xfedc_ba98_7654_3210_0123_4567_89ab_cdef),
            ]
        );

        let empty: [[u8; 16]; 0] = [];
        assert!(BytesToBinaryField128Adapter.adapt_layer(&empty).is_empty());
    }

    #[test]
    fn sanity_binary_field_to_bytes() {
        let field_elements = [
            BinaryField128::new(0x0123_4567_89ab_cdef_fedc_ba98_7654_3210),
            BinaryField128::new(0xfedc_ba98_7654_3210_0123_4567_89ab_cdef),
        ];

        assert_eq!(
            BinaryField128ToBytesAdapter.adapt_layer(&field_elements),
            vec![
                0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128.to_be_bytes(),
                0xfedc_ba98_7654_3210_0123_4567_89ab_cdefu128.to_be_bytes(),
            ]
        );

        let empty: [BinaryField128; 0] = [];
        assert!(BinaryField128ToBytesAdapter.adapt_layer(&empty).is_empty());
    }
}
