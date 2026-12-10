use crate::BatchCompression;
use fips_180_4::{DIGEST_BYTES, INITIAL_HASH_VALUE, MESSAGE_BLOCK_BYTES};

#[cfg(not(hax))]
mod batch;
mod fips_180_4;

// We checked in OpenVM                                           instr.  trace cells
// HEAD 577db6 Sha256FixedInputCompression<128> (hand-unrolled, padded)	15,299	1,409,260
// thisfile Sha256<128> (loop, padded)	                                15,299	1,409,260
// thisfile Sha256CompressionChain<128>	                                10,196	939,681

// The honest to digest == SHA-256(input), SHA-256. More expensive than below.
#[derive(Clone, Copy, Debug, Default)]
pub struct Sha256<const INPUT_BYTES: usize>;
impl<const INPUT_BYTES: usize> BatchCompression<INPUT_BYTES, DIGEST_BYTES> for Sha256<INPUT_BYTES> {
    const PRIMITIVE_CALLS: usize = INPUT_BYTES / MESSAGE_BLOCK_BYTES + 1;
    #[allow(
        clippy::unwrap_used,
        reason = "a chunks_exact(64) item always converts to [u8; 64]"
    )]
    #[allow(
        clippy::chunks_exact_to_as_chunks,
        reason = "kept in the form the Lean extraction models"
    )]
    fn compress(&self, input: &[u8; INPUT_BYTES]) -> [u8; DIGEST_BYTES] {
        // final block must be <= 55 bytes of data in order to
        // fit marker 0x80 (FIPS 180-4 §5.1.1) and 8 bytes indicating len
        const { assert!(INPUT_BYTES % MESSAGE_BLOCK_BYTES <= 55) };
        // setup
        let mut state = INITIAL_HASH_VALUE;
        // compress the full blocks
        let mut full_blocks = input.chunks_exact(MESSAGE_BLOCK_BYTES);
        for block in &mut full_blocks {
            fips_180_4::compress_block(&mut state, block.try_into().unwrap());
        }
        // do the FIPS 180-4 final block stuff
        let final_block = fips_180_4::final_block(full_blocks.remainder(), INPUT_BYTES);
        // compress one last time
        fips_180_4::compress_block(&mut state, &final_block);
        // get digest
        fips_180_4::digest_bytes_from_hash_value(state)
    }

    /// Eight inputs at a time through the portable batched compression.
    #[cfg(not(hax))]
    fn compress_many(&self, inputs: &[[u8; INPUT_BYTES]], outputs: &mut [[u8; DIGEST_BYTES]]) {
        assert_eq!(inputs.len(), outputs.len());
        let done = batch::chain_batched(&INITIAL_HASH_VALUE, 0, true, inputs, outputs);
        for index in done..inputs.len() {
            outputs[index] = self.compress(&inputs[index]);
        }
    }
}

// for multiples of 64 bytes this is ~30% less expensive
#[derive(Clone, Copy, Debug, Default)]
pub struct Sha256CompressionChain<const INPUT_BYTES: usize>;
impl<const INPUT_BYTES: usize> BatchCompression<INPUT_BYTES, DIGEST_BYTES>
    for Sha256CompressionChain<INPUT_BYTES>
{
    const PRIMITIVE_CALLS: usize = INPUT_BYTES / MESSAGE_BLOCK_BYTES;
    #[allow(
        clippy::unwrap_used,
        reason = "a chunks_exact(64) item always converts to [u8; 64]"
    )]
    #[allow(
        clippy::chunks_exact_to_as_chunks,
        clippy::manual_is_multiple_of,
        reason = "kept in the form the Lean extraction models"
    )]
    fn compress(&self, input: &[u8; INPUT_BYTES]) -> [u8; DIGEST_BYTES] {
        // only positive multiples of 64 allowed
        const { assert!(INPUT_BYTES != 0 && INPUT_BYTES % MESSAGE_BLOCK_BYTES == 0) };
        let mut state = INITIAL_HASH_VALUE;
        for block in input.chunks_exact(MESSAGE_BLOCK_BYTES) {
            fips_180_4::compress_block(&mut state, block.try_into().unwrap());
        }
        fips_180_4::digest_bytes_from_hash_value(state)
    }

    /// Eight inputs at a time through the portable batched compression.
    #[cfg(not(hax))]
    fn compress_many(&self, inputs: &[[u8; INPUT_BYTES]], outputs: &mut [[u8; DIGEST_BYTES]]) {
        assert_eq!(inputs.len(), outputs.len());
        let done = batch::chain_batched(&INITIAL_HASH_VALUE, 0, false, inputs, outputs);
        for index in done..inputs.len() {
            outputs[index] = self.compress(&inputs[index]);
        }
    }
}

/// SHA-256 of inputs that all begin with one 64-byte block: the state after
/// that block is computed once, so each input costs one compression fewer
/// than [`Sha256`]. `compress(input) == SHA-256(input)` for every input that
/// begins with the prefix; any other input panics.
#[derive(Clone, Copy, Debug)]
pub struct Sha256SharedPrefix<const INPUT_BYTES: usize> {
    prefix: [u8; MESSAGE_BLOCK_BYTES],
    state: [u32; 8],
}

impl<const INPUT_BYTES: usize> Sha256SharedPrefix<INPUT_BYTES> {
    pub fn new(prefix: &[u8; MESSAGE_BLOCK_BYTES]) -> Self {
        let mut state = INITIAL_HASH_VALUE;
        fips_180_4::compress_block(&mut state, prefix);
        Self {
            prefix: *prefix,
            state,
        }
    }
}

impl<const INPUT_BYTES: usize> BatchCompression<INPUT_BYTES, DIGEST_BYTES>
    for Sha256SharedPrefix<INPUT_BYTES>
{
    const PRIMITIVE_CALLS: usize = INPUT_BYTES / MESSAGE_BLOCK_BYTES;
    #[allow(
        clippy::unwrap_used,
        reason = "a chunks_exact(64) item always converts to [u8; 64]"
    )]
    #[allow(
        clippy::chunks_exact_to_as_chunks,
        reason = "kept in the form the Lean extraction models"
    )]
    fn compress(&self, input: &[u8; INPUT_BYTES]) -> [u8; DIGEST_BYTES] {
        // as for `Sha256`, plus room for the prefix block
        const { assert!(INPUT_BYTES >= MESSAGE_BLOCK_BYTES && INPUT_BYTES % MESSAGE_BLOCK_BYTES <= 55) };
        assert!(
            input[..MESSAGE_BLOCK_BYTES] == self.prefix,
            "input does not begin with the prefix"
        );
        let mut state = self.state;
        let mut full_blocks = input[MESSAGE_BLOCK_BYTES..].chunks_exact(MESSAGE_BLOCK_BYTES);
        for block in &mut full_blocks {
            fips_180_4::compress_block(&mut state, block.try_into().unwrap());
        }
        let final_block = fips_180_4::final_block(full_blocks.remainder(), INPUT_BYTES);
        fips_180_4::compress_block(&mut state, &final_block);
        fips_180_4::digest_bytes_from_hash_value(state)
    }

    /// Eight inputs at a time through the portable batched compression.
    #[cfg(not(hax))]
    fn compress_many(&self, inputs: &[[u8; INPUT_BYTES]], outputs: &mut [[u8; DIGEST_BYTES]]) {
        assert_eq!(inputs.len(), outputs.len());
        for input in inputs {
            assert!(
                input[..MESSAGE_BLOCK_BYTES] == self.prefix,
                "input does not begin with the prefix"
            );
        }
        let done = batch::chain_batched(&self.state, MESSAGE_BLOCK_BYTES, true, inputs, outputs);
        for index in done..inputs.len() {
            outputs[index] = self.compress(&inputs[index]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::block_api::compress256;
    use sha2::{Digest, Sha256 as RustCryptoSha256};

    #[test]
    fn sanity_sha256() {
        fn digest_matches_rust_crypto<const N: usize>(expected_calls: usize) {
            let input: [u8; N] = core::array::from_fn(|index| index as u8);
            assert_eq!(Sha256::<N>::PRIMITIVE_CALLS, expected_calls);
            assert_eq!(
                Sha256::<N>.compress(&input)[..],
                RustCryptoSha256::digest(input)[..],
            );
        }

        digest_matches_rust_crypto::<55>(1);
        digest_matches_rust_crypto::<96>(2);
        digest_matches_rust_crypto::<128>(3);
        digest_matches_rust_crypto::<192>(4);
    }

    #[test]
    fn shared_prefix_is_plain_sha256() {
        fn check<const N: usize>() {
            let input: [u8; N] = core::array::from_fn(|index| (index as u8).wrapping_mul(7));
            let hasher = Sha256SharedPrefix::<N>::new(input[..64].try_into().unwrap());
            assert_eq!(
                hasher.compress(&input)[..],
                RustCryptoSha256::digest(input)[..]
            );
            assert_eq!(
                Sha256SharedPrefix::<N>::PRIMITIVE_CALLS + 1,
                Sha256::<N>::PRIMITIVE_CALLS
            );
            let mut out = [[0u8; 32]; 3];
            hasher.compress_many(&[input; 3], &mut out);
            assert_eq!(out, [Sha256::<N>.compress(&input); 3]);
        }
        check::<64>();
        check::<83>();
        check::<147>();
        check::<179>();
        check::<339>();
    }

    #[test]
    #[should_panic(expected = "does not begin with the prefix")]
    fn shared_prefix_rejects_another_prefix() {
        let _ = Sha256SharedPrefix::<147>::new(&[1; 64]).compress(&[2; 147]);
    }

    #[test]
    #[allow(
        clippy::chunks_exact_to_as_chunks,
        reason = "kept in the form the Lean extraction models"
    )]
    fn sanity_sha256_chain() {
        let input: [u8; 128] = core::array::from_fn(|index| index as u8);
        let mut state = INITIAL_HASH_VALUE;
        for block in input.chunks_exact(MESSAGE_BLOCK_BYTES) {
            compress256(&mut state, &[block.try_into().unwrap()]);
        }

        assert_eq!(Sha256CompressionChain::<128>::PRIMITIVE_CALLS, 2);
        assert_eq!(
            Sha256CompressionChain::<128>.compress(&input),
            fips_180_4::digest_bytes_from_hash_value(state),
        );
    }
}
