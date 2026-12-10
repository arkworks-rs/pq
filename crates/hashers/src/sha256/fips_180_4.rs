// The FIPS 180-4 primitive layer. All functions explicity provided by spec.
// spec: https://csrc.nist.gov/pubs/fips/180-4/upd1/final
// lean target: https://github.com/remix7531/fips-180-4-lean/tree/main
// same target as RustCrypto: https://docs.rs/sha2-fv/latest/sha2/

pub(crate) const MESSAGE_BLOCK_BYTES: usize = 64;
pub(crate) const DIGEST_BYTES: usize = 32;

pub(crate) const INITIAL_HASH_VALUE: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

pub(crate) const ROUND_CONSTANTS: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub(crate) fn compress_block(state: &mut [u32; 8], block: &[u8; MESSAGE_BLOCK_BYTES]) {
    let mut schedule = [0u32; 64];
    for index in 0..16 {
        schedule[index] = u32::from_be_bytes([
            block[4 * index],
            block[4 * index + 1],
            block[4 * index + 2],
            block[4 * index + 3],
        ]);
    }
    for index in 16..64 {
        let small_sigma_0 = schedule[index - 15].rotate_right(7)
            ^ schedule[index - 15].rotate_right(18)
            ^ (schedule[index - 15] >> 3);
        let small_sigma_1 = schedule[index - 2].rotate_right(17)
            ^ schedule[index - 2].rotate_right(19)
            ^ (schedule[index - 2] >> 10);
        schedule[index] = schedule[index - 16]
            .wrapping_add(small_sigma_0)
            .wrapping_add(schedule[index - 7])
            .wrapping_add(small_sigma_1);
    }

    let mut working = *state;
    for index in 0..64 {
        let e = working[4];
        let a = working[0];
        let big_sigma_1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let choose = (e & working[5]) ^ (!e & working[6]);
        let temporary_1 = working[7]
            .wrapping_add(big_sigma_1)
            .wrapping_add(choose)
            .wrapping_add(ROUND_CONSTANTS[index])
            .wrapping_add(schedule[index]);
        let big_sigma_0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let majority = (a & working[1]) ^ (a & working[2]) ^ (working[1] & working[2]);
        let temporary_2 = big_sigma_0.wrapping_add(majority);

        working[7] = working[6];
        working[6] = working[5];
        working[5] = working[4];
        working[4] = working[3].wrapping_add(temporary_1);
        working[3] = working[2];
        working[2] = working[1];
        working[1] = working[0];
        working[0] = temporary_1.wrapping_add(temporary_2);
    }

    for index in 0..8 {
        state[index] = state[index].wrapping_add(working[index]);
    }
}

// Compress the whole 64-byte blocks `first, first + 1, ...` of `input` into
// `state`, in order. Indexed rather than `chunks_exact` + `try_into`, whose
// Lean models the hax/Aeneas extraction lacks.
pub(crate) fn compress_whole_blocks(state: &mut [u32; 8], input: &[u8], first: usize) {
    let mut block = [0u8; MESSAGE_BLOCK_BYTES];
    for index in first..input.len() / MESSAGE_BLOCK_BYTES {
        block.copy_from_slice(
            &input[index * MESSAGE_BLOCK_BYTES..(index + 1) * MESSAGE_BLOCK_BYTES],
        );
        compress_block(state, &block);
    }
}

// the bytes of `input` after its last whole 64-byte block
pub(crate) fn after_whole_blocks(input: &[u8]) -> &[u8] {
    &input[input.len() / MESSAGE_BLOCK_BYTES * MESSAGE_BLOCK_BYTES..]
}

// the padded last block: message tail, the 0x80 bit, then the length in bits
pub(crate) fn final_block(message_tail: &[u8], message_bytes: usize) -> [u8; MESSAGE_BLOCK_BYTES] {
    assert!(
        message_tail.len() <= 55,
        "the final SHA-256 block must leave room for the length"
    );

    let mut block = [0; MESSAGE_BLOCK_BYTES];
    block[..message_tail.len()].copy_from_slice(message_tail);
    block[message_tail.len()] = 0x80;
    block[56..].copy_from_slice(&((message_bytes as u64) * 8).to_be_bytes());
    block
}

#[allow(
    clippy::chunks_exact_to_as_chunks,
    reason = "kept in the form the Lean extraction models"
)]
pub(crate) fn digest_bytes_from_hash_value(hash_value: [u32; 8]) -> [u8; DIGEST_BYTES] {
    let mut digest = [0; DIGEST_BYTES];
    for index in 0..8 {
        digest[4 * index..4 * index + 4].copy_from_slice(&hash_value[index].to_be_bytes());
    }
    digest
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::block_api::compress256;

    fn input<const N: usize>() -> [u8; N] {
        core::array::from_fn(|index| index as u8)
    }

    #[test]
    fn compresses_the_fips_abc_block() {
        let mut block = [0u8; MESSAGE_BLOCK_BYTES];
        block[..3].copy_from_slice(b"abc");
        block[3] = 0x80;
        block[63] = 24;

        let mut state = INITIAL_HASH_VALUE;
        compress_block(&mut state, &block);

        assert_eq!(
            state,
            [
                0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61,
                0xf20015ad,
            ]
        );
    }

    #[test]
    fn matches_upstream_raw_compression() {
        let blocks = [
            input::<MESSAGE_BLOCK_BYTES>(),
            core::array::from_fn(|index| (255 - index) as u8),
        ];
        let initial_states = [INITIAL_HASH_VALUE, [0; 8], [u32::MAX; 8]];

        for initial_state in initial_states {
            let mut actual = initial_state;
            let mut expected = initial_state;

            for block in blocks {
                compress_block(&mut actual, &block);
                compress256(&mut expected, &[block]);
            }

            assert_eq!(actual, expected);
        }
    }
}
