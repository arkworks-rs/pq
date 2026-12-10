//! FIPS 180-4 compression of `W` independent blocks at once, in portable
//! code: `fips_180_4::compress_block` line by line, with every 32-bit word
//! replaced by `[u32; W]` (lane `l` of each word belongs to input `l`) and
//! every operation written as a loop over the lanes, which the compiler
//! vectorises. No intrinsics and no `unsafe`.
//!
//! Not part of the Lean extraction: callers use it only under `cfg(not(hax))`.
#![allow(
    clippy::needless_range_loop,
    reason = "indexed loops mirror fips_180_4.rs line by line"
)]

use super::fips_180_4::{self, ROUND_CONSTANTS};

/// Lanes per batch.
pub(crate) const LANES: usize = 8;

#[inline(always)]
fn rotr<const W: usize>(x: &[u32; W], n: u32) -> [u32; W] {
    let mut out = [0u32; W];
    for lane in 0..W {
        out[lane] = x[lane].rotate_right(n);
    }
    out
}

#[inline(always)]
fn shr<const W: usize>(x: &[u32; W], n: u32) -> [u32; W] {
    let mut out = [0u32; W];
    for lane in 0..W {
        out[lane] = x[lane] >> n;
    }
    out
}

#[inline(always)]
fn xor3<const W: usize>(a: &[u32; W], b: &[u32; W], c: &[u32; W]) -> [u32; W] {
    let mut out = [0u32; W];
    for lane in 0..W {
        out[lane] = a[lane] ^ b[lane] ^ c[lane];
    }
    out
}

#[inline(always)]
fn add<const W: usize>(a: &[u32; W], b: &[u32; W]) -> [u32; W] {
    let mut out = [0u32; W];
    for lane in 0..W {
        out[lane] = a[lane].wrapping_add(b[lane]);
    }
    out
}

/// `compress_block` on each lane: `state[w][l]` is word `w` of the state of
/// input `l`, `block[w][l]` word `w` of its message block.
pub(crate) fn compress_block_batch<const W: usize>(
    state: &mut [[u32; W]; 8],
    block: &[[u32; W]; 16],
) {
    let mut schedule = [[0u32; W]; 64];
    schedule[..16].copy_from_slice(block);
    for index in 16..64 {
        let w15 = schedule[index - 15];
        let w2 = schedule[index - 2];
        let small_sigma_0 = xor3(&rotr(&w15, 7), &rotr(&w15, 18), &shr(&w15, 3));
        let small_sigma_1 = xor3(&rotr(&w2, 17), &rotr(&w2, 19), &shr(&w2, 10));
        schedule[index] = add(
            &add(&schedule[index - 16], &small_sigma_0),
            &add(&schedule[index - 7], &small_sigma_1),
        );
    }

    let mut working = *state;
    for index in 0..64 {
        let e = working[4];
        let a = working[0];
        let big_sigma_1 = xor3(&rotr(&e, 6), &rotr(&e, 11), &rotr(&e, 25));
        let mut choose = [0u32; W];
        let mut majority = [0u32; W];
        for lane in 0..W {
            choose[lane] = (e[lane] & working[5][lane]) ^ (!e[lane] & working[6][lane]);
            majority[lane] = (a[lane] & working[1][lane])
                ^ (a[lane] & working[2][lane])
                ^ (working[1][lane] & working[2][lane]);
        }
        let mut temporary_1 = add(
            &add(&working[7], &big_sigma_1),
            &add(&choose, &schedule[index]),
        );
        for lane in 0..W {
            temporary_1[lane] = temporary_1[lane].wrapping_add(ROUND_CONSTANTS[index]);
        }
        let big_sigma_0 = xor3(&rotr(&a, 2), &rotr(&a, 13), &rotr(&a, 22));
        let temporary_2 = add(&big_sigma_0, &majority);

        working[7] = working[6];
        working[6] = working[5];
        working[5] = working[4];
        working[4] = add(&working[3], &temporary_1);
        working[3] = working[2];
        working[2] = working[1];
        working[1] = working[0];
        working[0] = add(&temporary_1, &temporary_2);
    }

    for index in 0..8 {
        state[index] = add(&state[index], &working[index]);
    }
}

#[inline(always)]
fn word(bytes: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

/// SHA-256 state chaining over equal-length inputs, `LANES` at a time.
///
/// Each input is absorbed from byte `start` on, starting from `initial`: its
/// whole 64-byte blocks, then, if `pad`, the FIPS 180-4 final block for a
/// message of `N` bytes. Writes `outputs[i]` for the first
/// `LANES * (inputs.len() / LANES)` inputs and returns how many it wrote.
pub(crate) fn chain_batched<const N: usize>(
    initial: &[u32; 8],
    start: usize,
    pad: bool,
    inputs: &[[u8; N]],
    outputs: &mut [[u8; 32]],
) -> usize {
    let whole = (N - start) / fips_180_4::MESSAGE_BLOCK_BYTES;
    let tail = start + whole * fips_180_4::MESSAGE_BLOCK_BYTES;
    let batches = inputs.len() / LANES;
    for batch in 0..batches {
        let first = batch * LANES;
        let mut state = [[0u32; LANES]; 8];
        for w in 0..8 {
            state[w] = [initial[w]; LANES];
        }
        let mut block = [[0u32; LANES]; 16];
        for b in 0..whole {
            let offset = start + b * fips_180_4::MESSAGE_BLOCK_BYTES;
            for lane in 0..LANES {
                let input = &inputs[first + lane];
                for w in 0..16 {
                    block[w][lane] = word(input, offset + 4 * w);
                }
            }
            compress_block_batch(&mut state, &block);
        }
        if pad {
            for lane in 0..LANES {
                let last = fips_180_4::final_block(&inputs[first + lane][tail..], N);
                for w in 0..16 {
                    block[w][lane] = word(&last, 4 * w);
                }
            }
            compress_block_batch(&mut state, &block);
        }
        for lane in 0..LANES {
            let mut words = [0u32; 8];
            for w in 0..8 {
                words[w] = state[w][lane];
            }
            outputs[first + lane] = fips_180_4::digest_bytes_from_hash_value(words);
        }
    }
    batches * LANES
}

#[cfg(test)]
mod tests {
    extern crate std;
    use crate::{BatchCompression, Sha256, Sha256CompressionChain, Sha256SharedPrefix};
    use sha2::{Digest, Sha256 as RustCryptoSha256};
    use std::{vec, vec::Vec};

    const PREFIX: [u8; 64] = [0x5a; 64];

    fn inputs<const N: usize>(count: usize, shared_prefix: bool) -> Vec<[u8; N]> {
        (0..count)
            .map(|i| {
                core::array::from_fn(|b| {
                    if shared_prefix && b < 64 {
                        PREFIX[b]
                    } else {
                        (i * 131 + b * 7 + 1) as u8
                    }
                })
            })
            .collect()
    }

    fn check<const N: usize, H: BatchCompression<N, 32>>(hasher: &H, shared_prefix: bool) {
        for count in 0..=33 {
            let inputs = inputs::<N>(count, shared_prefix);
            let mut batched = vec![[0u8; 32]; count];
            hasher.compress_many(&inputs, &mut batched);
            for (input, digest) in inputs.iter().zip(&batched) {
                assert_eq!(*digest, hasher.compress(input), "N = {N}, count = {count}");
            }
        }
    }

    fn check_is_sha256<const N: usize, H: BatchCompression<N, 32>>(
        hasher: &H,
        shared_prefix: bool,
    ) {
        check(hasher, shared_prefix);
        let inputs = inputs::<N>(17, shared_prefix);
        let mut batched = vec![[0u8; 32]; 17];
        hasher.compress_many(&inputs, &mut batched);
        for (input, digest) in inputs.iter().zip(&batched) {
            assert_eq!(digest[..], RustCryptoSha256::digest(input)[..], "N = {N}");
        }
    }

    #[test]
    fn batched_sha256_matches_scalar_and_sha2() {
        check_is_sha256::<64, _>(&Sha256::<64>, false);
        check_is_sha256::<115, _>(&Sha256::<115>, false);
        check_is_sha256::<128, _>(&Sha256::<128>, false);
        check_is_sha256::<147, _>(&Sha256::<147>, false);
        check_is_sha256::<179, _>(&Sha256::<179>, false);
        check_is_sha256::<211, _>(&Sha256::<211>, false);
        check_is_sha256::<339, _>(&Sha256::<339>, false);
    }

    #[test]
    fn batched_shared_prefix_matches_scalar_and_sha2() {
        check_is_sha256::<64, _>(&Sha256SharedPrefix::<64>::new(&PREFIX), true);
        check_is_sha256::<115, _>(&Sha256SharedPrefix::<115>::new(&PREFIX), true);
        check_is_sha256::<128, _>(&Sha256SharedPrefix::<128>::new(&PREFIX), true);
        check_is_sha256::<147, _>(&Sha256SharedPrefix::<147>::new(&PREFIX), true);
        check_is_sha256::<179, _>(&Sha256SharedPrefix::<179>::new(&PREFIX), true);
        check_is_sha256::<211, _>(&Sha256SharedPrefix::<211>::new(&PREFIX), true);
        check_is_sha256::<339, _>(&Sha256SharedPrefix::<339>::new(&PREFIX), true);
    }

    /// The chain is not SHA-256 (no final block), so it is checked against
    /// its own scalar path only.
    #[test]
    fn batched_compression_chain_matches_scalar() {
        check::<64, _>(&Sha256CompressionChain::<64>, false);
        check::<128, _>(&Sha256CompressionChain::<128>, false);
    }

    #[test]
    #[should_panic(expected = "input does not begin with the prefix")]
    fn batched_shared_prefix_still_rejects_another_prefix() {
        let mut inputs = inputs::<147>(9, true);
        inputs[8][0] ^= 1;
        let mut out = vec![[0u8; 32]; 9];
        Sha256SharedPrefix::<147>::new(&PREFIX).compress_many(&inputs, &mut out);
    }
}
