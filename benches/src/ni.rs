//! Four interleaved SHA-256 streams on SHA-NI, resumed from the state after
//! the constant `pid ‖ sid` block. Digests equal plain SHA-256 of the full
//! vertex encoding.

use crate::{Digest, SEP};
use ark_mc::{InternalLayerHasher, Separator};
use core::arch::x86_64::*;
use core::marker::PhantomData;

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];
const IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

#[derive(Clone, Copy)]
struct State {
    abef: __m128i,
    cdgh: __m128i,
}

impl State {
    #[inline(always)]
    fn iv() -> Self {
        let [a, b, c, d, e, f, g, h] = IV.map(|w| w as i32);
        // SAFETY: SSE2 is part of the x86_64 baseline.
        unsafe {
            Self {
                abef: _mm_set_epi32(a, b, e, f),
                cdgh: _mm_set_epi32(c, d, g, h),
            }
        }
    }

    #[inline(always)]
    fn digest(self) -> Digest {
        let mut feba = [0u32; 4];
        let mut hgdc = [0u32; 4];
        // SAFETY: both destinations are 16 writable bytes.
        unsafe {
            _mm_storeu_si128(feba.as_mut_ptr().cast(), self.abef);
            _mm_storeu_si128(hgdc.as_mut_ptr().cast(), self.cdgh);
        }
        let words = [feba[3], feba[2], hgdc[3], hgdc[2], feba[1], feba[0], hgdc[1], hgdc[0]];
        let mut out = [0u8; 32];
        for (chunk, word) in out.chunks_exact_mut(4).zip(words) {
            chunk.copy_from_slice(&word.to_be_bytes());
        }
        out
    }
}

/// One compression for each of `L` independent states.
///
/// # Safety
/// Every pointer must be valid for 64 bytes of reads.
#[inline(always)]
unsafe fn compress<const L: usize>(states: &mut [State; L], blocks: [*const u8; L]) {
    unsafe {
        let swap = _mm_set_epi64x(0x0c0d_0e0f_0809_0a0bu64 as i64, 0x0405_0607_0001_0203u64 as i64);
        let mut w = [[_mm_setzero_si128(); 4]; L];
        for l in 0..L {
            for i in 0..4 {
                w[l][i] = _mm_shuffle_epi8(_mm_loadu_si128(blocks[l].add(16 * i).cast()), swap);
            }
        }
        let saved = *states;
        for g in 0..16 {
            let k = _mm_loadu_si128(K.as_ptr().add(4 * g).cast());
            for l in 0..L {
                let m = if g < 4 {
                    w[l][g]
                } else {
                    let (w0, w1, w2, w3) =
                        (w[l][g % 4], w[l][(g + 1) % 4], w[l][(g + 2) % 4], w[l][(g + 3) % 4]);
                    let t = _mm_add_epi32(_mm_sha256msg1_epu32(w0, w1), _mm_alignr_epi8(w3, w2, 4));
                    let n = _mm_sha256msg2_epu32(t, w3);
                    w[l][g % 4] = n;
                    n
                };
                let wk = _mm_add_epi32(m, k);
                let s = &mut states[l];
                s.cdgh = _mm_sha256rnds2_epu32(s.cdgh, s.abef, wk);
                s.abef = _mm_sha256rnds2_epu32(s.abef, s.cdgh, _mm_shuffle_epi32(wk, 0x0e));
            }
        }
        for l in 0..L {
            states[l].abef = _mm_add_epi32(states[l].abef, saved[l].abef);
            states[l].cdgh = _mm_add_epi32(states[l].cdgh, saved[l].cdgh);
        }
    }
}

const LANES: usize = 4;
const TAIL: usize = SEP - 64;
const MAX_TAIL_BLOCKS: usize = 5;

#[derive(Clone, Copy, Debug, Default)]
pub struct Ni<H, const ARITY: usize>(PhantomData<H>);

impl<H, const ARITY: usize> InternalLayerHasher<SEP> for Ni<H, ARITY> {
    type Input = [Digest];
    type Output = Vec<Digest>;
    fn arity(&self) -> usize {
        ARITY
    }
    fn hash_layer(&self, separator: &Separator<'_, SEP>, input: &[Digest]) -> Vec<Digest> {
        const { assert!(ARITY >= 1 && ARITY <= 8) }
        let tail_len = TAIL + 32 * ARITY;
        let blocks = (tail_len + 9).div_ceil(64);
        let bits = ((SEP + 32 * ARITY) as u64 * 8).to_be_bytes();

        let mut mid = [State::iv()];
        let first = separator.for_node(0, 1);
        // SAFETY: `first` holds 83 >= 64 bytes.
        unsafe { compress::<1>(&mut mid, [first.as_ptr()]) };

        let mut out = Vec::with_capacity(input.len().div_ceil(ARITY));
        for (group, nodes) in input.chunks(LANES * ARITY).enumerate() {
            let mut bufs = [[0u8; 64 * MAX_TAIL_BLOCKS]; LANES];
            let mut used = 0;
            for (lane, children) in nodes.chunks(ARITY).enumerate() {
                let sep = separator.for_node(group * LANES + lane, children.len());
                let buf = &mut bufs[lane];
                buf[..TAIL].copy_from_slice(&sep[64..]);
                buf[TAIL..TAIL + 32 * children.len()].copy_from_slice(children.as_flattened());
                buf[tail_len] = 0x80;
                buf[64 * blocks - 8..64 * blocks].copy_from_slice(&bits);
                used = lane + 1;
            }
            let mut states = [mid[0]; LANES];
            for b in 0..blocks {
                // SAFETY: every buffer holds 64 * MAX_TAIL_BLOCKS >= 64 * blocks bytes.
                unsafe {
                    compress::<LANES>(&mut states, core::array::from_fn(|l| bufs[l].as_ptr().add(64 * b)));
                }
            }
            out.extend(states[..used].iter().map(|s| s.digest()));
        }
        out
    }
}
