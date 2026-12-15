//! Keyed BLAKE3 on the SIMD kernels of the `blake3` crate, 16 inputs per call.
//!
//! Every input is a whole number of 64-byte blocks and at most one chunk
//! (1024 bytes), so each digest is the standard keyed BLAKE3 hash of that
//! input, truncated to `D` bytes: the digests of
//! `::ark_hashers::KeyedBlake3`.

use ::ark_hashers::BatchCompression;

const BLOCK: usize = 64;
const CHUNK: usize = 1024;
const KEYED_HASH: u8 = 1 << 4;
const CHUNK_START: u8 = 1 << 0;
const CHUNK_END: u8 = 1 << 1;
const ROOT: u8 = 1 << 3;
/// Inputs hashed per SIMD call.
const BATCH: usize = 16;

/// A BLAKE3 key for the keyed mode.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct KeyedBlake3 {
    key: [u32; 8],
}

/// The key may be secret, so it is not printed.
impl core::fmt::Debug for KeyedBlake3 {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("KeyedBlake3 { key: <redacted> }")
    }
}

/// `outs[i][..D] = wide[32 * i..][..D]`: the kernel's 32-byte outputs into
/// slots of `W < 32` bytes.
///
/// A slot that has a slot after it takes the whole 32-byte output in one
/// copy; the bytes that run over are the next slot's, and the next copy
/// replaces them.
#[inline(always)]
fn narrow<const D: usize, const W: usize>(wide: &[u8; 32 * BATCH], outs: &mut [[u8; W]]) {
    let n = outs.len();
    let flat = outs.as_flattened_mut();
    for (i, full) in wide.as_chunks::<32>().0[..n].iter().enumerate() {
        match flat.get_mut(i * W..i * W + 32) {
            Some(place) => place.copy_from_slice(full),
            None => flat[i * W..i * W + D].copy_from_slice(&full[..D]),
        }
    }
}

impl KeyedBlake3 {
    pub fn new(key: &::ark_hashers::KeyedBlake3) -> Self {
        Self { key: *key.words() }
    }
}

/// `compress(input) = BLAKE3-keyed(key, input)[..D]`.
impl<const E: usize, const D: usize> BatchCompression<E, D> for KeyedBlake3 {
    const PRIMITIVE_CALLS: usize = E / BLOCK;

    fn compress(&self, input: &[u8; E]) -> [u8; D] {
        let mut out = [[0u8; D]];
        self.compress_many(core::slice::from_ref(input), &mut out);
        out[0]
    }

    fn compress_many(&self, inputs: &[[u8; E]], outputs: &mut [[u8; D]]) {
        const {
            assert!(E.is_multiple_of(BLOCK) && E >= BLOCK && E <= CHUNK);
            assert!(D >= 1 && D <= 32);
        }
        assert_eq!(inputs.len(), outputs.len());
        let platform = blake3::platform::Platform::detect();
        let mut wide = [0u8; 32 * BATCH];
        for (ins, outs) in inputs.chunks(BATCH).zip(outputs.chunks_mut(BATCH)) {
            let n = ins.len();
            let refs: [&[u8; E]; BATCH] = core::array::from_fn(|lane| &ins[lane.min(n - 1)]);
            platform.hash_many(
                &refs[..n],
                &self.key,
                0,
                blake3::IncrementCounter::No,
                KEYED_HASH,
                CHUNK_START,
                CHUNK_END | ROOT,
                &mut wide[..32 * n],
            );
            for (digest, full) in outs.iter_mut().zip(wide.as_chunks::<32>().0) {
                digest.copy_from_slice(&full[..D]);
            }
        }
    }
}

impl KeyedBlake3 {
    /// Whether [`Self::compress_rows_with_tail`] finishes 16 rows per SIMD
    /// call on this machine (x86-64 with AVX-512F). Where it does not, it
    /// finishes them one at a time, and assembling the inputs for
    /// [`BatchCompression::compress_many`] is the faster way to the same
    /// digests.
    pub fn finishes_rows_wide() -> bool {
        #[cfg(target_arch = "x86_64")]
        return x86::wide_available();
        #[allow(unreachable_code)]
        false
    }

    /// As [`BatchCompression::compress_many`], into slots of `W >= D` bytes:
    /// `outputs[i][..D]` is the digest of `inputs[i]` and `outputs[i][D..]`
    /// is zero. A caller that keeps its digests in wider slots (28-byte
    /// digests in 32-byte slots, say) gets them written where they live.
    pub fn compress_many_into_slots<const E: usize, const D: usize, const W: usize>(
        &self,
        inputs: &[[u8; E]],
        outputs: &mut [[u8; W]],
    ) {
        const {
            assert!(E.is_multiple_of(BLOCK) && E >= BLOCK && E <= CHUNK);
            assert!(D >= 1 && D <= 32 && W >= D);
        }
        assert_eq!(inputs.len(), outputs.len());
        let platform = blake3::platform::Platform::detect();
        let mut wide = [0u8; 32 * BATCH];
        for (ins, outs) in inputs.chunks(BATCH).zip(outputs.chunks_mut(BATCH)) {
            let n = ins.len();
            let refs: [&[u8; E]; BATCH] = core::array::from_fn(|lane| &ins[lane.min(n - 1)]);
            // A 32-byte slot takes the kernel's whole output directly.
            let direct = W == 32;
            let target = if direct {
                outs.as_flattened_mut()
            } else {
                &mut wide[..32 * n]
            };
            platform.hash_many(
                &refs[..n],
                &self.key,
                0,
                blake3::IncrementCounter::No,
                KEYED_HASH,
                CHUNK_START,
                CHUNK_END | ROOT,
                target,
            );
            if !direct {
                narrow::<D, W>(&wide, outs);
            }
            for slot in outs.iter_mut() {
                slot[D..].fill(0);
            }
        }
    }

    /// `outputs[i][..D] = BLAKE3-keyed(key, rows[i] ‖ last_i)[..D]` and
    /// `outputs[i][D..] = 0`, where the last block is `last_i = heads[i] ‖
    /// 0… ‖ tag(i)`, 64 bytes. These are the digests
    /// [`Self::compress_many_into_slots`] gives the same bytes laid end to
    /// end, without assembling them: the row blocks are hashed where they
    /// lie, 16 rows per SIMD call, and each row's chaining value is then
    /// finished with its last block.
    ///
    /// `S` is a whole number of blocks, `S + 64` is at most one chunk, and
    /// `H <= 56`.
    pub fn compress_rows_with_tail<
        const S: usize,
        const H: usize,
        const D: usize,
        const W: usize,
    >(
        &self,
        rows: &[[u8; S]],
        heads: &[[u8; H]],
        tag: impl Fn(usize) -> [u8; 8],
        outputs: &mut [[u8; W]],
    ) {
        const {
            assert!(D >= 1 && D <= 32 && W >= D);
        }
        // Checked when called, not when instantiated: a caller generic over
        // the sizes may select this path only for those that fit.
        assert!(S.is_multiple_of(BLOCK) && S >= BLOCK && S + BLOCK <= CHUNK && H <= BLOCK - 8);
        assert!(rows.len() == outputs.len() && heads.len() == outputs.len());
        let platform = blake3::platform::Platform::detect();
        // The 16-byte quarters of a last block that can be nonzero: those of
        // the head, and the last, which holds the tag.
        #[cfg(target_arch = "x86_64")]
        let (wide_finish, live) = (
            Self::finishes_rows_wide(),
            ((1u8 << H.div_ceil(16)) - 1) | 0b1000,
        );
        // A 32-byte slot holds the chaining value while it is finished.
        let direct = W == 32;
        let mut wide = [0u8; 32 * BATCH];
        // The last blocks: the bytes between head and tag stay zero.
        let mut last = [[0u8; BLOCK]; BATCH];
        let mut done = 0;
        for ins in rows.chunks(BATCH) {
            let n = ins.len();
            let refs: [&[u8; S]; BATCH] = core::array::from_fn(|lane| &ins[lane.min(n - 1)]);
            for (lane, block) in last[..n].iter_mut().enumerate() {
                block[..H].copy_from_slice(&heads[done + lane]);
                block[BLOCK - 8..].copy_from_slice(&tag(done + lane));
            }
            // This batch's slots and everything after them.
            let ahead = &mut outputs.as_flattened_mut()[done * W..];
            // The chaining value after the row blocks: no CHUNK_END, no ROOT.
            let cvs = if direct {
                &mut ahead[..32 * n]
            } else {
                &mut wide[..32 * n]
            };
            platform.hash_many(
                &refs[..n],
                &self.key,
                0,
                blake3::IncrementCounter::No,
                KEYED_HASH,
                CHUNK_START,
                0,
                cvs,
            );
            #[cfg(target_arch = "x86_64")]
            // Whether the batch was finished 16 wide, and whether the digests
            // are in their slots already.
            let (finished, placed) = if wide_finish && n == BATCH {
                // A whole batch finishes into its slots when the bytes that
                // run over the last one are a later batch's.
                let reach = (BATCH - 1) * W + 32;
                let into_slots = direct || (W >= 16 && W < 32 && ahead.len() >= reach);
                // One pointer per buffer: reads and writes of the same buffer
                // go through it.
                let (slots, staged) = (ahead.as_mut_ptr(), wide.as_mut_ptr());
                let (from, to, stride) = match (direct, into_slots) {
                    (true, _) => (slots.cast_const(), slots, 32),
                    (false, true) => (staged.cast_const(), slots, W),
                    (false, false) => (staged.cast_const(), staged, 32),
                };
                // SAFETY: `finishes_rows_wide` found AVX-512F. `from` holds
                // the 16 chaining values, 512 bytes. `to` is `ahead`, at
                // least `15 * W + 32` bytes long, with a stride of `W >= 16`
                // (or of 32, in place); or it is `wide`, 512 bytes, in place.
                unsafe {
                    x86::finish16(from, &last, live, KEYED_HASH | CHUNK_END | ROOT, to, stride)
                };
                (true, into_slots)
            } else {
                (false, direct)
            };
            #[cfg(not(target_arch = "x86_64"))]
            let (finished, placed) = (false, direct);
            if !finished {
                let cvs = if direct {
                    &mut ahead[..32 * n]
                } else {
                    &mut wide[..32 * n]
                };
                for (cv_bytes, block) in cvs.as_chunks_mut::<32>().0.iter_mut().zip(&last) {
                    let (words, _) = cv_bytes.as_chunks_mut::<4>();
                    let mut cv: [u32; 8] = core::array::from_fn(|i| u32::from_le_bytes(words[i]));
                    platform.compress_in_place(
                        &mut cv,
                        block,
                        BLOCK as u8,
                        0,
                        KEYED_HASH | CHUNK_END | ROOT,
                    );
                    for (bytes, word) in words.iter_mut().zip(cv) {
                        *bytes = word.to_le_bytes();
                    }
                }
            }
            let outs = &mut outputs[done..done + n];
            if !placed {
                narrow::<D, W>(&wide, outs);
            }
            for slot in outs.iter_mut() {
                slot[D..].fill(0);
            }
            done += n;
        }
    }
}

#[cfg(target_arch = "x86_64")]
mod x86 {
    use core::arch::x86_64::*;

    const IV: [u32; 4] = [0x6A09_E667, 0xBB67_AE85, 0x3C6E_F372, 0xA54F_F53A];
    /// The message-word permutation between rounds (BLAKE3 paper, table 2).
    const PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

    pub(super) fn wide_available() -> bool {
        #[cfg(target_feature = "avx512f")]
        return true;
        #[cfg(all(feature = "std", not(target_feature = "avx512f")))]
        return std::is_x86_feature_detected!("avx512f");
        #[allow(unreachable_code)]
        false
    }

    #[inline]
    #[target_feature(enable = "avx512f")]
    fn g(v: &mut [__m512i; 16], a: usize, b: usize, c: usize, d: usize, x: __m512i, y: __m512i) {
        v[a] = _mm512_add_epi32(_mm512_add_epi32(v[a], v[b]), x);
        v[d] = _mm512_ror_epi32::<16>(_mm512_xor_si512(v[d], v[a]));
        v[c] = _mm512_add_epi32(v[c], v[d]);
        v[b] = _mm512_ror_epi32::<12>(_mm512_xor_si512(v[b], v[c]));
        v[a] = _mm512_add_epi32(_mm512_add_epi32(v[a], v[b]), y);
        v[d] = _mm512_ror_epi32::<8>(_mm512_xor_si512(v[d], v[a]));
        v[c] = _mm512_add_epi32(v[c], v[d]);
        v[b] = _mm512_ror_epi32::<7>(_mm512_xor_si512(v[b], v[c]));
    }

    /// The transpose of four vectors within each 128-bit quarter: with
    /// `x[i]` holding, in quarter `q`, the four words `a[4 q + i][0..4]`,
    /// the result `y[w]` holds, at word `4 q + i`, the word `a[4 q + i][w]`.
    /// It is its own inverse.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn transpose(x: [__m512i; 4]) -> [__m512i; 4] {
        let (t0, t1) = (
            _mm512_unpacklo_epi32(x[0], x[1]),
            _mm512_unpackhi_epi32(x[0], x[1]),
        );
        let (t2, t3) = (
            _mm512_unpacklo_epi32(x[2], x[3]),
            _mm512_unpackhi_epi32(x[2], x[3]),
        );
        [
            _mm512_unpacklo_epi64(t0, t2),
            _mm512_unpackhi_epi64(t0, t2),
            _mm512_unpacklo_epi64(t1, t3),
            _mm512_unpackhi_epi64(t1, t3),
        ]
    }

    /// Word columns of 16 rows: `y[w]` holds, at word `l`, the 4-byte word
    /// `w` of the 16 bytes at `base + l * stride`.
    ///
    /// # Safety
    /// Those 16 bytes are readable for every `l < 16`.
    #[inline]
    #[target_feature(enable = "avx512f")]
    unsafe fn columns(base: *const u8, stride: usize) -> [__m512i; 4] {
        // SAFETY: the caller's contract.
        let row = |l: usize| unsafe { _mm_loadu_si128(base.add(l * stride).cast()) };
        let lanes = |i: usize| {
            let v = _mm512_castsi128_si512(row(i));
            let v = _mm512_inserti32x4::<1>(v, row(4 + i));
            let v = _mm512_inserti32x4::<2>(v, row(8 + i));
            _mm512_inserti32x4::<3>(v, row(12 + i))
        };
        transpose([lanes(0), lanes(1), lanes(2), lanes(3)])
    }

    /// The inverse of [`columns`]: writes the 16 bytes at `base + l * stride`.
    ///
    /// # Safety
    /// Those 16 bytes are writable for every `l < 16`.
    #[inline]
    #[target_feature(enable = "avx512f")]
    unsafe fn store_columns(y: [__m512i; 4], base: *mut u8, stride: usize) {
        let x = transpose(y);
        for (i, lanes) in x.into_iter().enumerate() {
            let rows = [
                _mm512_castsi512_si128(lanes),
                _mm512_extracti32x4_epi32::<1>(lanes),
                _mm512_extracti32x4_epi32::<2>(lanes),
                _mm512_extracti32x4_epi32::<3>(lanes),
            ];
            for (q, row) in rows.into_iter().enumerate() {
                // SAFETY: the caller's contract, with `l = 4 q + i < 16`.
                unsafe { _mm_storeu_si128(base.add((4 * q + i) * stride).cast(), row) };
            }
        }
    }

    /// One BLAKE3 compression in each of 16 lanes: lane `l` compresses the
    /// 64-byte block `blocks[l]` (counter 0, `flags`) into the chaining value
    /// held as 32 little-endian bytes at `cvs + 32 l`, and writes the 32
    /// bytes of the result at `out + stride l`. Bit `q` of `live` is set if
    /// the 16-byte quarter `q` of some block can be nonzero; the other
    /// quarters are taken as zero and not read.
    ///
    /// With `16 <= stride < 32` lane `l`'s last `32 - stride` bytes land on
    /// lane `l + 1`'s place and are replaced by its first bytes: every lane
    /// keeps its first `stride` bytes, and `32 - stride` bytes after the
    /// last lane's are written too.
    ///
    /// # Safety
    /// The CPU must support AVX-512F; `cvs` is readable for 512 bytes;
    /// `out` is writable for `15 * stride + 32` bytes and `stride >= 16`;
    /// the two do not overlap unless `out == cvs` and `stride == 32`.
    #[target_feature(enable = "avx512f")]
    pub(super) unsafe fn finish16(
        cvs: *const u8,
        blocks: &[[u8; 64]; 16],
        live: u8,
        flags: u8,
        out: *mut u8,
        stride: usize,
    ) {
        let zero = _mm512_setzero_si512();
        let mut m = [zero; 16];
        for q in (0..4).filter(|q| live >> q & 1 == 1) {
            // SAFETY: quarter `q` of each of the 16 blocks, 64 bytes apart.
            let words = unsafe { columns(blocks.as_ptr().cast::<u8>().add(16 * q), 64) };
            m[4 * q..4 * q + 4].copy_from_slice(&words);
        }
        let mut v = [zero; 16];
        for half in 0..2 {
            // SAFETY: half `half` of each of the 16 chaining values, 32 bytes apart.
            let words = unsafe { columns(cvs.add(16 * half), 32) };
            v[4 * half..4 * half + 4].copy_from_slice(&words);
        }
        for w in 0..4 {
            v[8 + w] = _mm512_set1_epi32(IV[w] as i32);
        }
        // v[12], v[13]: the counter, zero. v[14]: the block length.
        v[14] = _mm512_set1_epi32(64);
        v[15] = _mm512_set1_epi32(i32::from(flags));
        let mut order: [usize; 16] = core::array::from_fn(|i| i);
        for _ in 0..7 {
            g(&mut v, 0, 4, 8, 12, m[order[0]], m[order[1]]);
            g(&mut v, 1, 5, 9, 13, m[order[2]], m[order[3]]);
            g(&mut v, 2, 6, 10, 14, m[order[4]], m[order[5]]);
            g(&mut v, 3, 7, 11, 15, m[order[6]], m[order[7]]);
            g(&mut v, 0, 5, 10, 15, m[order[8]], m[order[9]]);
            g(&mut v, 1, 6, 11, 12, m[order[10]], m[order[11]]);
            g(&mut v, 2, 7, 8, 13, m[order[12]], m[order[13]]);
            g(&mut v, 3, 4, 9, 14, m[order[14]], m[order[15]]);
            order = core::array::from_fn(|i| order[PERMUTATION[i]]);
        }
        // The second halves first: with a stride under 32 their ends run
        // into the next lane's first half, which is stored after.
        for half in [1, 0] {
            let words: [__m512i; 4] =
                core::array::from_fn(|w| _mm512_xor_si512(v[4 * half + w], v[4 * half + w + 8]));
            // SAFETY: half `half` of each lane's 32 bytes, `stride` apart,
            // inside what the caller made writable.
            unsafe { store_columns(words, out.add(16 * half), stride) };
        }
    }
}

#[cfg(test)]
mod tests {
    extern crate alloc;
    use super::KeyedBlake3;
    use ::ark_hashers::BatchCompression;
    use alloc::vec;

    #[test]
    fn debug_does_not_print_the_key() {
        let a = KeyedBlake3::new(&::ark_hashers::KeyedBlake3::new(&[1; 32]));
        let b = KeyedBlake3::new(&::ark_hashers::KeyedBlake3::new(&[2; 32]));
        assert_eq!(alloc::format!("{a:?}"), alloc::format!("{b:?}"));
        assert_eq!(alloc::format!("{a:#?}"), alloc::format!("{b:#?}"));
    }

    fn check_rows<const S: usize, const H: usize, const E: usize, const D: usize>(count: usize) {
        let key = KeyedBlake3::new(&::ark_hashers::KeyedBlake3::new(&[0x3c; 32]));
        let rows: alloc::vec::Vec<[u8; S]> = (0..count)
            .map(|i| {
                core::array::from_fn(|b| (i as u8).wrapping_mul(29) ^ (b as u8).wrapping_mul(7))
            })
            .collect();
        let heads: alloc::vec::Vec<[u8; H]> = (0..count)
            .map(|i| {
                core::array::from_fn(|b| {
                    (i as u8).wrapping_mul(5) ^ (b as u8).wrapping_mul(13) ^ 0x80
                })
            })
            .collect();
        let tag = |i: usize| -> [u8; 8] {
            core::array::from_fn(|b| !(i as u8) ^ (b as u8).wrapping_mul(17))
        };
        let whole: alloc::vec::Vec<[u8; E]> = (0..count)
            .map(|i| {
                let mut buf = [0u8; E];
                buf[..S].copy_from_slice(&rows[i]);
                buf[S..S + H].copy_from_slice(&heads[i]);
                buf[E - 8..].copy_from_slice(&tag(i));
                buf
            })
            .collect();
        let mut joined = vec![[0u8; D]; count];
        key.compress_many(&whole, &mut joined);
        // Slots of 32 bytes (written directly) and of 40 (copied).
        let (mut split, mut split40) = (vec![[0xffu8; 32]; count], vec![[0xffu8; 40]; count]);
        let (mut staged, mut staged40) = (vec![[0xffu8; 32]; count], vec![[0xffu8; 40]; count]);
        key.compress_rows_with_tail::<S, H, D, 32>(&rows, &heads, tag, &mut split);
        key.compress_rows_with_tail::<S, H, D, 40>(&rows, &heads, tag, &mut split40);
        key.compress_many_into_slots::<E, D, 32>(&whole, &mut staged);
        key.compress_many_into_slots::<E, D, 40>(&whole, &mut staged40);
        // Slots the width of the digest: a whole batch that has slots after
        // it is finished into them, the last one is copied.
        let (mut tight, mut staged_tight) = (vec![[0xffu8; D]; count], vec![[0xffu8; D]; count]);
        key.compress_rows_with_tail::<S, H, D, D>(&rows, &heads, tag, &mut tight);
        key.compress_many_into_slots::<E, D, D>(&whole, &mut staged_tight);
        assert_eq!(tight, joined, "S {S} H {H} D {D} count {count}");
        assert_eq!(staged_tight, joined, "S {S} H {H} D {D} count {count}");
        for i in 0..count {
            assert_eq!(
                split[i][..D],
                joined[i][..],
                "S {S} H {H} D {D} count {count}"
            );
            assert_eq!((staged[i], staged40[i]), (split[i], split40[i]));
            assert_eq!(split40[i][..D], joined[i][..]);
            assert!(split[i][D..]
                .iter()
                .chain(&split40[i][D..])
                .all(|&b| b == 0));
        }
    }

    #[test]
    fn rows_with_tail_equal_the_joined_input() {
        // CI sets this where the runner has AVX-512F, so the 16-row routine
        // cannot go untested there without the job failing.
        assert!(
            option_env!("ARK_REQUIRE_AVX512").is_none() || KeyedBlake3::finishes_rows_wide(),
            "AVX-512F was not detected"
        );
        for count in [0, 1, 3, 16, 17, 32, 37, 48] {
            check_rows::<64, 0, 128, 32>(count);
            check_rows::<512, 16, 576, 28>(count);
            check_rows::<512, 13, 576, 28>(count);
            check_rows::<512, 56, 576, 28>(count);
            check_rows::<960, 16, 1024, 20>(count);
            check_rows::<256, 16, 320, 12>(count);
        }
    }

    fn check<const E: usize, const D: usize>(count: usize) {
        let portable = ::ark_hashers::KeyedBlake3::new(&[0x5a; 32]);
        let inputs: alloc::vec::Vec<[u8; E]> = (0..count)
            .map(|i| {
                core::array::from_fn(|b| (i as u8).wrapping_mul(37) ^ (b as u8).wrapping_mul(11))
            })
            .collect();
        let (mut fast, mut slow) = (vec![[0u8; D]; count], vec![[0u8; D]; count]);
        KeyedBlake3::new(&portable).compress_many(&inputs, &mut fast);
        portable.compress_many(&inputs, &mut slow);
        assert_eq!(fast, slow, "E {E} D {D} count {count}");
        if let Some(input) = inputs.first() {
            let one: [u8; D] = KeyedBlake3::new(&portable).compress(input);
            assert_eq!(one, slow[0]);
        }
    }

    /// Every batch shape, several input and digest lengths, against the
    /// portable implementation (itself tested against the reference crate).
    #[test]
    fn matches_portable() {
        for count in [0, 1, 15, 16, 17, 33, 100] {
            check::<64, 28>(count);
            check::<64, 32>(count);
            check::<128, 28>(count);
            check::<576, 20>(count);
            check::<1024, 32>(count);
        }
    }
}
