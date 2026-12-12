//! SHA-256 (FIPS 180-4) on several independent streams at once.
//!
//! Backends: x86-64 SHA-NI with the streams interleaved, and the AArch64 SHA2
//! extensions. There is no portable implementation here: [`Sha256::detect`]
//! returns `None` on a CPU without the instructions, and the caller uses its
//! own portable code (`ark-hashers`).

/// The initial state.
pub const IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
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

/// Proof that the CPU has SHA-256 instructions; the functions are its methods.
#[derive(Clone, Copy, Debug)]
pub struct Sha256(());

impl Sha256 {
    /// `None` if the CPU lacks the instructions, or if they were not enabled
    /// at compile time and the `std` feature (run-time detection) is off.
    pub fn detect() -> Option<Self> {
        backend::available().then_some(Self(()))
    }

    /// Absorb whole blocks into `state`.
    pub fn compress(self, state: &mut [u32; 8], blocks: &[[u8; 64]]) {
        let mut states = [*state];
        self.run(&mut states, blocks.len(), |_, b| &blocks[b]);
        *state = states[0];
    }

    /// SHA-256 digests of `L` messages that share a prefix.
    ///
    /// `mid` is the state after the shared prefix, which must be a whole
    /// number of blocks, `prefix_len` bytes long. `suffixes` are the rest of
    /// each message; they must have equal lengths. On x86-64 the streams are
    /// interleaved, and `L = 16` uses a 16-stream AVX-512 kernel when the CPU
    /// has one: on cores where the SHA instructions do not pipeline, that is
    /// the only stream count that is much faster than one.
    #[inline(always)]
    pub fn digest_suffixes<const L: usize>(
        self,
        mid: &[u32; 8],
        prefix_len: usize,
        suffixes: [&[u8]; L],
    ) -> [[u8; 32]; L] {
        assert!(prefix_len.is_multiple_of(64));
        if L == 0 {
            return [[0; 32]; L];
        }
        let len = suffixes[0].len();
        assert!(suffixes.iter().all(|s| s.len() == len));
        let (whole, rest) = (len / 64, len % 64);
        // Padding: 0x80, zeros, then the bit length, in one or two blocks.
        let tail_blocks = if rest < 56 { 1 } else { 2 };
        let bits = ((prefix_len + len) as u64 * 8).to_be_bytes();
        let mut tails = [[[0u8; 64]; 2]; L];
        for (tail, suffix) in tails.iter_mut().zip(&suffixes) {
            tail[0][..rest].copy_from_slice(&suffix[64 * whole..]);
            tail[0][rest] = 0x80;
            tail[tail_blocks - 1][56..].copy_from_slice(&bits);
        }
        let mut states = [*mid; L];
        self.run(&mut states, whole + tail_blocks, |lane, b| {
            if b < whole {
                suffixes[lane][64 * b..64 * b + 64].try_into().unwrap()
            } else {
                &tails[lane][b - whole]
            }
        });
        states.map(|state| {
            let mut out = [0u8; 32];
            for (chunk, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(state) {
                chunk.copy_from_slice(&word.to_be_bytes());
            }
            out
        })
    }

    /// Absorb `blocks` blocks into each state; `block(lane, b)` is block `b`
    /// of stream `lane`.
    #[inline(always)]
    #[allow(unused_variables, clippy::unused_self)]
    fn run<'a, const L: usize>(
        self,
        states: &mut [[u32; 8]; L],
        blocks: usize,
        block: impl Fn(usize, usize) -> &'a [u8; 64],
    ) {
        #[cfg(target_arch = "x86_64")]
        if L == 16 && backend::wide_available() {
            let states: &mut [[u32; 8]; 16] = states.as_mut_slice().try_into().expect("L is 16");
            // SAFETY: `wide_available` returned true, so the CPU has the
            // features `run16` is compiled for.
            unsafe { backend::run16(states, blocks, block) };
            return;
        }
        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
        // SAFETY: a `Sha256` exists only if `available` returned true, so the
        // CPU has the features the backend's `run` is compiled for.
        unsafe {
            backend::run(states, blocks, block)
        };
        #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
        unreachable!("no `Sha256` exists on this architecture");
    }
}

/// SHA-256 of inputs that all begin with one 64-byte block, as
/// `::ark_hashers::Sha256SharedPrefix` and with the same digests, on the CPU's
/// instructions.
#[derive(Clone, Copy, Debug)]
pub struct Sha256SharedPrefix<const INPUT_BYTES: usize> {
    sha: Sha256,
    /// Whether the 16-stream kernel is available.
    wide: bool,
    prefix: [u8; 64],
    mid: [u32; 8],
}

impl<const INPUT_BYTES: usize> Sha256SharedPrefix<INPUT_BYTES> {
    /// `None` if [`Sha256::detect`] is.
    pub fn new(prefix: &[u8; 64]) -> Option<Self> {
        let sha = Sha256::detect()?;
        let mut mid = IV;
        sha.compress(&mut mid, core::slice::from_ref(prefix));
        Some(Self {
            sha,
            wide: backend::wide_available(),
            prefix: *prefix,
            mid,
        })
    }

    #[inline(always)]
    fn begins_with_prefix(&self, input: &[u8; INPUT_BYTES]) -> bool {
        const { assert!(INPUT_BYTES >= 64) }
        // Whole words, so the comparison is a few inline instructions.
        let (words, _) = input.as_chunks::<8>();
        let (expect, _) = self.prefix.as_chunks::<8>();
        let mut diff = 0u64;
        for i in 0..8 {
            diff |= u64::from_ne_bytes(words[i]) ^ u64::from_ne_bytes(expect[i]);
        }
        diff == 0
    }
}

impl<const INPUT_BYTES: usize> ::ark_hashers::BatchCompression<INPUT_BYTES, 32>
    for Sha256SharedPrefix<INPUT_BYTES>
{
    const PRIMITIVE_CALLS: usize = (INPUT_BYTES - 64 + 9).div_ceil(64);

    fn compress(&self, input: &[u8; INPUT_BYTES]) -> [u8; 32] {
        assert!(
            self.begins_with_prefix(input),
            "input does not begin with the prefix"
        );
        let [digest] = self.sha.digest_suffixes(&self.mid, 64, [&input[64..]]);
        digest
    }

    // Inlined into the caller's staging loop: out of line, a binary Merkle
    // layer measured 12% slower.
    #[inline(always)]
    fn compress_many(&self, inputs: &[[u8; INPUT_BYTES]], outputs: &mut [[u8; 32]]) {
        assert_eq!(inputs.len(), outputs.len());
        let (inputs, outputs) = if self.wide {
            let (wides, rest) = inputs.as_chunks::<16>();
            let (outs, rest_out) = outputs.as_chunks_mut::<16>();
            for (wide, out) in wides.iter().zip(outs) {
                assert!(
                    wide.iter().all(|input| self.begins_with_prefix(input)),
                    "input does not begin with the prefix"
                );
                *out = self.sha.digest_suffixes(
                    &self.mid,
                    64,
                    core::array::from_fn(|lane| &wide[lane][64..]),
                );
            }
            (rest, rest_out)
        } else {
            (inputs, outputs)
        };
        let (quads, rest) = inputs.as_chunks::<4>();
        let (outs, rest_out) = outputs.as_chunks_mut::<4>();
        for (quad, out) in quads.iter().zip(outs) {
            assert!(
                quad.iter().all(|input| self.begins_with_prefix(input)),
                "input does not begin with the prefix"
            );
            *out = self.sha.digest_suffixes(
                &self.mid,
                64,
                core::array::from_fn(|lane| &quad[lane][64..]),
            );
        }
        for (input, out) in rest.iter().zip(rest_out) {
            *out = self.compress(input);
        }
    }
}

#[cfg(target_arch = "x86_64")]
mod backend {
    use super::K;
    use core::arch::x86_64::*;

    #[inline(always)]
    pub(super) fn available() -> bool {
        #[cfg(all(
            target_feature = "sha",
            target_feature = "sse4.1",
            target_feature = "ssse3"
        ))]
        return true;
        #[cfg(all(
            feature = "std",
            not(all(
                target_feature = "sha",
                target_feature = "sse4.1",
                target_feature = "ssse3"
            ))
        ))]
        return std::is_x86_feature_detected!("sha")
            && std::is_x86_feature_detected!("sse4.1")
            && std::is_x86_feature_detected!("ssse3");
        #[allow(unreachable_code)]
        false
    }

    /// Whether the 16-stream AVX-512 kernel can run.
    #[inline(always)]
    pub(super) fn wide_available() -> bool {
        #[cfg(all(target_feature = "avx512f", target_feature = "avx512bw"))]
        return true;
        #[cfg(all(
            feature = "std",
            not(all(target_feature = "avx512f", target_feature = "avx512bw"))
        ))]
        return std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("avx512bw");
        #[allow(unreachable_code)]
        false
    }

    /// Sixteen streams at once, one per 32-bit lane of a 512-bit register.
    ///
    /// # Safety
    /// The CPU must support AVX-512F and AVX-512BW.
    #[inline(never)]
    #[target_feature(enable = "avx512f,avx512bw")]
    pub(super) unsafe fn run16<'a>(
        states: &mut [[u32; 8]; 16],
        blocks: usize,
        block: impl Fn(usize, usize) -> &'a [u8; 64],
    ) {
        // Big-endian words from bytes, in each 128-bit quarter.
        let swap = _mm512_broadcast_i32x4(_mm_set_epi64x(
            0x0c0d_0e0f_0809_0a0bu64 as i64,
            0x0405_0607_0001_0203u64 as i64,
        ));
        // `s[i]` holds word `i` of every stream.
        let mut s = [_mm512_setzero_si512(); 8];
        for (i, word) in s.iter_mut().enumerate() {
            let column: [u32; 16] = core::array::from_fn(|l| states[l][i]);
            // SAFETY: `column` is 64 readable bytes.
            *word = unsafe { _mm512_loadu_si512(column.as_ptr().cast()) };
        }
        for b in 0..blocks {
            // One row per stream, then transposed so that `w[j]` holds message
            // word `j` of every stream.
            let mut r = [_mm512_setzero_si512(); 16];
            for (l, row) in r.iter_mut().enumerate() {
                // SAFETY: a block is 64 readable bytes.
                let raw = unsafe { _mm512_loadu_si512(block(l, b).as_ptr().cast()) };
                *row = _mm512_shuffle_epi8(raw, swap);
            }
            let mut t = [_mm512_setzero_si512(); 16];
            for i in 0..8 {
                t[2 * i] = _mm512_unpacklo_epi32(r[2 * i], r[2 * i + 1]);
                t[2 * i + 1] = _mm512_unpackhi_epi32(r[2 * i], r[2 * i + 1]);
            }
            // `u[4 * i + k]`: in quarter `q`, word `4 * q + k` of streams `4 * i..4 * i + 4`.
            let mut u = [_mm512_setzero_si512(); 16];
            for i in 0..4 {
                u[4 * i] = _mm512_unpacklo_epi64(t[4 * i], t[4 * i + 2]);
                u[4 * i + 1] = _mm512_unpackhi_epi64(t[4 * i], t[4 * i + 2]);
                u[4 * i + 2] = _mm512_unpacklo_epi64(t[4 * i + 1], t[4 * i + 3]);
                u[4 * i + 3] = _mm512_unpackhi_epi64(t[4 * i + 1], t[4 * i + 3]);
            }
            let mut w = [_mm512_setzero_si512(); 16];
            for k in 0..4 {
                let v0 = _mm512_shuffle_i32x4::<0x88>(u[k], u[4 + k]);
                let v1 = _mm512_shuffle_i32x4::<0xdd>(u[k], u[4 + k]);
                let v2 = _mm512_shuffle_i32x4::<0x88>(u[8 + k], u[12 + k]);
                let v3 = _mm512_shuffle_i32x4::<0xdd>(u[8 + k], u[12 + k]);
                w[k] = _mm512_shuffle_i32x4::<0x88>(v0, v2);
                w[8 + k] = _mm512_shuffle_i32x4::<0xdd>(v0, v2);
                w[4 + k] = _mm512_shuffle_i32x4::<0x88>(v1, v3);
                w[12 + k] = _mm512_shuffle_i32x4::<0xdd>(v1, v3);
            }

            let [mut a, mut bb, mut c, mut d, mut e, mut f, mut g, mut h] = s;
            for round in 0..64 {
                if round >= 16 {
                    let w15 = w[(round + 1) % 16];
                    let w2 = w[(round + 14) % 16];
                    let s0 = _mm512_ternarylogic_epi32::<0x96>(
                        _mm512_ror_epi32::<7>(w15),
                        _mm512_ror_epi32::<18>(w15),
                        _mm512_srli_epi32::<3>(w15),
                    );
                    let s1 = _mm512_ternarylogic_epi32::<0x96>(
                        _mm512_ror_epi32::<17>(w2),
                        _mm512_ror_epi32::<19>(w2),
                        _mm512_srli_epi32::<10>(w2),
                    );
                    w[round % 16] = _mm512_add_epi32(
                        _mm512_add_epi32(w[round % 16], s0),
                        _mm512_add_epi32(w[(round + 9) % 16], s1),
                    );
                }
                let big1 = _mm512_ternarylogic_epi32::<0x96>(
                    _mm512_ror_epi32::<6>(e),
                    _mm512_ror_epi32::<11>(e),
                    _mm512_ror_epi32::<25>(e),
                );
                // (e & f) ^ (!e & g)
                let choose = _mm512_ternarylogic_epi32::<0xca>(e, f, g);
                let t1 = _mm512_add_epi32(
                    _mm512_add_epi32(h, big1),
                    _mm512_add_epi32(
                        choose,
                        _mm512_add_epi32(_mm512_set1_epi32(K[round] as i32), w[round % 16]),
                    ),
                );
                let big0 = _mm512_ternarylogic_epi32::<0x96>(
                    _mm512_ror_epi32::<2>(a),
                    _mm512_ror_epi32::<13>(a),
                    _mm512_ror_epi32::<22>(a),
                );
                // (a & b) ^ (a & c) ^ (b & c)
                let majority = _mm512_ternarylogic_epi32::<0xe8>(a, bb, c);
                h = g;
                g = f;
                f = e;
                e = _mm512_add_epi32(d, t1);
                d = c;
                c = bb;
                bb = a;
                a = _mm512_add_epi32(t1, _mm512_add_epi32(big0, majority));
            }
            for (word, add) in s.iter_mut().zip([a, bb, c, d, e, f, g, h]) {
                *word = _mm512_add_epi32(*word, add);
            }
        }
        for (i, word) in s.iter().enumerate() {
            let mut column = [0u32; 16];
            // SAFETY: `column` is 64 writable bytes.
            unsafe { _mm512_storeu_si512(column.as_mut_ptr().cast(), *word) };
            for (l, state) in states.iter_mut().enumerate() {
                state[i] = column[l];
            }
        }
    }

    /// # Safety
    /// The CPU must support SHA-NI, SSSE3 and SSE4.1.
    #[inline(always)]
    pub(super) unsafe fn run<'a, const L: usize>(
        states: &mut [[u32; 8]; L],
        blocks: usize,
        block: impl Fn(usize, usize) -> &'a [u8; 64],
    ) {
        // The SHA instructions take the state as (a, b, e, f) and (c, d, g, h),
        // highest word first.
        let mut packed = states.map(|[a, b, c, d, e, f, g, h]| [[f, e, b, a], [h, g, d, c]]);
        // SAFETY: the caller guarantees the CPU features.
        unsafe { rounds(&mut packed, blocks, block) };
        *states = packed.map(|[[f, e, b, a], [h, g, d, c]]| [a, b, c, d, e, f, g, h]);
    }

    /// The compressions themselves, kept out of line and free of 256-bit and
    /// 512-bit operations.
    ///
    /// The SHA instructions have no VEX encoding. On recent Intel cores each
    /// of them is very slow while the upper halves of the vector registers
    /// are in use, and a build for AVX uses them freely for copies in the
    /// surrounding code (measured: 100 times slower). The compiler clears the
    /// upper halves before a call, so this function is never inlined, and it
    /// touches its arguments 128 bits at a time only.
    ///
    /// # Safety
    /// The CPU must support SHA-NI, SSSE3 and SSE4.1.
    #[inline(never)]
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    unsafe fn rounds<'a, const L: usize>(
        states: &mut [[[u32; 4]; 2]; L],
        blocks: usize,
        block: impl Fn(usize, usize) -> &'a [u8; 64],
    ) {
        // Big-endian words from bytes.
        let swap = _mm_set_epi64x(
            0x0c0d_0e0f_0809_0a0bu64 as i64,
            0x0405_0607_0001_0203u64 as i64,
        );
        let mut abef = [_mm_setzero_si128(); L];
        let mut cdgh = [_mm_setzero_si128(); L];
        for l in 0..L {
            // SAFETY: each half of a state is 16 readable bytes.
            unsafe {
                abef[l] = _mm_loadu_si128(states[l][0].as_ptr().cast());
                cdgh[l] = _mm_loadu_si128(states[l][1].as_ptr().cast());
            }
        }
        for b in 0..blocks {
            let mut w = [[_mm_setzero_si128(); 4]; L];
            for (l, words) in w.iter_mut().enumerate() {
                let bytes = block(l, b);
                for (i, word) in words.iter_mut().enumerate() {
                    // SAFETY: `bytes` is 64 readable bytes and `16 * i + 16 <= 64`.
                    let raw = unsafe { _mm_loadu_si128(bytes.as_ptr().add(16 * i).cast()) };
                    *word = _mm_shuffle_epi8(raw, swap);
                }
            }
            let (saved_abef, saved_cdgh) = (abef, cdgh);
            for g in 0..16 {
                // SAFETY: `K` holds 64 words and `4 * g + 4 <= 64`.
                let k = unsafe { _mm_loadu_si128(K.as_ptr().add(4 * g).cast()) };
                for l in 0..L {
                    let m = if g < 4 {
                        w[l][g]
                    } else {
                        let (w0, w1, w2, w3) = (
                            w[l][g % 4],
                            w[l][(g + 1) % 4],
                            w[l][(g + 2) % 4],
                            w[l][(g + 3) % 4],
                        );
                        let t =
                            _mm_add_epi32(_mm_sha256msg1_epu32(w0, w1), _mm_alignr_epi8(w3, w2, 4));
                        let n = _mm_sha256msg2_epu32(t, w3);
                        w[l][g % 4] = n;
                        n
                    };
                    let wk = _mm_add_epi32(m, k);
                    cdgh[l] = _mm_sha256rnds2_epu32(cdgh[l], abef[l], wk);
                    abef[l] = _mm_sha256rnds2_epu32(abef[l], cdgh[l], _mm_shuffle_epi32(wk, 0x0e));
                }
            }
            for l in 0..L {
                abef[l] = _mm_add_epi32(abef[l], saved_abef[l]);
                cdgh[l] = _mm_add_epi32(cdgh[l], saved_cdgh[l]);
            }
        }
        for l in 0..L {
            // SAFETY: each half of a state is 16 writable bytes.
            unsafe {
                _mm_storeu_si128(states[l][0].as_mut_ptr().cast(), abef[l]);
                _mm_storeu_si128(states[l][1].as_mut_ptr().cast(), cdgh[l]);
            }
        }
    }
}

#[cfg(target_arch = "aarch64")]
mod backend {
    use super::K;
    use core::arch::aarch64::*;

    #[inline(always)]
    pub(super) fn available() -> bool {
        // The kernel's message-word load (`vrev32q_u8` then a reinterpreting
        // cast) is written for little-endian AArch64 and has not been run on
        // a big-endian one; there the portable code is used instead.
        #[cfg(target_endian = "big")]
        return false;
        #[cfg(all(target_endian = "little", target_feature = "sha2"))]
        return true;
        #[cfg(all(
            target_endian = "little",
            feature = "std",
            not(target_feature = "sha2")
        ))]
        return std::arch::is_aarch64_feature_detected!("sha2");
        #[allow(unreachable_code)]
        false
    }

    #[inline(always)]
    pub(super) fn wide_available() -> bool {
        false
    }

    /// # Safety
    /// The CPU must support the SHA2 extension.
    #[target_feature(enable = "neon,sha2")]
    pub(super) unsafe fn run<'a, const L: usize>(
        states: &mut [[u32; 8]; L],
        blocks: usize,
        block: impl Fn(usize, usize) -> &'a [u8; 64],
    ) {
        for (lane, state) in states.iter_mut().enumerate() {
            // SAFETY: `state` is eight readable words.
            let (mut abcd, mut efgh) =
                unsafe { (vld1q_u32(state.as_ptr()), vld1q_u32(state.as_ptr().add(4))) };
            for b in 0..blocks {
                let bytes = block(lane, b);
                let mut w = [vdupq_n_u32(0); 4];
                for (i, word) in w.iter_mut().enumerate() {
                    // SAFETY: `bytes` is 64 readable bytes and `16 * i + 16 <= 64`.
                    let raw = unsafe { vld1q_u8(bytes.as_ptr().add(16 * i)) };
                    *word = vreinterpretq_u32_u8(vrev32q_u8(raw));
                }
                let (saved_abcd, saved_efgh) = (abcd, efgh);
                for g in 0..16 {
                    let m = if g < 4 {
                        w[g]
                    } else {
                        let n = vsha256su1q_u32(
                            vsha256su0q_u32(w[g % 4], w[(g + 1) % 4]),
                            w[(g + 2) % 4],
                            w[(g + 3) % 4],
                        );
                        w[g % 4] = n;
                        n
                    };
                    // SAFETY: `K` holds 64 words and `4 * g + 4 <= 64`.
                    let wk = vaddq_u32(m, unsafe { vld1q_u32(K.as_ptr().add(4 * g)) });
                    let previous = abcd;
                    abcd = vsha256hq_u32(abcd, efgh, wk);
                    efgh = vsha256h2q_u32(efgh, previous, wk);
                }
                abcd = vaddq_u32(abcd, saved_abcd);
                efgh = vaddq_u32(efgh, saved_efgh);
            }
            // SAFETY: `state` is eight writable words.
            unsafe {
                vst1q_u32(state.as_mut_ptr(), abcd);
                vst1q_u32(state.as_mut_ptr().add(4), efgh);
            }
        }
    }
}

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
mod backend {
    pub(super) fn available() -> bool {
        false
    }
    pub(super) fn wide_available() -> bool {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::Digest as _;

    fn bytes(len: usize, seed: u8) -> [u8; 400] {
        let mut out = [0u8; 400];
        for (i, b) in out[..len].iter_mut().enumerate() {
            *b = (i as u8).wrapping_mul(31) ^ seed;
        }
        out
    }

    /// Every suffix length around the padding boundaries, 1 to 5 lanes, with
    /// and without a prefix, against RustCrypto.
    #[test]
    fn matches_reference() {
        let Some(sha) = Sha256::detect() else {
            // CI sets this where the runner has the instructions, so the
            // kernels cannot go untested there without the job failing.
            assert!(
                option_env!("ARK_REQUIRE_SHA_KERNEL").is_none(),
                "no SHA-256 kernel was detected"
            );
            return;
        };
        let prefix = [7u8; 128];
        for prefix_len in [0usize, 64, 128] {
            let mut mid = IV;
            let (blocks, _) = prefix[..prefix_len].as_chunks::<64>();
            sha.compress(&mut mid, blocks);
            for len in (0..=200).chain([255, 256, 275, 311, 312, 400]) {
                let data: [[u8; 400]; 5] = core::array::from_fn(|l| bytes(len, l as u8));
                let expect = |l: usize| -> [u8; 32] {
                    let mut h = sha2::Sha256::new();
                    h.update(&prefix[..prefix_len]);
                    h.update(&data[l][..len]);
                    h.finalize().into()
                };
                macro_rules! lanes {
                    ($($n:literal),*) => {$(
                        let got = sha.digest_suffixes::<$n>(&mid, prefix_len, core::array::from_fn(|l| &data[l][..len]));
                        for l in 0..$n { assert_eq!(got[l], expect(l), "len {len} lanes {}", $n); }
                    )*};
                }
                lanes!(1, 2, 3, 4, 5);
            }
        }
    }

    /// The machines this is developed and measured on have the instructions,
    /// so the test above is not skipped there.
    #[test]
    #[cfg(any(
        all(target_arch = "aarch64", target_feature = "sha2"),
        all(target_arch = "x86_64", target_feature = "sha")
    ))]
    fn detected_when_enabled_at_compile_time() {
        assert!(Sha256::detect().is_some());
    }

    /// The batch interface agrees with the portable implementation.
    #[test]
    fn shared_prefix_matches_portable() {
        use ::ark_hashers::BatchCompression;
        fn check<const N: usize>() {
            // 37 inputs: two batches of sixteen, one of four, and one alone.
            let inputs: [[u8; N]; 37] = core::array::from_fn(|i| {
                core::array::from_fn(|b| {
                    if b < 64 {
                        b as u8
                    } else {
                        (b as u8)
                            .wrapping_mul(31)
                            .wrapping_add((i as u8).wrapping_mul(97))
                            ^ (i as u8)
                    }
                })
            });
            let prefix: [u8; 64] = core::array::from_fn(|b| b as u8);
            let Some(fast) = Sha256SharedPrefix::<N>::new(&prefix) else {
                return;
            };
            let portable = ::ark_hashers::Sha256SharedPrefix::<N>::new(&prefix);
            let (mut a, mut b) = ([[0u8; 32]; 37], [[0u8; 32]; 37]);
            fast.compress_many(&inputs, &mut a);
            portable.compress_many(&inputs, &mut b);
            assert_eq!(a, b);
            assert_eq!(fast.compress(&inputs[3]), b[3]);
        }
        check::<83>();
        check::<147>();
        check::<211>();
        check::<339>();
        check::<611>();
    }
}
