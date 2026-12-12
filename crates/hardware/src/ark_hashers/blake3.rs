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
