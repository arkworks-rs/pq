//! BLAKE3 restricted to inputs of at most one chunk (1024 bytes).
//!
//! Portable, safe, and written from the BLAKE3 specification (section 2 of
//! the BLAKE3 paper). An input of at most one chunk is hashed by a chain of
//! compressions with no tree above it, so the parent-node half of BLAKE3 is
//! absent: this module is the compression function, the chunk chaining rule,
//! and the key setup of the keyed and derive-key modes.

use single_chunk::{chunk, DERIVE_KEY_CONTEXT, DERIVE_KEY_MATERIAL, IV, KEYED_HASH, MAX_INPUT};

mod single_chunk;

fn to_bytes(words: &[u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut i = 0;
    while i < 8 {
        out[4 * i..4 * i + 4].copy_from_slice(&words[i].to_le_bytes());
        i += 1;
    }
    out
}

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
    /// The longest input: one chunk.
    pub const MAX_INPUT: usize = MAX_INPUT;

    pub fn new(key: &[u8; 32]) -> Self {
        let (words, _) = key.as_chunks::<4>();
        Self {
            key: core::array::from_fn(|i| u32::from_le_bytes(words[i])),
        }
    }

    /// The key `BLAKE3-derive-key(context, material)`. Both arguments are at
    /// most [`Self::MAX_INPUT`] bytes.
    pub fn derive(context: &str, material: &[u8]) -> Self {
        let context_key = chunk(&IV, DERIVE_KEY_CONTEXT, context.as_bytes());
        Self {
            key: chunk(&context_key, DERIVE_KEY_MATERIAL, material),
        }
    }

    /// The key as the eight little-endian words BLAKE3 works with.
    pub fn words(&self) -> &[u32; 8] {
        &self.key
    }

    /// `BLAKE3-keyed(key, input)`, for an input of at most [`Self::MAX_INPUT`] bytes.
    pub fn hash(&self, input: &[u8]) -> [u8; 32] {
        to_bytes(&chunk(&self.key, KEYED_HASH, input))
    }
}

/// `compress(input) = BLAKE3-keyed(key, input)[..D]`.
impl<const E: usize, const D: usize> crate::BatchCompression<E, D> for KeyedBlake3 {
    const PRIMITIVE_CALLS: usize = if E == 0 { 1 } else { E.div_ceil(64) };
    fn compress(&self, input: &[u8; E]) -> [u8; D] {
        const {
            assert!(E <= MAX_INPUT);
            assert!(D >= 1 && D <= 32);
        }
        let mut out = [0u8; D];
        out.copy_from_slice(&self.hash(input)[..D]);
        out
    }
}

#[cfg(test)]
mod tests {
    extern crate alloc;
    use super::KeyedBlake3;
    use alloc::vec;

    #[test]
    fn debug_does_not_print_the_key() {
        let (a, b) = (KeyedBlake3::new(&[1; 32]), KeyedBlake3::new(&[2; 32]));
        assert_eq!(alloc::format!("{a:?}"), alloc::format!("{b:?}"));
        assert_eq!(alloc::format!("{a:#?}"), alloc::format!("{b:#?}"));
    }

    fn input(len: usize, seed: u8) -> alloc::vec::Vec<u8> {
        (0..len)
            .map(|b| (b as u8).wrapping_mul(11) ^ seed)
            .collect()
    }

    /// Every input length up to one chunk, against the reference crate.
    #[test]
    fn keyed_hash_matches_reference() {
        let key = [0x5a; 32];
        let ours = KeyedBlake3::new(&key);
        for len in 0..=KeyedBlake3::MAX_INPUT {
            let data = input(len, len as u8);
            assert_eq!(
                ours.hash(&data),
                *blake3::keyed_hash(&key, &data).as_bytes(),
                "len {len}"
            );
        }
    }

    /// The official test vector for the empty keyed input.
    #[test]
    fn official_vector_for_the_empty_input() {
        let key = *b"whats the Elvish word for friend";
        let expect = "92b2b75604ed3c761f9d6f62392c8a9227ad0ea3f09573e783f1498a4ed60d26";
        let got = KeyedBlake3::new(&key).hash(&[]);
        let hex: alloc::string::String = got.iter().map(|b| alloc::format!("{b:02x}")).collect();
        assert_eq!(hex, expect);
    }

    #[test]
    fn derive_key_matches_reference() {
        for (context, len) in [
            ("ark-hashers test context", 0),
            ("c", 1),
            ("a longer context string, still one block", 74),
            ("x", 1024),
        ] {
            let material = input(len, 3);
            let expect = blake3::derive_key(context, &material);
            assert_eq!(
                KeyedBlake3::derive(context, &material),
                KeyedBlake3::new(&expect)
            );
        }
        // A context longer than one block.
        let context = "0123456789".repeat(20);
        assert_eq!(
            KeyedBlake3::derive(&context, b"m"),
            KeyedBlake3::new(&blake3::derive_key(&context, b"m"))
        );
    }

    #[test]
    fn batch_interface_truncates() {
        use crate::BatchCompression;
        let key = [7; 32];
        let ours = KeyedBlake3::new(&key);
        let inputs: alloc::vec::Vec<[u8; 128]> = (0..37u8).map(|i| [i; 128]).collect();
        let mut out = vec![[0u8; 28]; 37];
        ours.compress_many(&inputs, &mut out);
        for (input, digest) in inputs.iter().zip(&out) {
            assert_eq!(digest[..], blake3::keyed_hash(&key, input).as_bytes()[..28]);
        }
        assert_eq!(
            <KeyedBlake3 as BatchCompression<128, 28>>::PRIMITIVE_CALLS,
            2
        );
    }
}
