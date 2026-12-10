//! The bytes the SHA-256 hashers of [`super::sha256_byte_layout`] hash, as
//! pure functions: each encoding is built in one expression from its fields,
//! with no buffers, staging or mutation.
//!
//! These are a reference, not used by the library. The tests below check
//! that SHA-256 of each encoding equals the digest the production hasher
//! returns. They state the layout in the form a specification would:
//!
//! `pid ‖ sid ‖ n (8 bytes LE) ‖ level (2 bytes LE) ‖ index (8 bytes LE) ‖ count (1 byte) ‖ payload`
//!
//! where the payload of a vertex is its children laid end to end, zero
//! padded to its arity, and the payload of a leaf is its symbol, preceded by
//! its salt when salted. The count of a leaf is 1.

/// Bytes of the separator's fixed part and node fields.
pub const HEADER_LEN: usize = 83;
const DIGEST_LEN: usize = 32;

/// Byte `i < 83` of `pid ‖ sid ‖ n ‖ level ‖ index ‖ count`.
fn header_byte(
    pid: &[u8; 32],
    sid: &[u8; 32],
    message_len: u64,
    level: u16,
    index: u64,
    count: u8,
    i: usize,
) -> u8 {
    match i {
        0..32 => pid[i],
        32..64 => sid[i - 32],
        64..72 => message_len.to_le_bytes()[i - 64],
        72..74 => level.to_le_bytes()[i - 72],
        74..82 => index.to_le_bytes()[i - 74],
        _ => count,
    }
}

/// The encoding of internal vertex `index` of level `level`, whose children
/// are `children`. `None` unless `1 <= children.len() <= ARITY`.
/// `ENCODED` must equal `83 + 32 * ARITY` (checked at compile time).
pub fn vertex_bytes<const ARITY: usize, const ENCODED: usize>(
    pid: &[u8; 32],
    sid: &[u8; 32],
    message_len: u64,
    level: u16,
    index: u64,
    children: &[[u8; DIGEST_LEN]],
) -> Option<[u8; ENCODED]> {
    const {
        assert!(ARITY >= 1 && ARITY <= 255);
        assert!(ENCODED == HEADER_LEN + ARITY * DIGEST_LEN);
    }
    if children.is_empty() || children.len() > ARITY {
        return None;
    }
    let count = u8::try_from(children.len()).ok()?;
    Some(core::array::from_fn(|i| {
        if i < HEADER_LEN {
            header_byte(pid, sid, message_len, level, index, count, i)
        } else {
            let k = i - HEADER_LEN;
            children
                .get(k / DIGEST_LEN)
                .map_or(0, |child| child[k % DIGEST_LEN])
        }
    }))
}

/// The encoding of leaf `index` (level `level`) holding `symbol`, unsalted.
/// `ENCODED` must equal `83 + SYMBOL`.
pub fn leaf_bytes<const SYMBOL: usize, const ENCODED: usize>(
    pid: &[u8; 32],
    sid: &[u8; 32],
    message_len: u64,
    level: u16,
    index: u64,
    symbol: &[u8; SYMBOL],
) -> [u8; ENCODED] {
    const {
        assert!(ENCODED == HEADER_LEN + SYMBOL);
    }
    core::array::from_fn(|i| {
        if i < HEADER_LEN {
            header_byte(pid, sid, message_len, level, index, 1, i)
        } else {
            symbol[i - HEADER_LEN]
        }
    })
}

/// The encoding of leaf `index` (level `level`) holding `symbol` under
/// `salt`. `ENCODED` must equal `83 + SALT + SYMBOL`.
pub fn salted_leaf_bytes<const SYMBOL: usize, const SALT: usize, const ENCODED: usize>(
    pid: &[u8; 32],
    sid: &[u8; 32],
    message_len: u64,
    level: u16,
    index: u64,
    salt: &[u8; SALT],
    symbol: &[u8; SYMBOL],
) -> [u8; ENCODED] {
    const {
        assert!(ENCODED == HEADER_LEN + SALT + SYMBOL);
    }
    core::array::from_fn(|i| {
        if i < HEADER_LEN {
            header_byte(pid, sid, message_len, level, index, 1, i)
        } else if i < HEADER_LEN + SALT {
            salt[i - HEADER_LEN]
        } else {
            symbol[i - HEADER_LEN - SALT]
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hashers::sha256_byte_layout::{Sha256Leaf, Sha256Node, Sha256SaltedLeaf};
    use crate::{InternalLayerHasher, LeafLayerHasher, Separator};
    use alloc::vec::Vec;
    use ark_hashers::{BatchCompression, Sha256};

    struct XorShift(u64);
    impl XorShift {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn bytes<const N: usize>(&mut self) -> [u8; N] {
            core::array::from_fn(|_| self.next() as u8)
        }
    }

    fn separator(pid: &[u8; 32], sid: &[u8; 32], n: u64, level: u16) -> Separator<'static, 83> {
        Separator::for_layer(&Separator::prefix(pid, sid).unwrap(), n as usize, level)
    }

    /// 100 random layers per arity, of random length (so the last vertex is
    /// often ragged): every vertex digest equals SHA-256 of `vertex_bytes`.
    fn vertices_match<const A: usize, const E: usize>(r: &mut XorShift) {
        for _ in 0..100 {
            let (pid, sid) = (r.bytes::<32>(), r.bytes::<32>());
            let (n, level) = (r.next() % 100_000, (r.next() % 30) as u16);
            let len = 1 + (r.next() % (4 * A as u64)) as usize;
            let children: Vec<[u8; 32]> = (0..len).map(|_| r.bytes()).collect();
            let digests =
                Sha256Node::<A, E>.hash_layer(&separator(&pid, &sid, n, level), &children);
            assert_eq!(digests.len(), len.div_ceil(A));
            for (v, digest) in digests.iter().enumerate() {
                let own = &children[v * A..core::cmp::min(len, (v + 1) * A)];
                let bytes = vertex_bytes::<A, E>(&pid, &sid, n, level, v as u64, own).unwrap();
                assert_eq!(
                    *digest,
                    Sha256::<E>.compress(&bytes),
                    "arity {A}, vertex {v}"
                );
            }
        }
    }

    #[test]
    fn vertex_bytes_match_production() {
        let mut r = XorShift(0x2545_f491_4f6c_dd1d);
        vertices_match::<2, 147>(&mut r);
        vertices_match::<3, 179>(&mut r);
        vertices_match::<4, 211>(&mut r);
        vertices_match::<8, 339>(&mut r);
    }

    #[test]
    fn vertex_bytes_reject_bad_child_counts() {
        let c = [[0u8; 32]; 3];
        assert!(vertex_bytes::<2, 147>(&[0; 32], &[0; 32], 1, 0, 0, &c).is_none());
        assert!(vertex_bytes::<2, 147>(&[0; 32], &[0; 32], 1, 0, 0, &[]).is_none());
    }

    #[test]
    fn leaf_bytes_match_production() {
        let mut r = XorShift(0x9e37_79b9_7f4a_7c15);
        for _ in 0..100 {
            let (pid, sid) = (r.bytes::<32>(), r.bytes::<32>());
            let (n, level) = (r.next() % 100_000, (r.next() % 30) as u16);
            let len = 1 + (r.next() % 20) as usize;
            let symbols: Vec<[u8; 48]> = (0..len).map(|_| r.bytes()).collect();
            let salts: Vec<[u8; 32]> = (0..len).map(|_| r.bytes()).collect();
            let sep = separator(&pid, &sid, n, level);

            let plain = Sha256Leaf::<48, 131>.hash_layer(&sep, &symbols, &alloc::vec![(); len]);
            let salted = Sha256SaltedLeaf::<48, 32, 163>.hash_layer(&sep, &symbols, &salts);
            for i in 0..len {
                let bytes = leaf_bytes::<48, 131>(&pid, &sid, n, level, i as u64, &symbols[i]);
                assert_eq!(plain[i], Sha256::<131>.compress(&bytes));
                let bytes = salted_leaf_bytes::<48, 32, 163>(
                    &pid,
                    &sid,
                    n,
                    level,
                    i as u64,
                    &salts[i],
                    &symbols[i],
                );
                assert_eq!(salted[i], Sha256::<163>.compress(&bytes));
            }
        }
    }
}
