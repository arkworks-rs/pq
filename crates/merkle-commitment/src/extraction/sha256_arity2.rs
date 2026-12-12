//! `Sha256Config::arity2(pid, sid, depth, 1)` restricted to messages of
//! exactly `2^depth` 32-byte symbols: SHA-256 at every level, arity 2, a cap
//! of one digest, no salts, no padding and no promotion.
//!
//! For those messages every placement is the all-`false` one, every level
//! hashes its whole arrival layer, and every vertex has two children. The
//! functions below are the library's `commit_direct`, `open_direct` and
//! `verify_direct` for that case, with the `LayerBackend` dispatch replaced by
//! direct calls to what it dispatches to:
//!
//! - the vertex hasher `Sha256Node::<2, 147>` (= `Sha256Binary`), through the
//!   `InternalLayerHasher` trait, as `adapt_and_hash_range` with the
//!   `Identity` adapter does;
//! - `tree::open::select_siblings` and `tree::verify::reconstruct_parents`,
//!   `tree::verify::verify_cap` and `tree::verify::is_valid_query`, the typed
//!   per-level functions the generated collection calls.
//!
//! Layers are plain `Vec<Digest>`, the payload of the collection's only
//! `Layer` variant (`Layer::Digests`). The tests at the bottom check that each
//! function returns what the library returns, byte for byte.
use crate::core::separator::Separator;
use crate::hashers::sha256_byte_layout::{Digest, Sha256Node, SEPARATOR_LEN};
use crate::tree::open::{select_siblings, Opening};
use crate::tree::output::{CommitOutput, Trapdoor};
use crate::tree::verify::{is_valid_query, reconstruct_parents, verify_cap};
use crate::tree::TreeError;
use crate::InternalLayerHasher;
use alloc::vec::Vec;

/// Arity of every level.
pub const ARITY: usize = 2;

/// The vertex hasher of every level (`Sha256Binary`).
pub type VertexHasher = Sha256Node<2, 147>;

/// `pid ‖ sid ‖ 0^19`, as `Sha256Config::tree` computes it.
pub fn separator_prefix(
    protocol_id: &[u8; 32],
    session_id: &[u8; 32],
) -> Option<[u8; SEPARATOR_LEN]> {
    Separator::prefix(protocol_id, session_id)
}

/// Whether `message_len` symbols fill a perfect binary tree of `depth`
/// levels, i.e. `message_len == 2^depth` with `depth >= 1`. The separator's
/// level field is 16 bits wide, as in `valid_placement`.
#[allow(clippy::manual_is_multiple_of)] // `%` has a Lean model
pub fn is_perfect(depth: usize, message_len: usize) -> bool {
    if depth < 1 || depth >= u16::MAX as usize {
        return false;
    }
    let mut width = message_len;
    let mut j = depth;
    while j > 0 {
        if width % ARITY != 0 {
            return false;
        }
        width /= ARITY;
        j -= 1;
    }
    width == 1
}

/// The digests of level `level` (0 is the top) of a tree over
/// `message_len` symbols: digest `i` is
/// `SHA-256(separator(n, level, i, 2) ‖ children[2i] ‖ children[2i + 1])`.
pub fn hash_level(
    prefix: &[u8; SEPARATOR_LEN],
    message_len: usize,
    level: usize,
    children: &[Digest],
) -> Vec<Digest> {
    let separator = Separator::for_layer(prefix, message_len, level as u16);
    VertexHasher::default().hash_layer(&separator, children)
}

/// The digests of the vertices `parents` of level `level`, whose children
/// are laid end to end in `windows`: the hash verification calls.
pub fn hash_queried(
    prefix: &[u8; SEPARATOR_LEN],
    message_len: usize,
    level: usize,
    windows: &[Digest],
    parents: &[usize],
) -> Vec<Digest> {
    let separator = Separator::for_layer(prefix, message_len, level as u16);
    VertexHasher::default().hash_layer(&separator.for_queried(parents), windows)
}

/// `commit_direct`: hash the levels bottom-up. The trapdoor holds the
/// internal layers, bottom level first; the commitment is the top layer.
pub fn commit(
    prefix: &[u8; SEPARATOR_LEN],
    depth: usize,
    message: &[Digest],
) -> Result<CommitOutput<Vec<Digest>, (), Vec<Digest>>, TreeError> {
    let message_len = message.len();
    if !is_perfect(depth, message_len) {
        return Err(TreeError::InvalidPlacement);
    }
    let mut layers: Vec<Vec<Digest>> = Vec::new();
    let mut arrivals: Vec<Digest> = message.to_vec();
    let mut level = depth;
    while level > 0 {
        level -= 1;
        let digests = hash_level(prefix, message_len, level, &arrivals);
        if digests.len() != arrivals.len() / ARITY {
            return Err(TreeError::HasherOutput { level });
        }
        layers.push(digests.clone());
        arrivals = digests;
    }
    Ok(CommitOutput {
        commitment: arrivals,
        trapdoor: Trapdoor {
            salts: Vec::new(),
            layers,
        },
    })
}

/// `check_trapdoor`: `depth` layers, bottom first, of halving widths.
pub fn check_trapdoor(
    layers: &[Vec<Digest>],
    depth: usize,
    message_len: usize,
) -> Result<(), TreeError> {
    if layers.len() != depth {
        return Err(TreeError::Trapdoor);
    }
    let mut width = message_len;
    let mut t = 0;
    while t < depth {
        width /= ARITY;
        if layers[t].len() != width {
            return Err(TreeError::Trapdoor);
        }
        t += 1;
    }
    Ok(())
}

/// `coset`: walk the levels bottom-up, collecting the siblings of the
/// tracked indices.
pub fn coset(message: &[Digest], layers: &[Vec<Digest>], q: &[usize]) -> Vec<Vec<Digest>> {
    let depth = layers.len();
    let mut coset: Vec<Vec<Digest>> = Vec::new();
    let mut tracked: Vec<usize> = q.to_vec();
    let mut t = 0;
    while t < depth {
        let arrivals: &[Digest] = if t == 0 { message } else { &layers[t - 1] };
        let (siblings, _carried, indices) = select_siblings(
            arrivals,
            &arrivals[0..0],
            layers[t].len(),
            &tracked,
            ARITY,
            false,
        );
        coset.push(siblings);
        tracked = indices;
        t += 1;
    }
    coset
}

/// `open_direct`: the queried symbols and the coset of every level, bottom
/// level first.
pub fn open(
    depth: usize,
    message: &[Digest],
    trapdoor: &Trapdoor<(), Vec<Digest>>,
    q: &[usize],
) -> Result<Opening<Vec<Digest>, (), Vec<Digest>>, TreeError> {
    let message_len = message.len();
    if !is_valid_query(q, message_len) {
        return Err(TreeError::InvalidQuery);
    }
    let mut values: Vec<Digest> = Vec::new();
    let mut i = 0;
    while i < q.len() {
        values.push(message[q[i]]);
        i += 1;
    }
    if !is_perfect(depth, message_len) {
        return Err(TreeError::InvalidPlacement);
    }
    check_trapdoor(&trapdoor.layers, depth, message_len)?;
    let coset = coset(message, &trapdoor.layers, q);
    let mut salts: Vec<()> = Vec::new();
    let mut i = 0;
    while i < q.len() {
        salts.push(());
        i += 1;
    }
    Ok(Opening {
        values,
        salts,
        coset,
    })
}

/// One level of `verify_direct`: the reconstructed parents of the tracked
/// items, their indices, and the width of the level above.
pub fn verify_level(
    prefix: &[u8; SEPARATOR_LEN],
    message_len: usize,
    level: usize,
    items: &[Digest],
    proof: &[Digest],
    indices: &[usize],
    width: usize,
) -> Option<(Vec<Digest>, Vec<usize>, usize)> {
    reconstruct_parents(
        items,
        proof,
        Some(items),
        indices,
        width,
        ARITY,
        false,
        |windows, parents| Some(hash_queried(prefix, message_len, level, windows, parents)),
    )
}

/// `verify_direct`: reconstruct the levels bottom-up and compare with the cap.
pub fn verify(
    prefix: &[u8; SEPARATOR_LEN],
    depth: usize,
    cap: &[Digest],
    len: usize,
    q: &[usize],
    opening: &Opening<Vec<Digest>, (), Vec<Digest>>,
) -> bool {
    if !is_valid_query(q, len) || opening.salts.len() != q.len() || opening.coset.len() != depth {
        return false;
    }
    if !is_perfect(depth, len) {
        return false;
    }
    let mut items: Vec<Digest> = opening.values.clone();
    let mut width = len;
    let mut indices: Vec<usize> = q.to_vec();
    let mut j = depth;
    while j > 0 {
        j -= 1;
        match verify_level(
            prefix,
            len,
            j,
            &items,
            &opening.coset[depth - 1 - j],
            &indices,
            width,
        ) {
            None => return false,
            Some((next, next_indices, next_width)) => {
                items = next;
                indices = next_indices;
                width = next_width;
            }
        }
    }
    verify_cap(cap, &items, &indices, width)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hashers::sha256_byte_layout::{collection::Layer, Sha256Config};

    const PID: [u8; 32] = [0x5a; 32];
    const SID: [u8; 32] = [0xc3; 32];

    fn message(len: usize, salt: u8) -> Vec<Digest> {
        (0..len)
            .map(|i| {
                let mut symbol = [salt; 32];
                symbol[..8].copy_from_slice(&(i as u64).to_le_bytes());
                symbol
            })
            .collect()
    }

    fn unwrap(layer: &Layer) -> Vec<Digest> {
        let Layer::Digests(values) = layer;
        values.clone()
    }

    fn queries(n: usize) -> Vec<Vec<usize>> {
        let mut qs: Vec<Vec<usize>> = Vec::new();
        if n <= 8 {
            for mask in 1usize..1 << n {
                qs.push((0..n).filter(|i| mask >> i & 1 == 1).collect());
            }
        } else {
            qs.extend((0..n).step_by(5).map(|i| alloc::vec![i]));
            qs.push(alloc::vec![0, n - 1]);
            qs.push(alloc::vec![1, 2, n / 2, n - 2]);
            qs.push((0..n).collect());
        }
        qs
    }

    #[test]
    fn perfect_lengths() {
        assert!(!is_perfect(0, 1));
        assert!(is_perfect(1, 2));
        assert!(!is_perfect(1, 1));
        assert!(is_perfect(5, 32));
        assert!(!is_perfect(5, 31));
        assert!(!is_perfect(5, 64));
        assert!(!is_perfect(3, 0));
        assert!(!is_perfect(64, 0));
        assert!(!is_perfect(usize::MAX, 4));
    }

    /// Commit, open and verify agree with `Sha256Config::arity2` on every
    /// perfect length up to 2^7 and on many queries; tampering is rejected
    /// by both.
    #[test]
    fn agrees_with_the_library() {
        let prefix = separator_prefix(&PID, &SID).unwrap();
        for depth in 1..=7 {
            let n = 1usize << depth;
            let config = Sha256Config::arity2(&PID, &SID, depth, 1);
            let tree = config.tree().unwrap();
            let msg = message(n, depth as u8);

            let library = tree
                .commit_direct::<Vec<Digest>>(&msg.clone().into())
                .unwrap();
            let ours = commit(&prefix, depth, &msg).unwrap();
            assert_eq!(ours.commitment, library.commitment);
            assert_eq!(ours.commitment.len(), 1);
            assert_eq!(ours.trapdoor.salts, library.trapdoor.salts);
            let library_layers: Vec<Vec<Digest>> =
                library.trapdoor.layers.iter().map(unwrap).collect();
            assert_eq!(ours.trapdoor.layers, library_layers);

            for q in queries(n) {
                let lo = tree
                    .open_direct(msg.clone(), &library.trapdoor, &q)
                    .unwrap();
                let oo = open(depth, &msg, &ours.trapdoor, &q).unwrap();
                assert_eq!(oo.values, lo.values);
                assert_eq!(oo.salts, lo.salts);
                let lo_coset: Vec<Vec<Digest>> = lo.coset.iter().map(unwrap).collect();
                assert_eq!(oo.coset, lo_coset);

                let cap = &ours.commitment;
                assert!(verify(&prefix, depth, cap, n, &q, &oo));
                assert!(tree.verify_direct(&library.commitment, n, &q, &lo));

                // A changed value, coset node, length or cap is rejected by both.
                let mut bad = Opening {
                    values: oo.values.clone(),
                    salts: oo.salts.clone(),
                    coset: oo.coset.clone(),
                };
                bad.values[0][0] ^= 1;
                assert!(!verify(&prefix, depth, cap, n, &q, &bad));
                if let Some(t) = oo.coset.iter().position(|level| !level.is_empty()) {
                    let mut bad = Opening {
                        values: oo.values.clone(),
                        salts: oo.salts.clone(),
                        coset: oo.coset.clone(),
                    };
                    bad.coset[t][0][31] ^= 1;
                    assert!(!verify(&prefix, depth, cap, n, &q, &bad));
                    let mut short = Opening {
                        values: oo.values.clone(),
                        salts: oo.salts.clone(),
                        coset: oo.coset.clone(),
                    };
                    short.coset[t].pop();
                    assert!(!verify(&prefix, depth, cap, n, &q, &short));
                }
                assert!(!verify(&prefix, depth, cap, n + 1, &q, &oo));
                assert!(!verify(&prefix, depth, &[[0; 32]], n, &q, &oo));
                assert!(!verify(&prefix, depth, &[], n, &q, &oo));
            }
        }
    }

    /// Errors match the library's for the inputs both reject.
    #[test]
    fn errors_agree_with_the_library() {
        let prefix = separator_prefix(&PID, &SID).unwrap();
        let depth = 3;
        let config = Sha256Config::arity2(&PID, &SID, depth, 1);
        let tree = config.tree().unwrap();
        let msg = message(8, 1);
        let library = tree
            .commit_direct::<Vec<Digest>>(&msg.clone().into())
            .unwrap();
        let ours = commit(&prefix, depth, &msg).unwrap();
        for bad in [&[][..], &[8], &[2, 1], &[1, 1]] {
            assert_eq!(
                open(depth, &msg, &ours.trapdoor, bad).err(),
                tree.open_direct(msg.clone(), &library.trapdoor, bad).err()
            );
        }
        assert_eq!(
            commit(&prefix, depth, &message(9, 1)).err(),
            Some(TreeError::InvalidPlacement)
        );
        assert_eq!(
            commit(&prefix, depth, &[]).err(),
            Some(TreeError::InvalidPlacement)
        );
        let mut short = Trapdoor {
            salts: Vec::new(),
            layers: ours.trapdoor.layers.clone(),
        };
        short.layers.pop();
        assert_eq!(
            open(depth, &msg, &short, &[0]).err(),
            Some(TreeError::Trapdoor)
        );
        let opening = open(depth, &msg, &ours.trapdoor, &[0, 5]).unwrap();
        assert!(!verify(
            &prefix,
            depth,
            &ours.commitment,
            8,
            &[0, 6],
            &opening
        ));
        assert!(!verify(&prefix, depth, &ours.commitment, 8, &[0], &opening));
        assert!(!verify(
            &prefix,
            depth + 1,
            &ours.commitment,
            8,
            &[0, 5],
            &opening
        ));
    }
}
