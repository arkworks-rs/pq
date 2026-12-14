//! Leaf and parent hashing for a prover whose row length is a run-time
//! parameter and that keeps its own tree: 28-byte digests in 32-byte slots.
//! The digests are those of the typed tree, so the library's verifier
//! accepts openings built from this storage.
//!
//! ```sh
//! cargo run -p ark-mc --example runtime_rows --features blake3
//! ```

#![allow(clippy::unwrap_used, clippy::expect_used)]

use ark_mc::hashers::blake3_byte_layout::{
    encoded_len, hash_row_leaves_into_slots, layer_key, Binary28, Blake3BasedConfig, Blake3Leaf,
    Digest28, SEPARATOR_LEN,
};
use ark_mc::Separator;

/// The root of a binary tree over `rows` (`row_len` bytes each, a power of
/// two of them), with every digest in a 32-byte slot.
fn root(
    prefix: &[u8; SEPARATOR_LEN],
    rows: &[u8],
    row_len: usize,
    salts: &[u8],
    salt_len: usize,
) -> [u8; 32] {
    let n = rows.len() / row_len;
    let depth = n.trailing_zeros() as u16;
    // The leaf layer is level `depth`; level 0 holds the root.
    let separator = Separator::for_layer(prefix, n, depth);
    let mut layer = vec![[0u8; 32]; n];
    hash_row_leaves_into_slots::<28, 32>(
        &layer_key(&separator),
        &separator,
        rows,
        row_len,
        salts,
        salt_len,
        &mut layer,
    )
    .expect("a row and its salt fit one BLAKE3 chunk");
    let node = Binary28::default();
    for level in (0..depth).rev() {
        let separator = Separator::for_layer(prefix, n, level);
        let mut parents = vec![[0u8; 32]; layer.len() / 2];
        // Derive the key once per layer; pass `separator.starting_at(first)`
        // when hashing a layer in several runs.
        node.hash_vertex_slots_into_keyed(&layer_key(&separator), &separator, &layer, &mut parents);
        layer = parents;
    }
    layer[0]
}

fn main() {
    let (row_len, salt_len, n) = (320, 16, 1 << 8);
    let rows: Vec<u8> = (0..n * row_len).map(|i| (i * 7) as u8).collect();
    let salts: Vec<u8> = (0..n * salt_len).map(|i| (i * 13) as u8).collect();
    let (protocol_id, session_id) = ([1u8; 32], [2u8; 32]);
    let prefix = Separator::<SEPARATOR_LEN>::prefix(&protocol_id, &session_id).unwrap();
    let root = root(&prefix, &rows, row_len, &salts, salt_len);
    assert_eq!(root[28..], [0; 4]);

    // The typed tree of the same shape commits to the same root.
    let leaf = Blake3Leaf::<320, 16, 28, { encoded_len(320 + 16) }>::default();
    let config = Blake3BasedConfig::arity2(&protocol_id, &session_id, 8, 1, leaf);
    let committed = config
        .tree()
        .unwrap()
        .commit_based::<_, Vec<Digest28>>(rows.as_chunks::<320>().0, salts.as_chunks::<16>().0)
        .unwrap();
    assert_eq!(committed.commitment[0][..], root[..28]);
    println!("root of {n} rows of {row_len} bytes: {:02x?}…", &root[..4]);
}
