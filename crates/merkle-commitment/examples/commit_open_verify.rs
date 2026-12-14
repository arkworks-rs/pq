//! Commit to salted rows, open a batch of positions, verify.
//!
//! ```sh
//! cargo run -p ark-mc --example commit_open_verify --features blake3
//! ```

#![allow(clippy::unwrap_used, clippy::expect_used)]

use ark_mc::hashers::blake3_byte_layout::{encoded_len, Blake3BasedConfig, Blake3Leaf, Digest28};

/// A row of the committed matrix, and its salt.
const ROW: usize = 512;
const SALT: usize = 16;

fn main() {
    // One configuration per protocol id: the ids are hashed into every vertex.
    let (protocol_id, session_id) = ([1u8; 32], [2u8; 32]);
    // 2^10 leaves under one root; a cap width above 1 commits to that many
    // sub-tree roots and shortens every opening.
    let (depth, cap_width) = (10, 1);
    let leaf = Blake3Leaf::<ROW, SALT, 28, { encoded_len(ROW + SALT) }>::default();
    let config = Blake3BasedConfig::arity2(&protocol_id, &session_id, depth, cap_width, leaf);
    let tree = config.tree().unwrap();

    let rows: Vec<[u8; ROW]> = (0..1000u32).map(|i| [i as u8; ROW]).collect();
    // Hiding needs one fresh uniform salt per row; these are placeholders.
    let salts: Vec<[u8; SALT]> = (0..1000u32).map(|i| [(i >> 3) as u8; SALT]).collect();

    // Prover: the commitment is what goes into the transcript; the trapdoor
    // (salts and tree layers) stays with the prover for opening.
    let committed = tree
        .commit_based::<_, Vec<Digest28>>(&rows, &salts)
        .unwrap();

    // Prover: one batch opening for sorted, distinct positions. It takes the
    // opened rows only, not the whole message.
    let positions = [3, 512, 999];
    let opened: Vec<[u8; ROW]> = positions.iter().map(|&i| rows[i]).collect();
    let opening = tree
        .open_based(&opened, &committed.trapdoor, &positions)
        .unwrap();

    // Verifier: the commitment, the message length and the positions.
    assert!(tree.verify_based(&committed.commitment, rows.len(), &positions, &opening));
    // A different position list does not verify.
    assert!(!tree.verify_based(&committed.commitment, rows.len(), &[3, 512, 998], &opening));
    println!(
        "committed to {} rows, opened and verified {} of them",
        rows.len(),
        positions.len()
    );
}
