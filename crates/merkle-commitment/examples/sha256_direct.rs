//! The smallest tree: SHA-256 over 32-byte symbols, no leaf hashing, no
//! salts. This is the configuration the Lean proofs cover (for a message of
//! exactly `2^depth` symbols).
//!
//! ```sh
//! cargo run -p ark-mc --example sha256_direct --features sha256
//! ```

#![allow(clippy::unwrap_used, clippy::expect_used)]

use ark_mc::hashers::sha256_byte_layout::{Digest, Sha256Config};

fn main() {
    let (depth, cap_width) = (10, 1);
    let config = Sha256Config::arity2(&[1; 32], &[2; 32], depth, cap_width);
    let tree = config.tree().unwrap();
    let message: Vec<Digest> = (0..700u32).map(|i| [i as u8; 32]).collect();

    let committed = tree
        .commit_direct::<Vec<Digest>>(&message.clone().into())
        .unwrap();
    let opening = tree
        .open_direct(message, &committed.trapdoor, &[3, 699])
        .unwrap();
    assert!(tree.verify_direct(&committed.commitment, 700, &[3, 699], &opening));
    println!("committed to 700 symbols, opened and verified 2");
}
