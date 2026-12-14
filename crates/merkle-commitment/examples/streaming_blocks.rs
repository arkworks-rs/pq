//! Commit to rows as they are computed, block by block, from several threads.
//! Each block's leaves and the tree levels inside it are hashed while the rows
//! are in cache, and the full matrix of rows never has to exist.
//!
//! ```sh
//! cargo run -p ark-mc --example streaming_blocks --features blake3
//! ```

#![allow(clippy::unwrap_used, clippy::expect_used)]

use ark_mc::hashers::blake3_byte_layout::{encoded_len, Blake3BasedConfig, Blake3Leaf, Digest28};

const ROW: usize = 512;
const SALT: usize = 16;
const LEAVES: usize = 1 << 14;
/// Leaves per block: a power of two that divides the number of leaves.
const BLOCK: usize = 1 << 10;

/// Stands for the prover's work: an encoding, a transform.
fn compute_rows(range: std::ops::Range<usize>) -> Vec<[u8; ROW]> {
    range
        .map(|i| core::array::from_fn(|b| (i * 31 + b) as u8))
        .collect()
}

fn main() {
    let leaf = Blake3Leaf::<ROW, SALT, 28, { encoded_len(ROW + SALT) }>::default();
    let config = Blake3BasedConfig::arity2(&[1; 32], &[2; 32], 14, 1, leaf);
    let tree = config.tree().unwrap();
    let salts: Vec<[u8; SALT]> = (0..LEAVES).map(|i| [(i % 251) as u8; SALT]).collect();

    let (committed, ()) = tree
        .commit_blocks(LEAVES, BLOCK, salts.clone(), |blocks| {
            // Any scheduling works: here, four threads take blocks from a queue.
            let queue = std::sync::Mutex::new(blocks);
            std::thread::scope(|scope| {
                for _ in 0..4 {
                    scope.spawn(|| loop {
                        let Some(mut block) = queue.lock().unwrap().pop() else {
                            break;
                        };
                        let rows = compute_rows(block.range());
                        block.hash(&rows);
                    });
                }
            });
        })
        .unwrap();

    // The same commitment as hashing the whole message at once.
    let rows = compute_rows(0..LEAVES);
    let whole = tree
        .commit_based::<_, Vec<Digest28>>(&rows, &salts)
        .unwrap();
    assert_eq!(committed.commitment, whole.commitment);

    let positions = [7, 9000];
    let opened = [rows[7], rows[9000]];
    let opening = tree
        .open_based(&opened, &committed.trapdoor, &positions)
        .unwrap();
    assert!(tree.verify_based(&committed.commitment, LEAVES, &positions, &opening));
    println!("committed to {LEAVES} rows in blocks of {BLOCK} from 4 threads");
}
