//! Commit, open and verify with the library's tree when the row length is a
//! run-time parameter: the rows are computed block by block on the caller's
//! threads, and each block is hashed while it is in cache.
//!
//! ```sh
//! cargo run -p ark-mc --example runtime_row_tree --features blake3
//! ```

#![allow(clippy::unwrap_used, clippy::expect_used)]

use ark_mc::hashers::blake3_byte_layout::Blake3RowsConfig;

const SALT: usize = 16;
const LEAVES: usize = 1 << 12;
/// Rows per block: a power of two that divides the number of rows.
const BLOCK: usize = 1 << 8;

/// Stands for the prover's work: the rows `range`, end to end.
fn compute_rows(range: std::ops::Range<usize>, row_len: usize) -> Vec<u8> {
    range
        .flat_map(|i| (0..row_len).map(move |b| (i * 31 + b) as u8))
        .collect()
}

fn main() {
    // Chosen by the protocol's parameters, not by the compiler.
    let row_len: usize = std::env::args()
        .nth(1)
        .map_or(320, |arg| arg.parse().expect("a row length in bytes"));
    let config = Blake3RowsConfig::<&[u8], SALT>::arity2(&[1; 32], &[2; 32], 12, 1, row_len)
        .expect("a row and its salt fit one BLAKE3 chunk");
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
                        block.hash(&compute_rows(block.range(), row_len));
                    });
                }
            });
        })
        .unwrap();

    // The same commitment as hashing the whole buffer at once.
    let rows = compute_rows(0..LEAVES, row_len);
    let whole = tree.commit_rows(&rows, salts).unwrap();
    assert_eq!(committed.commitment, whole.commitment);

    // Open rows 7 and 3000: an opened row is passed as a slice.
    let positions = [7, 3000];
    let opened: Vec<&[u8]> = positions
        .iter()
        .map(|&i| &rows[i * row_len..][..row_len])
        .collect();
    let opening = tree
        .open_based(&opened, &committed.trapdoor, &positions)
        .unwrap();
    assert!(tree.verify_based(&committed.commitment, LEAVES, &positions, &opening));
    println!("committed to {LEAVES} rows of {row_len} bytes in blocks of {BLOCK}; opened 2");
}
