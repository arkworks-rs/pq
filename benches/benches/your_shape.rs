//! Your tree shape against the code you would otherwise write.
//!
//! ```sh
//! ROW=512 SALT=16 LOG=18 cargo bench --features lib-hardware --bench your_shape
//! ```
//!
//! `ROW` and `SALT` are byte lengths (`SALT=0`: unsalted), `LOG` the log2 of
//! the number of leaves, `BLOCK_LOG` the log2 of the leaves hashed together
//! with their sub-tree (default 12). Prints wall-clock milliseconds, best of
//! `TRIALS` (default 5) after `WARM` (default 2) warm-ups, for:
//!
//! * `naive`: one keyed `blake3` call per leaf and per parent on the rayon
//!   pool, layer by layer. About twenty lines, no domain separation.
//! * `ark-mc`: `hash_row_leaves_into_slots` and
//!   `hash_vertex_slots_into_keyed`, block by block.
//!
//! With `GATE=<percent>` the process fails if ark-mc takes more than that
//! percentage of the naive time (CI uses it as a regression gate: both are
//! measured in the same process on the same machine).

use ark_mc::hashers::blake3_byte_layout::{
    hash_row_leaves_into_slots, layer_key, Binary28, SEPARATOR_LEN,
};
use ark_mc::Separator;
use rayon::prelude::*;
use std::time::Instant;

fn env(name: &str, default: usize) -> usize {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn best(mut f: impl FnMut() -> [u8; 28]) -> (f64, [u8; 28]) {
    let mut root = [0; 28];
    for _ in 0..env("WARM", 2) {
        root = f();
    }
    let mut ms = f64::MAX;
    for _ in 0..env("TRIALS", 5) {
        let t = Instant::now();
        root = f();
        ms = ms.min(t.elapsed().as_secs_f64() * 1e3);
    }
    (ms, root)
}

/// What one writes without a library: a keyed hash per leaf, then per pair.
fn naive(key: &[u8; 32], rows: &[u8], row: usize, salts: &[u8], salt: usize) -> [u8; 28] {
    let cut = |h: blake3::Hash| -> [u8; 28] { h.as_bytes()[..28].try_into().unwrap() };
    let mut layer: Vec<[u8; 28]> = rows
        .par_chunks(row)
        .enumerate()
        .map(|(i, r)| {
            let mut h = blake3::Hasher::new_keyed(key);
            h.update(r);
            h.update(&salts[i * salt..][..salt]);
            cut(h.finalize())
        })
        .collect();
    while layer.len() > 1 {
        layer = layer
            .par_chunks(2)
            .map(|pair| {
                let mut both = [0u8; 56];
                both[..28].copy_from_slice(&pair[0]);
                both[28..].copy_from_slice(&pair[1]);
                cut(blake3::keyed_hash(key, &both))
            })
            .collect();
    }
    layer[0]
}

/// The library, for rows whose length is a run-time parameter: each block
/// hashes its leaves and the levels inside it while they are in cache.
fn with_ark_mc(
    prefix: &[u8; SEPARATOR_LEN],
    rows: &[u8],
    row: usize,
    salts: &[u8],
    salt: usize,
    log: usize,
    block_log: usize,
) -> [u8; 28] {
    let n = 1usize << log;
    // Level `log` is the leaf layer, level 0 the root's.
    let layers: Vec<_> = (0..=log)
        .map(|level| {
            let separator = Separator::for_layer(prefix, n, level as u16);
            let key = layer_key(&separator);
            (separator, key)
        })
        .collect();
    let node = Binary28 { serial: true };
    let block = 1usize << block_log;
    // Each block returns the root of its sub-tree, in a 32-byte slot.
    let mut level: Vec<[u8; 32]> = rows
        .par_chunks(block * row)
        .enumerate()
        .map(|(b, block_rows)| {
            let first = b * block;
            let mut below = vec![[0u8; 32]; block];
            let (separator, key) = &layers[log];
            hash_row_leaves_into_slots::<28, 32>(
                key,
                &separator.starting_at(first),
                block_rows,
                row,
                &salts[first * salt..][..block * salt],
                salt,
                &mut below,
            )
            .unwrap();
            for t in 1..=block_log {
                let (separator, key) = &layers[log - t];
                let mut here = vec![[0u8; 32]; block >> t];
                node.hash_vertex_slots_into_keyed(key, &separator.starting_at(first >> t), &below, &mut here);
                below = here;
            }
            below[0]
        })
        .collect();
    for t in block_log + 1..=log {
        let (separator, key) = &layers[log - t];
        let mut here = vec![[0u8; 32]; level.len() / 2];
        node.hash_vertex_slots_into_keyed(key, separator, &level, &mut here);
        level = here;
    }
    level[0][..28].try_into().unwrap()
}

fn main() {
    let (row, salt, log) = (env("ROW", 512), env("SALT", 16), env("LOG", 18));
    let block_log = env("BLOCK_LOG", 12).min(log);
    let n = 1usize << log;
    println!(
        "{n} leaves (2^{log}) of {row} bytes + {salt}-byte salt, 28-byte digests, {} threads",
        rayon::current_num_threads()
    );
    let mut rows = vec![0u8; n * row];
    rows.par_chunks_mut(row).enumerate().for_each(|(i, r)| {
        let mut x = i as u64 ^ 0x9e3779b97f4a7c15;
        for b in r.iter_mut() {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            *b = x as u8;
        }
    });
    let salts: Vec<u8> = (0..n * salt).map(|i| (i % 251) as u8).collect();
    let prefix = Separator::<SEPARATOR_LEN>::prefix(&[1u8; 32], &[2u8; 32]).unwrap();

    let (naive_ms, _) = best(|| naive(&[7; 32], &rows, row, &salts, salt));
    let (ark_ms, _) = best(|| with_ark_mc(&prefix, &rows, row, &salts, salt, log, block_log));
    println!("naive (keyed blake3 per leaf and per parent)  {naive_ms:9.3} ms");
    println!("ark-mc (row and slot entries, block by block) {ark_ms:9.3} ms");
    let percent = 100.0 * ark_ms / naive_ms;
    println!("ark-mc takes {percent:.0}% of the naive time");
    let gate = env("GATE", 0);
    if gate > 0 && percent > gate as f64 {
        eprintln!("GATE: {percent:.0}% is above the allowed {gate}%");
        std::process::exit(1);
    }
}
