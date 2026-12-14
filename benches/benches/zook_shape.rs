//! A Zook-shaped commitment: 9·2^17 leaves of 528 bytes (512-byte row plus a
//! 16-byte salt), binary tree of 28-byte keyed-BLAKE3 digests under a cap of 9.
//!
//! Prints wall-clock milliseconds, best and median of `TRIALS` (default 3)
//! after `WARM` (default 2) warm-ups, at the thread count of the rayon pool.

use ark_mc::hashers::blake3_byte_layout::{
    layer_key, Arity, Blake3BasedConfig, Blake3Leaf, Blake3RowsConfig, Digest28,
};
use ark_mc::InternalRangeHasher;
use rayon::prelude::*;
use std::time::Instant;

const ROW: usize = 512;
const SALT: usize = 16;
const LEAF_ENCODED: usize = 576;
/// Leaves per streamed block: about 2 MiB of rows.
const BLOCK: usize = 4096;

fn env(name: &str, default: usize) -> usize {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn time<T>(label: &str, mut f: impl FnMut() -> T) -> T {
    let (warm, trials) = (env("WARM", 2), env("TRIALS", 3));
    let mut last = None;
    for _ in 0..warm {
        last = Some(f());
    }
    let mut ms: Vec<f64> = (0..trials)
        .map(|_| {
            let t = Instant::now();
            last = Some(f());
            t.elapsed().as_secs_f64() * 1e3
        })
        .collect();
    ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
    println!("{label:<44} best {:8.3} ms   median {:8.3} ms", ms[0], ms[ms.len() / 2]);
    last.unwrap()
}

fn main() {
    let log = env("LOG", 17);
    let n = 9usize << log;
    let threads = rayon::current_num_threads();
    println!("leaves {n} (9*2^{log}), {ROW}+{SALT} bytes each, threads {threads}");

    let mut rows = vec![[0u8; ROW]; n];
    rows.par_iter_mut().enumerate().for_each(|(i, r)| {
        let mut x = i as u64 ^ 0x9e3779b97f4a7c15;
        for c in r.chunks_mut(8) {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            c.copy_from_slice(&x.to_le_bytes());
        }
    });
    let salts: Vec<[u8; SALT]> = (0..n).map(|i| [(i % 251) as u8; SALT]).collect();

    let leaf = Blake3Leaf::<ROW, SALT, 28, LEAF_ENCODED>::default();
    let config = Blake3BasedConfig::new(&[1; 32], &[2; 32], Arity::Two, log, 9, leaf, false);
    let tree = config.tree().unwrap();

    // Fused: each block hashes its leaves and then its own bottom LEVELS
    // levels while the digests are in cache; the tree resumes above them.
    {
        const LEVELS: usize = 12;
        let mut leaves = vec![[0u8; 28]; n];
        let mut lower: Vec<Vec<Digest28>> = (1..=LEVELS).map(|l| vec![[0u8; 28]; n >> l]).collect();
        let (warm, trials) = (env("WARM", 2), env("TRIALS", 3));
        let mut ms = Vec::new();
        for i in 0..warm + trials {
            let t = Instant::now();
            {
                // Split every buffer into per-block pieces, one task per block.
                let mut parts: Vec<Vec<&mut [Digest28]>> =
                    lower.iter_mut().enumerate().map(|(l, v)| v.chunks_mut(BLOCK >> (l + 1)).collect()).collect();
                let mut tasks = Vec::new();
                for (b, out) in leaves.chunks_mut(BLOCK).enumerate().rev() {
                    let mine: Vec<&mut [Digest28]> = parts.iter_mut().map(|p| p.pop().unwrap()).collect();
                    tasks.push((b, out, mine));
                }
                tasks.into_par_iter().for_each(|(b, out, mut mine)| {
                    let first = b * BLOCK;
                    let end = first + out.len();
                    tree.hash_leaves_into(n, first, &rows[first..end], &salts[first..end], out).unwrap();
                    for l in 0..LEVELS {
                        let sep = tree.level_separator(n, log - 1 - l).starting_at(first >> (l + 1));
                        let (below, here) = if l == 0 {
                            (&*out, &mut mine[0])
                        } else {
                            let (a, b) = mine.split_at_mut(l);
                            (&*a[l - 1], &mut b[0])
                        };
                        config.binary().hash_vertices_into(&sep, below, here);
                    }
                });
            }
            let e_hash = t.elapsed().as_secs_f64() * 1e3;
            let l = std::mem::take(&mut leaves);
            let lw: Vec<_> = lower.iter_mut().map(|v| std::mem::take(v).into()).collect();
            let s = salts.clone();
            let t2 = Instant::now();
            let c = tree.commit_leaf_digests_above::<Vec<Digest28>>(l.into(), lw, s).unwrap();
            let e_top = t2.elapsed().as_secs_f64() * 1e3;
            if i >= warm {
                ms.push((e_hash + e_top, e_hash, e_top));
            }
            let mut layers = c.trapdoor.layers.into_iter();
            leaves = layers.next().unwrap().into();
            for v in lower.iter_mut() {
                *v = layers.next().unwrap().into();
            }
        }
        ms.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
        println!(
            "{:<44} best {:8.3} ms   median {:8.3} ms   (best: blocks {:.3} + top {:.3})",
            "fused leaves + 12 levels per block, buffers reused", ms[0].0, ms[ms.len() / 2].0, ms[0].1, ms[0].2
        );
    }

    // The same through `commit_blocks`, which owns the buffers and the levels.
    let typed_cap = {
        let (warm, trials) = (env("WARM", 2), env("TRIALS", 3));
        let mut ms = Vec::new();
        let mut cap = Vec::new();
        for i in 0..warm + trials {
            let s = salts.clone();
            let t = Instant::now();
            let (c, ()) = tree
                .commit_blocks(n, BLOCK, s, |blocks| {
                    blocks.into_par_iter().for_each(|mut block| block.hash(&rows[block.range()]));
                })
                .unwrap();
            if i >= warm {
                ms.push(t.elapsed().as_secs_f64() * 1e3);
            }
            cap = c.commitment;
        }
        ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
        println!("{:<44} best {:8.3} ms   median {:8.3} ms", "commit_blocks (leaves + 12 levels per block)", ms[0], ms[ms.len() / 2]);
        cap
    };

    // The same tree with the row length given at run time: `commit_blocks`
    // on byte rows, then the whole buffer at once against `commit_based`.
    {
        let row_len = std::hint::black_box(ROW);
        let rows_config =
            Blake3RowsConfig::<&[u8], SALT>::new(&[1; 32], &[2; 32], Arity::Two, log, 9, row_len, false).unwrap();
        let rows_tree = rows_config.tree().unwrap();
        let flat = rows.as_flattened();
        let (warm, trials) = (env("WARM", 2), env("TRIALS", 3));
        let mut ms = Vec::new();
        for i in 0..warm + trials {
            let s = salts.clone();
            let t = Instant::now();
            let (c, ()) = rows_tree
                .commit_blocks(n, BLOCK, s, |blocks| {
                    blocks.into_par_iter().for_each(|mut block| {
                        let range = block.range();
                        block.hash(&flat[range.start * row_len..range.end * row_len]);
                    });
                })
                .unwrap();
            if i >= warm {
                ms.push(t.elapsed().as_secs_f64() * 1e3);
            }
            assert_eq!(c.commitment, typed_cap);
        }
        ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
        println!("{:<44} best {:8.3} ms   median {:8.3} ms", "commit_blocks, run-time row length", ms[0], ms[ms.len() / 2]);

        let whole = time("commit_based (typed rows, copies them)", || {
            tree.commit_based::<_, Vec<Digest28>>(&rows, &salts).unwrap()
        });
        let run_time = time("commit_rows, run-time row length", || rows_tree.commit_rows(flat, salts.clone()).unwrap());
        assert_eq!((&whole.commitment, &run_time.commitment), (&typed_cap, &typed_cap));
    }

    // Streaming leaf entry: one call per block, blocks spread over the pool.
    let mut leaves = vec![[0u8; 28]; n];
    time("leaf hashing, streamed per 4096-leaf block", || {
        leaves.par_chunks_mut(BLOCK).enumerate().for_each(|(b, out)| {
            let first = b * BLOCK;
            let end = first + out.len();
            tree.hash_leaves_into(n, first, &rows[first..end], &salts[first..end], out).unwrap();
        });
    });

    // The slot entries, for a caller that keeps 28-byte digests in 32-byte
    // slots: leaves, then the layer above them, one call per block, against
    // the range entry on the same layer.
    {
        let level = tree.level_separator(n, log);
        let key = layer_key(&level);
        let mut slots = vec![[0u8; 32]; n];
        time("leaf hashing, slot entry per block", || {
            slots.par_chunks_mut(BLOCK).enumerate().for_each(|(b, out)| {
                let first = b * BLOCK;
                let end = first + out.len();
                leaf.hash_leaf_slots_into_keyed(&key, &level.starting_at(first), &rows[first..end], &salts[first..end], out);
            });
        });
        assert!(slots.iter().zip(&leaves).all(|(slot, digest)| slot[..28] == digest[..] && slot[28..] == [0; 4]));

        let above = tree.level_separator(n, log - 1);
        let key = layer_key(&above);
        let mut plain = vec![[0u8; 28]; n / 2];
        time("first parent layer, range entry per block", || {
            plain.par_chunks_mut(BLOCK / 2).zip(leaves.par_chunks(BLOCK)).enumerate().for_each(|(b, (out, below))| {
                config.binary().hash_vertices_into(&above.starting_at(b * BLOCK / 2), below, out);
            });
        });
        let mut wide = vec![[0u8; 32]; n / 2];
        time("first parent layer, slot entry per block", || {
            wide.par_chunks_mut(BLOCK / 2).zip(slots.par_chunks(BLOCK)).enumerate().for_each(|(b, (out, below))| {
                config.binary().hash_vertex_slots_into_keyed(&key, &above.starting_at(b * BLOCK / 2), below, out);
            });
        });
        assert!(wide.iter().zip(&plain).all(|(slot, digest)| slot[..28] == digest[..]));
    }

    // Parents: commit from the leaf digests (ownership passes in; nothing is copied).
    let committed = time("parents: commit_leaf_digests", || {
        let l = std::mem::take(&mut leaves);
        let s = salts.clone();
        let t = Instant::now();
        let c = tree.commit_leaf_digests::<Vec<Digest28>>(l.into(), s).unwrap();
        let _ = t;
        leaves = Vec::<Digest28>::from(c.trapdoor.layers[0].clone());
        c
    });
    println!("cap digests: {}", committed.commitment.len());

    // The same without the bookkeeping the closure above adds (clone of salts and leaves).
    {
        let (warm, trials) = (env("WARM", 2), env("TRIALS", 3));
        let mut ms = Vec::new();
        for i in 0..warm + trials {
            let l = leaves.clone();
            let s = salts.clone();
            let t = Instant::now();
            let c = tree.commit_leaf_digests::<Vec<Digest28>>(l.into(), s).unwrap();
            let e = t.elapsed().as_secs_f64() * 1e3;
            if i >= warm {
                ms.push(e);
            }
            assert_eq!(c.commitment, committed.commitment);
        }
        ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
        println!("{:<44} best {:8.3} ms   median {:8.3} ms", "parents only (timed inside)", ms[0], ms[ms.len() / 2]);
    }

    // Materialised path for comparison: adapter copy, then leaves, then parents.
    let whole = time("commit_based (materialised message)", || {
        tree.commit_based::<_, Vec<Digest28>>(&rows, &salts).unwrap()
    });
    assert_eq!(whole.commitment, committed.commitment);

    // Opening and verification of a batch of queries.
    let nq = env("QUERIES", 128);
    let mut x = 0x2545f4914f6cdd1du64;
    let mut q = std::collections::BTreeSet::new();
    while q.len() < nq {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        q.insert((x % n as u64) as usize);
    }
    let q: Vec<usize> = q.into_iter().collect();
    let values: Vec<[u8; ROW]> = q.iter().map(|&i| rows[i]).collect();
    let opening = time(&format!("open {nq} queries"), || {
        tree.open_based(&values, &committed.trapdoor, &q).unwrap()
    });
    let path_bytes: usize = opening
        .coset
        .iter()
        .map(|l| Vec::<Digest28>::from(l.clone()).len() * 28)
        .sum();
    println!("path digests for {nq} queries: {path_bytes} bytes");
    let ok = time(&format!("verify {nq} queries"), || {
        tree.verify_based(&committed.commitment, n, &q, &opening)
    });
    assert!(ok);
}
