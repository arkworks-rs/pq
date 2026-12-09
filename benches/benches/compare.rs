//! Single-threaded comparison of Merkle commit / open / verify.
//!
//! Every tree commits to `n = 2^k` 32-byte symbols. "ours" and Winterfell use
//! the symbols as bottom-level children (n - 1 vertex hashes for a binary
//! tree). arkworks and Plonky3 hash every leaf first (n extra hashes); the
//! names say so. `LOGS=10,14,18,20` selects sizes, `QUERIES=32` the batch.

use ark_crypto_primitives::crh::sha256::Sha256 as ArkSha256;
use ark_crypto_primitives::crh::{CRHScheme, TwoToOneCRHScheme};
use ark_crypto_primitives::merkle_tree::{ByteDigestConverter, Config, MerkleTree as ArkTree};
use ark_mc::hashers::sha256_byte_layout::{Arity, Sha256Config};
use criterion::{black_box, criterion_group, criterion_main, BatchSize, BenchmarkId, Criterion};
use merkle_bench_compare::{b3_mid, b3_plain, sha2_mid, sha2_plain, Digest, Hash32, Sha2};
use p3_baby_bear::BabyBear;
use p3_commit::Mmcs;
use p3_field::PrimeCharacteristicRing;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Dimensions;
use p3_merkle_tree::MerkleTreeMmcs;
use p3_symmetric::{CompressionFunctionFromHasher, SerializingHasher};
use std::time::Duration;
use winter_crypto::hashers::Blake3_256;
use winter_crypto::{Digest as WinterDigest, Hasher, MerkleTree as WinterTree};
use winter_utils::{ByteReader, ByteWriter, Deserializable, DeserializationError, Serializable};
use winter_math::fields::f64::BaseElement;

fn message(n: usize) -> Vec<Digest> {
    let mut x = 0x9e3779b97f4a7c15u64;
    (0..n)
        .map(|_| {
            let mut d = [0u8; 32];
            for c in d.chunks_mut(8) {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                c.copy_from_slice(&x.to_le_bytes());
            }
            d
        })
        .collect()
}

fn queries(n: usize, count: usize) -> Vec<usize> {
    let mut x = 0x2545f4914f6cdd1du64;
    let mut q = std::collections::BTreeSet::new();
    while q.len() < count.min(n) {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        q.insert((x % n as u64) as usize);
    }
    q.into_iter().collect()
}

fn env_list(name: &str, default: &str) -> Vec<usize> {
    std::env::var(name)
        .unwrap_or_else(|_| default.into())
        .split(',')
        .map(|s| s.trim().parse().unwrap())
        .collect()
}

// ---- Winterfell on RustCrypto SHA-256 ------------------------------------
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(transparent)]
struct D32([u8; 32]);
impl WinterDigest for D32 {
    fn as_bytes(&self) -> [u8; 32] {
        self.0
    }
}
impl Serializable for D32 {
    fn write_into<W: ByteWriter>(&self, target: &mut W) {
        target.write_bytes(&self.0);
    }
}
impl Deserializable for D32 {
    fn read_from<R: ByteReader>(source: &mut R) -> Result<Self, DeserializationError> {
        Ok(D32(source.read_array()?))
    }
}
struct WinterSha2;
impl Hasher for WinterSha2 {
    type Digest = D32;
    const COLLISION_RESISTANCE: u32 = 128;
    fn hash(bytes: &[u8]) -> D32 {
        D32(Sha2::hash(bytes))
    }
    fn merge(values: &[D32; 2]) -> D32 {
        let mut data = [0u8; 64];
        data[..32].copy_from_slice(&values[0].0);
        data[32..].copy_from_slice(&values[1].0);
        D32(Sha2::hash(&data))
    }
    fn merge_many(values: &[D32]) -> D32 {
        D32(Sha2::hash(&values.iter().flat_map(|v| v.0).collect::<Vec<u8>>()))
    }
    fn merge_with_int(seed: D32, value: u64) -> D32 {
        let mut data = [0u8; 40];
        data[..32].copy_from_slice(&seed.0);
        data[32..].copy_from_slice(&value.to_le_bytes());
        D32(Sha2::hash(&data))
    }
}

// ---- arkworks on its bundled SHA-256 -------------------------------------
struct ArkCfg;
impl Config for ArkCfg {
    type Leaf = [u8];
    type LeafDigest = <ArkSha256 as CRHScheme>::Output;
    type LeafInnerDigestConverter = ByteDigestConverter<Self::LeafDigest>;
    type InnerDigest = <ArkSha256 as TwoToOneCRHScheme>::Output;
    type LeafHash = ArkSha256;
    type TwoToOneHash = ArkSha256;
}

// ---- Plonky3 --------------------------------------------------------------
type P3Sha = MerkleTreeMmcs<
    BabyBear,
    u8,
    SerializingHasher<p3_sha256::Sha256>,
    CompressionFunctionFromHasher<p3_sha256::Sha256, 2, 32>,
    2,
    32,
>;
type P3ShaRaw =
    MerkleTreeMmcs<BabyBear, u8, SerializingHasher<p3_sha256::Sha256>, p3_sha256::Sha256Compress, 2, 32>;
type P3B3 = MerkleTreeMmcs<
    BabyBear,
    u8,
    SerializingHasher<p3_blake3::Blake3>,
    CompressionFunctionFromHasher<p3_blake3::Blake3, 2, 32>,
    2,
    32,
>;

fn p3_matrix(n: usize) -> RowMajorMatrix<BabyBear> {
    let values = message(n)
        .iter()
        .flat_map(|d| {
            d.chunks(4)
                .map(|c| BabyBear::from_u32(u32::from_le_bytes(c.try_into().unwrap()) >> 2))
                .collect::<Vec<_>>()
        })
        .collect();
    RowMajorMatrix::new(values, 8)
}

macro_rules! ours {
    ($group:expr, $name:expr, $family:ident, $arity:expr, $log:expr, $msg:expr, $q:expr, $what:expr) => {{
        let depth = ($log as usize).div_ceil(($arity as usize).trailing_zeros() as usize);
        let config = $family::Config::new($arity, depth, 1);
        let tree = config.tree().unwrap();
        let layer = $family::Layer::Digests($msg.clone());
        let n = $msg.len();
        match $what {
            "commit" => {
                $group.bench_function($name, |b| {
                    b.iter(|| tree.commit_direct::<Vec<Digest>>(black_box(&layer)).unwrap())
                });
            }
            "open" => {
                let c = tree.commit_direct::<Vec<Digest>>(&layer).unwrap();
                $group.bench_function($name, |b| {
                    b.iter(|| {
                        let values = $q.iter().map(|&i| $msg[i]).collect();
                        tree.open_direct_at(&layer, values, &c.trapdoor, $q).unwrap()
                    })
                });
            }
            _ => {
                let c = tree.commit_direct::<Vec<Digest>>(&layer).unwrap();
                let o = tree.open_direct($msg.clone(), &c.trapdoor, $q).unwrap();
                assert!(tree.verify_direct(&c.commitment, n, $q, &o));
                $group.bench_function($name, |b| {
                    b.iter(|| tree.verify_direct(black_box(&c.commitment), n, $q, black_box(&o)))
                });
            }
        }
    }};
}

fn bench(c: &mut Criterion) {
    let logs = env_list("LOGS", "10,14,18");
    let nq = env_list("QUERIES", "32")[0];
    for what in ["commit", "open", "verify"] {
        for &log in &logs {
            let n = 1usize << log;
            let msg = message(n);
            let q = queries(n, nq);
            let q = &q[..];
            let mut group = c.benchmark_group(format!("{what}/2^{log}"));
            group
                .sample_size(if log >= 18 { 10 } else { 30 })
                .warm_up_time(Duration::from_millis(500))
                .measurement_time(Duration::from_secs(if log >= 18 { 6 } else { 2 }));

            if what == "commit" {
                // Hash floors: n - 1 hashes of the given input length.
                for len in [64usize, 147] {
                    group.bench_function(BenchmarkId::new("floor/sha2", format!("{len}B")), |b| {
                        let mut buf = [7u8; 147];
                        b.iter(|| {
                            let mut acc = 0u8;
                            for i in 0..n - 1 {
                                buf[..8].copy_from_slice(&(i as u64).to_le_bytes());
                                acc ^= Sha2::hash(black_box(&buf[..len]))[0];
                            }
                            acc
                        })
                    });
                }
                group.bench_function("floor/blake3/64B", |b| {
                    let mut buf = [7u8; 64];
                    b.iter(|| {
                        let mut acc = 0u8;
                        for i in 0..n - 1 {
                            buf[..8].copy_from_slice(&(i as u64).to_le_bytes());
                            acc ^= blake3::hash(black_box(&buf)).as_bytes()[0];
                        }
                        acc
                    })
                });
            }

            // ---- ours ----
            for (arity, tag, depth) in [
                (Arity::Two, "a2", log),
                (Arity::Four, "a4", log.div_ceil(2)),
                (Arity::Eight, "a8", log.div_ceil(3)),
            ] {
                let config = Sha256Config::new(&[1; 32], &[2; 32], arity, depth, 1);
                let tree = config.tree().unwrap();
                let layer = msg.clone().into();
                let name = if cfg!(feature = "lib-hardware") {
                    format!("ours/lib+hardware/{tag}")
                } else {
                    format!("ours/lib-own-sha256/{tag}")
                };
                let cm = tree.commit_direct::<Vec<Digest>>(&layer).unwrap();
                match what {
                    "commit" => {
                        group.bench_function(&name, |b| {
                            b.iter(|| tree.commit_direct::<Vec<Digest>>(black_box(&layer)).unwrap())
                        });
                    }
                    "open" => {
                        group.bench_function(&name, |b| {
                            b.iter(|| {
                                let values = q.iter().map(|&i| msg[i]).collect();
                                tree.open_direct_at(&layer, values, &cm.trapdoor, q).unwrap()
                            })
                        });
                    }
                    _ => {
                        let o = tree.open_direct(msg.clone(), &cm.trapdoor, q).unwrap();
                        group.bench_function(&name, |b| {
                            b.iter(|| tree.verify_direct(black_box(&cm.commitment), n, q, &o))
                        });
                    }
                }
            }
            ours!(group, "ours/sha2/a2", sha2_plain, 2, log, msg, q, what);
            ours!(group, "ours/sha2-mid/a2", sha2_mid, 2, log, msg, q, what);
            ours!(group, "ours/sha2-mid/a4", sha2_mid, 4, log, msg, q, what);
            ours!(group, "ours/sha2-mid/a8", sha2_mid, 8, log, msg, q, what);
            #[cfg(all(target_arch = "x86_64", target_feature = "sha", target_feature = "sse4.1"))]
            {
                use merkle_bench_compare::sha_ni4;
                ours!(group, "ours/sha-ni4/a2", sha_ni4, 2, log, msg, q, what);
                ours!(group, "ours/sha-ni4/a4", sha_ni4, 4, log, msg, q, what);
                ours!(group, "ours/sha-ni4/a8", sha_ni4, 8, log, msg, q, what);
            }
            ours!(group, "ours/blake3/a2", b3_plain, 2, log, msg, q, what);
            ours!(group, "ours/blake3-mid/a2", b3_mid, 2, log, msg, q, what);
            ours!(group, "ours/blake3/a8", b3_plain, 8, log, msg, q, what);

            // ---- ours, keyed BLAKE3 with 28-byte digests (one compression per vertex) ----
            if what == "commit" {
                use ark_mc::hashers::blake3_byte_layout::{collection28 as c28, SEPARATOR_LEN};
                use ark_mc::{DirectLeafLayer, Floorplan, MinHashes, Separator, Tree};
                let collection = c28::Collection::default();
                let floorplan = Floorplan::new(vec![
                    (c28::AdapterKey::Identity, c28::HasherKey::binary);
                    log
                ]);
                let prefix = Separator::<SEPARATOR_LEN>::prefix(&[1u8; 32], &[2u8; 32]).unwrap();
                let tree: Tree<'_, SEPARATOR_LEN, _, DirectLeafLayer<Vec<[u8; 28]>>, _> =
                    Tree::direct(1, &collection, &floorplan, MinHashes, prefix).unwrap();
                let layer = c28::Layer::Digests(
                    msg.iter().map(|d| d[..28].try_into().unwrap()).collect(),
                );
                group.bench_function("ours/blake3-keyed-28B/a2", |b| {
                    b.iter(|| tree.commit_direct::<Vec<[u8; 28]>>(black_box(&layer)).unwrap())
                });
            }

            // ---- Winterfell ----
            macro_rules! winter {
                ($name:expr, $h:ty) => {{
                    let leaves: Vec<<$h as Hasher>::Digest> = msg
                        .iter()
                        .map(|d| Deserializable::read_from_bytes(d).unwrap())
                        .collect();
                    match what {
                        "commit" => {
                            group.bench_function($name, |b| {
                                b.iter_batched(
                                    || leaves.clone(),
                                    |l| WinterTree::<$h>::new(l).unwrap(),
                                    BatchSize::LargeInput,
                                )
                            });
                        }
                        "open" => {
                            let t = WinterTree::<$h>::new(leaves.clone()).unwrap();
                            group.bench_function($name, |b| b.iter(|| t.prove_batch(q).unwrap()));
                        }
                        _ => {
                            let t = WinterTree::<$h>::new(leaves.clone()).unwrap();
                            let (lv, proof) = t.prove_batch(q).unwrap();
                            let root = *t.root();
                            group.bench_function($name, |b| {
                                b.iter(|| {
                                    WinterTree::<$h>::verify_batch(&root, q, &lv, &proof).unwrap()
                                })
                            });
                        }
                    }
                }};
            }
            winter!("winterfell/sha2", WinterSha2);
            winter!("winterfell/blake3", Blake3_256<BaseElement>);

            // ---- arkworks (hashes leaves) ----
            {
                let name = "arkworks/sha2/+leafhash";
                let leaves: Vec<&[u8]> = msg.iter().map(|d| &d[..]).collect();
                match what {
                    "commit" => {
                        group.bench_function(name, |b| {
                            b.iter(|| ArkTree::<ArkCfg>::new(&(), &(), leaves.iter()).unwrap())
                        });
                        let digests: Vec<Vec<u8>> = msg.iter().map(|d| d.to_vec()).collect();
                        group.bench_function("arkworks/sha2", |b| {
                            b.iter_batched(
                                || digests.clone(),
                                |d| ArkTree::<ArkCfg>::new_with_leaf_digest(&(), &(), d).unwrap(),
                                BatchSize::LargeInput,
                            )
                        });
                    }
                    "open" => {
                        let t = ArkTree::<ArkCfg>::new(&(), &(), leaves.iter()).unwrap();
                        group.bench_function(name, |b| {
                            b.iter(|| t.generate_multi_proof(q.iter().copied()).unwrap())
                        });
                    }
                    _ => {
                        let t = ArkTree::<ArkCfg>::new(&(), &(), leaves.iter()).unwrap();
                        let p = t.generate_multi_proof(q.iter().copied()).unwrap();
                        let root = t.root();
                        let opened: Vec<&[u8]> = q.iter().map(|&i| &msg[i][..]).collect();
                        assert!(p.verify(&(), &(), &root, opened.iter().copied()).unwrap());
                        group.bench_function(name, |b| {
                            b.iter(|| p.verify(&(), &(), &root, opened.iter().copied()).unwrap())
                        });
                    }
                }
            }

            // ---- Plonky3 (hashes leaves; one path per query) ----
            macro_rules! p3 {
                ($name:expr, $mmcs:expr) => {{
                    let mmcs = $mmcs;
                    let matrix = p3_matrix(n);
                    let dims = [Dimensions { width: 8, height: n }];
                    match what {
                        "commit" => {
                            group.bench_function($name, |b| {
                                b.iter_batched(
                                    || matrix.clone(),
                                    |m| mmcs.commit_matrix(m),
                                    BatchSize::LargeInput,
                                )
                            });
                        }
                        "open" => {
                            let (_, data) = mmcs.commit_matrix(matrix.clone());
                            group.bench_function($name, |b| {
                                b.iter(|| {
                                    q.iter().map(|&i| mmcs.open_batch(i, &data)).collect::<Vec<_>>()
                                })
                            });
                        }
                        _ => {
                            let (root, data) = mmcs.commit_matrix(matrix.clone());
                            let opened: Vec<_> =
                                q.iter().map(|&i| mmcs.open_batch(i, &data)).collect();
                            group.bench_function($name, |b| {
                                b.iter(|| {
                                    for (&i, o) in q.iter().zip(&opened) {
                                        mmcs.verify_batch(&root, &dims, i, o.into()).unwrap();
                                    }
                                })
                            });
                        }
                    }
                }};
            }
            let sha = p3_sha256::Sha256;
            p3!(
                "plonky3/sha2/+leafhash",
                P3Sha::new(SerializingHasher::new(sha), CompressionFunctionFromHasher::new(sha), 0)
            );
            p3!(
                "plonky3/sha2-rawcompress/+leafhash",
                P3ShaRaw::new(SerializingHasher::new(sha), p3_sha256::Sha256Compress, 0)
            );
            let b3 = p3_blake3::Blake3;
            p3!(
                "plonky3/blake3/+leafhash",
                P3B3::new(SerializingHasher::new(b3), CompressionFunctionFromHasher::new(b3), 0)
            );
            group.finish();
        }
    }
}

criterion_group!(benches, bench);
criterion_main!(benches);
