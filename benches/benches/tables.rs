//! The four README tables: single-threaded commit and verify, unsalted.
//!
//! - `sha256/2^20`, `blake3/2^20`: 2^20 digest-sized symbols.
//! - `sha256-wide/2^17`, `blake3-wide/2^17`: 2^17 symbols of 528 bytes, each
//!   hashed to a leaf digest first.
//!
//! Our rows are named by build: `ark-mc/portable/..` without the
//! `lib-hardware` feature and `ark-mc/hardware/..` with it. `LOG`, `WIDE_LOG`
//! and `QUERIES` override the sizes.

use ark_crypto_primitives::crh::sha256::Sha256 as ArkSha256;
use ark_crypto_primitives::crh::{CRHScheme, TwoToOneCRHScheme};
use ark_crypto_primitives::merkle_tree::{ByteDigestConverter, Config, MerkleTree as ArkTree};
use ark_mc::hashers::blake3_byte_layout::{Blake3Config, Blake3HidingConfig, Blake3Leaf, Digest28};
use ark_mc::hashers::sha256_byte_layout::{
    Arity, Digest, Sha256Config, Sha256HidingConfig, Sha256Leaf,
};
use criterion::{black_box, criterion_group, criterion_main, BatchSize, Criterion};
use merkle_bench_compare::{Hash32, Sha2};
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
use winter_math::fields::f64::BaseElement;
use winter_utils::{ByteReader, ByteWriter, Deserializable, DeserializationError, Serializable};

const ROW: usize = 528;
type Row = [u8; ROW];

#[cfg(feature = "lib-hardware")]
const BUILD: &str = "hardware";
#[cfg(not(feature = "lib-hardware"))]
const BUILD: &str = "portable";

fn bytes(n: usize) -> Vec<u8> {
    let mut x = 0x9e3779b97f4a7c15u64;
    let mut out = vec![0u8; n];
    for c in out.chunks_mut(8) {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        c.copy_from_slice(&x.to_le_bytes()[..c.len()]);
    }
    out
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

fn env(name: &str, default: usize) -> usize {
    std::env::var(name).ok().map(|s| s.parse().unwrap()).unwrap_or(default)
}

fn depth(log: usize, arity: Arity) -> usize {
    match arity {
        Arity::Two => log,
        Arity::Four => log.div_ceil(2),
        Arity::Eight => log.div_ceil(3),
    }
}

const ARITIES: [(Arity, &str); 3] = [(Arity::Two, "a2"), (Arity::Four, "a4"), (Arity::Eight, "a8")];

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
type P3B3 = MerkleTreeMmcs<
    BabyBear,
    u8,
    SerializingHasher<p3_blake3::Blake3>,
    CompressionFunctionFromHasher<p3_blake3::Blake3, 2, 32>,
    2,
    32,
>;

/// `n` rows of `row_bytes` bytes as a matrix of field elements, 4 bytes each.
fn p3_matrix(data: &[u8], row_bytes: usize) -> RowMajorMatrix<BabyBear> {
    let values = data
        .chunks(4)
        .map(|c| BabyBear::from_u32(u32::from_le_bytes(c.try_into().unwrap()) >> 2))
        .collect();
    RowMajorMatrix::new(values, row_bytes / 4)
}

macro_rules! p3 {
    ($group:expr, $name:expr, $mmcs:expr, $data:expr, $row:expr, $n:expr, $q:expr) => {{
        let mmcs = $mmcs;
        let matrix = p3_matrix($data, $row);
        let dims = [Dimensions { width: $row / 4, height: $n }];
        $group.bench_function(concat!($name, "/commit"), |b| {
            b.iter_batched(|| matrix.clone(), |m| mmcs.commit_matrix(m), BatchSize::LargeInput)
        });
        let (root, tree) = mmcs.commit_matrix(matrix.clone());
        let opened: Vec<_> = $q.iter().map(|&i| mmcs.open_batch(i, &tree)).collect();
        $group.bench_function(concat!($name, "/verify"), |b| {
            b.iter(|| {
                for (&i, o) in $q.iter().zip(&opened) {
                    mmcs.verify_batch(&root, &dims, i, o.into()).unwrap();
                }
            })
        });
    }};
}

/// Winterfell over digest-sized symbols (`wide = false`: the symbols are the
/// leaves) or over rows it hashes to leaves first, in commit and in verify.
macro_rules! winter {
    ($group:expr, $name:expr, $h:ty, $rows:expr, $q:expr, $wide:expr) => {{
        let leaves_of = |rows: &[&[u8]]| -> Vec<<$h as Hasher>::Digest> {
            rows.iter()
                .map(|r| {
                    if $wide {
                        <$h as Hasher>::hash(r)
                    } else {
                        Deserializable::read_from_bytes(r).unwrap()
                    }
                })
                .collect()
        };
        if $wide {
            $group.bench_function(concat!($name, "/commit"), |b| {
                b.iter(|| WinterTree::<$h>::new(leaves_of(black_box($rows))).unwrap())
            });
        } else {
            // The symbols are the leaves: converting them is not part of the commit.
            let leaves = leaves_of($rows);
            $group.bench_function(concat!($name, "/commit"), |b| {
                b.iter_batched(
                    || leaves.clone(),
                    |l| WinterTree::<$h>::new(l).unwrap(),
                    BatchSize::LargeInput,
                )
            });
        }
        let t = WinterTree::<$h>::new(leaves_of($rows)).unwrap();
        let (_, proof) = t.prove_batch($q).unwrap();
        let root = *t.root();
        let opened: Vec<&[u8]> = $q.iter().map(|&i| $rows[i]).collect();
        $group.bench_function(concat!($name, "/verify"), |b| {
            b.iter(|| {
                let lv = leaves_of(black_box(&opened));
                WinterTree::<$h>::verify_batch(&root, $q, &lv, &proof).unwrap()
            })
        });
    }};
}

fn settings(group: &mut criterion::BenchmarkGroup<'_, criterion::measurement::WallTime>) {
    group
        .sample_size(10)
        .warm_up_time(Duration::from_millis(500))
        .measurement_time(Duration::from_secs(2));
}

fn bench(c: &mut Criterion) {
    let (pid, sid) = ([1u8; 32], [2u8; 32]);
    let nq = env("QUERIES", 32);

    // ------------------------------------------------ 2^20 digest-sized symbols
    let log = env("LOG", 20);
    let n = 1usize << log;
    let data = bytes(32 * n);
    let symbols: Vec<Digest> = data.chunks(32).map(|c| c.try_into().unwrap()).collect();
    let refs: Vec<&[u8]> = data.chunks(32).collect();
    let q = queries(n, nq);
    let q = &q[..];

    {
        let mut group = c.benchmark_group(format!("sha256/2^{log}"));
        settings(&mut group);
        for (arity, tag) in ARITIES {
            let config = Sha256Config::new(&pid, &sid, arity, depth(log, arity), 1);
            let tree = config.tree().unwrap();
            let layer = symbols.clone().into();
            group.bench_function(format!("ark-mc/{BUILD}/{tag}/commit"), |b| {
                b.iter(|| tree.commit_direct::<Vec<Digest>>(black_box(&layer)).unwrap())
            });
            let committed = tree.commit_direct::<Vec<Digest>>(&layer).unwrap();
            let opening = tree.open_direct(symbols.clone(), &committed.trapdoor, q).unwrap();
            assert!(tree.verify_direct(&committed.commitment, n, q, &opening));
            group.bench_function(format!("ark-mc/{BUILD}/{tag}/verify"), |b| {
                b.iter(|| tree.verify_direct(black_box(&committed.commitment), n, q, &opening))
            });
        }
        winter!(group, "winterfell", WinterSha2, &refs[..], q, false);
        {
            let digests: Vec<Vec<u8>> = symbols.iter().map(|d| d.to_vec()).collect();
            group.bench_function("arkworks/commit", |b| {
                b.iter_batched(
                    || digests.clone(),
                    |d| ArkTree::<ArkCfg>::new_with_leaf_digest(&(), &(), d).unwrap(),
                    BatchSize::LargeInput,
                )
            });
        }
        let sha = p3_sha256::Sha256;
        p3!(
            group,
            "plonky3+leafhash",
            P3Sha::new(SerializingHasher::new(sha), CompressionFunctionFromHasher::new(sha), 0),
            &data,
            32,
            n,
            q
        );
        group.finish();
    }

    {
        let mut group = c.benchmark_group(format!("blake3/2^{log}"));
        settings(&mut group);
        let symbols28: Vec<Digest28> = symbols.iter().map(|d| d[..28].try_into().unwrap()).collect();
        for (arity, tag) in ARITIES {
            let config = Blake3Config::new(&pid, &sid, arity, depth(log, arity), 1);
            let tree = config.tree().unwrap();
            let layer = symbols28.clone().into();
            group.bench_function(format!("ark-mc/{BUILD}/{tag}/commit"), |b| {
                b.iter(|| tree.commit_direct::<Vec<Digest28>>(black_box(&layer)).unwrap())
            });
            let committed = tree.commit_direct::<Vec<Digest28>>(&layer).unwrap();
            let opening = tree.open_direct(symbols28.clone(), &committed.trapdoor, q).unwrap();
            assert!(tree.verify_direct(&committed.commitment, n, q, &opening));
            group.bench_function(format!("ark-mc/{BUILD}/{tag}/verify"), |b| {
                b.iter(|| tree.verify_direct(black_box(&committed.commitment), n, q, &opening))
            });
        }
        winter!(group, "winterfell", Blake3_256<BaseElement>, &refs[..], q, false);
        let b3 = p3_blake3::Blake3;
        p3!(
            group,
            "plonky3+leafhash",
            P3B3::new(SerializingHasher::new(b3), CompressionFunctionFromHasher::new(b3), 0),
            &data,
            32,
            n,
            q
        );
        group.finish();
    }

    // ------------------------------------------------ 2^17 symbols of 528 bytes
    let log = env("WIDE_LOG", 17);
    let n = 1usize << log;
    let data = bytes(ROW * n);
    let rows: Vec<Row> = data.chunks(ROW).map(|c| c.try_into().unwrap()).collect();
    let refs: Vec<&[u8]> = data.chunks(ROW).collect();
    let q = queries(n, nq);
    let q = &q[..];
    let queried: Vec<Row> = q.iter().map(|&i| rows[i]).collect();

    {
        let mut group = c.benchmark_group(format!("sha256-wide/2^{log}"));
        settings(&mut group);
        let salts = vec![(); n];
        for (arity, tag) in ARITIES {
            let leaf = Sha256Leaf::<ROW, { 83 + ROW }>;
            let config = Sha256HidingConfig::new(&pid, &sid, arity, depth(log, arity), 1, leaf);
            let tree = config.tree().unwrap();
            group.bench_function(format!("ark-mc/{BUILD}/{tag}/commit"), |b| {
                b.iter(|| tree.commit_based::<_, Vec<Digest>>(black_box(&rows), &salts).unwrap())
            });
            let committed = tree.commit_based::<_, Vec<Digest>>(&rows, &salts).unwrap();
            let opening = tree.open_based(&queried, &committed.trapdoor, q).unwrap();
            assert!(tree.verify_based(&committed.commitment, n, q, &opening));
            group.bench_function(format!("ark-mc/{BUILD}/{tag}/verify"), |b| {
                b.iter(|| tree.verify_based(black_box(&committed.commitment), n, q, &opening))
            });
        }
        winter!(group, "winterfell", WinterSha2, &refs[..], q, true);
        {
            group.bench_function("arkworks/commit", |b| {
                b.iter(|| ArkTree::<ArkCfg>::new(&(), &(), refs.iter().copied()).unwrap())
            });
            let t = ArkTree::<ArkCfg>::new(&(), &(), refs.iter().copied()).unwrap();
            let p = t.generate_multi_proof(q.iter().copied()).unwrap();
            let root = t.root();
            let opened: Vec<&[u8]> = q.iter().map(|&i| refs[i]).collect();
            assert!(p.verify(&(), &(), &root, opened.iter().copied()).unwrap());
            group.bench_function("arkworks/verify", |b| {
                b.iter(|| p.verify(&(), &(), &root, opened.iter().copied()).unwrap())
            });
        }
        let sha = p3_sha256::Sha256;
        p3!(
            group,
            "plonky3",
            P3Sha::new(SerializingHasher::new(sha), CompressionFunctionFromHasher::new(sha), 0),
            &data,
            ROW,
            n,
            q
        );
        group.finish();
    }

    {
        let mut group = c.benchmark_group(format!("blake3-wide/2^{log}"));
        settings(&mut group);
        let salts = vec![[0u8; 0]; n];
        for (arity, tag) in ARITIES {
            // 528 bytes and the 8-byte tag fill nine 64-byte blocks.
            let leaf = Blake3Leaf::<ROW, 0, 28, 576> { serial: true };
            let config =
                Blake3HidingConfig::new(&pid, &sid, arity, depth(log, arity), 1, leaf, true);
            let tree = config.tree().unwrap();
            group.bench_function(format!("ark-mc/{BUILD}/{tag}/commit"), |b| {
                b.iter(|| tree.commit_based::<_, Vec<Digest28>>(black_box(&rows), &salts).unwrap())
            });
            let committed = tree.commit_based::<_, Vec<Digest28>>(&rows, &salts).unwrap();
            let opening = tree.open_based(&queried, &committed.trapdoor, q).unwrap();
            assert!(tree.verify_based(&committed.commitment, n, q, &opening));
            group.bench_function(format!("ark-mc/{BUILD}/{tag}/verify"), |b| {
                b.iter(|| tree.verify_based(black_box(&committed.commitment), n, q, &opening))
            });
        }
        winter!(group, "winterfell", Blake3_256<BaseElement>, &refs[..], q, true);
        let b3 = p3_blake3::Blake3;
        p3!(
            group,
            "plonky3",
            P3B3::new(SerializingHasher::new(b3), CompressionFunctionFromHasher::new(b3), 0),
            &data,
            ROW,
            n,
            q
        );
        group.finish();
    }
}

criterion_group!(benches, bench);
criterion_main!(benches);
