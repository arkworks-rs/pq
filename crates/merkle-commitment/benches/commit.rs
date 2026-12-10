//! Commit-only measurements. See benches/README.md for timing boundaries.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test and benchmark code"
)]
use ark_hashers::{BatchCompression, Sha256};
use ark_mc::{
    CommitOutput, Floorplan, InternalLayerHasher, LayerAdapter, LeafLayerHasher, Separator,
};
use criterion::{criterion_group, criterion_main, BatchSize, BenchmarkId, Criterion, Throughput};
use std::{hint::black_box, time::Duration};

const SEP_LEN_BYTES: usize = 83;

fn compress_many<const N: usize>(inputs: &[[u8; N]], outputs: &mut [[u8; 32]]) {
    assert_eq!(inputs.len(), outputs.len());
    Sha256::<N>.compress_many(inputs, outputs);
}

struct Internal<const ARITY: usize, const ENCODED: usize>;
impl<const A: usize, const E: usize> InternalLayerHasher<SEP_LEN_BYTES> for Internal<A, E> {
    type Input = [[u8; 32]];
    type Output = Vec<[u8; 32]>;
    fn arity(&self) -> usize {
        A
    }
    fn hash_layer(
        &self,
        separator: &Separator<'_, SEP_LEN_BYTES>,
        input: &Self::Input,
    ) -> Self::Output {
        // Same batch encoding pattern as the crate's SHA-256 test hashers.
        let encoded: Vec<[u8; E]> = input
            .chunks(A)
            .enumerate()
            .map(|(index, children)| {
                let mut bytes = [0; E];
                bytes[..SEP_LEN_BYTES].copy_from_slice(&separator.for_node(index, children.len()));
                for (slot, child) in children.iter().enumerate() {
                    let start = SEP_LEN_BYTES + slot * 32;
                    bytes[start..start + 32].copy_from_slice(child);
                }
                bytes
            })
            .collect();
        let mut output = vec![[0; 32]; encoded.len()];
        compress_many(&encoded, &mut output);
        output
    }
}

struct LeafAdapter;
impl LayerAdapter for LeafAdapter {
    type Input = [[u8; 16]];
    type Output = Vec<[u8; 16]>;
    fn adapt_layer(&self, input: &Self::Input) -> Self::Output {
        input.to_vec()
    }
}
struct LeafHasher;
impl LeafLayerHasher<SEP_LEN_BYTES> for LeafHasher {
    type InputLayer = Vec<[u8; 16]>;
    type OutputLayer = Vec<[u8; 32]>;
    type Salt = [u8; 16];
    fn hash_layer(
        &self,
        separator: &Separator<'_, SEP_LEN_BYTES>,
        input: &Self::InputLayer,
        salts: &[Self::Salt],
    ) -> Self::OutputLayer {
        let encoded: Vec<[u8; 115]> = input
            .iter()
            .zip(salts)
            .enumerate()
            .map(|(index, (value, salt))| {
                let mut bytes = [0; 115];
                bytes[..83].copy_from_slice(&separator.for_node(index, 1));
                bytes[83..99].copy_from_slice(value);
                bytes[99..].copy_from_slice(salt);
                bytes
            })
            .collect();
        let mut output = vec![[0; 32]; encoded.len()];
        compress_many(&encoded, &mut output);
        output
    }
}
ark_mc::layer_collections! {
    mod collection<SEP_LEN_BYTES> {
        alphabets { Bytes32: [u8; 32] }
        hashers { binary: Internal<2, 147>, quaternary: Internal<4, 211> }
        adapters {}
    }
}
impl From<collection::Layer> for Vec<[u8; 32]> {
    fn from(layer: collection::Layer) -> Self {
        let collection::Layer::Bytes32(values) = layer;
        values
    }
}

fn values<const N: usize>(len: usize, tag: u8) -> Vec<[u8; N]> {
    (0..len)
        .map(|index| {
            let mut value = [tag; N];
            value[..8].copy_from_slice(&(index as u64).to_le_bytes());
            value
        })
        .collect()
}

fn commit(c: &mut Criterion) {
    let collections = collection::Collection::new(Internal::<2, 147>, Internal::<4, 211>);
    let prefix = Separator::<SEP_LEN_BYTES>::prefix(&[1; 32], &[2; 32]).unwrap();
    for (arity, key) in [
        (2usize, collection::HasherKey::binary),
        (4, collection::HasherKey::quaternary),
    ] {
        for capacity in [1usize << 10, 1 << 14, 1 << 20] {
            let depth = capacity.ilog(arity) as usize;
            let plan = Floorplan::new(vec![(collection::AdapterKey::Identity, key); depth]);
            for (shape, n, carry) in [
                ("full", capacity, false),
                ("ragged", capacity - 1, false),
                ("carry", capacity - 1, true),
            ] {
                // Carries are allowed below the root only. A wider cap accommodates
                // unabsorbed leftovers in the carry case without adding levels.
                let cap_width = if carry { depth } else { 1 };
                let mut placement = vec![carry; depth];
                placement[0] = false;
                let query = [0, n / 2, n - 1];
                let mut group = c.benchmark_group(format!("commit/arity{arity}/{shape}"));
                group.throughput(Throughput::Elements(n as u64));

                let message = values::<32>(n, 3);
                let tree = ark_mc::Tree::direct(
                    cap_width,
                    &collections,
                    &plan,
                    placement.as_slice(),
                    prefix,
                )
                .unwrap();
                assert!(tree.is_valid_placement(n));
                {
                    let output: CommitOutput<Vec<[u8; 32]>, (), _> =
                        tree.commit_direct(&(message.clone()).into()).unwrap();
                    let opening = tree
                        .open_direct(message.clone(), &output.trapdoor, &query)
                        .unwrap();
                    assert!(tree.verify_direct(&output.commitment, n, &query, &opening));
                }
                group.bench_with_input(BenchmarkId::new("direct", n), &message, |b, message| {
                    b.iter_batched(
                        || message.clone(),
                        |input| {
                            black_box(
                                tree.commit_direct::<Vec<[u8; 32]>>(&(black_box(input)).into())
                                    .unwrap(),
                            )
                        },
                        BatchSize::PerIteration,
                    );
                });
                drop(message);

                let message = values::<16>(n, 4);
                let salts = values::<16>(n, 5);
                let tree = ark_mc::Tree::based(
                    &LeafAdapter,
                    cap_width,
                    &collections,
                    &plan,
                    &LeafHasher,
                    placement.as_slice(),
                    prefix,
                )
                .unwrap();
                assert!(tree.is_valid_placement(n));
                {
                    let output: CommitOutput<Vec<[u8; 32]>, [u8; 16], _> =
                        tree.commit_based(&message, &salts).unwrap();
                    let queried: Vec<_> = query.iter().map(|&i| message[i]).collect();
                    let opening = tree.open_based(&queried, &output.trapdoor, &query).unwrap();
                    assert!(tree.verify_based(&output.commitment, n, &query, &opening));
                }
                group.bench_function(BenchmarkId::new("based", n), |b| {
                    b.iter_batched(
                        || (),
                        |_| {
                            black_box(
                                tree.commit_based::<_, Vec<[u8; 32]>>(
                                    black_box(&message),
                                    black_box(&salts),
                                )
                                .unwrap(),
                            )
                        },
                        BatchSize::PerIteration,
                    );
                });
                group.finish();
            }
        }
    }
}
criterion_group! { name = benches; config = Criterion::default().sample_size(20).warm_up_time(Duration::from_secs(1)).measurement_time(Duration::from_secs(3)); targets = commit }
criterion_main!(benches);
