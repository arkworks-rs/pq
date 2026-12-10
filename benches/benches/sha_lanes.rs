//! Cost of one SHA-256 compression by number of interleaved streams.
//! Each case hashes 4800 messages whose 83-byte suffix is two blocks.
use ark_hardware::ark_hashers::sha256::Sha256;
use criterion::{black_box, criterion_group, criterion_main, Criterion};
use merkle_bench_compare::{Hash32, Sha2};
use std::time::Duration;

const N: usize = 4800;

fn lanes<const L: usize>(sha: Sha256, mid: &[u32; 8], input: &[[u8; 83]], out: &mut [[u8; 32]]) {
    for (i, o) in input.chunks_exact(L).zip(out.chunks_exact_mut(L)) {
        let d = sha.digest_suffixes::<L>(mid, 64, core::array::from_fn(|l| &i[l][..]));
        o.copy_from_slice(&d);
    }
}

fn bench(c: &mut Criterion) {
    let sha = Sha256::detect().expect("SHA instructions");
    let mid = [0x6a09e667u32, 1, 2, 3, 4, 5, 6, 7];
    let input: Vec<[u8; 83]> = (0..N).map(|i| [i as u8; 83]).collect();
    let mut out = vec![[0u8; 32]; N];
    let mut group = c.benchmark_group("lanes");
    group.sample_size(10).warm_up_time(Duration::from_millis(300)).measurement_time(Duration::from_secs(1));
    macro_rules! case {
        ($l:literal) => {
            group.bench_function(concat!("L", $l), |b| {
                b.iter(|| lanes::<$l>(sha, &mid, black_box(&input), &mut out))
            });
        };
    }
    case!(1);
    case!(2);
    case!(3);
    case!(4);
    case!(6);
    case!(8);
    case!(16);
    let blocks: Vec<[u8; 64]> = (0..N).map(|i| [i as u8; 64]).collect();
    group.bench_function("sha2-crate-64B", |b| {
        b.iter(|| {
            for (i, o) in blocks.iter().zip(out.iter_mut()) {
                *o = Sha2::hash(black_box(i));
            }
        })
    });
    group.finish();
}
criterion_group!(benches, bench);
criterion_main!(benches);
