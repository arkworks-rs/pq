//! The zero-check building blocks against direct formulas, over a prime
//! field and over GF(2^128): `Table` and its implementations, `fold_low`,
//! `fold_high`, the portable kernels, `MulSub`, `EqPoint`, `eq_round`.
#![allow(clippy::unwrap_used, clippy::panic)]

mod common;

use ark_sc::{
    eq_round, fold_high, Bits, Composition, EqPoint, Error, Kernels, MulSub, Portable, Small,
    Smalls, Table, Values,
};
use ark_transforms::gf2_128::Element;
use common::{eq_at, horner, Rng, TestField, F61};

fn rand_vec<F: TestField>(rng: &mut Rng, n: usize) -> Vec<F> {
    (0..n).map(|_| F::random(rng)).collect()
}

/// `u64` values in F61.
impl Small<F61> for u64 {
    type Acc = u128;
    const ZERO: Self = 0;
    fn acc_zero() -> u128 {
        0
    }
    fn acc_one() -> u128 {
        1
    }
    fn acc_mul(acc: u128, s: u64) -> u128 {
        acc * u128::from(s)
    }
    fn acc_add(a: u128, b: u128) -> u128 {
        a + b
    }
    fn acc_lift(acc: u128) -> F61 {
        F61((acc % ((1u128 << 61) - 1)) as u64)
    }
    fn lift(self) -> F61 {
        F61::small(self)
    }
}

/// Bit `i` of a packed table of `2^n` entries.
fn bit_entry(words: &[u64], n: u32, i: usize) -> bool {
    i < (words.len() * 64).min(1 << n) && (words[i / 64] >> (i % 64)) & 1 == 1
}

/// The table's entries, from the direct definition of each type.
fn entries<F: TestField>(t: &dyn Table<F>, direct: &dyn Fn(usize) -> F) -> Vec<F> {
    (0..1usize << t.num_vars()).map(direct).collect()
}

/// `read`, `fold_low` and `fold_high` of `t` against `direct(i)` (entry
/// `i`, zero past the table).
fn check_table<F: TestField>(rng: &mut Rng, t: &dyn Table<F>, direct: &dyn Fn(usize) -> F) {
    let n = t.num_vars();
    let size = 1usize << n;
    let e = entries(t, direct);
    // read, across the end.
    for start in [0, 1, 63, size / 2, size - 3] {
        let mut out = vec![F::random(rng); 70];
        t.read(start, &mut out);
        for (i, o) in out.iter().enumerate() {
            let want = e.get(start + i).copied().unwrap_or(F::ZERO);
            assert_eq!(*o, want, "read {start} + {i}");
        }
    }
    // fold_low for every k, from several starts.
    for k in 0..=n.min(10) {
        let stride = 1usize << k;
        let weights: Vec<F> = rand_vec(rng, stride);
        let outs = size / stride;
        for start in [0, outs / 3, outs.saturating_sub(1)] {
            let len = outs - start;
            let mut out = vec![F::random(rng); len];
            t.fold_low(&weights, start, &mut out);
            for (j, o) in out.iter().enumerate() {
                let want = (0..stride).fold(F::ZERO, |acc, c| {
                    acc.add(weights[c].mul(e[(start + j) * stride + c]))
                });
                assert_eq!(*o, want, "fold_low k {k} start {start} j {j}");
            }
        }
    }
    // fold_high for every split, with a number of rows not a multiple of 8.
    for k_low in 0..=n {
        let rows = (size >> k_low).max(1);
        for h in [rows, rows.saturating_sub(3).max(1)] {
            let weights: Vec<F> = rand_vec(rng, h);
            let cols = 1usize << k_low;
            let mut out = vec![F::random(rng); cols];
            fold_high(t, k_low, &weights, &mut out);
            for (i, o) in out.iter().enumerate() {
                let want = (0..h).fold(F::ZERO, |acc, r| {
                    acc.add(weights[r].mul(e.get(r * cols + i).copied().unwrap_or(F::ZERO)))
                });
                assert_eq!(*o, want, "fold_high k_low {k_low} rows {h} col {i}");
            }
        }
    }
}

fn tables_against_direct<F: TestField>() {
    let mut rng = Rng(0x7ab1e);
    for (n, stored) in [(3u32, 5usize), (6, 64), (9, 300), (11, 2048)] {
        let v: Vec<F> = rand_vec(&mut rng, stored);
        let t = Values(&v, n);
        assert_eq!(Table::<F>::len(&t), stored);
        check_table(&mut rng, &t, &|i| v.get(i).copied().unwrap_or(F::ZERO));
    }
    // Bits: stored words past 2^n are cut, a short last word, all-ones.
    for (n, words) in [(3u32, 1usize), (6, 1), (8, 3), (10, 16), (12, 37)] {
        let mut w: Vec<u64> = (0..words).map(|_| rng.next()).collect();
        if words > 2 {
            w[1] = u64::MAX;
        }
        let t = Bits(&w, n);
        assert_eq!(Table::<F>::len(&t), (words * 64).min(1 << n));
        let one = F::ONE;
        check_table(&mut rng, &t, &|i| {
            if bit_entry(&w, n, i) {
                one
            } else {
                F::ZERO
            }
        });
    }
}

#[test]
fn tables_against_direct_prime() {
    tables_against_direct::<F61>();
}

#[test]
fn tables_against_direct_gf2_128() {
    tables_against_direct::<Element>();
}

#[test]
fn smalls_against_direct() {
    let mut rng = Rng(0x5a11);
    for (n, stored) in [(4u32, 9usize), (8, 256), (10, 700)] {
        let v: Vec<u64> = (0..stored).map(|_| rng.next() % 1000).collect();
        let t = Smalls(&v, n);
        assert_eq!(Table::<F61>::len(&t), stored);
        check_table::<F61>(&mut rng, &t, &|i| {
            v.get(i).map_or(F61(0), |x| F61::small(*x))
        });
    }
}

fn kernels_against_direct<F: TestField>() {
    let mut rng = Rng(0x6e7e15);
    // fold_low_bits and fold_high_bits.
    let w: Vec<u64> = (0..64).map(|_| rng.next()).collect();
    let bit = |i: usize| -> F {
        if i < 64 * 64 && (w[i / 64] >> (i % 64)) & 1 == 1 {
            F::ONE
        } else {
            F::ZERO
        }
    };
    for k in 0..=10u32 {
        let weights: Vec<F> = rand_vec(&mut rng, 1 << k);
        // One more output than the words fill: past the end is zero.
        let outs = ((64 * 64) >> k) + 1;
        let mut out = vec![F::random(&mut rng); outs];
        <Portable as Kernels<F>>::fold_low_bits(&w, k, &weights, &mut out);
        for (j, o) in out.iter().enumerate() {
            let want =
                (0..1usize << k).fold(F::ZERO, |a, c| a.add(weights[c].mul(bit((j << k) + c))));
            assert_eq!(*o, want, "fold_low_bits k {k} j {j}");
        }
    }
    for k_low in [0u32, 3, 6, 7, 12] {
        let rows = ((64 * 64) >> k_low) + 2;
        let weights: Vec<F> = rand_vec(&mut rng, rows);
        let mut out = vec![F::random(&mut rng); 1 << k_low];
        <Portable as Kernels<F>>::fold_high_bits(&w, k_low, &weights, &mut out);
        for (i, o) in out.iter().enumerate() {
            let want = (0..rows).fold(F::ZERO, |a, h| a.add(weights[h].mul(bit((h << k_low) + i))));
            assert_eq!(*o, want, "fold_high_bits k_low {k_low} col {i}");
        }
    }
    // eq_round_pass, with and without a bind, short and long enough to
    // split over threads.
    for half in [1usize, 5, 64, 1 << 14] {
        let e: Vec<F> = rand_vec(&mut rng, half);
        let a4: Vec<F> = rand_vec(&mut rng, 4 * half);
        let b4: Vec<F> = rand_vec(&mut rng, 4 * half);
        let r = F::random(&mut rng);
        let fold = |t: &[F]| -> Vec<F> {
            (0..2 * half)
                .map(|k| t[2 * k].add(r.mul(t[2 * k + 1].sub(t[2 * k]))))
                .collect()
        };
        let sums = |a: &[F], b: &[F]| -> (F, F) {
            (0..half).fold((F::ZERO, F::ZERO), |(g1, gi), k| {
                let (a0, a1, b0, b1) = (a[2 * k], a[2 * k + 1], b[2 * k], b[2 * k + 1]);
                (
                    g1.add(e[k].mul(a1.mul(b1))),
                    gi.add(e[k].mul(a1.sub(a0).mul(b1.sub(b0)))),
                )
            })
        };
        let (fa, fb) = (fold(&a4), fold(&b4));
        let (mut a, mut b) = (a4.clone(), b4.clone());
        let got = <Portable as Kernels<F>>::eq_round_pass(&mut a, &mut b, &e, Some(r));
        assert_eq!(got, sums(&fa, &fb), "half {half}, bound");
        assert_eq!(&a[..2 * half], &fa[..]);
        assert_eq!(&b[..2 * half], &fb[..]);
        let (mut a, mut b) = (fa.clone(), fb.clone());
        let got = <Portable as Kernels<F>>::eq_round_pass(&mut a, &mut b, &e, None);
        assert_eq!(got, sums(&fa, &fb), "half {half}");
        assert_eq!(a, fa);
    }
}

#[test]
fn kernels_against_direct_prime() {
    kernels_against_direct::<F61>();
}

#[test]
fn kernels_against_direct_gf2_128() {
    kernels_against_direct::<Element>();
}

fn mul_sub_against_direct<F: TestField>() {
    let mut rng = Rng(0x3ab5);
    let comp = MulSub;
    assert_eq!(Composition::<F>::arity(&comp), 3);
    assert_eq!(Composition::<F>::degree(&comp), 2);
    for _ in 0..20 {
        let lo: Vec<F> = rand_vec(&mut rng, 3);
        let hi: Vec<F> = rand_vec(&mut rng, 3);
        let scale = F::random(&mut rng);
        let init: Vec<F> = rand_vec(&mut rng, 3);
        let mut acc = init.clone();
        comp.accumulate(&lo, &hi, scale, &mut acc);
        let added: Vec<F> = acc.iter().zip(&init).map(|(x, y)| x.sub(*y)).collect();
        for x in [F::ZERO, F::ONE, F::random(&mut rng), F::random(&mut rng)] {
            let at = |t: usize| lo[t].add(x.mul(hi[t].sub(lo[t])));
            let want = scale.mul(at(0).mul(at(1)).sub(at(2)));
            assert_eq!(horner(&added, x), want);
        }
    }
}

#[test]
fn mul_sub_against_direct_prime() {
    mul_sub_against_direct::<F61>();
}

#[test]
fn mul_sub_against_direct_gf2_128() {
    mul_sub_against_direct::<Element>();
}

fn eq_point_against_direct<F: TestField>() {
    let mut rng = Rng(0xe9);
    let r: Vec<F> = rand_vec(&mut rng, 7);
    let fixed = vec![true, false, true, true, false, false, true];
    let p = EqPoint::new(r.clone(), fixed.clone()).unwrap();
    assert_eq!(p.num_vars(), 7);
    assert_eq!(p.fixed(), &fixed[..]);
    assert_eq!(p.coords(), &r[..]);
    for (lo, count) in [(0, 7), (2, 3), (7, 0), (4, 3)] {
        let mut out = vec![F::ZERO; 1 << count];
        p.fill(lo, count, &mut out).unwrap();
        for (x, o) in out.iter().enumerate() {
            assert_eq!(*o, eq_at(&r[lo..lo + count], x));
            assert_eq!(p.eq_index(lo, count, x), *o);
        }
    }
    let mut out = vec![F::ZERO; 4];
    assert_eq!(p.fill(6, 2, &mut out), Err(Error::Length));
    assert_eq!(p.fill(0, 3, &mut out), Err(Error::Length));
    assert_eq!(
        EqPoint::new(r.clone(), vec![false; 3]).err(),
        Some(Error::Length)
    );
    assert_eq!(EqPoint::free(r.clone()).fixed(), &[false; 7][..]);
}

#[test]
fn eq_point_against_direct_prime() {
    eq_point_against_direct::<F61>();
}

#[test]
fn eq_point_against_direct_gf2_128() {
    eq_point_against_direct::<Element>();
}

fn eq_round_against_direct<F: TestField>() {
    let mut rng = Rng(0x9e1);
    for _ in 0..20 {
        let g: Vec<F> = rand_vec(&mut rng, 3);
        let (scale, r) = (F::random(&mut rng), F::random(&mut rng));
        let eq = |y: F| F::ONE.sub(r).mul(F::ONE.sub(y)).add(r.mul(y));
        let h_at = |y: F| scale.mul(eq(y)).mul(horner(&g, y));
        let claim = h_at(F::ZERO).add(h_at(F::ONE));
        let g1 = horner(&g, F::ONE);
        let h = eq_round(claim, scale, r, g1, g[2]).unwrap();
        for y in [F::ZERO, F::ONE, F::random(&mut rng), F::random(&mut rng)] {
            assert_eq!(horner(&h, y), h_at(y));
        }
    }
    assert_eq!(
        eq_round(F::ONE, F::ONE, F::ONE, F::ONE, F::ONE),
        Err(Error::Zero)
    );
    assert_eq!(
        eq_round(F::ONE, F::ZERO, F::ZERO, F::ONE, F::ONE),
        Err(Error::Zero)
    );
}

#[test]
fn eq_round_against_direct_prime() {
    eq_round_against_direct::<F61>();
}

#[test]
fn eq_round_against_direct_gf2_128() {
    eq_round_against_direct::<Element>();
}
