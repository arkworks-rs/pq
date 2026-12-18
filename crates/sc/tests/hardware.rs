//! `Hw` (feature `hardware`) against `Portable`: every kernel on random
//! inputs, long enough for the split passes, and shapes the hardware
//! kernels do not take; then whole zero-check runs, which must send the
//! same messages.
#![cfg(feature = "hardware")]
#![allow(clippy::unwrap_used, clippy::panic)]

mod common;

use ark_interop::RingElement;
use ark_sc::{
    prove_step, Bits, EqPoint, Hw, Kernels, NoSkip, Portable, Strategy, Table, WindowPass,
    ZeroCheck, ZeroCheckConfig,
};
use ark_transforms::gf2_128::Element;
use common::{Rng, TestField, Toy};

fn els(rng: &mut Rng, n: usize) -> Vec<Element> {
    (0..n).map(|_| Element::random(rng)).collect()
}

fn words(rng: &mut Rng, n: usize) -> Vec<u64> {
    (0..n).map(|_| rng.next()).collect()
}

#[test]
fn fold_low_bits_equals_portable() {
    let mut rng = Rng(11);
    for k in [3u32, 6, 7, 9, 10, 11] {
        for outs in [0usize, 5, 1 << 15] {
            let w = els(&mut rng, 1 << k);
            let x = words(&mut rng, (outs << k).div_ceil(64));
            let (mut got, mut want) = (vec![Element(0); outs], vec![Element(0); outs]);
            <Hw as Kernels<Element>>::fold_low_bits(&x, k, &w, &mut got);
            <Portable as Kernels<Element>>::fold_low_bits(&x, k, &w, &mut want);
            assert_eq!(got, want, "k = {k}, outs = {outs}");
        }
    }
}

#[test]
fn fold_values_equals_portable() {
    let mut rng = Rng(14);
    for k in [1u32, 2, 3, 4, 6, 7] {
        for outs in [0usize, 3, 9, 1 << 12] {
            for short in [0usize, 1, 7] {
                let w = els(&mut rng, 1 << k);
                let x = els(&mut rng, (outs << k).saturating_sub(short));
                let (mut got, mut want) = (els(&mut rng, outs), els(&mut rng, outs));
                <Hw as Kernels<Element>>::fold_values(&x, k, &w, &mut got);
                <Portable as Kernels<Element>>::fold_values(&x, k, &w, &mut want);
                assert_eq!(got, want, "k = {k}, outs = {outs}, short = {short}");
            }
        }
    }
}

#[test]
fn store_values_equals_portable() {
    let mut rng = Rng(15);
    for len in [0usize, 1, 5, 64, 1001] {
        for start in 0..4usize {
            let x = els(&mut rng, len);
            let mut got = els(&mut rng, len + 4);
            let mut want = got.clone();
            <Hw as Kernels<Element>>::store_values(&x, &mut got[start..start + len]);
            <Portable as Kernels<Element>>::store_values(&x, &mut want[start..start + len]);
            assert_eq!(got, want, "len = {len}, start = {start}");
        }
    }
}

#[test]
fn fold_high_bits_equals_portable() {
    let mut rng = Rng(12);
    for k_low in [6u32, 7, 9, 13] {
        for rows in [0usize, 1, 9, 600, 1 << 12] {
            let w = els(&mut rng, rows);
            let x = words(&mut rng, (rows << k_low).div_ceil(64));
            let len = 1usize << k_low;
            let (mut got, mut want) = (els(&mut rng, len), els(&mut rng, len));
            <Hw as Kernels<Element>>::fold_high_bits(&x, k_low, &w, &mut got);
            <Portable as Kernels<Element>>::fold_high_bits(&x, k_low, &w, &mut want);
            assert_eq!(got, want, "k_low = {k_low}, rows = {rows}");
        }
    }
}

#[test]
fn eq_rounds_equal_portable() {
    let mut rng = Rng(13);
    for pairs in [0usize, 1, 3, 13, 1 << 15] {
        let e = els(&mut rng, pairs);
        let r = Element::random(&mut rng);
        let (a, b) = (els(&mut rng, 4 * pairs), els(&mut rng, 4 * pairs));
        for r_prev in [None, Some(r)] {
            let f = if r_prev.is_some() { 4 } else { 2 };
            let (mut x, mut y) = (a[..f * pairs].to_vec(), b[..f * pairs].to_vec());
            let (mut u, mut v) = (x.clone(), y.clone());
            let got = <Hw as Kernels<Element>>::eq_round_pass(&mut x, &mut y, &e, r_prev);
            let want = <Portable as Kernels<Element>>::eq_round_pass(&mut u, &mut v, &e, r_prev);
            assert_eq!(got, want, "pairs = {pairs}, r = {r_prev:?}");
            assert_eq!(
                (&x[..2 * pairs], &y[..2 * pairs]),
                (&u[..2 * pairs], &v[..2 * pairs])
            );
        }
        let (mut x, mut y) = (vec![Element(0); 2 * pairs], vec![Element(0); 2 * pairs]);
        let (mut u, mut v) = (x.clone(), y.clone());
        let got = <Hw as Kernels<Element>>::eq_round_into(&a, &b, &e, r, &mut x, &mut y);
        let want = <Portable as Kernels<Element>>::eq_round_into(&a, &b, &e, r, &mut u, &mut v);
        assert_eq!(got, want, "pairs = {pairs}");
        assert_eq!((x, y), (u, v));
    }
}

#[test]
fn window_products_equal_portable() {
    let mut rng = Rng(14);
    for w in 1..=4u32 {
        for suffixes in [0usize, 1, 7, 64] {
            let n = suffixes << w;
            let (u, v, e) = (els(&mut rng, n), els(&mut rng, n), els(&mut rng, suffixes));
            let start = els(&mut rng, 3usize.pow(w));
            let (mut got, mut want) = (start.clone(), start);
            <Hw as Kernels<Element>>::window_products(w, &u, &v, &e, &mut got);
            <Portable as Kernels<Element>>::window_products(w, &u, &v, &e, &mut want);
            assert_eq!(got, want, "w = {w}, suffixes = {suffixes}");
        }
    }
}

#[test]
fn word_window3_equals_portable() {
    let mut rng = Rng(15);
    // (n_a, n_b, blocks): the last two exceed the factors the CPU kernel
    // prepares and take the portable code.
    for (na, nb, blocks) in [
        (1, 1, 1),
        (4, 64, 2),
        (2, 3, 3),
        (16, 2, 1),
        (17, 1, 1),
        (1, 65, 1),
    ] {
        let n = 64 * na * nb * blocks;
        let (a, b) = (words(&mut rng, n), words(&mut rng, n));
        let weights: [Element; 64] = core::array::from_fn(|_| Element::random(&mut rng));
        let e_slot: [Element; 8] = core::array::from_fn(|_| Element::random(&mut rng));
        let (e_a, e_b, e_hi) = (els(&mut rng, na), els(&mut rng, nb), els(&mut rng, blocks));
        let start = els(&mut rng, 27);
        let (mut got, mut want) = (start.clone(), start);
        <Hw as Kernels<Element>>::word_window3(
            &a, &b, &weights, &e_slot, &e_a, &e_b, &e_hi, &mut got,
        );
        <Portable as Kernels<Element>>::word_window3(
            &a, &b, &weights, &e_slot, &e_a, &e_b, &e_hi, &mut want,
        );
        assert_eq!(got, want, "n_a = {na}, n_b = {nb}, blocks = {blocks}");
    }
}

/// Packed words, entry `x` the sum of the weights of word `x`'s set bits;
/// with `fused` they are handed out.
struct Words<'a> {
    words: &'a [u64],
    weights: &'a [Element; 64],
    fused: bool,
    n: u32,
}

impl Table<Element> for Words<'_> {
    fn num_vars(&self) -> u32 {
        self.n
    }
    fn len(&self) -> usize {
        self.words.len()
    }
    fn read(&self, start: usize, out: &mut [Element]) {
        for (i, value) in out.iter_mut().enumerate() {
            let word = self.words.get(start + i).copied().unwrap_or(0);
            *value = (0..64)
                .filter(|j| word >> j & 1 == 1)
                .fold(Element(0), |s, j| s.add(self.weights[j]));
        }
    }
    fn fold_low(&self, weights: &[Element], start: usize, out: &mut [Element]) {
        let p = weights.len();
        let mut e = [Element(0)];
        for (j, value) in out.iter_mut().enumerate() {
            *value = Element(0);
            for (x, w) in weights.iter().enumerate() {
                self.read((start + j) * p + x, &mut e);
                *value = value.add(w.mul(e[0]));
            }
        }
    }
    fn weighted_words(&self, start: usize, count: usize) -> Option<(&[u64], &[Element; 64])> {
        let words = self.words.get(start..start.checked_add(count)?)?;
        self.fused.then_some((words, self.weights))
    }
}

/// The eq table of `r` over GF(2^128).
fn eq_table(r: &[Element]) -> Vec<Element> {
    (0..1usize << r.len())
        .map(|s| {
            r.iter().enumerate().fold(Element::ONE, |e, (i, &ri)| {
                e.mul(if s >> i & 1 == 1 {
                    ri
                } else {
                    Element::ONE.add(ri)
                })
            })
        })
        .collect()
}

/// A window pass over packed words with eq-table suffix weights, on `Hw`
/// (the factored kernel) and on `Portable` without the packed words.
#[test]
fn factored_window_pass_with_hw_equals_portable() {
    let mut rng = Rng(16);
    let (a, b) = (words(&mut rng, 60_000), words(&mut rng, 49_152));
    let weights: [Element; 64] = core::array::from_fn(|_| Element::random(&mut rng));
    let lo = eq_table(&els(&mut rng, 11));
    let hi = els(&mut rng, 4);
    let mut want = [Element(0); 27];
    let table = |words, fused| Words {
        words,
        weights: &weights,
        fused,
        n: 16,
    };
    WindowPass::new(3, 1 << 11, false)
        .unwrap()
        .run_with::<_, Portable>(
            &table(&a, false),
            &table(&b, false),
            &table(&[], false),
            &[Element::ONE],
            3,
            &lo,
            &hi,
            &mut want,
        )
        .unwrap();
    for parallel in [false, true] {
        let mut got = [Element(0); 27];
        WindowPass::new(3, 1 << 11, parallel)
            .unwrap()
            .run_with::<_, Hw>(
                &table(&a, true),
                &table(&b, true),
                &table(&[], true),
                &[Element::ONE],
                3,
                &lo,
                &hi,
                &mut got,
            )
            .unwrap();
        assert_eq!(got, want, "parallel = {parallel}");
    }
}

#[test]
fn word_window3_store_equals_portable() {
    let mut rng = Rng(17);
    for (na, nb, blocks) in [(1, 1, 1), (4, 64, 1), (2, 3, 3), (16, 2, 1), (17, 1, 1)] {
        let entries = 64 * na * nb * blocks;
        let (a, b) = (words(&mut rng, 8 * entries), words(&mut rng, 8 * entries));
        let weights: [Element; 64] = core::array::from_fn(|_| Element::random(&mut rng));
        let prefix: [Element; 8] = core::array::from_fn(|_| Element::random(&mut rng));
        let e_slot: [Element; 8] = core::array::from_fn(|_| Element::random(&mut rng));
        let (e_a, e_b, e_hi) = (els(&mut rng, na), els(&mut rng, nb), els(&mut rng, blocks));
        let start = els(&mut rng, 27);
        let (mut got, mut want) = (start.clone(), start);
        let (mut ga, mut gb) = (vec![Element(0); entries], vec![Element(0); entries]);
        let (mut wa, mut wb) = (vec![Element(0); entries], vec![Element(0); entries]);
        <Hw as Kernels<Element>>::word_window3_store(
            &a, &b, &weights, &prefix, &e_slot, &e_a, &e_b, &e_hi, &mut got, &mut ga, &mut gb,
        );
        <Portable as Kernels<Element>>::word_window3_store(
            &a, &b, &weights, &prefix, &e_slot, &e_a, &e_b, &e_hi, &mut want, &mut wa, &mut wb,
        );
        assert_eq!(got, want, "n_a = {na}, n_b = {nb}, blocks = {blocks}");
        assert_eq!(
            (ga, gb),
            (wa, wb),
            "n_a = {na}, n_b = {nb}, blocks = {blocks}"
        );
    }
}

/// The stored pass (three variables bound by a prefix) on `Hw` with
/// packed words and on `Portable` without them.
#[test]
fn factored_store_pass_with_hw_equals_portable() {
    let mut rng = Rng(18);
    let (a, b) = (words(&mut rng, 500_000), words(&mut rng, 393_216));
    let weights: [Element; 64] = core::array::from_fn(|_| Element::random(&mut rng));
    let prefix = els(&mut rng, 8);
    let lo = eq_table(&els(&mut rng, 11));
    let hi = els(&mut rng, 4);
    let run = |parallel, hw: bool| {
        let table = |words| Words {
            words,
            weights: &weights,
            fused: hw,
            n: 19,
        };
        let mut acc = [Element(0); 27];
        let mut oa = vec![Element(0); a.len().div_ceil(8)];
        let mut ob = vec![Element(0); b.len().div_ceil(8)];
        let mut pass = WindowPass::new(3, 1 << 11, parallel).unwrap();
        let (ta, tb, tc) = (table(&a), table(&b), table(&[]));
        let out = [&mut oa[..], &mut ob[..], &mut []];
        if hw {
            pass.run_store_with::<_, Hw>([&ta, &tb, &tc], &prefix, 3, &lo, &hi, &mut acc, out)
        } else {
            pass.run_store_with::<_, Portable>([&ta, &tb, &tc], &prefix, 3, &lo, &hi, &mut acc, out)
        }
        .unwrap();
        (acc, oa, ob)
    };
    let want = run(false, false);
    assert!(run(false, true) == want, "serial");
    assert!(run(true, true) == want, "parallel");
}

/// The messages and output of a zero-check run with kernels `K`.
fn messages<K: Kernels<Element>>(
    t: [&Bits<'_>; 3],
    point: &EqPoint<Element>,
    cfg: ZeroCheckConfig,
) -> (Vec<Vec<Element>>, ark_sc::ZeroCheckOutput<Element>) {
    let mut p = ZeroCheck::<Element, Bits<'_>, NoSkip, K>::build(
        t[0],
        t[1],
        t[2],
        point.clone(),
        Element(0),
        None,
        cfg,
    )
    .unwrap();
    let mut tr = Toy::<Element>::new();
    let mut msgs = vec![];
    for _ in 0..p.steps() {
        let mut buf = vec![Element(0); 3];
        prove_step(&mut p, &mut tr, &mut buf).unwrap();
        msgs.push(buf);
    }
    (msgs, p.finish().unwrap())
}

#[test]
fn zero_check_with_hw_equals_portable() {
    let mut rng = Rng(15);
    let n = 16u32;
    let wa = words(&mut rng, (1 << n) / 64);
    let wb = words(&mut rng, (1 << n) / 64);
    let wc: Vec<u64> = wa.iter().zip(&wb).map(|(x, y)| x & y).collect();
    let (ta, tb, tc) = (Bits(&wa, n), Bits(&wb, n), Bits(&wc, n));
    let empty = Bits(&[], n);
    let coords = els(&mut rng, n as usize);
    let fixed: Vec<bool> = (0..n).map(|i| i < 5).collect();
    let point = EqPoint::new(coords, fixed).unwrap();
    for window in 1..=3 {
        for memory in [(3 * 16) << 12, usize::MAX] {
            for parallel in [false, true] {
                let cfg = ZeroCheckConfig {
                    window,
                    memory,
                    parallel,
                };
                for c in [&tc, &empty] {
                    let got = messages::<Hw>([&ta, &tb, c], &point, cfg);
                    let want = messages::<Portable>([&ta, &tb, c], &point, cfg);
                    assert_eq!(
                        got, want,
                        "window = {window}, memory = {memory}, parallel = {parallel}"
                    );
                }
            }
        }
    }
}
