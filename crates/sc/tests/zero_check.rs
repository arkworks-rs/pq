//! The zero-check prover: its pieces against direct formulas, its runs
//! against `EqFactored` and against round polynomials computed from the
//! multilinear extensions, the skip, serial against parallel; over a prime
//! field and over GF(2^128).
#![allow(clippy::unwrap_used, clippy::panic)]

mod common;

use ark_sc::{
    memory_round, prove_step, verify_step, window_round, Bits, EqFactored, EqPoint, Error, Kernels,
    MulSub, Order, Portable, Product, RsSkip, Small, Smalls, StepRule, Strategy, Table, Values,
    WindowPass, ZeroCheck, ZeroCheckBuffers, ZeroCheckConfig, ZeroCheckOutput,
};
use ark_transforms::gf2_128::Element;
use common::{eq_at, horner, mle, Rng, TestField, Toy, F61};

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

fn eq1<F: TestField>(r: F, x: F) -> F {
    F::ONE.sub(r).mul(F::ONE.sub(x)).add(r.mul(x))
}

fn get<F: TestField>(t: &[F], i: usize) -> F {
    t.get(i).copied().unwrap_or(F::ZERO)
}

/// `∑_x eq(r, x) (a b − c)(x)` over `{0,1}^n`.
fn zc_sum<F: TestField>(a: &[F], b: &[F], c: &[F], r: &[F]) -> F {
    (0..1usize << r.len()).fold(F::ZERO, |acc, x| {
        let g = get(a, x).mul(get(b, x)).sub(get(c, x));
        acc.add(eq_at(r, x).mul(g))
    })
}

/// The round polynomial of round `j` at `x`, from the multilinear
/// extensions: `∑_rest eq(r, pt) (ã b̃ − c̃)(pt)`, `pt = (ρ, x, rest)`.
fn direct_round<F: TestField>(t: [&[F]; 3], n: usize, r: &[F], rho: &[F], x: F) -> F {
    let j = rho.len();
    let rest = n - j - 1;
    (0..1usize << rest).fold(F::ZERO, |acc, bits| {
        let mut pt = rho.to_vec();
        pt.push(x);
        for v in 0..rest {
            pt.push(if bits >> v & 1 == 1 { F::ONE } else { F::ZERO });
        }
        let e = r
            .iter()
            .zip(&pt)
            .fold(F::ONE, |p, (ri, xi)| p.mul(eq1(*ri, *xi)));
        let g = mle(t[0], n, &pt)
            .mul(mle(t[1], n, &pt))
            .sub(mle(t[2], n, &pt));
        acc.add(e.mul(g))
    })
}

/// A run's messages, challenges, the verifier's claims and the output.
struct Run<F> {
    msgs: Vec<Vec<F>>,
    chals: Vec<F>,
    /// The claim before each step, then the final claim.
    claims: Vec<F>,
    out: ZeroCheckOutput<F>,
}

/// Runs a zero-check against `verify_step` with the strategy's own rules.
/// `Err` is the first step error of the verifier.
fn run<'a, F, T, S>(mut p: ZeroCheck<'a, F, T, S>, claim: F) -> Result<Run<F>, Error>
where
    F: TestField,
    T: Table<F> + ?Sized,
    S: ark_sc::SkipKernel<F>,
    S::Rule: StepRule<F, Challenge = F> + Clone,
{
    let (mut pt, mut vt) = (Toy::<F>::new(), Toy::<F>::new());
    let mut claims = vec![claim];
    let mut msgs = vec![];
    let mut chals = vec![];
    for _ in 0..p.steps() {
        let rule = p.rule().clone();
        let mut buf = vec![F::ZERO; rule.message_len()];
        let c = prove_step(&mut p, &mut pt, &mut buf).unwrap();
        let (next, c2) = verify_step(&rule, &mut vt, *claims.last().unwrap(), &buf)?;
        assert_eq!(c, c2);
        msgs.push(buf);
        chals.push(c);
        claims.push(next);
    }
    let out = p.finish().unwrap();
    assert_eq!(out.challenges, chals);
    Ok(Run {
        msgs,
        chals,
        claims,
        out,
    })
}

fn final_holds<F: TestField>(r: &Run<F>) -> bool {
    let [a, b, c] = r.out.values;
    *r.claims.last().unwrap() == r.out.eq.mul(a.mul(b).sub(c))
}

fn same<F: TestField>(x: &Run<F>, y: &Run<F>) {
    assert_eq!(x.msgs, y.msgs);
    assert_eq!(x.chals, y.chals);
    assert_eq!(x.claims, y.claims);
    assert_eq!(x.out, y.out);
}

/// Configurations: every window width, streaming, mixed, all in memory.
fn configs<F>() -> Vec<ZeroCheckConfig> {
    let field = core::mem::size_of::<F>();
    let mut out = vec![];
    for window in 1..=4 {
        for memory in [0, 3 * 16 * field, 3 * 4 * field, usize::MAX] {
            out.push(ZeroCheckConfig {
                window,
                memory,
                parallel: false,
            });
        }
    }
    out
}

// ---------------------------------------------------------------------------
// The pieces.

/// `WindowPass::run` against the direct accumulator: Boolean window points
/// from the prefix-bound tables, extended coordinate-wise to `{0, 1, ∞}`.
fn window_pass_against_direct<F: TestField>() {
    let mut rng = Rng(0x3141);
    let n = 7u32;
    let a: Vec<F> = rand_vec(&mut rng, 128);
    let b: Vec<F> = rand_vec(&mut rng, 90);
    let c: Vec<F> = rand_vec(&mut rng, 51);
    let (ta, tb, tc) = (Values(&a, n), Values(&b, n), Values(&c, n));
    for p in 0..=2u32 {
        for w in 1..=4u32.min(n - p) {
            let s = (n - p - w) as usize;
            let prefix: Vec<F> = rand_vec(&mut rng, 1 << p);
            let r: Vec<F> = rand_vec(&mut rng, s);
            let pt = EqPoint::free(r.clone());
            let l_lo = s / 2;
            let mut e_lo = vec![F::ZERO; 1 << l_lo];
            let mut e_hi = vec![F::ZERO; 1 << (s - l_lo)];
            pt.fill(0, l_lo, &mut e_lo).unwrap();
            pt.fill(l_lo, s - l_lo, &mut e_hi).unwrap();
            let mut pass = WindowPass::<F>::new(4, 1 << l_lo, false).unwrap();
            let n3 = 3usize.pow(w);
            let mut acc = vec![F::ZERO; n3];
            pass.run(&ta, &tb, &tc, &prefix, w, &e_lo, &e_hi, &mut acc)
                .unwrap();
            // Bound tables: A(u, y) = ∑_c prefix[c] a(c + 2^p (u + 2^w y)).
            let bound = |t: &[F], u: usize, y: usize| {
                (0..1usize << p).fold(F::ZERO, |s, cc| {
                    s.add(prefix[cc].mul(get(t, cc + ((u + (y << w)) << p))))
                })
            };
            for (v, got) in acc.iter().enumerate() {
                let digits: Vec<usize> = (0..w).map(|i| v / 3usize.pow(i) % 3).collect();
                let ext = |t: &[F], y: usize| {
                    (0..1usize << w).fold(F::ZERO, |s, u| {
                        let mut coef = F::ONE;
                        for (i, d) in digits.iter().enumerate() {
                            let ui = u >> i & 1;
                            coef = match (d, ui) {
                                (0, 0) | (1, 1) | (2, 1) => coef,
                                (2, 0) => F::ZERO.sub(coef),
                                _ => F::ZERO,
                            };
                        }
                        s.add(coef.mul(bound(t, u, y)))
                    })
                };
                let has_inf = digits.contains(&2);
                let want = (0..1usize << s).fold(F::ZERO, |sum, y| {
                    let cc = if has_inf { F::ZERO } else { ext(&c, y) };
                    let g = ext(&a, y).mul(ext(&b, y)).sub(cc);
                    sum.add(eq_at(&r, y).mul(g))
                });
                assert_eq!(*got, want, "p {p} w {w} v {v}");
            }
            // The window's rounds: G(1) and G(∞) against the accumulator
            // contracted directly.
            let coords: Vec<F> = rand_vec(&mut rng, w as usize);
            let chals: Vec<F> = rand_vec(&mut rng, w as usize);
            for i in 0..w as usize {
                let (g1, ginf) = window_round(&acc, w, &chals[..i], &coords).unwrap();
                let mut want = [F::ZERO; 2];
                for (v, av) in acc.iter().enumerate() {
                    let d: Vec<usize> = (0..w).map(|j| v / 3usize.pow(j) % 3).collect();
                    if d[i] == 0 || d[i + 1..].contains(&2) {
                        continue;
                    }
                    let mut wt = F::ONE;
                    for j in 0..i {
                        let x = chals[j];
                        wt = wt.mul([F::ONE.sub(x), x, x.mul(x.sub(F::ONE))][d[j]]);
                    }
                    for j in i + 1..w as usize {
                        wt = wt.mul([F::ONE.sub(coords[j]), coords[j]][d[j]]);
                    }
                    want[d[i] - 1] = want[d[i] - 1].add(wt.mul(*av));
                }
                assert_eq!((g1, ginf), (want[0], want[1]));
            }
        }
    }
}

#[test]
fn window_pass_against_direct_prime() {
    window_pass_against_direct::<F61>();
}

#[test]
fn window_pass_against_direct_gf2_128() {
    window_pass_against_direct::<Element>();
}

fn memory_round_against_direct<F: TestField>() {
    let mut rng = Rng(0x2718);
    for half in [1usize, 8, 1 << 13] {
        let e: Vec<F> = rand_vec(&mut rng, half);
        let t: Vec<Vec<F>> = (0..3).map(|_| rand_vec(&mut rng, 4 * half)).collect();
        let r = F::random(&mut rng);
        let f: Vec<Vec<F>> = t
            .iter()
            .map(|x| {
                (0..2 * half)
                    .map(|k| x[2 * k].add(r.mul(x[2 * k + 1].sub(x[2 * k]))))
                    .collect()
            })
            .collect();
        let want = (0..half).fold((F::ZERO, F::ZERO), |(g1, gi), k| {
            let (a0, a1) = (f[0][2 * k], f[0][2 * k + 1]);
            let (b0, b1) = (f[1][2 * k], f[1][2 * k + 1]);
            (
                g1.add(e[k].mul(a1.mul(b1).sub(f[2][2 * k + 1]))),
                gi.add(e[k].mul(a1.sub(a0).mul(b1.sub(b0)))),
            )
        });
        // Out of place: the same sums and bound tables, the inputs unchanged.
        let (mut oa, mut ob) = (vec![F::ZERO; 2 * half], vec![F::ZERO; 2 * half]);
        let g = <Portable as Kernels<F>>::eq_round_into(&t[0], &t[1], &e, r, &mut oa, &mut ob);
        assert_eq!(
            g,
            (
                want.0.add(
                    f[2].iter()
                        .skip(1)
                        .step_by(2)
                        .zip(&e)
                        .fold(F::ZERO, |s, (c, w)| s.add(w.mul(*c)))
                ),
                want.1
            )
        );
        assert_eq!((&oa[..], &ob[..]), (&f[0][..], &f[1][..]));
        let (mut a, mut b, mut c) = (t[0].clone(), t[1].clone(), t[2].clone());
        let got = memory_round::<F, Portable>(&mut a, &mut b, &mut c, &e, Some(r)).unwrap();
        assert_eq!(got, want);
        assert_eq!(&c[..2 * half], &f[2][..]);
        let (mut a, mut b, mut c) = (f[0].clone(), f[1].clone(), f[2].clone());
        let got = memory_round::<F, Portable>(&mut a, &mut b, &mut c, &e, None).unwrap();
        assert_eq!(got, want);
        assert_eq!(
            memory_round::<F, Portable>(&mut a, &mut b, &mut c[1..], &e, None),
            Err(Error::Length)
        );
    }
}

#[test]
fn memory_round_against_direct_prime() {
    memory_round_against_direct::<F61>();
}

#[test]
fn memory_round_against_direct_gf2_128() {
    memory_round_against_direct::<Element>();
}

// ---------------------------------------------------------------------------
// Without a skip.

/// `eq(w, X) · q(X)` for `q` of degree 2.
fn times_eq<F: TestField>(w: F, q: &[F]) -> [F; 4] {
    let e0 = F::ONE.sub(w);
    let e1 = w.sub(e0);
    [
        e0.mul(q[0]),
        e0.mul(q[1]).add(e1.mul(q[0])),
        e0.mul(q[2]).add(e1.mul(q[1])),
        e1.mul(q[2]),
    ]
}

/// Runs `EqFactored` with the zero-check's challenges; each zero-check
/// message must be `eq(r_j, X) · q_j(X)` for its `q_j`.
fn drive_eq_factored<F: TestField, G: ark_sc::Composition<F>>(
    mut ef: EqFactored<F, G>,
    zr: &Run<F>,
    r: &[F],
) -> ark_sc::EqFactoredOutput<F> {
    for (j, &coord) in r.iter().enumerate() {
        let mut q = vec![F::ZERO; 3];
        ef.message(&mut q).unwrap();
        let h = times_eq(coord, &q);
        assert_eq!(zr.msgs[j], vec![h[0], h[2], h[3]], "round {j}");
        ef.bind(&zr.chals[j]).unwrap();
    }
    ef.finish().unwrap()
}

/// The same run as `EqFactored` on the same tables: each message is
/// `eq(r_j, X) · q_j(X)` for `EqFactored`'s `q_j` (as `c0, c2, c3`), the
/// challenges are the same, the final values and eq factor equal.
fn matches_eq_factored<F: TestField>() {
    let mut rng = Rng(0xef);
    let n = 7u32;
    for with_c in [true, false] {
        for cfg in configs::<F>() {
            let a: Vec<F> = rand_vec(&mut rng, 128);
            let b: Vec<F> = rand_vec(&mut rng, 100);
            let c: Vec<F> = if with_c {
                rand_vec(&mut rng, 77)
            } else {
                vec![]
            };
            let r: Vec<F> = rand_vec(&mut rng, n as usize);
            let claim = zc_sum(&a, &b, &c, &r);
            let (ta, tb, tc) = (Values(&a, n), Values(&b, n), Values(&c, n));
            let zc = ZeroCheck::new(&ta, &tb, &tc, EqPoint::free(r.clone()), claim, cfg).unwrap();
            let zr = run(zc, claim).unwrap();
            assert!(final_holds(&zr));
            let eo = if with_c {
                let ef = EqFactored::new(
                    vec![a.clone(), b.clone(), c.clone()],
                    r.clone(),
                    Order::LowFirst,
                    MulSub,
                    None,
                )
                .unwrap();
                drive_eq_factored(ef, &zr, &r)
            } else {
                let ef = EqFactored::new(
                    vec![a.clone(), b.clone()],
                    r.clone(),
                    Order::LowFirst,
                    Product::new(2).unwrap(),
                    None,
                )
                .unwrap();
                drive_eq_factored(ef, &zr, &r)
            };
            assert_eq!(&zr.out.values[..2], &eo.values[..2]);
            if with_c {
                assert_eq!(zr.out.values[2], eo.values[2]);
            } else {
                assert_eq!(zr.out.values[2], F::ZERO);
            }
            assert_eq!(zr.out.eq, eo.eq);
        }
    }
}

#[test]
fn matches_eq_factored_prime() {
    matches_eq_factored::<F61>();
}

#[test]
fn matches_eq_factored_gf2_128() {
    matches_eq_factored::<Element>();
}

/// `h = c0 + c1 X + c2 X² + c3 X³` from a message `c0, c2, c3` and the
/// claim `h(0) + h(1)`.
fn decode<F: TestField>(msg: &[F], claim: F) -> Vec<F> {
    let c1 = claim.sub(msg[0]).sub(msg[0]).sub(msg[1]).sub(msg[2]);
    vec![msg[0], c1, msg[1], msg[2]]
}

/// Every round polynomial against the one computed from `mle`, the final
/// values against the multilinear extensions at the challenges.
fn against_mle<F: TestField>() {
    let mut rng = Rng(0x313);
    let n = 5u32;
    for cfg in configs::<F>() {
        let a: Vec<F> = rand_vec(&mut rng, 32);
        let b: Vec<F> = rand_vec(&mut rng, 21);
        let c: Vec<F> = rand_vec(&mut rng, 30);
        let r: Vec<F> = rand_vec(&mut rng, n as usize);
        let claim = zc_sum(&a, &b, &c, &r);
        let (ta, tb, tc) = (Values(&a, n), Values(&b, n), Values(&c, n));
        let zc = ZeroCheck::new(&ta, &tb, &tc, EqPoint::free(r.clone()), claim, cfg).unwrap();
        let zr = run(zc, claim).unwrap();
        for j in 0..n as usize {
            let h = decode(&zr.msgs[j], zr.claims[j]);
            for x in [F::ZERO, F::ONE, F::random(&mut rng)] {
                let want = direct_round([&a, &b, &c], n as usize, &r, &zr.chals[..j], x);
                assert_eq!(horner(&h, x), want, "round {j} {cfg:?}");
            }
        }
        let pt = &zr.chals;
        let vals = [mle(&a, 5, pt), mle(&b, 5, pt), mle(&c, 5, pt)];
        assert_eq!(zr.out.values, vals);
        let eq = r
            .iter()
            .zip(pt)
            .fold(F::ONE, |p, (ri, x)| p.mul(eq1(*ri, *x)));
        assert_eq!(zr.out.eq, eq);
        assert!(final_holds(&zr));
    }
}

#[test]
fn against_mle_prime() {
    against_mle::<F61>();
}

#[test]
fn against_mle_gf2_128() {
    against_mle::<Element>();
}

/// `a` stored for only an eighth of the entries and `c` empty: the window
/// passes skip the blocks with a zero product; the run still matches the
/// multilinear extensions.
fn short_a_against_mle<F: TestField>() {
    let mut rng = Rng(0x5a);
    let n = 6u32;
    for cfg in configs::<F>() {
        let a: Vec<F> = rand_vec(&mut rng, 8);
        let b: Vec<F> = rand_vec(&mut rng, 64);
        let c: Vec<F> = vec![];
        let r: Vec<F> = rand_vec(&mut rng, n as usize);
        let claim = zc_sum(&a, &b, &c, &r);
        let (ta, tb, tc) = (Values(&a, n), Values(&b, n), Values(&c, n));
        let zc = ZeroCheck::new(&ta, &tb, &tc, EqPoint::free(r.clone()), claim, cfg).unwrap();
        let zr = run(zc, claim).unwrap();
        for j in 0..n as usize {
            let h = decode(&zr.msgs[j], zr.claims[j]);
            let x = F::random(&mut rng);
            let want = direct_round([&a, &b, &c], n as usize, &r, &zr.chals[..j], x);
            assert_eq!(horner(&h, x), want, "round {j} {cfg:?}");
        }
        let pt = &zr.chals;
        let vals = [mle(&a, 6, pt), mle(&b, 6, pt), F::ZERO];
        assert_eq!(zr.out.values, vals);
        assert!(final_holds(&zr));
    }
}

#[test]
fn short_a_against_mle_prime() {
    short_a_against_mle::<F61>();
}

#[test]
fn short_a_against_mle_gf2_128() {
    short_a_against_mle::<Element>();
}

/// Tables stored in many suffix blocks (`2^15` entries, some of `a` and `c`
/// not stored, so the stored tables end inside a block): the verifier's
/// chain holds and ends at the multilinear extensions; serial and parallel
/// agree.
fn stored_in_many_blocks<F: TestField>() {
    let mut rng = Rng(0xc4);
    let n = 15u32;
    let a: Vec<F> = rand_vec(&mut rng, (1 << n) - 5000);
    let b: Vec<F> = rand_vec(&mut rng, 1 << n);
    let c: Vec<F> = rand_vec(&mut rng, 3 << 13);
    let r: Vec<F> = rand_vec(&mut rng, n as usize);
    let claim = zc_sum(&a, &b, &c, &r);
    let (ta, tb, tc) = (Values(&a, n), Values(&b, n), Values(&c, n));
    let mut runs = vec![];
    for (window, memory) in [(1, usize::MAX), (2, 3 << 18), (3, 3 << 19)] {
        for parallel in [false, true] {
            let cfg = ZeroCheckConfig {
                window,
                memory,
                parallel,
            };
            let zc = ZeroCheck::new(&ta, &tb, &tc, EqPoint::free(r.clone()), claim, cfg).unwrap();
            let zr = run(zc, claim).unwrap();
            let pt = &zr.chals;
            let n = n as usize;
            assert_eq!(
                zr.out.values,
                [mle(&a, n, pt), mle(&b, n, pt), mle(&c, n, pt)]
            );
            assert!(final_holds(&zr));
            runs.push(zr);
        }
    }
    same(&runs[0], &runs[1]);
    same(&runs[2], &runs[3]);
    same(&runs[4], &runs[5]);
}

#[test]
fn stored_in_many_blocks_prime() {
    stored_in_many_blocks::<F61>();
}

#[test]
fn stored_in_many_blocks_gf2_128() {
    stored_in_many_blocks::<Element>();
}

/// Runs to the end through `finish_in`; the messages and the output.
fn run_in<F: TestField>(
    mut p: ZeroCheck<'_, F, Values<'_, F>>,
) -> (Vec<Vec<F>>, ZeroCheckOutput<F>, ZeroCheckBuffers<F>) {
    let mut t = Toy::<F>::new();
    let mut msgs = vec![];
    for _ in 0..p.steps() {
        let mut buf = vec![F::ZERO; p.rule().message_len()];
        prove_step(&mut p, &mut t, &mut buf).unwrap();
        msgs.push(buf);
    }
    let (out, bufs) = p.finish_in().unwrap();
    (msgs, out, bufs)
}

/// Buffers handed from one zero-check to the next (shorter, equal, longer
/// and holding the last run's values) give the run of fresh ones.
fn buffers_reused<F: TestField>() {
    let mut rng = Rng(0xb0f);
    let cfg = ZeroCheckConfig {
        window: 2,
        memory: 3 * 16 * core::mem::size_of::<F>(),
        parallel: false,
    };
    let mut bufs = ZeroCheckBuffers::default();
    for n in [6u32, 8, 8, 5, 7] {
        let len = 1usize << n;
        let a: Vec<F> = rand_vec(&mut rng, len);
        let b: Vec<F> = rand_vec(&mut rng, len);
        let c: Vec<F> = rand_vec(&mut rng, len - 3);
        let r: Vec<F> = rand_vec(&mut rng, n as usize);
        let claim = zc_sum(&a, &b, &c, &r);
        let (ta, tb, tc) = (Values(&a, n), Values(&b, n), Values(&c, n));
        let point = EqPoint::free(r.clone());
        let fresh = ZeroCheck::new(&ta, &tb, &tc, point.clone(), claim, cfg).unwrap();
        let (m0, o0, _) = run_in(fresh);
        let again: ZeroCheck<'_, F, Values<'_, F>> =
            ZeroCheck::build_in(&ta, &tb, &tc, point, claim, None, cfg, bufs).unwrap();
        let (m1, o1, back) = run_in(again);
        assert_eq!(m0, m1, "n = {n}");
        assert_eq!(o0, o1, "n = {n}");
        bufs = back;
    }
}

#[test]
fn buffers_reused_prime() {
    buffers_reused::<F61>();
}

#[test]
fn buffers_reused_gf2_128() {
    buffers_reused::<Element>();
}

/// `stored()` after every step: none before the first stored pass, then
/// each table bound by the first `level` challenges, `⌈len / 2^level⌉`
/// entries; serial and parallel.
fn stored_is_bound<F: TestField>() {
    let mut rng = Rng(0x57);
    let n = 9u32;
    let a: Vec<F> = rand_vec(&mut rng, 300);
    let b: Vec<F> = rand_vec(&mut rng, 1 << n);
    let c: Vec<F> = rand_vec(&mut rng, 77);
    let r: Vec<F> = rand_vec(&mut rng, n as usize);
    let claim = zc_sum(&a, &b, &c, &r);
    let (ta, tb, tc) = (Values(&a, n), Values(&b, n), Values(&c, n));
    for parallel in [false, true] {
        let cfg = ZeroCheckConfig {
            window: 3,
            memory: 3 * 64 * core::mem::size_of::<F>(),
            parallel,
        };
        let mut p = ZeroCheck::new(&ta, &tb, &tc, EqPoint::free(r.clone()), claim, cfg).unwrap();
        assert!(p.stored().is_none());
        let mut t = Toy::<F>::new();
        let mut seen = vec![];
        for _ in 0..p.steps() {
            let mut buf = vec![F::ZERO; p.rule().message_len()];
            prove_step(&mut p, &mut t, &mut buf).unwrap();
            if let Some((level, set)) = p.stored() {
                seen.push((level as usize, set.map(<[F]>::to_vec)));
            }
        }
        let (out, _) = p.finish_in().unwrap();
        let levels: Vec<usize> = seen.iter().map(|s| s.0).collect();
        assert_eq!(levels, [3, 3, 3, 6, 6, 6], "parallel {parallel}");
        for (level, set) in &seen {
            for (t, tab) in [&a, &b, &c].into_iter().enumerate() {
                assert_eq!(set[t].len(), tab.len().div_ceil(1 << level));
                for (i, v) in set[t].iter().enumerate() {
                    let block: Vec<F> = (0..1usize << level)
                        .map(|x| tab.get((i << level) + x).copied().unwrap_or(F::ZERO))
                        .collect();
                    assert_eq!(*v, mle(&block, *level, &out.challenges[..*level]));
                }
            }
        }
    }
}

#[test]
fn stored_is_bound_prime() {
    stored_is_bound::<F61>();
}

#[test]
fn stored_is_bound_gf2_128() {
    stored_is_bound::<Element>();
}

/// Marking coordinates fixed changes nothing.
fn fixed_equals_free<F: TestField>() {
    let mut rng = Rng(0xf1);
    let n = 6u32;
    let a: Vec<F> = rand_vec(&mut rng, 64);
    let b: Vec<F> = rand_vec(&mut rng, 64);
    let c: Vec<F> = rand_vec(&mut rng, 40);
    let r: Vec<F> = rand_vec(&mut rng, n as usize);
    let claim = zc_sum(&a, &b, &c, &r);
    let (ta, tb, tc) = (Values(&a, n), Values(&b, n), Values(&c, n));
    for cfg in configs::<F>() {
        let free = run(
            ZeroCheck::new(&ta, &tb, &tc, EqPoint::free(r.clone()), claim, cfg).unwrap(),
            claim,
        )
        .unwrap();
        for fixed in [vec![true; 6], vec![true, false, true, false, false, true]] {
            let p = EqPoint::new(r.clone(), fixed).unwrap();
            let fr = run(ZeroCheck::new(&ta, &tb, &tc, p, claim, cfg).unwrap(), claim).unwrap();
            same(&free, &fr);
        }
    }
}

#[test]
fn fixed_equals_free_prime() {
    fixed_equals_free::<F61>();
}

#[test]
fn fixed_equals_free_gf2_128() {
    fixed_equals_free::<Element>();
}

// ---------------------------------------------------------------------------
// The skip.

/// `S` and `Λ`: random points over a prime field; over GF(2^128) a
/// subspace and a shift of it.
fn domains<F: TestField>(rng: &mut Rng, k: u32, subspace: bool) -> (Vec<F>, Vec<F>) {
    let ns = 1usize << k;
    if !subspace {
        return (rand_vec(rng, ns), rand_vec(rng, ns));
    }
    let basis: Vec<F> = rand_vec(rng, k as usize);
    let span = |i: usize| {
        (0..k as usize).fold(
            F::ZERO,
            |a, j| if i >> j & 1 == 1 { a.add(basis[j]) } else { a },
        )
    };
    let shift = F::random(rng);
    (
        (0..ns).map(span).collect(),
        (0..ns).map(|i| span(i).add(shift)).collect(),
    )
}

fn lagrange<F: TestField>(domain: &[F], z: F) -> Vec<F> {
    (0..domain.len())
        .map(|s| {
            (0..domain.len()).filter(|&t| t != s).fold(F::ONE, |p, t| {
                p.mul(z.sub(domain[t]))
                    .mul(domain[s].sub(domain[t]).inverse().unwrap())
            })
        })
        .collect()
}

/// `f^(z, y) = ∑_s L_s(z) f(s + 2^k y)` for every `y`.
fn skip_fold<F: TestField>(t: &[F], n: u32, k: u32, w: &[F]) -> Vec<F> {
    (0..1usize << (n - k))
        .map(|y| (0..1usize << k).fold(F::ZERO, |s, c| s.add(w[c].mul(get(t, c + (y << k))))))
        .collect()
}

/// The skip message against `E(λ) · Q(λ)` computed directly, the verifier
/// (`Round::domain_sum`) accepts it and its next claim is `E(z) Q(z)`; then
/// every round against the round polynomial of the bound tables, the final
/// values and eq factor; every configuration gives the same run.
/// `with_eq`: the point has all n coordinates (the skipped variables carry an eq factor); otherwise only the n - k
/// unskipped ones (E = 1, the claim is a plain sum over the skipped variables).
fn skip_against_direct<F: TestField>(subspace: bool, with_eq: bool) {
    let mut rng = Rng(if with_eq { 0x5c1b } else { 0x5c1c });
    let n = 6u32;
    for k in 1..=3u32 {
        let a: Vec<F> = rand_vec(&mut rng, 64);
        let b: Vec<F> = rand_vec(&mut rng, 50);
        let c: Vec<F> = rand_vec(&mut rng, 33);
        let r: Vec<F> = rand_vec(&mut rng, n as usize);
        let (s_dom, extra) = domains::<F>(&mut rng, k, subspace);
        let (r_lo, r_hi) = r.split_at(k as usize);
        let claim = if with_eq {
            zc_sum(&a, &b, &c, &r)
        } else {
            (0..1usize << n).fold(F::ZERO, |acc, i| {
                let t = get(&a, i).mul(get(&b, i)).sub(get(&c, i));
                acc.add(eq_at(r_hi, i >> k).mul(t))
            })
        };
        let (ta, tb, tc) = (Values(&a, n), Values(&b, n), Values(&c, n));
        let point = if with_eq {
            EqPoint::free(r.clone())
        } else {
            EqPoint::free(r_hi.to_vec())
        };
        let e_of = |z: F| {
            if !with_eq {
                return F::ONE;
            }
            let l = lagrange(&s_dom, z);
            (0..1usize << k).fold(F::ZERO, |s, i| s.add(l[i].mul(eq_at(r_lo, i))))
        };
        let q_of = |z: F| {
            let l = lagrange(&s_dom, z);
            let (az, bz, cz) = (
                skip_fold(&a, n, k, &l),
                skip_fold(&b, n, k, &l),
                skip_fold(&c, n, k, &l),
            );
            e_of(z).mul(zc_sum(&az, &bz, &cz, r_hi))
        };
        let mut first: Option<Run<F>> = None;
        for cfg in configs::<F>() {
            let skip = RsSkip::new(&ta, &tb, &tc, &point, &s_dom, &extra, false).unwrap();
            assert_eq!(skip.num_vars(), k);
            let zc =
                ZeroCheck::with_skip(&ta, &tb, &tc, point.clone(), claim, skip, k, cfg).unwrap();
            assert_eq!(zc.skip_vars(), k);
            let zr = run(zc, claim).unwrap();
            // The skip message: all coefficients of q, degree 3 (2^k − 1).
            assert_eq!(zr.msgs[0].len(), 3 * (1 << k) - 2);
            for x in [F::random(&mut rng), s_dom[0], extra[1]] {
                assert_eq!(horner(&zr.msgs[0], x), q_of(x));
            }
            let z = zr.chals[0];
            assert_eq!(zr.claims[1], q_of(z));
            // The rounds after it.
            let l = lagrange(&s_dom, z);
            let (az, bz, cz) = (
                skip_fold(&a, n, k, &l),
                skip_fold(&b, n, k, &l),
                skip_fold(&c, n, k, &l),
            );
            let m = (n - k) as usize;
            let ez = e_of(z);
            for j in 0..m {
                let h = decode(&zr.msgs[j + 1], zr.claims[j + 1]);
                let rho = &zr.chals[1..j + 1];
                for x in [F::ZERO, F::ONE, F::random(&mut rng)] {
                    let want = ez.mul(direct_round([&az, &bz, &cz], m, r_hi, rho, x));
                    assert_eq!(horner(&h, x), want, "k {k} round {j} {cfg:?}");
                }
            }
            let pt = &zr.chals[1..];
            assert_eq!(
                zr.out.values,
                [mle(&az, m, pt), mle(&bz, m, pt), mle(&cz, m, pt)]
            );
            let eq = r_hi
                .iter()
                .zip(pt)
                .fold(ez, |p, (ri, x)| p.mul(eq1(*ri, *x)));
            assert_eq!(zr.out.eq, eq);
            assert!(final_holds(&zr));
            match &first {
                None => first = Some(zr),
                Some(f) => same(f, &zr),
            }
        }
    }
}

#[test]
fn skip_against_direct_prime() {
    skip_against_direct::<F61>(false, true);
}

#[test]
fn skip_against_direct_gf2_128() {
    skip_against_direct::<Element>(true, true);
}

#[test]
fn skip_without_eq_against_direct_prime() {
    skip_against_direct::<F61>(false, false);
}

#[test]
fn skip_without_eq_against_direct_gf2_128() {
    skip_against_direct::<Element>(true, false);
}

/// A skip over all variables: one step, no rounds.
#[test]
fn skip_of_every_variable() {
    let mut rng = Rng(0xa11);
    let n = 3u32;
    let a: Vec<Element> = rand_vec(&mut rng, 8);
    let b: Vec<Element> = rand_vec(&mut rng, 8);
    let c: Vec<Element> = rand_vec(&mut rng, 8);
    let r: Vec<Element> = rand_vec(&mut rng, 3);
    let (s, x) = domains::<Element>(&mut rng, 3, true);
    let claim = zc_sum(&a, &b, &c, &r);
    let (ta, tb, tc) = (Values(&a, n), Values(&b, n), Values(&c, n));
    let point = EqPoint::free(r);
    for memory in [0, usize::MAX] {
        let cfg = ZeroCheckConfig {
            window: 2,
            memory,
            parallel: false,
        };
        let skip = RsSkip::new(&ta, &tb, &tc, &point, &s, &x, false).unwrap();
        let zc = ZeroCheck::with_skip(&ta, &tb, &tc, point.clone(), claim, skip, 3, cfg).unwrap();
        assert_eq!(zc.steps(), 1);
        let zr = run(zc, claim).unwrap();
        assert!(final_holds(&zr));
    }
}

/// `capture`: the skip's weights on the low variables, the caller's on the
/// high ones; without a skip, `fold_high`.
fn capture_against_direct<F: TestField>() {
    let mut rng = Rng(0xca9);
    let n = 7u32;
    let k = 2u32;
    let a: Vec<F> = rand_vec(&mut rng, 128);
    let b: Vec<F> = rand_vec(&mut rng, 128);
    let c: Vec<F> = rand_vec(&mut rng, 100);
    let r: Vec<F> = rand_vec(&mut rng, n as usize);
    let (s, x) = domains::<F>(&mut rng, k, false);
    let (ta, tb, tc) = (Values(&a, n), Values(&b, n), Values(&c, n));
    let point = EqPoint::free(r);
    let cfg = configs::<F>()[5];
    let skip = RsSkip::new(&ta, &tb, &tc, &point, &s, &x, false).unwrap();
    let mut zc = ZeroCheck::with_skip(&ta, &tb, &tc, point.clone(), F::ZERO, skip, k, cfg).unwrap();
    let wh: Vec<F> = rand_vec(&mut rng, 8);
    let mut out = vec![F::ZERO; 4];
    assert_eq!(zc.capture(2, 2, &wh, &mut out), Err(Error::Sequence));
    let mut msg = vec![F::ZERO; zc.rule().message_len()];
    let z = prove_step(&mut zc, &mut Toy::new(), &mut msg).unwrap();
    let l = lagrange(&s, z);
    let cz = skip_fold(&c, n, k, &l);
    zc.capture(2, 2, &wh, &mut out).unwrap();
    for (i, o) in out.iter().enumerate() {
        let want = (0..8).fold(F::ZERO, |acc, h| acc.add(wh[h].mul(cz[i + 4 * h])));
        assert_eq!(*o, want);
    }
    assert_eq!(zc.capture(3, 2, &wh, &mut out), Err(Error::Shape));
    assert_eq!(zc.capture(2, 1, &wh, &mut out), Err(Error::Length));
    // No skip: fold_high on the table.
    let zc = ZeroCheck::new(&ta, &tb, &tc, point, F::ZERO, cfg).unwrap();
    let wh: Vec<F> = rand_vec(&mut rng, 16);
    let mut out = vec![F::ZERO; 8];
    zc.capture(0, 3, &wh, &mut out).unwrap();
    for (i, o) in out.iter().enumerate() {
        let want = (0..16).fold(F::ZERO, |acc, h| acc.add(wh[h].mul(a[i + 8 * h])));
        assert_eq!(*o, want);
    }
}

#[test]
fn capture_against_direct_prime() {
    capture_against_direct::<F61>();
}

#[test]
fn capture_against_direct_gf2_128() {
    capture_against_direct::<Element>();
}

// ---------------------------------------------------------------------------
// Honest zero-checks over bits and small values; a wrong entry is caught.

/// Runs `a · b − c` for packed bits with `c = a AND b` (a true zero-check),
/// then with one bit of `c` flipped: with a skip the skip's check rejects,
/// without one the final check fails.
fn bits_zero_check<F: TestField>(subspace: bool) {
    let mut rng = Rng(0xb175);
    let n = 9u32;
    // 7 words: the table is shorter than 2^9.
    let wa: Vec<u64> = (0..7).map(|_| rng.next()).collect();
    let wb: Vec<u64> = (0..7).map(|_| rng.next()).collect();
    let wc: Vec<u64> = wa.iter().zip(&wb).map(|(x, y)| x & y).collect();
    let mut bad = wc.clone();
    bad[3] ^= 1 << 17;
    let r: Vec<F> = rand_vec(&mut rng, n as usize);
    let point = EqPoint::free(r);
    let (ta, tb) = (Bits(&wa, n), Bits(&wb, n));
    for (words, honest) in [(&wc, true), (&bad, false)] {
        let tc = Bits(words, n);
        for cfg in [configs::<F>()[1], configs::<F>()[10], configs::<F>()[15]] {
            let zr = run(
                ZeroCheck::new(&ta, &tb, &tc, point.clone(), F::ZERO, cfg).unwrap(),
                F::ZERO,
            )
            .unwrap();
            assert_eq!(final_holds(&zr), honest);
            let (s, x) = domains::<F>(&mut rng, 3, subspace);
            let skip = RsSkip::new(&ta, &tb, &tc, &point, &s, &x, false).unwrap();
            let zc =
                ZeroCheck::with_skip(&ta, &tb, &tc, point.clone(), F::ZERO, skip, 3, cfg).unwrap();
            match run(zc, F::ZERO) {
                Ok(zr) => {
                    assert!(honest);
                    assert!(final_holds(&zr));
                }
                Err(e) => {
                    assert!(!honest);
                    assert_eq!(e, Error::Rejected);
                }
            }
        }
    }
}

#[test]
fn bits_zero_check_prime() {
    bits_zero_check::<F61>(false);
}

#[test]
fn bits_zero_check_gf2_128() {
    bits_zero_check::<Element>(true);
}

/// Small `u64` values lifted into F61: `c = a · b`, then a wrong entry.
#[test]
fn smalls_zero_check_prime() {
    let mut rng = Rng(0x5a);
    let n = 7u32;
    let a: Vec<u64> = (0..100).map(|_| rng.next() % 1000).collect();
    let b: Vec<u64> = (0..128).map(|_| rng.next() % 1000).collect();
    let c: Vec<u64> = a.iter().zip(&b).map(|(x, y)| x * y).collect();
    let mut bad = c.clone();
    bad[60] += 1;
    let r: Vec<F61> = rand_vec(&mut rng, n as usize);
    let (ta, tb) = (Smalls(&a, n), Smalls(&b, n));
    for (cv, honest) in [(&c, true), (&bad, false)] {
        let tc = Smalls(cv, n);
        for cfg in configs::<F61>() {
            let zc = ZeroCheck::new(&ta, &tb, &tc, EqPoint::free(r.clone()), F61(0), cfg).unwrap();
            let zr = run(zc, F61(0)).unwrap();
            assert_eq!(final_holds(&zr), honest);
        }
    }
}

// ---------------------------------------------------------------------------
// Serial and parallel.

/// The same run with `parallel` on and off, with a skip and without; large
/// enough that the passes and the kernels split (with the feature).
fn serial_equals_parallel<F: TestField>(subspace: bool) {
    let mut rng = Rng(0x9a7);
    let n = 14u32;
    let a: Vec<F> = rand_vec(&mut rng, 1 << n);
    let b: Vec<F> = rand_vec(&mut rng, (1 << n) - 5);
    let c: Vec<F> = rand_vec(&mut rng, 3000);
    let r: Vec<F> = rand_vec(&mut rng, n as usize);
    let claim = zc_sum(&a, &b, &c, &r);
    let (ta, tb, tc) = (Values(&a, n), Values(&b, n), Values(&c, n));
    let point = EqPoint::free(r);
    let (s, x) = domains::<F>(&mut rng, 2, subspace);
    let field = core::mem::size_of::<F>();
    for (window, memory) in [(3, 3 << (12 + field.trailing_zeros())), (2, usize::MAX)] {
        let mut runs = vec![];
        for parallel in [false, true] {
            let cfg = ZeroCheckConfig {
                window,
                memory,
                parallel,
            };
            let zc = ZeroCheck::new(&ta, &tb, &tc, point.clone(), claim, cfg).unwrap();
            let plain = run(zc, claim).unwrap();
            assert!(final_holds(&plain));
            let skip = RsSkip::new(&ta, &tb, &tc, &point, &s, &x, parallel).unwrap();
            let zc =
                ZeroCheck::with_skip(&ta, &tb, &tc, point.clone(), claim, skip, 2, cfg).unwrap();
            let skipped = run(zc, claim).unwrap();
            assert!(final_holds(&skipped));
            runs.push((plain, skipped));
        }
        same(&runs[0].0, &runs[1].0);
        same(&runs[0].1, &runs[1].1);
    }
}

#[test]
fn serial_equals_parallel_prime() {
    serial_equals_parallel::<F61>(false);
}

#[test]
fn serial_equals_parallel_gf2_128() {
    serial_equals_parallel::<Element>(true);
}

// ---------------------------------------------------------------------------
// Shapes and sequence.

#[test]
fn shapes_and_sequence() {
    let v = vec![F61(1); 16];
    let short = vec![F61(1); 8];
    let (t4, t3) = (Values(&v, 4), Values(&short, 3));
    let p = EqPoint::free(vec![F61(5); 4]);
    let cfg = ZeroCheckConfig {
        window: 2,
        memory: 0,
        parallel: false,
    };
    let new = |a, b, c, p: EqPoint<F61>, cfg| ZeroCheck::new(a, b, c, p, F61(0), cfg).err();
    assert_eq!(new(&t4, &t4, &t3, p.clone(), cfg), Some(Error::Shape));
    assert_eq!(
        new(&t4, &t4, &t4, EqPoint::free(vec![F61(5); 3]), cfg),
        Some(Error::Shape)
    );
    for window in [0, 5] {
        let bad = ZeroCheckConfig { window, ..cfg };
        assert_eq!(new(&t4, &t4, &t4, p.clone(), bad), Some(Error::Shape));
    }
    // A fixed coordinate of 1 has no inverse of 1 − r.
    let one = EqPoint::new(
        vec![F61(5), F61(1), F61(5), F61(5)],
        vec![false, true, false, false],
    );
    assert_eq!(new(&t4, &t4, &t4, one.unwrap(), cfg), Some(Error::Zero));
    let empty = Values(&v[..1], 0);
    assert_eq!(
        new(&empty, &empty, &empty, EqPoint::free(vec![]), cfg),
        Some(Error::Shape)
    );
    // A skip of more variables than there are.
    let (s, x) = (vec![F61(1), F61(2)], vec![F61(3)]);
    let skip = RsSkip::new(&t4, &t4, &t4, &p, &s, &x, false).unwrap();
    assert_eq!(
        ZeroCheck::with_skip(&t4, &t4, &t4, p.clone(), F61(0), skip, 5, cfg).err(),
        Some(Error::Shape)
    );
    assert_eq!(
        RsSkip::new(&t4, &t4, &t4, &p, &[F61(1), F61(1)], &x, false).err(),
        Some(Error::Zero)
    );
    assert_eq!(
        RsSkip::new(&t4, &t4, &t4, &p, &[F61(1), F61(2), F61(3)], &x, false).err(),
        Some(Error::Shape)
    );
    assert_eq!(
        RsSkip::new(&t4, &t4, &t4, &p, &s, &[], false).err(),
        Some(Error::Length)
    );
    // Sequence.
    let mut zc = ZeroCheck::new(&t4, &t4, &t4, p, F61(0), cfg).unwrap();
    let mut buf = vec![F61(0); 3];
    assert_eq!(zc.bind(&F61(2)), Err(Error::Sequence));
    assert_eq!(zc.message(&mut buf[..2]), Err(Error::Length));
    zc.message(&mut buf).unwrap();
    assert_eq!(zc.message(&mut buf), Err(Error::Sequence));
    zc.bind(&F61(2)).unwrap();
    assert_eq!(zc.finish().err(), Some(Error::Sequence));
}

/// A table of packed words, entry `x` the sum of the weights of word `x`'s
/// set bits; with `fused` it hands out its words.
struct Words<'a, F> {
    words: &'a [u64],
    weights: &'a [F; 64],
    fused: bool,
    n: u32,
}

impl<F: TestField> Table<F> for Words<'_, F> {
    fn num_vars(&self) -> u32 {
        self.n
    }
    fn len(&self) -> usize {
        self.words.len()
    }
    fn read(&self, start: usize, out: &mut [F]) {
        for (i, value) in out.iter_mut().enumerate() {
            let word = self.words.get(start + i).copied().unwrap_or(0);
            *value = self
                .weights
                .iter()
                .enumerate()
                .filter(|(j, _)| word >> j & 1 == 1)
                .fold(F::ZERO, |s, (_, w)| s.add(*w));
        }
    }
    fn fold_low(&self, weights: &[F], start: usize, out: &mut [F]) {
        let p = weights.len();
        let mut e = [F::ZERO];
        for (j, value) in out.iter_mut().enumerate() {
            *value = F::ZERO;
            for (x, w) in weights.iter().enumerate() {
                self.read((start + j) * p + x, &mut e);
                *value = value.add(w.mul(e[0]));
            }
        }
    }
    fn weighted_words(&self, start: usize, count: usize) -> Option<(&[u64], &[F; 64])> {
        if self.fused {
            Some((
                self.words.get(start..start.checked_add(count)?)?,
                self.weights,
            ))
        } else {
            None
        }
    }
}

/// The eq table of `r`: entry `s` is the product over `i` of `r[i]` or
/// `1 - r[i]` by bit `i` of `s`.
fn eq_table<F: TestField>(r: &[F]) -> Vec<F> {
    (0..1usize << r.len())
        .map(|s| {
            r.iter().enumerate().fold(F::ONE, |e, (i, &ri)| {
                e.mul(if s >> i & 1 == 1 { ri } else { F::ONE.sub(ri) })
            })
        })
        .collect()
}

fn weighted_windows<F: TestField>() {
    let mut rng = Rng(92153);
    let a: Vec<_> = (0..249).map(|_| rng.next()).collect();
    let b: Vec<_> = (0..256).map(|_| rng.next()).collect();
    let weights = core::array::from_fn(|_| F::random(&mut rng));
    let lo = rand_vec(&mut rng, 4);
    let hi = rand_vec(&mut rng, 8);
    let run = |parallel, fused| {
        let table = |words| Words {
            words,
            weights: &weights,
            fused,
            n: 8,
        };
        let mut acc = [F::ZERO; 27];
        WindowPass::new(3, 4, parallel)
            .unwrap()
            .run(
                &table(&a),
                &table(&b),
                &table(&[]),
                &[F::ONE],
                3,
                &lo,
                &hi,
                &mut acc,
            )
            .unwrap();
        acc
    };
    let expected = run(false, false);
    assert_eq!(run(false, true), expected);
    assert_eq!(run(true, true), expected);
}

/// Low suffix weights that are an eq table take the factored kernel; the
/// result equals the unfused pass, as does a run past the stored words of
/// one table and weights that are no product.
fn factored_windows<F: TestField>() {
    let mut rng = Rng(5113);
    for (l, hb, na, nb) in [
        (3u32, 2u32, 200, 256),
        (6, 3, 4000, 4096),
        (11, 2, 60_000, 49_152),
    ] {
        let n = 3 + l + hb;
        let a: Vec<_> = (0..na).map(|_| rng.next()).collect();
        let b: Vec<_> = (0..nb).map(|_| rng.next()).collect();
        let weights = core::array::from_fn(|_| F::random(&mut rng));
        let r = rand_vec::<F>(&mut rng, l as usize);
        let eq = eq_table(&r);
        let other = rand_vec::<F>(&mut rng, 1 << l);
        let hi = rand_vec::<F>(&mut rng, 1 << hb);
        for lo in [&eq, &other] {
            let run = |parallel, fused| {
                let table = |words| Words {
                    words,
                    weights: &weights,
                    fused,
                    n,
                };
                let mut acc = [F::ZERO; 27];
                WindowPass::new(3, 1 << l, parallel)
                    .unwrap()
                    .run(
                        &table(&a),
                        &table(&b),
                        &table(&[]),
                        &[F::ONE],
                        3,
                        lo,
                        &hi,
                        &mut acc,
                    )
                    .unwrap();
                acc
            };
            let expected = run(false, false);
            assert_eq!(run(false, true), expected, "l = {l}");
            assert_eq!(run(true, true), expected, "l = {l}");
        }
    }
}

/// [`factored_windows`] for the pass that binds three variables by a
/// prefix and stores the bound tables.
fn factored_store_windows<F: TestField>() {
    let mut rng = Rng(7919);
    for (l, hb, na, nb) in [
        (3u32, 2u32, 1_700usize, 2_048usize),
        (6, 1, 8_000, 6_000),
        (11, 2, 500_000, 393_216),
    ] {
        let n = 6 + l + hb;
        let a: Vec<_> = (0..na).map(|_| rng.next()).collect();
        let b: Vec<_> = (0..nb).map(|_| rng.next()).collect();
        let weights = core::array::from_fn(|_| F::random(&mut rng));
        let prefix = rand_vec::<F>(&mut rng, 8);
        let eq = eq_table(&rand_vec::<F>(&mut rng, l as usize));
        let other = rand_vec::<F>(&mut rng, 1 << l);
        let hi = rand_vec::<F>(&mut rng, 1 << hb);
        for lo in [&eq, &other] {
            let run = |parallel, fused| {
                let table = |words| Words {
                    words,
                    weights: &weights,
                    fused,
                    n,
                };
                let mut acc = [F::ZERO; 27];
                let mut oa = vec![F::ZERO; na.div_ceil(8)];
                let mut ob = vec![F::ZERO; nb.div_ceil(8)];
                WindowPass::new(3, 1 << l, parallel)
                    .unwrap()
                    .run_store_with::<_, ark_sc::Portable>(
                        [&table(&a), &table(&b), &table(&[])],
                        &prefix,
                        3,
                        lo,
                        &hi,
                        &mut acc,
                        [&mut oa, &mut ob, &mut []],
                    )
                    .unwrap();
                (acc, oa, ob)
            };
            let expected = run(false, false);
            assert!(run(false, true) == expected, "l = {l}");
            assert!(run(true, true) == expected, "l = {l}");
        }
    }
}

#[test]
fn factored_store_windows_prime() {
    factored_store_windows::<F61>();
}

#[test]
fn factored_store_windows_binary() {
    factored_store_windows::<Element>();
}

#[test]
fn factored_windows_prime() {
    factored_windows::<F61>();
}

#[test]
fn factored_windows_binary() {
    factored_windows::<Element>();
}

#[test]
fn weighted_windows_prime() {
    weighted_windows::<F61>();
}

#[test]
fn weighted_windows_binary() {
    weighted_windows::<Element>();
}
