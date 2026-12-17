//! Prover and verifier agree, wrong messages fail, masked rows hold, over a
//! prime field and over GF(2^128).
#![allow(clippy::unwrap_used, clippy::panic)]

mod common;

use ark_sc::{
    mask, prove_step, verify_step, verify_step_masked, Affine, Claim, EqFactored, Error, Order,
    Point, Product, Round, StepRule, Strategy, Transcript, Vsbw,
};
use ark_transforms::gf2_128::Element;
use common::{eq_at, horner, mle, Rng, TestField, Toy, F61};

fn rand_vec<F: TestField>(rng: &mut Rng, n: usize) -> Vec<F> {
    (0..n).map(|_| F::random(rng)).collect()
}

/// Boolean rules for degree `d`, in every encoding.
fn boolean_rules<F: TestField>(rng: &mut Rng, d: usize) -> Vec<Round<F>> {
    let mut points = vec![
        Point::Finite(F::ZERO),
        Point::Finite(F::ONE),
        Point::Infinity,
    ];
    while points.len() < d + 1 {
        points.push(Point::Finite(F::random(rng)));
    }
    points.truncate(d + 1);
    let mut out = vec![
        Round::coefficients(d, None).unwrap(),
        Round::coefficients(d, Some(d)).unwrap(),
        Round::values(&points, None).unwrap(),
        Round::values(&points, Some(1)).unwrap(),
    ];
    if let Ok(r) = Round::coefficients(d, Some(1)) {
        out.push(r);
    }
    out
}

fn rules_give_q_at_r<F: TestField>() {
    let mut rng = Rng(0x1234_5678);
    for d in 1..=4 {
        let q: Vec<F> = rand_vec(&mut rng, d + 1);
        let w = F::random(&mut rng);
        for plain in boolean_rules::<F>(&mut rng, d) {
            for eq in [None, Some(w)] {
                let rule = match eq {
                    None => plain.clone(),
                    Some(w) => plain.clone().with_eq(w).unwrap(),
                };
                if let (Some(w), Some(_)) = (eq, plain.omitted()) {
                    // The eq constructor gives the same rule.
                    let direct = Round::coefficients_eq(d, Some(0), w).unwrap();
                    assert_eq!(direct.message_len(), d);
                }
                let (claim, scale): (F, Box<dyn Fn(F) -> F>) = match eq {
                    None => (
                        horner(&q, F::ZERO).add(horner(&q, F::ONE)),
                        Box::new(|_| F::ONE),
                    ),
                    Some(w) => (
                        F::ONE
                            .sub(w)
                            .mul(horner(&q, F::ZERO))
                            .add(w.mul(horner(&q, F::ONE))),
                        Box::new(move |r: F| F::ONE.sub(w).mul(F::ONE.sub(r)).add(w.mul(r))),
                    ),
                };
                let mut msg = vec![F::ZERO; rule.message_len()];
                rule.encode_coefficients(&q, &mut msg).unwrap();
                let (next, r) = verify_step(&rule, &mut Toy::new(), claim, &msg).unwrap();
                assert_eq!(next, scale(r).mul(horner(&q, r)), "degree {d}");
                // A wrong message: rejected where the rule checks, else a
                // wrong next claim.
                msg[0] = msg[0].add(F::ONE);
                match verify_step(&rule, &mut Toy::new(), claim, &msg) {
                    Err(Error::Rejected) => assert!(rule.omitted().is_none()),
                    // Accepted: either the rule derives an entry, or the
                    // changed entry has weight zero in the check (c_0 in
                    // characteristic 2). The next claim is then wrong.
                    Ok((bad, r2)) => assert_ne!(bad, scale(r2).mul(horner(&q, r2))),
                    Err(e) => panic!("{e:?}"),
                }
            }
        }
    }
}

#[test]
fn rules_give_q_at_r_prime() {
    rules_give_q_at_r::<F61>();
}

#[test]
fn rules_give_q_at_r_gf2_128() {
    rules_give_q_at_r::<Element>();
}

#[test]
fn constant_term_cannot_be_left_out_in_characteristic_2() {
    assert_eq!(
        Round::<Element>::coefficients(3, Some(0)).err(),
        Some(Error::Zero)
    );
    assert!(Round::<F61>::coefficients(3, Some(0)).is_ok());
}

#[test]
fn equal_points_are_refused() {
    let p = [Point::Finite(F61(5)), Point::Finite(F61(5))];
    assert_eq!(Round::values(&p, None).err(), Some(Error::Zero));
    let p = [Point::Finite(F61(5)), Point::Infinity, Point::Infinity];
    assert_eq!(Round::values(&p, None).err(), Some(Error::Shape));
}

/// A univariate skip over an 8-point subspace of GF(2^128).
#[test]
fn domain_sum_over_a_binary_subspace() {
    let mut rng = Rng(99);
    let basis: Vec<Element> = rand_vec(&mut rng, 3);
    let domain: Vec<Element> = (0..8)
        .map(|i| {
            (0..3).fold(Element(0), |a, b| {
                if i >> b & 1 == 1 {
                    a.add(basis[b])
                } else {
                    a
                }
            })
        })
        .collect();
    let d = 10;
    // The power sums over a subspace vanish for most exponents.
    let zero_weights = (0..=d)
        .filter(|&j| {
            domain.iter().fold(Element(0), |a, x| {
                a.add((0..j).fold(Element(1), |p, _| p.mul(*x)))
            }) == Element(0)
        })
        .count();
    assert!(zero_weights >= d - 2);
    assert_eq!(
        Round::domain_sum(&domain, d, Some(0)).err(),
        Some(Error::Zero)
    );
    let rule = Round::domain_sum(&domain, d, None).unwrap();
    let q: Vec<Element> = rand_vec(&mut rng, d + 1);
    let claim = domain.iter().fold(Element(0), |a, x| a.add(horner(&q, *x)));
    let mut msg = vec![Element(0); rule.message_len()];
    rule.encode_coefficients(&q, &mut msg).unwrap();
    let (next, r) = verify_step(&rule, &mut Toy::new(), claim, &msg).unwrap();
    assert_eq!(next, horner(&q, r));
    assert_eq!(
        verify_step(&rule, &mut Toy::new(), claim.add(Element(1)), &msg).err(),
        Some(Error::Rejected)
    );
}

fn point_of<F: TestField>(order: Order, chals: &[F]) -> Vec<F> {
    let mut p = chals.to_vec();
    if order == Order::HighFirst {
        p.reverse();
    }
    p
}

const N: usize = 5;
const LENS: [usize; 3] = [32, 27, 20];

fn tables<F: TestField>(rng: &mut Rng) -> Vec<Vec<F>> {
    LENS.iter().map(|&l| rand_vec(rng, l)).collect()
}

fn product_sum<F: TestField>(t: &[Vec<F>], w: Option<&[F]>) -> F {
    (0..1usize << N).fold(F::ZERO, |acc, x| {
        let g = t
            .iter()
            .fold(F::ONE, |p, ti| p.mul(ti.get(x).copied().unwrap_or(F::ZERO)));
        let e = w.map_or(F::ONE, |w| eq_at(w, x));
        acc.add(e.mul(g))
    })
}

fn vsbw_runs<F: TestField>() {
    let mut rng = Rng(7);
    for order in [Order::LowFirst, Order::HighFirst] {
        for rule in boolean_rules::<F>(&mut rng, 3) {
            let t = tables::<F>(&mut rng);
            let mut claim = product_sum(&t, None);
            let mut p =
                Vsbw::new(t.clone(), N as u32, order, Product::new(3).unwrap(), rule).unwrap();
            let (mut pt, mut vt) = (Toy::<F>::new(), Toy::<F>::new());
            let mut chals = vec![];
            for _ in 0..p.steps() {
                let mut buf = vec![F::ZERO; p.rule().message_len()];
                let rule = p.rule().clone();
                let c = prove_step(&mut p, &mut pt, &mut buf).unwrap();
                let (next, c2) = verify_step(&rule, &mut vt, claim, &buf).unwrap();
                assert_eq!(c, c2);
                claim = next;
                chals.push(c);
            }
            let values = p.finish().unwrap();
            let point = point_of(order, &chals);
            for (ti, vi) in t.iter().zip(&values) {
                assert_eq!(mle(ti, N, &point), *vi);
            }
            assert_eq!(claim, values.iter().fold(F::ONE, |a, v| a.mul(*v)));
        }
    }
}

#[test]
fn vsbw_prime() {
    vsbw_runs::<F61>();
}

#[test]
fn vsbw_gf2_128() {
    vsbw_runs::<Element>();
}

fn eq_factored_runs<F: TestField>() {
    let mut rng = Rng(11);
    for order in [Order::LowFirst, Order::HighFirst] {
        for omit in [None, Some(0), Some(3)] {
            let t = tables::<F>(&mut rng);
            let w: Vec<F> = rand_vec(&mut rng, N);
            let mut claim = product_sum(&t, Some(&w));
            let mut p =
                EqFactored::new(t.clone(), w.clone(), order, Product::new(3).unwrap(), omit)
                    .unwrap();
            let (mut pt, mut vt) = (Toy::<F>::new(), Toy::<F>::new());
            let mut chals = vec![];
            for _ in 0..p.steps() {
                let mut buf = vec![F::ZERO; p.rule().message_len()];
                let rule = p.rule().clone();
                let c = prove_step(&mut p, &mut pt, &mut buf).unwrap();
                claim = verify_step(&rule, &mut vt, claim, &buf).unwrap().0;
                chals.push(c);
            }
            let out = p.finish().unwrap();
            let point = point_of(order, &chals);
            let eq = w.iter().zip(&point).fold(F::ONE, |a, (wi, ri)| {
                a.mul(F::ONE.sub(*wi).mul(F::ONE.sub(*ri)).add(wi.mul(*ri)))
            });
            assert_eq!(out.eq, eq);
            for (ti, vi) in t.iter().zip(&out.values) {
                assert_eq!(mle(ti, N, &point), *vi);
            }
            assert_eq!(
                claim,
                eq.mul(out.values.iter().fold(F::ONE, |a, v| a.mul(*v)))
            );
        }
    }
}

#[test]
fn eq_factored_prime() {
    eq_factored_runs::<F61>();
}

#[test]
fn eq_factored_gf2_128() {
    eq_factored_runs::<Element>();
}

/// A full run with one message element changed fails: at the step if the
/// rule checks, else at the final check.
fn tampered_run_fails<F: TestField>() {
    let mut rng = Rng(5);
    for rule in boolean_rules::<F>(&mut rng, 3) {
        let checks = rule.omitted().is_none();
        let t = tables::<F>(&mut rng);
        let mut claim = product_sum(&t, None);
        let mut p =
            Vsbw::new(t, N as u32, Order::LowFirst, Product::new(3).unwrap(), rule).unwrap();
        let (mut pt, mut vt) = (Toy::<F>::new(), Toy::<F>::new());
        let mut rejected = false;
        for step in 0..p.steps() {
            let mut buf = vec![F::ZERO; p.rule().message_len()];
            let rule = p.rule().clone();
            p.message(&mut buf).unwrap();
            if step == 2 {
                buf[0] = buf[0].add(F::ONE);
            }
            pt.absorb(&buf);
            let c = rule.sample(&mut pt).unwrap();
            p.bind(&c).unwrap();
            match verify_step(&rule, &mut vt, claim, &buf) {
                Ok((next, _)) => claim = next,
                Err(Error::Rejected) => {
                    rejected = true;
                    break;
                }
                Err(e) => panic!("{e:?}"),
            }
        }
        if checks {
            assert!(rejected);
        } else {
            let values = p.finish().unwrap();
            assert_ne!(claim, values.iter().fold(F::ONE, |a, v| a.mul(*v)));
        }
    }
}

#[test]
fn tampered_run_fails_prime() {
    tampered_run_fails::<F61>();
}

#[test]
fn tampered_run_fails_gf2_128() {
    tampered_run_fails::<Element>();
}

/// Masked run: the verifier checks nothing, and its claims and residuals,
/// evaluated at the real pads, are the true values.
fn masked_run<F: TestField>() {
    let mut rng = Rng(3);
    for rule in boolean_rules::<F>(&mut rng, 3) {
        let t = tables::<F>(&mut rng);
        let true_claim = product_sum(&t, None);
        // The initial claim is itself hidden: pad 0 holds it.
        let mut pads: Vec<F> = vec![true_claim];
        let mut claim = Affine::hidden(0);
        let mut residuals = vec![];
        let mut p = Vsbw::new(
            t,
            N as u32,
            Order::HighFirst,
            Product::new(3).unwrap(),
            rule,
        )
        .unwrap();
        let (mut pt, mut vt) = (Toy::<F>::new(), Toy::<F>::new());
        for _ in 0..p.steps() {
            let rule = p.rule().clone();
            let len = rule.message_len();
            let mut buf = vec![F::ZERO; len];
            p.message(&mut buf).unwrap();
            let step_pads: Vec<F> = rand_vec(&mut rng, len);
            mask(&mut buf, &step_pads).unwrap();
            pt.absorb(&buf);
            let c = rule.sample(&mut pt).unwrap();
            p.bind(&c).unwrap();
            let sym: Vec<Affine<F>> = (0..len).map(|j| Affine::hidden(pads.len() + j)).collect();
            pads.extend_from_slice(&step_pads);
            let (next, c2, residual) =
                verify_step_masked(&rule, &mut vt, &claim, &buf, &sym).unwrap();
            assert_eq!(c, c2);
            assert_eq!(residual.is_some(), rule.omitted().is_none());
            residuals.extend(residual);
            claim = next;
        }
        let values = p.finish().unwrap();
        let g = values.iter().fold(F::ONE, |a, v| a.mul(*v));
        assert_eq!(claim.evaluate(&pads), Some(g));
        for r in &residuals {
            assert_eq!(r.evaluate(&pads), Some(F::ZERO));
        }
        // Wrong pads break the rows.
        let mut bad = pads.clone();
        bad[1] = bad[1].add(F::ONE);
        assert!(
            claim.evaluate(&bad) != Some(g)
                || residuals.iter().any(|r| r.evaluate(&bad) != Some(F::ZERO))
        );
        let _ = Affine::<F>::constant(F::ZERO);
    }
}

#[test]
fn masked_prime() {
    masked_run::<F61>();
}

#[test]
fn masked_gf2_128() {
    masked_run::<Element>();
}

#[test]
fn calls_out_of_order_are_refused() {
    let t = vec![vec![F61(1); 4]];
    let rule = Round::coefficients(1, Some(1)).unwrap();
    let mut p = Vsbw::new(t, 2, Order::LowFirst, Product::new(1).unwrap(), rule).unwrap();
    assert_eq!(p.bind(&F61(3)).err(), Some(Error::Sequence));
    let mut buf = [F61(0); 1];
    p.message(&mut buf).unwrap();
    assert_eq!(p.message(&mut buf).err(), Some(Error::Sequence));
    p.bind(&F61(3)).unwrap();
    let mut q = Vsbw::new(
        vec![vec![F61(1); 4]],
        2,
        Order::LowFirst,
        Product::new(1).unwrap(),
        Round::coefficients(1, None).unwrap(),
    )
    .unwrap();
    q.message(&mut [F61(0); 2]).unwrap();
    q.bind(&F61(1)).unwrap();
    assert!(q.finish().is_err());
}

#[test]
fn shapes_are_checked() {
    let rule = Round::<F61>::coefficients(2, None).unwrap();
    assert_eq!(
        Vsbw::new(
            vec![vec![F61(1); 4]; 3],
            2,
            Order::LowFirst,
            Product::new(3).unwrap(),
            rule.clone()
        )
        .err()
        .map(|_| ()),
        Some(())
    );
    assert_eq!(
        Vsbw::new(
            vec![vec![F61(1); 9]; 2],
            3,
            Order::LowFirst,
            Product::new(2).unwrap(),
            rule
        )
        .err()
        .map(|_| ()),
        Some(())
    );
}
