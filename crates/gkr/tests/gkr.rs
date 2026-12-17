//! Random layered circuits over a prime field and over GF(2^128): plain and
//! masked proofs, tampering, widths that are not powers of two.
#![allow(clippy::unwrap_used, clippy::panic)]

mod common;

use ark_gkr::{evaluate, pad_count, prove, verify, verify_masked, Circuit, Error, Layer, Term};
use ark_interop::FieldElement;
use ark_transforms::gf2_128::Element;
use common::{Rng, TestField, Toy, F61};

/// Layers with the given widths, output first: widths[0] is the output.
fn random_circuit<F: TestField>(
    rng: &mut Rng,
    widths: &[usize],
    terms_per_out: usize,
) -> Circuit<F> {
    let mut layers = vec![];
    for i in 0..widths.len() - 1 {
        let (out_width, in_width) = (widths[i], widths[i + 1]);
        let mut terms = vec![];
        for g in 0..out_width {
            for _ in 0..terms_per_out {
                terms.push(Term {
                    out: g,
                    left: (rng.next() as usize) % in_width,
                    right: (rng.next() as usize) % in_width,
                    coef: F::random(rng),
                });
            }
        }
        layers.push(Layer {
            in_width,
            out_width,
            terms,
        });
    }
    Circuit { layers }
}

fn second<F: TestField>() -> F {
    F::small(2)
}

const SHAPES: [&[usize]; 4] = [&[1, 2, 4], &[3, 5, 7, 6], &[8, 8, 8], &[2, 1, 3]];

fn plain<F: TestField>() {
    let mut rng = Rng(42);
    for widths in SHAPES {
        let c = random_circuit::<F>(&mut rng, widths, 3);
        let input: Vec<F> = (0..c.input_width()).map(|_| F::random(&mut rng)).collect();
        let out_point: Vec<F> = (0..c.layers[0].out_vars())
            .map(|_| F::random(&mut rng))
            .collect();
        let (proof, out, truth) =
            prove(&c, &input, &out_point, second(), &mut Toy::new(), None).unwrap();
        let claims = verify(&c, &proof, &out_point, out, second(), &mut Toy::new()).unwrap();
        assert_eq!(claims, truth);
        assert_eq!(
            evaluate(&input, &claims.right_point),
            claims.at_right,
            "{widths:?}"
        );
        assert_eq!(evaluate(&input, &claims.left_point), claims.at_left);

        // A wrong output value is rejected.
        assert!(verify(
            &c,
            &proof,
            &out_point,
            out.add(F::ONE),
            second(),
            &mut Toy::new()
        )
        .is_err());
        // A wrong wire value at a layer's end is rejected, or, at the last
        // layer, gives input claims the input does not satisfy.
        for l in 0..c.layers.len() {
            let mut bad = proof.clone();
            bad.layers[l].wc[0] = bad.layers[l].wc[0].add(F::ONE);
            match verify(&c, &bad, &out_point, out, second(), &mut Toy::new()) {
                Err(Error::Rejected) => {}
                Ok(cl) => assert_ne!(evaluate(&input, &cl.right_point), cl.at_right),
                Err(e) => panic!("{e:?}"),
            }
        }
        // A wrong round value is rejected.
        if let Some(l) = (0..c.layers.len()).find(|&l| !proof.layers[l].rounds.is_empty()) {
            let mut bad = proof.clone();
            bad.layers[l].rounds[0][1] = bad.layers[l].rounds[0][1].add(F::ONE);
            assert!(verify(&c, &bad, &out_point, out, second(), &mut Toy::new()).is_err());
        }
    }
}

#[test]
fn plain_prime() {
    plain::<F61>();
}

#[test]
fn plain_gf2_128() {
    plain::<Element>();
}

fn masked<F: TestField>() {
    let mut rng = Rng(7);
    for widths in SHAPES {
        let c = random_circuit::<F>(&mut rng, widths, 2);
        let input: Vec<F> = (0..c.input_width()).map(|_| F::random(&mut rng)).collect();
        let out_point: Vec<F> = (0..c.layers[0].out_vars())
            .map(|_| F::random(&mut rng))
            .collect();
        // Pads, with each layer's product pad the product of the two before it.
        let mut pads: Vec<F> = (0..pad_count(&c)).map(|_| F::random(&mut rng)).collect();
        let mut base = 0;
        for l in &c.layers {
            let end = base + 4 * l.in_vars();
            pads[end + 2] = pads[end].mul(pads[end + 1]);
            base = end + 3;
        }
        let (proof, out, truth) = prove(
            &c,
            &input,
            &out_point,
            second(),
            &mut Toy::new(),
            Some(&pads),
        )
        .unwrap();
        let m = verify_masked(&c, &proof, &out_point, out, second(), &mut Toy::new()).unwrap();
        for row in &m.rows {
            assert_eq!(row.evaluate(&pads), Some(F::ZERO), "{widths:?}");
        }
        for t in &m.triples {
            assert_eq!(pads[t.z], pads[t.x].mul(pads[t.y]));
        }
        assert_eq!(m.right_point, truth.right_point);
        assert_eq!(m.at_right.evaluate(&pads), Some(truth.at_right));
        assert_eq!(m.at_left.evaluate(&pads), Some(truth.at_left));
        assert_eq!(evaluate(&input, &m.right_point), truth.at_right);

        // Wrong product pads are refused by the prover.
        let mut bad = pads.clone();
        let z = m.triples[0].z;
        bad[z] = bad[z].add(F::ONE);
        assert_eq!(
            prove(
                &c,
                &input,
                &out_point,
                second(),
                &mut Toy::new(),
                Some(&bad)
            )
            .err(),
            Some(Error::Pads)
        );

        // A tampered masked proof breaks a row.
        let mut tampered = proof.clone();
        tampered.layers[0].wc[1] = tampered.layers[0].wc[1].add(F::ONE);
        let m2 = verify_masked(&c, &tampered, &out_point, out, second(), &mut Toy::new()).unwrap();
        assert!(m2.rows.iter().any(|r| r.evaluate(&pads) != Some(F::ZERO)));
    }
}

#[test]
fn masked_prime() {
    masked::<F61>();
}

#[test]
fn masked_gf2_128() {
    masked::<Element>();
}

fn grand_product<F: TestField>() {
    let mut rng = Rng(9);
    let c = Circuit::<F>::grand_product(4);
    let input: Vec<F> = (0..16).map(|_| F::random(&mut rng)).collect();
    let (proof, out, _) = prove(&c, &input, &[], second(), &mut Toy::new(), None).unwrap();
    assert_eq!(out, input.iter().fold(F::ONE, |a, x| a.mul(*x)));
    let cl = verify(&c, &proof, &[], out, second(), &mut Toy::new()).unwrap();
    assert_eq!(evaluate(&input, &cl.right_point), cl.at_right);
    assert_eq!(evaluate(&input, &cl.left_point), cl.at_left);
}

#[test]
fn grand_product_prime() {
    grand_product::<F61>();
}

#[test]
fn grand_product_gf2_128() {
    grand_product::<Element>();
}

#[test]
fn bad_circuits_are_refused() {
    let c = Circuit {
        layers: vec![Layer {
            in_width: 2,
            out_width: 1,
            terms: vec![Term {
                out: 0,
                left: 2,
                right: 0,
                coef: F61(1),
            }],
        }],
    };
    assert_eq!(c.check(), Err(Error::Circuit));
    let c = Circuit {
        layers: vec![
            Layer::<F61> {
                in_width: 3,
                out_width: 1,
                terms: vec![],
            },
            Layer {
                in_width: 2,
                out_width: 2,
                terms: vec![],
            },
        ],
    };
    assert_eq!(c.check(), Err(Error::Circuit));
    let _ = <F61 as FieldElement>::inverse(F61(3));
}
