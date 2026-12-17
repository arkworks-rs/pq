//! `Gf2_128Subspace` against the portable `Subspace` over the test field, which
//! has its own multiplication.
#![cfg(feature = "hardware")]
#![allow(clippy::unwrap_used)]

mod common;

use ark_transforms::gf2_128::{Element, Gf2_128Subspace};
use ark_transforms::{Domain, Error, Subspace};
use common::{Rng, B128};

/// The same domain twice: on the kernels where the CPU has them, and as
/// portable code over the test field.
fn domains(dimension: usize, random: bool, rng: &mut Rng) -> (Gf2_128Subspace, Subspace<B128>) {
    loop {
        let basis: Vec<u128> = (0..dimension)
            .map(|i| if random { rng.b128().0 } else { 1 << i })
            .collect();
        let offset = if random { rng.b128().0 } else { 0 };
        let elements: Vec<Element> = basis.iter().map(|x| Element(*x)).collect();
        let reference: Vec<B128> = basis.iter().map(|x| B128(*x)).collect();
        // Random elements are independent except with negligible probability;
        // both constructors reject the same bases.
        match (
            Gf2_128Subspace::affine(&elements, Element(offset)),
            Subspace::affine(&reference, B128(offset)),
        ) {
            (Ok(fast), Ok(portable)) => {
                // CI sets the variable where the runner has the instructions,
                // so that the kernels cannot go untested there.
                assert!(
                    fast.is_accelerated() || option_env!("ARK_REQUIRE_GF2_128_KERNEL").is_none(),
                    "no GF(2^128) kernel was detected"
                );
                return (fast, portable);
            }
            (fast, portable) => assert_eq!(fast.err(), portable.err()),
        }
    }
}

fn words(elements: &[Element]) -> Vec<u128> {
    elements.iter().map(|x| x.0).collect()
}

fn reference_words(elements: &[B128]) -> Vec<u128> {
    elements.iter().map(|x| x.0).collect()
}

#[test]
fn transforms_equal_the_portable_ones() {
    let mut rng = Rng(11);
    for dimension in 0..=10 {
        for random in [false, true] {
            let (fast, portable) = domains(dimension, random, &mut rng);
            assert_eq!(fast.log_size(), portable.log_size());
            for rows in [1usize, 3, 4, 5, 16, 17] {
                let input: Vec<u128> = (0..rows << dimension).map(|_| rng.b128().0).collect();

                let mut got: Vec<Element> = input.iter().map(|x| Element(*x)).collect();
                let mut want: Vec<B128> = input.iter().map(|x| B128(*x)).collect();
                fast.forward_rows(rows, &mut got).unwrap();
                portable.forward_rows(rows, &mut want).unwrap();
                assert_eq!(
                    words(&got),
                    reference_words(&want),
                    "forward, 2^{dimension} x {rows}"
                );

                // The inverse undoes it, and equals the portable inverse on
                // an input that is not a transform's output.
                fast.inverse_rows(rows, &mut got).unwrap();
                assert_eq!(words(&got), input, "round trip, 2^{dimension} x {rows}");
                let mut want: Vec<B128> = input.iter().map(|x| B128(*x)).collect();
                fast.inverse_rows(rows, &mut got).unwrap();
                portable.inverse_rows(rows, &mut want).unwrap();
                assert_eq!(
                    words(&got),
                    reference_words(&want),
                    "inverse, 2^{dimension} x {rows}"
                );
            }
        }
    }
}

#[test]
fn points_and_basis_equal_the_portable_ones() {
    let mut rng = Rng(12);
    let (fast, portable) = domains(5, true, &mut rng);
    for index in 0..32 {
        assert_eq!(
            fast.point(index).map(|x| x.0),
            portable.point(index).map(|x| x.0)
        );
        let mut got = [Element(0); 32];
        let mut want = [B128(0); 32];
        fast.basis_row(index, &mut got).unwrap();
        portable.basis_row(index, &mut want).unwrap();
        assert_eq!(words(&got), reference_words(&want));
    }
    assert_eq!(fast.point(32), None);
}

#[test]
fn a_wrong_shape_is_an_error() {
    let mut rng = Rng(13);
    let (fast, _) = domains(4, false, &mut rng);
    let mut data = vec![Element(0); 48];
    assert_eq!(fast.forward_rows(0, &mut data), Err(Error::Rows));
    assert_eq!(fast.inverse_rows(0, &mut data), Err(Error::Rows));
    assert_eq!(fast.forward_rows(2, &mut data), Err(Error::Length));
    assert_eq!(fast.inverse_rows(2, &mut data), Err(Error::Length));
    assert_eq!(fast.forward_rows(3, &mut data), Ok(()));
}
