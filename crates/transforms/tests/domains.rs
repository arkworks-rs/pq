//! Each domain against its definition.
#![allow(clippy::unwrap_used)]

mod common;

use ark_interop::{FieldElement, RingElement};
use ark_transforms::{Domain, Error, Subspace, TwoAdic};
use common::{dot, row, Fp, Rng, B128};

/// `forward_rows` gives `∑_j c_j · b_j(point(i))`, `inverse_rows` undoes it,
/// and several rows are transformed as each would be alone.
fn check_domain<D: Domain>(domain: &D, mut sample: impl FnMut() -> D::Elt)
where
    D::Elt: core::fmt::Debug,
{
    let size = domain.size();
    for rows in [1usize, 3] {
        let coefficients: Vec<D::Elt> = (0..size * rows).map(|_| sample()).collect();
        let mut data = coefficients.clone();
        domain.forward_rows(rows, &mut data).unwrap();

        let mut basis = vec![D::Elt::ZERO; size];
        for i in 0..size {
            domain.basis_row(i, &mut basis).unwrap();
            for r in 0..rows {
                let expected = dot(&row(&coefficients, rows, r), &basis);
                assert_eq!(data[i * rows + r], expected, "point {i}, row {r}");
            }
        }

        for r in 0..rows {
            let mut alone = row(&coefficients, rows, r);
            domain.forward_rows(1, &mut alone).unwrap();
            assert_eq!(alone, row(&data, rows, r));
        }

        domain.inverse_rows(rows, &mut data).unwrap();
        assert_eq!(data, coefficients);
    }

    assert_eq!(domain.point(size), None);
    let mut one = [D::Elt::ZERO];
    assert_eq!(domain.basis_row(size, &mut one), Err(Error::Index));
    let mut long = vec![D::Elt::ZERO; size + 1];
    assert_eq!(domain.basis_row(0, &mut long), Err(Error::Length));
    assert_eq!(domain.forward_rows(0, &mut []), Err(Error::Rows));
    assert_eq!(domain.forward_rows(1, &mut long), Err(Error::Length));
    assert_eq!(domain.inverse_rows(3, &mut long), Err(Error::Length));
}

#[test]
fn two_adic_transform_is_evaluation_at_the_coset() {
    let mut rng = Rng(1);
    for log_size in 0..=7u32 {
        for shift in [Fp::ONE, Fp(7)] {
            let domain = TwoAdic::coset(Fp::root(log_size), log_size, shift).unwrap();
            assert_eq!(domain.size(), 1 << log_size);
            check_domain(&domain, || rng.fp());

            // The points are shift · ω^i, and the basis is the monomials.
            let root = Fp::root(log_size);
            let mut basis = vec![Fp::ZERO; domain.size()];
            for i in 0..domain.size() {
                let x = shift.mul(root.pow(i as u64));
                assert_eq!(domain.point(i), Some(x));
                domain.basis_row(i, &mut basis).unwrap();
                for (j, value) in basis.iter().enumerate() {
                    assert_eq!(*value, x.pow(j as u64));
                }
            }
        }
    }
}

#[test]
fn two_adic_rejects_a_bad_root_or_shift() {
    // Order 8, not 16.
    assert_eq!(TwoAdic::new(Fp::root(3), 4), Err(Error::Root));
    // Order 16, not 8.
    assert_eq!(TwoAdic::new(Fp::root(4), 3), Err(Error::Root));
    assert_eq!(TwoAdic::new(Fp::ZERO, 3), Err(Error::Root));
    assert_eq!(TwoAdic::new(Fp(2), 0), Err(Error::Root));
    assert_eq!(TwoAdic::coset(Fp::root(3), 3, Fp::ZERO), Err(Error::Shift));
    assert_eq!(TwoAdic::new(Fp::ONE, usize::BITS), Err(Error::TooLarge));
    // The one-point domain exists in characteristic 2.
    assert!(TwoAdic::new(B128::ONE, 0).is_ok());
}

/// The unscaled polynomial vanishing on the span of `basis`, at `x`.
fn vanishing(basis: &[B128], x: B128) -> B128 {
    let mut out = B128::ONE;
    for combination in 0..1usize << basis.len() {
        let mut point = B128::ZERO;
        for (s, vector) in basis.iter().enumerate() {
            if (combination >> s) & 1 == 1 {
                point = point.add(*vector);
            }
        }
        out = out.mul(x.add(point));
    }
    out
}

/// Basis polynomial `j` of the subspace at `x`, from the definition.
fn basis_polynomial(basis: &[B128], j: usize, x: B128) -> B128 {
    let mut out = B128::ONE;
    for i in 0..basis.len() {
        if (j >> i) & 1 == 1 {
            let scale = vanishing(&basis[..i], basis[i]).inverse().unwrap();
            out = out.mul(vanishing(&basis[..i], x).mul(scale));
        }
    }
    out
}

#[test]
fn subspace_transform_is_evaluation_in_the_documented_basis() {
    let mut rng = Rng(2);
    for dimension in 0..=5usize {
        // Random vectors of a 128-bit field are independent except with
        // negligible probability; the constructor would reject them otherwise.
        let basis: Vec<B128> = (0..dimension).map(|_| rng.b128()).collect();
        for offset in [B128::ZERO, rng.b128()] {
            let domain = Subspace::affine(&basis, offset).unwrap();
            assert_eq!(domain.size(), 1 << dimension);
            check_domain(&domain, || rng.b128());

            let mut row = vec![B128::ZERO; domain.size()];
            for i in 0..domain.size() {
                let mut x = offset;
                for (s, vector) in basis.iter().enumerate() {
                    if (i >> s) & 1 == 1 {
                        x = x.add(*vector);
                    }
                }
                assert_eq!(domain.point(i), Some(x));
                domain.basis_row(i, &mut row).unwrap();
                for (j, value) in row.iter().enumerate() {
                    assert_eq!(*value, basis_polynomial(&basis, j, x), "b_{j} at point {i}");
                }
            }
        }
    }
}

#[test]
fn subspace_points_are_distinct() {
    let basis = [B128(1), B128(2), B128(4), B128(8), B128(16)];
    let domain = Subspace::new(&basis).unwrap();
    let mut points: Vec<u128> = (0..domain.size())
        .map(|i| domain.point(i).unwrap().0)
        .collect();
    points.sort_unstable();
    points.dedup();
    assert_eq!(points.len(), 32);
}

#[test]
fn subspace_rejects_a_dependent_basis_or_an_odd_field() {
    assert_eq!(
        Subspace::new(&[B128(3), B128(5), B128(6)]),
        Err(Error::Basis)
    );
    assert_eq!(Subspace::new(&[B128(0)]), Err(Error::Basis));
    assert_eq!(Subspace::new(&[B128(9), B128(9)]), Err(Error::Basis));
    assert_eq!(Subspace::new(&[Fp(1), Fp(2)]), Err(Error::Characteristic));
    let many = vec![B128::ONE; usize::BITS as usize];
    assert_eq!(Subspace::new(&many), Err(Error::TooLarge));
}

#[test]
fn subspace_twiddles_drive_the_same_transform() {
    // A caller that runs the butterflies itself, with `twiddle`, gets what
    // `forward_rows` gives.
    let mut rng = Rng(6);
    for dimension in 0..=7usize {
        let basis: Vec<B128> = (0..dimension).map(|_| rng.b128()).collect();
        let domain = Subspace::affine(&basis, rng.b128()).unwrap();
        let coefficients: Vec<B128> = (0..1usize << dimension).map(|_| rng.b128()).collect();

        let mut by_hand = coefficients.clone();
        for layer in (0..dimension).rev() {
            let half = 1usize << layer;
            for (block, values) in by_hand.chunks_exact_mut(2 * half).enumerate() {
                let t = domain.twiddle(layer, block).unwrap();
                for j in 0..half {
                    values[j] = values[j].add(t.mul(values[j + half]));
                    values[j + half] = values[j].add(values[j + half]);
                }
            }
            assert_eq!(domain.twiddle(layer, 1 << (dimension - layer - 1)), None);
        }
        assert_eq!(domain.twiddle(dimension, 0), None);

        let mut expected = coefficients;
        domain.forward_rows(1, &mut expected).unwrap();
        assert_eq!(by_hand, expected);
    }
}
