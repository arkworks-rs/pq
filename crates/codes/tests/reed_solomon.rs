//! Reed–Solomon over both kinds of domain, against the generator matrix.
#![allow(clippy::unwrap_used)]

mod common;

use ark_codes::{
    encoding_agrees_with_generator, Code, Decoder, Distance, Encoder, Error, LinearCode,
    ReedSolomon,
};
use ark_interop::{FieldElement, RingElement};
use ark_transforms::{Domain, Subspace, TwoAdic};
use common::{dot, row, Fp, Rng, B128};

fn check_code<D>(domain: D, mut sample: impl FnMut() -> D::Elt)
where
    D: Domain + Clone,
    D::Elt: core::fmt::Debug,
{
    let length = domain.size();
    for dimension in 1..=length {
        let code = ReedSolomon::new(domain.clone(), dimension).unwrap();
        assert_eq!((code.dimension(), code.length()), (dimension, length));
        assert_eq!(code.min_distance(), length - dimension + 1);
        assert_eq!(code.unique_decoding_radius(), (length - dimension) / 2);

        // Encoding is the generator matrix applied to the message, for one
        // row and for several at once.
        for rows in [1usize, 4] {
            let messages: Vec<D::Elt> = (0..dimension * rows).map(|_| sample()).collect();
            assert_eq!(
                encoding_agrees_with_generator(&code, rows, &messages, dot),
                Ok(true)
            );

            // What was in the buffer past the messages does not matter.
            let mut words = messages.clone();
            words.resize_with(length * rows, &mut sample);
            code.encode_rows_in_place(rows, &mut words).unwrap();
            for r in 0..rows {
                let alone = code.encode(&row(&messages, rows, r)).unwrap();
                assert_eq!(alone, row(&words, rows, r));
            }
        }

        // A codeword decodes to its message; a nonzero codeword has at least
        // `min_distance` nonzero symbols; one wrong symbol is not a codeword.
        let message: Vec<D::Elt> = (0..dimension).map(|_| sample()).collect();
        let word = code.encode(&message).unwrap();
        assert_eq!(code.decode(&word), Ok(Some(message.clone())));
        if message.iter().any(|x| *x != D::Elt::ZERO) {
            let weight = word.iter().filter(|x| **x != D::Elt::ZERO).count();
            assert!(weight >= code.min_distance());
        }
        if dimension < length {
            let mut wrong = word.clone();
            wrong[length / 2] = wrong[length / 2].add(D::Elt::ONE);
            assert_eq!(code.decode(&wrong), Ok(None));
        }

        // The unit messages meet the distance bound too: their codewords are
        // the columns of the generator matrix.
        for j in [0, dimension - 1] {
            let mut unit = vec![D::Elt::ZERO; dimension];
            unit[j] = D::Elt::ONE;
            let column = code.encode(&unit).unwrap();
            let weight = column.iter().filter(|x| **x != D::Elt::ZERO).count();
            assert!(weight >= code.min_distance());
        }
    }
}

#[test]
fn over_a_root_of_unity_coset() {
    let mut rng = Rng(3);
    for log_size in 0..=5u32 {
        for shift in [Fp::ONE, Fp(5)] {
            let domain = TwoAdic::coset(Fp::root(log_size), log_size, shift).unwrap();
            check_code(domain, || rng.fp());
        }
    }
}

#[test]
fn over_a_binary_subspace() {
    let mut rng = Rng(4);
    for dimension in 0..=5usize {
        let basis: Vec<B128> = (0..dimension).map(|_| rng.b128()).collect();
        for offset in [B128::ZERO, rng.b128()] {
            let domain = Subspace::affine(&basis, offset).unwrap();
            check_code(domain, || rng.b128());
        }
    }
}

#[test]
fn the_codewords_do_not_depend_on_the_basis_of_the_message() {
    // Over a binary subspace the message is in the subspace's own basis.
    // The code is still the evaluations of the polynomials of low degree:
    // interpolating a codeword in monomials gives degree below the dimension.
    let mut rng = Rng(5);
    let basis: Vec<B128> = (0..4).map(|_| rng.b128()).collect();
    let domain = Subspace::new(&basis).unwrap();
    let points: Vec<B128> = (0..16).map(|i| domain.point(i).unwrap()).collect();
    let code = ReedSolomon::new(domain, 5).unwrap();
    let message: Vec<B128> = (0..5).map(|_| rng.b128()).collect();
    let word = code.encode(&message).unwrap();

    // Newton's divided differences: entry `j` ends as the coefficient of
    // `(x - p_0)…(x - p_{j-1})`, which is zero from the degree up.
    let mut table = word;
    for level in 1..16 {
        for i in (level..16).rev() {
            let span = points[i].sub(points[i - level]).inverse().unwrap();
            table[i] = table[i].sub(table[i - 1]).mul(span);
        }
    }
    assert!(table[5..].iter().all(|x| *x == B128::ZERO));
    assert_ne!(table[4], B128::ZERO);
}

#[test]
fn every_refusal_is_an_error() {
    let domain = TwoAdic::new(Fp::root(3), 3).unwrap();
    assert_eq!(ReedSolomon::new(domain.clone(), 0), Err(Error::Dimension));
    assert_eq!(ReedSolomon::new(domain.clone(), 9), Err(Error::Dimension));

    let code = ReedSolomon::new(domain, 3).unwrap();
    let mut buf = [Fp::ZERO; 16];
    assert_eq!(code.encode_rows_in_place(0, &mut buf), Err(Error::Rows));
    assert_eq!(code.encode_rows_in_place(3, &mut buf), Err(Error::Length));
    assert_eq!(code.encode_rows_in_place(2, &mut buf), Ok(()));
    assert_eq!(code.encode(&buf[..4]), Err(Error::Length));
    assert_eq!(code.decode(&buf[..7]), Err(Error::Length));
    assert_eq!(code.generator_row(8, &mut buf[..3]), Err(Error::Position));
    assert_eq!(code.generator_row(0, &mut buf[..4]), Err(Error::Length));
    assert_eq!(
        encoding_agrees_with_generator(&code, 2, &buf[..5], dot),
        Err(Error::Length)
    );
    assert_eq!(
        encoding_agrees_with_generator(&code, 0, &buf[..3], dot),
        Err(Error::Rows)
    );
}
