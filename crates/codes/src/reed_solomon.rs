//! Reed–Solomon codes over any evaluation domain.

use alloc::vec::Vec;

use ark_transforms::{Domain, RingElement};

use crate::{Code, Decoder, Distance, Encoder, Error, LinearCode};

/// The Reed–Solomon code of the polynomials of degree below `dimension`,
/// evaluated at the points of `domain`.
///
/// A message is the coefficients of a polynomial in the domain's basis:
/// monomials for [`TwoAdic`](ark_transforms::TwoAdic), the basis documented
/// on [`Subspace`](ark_transforms::Subspace) for a binary subspace. Basis
/// polynomial `j` has degree `j` in both, so the set of codewords is the
/// same Reed–Solomon code whichever basis the message is written in.
///
/// Codeword position `i` is the value at `domain.point(i)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReedSolomon<D> {
    domain: D,
    dimension: usize,
}

impl<D: Domain> ReedSolomon<D> {
    /// The code of dimension `dimension` and length `domain.size()`.
    ///
    /// # Errors
    ///
    /// [`Error::Dimension`] if `dimension` is zero or exceeds the size of
    /// the domain.
    pub fn new(domain: D, dimension: usize) -> Result<Self, Error> {
        if dimension == 0 || dimension > domain.size() {
            return Err(Error::Dimension);
        }
        Ok(Self { domain, dimension })
    }

    /// The domain the code evaluates over.
    pub fn domain(&self) -> &D {
        &self.domain
    }

    /// The codeword of one message.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] unless `message.len() == dimension()`.
    pub fn encode(&self, message: &[D::Elt]) -> Result<Vec<D::Elt>, Error> {
        if message.len() != self.dimension {
            return Err(Error::Length);
        }
        let mut word = Vec::with_capacity(self.domain.size());
        word.extend_from_slice(message);
        word.resize(self.domain.size(), D::Elt::ZERO);
        self.domain
            .forward_rows(1, &mut word)
            .map_err(shape_error)?;
        Ok(word)
    }
}

impl<D: Domain> Code for ReedSolomon<D> {
    type Symbol = D::Elt;

    fn dimension(&self) -> usize {
        self.dimension
    }

    fn length(&self) -> usize {
        self.domain.size()
    }
}

impl<D: Domain> Encoder for ReedSolomon<D> {
    fn encode_rows_in_place(&self, rows: usize, buf: &mut [D::Elt]) -> Result<(), Error> {
        if rows == 0 {
            return Err(Error::Rows);
        }
        if self.domain.size().checked_mul(rows) != Some(buf.len()) {
            return Err(Error::Length);
        }
        // Coefficients of degree `dimension` and above are zero.
        for x in &mut buf[self.dimension * rows..] {
            *x = D::Elt::ZERO;
        }
        self.domain.forward_rows(rows, buf).map_err(shape_error)
    }
}

impl<D: Domain> LinearCode for ReedSolomon<D> {
    fn generator_row(&self, position: usize, out: &mut [D::Elt]) -> Result<(), Error> {
        if position >= self.domain.size() {
            return Err(Error::Position);
        }
        if out.len() != self.dimension {
            return Err(Error::Length);
        }
        self.domain.basis_row(position, out).map_err(shape_error)
    }
}

impl<D: Domain> Distance for ReedSolomon<D> {
    /// `length - dimension + 1`, which a Reed–Solomon code attains.
    fn min_distance(&self) -> usize {
        self.domain.size() - self.dimension + 1
    }
}

/// Decoding of words that are codewords already: interpolate, and accept if
/// the degree is below the dimension.
impl<D: Domain> Decoder for ReedSolomon<D> {
    fn radius(&self) -> usize {
        0
    }

    fn decode(&self, word: &[D::Elt]) -> Result<Option<Vec<D::Elt>>, Error> {
        if word.len() != self.domain.size() {
            return Err(Error::Length);
        }
        let mut coefficients = word.to_vec();
        self.domain
            .inverse_rows(1, &mut coefficients)
            .map_err(shape_error)?;
        if coefficients[self.dimension..]
            .iter()
            .any(|x| *x != D::Elt::ZERO)
        {
            return Ok(None);
        }
        coefficients.truncate(self.dimension);
        Ok(Some(coefficients))
    }
}

/// The domain's refusal of a shape, in this crate's terms. The shapes are
/// checked before the domain is called, so this is not reached through the
/// public functions of this module.
fn shape_error(error: ark_transforms::Error) -> Error {
    match error {
        ark_transforms::Error::Rows => Error::Rows,
        ark_transforms::Error::Index => Error::Position,
        _ => Error::Length,
    }
}
