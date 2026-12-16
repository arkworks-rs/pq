#![no_std]
#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]

extern crate alloc;

#[cfg(feature = "hardware")]
pub mod gf2_128;
mod subspace;
mod two_adic;

pub use subspace::Subspace;
pub use two_adic::TwoAdic;

/// The arithmetic a transform runs on: what this crate needs from an element
/// of a commutative ring.
///
/// Implement it for your own type. The crate ships no ring and no field.
///
/// `add` and `mul` must be associative and commutative with identities
/// [`ZERO`](RingElement::ZERO) and [`ONE`](RingElement::ONE), `mul` must
/// distribute over `add`, and `sub` must undo `add`.
pub trait RingElement: Copy + Eq + Send + Sync {
    /// The additive identity.
    const ZERO: Self;
    /// The multiplicative identity.
    const ONE: Self;

    /// `self + rhs`.
    #[must_use]
    fn add(self, rhs: Self) -> Self;

    /// `self - rhs`.
    #[must_use]
    fn sub(self, rhs: Self) -> Self;

    /// `self * rhs`.
    #[must_use]
    fn mul(self, rhs: Self) -> Self;
}

/// A [`RingElement`] of a field: every element except `ZERO` has an inverse.
///
/// Only building a domain asks for this. The transforms do not divide.
pub trait FieldElement: RingElement {
    /// `1 / self`, or `None` for `ZERO`.
    fn inverse(self) -> Option<Self>;
}

/// A set of `2^log_size` distinct points, a polynomial basis for it, and the
/// transform between coefficients in that basis and values at the points.
///
/// The basis is `b_0, b_1, …`, with `b_j` of degree exactly `j`, so the first
/// `k` of them span the polynomials of degree below `k` whatever the domain.
/// For [`TwoAdic`] they are the monomials. For [`Subspace`] they are the
/// basis of Lin, Chung and Han, in which the additive transform is a
/// butterfly network.
///
/// # Layout
///
/// A buffer holds `rows` independent vectors at once, entry-major: entry `j`
/// of row `r` is at `j * rows + r`. The `rows` values of one point are
/// contiguous.
///
/// # Law
///
/// After [`forward_rows`](Domain::forward_rows), entry `i` of every row is
/// `∑_j c_j · b_j(point(i))` for the row's previous entries `c`, and
/// [`basis_row`](Domain::basis_row) writes `b_j(point(i))`.
/// [`inverse_rows`](Domain::inverse_rows) undoes `forward_rows`.
pub trait Domain {
    /// The field element the domain is made of.
    type Elt: RingElement;

    /// The base-2 logarithm of the number of points.
    fn log_size(&self) -> u32;

    /// The number of points.
    fn size(&self) -> usize {
        1usize << self.log_size()
    }

    /// The point with this index, or `None` if `index >= size()`.
    fn point(&self, index: usize) -> Option<Self::Elt>;

    /// Writes `b_j(point(index))` to `out[j]` for every `j < out.len()`.
    ///
    /// # Errors
    ///
    /// [`Error::Index`] if `index >= size()`, [`Error::Length`] if
    /// `out.len() > size()`.
    fn basis_row(&self, index: usize, out: &mut [Self::Elt]) -> Result<(), Error>;

    /// Replaces the coefficients of each of the `rows` rows by its values at
    /// the points, in place.
    ///
    /// # Errors
    ///
    /// [`Error::Rows`] if `rows` is zero, [`Error::Length`] unless
    /// `data.len() == size() * rows`.
    fn forward_rows(&self, rows: usize, data: &mut [Self::Elt]) -> Result<(), Error>;

    /// Replaces the values of each of the `rows` rows by its coefficients,
    /// in place.
    ///
    /// # Errors
    ///
    /// As for [`forward_rows`](Domain::forward_rows).
    fn inverse_rows(&self, rows: usize, data: &mut [Self::Elt]) -> Result<(), Error>;
}

/// Why a domain could not be built or a call was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// A buffer does not have the length the call requires.
    Length,
    /// A point index is not below the size of the domain.
    Index,
    /// The number of rows is zero.
    Rows,
    /// The domain would have more points than `usize` can index.
    TooLarge,
    /// The root given to [`TwoAdic`] does not have order exactly
    /// `2^log_size`.
    Root,
    /// The coset shift given to [`TwoAdic`] is zero.
    Shift,
    /// The field has characteristic 2 where a [`TwoAdic`] domain of more than
    /// one point was asked for, or another characteristic where a
    /// [`Subspace`] was.
    Characteristic,
    /// The vectors given to [`Subspace`] are linearly dependent over the
    /// two-element field.
    Basis,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Length => "a buffer has the wrong length",
            Self::Index => "a point index is out of range",
            Self::Rows => "the number of rows is zero",
            Self::TooLarge => "the domain is too large to index",
            Self::Root => "the root does not have order 2^log_size",
            Self::Shift => "the coset shift is zero",
            Self::Characteristic => "the field has the wrong characteristic for this domain",
            Self::Basis => "the subspace basis is linearly dependent",
        })
    }
}

impl core::error::Error for Error {}

/// `rows > 0` and `len == size * rows`.
pub(crate) fn check_shape(size: usize, rows: usize, len: usize) -> Result<(), Error> {
    if rows == 0 {
        return Err(Error::Rows);
    }
    if size.checked_mul(rows) != Some(len) {
        return Err(Error::Length);
    }
    Ok(())
}
