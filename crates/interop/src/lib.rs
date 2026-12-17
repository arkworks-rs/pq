#![no_std]
#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]

/// An element of a commutative ring: the arithmetic the `ark-*` crates run on.
///
/// Implement it for your own type. No crate ships a ring or a field you must
/// use.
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
/// Asked for only where an algorithm divides, such as building an evaluation
/// domain.
pub trait FieldElement: RingElement {
    /// `1 / self`, or `None` for `ZERO`.
    fn inverse(self) -> Option<Self>;
}
