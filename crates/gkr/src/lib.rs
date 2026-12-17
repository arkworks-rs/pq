#![no_std]
#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]

extern crate alloc;

mod circuit;
mod prover;
mod verifier;

pub use circuit::{Circuit, Layer, Term};
pub use prover::{prove, LayerProof, Proof};
pub use verifier::{pad_count, verify, verify_masked, InputClaims, MaskedOutput, Triple};

/// The multilinear extension of `values` (zeros past its end) at `point`,
/// bit `j` of an index paired with `point[j]`: how a caller checks an
/// input claim against inputs it knows.
pub fn evaluate<F: FieldElement>(values: &[F], point: &[F]) -> F {
    let e = eq_table(point);
    let mut s = F::ZERO;
    let mut i = 0;
    while i < values.len() && i < e.len() {
        s = s.add(e[i].mul(values[i]));
        i += 1;
    }
    s
}

use ark_interop::FieldElement;
use ark_sc::{Error as ScError, Point, Round};

/// Why a proof or a circuit was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// A term points outside its layer, or two adjacent layers disagree on
    /// a width.
    Circuit,
    /// The inputs, a proof, a point or the pads have the wrong length.
    Length,
    /// A layer's final check failed (plain verifier).
    Rejected,
    /// The product pad of a layer is not the product of its two pads.
    Pads,
    /// An error from the sumcheck rounds.
    Sumcheck(ScError),
}

impl From<ScError> for Error {
    fn from(e: ScError) -> Self {
        match e {
            ScError::Rejected => Error::Rejected,
            e => Error::Sumcheck(e),
        }
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Circuit => f.write_str("a term is outside its layer, or widths disagree"),
            Self::Length => f.write_str("inputs, proof, point or pads have the wrong length"),
            Self::Rejected => f.write_str("a layer's final check failed"),
            Self::Pads => f.write_str("a product pad is not the product of its pads"),
            Self::Sumcheck(e) => write!(f, "sumcheck: {e}"),
        }
    }
}

impl core::error::Error for Error {}

/// The rule of every round: the round polynomial has degree 2 and is sent
/// as its values at 0 and at `second`, the value at 1 derived from the
/// claim. `second` must differ from 0 and 1 (a field element such as 2, or a
/// generator of a subfield in characteristic 2).
pub(crate) fn round_rule<F: FieldElement>(second: F) -> Result<Round<F>, Error> {
    let points = [
        Point::Finite(F::ZERO),
        Point::Finite(F::ONE),
        Point::Finite(second),
    ];
    Ok(Round::values(&points, Some(1))?)
}

/// `eq(point, x)` for every `x < 2^point.len()`, bit `j` of `x` paired with
/// `point[j]`.
pub(crate) fn eq_table<F: FieldElement>(point: &[F]) -> alloc::vec::Vec<F> {
    let mut t = alloc::vec::Vec::with_capacity(1usize << point.len());
    t.push(F::ONE);
    let mut j = 0;
    while j < point.len() {
        let w = point[j];
        let s = t.len();
        let mut k = 0;
        while k < s {
            let v = t[k];
            t.push(v.mul(w));
            t[k] = v.mul(F::ONE.sub(w));
            k += 1;
        }
        j += 1;
    }
    t
}

/// `eq(point, x)` for one `x`.
pub(crate) fn eq_at<F: FieldElement>(point: &[F], x: usize) -> F {
    let mut p = F::ONE;
    let mut j = 0;
    while j < point.len() {
        let w = point[j];
        p = p.mul(if (x >> j) & 1 == 1 { w } else { F::ONE.sub(w) });
        j += 1;
    }
    p
}
