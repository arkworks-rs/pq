//! A symbolic claim: a constant plus a linear combination of hidden values.

use alloc::vec;
use alloc::vec::Vec;

use ark_interop::RingElement;

use crate::Claim;

/// `constant + ∑ coef · hidden[index]`: a claim about values the verifier
/// does not see (pads, masks, committed cells), as a zero-knowledge
/// verifier builds it. Terms are kept sorted by index and merged.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Affine<F> {
    /// The public part.
    pub constant: F,
    /// `(index, coefficient)`, sorted by index, no zero coefficients.
    pub terms: Vec<(usize, F)>,
}

impl<F: RingElement> Affine<F> {
    /// The hidden value with this index, coefficient one.
    pub fn hidden(index: usize) -> Self {
        Self {
            constant: F::ZERO,
            terms: vec![(index, F::ONE)],
        }
    }

    /// The value once the hidden values are known; `None` if an index is
    /// out of range.
    pub fn evaluate(&self, hidden: &[F]) -> Option<F> {
        let mut s = self.constant;
        let mut i = 0;
        while i < self.terms.len() {
            let (k, c) = self.terms[i];
            s = s.add(c.mul(*hidden.get(k)?));
            i += 1;
        }
        Some(s)
    }
}

impl<F: RingElement> Claim<F> for Affine<F> {
    fn constant(value: F) -> Self {
        Self {
            constant: value,
            terms: Vec::new(),
        }
    }

    fn add_scaled(&mut self, coef: F, other: &Self) {
        if coef == F::ZERO {
            return;
        }
        self.constant = self.constant.add(coef.mul(other.constant));
        let mut merged = Vec::with_capacity(self.terms.len() + other.terms.len());
        let (mut i, mut j) = (0, 0);
        while i < self.terms.len() || j < other.terms.len() {
            let take_self = j >= other.terms.len()
                || (i < self.terms.len() && self.terms[i].0 < other.terms[j].0);
            let take_other = i >= self.terms.len()
                || (j < other.terms.len() && other.terms[j].0 < self.terms[i].0);
            let (k, v) = if take_self {
                i += 1;
                self.terms[i - 1]
            } else if take_other {
                j += 1;
                (other.terms[j - 1].0, coef.mul(other.terms[j - 1].1))
            } else {
                i += 1;
                j += 1;
                (
                    self.terms[i - 1].0,
                    self.terms[i - 1].1.add(coef.mul(other.terms[j - 1].1)),
                )
            };
            if v != F::ZERO {
                merged.push((k, v));
            }
        }
        self.terms = merged;
    }
}
