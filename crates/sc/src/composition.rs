//! Compositions shipped with the crate.

use ark_interop::RingElement;

use crate::{Composition, Error};

/// The largest arity (and degree) a [`Product`] accepts.
const MAX: usize = 32;

/// `g(f_1, …, f_a) = f_1 · … · f_a`, of degree `a`.
#[derive(Clone, Copy, Debug)]
pub struct Product {
    arity: usize,
}

impl Product {
    /// The product of `arity` tables.
    ///
    /// # Errors
    ///
    /// [`Error::Shape`] unless `1 ≤ arity ≤ 32`.
    pub fn new(arity: usize) -> Result<Self, Error> {
        if arity == 0 || arity > MAX {
            return Err(Error::Shape);
        }
        Ok(Self { arity })
    }
}

impl<F: RingElement> Composition<F> for Product {
    fn arity(&self) -> usize {
        self.arity
    }

    fn degree(&self) -> usize {
        self.arity
    }

    fn accumulate(&self, lo: &[F], hi: &[F], scale: F, acc: &mut [F]) {
        // Multiply out ∏ (lo_i + X (hi_i − lo_i)), lowest coefficient first.
        let mut p = [F::ZERO; MAX + 1];
        p[0] = scale;
        let mut len = 1;
        let mut i = 0;
        while i < self.arity {
            let a = lo[i];
            let b = hi[i].sub(lo[i]);
            p[len] = F::ZERO;
            let mut j = len;
            while j > 0 {
                p[j] = p[j].mul(a).add(p[j - 1].mul(b));
                j -= 1;
            }
            p[0] = p[0].mul(a);
            len += 1;
            i += 1;
        }
        let mut j = 0;
        while j < len {
            acc[j] = acc[j].add(p[j]);
            j += 1;
        }
    }
}
