//! The point of a zero-check's eq factor, some coordinates fixed in
//! advance.

use alloc::vec::Vec;

use ark_interop::FieldElement;

use crate::Error;

/// The point `r` of `eq(r, x) = ∏_v ((1 − r_v)(1 − x_v) + r_v x_v)`, with
/// each coordinate marked fixed or not. Coordinate `v` belongs to variable
/// `v` (bit `v` of a table index).
///
/// A fixed coordinate is public before the transcript starts (a constant of
/// the statement). A strategy may compute in its constructor whatever
/// depends on fixed coordinates only; [`ZeroCheck`](crate::ZeroCheck)
/// inverts `1 − r_v` for them there and for the others in the round. The
/// results do not depend on the marking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EqPoint<F> {
    coords: Vec<F>,
    fixed: Vec<bool>,
}

impl<F: FieldElement> EqPoint<F> {
    /// A point with the given coordinates and markings.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] if `coords` and `fixed` differ in length.
    pub fn new(coords: Vec<F>, fixed: Vec<bool>) -> Result<Self, Error> {
        if coords.len() != fixed.len() {
            return Err(Error::Length);
        }
        Ok(Self { coords, fixed })
    }

    /// A point with no coordinate fixed.
    pub fn free(coords: Vec<F>) -> Self {
        let fixed = alloc::vec![false; coords.len()];
        Self { coords, fixed }
    }

    /// The number of variables.
    pub fn num_vars(&self) -> usize {
        self.coords.len()
    }

    /// The coordinates.
    pub fn coords(&self) -> &[F] {
        &self.coords
    }

    /// Which coordinates are fixed.
    pub fn fixed(&self) -> &[bool] {
        &self.fixed
    }

    /// `eq(r_{lo .. lo + count}, x)`, bit `j` of `x` the value of variable
    /// `lo + j`; coordinates past the end count as absent (factor one).
    pub fn eq_index(&self, lo: usize, count: usize, x: usize) -> F {
        let mut p = F::ONE;
        let mut j = 0;
        while j < count && lo + j < self.coords.len() && j < usize::BITS as usize {
            let r = self.coords[lo + j];
            p = p.mul(if (x >> j) & 1 == 1 { r } else { F::ONE.sub(r) });
            j += 1;
        }
        p
    }

    /// Fills `out` (length `2^count`) with `eq(r_{lo .. lo + count}, x)`
    /// for every `x`, bit `j` of `x` the value of variable `lo + j`.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] unless `out.len() == 2^count` and
    /// `lo + count ≤ num_vars()`.
    pub fn fill(&self, lo: usize, count: usize, out: &mut [F]) -> Result<(), Error> {
        let size = u32::try_from(count)
            .ok()
            .and_then(|c| 1usize.checked_shl(c))
            .ok_or(Error::Length)?;
        if out.len() != size || lo.saturating_add(count) > self.coords.len() {
            return Err(Error::Length);
        }
        out[0] = F::ONE;
        let mut s = 1;
        let mut j = 0;
        while j < count {
            let r = self.coords[lo + j];
            let one_minus = F::ONE.sub(r);
            let mut x = 0;
            while x < s {
                out[s + x] = out[x].mul(r);
                out[x] = out[x].mul(one_minus);
                x += 1;
            }
            s *= 2;
            j += 1;
        }
        Ok(())
    }
}
