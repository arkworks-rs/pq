//! The univariate step rules: one round polynomial per step.

use alloc::vec::Vec;

use ark_interop::FieldElement;

use crate::{Error, Point, StepRule, Transcript};

/// A step whose message is one polynomial `q` of one variable, sent as
/// coefficients or as values at caller-given points, with one entry
/// optionally left out and derived from the claim.
///
/// What the claim says about `q` depends on the constructor:
///
/// | Constructor | Claim | Next claim |
/// |---|---|---|
/// | [`coefficients`](Self::coefficients), [`values`](Self::values) | `q(0) + q(1)` | `q(r)` |
/// | [`coefficients_eq`](Self::coefficients_eq), [`values_eq`](Self::values_eq), [`with_eq`](Self::with_eq) | `(1 − w) q(0) + w q(1)` | `eq(w, r) · q(r)` |
/// | [`domain_sum`](Self::domain_sum) | `∑_{x ∈ D} q(x)` | `q(r)` |
///
/// `with_eq` is Gruen's eq-factored round: the round polynomial is
/// `eq(w, X) · q(X)` with `eq(w, X) = (1 − w)(1 − X) + w X`, and only `q` is
/// sent.
///
/// The challenge is one field element. Nothing here uses the points `2, 3, …`
/// or divides by 2: points are the caller's, and a left-out entry is refused
/// at construction if its weight in the claim is zero (in characteristic 2,
/// the constant coefficient of a Boolean round, and most coefficients of a
/// sum over a subspace).
#[derive(Clone, Debug)]
pub struct Round<F> {
    /// Number of basis entries: the degree of `q` plus one.
    n: usize,
    /// The points of the value form; empty for the coefficient form.
    points: Vec<Point<F>>,
    /// The finite points, in order.
    finite: Vec<F>,
    /// `1 / ∏_{k ≠ i} (x_i − x_k)` over the finite points.
    inv_denoms: Vec<F>,
    /// The summation domain of a domain sum; empty for a Boolean round.
    domain: Vec<F>,
    /// The weight of each entry in the claim.
    claim_w: Vec<F>,
    omit: Option<usize>,
    inv_w_omit: F,
    eq: Option<F>,
}

impl<F: FieldElement> Round<F> {
    /// A Boolean round whose message is the coefficients `c_0, …, c_d` of
    /// `q` (degree `d`), without `c_omit` if `omit` is given.
    ///
    /// # Errors
    ///
    /// [`Error::Shape`] if `omit > degree`; [`Error::Zero`] if the left-out
    /// coefficient has weight zero (`omit = Some(0)` in characteristic 2).
    pub fn coefficients(degree: usize, omit: Option<usize>) -> Result<Self, Error> {
        Self::coefficients_with(degree, omit, None)
    }

    /// [`coefficients`](Self::coefficients) for Gruen's eq-factored round
    /// with coordinate `w`. Leaving out `c_0` is allowed here (its weight is
    /// one), in any characteristic.
    ///
    /// # Errors
    ///
    /// As for [`coefficients`](Self::coefficients), for this claim.
    pub fn coefficients_eq(degree: usize, omit: Option<usize>, w: F) -> Result<Self, Error> {
        Self::coefficients_with(degree, omit, Some(w))
    }

    fn coefficients_with(degree: usize, omit: Option<usize>, eq: Option<F>) -> Result<Self, Error> {
        let n = degree.checked_add(1).ok_or(Error::Shape)?;
        let mut r = Self::empty(n, omit);
        r.eq = eq;
        r.finish()?;
        Ok(r)
    }

    /// A Boolean round whose message is `q` at `points` (degree
    /// `points.len() − 1`), without the value at `points[omit]` if `omit` is
    /// given. [`Point::Infinity`] stands for the leading coefficient.
    ///
    /// # Errors
    ///
    /// [`Error::Shape`] if `points` is empty, has two infinities, or
    /// `omit` is out of range; [`Error::Zero`] if two points are equal or the
    /// left-out value has weight zero.
    pub fn values(points: &[Point<F>], omit: Option<usize>) -> Result<Self, Error> {
        Self::values_with(points, omit, None)
    }

    /// [`values`](Self::values) for Gruen's eq-factored round with
    /// coordinate `w`.
    ///
    /// # Errors
    ///
    /// As for [`values`](Self::values), for this claim.
    pub fn values_eq(points: &[Point<F>], omit: Option<usize>, w: F) -> Result<Self, Error> {
        Self::values_with(points, omit, Some(w))
    }

    fn values_with(points: &[Point<F>], omit: Option<usize>, eq: Option<F>) -> Result<Self, Error> {
        let n = points.len();
        if n == 0 {
            return Err(Error::Shape);
        }
        let mut r = Self::empty(n, omit);
        r.eq = eq;
        let mut infinities = 0usize;
        let mut i = 0;
        while i < n {
            let p = points[i];
            match p {
                Point::Finite(x) => r.finite.push(x),
                Point::Infinity => infinities += 1,
            }
            r.points.push(p);
            i += 1;
        }
        if infinities > 1 || (infinities == 1 && n == 1) {
            return Err(Error::Shape);
        }
        let m = r.finite.len();
        // No early return inside the loop: the extraction (Aeneas) does not
        // support one.
        let mut distinct = true;
        let mut a = 0;
        while a < m && distinct {
            let mut d = F::ONE;
            let mut b = 0;
            while b < m {
                if b != a {
                    d = d.mul(r.finite[a].sub(r.finite[b]));
                }
                b += 1;
            }
            match d.inverse() {
                Some(inv) => r.inv_denoms.push(inv),
                None => distinct = false,
            }
            a += 1;
        }
        if !distinct {
            return Err(Error::Zero);
        }
        r.finish()?;
        Ok(r)
    }

    /// A univariate-skip step: the message is the coefficients of `q`
    /// (degree `degree`), without `c_omit` if `omit` is given, and the claim
    /// is `∑_{x ∈ domain} q(x)`. `domain` is any list of field elements.
    ///
    /// Leave nothing out unless you know the weight `∑_x x^omit` is nonzero:
    /// over a subspace of a binary field it is zero for almost every
    /// exponent.
    ///
    /// # Errors
    ///
    /// [`Error::Shape`] if `domain` is empty or `omit > degree`;
    /// [`Error::Zero`] if the left-out coefficient has weight zero.
    pub fn domain_sum(domain: &[F], degree: usize, omit: Option<usize>) -> Result<Self, Error> {
        if domain.is_empty() {
            return Err(Error::Shape);
        }
        let n = degree.checked_add(1).ok_or(Error::Shape)?;
        let mut r = Self::empty(n, omit);
        r.domain.extend_from_slice(domain);
        r.finish()?;
        Ok(r)
    }

    /// The same round with the polynomial sent factored as
    /// `eq(w, X) · q(X)` (Gruen). To leave out an entry whose weight is zero
    /// in the plain round (`c_0` in characteristic 2), build the rule with
    /// [`coefficients_eq`](Self::coefficients_eq) or
    /// [`values_eq`](Self::values_eq) instead.
    ///
    /// # Errors
    ///
    /// [`Error::Shape`] for a domain sum; [`Error::Zero`] if the left-out
    /// entry has weight zero for this `w`.
    pub fn with_eq(mut self, w: F) -> Result<Self, Error> {
        self.set_eq(w)?;
        Ok(self)
    }

    /// Changes the eq coordinate in place (used by strategies between
    /// rounds).
    ///
    /// # Errors
    ///
    /// As for [`with_eq`](Self::with_eq).
    pub fn set_eq(&mut self, w: F) -> Result<(), Error> {
        if !self.domain.is_empty() {
            return Err(Error::Shape);
        }
        self.eq = Some(w);
        self.finish()
    }

    /// The degree of `q`.
    pub fn degree(&self) -> usize {
        self.n - 1
    }

    /// Whether this is a plain Boolean round (not eq-factored, not a
    /// domain sum).
    pub fn is_boolean(&self) -> bool {
        self.domain.is_empty() && self.eq.is_none()
    }

    /// The left-out entry, if any.
    pub fn omitted(&self) -> Option<usize> {
        self.omit
    }

    /// Writes the message for `q` given by its coefficients
    /// `coeffs[0..=degree]` (lowest first).
    ///
    /// # Errors
    ///
    /// [`Error::Length`] unless `coeffs.len() == degree() + 1` and
    /// `out.len() == message_len()`.
    pub fn encode_coefficients(&self, coeffs: &[F], out: &mut [F]) -> Result<(), Error> {
        if coeffs.len() != self.n || out.len() != self.message_len() {
            return Err(Error::Length);
        }
        let mut pos = 0;
        let mut i = 0;
        while i < self.n {
            if self.omit != Some(i) {
                out[pos] = if self.points.is_empty() {
                    coeffs[i]
                } else {
                    match self.points[i] {
                        Point::Finite(x) => horner(coeffs, x),
                        Point::Infinity => coeffs[self.n - 1],
                    }
                };
                pos += 1;
            }
            i += 1;
        }
        Ok(())
    }

    fn empty(n: usize, omit: Option<usize>) -> Self {
        Self {
            n,
            points: Vec::new(),
            finite: Vec::new(),
            inv_denoms: Vec::new(),
            domain: Vec::new(),
            claim_w: Vec::new(),
            omit,
            inv_w_omit: F::ONE,
            eq: None,
        }
    }

    /// Computes the claim weights and the inverse of the left-out one.
    fn finish(&mut self) -> Result<(), Error> {
        if let Some(o) = self.omit {
            if o >= self.n {
                return Err(Error::Shape);
            }
        }
        self.claim_w.clear();
        let mut i = 0;
        while i < self.n {
            let w = if !self.domain.is_empty() {
                let mut s = F::ZERO;
                let mut k = 0;
                while k < self.domain.len() {
                    s = s.add(self.basis_at(i, self.domain[k]));
                    k += 1;
                }
                s
            } else {
                let e0 = self.basis_at(i, F::ZERO);
                let e1 = self.basis_at(i, F::ONE);
                match self.eq {
                    None => e0.add(e1),
                    Some(w) => F::ONE.sub(w).mul(e0).add(w.mul(e1)),
                }
            };
            self.claim_w.push(w);
            i += 1;
        }
        self.inv_w_omit = match self.omit {
            Some(o) => self.claim_w[o].inverse().ok_or(Error::Zero)?,
            None => F::ONE,
        };
        Ok(())
    }

    /// The `i`-th basis polynomial at `r`: `r^i` in coefficient form; the
    /// Lagrange polynomial of point `i` (or `∏ (r − x_k)` for infinity) in
    /// value form.
    fn basis_at(&self, i: usize, r: F) -> F {
        if self.points.is_empty() {
            let mut p = F::ONE;
            let mut k = 0;
            while k < i {
                p = p.mul(r);
                k += 1;
            }
            return p;
        }
        let fi = match self.points[i] {
            Point::Infinity => None,
            Point::Finite(_) => {
                let mut c = 0;
                let mut k = 0;
                while k < i {
                    if matches!(self.points[k], Point::Finite(_)) {
                        c += 1;
                    }
                    k += 1;
                }
                Some(c)
            }
        };
        let mut p = F::ONE;
        let mut k = 0;
        while k < self.finite.len() {
            if Some(k) != fi {
                p = p.mul(r.sub(self.finite[k]));
            }
            k += 1;
        }
        match fi {
            Some(f) => p.mul(self.inv_denoms[f]),
            None => p,
        }
    }
}

fn horner<F: FieldElement>(coeffs: &[F], x: F) -> F {
    let mut acc = F::ZERO;
    let mut i = coeffs.len();
    while i > 0 {
        i -= 1;
        acc = acc.mul(x).add(coeffs[i]);
    }
    acc
}

impl<F: FieldElement> StepRule<F> for Round<F> {
    type Challenge = F;

    fn message_len(&self) -> usize {
        if self.omit.is_some() {
            self.n - 1
        } else {
            self.n
        }
    }

    fn agreement_bound(&self) -> u64 {
        let d = (self.n - 1) as u64;
        if self.eq.is_some() {
            d + 1
        } else {
            d
        }
    }

    fn sample<T: Transcript<F> + ?Sized>(&self, transcript: &mut T) -> Result<F, Error> {
        Ok(transcript.squeeze())
    }

    fn check_row(&self, row: &mut [F]) -> Result<bool, Error> {
        if row.len() != self.message_len() {
            return Err(Error::Length);
        }
        if self.omit.is_some() {
            return Ok(false);
        }
        let mut i = 0;
        while i < self.n {
            row[i] = self.claim_w[i];
            i += 1;
        }
        Ok(true)
    }

    fn next_rows(&self, challenge: &F, claim_coefs: &mut [F], rows: &mut [F]) -> Result<(), Error> {
        if claim_coefs.len() != 1 || rows.len() != self.message_len() {
            return Err(Error::Length);
        }
        let r = *challenge;
        let scale = match self.eq {
            None => F::ONE,
            Some(w) => F::ONE.sub(w).mul(F::ONE.sub(r)).add(w.mul(r)),
        };
        // With entry o left out: u_o = (claim − ∑_{j≠o} w_j u_j) / w_o, so
        // q(r) = (e_o / w_o) claim + ∑_{j≠o} (e_j − e_o w_j / w_o) u_j.
        let (claim_coef, eo_over_wo) = match self.omit {
            Some(o) => {
                let t = self.basis_at(o, r).mul(self.inv_w_omit);
                (t, t)
            }
            None => (F::ZERO, F::ZERO),
        };
        claim_coefs[0] = scale.mul(claim_coef);
        let mut pos = 0;
        let mut j = 0;
        while j < self.n {
            if self.omit != Some(j) {
                let e = self.basis_at(j, r).sub(eo_over_wo.mul(self.claim_w[j]));
                rows[pos] = scale.mul(e);
                pos += 1;
            }
            j += 1;
        }
        Ok(())
    }
}
