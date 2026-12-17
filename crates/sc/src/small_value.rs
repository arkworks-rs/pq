//! The first round over tables of small values, after Bagad, Domb and
//! Thaler's small-value sumcheck and Gruen: products of small values only,
//! lifted into the field once per coefficient.

use alloc::vec;
use alloc::vec::Vec;

use crate::vsbw::{fold_all, live_pairs, pair, round_coefficients};
use ark_interop::FieldElement;

use crate::{Composition, Error, Order, Product, Round, StepRule, Strategy};

/// A small value (a machine integer, a bit of GF(2), …) that a field `F`
/// contains, with an accumulator for sums of products of such values.
///
/// The accumulator must compute in a ring whose map into `F`
/// ([`acc_lift`](Self::acc_lift)) respects sums and products for the sums
/// a prover forms: at most `2^(n−1)` products of `d` small values each. For
/// integers that means no overflow (for example `u64` values below `2^16`,
/// `d = 3`, a `u128` accumulator); for GF(2) bits, AND and XOR are exact.
///
/// [`Unreduced`](crate::Unreduced) is not used: its operands are field
/// elements, while here they are small values and the products leave the
/// small type.
pub trait Small<F>: Copy {
    /// A sum of products of small values.
    type Acc: Copy + core::fmt::Debug;

    /// The small value zero (a missing table entry).
    const ZERO: Self;

    /// The empty sum.
    fn acc_zero() -> Self::Acc;

    /// The empty product.
    fn acc_one() -> Self::Acc;

    /// `acc · s`.
    fn acc_mul(acc: Self::Acc, s: Self) -> Self::Acc;

    /// `a + b`.
    fn acc_add(a: Self::Acc, b: Self::Acc) -> Self::Acc;

    /// The field element an accumulator stands for.
    fn acc_lift(acc: Self::Acc) -> F;

    /// The field element a small value stands for.
    fn lift(self) -> F;
}

/// Proves `∑_{x ∈ {0,1}^n} f_1(x) · … · f_d(x)` for tables of small values.
///
/// **Round one** uses small-value arithmetic only. For each pair
/// `(lo_t, hi_t)` it accumulates, for `h = 0 … d`,
/// `N_h = ∑_pairs ∑_{|H| = h} ∏_{t ∈ H} hi_t ∏_{t ∉ H} lo_t` (the
/// coefficients of `∏_t (lo_t + Y hi_t)`, about `d²/2` small products per
/// pair), lifts the `d + 1` sums once, and forms the round polynomial
/// `∏_t ((1 − X) lo_t + X hi_t)` summed over pairs: its coefficient `c_j` is
/// `∑_{h ≤ j} (−1)^(j−h) C(d − h, j − h) N_h`, with the binomials built by
/// additions. No point `2, 3, …` and no division, so characteristic 2 works.
///
/// **Binding** the first challenge lifts each pair and folds it into a field
/// table of half the size (allocated in [`new`](Self::new)); the remaining
/// rounds are those of [`Vsbw`](crate::Vsbw). Only round one uses small
/// values: from round two on the tables hold field elements (the challenge),
/// and keeping later rounds small needs accumulators over every assignment
/// of the bound variables, which this type does not do.
///
/// Memory: the borrowed small tables plus `d` field tables of `2^(n−1)`
/// entries. Both orders are supported. Tables may be shorter than `2^n`;
/// missing entries are zero. Messages, challenges and final values are those
/// of [`Vsbw`](crate::Vsbw) on the lifted tables.
#[derive(Debug)]
pub struct SmallValue<'a, F, S: Small<F>> {
    small: Vec<&'a [S]>,
    tables: Vec<Vec<F>>,
    num_vars: u32,
    bound: u32,
    order: Order,
    comp: Product,
    rule: Round<F>,
    pending: bool,
    /// `poly[h]`: the coefficients of `∏_t (lo_t + Y hi_t)` for one pair.
    poly: Vec<S::Acc>,
    sums: Vec<S::Acc>,
    /// `binom[a · (d + 1) + b] = C(a, b)` in `F`.
    binom: Vec<F>,
    lo: Vec<F>,
    hi: Vec<F>,
    acc: Vec<F>,
}

impl<'a, F: FieldElement, S: Small<F>> SmallValue<'a, F, S> {
    /// A prover for `num_vars` rounds over `tables`.
    ///
    /// # Errors
    ///
    /// [`Error::Shape`] if the number of tables is not the product's arity,
    /// the rule's degree is not the arity, the rule is eq-factored or a
    /// domain sum, `num_vars = 0` or too large; [`Error::Length`] if a table
    /// is longer than `2^num_vars`.
    pub fn new(
        tables: &[&'a [S]],
        num_vars: u32,
        order: Order,
        comp: Product,
        rule: Round<F>,
    ) -> Result<Self, Error> {
        let d = <Product as Composition<F>>::arity(&comp);
        if tables.len() != d || rule.degree() != d || !rule.is_boolean() || num_vars == 0 {
            return Err(Error::Shape);
        }
        let size = 1usize.checked_shl(num_vars).ok_or(Error::Shape)?;
        let half = size / 2;
        let mut small = Vec::with_capacity(d);
        let mut folded = Vec::with_capacity(d);
        let mut t = 0;
        while t < d {
            if tables[t].len() > size {
                return Err(Error::Length);
            }
            small.push(tables[t]);
            folded.push(Vec::with_capacity(live_pairs(order, tables[t].len(), half)));
            t += 1;
        }
        let base = d + 1;
        let mut binom = vec![F::ZERO; base * base];
        let mut a = 0;
        while a < base {
            binom[a * base] = F::ONE;
            let mut b = 1;
            while b <= a {
                binom[a * base + b] = binom[(a - 1) * base + b - 1].add(binom[(a - 1) * base + b]);
                b += 1;
            }
            a += 1;
        }
        Ok(Self {
            small,
            tables: folded,
            num_vars,
            bound: 0,
            order,
            comp,
            rule,
            pending: false,
            poly: vec![S::acc_zero(); base],
            sums: vec![S::acc_zero(); base],
            binom,
            lo: vec![F::ZERO; d],
            hi: vec![F::ZERO; d],
            acc: vec![F::ZERO; base],
        })
    }

    fn half(&self) -> usize {
        1usize << (self.num_vars - self.bound - 1)
    }

    /// Round one's coefficients into `acc`, from small products.
    fn first_round(&mut self) {
        let d = self.small.len();
        let base = d + 1;
        let half = self.half();
        let mut longest = 0;
        let mut t = 0;
        while t < d {
            longest = longest.max(self.small[t].len());
            t += 1;
        }
        let live = live_pairs(self.order, longest, half);
        let mut h = 0;
        while h < base {
            self.sums[h] = S::acc_zero();
            h += 1;
        }
        let mut k = 0;
        while k < live {
            let (i0, i1) = pair(self.order, k, half);
            self.poly[0] = S::acc_one();
            let mut t = 0;
            while t < d {
                let lo = small_at(self.small[t], i0);
                let hi = small_at(self.small[t], i1);
                // Multiply by lo + Y hi; poly has degree t so far.
                self.poly[t + 1] = S::acc_mul(self.poly[t], hi);
                let mut h = t;
                while h > 0 {
                    self.poly[h] = S::acc_add(
                        S::acc_mul(self.poly[h], lo),
                        S::acc_mul(self.poly[h - 1], hi),
                    );
                    h -= 1;
                }
                self.poly[0] = S::acc_mul(self.poly[0], lo);
                t += 1;
            }
            let mut h = 0;
            while h < base {
                self.sums[h] = S::acc_add(self.sums[h], self.poly[h]);
                h += 1;
            }
            k += 1;
        }
        // c_j = ∑_{h ≤ j} (−1)^(j−h) C(d − h, j − h) N_h.
        let mut j = 0;
        while j < base {
            self.acc[j] = F::ZERO;
            j += 1;
        }
        let mut h = 0;
        while h < base {
            let n_h = S::acc_lift(self.sums[h]);
            let mut j = h;
            while j < base {
                let term = self.binom[(d - h) * base + (j - h)].mul(n_h);
                self.acc[j] = if (j - h) % 2 == 0 {
                    self.acc[j].add(term)
                } else {
                    self.acc[j].sub(term)
                };
                j += 1;
            }
            h += 1;
        }
    }
}

#[inline(always)]
fn small_at<F, S: Small<F>>(t: &[S], i: usize) -> S {
    if i < t.len() {
        t[i]
    } else {
        S::ZERO
    }
}

impl<F: FieldElement, S: Small<F>> Strategy<F> for SmallValue<'_, F, S> {
    type Rule = Round<F>;
    type Output = Vec<F>;

    fn steps(&self) -> usize {
        self.num_vars as usize
    }

    fn rule(&self) -> &Round<F> {
        &self.rule
    }

    fn message(&mut self, out: &mut [F]) -> Result<(), Error> {
        if self.pending || self.bound >= self.num_vars {
            return Err(Error::Sequence);
        }
        if out.len() != self.rule.message_len() {
            return Err(Error::Length);
        }
        if self.bound == 0 {
            self.first_round();
        } else {
            round_coefficients(
                &self.tables,
                self.order,
                self.half(),
                &self.comp,
                &mut self.lo,
                &mut self.hi,
                &mut self.acc,
            );
        }
        self.rule.encode_coefficients(&self.acc, out)?;
        self.pending = true;
        Ok(())
    }

    fn bind(&mut self, challenge: &F) -> Result<(), Error> {
        if !self.pending {
            return Err(Error::Sequence);
        }
        let r = *challenge;
        let half = self.half();
        if self.bound == 0 {
            let mut t = 0;
            while t < self.small.len() {
                let src = self.small[t];
                let live = live_pairs(self.order, src.len(), half);
                let dst = &mut self.tables[t];
                dst.clear();
                let mut k = 0;
                while k < live {
                    let (i0, i1) = pair(self.order, k, half);
                    let lo = small_at(src, i0).lift();
                    let hi = small_at(src, i1).lift();
                    dst.push(lo.add(r.mul(hi.sub(lo))));
                    k += 1;
                }
                t += 1;
            }
        } else {
            fold_all(&mut self.tables, self.order, half, r);
        }
        self.bound += 1;
        self.pending = false;
        Ok(())
    }

    /// Each table's value at the challenge point.
    fn finish(self) -> Result<Vec<F>, Error> {
        if self.pending || self.bound != self.num_vars {
            return Err(Error::Sequence);
        }
        let mut out = Vec::with_capacity(self.tables.len());
        let mut t = 0;
        while t < self.tables.len() {
            out.push(crate::vsbw::at(&self.tables[t], 0));
            t += 1;
        }
        Ok(out)
    }
}
