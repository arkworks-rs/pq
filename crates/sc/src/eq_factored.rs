//! The eq-factored prover: Gruen's round messages with split eq tables.

use alloc::vec;
use alloc::vec::Vec;

use crate::vsbw::{at, fold, live_pairs, pair};
use ark_interop::FieldElement;

use crate::{Composition, Error, Order, Round, StepRule, Strategy};

/// What [`EqFactored`] leaves: each table's value at the challenge point
/// `r`, and `eq(w, r)`. The final claim is `eq · g(values)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EqFactoredOutput<F> {
    /// `f_i(r)` for each table.
    pub values: Vec<F>,
    /// `eq(w, r) = ∏_i ((1 − w_i)(1 − r_i) + w_i r_i)`.
    pub eq: F,
}

/// Proves `∑_{x ∈ {0,1}^n} eq(w, x) · g(f_1(x), …, f_a(x))`.
///
/// Each round sends only `q`, where the round polynomial is
/// `eq(w_i, X) · q(X)` (Gruen), in coefficient form with the entry `omit`
/// left out; the rule is [`Round::coefficients_eq`]. The weight `eq(w', x')` of the variables still free
/// is the product of two tables over halves of them (split eq), rebuilt each
/// round in buffers sized at construction, so memory for eq is about
/// `2 · 2^(n/2)`.
///
/// `w[v]` is the coordinate of variable `v`, where variable `v` is bit `v` of
/// a table index. [`Order::LowFirst`] binds variable 0 first.
#[derive(Debug)]
pub struct EqFactored<F, G> {
    tables: Vec<Vec<F>>,
    w: Vec<F>,
    num_vars: u32,
    bound: u32,
    order: Order,
    comp: G,
    rule: Round<F>,
    prefix: F,
    pending: bool,
    lo: Vec<F>,
    hi: Vec<F>,
    inner: Vec<F>,
    acc: Vec<F>,
    e_lo: Vec<F>,
    e_hi: Vec<F>,
}

impl<F: FieldElement, G: Composition<F>> EqFactored<F, G> {
    /// A prover for `w.len()` rounds.
    ///
    /// # Errors
    ///
    /// [`Error::Shape`] if the number of tables is not the composition's
    /// arity or `w` is empty or too long; [`Error::Length`] if a table is
    /// longer than `2^n`; [`Error::Zero`] if the left-out entry has weight
    /// zero for some `w_i` (leave out entry 0, whose weight is always one,
    /// to avoid this).
    pub fn new(
        tables: Vec<Vec<F>>,
        w: Vec<F>,
        order: Order,
        comp: G,
        omit: Option<usize>,
    ) -> Result<Self, Error> {
        let n = u32::try_from(w.len()).map_err(|_| Error::Shape)?;
        if n == 0 || tables.len() != comp.arity() {
            return Err(Error::Shape);
        }
        let size = 1usize.checked_shl(n).ok_or(Error::Shape)?;
        let mut i = 0;
        while i < tables.len() {
            if tables[i].len() > size {
                return Err(Error::Length);
            }
            i += 1;
        }
        let first = match order {
            Order::LowFirst => w[0],
            Order::HighFirst => w[w.len() - 1],
        };
        let rule = Round::coefficients_eq(comp.degree(), omit, first)?;
        let a = comp.arity();
        let d = comp.degree();
        let cap = 1usize << (n / 2 + 1);
        Ok(Self {
            tables,
            w,
            num_vars: n,
            bound: 0,
            order,
            comp,
            rule,
            prefix: F::ONE,
            pending: false,
            lo: vec![F::ZERO; a],
            hi: vec![F::ZERO; a],
            inner: vec![F::ZERO; d + 1],
            acc: vec![F::ZERO; d + 1],
            e_lo: Vec::with_capacity(cap),
            e_hi: Vec::with_capacity(cap),
        })
    }

    /// The variable bound in round `i`.
    fn var(&self, i: u32) -> usize {
        match self.order {
            Order::LowFirst => i as usize,
            Order::HighFirst => (self.num_vars - 1 - i) as usize,
        }
    }
}

/// Fills `out` with `eq(w_{vars}, x)` over `count` bits, bit `j` of `x`
/// carrying the coordinate `coord(j)`. Does not allocate if `out` has the
/// capacity.
fn fill_eq<F: FieldElement>(out: &mut Vec<F>, count: usize, coord: impl Fn(usize) -> F) {
    out.clear();
    out.push(F::ONE);
    let mut j = 0;
    while j < count {
        let w = coord(j);
        let one_minus = F::ONE.sub(w);
        let s = out.len();
        let mut k = 0;
        while k < s {
            out.push(out[k].mul(w));
            out[k] = out[k].mul(one_minus);
            k += 1;
        }
        j += 1;
    }
}

impl<F: FieldElement, G: Composition<F>> Strategy<F> for EqFactored<F, G> {
    type Rule = Round<F>;
    type Output = EqFactoredOutput<F>;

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
        let m = (self.num_vars - self.bound - 1) as usize;
        let half = 1usize << m;
        let l_lo = m / 2;
        let l_hi = m - l_lo;
        {
            let w = &self.w;
            let (order, bound) = (self.order, self.bound as usize);
            let coord = |j: usize| match order {
                Order::LowFirst => w[bound + 1 + j],
                Order::HighFirst => w[j],
            };
            fill_eq(&mut self.e_lo, l_lo, coord);
            fill_eq(&mut self.e_hi, l_hi, |j| coord(l_lo + j));
        }
        let mut longest = 0;
        let mut t = 0;
        while t < self.tables.len() {
            longest = longest.max(self.tables[t].len());
            t += 1;
        }
        let live = live_pairs(self.order, longest, half);
        let mut j = 0;
        while j < self.acc.len() {
            self.acc[j] = F::ZERO;
            j += 1;
        }
        let mut h = 0;
        while h < self.e_hi.len() {
            let base = h << l_lo;
            if base >= live {
                break;
            }
            let mut j = 0;
            while j < self.inner.len() {
                self.inner[j] = F::ZERO;
                j += 1;
            }
            let mut l = 0;
            while l < self.e_lo.len() && base + l < live {
                let (i0, i1) = pair(self.order, base + l, half);
                let mut t = 0;
                while t < self.tables.len() {
                    self.lo[t] = at(&self.tables[t], i0);
                    self.hi[t] = at(&self.tables[t], i1);
                    t += 1;
                }
                self.comp
                    .accumulate(&self.lo, &self.hi, self.e_lo[l], &mut self.inner);
                l += 1;
            }
            let eh = self.e_hi[h];
            let mut j = 0;
            while j < self.acc.len() {
                self.acc[j] = self.acc[j].add(eh.mul(self.inner[j]));
                j += 1;
            }
            h += 1;
        }
        let mut j = 0;
        while j < self.acc.len() {
            self.acc[j] = self.acc[j].mul(self.prefix);
            j += 1;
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
        let wi = self.w[self.var(self.bound)];
        let eq = F::ONE.sub(wi).mul(F::ONE.sub(r)).add(wi.mul(r));
        self.prefix = self.prefix.mul(eq);
        let half = 1usize << (self.num_vars - self.bound - 1);
        let mut t = 0;
        while t < self.tables.len() {
            fold(&mut self.tables[t], self.order, half, r);
            t += 1;
        }
        self.bound += 1;
        self.pending = false;
        if self.bound < self.num_vars {
            let next = self.w[self.var(self.bound)];
            self.rule.set_eq(next)?;
        }
        Ok(())
    }

    fn finish(self) -> Result<EqFactoredOutput<F>, Error> {
        if self.pending || self.bound != self.num_vars {
            return Err(Error::Sequence);
        }
        let mut values = Vec::with_capacity(self.tables.len());
        let mut t = 0;
        while t < self.tables.len() {
            values.push(at(&self.tables[t], 0));
            t += 1;
        }
        Ok(EqFactoredOutput {
            values,
            eq: self.prefix,
        })
    }
}
