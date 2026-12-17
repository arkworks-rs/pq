//! The linear-time prover of Vu, Setty, Blumberg and Walfish (and Thaler):
//! keep every table in memory and halve it after each challenge.

use alloc::vec;
use alloc::vec::Vec;

use ark_interop::FieldElement;

use crate::{Composition, Error, Order, Round, StepRule, Strategy};

/// Entry `i` of `t`, or zero past its end (tables shorter than `2^n` are
/// padded with zeros).
#[inline(always)]
pub(crate) fn at<F: FieldElement>(t: &[F], i: usize) -> F {
    if i < t.len() {
        t[i]
    } else {
        F::ZERO
    }
}

/// The indices of pair `k` of a table of logical size `2 · half`.
#[inline(always)]
pub(crate) fn pair(order: Order, k: usize, half: usize) -> (usize, usize) {
    match order {
        Order::LowFirst => (2 * k, 2 * k + 1),
        Order::HighFirst => (k, k + half),
    }
}

/// How many pairs can hold a nonzero entry, given the longest table.
pub(crate) fn live_pairs(order: Order, longest: usize, half: usize) -> usize {
    let live = match order {
        Order::LowFirst => longest.div_ceil(2),
        Order::HighFirst => longest,
    };
    if live < half {
        live
    } else {
        half
    }
}

/// Binds the first variable (in `order`) of `t`, of logical size
/// `2 · half`, to `r`, in place.
pub(crate) fn fold<F: FieldElement>(t: &mut Vec<F>, order: Order, half: usize, r: F) {
    let len = t.len();
    let new_len = live_pairs(order, len, half);
    let mut k = 0;
    while k < new_len {
        let (i, j) = pair(order, k, half);
        let lo = at(t, i);
        let hi = at(t, j);
        t[k] = lo.add(r.mul(hi.sub(lo)));
        k += 1;
    }
    t.truncate(new_len);
}

/// Binds the first variable (in `order`) of every table to `r`.
pub(crate) fn fold_all<F: FieldElement>(tables: &mut [Vec<F>], order: Order, half: usize, r: F) {
    let mut t = 0;
    while t < tables.len() {
        fold(&mut tables[t], order, half, r);
        t += 1;
    }
}

/// Writes to `acc` (length `degree + 1`) the coefficients of the round
/// polynomial `X ↦ ∑_k g(lo_k + X (hi_k − lo_k))` of tables of logical size
/// `2 · half`. `lo` and `hi` are scratch of length `arity`.
pub(crate) fn round_coefficients<F: FieldElement, G: Composition<F>>(
    tables: &[Vec<F>],
    order: Order,
    half: usize,
    comp: &G,
    lo: &mut [F],
    hi: &mut [F],
    acc: &mut [F],
) {
    let mut longest = 0;
    let mut t = 0;
    while t < tables.len() {
        if tables[t].len() > longest {
            longest = tables[t].len();
        }
        t += 1;
    }
    let live = live_pairs(order, longest, half);
    let mut j = 0;
    while j < acc.len() {
        acc[j] = F::ZERO;
        j += 1;
    }
    let mut k = 0;
    while k < live {
        let (i0, i1) = pair(order, k, half);
        let mut t = 0;
        while t < tables.len() {
            lo[t] = at(&tables[t], i0);
            hi[t] = at(&tables[t], i1);
            t += 1;
        }
        comp.accumulate(lo, hi, F::ONE, acc);
        k += 1;
    }
}

/// Proves `∑_{x ∈ {0,1}^n} g(f_1(x), …, f_a(x))` with tables in memory.
///
/// Each round sends the round polynomial in the encoding of the [`Round`]
/// given at construction (coefficients or values, any left-out entry); the
/// rule's degree must equal the composition's. Tables may be shorter than
/// `2^n`; missing entries are zero. After the last round,
/// [`finish`](Strategy::finish) returns each table's value at the
/// challenge point.
#[derive(Debug)]
pub struct Vsbw<F, G> {
    tables: Vec<Vec<F>>,
    num_vars: u32,
    bound: u32,
    order: Order,
    comp: G,
    rule: Round<F>,
    pending: bool,
    lo: Vec<F>,
    hi: Vec<F>,
    acc: Vec<F>,
}

impl<F: FieldElement, G: Composition<F>> Vsbw<F, G> {
    /// A prover for `num_vars` rounds.
    ///
    /// # Errors
    ///
    /// [`Error::Shape`] if the number of tables is not the composition's
    /// arity, the rule's degree is not the composition's, the rule is
    /// eq-factored or a domain sum, or `num_vars` is too large;
    /// [`Error::Length`] if a table is longer than `2^num_vars`.
    pub fn new(
        tables: Vec<Vec<F>>,
        num_vars: u32,
        order: Order,
        comp: G,
        rule: Round<F>,
    ) -> Result<Self, Error> {
        if tables.len() != comp.arity() || rule.degree() != comp.degree() || !rule.is_boolean() {
            return Err(Error::Shape);
        }
        if num_vars >= usize::BITS {
            return Err(Error::Shape);
        }
        let size = 1usize << num_vars;
        let mut i = 0;
        while i < tables.len() {
            if tables[i].len() > size {
                return Err(Error::Length);
            }
            i += 1;
        }
        let a = comp.arity();
        let d = comp.degree();
        Ok(Self {
            tables,
            num_vars,
            bound: 0,
            order,
            comp,
            rule,
            pending: false,
            lo: vec![F::ZERO; a],
            hi: vec![F::ZERO; a],
            acc: vec![F::ZERO; d + 1],
        })
    }

    fn half(&self) -> usize {
        1usize << (self.num_vars - self.bound - 1)
    }
}

impl<F: FieldElement, G: Composition<F>> Strategy<F> for Vsbw<F, G> {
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
        round_coefficients(
            &self.tables,
            self.order,
            self.half(),
            &self.comp,
            &mut self.lo,
            &mut self.hi,
            &mut self.acc,
        );
        self.rule.encode_coefficients(&self.acc, out)?;
        self.pending = true;
        Ok(())
    }

    fn bind(&mut self, challenge: &F) -> Result<(), Error> {
        if !self.pending {
            return Err(Error::Sequence);
        }
        let half = self.half();
        fold_all(&mut self.tables, self.order, half, *challenge);
        self.bound += 1;
        self.pending = false;
        Ok(())
    }

    fn finish(self) -> Result<Vec<F>, Error> {
        if self.pending || self.bound != self.num_vars {
            return Err(Error::Sequence);
        }
        let mut out = Vec::with_capacity(self.tables.len());
        let mut t = 0;
        while t < self.tables.len() {
            out.push(at(&self.tables[t], 0));
            t += 1;
        }
        Ok(out)
    }
}
