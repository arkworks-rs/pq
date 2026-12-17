//! A streaming prover after Chiesa, Fenzi, Gruen and Zhang, "Blendy"
//! (ePrint 2024/524): rounds in stages, one pass over the source per stage,
//! then the in-memory rounds once the remaining tables fit.
//!
//! Positions below are *stream* positions: entry `p` of a pass. Bit 0 of `p`
//! is the variable bound first, in either order (see [`Source`]), so both
//! orders run the same code.

use alloc::vec;
use alloc::vec::Vec;

use crate::vsbw::{at, fold_all, round_coefficients};
use ark_interop::FieldElement;

use crate::{Composition, Error, Order, Product, Round, Source, StepRule, Strategy};

/// Proves `∑_{x ∈ {0,1}^n} f_1(x) · … · f_d(x)` for tables read from a
/// [`Source`], in stages of `k` rounds.
///
/// **Stages.** At the start of a stage that begins after `s` bound
/// variables, one pass over the source computes, for every assignment `z` of
/// the variables after the stage's window and for each table, the `2^k`
/// values `A_t(y, z) = f_t(r, y, z)` over the window `y` (`r` the challenges
/// so far, through an eq table over the `s` bound variables). Each `A_t(·, z)`
/// is turned into its multilinear coefficients, the `d` of them are
/// multiplied, and the product is added to one accumulator
/// `P(y) = ∑_z ∏_t A_t(y, z)`, held as its `(d + 1)^k` coefficients (degree
/// at most `d` in each window variable). The stage's `k` messages are then
/// read from `P` alone: round `j` of the stage fixes window variables
/// `0 … j − 1` to their challenges, keeps variable `j` free and sums the rest
/// over `{0, 1}`. Nothing evaluates at `2, 3, …` and nothing divides, so
/// characteristic 2 works.
///
/// **Switch.** At the first stage boundary `s` with
/// `d · 2^(n − s) ≤ memory`, one more pass writes the partly bound tables
/// `f_t(r, ·)` into memory and the remaining rounds are the linear-time
/// rounds of [`Vsbw`](crate::Vsbw). With `memory ≥ d · 2^n` that happens
/// before the first round; with `memory = 0` it never happens.
///
/// **Passes and memory.** One pass per stage before the switch, plus one for
/// the switch: at most `⌈s_switch / k⌉ + 1` passes. Memory, all allocated in
/// [`new`](Self::new): an eq table of `2^s` entries for the largest `s` at
/// which a pass runs, `d · 2^k` window values, three buffers of `(d + 1)^k`
/// coefficients, and `d · 2^(n − s_switch)` table entries after the switch.
/// Choose `memory` about `d · 2^(n/2)` to keep both near `2^(n/2)`.
///
/// **Order.** `order` must equal the source's order; both are supported.
/// [`Order::LowFirst`] binds variable 0 first and reads entries in index
/// order; [`Order::HighFirst`] binds variable `n − 1` first and reads entries
/// in bit-reversed index order (see [`Source`]). Messages, challenges and
/// [`finish`](Strategy::finish) values are those of [`Vsbw`](crate::Vsbw)
/// with the same order on the same tables.
///
/// The rule is a [`Round`] in coefficient or value form of degree `d`, as
/// for [`Vsbw`](crate::Vsbw).
#[derive(Debug)]
pub struct Blendy<F, S> {
    source: S,
    comp: Product,
    rule: Round<F>,
    /// Arity `d`.
    d: usize,
    num_vars: u32,
    k: u32,
    /// The round at which the in-memory rounds start (`num_vars` if never).
    switch: u32,
    bound: u32,
    pending: bool,
    in_memory: bool,
    stage_start: u32,
    stage_len: u32,
    /// Challenges, in binding order.
    chal: Vec<F>,
    eq: Vec<F>,
    entry: Vec<F>,
    /// `d` blocks of `2^k`: window values, then their coefficients.
    window: Vec<F>,
    /// `P`, the stage's product accumulator.
    acc: Vec<F>,
    /// Scratch products for one `z`.
    cur: Vec<F>,
    tmp: Vec<F>,
    /// `pow[i] = (d + 1)^i`.
    pow: Vec<usize>,
    /// `spread[m] = ∑_{i ∈ m} (d + 1)^i`: a multilinear monomial's slot.
    spread: Vec<usize>,
    digits: Vec<usize>,
    weights: Vec<F>,
    coef: Vec<F>,
    tables: Vec<Vec<F>>,
    lo: Vec<F>,
    hi: Vec<F>,
}

impl<F: FieldElement, S: Source<F>> Blendy<F, S> {
    /// A streaming prover for `source.num_vars()` rounds, in stages of `k`
    /// rounds, switching to the in-memory rounds once `d · 2^(n − s)` field
    /// elements fit in `memory`.
    ///
    /// # Errors
    ///
    /// [`Error::Shape`] if `order` is not the source's order, the source's
    /// width is not the product's arity, the rule's degree is not the
    /// arity, the rule is eq-factored or a domain sum, `n = 0`, `k = 0`, or a
    /// buffer size overflows `usize`.
    pub fn new(
        source: S,
        order: Order,
        comp: Product,
        rule: Round<F>,
        k: u32,
        memory: usize,
    ) -> Result<Self, Error> {
        let d = <Product as Composition<F>>::arity(&comp);
        let n = source.num_vars();
        if source.order() != order
            || source.width() != d
            || rule.degree() != d
            || !rule.is_boolean()
            || n == 0
            || k == 0
        {
            return Err(Error::Shape);
        }
        1usize.checked_shl(n).ok_or(Error::Shape)?;
        // The schedule: stages of k from 0, until the tables fit or run out.
        let mut s = 0u32;
        let mut s_max = 0u32;
        let switch = loop {
            if s == n {
                break n;
            }
            let fits = d
                .checked_mul(1usize << (n - s))
                .is_some_and(|need| need <= memory);
            s_max = s;
            if fits {
                break s;
            }
            s += k.min(n - s);
        };
        let k_max = k.min(n);
        let base = d + 1;
        let tensor = base.checked_pow(k_max).ok_or(Error::Shape)?;
        let ys = 1usize << k_max;
        let window = d.checked_mul(ys).ok_or(Error::Shape)?;
        let mut pow = vec![1usize; k_max as usize];
        let mut i = 1;
        while i < pow.len() {
            pow[i] = pow[i - 1] * base;
            i += 1;
        }
        let mut spread = vec![0usize; ys];
        let mut m = 1;
        while m < ys {
            let low = m.trailing_zeros() as usize;
            spread[m] = spread[m & (m - 1)] + pow[low];
            m += 1;
        }
        let mut tables = Vec::new();
        if switch < n {
            let rest = 1usize << (n - switch);
            let mut t = 0;
            while t < d {
                tables.push(vec![F::ZERO; rest]);
                t += 1;
            }
        }
        Ok(Self {
            source,
            comp,
            rule,
            d,
            num_vars: n,
            k,
            switch,
            bound: 0,
            pending: false,
            in_memory: false,
            stage_start: 0,
            stage_len: 0,
            chal: vec![F::ZERO; n as usize],
            eq: vec![F::ZERO; 1usize << s_max],
            entry: vec![F::ZERO; d],
            window: vec![F::ZERO; window],
            acc: vec![F::ZERO; tensor],
            cur: vec![F::ZERO; tensor],
            tmp: vec![F::ZERO; tensor],
            pow,
            spread,
            digits: vec![0usize; k_max as usize],
            weights: vec![F::ZERO; k_max as usize * base],
            coef: vec![F::ZERO; base],
            tables,
            lo: vec![F::ZERO; d],
            hi: vec![F::ZERO; d],
        })
    }

    /// Fills `eq[0 .. 2^s]` with `eq(r_0 … r_{s−1}, x)`, bit `i` of `x`
    /// carrying challenge `i`.
    fn fill_eq(&mut self, s: u32) {
        self.eq[0] = F::ONE;
        let mut i = 0;
        while i < s as usize {
            let r = self.chal[i];
            let one_minus = F::ONE.sub(r);
            let size = 1usize << i;
            let mut x = 0;
            while x < size {
                self.eq[x + size] = self.eq[x].mul(r);
                self.eq[x] = self.eq[x].mul(one_minus);
                x += 1;
            }
            i += 1;
        }
    }

    /// Reads one entry; a pass that ends early is a source error.
    fn read(&mut self) -> Result<(), Error> {
        if self.source.next(&mut self.entry)? {
            Ok(())
        } else {
            Err(Error::Source)
        }
    }

    /// The pass at the switch: `tables[t][p] = f_t(r, p)`.
    fn load(&mut self) -> Result<(), Error> {
        let s = self.bound;
        self.fill_eq(s);
        let mut t = 0;
        while t < self.d {
            let mut i = 0;
            while i < self.tables[t].len() {
                self.tables[t][i] = F::ZERO;
                i += 1;
            }
            t += 1;
        }
        self.source.reset()?;
        let mask = (1usize << s) - 1;
        let total = 1usize << self.num_vars;
        let mut p = 0;
        while p < total {
            self.read()?;
            let e = self.eq[p & mask];
            let rest = p >> s;
            let mut t = 0;
            while t < self.d {
                self.tables[t][rest] = self.tables[t][rest].add(e.mul(self.entry[t]));
                t += 1;
            }
            p += 1;
        }
        Ok(())
    }

    /// The pass at the start of a stage: fills `acc` with the coefficients
    /// of `P`.
    fn stage(&mut self) -> Result<(), Error> {
        let s = self.bound;
        let kk = self.k.min(self.num_vars - s);
        self.stage_start = s;
        self.stage_len = kk;
        self.fill_eq(s);
        let tensor = (self.d + 1).pow(kk);
        let mut i = 0;
        while i < tensor {
            self.acc[i] = F::ZERO;
            i += 1;
        }
        self.source.reset()?;
        let xs_mask = (1usize << s) - 1;
        let ys = 1usize << kk;
        let block = 1usize << (s + kk);
        let total = 1usize << self.num_vars;
        let mut p = 0;
        while p < total {
            if p & (block - 1) == 0 {
                let mut i = 0;
                while i < self.d * ys {
                    self.window[i] = F::ZERO;
                    i += 1;
                }
            }
            self.read()?;
            let e = self.eq[p & xs_mask];
            let y = (p >> s) & (ys - 1);
            let mut t = 0;
            while t < self.d {
                let c = t * ys + y;
                self.window[c] = self.window[c].add(e.mul(self.entry[t]));
                t += 1;
            }
            p += 1;
            if p & (block - 1) == 0 {
                self.absorb_block(kk);
            }
        }
        Ok(())
    }

    /// Turns the window values of one `z` into multilinear coefficients,
    /// multiplies the `d` polynomials and adds the product to `acc`.
    fn absorb_block(&mut self, kk: u32) {
        let ys = 1usize << kk;
        let tensor = (self.d + 1).pow(kk);
        // Values on {0,1}^kk to coefficients: c_m = ∑_{m' ⊆ m} ± v_{m'}.
        let mut t = 0;
        while t < self.d {
            let mut i = 0;
            while i < kk as usize {
                let bit = 1usize << i;
                let mut m = 0;
                while m < ys {
                    if m & bit != 0 {
                        let c = t * ys + m;
                        self.window[c] = self.window[c].sub(self.window[c ^ bit]);
                    }
                    m += 1;
                }
                i += 1;
            }
            t += 1;
        }
        let mut i = 0;
        while i < tensor {
            self.cur[i] = F::ZERO;
            i += 1;
        }
        let mut m = 0;
        while m < ys {
            self.cur[self.spread[m]] = self.window[m];
            m += 1;
        }
        // After t factors every exponent is at most t.
        let mut t = 1;
        while t < self.d {
            let mut i = 0;
            while i < tensor {
                self.tmp[i] = F::ZERO;
                i += 1;
            }
            let mut i = 0;
            while i < kk as usize {
                self.digits[i] = 0;
                i += 1;
            }
            let mut idx = 0usize;
            let mut more = true;
            while more {
                let c = self.cur[idx];
                let mut m = 0;
                while m < ys {
                    let slot = idx + self.spread[m];
                    self.tmp[slot] = self.tmp[slot].add(c.mul(self.window[t * ys + m]));
                    m += 1;
                }
                more = next_digits(&mut self.digits, &self.pow, kk as usize, t, &mut idx);
            }
            core::mem::swap(&mut self.cur, &mut self.tmp);
            t += 1;
        }
        let mut i = 0;
        while i < tensor {
            self.acc[i] = self.acc[i].add(self.cur[i]);
            i += 1;
        }
    }

    /// Round `j` of the stage from `acc`: coefficients of
    /// `∑_{y_{>j} ∈ {0,1}} P(r'_{<j}, X, y_{>j})` into `coef`.
    fn stage_message(&mut self) {
        let kk = self.stage_len as usize;
        let j = (self.bound - self.stage_start) as usize;
        let base = self.d + 1;
        let two = F::ONE.add(F::ONE);
        let mut i = 0;
        while i < kk {
            let mut e = 0;
            let mut p = F::ONE;
            while e < base {
                self.weights[i * base + e] = if i < j {
                    p
                } else if i == j || e > 0 {
                    F::ONE
                } else {
                    // ∑_{b ∈ {0,1}} b^0.
                    two
                };
                if i < j {
                    p = p.mul(self.chal[self.stage_start as usize + i]);
                }
                e += 1;
            }
            i += 1;
        }
        let mut e = 0;
        while e < base {
            self.coef[e] = F::ZERO;
            e += 1;
        }
        let mut i = 0;
        while i < kk {
            self.digits[i] = 0;
            i += 1;
        }
        let mut idx = 0usize;
        let mut more = true;
        while more {
            let mut w = self.acc[idx];
            let mut i = 0;
            while i < kk {
                if i != j {
                    w = w.mul(self.weights[i * base + self.digits[i]]);
                }
                i += 1;
            }
            let e = self.digits[j];
            self.coef[e] = self.coef[e].add(w);
            more = next_digits(&mut self.digits, &self.pow, kk, self.d, &mut idx);
        }
    }
}

/// Steps the mixed-radix counter `digits[0 .. len]` (each in `0 ..= max`)
/// and its index `idx = ∑ digits[i] · pow[i]`. Returns `false` after the
/// last value.
fn next_digits(
    digits: &mut [usize],
    pow: &[usize],
    len: usize,
    max: usize,
    idx: &mut usize,
) -> bool {
    let mut i = 0;
    while i < len {
        if digits[i] < max {
            digits[i] += 1;
            *idx += pow[i];
            return true;
        }
        *idx -= digits[i] * pow[i];
        digits[i] = 0;
        i += 1;
    }
    false
}

impl<F: FieldElement, S: Source<F>> Strategy<F> for Blendy<F, S> {
    type Rule = Round<F>;
    type Output = Vec<F>;

    fn steps(&self) -> usize {
        self.num_vars as usize
    }

    fn rule(&self) -> &Round<F> {
        &self.rule
    }

    /// Runs a pass first when a stage starts or the switch is reached.
    ///
    /// # Errors
    ///
    /// As for [`Strategy::message`], and [`Error::Source`] if the source
    /// fails or a pass ends before `2^n` entries.
    fn message(&mut self, out: &mut [F]) -> Result<(), Error> {
        if self.pending || self.bound >= self.num_vars {
            return Err(Error::Sequence);
        }
        if out.len() != self.rule.message_len() {
            return Err(Error::Length);
        }
        if !self.in_memory && self.bound == self.switch {
            self.load()?;
            self.in_memory = true;
        }
        if self.in_memory {
            let half = 1usize << (self.num_vars - self.bound - 1);
            round_coefficients(
                &self.tables,
                Order::LowFirst,
                half,
                &self.comp,
                &mut self.lo,
                &mut self.hi,
                &mut self.coef,
            );
        } else {
            if self.bound == self.stage_start + self.stage_len {
                self.stage()?;
            }
            self.stage_message();
        }
        self.rule.encode_coefficients(&self.coef, out)?;
        self.pending = true;
        Ok(())
    }

    fn bind(&mut self, challenge: &F) -> Result<(), Error> {
        if !self.pending {
            return Err(Error::Sequence);
        }
        self.chal[self.bound as usize] = *challenge;
        if self.in_memory {
            let half = 1usize << (self.num_vars - self.bound - 1);
            fold_all(&mut self.tables, Order::LowFirst, half, *challenge);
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
        let mut out = Vec::with_capacity(self.d);
        if self.in_memory {
            let mut t = 0;
            while t < self.d {
                out.push(at(&self.tables[t], 0));
                t += 1;
            }
            return Ok(out);
        }
        // The last stage reached the end: its window coefficients are the
        // tables' multilinear coefficients in the stage's variables.
        let kk = self.stage_len as usize;
        let ys = 1usize << kk;
        let mut t = 0;
        while t < self.d {
            let mut v = F::ZERO;
            let mut m = 0;
            while m < ys {
                let mut term = self.window[t * ys + m];
                let mut i = 0;
                while i < kk {
                    if m >> i & 1 == 1 {
                        term = term.mul(self.chal[self.stage_start as usize + i]);
                    }
                    i += 1;
                }
                v = v.add(term);
                m += 1;
            }
            out.push(v);
            t += 1;
        }
        Ok(out)
    }
}
