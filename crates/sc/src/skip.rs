//! The skip stage of a zero-check: one step that binds several variables at
//! once.

use alloc::vec;
use alloc::vec::Vec;

use ark_interop::FieldElement;

use crate::eq_point::EqPoint;
use crate::par::{for_slots, threads};
use crate::table::Table;
use crate::window::log2_exact;
use crate::{Error, Round, StepRule};

/// A first step that binds the `k` lowest variables of a zero-check of
/// `a · b − c` at once.
///
/// The contract [`ZeroCheck`](crate::ZeroCheck) relies on: with `r` the eq
/// point, `w_s` ([`weights`](Self::weights), `s < 2^k`) the weights the
/// challenge `z` gives, `f^(z, y) = ∑_s w_s f(s + 2^k y)` for each table and
/// `E(z) = ∑_s w_s eq(r_{0..k}, s)`, the message's next claim (under
/// [`rule`](Self::rule), from the zero-check's claim) is
/// `E(z) · ∑_y eq(r_{k..n}, y) · (â b̂ − ĉ)(z, y)`.
pub trait SkipKernel<F: FieldElement> {
    /// The rule of the skip step.
    type Rule: StepRule<F>;

    /// The rule of the skip step.
    fn rule(&self) -> &Self::Rule;

    /// Writes the skip message (length `rule().message_len()`).
    ///
    /// # Errors
    ///
    /// [`Error::Length`] for a wrong buffer; whatever the kernel's
    /// computation reports.
    fn message(&mut self, out: &mut [F]) -> Result<(), Error>;

    /// Writes the `2^k` weights that bind the `k` skipped variables, from
    /// the challenge.
    fn weights(&self, challenge: &<Self::Rule as StepRule<F>>::Challenge, out: &mut [F]);
}

/// No skip stage: the type parameter of a [`ZeroCheck`](crate::ZeroCheck)
/// that has none. It has no values.
#[derive(Clone, Copy, Debug)]
pub enum NoSkip {}

impl<F: FieldElement> SkipKernel<F> for NoSkip {
    type Rule = Round<F>;

    fn rule(&self) -> &Round<F> {
        match *self {}
    }

    fn message(&mut self, _out: &mut [F]) -> Result<(), Error> {
        match *self {}
    }

    fn weights(&self, _challenge: &F, _out: &mut [F]) {
        match *self {}
    }
}

/// The generic univariate skip of the `k` lowest variables over a domain
/// `S` of `2^k` distinct points.
///
/// Variable assignment `s ∈ {0,1}^k` is identified with the point `S_s`,
/// and each table with `f^(λ, y) = ∑_s L_s(λ) f(s + 2^k y)`, `L_s` the
/// Lagrange polynomials of `S`. The message is the coefficients of
/// `q(X) = E(X) · Q(X)`, where `E` interpolates `eq(r_{0..k}, s)` on `S`
/// (degree `2^k − 1`) and `Q(X) = ∑_y eq(r_{k..n}, y) (â b̂ − ĉ)(X, y)`
/// (degree `2 (2^k − 1)`); so `∑_{s} q(S_s)` is the zero-check's claim. The
/// rule is [`Round::domain_sum`]`(S, 3 (2^k − 1), None)`. The weights after
/// the challenge `z` are `L_s(z)`.
///
/// `Q` is computed at the points of `S` (from the table entries, one read)
/// and at the first `2^k − 1` points of `extra` (each by
/// [`Table::fold_low`] with that point's Lagrange weights, one pass per
/// point), then interpolated and multiplied by `E`. Nothing needs a point
/// `2, 3, …` or a division by 2.
///
/// Memory: per slot (one per thread with `parallel`) `3 · 2^k · B + 3 B +
/// 2 (2^(k+1) − 1)` field elements, `B ≈ 2^((n−k)/2)`, and `(2^k − 1) · 2^k`
/// precomputed Lagrange weights; all allocated in [`new`](Self::new).
#[derive(Debug)]
pub struct RsSkip<'a, F, T: ?Sized> {
    a: &'a T,
    b: &'a T,
    c: &'a T,
    k: u32,
    domain: Vec<F>,
    /// `1 / ∏_{t ≠ s} (S_s − S_t)`.
    s_inv: Vec<F>,
    /// `L_s(λ_q)` at `q · 2^k + s`, for the `2^k − 1` extra points.
    lag: Vec<F>,
    /// The points of `Q`: `S`, then the extra points.
    pts: Vec<F>,
    /// `1 / ∏_{j ≠ i} (x_i − x_j)` over `pts`.
    pts_inv: Vec<F>,
    /// The coefficients of `∏_i (X − x_i)` over `pts`.
    master: Vec<F>,
    /// The coefficients of `E`.
    e_coef: Vec<F>,
    e_lo: Vec<F>,
    e_hi: Vec<F>,
    rule: Round<F>,
    parallel: bool,
    slots: usize,
    per: usize,
    scratch: Vec<F>,
    vals: Vec<F>,
    qc: Vec<F>,
    quot: Vec<F>,
    msg: Vec<F>,
}

/// `1 / ∏_{j ≠ i} (x_i − x_j)` for each `i`.
fn inv_denoms<F: FieldElement>(xs: &[F]) -> Result<Vec<F>, Error> {
    let mut out = Vec::with_capacity(xs.len());
    let mut i = 0;
    while i < xs.len() {
        let mut d = F::ONE;
        let mut j = 0;
        while j < xs.len() {
            if j != i {
                d = d.mul(xs[i].sub(xs[j]));
            }
            j += 1;
        }
        out.push(d.inverse().ok_or(Error::Zero)?);
        i += 1;
    }
    Ok(out)
}

/// The coefficients of `∏_i (X − x_i)`, lowest first.
fn master_poly<F: FieldElement>(xs: &[F]) -> Vec<F> {
    let mut m = vec![F::ZERO; xs.len() + 1];
    m[0] = F::ONE;
    let mut deg = 0;
    let mut i = 0;
    while i < xs.len() {
        // m ← m · (X − x_i).
        let x = xs[i];
        let mut j = deg + 1;
        while j > 0 {
            m[j] = m[j - 1].sub(x.mul(m[j]));
            j -= 1;
        }
        m[0] = F::ZERO.sub(x.mul(m[0]));
        deg += 1;
        i += 1;
    }
    m
}

/// The coefficients (`out`, length `xs.len()`) of the polynomial with
/// values `ys` at `xs`, from the master polynomial and the inverse
/// denominators; `quot` has length `xs.len()`.
fn interpolate<F: FieldElement>(
    xs: &[F],
    ys: &[F],
    inv: &[F],
    master: &[F],
    quot: &mut [F],
    out: &mut [F],
) {
    let p = xs.len();
    let mut j = 0;
    while j < p {
        out[j] = F::ZERO;
        j += 1;
    }
    let mut i = 0;
    while i < p {
        let coef = ys[i].mul(inv[i]);
        // quot = master / (X − x_i), from the top.
        quot[p - 1] = master[p];
        let mut j = p - 1;
        while j > 0 {
            quot[j - 1] = master[j].add(xs[i].mul(quot[j]));
            j -= 1;
        }
        let mut j = 0;
        while j < p {
            out[j] = out[j].add(coef.mul(quot[j]));
            j += 1;
        }
        i += 1;
    }
}

/// `out[s] = L_s(z)` over `domain`.
fn lagrange_at<F: FieldElement>(domain: &[F], s_inv: &[F], z: F, out: &mut [F]) {
    let m = if out.len() < domain.len() {
        out.len()
    } else {
        domain.len()
    };
    // Prefix products, then the suffix products from the top.
    let mut pre = F::ONE;
    let mut s = 0;
    while s < m {
        out[s] = pre;
        pre = pre.mul(z.sub(domain[s]));
        s += 1;
    }
    let mut suf = F::ONE;
    let mut t = domain.len();
    while t > m {
        t -= 1;
        suf = suf.mul(z.sub(domain[t]));
    }
    let mut s = m;
    while s > 0 {
        s -= 1;
        out[s] = out[s].mul(suf).mul(s_inv[s]);
        suf = suf.mul(z.sub(domain[s]));
    }
}

impl<'a, F: FieldElement, T: Table<F> + ?Sized> RsSkip<'a, F, T> {
    /// A skip of `k = log2(domain.len())` variables for the zero-check of
    /// `a · b − c` at `point`. `extra` holds at least `2^k − 1` further
    /// points (only the first `2^k − 1` are used). With `parallel` (and the
    /// feature) the message pass is split over rayon's threads.
    ///
    /// # Errors
    ///
    /// [`Error::Shape`] if the tables differ in `num_vars` `n`, `point` does
    /// not have `n` coordinates, `domain.len()` is not a power of two `2^k`
    /// with `1 ≤ k ≤ min(n, 16)`; [`Error::Length`] if a table is longer
    /// than `2^n` or `extra` is too short; [`Error::Zero`] if the points
    /// are not distinct.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        a: &'a T,
        b: &'a T,
        c: &'a T,
        point: &EqPoint<F>,
        domain: &[F],
        extra: &[F],
        parallel: bool,
    ) -> Result<Self, Error> {
        let n = a.num_vars();
        let k = log2_exact(domain.len()).ok_or(Error::Shape)?;
        if k == 0 || k > n || k > 16 {
            return Err(Error::Shape);
        }
        // `point` has n coordinates (the skipped variables carry an eq factor) or n - k (they do not: E = 1).
        let full = point.num_vars() == n as usize;
        if b.num_vars() != n || c.num_vars() != n || !(full || point.num_vars() == (n - k) as usize)
        {
            return Err(Error::Shape);
        }
        let base = if full { k as usize } else { 0 };
        let size = 1usize.checked_shl(n).ok_or(Error::Shape)?;
        if a.len() > size || b.len() > size || c.len() > size {
            return Err(Error::Length);
        }
        let ns = 1usize << k;
        if extra.len() < ns - 1 {
            return Err(Error::Length);
        }
        let s_inv = inv_denoms(domain)?;
        let mut pts = Vec::with_capacity(2 * ns - 1);
        pts.extend_from_slice(domain);
        pts.extend_from_slice(&extra[..ns - 1]);
        let pts_inv = inv_denoms(&pts)?;
        let master = master_poly(&pts);
        let mut lag = vec![F::ZERO; (ns - 1) * ns];
        let mut q = 0;
        while q < ns - 1 {
            lagrange_at(domain, &s_inv, extra[q], &mut lag[q * ns..(q + 1) * ns]);
            q += 1;
        }
        // E: interpolate eq(r_low, s) over S.
        let mut eq_low = vec![F::ONE; ns];
        if full {
            point.fill(0, k as usize, &mut eq_low)?;
        }
        let master_s = master_poly(domain);
        let mut e_coef = vec![F::ZERO; ns];
        let mut quot = vec![F::ZERO; 2 * ns - 1];
        interpolate(
            domain,
            &eq_low,
            &s_inv,
            &master_s,
            &mut quot[..ns],
            &mut e_coef,
        );
        // The suffix eq, split.
        let ms = (n - k) as usize;
        let l_lo = ms / 2;
        let mut e_lo = vec![F::ZERO; 1 << l_lo];
        let mut e_hi = vec![F::ZERO; 1 << (ms - l_lo)];
        point.fill(base, l_lo, &mut e_lo)?;
        point.fill(base + l_lo, ms - l_lo, &mut e_hi)?;
        let degree = 3 * (ns - 1);
        let rule = Round::domain_sum(domain, degree, None)?;
        let bl = e_lo.len();
        let np = 2 * ns - 1;
        let per = ns
            .checked_mul(bl)
            .and_then(|x| x.checked_mul(3))
            .and_then(|x| x.checked_add(3 * bl + 2 * np))
            .ok_or(Error::Shape)?;
        let slots = if parallel { threads() } else { 1 };
        let total = per.checked_mul(slots).ok_or(Error::Shape)?;
        Ok(Self {
            a,
            b,
            c,
            k,
            domain: domain.to_vec(),
            s_inv,
            lag,
            pts,
            pts_inv,
            master,
            e_coef,
            e_lo,
            e_hi,
            rule,
            parallel,
            slots,
            per,
            scratch: vec![F::ZERO; total],
            vals: vec![F::ZERO; np],
            qc: vec![F::ZERO; np],
            quot,
            msg: vec![F::ZERO; degree + 1],
        })
    }

    /// The number of skipped variables `k`.
    pub fn num_vars(&self) -> u32 {
        self.k
    }
}

impl<F: FieldElement, T: Table<F> + ?Sized> SkipKernel<F> for RsSkip<'_, F, T> {
    type Rule = Round<F>;

    fn rule(&self) -> &Round<F> {
        &self.rule
    }

    fn message(&mut self, out: &mut [F]) -> Result<(), Error> {
        if out.len() != self.rule.message_len() {
            return Err(Error::Length);
        }
        let ns = 1usize << self.k;
        let np = 2 * ns - 1;
        let bl = self.e_lo.len();
        let live = {
            let (x, y, z) = (self.a.len(), self.b.len(), self.c.len());
            let m = if x > y { x } else { y };
            if m > z {
                m
            } else {
                z
            }
        };
        let job = SkipJob {
            a: self.a,
            b: self.b,
            c: self.c,
            ns,
            lag: &self.lag,
            e_lo: &self.e_lo,
            e_hi: &self.e_hi,
            live,
        };
        let slots = self.slots;
        let hn = self.e_hi.len();
        for_slots(
            &mut self.scratch,
            self.per,
            slots,
            self.parallel,
            |s, buf| {
                job.slot(s * hn / slots, (s + 1) * hn / slots, buf);
            },
        );
        let part_at = 3 * ns * bl + 3 * bl + np;
        let mut i = 0;
        while i < np {
            self.vals[i] = F::ZERO;
            i += 1;
        }
        let mut s = 0;
        while s < slots {
            let base = s * self.per + part_at;
            let mut i = 0;
            while i < np {
                self.vals[i] = self.vals[i].add(self.scratch[base + i]);
                i += 1;
            }
            s += 1;
        }
        interpolate(
            &self.pts,
            &self.vals,
            &self.pts_inv,
            &self.master,
            &mut self.quot,
            &mut self.qc,
        );
        // q = E · Q.
        let mut j = 0;
        while j < self.msg.len() {
            self.msg[j] = F::ZERO;
            j += 1;
        }
        let mut i = 0;
        while i < ns {
            let mut j = 0;
            while j < np {
                self.msg[i + j] = self.msg[i + j].add(self.e_coef[i].mul(self.qc[j]));
                j += 1;
            }
            i += 1;
        }
        self.rule.encode_coefficients(&self.msg, out)
    }

    fn weights(&self, challenge: &F, out: &mut [F]) {
        lagrange_at(&self.domain, &self.s_inv, *challenge, out);
    }
}

/// What one slot of the skip pass reads.
struct SkipJob<'j, F, T: ?Sized> {
    a: &'j T,
    b: &'j T,
    c: &'j T,
    ns: usize,
    lag: &'j [F],
    e_lo: &'j [F],
    e_hi: &'j [F],
    live: usize,
}

impl<F: FieldElement, T: Table<F> + ?Sized> SkipJob<'_, F, T> {
    /// Suffix blocks `h0 .. h1` into the slot's partial values of `Q`.
    fn slot(&self, h0: usize, h1: usize, buf: &mut [F]) {
        let ns = self.ns;
        let np = 2 * ns - 1;
        let bl = self.e_lo.len();
        let (ra, rest) = buf.split_at_mut(ns * bl);
        let (rb, rest) = rest.split_at_mut(ns * bl);
        let (rc, rest) = rest.split_at_mut(ns * bl);
        let (fa, rest) = rest.split_at_mut(bl);
        let (fb, rest) = rest.split_at_mut(bl);
        let (fc, rest) = rest.split_at_mut(bl);
        let (inner, part) = rest.split_at_mut(np);
        let mut i = 0;
        while i < np {
            part[i] = F::ZERO;
            i += 1;
        }
        let mut h = h0;
        while h < h1 {
            let y0 = h * bl;
            let first = y0 * ns;
            if first >= self.live {
                break;
            }
            let mut i = 0;
            while i < np {
                inner[i] = F::ZERO;
                i += 1;
            }
            // The points of S: the entries themselves.
            self.a.read(first, ra);
            self.b.read(first, rb);
            self.c.read(first, rc);
            let mut l = 0;
            while l < bl {
                let el = self.e_lo[l];
                let mut s = 0;
                while s < ns {
                    let x = l * ns + s;
                    let g = ra[x].mul(rb[x]).sub(rc[x]);
                    inner[s] = inner[s].add(el.mul(g));
                    s += 1;
                }
                l += 1;
            }
            // The extra points: bind by their Lagrange weights.
            let mut q = 0;
            while q + 1 < ns {
                let w = &self.lag[q * ns..(q + 1) * ns];
                self.a.fold_low(w, y0, fa);
                self.b.fold_low(w, y0, fb);
                self.c.fold_low(w, y0, fc);
                let mut acc = F::ZERO;
                let mut l = 0;
                while l < bl {
                    acc = acc.add(self.e_lo[l].mul(fa[l].mul(fb[l]).sub(fc[l])));
                    l += 1;
                }
                inner[ns + q] = acc;
                q += 1;
            }
            let eh = self.e_hi[h];
            let mut i = 0;
            while i < np {
                part[i] = part[i].add(eh.mul(inner[i]));
                i += 1;
            }
            h += 1;
        }
    }
}
