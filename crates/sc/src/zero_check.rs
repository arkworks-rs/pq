//! The zero-check prover over [`Table`]s: an optional skip, windows read in
//! passes, then in-memory eq-factored rounds.

use alloc::vec;
use alloc::vec::Vec;
use core::marker::PhantomData;

use ark_interop::FieldElement;

use crate::eq_point::EqPoint;
use crate::gruen::{eq1, eval2, inner_poly, times_eq};
use crate::kernels::{odd_into, odd_pass};
use crate::kernels::{Kernels, Portable};
use crate::par::{fold_low_split, pair_chunks};

/// The `e` entries of a chunk of the materializing pass (`2·` that of each
/// table): two tables of 2^13 GF(2^128) entries are 256 KiB.
const MATERIALIZE_CHUNK: usize = 1 << 12;
use crate::skip::{NoSkip, SkipKernel};
use crate::table::Table;
use crate::window::{pow3, window_round, WindowPass, MAX_WINDOW};
use crate::{Error, Round, StepRule, Strategy, Transcript};

/// How a [`ZeroCheck`] runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZeroCheckConfig {
    /// Rounds per window pass, `1 ..= 4`.
    pub window: u32,
    /// Bytes the three field tables may take once materialized: at the
    /// first window boundary where `3 · 2^m · size_of::<F>() ≤ memory` (`m`
    /// variables left), one pass loads them and the rest are in-memory
    /// rounds. `0` streams every round; `usize::MAX` loads at once.
    pub memory: usize,
    /// Split the passes over rayon's threads (feature `parallel`; ignored
    /// without it). The results do not change.
    pub parallel: bool,
}

/// The rule of a [`ZeroCheck`] step: the skip kernel's rule for the skip
/// step, then [`Round::coefficients`]`(3, Some(1))` (the round polynomial
/// `h` of degree 3 as `c0, c2, c3`; `c1` from the claim `h(0) + h(1)`).
///
/// Both rules are stored; [`is_skip`](Self::is_skip) says which one the
/// step uses. Every method delegates to it.
#[derive(Clone, Debug)]
pub struct ZeroCheckRule<F, R> {
    skip: Option<R>,
    round: Round<F>,
    at_skip: bool,
}

impl<F, R> ZeroCheckRule<F, R> {
    /// Whether this step is the skip.
    pub fn is_skip(&self) -> bool {
        self.at_skip && self.skip.is_some()
    }
}

impl<F: FieldElement, R: StepRule<F, Challenge = F>> StepRule<F> for ZeroCheckRule<F, R> {
    type Challenge = F;

    fn message_len(&self) -> usize {
        match (&self.skip, self.at_skip) {
            (Some(s), true) => s.message_len(),
            _ => self.round.message_len(),
        }
    }

    fn outputs(&self) -> usize {
        match (&self.skip, self.at_skip) {
            (Some(s), true) => s.outputs(),
            _ => self.round.outputs(),
        }
    }

    fn agreement_bound(&self) -> u64 {
        match (&self.skip, self.at_skip) {
            (Some(s), true) => s.agreement_bound(),
            _ => self.round.agreement_bound(),
        }
    }

    fn sample<T: Transcript<F> + ?Sized>(&self, transcript: &mut T) -> Result<F, Error> {
        match (&self.skip, self.at_skip) {
            (Some(s), true) => s.sample(transcript),
            _ => self.round.sample(transcript),
        }
    }

    fn check_row(&self, row: &mut [F]) -> Result<bool, Error> {
        match (&self.skip, self.at_skip) {
            (Some(s), true) => s.check_row(row),
            _ => self.round.check_row(row),
        }
    }

    fn next_rows(&self, challenge: &F, claim_coefs: &mut [F], rows: &mut [F]) -> Result<(), Error> {
        match (&self.skip, self.at_skip) {
            (Some(s), true) => s.next_rows(challenge, claim_coefs, rows),
            _ => self.round.next_rows(challenge, claim_coefs, rows),
        }
    }
}

/// What a [`ZeroCheck`] leaves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroCheckOutput<F> {
    /// `a`, `b`, `c` at the final point: the skipped variables bound by the
    /// skip's weights, the others by the challenges.
    pub values: [F; 3],
    /// The eq factor at the final point: `E(z) · ∏_j eq(r_j, ρ_j)`, `E(z) =
    /// ∑_s w_s eq(r_{0..k}, s)` (one without a skip). The final claim is
    /// `eq · (a · b − c)`.
    pub eq: F,
    /// The challenges, the skip's first.
    pub challenges: Vec<F>,
}

/// Proves `∑_{x ∈ {0,1}^n} eq(r, x) · (a(x) · b(x) − c(x)) = claim` (a
/// zero-check when `claim = 0`) for tables read through [`Table`].
///
/// Steps, variable 0 (bit 0 of an index) first:
///
/// 1. An optional skip ([`SkipKernel`], e.g. [`RsSkip`](crate::RsSkip))
///    that binds the `k` lowest variables in one step under its own rule.
/// 2. Windows of `config.window` rounds. At the start of a window one
///    [`WindowPass`] reads each table once, binding the variables so far by
///    their weights (the skip's, then the eq tables of the challenges)
///    through [`Table::fold_low`]; the window's messages come from its
///    `3^w` accumulator ([`window_round`]).
/// 3. At the first window boundary where the three tables fit
///    `config.memory`, one pass materializes them as field tables; the
///    remaining rounds are in memory ([`memory_round`](crate::memory_round)
///    through the kernels `K`), binding lazily in the next round's pass.
///
/// Every non-skip round has the rule [`Round::coefficients`]`(3, Some(1))`;
/// its message is `h = scale · eq(r_j, Y) · G(Y)` from `G(1)`, `G(∞)` and
/// the claim (as [`eq_round`](crate::eq_round) computes it). The strategy
/// tracks the claim itself: from the constructor's `claim`, then the skip
/// rule's next claim, then `h(ρ)`. Its [`Rule`](Strategy::Rule) is
/// [`ZeroCheckRule`], which dispatches the first step to the skip's rule.
///
/// Memory: the borrowed tables; `2^p` prefix weights, `p` the variables
/// bound when the tables are materialized (`2^n` if never); the window pass
/// buffers; three field tables of `2^m` and an eq table of `2^(m−1)` for the
/// in-memory phase. All allocated in the constructor (the in-memory ones
/// reused from [`ZeroCheckBuffers`] with [`build_in`](Self::build_in));
/// `message` and `bind` do not allocate. Passes over the tables: the skip's (one read plus
/// `2^k − 1` folds), one per window, one to materialize.
///
/// Coordinates of `point` marked fixed have `1 − r_v` inverted in the
/// constructor, the others in their round; the results are the same.
pub struct ZeroCheck<
    'a,
    F: FieldElement,
    T: Table<F> + ?Sized,
    S: SkipKernel<F> = NoSkip,
    K: Kernels<F> = Portable,
> {
    tables: [&'a T; 3],
    n: u32,
    point: EqPoint<F>,
    inv_one_minus: Vec<Option<F>>,
    skip: Option<S>,
    k: u32,
    /// `eq(r_{0..k}, s)`.
    eq_low: Vec<F>,
    /// Whether the skipped variables carry an eq factor (the point has all n coordinates).
    skip_eq: bool,
    /// The skip's weights, kept for [`capture`](Self::capture).
    skip_w: Vec<F>,
    rule: ZeroCheckRule<F, S::Rule>,
    skip_msg: Vec<F>,
    coefs1: Vec<F>,
    rows: Vec<F>,
    claim: F,
    /// The claim divided by `scale`.
    inner: F,
    scale: F,
    /// The last round's `G`.
    g: [F; 3],
    windows: Vec<u32>,
    mem_start: u32,
    steps: usize,
    step: usize,
    pending: bool,
    /// Variables bound so far.
    p: u32,
    /// Prefix weights, `wlen` of them valid.
    wts: Vec<F>,
    wlen: usize,
    win_idx: usize,
    win_start: u32,
    win_i: u32,
    wacc: Vec<F>,
    wch: Vec<F>,
    wpass: Option<WindowPass<F>>,
    e_lo: Vec<F>,
    e_hi: Vec<F>,
    /// The materialized tables (`2^m` entries) and the second buffers
    /// (`2^(m−1)`): a bound round reads one set and writes the other.
    mem: [Vec<F>; 3],
    mem2: [Vec<F>; 3],
    /// Which set holds the current tables (0: `mem`).
    cur: usize,
    /// Whether `c` has stored entries (else it is zero and skipped).
    c_live: bool,
    mem_len: usize,
    e: Vec<F>,
    e_len: usize,
    r_prev: Option<F>,
    materialized: bool,
    challenges: Vec<F>,
    parallel: bool,
    _kernels: PhantomData<K>,
}

impl<'a, F: FieldElement, T: Table<F> + ?Sized> ZeroCheck<'a, F, T> {
    /// A zero-check of `a · b − c` at `point` with no skip and the portable
    /// kernels.
    ///
    /// # Errors
    ///
    /// As for [`build`](Self::build).
    pub fn new(
        a: &'a T,
        b: &'a T,
        c: &'a T,
        point: EqPoint<F>,
        claim: F,
        config: ZeroCheckConfig,
    ) -> Result<Self, Error> {
        Self::build(a, b, c, point, claim, None, config)
    }
}

impl<'a, F: FieldElement, T: Table<F> + ?Sized, S: SkipKernel<F>> ZeroCheck<'a, F, T, S>
where
    S::Rule: StepRule<F, Challenge = F> + Clone,
{
    /// A zero-check with a skip of the `skip_vars` lowest variables and the
    /// portable kernels.
    ///
    /// # Errors
    ///
    /// As for [`build`](Self::build).
    #[allow(clippy::too_many_arguments)]
    pub fn with_skip(
        a: &'a T,
        b: &'a T,
        c: &'a T,
        point: EqPoint<F>,
        claim: F,
        skip: S,
        skip_vars: u32,
        config: ZeroCheckConfig,
    ) -> Result<Self, Error> {
        Self::build(a, b, c, point, claim, Some((skip, skip_vars)), config)
    }
}

/// The buffers of the in-memory phase: three tables of `2^m`, three of
/// `2^(m−1)` and an eq table of `2^(m−1)` (see [`ZeroCheck`]). Hand them
/// from one zero-check to the next with [`ZeroCheck::build_in`] and
/// [`ZeroCheck::finish_in`]: a buffer long enough is reused as it is (every
/// entry the zero-check reads it writes first), a shorter one grows.
/// [`Default`] is empty.
pub struct ZeroCheckBuffers<F> {
    mem: [Vec<F>; 3],
    mem2: [Vec<F>; 3],
    e: Vec<F>,
}

impl<F> Default for ZeroCheckBuffers<F> {
    fn default() -> Self {
        Self {
            mem: [Vec::new(), Vec::new(), Vec::new()],
            mem2: [Vec::new(), Vec::new(), Vec::new()],
            e: Vec::new(),
        }
    }
}

impl<F> core::fmt::Debug for ZeroCheckBuffers<F> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ZeroCheckBuffers")
            .field(
                "mem",
                &[self.mem[0].len(), self.mem[1].len(), self.mem[2].len()],
            )
            .field(
                "mem2",
                &[self.mem2[0].len(), self.mem2[1].len(), self.mem2[2].len()],
            )
            .field("e", &self.e.len())
            .finish()
    }
}

/// `v` with at least `len` entries: kept as it is if long enough, else
/// grown with zeros.
fn at_least<F: FieldElement>(mut v: Vec<F>, len: usize) -> Vec<F> {
    if v.len() < len {
        v.resize(len, F::ZERO);
    }
    v
}

/// `3 · 2^m · size_of::<F>() ≤ memory`.
fn fits<F>(m: u32, memory: usize) -> bool {
    match 1usize
        .checked_shl(m)
        .and_then(|x| x.checked_mul(3))
        .and_then(|x| x.checked_mul(core::mem::size_of::<F>()))
    {
        Some(bytes) => bytes <= memory,
        None => false,
    }
}

impl<'a, F, T, S, K> ZeroCheck<'a, F, T, S, K>
where
    F: FieldElement,
    T: Table<F> + ?Sized,
    S: SkipKernel<F>,
    S::Rule: StepRule<F, Challenge = F> + Clone,
    K: Kernels<F>,
{
    /// A zero-check of `a · b − c` at `point` (`n` coordinates, `n` the
    /// tables' `num_vars`) with claim `claim`, an optional skip
    /// `(kernel, k)` of the `k` lowest variables, and kernels `K`.
    ///
    /// With a skip, `point` may instead have the `n − k` coordinates of the
    /// unskipped variables: the skipped ones then carry no eq factor
    /// (`E(z) = 1`), for a skip whose message is a plain sum over them.
    ///
    /// # Errors
    ///
    /// [`Error::Shape`] if the tables differ in `num_vars`, `point` does not
    /// have `n` coordinates, there is no step (`n = 0` and no skip),
    /// `config.window` is not in `1 ..= 4`, `k` is 0 or above `n`, or the
    /// skip rule has more than one output; [`Error::Length`] if a table is
    /// longer than `2^n`; [`Error::Zero`] if `1 − r_v` is zero for a fixed
    /// coordinate.
    pub fn build(
        a: &'a T,
        b: &'a T,
        c: &'a T,
        point: EqPoint<F>,
        claim: F,
        skip: Option<(S, u32)>,
        config: ZeroCheckConfig,
    ) -> Result<Self, Error> {
        Self::build_in(
            a,
            b,
            c,
            point,
            claim,
            skip,
            config,
            ZeroCheckBuffers::default(),
        )
    }

    /// As [`build`](Self::build), with the in-memory phase in `buffers`
    /// (from an earlier [`finish_in`](Self::finish_in), or empty): no
    /// allocation for a buffer that is long enough.
    ///
    /// # Errors
    ///
    /// As for [`build`](Self::build).
    #[allow(clippy::too_many_arguments)]
    pub fn build_in(
        a: &'a T,
        b: &'a T,
        c: &'a T,
        point: EqPoint<F>,
        claim: F,
        skip: Option<(S, u32)>,
        config: ZeroCheckConfig,
        buffers: ZeroCheckBuffers<F>,
    ) -> Result<Self, Error> {
        let n = a.num_vars();
        // With a skip of k variables the point may leave them out (n - k coordinates): the skipped variables then carry
        // no eq factor (E(z) = 1), for a skip whose message is a plain sum over them.
        let k_skip = match &skip {
            Some((_, k)) => *k,
            None => 0,
        };
        let skip_eq = point.num_vars() == n as usize;
        if b.num_vars() != n
            || c.num_vars() != n
            || !(skip_eq
                || (k_skip > 0 && k_skip <= n && point.num_vars() == (n - k_skip) as usize))
        {
            return Err(Error::Shape);
        }
        let point = if skip_eq {
            point
        } else {
            let mut coords = vec![F::ZERO; k_skip as usize];
            let mut fixed = vec![false; k_skip as usize];
            coords.extend_from_slice(point.coords());
            fixed.extend_from_slice(point.fixed());
            EqPoint::new(coords, fixed)?
        };
        if config.window == 0 || config.window > MAX_WINDOW {
            return Err(Error::Shape);
        }
        let size = 1usize.checked_shl(n).ok_or(Error::Shape)?;
        if n >= usize::BITS - 2 {
            return Err(Error::Shape);
        }
        if a.len() > size || b.len() > size || c.len() > size {
            return Err(Error::Length);
        }
        let (skip, k) = match skip {
            Some((s, k)) => {
                if k == 0 || k > n || k > 20 {
                    return Err(Error::Shape);
                }
                (Some(s), k)
            }
            None => (None, 0),
        };
        let steps = usize::from(skip.is_some()) + (n - k) as usize;
        if steps == 0 {
            return Err(Error::Shape);
        }
        let mut inv_one_minus = vec![None; n as usize];
        let mut v = 0;
        while v < n as usize {
            if point.fixed()[v] {
                let inv = F::ONE.sub(point.coords()[v]).inverse();
                inv_one_minus[v] = Some(inv.ok_or(Error::Zero)?);
            }
            v += 1;
        }
        // The schedule: windows until the tables fit, then memory.
        let mut windows = Vec::new();
        let mut p = k;
        let mut wmax = 1;
        let mut block = 1usize;
        let mut hi_max = 1usize;
        while p < n && !fits::<F>(n - p, config.memory) {
            let w = if config.window < n - p {
                config.window
            } else {
                n - p
            };
            let ms = n - p - w;
            let l_lo = ms / 2;
            if (1usize << l_lo) > block {
                block = 1 << l_lo;
            }
            if (1usize << (ms - l_lo)) > hi_max {
                hi_max = 1 << (ms - l_lo);
            }
            if w > wmax {
                wmax = w;
            }
            windows.push(w);
            p += w;
        }
        let mem_start = p;
        let wpass = if windows.is_empty() {
            None
        } else {
            Some(WindowPass::new(wmax, block, config.parallel)?)
        };
        let ns = 1usize << k;
        let mut eq_low = vec![F::ZERO; if skip.is_some() { ns } else { 0 }];
        if skip.is_some() && skip_eq {
            point.fill(0, k as usize, &mut eq_low)?;
        }
        let (rule, msg_len) = match &skip {
            Some(s) => {
                let r = s.rule().clone();
                if r.outputs() != 1 {
                    return Err(Error::Shape);
                }
                let len = r.message_len();
                (Some(r), len)
            }
            None => (None, 0),
        };
        let round = Round::coefficients(3, Some(1))?;
        let m = (n - mem_start) as usize;
        let c_live = !c.is_empty();
        let ZeroCheckBuffers { mem, mem2, e } = buffers;
        let (mem, mem2, e) = if mem_start < n {
            let cm = if c_live { 1 << m } else { 0 };
            let [m0, m1, m2] = mem;
            let [h0, h1, h2] = mem2;
            (
                [at_least(m0, 1 << m), at_least(m1, 1 << m), at_least(m2, cm)],
                [
                    at_least(h0, 1 << (m - 1)),
                    at_least(h1, 1 << (m - 1)),
                    at_least(h2, cm / 2),
                ],
                at_least(e, 1 << (m - 1)),
            )
        } else {
            (mem, mem2, e)
        };
        let mut wts = vec![F::ZERO; 1usize << mem_start];
        wts[0] = F::ONE;
        Ok(Self {
            tables: [a, b, c],
            n,
            point,
            inv_one_minus,
            k,
            eq_low,
            skip_eq,
            skip_w: vec![F::ZERO; if skip.is_some() { ns } else { 0 }],
            rule: ZeroCheckRule {
                at_skip: rule.is_some(),
                skip: rule,
                round,
            },
            skip,
            skip_msg: vec![F::ZERO; msg_len],
            coefs1: vec![F::ZERO; 1],
            rows: vec![F::ZERO; msg_len],
            claim,
            inner: claim,
            scale: F::ONE,
            g: [F::ZERO; 3],
            windows,
            mem_start,
            steps,
            step: 0,
            pending: false,
            p: 0,
            wts,
            wlen: 1,
            win_idx: 0,
            win_start: 0,
            win_i: 0,
            wacc: vec![F::ZERO; pow3(wmax)],
            wch: vec![F::ZERO; wmax as usize],
            wpass,
            e_lo: vec![F::ZERO; block],
            e_hi: vec![F::ZERO; hi_max],
            mem,
            mem2,
            cur: 0,
            c_live,
            mem_len: 0,
            e,
            e_len: 0,
            r_prev: None,
            materialized: false,
            challenges: Vec::with_capacity(steps),
            parallel: config.parallel,
            _kernels: PhantomData,
        })
    }

    /// The number of variables the skip binds (0 without one).
    pub fn skip_vars(&self) -> u32 {
        self.k
    }

    /// The window widths, in order, and the number of variables bound when
    /// the tables are materialized (`n` if never).
    pub fn schedule(&self) -> (&[u32], u32) {
        (&self.windows, self.mem_start)
    }

    /// Binds table `table` (0, 1, 2 for `a`, `b`, `c`) by the skip's
    /// weights (if there is a skip) and by `weights_high` over the high
    /// variables: `out[i] = ∑_h weights_high[h] · f^(z, i + 2^k_low · h)`,
    /// `f^(z, y) = ∑_s w_s f(s + 2^k y)`, for `i < out.len()`. Variables
    /// bound by later rounds are not applied. Without a skip this is
    /// [`fold_high`](crate::fold_high) on the table. Allocates a buffer of
    /// `out.len()` with a skip.
    ///
    /// # Errors
    ///
    /// [`Error::Sequence`] before the skip is bound; [`Error::Shape`] for a
    /// table index above 2; [`Error::Length`] if `out` is longer than
    /// `2^k_low`.
    pub fn capture(
        &self,
        table: usize,
        k_low: u32,
        weights_high: &[F],
        out: &mut [F],
    ) -> Result<(), Error> {
        if table > 2 {
            return Err(Error::Shape);
        }
        if let Some(cap) = 1usize.checked_shl(k_low) {
            if out.len() > cap {
                return Err(Error::Length);
            }
        }
        let t = self.tables[table];
        if self.skip.is_none() {
            t.fold_high(k_low, weights_high, out);
            return Ok(());
        }
        if self.step == 0 {
            return Err(Error::Sequence);
        }
        let stride = 1usize.checked_shl(k_low).ok_or(Error::Length)?;
        let mut tmp = vec![F::ZERO; out.len()];
        let mut i = 0;
        while i < out.len() {
            out[i] = F::ZERO;
            i += 1;
        }
        let mut h = 0;
        while h < weights_high.len() {
            t.fold_low(&self.skip_w, h.saturating_mul(stride), &mut tmp);
            let w = weights_high[h];
            let mut i = 0;
            while i < out.len() {
                out[i] = out[i].add(w.mul(tmp[i]));
                i += 1;
            }
            h += 1;
        }
        Ok(())
    }

    /// `(G(1), G(∞))` of the current round, from a window accumulator.
    fn window_values(&mut self) -> Result<(F, F), Error> {
        if self.win_i == 0 {
            let w = self.windows[self.win_idx];
            self.win_start = self.p;
            let s0 = (self.p + w) as usize;
            let ms = self.n as usize - s0;
            let l_lo = ms / 2;
            let lo_len = 1usize << l_lo;
            let hi_len = 1usize << (ms - l_lo);
            self.point.fill(s0, l_lo, &mut self.e_lo[..lo_len])?;
            self.point
                .fill(s0 + l_lo, ms - l_lo, &mut self.e_hi[..hi_len])?;
            let pass = self.wpass.as_mut().ok_or(Error::Sequence)?;
            let [a, b, c] = self.tables;
            pass.run_with::<T, K>(
                a,
                b,
                c,
                &self.wts[..self.wlen],
                w,
                &self.e_lo[..lo_len],
                &self.e_hi[..hi_len],
                &mut self.wacc[..pow3(w)],
            )?;
        }
        let w = self.windows[self.win_idx];
        let s = self.win_start as usize;
        window_round(
            &self.wacc[..pow3(w)],
            w,
            &self.wch[..self.win_i as usize],
            &self.point.coords()[s..s + w as usize],
        )
    }

    /// `(G(1), G(∞))` of the current round, in memory.
    fn memory_values(&mut self) -> Result<(F, F), Error> {
        let m = (self.n - self.p) as usize;
        let ntab = if self.c_live { 3 } else { 2 };
        if !self.materialized {
            // Materialize and take this round's sums chunk by chunk, each
            // chunk of `a` and `b` summed while it is in cache.
            let len = 1usize << m;
            self.e_len = len / 2;
            self.point
                .fill(self.p as usize + 1, m - 1, &mut self.e[..self.e_len])?;
            let [ta, tb, tc] = self.tables;
            let wts = &self.wts[..self.wlen];
            let e = &self.e[..self.e_len];
            let par = self.parallel;
            let [ma, mb, mc] = &mut self.mem;
            let (g1, ginf) = pair_chunks(
                &mut ma[..len],
                &mut mb[..len],
                e,
                MATERIALIZE_CHUNK,
                par,
                |i, xa, xb, ec| {
                    let start = 2 * i * MATERIALIZE_CHUNK;
                    ta.fold_low(wts, start, xa);
                    tb.fold_low(wts, start, xb);
                    K::eq_round_pass(xa, xb, ec, None)
                },
            );
            let c1 = if ntab == 3 {
                fold_low_split(tc, wts, 0, &mut mc[..len], par);
                odd_pass(&mut mc[..len], e, None, par)
            } else {
                F::ZERO
            };
            self.mem_len = len;
            self.materialized = true;
            self.cur = 0;
            self.r_prev = None;
            return Ok((g1.sub(c1), ginf));
        } else {
            // Drop the variable just bound from the eq table: the two
            // weights of a coordinate sum to one.
            let half = self.e_len / 2;
            let mut i = 0;
            while i < half {
                self.e[i] = self.e[2 * i].add(self.e[2 * i + 1]);
                i += 1;
            }
            self.e_len = half;
        }
        let len = self.mem_len;
        let e = &self.e[..self.e_len];
        let par = self.parallel;
        let (g1, ginf, c1) = match self.r_prev.take() {
            None => {
                let [ma, mb, mc] = &mut self.mem;
                let (g1, ginf) = K::eq_round_pass(&mut ma[..len], &mut mb[..len], e, None);
                let c1 = if self.c_live {
                    odd_pass(&mut mc[..len], e, None, par)
                } else {
                    F::ZERO
                };
                (g1, ginf, c1)
            }
            Some(r) => {
                // `len = 4 · e.len()`: bind from the current set into the other.
                if len != 4 * e.len() {
                    return Err(Error::Sequence);
                }
                let half = len / 2;
                let (src, dst) = if self.cur == 0 {
                    (&self.mem, &mut self.mem2)
                } else {
                    (&self.mem2, &mut self.mem)
                };
                let [da, db, dc] = dst;
                let (g1, ginf) = K::eq_round_into(
                    &src[0][..len],
                    &src[1][..len],
                    e,
                    r,
                    &mut da[..half],
                    &mut db[..half],
                );
                let c1 = if self.c_live {
                    odd_into(&src[2][..len], e, r, &mut dc[..half], par)
                } else {
                    F::ZERO
                };
                self.cur ^= 1;
                (g1, ginf, c1)
            }
        };
        self.mem_len = 2 * self.e_len;
        Ok((g1.sub(c1), ginf))
    }
}

impl<F, T, S, K> core::fmt::Debug for ZeroCheck<'_, F, T, S, K>
where
    F: FieldElement + core::fmt::Debug,
    T: Table<F> + ?Sized,
    S: SkipKernel<F>,
    K: Kernels<F>,
{
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ZeroCheck")
            .field("num_vars", &self.n)
            .field("skip_vars", &self.k)
            .field("windows", &self.windows)
            .field("mem_start", &self.mem_start)
            .field("step", &self.step)
            .field("pending", &self.pending)
            .finish_non_exhaustive()
    }
}

impl<F, T, S, K> Strategy<F> for ZeroCheck<'_, F, T, S, K>
where
    F: FieldElement,
    T: Table<F> + ?Sized,
    S: SkipKernel<F>,
    S::Rule: StepRule<F, Challenge = F> + Clone,
    K: Kernels<F>,
{
    type Rule = ZeroCheckRule<F, S::Rule>;
    type Output = ZeroCheckOutput<F>;

    fn steps(&self) -> usize {
        self.steps
    }

    fn rule(&self) -> &Self::Rule {
        &self.rule
    }

    fn message(&mut self, out: &mut [F]) -> Result<(), Error> {
        if self.pending || self.step >= self.steps {
            return Err(Error::Sequence);
        }
        if out.len() != self.rule.message_len() {
            return Err(Error::Length);
        }
        if self.rule.is_skip() {
            let s = self.skip.as_mut().ok_or(Error::Sequence)?;
            s.message(out)?;
            let mut i = 0;
            while i < out.len() {
                self.skip_msg[i] = out[i];
                i += 1;
            }
            self.pending = true;
            return Ok(());
        }
        let v = self.p as usize;
        let (g1, ginf) = if self.p < self.mem_start {
            self.window_values()?
        } else {
            self.memory_values()?
        };
        let r = self.point.coords()[v];
        let inv = match self.inv_one_minus[v] {
            Some(x) => x,
            None => F::ONE.sub(r).inverse().ok_or(Error::Zero)?,
        };
        self.g = inner_poly(self.inner, r, inv, g1, ginf);
        let h = times_eq(self.scale, r, self.g);
        self.rule.round.encode_coefficients(&h, out)?;
        self.pending = true;
        Ok(())
    }

    fn bind(&mut self, challenge: &F) -> Result<(), Error> {
        if !self.pending {
            return Err(Error::Sequence);
        }
        let ch = *challenge;
        if self.rule.is_skip() {
            let rule = self.rule.skip.as_ref().ok_or(Error::Sequence)?;
            rule.next_rows(&ch, &mut self.coefs1, &mut self.rows)?;
            let mut next = self.coefs1[0].mul(self.claim);
            let mut i = 0;
            while i < self.rows.len() {
                next = next.add(self.rows[i].mul(self.skip_msg[i]));
                i += 1;
            }
            let s = self.skip.as_ref().ok_or(Error::Sequence)?;
            let ns = 1usize << self.k;
            s.weights(&ch, &mut self.wts[..ns]);
            self.wlen = ns;
            let mut ez = F::ZERO;
            let mut i = 0;
            while i < ns {
                self.skip_w[i] = self.wts[i];
                if self.skip_eq {
                    ez = ez.add(self.wts[i].mul(self.eq_low[i]));
                }
                i += 1;
            }
            if !self.skip_eq {
                ez = F::ONE;
            }
            self.inner = next.mul(ez.inverse().ok_or(Error::Zero)?);
            self.scale = ez;
            self.p = self.k;
            self.rule.at_skip = false;
        } else {
            let v = self.p as usize;
            let r = self.point.coords()[v];
            self.inner = eval2(self.g, ch);
            self.scale = self.scale.mul(eq1(r, ch));
            if self.p < self.mem_start {
                self.wch[self.win_i as usize] = ch;
                let one_minus = F::ONE.sub(ch);
                let len = self.wlen;
                let mut i = 0;
                while i < len {
                    self.wts[len + i] = self.wts[i].mul(ch);
                    self.wts[i] = self.wts[i].mul(one_minus);
                    i += 1;
                }
                self.wlen = 2 * len;
                self.win_i += 1;
                if self.win_i == self.windows[self.win_idx] {
                    self.win_i = 0;
                    self.win_idx += 1;
                }
            } else {
                self.r_prev = Some(ch);
            }
            self.p += 1;
        }
        self.challenges.push(ch);
        self.step += 1;
        self.pending = false;
        Ok(())
    }

    fn finish(self) -> Result<ZeroCheckOutput<F>, Error> {
        self.finish_in().map(|(out, _)| out)
    }
}

impl<F, T, S, K> ZeroCheck<'_, F, T, S, K>
where
    F: FieldElement,
    T: Table<F> + ?Sized,
    S: SkipKernel<F>,
    S::Rule: StepRule<F, Challenge = F> + Clone,
    K: Kernels<F>,
{
    /// As [`Strategy::finish`], also returning the in-memory buffers for
    /// the next [`build_in`](Self::build_in).
    ///
    /// # Errors
    ///
    /// [`Error::Sequence`] before every step has been bound.
    pub fn finish_in(self) -> Result<(ZeroCheckOutput<F>, ZeroCheckBuffers<F>), Error> {
        if self.pending || self.step != self.steps {
            return Err(Error::Sequence);
        }
        let mut values = [F::ZERO; 3];
        if self.materialized {
            let r = self.r_prev.ok_or(Error::Sequence)?;
            let set = if self.cur == 0 { &self.mem } else { &self.mem2 };
            let ntab = if self.c_live { 3 } else { 2 };
            let mut t = 0;
            while t < ntab {
                let x0 = set[t][0];
                let x1 = set[t][1];
                values[t] = x0.add(r.mul(x1.sub(x0)));
                t += 1;
            }
        } else {
            let mut t = 0;
            while t < 3 {
                self.tables[t].fold_low(&self.wts[..self.wlen], 0, &mut values[t..t + 1]);
                t += 1;
            }
        }
        Ok((
            ZeroCheckOutput {
                values,
                eq: self.scale,
                challenges: self.challenges,
            },
            ZeroCheckBuffers {
                mem: self.mem,
                mem2: self.mem2,
                e: self.e,
            },
        ))
    }
}
