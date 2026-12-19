//! The zero-check prover over [`Table`]s: an optional skip, windows read in
//! passes, then in-memory eq-factored rounds.

use alloc::vec;
use alloc::vec::Vec;
use core::marker::PhantomData;

use ark_interop::FieldElement;

use crate::eq_point::EqPoint;
use crate::gruen::{eq1, eval2, inner_poly, times_eq};
use crate::kernels::{Kernels, Mem, Portable};
use crate::skip::{NoSkip, SkipKernel};
use crate::table::Table;
use crate::window::{pow3, window_round, WindowPass, MAX_WINDOW};
use crate::{Error, Round, StepRule, Strategy, Transcript};

/// How a [`ZeroCheck`] runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZeroCheckConfig {
    /// Rounds per window pass, `1 ..= 4`.
    pub window: u32,
    /// Bytes the three field tables may take once stored: from the first
    /// window boundary where `3 · 2^m · size_of::<F>() ≤ memory` (`m`
    /// variables left) on, each window pass also stores the tables bound
    /// so far, and the next pass reads those instead of the input tables.
    /// `0` reads the input tables in every pass; `usize::MAX` stores from
    /// the first.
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
/// 3. From the first window boundary where the three tables fit
///    `config.memory` on, each window pass also stores the tables bound up
///    to the window's start as field tables
///    ([`WindowPass::run_store_with`]), and the next pass reads those,
///    binding the previous window's variables by the eq table of its
///    challenges ([`Kernels::fold_values`] of `K`). Each pass thus reads
///    tables `2^w` times shorter than the one before.
///
/// Every non-skip round has the rule [`Round::coefficients`]`(3, Some(1))`;
/// its message is `h = scale · eq(r_j, Y) · G(Y)` from `G(1)`, `G(∞)` and
/// the claim (as [`eq_round`](crate::eq_round) computes it). The strategy
/// tracks the claim itself: from the constructor's `claim`, then the skip
/// rule's next claim, then `h(ρ)`. Its [`Rule`](Strategy::Rule) is
/// [`ZeroCheckRule`], which dispatches the first step to the skip's rule.
///
/// Memory: the borrowed tables; `2^p` prefix weights, `p` the variables
/// bound when the tables are first stored (`2^n` if never); the window pass
/// buffers; the stored tables, at most `⌈len / 2^p⌉` entries of each table
/// and `2^w` times fewer for the second set (the sets alternate). All
/// allocated in the constructor (the stored ones reused from
/// [`ZeroCheckBuffers`] with [`build_in`](Self::build_in)); `message` and
/// `bind` do not allocate. Passes: the skip's (one read plus `2^k − 1`
/// folds), then one per window, over the input tables until they are
/// stored and over the stored ones after.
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
    /// The stored tables, two sets: a pass reads one and writes the other.
    mem: [Vec<F>; 3],
    mem2: [Vec<F>; 3],
    /// Which set holds the current tables (0: `mem`).
    cur: usize,
    /// The entries of each current stored table.
    mem_lens: [usize; 3],
    /// The variables bound in the current stored tables.
    level: u32,
    /// Whether the tables have been stored.
    stored: bool,
    challenges: Vec<F>,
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

/// The window scratch space and the buffers of the stored tables: two sets of three (see
/// [`ZeroCheck`]). Hand them
/// from one zero-check to the next with [`ZeroCheck::build_in`] and
/// [`ZeroCheck::finish_in`]: a buffer long enough is reused as it is (every
/// entry the zero-check reads it writes first), a shorter one grows.
/// [`Default`] is empty.
pub struct ZeroCheckBuffers<F> {
    wpass: Option<WindowPass<F>>,
    mem: [Vec<F>; 3],
    mem2: [Vec<F>; 3],
}

impl<F> Default for ZeroCheckBuffers<F> {
    fn default() -> Self {
        Self {
            wpass: None,
            mem: [Vec::new(), Vec::new(), Vec::new()],
            mem2: [Vec::new(), Vec::new(), Vec::new()],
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
        // The schedule: windows to the end; the tables are stored from the
        // first boundary where they fit.
        let mut windows = Vec::new();
        let mut p = k;
        let mut wmax = 1;
        let mut block = 1usize;
        let mut hi_max = 1usize;
        let mut mem_start = n;
        while p < n {
            if mem_start == n && fits::<F>(n - p, config.memory) {
                mem_start = p;
            }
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
        let ZeroCheckBuffers { mem, mem2, wpass } = buffers;
        let wpass = if windows.is_empty() {
            None
        } else {
            match wpass {
                Some(pass) if pass.matches(wmax, block, config.parallel) => Some(pass),
                _ => Some(WindowPass::new(wmax, block, config.parallel)?),
            }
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
        let (mem, mem2) = if mem_start < n {
            // The first stored set, and the second (a window shorter).
            let mut i = 0;
            let mut at = k;
            while at < mem_start {
                at += windows[i];
                i += 1;
            }
            let w1 = windows[i];
            let first = |t: &T| t.len().div_ceil(1usize << mem_start);
            let second = |t: &T| first(t).div_ceil(1usize << w1);
            let [m0, m1, m2] = mem;
            let [h0, h1, h2] = mem2;
            (
                [
                    at_least(m0, first(a)),
                    at_least(m1, first(b)),
                    at_least(m2, first(c)),
                ],
                [
                    at_least(h0, second(a)),
                    at_least(h1, second(b)),
                    at_least(h2, second(c)),
                ],
            )
        } else {
            (mem, mem2)
        };
        let wcap = if mem_start < n {
            core::cmp::max(1usize << mem_start, 1usize << wmax)
        } else {
            1usize << n
        };
        let mut wts = vec![F::ZERO; wcap];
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
            mem_lens: [0; 3],
            level: 0,
            stored: false,
            challenges: Vec::with_capacity(steps),
            _kernels: PhantomData,
        })
    }

    /// The number of variables the skip binds (0 without one).
    pub fn skip_vars(&self) -> u32 {
        self.k
    }

    /// The window widths, in order, and the number of variables bound when
    /// the tables are first stored (`n` if never).
    pub fn schedule(&self) -> (&[u32], u32) {
        (&self.windows, self.mem_start)
    }

    /// The current stored tables, once the first stored pass has run: the
    /// number of variables bound in them and the entries of `a`, `b`, `c`
    /// (`⌈len / 2^level⌉` each; the entries past them are zero). A window's
    /// pass stores the tables bound up to the window's start, so through the
    /// rounds of a window `level` is the variables bound before it.
    pub fn stored(&self) -> Option<(u32, [&[F]; 3])> {
        if !self.stored {
            return None;
        }
        let set = if self.cur == 0 { &self.mem } else { &self.mem2 };
        let l = self.mem_lens;
        Some((
            self.level,
            [&set[0][..l[0]], &set[1][..l[1]], &set[2][..l[2]]],
        ))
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
            let prefix = &self.wts[..self.wlen];
            let (e_lo, e_hi) = (&self.e_lo[..lo_len], &self.e_hi[..hi_len]);
            let acc = &mut self.wacc[..pow3(w)];
            if self.p < self.mem_start {
                let [a, b, c] = self.tables;
                pass.run_with::<T, K>(a, b, c, prefix, w, e_lo, e_hi, acc)?;
            } else if !self.stored {
                // The first stored set: the input tables bound so far.
                let [a, b, c] = self.tables;
                let lens = [
                    a.len().div_ceil(prefix.len()),
                    b.len().div_ceil(prefix.len()),
                    c.len().div_ceil(prefix.len()),
                ];
                let [m0, m1, m2] = &mut self.mem;
                pass.run_store_with::<T, K>(
                    self.tables,
                    prefix,
                    w,
                    e_lo,
                    e_hi,
                    acc,
                    [&mut m0[..lens[0]], &mut m1[..lens[1]], &mut m2[..lens[2]]],
                )?;
                self.mem_lens = lens;
                self.cur = 0;
                self.stored = true;
                self.level = self.p;
            } else {
                // The stored set bound by the previous window, into the other.
                let (src, dst) = if self.cur == 0 {
                    (&self.mem, &mut self.mem2)
                } else {
                    (&self.mem2, &mut self.mem)
                };
                let nv = self.n - self.level;
                let ml = self.mem_lens;
                let tab = |t: usize| Mem::<F, K> {
                    values: &src[t][..ml[t]],
                    n: nv,
                    _kernels: PhantomData,
                };
                let (ta, tb, tc) = (tab(0), tab(1), tab(2));
                let lens = [
                    ml[0].div_ceil(prefix.len()),
                    ml[1].div_ceil(prefix.len()),
                    ml[2].div_ceil(prefix.len()),
                ];
                let [d0, d1, d2] = dst;
                pass.run_store_with::<Mem<'_, F, K>, K>(
                    [&ta, &tb, &tc],
                    prefix,
                    w,
                    e_lo,
                    e_hi,
                    acc,
                    [&mut d0[..lens[0]], &mut d1[..lens[1]], &mut d2[..lens[2]]],
                )?;
                self.mem_lens = lens;
                self.cur ^= 1;
                self.level = self.p;
            }
            if self.stored {
                // The next pass binds only this window's variables.
                self.wts[0] = F::ONE;
                self.wlen = 1;
            }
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
        let (g1, ginf) = self.window_values()?;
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
        if self.stored {
            // The last window's variables, bound by its eq table.
            let set = if self.cur == 0 { &self.mem } else { &self.mem2 };
            let mut t = 0;
            while t < 3 {
                let mut v = F::ZERO;
                let mut i = 0;
                while i < self.wlen && i < self.mem_lens[t] {
                    v = v.add(self.wts[i].mul(set[t][i]));
                    i += 1;
                }
                values[t] = v;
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
                wpass: self.wpass,
                mem: self.mem,
                mem2: self.mem2,
            },
        ))
    }
}
