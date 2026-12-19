//! The pieces of an eq-factored zero-check of `a · b − c` that a caller can
//! drive without [`ZeroCheck`](crate::ZeroCheck): the window pass over
//! tables, the window's round values, and the in-memory round.

use alloc::vec;
use alloc::vec::Vec;

use ark_interop::FieldElement;

use crate::kernels::{odd_pass, Kernels};
use crate::par::{for_slots, for_slots_out, threads};
use crate::table::Table;
use crate::Error;

/// The largest window width.
pub const MAX_WINDOW: u32 = 4;

/// `3^w`.
pub(crate) fn pow3(w: u32) -> usize {
    let mut p = 1;
    let mut i = 0;
    while i < w {
        p *= 3;
        i += 1;
    }
    p
}

/// The base-3 index of the Boolean window point `x` (`w` bits): digit `i`
/// is bit `i` of `x`.
pub(crate) fn base3(x: usize, w: u32) -> usize {
    let mut v = 0;
    let mut p3 = 1;
    let mut i = 0;
    while i < w {
        if (x >> i) & 1 == 1 {
            v += p3;
        }
        p3 *= 3;
        i += 1;
    }
    v
}

/// `log2(len)` if `len` is a power of two.
pub(crate) fn log2_exact(len: usize) -> Option<u32> {
    if len.is_power_of_two() {
        Some(len.trailing_zeros())
    } else {
        None
    }
}

/// One pass over three tables that yields the accumulator of a window of
/// `w` rounds of the eq-factored zero-check of `a · b − c`.
///
/// After `p` variables are bound by weights `prefix` (length `2^p`: the
/// tensor of the skip's weights and of the eq tables of the challenges so
/// far), the window is the next `w` variables and the suffix the `s`
/// variables after it, `p + w + s = n`. For each suffix `y` the pass binds
/// the prefix through [`Table::fold_low`] to get the `2^w` window values of
/// each table, extends `a` and `b` to `{0, 1, ∞}^w` (`∞`: the difference
/// of the values at 1 and 0, the leading coefficient), multiplies, subtracts
/// `c` (whose `∞` values are zero), and adds the result weighted by
/// `eq(r_suffix, y)`:
///
/// `acc[v] = ∑_y eq(r_suffix, y) · (ã(v, y) · b̃(v, y) − c̃(v, y))`,
///
/// `v` in base 3, digit `i` (`0`, `1`, `2` for `∞`) for window variable
/// `i`. The suffix eq is given split, `eq(r_suffix, y) = e_lo[y mod L] ·
/// e_hi[y / L]` with `L = e_lo.len()`, so memory for it is about
/// `2 · 2^(s/2)`.
///
/// Memory: per slot (one slot per thread with `parallel`)
/// `3 · 2^w · block + 4 · 3^w` field elements, allocated in
/// [`new`](Self::new); [`run`](Self::run) does not allocate. Passes: one
/// read of each table per call.
#[derive(Debug)]
pub struct WindowPass<F> {
    max_window: u32,
    block: usize,
    slots: usize,
    per: usize,
    scratch: Vec<F>,
    /// `map[u]`: the base-3 index of the Boolean window point `u`.
    map: Vec<usize>,
    parallel: bool,
}

impl<F: FieldElement> WindowPass<F> {
    /// Buffers for windows of up to `max_window` rounds and suffix blocks of
    /// up to `block` entries (`e_lo.len()`). With `parallel` (and the
    /// feature) four work slots per rayon thread, else one.
    ///
    /// # Errors
    ///
    /// [`Error::Shape`] unless `1 ≤ max_window ≤ 4` and `block ≥ 1`.
    pub fn new(max_window: u32, block: usize, parallel: bool) -> Result<Self, Error> {
        if max_window == 0 || max_window > MAX_WINDOW || block == 0 {
            return Err(Error::Shape);
        }
        let slots = if parallel {
            threads().saturating_mul(4)
        } else {
            1
        };
        let nw = 1usize << max_window;
        let per = nw
            .checked_mul(block)
            .and_then(|x| x.checked_mul(3))
            .and_then(|x| x.checked_add(4 * pow3(max_window)))
            .ok_or(Error::Shape)?;
        let total = per.checked_mul(slots).ok_or(Error::Shape)?;
        let mut map = vec![0usize; nw];
        let mut u = 0;
        while u < nw {
            let mut v = 0;
            let mut p3 = 1;
            let mut i = 0;
            while i < max_window {
                if (u >> i) & 1 == 1 {
                    v += p3;
                }
                p3 *= 3;
                i += 1;
            }
            map[u] = v;
            u += 1;
        }
        Ok(Self {
            max_window,
            block,
            slots,
            per,
            scratch: vec![F::ZERO; total],
            map,
            parallel,
        })
    }

    /// A reused pass must still match the scheduling and scratch dimensions.
    pub(crate) fn matches(&self, w: u32, block: usize, parallel: bool) -> bool {
        self.max_window == w
            && self.block == block
            && self.parallel == parallel
            && self.slots
                == if parallel {
                    threads().saturating_mul(4)
                } else {
                    1
                }
    }

    /// Writes the window accumulator (length `3^w`) to `acc`, with the
    /// portable kernels ([`run_with`](Self::run_with)).
    ///
    /// # Errors
    ///
    /// As for [`run_with`](Self::run_with).
    #[allow(clippy::too_many_arguments)]
    pub fn run<T: Table<F> + ?Sized>(
        &mut self,
        a: &T,
        b: &T,
        c: &T,
        prefix: &[F],
        w: u32,
        e_lo: &[F],
        e_hi: &[F],
        acc: &mut [F],
    ) -> Result<(), Error> {
        self.run_with::<T, crate::Portable>(a, b, c, prefix, w, e_lo, e_hi, acc)
    }

    /// Writes the window accumulator (length `3^w`) to `acc`; the products
    /// of each suffix block go through [`Kernels::window_products`] of `K`.
    ///
    /// # Errors
    ///
    /// [`Error::Shape`] if the tables differ in `num_vars`, `w` is 0 or
    /// above `max_window`, or `prefix`, `e_lo`, `e_hi` are not powers of two
    /// with `p + w + log2(e_lo.len()) + log2(e_hi.len()) = n`;
    /// [`Error::Length`] if `e_lo` is longer than `block`, a table is longer
    /// than `2^n`, or `acc.len() ≠ 3^w`.
    #[allow(clippy::too_many_arguments)]
    pub fn run_with<T: Table<F> + ?Sized, K: Kernels<F>>(
        &mut self,
        a: &T,
        b: &T,
        c: &T,
        prefix: &[F],
        w: u32,
        e_lo: &[F],
        e_hi: &[F],
        acc: &mut [F],
    ) -> Result<(), Error> {
        self.pass::<T, K>([a, b, c], prefix, w, e_lo, e_hi, acc, None)
    }

    /// [`run_with`](Self::run_with), also storing the tables bound by
    /// `prefix`: `out[t][j] = ∑_{x < 2^p} prefix[x] · t.entry(j · 2^p + x)`
    /// for every `j < out[t].len()`, which must be the number of bound
    /// entries that can be nonzero, `⌈t.len() / 2^p⌉`. Those are the tables
    /// of the in-memory phase: a later pass reads them with the window's
    /// challenges as its prefix. The blocks past the stored entries of `a`
    /// or `b` (which add no product) are still read for the tables that
    /// have entries there.
    ///
    /// # Errors
    ///
    /// As for [`run_with`](Self::run_with); [`Error::Length`] if an output
    /// has another length.
    #[allow(clippy::too_many_arguments)]
    pub fn run_store_with<T: Table<F> + ?Sized, K: Kernels<F>>(
        &mut self,
        tables: [&T; 3],
        prefix: &[F],
        w: u32,
        e_lo: &[F],
        e_hi: &[F],
        acc: &mut [F],
        out: [&mut [F]; 3],
    ) -> Result<(), Error> {
        let mut t = 0;
        while t < 3 {
            if out[t].len() != tables[t].len().div_ceil(prefix.len().max(1)) {
                return Err(Error::Length);
            }
            t += 1;
        }
        self.pass::<T, K>(tables, prefix, w, e_lo, e_hi, acc, Some(out))
    }

    #[allow(clippy::too_many_arguments)]
    fn pass<T: Table<F> + ?Sized, K: Kernels<F>>(
        &mut self,
        tables: [&T; 3],
        prefix: &[F],
        w: u32,
        e_lo: &[F],
        e_hi: &[F],
        acc: &mut [F],
        out: Option<[&mut [F]; 3]>,
    ) -> Result<(), Error> {
        let [a, b, c] = tables;
        let n = a.num_vars();
        if b.num_vars() != n || c.num_vars() != n || w == 0 || w > self.max_window {
            return Err(Error::Shape);
        }
        let p = log2_exact(prefix.len()).ok_or(Error::Shape)?;
        let l = log2_exact(e_lo.len()).ok_or(Error::Shape)?;
        let h = log2_exact(e_hi.len()).ok_or(Error::Shape)?;
        if p as u64 + w as u64 + l as u64 + h as u64 != n as u64 {
            return Err(Error::Shape);
        }
        let size = 1usize.checked_shl(n).ok_or(Error::Shape)?;
        if a.len() > size || b.len() > size || c.len() > size {
            return Err(Error::Length);
        }
        let n3 = pow3(w);
        if e_lo.len() > self.block || acc.len() != n3 {
            return Err(Error::Length);
        }
        let store = out.is_some();
        // A block past the stored entries of `a` or of `b` has a zero product.
        let ab_live = if a.len() < b.len() { a.len() } else { b.len() };
        let mut live = if ab_live > c.len() { ab_live } else { c.len() };
        if store {
            // Every stored entry is written.
            let mut t = 0;
            while t < 3 {
                if tables[t].len() > live {
                    live = tables[t].len();
                }
                t += 1;
            }
        }
        let slots = self.slots;
        let per = self.per;
        let map = &self.map[..1usize << w];
        let max_window = self.max_window;
        let block = self.block;
        // The slots share the blocks that hold stored entries; the rest add
        // nothing.
        let span = (1usize << w).saturating_mul(e_lo.len());
        let raw = span.saturating_mul(prefix.len());
        let hl = live.div_ceil(raw);
        let hl = if hl < e_hi.len() { hl } else { e_hi.len() };
        let factors = if w == 3 && prefix.len() == if store { 8 } else { 1 } {
            Factors::of(e_lo)
        } else {
            None
        };
        let job = Job {
            a,
            b,
            c,
            prefix,
            w,
            e_lo,
            e_hi,
            map,
            live,
            ab_live,
            cap: (1usize << max_window) * block,
            cap3: pow3(max_window),
            factors: factors.as_ref(),
        };
        // Slot `s` takes the blocks `[s hl / slots, (s + 1) hl / slots)`.
        let first = |s: usize| s * hl / slots;
        match out {
            None => for_slots(&mut self.scratch, per, slots, self.parallel, |s, buf| {
                job.slot::<K>(first(s), first(s + 1), buf, None);
            }),
            Some(out) => for_slots_out(
                &mut self.scratch,
                per,
                slots,
                self.parallel,
                out,
                |s| first(s) * span,
                |s, buf, out| job.slot::<K>(first(s), first(s + 1), buf, Some(out)),
            ),
        }
        let mut v = 0;
        while v < n3 {
            acc[v] = F::ZERO;
            v += 1;
        }
        let part_at = 3 * (1usize << max_window) * block + 3 * pow3(max_window);
        let mut s = 0;
        while s < slots {
            let part = &self.scratch[s * per + part_at..s * per + part_at + n3];
            let mut v = 0;
            while v < n3 {
                acc[v] = acc[v].add(part[v]);
                v += 1;
            }
            s += 1;
        }
        Ok(())
    }
}

/// The most weights of the middle factor of [`Factors`].
const FACTOR_A: usize = 16;
/// The most weights of the top factor of [`Factors`].
const FACTOR_B: usize = 64;

/// The low suffix weights as a product of three factors:
/// `e_lo[u + 8 v + 8 n_a t] = slot[u] · a[v] · b[t]`, `n_a` weights in `a`
/// and `n_b` in `b`. An eq table has this form.
struct Factors<F> {
    slot: [F; 8],
    a: [F; FACTOR_A],
    b: [F; FACTOR_B],
    na: usize,
    nb: usize,
}

impl<F: FieldElement> Factors<F> {
    /// The factors of `e` (a power of two long), if `e` is such a product:
    /// they are read off `e` and checked against every entry.
    fn of(e: &[F]) -> Option<Self> {
        if e.len() < 8 {
            return None;
        }
        let tiles = e.len() / 8;
        let nb = if tiles < FACTOR_B { tiles } else { FACTOR_B };
        let na = tiles / nb;
        if na > FACTOR_A {
            return None;
        }
        let inv = e[0].inverse()?;
        let mut f = Factors {
            slot: [F::ZERO; 8],
            a: [F::ZERO; FACTOR_A],
            b: [F::ZERO; FACTOR_B],
            na,
            nb,
        };
        let mut i = 0;
        while i < 8 {
            f.slot[i] = e[i];
            i += 1;
        }
        let mut i = 0;
        while i < na {
            f.a[i] = e[8 * i].mul(inv);
            i += 1;
        }
        let mut i = 0;
        while i < nb {
            f.b[i] = e[8 * na * i].mul(inv);
            i += 1;
        }
        let mut s = 0;
        while s < e.len() {
            let ab = f.a[(s / 8) % na].mul(f.b[s / (8 * na)]);
            if f.slot[s % 8].mul(ab) != e[s] {
                return None;
            }
            s += 1;
        }
        Some(f)
    }
}

/// What one slot of a window pass reads.
struct Job<'j, F, T: ?Sized> {
    a: &'j T,
    b: &'j T,
    c: &'j T,
    prefix: &'j [F],
    w: u32,
    e_lo: &'j [F],
    e_hi: &'j [F],
    map: &'j [usize],
    /// The entries past which every table is zero, the product `a · b`
    /// included (with a store: every stored table).
    live: usize,
    /// The entries past which `a` or `b` is zero.
    ab_live: usize,
    /// The capacity of one fold buffer, `2^max_window · block`.
    cap: usize,
    /// `3^max_window`.
    cap3: usize,
    /// `e_lo` as factors, for a pass of width 3 over packed words: the
    /// first (no prefix, nothing stored) or the one that binds three
    /// variables and stores.
    factors: Option<&'j Factors<F>>,
}

impl<F: FieldElement, T: Table<F> + ?Sized> Job<'_, F, T> {
    /// Suffix blocks `h0 .. h1` into the slot's partial accumulator; with
    /// `out`, the bound entries of those blocks (`out[t][0]` is entry
    /// `h0 · span` of table `t`) are stored.
    fn slot<K: Kernels<F>>(
        &self,
        h0: usize,
        h1: usize,
        buf: &mut [F],
        mut out: Option<[&mut [F]; 3]>,
    ) {
        let (fa, rest) = buf.split_at_mut(self.cap);
        let (fb, rest) = rest.split_at_mut(self.cap);
        let (fc, rest) = rest.split_at_mut(self.cap);
        let (_, rest) = rest.split_at_mut(2 * self.cap3);
        let (inner, part) = rest.split_at_mut(self.cap3);
        let fold = [fa, fb, fc];
        let tables = [self.a, self.b, self.c];
        let nw = 1usize << self.w;
        let n3 = pow3(self.w);
        let bl = self.e_lo.len();
        let span = nw * bl;
        let mut v = 0;
        while v < n3 {
            part[v] = F::ZERO;
            v += 1;
        }
        let mut h = h0;
        while h < h1 {
            let j0 = h * span;
            let at = j0.saturating_mul(self.prefix.len());
            if at >= self.live {
                break;
            }
            if let (Some(o), Some(f), Ok(prefix)) =
                (&mut out, self.factors, <&[F; 8]>::try_from(self.prefix))
            {
                // The whole blocks before `ab_live` and inside both outputs
                // from `h` on, bound, stored and multiplied in one call.
                let raw = 8 * span;
                let off = j0 - h0 * span;
                let mut end = if self.ab_live / raw < h1 {
                    self.ab_live / raw
                } else {
                    h1
                };
                let mut t = 0;
                while t < 2 {
                    let room = h + o[t].len().saturating_sub(off) / span;
                    if room < end {
                        end = room;
                    }
                    t += 1;
                }
                if self.w == 3 && at >= self.c.len() && end > h {
                    let (words, n) = ((end - h) * raw, (end - h) * span);
                    if let (Some((a, wa)), Some((b, wb))) = (
                        self.a.weighted_words(at, words),
                        self.b.weighted_words(at, words),
                    ) {
                        if wa == wb {
                            let [oa, ob, _] = o;
                            K::word_window3_store(
                                a,
                                b,
                                wa,
                                prefix,
                                &f.slot,
                                &f.a[..f.na],
                                &f.b[..f.nb],
                                &self.e_hi[h..end],
                                &mut part[..n3],
                                &mut oa[off..off + n],
                                &mut ob[off..off + n],
                            );
                            h = end;
                            continue;
                        }
                    }
                }
            }
            if out.is_none() && self.w == 3 && self.prefix == [F::ONE] && at >= self.c.len() {
                // The whole blocks before `ab_live` from `h` on, in one call.
                let full = self.ab_live / span;
                let end = if full < h1 { full } else { h1 };
                if let (Some(f), true) = (self.factors, end > h) {
                    let words = (end - h) * span;
                    if let (Some((a, wa)), Some((b, wb))) = (
                        self.a.weighted_words(j0, words),
                        self.b.weighted_words(j0, words),
                    ) {
                        if wa == wb {
                            K::word_window3(
                                a,
                                b,
                                wa,
                                &f.slot,
                                &f.a[..f.na],
                                &f.b[..f.nb],
                                &self.e_hi[h..end],
                                &mut part[..n3],
                            );
                            h = end;
                            continue;
                        }
                    }
                }
                if let (Some((a, wa)), Some((b, wb))) = (
                    self.a.weighted_words(j0, span),
                    self.b.weighted_words(j0, span),
                ) {
                    if wa == wb {
                        inner[..n3].fill(F::ZERO);
                        K::weighted_word_products(a, b, wa, self.e_lo, &mut inner[..n3]);
                        let eh = self.e_hi[h];
                        let mut v = 0;
                        while v < n3 {
                            part[v] = part[v].add(eh.mul(inner[v]));
                            v += 1;
                        }
                        h += 1;
                        continue;
                    }
                }
            }
            // Bind the prefix of each table that has entries in this block
            // into its fold buffer (and copy it to the store where there
            // is one); a block past the stored entries of a table folds to
            // zero: past `a`'s or `b`'s the products vanish, past `c`'s its
            // term.
            let mut here = [false; 3];
            let mut t = 0;
            while t < 3 {
                let needed = if t == 2 {
                    at < self.c.len()
                } else {
                    at < self.ab_live || (out.is_some() && at < tables[t].len())
                };
                if needed {
                    here[t] = true;
                    tables[t].fold_low(self.prefix, j0, &mut fold[t][..span]);
                    if let Some(o) = &mut out {
                        let off = j0 - h0 * span;
                        let room = o[t].len().saturating_sub(off);
                        let n = if room < span { room } else { span };
                        K::store_values(&fold[t][..n], &mut o[t][off..off + n]);
                    }
                }
                t += 1;
            }
            let mut v = 0;
            while v < n3 {
                inner[v] = F::ZERO;
                v += 1;
            }
            let ab = at < self.ab_live;
            let c_here = here[2];
            if ab || c_here {
                let [fa, fb, fc] = &fold;
                let (ua, ub, uc) = (&fa[..span], &fb[..span], &fc[..span]);
                if ab {
                    K::window_products(self.w, ua, ub, self.e_lo, &mut inner[..n3]);
                }
                let mut l = 0;
                while c_here && l < bl {
                    let base = l * nw;
                    let el = self.e_lo[l];
                    let mut u = 0;
                    while u < nw {
                        let m = self.map[u];
                        inner[m] = inner[m].sub(el.mul(uc[base + u]));
                        u += 1;
                    }
                    l += 1;
                }
            }
            let eh = self.e_hi[h];
            let mut v = 0;
            while v < n3 {
                part[v] = part[v].add(eh.mul(inner[v]));
                v += 1;
            }
            h += 1;
        }
    }
}

/// Fills the entries of `x` (base 3, `w` digits) that have a digit `2`
/// from those with digits `0`, `1` only: digit `2` of a coordinate is the
/// value at 1 minus the value at 0.
pub(crate) fn extend<F: FieldElement>(x: &mut [F], w: u32) {
    let mut s = 1;
    let mut d = 0;
    while d < w {
        let outer = x.len() / (3 * s);
        let mut hi = 0;
        while hi < outer {
            let mut lo = 0;
            while lo < s {
                let base = hi * 3 * s + lo;
                x[base + 2 * s] = x[base + s].sub(x[base]);
                lo += 1;
            }
            hi += 1;
        }
        s *= 3;
        d += 1;
    }
}

/// `(G(1), G(∞))` of round `i = challenges.len()` of a window, from the
/// window accumulator of [`WindowPass::run`].
///
/// Window variables before `i` are bound to `challenges` (a degree-2
/// polynomial with values `P(0)`, `P(1)` and leading coefficient `P(∞)` is
/// `P(0)(1 − x) + P(1) x + P(∞) x (x − 1)` at `x`); variable `i` is set to
/// `1` or `∞`; variables after `i` are summed over `{0, 1}` with weights
/// `eq(coords[j], ·)`. `coords` are the eq coordinates of the `w` window
/// variables (only those after `i` are used).
///
/// # Errors
///
/// [`Error::Shape`] unless `1 ≤ w ≤ 4` and `challenges.len() < w`;
/// [`Error::Length`] unless `acc.len() = 3^w` and `coords.len() = w`.
pub fn window_round<F: FieldElement>(
    acc: &[F],
    w: u32,
    challenges: &[F],
    coords: &[F],
) -> Result<(F, F), Error> {
    if w == 0 || w > MAX_WINDOW || challenges.len() >= w as usize {
        return Err(Error::Shape);
    }
    if acc.len() != pow3(w) || coords.len() != w as usize {
        return Err(Error::Length);
    }
    let i = challenges.len();
    let mut g1 = F::ZERO;
    let mut ginf = F::ZERO;
    let mut v = 0;
    while v < acc.len() {
        let mut rest = v;
        let mut weight = F::ONE;
        let mut target = 0;
        let mut j = 0;
        let mut keep = true;
        while j < w as usize {
            let d = rest % 3;
            rest /= 3;
            if j < i {
                let x = challenges[j];
                weight = weight.mul(match d {
                    0 => F::ONE.sub(x),
                    1 => x,
                    _ => x.mul(x).sub(x),
                });
            } else if j == i {
                target = d;
                if d == 0 {
                    keep = false;
                }
            } else {
                let r = coords[j];
                match d {
                    0 => weight = weight.mul(F::ONE.sub(r)),
                    1 => weight = weight.mul(r),
                    _ => keep = false,
                }
            }
            j += 1;
        }
        if keep {
            let t = weight.mul(acc[v]);
            if target == 1 {
                g1 = g1.add(t);
            } else {
                ginf = ginf.add(t);
            }
        }
        v += 1;
    }
    Ok((g1, ginf))
}

/// One in-memory eq-factored round of `a · b − c` on field tables:
/// `(G(1), G(∞))` with `G(1) = ∑_k e[k] (a[2k+1] b[2k+1] − c[2k+1])` and
/// `G(∞) = ∑_k e[k] (a[2k+1] − a[2k]) (b[2k+1] − b[2k])`, after binding the
/// lowest variable of each table to `r_prev` in place if given
/// ([`Kernels::eq_round_pass`] for `a`, `b`).
///
/// `e[k]` is the eq weight of pair `k` (the variables after the round's).
/// With `r_prev` the tables hold `4 · e.len()` entries and the bound ones
/// are the first `2 · e.len()`; without, `2 · e.len()`.
///
/// # Errors
///
/// [`Error::Length`] if a table has another length.
pub fn memory_round<F: FieldElement, K: Kernels<F>>(
    a: &mut [F],
    b: &mut [F],
    c: &mut [F],
    e: &[F],
    r_prev: Option<F>,
) -> Result<(F, F), Error> {
    memory_round_with::<F, K>(a, b, c, e, r_prev, true)
}

pub(crate) fn memory_round_with<F: FieldElement, K: Kernels<F>>(
    a: &mut [F],
    b: &mut [F],
    c: &mut [F],
    e: &[F],
    r_prev: Option<F>,
    par: bool,
) -> Result<(F, F), Error> {
    let f = if r_prev.is_some() { 4 } else { 2 };
    let need = e.len().checked_mul(f).ok_or(Error::Length)?;
    if a.len() != need || b.len() != need || c.len() != need {
        return Err(Error::Length);
    }
    let (g1, ginf) = K::eq_round_pass(a, b, e, r_prev);
    let c1 = odd_pass(c, e, r_prev, par);
    Ok((g1.sub(c1), ginf))
}
