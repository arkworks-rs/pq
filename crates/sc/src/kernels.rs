//! The inner loops of the zero-check passes as a swappable set, and the
//! portable implementation of each.

use ark_interop::FieldElement;

/// The inner loops a zero-check prover spends its time in. A strategy takes
/// the set as a type parameter (default [`Portable`]); a field with faster
/// code for some of them (GF(2^128) on AVX-512, for one) supplies its own
/// set. Every implementation must give the same results as [`Portable`].
///
/// Entries are read LSB-first: bit `i` of a packed table is bit `i % 64` of
/// word `i / 64`; a bit past the end of `words` is zero.
pub trait Kernels<F> {
    /// `out[j] = ∑_{c < 2^k} weights[c] · bit(j · 2^k + c)`: binds the `k`
    /// lowest variables of a bit table by `weights` (length `2^k`), the
    /// table read from bit 0 of `words`.
    fn fold_low_bits(words: &[u64], k: u32, weights: &[F], out: &mut [F]);

    /// `out[i] = ∑_h weights_high[h] · bit(h · 2^k_low + i)` for
    /// `i < out.len()` (at most `2^k_low`): binds the high variables of a
    /// bit table by `weights_high`. Overwrites `out`.
    fn fold_high_bits(words: &[u64], k_low: u32, weights_high: &[F], out: &mut [F]);

    /// One in-memory eq-factored round of `a · b`. With `r_prev`, first
    /// binds the lowest variable of `a` and `b` in place:
    /// `a[k] = a[2k] + r_prev · (a[2k+1] − a[2k])` for `k < 2 · e.len()`,
    /// the same for `b`. Then, over the pairs `k < e.len()` of the (bound)
    /// tables, returns
    /// `(∑_k e[k] a[2k+1] b[2k+1], ∑_k e[k] (a[2k+1] − a[2k]) (b[2k+1] − b[2k]))`,
    /// the round's `G(1)` and `G(∞)`.
    ///
    /// `a` and `b` hold `4 · e.len()` entries with `r_prev`, `2 · e.len()`
    /// without; pairs that do not fit are left out.
    fn eq_round_pass(a: &mut [F], b: &mut [F], e: &[F], r_prev: Option<F>) -> (F, F);

    /// [`eq_round_pass`](Self::eq_round_pass) with a binding, out of
    /// place: binds the lowest variable of `a` and `b` (`4 · e.len()`
    /// entries each) to `r` into `out_a`, `out_b` (`2 · e.len()` entries
    /// each), `out_a[k] = a[2k] + r · (a[2k+1] − a[2k])`, and returns
    /// `(G(1), G(∞))` over the pairs of the outputs. The inputs are not
    /// changed, so a split pass needs no compaction.
    ///
    /// The provided version is the portable one (split over rayon's threads
    /// with the `parallel` feature when long). Pairs that do not fit every
    /// slice are left out.
    fn eq_round_into(a: &[F], b: &[F], e: &[F], r: F, out_a: &mut [F], out_b: &mut [F]) -> (F, F)
    where
        F: FieldElement,
    {
        let mut m = e.len();
        let fits = [a.len() / 4, b.len() / 4, out_a.len() / 2, out_b.len() / 2];
        let mut i = 0;
        while i < 4 {
            if fits[i] < m {
                m = fits[i];
            }
            i += 1;
        }
        ab_into(
            &a[..4 * m],
            &b[..4 * m],
            &e[..m],
            r,
            &mut out_a[..2 * m],
            &mut out_b[..2 * m],
            true,
        )
    }

    /// `out[j] = ∑_{c < 2^k} weights[c] · src[j · 2^k + c]`: binds the `k`
    /// lowest variables of a field table by `weights` (length `2^k`).
    /// Entries past the end of `src` are zero.
    ///
    /// The provided version is the portable one.
    fn fold_values(src: &[F], k: u32, weights: &[F], out: &mut [F])
    where
        F: FieldElement,
    {
        fold_values_portable(src, k, weights, out);
    }

    /// `dst = src`: a table a pass stores for the next one. A CPU kernel
    /// may write it past its caches (it is read back in a later pass).
    ///
    /// The provided version copies.
    fn store_values(src: &[F], dst: &mut [F])
    where
        F: FieldElement,
    {
        let mut i = 0;
        while i < dst.len() && i < src.len() {
            dst[i] = src[i];
            i += 1;
        }
    }

    /// Fold each input word by its 64 weights, then accumulate the products
    /// of windows of three. There are eight word pairs per suffix weight.
    fn weighted_word_products(a: &[u64], b: &[u64], weights: &[F; 64], e: &[F], acc: &mut [F])
    where
        F: FieldElement,
    {
        let mut u = [F::ZERO; 8];
        let mut v = [F::ZERO; 8];
        let mut i = 0;
        while i < e.len() {
            let at = 8 * i;
            Self::fold_low_bits(&a[at..at + 8], 6, weights, &mut u);
            Self::fold_low_bits(&b[at..at + 8], 6, weights, &mut v);
            Self::window_products(3, &u, &v, &e[i..i + 1], acc);
            i += 1;
        }
    }

    /// [`weighted_word_products`](Self::weighted_word_products) over the
    /// blocks of a run, the suffix weights given as factors: suffix `s` of
    /// block `h` has the weight
    /// `e_hi[h] · e_slot[s mod 8] · e_a[(s / 8) mod n_a] · e_b[s / (8 n_a)]`
    /// with `n_a = e_a.len()`, and a block is `8 · n_a · e_b.len()`
    /// suffixes. `a` and `b` hold the eight words of each suffix of every
    /// block; `acc` (27 entries) gains the weighted products.
    ///
    /// A kernel may fold the factors into its bit maps, so that no product
    /// is multiplied by its own weight. The provided version multiplies each
    /// suffix's weight out.
    #[allow(clippy::too_many_arguments)]
    fn word_window3(
        a: &[u64],
        b: &[u64],
        weights: &[F; 64],
        e_slot: &[F; 8],
        e_a: &[F],
        e_b: &[F],
        e_hi: &[F],
        acc: &mut [F],
    ) where
        F: FieldElement,
    {
        let block = 8 * e_a.len() * e_b.len();
        let mut u = [F::ZERO; 8];
        let mut v = [F::ZERO; 8];
        let mut i = 0;
        while 8 * i + 8 <= a.len() && 8 * i + 8 <= b.len() && i / block < e_hi.len() {
            let (h, s) = (i / block, i % block);
            let t = s / 8;
            let e = e_hi[h]
                .mul(e_slot[s % 8])
                .mul(e_a[t % e_a.len()].mul(e_b[t / e_a.len()]));
            let at = 8 * i;
            Self::fold_low_bits(&a[at..at + 8], 6, weights, &mut u);
            Self::fold_low_bits(&b[at..at + 8], 6, weights, &mut v);
            Self::window_products(3, &u, &v, &[e], acc);
            i += 1;
        }
    }

    /// [`word_window3`](Self::word_window3) for a pass that binds nine bits
    /// per entry and keeps the bound tables: entry `x` of a stream is its
    /// words `8 x .. 8 x + 8`, bit `j` of word `8 x + p` weighted by
    /// `weights[j] · prefix[p]`; the entries go to `out_a` and `out_b`, and
    /// a suffix is eight entries (64 words), weighted as in
    /// [`word_window3`](Self::word_window3).
    ///
    /// The provided version folds with
    /// [`fold_low_bits`](Self::fold_low_bits) into the outputs and takes the
    /// window products of each suffix with its weight multiplied out.
    #[allow(clippy::too_many_arguments)]
    fn word_window3_store(
        a: &[u64],
        b: &[u64],
        weights: &[F; 64],
        prefix: &[F; 8],
        e_slot: &[F; 8],
        e_a: &[F],
        e_b: &[F],
        e_hi: &[F],
        acc: &mut [F],
        out_a: &mut [F],
        out_b: &mut [F],
    ) where
        F: FieldElement,
    {
        let mut w = [F::ZERO; 512];
        let mut j = 0;
        while j < 512 {
            w[j] = weights[j % 64].mul(prefix[j / 64]);
            j += 1;
        }
        let block = 8 * e_a.len() * e_b.len();
        let mut i = 0;
        while 64 * i + 64 <= a.len()
            && 64 * i + 64 <= b.len()
            && 8 * i + 8 <= out_a.len()
            && 8 * i + 8 <= out_b.len()
            && i / block < e_hi.len()
        {
            let (h, s) = (i / block, i % block);
            let t = s / 8;
            let e = e_hi[h]
                .mul(e_slot[s % 8])
                .mul(e_a[t % e_a.len()].mul(e_b[t / e_a.len()]));
            let (u, v) = (&mut out_a[8 * i..8 * i + 8], &mut out_b[8 * i..8 * i + 8]);
            Self::fold_low_bits(&a[64 * i..64 * i + 64], 9, &w, u);
            Self::fold_low_bits(&b[64 * i..64 * i + 64], 9, &w, v);
            Self::window_products(3, u, v, &[e], acc);
            i += 1;
        }
    }

    /// The products of a window of `w` rounds of two tables: suffix `s`
    /// has the `2^w` values `u[s · 2^w + x]` and `v[s · 2^w + x]` (bit `i` of
    /// `x` for window variable `i`); each is extended to `{0, 1, ∞}^w`
    /// (index `∑ d_i 3^i`, digit 2 for `∞`, the value at 1 minus the value
    /// at 0), and `acc[z] += ∑_s e[s] · U_s(z) · V_s(z)`.
    ///
    /// The provided version is the portable one. Suffixes that do not fit
    /// `u`, `v` or `e` are left out; `acc` holds `3^w` entries (`w ≤ 4`).
    fn window_products(w: u32, u: &[F], v: &[F], e: &[F], acc: &mut [F])
    where
        F: FieldElement,
    {
        window_products_portable(w, u, v, e, acc);
    }
}

/// [`Kernels::fold_values`] in plain Rust.
pub(crate) fn fold_values_portable<F: FieldElement>(
    src: &[F],
    k: u32,
    weights: &[F],
    out: &mut [F],
) {
    let stride = match 1usize.checked_shl(k) {
        Some(s) => s,
        None => usize::MAX,
    };
    let mut j = 0;
    while j < out.len() {
        let base = j.saturating_mul(stride);
        let mut acc = F::ZERO;
        let mut c = 0;
        while c < stride && c < weights.len() && base.saturating_add(c) < src.len() {
            acc = acc.add(weights[c].mul(src[base + c]));
            c += 1;
        }
        out[j] = acc;
        j += 1;
    }
}

/// A field table in memory whose bindings go through [`Kernels::fold_values`]
/// of `K`: the tables of a [`ZeroCheck`](crate::ZeroCheck) after it stores
/// them.
pub(crate) struct Mem<'a, F, K> {
    pub(crate) values: &'a [F],
    pub(crate) n: u32,
    pub(crate) _kernels: core::marker::PhantomData<fn() -> K>,
}

impl<F: FieldElement, K: Kernels<F>> crate::table::Table<F> for Mem<'_, F, K> {
    fn num_vars(&self) -> u32 {
        self.n
    }

    fn len(&self) -> usize {
        self.values.len()
    }

    fn read(&self, start: usize, out: &mut [F]) {
        let mut i = 0;
        while i < out.len() {
            let p = start.saturating_add(i);
            out[i] = if p < self.values.len() {
                self.values[p]
            } else {
                F::ZERO
            };
            i += 1;
        }
    }

    fn fold_low(&self, weights: &[F], start: usize, out: &mut [F]) {
        let k = weights.len().trailing_zeros();
        let len = self.values.len();
        let from = start.saturating_mul(weights.len());
        let to = from.saturating_add(out.len().saturating_mul(weights.len()));
        let src = if from < len {
            &self.values[from..if to < len { to } else { len }]
        } else {
            &self.values[..0]
        };
        K::fold_values(src, k, weights, out);
    }
}

/// [`Kernels::window_products`] in plain Rust.
fn window_products_portable<F: FieldElement>(w: u32, u: &[F], v: &[F], e: &[F], acc: &mut [F]) {
    if w == 0 || w > crate::window::MAX_WINDOW {
        return;
    }
    let nw = 1usize << w;
    let n3 = crate::window::pow3(w);
    if acc.len() < n3 {
        return;
    }
    let mut xa = [F::ZERO; 81];
    let mut xb = [F::ZERO; 81];
    let mut s = 0;
    while s < e.len() && (s + 1) * nw <= u.len() && (s + 1) * nw <= v.len() {
        let mut x = 0;
        while x < nw {
            let z = crate::window::base3(x, w);
            xa[z] = u[s * nw + x];
            xb[z] = v[s * nw + x];
            x += 1;
        }
        crate::window::extend(&mut xa[..n3], w);
        crate::window::extend(&mut xb[..n3], w);
        let es = e[s];
        let mut z = 0;
        while z < n3 {
            acc[z] = acc[z].add(es.mul(xa[z].mul(xb[z])));
            z += 1;
        }
        s += 1;
    }
}

/// The generic kernels: any field, no `unsafe`. With the `parallel` feature
/// a long [`eq_round_pass`](Kernels::eq_round_pass) is split over rayon's
/// threads.
#[derive(Clone, Copy, Debug, Default)]
pub struct Portable;

impl<F: FieldElement> Kernels<F> for Portable {
    fn fold_low_bits(words: &[u64], k: u32, weights: &[F], out: &mut [F]) {
        let stride = match 1usize.checked_shl(k) {
            Some(s) => s,
            None => usize::MAX,
        };
        bits_fold_low(
            words,
            words.len().saturating_mul(64),
            stride,
            weights,
            0,
            out,
        );
    }

    fn fold_high_bits(words: &[u64], k_low: u32, weights_high: &[F], out: &mut [F]) {
        bits_fold_high(
            words,
            words.len().saturating_mul(64),
            k_low,
            weights_high,
            out,
        );
    }

    fn eq_round_pass(a: &mut [F], b: &mut [F], e: &[F], r_prev: Option<F>) -> (F, F) {
        let f = if r_prev.is_some() { 4 } else { 2 };
        let mut m = e.len();
        if a.len() / f < m {
            m = a.len() / f;
        }
        if b.len() / f < m {
            m = b.len() / f;
        }
        let used = m * f;
        ab_pass(&mut a[..used], &mut b[..used], &e[..m], r_prev, true)
    }
}

/// Bit `i` of a packed table with `limit` valid bits.
#[inline(always)]
fn bit(words: &[u64], limit: usize, i: usize) -> bool {
    if i >= limit {
        return false;
    }
    match words.get(i / 64) {
        Some(w) => (w >> (i % 64)) & 1 == 1,
        None => false,
    }
}

/// Byte `idx` (bits `8 idx … 8 idx + 7`) of a packed table with `limit`
/// valid bits.
#[inline(always)]
fn byte(words: &[u64], limit: usize, idx: usize) -> usize {
    let b0 = idx.saturating_mul(8);
    if b0 >= limit {
        return 0;
    }
    let w = match words.get(b0 / 64) {
        Some(w) => *w,
        None => return 0,
    };
    let v = ((w >> (b0 % 64)) & 0xff) as usize;
    if limit - b0 < 8 {
        v & ((1usize << (limit - b0)) - 1)
    } else {
        v
    }
}

/// `table[x] = ∑_{bit r of x set} w[r]` for the 256 bytes `x`, `w` the
/// (at most) eight weights of one byte position; missing weights are zero.
#[inline(always)]
fn subset_sums<F: FieldElement>(w: &[F], table: &mut [F; 256]) {
    table[0] = F::ZERO;
    let mut x = 1usize;
    while x < 256 {
        let low = x.trailing_zeros() as usize;
        let wr = if low < w.len() { w[low] } else { F::ZERO };
        table[x] = table[x & (x - 1)].add(wr);
        x += 1;
    }
}

/// `out[j] = ∑_{c < stride} weights[c] · bit((start + j) · stride + c)`,
/// bits at or past `limit` zero, missing weights zero.
///
/// For a stride that is a power of two of at least 8, with `weights` of
/// that length and enough outputs to pay for the tables, it uses one
/// 256-entry subset-sum table per byte position of the window: one lookup
/// and one addition per input byte, no multiplication.
pub(crate) fn bits_fold_low<F: FieldElement>(
    words: &[u64],
    limit: usize,
    stride: usize,
    weights: &[F],
    start: usize,
    out: &mut [F],
) {
    let tables_pay = stride >= 8 && stride.is_power_of_two() && weights.len() == stride;
    if tables_pay && out.len() >= 32 {
        let per = stride / 8;
        let base = start.saturating_mul(per);
        let mut j = 0;
        while j < out.len() {
            out[j] = F::ZERO;
            j += 1;
        }
        let mut table = [F::ZERO; 256];
        let mut q = 0;
        while q < per {
            subset_sums(&weights[8 * q..8 * q + 8], &mut table);
            let mut j = 0;
            while j < out.len() {
                let idx = base.saturating_add(j.saturating_mul(per)).saturating_add(q);
                out[j] = out[j].add(table[byte(words, limit, idx)]);
                j += 1;
            }
            q += 1;
        }
        return;
    }
    let mut j = 0;
    while j < out.len() {
        let first = start.saturating_add(j).saturating_mul(stride);
        let mut acc = F::ZERO;
        let mut c = 0;
        while c < stride && c < weights.len() {
            if bit(words, limit, first.saturating_add(c)) {
                acc = acc.add(weights[c]);
            }
            c += 1;
        }
        out[j] = acc;
        j += 1;
    }
}

/// `out[i] = ∑_h weights_high[h] · bit(h · 2^k_low + i)`, bits at or past
/// `limit` zero. Rows go in groups of eight: one 256-entry subset-sum table
/// of the group's weights, then one lookup per (column, group).
pub(crate) fn bits_fold_high<F: FieldElement>(
    words: &[u64],
    limit: usize,
    k_low: u32,
    weights_high: &[F],
    out: &mut [F],
) {
    let stride = match 1usize.checked_shl(k_low) {
        Some(s) => s,
        None => usize::MAX,
    };
    let mut i = 0;
    while i < out.len() {
        out[i] = F::ZERO;
        i += 1;
    }
    let mut table = [F::ZERO; 256];
    let mut g = 0;
    while g < weights_high.len() {
        let end = if g + 8 < weights_high.len() {
            g + 8
        } else {
            weights_high.len()
        };
        subset_sums(&weights_high[g..end], &mut table);
        let mut i = 0;
        while i < out.len() {
            let mut idx = 0usize;
            let mut r = 0;
            while r < end - g {
                let pos = (g + r).saturating_mul(stride).saturating_add(i);
                if bit(words, limit, pos) {
                    idx |= 1 << r;
                }
                r += 1;
            }
            out[i] = out[i].add(table[idx]);
            i += 1;
        }
        g += 8;
    }
}

/// The fold-and-sum of [`Kernels::eq_round_pass`] on one contiguous run:
/// `a`, `b` hold `f · e.len()` entries, `f = 4` with `r`, else 2.
fn ab_run<F: FieldElement>(a: &mut [F], b: &mut [F], e: &[F], r: Option<F>) -> (F, F) {
    let mut g1 = F::ZERO;
    let mut ginf = F::ZERO;
    let mut k = 0;
    while k < e.len() {
        let (a0, a1, b0, b1) = match r {
            Some(r) => {
                let (x0, x1, x2, x3) = (a[4 * k], a[4 * k + 1], a[4 * k + 2], a[4 * k + 3]);
                let (y0, y1, y2, y3) = (b[4 * k], b[4 * k + 1], b[4 * k + 2], b[4 * k + 3]);
                let a0 = x0.add(r.mul(x1.sub(x0)));
                let a1 = x2.add(r.mul(x3.sub(x2)));
                let b0 = y0.add(r.mul(y1.sub(y0)));
                let b1 = y2.add(r.mul(y3.sub(y2)));
                a[2 * k] = a0;
                a[2 * k + 1] = a1;
                b[2 * k] = b0;
                b[2 * k + 1] = b1;
                (a0, a1, b0, b1)
            }
            None => (a[2 * k], a[2 * k + 1], b[2 * k], b[2 * k + 1]),
        };
        let ek = e[k];
        g1 = g1.add(ek.mul(a1.mul(b1)));
        ginf = ginf.add(ek.mul(a1.sub(a0).mul(b1.sub(b0))));
        k += 1;
    }
    (g1, ginf)
}

/// [`Kernels::eq_round_into`] on one contiguous run.
fn ab_into_run<F: FieldElement>(
    a: &[F],
    b: &[F],
    e: &[F],
    r: F,
    oa: &mut [F],
    ob: &mut [F],
) -> (F, F) {
    let mut g1 = F::ZERO;
    let mut ginf = F::ZERO;
    let mut k = 0;
    while k < e.len() {
        let a0 = a[4 * k].add(r.mul(a[4 * k + 1].sub(a[4 * k])));
        let a1 = a[4 * k + 2].add(r.mul(a[4 * k + 3].sub(a[4 * k + 2])));
        let b0 = b[4 * k].add(r.mul(b[4 * k + 1].sub(b[4 * k])));
        let b1 = b[4 * k + 2].add(r.mul(b[4 * k + 3].sub(b[4 * k + 2])));
        oa[2 * k] = a0;
        oa[2 * k + 1] = a1;
        ob[2 * k] = b0;
        ob[2 * k + 1] = b1;
        let ek = e[k];
        g1 = g1.add(ek.mul(a1.mul(b1)));
        ginf = ginf.add(ek.mul(a1.sub(a0).mul(b1.sub(b0))));
        k += 1;
    }
    (g1, ginf)
}

/// [`ab_into_run`] over the whole run, split over threads when `par`, the
/// feature is on and the run is long. The chunks are independent.
pub(crate) fn ab_into<F: FieldElement>(
    a: &[F],
    b: &[F],
    e: &[F],
    r: F,
    oa: &mut [F],
    ob: &mut [F],
    par: bool,
) -> (F, F) {
    #[cfg(feature = "parallel")]
    if par && e.len() >= 2 * crate::par::MIN_SPLIT {
        use rayon::prelude::*;
        let cp = crate::par::chunk_len(e.len());
        return oa
            .par_chunks_mut(2 * cp)
            .zip(ob.par_chunks_mut(2 * cp))
            .zip(a.par_chunks(4 * cp).zip(b.par_chunks(4 * cp)))
            .zip(e.par_chunks(cp))
            .map(|(((xa, xb), (ac, bc)), ec)| ab_into_run(ac, bc, ec, r, xa, xb))
            .reduce(|| (F::ZERO, F::ZERO), |x, y| (x.0.add(y.0), x.1.add(y.1)));
    }
    let _ = par;
    ab_into_run(a, b, e, r, oa, ob)
}

/// [`ab_run`] over the whole of `a`, `b`, split over threads when `par`,
/// the feature is on and the run is long. Each chunk binds into its own
/// front; the chunks are then moved down in order.
pub(crate) fn ab_pass<F: FieldElement>(
    a: &mut [F],
    b: &mut [F],
    e: &[F],
    r: Option<F>,
    par: bool,
) -> (F, F) {
    #[cfg(feature = "parallel")]
    if par && e.len() >= 2 * crate::par::MIN_SPLIT {
        use rayon::prelude::*;
        let f = if r.is_some() { 4 } else { 2 };
        let cp = crate::par::chunk_len(e.len());
        let (g1, ginf) = a
            .par_chunks_mut(f * cp)
            .zip(b.par_chunks_mut(f * cp))
            .zip(e.par_chunks(cp))
            .map(|((ac, bc), ec)| ab_run(ac, bc, ec, r))
            .reduce(|| (F::ZERO, F::ZERO), |x, y| (x.0.add(y.0), x.1.add(y.1)));
        if r.is_some() {
            compact(a, e.len(), cp);
            compact(b, e.len(), cp);
        }
        return (g1, ginf);
    }
    let _ = par;
    ab_run(a, b, e, r)
}

/// After a chunked in-place bind of `pairs` new pairs, `cp` per chunk,
/// chunk `j`'s `2 · cp` results sit at `4 j cp`; move them to `2 j cp`.
#[cfg(feature = "parallel")]
fn compact<F: FieldElement>(t: &mut [F], pairs: usize, cp: usize) {
    let mut j = 1;
    while j * cp < pairs {
        let len = if (j + 1) * cp <= pairs {
            cp
        } else {
            pairs - j * cp
        };
        let src = 4 * j * cp;
        t.copy_within(src..src + 2 * len, 2 * j * cp);
        j += 1;
    }
}

/// One contiguous run of [`odd_pass`].
fn odd_run<F: FieldElement>(c: &mut [F], e: &[F], r: Option<F>) -> F {
    let mut s = F::ZERO;
    let mut k = 0;
    while k < e.len() {
        let c1 = match r {
            Some(r) => {
                let (x0, x1, x2, x3) = (c[4 * k], c[4 * k + 1], c[4 * k + 2], c[4 * k + 3]);
                let c0 = x0.add(r.mul(x1.sub(x0)));
                let c1 = x2.add(r.mul(x3.sub(x2)));
                c[2 * k] = c0;
                c[2 * k + 1] = c1;
                c1
            }
            None => c[2 * k + 1],
        };
        s = s.add(e[k].mul(c1));
        k += 1;
    }
    s
}

/// With `r`, binds the lowest variable of `c` (`4 · e.len()` entries) in
/// place; then returns `∑_k e[k] c[2k+1]` over the bound table.
pub(crate) fn odd_pass<F: FieldElement>(c: &mut [F], e: &[F], r: Option<F>, par: bool) -> F {
    #[cfg(feature = "parallel")]
    if par && e.len() >= 2 * crate::par::MIN_SPLIT {
        use rayon::prelude::*;
        let f = if r.is_some() { 4 } else { 2 };
        let cp = crate::par::chunk_len(e.len());
        let s = c
            .par_chunks_mut(f * cp)
            .zip(e.par_chunks(cp))
            .map(|(cc, ec)| odd_run(cc, ec, r))
            .reduce(|| F::ZERO, |x, y| x.add(y));
        if r.is_some() {
            compact(c, e.len(), cp);
        }
        return s;
    }
    let _ = par;
    odd_run(c, e, r)
}
