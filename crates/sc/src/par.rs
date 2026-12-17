//! Splitting a pass over threads (feature `parallel`) or running it on the
//! calling thread. Field sums are exact, so a split pass merged in chunk
//! order gives the same result as the serial one, bit for bit.

use ark_interop::FieldElement;

use crate::table::Table;

/// Below this many outputs (or pairs) a pass runs on the calling thread.
#[cfg(feature = "parallel")]
pub(crate) const MIN_SPLIT: usize = 1 << 12;

/// The number of worker threads a split pass may use: rayon's pool size
/// with the `parallel` feature, else one.
pub(crate) fn threads() -> usize {
    #[cfg(feature = "parallel")]
    {
        let t = rayon::current_num_threads();
        if t == 0 {
            1
        } else {
            t
        }
    }
    #[cfg(not(feature = "parallel"))]
    {
        1
    }
}

/// Runs `f(slot, buffer)` for each of the first `slots` buffers of `per`
/// entries of `buf`, on rayon's threads when `par` (and the feature is on).
pub(crate) fn for_slots<F, G>(buf: &mut [F], per: usize, slots: usize, par: bool, f: G)
where
    F: Send,
    G: Fn(usize, &mut [F]) + Sync,
{
    if per == 0 || slots == 0 {
        return;
    }
    let total = per.saturating_mul(slots);
    let total = if total < buf.len() { total } else { buf.len() };
    let used = &mut buf[..total];
    #[cfg(feature = "parallel")]
    if par && slots > 1 {
        use rayon::prelude::*;
        used.par_chunks_mut(per)
            .enumerate()
            .for_each(|(s, b)| f(s, b));
        return;
    }
    let _ = par;
    let mut s = 0;
    let mut rest = used;
    while rest.len() >= per {
        let (head, tail) = rest.split_at_mut(per);
        f(s, head);
        rest = tail;
        s += 1;
    }
}

/// `t.fold_low(weights, start, out)`, with `out` split into chunks over
/// threads when `par` and it is long.
pub(crate) fn fold_low_split<F, T>(t: &T, weights: &[F], start: usize, out: &mut [F], par: bool)
where
    F: FieldElement,
    T: Table<F> + ?Sized,
{
    #[cfg(feature = "parallel")]
    if par && out.len() >= 2 * MIN_SPLIT {
        use rayon::prelude::*;
        let chunk = chunk_len(out.len());
        out.par_chunks_mut(chunk)
            .enumerate()
            .for_each(|(i, o)| t.fold_low(weights, start + i * chunk, o));
        return;
    }
    let _ = par;
    t.fold_low(weights, start, out);
}

/// A chunk length that gives each thread a few chunks.
#[cfg(feature = "parallel")]
pub(crate) fn chunk_len(len: usize) -> usize {
    let parts = threads().saturating_mul(4);
    let c = len.div_ceil(if parts == 0 { 1 } else { parts });
    if c < MIN_SPLIT / 4 {
        MIN_SPLIT / 4
    } else {
        c
    }
}

/// `f(i, a_i, b_i, e_i)` over chunk `i` of `ce` entries of `e` and the
/// `2 ce` entries of `a` and `b` beside them (`a`, `b` twice as long as
/// `e`), on rayon's threads when `par`; the sum of the results.
pub(crate) fn pair_chunks<F, G>(
    a: &mut [F],
    b: &mut [F],
    e: &[F],
    ce: usize,
    par: bool,
    f: G,
) -> (F, F)
where
    F: FieldElement,
    G: Fn(usize, &mut [F], &mut [F], &[F]) -> (F, F) + Sync,
{
    let ce = if ce == 0 { 1 } else { ce };
    #[cfg(feature = "parallel")]
    if par && e.len() > ce {
        use rayon::prelude::*;
        return a
            .par_chunks_mut(2 * ce)
            .zip(b.par_chunks_mut(2 * ce))
            .zip(e.par_chunks(ce))
            .enumerate()
            .map(|(i, ((x, y), ec))| f(i, x, y, ec))
            .reduce(|| (F::ZERO, F::ZERO), |p, q| (p.0.add(q.0), p.1.add(q.1)));
    }
    let _ = par;
    let (mut s1, mut s2) = (F::ZERO, F::ZERO);
    let (mut ra, mut rb, mut re) = (a, b, e);
    let mut i = 0;
    while !re.is_empty() {
        let k = if re.len() < ce { re.len() } else { ce };
        let (xa, ta) = ra.split_at_mut(2 * k);
        let (xb, tb) = rb.split_at_mut(2 * k);
        let (xe, te) = re.split_at(k);
        let (p, q) = f(i, xa, xb, xe);
        s1 = s1.add(p);
        s2 = s2.add(q);
        ra = ta;
        rb = tb;
        re = te;
        i += 1;
    }
    (s1, s2)
}
