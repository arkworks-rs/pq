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
