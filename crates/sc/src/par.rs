//! Splitting a pass over threads (feature `parallel`) or running it on the
//! calling thread. Field sums are exact, so a split pass merged in chunk
//! order gives the same result as the serial one, bit for bit.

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

/// [`for_slots`] with three output tables shared out between the slots:
/// slot `s` gets the entries `[first(s), first(s + 1))` of each output (cut
/// at its length; `first` is nondecreasing, `first(0) = 0`), as
/// `f(s, buffer, outputs)`.
pub(crate) fn for_slots_out<F, B, G>(
    buf: &mut [F],
    per: usize,
    slots: usize,
    par: bool,
    out: [&mut [F]; 3],
    first: B,
    f: G,
) where
    F: Send,
    B: Fn(usize) -> usize + Sync,
    G: Fn(usize, &mut [F], [&mut [F]; 3]) + Sync,
{
    if per == 0 || slots == 0 || buf.len() < per.saturating_mul(slots) {
        return;
    }
    slots_range(0, slots, buf, per, par, out, &first, &f);
}

/// Slots `s0 .. s1` of [`for_slots_out`]: halves, on two threads when
/// `par`.
#[allow(clippy::too_many_arguments)]
fn slots_range<F, B, G>(
    s0: usize,
    s1: usize,
    buf: &mut [F],
    per: usize,
    par: bool,
    out: [&mut [F]; 3],
    first: &B,
    f: &G,
) where
    F: Send,
    B: Fn(usize) -> usize + Sync,
    G: Fn(usize, &mut [F], [&mut [F]; 3]) + Sync,
{
    if s1 - s0 == 1 {
        f(s0, &mut buf[..per], out);
        return;
    }
    let sm = s0 + (s1 - s0) / 2;
    let (left, right) = buf.split_at_mut((sm - s0) * per);
    let cut = first(sm) - first(s0);
    let [o0, o1, o2] = out;
    let at = |len: usize| if cut < len { cut } else { len };
    let (l0, r0) = o0.split_at_mut(at(o0.len()));
    let (l1, r1) = o1.split_at_mut(at(o1.len()));
    let (l2, r2) = o2.split_at_mut(at(o2.len()));
    #[cfg(feature = "parallel")]
    if par {
        rayon::join(
            || slots_range(s0, sm, left, per, par, [l0, l1, l2], first, f),
            || slots_range(sm, s1, right, per, par, [r0, r1, r2], first, f),
        );
        return;
    }
    let par = par && cfg!(feature = "parallel");
    slots_range(s0, sm, left, per, par, [l0, l1, l2], first, f);
    slots_range(sm, s1, right, per, par, [r0, r1, r2], first, f);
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
