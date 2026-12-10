//! The one way this crate's ready-made hashers call a hash: stage a few
//! fixed-length encodings, hand them to a [`BatchCompression`].
use ark_hashers::BatchCompression;

/// `out[i] = hasher(encoding_{first + i})`, where `encode(j)` returns
/// `encoding_j`. A layer's encodings are never all in memory: 16 are staged
/// at a time. (`encode` returns the encoding rather than filling a borrowed
/// buffer: the Lean extraction cannot model closures with `&mut` arguments.)
pub(crate) fn hash_staged<H, const E: usize, const D: usize>(
    hasher: &H,
    first: usize,
    out: &mut [[u8; D]],
    encode: &impl Fn(usize) -> [u8; E],
) where
    H: BatchCompression<E, D>,
{
    // A handful of vertices (a verifier's layer) does not pay for clearing
    // the larger staging area.
    if out.len() <= 4 {
        staged::<H, 4, E, D>(hasher, first, out, encode);
    } else {
        staged::<H, 16, E, D>(hasher, first, out, encode);
    }
}

#[allow(clippy::needless_range_loop)]
fn staged<H, const S: usize, const E: usize, const D: usize>(
    hasher: &H,
    first: usize,
    out: &mut [[u8; D]],
    encode: &impl Fn(usize) -> [u8; E],
) where
    H: BatchCompression<E, D>,
{
    let mut staging = [[0u8; E]; S];
    // Chunks of `S` outputs, walked by index rather than `chunks_mut` and
    // `iter_mut().enumerate()`, whose Lean models the extraction lacks.
    let mut start = 0;
    while start < out.len() {
        let end = core::cmp::min(start + S, out.len());
        let n = end - start;
        for lane in 0..n {
            staging[lane] = encode(first + start + lane);
        }
        hasher.compress_many(&staging[..n], &mut out[start..end]);
        start = end;
    }
}
