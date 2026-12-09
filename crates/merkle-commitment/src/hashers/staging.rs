//! The one way this crate's ready-made hashers call a hash: stage a few
//! fixed-length encodings, hand them to a [`BatchCompression`].
use ark_hashers::BatchCompression;

/// `out[i] = hasher(encoding_{first + i})`, where `encode(j, buffer)` writes
/// `encoding_j`. `encode` must write every byte of its buffer. A layer's
/// encodings are never all in memory: 16 are staged at a time.
pub(crate) fn hash_staged<H, const E: usize, const D: usize>(
    hasher: &H,
    first: usize,
    out: &mut [[u8; D]],
    encode: &impl Fn(usize, &mut [u8; E]),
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

fn staged<H, const S: usize, const E: usize, const D: usize>(
    hasher: &H,
    first: usize,
    out: &mut [[u8; D]],
    encode: &impl Fn(usize, &mut [u8; E]),
) where
    H: BatchCompression<E, D>,
{
    let mut staging = [[0u8; E]; S];
    for (step, outs) in out.chunks_mut(S).enumerate() {
        let n = outs.len();
        for (lane, buffer) in staging[..n].iter_mut().enumerate() {
            encode(first + step * S + lane, buffer);
        }
        hasher.compress_many(&staging[..n], outs);
    }
}
