//! Tables read in bulk and bound by weights: the input of the zero-check
//! strategies.

use ark_interop::FieldElement;

use crate::kernels::{bits_fold_high, bits_fold_low};
use crate::small_value::Small;

/// A table of `2^n` entries a strategy reads in bulk and binds by weights.
///
/// Index `i` is LSB-first: variable `v` is bit `v` of `i`. Entries at or
/// past [`len`](Self::len) are zero. Every method treats a position at or
/// past `len()` (or past `2^n`) as zero and never panics on one.
///
/// `Sync` so that a pass can read one table from several threads (feature
/// `parallel`).
pub trait Table<F: FieldElement>: Sync {
    /// `n`: the table has `2^n` logical entries.
    fn num_vars(&self) -> u32;

    /// The number of stored entries (at most `2^n`).
    fn len(&self) -> usize;

    /// Whether no entry is stored.
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// `out[i] = entry(start + i)`, lifted into `F`.
    fn read(&self, start: usize, out: &mut [F]);

    /// Binds the `k` lowest variables by `weights` (length `2^k`):
    /// `out[j] = ∑_{c < 2^k} weights[c] · entry(j · 2^k + c)` for
    /// `j ∈ [start, start + out.len())`, written to `out[j − start]`.
    ///
    /// Ordinary binding of `k` variables to challenges is the special case
    /// `weights` = the eq table of the challenges; a univariate skip binds
    /// by its Lagrange weights.
    fn fold_low(&self, weights: &[F], start: usize, out: &mut [F]);

    /// For an entry defined by a 64-weight linear combination of packed bits,
    /// returns exactly `count` consecutive words starting at entry `start` and
    /// the weights. Weight `i` multiplies the bit at position `i` (LSB first).
    /// Return `None` when the requested range has another representation.
    fn weighted_words(&self, _start: usize, _count: usize) -> Option<(&[u64], &[F; 64])> {
        None
    }

    /// Binds the high variables by `weights_high`:
    /// `out[i] = ∑_h weights_high[h] · entry(h · 2^k_low + i)` for
    /// `i < out.len()` (at most `2^k_low`). Overwrites `out`.
    ///
    /// The provided version reads rows of up to 64 entries through
    /// [`read`](Self::read); [`Bits`] overrides it.
    fn fold_high(&self, k_low: u32, weights_high: &[F], out: &mut [F]) {
        let stride = match 1usize.checked_shl(k_low) {
            Some(s) => s,
            None => usize::MAX,
        };
        let mut i = 0;
        while i < out.len() {
            out[i] = F::ZERO;
            i += 1;
        }
        let mut buf = [F::ZERO; 64];
        let mut i0 = 0;
        while i0 < out.len() {
            let len = if out.len() - i0 < 64 {
                out.len() - i0
            } else {
                64
            };
            let mut h = 0;
            while h < weights_high.len() {
                let start = h.saturating_mul(stride).saturating_add(i0);
                self.read(start, &mut buf[..len]);
                let w = weights_high[h];
                let mut t = 0;
                while t < len {
                    out[i0 + t] = out[i0 + t].add(w.mul(buf[t]));
                    t += 1;
                }
                h += 1;
            }
            i0 += len;
        }
    }
}

/// `out[i] = ∑_h weights_high[h] · t.entry(h · 2^k_low + i)` for
/// `i < out.len()`: binds the high variables of `t`, leaving the `k_low`
/// low ones free. See [`Table::fold_high`].
pub fn fold_high<F: FieldElement, T: Table<F> + ?Sized>(
    t: &T,
    k_low: u32,
    weights_high: &[F],
    out: &mut [F],
) {
    t.fold_high(k_low, weights_high, out);
}

/// The stored length of a table of `2^n` entries that holds `stored`.
fn capped(stored: usize, n: u32) -> usize {
    match 1usize.checked_shl(n) {
        Some(size) if size < stored => size,
        _ => stored,
    }
}

/// Field values in memory: `Values(&t, n)`, entry `i` is `t[i]`.
#[derive(Clone, Copy, Debug)]
pub struct Values<'a, F>(pub &'a [F], pub u32);

impl<F: FieldElement> Table<F> for Values<'_, F> {
    fn num_vars(&self) -> u32 {
        self.1
    }

    fn len(&self) -> usize {
        capped(self.0.len(), self.1)
    }

    fn read(&self, start: usize, out: &mut [F]) {
        let len = self.len();
        let mut i = 0;
        while i < out.len() {
            let p = start.saturating_add(i);
            out[i] = if p < len { self.0[p] } else { F::ZERO };
            i += 1;
        }
    }

    fn fold_low(&self, weights: &[F], start: usize, out: &mut [F]) {
        let len = self.len();
        let stride = weights.len();
        let mut j = 0;
        while j < out.len() {
            let base = start.saturating_add(j).saturating_mul(stride);
            let mut acc = F::ZERO;
            let mut c = 0;
            while c < stride && base.saturating_add(c) < len {
                acc = acc.add(weights[c].mul(self.0[base + c]));
                c += 1;
            }
            out[j] = acc;
            j += 1;
        }
    }
}

/// Small values in memory, lifted through [`Small::lift`]:
/// `Smalls(&t, n)`, entry `i` is `t[i].lift()`.
#[derive(Clone, Copy, Debug)]
pub struct Smalls<'a, S>(pub &'a [S], pub u32);

impl<F: FieldElement, S: Small<F> + Sync> Table<F> for Smalls<'_, S> {
    fn num_vars(&self) -> u32 {
        self.1
    }

    fn len(&self) -> usize {
        capped(self.0.len(), self.1)
    }

    fn read(&self, start: usize, out: &mut [F]) {
        let len = Table::<F>::len(self);
        let mut i = 0;
        while i < out.len() {
            let p = start.saturating_add(i);
            out[i] = if p < len { self.0[p].lift() } else { F::ZERO };
            i += 1;
        }
    }

    fn fold_low(&self, weights: &[F], start: usize, out: &mut [F]) {
        let len = Table::<F>::len(self);
        let stride = weights.len();
        let mut j = 0;
        while j < out.len() {
            let base = start.saturating_add(j).saturating_mul(stride);
            let mut acc = F::ZERO;
            let mut c = 0;
            while c < stride && base.saturating_add(c) < len {
                acc = acc.add(weights[c].mul(self.0[base + c].lift()));
                c += 1;
            }
            out[j] = acc;
            j += 1;
        }
    }
}

/// Packed bits: `Bits(&words, n)`, entry `i` is bit `i % 64` of
/// `words[i / 64]`, lifted to `0` or `1`.
///
/// [`fold_low`](Table::fold_low) with `2^k` weights, `k ≥ 3`, builds a
/// 256-entry table of subset sums of the 8 weights of each byte position
/// of the window, then does one lookup and one addition per input byte: no
/// multiplication per entry. [`fold_high`](Table::fold_high) does the same
/// per group of 8 rows. Bits past `2^n` in the last word are ignored.
#[derive(Clone, Copy, Debug)]
pub struct Bits<'a>(pub &'a [u64], pub u32);

impl<F: FieldElement> Table<F> for Bits<'_> {
    fn num_vars(&self) -> u32 {
        self.1
    }

    fn len(&self) -> usize {
        capped(self.0.len().saturating_mul(64), self.1)
    }

    fn read(&self, start: usize, out: &mut [F]) {
        let len = Table::<F>::len(self);
        let mut i = 0;
        while i < out.len() {
            let p = start.saturating_add(i);
            out[i] = if p < len && (self.0[p / 64] >> (p % 64)) & 1 == 1 {
                F::ONE
            } else {
                F::ZERO
            };
            i += 1;
        }
    }

    fn fold_low(&self, weights: &[F], start: usize, out: &mut [F]) {
        let len = Table::<F>::len(self);
        bits_fold_low(self.0, len, weights.len(), weights, start, out);
    }

    fn fold_high(&self, k_low: u32, weights_high: &[F], out: &mut [F]) {
        let len = Table::<F>::len(self);
        bits_fold_high(self.0, len, k_low, weights_high, out);
    }
}
