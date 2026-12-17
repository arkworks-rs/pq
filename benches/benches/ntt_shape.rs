//! The radix-2 NTT of `ark-transforms` against the one you would otherwise
//! write.
//!
//! ```sh
//! LOG=18 SHIFT=7 cargo bench --bench ntt_shape
//! ```
//!
//! `LOG` is the log2 of the number of points (default 18) and `SHIFT` the
//! coset shift (default 7; `SHIFT=1` is the group itself). The field is
//! Goldilocks, `p = 2^64 - 2^32 + 1`, defined in this file and used by both
//! sides. Each call transforms one full buffer of random elements in place,
//! on one thread. Prints wall-clock milliseconds, best of `TRIALS` (default
//! 15) after `WARM` (default 2) warm-ups, for the forward and the inverse
//! transform of:
//!
//! * `naive`: bit reversal, then one loop of butterflies per layer, with a
//!   table of `shift^i` for the coset. About fifty lines; it accepts any
//!   root and any shift without checking them.
//! * `ark-transforms`: `TwoAdic::coset`, `forward_rows` and `inverse_rows`.
//!
//! With `GATE=<percent>` the process fails if either transform of
//! ark-transforms takes more than that percentage of the naive time (both
//! are measured in the same process on the same machine).

use ark_interop::{FieldElement, RingElement};
use ark_transforms::{Domain, TwoAdic};
use std::time::Instant;

const P: u64 = 0xFFFF_FFFF_0000_0001;
const EPSILON: u64 = 0xFFFF_FFFF;

/// An element of the Goldilocks field, reduced.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct G(u64);

impl G {
    fn pow(self, mut exponent: u64) -> G {
        let (mut base, mut out) = (self, G(1));
        while exponent > 0 {
            if exponent & 1 == 1 {
                out = out.mul(base);
            }
            base = base.mul(base);
            exponent >>= 1;
        }
        out
    }
}

impl RingElement for G {
    const ZERO: Self = G(0);
    const ONE: Self = G(1);

    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        let (sum, carry) = self.0.overflowing_add(rhs.0);
        let sum = if carry { sum.wrapping_add(EPSILON) } else { sum };
        G(if sum >= P { sum - P } else { sum })
    }

    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        let (difference, borrow) = self.0.overflowing_sub(rhs.0);
        G(if borrow { difference.wrapping_add(P) } else { difference })
    }

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let product = (self.0 as u128) * (rhs.0 as u128);
        let (low, high) = (product as u64, (product >> 64) as u64);
        let (t, borrow) = low.overflowing_sub(high >> 32);
        let t = if borrow { t.wrapping_sub(EPSILON) } else { t };
        let (t, carry) = t.overflowing_add((high & EPSILON) * EPSILON);
        let t = if carry { t.wrapping_add(EPSILON) } else { t };
        G(if t >= P { t - P } else { t })
    }
}

impl FieldElement for G {
    fn inverse(self) -> Option<Self> {
        (self.0 != 0).then(|| self.pow(P - 2))
    }
}

/// `start · base^i` for `i < count`.
fn powers(base: G, start: G, count: usize) -> Vec<G> {
    let mut power = start;
    (0..count)
        .map(|_| {
            let out = power;
            power = power.mul(base);
            out
        })
        .collect()
}

/// What one writes without a library.
struct Naive {
    log_size: u32,
    twiddles: Vec<G>,
    inverse_twiddles: Vec<G>,
    /// `shift^i`.
    scale: Vec<G>,
    /// `shift^-i / size`.
    inverse_scale: Vec<G>,
}

impl Naive {
    fn new(root: G, log_size: u32, shift: G) -> Self {
        let size = 1usize << log_size;
        let unit = |x: G| x.inverse().expect("nonzero");
        Naive {
            log_size,
            twiddles: powers(root, G::ONE, size / 2),
            inverse_twiddles: powers(unit(root), G::ONE, size / 2),
            scale: powers(shift, G::ONE, size),
            inverse_scale: powers(unit(shift), unit(G(size as u64)), size),
        }
    }

    fn transform(&self, data: &mut [G], twiddles: &[G]) {
        let size = data.len();
        let unused = usize::BITS - self.log_size;
        for i in 0..size {
            let j = i.reverse_bits() >> unused;
            if i < j {
                data.swap(i, j);
            }
        }
        let mut half = 1;
        while half < size {
            let stride = size / (2 * half);
            for block in data.chunks_exact_mut(2 * half) {
                let (low, high) = block.split_at_mut(half);
                for j in 0..half {
                    let t = high[j].mul(twiddles[j * stride]);
                    let u = low[j];
                    low[j] = u.add(t);
                    high[j] = u.sub(t);
                }
            }
            half *= 2;
        }
    }

    fn forward(&self, data: &mut [G]) {
        if self.scale.get(1) != Some(&G::ONE) {
            for (x, s) in data.iter_mut().zip(&self.scale) {
                *x = x.mul(*s);
            }
        }
        self.transform(data, &self.twiddles);
    }

    fn inverse(&self, data: &mut [G]) {
        self.transform(data, &self.inverse_twiddles);
        for (x, s) in data.iter_mut().zip(&self.inverse_scale) {
            *x = x.mul(*s);
        }
    }
}

fn env(name: &str, default: usize) -> usize {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

/// Best wall-clock milliseconds of `f` on a fresh copy of `input`, and its
/// output.
fn best(input: &[G], mut f: impl FnMut(&mut [G])) -> (f64, Vec<G>) {
    let mut data = input.to_vec();
    for _ in 0..env("WARM", 2) {
        data.copy_from_slice(input);
        f(&mut data);
    }
    let mut ms = f64::MAX;
    for _ in 0..env("TRIALS", 15) {
        data.copy_from_slice(input);
        let t = Instant::now();
        f(&mut data);
        ms = ms.min(t.elapsed().as_secs_f64() * 1e3);
    }
    (ms, data)
}

fn main() {
    let log_size = env("LOG", 18) as u32;
    assert!((1..=32).contains(&log_size), "LOG must be between 1 and 32");
    let shift = G(env("SHIFT", 7) as u64 % P);
    let size = 1usize << log_size;
    // 7 generates the multiplicative group of the field.
    let root = G(7).pow((P - 1) >> log_size);

    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    let input: Vec<G> = (0..size)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            G(state % P)
        })
        .collect();

    let naive = Naive::new(root, log_size, shift);
    let domain = TwoAdic::coset(root, log_size, shift).expect("a valid domain");

    let (naive_forward, values) = best(&input, |data| naive.forward(data));
    let (ark_forward, ark_values) =
        best(&input, |data| domain.forward_rows(1, data).expect("the shape is right"));
    assert!(values == ark_values, "the forward transforms differ");
    let (naive_inverse, coefficients) = best(&values, |data| naive.inverse(data));
    let (ark_inverse, ark_coefficients) =
        best(&values, |data| domain.inverse_rows(1, data).expect("the shape is right"));
    assert!(coefficients == input && ark_coefficients == input, "an inverse is wrong");

    println!("2^{log_size} Goldilocks elements, shift {}, one thread", shift.0);
    println!("                   naive   ark-transforms");
    println!("forward  {naive_forward:12.3} ms {ark_forward:12.3} ms");
    println!("inverse  {naive_inverse:12.3} ms {ark_inverse:12.3} ms");
    let percent = (100.0 * ark_forward / naive_forward).max(100.0 * ark_inverse / naive_inverse);
    println!("ark-transforms takes at most {percent:.0}% of the naive time");
    let gate = env("GATE", 0);
    if gate > 0 && percent > gate as f64 {
        eprintln!("GATE: {percent:.0}% is above the allowed {gate}%");
        std::process::exit(1);
    }
}
