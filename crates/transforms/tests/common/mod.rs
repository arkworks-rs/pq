//! Two small fields for tests, and a deterministic source of elements.
//! Neither is constant time; neither is for use outside tests.
#![allow(dead_code)]

use ark_transforms::{FieldElement, RingElement};

/// The integers modulo `15 · 2^27 + 1`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Fp(pub(crate) u32);

pub(crate) const P: u64 = 15 * (1 << 27) + 1;

impl Fp {
    pub(crate) fn pow(self, mut exponent: u64) -> Self {
        let mut base = self;
        let mut out = Self::ONE;
        while exponent > 0 {
            if exponent & 1 == 1 {
                out = out.mul(base);
            }
            base = base.mul(base);
            exponent >>= 1;
        }
        out
    }

    /// A root of unity of order exactly `2^log_order`, for `log_order <= 27`.
    pub(crate) fn root(log_order: u32) -> Self {
        // 31 generates the multiplicative group.
        Fp(31).pow(15).pow(1 << (27 - log_order))
    }
}

impl RingElement for Fp {
    const ZERO: Self = Fp(0);
    const ONE: Self = Fp(1);

    fn add(self, rhs: Self) -> Self {
        Fp(((u64::from(self.0) + u64::from(rhs.0)) % P) as u32)
    }

    fn sub(self, rhs: Self) -> Self {
        Fp(((u64::from(self.0) + P - u64::from(rhs.0)) % P) as u32)
    }

    fn mul(self, rhs: Self) -> Self {
        Fp((u64::from(self.0) * u64::from(rhs.0) % P) as u32)
    }
}

impl FieldElement for Fp {
    fn inverse(self) -> Option<Self> {
        (self.0 != 0).then(|| self.pow(P - 2))
    }
}

/// GF(2^128) modulo `x^128 + x^7 + x^2 + x + 1`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct B128(pub(crate) u128);

impl RingElement for B128 {
    const ZERO: Self = B128(0);
    const ONE: Self = B128(1);

    fn add(self, rhs: Self) -> Self {
        B128(self.0 ^ rhs.0)
    }

    fn sub(self, rhs: Self) -> Self {
        B128(self.0 ^ rhs.0)
    }

    fn mul(self, rhs: Self) -> Self {
        let mut a = self.0;
        let mut b = rhs.0;
        let mut out = 0u128;
        while b != 0 {
            if b & 1 == 1 {
                out ^= a;
            }
            let carry = a >> 127;
            a <<= 1;
            if carry == 1 {
                a ^= 0x87;
            }
            b >>= 1;
        }
        B128(out)
    }
}

impl FieldElement for B128 {
    fn inverse(self) -> Option<Self> {
        if self.0 == 0 {
            return None;
        }
        // self^(2^128 - 2): the product of self^(2^i) for i = 1..=127.
        let mut square = self;
        let mut out = Self::ONE;
        for _ in 0..127 {
            square = square.mul(square);
            out = out.mul(square);
        }
        Some(out)
    }
}

/// SplitMix64.
pub(crate) struct Rng(pub(crate) u64);

impl Rng {
    pub(crate) fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub(crate) fn fp(&mut self) -> Fp {
        Fp((self.next() % P) as u32)
    }

    pub(crate) fn b128(&mut self) -> B128 {
        B128(u128::from(self.next()) << 64 | u128::from(self.next()))
    }
}

pub(crate) fn dot<E: RingElement>(a: &[E], b: &[E]) -> E {
    assert_eq!(a.len(), b.len());
    a.iter()
        .zip(b)
        .fold(E::ZERO, |sum, (x, y)| sum.add(x.mul(*y)))
}

/// Row `r` of an entry-major buffer.
pub(crate) fn row<E: RingElement>(data: &[E], rows: usize, r: usize) -> Vec<E> {
    data.chunks_exact(rows).map(|entry| entry[r]).collect()
}
