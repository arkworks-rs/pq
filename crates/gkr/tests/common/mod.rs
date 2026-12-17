//! Fields, a transcript and helpers shared by the tests.
#![allow(dead_code, unreachable_pub)]

use ark_interop::{FieldElement, RingElement};
use ark_sc::Transcript;
use ark_transforms::gf2_128::Element;

/// The integers modulo 2^61 − 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct F61(pub u64);

const P: u64 = (1 << 61) - 1;

impl RingElement for F61 {
    const ZERO: Self = F61(0);
    const ONE: Self = F61(1);
    fn add(self, rhs: Self) -> Self {
        let s = self.0 + rhs.0;
        F61(if s >= P { s - P } else { s })
    }
    fn sub(self, rhs: Self) -> Self {
        F61(if self.0 >= rhs.0 {
            self.0 - rhs.0
        } else {
            self.0 + P - rhs.0
        })
    }
    fn mul(self, rhs: Self) -> Self {
        let p = u128::from(self.0) * u128::from(rhs.0);
        let s = (p as u64 & P) + (p >> 61) as u64;
        F61(if s >= P { s - P } else { s })
    }
}

impl FieldElement for F61 {
    fn inverse(self) -> Option<Self> {
        if self.0 == 0 {
            return None;
        }
        let (mut b, mut e, mut r) = (self, P - 2, F61::ONE);
        while e > 0 {
            if e & 1 == 1 {
                r = r.mul(b);
            }
            b = b.mul(b);
            e >>= 1;
        }
        Some(r)
    }
}

/// A deterministic generator.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

/// A field the tests run over.
pub trait TestField: FieldElement + core::fmt::Debug {
    fn random(rng: &mut Rng) -> Self;
    fn small(v: u64) -> Self;
}

impl TestField for F61 {
    fn random(rng: &mut Rng) -> Self {
        F61(rng.next() % P)
    }
    fn small(v: u64) -> Self {
        F61(v % P)
    }
}

impl TestField for Element {
    fn random(rng: &mut Rng) -> Self {
        Element(u128::from(rng.next()) << 64 | u128::from(rng.next()))
    }
    fn small(v: u64) -> Self {
        Element(u128::from(v))
    }
}

/// A toy sponge: enough for tests, not a hash.
pub struct Toy<F> {
    state: F,
    k: F,
}

impl<F: TestField> Toy<F> {
    pub fn new() -> Self {
        Toy {
            state: F::small(7),
            k: F::small(0x9e37_79b9_7f4a_7c15),
        }
    }
}

impl<F: TestField> Transcript<F> for Toy<F> {
    fn absorb(&mut self, elements: &[F]) {
        for e in elements {
            self.state = self.state.mul(self.k).add(*e).add(F::ONE);
        }
    }
    fn squeeze(&mut self) -> F {
        self.state = self.state.mul(self.state).mul(self.k).add(F::small(3));
        self.state
    }
}

/// The multilinear extension of `t` (padded with zeros to 2^n) at `point`,
/// where `point[v]` is the coordinate of variable `v` (bit `v` of an index).
pub fn mle<F: TestField>(t: &[F], n: usize, point: &[F]) -> F {
    let mut v: Vec<F> = (0..1usize << n)
        .map(|i| t.get(i).copied().unwrap_or(F::ZERO))
        .collect();
    for p in point.iter().take(n) {
        let half = v.len() / 2;
        v = (0..half)
            .map(|k| v[2 * k].add(p.mul(v[2 * k + 1].sub(v[2 * k]))))
            .collect();
    }
    v[0]
}

pub fn eq_at<F: TestField>(w: &[F], x: usize) -> F {
    w.iter().enumerate().fold(F::ONE, |acc, (v, wv)| {
        acc.mul(if x >> v & 1 == 1 {
            *wv
        } else {
            F::ONE.sub(*wv)
        })
    })
}

pub fn horner<F: TestField>(c: &[F], x: F) -> F {
    c.iter().rev().fold(F::ZERO, |a, ci| a.mul(x).add(*ci))
}
