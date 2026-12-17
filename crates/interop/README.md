# ark-interop

> **This README is written for coding agents, not for people.** It is terse
> and exact on purpose. The text for humans is
> [HUMANS.md](https://github.com/arkworks-rs/pq/blob/main/crates/transforms/HUMANS.md).

The two traits the `ark-*` crates agree on for arithmetic: `RingElement` (an
element of a commutative ring) and `FieldElement` (an element of a field). No
dependencies, `no_std`, no `unsafe`, and nothing else in the crate.

The crates take your type through these traits: `ark-transforms` (evaluation
domains), `ark-codes` (Reed–Solomon). No crate ships a field you must use;
implement the traits for your own.

## The laws

`RingElement`: `add` and `mul` are associative and commutative with
identities `ZERO` and `ONE`, `mul` distributes over `add`, and `sub` undoes
`add`. `FieldElement`: `inverse` returns `None` for `ZERO` and the
multiplicative inverse of every other element.

The crates rely on these laws and do not check them. The Lean proofs of
`ark-transforms` and `ark-codes` assume them of your impls.

## Implementing them

The integers modulo 17:

```rust
use ark_interop::{FieldElement, RingElement};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct F17(u8);

impl RingElement for F17 {
    const ZERO: Self = F17(0);
    const ONE: Self = F17(1);
    fn add(self, rhs: Self) -> Self {
        F17((self.0 + rhs.0) % 17)
    }
    fn sub(self, rhs: Self) -> Self {
        F17((self.0 + 17 - rhs.0) % 17)
    }
    fn mul(self, rhs: Self) -> Self {
        F17(((self.0 as u16 * rhs.0 as u16) % 17) as u8)
    }
}

impl FieldElement for F17 {
    fn inverse(self) -> Option<Self> {
        (1..17).map(F17).find(|x| self.mul(*x) == F17::ONE)
    }
}

assert_eq!(F17(3).mul(F17(6)), F17(1));
assert_eq!(F17(3).inverse(), Some(F17(6)));
assert_eq!(F17::ZERO.inverse(), None);
```

## Depending on it

Depend on `ark-interop` directly and import the traits from it. No crate
re-exports them, so there is one path to each trait.
