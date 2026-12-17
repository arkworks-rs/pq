# ark-sc

> **This README is written for coding agents, not for people.** It is terse
> and exact on purpose. There is no `HUMANS.md` for this crate yet.

Sumcheck as a sequence of reduction steps. One step: the prover sends a
message, the verifier samples a challenge, the claim is replaced by a new
one. A sumcheck is a run of steps whose rules may differ (a univariate skip,
then Boolean rounds, for example). The crate gives the rules, a verifier
step, a prover step and provers; the caller owns the loop.

Use it when you need a sumcheck verifier or prover over your own field,
characteristic 2 included, with your own transcript, possibly masked for
zero knowledge.

**Do not use it** for a step whose next claim is not linear in the message
(every rule here is linear), or if you want one call that proves a whole
sumcheck including the final oracle check: the crate never does that check
and never owns the loop.

## The pieces

| Piece | Trait or type | Who supplies it |
|---|---|---|
| The field | `RingElement`, `FieldElement` from [`ark-interop`](https://github.com/arkworks-rs/pq/blob/main/crates/interop/README.md): depend on it directly | you |
| Fiat–Shamir | `Transcript` | you |
| The rule of one step: message layout, challenge, next claim as a linear form | `StepRule`; `Round` implements it | the crate, or you |
| The value a claim holds | `Claim`: `F` itself, or `Affine` (linear in hidden pads) | the crate, or you |
| The prover's tables and how it computes messages | `Strategy`; `Vsbw`, `EqFactored`, `Blendy`, `SmallValue` implement it | the crate, or you |
| What is summed | `Composition`; `Product` implements it | the crate, or you |
| The loop, phases, commitments, pads, the final check | none | you |

Bind the statement (circuit, public inputs, commitment roots) into the
transcript before the first step. The core absorbs each message, and nothing
else, before sampling that step's challenge.

## Example

```rust
use ark_interop::{FieldElement, RingElement};
use ark_sc::{
    prove_step, verify_step, Error, Order, Product, Round, StepRule, Strategy, Transcript, Vsbw,
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct F97(u32);
impl RingElement for F97 {
    const ZERO: Self = F97(0);
    const ONE: Self = F97(1);
    fn add(self, rhs: Self) -> Self { F97((self.0 + rhs.0) % 97) }
    fn sub(self, rhs: Self) -> Self { F97((self.0 + 97 - rhs.0) % 97) }
    fn mul(self, rhs: Self) -> Self { F97(self.0 * rhs.0 % 97) }
}
impl FieldElement for F97 {
    fn inverse(self) -> Option<Self> { (1..97).map(F97).find(|x| self.mul(*x) == F97::ONE) }
}

/// Not a hash; use a real sponge.
struct Toy(F97);
impl Transcript<F97> for Toy {
    fn absorb(&mut self, e: &[F97]) { for x in e { self.0 = self.0.mul(F97(31)).add(*x); } }
    fn squeeze(&mut self) -> F97 { self.0 = self.0.mul(F97(57)).add(F97(5)); self.0 }
}

fn main() -> Result<(), Error> {
    // Prove ∑_{x ∈ {0,1}^2} f(x) · g(x).
    let f = vec![F97(1), F97(2), F97(3), F97(4)];
    let g = vec![F97(5), F97(6), F97(7)]; // shorter than 4: the rest is zero
    let mut claim = F97(1 * 5 + 2 * 6 + 3 * 7);

    // Degree-2 rounds sent as coefficients, c_1 left out.
    let rule = Round::coefficients(2, Some(1))?;
    let mut prover = Vsbw::new(vec![f, g], 2, Order::LowFirst, Product::new(2)?, rule)?;
    let (mut pt, mut vt) = (Toy(F97(0)), Toy(F97(0)));
    for _ in 0..prover.steps() {
        let rule = prover.rule().clone();
        let mut msg = vec![F97::ZERO; rule.message_len()];
        prove_step(&mut prover, &mut pt, &mut msg)?;
        claim = verify_step(&rule, &mut vt, claim, &msg)?.0;
    }
    // The final check is the caller's: here, the claim is f(r) · g(r).
    let fr_gr = prover.finish()?;
    assert_eq!(claim, fr_gr[0].mul(fr_gr[1]));
    Ok(())
}
```

## You have / call

| You have | Call |
|---|---|
| A round polynomial sent as coefficients, entry `o` derived | `Round::coefficients(degree, Some(o))` |
| The same, sent as values at your points (`Point::Infinity` = leading coefficient) | `Round::values(&points, omit)` |
| Gruen's form: round polynomial `eq(w, X) · q(X)`, only `q` sent | `Round::coefficients_eq(degree, omit, w)`, `Round::values_eq(&points, omit, w)` |
| A univariate skip: claim `∑_{x ∈ D} q(x)` | `Round::domain_sum(&domain, degree, None)` |
| Coefficients of `q`, want the message | `rule.encode_coefficients(&coeffs, &mut out)` |
| A message and a numeric claim | `verify_step(&rule, &mut transcript, claim, &msg)` |
| A rule with several outputs | `verify_step_outputs(…, &mut next)` |
| A masked message and pads as symbolic claims | `verify_step_masked(&rule, &mut t, &claim, &msg, &pads)` → next claim, challenge, residual that must be zero |
| A message, want to subtract pads before sending | `mask(&mut msg, &pads)` |
| Tables in memory, `∑_x g(f(x))` | `Vsbw::new(tables, n, order, composition, rule)` |
| Tables in memory, `∑_x eq(w, x) · g(f(x))` | `EqFactored::new(tables, w, order, composition, omit)` |
| Tables too large for memory, read in passes, `∑_x ∏_t f_t(x)` | `Blendy::new(source, order, Product::new(d)?, rule, k, memory)` |
| Tables of small values (integers, GF(2) bits), `∑_x ∏_t f_t(x)` | implement `Small<F>` for the value type, then `SmallValue::new(&[&t1, …], n, order, Product::new(d)?, rule)` |
| A prover, a transcript, a buffer | `prove_step(&mut prover, &mut t, &mut buf)` |

Rules: claim, message and next claim.

| Rule | Claim | Next claim |
|---|---|---|
| `coefficients`, `values` | `q(0) + q(1)` | `q(r)` |
| `coefficients_eq`, `values_eq`, `with_eq` | `(1 − w) q(0) + w q(1)` | `eq(w, r) · q(r)` |
| `domain_sum` | `∑_{x ∈ D} q(x)` | `q(r)` |

A rule with nothing left out has a consistency row: `verify_step` checks it
and returns `Error::Rejected` if it fails; `verify_step_masked` returns it as
the residual. A rule with an entry left out derives that entry from the
claim instead.

## Characteristic 2

- Nothing uses the points `2, 3, …` or divides by 2. Points are yours.
- A left-out entry must have a nonzero weight in the claim; constructors
  return `Error::Zero` otherwise. In characteristic 2 that refuses `c_0` in
  a plain Boolean round (`q(0) + q(1)` does not depend on it), and most
  coefficients in a sum over a binary subspace. Use `None` for
  `domain_sum`. In Gruen's form `c_0` has weight 1 and can be left out.
- With nothing left out in a plain Boolean round over characteristic 2, the
  check does not see `c_0`; a wrong `c_0` passes the check and makes the
  next claim wrong, so it is caught later. That is the protocol, not a gap.

## Masked (zero-knowledge) use

The prover computes its message, subtracts pads (`mask`), absorbs and sends
the result. The verifier calls `verify_step_masked` with each pad as an
`Affine::hidden(index)`: it checks nothing and returns the next claim and
residuals as `constant + ∑ coef · pad[index]`. The caller hands those linear
rows to whatever proves statements about the pads (a commitment opening).
See `tests/sumcheck.rs`, `masked_run`.

## Strategies

| Strategy | Sums | Memory | Notes |
|---|---|---|---|
| `Vsbw` | `∑_x g(f(x))` | the tables | linear time; any `Round::coefficients`/`values` rule of the composition's degree |
| `EqFactored` | `∑_x eq(w, x) · g(f(x))` | the tables plus about `2 · 2^(n/2)` for eq | Gruen messages, split eq tables |
| `Blendy` | `∏_t f_t(x)` from a `Source` | `2^s` eq + `3 (d+1)^k + d · 2^k`, then `d · 2^(n − s_switch)` | stages of `k` rounds, one pass each; then in-memory rounds |
| `SmallValue` | `∏_t f_t(x)` over `&[S]` | the borrowed tables plus `d · 2^(n−1)` | round one in small-value arithmetic, then as `Vsbw` |

All take `Order::LowFirst` (variable 0, bit 0 of an index, bound first) or
`Order::HighFirst`, and tables shorter than `2^n` (missing entries are zero;
a `Source` yields all `2^n` entries, zeros included). None allocates inside
`message` or `bind`. `Blendy` and `SmallValue` give the same messages,
challenges and final values as `Vsbw` on the same tables and transcript
(`tests/streaming.rs`).

**`Blendy`** (Chiesa, Fenzi, Gruen, Zhang, ePrint 2024/524). The rounds
run in stages of `k`. At the start of a stage after `s` bound variables,
one pass over the source builds, for each assignment of the later
variables, the `2^k` window values of each table with the bound variables
fixed (through an eq table of `2^s` entries), multiplies the `d` window
polynomials in coefficient form and adds the product to an accumulator of
`(d + 1)^k` coefficients; the stage's `k` messages come from that
accumulator. At the first stage boundary where `d · 2^(n − s) ≤ memory`,
one more pass loads the partly bound tables and the rest are `Vsbw`
rounds. Passes: one per stage before the switch, plus one for the switch.
`order` must equal `source.order()` (`Error::Shape` otherwise); for
`Order::HighFirst` the source yields entries in bit-reversed index order
(see the `Source::order` doc). `memory = 0` streams every round;
`memory ≥ d · 2^n` loads everything in one pass. `n = 0` and `k = 0` are
`Error::Shape`; a source error, or a pass shorter than `2^n`, is
`Error::Source`.

**`SmallValue`** (after Bagad, Domb, Thaler and Gruen). The tables are
`&[S]` for a caller type implementing `Small<F>`: a zero, an accumulator
with `acc_one`, `acc_mul` (by a small value), `acc_add`, and lifts into `F`.
Round one multiplies small values only (about `d²/2` per pair) and lifts
`d + 1` sums; binding lifts and folds into field tables, and later rounds
are `Vsbw` rounds. One round only uses small values. The accumulator must
be exact for the sums formed (for example `u64` values below `2^16`,
`d ≤ 4`, a `u128` accumulator); GF(2) bits use AND and XOR.

## Errors

| Error | When |
|---|---|
| `Length` | a buffer or message has the wrong length |
| `Rejected` | a message fails the rule's consistency row |
| `Zero` | equal points, or a left-out entry of weight zero |
| `Sequence` | `message` twice, `bind` before `message`, `finish` early |
| `Sample` | a rule's sampler gave up (none of the crate's rules can) |
| `Shape` | unsupported degree, arity or number of variables |
| `Source` | a `Source` failed to read |

Library code does not panic.

## What is proved

The verifier core (`src/core_fns.rs`), `Round` (`src/round.rs`), `Vsbw`
(`src/vsbw.rs`) and `Product` (`src/composition.rs`) are extracted to Lean
and proved against z-lean's step-rule specification
(`IOPKnowledge/StepRule.lean`, `StepSequence.lean`) and against z-lean's
sumcheck protocol (`SumcheckProtocol`). Files, hypotheses and
limits:
[`proofs/sc-verifier/NOTES.md`](https://github.com/arkworks-rs/pq/blob/main/crates/sc/proofs/sc-verifier/NOTES.md).

- Every `Round` a constructor returns is the round its arguments describe,
  and its `agreement_bound` is a correct error count, characteristic 2
  included.
- `verify_step` with a `Round` returns `Rejected` exactly when the
  polynomial the message describes does not match the claim, and otherwise
  that polynomial's next claim at the transcript's challenge
  (`verify_step_round`).
- A run of `verify_step` calls is sound: with a false initial claim and
  uniform challenges, the verifier accepts every step and ends with the
  true final value with probability at most `∑_j agreement_bound_j / |F|`
  (`verifier_soundness`). This is the interactive protocol; Fiat–Shamir is
  out of scope.
- That run is sumcheck in z-lean's sense (`SumcheckProtocol`): when every
  round sums over one domain `D` (Boolean rounds, plain or eq-factored, or
  domain sums over the same `D`), the extracted verifier accepts every step
  and ends with `p(r)` exactly when z-lean's sumcheck verifier accepts the
  same round polynomials (`rust_accepts_iff`). So with a false claim about
  `∑_{x ∈ D^n} p(x)` it accepts with probability at most
  `n · maxIndDegree(p) / |F|` (`rust_sumcheck_soundness`, from z-lean's
  `soundness_dishonest`).
- `Vsbw` with `Product` is complete. For tables `f_1, …, f_a` of size at most
  `2^n`, any Boolean `Round` of degree `a`, either order and any challenges,
  every call of the run (`new`, `message`, `bind`, `finish`) returns `Ok`.
  The extracted verifier accepts every message from the true sum and ends
  with `p(r)`, where `p` is the product of the tables' multilinear
  extensions. Each message is z-lean's honest round polynomial for `p`, and
  the product of what `finish` returns is `p(r)` (`vsbw_complete`). So the
  verifier accepts with probability 1 (`vsbw_perfect_completeness`).

The hypothesis is that your `RingElement`/`FieldElement` impl is a field
(and `clone` is the identity, as for any `Copy` type).

## Limits

- The verifier functions allocate a few small vectors per step; the
  provers do not allocate per round.
- `Product` handles up to 32 tables. Other compositions implement
  `Composition` themselves.
- Proved in Lean: the verifier with `Round` rules only (see "What is
  proved"). The masked verifier, zero knowledge, the provers and
  Fiat–Shamir are not proved.
- Not done: window provers; `Blendy` and `SmallValue` for compositions
  other than `Product`, or with Gruen's eq factor; small-value rounds past
  round one; `Unreduced` is not used by any strategy yet (`SmallValue`
  multiplies small values, not field elements, so it has its own trait
  `Small`).
