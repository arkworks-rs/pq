# ark-gkr

> **This README is written for coding agents, not for people.** It is terse
> and exact on purpose. There is no `HUMANS.md` for this crate yet.

Layered GKR on [`ark-sc`](../sc/README.md). A circuit is a list of layers;
each layer is a sparse quadratic form `V[g] = ∑ coef · W[l] · W[r]` of the
layer below. The prover reduces a claim about the output, layer by layer,
to two claims about the input. Plain proofs are checked by the verifier;
masked proofs are turned into linear rows and product triples over the
pads, for a commitment backend to prove.

Use it when you have a layered arithmetic circuit over your own field
(characteristic 2 included) and a way to check claims about its input.

**Do not use it** for circuits whose layers read layers other than the one
directly below (copy the wires through instead), or when you need a
specific existing GKR's proof bytes: the message order and contents follow
Longfellow's layered GKR, but the transcript is yours, so bytes match only
if your transcript does.

## Example

```rust
use ark_gkr::{evaluate, prove, verify, Circuit, Error};
use ark_interop::{FieldElement, RingElement};
use ark_sc::Transcript;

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
/// Not a hash; use a real sponge, and absorb the circuit and statement first.
struct Toy(F97);
impl Transcript<F97> for Toy {
    fn absorb(&mut self, e: &[F97]) { for x in e { self.0 = self.0.mul(F97(31)).add(*x); } }
    fn squeeze(&mut self) -> F97 { self.0 = self.0.mul(F97(57)).add(F97(5)); self.0 }
}

fn main() -> Result<(), Error> {
    // The product of four inputs, as a binary tree of two layers.
    let circuit = Circuit::grand_product(2);
    let input = [F97(2), F97(3), F97(5), F97(7)];
    let second = F97(2); // round messages: values at 0 and 2; the value at 1 is derived

    let (proof, output, _) = prove(&circuit, &input, &[], second, &mut Toy(F97(1)), None)?;
    assert_eq!(output, F97(210 % 97));

    let claims = verify(&circuit, &proof, &[], output, second, &mut Toy(F97(1)))?;
    // The input claims are the caller's to check.
    assert_eq!(evaluate(&input, &claims.right_point), claims.at_right);
    assert_eq!(evaluate(&input, &claims.left_point), claims.at_left);
    Ok(())
}
```

## You have / call

| You have | Call |
|---|---|
| Layers of `(out, left, right, coef)` terms | `Circuit { layers }` (output layer first), `circuit.check()` |
| A product of `2^k` values | `Circuit::grand_product(k)` |
| An input, an output point, a transcript | `prove(&circuit, &input, &out_point, second, &mut t, None)` → proof, output value, input claims |
| The same, zero knowledge | `prove(…, Some(&pads))` with `pad_count(&circuit)` pads |
| A plain proof | `verify(&circuit, &proof, &out_point, output_value, second, &mut t)` → input claims |
| A masked proof | `verify_masked(…)` → rows that must be zero, product triples, input claims linear in the pads |
| Input claims and the input | `evaluate(&input, &point)` |

`second` is the point, besides 0, at which round polynomials are sent:
2 in an odd-characteristic field, a generator of a subfield (or any element
other than 0 and 1) in characteristic 2.

## The protocol

For each layer, output first:

1. Sample `α`. The two incoming claims `c0` (at `g0`) and `c1` (at `g1`)
   merge into `c0 + α c1`, a claim about
   `∑_{l, r} Q(l, r) W(l) W(r)` with
   `Q(l, r) = ∑_terms coef · (eq(g0, out) + α eq(g1, out))`.
   The first layer starts with `g0 = g1 = out_point` and `c0 = c1 =` the
   output value.
2. A sumcheck over the input variables of `l` and `r`: degree 2, variable
   by variable from the low bit, for each variable the right input first,
   then the left. Messages: the round polynomial at 0 and at `second`.
3. The prover sends `W` at the right point `R` and at the left point `L`.
   The verifier evaluates `Q` at `(L, R)` from the terms and checks the
   final claim equals `Q · W(R) · W(L)`.
4. The next layer's claims are `W(R)` at `R` and `W(L)` at `L`.

After the last layer the two claims are about the circuit's input.

## Masked proofs

Every round value and both end values are sent minus a pad. Per layer with
`v` input variables: `2` pads per round (`4v` in all), then the pads of
`W(R)`, `W(L)` and their product, `4v + 3` in all, layer after layer
(`pad_count`). The prover checks that each product pad is the product of
the two before it.

`verify_masked` returns:
- `rows`: one per layer, `final claim − Q (s0 + pad_x)(s1 + pad_y)` with
  the product `pad_x · pad_y` replaced by `pad_z`, linear in the pads;
  each must be zero;
- `triples`: `(x, y, z)` with `pad_z = pad_x · pad_y`, one per layer;
- the input claims, linear in the pads.

The caller's backend proves all of them about committed pads. The pads
hide every value sent; the backend's proof is what makes the result zero
knowledge.

## Not done

- Layers reading more than the layer below (Virgo++), repeated
  sub-circuits (copies), Libra's two-phase prover, LogUp layers. The
  sumcheck steps of each are `ark-sc` rules; their layer logic is not
  written.
- The prover recomputes each round from the sparse terms (time proportional
  to the number of terms per round). No parallelism, no SIMD.
- Longfellow's per-layer assertion challenge `β`: assertions here are
  terms whose output wire must be zero, checked through the output claim.
