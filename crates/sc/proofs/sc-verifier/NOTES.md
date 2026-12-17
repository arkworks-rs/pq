# ark-sc verifier: what is extracted and proved

## What is extracted

`cargo hax extract -p ark-sc sc-verifier` (scenario in `../../hax.toml`)
translates `src/core_fns.rs`, `src/round.rs`, the prover `src/vsbw.rs`, the
composition `src/composition.rs` and the traits and types they use
(`StepRule`, `Transcript`, `Claim`, `Point`, `Error`, `Strategy`,
`Composition`, `Order`) to
`ScVerifier/Extraction/`. No external function is assumed:
`ScVerifier/Assumptions/` declares nothing and the extraction has no axiom.

`RingElement` and `FieldElement` are in ark-interop and are extracted there
(`cargo hax extract -p ark-interop interop`, to
`crates/interop/proofs/interop/lean`). `lakefile.toml` requires that project
by path, and `ScVerifier/Assumptions/TypesExternal.lean` imports
`Interop.Extraction.Types`.

## The specification

z-lean (`IOPKnowledge/StepRule.lean`, `IOPKnowledge/StepSequence.lean`): a
step of a claim reduction is an object type, a challenge type, a check
`sum obj = claim`, a rule `next obj chal`, and an error count `err` such that
two distinct valid objects give the same next claim on at most `err`
challenges (`Separates`). `sequence_soundness_prob` bounds a run of `n` such
steps, each with its own rule.

`Model.lean` gives each round its step (`roundStep`):

| | Object | Check (`sumFun q`) | Next claim | `err` |
|---|---|---|---|---|
| `coefficients`, `values` | `q`, degree `≤ d` | `q(0) + q(1)` | `q(r)` | `d` |
| `coefficients_eq`, `values_eq`, `with_eq` | `q`, degree `≤ d` | `(1 − w) q(0) + w q(1)` | `eq(w, r) · q(r)` | `d + 1` |
| `domain_sum` | `q`, degree `≤ d` | `∑_{x ∈ domain} q(x)` | `q(r)` | `d` |

`err` is the Rust `agreement_bound`. The message is the coordinates of `q`
in the round's basis (`X^i`, or Lagrange polynomials at the caller's points,
infinity for the leading coefficient), with one entry left out and derived
from the claim if the round says so (`RoundModel.polyOf`).

## What is proved

- `RoundModel.separates` (`Model.lean`): `err` is a correct error count
  for every round, in any field, characteristic 2 included.
- `coefficients_with_spec`, `values_with_spec`, `domain_sum_spec`,
  `set_eq_spec`, `with_eq_spec` (`Constructors.lean`): every `Round` a
  constructor returns represents a well-formed model round (`Represents`):
  its claim weights, its inverted Lagrange denominators and the inverse of
  the left-out weight are the model's, its finite points are distinct, and
  the left-out entry has nonzero weight.
- `verify_step_round` (`StepSpec.lean`): `verify_step` with such a `Round`
  returns `Err(Rejected)` exactly when the polynomial `q` the message
  describes has `sumFun q ≠ claim`, and otherwise `Ok((next, c))` with
  `next` the model's next claim of `q` at `c`, where `c` is what the
  transcript squeezes after absorbing the message. It never fails another
  way on a message of the right length.
- `verifier_soundness` (`Soundness.lean`): for `n` rounds whose Rust rules
  represent model rounds `Ms`, a false initial claim, and any prover whose
  message at step `j` depends only on the challenges before `j`, the
  probability over uniform challenges that the extracted verifier accepts
  every step and ends with the true final value is at most
  `∑ j, err_j / |F|`.

### As sumcheck

z-lean's sumcheck (`SumcheckProtocol`, `sumcheckProtocol` in
`SumcheckProtocol/IP/Statement.lean`) proves `∑_{x ∈ D^n} p(x) = claim` for
`p : CMvPolynomial n F`: round `j` sends a univariate polynomial of degree
`≤ indDegreeK p j`, checked by summing it over `D`, and the run ends with
the claim `p(r)`. A run of `Round` steps is that protocol when every round
sums over one domain (`Sumcheck.lean`):

| Rust round | `RoundModel.dom` | z-lean round polynomial (`RoundModel.full q`) | degree |
|---|---|---|---|
| plain Boolean | `[0, 1]` | `q` | `≤ d` |
| eq-factored (Gruen) | `[0, 1]` | `L_w · q`, `L_w(X) = (1 − w)(1 − X) + wX` | `≤ d + 1` |
| `domain_sum` | its domain | `q` | `≤ d` |

An eq-factored round checks and reduces exactly as a plain round for
`L_w · q` (`sumFun_full`, `nextFun_full`), so the degree bound z-lean
needs for it is `err = d + 1`.

- `rustProver`: the z-lean prover whose round `j` message is
  `ofUnivariate (full q_j)`, `q_j` the polynomial the Rust message
  describes (z-lean's `ofUnivariate`, `Properties/EvalFormVerifier.lean`).
- `rust_accepts_iff`: if every round's `dom` is `st.domain` and its `err`
  is at most `indDegreeK st.polynomial j`, the extracted verifier accepts
  every step from `st.claim` and ends with `p(r)` iff z-lean's verifier
  accepts that prover's transcript at `r` (`AcceptsOnChallenges`).
- `rust_sumcheck_soundness`: under the same hypotheses, if `st.claim` is
  not `honestClaim st.domain st.polynomial`, the probability over uniform
  `r` that the extracted verifier accepts every step and ends with `p(r)`
  is at most `soundnessError st.polynomial = n · maxIndDegree p / |F|`.

The value form needs no separate argument: `polyOf` already decodes a
value-form message to its polynomial, so both forms are covered.

`../check-axioms.sh` checks that the headline theorems depend only on
`propext`, `Classical.choice` and `Quot.sound`.

## Hypotheses

- `FieldLawful inst` (`Basics.lean`): the caller's `RingElement` and
  `FieldElement` impls are the operations of a Lean field `F`, `inverse`
  returns `None` exactly on zero, and `clone` returns its argument (true of
  every `Copy` type; the extracted code clones when it fills or copies a
  vector).
- `verifier_soundness` takes `F` finite (`Fintype F`), as the bound needs.
- The challenges are uniform and independent: the transcript of the run
  (`coinTranscript`) returns coin `j` at the `j`-th squeeze. This is the
  interactive protocol; Fiat–Shamir is out of scope.

## Completeness of `Vsbw`

`ProverModel.lean` states the prover on tables as functions `ℕ → F` (zero
past the end): `foldTab` binds the first variable, `roundPolyOf` is the
round polynomial `∑_k ∏_t (lo + X (hi − lo))`, `boundTabs` the tables after
`j` rounds. `mle o n f` is the multilinear extension of a table (variable
`i` reads bit `i` for `LowFirst`, bit `n − 1 − i` for `HighFirst`) and
`prodPoly o n fs` their product as z-lean's `CMvPolynomial`.

- `roundPolyOf_eq_honest`, `tabSum_eq_honestClaim`, `boundTabs_last_eq_eval`
  (`ProverModel.lean`): the round polynomial after binding `r_0, …, r_{j−1}`
  is z-lean's `honestProverMessageAt [0, 1] p j`, the table sum is
  `honestClaim [0, 1] p`, and the tables at the end hold the extensions at
  `r`, whose product is `p(r)`.
- `encode_coefficients_spec` (`EncodeSpec.lean`): for a `Round` that
  represents a well-formed model round and `q` of degree `≤ d`, the message
  `encode_coefficients` writes describes `q` (`polyOf`) for any claim `q`
  satisfies, in coefficient and value form, with or without a left-out
  entry.
- `vsbw_new_spec`, `vsbw_message_spec`, `vsbw_bind_spec`,
  `vsbw_finish_spec` (`VsbwSpec.lean`, `VsbwMessage.lean`): the extracted
  calls keep `VsbwInv` (the Rust state holds `boundTabs`); `message` writes
  the round polynomial (`round_coefficients` with `Product::accumulate`),
  `bind` folds every table, `finish` returns entry `0` of each.
- `vsbw_complete` (`VsbwComplete.lean`): for tables `f_1, …, f_a`
  (`1 ≤ a ≤ 32`) of size `≤ 2^n`, `n` below the word size, a Boolean
  `Round` of degree `a` (any encoding, any left-out entry), either order,
  any message buffers of the right length and any challenges `r`: every
  call of the run returns `Ok`; the extracted verifier (`RustAccepts`)
  accepts every message from `honestClaim [0, 1] p` and ends with `p(r)`;
  each message describes z-lean's honest round polynomial; and the product
  of `finish`'s output is `p(r)`.
- `vsbw_perfect_completeness`: so over uniform challenges the verifier
  accepts the honest run with probability `1`.

## Not proved

- The final check against the oracle (the caller's) and what the caller
  does between steps.
- `verify_step_masked`, `mask` and zero knowledge of the masked verifier.
- Completeness of `prove_step`, `EqFactored`, `Blendy` and `SmallValue`
  (not extracted yet: Aeneas rejects an early return in a loop in
  `EqFactored::new`, and fails on loops in `Blendy::new` and `SmallValue`),
  and of `Vsbw` with a composition other than `Product`.
- Fiat–Shamir: the hash-based transcript.
- Rules other than `Round` (a caller's own `StepRule`).
- A run whose rounds sum over different domains (a univariate skip, then
  Boolean rounds) is not one z-lean sumcheck; `verifier_soundness` still
  bounds it, `rust_sumcheck_soundness` does not apply.

## Toolchain

Lean 4.35.0, hax-lean v0.3.42, Aeneas
`pereq-dev/aeneas@2b9e3ea4662b48c19262be759dbb704f20c24364`, Mathlib v4.35.0,
z-lean `534328c84f8f71588cfc640dfb897747f661a3d2` (newer than the other
projects' pin, for `IOPKnowledge.StepRule` and `StepSequence`). cargo-hax
0.4.0 with the Charon and Aeneas pinned in `../../hax.toml`.

## Rust changes made for the extraction

In `Round::values_with`, the loop that inverts the Lagrange denominators no
longer returns early with `?` (Aeneas does not support an early return in a
loop): it records the failure in a flag and returns `Error::Zero` after the
loop. A point is copied into a local before it is matched. In `vsbw.rs`,
`Ord::min`, `Ord::max` and `usize::checked_shl` (no Aeneas model) are
written as comparisons. Behaviour is unchanged.
