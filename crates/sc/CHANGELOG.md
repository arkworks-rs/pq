# Changelog

## Unreleased

### Added

- The crate. Traits `StepRule`, `Strategy`, `Claim`, `Transcript`,
  `Composition`, `Source`, `Unreduced`; `Point`, `Order`, `Error`.
- Lean proofs of the verifier with `Round` rules: the constructors, one
  `verify_step`, and soundness of a run
  (`proofs/sc-verifier/NOTES.md`).
- Lean proof that a run of the verifier is z-lean's sumcheck protocol, with
  its soundness bound `n · maxIndDegree(p) / |F|` (`rust_accepts_iff`,
  `rust_sumcheck_soundness`).
- Lean proof that `Vsbw` with `Product` is complete: the extracted verifier
  accepts its run from the true sum, and its messages are z-lean's honest
  prover's (`vsbw_complete`, `vsbw_perfect_completeness`).
- The field is any type implementing `RingElement` and `FieldElement` of
  `ark-interop`; depend on that crate for them (ark-sc does not re-export
  them).
- `Round`: Boolean rounds in coefficient and value form, Gruen's
  eq-factored form (`coefficients_eq`, `values_eq`, `with_eq`), and the
  domain sum of a univariate skip; any entry may be left out and derived
  from the claim when its weight is nonzero.
- `verify_step`, `verify_step_outputs`, `verify_step_masked`, `prove_step`,
  `mask`.
- `Affine`, a claim linear in hidden values.
- `Product`, the product of tables.
- Provers `Vsbw` and `EqFactored` (split eq tables), both binding orders,
  tables shorter than `2^n`.
- `Blendy`, a streaming prover for a product of tables read from a
  `Source`: stages of `k` rounds with one pass each, then the in-memory
  rounds once the tables fit a caller-given bound; both orders.
- `SmallValue` and the trait `Small`: round one over tables of small values
  in small-value arithmetic only, then `Vsbw` rounds; both orders.
- `Source::order` now states the entry order of a pass (bit-reversed for
  `Order::HighFirst`).
