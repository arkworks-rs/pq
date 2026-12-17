# Changelog

## Unreleased

### Added

- The crate. Traits `StepRule`, `Strategy`, `Claim`, `Transcript`,
  `Composition`, `Source`, `Unreduced`; `Point`, `Order`, `Error`.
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
