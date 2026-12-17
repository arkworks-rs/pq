# Changelog

## Unreleased

### Added

- The crate, built on `ark-sc`'s public API.
- The field traits `RingElement` and `FieldElement` come from `ark-interop`,
  which ark-gkr depends on directly.
- `Circuit`, `Layer`, `Term`: layers listed output first, each a sparse
  sum of `coef · left · right` terms; widths need not be powers of two.
  `Circuit::grand_product`.
- `prove`: per layer, the two claims are merged by a squeezed `α` folded
  into the wiring; two-input rounds bind the right hand first, then the
  left, low variable first; each message is the values at `0` and a
  caller-supplied second point, the value at `1` left out. Optional pads
  mask every message.
- `verify` (plain) and `verify_masked`, which returns per layer a linear
  row in the pads and a product triple `(x, y, z)` with `z = x·y`, plus the
  two input claims as `Affine` values.
- `pad_count`, `layer_pads`, `evaluate`.
