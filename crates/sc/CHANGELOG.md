# Changelog

## Unreleased

### Added

- `ZeroCheckBuffers` reuses window scratch across matching runs. Parallel passes split work into four ranges per worker.

- Three-variable windows can fold packed words directly into the product accumulators. The GFNI path transposes packed word pairs before folding into the product lanes.

- `Kernels::word_window3`: the packed three-variable window over a run of
  blocks, with the low suffix weights given as three factors, so that a
  kernel can fold them into its bit maps. `WindowPass` uses it when `e_lo`
  factors (checked entry by entry); `Hw` runs `ark-hardware`'s
  `word_window3`.
- `Kernels::word_window3_store`: the same for the stored pass whose prefix
  binds three variables (nine bits per entry), writing the bound entries of
  `a` and `b`; used by `WindowPass::run_store_with` under the same
  conditions.

### Changed

- `Hw::fold_high_bits` with `parallel`: each worker claims tiles of 1024
  rows from a shared counter and sums them into its own sums in
  `ark-hardware`'s plane layout (`fold_high_bits_planes`); the sums are added
  and converted once, chunk by chunk, instead of one full-length partial
  vector per chunk of rows.

- `ZeroCheck` and `RsSkip` accept a point without the skipped variables' coordinates: no eq factor on them
  (`E(z) = 1`).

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
- `ZeroCheck`, a prover for `∑_x eq(r, x) (a b − c)(x) = claim` over
  `Table`s: an optional skip, windows of 1 to 4 rounds read in one pass
  each, then in-memory eq-factored rounds once the tables fit a memory
  bound. Rounds use `Round::coefficients(3, Some(1))`; the rule type
  `ZeroCheckRule` dispatches the first step to the skip's rule.
  `ZeroCheckConfig`, `ZeroCheckOutput`; `capture` for a table bound by the
  skip and by caller weights on high variables.
- The trait `Table` (`read`, `fold_low`, `fold_high`) with `Values`,
  `Smalls` and `Bits` (subset-sum tables per byte, no multiplication per
  entry); the function `fold_high`.
- `MulSub`, the composition `a · b − c`.
- `EqPoint`, an eq point with coordinates marked fixed.
- `eq_round`, the round polynomial of a degree-2 eq-factored round from the
  claim, `G(1)` and `G(∞)`.
- The trait `SkipKernel`, the univariate skip `RsSkip` (verifier side
  `Round::domain_sum`) and `NoSkip`.
- `WindowPass`, `window_round`, `memory_round` and `MAX_WINDOW`: the
  zero-check's passes for a caller with its own schedule.
- The trait `Kernels` and its generic implementation `Portable`.
- Feature `parallel` (optional dependency `rayon`): the zero-check passes
  split over threads with results equal to the serial ones.
- `Kernels::eq_round_into` (bind into separate outputs) and
  `Kernels::window_products` (the products of a window), both with portable
  defaults; `WindowPass::run_with::<T, K>` takes the window products from
  `K`. `ZeroCheck`'s in-memory rounds bind from one set of buffers into
  another (no compaction after a split pass) and skip a `c` with no stored
  entries.
- `ZeroCheckBuffers`, `ZeroCheck::build_in` and `ZeroCheck::finish_in`: the
  in-memory buffers handed from one zero-check to the next, reused without
  zeroing when long enough.
- `ZeroCheck` materializes the tables and takes the first in-memory round's
  sums in one pass, chunk by chunk. A window pass skips the blocks past the
  stored entries of `a` or of `b` (a zero product) and splits only the
  remaining blocks over the threads.
- `ZeroCheck` runs windows to the end: from the first boundary where the
  tables fit `memory`, each window pass also stores the tables bound so far
  (`WindowPass::run_store_with`) and the next reads those, binding the
  previous window's variables (`Kernels::fold_values`, portable default).
  This replaces the materializing pass and the round-by-round in-memory
  phase; messages and results are unchanged. `ZeroCheckBuffers` holds the
  two sets of stored tables (the eq table is gone).
- `Kernels::store_values` (portable default: a copy): a window pass that
  stores folds each block into its buffer, takes the products from there
  and copies the block to the store through it.
- Feature `hardware` (optional dependency `ark-hardware` with `gf2-128`):
  `Hw`, the `Kernels` of GF(2^128) (`ark-hardware`'s `Element`) on
  `ark-hardware`'s AVX-512 zero-check kernels, equal to `Portable` bit for
  bit.
