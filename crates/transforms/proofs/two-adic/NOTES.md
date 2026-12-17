# `two-adic`: the radix-2 transform against polynomial evaluation on a coset

What is extracted, what is proved about it, and what is not. Every claim
names the file that holds it. Paths are relative to `lean/`.

## What is extracted

`cargo hax extract -p ark-transforms two-adic` (scenario in
`../../hax.toml`) translates all of `src/two_adic.rs` and `check_shape` from
`src/lib.rs` to `TwoAdic/Extraction/`. That covers `TwoAdic::coset`, `new`,
the private `has_order`, `powers`, `points`, `root_power`, `point_at`,
`transform`, `bit_reverse`, `reverse_bits_u64`, `butterfly_layer`,
`butterfly_layer_one`, `butterfly_block`, `butterfly_halves`,
`butterfly_first` and `scale_entries`, and the `Domain` methods `log_size`, `point`, `basis_row`,
`forward_rows`, `inverse_rows`. The derived `Debug` impl is excluded (Aeneas
mistranslates it). No external function is assumed: `TwoAdic/Assumptions/`
is empty and the extraction has no axiom.

`RingElement` and `FieldElement` are in ark-interop and are extracted there
(`cargo hax extract -p ark-interop interop`, to
`crates/interop/proofs/interop/lean`). `lakefile.toml` requires that project
by path, and `TwoAdic/Assumptions/TypesExternal.lean` imports
`Interop.Extraction.Types`, so the names `ark_interop.RingElement` and
`ark_interop.FieldElement` resolve.

This project does not depend on the subspace project
(`../subspace/lean`); it has its own copy of `check_shape` and of a few
slice lemmas.

## What is proved

`lake build` passes with no `sorry`. `../check-axioms.sh` checks that the
theorems marked (*) depend only on `propext`, `Classical.choice` and
`Quot.sound`.

The statements hold over any field `E`. `ω` is the root, `n` the
`log_size`, `shift` the coset shift (1 for `new`). The points are
`shift · ω^i` for `i < 2^n`. The layout of several rows is entry-major:
entry `j` of row `r` is at index `j * rows + r`.

`TwoAdic/Verification/Model.lean`, mathematics only:

- `layers_eval` (*): if an array is permuted by `n`-bit reversal and then
  goes through layers `s = 0, …, n-1`, where layer `s` is the butterfly
  `(u, v) := (u + v·t, u − v·t)` on blocks of `2^(s+1)` with
  `t = ω^(j · 2^(n-s-1))` at offset `j`, then entry `i` of the result is
  `∑_j c_j · ω^(i·j)`. Needs `ω` a primitive `2^n`-th root of unity
  (`layers_eval_of_neg`: `ω^(2^(n-1)) = −1` is enough).
- `forward_eval` (*): scaling coefficient `j` by `shift^j` first gives
  `∑_j c_j · (shift · ω^i)^j`, the polynomial at point `i`.
- `forward_eq_reedSolomonEncode` (*): for a message of length `k ≤ 2^n`
  followed by zeros, that is entry `i` of z-lean's `reedSolomonEncode`
  (`github.com/z-tech/z-lean`, pinned in `lakefile.toml`) on the domain
  `shift · ω^0, shift · ω^1, …` (`cosetConfig`).
- `inverse_eval`, `forward_inverse` (*): the same layers with `ω⁻¹`, then
  `· (2^n)⁻¹ · shift⁻¹^i`, return the coefficients of a word that is an
  evaluation, and for any word return coefficients that evaluate back to it.
- `coset_check_iff` (*): `ω^(2^n) = 1` and (`n = 0` or `ω^(2^(n-1)) ≠ 1`)
  iff `ω` is a primitive `2^n`-th root of unity.
- `point_injective` (*): the `2^n` points are distinct.
- `evalCode_eq_linearMap` (*): `evalCode n ω shift c`, the evaluations of
  `∑_j c_j X^j` for a message `c` of length `k`, is z-lean's
  `reedSolomonLinearMap` on `cosetConfig`.
- `evalCode_minDistance` (*): for `1 ≤ k ≤ 2^n` the least Hamming distance
  between the codewords of two distinct messages is `2^n − k + 1`.

`TwoAdic/Verification/Construct.lean`, the constructors:

- `coset_spec` (*): `coset(root, log_size, shift)` returns, and what it
  returns is, in this order,
  - `Err(TooLarge)` when `log_size ≥ usize::BITS`;
  - `Err(Root)` when `root` does not have order exactly `2^log_size`
    (`HasOrder`);
  - `Err(Shift)` when `shift = 0`;
  - `Err(Characteristic)` when `2^log_size = 0` in the field;
  - otherwise `Ok(s)` with `WF s root shift log_size`.
- `new_spec` (*): `new(root, log_size)` is the same with `shift = 1`.

`TwoAdic/Verification/Points.lean`:

- `hasOrder_iff` (*): `HasOrder ω n` iff `IsPrimitiveRoot ω (2^n)`.
- `point_spec` (*): `point(i)` returns `Some(shift · ω^i)` for `i < 2^n` and
  `None` otherwise. `log_size_spec` (*): `log_size()` is `n`.
  `root_power_spec`: the private `root_power(i)` is `ω^i`, read from the
  half-size table with a negation above the middle.
- `basis_row_spec` (*): `basis_row(i, out)` returns `Err(Index)` for
  `i ≥ 2^n`, then `Err(Length)` for `out.len() > 2^n`, with `out`
  unchanged; otherwise `Ok` and `out[j] = (shift · ω^i)^j`.

`TwoAdic/Verification/BitRev.lean`, `Layer.lean`, `Transform.lean`,
`Scale.lean`, the pieces:

- `reverse_bits_u64_spec`: `reverse_bits_u64` is `BitVec.reverse` on 64
  bits (`swar_eq_reverse`, from `swar_getLsbD`, one `simp` case per bit, so
  the kernel checks it; `bv_decide` would add axioms). `reversed_index`:
  shifting the result right by `64 - n` gives `bitrev n i` for `i < 2^n`.
  `bit_reverse_spec`: `bit_reverse` permutes every row by `n`-bit reversal.
- `butterfly_layer_spec`: `butterfly_layer`, for any number of rows, returns
  and is one layer of the model (`IsLayer2`) on every row.
  `butterfly_layer_one_spec` (`LayerOne.lean`): `butterfly_layer_one`, the
  loop `transform` runs when there is one row and `half > 1`, is the same
  layer. Each block goes through `block_halves_spec` (the two halves cut
  with `split_at_mut`, the result glued back by its write-back functions)
  and `butterfly_halves_spec` (the loop on the two halves).
  `butterfly_first_spec`: `butterfly_first`, the layer `half = 1` on one
  row, is `IsLayer2 1 B (fun _ => 1)`; `transform_loop_spec` uses
  `table[0] = 1` to match it with the table.
- `transform_spec`: `transform` is the bit reversal followed by the `n`
  layers, on every row.
- `scale_entries_spec`: `scale_entries` multiplies entry `j` of every row by
  `table[j]`. The tables are in the struct: `coset_spec` shows that for a
  shift other than 1 they hold `shift^j` and `(2^n)⁻¹ · shift⁻¹^j` for
  `j < 2^n` (the `WF` fields `shift_powers` and `inverse_scale`).
  `powers_from_spec`: `powers_from(start, base, count)` is `start · base^j`.
- The twiddles are read from a table laid out layer by layer: entry
  `2^s - 1 + j`, for `j < 2^s`, is `ω^(j · 2^(n-s-1))`, the twiddle at offset
  `j` of the layer with `half = 2^s`. `layered_spec` (`Construct.lean`):
  `layered(table)` builds that layout from a table of `ω^j`;
  `coset_spec` shows the struct holds it for `ω` and for `ω⁻¹` (the `WF`
  fields `layers` and `inverse_layers`).

`TwoAdic/Verification/Rows.lean`, the transforms. Each takes `rows ≥ 1` and
`data.len() = 2^n · rows`:

- `forward_rows_eval` (*): `forward_rows(rows, data)` returns `Ok`, and
  entry `i` of row `r` of the output is `∑_{j < 2^n} c_j · (shift · ω^i)^j`,
  where `c` is row `r` of the input.
- `forward_rows_evalCode` (*): when every row is a message `c_r` of
  `k ≤ 2^n` entries followed by zeros, row `r` of the output is
  `evalCode n ω shift c_r`, z-lean's Reed–Solomon codeword.
- `inverse_rows_interpolate` (*): `inverse_rows` returns `Ok`, and each
  output row, read as coefficients, evaluates back to the input row at every
  point.
- `inverse_rows_eval` (*): if input row `r` is the evaluation of
  coefficients `c_r`, output row `r` is `c_r`.
- `inverse_rows_forward_rows`, `forward_rows_inverse_rows` (*): running one
  then the other returns `Ok` twice and gives back `data`.
- `forward_rows_error_spec`, `inverse_rows_error_spec` (*): zero rows give
  `Err(Rows)`, a length other than `2^n · rows` gives `Err(Length)`, and
  `data` is unchanged.

The specs are total: each says the call returns, so none of these functions
panics, overflows or indexes out of range under the stated hypotheses.

## Hypotheses of the theorems about the Rust

- `RingLawful inst` (`Basics.lean`): the `add`, `sub` and `mul` of the
  caller's `RingElement` impl return, and return the field's sum, difference
  and product; `ZERO` and `ONE` are 0 and 1; `==` and `!=` return whether
  their arguments are equal. `E` is a Lean `Field`, of any characteristic.
- `FieldLawful inst`, for `coset_spec` and `new_spec`: `RingLawful`, and
  `inverse` returns `None` on 0 and `Some(a⁻¹)` otherwise.
- `WF self ω shift n`, for every theorem about a method: the struct has
  `log_size = n < usize::BITS`, `ω` of order `2^n`, a nonzero `shift` with
  its inverse, the inverse of `2^n`, and the two tables `ω^j` and `ω⁻¹^j`
  for `j < 2^n / 2`. `coset_spec` proves it of every struct `coset` or `new`
  returns. There is no `_of_coset` restatement without `WF`: compose with
  `coset_spec`.

## Not proved

- That a concrete Rust type satisfies `RingLawful` or `FieldLawful`. Every
  theorem takes it as a hypothesis.
- `ReedSolomon<TwoAdic>` of ark-codes. The ark-codes proofs
  (`crates/codes/proofs/reed-solomon/NOTES.md`) are for `ReedSolomon<Subspace>`
  only. `forward_rows_evalCode` and `evalCode_minDistance` here are the
  facts about the domain that such a proof would use.

## Toolchain

Lean 4.35.0, hax-lean v0.3.42, Aeneas
`pereq-dev/aeneas@2b9e3ea4662b48c19262be759dbb704f20c24364`, Mathlib v4.35.0,
z-lean `9a3b678842b359ad00c875cb9472db87aa11a143`; the same revisions as
`../subspace`. cargo-hax 0.4.0 with the Charon and Aeneas pinned in
`../../hax.toml`. hax writes `lakefile.toml` once; the z-lean and Mathlib
requirements in it are added by hand.

## Rust changes made for the extraction

`src/two_adic.rs` uses index `while` loops instead of iterator adaptors
(`chunks_exact_mut`, `zip`, `iter_mut`), which Aeneas does not translate:

- The butterfly moved to a private `butterfly_layer` that indexes
  `data[low + r]` and `data[high + r]`.
- Aeneas has no model of `usize::reverse_bits` (or `u64::rotate_left`).
  `bit_reverse` computes `j` with `reverse_bits_u64`, six shift-and-mask
  swaps, then a shift right by `64 - log_size`.
- `butterfly_halves` takes the two halves as one pair, not as two `&mut`
  arguments. Two `&mut` arguments tell LLVM the halves do not overlap; it
  then vectorizes the loop, which for a 64-bit field is about 60% slower on
  Neoverse cores than the scalar loop (measured on the GitHub ARM runners).
  Aeneas rejects a loop over slices cut by `split_at_mut` in the same
  function ("Could not match the contexts"), so the loop is in its own
  function, and the cut is in `butterfly_block`.
- `has_order` squares `log_size − 1` times, then tests the result and its
  square. Aeneas could not find the invariant of the earlier loop. It does
  the same multiplications and accepts the same roots.
- A private `points()` replaces calls to the trait method `size()` from
  inherent methods.

No public item or behaviour changed. The speed against a hand-written NTT
is measured by `benches/benches/ntt_shape.rs` and gated in CI.
