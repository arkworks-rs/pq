# `subspace`: the additive transform against the novel-basis encoding

What is extracted, what is proved about it, and what is not. Every claim
names the file that holds it. Paths are relative to `lean/`.

## What is extracted

`cargo hax extract -p ark-transforms subspace` (scenario in
`../../hax.toml`) translates all of `src/subspace.rs` and `check_shape` from
`src/lib.rs` to `Subspace/Extraction/`. That covers `Subspace::affine`,
`new`, `basis`, `offset`, the private `points`, `normalized_at`,
`forward_layer`, `inverse_layer`, and the `Domain` methods `log_size`,
`point`, `basis_row`, `forward_rows`, `inverse_rows`. The derived `Debug`
impl is excluded (Aeneas mistranslates it). No external function is assumed:
`Subspace/Assumptions/` is empty and the extraction has no axiom.

`RingElement` and `FieldElement` are in ark-interop and are extracted there
(`cargo hax extract -p ark-interop interop`, to
`crates/interop/proofs/interop/lean`). `lakefile.toml` requires that project
by path, and `Subspace/Assumptions/TypesExternal.lean` imports
`Interop.Extraction.Types`, so the names `ark_interop.RingElement` and
`ark_interop.FieldElement` resolve.

`two_adic.rs` is extracted and proved separately: `../two-adic/NOTES.md`.

## What is proved

`lake build` passes with no `sorry`. `../check-axioms.sh` checks that the
theorems marked (*) depend only on `propext`, `Classical.choice` and
`Quot.sound`.

The specification is `LinearCodes.NovelBasis.encode` from z-lean
(`github.com/z-tech/z-lean`, pinned in `lakefile.toml`), over any field of
characteristic 2.

`Subspace/Verification/Model.lean`, mathematics only:

- `layers_encode` (*): if an array goes through layers `m-1, …, 0`, where
  layer `L` is the butterfly `u = a + t·b; (a, b) := (u, u + b)` on blocks of
  `2^(L+1)` with `t = Ŵ_L` at the first point of the block, then entry `i`
  of the result is `encode β m (2^m) (2^m) pt c i`: the polynomial with
  novel-basis coefficients `c`, evaluated at point `i` of the affine
  subspace. Needs `W_L(β_L) ≠ 0` for every `L < m` (linear independence).
- `What_eval_pt`: `Ŵ_L` at point `i` is `Ŵ_L(offset)` plus `Ŵ_L(β_s)` over
  the set bits `s ≥ L` of `i`.

`Subspace/Verification/Refine.lean`, about the extracted Rust:

- `normalized_at_spec`: `normalized_at(layer, index)` returns
  `Ŵ_layer(point(index))`.
- `forward_layer_spec`: `forward_layer(layer, rows, data)`, for any number
  of rows, returns and is one layer of the model (`IsLayer`).
- `forward_rows_encode` (*): `forward_rows(1, data)` on `2^m` elements
  returns `Ok` and entry `i` of the output is
  `encode β m (2^m) (2^m) pt data i`.
- `forward_rows_encode_message` (*): the same when `data` is a message of
  `k ≤ 2^m` elements followed by zeros: entry `i` is
  `encode β m k (2^m) pt c i`.

`Subspace/Verification/Affine.lean`, about the extracted constructor:

- `affine_spec` (*): over a field of characteristic 2, `affine(basis,
  offset)` returns, and what it returns is one of
  - `Err(TooLarge)`, exactly when there are `usize::BITS` basis vectors or
    more;
  - `Err(Basis)`, and then `W_L(β_L) = 0` for some `L` below the dimension;
  - `Ok(s)`, and then `s` satisfies `WF` and `W_L(β_L) ≠ 0` for every `L`.

  Here `β` is the `basis` slice and `m` its length. It never returns
  `Err(Characteristic)` in characteristic 2.
- `forward_rows_encode_of_affine` (*): for any `Subspace` that `affine`
  returned, `forward_rows(1, data)` on `2^m` elements returns `Ok` and entry
  `i` of the output is `encode β m (2^m) (2^m) pt data i`. This is
  `forward_rows_encode` with its two hypotheses about the struct discharged
  by `affine_spec`.

`Subspace/Verification/Independence.lean`, linear independence:

- `InSubsetSpan β i x`: `x` is a sum of some of `β_0, …, β_{i-1}` (the
  GF(2)-span). `SubsetSumIndependent β n`: no nonempty subset of
  `β_0, …, β_{n-1}` sums to zero (linear independence over GF(2)). Both are
  stated with subset sums, so no `Algebra (ZMod 2)` instance is needed.
- `Wpoly_eval_eq_zero_iff_mem_span` (*): if `W_L(β_L) ≠ 0` for every
  `L < i`, then `W_i(x) = 0` iff `x` is in the span of `β_0, …, β_{i-1}`.
- `independent_iff_Wpoly_ne_zero` (*): `SubsetSumIndependent β n` iff
  `W_L(β_L) ≠ 0` for every `L < n`.
- `monomial_independent` (*): `1, x, …, x^(n-1)` are independent when
  `n ≤` the degree of the minimal polynomial of `x` over GF(2).
- `affine_spec_independent` (*): `affine_spec` with `W_L(β_L) ≠ 0` replaced by
  independence: below `usize::BITS` basis vectors, `affine` returns
  `Err(Basis)` exactly when the basis is linearly dependent over GF(2), and
  `Ok(s)` with `WF` exactly when it is independent.

`Subspace/Verification/Rows.lean`, several rows. The layout is entry-major:
entry `j` of row `r` is at index `j * rows + r`.

- `forward_rows_encode_rows` (*): `forward_rows(rows, data)` with
  `rows ≥ 1` and `data.len() = 2^m · rows` returns `Ok`, and entry
  `i * rows + r` of the output is `encode β m (2^m) (2^m) pt c_r i`, where
  `c_r` is row `r` of the input. Same hypotheses as `forward_rows_encode`.
- `forward_rows_encode_message_rows` (*): the same when every row `r` is a
  message `c_r` of `k ≤ 2^m` entries followed by zeros: entry `i * rows + r`
  is `encode β m k (2^m) pt c_r i`.
- `forward_rows_encode_rows_of_affine`,
  `forward_rows_encode_message_rows_of_affine` (*): both for any `Subspace`
  that `affine` returned, with no hypothesis about the struct.
- `forward_rows_error_spec` (*): zero rows return `Err(Rows)` and a length
  other than `2^m · rows` returns `Err(Length)`, and `data` is unchanged.
  `check_shape_spec` is the full spec of `check_shape`, overflow included.

`Subspace/Verification/Inverse.lean`, the inverse transform:

- `inverse_layer_spec`: `inverse_layer` returns and is one inverse layer
  (`IsInvLayer`); `isLayer_iff_isInvLayer`: in characteristic 2 a layer and
  the inverse layer with the same twiddles undo each other.
- `inverse_rows_forward_rows`, `forward_rows_inverse_rows` (*): for any
  `rows ≥ 1` and `data.len() = 2^m · rows`, running `forward_rows` then
  `inverse_rows` (or the reverse) returns `Ok` twice and gives back `data`.
- `inverse_rows_decode` (*): `inverse_rows(1, data)` on `2^m` elements
  returns `Ok` and its output is the coefficient vector whose encoding
  `encode β m (2^m) (2^m) pt` is `data` (interpolation).
- `inverse_rows_rows_zero`, `inverse_rows_length` (*): zero rows give
  `Err(Rows)`, a wrong length `Err(Length)`, and `data` is unchanged.

`Subspace/Verification/Points.lean`:

- `point_spec` (*): `point(i)` returns `Some (pt β offset m i)` for
  `i < 2^m` and `None` otherwise. It needs only `Lawful` (for `add`), the
  basis and offset fields and `m < usize::BITS`, not the tables.
  `point_spec_of_affine` (*) states it for any `Subspace` `affine` returned;
  `log_size_spec_of_affine` (*): `log_size()` is the number of basis vectors.

`Subspace/Verification/Distance.lean`, mathematics only:

- `pt_ne` (*): the `2^m` points are distinct when `W_L(β_L) ≠ 0` for
  `L < m`.
- `range_encode_eq_reedSolomon` (*): the codewords `encode β m k (2^m) pt c`
  are exactly z-lean's Reed–Solomon code `reedSolomonSubmodule` (evaluations
  of the polynomials of degree below `k`) on those points.
- `encode_minDistance` (*): for `1 ≤ k ≤ 2^m` the minimum distance is
  `2^m - k + 1`, the number `ReedSolomon::min_distance` returns.
- `mem_code_iff_high_coeffs_zero`, `encode_truncate` (*): a word is a
  codeword of dimension `k` iff its interpolated coefficients vanish from `k`
  on, and then the first `k` of them are the only message encoding to it.
  This is the radius-0 decoder of ark-codes, as mathematics.

`Subspace/Verification/Decode.lean`:

- `inverse_rows_accepts_iff_codeword` (*): for `k ≤ 2^m`,
  `inverse_rows(1, data)` on `2^m` elements returns `Ok`; its output is zero
  from index `k` on iff `data` is a codeword of dimension `k`, and then its
  first `k` entries are the only message encoding to `data`. This is the
  test and the output of `ReedSolomon::decode`.

`Subspace/Verification/ZookParams.lean`, the code shapes of the Zook prover
(`zo0k`, `rust/zook-x86/src/pk/qopen_params.rs`), over a field of
characteristic 2 with basis `1, x, …, x^(m-1)`:

- `zook_level` (*): if `x` has a minimal polynomial over GF(2) of degree at
  least 21, `m ≤ 21`, `k ≤ 2^m` and `R ≥ 1`, then `affine` on
  `1, x, …, x^(m-1)` with any offset returns `Ok(s)`, and `forward_rows` on
  `s` with `R` rows of messages of length `k` returns `Ok` and encodes every
  row (`EncodesRows`).
- `zook_level0` to `zook_level3`, `zook_w2` (*): the instances
  `(m, offset, k, rows)` = `(21, 0, 786761, 32)`, `(17, x^17, 49329, 16)`,
  `(14, x^14, 3198, 16)`, `(11, x^11, 367, 17)` and the W2 code
  `(11, x^11, 265, 2)`, with every numeric side condition discharged.
- `level0_kept` (*): at level 0 the entries Zook keeps, indices
  `7·2^17 ≤ i < 2^21` (sixteenths 7 to 15, 1,179,648 points), are the
  encoding of each row on those points. There is no puncturing code in
  Rust; this states which entries of the full codeword are used.
- `upper_half_encode`: dimension `d+1` with offset 0, read at index
  `2^d + b`, is dimension `d` with offset `β_d` at `b`, which is how Zook
  builds levels 1 to 3.

`Subspace/Verification/BasisRow.lean`:

- `basis_row_spec` (*): for `index < 2^m` and `out.len() ≤ 2^m`,
  `basis_row(index, out)` returns `Ok` and `out[j]` is z-lean's novel basis
  polynomial `j` (`basis β m j`, the product of `Ŵ_L` over the set bits `L`
  of `j`) at point `index`. `basis_row_spec_of_affine` (*): the same for any
  `Subspace` `affine` returned. `basis_row_error_spec` (*): `Err(Index)`,
  then `Err(Length)`, with `out` unchanged.
- `encode_eq_sum_basis` (*): entry `i` of `encode` is
  `∑_j c_j · basis_j(pt i)`, so a codeword entry is the message times the
  row `basis_row` writes.

The specs are total: each says the call returns, so none of these functions
panics, overflows or indexes out of range under the stated hypotheses.

## Hypotheses of the theorems about the Rust

- `Lawful inst`: the `add` and `mul` of the caller's `RingElement` impl
  return, and return the field's sum and product. `E` is a Lean `Field` of
  characteristic 2.
- `LawfulField inst`, for the theorems in `Affine.lean`: `Lawful inst`, and
  also `ZERO` and `ONE` are the field's 0 and 1, `!=` returns whether its
  arguments differ, and `inverse` returns `None` on 0 and `Some(a⁻¹)`
  otherwise.
- `forward_rows_encode` and `forward_rows_encode_message` take `WF self β
  offset m` (the struct has `m < usize::BITS` basis elements `β`, and its two
  tables hold `Ŵ_L(β_s)` and `Ŵ_L(offset)`) and `W_L(β_L) ≠ 0` for `L < m`
  as hypotheses. `affine_spec` proves both of every struct `affine` returns;
  `forward_rows_encode_of_affine` is the statement without them.
- `zook_level` and its instances assume, besides `LawfulField`, only that
  the field element `x` has a minimal polynomial over GF(2) of degree at
  least 21 (true for the generator of GF(2^128)), with any
  `Algebra (ZMod 2) E`.

## Not proved

- That a concrete Rust type, such as GF(2^128) in `ark-hardware`, satisfies
  `LawfulField`. Every theorem takes it as a hypothesis.
- `ReedSolomon` of ark-codes is extracted and proved separately, on top of
  these theorems: `crates/codes/proofs/reed-solomon/NOTES.md`.
- `Subspace::new` (a call to `affine` with offset `ZERO`): no separate theorem.
- `TwoAdic` is not covered here; its proofs are in `../two-adic/NOTES.md`.

## Toolchain

Lean 4.35.0, hax-lean v0.3.42, Aeneas
`pereq-dev/aeneas@2b9e3ea4662b48c19262be759dbb704f20c24364`, Mathlib v4.35.0,
z-lean `9a3b678842b359ad00c875cb9472db87aa11a143`; the same revisions as
`crates/merkle-commitment/proofs/sha256-direct`. cargo-hax 0.4.0 with the
Charon and Aeneas pinned in `../../hax.toml`. hax writes `lakefile.toml`
once; the z-lean and Mathlib requirements in it are added by hand.

## Rust changes made for the extraction

`src/subspace.rs` uses index `while` loops instead of iterator adaptors
(`zip`, `chunks_exact_mut`, `enumerate`, `split_at_mut`), which Aeneas does
not translate. The layers moved to private `forward_layer` and
`inverse_layer`; a private `points()` replaces calls to the trait method
`size()` from inherent methods (Aeneas rejects that recursion group). No
public item changed.
