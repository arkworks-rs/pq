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

`two_adic.rs` is not extracted.

## What is proved

`lake build` passes with no `sorry`. `../check-axioms.sh` checks that the
five theorems marked (*) depend only on `propext`, `Classical.choice` and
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

## Not proved

- That `Err(Basis)` is returned exactly on a linearly dependent basis. The
  theorem says it is returned exactly when some `W_L(β_L)` is zero; that this
  is the same as `β_L` lying in the span of the earlier vectors is not
  connected to a statement about linear independence.
- `point(i)` returns the `pt β offset m i` the theorems evaluate at.
- `forward_rows` with more than one row. `forward_layer_spec` already covers
  any number of rows; the composition over layers is done for one row only.
- `inverse_rows`, `basis_row`, `log_size`: extracted, no theorem.
- The error paths of `forward_rows` (zero rows, wrong length).
- `Subspace::new` (a call to `affine` with offset `ZERO`): no separate theorem.
- Nothing about `TwoAdic`.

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
