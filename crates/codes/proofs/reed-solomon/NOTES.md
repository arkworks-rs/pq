# `reed-solomon`: `ReedSolomon<Subspace>` against the novel-basis encoding

What is extracted, what is proved about it, and what is not. Paths are
relative to `lean/`.

## What is extracted

`cargo hax extract -p ark-codes reed-solomon` (scenario in `../../hax.toml`,
feature `reed-solomon`) translates all of `src/reed_solomon.rs` to
`ReedSolomon/Extraction/`: `new`, `domain`, `encode`, the `Code`, `Encoder`,
`LinearCode`, `Distance` and `Decoder` impls, and the private helpers
`padded`, `fill_from`, `all_equal_from` and `shape_error`. The derived `Debug`
impl is excluded.

The items the code calls from other crates (`Domain`, `Error` and
`Subspace` from ark-transforms; `RingElement` and `FieldElement` from
ark-interop) are not extracted here: Charon sees them as foreign and Aeneas
writes nothing for them. The generated names are the ones the `subspace`
scenario of ark-transforms and the `interop` scenario of ark-interop
produce, so `ReedSolomon/Assumptions/TypesExternal.lean` imports
`Subspace.Extraction.Types` (which imports `Interop.Extraction.Types`), and
`lakefile.toml` requires the ark-transforms project by path
(`../../../../transforms/proofs/subspace/lean`), as ark-mc requires
ark-hashers. No external function is assumed.

## What is proved

`lake build` passes with no `sorry`. `../check-axioms.sh` checks that the
theorems marked (*) depend only on `propext`, `Classical.choice` and
`Quot.sound`. All are in namespace `ark_codes.refine`, about
`ReedSolomon<Subspace<E>>` unless they say "any domain".

`ReedSolomon/Verification/Encode.lean`:

- `new_spec` (*): `new(domain, k)` over a `Subspace` of dimension `m`
  returns the code exactly when `0 < k ≤ 2^m`, else `Err(Dimension)`.
- `encode_spec` (*): `encode(message)` with `message.len() = k` returns
  `Ok(w)`, `w` has `2^m` entries, and `w[i]` is
  `encode β m k (2^m) pt message i`, z-lean's novel-basis encoding.
  `encode_spec_of_new` (*): the same for a code `new` returned.
- `encode_rows_in_place_spec` (*): for `rows ≥ 1` and a buffer of
  `2^m · rows` entries, entry-major (entry `j` of row `r` at `j * rows + r`),
  returns `Ok` and entry `i * rows + r` is the encoding of the first `k`
  entries of row `r`; the entries of each row from `k` on are ignored.
  `encode_rows_in_place_spec_of_new` (*): the same for a code `new` returned.
- `encode_length_error` (*, any domain), `encode_rows_in_place_zero_rows`
  (*, any domain), `encode_rows_in_place_length_error` (*): the error paths,
  with the buffer unchanged.

`ReedSolomon/Verification/Decode.lean`:

- `decode_spec` (*): `decode(word)` with `word.len() = 2^m` returns
  `Ok(Some(v))` if `word` is a codeword, and then `v` has `k` entries,
  encodes to `word`, and is the only message that does; otherwise
  `Ok(None)`. `decode_length_error` (*): any other length gives
  `Err(Length)`.
- `min_distance_spec` (*): for `0 < k ≤ 2^m`, `min_distance()` returns
  `2^m - k + 1`, and that is the least Hamming distance between the
  codewords of two different messages (z-lean's `hammingDistance`).
- `radius_spec` (*): `radius()` is 0, for any domain.
- `generator_row_error_spec` (*): a position `≥ 2^m` gives `Err(Position)`,
  an `out` whose length is not `k` gives `Err(Length)`, and `out` is
  unchanged.
- `encode_spec_of_affine`, `encode_rows_in_place_spec_of_affine`,
  `decode_spec_of_affine` (*): the same for a code whose domain `affine`
  returned, with no hypothesis about the domain struct.

`ReedSolomon/Verification/GeneratorRow.lean`:

- `generator_row_spec` (*): for `position < 2^m` and `out.len() = k`,
  `generator_row(position, out)` returns `Ok` and `out[j]` is basis
  polynomial `j` at point `position`.
- `encode_agrees_with_generator_row` (*): for every message `c`, entry
  `position` of its codeword is `∑_j c_j · out[j]`: the `LinearCode`
  contract. Both also `_of_affine` (*).

The proofs reuse the ark-transforms theorems (`forward_rows_encode_message`,
`forward_rows_encode_message_rows` of `Subspace/Verification/Rows.lean`,
`inverse_rows_accepts_iff_codeword`, `encode_minDistance`).

## Hypotheses

- `LawfulField inst` (from ark-transforms' `Affine.lean`): the caller's
  `RingElement` and `FieldElement` impls are the field's operations, and
  `ZERO` is 0. `E` is a Lean `Field` of characteristic 2.
- `WF self.domain β offset m` and `W_L(β_L) ≠ 0` for `L < m`, as in
  ark-transforms; `affine_spec` there proves both for every `Subspace`
  that `affine` returns.

## Not proved

- `ReedSolomon<TwoAdic>`. The `TwoAdic` domain itself is proved in
  ark-transforms (`crates/transforms/proofs/two-adic/NOTES.md`: `forward_rows`
  is Reed–Solomon encoding on the coset, `inverse_rows` interpolates, the
  minimum distance). The theorems here about `new`, `encode`, `decode`,
  `min_distance` and `generator_row` are stated for `ReedSolomon<Subspace>`
  and have not been restated for that domain.

## Rust changes made for the extraction

Aeneas rejects a loop that refers to an associated type of the code's
`Domain` (`D::Elt::ZERO`), and does not translate iterator adaptors or
`extend_from_slice`, `resize`, `to_vec`, `truncate`. The loops of `encode`,
`encode_rows_in_place` and `decode` moved into private free functions over a
plain element type (`padded`, `fill_from`, `all_equal_from`), written as
index `while` loops. No public item or behaviour changed.

## Toolchain

The same as `crates/transforms/proofs/subspace/NOTES.md`: Lean 4.35.0,
hax-lean v0.3.42, the Aeneas, Mathlib and z-lean pinned there, cargo-hax
0.4.0 with the Charon and Aeneas pinned in `../../hax.toml`.
