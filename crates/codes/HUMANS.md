# ark-codes

*Updated by Andrew Z, Dec 17 2026*

Encoding is a large part of a hash-based prover's time, so it is the code everyone optimizes. It is also where a wrong evaluation point or a wrong basis quietly gives a different code than the one the security analysis is about.

This crate separates what a code *is* from how fast it is encoded. Five small traits describe a code to the protocol that uses it. One implementation, Reed–Solomon, is provided over the evaluation domains of `ark-transforms`: cosets of roots of unity, and affine subspaces of binary fields.

The field is yours. Neither crate ships one.

## Formalization

As with [`ark-mc`](../merkle-commitment/HUMANS.md#formalization), the code is written to be extractible to Lean with the [hax](https://github.com/cryspen/hax) ecosystem, and the same caveat applies: the proofs concern Lean code *resulting from extraction*. We do not establish that the extracted code is semantically equivalent to the Rust or to the machine code.

**We stop short of declaring this crate formally verified.**

The proofs cover one code end to end: `ReedSolomon` over an affine subspace of a binary field, encoded with the additive transform of Lin, Chung and Han. For the other domain, a coset of roots of unity, they cover the domain and its transform, but not yet the `ReedSolomon` type built on it.

For the binary subspace, the specification is [`LinearCodes.NovelBasis.encode`](https://github.com/z-tech/z-lean/blob/main/LinearCodes/NovelBasis.lean) in z-lean: read the message as the coefficients of a polynomial in the novel basis, and evaluate it at every point of the affine subspace.

What is proved, about the extracted `ark_codes::ReedSolomon` and `ark_transforms::Subspace`:

| Claim | Meaning |
|---|---|
| The domain is right | `Subspace::affine` rejects a basis exactly when it is linearly dependent. Otherwise the subspace it returns has the right tables, and its points are the points of the affine subspace. [Proof](https://github.com/arkworks-rs/pq/blob/0525ce9/crates/transforms/proofs/subspace/lean/Subspace/Verification/Independence.lean) |
| Encoding is the specification | `encode`, and `encode_rows_in_place` for any number of messages at once, return the codeword of the specification, entry by entry, and `generator_row` gives the row that produces each entry from the message. [Proof](https://github.com/arkworks-rs/pq/blob/0525ce9/crates/codes/proofs/reed-solomon/lean/ReedSolomon/Verification/Encode.lean) |
| Decoding is right | `decode` returns a message exactly when the word is a codeword, and that message is the only one encoding to it. The inverse transform undoes the forward one. [Proof](https://github.com/arkworks-rs/pq/blob/0525ce9/crates/codes/proofs/reed-solomon/lean/ReedSolomon/Verification/Decode.lean) |
| The distance is right | The code is z-lean's Reed–Solomon code, and `min_distance` returns its minimum distance, `n - k + 1`. |
| Errors are the documented ones | Every documented error is returned exactly in its documented case, with the buffer unchanged. |
| Nothing panics | Every statement says the call returns: no overflow, no index out of range. |

The proofs also cover the code shapes the [Zook](https://github.com/z-tech/zo0k) prover uses, as corollaries: four levels and one auxiliary code, with their numbers of messages, and the part of the level-0 codeword it keeps. [Proof](https://github.com/arkworks-rs/pq/blob/0525ce9/crates/transforms/proofs/subspace/lean/Subspace/Verification/ZookParams.lean)

For roots of unity, the specification is polynomial evaluation: read the data as the coefficients of a polynomial and evaluate it at `shift · ω^i`. What is proved, about the extracted `ark_transforms::TwoAdic`, over any field:

| Claim | Meaning |
|---|---|
| The domain is right | `TwoAdic::coset` and `new` accept exactly a root of unity of order `2^n`, a nonzero shift, and a field in which `2^n` is not zero. Each other input gets its documented error. [Proof](https://github.com/arkworks-rs/pq/blob/96b0309/crates/transforms/proofs/two-adic/lean/TwoAdic/Verification/Construct.lean) |
| The transform evaluates | `forward_rows`, for any number of rows, evaluates each row's polynomial at the points. That is z-lean's Reed–Solomon encoding on the coset, a code of minimum distance `2^n - k + 1`. [Proof](https://github.com/arkworks-rs/pq/blob/96b0309/crates/transforms/proofs/two-adic/lean/TwoAdic/Verification/Rows.lean) |
| The inverse interpolates | `inverse_rows` returns the coefficients, and each transform undoes the other. |
| Errors and panics | As above: the documented errors, the buffer unchanged, and every call returns. |

All of these proofs have no `sorry` and depend only on Lean's three standard axioms. They assume that your field type's operations (`add`, `sub`, `mul`, `inverse`, `==`, `!=`, `ZERO` and `ONE`) are those of a field, of characteristic 2 for the binary subspace. The Zook corollaries also assume that the basis is `1, x, x², …` for an `x` of degree at least 21 over GF(2), as in GF(2^128).

What is not proved:

- **That any concrete field type meets that assumption.** A GF(2^128) type would be the next step; z-lean's dependencies already contain a Lean model of that field.
- `ReedSolomon` over roots of unity. The transform under it is proved; `encode`, `decode` and `min_distance` of the wrapper are not yet restated for that domain.
- That the rewritten root-of-unity transform is as fast as before. Its loops were rewritten so they could be extracted, and it has not been timed.
- The AVX-512 path. It is tested to equal the portable code, not proved.

So the claim: over any field of characteristic 2, portable Reed–Solomon encoding and decoding on a binary subspace, including the exact shapes Zook uses, compute the code the specification defines. Over any field, the root-of-unity transform evaluates and interpolates polynomials on its coset. Both hold provided your field type implements the field's operations.

The exact statements and hypotheses are in [the ark-codes NOTES](proofs/reed-solomon/NOTES.md) and the ark-transforms NOTES for [the binary subspace](../transforms/proofs/subspace/NOTES.md) and for [roots of unity](../transforms/proofs/two-adic/NOTES.md).
