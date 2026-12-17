# ark-codes

*Updated by Andrew Z, Dec 17 2026*

Error-correcting codes are foundational tools for achieving succinctness in IOPs. Their information-theoretic guarantees make them particularly valuable to the PAI-PQC cryptographer.

This crate defines five small traits that describe what a code is and how a protocol uses it. We also ship one implementation, Reed–Solomon, which can leverage fast paths provided by `ark-transforms`.

## Formalization

This code is extractible to Lean using the [hax](https://github.com/cryspen/hax) ecosystem. Proofs here concern Lean code *resulting from extraction*. We do not establish that the extracted Lean code is semantically equivalent to the Rust or to the machine code.

**Therefore, we stop short of declaring this crate formally verified.**

For Reed–Solomon with the additive FFT (the `Subspace` domain), over any field of characteristic 2:

- `encode` returns the codeword defined by the specification: [`LinearCodes.NovelBasis.encode`](https://github.com/z-tech/z-lean/blob/main/LinearCodes/NovelBasis.lean)

- `decode` inverts `encode`: given a codeword it returns the message that encodes to it, and given any other word of the right length it returns `None`. It does not correct errors.

- `min_distance` returns `n - k + 1`, and that is proved to be the code's true minimum distance: two different codewords differ in at least that many of their `n` entries.

For the NTT (the `TwoAdic` domain), over any field with a root of unity of order `2^n`. These are statements about the transform, not yet about `encode`, `decode` and `min_distance` of the Reed–Solomon type built on it:

- The forward transform, given a message padded with zeros, returns the codeword defined by the specification: z-lean's Reed–Solomon encoding on a coset of the roots of unity.

- The inverse transform inverts it: given a codeword it returns the message, and running either transform after the other gives back the input.

- That code's minimum distance is proved to be `n - k + 1`.

Some specific things not proved:

- **That your field type is a field.** The proofs assume its operations are those of a field.

- Reed–Solomon with the NTT. The NTT itself is proved, as above; `encode`, `decode` and `min_distance` on top of it are not yet.

- The AVX-512 path. It is tested to equal the portable code, not proved.

