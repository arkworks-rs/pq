# ark-transforms

*Updated by Andrew Z, Dec 17 2026*

The Number Theoretic Transform (NTT) and its cousin, the additive Fast Fourier Transform (FFT), are essential algorithms for efficient polynomial arithmetic, particularly Reed–Solomon encoding. At the time of writing, we provide portable implementations of both and a fast path for the additive FFT.

## Formalization

Proofs here concern Lean code *resulting from extraction*. We do not establish that the extracted Lean code is semantically equivalent to the Rust or to the machine code.

**Therefore, we stop short of declaring this crate formally verified.**

Formalized, for both transforms:

- The constructor accepts exactly the valid domains: a root of unity of the right order for the NTT, a linearly independent basis for the additive FFT.

- The forward transform equals direct evaluation of the polynomial at every point of the domain, as defined in the [spec](https://github.com/z-tech/z-lean).

- The inverse transform undoes it.

- A bad input gets its documented error, and no call panics.

Some specific things not proved:

- **That your field type is a field.** The proofs assume its operations are those of a field.

- The AVX-512 path. It is tested to equal the portable code, not proved.