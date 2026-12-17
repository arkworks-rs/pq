# arkworks pq

> **This README is written for coding agents, not for people.** It is terse
> and exact on purpose. The text for humans is
> [crates/merkle-commitment/HUMANS.md](crates/merkle-commitment/HUMANS.md).

Hash-based building blocks for cryptographic software: proof
systems, signature schemes, FHE and MPC applications, and anything else that
commits to data with a hash.

This file is the index of the repository: what each crate is and where its
own README is. How to call a crate is in that crate's README, not here.

| Crate | What it is | Read |
|---|---|---|
| `ark-mc` | Merkle commitments: commit, batch-open, verify. SHA-256, BLAKE3 or your own hasher; salted (hiding) or plain leaves; any arity per layer. **This is the crate you want.** | [README](crates/merkle-commitment/README.md) |
| `ark-hashers` | The portable hash code `ark-mc` uses. No `unsafe`. | [README](crates/hashers/README.md) |
| `ark-hardware` | Optional CPU-specific fast paths: hashing (SHA-NI, AArch64 SHA2, AVX-512) the GF(2^128) butterflies of the additive transform (AVX-512, VPCLMULQDQ), and GF(2^128) zero-check kernels (bit folds, round sums, window products; AVX-512, GFNI, VPCLMULQDQ). The only crate with `unsafe`. | [README](crates/hardware/README.md) |
| `ark-interop` | The two traits the other crates take your ring or field through, `RingElement` and `FieldElement`. No dependencies. | [README](crates/interop/README.md) |
| `ark-transforms` | Evaluation domains and their transforms: radix-2 NTT over roots of unity, additive NTT over binary subspaces. Both are proved in Lean against a specification. Bring your own field. | [README](crates/transforms/README.md) |
| `ark-codes` | Error-correcting codes: the traits a committer and a verifier call, and, behind a feature, Reed–Solomon over either kind of domain. Encoding, decoding and distance over binary subspaces are proved in Lean. | [README](crates/codes/README.md) |
| `ark-sc` | Sumcheck as a sequence of reduction steps: the rules a verifier applies (Boolean rounds in any encoding, Gruen's eq-factored form, univariate-skip domain sums), a masked verifier that returns linear rows for a zero-knowledge backend, and linear-time provers, among them a zero-check prover over tables read in passes (packed bits included), with an optional univariate skip and, behind a feature, `ark-hardware`'s GF(2^128) kernels. Any field, characteristic 2 included. The verifier with `Round` rules is proved in Lean to run z-lean's sumcheck protocol, with its soundness bound, and the `Vsbw` prover complete. | [README](crates/sc/README.md) |

Benchmarks against a hand-written tree and other libraries are in
[`benches/`](benches/README.md).

> **Warning:** experimental research code. It has not received a security
> review.

## Why use `ark-mc` instead of writing the tree

A Merkle tree over BLAKE3 is twenty lines. Those twenty lines hash one leaf
and one parent per call, do not separate domains, and give you nothing for
batch openings. `ark-mc` is one call for each of those, and the call is
faster:

| Tree (BLAKE3, 28-byte digests) | Twenty-line tree | `ark-mc` |
|---|---|---|
| 2^18 rows of 512 bytes + 16-byte salt | 31.3 ms | 14.2 ms |
| 2^20 rows of 64 bytes + 16-byte salt | 39.8 ms | 18.0 ms |
| 2^17 rows of 960 bytes + 32-byte salt | 28.2 ms | 12.7 ms |

Measured on an Apple M1 Pro, 8 threads, best of 5. Measure your own shape on
your own machine, against the same twenty-line tree:

```sh
cd benches
ROW=512 SALT=16 LOG=18 cargo bench --features lib-hardware --bench your_shape
```

CI runs that comparison on x86-64 and AArch64 and fails if the library takes
more than 85% of the hand-written time.

What you get besides speed: domain separation in every vertex, batch
openings that share siblings, a verifier that rejects malformed openings
without panicking, salted (hiding) leaves, streaming commitment on your own
threads, a row length chosen at run time, and Lean proofs for the SHA-256
tree. Each is described, with the call to make, in the
[`ark-mc` README](crates/merkle-commitment/README.md).

Working on this repository: read [AGENTS.md](AGENTS.md) first.
