# pq

Hash-based building blocks for proof systems.

| Crate | What it is |
|---|---|
| [`ark-mc`](crates/merkle-commitment) | Merkle commitments: commit, batch-open, verify. SHA-256, BLAKE3 or your own hasher; salted (hiding) or plain leaves; any arity per layer. |
| [`ark-hashers`](crates/hashers) | The portable hash code `ark-mc` uses. No `unsafe`. |
| [`ark-hardware`](crates/hardware) | Optional CPU-specific fast paths (SHA-NI, AArch64 SHA2, AVX-512). The only crate with `unsafe`. |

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

What you get besides speed:

- **Domain separation** in every vertex: protocol id, session id, message
  length, level and index.
- **Batch openings** that share siblings, and a verifier that rejects
  malformed ones without panicking.
- **Hiding** commitments with salted leaves.
- **Streaming**: hash each block of rows on the thread that computed it
  ([example](crates/merkle-commitment/examples/streaming_blocks.rs)).
- **Run-time row length**: the same tree when the row width is a parameter
  ([example](crates/merkle-commitment/examples/runtime_row_tree.rs)).
- **Your own storage**: entries that hash rows where they are and write
  digests into your slots
  ([example](crates/merkle-commitment/examples/runtime_rows.rs)).
- **Proofs**: the SHA-256 tree is extracted to Lean and proved against its
  specification on every change.

Start with the [crate README](crates/merkle-commitment/README.md). Coding
agents: read [AGENTS.md](AGENTS.md), which maps what you have to the call you
need.
