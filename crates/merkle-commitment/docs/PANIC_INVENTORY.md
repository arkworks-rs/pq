# Panic inventory

Taken on branch `hardening` (from `main` at `f75c9db`) for work package D of
`HARDENING_PLAN.md`, with:

```bash
cargo clippy -p ark-mc -p ark-hashers --features sha256,blake3 -- \
  -W clippy::unwrap_used -W clippy::expect_used -W clippy::panic \
  -W clippy::unreachable -W clippy::indexing_slicing
```

and a search for `assert!`, `assert_eq!` and `panic!` outside test modules,
which clippy's `panic` lint does not report. Test code, compile-time
`const { assert!(..) }` blocks and `ark-hardware` are excluded.

The untrusted inputs are everything passed to `verify` (cap, claimed length,
query, opening) and the message length.

Verdicts:
- **unreachable**: an earlier validation guarantees it cannot fire; the guard is named.
- **caller bug**: a documented precondition of a hasher or trait, which the
  library's own callers meet.
- **reachable**: an untrusted input can trigger it. A bug.
- **deferred**: in a file being rewritten on the extraction branch
  (`src/tree/*.rs`, `src/core/placement.rs`, `src/core/layer_backend.rs`,
  `src/macros/collection.rs`); not edited here beyond a one-line allow.

## Sites reported by the lints, plus asserts and panics

| File | Line | Kind | Verdict |
|---|---|---|---|
| `merkle-commitment/src/hashers/blake3_byte_layout.rs` | 61 | `assert!(index < 1 << 56)` | **reachable**: a tree deep enough to admit a claimed length above 2^56 (arity 2 and depth ≥ 57 with salted leaves, ≥ 58 without) passes placement validation, and `verify` then hashes a vertex whose index does not fit in 7 bytes. Reproduced by `tests/vectors.rs::blake3_verify_does_not_panic_on_indices_above_2_pow_56`. Not fixed: see below. |
| `merkle-commitment/src/core/separator.rs` | 102 | `expect` | unreachable: placement validation rejects arities above 255 and a vertex has at most its arity's children. Annotated. |
| `hashers/src/sha256/mod.rs` | 37, 70, 109 | `unwrap` | unreachable: an item of `chunks_exact(64)` always converts to `[u8; 64]`. Annotated. |
| `hashers/src/sha256/mod.rs` | 105 | `assert!` (prefix) | caller bug: `Sha256SharedPrefix` is built from the same separator bytes ark-mc stages. |
| `hashers/src/sha256/fips_180_4.rs` | 85 | `assert!` (final block length) | caller bug: lengths are fixed by const generics. |
| `hashers/src/batch_compression.rs` | 19 | `assert_eq!` (lengths) | caller bug: `hash_staged` passes equal lengths. |
| `hashers/src/blake3/single_chunk.rs` | 85 | `assert!` (one chunk) | caller bug: `KeyedBlake3` asserts `E <= MAX_INPUT` at compile time. |
| `merkle-commitment/src/hashers/blake3_byte_layout.rs` | 123, 195 | `assert!` (lengths) | caller bug: trait precondition; `verify` checks value and salt counts first (`negative_vectors_*` pass). |
| `merkle-commitment/src/hashers/sha256_byte_layout.rs` | 202 | `assert!` (lengths) | caller bug: as above. |
| `merkle-commitment/src/tree/open.rs` | 25, 28 | `assert!` | deferred; prover side, inputs are the caller's own trapdoor. |
| `merkle-commitment/src/tree/open.rs` | 54 | `expect` | deferred; file-level `allow` added. |
| `merkle-commitment/src/macros/collection.rs` | 258, 281 | `panic!`, `expect` | deferred; guarded by floorplan validation at construction. Clippy does not report them (macro expansion). |

## Indexing and slicing (not individually classified)

Clippy's `indexing_slicing` reports 161 sites. They are not classified one by
one and the lint is not enforced (the plan judges it too noisy). For `verify`,
the panic-freedom test `tests/vectors.rs::random_openings_do_not_panic` (2 000
random openings, lengths and queries) and the negative and bit-flip vectors
pass without a panic.

| File | Kind | Count |
|---|---|---|
| `crates/hashers/src/blake3/mod.rs` | indexing | 2 |
| `crates/hashers/src/blake3/mod.rs` | slicing | 2 |
| `crates/hashers/src/blake3/single_chunk.rs` | indexing | 37 |
| `crates/hashers/src/sha256/fips_180_4.rs` | indexing | 20 |
| `crates/hashers/src/sha256/fips_180_4.rs` | slicing | 1 |
| `crates/merkle-commitment/src/core/floorplan.rs` | indexing | 4 |
| `crates/merkle-commitment/src/core/placement.rs` | indexing | 31 |
| `crates/merkle-commitment/src/core/separator.rs` | indexing | 2 |
| `crates/merkle-commitment/src/hashers/blake3_byte_layout.rs` | indexing | 3 |
| `crates/merkle-commitment/src/hashers/blake3_byte_layout.rs` | slicing | 4 |
| `crates/merkle-commitment/src/hashers/sha256_byte_layout.rs` | indexing | 4 |
| `crates/merkle-commitment/src/hashers/sha256_byte_layout.rs` | slicing | 5 |
| `crates/merkle-commitment/src/macros/collection.rs` | indexing | 4 |
| `crates/merkle-commitment/src/macros/collection.rs` | slicing | 2 |
| `crates/merkle-commitment/src/tree/commit.rs` | indexing | 6 |
| `crates/merkle-commitment/src/tree/open.rs` | indexing | 10 |
| `crates/merkle-commitment/src/tree/open.rs` | slicing | 2 |
| `crates/merkle-commitment/src/tree/tree.rs` | indexing | 9 |
| `crates/merkle-commitment/src/tree/verify.rs` | indexing | 13 |

## Why the reachable site is not fixed

The hashers have no error channel, so the fix belongs where the claimed
length is validated. Two options, both a decision for the maintainer:

1. **Reject at configuration.** `Blake3Config::tree` and
   `Blake3HidingConfig::tree` return `Err(TreeError::InvalidPlacement)` when
   the tree's capacity exceeds 2^56. Any valid placement has length at most
   the capacity, so no index can overflow. This edits only
   `blake3_byte_layout.rs`, but it rejects deep configurations that work today
   for small messages, and the reproducing test (which builds such a tree)
   would then fail on `tree().unwrap()` instead and need rewriting.
2. **Reject at verification.** Let placement validation take a per-hasher
   maximum length, so `verify` returns `false` for lengths at or above 2^56
   under BLAKE3. This keeps every configuration and the test as written, but
   edits `src/tree/tree.rs`, which the extraction branch is rewriting.
