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
| `merkle-commitment/src/hashers/blake3_byte_layout.rs` | 61 | `assert!(index < 1 << 56)` | **was reachable, now unreachable**: a tree deep enough to admit a claimed length above 2^56 passed placement validation, and `verify` then hashed a vertex whose index did not fit in 7 bytes. Fixed at verification: `Tree::with_max_message_len`, which the BLAKE3 configs set to 2^56, makes placement refuse longer messages, so commit and open return `InvalidPlacement` and `verify` returns `false`. Tests: `blake3_verify_does_not_panic_on_indices_above_2_pow_56`, `blake3_trees_accept_up_to_2_pow_56_symbols`. That fix covered only the ready-made configs: a tree built with `Tree::direct` or `Tree::based` over the same hashers still had no limit, and `verify_based` reached the assertion. Now the hashers report the limit (`max_message_len`) and both constructors enforce it. Test: `tests/hasher_limits.rs`. |
| `merkle-commitment/src/core/separator.rs` | 102 | `expect` | unreachable: placement validation rejects arities above 255 and a vertex has at most its arity's children. Annotated. |
| `hashers/src/sha256/mod.rs` | 37, 70, 109 | `unwrap` | unreachable: an item of `chunks_exact(64)` always converts to `[u8; 64]`. Annotated. |
| `hashers/src/sha256/mod.rs` | 105 | `assert!` (prefix) | caller bug: `Sha256SharedPrefix` is built from the same separator bytes ark-mc stages. |
| `hashers/src/sha256/fips_180_4.rs` | 85 | `assert!` (final block length) | caller bug: lengths are fixed by const generics. |
| `hashers/src/batch_compression.rs` | 19 | `assert_eq!` (lengths) | caller bug: `hash_staged` passes equal lengths. |
| `hashers/src/blake3/single_chunk.rs` | 85 | `assert!` (one chunk) | caller bug: `KeyedBlake3` asserts `E <= MAX_INPUT` at compile time. |
| `merkle-commitment/src/hashers/blake3_byte_layout.rs` | 123, 195 | `assert!` (lengths) | caller bug: trait precondition; `verify` checks value and salt counts first (`negative_vectors_*` pass). |
| `merkle-commitment/src/hashers/sha256_byte_layout.rs` | 202 | `assert!` (lengths) | caller bug: as above. |
| `merkle-commitment/src/hashers/blake3_byte_layout.rs` | `tag_bytes`, `hash_vertex_slots_into_keyed`, `hash_leaf_slots_into_keyed`, `hash_row_leaves_into_slots` | `assert!` (index below 2^56; lengths) | prover-side entries. Of these only the body of `hash_row_leaves_into_slots` is called by a tree method (next row). The index bound is the one in `write_tag`; the lengths are the caller's. |
| `merkle-commitment/src/hashers/blake3_byte_layout.rs` | `row_leaves` (the body of `hash_row_leaves_into_slots`), reached by `verify_based`, `commit_based`, `commit_rows` and `RowBlock::hash` of a `Blake3RowsTree` | `assert!` (index below 2^56) in `tag_bytes`; slicing of the row and salt buffers | unreachable: the buffer lengths are checked first and returned as `RowShapeError`, never asserted; `Blake3RowLeaf::accepts` makes the tree refuse rows of another length before hashing (`TreeError::LeafInput`, `false` from `verify_based`); the index is below the message length, which the config limits to 2^56. Tests: `rows_tree_refuses_wrong_shapes`, `rows_tree_equals_the_typed_tree`. |
| `hardware/src/ark_hashers/blake3.rs` | `compress_many_into_slots`, `compress_rows_with_tail` | `assert!` (lengths; row a whole number of blocks, row plus last block at most one chunk, head at most 56 bytes) | caller bug: `hash_leaf_slots_into_keyed` selects the row path only for sizes that fit. |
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

## The fix chosen for the reachable site

Of the two options (reject at configuration, reject at verification), the
second was chosen: `Tree` carries a maximum message length (default
`usize::MAX`), `placement_for` refuses longer messages, and
`Blake3Config::tree`, `Blake3BasedConfig::tree` and `Blake3HidingConfig::tree` set it to 2^56. Every
configuration that worked before still builds; only messages longer than 2^56
symbols are refused, and the hashed bytes are unchanged.
