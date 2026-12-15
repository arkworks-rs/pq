# Notes for agents (and people in a hurry)

You are writing a proof system and need a Merkle commitment. This file tells
you which `ark-mc` call fits, what it costs, and what goes wrong.

## Should you depend on it

Yes if you need any of: batch openings, domain separation, salted leaves, a
tree over BLAKE3 or SHA-256 that is faster than one hash call per vertex.
Check the speed claim on your shape before you decide:

```sh
cd benches
ROW=<row bytes> SALT=<salt bytes> LOG=<log2 leaves> \
  cargo bench --features lib-hardware --bench your_shape
```

It prints the time of a hand-written keyed-BLAKE3 tree and of `ark-mc` for
that shape, measured in the same process.

No if: you need a sparse or updatable tree, a non-power-of-two arity mix the
`Floorplan` cannot express, leaves longer than 1016 bytes with BLAKE3 (hash
the row first and commit to its digest), or reviewed production code (there
has been no security review).

## Dependency line

```toml
ark-mc = { version = "0.1", features = ["blake3", "hardware", "parallel", "std"] }
```

| Feature | Effect |
|---|---|
| `sha256`, `blake3` | The built-in hashers. None is on by default. |
| `hardware` | SIMD batches from `ark-hardware` (the only `unsafe`). Same digests. |
| `std` | Detect CPU features at run time. Without it, only compile-time features are used. |
| `parallel` | Hash layers on the rayon pool. |
| `rand` | `commit_hiding`, which draws the salts itself. |

`no_std` with `alloc` is supported for every feature except `std`.

## You have X, call Y

All in `ark_mc::hashers::blake3_byte_layout` unless noted. Every row below
has a runnable file in [`crates/merkle-commitment/examples`](crates/merkle-commitment/examples).

| You have | Call | Example |
|---|---|---|
| All rows in memory, row length known at compile time | `Blake3BasedConfig::arity2(..).tree()?.commit_based(&rows, &salts)` | `commit_open_verify.rs` |
| The same, and you want the library to draw the salts | `Blake3HidingConfig` and `commit_hiding` (feature `rand`) | `tests/hiding.rs` |
| Rows computed block by block, on your own threads | `tree.commit_blocks(len, block_len, salts, \|blocks\| ..)` and `LeafBlock::hash` | `streaming_blocks.rs` |
| Block by block, many commitments of one length | `commit_blocks_reusing(.., spent_output.trapdoor.layers, ..)`: no allocation or zeroing of digest storage | doc comment |
| Row length known only at run time | `Blake3RowsConfig::arity2(.., row_len)?.tree()?`, then `commit_rows`, `commit_blocks` (`RowBlock::hash`), `open_based`, `verify_based` | `runtime_row_tree.rs` |
| Your own digest storage | `hash_row_leaves_into_slots` and `Blake3Node::hash_vertex_slots_into_keyed` | `runtime_rows.rs` |
| Leaf digests you computed yourself | `tree.commit_leaf_digests_above(leaves, lower, salts)` | `benches/benches/zook_shape.rs` |
| Positions to open | `tree.open_based(&opened_rows, &trapdoor, &positions)` | `commit_open_verify.rs` |
| A commitment to check | `tree.verify_based(&commitment, len, &positions, &opening)` | `commit_open_verify.rs` |
| 32-byte symbols, no salts, SHA-256 | `sha256_byte_layout::Sha256Config` and `commit_direct` | `sha256_direct.rs` |
| Another hash function | implement `LeafLayerHasher` and `InternalLayerHasher`, build a `Floorplan` | `src/hashers/sha256_byte_layout.rs` is the model |

## Things that go wrong

- **`open_based` takes the opened rows only**, in the order of the
  positions, not the whole message.
- **Positions are non-empty, sorted, distinct and in range.** Anything else
  is `TreeError` on the prover side and `false` on the verifier side.
- **Level 0 is the top.** The leaf layer of a binary tree over `2^d` leaves
  is level `d`. `Separator::for_layer(prefix, n, level)` takes that level.
- **Derive the key once per layer** with `layer_key`, then call the `_keyed`
  entries. Deriving it per call costs one BLAKE3 compression per call.
- **When you hash a layer in several runs**, pass
  `separator.starting_at(first_index)` for each run. Leaving it out gives
  digests that are valid for index 0 and wrong everywhere else, and nothing
  fails until verification.
- **Slot padding is not hashed.** A 28-byte digest in a 32-byte slot leaves
  four zero bytes that the entries write and do not read. If slots travel in
  a proof, the verifier must check the padding or drop it.
- **A BLAKE3 leaf is one chunk**: row + salt + 8 bytes is at most 1024. The
  typed leaf refuses to compile beyond that; `Blake3RowsConfig::new` and
  `hash_row_leaves_into_slots` return `RowShapeError::RowLength`.
- **A run-time row is passed as a slice** (`&[u8]`, or `Vec<u8>`) to
  `commit_based`, `open_based` and in an `Opening`. One of another length
  than the tree's is `TreeError::LeafInput` on commit and `false` on
  verify.
- **One configuration per protocol id.** The separator does not hold the
  arity, depth, cap width or digest length. Two different trees must not
  share a `(protocol_id, session_id)` pair.
- **Salts hide only if they are uniform and independent.** `commit_based`
  takes whatever you pass.
- **`-C target-cpu=native` or the `std` feature** is needed for the SHA-256
  kernels and the AVX-512 row routine to be chosen.

## Working on this repository

- `cargo fmt --all --check`, `cargo clippy --all-targets -p ark-mc --features sha256,blake3,hardware,parallel -- -D warnings`, `cargo test --workspace --features sha256,blake3,hardware,parallel`.
- Library code must not panic on any input; `unwrap`, `expect` and `panic!`
  are lint warnings outside tests. Preconditions that remain are listed in
  [`docs/PANIC_INVENTORY.md`](crates/merkle-commitment/docs/PANIC_INVENTORY.md).
- `unsafe` goes in `ark-hardware` only, each routine tested against the
  portable code.
- The SHA-256 direct tree is extracted to Lean (`cargo hax`). CI re-extracts
  and compares with the committed files, so a change to extracted code
  (`tree/`, `core/`, `hashers/staging.rs`, the SHA-256 hashers) needs the
  extraction and possibly the proofs updated. `blake3_byte_layout.rs` is not
  extracted.
- Digests are frozen by `tests/vectors.rs`. A change that moves them is a
  breaking change.
- Benchmarks live in `benches/`, a separate workspace. `your_shape` is the
  CI speed gate; `zook_shape` models a prover that hashes 2^18 rows of 512
  bytes in blocks.
