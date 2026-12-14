# Changelog

## Unreleased

No digest changes: the frozen vectors in `tests/vectors.rs` are untouched.

### Added

- `Blake3BasedTree::commit_blocks` and `LeafBlock`: commit to rows block by
  block from the caller's threads; each block hashes its leaves and the tree
  levels inside it. Same commitment and trapdoor as `commit_based`.
- `hash_row_leaves_into_slots`: BLAKE3 leaves for a row length and salt
  length given at run time, written into digest slots. Errors are
  `RowShapeError`.
- `Blake3Leaf::hash_leaf_slots_into_keyed`,
  `Blake3Node::hash_vertex_slots_into_keyed`: write `D`-byte digests into
  `W`-byte slots of the caller's storage.
- `layer_key`, `Blake3Leaf::hash_leaves_into_keyed`,
  `Blake3Node::hash_vertices_into_keyed`: derive a layer's key once instead
  of once per call.
- `Blake3BasedOutput`, `BlockCommitError`.
- `ark-hardware`: `KeyedBlake3::compress_many_into_slots`,
  `compress_rows_with_tail`, `finishes_rows_wide`.
- Examples (`examples/`), run by CI.
- `benches/benches/your_shape.rs`: any tree shape against a hand-written
  keyed-BLAKE3 tree; CI fails if the library stops being faster.
- CI: a job that requires the AVX-512 routines to be the ones tested where
  the runner has AVX-512F, and a job on the oldest accepted `blake3`.
- `AGENTS.md`, `MIGRATING.md`, a root `README.md`.

### Changed

- Every BLAKE3 entry builds its hash inputs in place instead of copying
  them into the batch. `commit_based` on 2^18 rows of 512 bytes: 76 to 79 ms
  from 82 ms (Apple M1 Pro, 8 threads).
- The compile-time size checks of `Blake3Leaf` and `Blake3Node` say what the
  limit is and what to do instead.
- `ark-hardware` and `ark-hashers` accept `blake3` from 1.8.3 below 1.9
  (was exactly 1.8.9).
