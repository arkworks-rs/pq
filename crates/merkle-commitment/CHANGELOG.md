# Changelog

## Unreleased

No digest changes: the frozen vectors in `tests/vectors.rs` are untouched.

### Added

- `Blake3RowsConfig` and `Blake3RowsTree`: the based BLAKE3 tree for a row
  length given at run time, with `Blake3RowLeaf`, `RowSlices` and
  `RowBytes`. A row is passed as a slice to `commit_based`, `open_based`
  and `verify_based`; `commit_rows` hashes rows that lie end to end in one
  buffer, and `commit_blocks` with `RowBlock` commits block by block. Same
  commitment, trapdoor and openings as `Blake3BasedConfig` with a
  `Blake3Leaf` of that row length.
- `commit_blocks_reusing` on `Blake3BasedTree` and `Blake3RowsTree`:
  `commit_blocks` that takes its digest storage from the layers of a spent
  commitment instead of allocating and zeroing it. Same output.
- `LeafLayerHasher::accepts` (provided, `true`): a leaf hasher can refuse an
  adapted layer.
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
- `AGENTS.md`, a root `README.md`.

### Changed

- `commit_blocks` makes one allocation for all blocks instead of one per
  block, and with `parallel` zeroes long digest layers on rayon's threads.
  For 2^20 + 2^17 rows in 256-row blocks under an allocator that reuses
  memory: about 6 ms of set-up before the first block, now 1.6 ms, and
  under 0.4 ms with `commit_blocks_reusing` (c7i.4xlarge, 16 threads).
- Breaking: `TreeError::LeafInput` and `BlockCommitError::RowBytes` are new
  variants; an exhaustive `match` on either needs an arm.
- Every BLAKE3 entry builds its hash inputs in place instead of copying
  them into the batch. `commit_based` on 2^18 rows of 512 bytes: 76 to 79 ms
  from 82 ms (Apple M1 Pro, 8 threads).
- The compile-time size checks of `Blake3Leaf` and `Blake3Node` say what the
  limit is and what to do instead.
- `ark-hardware` and `ark-hashers` accept `blake3` from 1.8.3 below 1.9
  (was exactly 1.8.9).
