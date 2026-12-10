# Map from the Lean specifications to the Rust code

Work package G of `HARDENING_PLAN.md`. Made against:

- `Spec.lean`: `crates/merkle-commitment/proofs/sha256-arity2/lean/Sha256Arity2/Verification/Spec.lean`
  on branch `extract-sha256-arity2` at commit `ed2cece` (not on `main`);
- the z-lean model: `VectorCommitment/Instances/ArkMc/Tree.lean` and
  `Placement.lean` in `z-tech/z-lean` PR 41 at commit
  `0675a7d3631aa1ccf5aaa16e66aadf2278d45566`;
- Rust: `main` at `f75c9db`, plus `src/extraction/sha256_arity2.rs` on
  `extract-sha256-arity2`.

Book sections refer to `docs/tex/textbook_chapter_draft.tex`.

"Same shape" means the Rust item computes the Lean definition by the same
recursion or loop, so the two can be read side by side.

## `Spec.lean` (SHA-256, arity 2, perfect trees only)

| Lean | Rust | Book | Same shape? |
|---|---|---|---|
| `spec.Digest` | `sha256_byte_layout::Digest` (`[u8; 32]`) | Instantiation from one byte hash | yes |
| `spec.le` | `to_le_bytes` in `Separator::for_layer`, `for_node` (`src/core/separator.rs`) | Instantiation from one byte hash | no: Rust writes fixed-width words into a buffer; Lean builds a list digit by digit |
| `spec.nodeInput` | `Separator::for_node` + `write_children` (extraction branch) or the `hash_layer` closure of `Sha256Node` (`main`); pure form in `src/hashers/sha256_reference.rs::vertex_bytes` | Instantiation from one byte hash | no in production (buffer filling); yes for `vertex_bytes` |
| `spec.level` | `extraction::sha256_arity2::hash_level` | Construction | no: Rust stages 16 encodings at a time through `hash_staged` |
| `spec.level_length` (theorem) | the length assertion in `hash_level`'s callers | — | not applicable |
| `spec.up` | the bottom-up loop of `extraction::sha256_arity2::commit` | Construction | yes, up to the loop/recursion change |
| `spec.commit` | `extraction::sha256_arity2::commit`; in the library `Tree::commit_direct` (`src/tree/commit.rs`) | Construction | yes for the extraction; the library adds placement and carries |
| `is_perfect_loop_spec` (theorem) | the loop in `extraction::sha256_arity2::is_perfect` | Shape, placement, and caps | yes |
| `is_perfect_spec` (theorem) | `extraction::sha256_arity2::is_perfect` | Shape, placement, and caps | yes |
| `commit_rejects` (theorem) | the early `Err(TreeError::InvalidPlacement)` of `extraction::sha256_arity2::commit` | — | yes |
| `HashLevelSpec` | the contract between `hash_level` and SHA-256 of `nodeInput` | Instantiation from one byte hash | not applicable |
| `hash_level_hashes_node_bytes` (theorem, `sorry`) | `hash_level`, `hash_staged`, `Separator::for_node`, `write_children`, `Sha256SharedPrefix` | Instantiation from one byte hash | no; see `PARTS_INTERFACE.md` |
| `commit_spec` (theorem, `sorry`) | `extraction::sha256_arity2::commit` | Construction | — |
| `commit_open_verify_complete` (theorem, `sorry`) | `extraction::sha256_arity2::{commit, open, verify}` | Completeness | — |

## z-lean `Tree.lean` (the general construction)

| Lean | Rust | Book | Same shape? |
|---|---|---|---|
| `Id` | `[u8; 32]` protocol and session ids (`Sha256Config`, `Blake3Config`) | Components and separators | yes |
| `le` | `to_le_bytes` in `src/core/separator.rs` | Instantiation from one byte hash | no (as `spec.le`) |
| `Sep` | `Separator` (`src/core/separator.rs`) | Components and separators | no: Rust splits it into a layer prefix (`for_layer`) and per-node fields (`for_node`) |
| `Sep.bytes` | `Separator::for_node` | Components and separators | yes in content; Rust writes into a fixed buffer |
| `Level` | a floorplan entry `(AdapterKey, HasherKey)` resolved by the generated collection (`src/macros/collection.rs`) | Floorplans | no: Rust dispatches through keys and a backend |
| `Config` | `Tree` (`src/tree/tree.rs`) with its `Floorplan` | Floorplans | no: Rust borrows its parts and stores derived `arities`, `carry_allowed` |
| `depth` | `Tree::depth` | Floorplans | yes |
| `capacity` | `Tree::capacity` | Shape, placement, and caps | yes; Rust saturates on overflow |
| `sep` | `Separator::for_layer(..).for_node(..)` | Components and separators | yes |
| `plan` | `Tree::placement_for` with `PlacementOracle::resolve` (`src/core/placement.rs`) | Shape, placement, and caps | no: Lean pairs levels with given carry flags; Rust computes the flags (`min_hashes`) |
| `chunks` | slicing into windows of `arity` inside the hashers and `select_siblings` | Construction | no |
| `split` | the carry split inside `commit_above` and `select_siblings` | Construction | no |
| `nextWidth` | the per-level width update in `valid_placement` and `Tree::shape` | Shape, placement, and caps | yes |
| `hashBlocks` | `InternalLayerHasher::hash_layer` | Construction | no: Rust hashes a whole layer with staging |
| `stepCommit` | one iteration of the level loop in `commit_above` | Construction | yes, up to the loop/recursion change |
| `commitUp` | the level loop in `commit_above` | Construction | yes |
| `Config.topWidth` | the final width computed in `valid_placement` | Shape, placement, and caps | yes |
| `Config.valid` | `valid_placement` | Shape, placement, and caps | yes |
| `commit` | `Tree::commit_direct`, `commit_based` | Construction | yes in structure; Rust returns a `CommitOutput` |
| `emit` | the sibling collection in `select_siblings` | Paths and cosets | no |
| `openBlocks` | `select_siblings` | Paths and cosets | no: Rust tracks parents and indices in vectors |
| `stepOpen` | one level of `Tree::coset` (`src/tree/open.rs`) | Paths and cosets | yes, up to the loop/recursion change |
| `openUp` | `Tree::coset` | Paths and cosets | yes |
| `marks` | the query indices passed to `coset` | Paths and cosets | no: Rust keeps indices; Lean keeps a marked message |
| `openProof` | `Tree::open_direct`, `open_based` | Paths and cosets | yes in structure |
| `fill` | the coset consumption inside `reconstruct_parents` | Paths and cosets | no |
| `verifyBlocks` | `reconstruct_parents` (`src/tree/verify.rs`) | Construction (verification) | no |
| `stepVerify` | one level of the loop in `verify_direct` | Construction (verification) | yes, up to the loop/recursion change |
| `verifyUp` | the level loop in `verify_direct`, `verify_based` | Construction (verification) | yes |
| `initial` | the queried values with `is_valid_query` | Construction (verification) | no |
| `capMatches` | `verify_cap` | Construction (verification) | yes |
| `verify` | `Tree::verify_direct`, `verify_based` | Construction (verification) | yes in structure |

## z-lean `Placement.lean`

| Lean | Rust | Book | Same shape? |
|---|---|---|---|
| `Fits` | none: the per-level fit is implied, not checked, by `valid_placement` | placement validity (lemma) | not applicable |

## Proposed renames (not performed)

They would make names match where the shapes already match. Each touches
files the extraction branch is rewriting, so they wait for it.

| Rust today | Proposed | Matches |
|---|---|---|
| `valid_placement` | `config_valid` | `Config.valid` |
| `Tree::coset` | `open_up` | `openUp` |
| `select_siblings` | `open_blocks` | `openBlocks` |
| `reconstruct_parents` | `verify_blocks` | `verifyBlocks` |
| `verify_cap` | `cap_matches` | `capMatches` |
| `commit_above` | `commit_up` | `commitUp` |
| `extraction::sha256_arity2::hash_level` | `level` | `spec.level` |
