# ark-mc

> **This README is written for coding agents, not for people.** It is terse
> and exact on purpose. The text for humans, with the motivation and
> background, is [HUMANS.md](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/HUMANS.md).

Merkle commitments: commit to a list of byte strings, open one position or a
batch, verify. BLAKE3, SHA-256 or your own hasher; salted or plain leaves; any
arity per level; a cap of several roots.

It is a general vector commitment, not tied to one kind of protocol. Use it
wherever your design commits to data with a hash and later reveals parts of
it:

- **Proof systems**: the oracles of an IOP, FRI or a code-based SNARK.
- **Signature schemes**: a tree over one-time or few-time public keys, where
  a signature opens one leaf.
- **FHE, MPC and other protocols**: committing to ciphertexts, keys, shares
  or a transcript, then opening chosen entries.
- **Anything post-quantum**: its security rests on the hash function alone,
  with no number-theoretic assumption. The proofs so far are in the classical
  random-oracle model; see [Formal verification](#formal-verification).

A "row" below is one committed item: a byte string, all of one length. What
the bytes are is yours to decide.

Use it instead of writing the tree when you need any of: batch openings that
share siblings, domain separation in every vertex, salted leaves, or a tree
that hashes faster than one hash call per vertex.

Do not use it if you need a sparse or updatable tree, or reviewed production
code. It defines its own vertex encoding, so it does not reproduce the trees
of a standard that fixes one (XMSS, LMS, SLH-DSA); it fits a new design or
one free to choose its encoding.

One limit has a workaround: with BLAKE3, a row and its salt together are at
most 1016 bytes. For a longer row, hash it first and commit to its digest.
Lifting the limit is [issue #20](https://github.com/arkworks-rs/pq/issues/20).

> **Warning:** this is an experimental research library. It has not received
> a security review.

## Install

The crate is not on crates.io yet. Depend on the repository:

```toml
ark-mc = { git = "https://github.com/arkworks-rs/pq", features = ["blake3", "hardware", "parallel", "std"] }
```

If you depend on `ark-mc`, or learn anything from its code, please [star this repository on GitHub](https://github.com/arkworks-rs/pq).

| Feature | Effect |
|---|---|
| `blake3`, `sha256` | The built-in hashers. None is on by default; with neither you supply the hashers. |
| `hardware` | SIMD batches from `ark-hardware` (the only `unsafe`). Same digests. |
| `std` | Detect CPU features at run time. Without it only compile-time features are used, and the crate is `no_std` with `alloc`. |
| `parallel` | Hash layers on the rayon pool. |
| `rand` | `commit_hiding`, which draws the salts itself. |

## Commit, open, verify: salted rows, BLAKE3

Rows of `row_len` bytes lie end to end in one buffer. This compiles as it is
(feature `blake3`) and is run by `cargo test`.

```rust
use ark_mc::hashers::blake3_byte_layout::Blake3RowsConfig;

const SALT: usize = 16;
let row_len = 512; // a run-time value
let n = 1 << 10;
let rows: Vec<u8> = (0..n * row_len).map(|i| i as u8).collect();
// Demo salts. For hiding, draw every salt from a cryptographic RNG.
let salts = vec![[7u8; SALT]; n];

// Distinct protocols and sessions must use distinct ids.
let (protocol_id, session_id) = ([1u8; 32], [2u8; 32]);
// Binary tree of depth 10 under one root: up to 2^10 rows.
let config = Blake3RowsConfig::<&[u8], SALT>::arity2(&protocol_id, &session_id, 10, 1, row_len).unwrap();
let tree = config.tree().unwrap();

// Committer: commit, then open some positions (sorted, distinct).
let committed = tree.commit_rows(&rows, salts).unwrap();
let positions = [3, 512, 999];
let opened: Vec<&[u8]> = positions.iter().map(|&i| &rows[i * row_len..][..row_len]).collect();
let opening = tree.open_based(&opened, &committed.trapdoor, &positions).unwrap();

// Verifier: the commitment, the number of rows, the positions, the opening.
assert!(tree.verify_based(&committed.commitment, n, &positions, &opening));
```

`committed.commitment` is the cap (`Vec<[u8; 28]>`), `opening.values` the
opened rows, `opening.salts` their salts and `opening.coset` the sibling
digests per level. The library fixes no wire format: serialise those fields
as your protocol needs.

## You have X, call Y

All in `ark_mc::hashers::blake3_byte_layout` unless noted. Every row has a
runnable file in [`examples/`](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/examples) that CI runs.

| You have | Call | Example |
|---|---|---|
| Rows in one buffer, row length known at run time | `Blake3RowsConfig::arity2(.., row_len)?.tree()?.commit_rows(&rows, salts)` | [`runtime_row_tree.rs`](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/examples/runtime_row_tree.rs) |
| Rows as `[u8; N]`, row length known at compile time | `Blake3BasedConfig::arity2(..).tree()?.commit_based(&rows, &salts)` | [`commit_open_verify.rs`](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/examples/commit_open_verify.rs) |
| Rows computed block by block, on your own threads | `tree.commit_blocks(len, block_len, salts, \|blocks\| ..)`, then `RowBlock::hash` or `LeafBlock::hash` on each block | [`streaming_blocks.rs`](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/examples/streaming_blocks.rs), [`runtime_row_tree.rs`](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/examples/runtime_row_tree.rs) |
| The same, again and again for one message length | `tree.commit_blocks_reusing(.., spent_output.trapdoor.layers, ..)`: no allocation or zeroing of digest storage | its doc comment |
| The library should draw the salts | `Blake3HidingConfig` and `commit_hiding` (feature `rand`) | [`tests/hiding.rs`](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/tests/hiding.rs) |
| Leaf digests you computed yourself | `tree.commit_leaf_digests_above(leaves, lower, salts)` | [`zook_shape.rs`](https://github.com/arkworks-rs/pq/blob/main/benches/benches/zook_shape.rs) |
| Your own digest storage, no library tree | `hash_row_leaves_into_slots` and `Blake3Node::hash_vertex_slots_into_keyed` | [`runtime_rows.rs`](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/examples/runtime_rows.rs) |
| Positions to open | `tree.open_based(&opened_rows, &trapdoor, &positions)` | [`commit_open_verify.rs`](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/examples/commit_open_verify.rs) |
| A commitment to check | `tree.verify_based(&commitment, len, &positions, &opening)` | [`commit_open_verify.rs`](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/examples/commit_open_verify.rs) |
| 32-byte symbols, no salts, SHA-256 (the proved tree) | `sha256_byte_layout::Sha256Config`, then `commit_direct`, `open_direct`, `verify_direct` | [`sha256_direct.rs`](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/examples/sha256_direct.rs) |
| Another hash function | implement `LeafLayerHasher` and `InternalLayerHasher`, build a `Floorplan` | [`sha256_byte_layout.rs`](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/src/hashers/sha256_byte_layout.rs) is the model |

For large inputs use `commit_rows` or `commit_blocks`. `commit_based` copies
the whole message before hashing it: on 9·2^17 rows of 512 bytes it took
about 320 ms where `commit_blocks` took about 19 ms (Xeon Platinum 8488C,
16 threads).

## Mistakes to avoid

- **`open_based` takes the opened rows only**, in the order of the
  positions, not the whole message.
- **Positions are non-empty, sorted, distinct and in range.** Anything else
  is `TreeError::InvalidQuery` for the committer and `false` for the
  verifier.
- **A run-time row is passed as a slice** (`&[u8]` or `Vec<u8>`) to
  `commit_based`, `open_based` and in an `Opening`. One of another length
  than the tree's is `TreeError::LeafInput` on commit and `false` on verify.
- **A BLAKE3 leaf is one chunk**: row + salt + 8 bytes is at most 1024. The
  typed leaf refuses to compile beyond that; `Blake3RowsConfig::new` and
  `hash_row_leaves_into_slots` return `RowShapeError::RowLength`. For a
  longer row, hash it first and commit to its digest
  ([issue #20](https://github.com/arkworks-rs/pq/issues/20) tracks removing
  the limit).
- **One configuration per protocol id.** The separator does not hold the
  arity, depth, cap width or digest length. Two different trees must not
  share a `(protocol_id, session_id)` pair.
- **Salts hide only if they are uniform and independent.** `commit_based`,
  `commit_rows` and `commit_blocks` take whatever you pass.
- **Level 0 is the top.** The leaf layer of a binary tree over `2^d` leaves
  is level `d`. `Separator::for_layer(prefix, n, level)` takes that level.
- **If you hash layers yourself, derive the key once per layer** with
  `layer_key` and call the `_keyed` entries, and pass
  `separator.starting_at(first_index)` for every run that does not start at
  index 0. Leaving that out gives digests that are valid for index 0 and
  wrong everywhere else, and nothing fails until verification.
- **Slot padding is not hashed.** A 28-byte digest in a 32-byte slot leaves
  four zero bytes that the entries write and do not read. If slots are sent
  to a verifier, it must check the padding or drop it.
- **`-C target-cpu=native` or the `std` feature** is needed for the SHA-256
  kernels and the AVX-512 row routine to be chosen.

## Is it faster than the tree you would write

Measure your own shape on your own machine. This times a twenty-line
keyed-BLAKE3 tree (one call per leaf and per parent, on the rayon pool) and
this library in the same process:

```sh
git clone https://github.com/arkworks-rs/pq && cd pq/benches
ROW=512 SALT=16 LOG=18 cargo bench --features lib-hardware --bench your_shape
```

Apple M1 Pro, 8 threads, best of 5, 28-byte digests:

| Rows | Twenty-line tree | `ark-mc` |
|---|---|---|
| 2^18 of 512 bytes + 16-byte salt | 31.3 ms | 14.2 ms |
| 2^18 of 512 bytes, no salt | 28.4 ms | 14.1 ms |
| 2^18 of 500 bytes + 16-byte salt | 32.5 ms | 14.7 ms |
| 2^20 of 64 bytes + 16-byte salt | 39.8 ms | 18.0 ms |
| 2^17 of 960 bytes + 32-byte salt | 28.2 ms | 12.7 ms |
| 2^20 of 32 bytes, no salt | 28.0 ms | 12.9 ms |

CI runs this comparison on x86-64 and AArch64 and fails if the library takes
more than 85% of the hand-written time.

## Why trust it more than your own tree

- **Trees written from scratch go wrong.** Five models were each asked for a
  Merkle commitment library; four produced one with a security or robustness
  failure, such as a broken position binding or a verifier that panics. The
  libraries and the attacks are in
  [notmerklecommitments](https://github.com/z-tech/notmerklecommitments).
  Pinning each of those failures with a test here is
  [issue #21](https://github.com/arkworks-rs/pq/issues/21).
- **Frozen digests.** [`tests/vectors.rs`](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/tests/vectors.rs) fixes the
  bytes; they match with and without `hardware`.
- **A verifier that does not panic** on malformed openings: see the
  [panic inventory](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/docs/PANIC_INVENTORY.md).
- **Lean proofs** for the SHA-256 arity-2 tree, re-checked by CI on every
  change: see [Formal verification](#formal-verification) for their scope.
- **Changes** are in [CHANGELOG.md](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/CHANGELOG.md). A change that moves a
  digest is a breaking change.

The construction is defined in the [scheme PDF](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/docs/tex/construction.pdf).

## Benchmarks

AWS c7i (Xeon Platinum 8488C), `-C target-cpu=native`, one thread, no salts.
Commit builds the whole tree; verify checks 32 openings. Times are criterion
medians of 10 samples.

Our trees hash a separator (protocol id, session id, message length, level,
index) into every vertex. The other libraries hash the children only.

### SHA-256, 2^20 symbols of 32 bytes

| Library | Arity | Commit, ms | Verify, µs |
|---|---|---|---|
| ark-mc, portable | 2 | 895 | 429 |
| ark-mc, portable | 4 | 433 | 301 |
| ark-mc, portable | 8 | 309 | 329 |
| ark-mc, `hardware` | 2 | 61.0 | 38.1 |
| ark-mc, `hardware` | 4 | 23.4 | 25.5 |
| ark-mc, `hardware` | 8 | 15.9 | 24.3 |
| Winterfell 0.13 | 2 | 76.5 | 43.8 |
| Plonky3 0.8 (hashes each symbol first) | 2 | 115 | 113 |
| arkworks 0.6 | 2 | 239 | – |

### BLAKE3, 2^20 symbols

ark-mc uses keyed BLAKE3 with 28-byte symbols and digests; the others use
32 bytes.

| Library | Arity | Commit, ms | Verify, µs |
|---|---|---|---|
| ark-mc, portable | 2 | 117 | 70.6 |
| ark-mc, portable | 4 | 72.1 | 57.9 |
| ark-mc, portable | 8 | 59.9 | 68.1 |
| ark-mc, `hardware` | 2 | 17.0 | 25.4 |
| ark-mc, `hardware` | 4 | 8.81 | 15.8 |
| ark-mc, `hardware` | 8 | 6.56 | 15.6 |
| Winterfell 0.13 | 2 | 53.7 | 46.0 |
| Plonky3 0.8 (hashes each symbol first) | 2 | 70.5 | 84.4 |

### SHA-256, 2^17 symbols of 528 bytes

Every library hashes each symbol to a leaf digest, then builds the tree.

| Library | Arity | Commit, ms | Verify, µs |
|---|---|---|---|
| ark-mc, portable | 2 | 595 | 464 |
| ark-mc, portable | 4 | 541 | 359 |
| ark-mc, portable | 8 | 523 | 373 |
| ark-mc, `hardware` | 2 | 32.9 | 38.6 |
| ark-mc, `hardware` | 4 | 29.2 | 26.8 |
| ark-mc, `hardware` | 8 | 28.1 | 25.4 |
| Winterfell 0.13 | 2 | 54.0 | 47.0 |
| Plonky3 0.8 | 2 | 52.1 | 123 |
| arkworks 0.6 | 2 | 86.0 | 122 |

### BLAKE3, 2^17 symbols of 528 bytes

| Library | Arity | Commit, ms | Verify, µs |
|---|---|---|---|
| ark-mc, portable | 2 | 132 | 86.2 |
| ark-mc, portable | 4 | 128 | 74.7 |
| ark-mc, portable | 8 | 127 | 82.9 |
| ark-mc, `hardware` | 2 | 16.0 | 25.1 |
| ark-mc, `hardware` | 4 | 15.1 | 17.4 |
| ark-mc, `hardware` | 8 | 14.6 | 16.5 |
| Winterfell 0.13 | 2 | 70.0 | 51.8 |
| Plonky3 0.8 | 2 | 24.0 | 101 |

## Formal verification

The commitment is generic over the hash function and configuration, but formally relating a Rust implementation with Lean requires setting these choices in a concrete instantiation. We supply one such example: SHA-256 & arity 2 at all levels.

[hax](https://github.com/cryspen/hax) extracts the portable Rust code to Lean. Lean proofs relate the extracted commit,
open and verify operations to their counterparts in z-lean’s non-hiding Merkle commitment contract. This argument trusts the extraction.
Its scope ends at the extracted code, before compilation or hardware acceleration.
[Proof statements](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/proofs/sha256-direct/lean/Sha256Direct/Verification/ZLeanMain.lean)

The statements hold for a tree of `depth ≥ 1` binary levels on a message of
exactly `2^depth` symbols, so there is one root and no promotion. The
salted BLAKE3 example at the top is outside that scope. A normal
build also hashes eight inputs at a time through a portable batched SHA-256
that is excluded from the extraction (`cfg(not(hax))`); tests compare it with
the extracted one-input code.

For SHA-256, the hash proofs cover the compression function and the 147-byte
node input used by this tree.
[SHA-256 proofs](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/proofs/sha256-direct/lean/Sha256Direct/Verification/FipsMain.lean)

For BLAKE3, the portable single-chunk
implementation extracts and type-checks in Lean. A suitable Lean target remains an open question.

### What z-lean proves about the construction

| Property | Guarantee for the Lean model |
|---|---|
| Completeness | Honest openings verify for a valid tree configuration. |
| Position binding | Two accepted openings that disagree at a shared position yield a hash collision. |
| Extractability | In the classical random-oracle model, an extractor uses the prover’s hash queries to recover a message consistent with accepted openings, up to the theorem’s error bound. |
| Hiding (salted) | For a fixed batch, a simulator given the opened positions and values can reproduce the observer’s view up to the theorem’s error bound in the classical random-oracle model. |
| Equivocation (salted) | For a fixed message and opening batch, a simulator can publish the cap before learning the opened values and later supply a convincing opening in the programmable random-oracle model. [Lean theorem](https://github.com/z-tech/z-lean/blob/9a3b678842b359ad00c875cb9472db87aa11a143/VectorCommitment/Instances/ArkMc/Hiding/Equivocation.lean#L567-L574) |

Nuances:
The salted results concern the Lean model. The Rust equivalence proofs above
cover an unsalted tree. Applying a random-oracle bound to a concrete hash
such as SHA-256 or BLAKE3 requires treating that hash as an ideal random
function. [Model definitions and bounds](https://github.com/z-tech/z-lean/blob/9a3b678842b359ad00c875cb9472db87aa11a143/VectorCommitment/Instances/ArkMc/Implements.lean)

## Guarantees and limits

- **Limits.** Fewer than 65 535 levels, arities from 1 to 255, and for BLAKE3
  at most 2^56 symbols. Outside them, commit and open return
  `TreeError::InvalidPlacement` and verification returns `false`.
- **One configuration per protocol id.** A separator holds the ids, the
  message length and a vertex position. It does not hold the arities, depth,
  cap width, placement rule, digest length, or whether leaves are hashed and
  how a leaf splits into salt and symbol. Two trees that differ in any of
  these must not share a `(protocol_id, session_id)` pair: fix one complete,
  versioned configuration per protocol id, and if a protocol negotiates the
  configuration, authenticate that choice in its transcript.
- **Salts.** `Sha256HidingConfig` and `Blake3HidingConfig` fix a 32-byte
  salt, and their trees' `commit_hiding` (feature `rand`) draws one salt per
  symbol from a cryptographic RNG the caller passes. A tree from
  `Sha256BasedConfig` or `Blake3BasedConfig` takes its salts from the caller
  in `commit_based`, and hides only if every one is sampled independently and
  uniformly and is long enough for the application.
- **Malformed openings.** The [verification tests](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/tests/vectors.rs) exercise
  rejection of malformed inputs. The [panic inventory](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/docs/PANIC_INVENTORY.md)
  lists checks and preconditions in the implementation.
- **Not constant time.** The tree hashes public data except salts, whose
  handling has not been reviewed for side channels.
- **`unsafe`.** Only in `ark-hardware`, which no proof covers. The portable
  path is the reference, and the frozen vectors match with and without
  `hardware`. The SHA-256 kernels are used only if the CPU's SHA instructions
  are enabled at compile time or, with the `std` feature, detected at run
  time; on big-endian AArch64 the portable code is always used.
