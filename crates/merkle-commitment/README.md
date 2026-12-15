# Merkle Commitments (ark-mc)

Merkle commitments with SHA-256, BLAKE3, or bring your own hasher.
Commitments can be hiding (with salted leaves) or non-hiding. Each layer of the
tree can have its own arity and its own hash function.

The construction is defined in the
[Scheme PDF](docs/tex/construction.pdf).

> **Warning:** this is an experimental research library. It has not received
> a security review.

## Use

No hasher is on by default. Enable `sha256`, `blake3`, or both. With neither,
the crate is the hasher-generic core and you supply the hashers.

```toml
ark-mc = { version = "0.1", features = ["blake3", "hardware", "parallel", "std"] }
```

`hardware` hashes in SIMD batches (same digests), `std` detects CPU features
at run time, `parallel` uses the rayon pool, `rand` adds `commit_hiding`.
Without `std` the crate is `no_std` with `alloc`.

### A prover's commitment: salted rows, BLAKE3

```rust
use ark_mc::hashers::blake3_byte_layout::{encoded_len, Blake3BasedConfig, Blake3Leaf, Digest28};

const ROW: usize = 512;
const SALT: usize = 16;

let (protocol_id, session_id) = ([1u8; 32], [2u8; 32]);
let (depth, cap_width) = (10, 1);
let leaf = Blake3Leaf::<ROW, SALT, 28, { encoded_len(ROW + SALT) }>::default();
let config = Blake3BasedConfig::arity2(&protocol_id, &session_id, depth, cap_width, leaf);
let tree = config.tree().unwrap();

let rows: Vec<[u8; ROW]> = (0..1000u32).map(|i| [i as u8; ROW]).collect();
let salts: Vec<[u8; SALT]> = /* one fresh uniform salt per row */;

let committed = tree.commit_based::<_, Vec<Digest28>>(&rows, &salts).unwrap();

let positions = [3, 512, 999];
let opened: Vec<[u8; ROW]> = positions.iter().map(|&i| rows[i]).collect();
let opening = tree.open_based(&opened, &committed.trapdoor, &positions).unwrap();

assert!(tree.verify_based(&committed.commitment, rows.len(), &positions, &opening));
```

### Which call

Each has a file in [`examples/`](examples) that CI runs.

| You have | Call | Example |
|---|---|---|
| All rows in memory | `commit_based`, `open_based`, `verify_based` | [`commit_open_verify.rs`](examples/commit_open_verify.rs) |
| Rows computed block by block on your own threads | `commit_blocks` | [`streaming_blocks.rs`](examples/streaming_blocks.rs) |
| The same, again and again for one message length | `commit_blocks_reusing` with the last output's `trapdoor.layers` | its doc comment |
| A row length known at run time | `Blake3RowsConfig`: `commit_rows`, `commit_blocks`, `open_based`, `verify_based` | [`runtime_row_tree.rs`](examples/runtime_row_tree.rs) |
| Your own digest storage | `hash_row_leaves_into_slots`, `hash_vertex_slots_into_keyed` | [`runtime_rows.rs`](examples/runtime_rows.rs) |
| 32-byte symbols, no salts, SHA-256 (the proved tree) | `commit_direct`, `open_direct`, `verify_direct` | [`sha256_direct.rs`](examples/sha256_direct.rs) |

[AGENTS.md](../../AGENTS.md) has the longer table and the mistakes to avoid.
Changes are in [CHANGELOG.md](CHANGELOG.md).

### Against the tree you would write yourself

`benches/benches/your_shape.rs` times a twenty-line keyed-BLAKE3 tree (one
call per leaf and per parent, on the rayon pool) and this library, for the
shape you give it:

```sh
cd benches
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
[Proof statements](proofs/sha256-direct/lean/Sha256Direct/Verification/ZLeanMain.lean)

The statements hold for a tree of `depth ≥ 1` binary levels on a message of
exactly `2^depth` symbols, so there is one root and no promotion. The
700-symbol, depth-10 example above is valid Rust outside that scope. A normal
build also hashes eight inputs at a time through a portable batched SHA-256
that is excluded from the extraction (`cfg(not(hax))`); tests compare it with
the extracted one-input code.

For SHA-256, the hash proofs cover the compression function and the 147-byte
node input used by this tree.
[SHA-256 proofs](proofs/sha256-direct/lean/Sha256Direct/Verification/FipsMain.lean)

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
- **Malformed openings.** The [verification tests](tests/vectors.rs) exercise
  rejection of malformed inputs. The [panic inventory](docs/PANIC_INVENTORY.md)
  lists checks and preconditions in the implementation.
- **Not constant time.** The tree hashes public data except salts, whose
  handling has not been reviewed for side channels.
- **`unsafe`.** Only in `ark-hardware`, which no proof covers. The portable
  path is the reference, and the frozen vectors match with and without
  `hardware`. The SHA-256 kernels are used only if the CPU's SHA instructions
  are enabled at compile time or, with the `std` feature, detected at run
  time; on big-endian AArch64 the portable code is always used.
