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
ark-mc = { version = "0.1", features = ["sha256"] }
```

```rust
use ark_mc::hashers::sha256_byte_layout::{Digest, Sha256Config};

let protocol_id = [1; 32];
let session_id = [2; 32];
let (depth, cap_width) = (10, 1);
let config = Sha256Config::arity2(
  &protocol_id,
  &session_id,
  depth,
  cap_width
);
let tree = config.tree().unwrap();
let message: Vec<Digest> = (0..700u32).map(|i| [i as u8; 32]).collect();

let committed = tree.commit_direct::<Vec<Digest>>(
  &message.clone().into()
).unwrap();
let opening = tree.open_direct(
  message.clone(),
  &committed.trapdoor,
  &[3, 699]
).unwrap();
assert!(
  tree.verify_direct(&committed.commitment, 700, &[3, 699], &opening)
);
```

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
| Equivocation (salted) | For a fixed message and opening batch, a simulator publishes the cap before learning the opened positions and values, and later supplies a proof together with oracle answers. In the programmable random-oracle model, an observer making at most `q` oracle calls distinguishes this from an honest commitment and opening with advantage at most `n q / 2^s` (`n` symbols, `s`-bit salts), under the theorem's hypotheses. [Lean theorem](https://github.com/z-tech/z-lean/blob/9a3b678842b359ad00c875cb9472db87aa11a143/VectorCommitment/Instances/ArkMc/Hiding/Equivocation.lean#L567-L574) |

Chiesa–Yogev's [Lemma 18.7.1](https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L14443-L14478)
gives a different equivocation guarantee, for the classical salted binary tree:
the adversary chooses the positions after seeing the root, and an inefficient
simulator only queries the same random oracle, with a regularity-dependent
error. For a simulator that cannot program the oracle, z-lean shows that the
error `n q / 2^s + V q / 2^κ` (`V` internal vertices, `κ`-bit digests) does
not hold for every configuration of the generalized construction: it fails
for one symbol with no internal level
([counterexample](https://github.com/z-tech/z-lean/blob/9a3b678842b359ad00c875cb9472db87aa11a143/VectorCommitment/Instances/ArkMc/Counterexamples/EquivocationCounter.lean#L270)),
a tree the Rust constructors reject. Equivocation in the classical
random-oracle model for the generalized trees is not proved.

Nuances:
The salted results concern the Lean model. The Rust equivalence proofs above
cover an unsalted tree. Applying a random-oracle bound to a concrete hash
such as SHA-256 or BLAKE3 requires treating that hash as an ideal random
function. [Model definitions and bounds](https://github.com/z-tech/z-lean/blob/9a3b678842b359ad00c875cb9472db87aa11a143/VectorCommitment/Instances/ArkMc/Implements.lean)

## Guarantees and limits

- **Limits.** Fewer than 65 535 levels, arities from 1 to 255, and for BLAKE3
  at most 2^56 symbols. Outside them, commit and open return
  `TreeError::InvalidPlacement` and verification returns `false`.
- **Malformed openings.** The [verification tests](tests/vectors.rs) exercise
  rejection of malformed inputs. The [panic inventory](docs/PANIC_INVENTORY.md)
  lists checks and preconditions in the implementation.
- **Not constant time.** The tree hashes public data except salts, whose
  handling has not been reviewed for side channels.
- **`unsafe`.** Only in `ark-hardware`, which no proof covers. The portable
  path is the reference, and the frozen vectors match with and without
  `hardware`.
