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

The library is generic over the hash, the arity of each level, the cap width
and salting. A proof against the specification in
[z-lean](https://github.com/z-tech/z-lean/tree/main/VectorCommitment) needs
concrete code to extract, so those choices are fixed first.

We have done this for `Sha256Config::arity2` in the portable build:

- SHA-256 at every level, arity 2;
- a single root (cap width 1);
- exactly 2^depth symbols of 32 bytes (a perfect tree, no padding or promotion);
- non-hiding (no salts).

[`proofs/sha256-direct/lean`](proofs/sha256-direct/lean) proves from its
[hax](https://github.com/cryspen/hax) extraction that commit, open and verify
compute z-lean's (`9a3b678`) `ArkMc.commit`, `openProof` and `verify` (verify
on every input), and the round trip from `ArkMc.complete`. Two accepted
openings that disagree yield a SHA-256 collision, and verify is z-lean's
random-oracle verifier with SHA-256 as the oracle, so z-lean's binding and
extractability bounds apply in the classical random-oracle model.

The contract is three algorithms, commit, open and check, with these
properties:

| Property | Meaning |
|---|---|
| Completeness | An honest opening of a committed message is accepted. |
| Position binding | Two accepted openings of one commitment cannot disagree at an index. |
| Extractability | From a commitment one can recover the message that any accepted opening is consistent with. |
| Hiding | With salted leaves, a commitment and its openings reveal nothing about unopened positions. |
| Equivocation | The simulator publishes a commitment before learning the requested positions and values, then produces an opening whose view is close to an honest one in the stated experiment. |

The shipped portable hash functions:

- **SHA-256.** The extracted compression and 147-byte node hash equal
  [fips-180-4-lean](https://github.com/remix7531/fips-180-4-lean)'s
  (`f30e5e2`) `SHS.SHA256`. The general-length hash is not covered.
- **BLAKE3.** Not formalised: we have not identified a machine-checked
  specification to prove it against (TODO). The portable implementation
  already extracts to Lean and type-checks.

## Guarantees and limits

- **Limits.** Fewer than 65 535 levels, arities from 1 to 255, and for BLAKE3
  at most 2^56 symbols. Outside them, commit and open return
  `TreeError::InvalidPlacement` and verification returns `false`.
- **No panics in verification.** Malformed input is rejected, not panicked on;
  `tests/vectors.rs` checks this and `docs/PANIC_INVENTORY.md` lists the
  remaining panic sites.
- **Not constant time.** The tree hashes public data except salts, whose
  handling has not been reviewed for side channels.
- **`unsafe`.** Only in `ark-hardware`, which no proof covers. The portable
  path is the reference, and the frozen vectors match with and without
  `hardware`.
- **Security proofs.** [z-lean](https://github.com/z-tech/z-lean/tree/main/VectorCommitment)
  proves the construction meets the vector commitment contract, under these
  assumptions:

| Property | Model or assumption for the stated guarantee | Why |
|---|---|---|
| Completeness | nothing | Holds for any hash function. |
| Position binding | collision resistance | Two accepted openings that disagree contain a collision. |
| Extractability | random oracle | The extractor reads the message from the adversary's hash queries. |
| Hiding (salted) | random oracle | A salted leaf digest must look uniformly random. |
| Equivocation (salted ArkMc) | programmable random oracle | For a fixed message and opening batch, the Lean simulator publishes the cap first and later supplies a proof and oracle answers. Its distinguishing error against `q`-call observers is at most `n q / 2^s` (`n` symbols, `s` salt bits) under the theorem's hypotheses ([`progEquivocation_tight`](https://github.com/z-tech/z-lean/blob/9a3b678842b359ad00c875cb9472db87aa11a143/VectorCommitment/Instances/ArkMc/Hiding/Equivocation.lean#L567-L574)). |

Chiesa–Yogev's [Lemma 18.7.1](https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L14443-L14478)
gives a different guarantee for the classical salted binary tree: the
adversary picks the opened positions after seeing the root, and an inefficient
simulator that only queries the same random oracle achieves a
regularity-dependent error. For ArkMc,
[`equivocation_rom_false`](https://github.com/z-tech/z-lean/blob/9a3b678842b359ad00c875cb9472db87aa11a143/VectorCommitment/Instances/ArkMc/Counterexamples/EquivocationCounter.lean#L266-L283)
rules out a read-only simulator with the uniform error
`n q / 2^s + V q / 2^κ` (`V` internal vertices), by a one-symbol witness with
no internal level; a larger, regularity-dependent error is not excluded.
