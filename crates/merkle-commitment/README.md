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

Two separate things are checked in Lean:

1. [z-lean](https://github.com/z-tech/z-lean/tree/main/VectorCommitment)
   defines a model of the construction, `ArkMc`, and proves properties of
   that model.
2. For one configuration, the Rust code is extracted to Lean and argued
   equivalent to that model.

### From the Rust code to the model

[hax](https://github.com/cryspen/hax) extracts the Rust code to Lean. This is
done for `Sha256Config::arity2` in the portable build only, in
[`proofs/sha256-direct/lean`](proofs/sha256-direct/lean):

- SHA-256 at every level, arity 2;
- a single root (cap width 1);
- exactly 2^depth symbols of 32 bytes, with depth at least 1 (a perfect tree,
  no padding or promotion);
- non-hiding (no salts).

The proofs argue that the extracted commit, open and verify are equivalent
to the Lean contract in z-lean (`9a3b678`). The extraction itself is trusted,
not proved, and nothing is shown about the compiled library. Other arities,
cap widths and message lengths, salted trees, the `hardware` and `parallel`
features, and BLAKE3 have no such proof.

The hash functions:

- **SHA-256.** The extracted compression function and 147-byte node hash
  equal [fips-180-4-lean](https://github.com/remix7531/fips-180-4-lean)'s
  (`f30e5e2`) `SHS.SHA256`. The general-length hash is not covered.
- **BLAKE3.** No proof: we have not identified a machine-checked
  specification to prove it against (TODO). The portable implementation
  extracts to Lean and type-checks, which shows nothing about what it
  computes.

### What z-lean proves about the model

These are statements about `ArkMc` in Lean, not about the Rust code. The
only link to the Rust code is the configuration above, which is non-hiding,
so the hiding and equivocation rows are not connected to any Rust code.

| Property | Meaning | Proved for the model under |
|---|---|---|
| Completeness | An honest opening is accepted. | nothing; it holds for any hash function |
| Position binding | Two accepted openings of one commitment do not disagree at an index. | collision resistance: openings that disagree contain a collision |
| Extractability | The committed message can be recovered from the adversary's hash queries, and accepted openings agree with it. | random oracle |
| Hiding (salted) | A commitment and its openings reveal almost nothing about unopened positions. | random oracle |
| Equivocation (salted) | A simulator commits first and opens later without knowing the message in advance. | programmable random oracle, and only in the restricted form below |

Every random-oracle result is in the classical random-oracle model, with an
error bound that grows with the number of oracle queries. A result of this
kind says something about SHA-256 or BLAKE3 only under the usual heuristic
that the hash behaves like a random oracle, which cannot be proved.

**Equivocation is proved only in a restricted form.** In
[`progEquivocation_tight`](https://github.com/z-tech/z-lean/blob/9a3b678842b359ad00c875cb9472db87aa11a143/VectorCommitment/Instances/ArkMc/Hiding/Equivocation.lean#L567-L574)
the message and the opened positions are fixed in advance, and the simulator
chooses the oracle's answers. Under the theorem's hypotheses, an observer
making `q` oracle calls distinguishes the simulation with advantage at most
`n q / 2^s` (`n` symbols, `s` salt bits).

The usual property is stronger and is not proved for this construction.
Chiesa–Yogev's [Lemma 18.7.1](https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L14443-L14478)
proves it for the classical salted binary tree: the adversary picks the
opened positions after seeing the root, and the simulator only queries the
oracle. For `ArkMc`, z-lean shows that one such statement is false:
[`equivocation_rom_false`](https://github.com/z-tech/z-lean/blob/9a3b678842b359ad00c875cb9472db87aa11a143/VectorCommitment/Instances/ArkMc/Counterexamples/EquivocationCounter.lean#L266-L283)
rules out a simulator that only queries the oracle and achieves error
`n q / 2^s + V q / 2^κ` (`V` internal vertices). Its witness is a one-symbol
tree with no internal level, a shape the Rust constructors reject. Whether
such a simulator exists with a larger error is open.

## Guarantees and limits

- **Limits.** Fewer than 65 535 levels, arities from 1 to 255, and for BLAKE3
  at most 2^56 symbols. Outside them, commit and open return
  `TreeError::InvalidPlacement` and verification returns `false`.
- **Panics in verification.** Verification is meant to reject malformed input
  without panicking. This is tested (`tests/vectors.rs`), not proved, except
  for the configuration above; `docs/PANIC_INVENTORY.md` lists the remaining
  panic sites.
- **Not constant time.** The tree hashes public data except salts, whose
  handling has not been reviewed for side channels.
- **`unsafe`.** Only in `ark-hardware`, which no proof covers. The portable
  path is the reference, and the frozen vectors match with and without
  `hardware`.
