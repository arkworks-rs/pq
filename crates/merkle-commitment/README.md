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
| ark-mc, portable | 2 | 890 | 429 |
| ark-mc, portable | 4 | 435 | 302 |
| ark-mc, portable | 8 | 310 | 325 |
| ark-mc, `hardware` | 2 | 84.2 | 45.5 |
| ark-mc, `hardware` | 4 | 35.7 | 31.7 |
| ark-mc, `hardware` | 8 | 26.6 | 31.8 |
| Winterfell 0.13 | 2 | 76.4 | 43.8 |
| Plonky3 0.8 (hashes each symbol first) | 2 | 122 | 117 |
| arkworks 0.6 | 2 | 250 | – |

### BLAKE3, 2^20 symbols

ark-mc uses keyed BLAKE3 with 28-byte symbols and digests; the others use
32 bytes.

| Library | Arity | Commit, ms | Verify, µs |
|---|---|---|---|
| ark-mc, portable | 2 | 117 | 71.6 |
| ark-mc, portable | 4 | 72.4 | 58.3 |
| ark-mc, portable | 8 | 60.2 | 68.7 |
| ark-mc, `hardware` | 2 | 17.0 | 26.4 |
| ark-mc, `hardware` | 4 | 8.72 | 16.3 |
| ark-mc, `hardware` | 8 | 6.61 | 15.2 |
| Winterfell 0.13 | 2 | 62.0 | 46.1 |
| Plonky3 0.8 (hashes each symbol first) | 2 | 78.9 | 84.3 |

### SHA-256, 2^17 symbols of 528 bytes

Every library hashes each symbol to a leaf digest, then builds the tree.

| Library | Arity | Commit, ms | Verify, µs |
|---|---|---|---|
| ark-mc, portable | 2 | 635 | 462 |
| ark-mc, portable | 4 | 577 | 358 |
| ark-mc, portable | 8 | 563 | 367 |
| ark-mc, `hardware` | 2 | 87.0 | 48.2 |
| ark-mc, `hardware` | 4 | 81.9 | 35.8 |
| ark-mc, `hardware` | 8 | 81.1 | 35.2 |
| Winterfell 0.13 | 2 | 55.0 | 46.6 |
| Plonky3 0.8 | 2 | 52.3 | 127 |
| arkworks 0.6 | 2 | 86.6 | 124 |

### BLAKE3, 2^17 symbols of 528 bytes

| Library | Arity | Commit, ms | Verify, µs |
|---|---|---|---|
| ark-mc, portable | 2 | 167 | 86.7 |
| ark-mc, portable | 4 | 162 | 74.4 |
| ark-mc, portable | 8 | 161 | 83.1 |
| ark-mc, `hardware` | 2 | 52.9 | 25.8 |
| ark-mc, `hardware` | 4 | 51.5 | 17.3 |
| ark-mc, `hardware` | 8 | 51.4 | 16.2 |
| Winterfell 0.13 | 2 | 70.2 | 52.7 |
| Plonky3 0.8 | 2 | 23.9 | 101 |

## Formal verification

The library is generic: the caller chooses the hash, the arity of each level,
the cap width and whether leaves are salted. A proof that the Rust code
matches the specification in
[z-lean](https://github.com/z-tech/z-lean/tree/main/VectorCommitment) needs
concrete code to extract, so each of those choices has to be fixed first.

We work through one such choice, `Sha256Config::arity2` in the portable
build (TODO: not finished):

- SHA-256 at every level, arity 2;
- a single root (cap width 1);
- exactly 2^depth symbols of 32 bytes, which makes the tree a perfect binary
  tree with no padding and no promoted items;
- non-hiding (no salts).

The same steps apply to any other configuration: extract it with
[hax](https://github.com/cryspen/hax), then prove the extracted commit, open
and check equal to the specification's.

The contract is three algorithms, commit, open and check, with these
properties:

| Property | Meaning |
|---|---|
| Completeness | An honest opening of a committed message is accepted. |
| Position binding | Two accepted openings of one commitment cannot disagree at an index. |
| Extractability | From a commitment one can recover the message that any accepted opening is consistent with. |
| Hiding | With salted leaves, a commitment and its openings reveal nothing about unopened positions. |
| Equivocation | A simulator that controls the random oracle can produce a commitment first and later open it to symbols of its choice; this is what zero-knowledge proofs built on the commitment use. |

The shipped portable hash functions:

- **SHA-256.** The portable compression function is proved equal to
  `SHS.SHA256.compress` of
  [fips-180-4-lean](https://github.com/remix7531/fips-180-4-lean), a Lean
  formalisation of FIPS 180-4. Padding and the chaining of compressions are
  not yet covered (TODO).
- **BLAKE3.** Not formalised: we have not identified a machine-checked
  specification to prove it against (TODO). The portable implementation already
  extracts to Lean and type-checks, so the proof can start once a target
  exists.
