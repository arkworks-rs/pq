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
| Equivocation | A simulator that controls the random oracle can produce a commitment first and later open it to symbols of its choice; this is what zero-knowledge proofs built on the commitment use. |

The shipped portable hash functions:

- **SHA-256.** The extracted compression and 147-byte node hash equal
  [fips-180-4-lean](https://github.com/remix7531/fips-180-4-lean)'s
  (`f30e5e2`) `SHS.SHA256`. The general-length hash is not covered.
- **BLAKE3.** Not formalised: we have not identified a machine-checked
  specification to prove it against (TODO). The portable implementation
  already extracts to Lean and type-checks.

## Guarantees and limits

**Limits enforced at construction.** A tree must have fewer than 65 535
levels and every arity must be between 1 and 255, because the separator
writes the level in 2 bytes and the child count in 1 byte. A placement that
breaks either limit is invalid: commit and open return
`TreeError::InvalidPlacement` and verification returns `false`. The message
length and vertex index are written in 8 bytes; a compile-time assertion
requires `usize` to be at most 64 bits wide, so they always fit. The BLAKE3
hashers write the vertex index in 7 bytes, so BLAKE3 trees refuse messages
longer than 2^56 symbols (`Tree::with_max_message_len`) in the same way.

**Verification and panics.** Verification is meant to reject any malformed
input without panicking. The tests in `tests/vectors.rs` check this: one
negative vector per verifier check, a flip of every bit of a cap, opened
value, salt and coset digest, and 2 000 random openings with random claimed
lengths and queries. A BLAKE3 case that used to panic (a claimed length
above 2^56 on a deep tree) is now rejected; `docs/PANIC_INVENTORY.md` lists
every remaining panic site and why each is unreachable. Some sites in `src/tree/open.rs` and
`src/macros/collection.rs` are deferred until the extraction work lands.

**Side channels.** The hash functions are not constant time. The tree hashes
public data, except for salts in hiding trees; salt handling has not been
reviewed for side channels.

**`unsafe` code.** `ark-mc` and `ark-hashers` forbid `unsafe`. `ark-hardware`
contains `unsafe` CPU intrinsics and is not covered by any proof. The portable
path is the reference: the frozen vectors in `tests/vectors/` must match with
and without the `hardware` feature, and they do.

**What is proved, and under which assumption.** z-tech/z-lean PR 41 proves
in Lean that the construction meets the vector commitment contract, with the
statements and hypotheses listed in its `ARK_MC.md`. Taken together, the
properties hold in the programmable random oracle model. Only equivocation
needs the oracle to be programmable; without it, the rest hold in the
ordinary random oracle model. Binding and completeness alone need only a
collision-resistant hash.

| Property | Needs | Why |
|---|---|---|
| Completeness | nothing | It holds for any hash function. |
| Position binding | collision resistance | Two accepted openings that disagree contain a hash collision. That is an ordinary reduction, with no random oracle. The q(q−1)/2^(κ+1) bound is the same fact computed in the random oracle model. |
| Extractability, multi-extractability | random oracle | The extractor rebuilds the message from the list of hash queries the adversary made. A collision-resistant hash gives it nothing to read, so this cannot follow from collision resistance. |
| Hiding (salted trees) | random oracle | Each leaf is the hash of its symbol with a secret salt. Its digest looks uniformly random only if the hash behaves like a random function, which is more than collision resistance gives. |
| Equivocation (salted trees) | programmable random oracle | The simulator must choose hash answers. Without that it is false (proved). |

**What is proved about the Rust code.** The portable SHA-256 compression function is proved equal to fips-180-4-lean (see above). The proof
that extracted Rust code equals the specification is in progress on branch
`extract-sha256-arity2`; its unproved steps are not counted on this branch,
where `proofs/SORRY_BUDGET` is 0 because no Lean proof of this crate is on
`main` yet.

**Running the tests.**

```bash
cargo test --workspace                                         # sha256 and blake3 (enabled for tests)
cargo test --workspace --features sha256,blake3,hardware       # with CPU kernels
cargo test --workspace --features sha256,blake3,parallel       # with rayon
cargo test --workspace --features sha256,blake3,hardware,parallel
cargo build -p ark-mc -p ark-hashers --target thumbv7em-none-eabihf   # no_std check
```

`tests/vectors.rs` holds the frozen vectors; never regenerate them to make a
test pass.
