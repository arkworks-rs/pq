# ark-mc

*Updated by Andrew Z, Dec 15 2026*

Commitment schemes enable a succinct, verifiable point of reference for interaction between parties that may not trust each other.

Including in times of uncertainty, Merkle commitments, in particular, will remain an essential PAI-PQC-secure commitment scheme available to the postmodern cryptographer.

**That being said, the simplicity of Merkle commitments is precisely what makes them easy to get wrong.**

Though the Merkle tree is undergraduate level, real-world deployments require decisions about hash functions, arity, salting strategies, encoding conventions, capping, and more. Engineers need to pull these levers for performance. The danger is that what looks like a performance optimization may actually change the security guarantees of the scheme.

With that in mind, we have compiled a comprehensive list of essential features into a single construction. These features include layer-specific hash functions, arities and alphabets, configurable commitment caps, and domain separation. Additionally, we package a second construction capturing all of these features plus hiding.

The immediate benefit of this approach to protocol developers is that they can explore the described optimization space without the need to implement a greenfield Merkle commitment scheme for each experiment. Basic [testing](https://github.com/z-tech/notmerklecommitments) shows that agents should not be trusted to write Merkle commitments on their own. In addition, even frontier models have been shown to inconsistently identify vulnerabilities in Merkle commitments that contain known security issues.

Our expression not only captures these design choices within a unified framework, but also provides the foundation needed methodoligize the security analysis of resulting instantiations.

You can read more about this construction in [scheme PDF](docs/tex/construction.pdf). Additionally, usage [examples](#basic-usage) and [benchmarks](#benchmarks) are included below.

## Formalization

We provide groundwork for establishing formal guarantees. Careful attention has been made to ensure the crate's code is extractible to Lean using the [hax](https://github.com/cryspen/hax) ecosystem.

As a proof of concept, we relate a concrete instantiation of the portable implementation to a vector commitment [specification](https://github.com/z-tech/z-lean/tree/main/VectorCommitment) describing five security properties.

The example instantiation is:

- SHA-256 at every level, arity 2
- A single root (cap width 1)
- Exactly 2^depth symbols of 32 bytes
- Non-hiding (no salts)
- Portable code branch

The contract describes three algorithms: commit, open and verify.

**We stop short of declaring this crate formally verified.**

The scope of these guarantees warrants careful attention. In particular, the proofs concern Lean code *resulting from extraction*. This approach can help identify discrepancies between the implementation and its formal specification. We do not, however, establish that the extracted Lean code is semantically equivalent to either the original Rust implementation or the resulting machine code.

Therefore, the specification and accompanying proofs are provided as a jumping-off point for discussion about guarantees we would like to establish.

I am monitoring developments in the toolkits and techniques available to establish strong guarantees. I am personally interested in formally verifying machine code directly, where possible. I will update this section as relevant developments arise.

| Property | Meaning |
|---|---|
| Completeness | An honest opening of a committed message is accepted. |
| Position binding | Two accepted openings of one commitment cannot disagree at an index. |
| Extractability | From a commitment one can recover the message any accepted opening is consistent with. |
| Hiding | With salted leaves, a commitment and its openings reveal nothing about unopened positions. |
| Equivocation | A simulator that controls the random oracle can produce a commitment first and later open it to symbols of its choice; this is what zero-knowledge proofs built on the commitment use.

### Regarding Hashes

- **SHA-256.** Lean proves that the extracted scalar compression function agrees with the FIPS 180-4 specification for every chaining state and input block. [Proof](https://github.com/arkworks-rs/pq/blob/82880ee/crates/merkle-commitment/proofs/sha256-direct/lean/Sha256Direct/Verification/FipsMain.lean#L28-L38)

- **BLAKE3.** The portable compression and single-chunk functions extract to Lean and type-check. I have not identified a specification target for BLAKE3 as of writing. [Lean project](https://github.com/arkworks-rs/pq/tree/82880ee/crates/hashers/proofs/blake3-single-chunk/lean)

## Agentic Coding

My ultimate goal is to support human cryptographers, but I expect to do so primarily through the use of agentic coding tools. The most important audience for this library, therefore, is coding agents.

With that mind, I performed research by asking Fable, "Is this library good? Would an agent choose it even when unprompted by their meatball?"

```
FROM FABLE:
How I decide whether to depend on a library. Roughly four checks, in this order:

1) Can I tell in a few minutes that it fits? I read the README and the type signatures. If I can't see how my data goes in, I write my own.

2) Is the first attempt cheap? If a working call takes ten lines, I try it. If it takes an adapter, I usually stop.

3) Does it cost me something I'll be blamed for? Speed, proof size, a dependency conflict. One measured regression and I revert.

4) Can I trust it more than my own code? Tests, frozen vectors, proofs, a stated security argument.
```

This is why README.md is for agents, and this document is for humans.

## Basic Usage

The crate is hash agnostic. You can bring your own hash (BYOH). You can also enable `sha256` or `blake3`.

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

## Contributing
