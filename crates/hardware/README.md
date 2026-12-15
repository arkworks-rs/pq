# ark-hardware

> **This README is written for coding agents, not for people.** It is terse
> and exact on purpose. The text for humans is
> [HUMANS.md](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/HUMANS.md).

You probably want [`ark-mc`](../merkle-commitment/README.md) with its
`hardware` feature, which uses this crate for you.

CPU-specific fast paths for the portable code in the other `ark-*` crates.

## Why this crate exists

The other crates are portable, `#![forbid(unsafe_code)]`, and are what a build
gets by default. That portable code is the target of formal verification: it
is written to be extracted and proved against a specification.

Speed on a real machine needs CPU instructions (SHA-NI, the AArch64 SHA2
extension, AVX-512), which means `unsafe` intrinsics and code no extraction
tool models today. Rather than mix that into the portable crates, it all lives
here, behind a feature flag in the crates that use it (for example
`ark-mc`'s `hardware`).

So there are two tiers:

| | Default | With `hardware` |
|---|---|---|
| Code | portable, in the owning crate | this crate |
| `unsafe` | none | yes, confined here |
| Formal verification | the target | none attempted |
| Assurance that it is right | proofs, where they exist | tests against the portable code |

Nothing here is formally verified, and no attempt is made to. Each fast path
is tested to return exactly the bytes of its portable counterpart.

## Layout

One module per portable crate, mirroring its types:

```text
src/ark_hashers/sha256.rs   Sha256SharedPrefix   x86-64 SHA-NI (four streams interleaved), AArch64 SHA2
src/ark_hashers/blake3.rs   KeyedBlake3          the `blake3` crate's SIMD kernels, 16 inputs per call (feature `blake3`)
```

Both implement `ark_hashers::BatchCompression`, so a caller written against
the trait takes either tier.

`KeyedBlake3` has two more entries, for a caller that keeps its digests in
slots wider than the digest. `compress_many_into_slots` writes each digest
into its slot. `compress_rows_with_tail` hashes rows of whole blocks where
they lie and finishes each with a last block made of a per-row head and tag;
on x86-64 with AVX-512 the last blocks are compressed 16 at a time by an
intrinsics routine in this file (`x86::finish16`), otherwise one at a time by
the `blake3` crate. The test `rows_with_tail_equal_the_joined_input` compares
both with `compress_many` on the assembled inputs.

## No fallbacks

This crate has no portable code of its own. `Sha256SharedPrefix::new` returns
`None` on a CPU without SHA instructions, and the caller then uses
`ark-hashers`. (The `blake3` crate chooses among its own kernels, including a
portable one; that is third-party code and stays on this side of the line.)

Feature `std` enables run-time CPU detection. Without it, only instructions
enabled at compile time (for instance with `-C target-cpu=native`) are used.
