# Proposal: hashing that takes parts

Status: proposal only (work package F of `HARDENING_PLAN.md`). Nothing here is
implemented. It is blocked on the choice between the two extraction scenarios
(`sha256-arity2` and `sha256-direct`).

## Problem

A vertex's bytes are assembled into a staging buffer before they are hashed:
`Separator::for_node` writes the header, `write_children` (or the closures in
`hash_all`) copies the payload, and `hash_staged` hands 16 buffers at a time
to `BatchCompression::compress_many`. The open Lean obligation
`hash_level_hashes_node_bytes` exists only to prove that this assembly
produces `pid ‖ sid ‖ n ‖ level ‖ index ‖ count ‖ children`.

leansphincs-rs avoids the obligation by hashing a list of parts,
`keccak256(&[p, adrs, x])`: the encoding is the argument list.

## Proposed interface

Add to `ark-hashers`, next to `BatchCompression`:

```rust
pub trait PartsCompression<const INPUT_BYTES: usize, const OUTPUT_BYTES: usize>:
    BatchCompression<INPUT_BYTES, OUTPUT_BYTES>
{
    /// `compress(concat(parts))`; the parts' lengths must sum to INPUT_BYTES.
    fn compress_parts(&self, parts: &[&[u8]]) -> [u8; OUTPUT_BYTES];
}
```

with a default body that absorbs the parts block by block, so the
concatenation is never built. The SHA-256 types would implement it by filling
each 64-byte block from the parts in order; batched kernels would keep using
`compress_many` on staged buffers.

The specification statement then becomes: the extracted level hasher calls
`compress_parts(&[layer_bytes, index_le, count, child_0, ..])`, and
`compress_parts(parts) = SHA-256(concat parts)`, which is a lemma about the
hash, proved once, not about the tree.

## Call sites that would change

| Site | Change |
|---|---|
| `src/hashers/staging.rs` `hash_staged` | unchanged for batched kernels; a new `hash_parts` path for the extracted, scalar route |
| `src/hashers/sha256_byte_layout.rs` `hash_all`, `Sha256Node::hash_layer`, `Sha256Leaf`, `Sha256SaltedLeaf` | the extracted route calls `compress_parts`; the closures that fill a slot stay for the batched route |
| `src/hashers/blake3_byte_layout.rs` `hash_all` and the two closures | same split (BLAKE3 is not extracted today, so optional) |
| `crates/hashers/src/sha256/mod.rs` | implement `PartsCompression` for `Sha256`, `Sha256SharedPrefix` |
| `crates/hashers/src/blake3/mod.rs` | implement for `KeyedBlake3` (optional) |
| `crates/hardware/src/ark_hashers/{sha256,blake3}.rs` | nothing: hardware keeps `compress_many` |
| `benches/commit.rs` | nothing |

The production path stays the staged, batched one; the parts path is what the
extraction proves. A test (as in `src/hashers/sha256_reference.rs`) pins the
two to the same digests.

## What the extraction would need

Not checked against hax or Aeneas; to be confirmed before implementing:

- slices of slices (`&[&[u8]]`) as an argument, and indexing into them;
- a loop that walks parts and a position inside the current part, without
  `zip`, `chunks`, or iterator adapters (the constraints already listed in
  the comments of `staging.rs` and `sha256_byte_layout.rs`);
- no closures over the parts, since the extraction does not translate loops
  inside closures.

If nested slices are not supported, a fixed-arity variant
(`compress_parts3(a, b, c)` and so on, one per vertex shape) avoids them at
the cost of more functions.
