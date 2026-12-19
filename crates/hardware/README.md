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
extension, AVX-512, carry-less multiplication), which means `unsafe` intrinsics and code no extraction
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
src/ark_transforms/gf2_128.rs   Gf2_128          butterflies of the additive transform over GF(2^128), AVX-512 with VPCLMULQDQ (feature `gf2-128`)
src/ark_transforms/gf2_128_zero_check.rs   Kernels   zero-check kernels over GF(2^128), AVX-512 with GFNI, VBMI and VPCLMULQDQ, and a portable copy (feature `gf2-128`)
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

## `ark_transforms::gf2_128`

The butterflies of `ark_transforms::Subspace` for one concrete field:
GF(2)[x] modulo x^128 + x^7 + x^2 + x + 1, an element being a `u128` whose
bit `i` is the coefficient of x^i. `ark-transforms` ships no field, so this
module fixes the representation itself, and a caller whose element type has
this layout passes its buffers as `[u128]`.

`Gf2_128::detect()` returns the kernels if the CPU has AVX-512F and
VPCLMULQDQ. Its methods:

| Method | Does |
|---|---|
| `butterfly(top, bottom, t)` | one butterfly on two rows: `top += t * bottom`, then `bottom += top` |
| `four_layers(block, lanes, multipliers, groups)` | four consecutive layers on a block of `16 * sixteenth` rows of `lanes` elements |
| `four_layers_raw` | the same through a pointer (`unsafe`), so that threads can take disjoint row groups of one block |
| `add_scaled(dst, addend, scale)` | `dst[i] += scale * addend[i]` |
| `fold16(src, dst, weights)` | `dst[k] = sum of weights[b] * src[16 k + b]` |

The multipliers are the ones `Subspace::twiddle` returns: `Multiplier::new(t)`
for one, `FourLayers::new(&[t; 15])` for the block's own, its halves', its
quarters' and its eighths', in that order. This crate does not walk the
layers; the caller does (see the test `layers_from_the_kernels_equal_ark_transforms`,
which rebuilds `Subspace::forward_rows` from these calls and compares).

`Element` is the same field as a type: a transparent wrapper of the `u128`
with portable `add`, `mul` and `inverse`. `Element::as_words` and
`Element::as_words_mut` view a slice of elements as the `[u128]` the kernels
take.

`ark-transforms` with its feature `hardware` walks the layers for you:
`ark_transforms::gf2_128::Gf2_128Subspace` is a `Domain` over `Element` that
runs `forward_rows` and `inverse_rows` on these kernels. Call the kernels
directly only when you need your own layer order, threading or element type.

Rows should start on 64-byte boundaries: the kernels are correct either way,
but a row that straddles cache lines costs about half the speed.

## `ark_transforms::gf2_128_zero_check`

Kernels of a zero-check prover (`ark-sc`'s `ZeroCheck`) over the same field
and representation as `gf2_128`. Each exists twice and returns the same bits:
in `portable` (plain Rust, every target) and as a method of `Kernels`
(`Kernels::detect()`: x86-64 with AVX-512F, AVX-512BW, AVX-512VBMI, GFNI and
VPCLMULQDQ). The free functions of the module call `Kernels` where the CPU
has it and `portable` otherwise. A kernel works on the slices it is given;
threads are the caller's (split the index range, merge in any order: field
sums are exact).

| Function | Does |
|---|---|
| `fold_low_bits(words: &[u64], k, weights, out)` | `out[j] = sum over c < 2^k of weights[c] * bit c of window j`; a window is `2^(k-6)` words, `k` in 6..=10; `out` overwritten |
| `fold_high_bits(rows: &[u64], cols_log, weights, out)` | `out[col] += sum over rows of weights[row] * bit(row, col)`; a row is `2^(cols_log-6)` words, `cols_log >= 7` |
| `fold_high_bits_planes(rows, cols_log, weights, planes)` | the same with the sums in the plane layout below, so that the sums of several calls (one per thread, say) are added in that layout and converted once |
| `to_planes(x)`, `from_planes(x)` | each 64-element tile to sixteen byte planes (byte `o` of element `c` to byte `64 o + c` of the tile) and back; `x.len()` a multiple of 64 |
| `eq_round_pass(a, b, e, r: Option<u128>) -> (G1, Ginf)` | with `r`, first `a[k] = a[2k] + r (a[2k+1] + a[2k])` in place (same for `b`); then `G1 = sum e[k] a[2k+1] b[2k+1]`, `Ginf = sum e[k] (a[2k]+a[2k+1]) (b[2k]+b[2k+1])` |
| `eq_round_into(a, b, e, r, out_a, out_b) -> (G1, Ginf)` | the same with `r`, out of place: `a`, `b` (`4 e.len()` each) are bound into `out_a`, `out_b` (`2 e.len()` each) and left unchanged, so a pass split into chunks needs no compaction |
| `fold_values(src, k, weights, out)` | `out[j] = sum over c < 2^k of weights[c] * src[j 2^k + c]`, `k` in 2..=6; entries past the end of `src` are zero |
| `window_products(w, u, v, e, acc)` | `w` in 1..=3: per suffix `s`, extend `u[s 2^w ..]`, `v[s 2^w ..]` to {0, 1, inf}^w (index `sum d_i 3^i`, digit 2 = inf = value at 1 plus value at 0), `acc[z] += sum e[s] U_s(z) V_s(z)` |
| `store_values(src, dst)` | `dst = src` (equal lengths); the CPU kernel writes the whole 64-byte lines of `dst` with non-temporal stores, then a store fence |
| `weighted_word_products(a, b, weights, e, acc)` | per suffix `s` (eight words of each stream), bind each word's 64 bits with `weights` and add `e[s]` times the 27 window products to `acc` |
| `word_window3(a, b, weights, e_slot, e_a, e_b, e_hi, acc)` | the same over whole blocks, the suffix weight given in factors: suffix `s` of block `h` has weight `e_hi[h] e_slot[s mod 8] e_a[(s/8) mod n_a] e_b[s/(8 n_a)]` |
| `word_window3_store(a, b, weights, prefix, e_slot, e_a, e_b, e_hi, acc, out_a, out_b)` | the pass that binds nine bits per entry (bit `j` of word `8x + p` weighted `weights[j] prefix[p]`), writes the entries to `out_a`, `out_b`, and adds the window products of suffixes of eight entries, weighted as in `word_window3` |

Bit `i` of a `u64` word table is bit `i % 64` of word `i / 64`.
Each function panics on inconsistent lengths, as its doc comment says.

The CPU kernels: the two bit folds apply each 8 x 8 bit block of the linear
map with `vgf2p8affineqb`, bytes transposed so that one instruction serves
eight windows or 64 columns (`fold_low_bits` builds the matrices with byte
permutations and one `vgf2p8affineqb` per eight weights, and transposes
windows of eight words with three rounds of two-vector byte permutations;
`fold_high_bits` sums 64-column tiles as sixteen byte planes, eight groups
of eight rows at a time, one line of each row per pass, the transposes of
the next pass made between the tiles of this one into a second 4 KiB table,
and the next 64 rows prefetched into L2 in memory order); the round and window kernels
multiply with VPCLMULQDQ, four elements per vector, and reduce the sums once
per call (`w = 3` forms the 27 grid values in registers and multiplies by the
suffix weights with their products by x^64 precomputed). Tests in the file compare `portable` with
references written from the formulas, and `Kernels` with both, including
lengths that leave partial vectors; on a CPU with the instructions,
`ARK_REQUIRE_GF2_128_ZC_KERNEL` (set when the tests are compiled) makes them fail instead of skip if `Kernels` is
missing.

## No fallbacks

Apart from `gf2_128_zero_check::portable` (above), this crate has no
portable code of its own. `Sha256SharedPrefix::new` returns
`None` on a CPU without SHA instructions, and the caller then uses
`ark-hashers`; `Gf2_128::detect` likewise, and the caller uses `ark-transforms`. (The `blake3` crate chooses among its own kernels, including a
portable one; that is third-party code and stays on this side of the line.)

Feature `std` enables run-time CPU detection. Without it, only instructions
enabled at compile time (for instance with `-C target-cpu=native`) are used.

`weighted_word_products` folds 64 packed bits per element and accumulates a three-variable product window. The AVX-512 path transposes four suffixes of word pairs before folding, so each resulting lane is ready for the product. The portable path handles residual suffixes.

`word_window3` takes eight suffixes at a time. Their words are transposed
to bytes once and stored; each byte column is broadcast back from memory
(`vpbroadcastq` from a memory operand, so on the load ports and not the
shuffle port) into the affine maps, two per word. The weights `e_a` are
folded into the maps that bind `a` and `e_b` into those of `b`, so no value
is multiplied by its own weight; the products are taken on the low and high
halves of eight elements at once (Karatsuba, three carry-less
multiplications per pair of halves), two tiles per accumulator update, and
`e_slot` and `e_hi` multiply each block's eight lane sums once.

`word_window3_store` folds the same way, with one map set per word of an
entry and the 64 terms of an element summed in registers. The tiles of `a`
and `b` at the same place are folded together: they share the maps, so each
map is loaded into a register once and meets the bytes of both (one assembly
block per word: the broadcasts, both halves' affine maps and their sums, so
no broadcast is kept across the halves). It then writes the
eight suffixes' entries in order (half interleave and a 4 x 4 transpose of
128-bit lanes, non-temporal where the output is 64-byte aligned). The stored
values carry no weight: A's corners are multiplied by the tile's weight
`e_a e_b` before the products; that weight is a vector product, not a
scalar one, since the portable multiplication is a table loop of several
hundred instructions. A tile is a 4 KiB page of each stream; the
next tile but one is prefetched, a line of each table before each word of
the fold, since the hardware prefetcher stops at pages and requests issued
together fill the line buffers. `word_window3` prefetches the same way: each
fold requests the tile two on, a line before each corner.

`fold_values` reads its source in order and prefetches 512 elements (8 KiB)
ahead of the reads.
