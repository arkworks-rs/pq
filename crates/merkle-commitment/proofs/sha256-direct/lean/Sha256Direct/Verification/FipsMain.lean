import Sha256Direct.Verification.Fips180
import Sha256Direct.Verification.FipsZ
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc

/-! # The extracted SHA-256 against fips-180-4-lean

The final SHA-256 theorems of this project. On the specification side they
mention only fips-180-4-lean (package `«fips-pub-180-4»`, commit
`f30e5e23f296e4fe41fa63a0d75cf0c447ec1b36`, unmodified): `SHS.SHA256.compress`
and `SHS.SHA256.sha256`. The glue:

* `fips180.bytes`, `fips180.words`: the extracted `[u8; N]`/`[u32; N]` as
  lists of bit vectors (`x ↦ x.bv`, elementwise);
* `fips180.blockWords`: a 64-byte block as 16 big-endian words, 4 bytes each
  (`fips180.word b0 b1 b2 b3 = b0 ++ b1 ++ b2 ++ b3`; example below);
* `fipsz.toVec`, `fipsz.toBits`, `fipsz.digestToBytes`: list ↔ `Vector`,
  bytes → bits (most significant first, as fips-180-4-lean's
  `Message.fromString`), and 256-bit digest → 32 bytes, each with a proved
  inverse in `FipsZ.lean`.

The proofs go through `fips180.*` (internal definitions of this repository,
`FipsSpec.lean`), which `FipsZ.lean` proves equal to fips-180-4-lean. -/

namespace ark_mc.fipsmain
open ark_mc.fips180 ark_mc.fipsz ark_mc.sha_chain ark_mc.level_spec

/-- **B1.** The extracted compression function (`compress_block` behind
`compressFn`) is fips-180-4-lean's `SHS.SHA256.compress`, with the state read
as 8 words and the block as 16 big-endian words. -/
theorem compressFn_fips (s : Array Std.U32 8#usize) (b : Array Std.U8 64#usize) :
    toVec 8 (words (compressFn s b)) =
      SHS.SHA256.compress (toVec 8 (words s)) (toVec 16 (blockWords (bytes b))) := by
  have hs : (words s).length = 8 := by simp [words]
  have hb : (blockWords (bytes b)).length = 16 := by simp [blockWords]
  have hr : (words (compressFn s b)).length = 8 := by simp [words]
  rw [← toVec_toList (SHS.SHA256.compress _ _), ← compress_eq _ _ hs hb, ← compressFn_eq]

/-- **B2.** On every 147-byte input (the length of every node input of the
tree: `zlean.vertex_bytes` and `commit_spec.nodeInput`), the extracted
one-shot SHA-256 `sha256Bytes` is fips-180-4-lean's `SHS.SHA256.sha256` of
the input's bits. -/
theorem sha256Bytes_fips (x : List Std.U8) (hx : x.length = 147) :
    bytes (sha256Bytes x) =
      digestToBytes (SHS.SHA256.sha256 (toBits (x.map (·.bv)))
        (by rw [toBits_length]; simp [hx])) := by
  rw [sha256Bytes_147_fips x hx, hash_eq _ (by simp [hx])]

/-- **B2**, as a 256-bit digest. -/
theorem sha256Bytes_fips' (x : List Std.U8) (hx : x.length = 147) :
    bytesToDigest (bytes (sha256Bytes x)) =
      SHS.SHA256.sha256 (toBits (x.map (·.bv))) (by rw [toBits_length]; simp [hx]) := by
  rw [sha256Bytes_147_fips x hx, hash_eq' _ (by simp [hx])]

/-- The glue `word` is big-endian concatenation. -/
example : word 0x61#8 0x62#8 0x63#8 0x80#8 = 0x61626380#32 := by decide

end ark_mc.fipsmain
