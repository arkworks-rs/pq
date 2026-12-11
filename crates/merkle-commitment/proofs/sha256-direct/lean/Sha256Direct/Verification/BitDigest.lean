import Sha256Direct.Verification.FipsZ
import VectorCommitment.Instances.ArkMc.Rom.Security

/-! # 32-byte digests as z-lean's 256-bit oracle digests

Glue, not a specification. z-lean's random-oracle theorems
(`VectorCommitment/Instances/ArkMc/Rom/`, commit `9a3b678`) are stated for
digests `ArkMc.Digest 256 = List.Vector Bool 256`; z-lean's `ArkMc.Id` and the
extracted tree use 32 bytes. `bits` is the bijection between them.

**Bit order.** Bytes left to right, each byte most significant bit first:
the order of a FIPS 180-4 message (`fipsz.toBits`), so the bits of a digest
are the bits of fips-180-4-lean's 256-bit digest, most significant first
(`bits_digestToBytes`). -/

namespace ark_mc.bitdigest
open ark_mc.fipsz

/-- The bits of a byte string, in FIPS message order. -/
def byteBitsOf (x : List UInt8) : List Bool := toBits (x.map UInt8.toBitVec)

theorem byteBitsOf_length (x : List UInt8) : (byteBitsOf x).length = 8 * x.length := by
  simp [byteBitsOf, toBits_length]

/-- The bytes of a bit string (groups of eight, most significant first). -/
def bytesOfBits (b : List Bool) : List UInt8 := (ofBits b).map UInt8.ofBitVec

theorem bytesOfBits_byteBitsOf (x : List UInt8) : bytesOfBits (byteBitsOf x) = x := by
  simp [bytesOfBits, byteBitsOf, ofBits_toBits, Function.comp_def]

theorem byteBitsOf_bytesOfBits (b : List Bool) (h : b.length % 8 = 0) :
    byteBitsOf (bytesOfBits b) = b := by
  simp [bytesOfBits, byteBitsOf, Function.comp_def, toBits_ofBits b h]

theorem ofBits_length (b : List Bool) : (ofBits b).length = b.length / 8 := by
  match b with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    rw [ofBits, List.length_cons, ofBits_length rest]; simp; omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] => simp [ofBits]

/-- A 32-byte digest as 256 bits. -/
def bits (x : ArkMc.Id) : ArkMc.Digest 256 :=
  ⟨byteBitsOf x.toList, by simp [byteBitsOf_length]⟩

/-- 256 bits as a 32-byte digest. -/
def ofBitsId (b : ArkMc.Digest 256) : ArkMc.Id :=
  ⟨(bytesOfBits b.toList).toArray, by simp [bytesOfBits, ofBits_length]⟩

theorem ofBitsId_bits (x : ArkMc.Id) : ofBitsId (bits x) = x := by
  apply Vector.toList_inj.mp
  simp [ofBitsId, bits, Vector.toList, List.Vector.toList, bytesOfBits_byteBitsOf]

theorem bits_ofBitsId (b : ArkMc.Digest 256) : bits (ofBitsId b) = b := by
  apply List.Vector.eq
  simp only [bits, ofBitsId, List.Vector.toList_mk, Vector.toList, List.toList_toArray]
  exact byteBitsOf_bytesOfBits _ (by simp)

/-- **B1.** The bijection `ArkMc.Id ≃ ArkMc.Digest 256`. -/
def β : ArkMc.Id ≃ ArkMc.Digest 256 where
  toFun := bits
  invFun := ofBitsId
  left_inv := ofBitsId_bits
  right_inv := bits_ofBitsId

/-- `fipsz.bvBits` (a bit vector's bits, most significant first) is injective,
so `rom.shaBits_fips` determines fips-180-4-lean's digest. -/
theorem bvBits_injective {n : Nat} : Function.Injective (bvBits (n := n)) := fun x y h => by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have := congrArg (fun l => l.getD i false) h
  simpa [bvBits, hi] using this

/-- The bits of a 32-byte digest are fips-180-4-lean's digest bits. -/
theorem bits_digestToBytes (d : BitVec 256) :
    byteBitsOf ((digestToBytes d).map UInt8.ofBitVec) = bvBits d := by
  simp only [byteBitsOf, List.map_map, Function.comp_def, List.map_id']
  exact toBits_ofBits _ (by simp [bvBits_length])

end ark_mc.bitdigest
