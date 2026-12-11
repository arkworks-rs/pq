import Aeneas
import CoreModels
import Sha256Direct.Verification.CommitSpec
import VectorCommitment.Instances.ArkMc.Spec.Encoding
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc

/-! # Bytes and digests between this project and z-lean

The extraction represents a byte as Aeneas' `Std.U8` and a digest as
`Array Std.U8 32#usize`; z-lean (`ArkMc`) uses Lean's `UInt8` and
`Vector UInt8 32`. These are the conversions, each proved a bijection, so a
statement about one side is a statement about the other. -/

namespace ark_mc.zconv

def u8 (x : Std.U8) : UInt8 := UInt8.ofNat x.val
def ofU8 (x : UInt8) : Std.U8 := ⟨BitVec.ofNat 8 x.toNat⟩

theorem u8_toNat (x : Std.U8) : (u8 x).toNat = x.val := by
  have := x.hBounds; simp [u8]

theorem ofU8_val (x : UInt8) : (ofU8 x).val = x.toNat := by
  have := x.toNat_lt; simp [ofU8, UScalar.val]

theorem ofU8_u8 (x : Std.U8) : ofU8 (u8 x) = x := UScalar.eq_of_val_eq (by rw [ofU8_val, u8_toNat])
theorem u8_ofU8 (x : UInt8) : u8 (ofU8 x) = x := UInt8.toNat_inj.mp (by rw [u8_toNat, ofU8_val])

theorem u8_injective : Function.Injective u8 := fun a b h => by
  rw [← ofU8_u8 a, ← ofU8_u8 b, h]
theorem u8_bijective : Function.Bijective u8 :=
  ⟨u8_injective, fun y => ⟨ofU8 y, u8_ofU8 y⟩⟩

/-- Byte strings. -/
def bytes (xs : List Std.U8) : List UInt8 := xs.map u8
def ofBytes (xs : List UInt8) : List Std.U8 := xs.map ofU8

theorem ofBytes_bytes (xs : List Std.U8) : ofBytes (bytes xs) = xs := by
  simp [bytes, ofBytes, Function.comp_def, ofU8_u8]
theorem bytes_ofBytes (xs : List UInt8) : bytes (ofBytes xs) = xs := by
  simp [bytes, ofBytes, Function.comp_def, u8_ofU8]
theorem bytes_bijective : Function.Bijective bytes :=
  ⟨fun a b h => by rw [← ofBytes_bytes a, ← ofBytes_bytes b, h],
   fun y => ⟨ofBytes y, bytes_ofBytes y⟩⟩

@[simp] theorem bytes_append (a b : List Std.U8) : bytes (a ++ b) = bytes a ++ bytes b := by
  simp [bytes]
@[simp] theorem bytes_length (a : List Std.U8) : (bytes a).length = a.length := by simp [bytes]

-- 32-byte digests (`commit_spec.Digest`).
open commit_spec (Digest)

def digest (x : Digest) : ArkMc.Id := ⟨(bytes x.val).toArray, by simp⟩
def ofDigest (x : ArkMc.Id) : Digest := Array.from (ofBytes x.toList) (by simp [ofBytes])

@[simp] theorem digest_toList (x : Digest) : (digest x).toList = bytes x.val := by
  simp [digest, Vector.toList]

theorem ofDigest_digest (x : Digest) : ofDigest (digest x) = x := by
  apply Aeneas.Std.Array.ext; simp [ofDigest, ofBytes_bytes]
theorem digest_ofDigest (x : ArkMc.Id) : digest (ofDigest x) = x := by
  apply Vector.toList_inj.mp; simp [ofDigest, bytes_ofBytes]
theorem digest_bijective : Function.Bijective digest :=
  ⟨fun a b h => by rw [← ofDigest_digest a, ← ofDigest_digest b, h],
   fun y => ⟨ofDigest y, digest_ofDigest y⟩⟩
theorem digest_injective : Function.Injective digest := digest_bijective.1

/-- A byte hash of this project as a byte hash of z-lean. -/
def hash (H : List Std.U8 → Digest) (xs : List UInt8) : ArkMc.Id := digest (H (ofBytes xs))

theorem hash_bytes (H : List Std.U8 → Digest) (xs : List Std.U8) :
    hash H (bytes xs) = digest (H xs) := by
  simp [hash, ofBytes_bytes]

end ark_mc.zconv
