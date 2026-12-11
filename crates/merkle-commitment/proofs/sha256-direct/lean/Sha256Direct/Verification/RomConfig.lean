import Sha256Direct.Verification.ZLeanMain
import Sha256Direct.Verification.BitDigest
import VectorCommitment.Instances.ArkMc.Rom.RomVerify
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc

/-! # The family-F tree as a z-lean random-oracle configuration

Glue, not a specification. `rcfg config d` is built only from z-lean's
constructor `ArkMc.RomConfig` (commit `9a3b678`, `Rom/Security.lean`), and
`shaBits` is the extracted SHA-256 (`sha256Bytes`) behind the bijections
`zconv` (bytes) and `bitdigest.β` (32 bytes ↔ 256 bits). The point of this
file is `level_hash`: z-lean's oracle level `romLevel`, run with `shaBits`,
hashes exactly what z-lean's `sha256Level` of `zcfg` hashes. -/

namespace ark_mc.rom
open zconv bitdigest level_spec

/-- z-lean's random-oracle configuration of the tree `zmain.zcfg config d`
describes: same ids, `d` levels of arity 2, cap width, no carries, and
digests encoded as their 32 bytes. -/
def rcfg (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) : ArkMc.RomConfig 256 where
  pid := digest config.protocol_id
  sid := digest config.session_id
  arities := List.replicate d 2
  capWidth := config.cap_width.val
  carry := fun _ => List.replicate d false
  enc := fun x => (β.symm x).toList
  width := 32
  enc_length := fun x => by simp
  enc_injective := fun x y h => β.symm.injective (Vector.toList_inj.mp h)

/-- The extracted SHA-256 as a z-lean oracle `List UInt8 → Digest 256`. -/
def shaBits (u : List UInt8) : ArkMc.Digest 256 := β (zconv.hash sha256Bytes u)

theorem enc_β (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) (x : ArkMc.Id) :
    (rcfg config d).enc (β x) = x.toList := by
  simp [rcfg]

/-- **The level hashes agree.** For every separator and every child list (of
any length), z-lean's oracle level hashes the relabelled children to the
relabelled `sha256Level` digest. -/
theorem level_hash (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat)
    (s : ArkMc.Sep) (cs : List ArkMc.Id) :
    (ArkMc.romLevel (rcfg config d).enc (rcfg config d).width shaBits 2).hash s (cs.map β) =
      β ((ArkMc.sha256Level (zconv.hash sha256Bytes) 2).hash s cs) := by
  simp only [ArkMc.romLevel, ArkMc.sha256Level, ArkMc.sha256Vertex, shaBits, List.map_map,
    List.length_map]
  congr 3
  congr 1
  apply congrArg
  apply List.map_congr_left
  intro x _
  exact enc_β config d x

/-- The levels of `(rcfg config d).at shaBits`. -/
theorem at_levels (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) :
    ((rcfg config d).at shaBits).levels =
      List.replicate d (ArkMc.romLevel (rcfg config d).enc (rcfg config d).width shaBits 2) := by
  simp [ArkMc.RomConfig.at, rcfg, List.map_replicate]

theorem zcfg_levels (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) :
    (zmain.zcfg config d).levels = List.replicate d (ArkMc.sha256Level (zconv.hash sha256Bytes) 2) := by
  simp [zmain.zcfg, zlean.config]

@[simp] theorem rcfg_maxArity (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) (hd : 1 ≤ d) :
    (rcfg config d).maxArity = 2 := by
  simp only [ArkMc.RomConfig.maxArity, rcfg]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  clear hd
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.foldr_cons, ih]; rfl

end ark_mc.rom
