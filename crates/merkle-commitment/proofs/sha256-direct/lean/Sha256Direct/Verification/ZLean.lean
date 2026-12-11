import Sha256Direct.Verification.ZConv
import Sha256Direct.Verification.OvSpec
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc

/-! # The SHA-256 arity-2 tree against z-lean's ark-mc specification

The specification is `ArkMc` from z-lean
(<https://github.com/z-tech/z-lean>, commit
`9a3b678842b359ad00c875cb9472db87aa11a143`,
`VectorCommitment/Instances/ArkMc/Spec/Tree.lean` and `Spec/Encoding.lean`),
a Lake dependency of this project, used unmodified. `config` below is built
only from z-lean's `Config` and `sha256Level` and the byte conversions of
`ZConv.lean` (proved bijective there).

This file proves that this repository's pure definitions (`commit_spec.*`,
`ov_spec.*`, internal) equal z-lean's on family F, so that the theorems about
the extracted Rust can be stated against z-lean (`ZLeanMain.lean`). -/

namespace ark_mc.zlean
open zconv commit_spec

/-- z-lean's configuration for family F: `d` levels of `sha256Level H 2`
(arity 2, the SHA-256 vertex layout), cap width `cw`, and the placement that
closes every level (`carry = false` everywhere; on `2^d` symbols there is no
leftover, and the top level must close for `Config.valid`). -/
def config (H : List Std.U8 → Digest) (pid sid : Digest) (d cw : Nat) : ArkMc.Config ArkMc.Id where
  pid := digest pid
  sid := digest sid
  levels := List.replicate d (ArkMc.sha256Level (zconv.hash H) 2)
  capWidth := cw
  carry := fun _ => List.replicate d false

/-! ## A1: the bytes of a vertex -/

theorem le_eq (w v : Nat) : ArkMc.le w v = bytes (commit_spec.le w v) := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih =>
    simp only [ArkMc.le, commit_spec.le, bytes, List.map_cons] at ih ⊢
    rw [ih]; congr 1
    apply UInt8.toNat_inj.mp
    rw [u8_toNat]; simp

/-- **A1.** The bytes z-lean hashes for vertex `index` of level `level` with two
children are the bytes the Rust hashes (`nodeInput`, which the commit proof
shows equal to the extracted `Separator::for_node` layout): the 83-byte
separator `pid ‖ sid ‖ n(8) ‖ level(2) ‖ index(8) ‖ count(1)`, little-endian,
zero-based, then the two 32-byte children; 147 bytes in all. -/
theorem vertex_bytes (H : List Std.U8 → Digest) (pid sid : Digest) (d cw n level index : Nat)
    (l r : Digest) :
    ArkMc.sha256Vertex 32 2 ((config H pid sid d cw).sep n level index 2) [digest l, digest r] =
      bytes (nodeInput (pid.val ++ sid.val) n level index l r) := by
  simp [ArkMc.sha256Vertex, ArkMc.Sep.bytes, ArkMc.Config.sep, config, nodeInput, le_eq, bytes]

/-- The vertex hash of a z-lean level of `config` is `H` of the Rust's bytes. -/
theorem level_hash (H : List Std.U8 → Digest) (pid sid : Digest) (d cw n level index : Nat)
    (l r : Digest) :
    (ArkMc.sha256Level (zconv.hash H) 2).hash ((config H pid sid d cw).sep n level index 2)
        [digest l, digest r] = digest (H (nodeInput (pid.val ++ sid.val) n level index l r)) := by
  simp only [ArkMc.sha256Level]
  rw [vertex_bytes, hash_bytes]

/-- A concrete vertex, checked by evaluation: level 1, index 3, of a message of
4 symbols, with `pid = sid = 0`; the 147 bytes agree. -/
example : ArkMc.sha256Vertex 32 2
      ((config (fun _ => default) default default 2 1).sep 4 1 3 2) [digest default, digest default] =
    bytes (nodeInput ((default : Digest).val ++ (default : Digest).val) 4 1 3 default default) :=
  vertex_bytes _ _ _ _ _ _ _ _ _ _

end ark_mc.zlean
