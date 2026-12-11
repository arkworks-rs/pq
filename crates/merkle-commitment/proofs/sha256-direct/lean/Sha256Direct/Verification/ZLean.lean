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

/-! ## A2: commit -/

abbrev L (H : List Std.U8 → Digest) : ArkMc.Level ArkMc.Id := ArkMc.sha256Level (zconv.hash H) 2

theorem chunks_two (a b : ArkMc.Id) (rest : List ArkMc.Id) :
    ArkMc.chunks 2 (a :: b :: rest) = [a, b] :: ArkMc.chunks 2 rest := by
  rw [ArkMc.chunks]; simp

theorem chunks_nil : ArkMc.chunks 2 ([] : List ArkMc.Id) = [] := by
  rw [ArkMc.chunks]; simp

/-- One z-lean level on an even list of digests, from block `k`. -/
theorem hashBlocks_eq (H : List Std.U8 → Digest) (pid sid : Digest) (d cw n j : Nat) :
    ∀ (xs : List Digest) (k : Nat), xs.length % 2 = 0 →
      ArkMc.hashBlocks (L H) ((config H pid sid d cw).sep n j) k (ArkMc.chunks 2 (xs.map digest)) =
        ((List.range (xs.length / 2)).map fun i =>
          H (nodeInput (pid.val ++ sid.val) n j (k + i) (xs.getD (2 * i) default)
            (xs.getD (2 * i + 1) default))).map digest
  | [], k, _ => by simp [chunks_nil, ArkMc.hashBlocks]
  | [_], _, h => by simp at h
  | a :: b :: rest, k, h => by
    have h' : rest.length % 2 = 0 := by simp at h; omega
    have hl : (a :: b :: rest).length / 2 = rest.length / 2 + 1 := by simp; omega
    simp only [List.map_cons, chunks_two, ArkMc.hashBlocks]
    rw [hashBlocks_eq H pid sid d cw n j rest (k + 1) h', hl, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    have hh := level_hash H pid sid d cw n j k a b
    simp only [List.length_cons, List.cons.injEq]
    refine ⟨by simpa using hh, ?_⟩
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    congr 3
    · omega

/-- `stepCommit` of a closing z-lean level is the pure `level`. -/
theorem stepCommit_eq (H : List Std.U8 → Digest) (pid sid : Digest) (d cw n j : Nat)
    (xs : List Digest) (h : xs.length % 2 = 0) :
    ArkMc.stepCommit (L H) ((config H pid sid d cw).sep n j) false (xs.map digest) =
      (level H (pid.val ++ sid.val) n j xs).map digest := by
  simp only [ArkMc.stepCommit, ArkMc.split, Bool.false_eq_true, ite_false, List.append_nil]
  rw [show (L H).arity = 2 from rfl, hashBlocks_eq H pid sid d cw n j xs 0 h]
  simp [level]

/-- The plan of `config`: levels `d-1, …, 0` (bottom first), each closing. -/
theorem plan_eq (H : List Std.U8 → Digest) (pid sid : Digest) (d cw : Nat) :
    (config H pid sid d cw).plan (List.replicate d false) =
      (List.range d).reverse.map fun j => (j, L H, false) := by
  simp only [ArkMc.Config.plan, ArkMc.Config.depth, config, List.length_replicate]
  rw [List.zip_replicate' (n := d), List.map_reverse]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem up_acc (H : List Std.U8 → Digest) (ids : List Std.U8) (n : Nat) :
    ∀ (l : Nat) (xs : List Digest) (acc : List (List Digest)),
      up H ids n l xs acc = (acc ++ (up H ids n l xs []).1, (up H ids n l xs []).2)
  | 0, xs, acc => by simp [up]
  | l + 1, xs, acc => by
    simp only [up]
    rw [up_acc H ids n l _ (acc ++ _), up_acc H ids n l _ ([] ++ _)]
    simp

theorem up_succ (H : List Std.U8 → Digest) (ids : List Std.U8) (n l : Nat) (xs : List Digest) :
    up H ids n (l + 1) xs [] =
      (level H ids n l xs :: (up H ids n l (level H ids n l xs) []).1,
        (up H ids n l (level H ids n l xs) []).2) := by
  simp only [up]; rw [up_acc]; simp

/-- z-lean's `commitUp` along the plan of `l` levels, on `2^l` digests: the
digests, then this repository's layers; and the last of them is the cap. -/
theorem commitUp_eq (H : List Std.U8 → Digest) (pid sid : Digest) (d cw n : Nat) :
    ∀ (l : Nat) (xs : List Digest), xs.length = 2 ^ l →
      ArkMc.commitUp (config H pid sid d cw) n ((List.range l).reverse.map fun j => (j, L H, false))
          (xs.map digest) =
        (xs :: (up H (pid.val ++ sid.val) n l xs []).1).map (·.map digest) ∧
      (xs :: (up H (pid.val ++ sid.val) n l xs []).1).getLast? =
        some (up H (pid.val ++ sid.val) n l xs []).2
  | 0, xs, _ => by simp [ArkMc.commitUp, up]
  | l + 1, xs, h => by
    have hev : xs.length % 2 = 0 := by rw [h, Nat.pow_succ]; simp
    have hlv : (level H (pid.val ++ sid.val) n l xs).length = 2 ^ l := by
      rw [level_length, h, Nat.pow_succ]; simp
    obtain ⟨ih1, ih2⟩ := commitUp_eq H pid sid d cw n l _ hlv
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, ArkMc.commitUp, stepCommit_eq H pid sid d cw n l xs hev, ih1, up_succ]
    refine ⟨by simp, ?_⟩
    rw [List.getLast?_cons_cons, ih2]

/-- **A2, pure part.** z-lean's `commit` of `config` on a message of `2^d`
digests: the cap is this repository's `commit` cap, and z-lean's trapdoor (every
layer, message first) is the message followed by this repository's layers. -/
theorem commit_eq (H : List Std.U8 → Digest) (pid sid : Digest) (d cw : Nat)
    (msg : List Digest) (hmsg : msg.length = 2 ^ d) :
    ArkMc.commit (config H pid sid d cw) (msg.map digest) =
      ((commit H (pid.val ++ sid.val) d msg).2.map digest,
        (msg :: (commit H (pid.val ++ sid.val) d msg).1).map (·.map digest)) := by
  have hc : (config H pid sid d cw).carry msg.length = List.replicate d false := rfl
  obtain ⟨h1, h2⟩ := commitUp_eq H pid sid d cw msg.length d msg hmsg
  simp only [ArkMc.commit, List.length_map, hc, plan_eq, h1, commit]
  rw [List.getLast?_map, h2]
  simp

end ark_mc.zlean
