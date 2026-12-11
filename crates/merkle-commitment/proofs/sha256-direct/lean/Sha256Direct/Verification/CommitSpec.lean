import Aeneas
import CoreModels
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc

/-! ## Internal: a pure model of the perfect binary SHA-256 tree

**Internal lemma, not the specification.** These definitions were written in
this repository; they are an intermediate step only. The commit is proved
equal to z-lean's `ArkMc.commit` in `ZLean.lean` (`zlean.commit_eq`), and the
final theorems in `ZLeanMain.lean` state the extracted code against z-lean
directly. The hash function is a parameter `H` from bytes to a 32-byte
digest. -/
namespace ark_mc.commit_spec

abbrev Digest := Array Std.U8 32#usize

/-- `width` bytes of `v`, least significant first. -/
def le : Nat → Nat → List Std.U8
  | 0, _ => []
  | w + 1, v => UScalar.ofNat (v % 256) (by scalar_tac) :: le w (v / 256)

/-- The 147 bytes hashed for vertex `index` of level `level` (cap = 0):
`pid ‖ sid ‖ n(8) ‖ level(2) ‖ index(8) ‖ 2 ‖ left ‖ right`. `ids` holds
`pid ‖ sid` (the first 64 bytes of `separator_prefix`). -/
def nodeInput (ids : List Std.U8) (n level index : Nat) (l r : Digest) : List Std.U8 :=
  ids ++ le 8 n ++ le 2 level ++ le 8 index ++ le 1 2 ++ l.val ++ r.val

/-- One level: pairs of arrivals hashed left to right. -/
def level (H : List Std.U8 → Digest) (ids : List Std.U8) (n lvl : Nat) (xs : List Digest) :
    List Digest :=
  (List.range (xs.length / 2)).map fun i =>
    H (nodeInput ids n lvl i (xs.getD (2 * i) default) (xs.getD (2 * i + 1) default))

theorem level_length (H ids n lvl xs) : (level H ids n lvl xs).length = xs.length / 2 := by
  simp [level]

/-- From level `lvl` up to the cap: `(layers, cap)`, layers bottom first,
appended to `acc`. -/
def up (H : List Std.U8 → Digest) (ids : List Std.U8) (n : Nat) :
    Nat → List Digest → List (List Digest) → List (List Digest) × List Digest
  | 0, xs, acc => (acc, xs)
  | l + 1, xs, acc => let ys := level H ids n l xs; up H ids n l ys (acc ++ [ys])

/-- The commitment (one digest) and the trapdoor layers, bottom first. -/
def commit (H : List Std.U8 → Digest) (ids : List Std.U8) (depth : Nat) (msg : List Digest) :
    List (List Digest) × List Digest :=
  up H ids msg.length depth msg []

end ark_mc.commit_spec
