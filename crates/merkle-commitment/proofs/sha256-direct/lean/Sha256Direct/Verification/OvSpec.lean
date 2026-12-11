import Sha256Direct.Verification.CommitSpec
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc

/-! # Internal: a pure model of `open` and `verify` for the perfect binary tree

**Internal lemma, not the specification.** These definitions were written in
this repository; they are an intermediate step only. `ZOpenVerify.lean`
proves them equal to z-lean's `ArkMc.openProof`, `ArkMc.values` and
`ArkMc.verify` (`zlean.open_eq`, `zlean.verify_eq`), and the final theorems in
`ZLeanMain.lean` state the extracted code against z-lean directly.

Family F, as in `Commit.lean`: every level has arity 2 and no carries, and the
message has `2^d` digests, so every level's width is even. Indices are `Nat`,
layers are lists of digests. No Rust here.

The definitions follow the Rust walk over a sorted query
(`select_siblings`, `reconstruct_parents`): the indices are taken in order,
and the indices `2p` and `2p+1` of one parent `p`, when both are tracked, form
one group. A group of one tracked index needs its sibling from the proof. -/

namespace ark_mc.ov_spec
open commit_spec (Digest nodeInput)

/-- `is_valid_query`: non-empty, strictly increasing, every index below `w`. -/
def validQuery : List Nat → Nat → Bool
  | [], _ => false
  | [i], w => decide (i < w)
  | i :: j :: rest, w => decide (i < j) && validQuery (j :: rest) w

/-- The other child of the same parent. -/
def sib (i : Nat) : Nat := if i % 2 = 0 then i + 1 else i - 1

/-- `2p` and `2p+1` are both tracked, as consecutive entries. -/
def paired (i j : Nat) : Prop := i % 2 = 0 ∧ j = i + 1

instance (i j : Nat) : Decidable (paired i j) := by unfold paired; infer_instance

/-- The sibling indices an opening carries for one level, in the order
`select_siblings` pushes them. -/
def sibs : List Nat → List Nat
  | [] => []
  | [i] => [sib i]
  | i :: j :: rest => if paired i j then sibs rest else sib i :: sibs (j :: rest)

/-- The parent of each group, in order (the next level's tracked indices). -/
def parents : List Nat → List Nat
  | [] => []
  | [i] => [i / 2]
  | i :: j :: rest => if paired i j then i / 2 :: parents rest else i / 2 :: parents (j :: rest)

/-- The two children of a group of one tracked index `i` with value `x`, whose
sibling (from the proof) is `p`, left to right. -/
def single (i : Nat) (x p : Digest) : List Digest := if i % 2 = 0 then [x, p] else [p, x]

/-- The children of every group, left to right, two per parent: the windows
`reconstruct_parents` builds from the tracked values `xs` (one per index) and
the proof `ps` (one per entry of `sibs`). Total: missing entries read as
`default`; it is only used when the lengths match. -/
def windowsOf : List Nat → List Digest → List Digest → List Digest
  | [], _, _ => []
  | [i], xs, ps => single i (xs.headD default) (ps.headD default)
  | i :: j :: rest, xs, ps =>
    if paired i j then xs.headD default :: xs.tail.headD default :: windowsOf rest xs.tail.tail ps
    else single i (xs.headD default) (ps.headD default) ++ windowsOf (j :: rest) xs.tail ps.tail

/-- Hash parent `par[k]` of level `lvl` from children `ws[2k]`, `ws[2k+1]`. -/
def hashPairs (H : List Std.U8 → Digest) (ids : List Std.U8) (n lvl : Nat) (par : List Nat)
    (ws : List Digest) : List Digest :=
  (List.range par.length).map fun k =>
    H (nodeInput ids n lvl (par.getD k 0) (ws.getD (2 * k) default) (ws.getD (2 * k + 1) default))

/-- One level of verification (`reconstruct_parents` at arity 2, no carry): the
tracked indices `is` must be a valid query of width `w`, one value per index,
one proof digest per sibling. Returns the parents' digests and indices. -/
def verifyLevel (H : List Std.U8 → Digest) (ids : List Std.U8) (n lvl w : Nat) (is : List Nat)
    (xs ps : List Digest) : Option (List Digest × List Nat) :=
  if validQuery is w = true ∧ xs.length = is.length ∧ ps.length = (sibs is).length then
    some (hashPairs H ids n lvl (parents is) (windowsOf is xs ps), parents is)
  else none

/-- Levels `l-1, …, 0` (bottom up), consuming the coset bottom first. Returns
the computed digests, their indices and the final width. -/
def verifyUp (H : List Std.U8 → Digest) (ids : List Std.U8) (n : Nat) :
    Nat → Nat → List Nat → List Digest → List (List Digest) →
      Option (List Digest × List Nat × Nat)
  | 0, w, is, xs, _ => some (xs, is, w)
  | _ + 1, _, _, _, [] => none
  | l + 1, w, is, xs, c :: cs =>
    match verifyLevel H ids n l w is xs c with
    | none => none
    | some (ys, ps) => verifyUp H ids n l (w / 2) ps ys cs

/-- `verify_cap`: the cap has the final width, one computed digest per index,
at least one index, and the cap holds each computed digest at its index. -/
def capCheck (cap ys : List Digest) (is : List Nat) (w : Nat) : Bool :=
  cap.length == w && ys.length == is.length && !is.isEmpty &&
    (is.zip ys).all fun p => cap[p.1]? == some p.2

/-- `verify_direct` for a tree of `d` levels: the claimed length `n`, query
`q`, and an opening with `values`, `nsalts` salts and `coset`. -/
def verify (H : List Std.U8 → Digest) (ids : List Std.U8) (d : Nat) (cap : List Digest) (n : Nat)
    (q : List Nat) (values : List Digest) (nsalts : Nat) (coset : List (List Digest)) : Bool :=
  validQuery q n && nsalts == q.length && coset.length == d &&
    match verifyUp H ids n d n q values coset with
    | none => false
    | some (ys, is, w) => capCheck cap ys is w

/-- The coset of an opening: level by level (bottom first), the sibling
digests read from that level's input, then the tracked indices move to the
parents. `inputs` is the message followed by the trapdoor layers below the cap. -/
def openCoset : List (List Digest) → List Nat → List (List Digest)
  | [], _ => []
  | xs :: rest, is => (sibs is).map (fun i => xs.getD i default) :: openCoset rest (parents is)

/-- `open_direct`: the queried values and the coset, for trapdoor layers
`layers` (bottom first, as `commit` returns them) over `msg`. -/
def «open» (layers : List (List Digest)) (msg : List Digest) (q : List Nat) :
    List Digest × List (List Digest) :=
  (q.map fun i => msg.getD i default, openCoset ((msg :: layers).take layers.length) q)

end ark_mc.ov_spec
