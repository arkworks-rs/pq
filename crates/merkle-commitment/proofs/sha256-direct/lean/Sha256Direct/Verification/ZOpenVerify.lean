import Sha256Direct.Verification.ZLean
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc

/-! # Open and verify against z-lean's ark-mc specification

z-lean's `ArkMc.openProof` / `ArkMc.values` and `ArkMc.verify` (the
specification, used unmodified) equal this repository's internal
`ov_spec.open` and `ov_spec.verify` on family F (`config H pid sid d cw`:
`d ≥ 1` levels of arity 2, `2^d` symbols). Pure list combinatorics: no
extracted Rust.

z-lean works on whole levels (flagged items for open, `Option` items for
verify, in blocks of two); `ov_spec` walks the sorted list of touched indices.
The bridge is the dense form of a sorted index list: the flags
`(is.contains i, x_i)` and the option list `opt is xs` (`initial`). -/

namespace ark_mc.zlean
open zconv commit_spec ov_spec

/-! ## Queries, siblings and parents -/

theorem validQuery_iff : ∀ (is : List Nat) (W : Nat),
    validQuery is W = true ↔ is ≠ [] ∧ is.Pairwise (· < ·) ∧ ∀ i ∈ is, i < W
  | [], W => by simp [validQuery]
  | [i], W => by simp [validQuery]
  | i :: j :: rest, W => by
    rw [validQuery, Bool.and_eq_true, decide_eq_true_eq, validQuery_iff (j :: rest) W]
    constructor
    · rintro ⟨hij, -, hp, hr⟩
      refine ⟨by simp, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, hp⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hij
        · exact lt_trans hij (List.rel_of_pairwise_cons hp hx)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact lt_trans hij (hr _ (by simp))
        · exact hr x hx
    · rintro ⟨-, hp, hr⟩
      exact ⟨List.rel_of_pairwise_cons hp (by simp), by simp, hp.of_cons,
        fun x hx => hr x (by simp [hx])⟩

theorem mem_parents : ∀ (is : List Nat) (m : Nat), m ∈ parents is ↔ ∃ i ∈ is, i / 2 = m
  | [], m => by simp [parents]
  | [i], m => by simp [parents, eq_comm]
  | i :: j :: rest, m => by
    simp only [parents]
    split_ifs with h
    · obtain ⟨h1, rfl⟩ := h
      rw [List.mem_cons, mem_parents rest m]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨i, by simp, rfl⟩
        · exact ⟨x, by simp [hx], rfl⟩
      · rintro ⟨x, hx, rfl⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · left; rfl
        · left; omega
        · right; exact ⟨x, hx, rfl⟩
    · rw [List.mem_cons, mem_parents (j :: rest) m]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨i, by simp, rfl⟩
        · exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · left; rfl
        · right; exact ⟨x, hx, rfl⟩

theorem parents_ne_nil : ∀ (is : List Nat), is ≠ [] → parents is ≠ []
  | [], h => absurd rfl h
  | [i], _ => by simp [parents]
  | i :: j :: rest, _ => by simp only [parents]; split_ifs <;> simp

theorem parents_pairwise : ∀ (is : List Nat), is.Pairwise (· < ·) → (parents is).Pairwise (· < ·)
  | [], _ => by simp [parents]
  | [i], _ => by simp [parents]
  | i :: j :: rest, h => by
    have hij : i < j := List.rel_of_pairwise_cons h (by simp)
    have hj : ∀ y ∈ rest, j < y := fun y hy => List.rel_of_pairwise_cons h.of_cons hy
    have hi : ∀ y ∈ rest, i < y := fun y hy => List.rel_of_pairwise_cons h (by simp [hy])
    simp only [parents]
    split_ifs with hp
    · obtain ⟨h1, rfl⟩ := hp
      rw [List.pairwise_cons]
      refine ⟨?_, parents_pairwise rest h.of_cons.of_cons⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := (mem_parents rest x).mp hx
      have := hj y hy
      omega
    · rw [List.pairwise_cons]
      refine ⟨?_, parents_pairwise (j :: rest) h.of_cons⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := (mem_parents (j :: rest) x).mp hx
      have hjy : j ≤ y := by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_refl _
        · exact le_of_lt (hj y hy)
      simp only [paired, not_and] at hp
      by_cases e : i % 2 = 0
      · have := hp e; omega
      · omega

theorem parents_lt (is : List Nat) (W : Nat) (hr : ∀ i ∈ is, i < 2 * W) :
    ∀ m ∈ parents is, m < W := by
  intro m hm
  obtain ⟨i, hi, rfl⟩ := (mem_parents is m).mp hm
  have := hr i hi
  omega

theorem sibs_cons_of (i : Nat) (rest : List Nat) (h : ∀ j, rest.head? = some j → ¬ paired i j) :
    sibs (i :: rest) = sib i :: sibs rest := by
  cases rest with
  | nil => rfl
  | cons j rest => simp only [sibs, h j rfl, ↓reduceIte]

theorem parents_cons_of (i : Nat) (rest : List Nat) (h : ∀ j, rest.head? = some j → ¬ paired i j) :
    parents (i :: rest) = i / 2 :: parents rest := by
  cases rest with
  | nil => rfl
  | cons j rest => simp only [parents, h j rfl, ↓reduceIte]

theorem windowsOf_cons_of (i : Nat) (rest : List Nat) (X s : List Digest)
    (h : ∀ j, rest.head? = some j → ¬ paired i j) :
    windowsOf (i :: rest) X s = single i (X.headD default) (s.headD default) ++ windowsOf rest X.tail s.tail := by
  cases rest with
  | nil => simp [windowsOf]
  | cons j rest => simp only [windowsOf, h j rfl, ↓reduceIte]

theorem sibs_paired (i : Nat) (rest : List Nat) (h : i % 2 = 0) :
    sibs (i :: (i + 1) :: rest) = sibs rest := by
  have hp : paired i (i + 1) := ⟨h, rfl⟩
  simp only [sibs, hp, ↓reduceIte]

theorem parents_paired (i : Nat) (rest : List Nat) (h : i % 2 = 0) :
    parents (i :: (i + 1) :: rest) = i / 2 :: parents rest := by
  have hp : paired i (i + 1) := ⟨h, rfl⟩
  simp only [parents, hp, ↓reduceIte]

theorem windowsOf_paired (i : Nat) (rest : List Nat) (X s : List Digest) (h : i % 2 = 0) :
    windowsOf (i :: (i + 1) :: rest) X s =
      X.headD default :: X.tail.headD default :: windowsOf rest X.tail.tail s := by
  have hp : paired i (i + 1) := ⟨h, rfl⟩
  simp only [windowsOf, hp, ↓reduceIte]

theorem hashPairs_cons (H : List Std.U8 → Digest) (ids : List Std.U8) (n l p : Nat) (P : List Nat)
    (a b : Digest) (ws : List Digest) :
    hashPairs H ids n l (p :: P) (a :: b :: ws) =
      H (nodeInput ids n l p a b) :: hashPairs H ids n l P ws := by
  simp only [hashPairs, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1

@[simp] theorem hashPairs_length (H : List Std.U8 → Digest) (ids : List Std.U8) (n l : Nat)
    (P : List Nat) (ws : List Digest) : (hashPairs H ids n l P ws).length = P.length := by
  simp [hashPairs]

/-! ## Dense forms -/

/-- The option list of `Y` at positions `P`, over positions `a, …, a + c - 1`. -/
def opt {β : Type} (P : List Nat) (Y : List β) (a c : Nat) : List (Option β) :=
  (List.range' a c).map fun m => (P.zip Y).lookup m

theorem initial_eq {β : Type} (W : Nat) (P : List Nat) (Y : List β) :
    ArkMc.initial W P Y = opt P Y 0 W := by
  simp [ArkMc.initial, opt, List.range_eq_range']

theorem opt_succ {β : Type} (P : List Nat) (Y : List β) (a c : Nat) :
    opt P Y a (c + 1) = (P.zip Y).lookup a :: opt P Y (a + 1) c := by
  simp [opt, List.range'_succ]

@[simp] theorem opt_zero {β : Type} (P : List Nat) (Y : List β) (a : Nat) : opt P Y a 0 = [] := rfl

theorem lookup_none {β : Type} (m : Nat) : ∀ (P : List Nat) (Y : List β), (∀ p ∈ P, p ≠ m) →
    (P.zip Y).lookup m = none
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | p :: P, y :: Y, h => by
    have hp : (m == p) = false := by simpa using (h p (by simp)).symm
    simp only [List.zip_cons_cons, List.lookup_cons, hp]
    exact lookup_none m P Y (fun q hq => h q (by simp [hq]))

theorem lookup_skip {β : Type} (m p : Nat) (P : List Nat) (y : β) (Y : List β) (h : m ≠ p) :
    ((p :: P).zip (y :: Y)).lookup m = (P.zip Y).lookup m := by
  have hp : (m == p) = false := by simpa using h
  simp only [List.zip_cons_cons, List.lookup_cons, hp]

theorem opt_skip {β : Type} (p : Nat) (P : List Nat) (y : β) (Y : List β) (a c : Nat) (h : p < a) :
    opt (p :: P) (y :: Y) a c = opt P Y a c := by
  simp only [opt]
  apply List.map_congr_left
  intro m hm
  rw [List.mem_range'_1] at hm
  exact lookup_skip m p P y Y (by omega)

theorem chunks2 {β : Type} (a b : β) (rest : List β) :
    ArkMc.chunks 2 (a :: b :: rest) = [a, b] :: ArkMc.chunks 2 rest := by
  rw [ArkMc.chunks]; simp

theorem chunks2_nil {β : Type} : ArkMc.chunks 2 ([] : List β) = [] := by
  rw [ArkMc.chunks]; simp

theorem contains_eq (is : List Nat) (m : Nat) : is.contains m = decide (m ∈ is) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem]; simp

theorem mem_cons_ge (p : Nat) (P : List Nat) (m : Nat) (h : p < m) : m ∈ p :: P ↔ m ∈ P := by
  rw [List.mem_cons]; constructor
  · rintro (rfl | h'); · omega
    · exact h'
  · exact Or.inr

theorem flags_congr {β : Type} (A B : List Nat) (f : Nat → β) (a c : Nat)
    (h : ∀ m, a ≤ m → (m ∈ A ↔ m ∈ B)) :
    (List.range' a c).map (fun i => (A.contains i, f i)) =
      (List.range' a c).map (fun i => (B.contains i, f i)) := by
  apply List.map_congr_left
  intro m hm
  rw [List.mem_range'_1] at hm
  simp only [contains_eq, h m hm.1]

theorem mem_parents_iff (is : List Nat) (m : Nat) : m ∈ parents is ↔ 2 * m ∈ is ∨ 2 * m + 1 ∈ is := by
  rw [mem_parents]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · left; rwa [show 2 * (i / 2) = i by omega]
    · right; rwa [show 2 * (i / 2) + 1 = i by omega]
  · rintro (h | h)
    · exact ⟨_, h, by omega⟩
    · exact ⟨_, h, by omega⟩

/-! ## Open, one level -/

section
variable (Lv : ArkMc.Level ArkMc.Id) (sep : Nat → Nat → ArkMc.Sep)

theorem openBlocks_snd2 (S : Nat → Bool) (f : Nat → ArkMc.Id) : ∀ (c k : Nat),
    (ArkMc.openBlocks Lv sep k
        (ArkMc.chunks 2 ((List.range' (2 * k) (2 * c)).map fun i => (S i, f i)))).2 =
      (List.range' k c).map fun m =>
        (S (2 * m) || S (2 * m + 1), Lv.hash (sep m 2) [f (2 * m), f (2 * m + 1)])
  | 0, k => by simp [chunks2_nil, ArkMc.openBlocks]
  | c + 1, k => by
    rw [show 2 * (c + 1) = 2 * c + 1 + 1 by omega, List.range'_succ, List.range'_succ,
      List.map_cons, List.map_cons, chunks2, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    simp only [ArkMc.openBlocks, openBlocks_snd2 S f c (k + 1), List.range'_succ, List.map_cons]
    simp

theorem openBlocks_fst2 (f : Nat → ArkMc.Id) : ∀ (c k : Nat) (is : List Nat),
    is.Pairwise (· < ·) → (∀ i ∈ is, 2 * k ≤ i ∧ i < 2 * k + 2 * c) →
    (ArkMc.openBlocks Lv sep k
        (ArkMc.chunks 2 ((List.range' (2 * k) (2 * c)).map fun i => (is.contains i, f i)))).1 =
      (sibs is).map f
  | 0, k, is, _, hr => by
    have : is = [] := List.eq_nil_iff_forall_not_mem.mpr (fun i hi => by have := hr i hi; omega)
    subst this; simp [chunks2_nil, ArkMc.openBlocks, sibs]
  | c + 1, k, is, hs, hr => by
    rw [show 2 * (c + 1) = 2 * c + 1 + 1 by omega, List.range'_succ, List.range'_succ,
      List.map_cons, List.map_cons, chunks2, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    simp only [ArkMc.openBlocks]
    rcases is with _ | ⟨i, rest⟩
    · rw [openBlocks_fst2 f c (k + 1) [] hs (by simp)]
      simp [ArkMc.emit, sibs]
    have hi := hr i (by simp)
    have hgt : ∀ x ∈ rest, i < x := fun x hx => List.rel_of_pairwise_cons hs hx
    have hrr : ∀ x ∈ rest, x < 2 * k + 2 * (c + 1) := fun x hx => (hr x (by simp [hx])).2
    by_cases h2 : 2 * k + 2 ≤ i
    · -- block `k` is untouched
      have c0 : (i :: rest).contains (2 * k) = false := by
        rw [contains_eq]; simp only [decide_eq_false_iff_not, List.mem_cons, not_or]
        exact ⟨by omega, fun hm => by have := hgt _ hm; omega⟩
      have c1 : (i :: rest).contains (2 * k + 1) = false := by
        rw [contains_eq]; simp only [decide_eq_false_iff_not, List.mem_cons, not_or]
        exact ⟨by omega, fun hm => by have := hgt _ hm; omega⟩
      rw [openBlocks_fst2 f c (k + 1) (i :: rest) hs (fun x hx => ⟨by
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · have := hgt x hx; omega, by have := hr x hx; omega⟩), c0, c1]
      simp [ArkMc.emit]
    by_cases h0 : i = 2 * k
    · subst h0
      rcases rest with _ | ⟨j, rest'⟩
      · -- `[2k]`
        have c1 : [2 * k].contains (2 * k + 1) = false := by rw [contains_eq]; simp
        rw [c1, flags_congr [2 * k] [] f (2 * (k + 1)) (2 * c) (fun m hm => mem_cons_ge _ _ _ (by omega)),
          openBlocks_fst2 f c (k + 1) [] (by simp) (by simp)]
        simp [c1, ArkMc.emit, sibs, sib]
      by_cases hj : j = 2 * k + 1
      · -- `2k, 2k+1` paired
        subst hj
        have hgt' : ∀ x ∈ rest', 2 * k + 1 < x := fun x hx => List.rel_of_pairwise_cons hs.of_cons hx
        have c1 : (2 * k :: (2 * k + 1) :: rest').contains (2 * k + 1) = true := by
          rw [contains_eq]; simp
        rw [c1, flags_congr (2 * k :: (2 * k + 1) :: rest') rest' f (2 * (k + 1)) (2 * c)
            (fun m hm => by rw [mem_cons_ge _ _ _ (by omega), mem_cons_ge _ _ _ (by omega)]),
          openBlocks_fst2 f c (k + 1) rest' hs.of_cons.of_cons (fun x hx => ⟨by
            have := hgt' x hx; omega, by have := hrr x (by simp [hx]); omega⟩),
          sibs_paired (2 * k) rest' (by omega)]
        simp [c1, ArkMc.emit]
      · -- `2k` alone
        have hj' : 2 * k + 2 ≤ j := by have := hgt j (by simp); omega
        have hall : ∀ x ∈ j :: rest', 2 * k + 2 ≤ x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hj'
          · have := List.rel_of_pairwise_cons hs.of_cons hx; omega
        have c1 : (2 * k :: j :: rest').contains (2 * k + 1) = false := by
          rw [contains_eq]; simp only [decide_eq_false_iff_not]
          intro hm; rcases List.mem_cons.mp hm with hm | hm
          · omega
          · have := hall _ hm; omega
        rw [c1, flags_congr (2 * k :: j :: rest') (j :: rest') f (2 * (k + 1)) (2 * c)
            (fun m hm => mem_cons_ge _ _ _ (by omega)),
          openBlocks_fst2 f c (k + 1) (j :: rest') hs.of_cons (fun x hx => ⟨by
            have := hall x hx; omega, by have := hrr x hx; omega⟩),
          sibs_cons_of (2 * k) (j :: rest') (fun j' h => by
            simp only [List.head?_cons, Option.some.injEq] at h; subst h; simp [paired]; omega)]
        have hsib : sib (2 * k) = 2 * k + 1 := by simp [sib]
        simp [c1, ArkMc.emit, hsib]
    · -- `2k+1`
      have h1 : i = 2 * k + 1 := by omega
      subst h1
      have c0 : ((2 * k + 1) :: rest).contains (2 * k) = false := by
        rw [contains_eq]; simp only [decide_eq_false_iff_not, List.mem_cons, not_or]
        exact ⟨by omega, fun hm => by have := hgt _ hm; omega⟩
      rw [c0, flags_congr ((2 * k + 1) :: rest) rest f (2 * (k + 1)) (2 * c)
          (fun m hm => mem_cons_ge _ _ _ (by omega)),
        openBlocks_fst2 f c (k + 1) rest hs.of_cons (fun x hx => ⟨by
          have := hgt x hx; omega, by have := hrr x (by simp [hx]); omega⟩),
        sibs_cons_of (2 * k + 1) rest (fun j' _ => by simp [paired] <;> omega)]
      have hsib : sib (2 * k + 1) = 2 * k := by simp [sib] <;> omega
      simp [c0, ArkMc.emit, hsib]

end

theorem marks_eq (is : List Nat) (X : List Digest) :
    ArkMc.marks is (X.map digest) =
      (List.range' 0 X.length).map fun i => (is.contains i, digest (X.getD i default)) := by
  apply List.ext_getElem
  · simp [ArkMc.marks]
  · intro i h1 h2
    have hi : i < X.length := by simpa [ArkMc.marks] using h1
    simp [ArkMc.marks, List.getElem_zipIdx, hi]

theorem level_getD (H : List Std.U8 → Digest) (ids : List Std.U8) (n j : Nat) (X : List Digest)
    (m : Nat) (hm : m < X.length / 2) :
    (level H ids n j X).getD m default =
      H (nodeInput ids n j m (X.getD (2 * m) default) (X.getD (2 * m + 1) default)) := by
  simp [level, List.getD_eq_getElem?_getD, hm]

/-- One level of z-lean's open, on the flagged form of a sorted query: the
siblings `sibs`, and the flagged next level at `parents`. -/
theorem stepOpen_eq (H : List Std.U8 → Digest) (pid sid : Digest) (d cw n j : Nat) (is : List Nat)
    (X : List Digest) (hX : X.length % 2 = 0) (hs : is.Pairwise (· < ·))
    (hr : ∀ i ∈ is, i < X.length) :
    ArkMc.stepOpen (L H) ((config H pid sid d cw).sep n j) false (ArkMc.marks is (X.map digest)) =
      ((sibs is).map (fun i => digest (X.getD i default)),
        ArkMc.marks (parents is) ((level H (pid.val ++ sid.val) n j X).map digest)) := by
  obtain ⟨c, hc⟩ : ∃ c, X.length = 2 * c := ⟨X.length / 2, by omega⟩
  simp only [ArkMc.stepOpen, ArkMc.split, Bool.false_eq_true, ite_false, List.append_nil]
  rw [show (L H).arity = 2 from rfl, marks_eq, marks_eq, hc, level_length, hc]
  have h1 := openBlocks_fst2 (L H) ((config H pid sid d cw).sep n j)
    (fun i => digest (X.getD i default)) c 0 is hs (fun i hi => ⟨by omega, by have := hr i hi; omega⟩)
  have h2 := openBlocks_snd2 (L H) ((config H pid sid d cw).sep n j) (fun i => is.contains i)
    (fun i => digest (X.getD i default)) c 0
  simp only [Nat.mul_zero] at h1 h2
  refine Prod.ext h1 ?_
  rw [h2, show 2 * c / 2 = c by omega]
  apply List.map_congr_left
  intro m hm
  rw [List.mem_range'_1] at hm
  have hpar : (is.contains (2 * m) || is.contains (2 * m + 1)) = (parents is).contains m := by
    simp only [contains_eq, mem_parents_iff]; simp
  rw [hpar, level_getD _ _ _ _ _ _ (by omega), level_hash]

/-! ## Open, every level -/

theorem up_length (H : List Std.U8 → Digest) (ids : List Std.U8) (n : Nat) :
    ∀ (l : Nat) (X : List Digest), (up H ids n l X []).1.length = l
  | 0, X => by simp [up]
  | l + 1, X => by rw [up_succ]; simp [up_length H ids n l]

theorem plan_succ (H : List Std.U8 → Digest) (l : Nat) :
    ((List.range (l + 1)).reverse.map fun j => (j, L H, false)) =
      (l, L H, false) :: ((List.range l).reverse.map fun j => (j, L H, false)) := by
  rw [List.range_succ, List.reverse_append]; simp

theorem openUp_eq (H : List Std.U8 → Digest) (pid sid : Digest) (d cw n : Nat) :
    ∀ (l : Nat) (X : List Digest) (is : List Nat), X.length = 2 ^ l →
      is.Pairwise (· < ·) → (∀ i ∈ is, i < 2 ^ l) →
      (ArkMc.openUp (config H pid sid d cw) n ((List.range l).reverse.map fun j => (j, L H, false))
          (ArkMc.marks is (X.map digest))).1 =
        (openCoset ((X :: (up H (pid.val ++ sid.val) n l X []).1).take l) is).map (·.map digest)
  | 0, X, is, _, _, _ => by simp [ArkMc.openUp, openCoset]
  | l + 1, X, is, hX, hs, hr => by
    have hev : X.length % 2 = 0 := by rw [hX, Nat.pow_succ]; simp
    have hlv : (level H (pid.val ++ sid.val) n l X).length = 2 ^ l := by
      rw [level_length, hX, Nat.pow_succ]; simp
    rw [plan_succ, ArkMc.openUp]
    simp only
    rw [stepOpen_eq H pid sid d cw n l is X hev hs (by rw [hX]; exact hr),
      openUp_eq H pid sid d cw n l _ (parents is) hlv (parents_pairwise is hs)
        (parents_lt is (2 ^ l) (by rw [← Nat.pow_succ']; exact hr)), up_succ]
    simp [openCoset, List.map_map, Function.comp_def]

theorem values_eq (msg : List Digest) (q : List Nat) (hr : ∀ i ∈ q, i < msg.length) :
    ArkMc.values (msg.map digest) q = (q.map fun i => msg.getD i default).map digest := by
  induction q with
  | nil => rfl
  | cons i q ih =>
    have hi := hr i (by simp)
    have := ih (fun x hx => hr x (by simp [hx]))
    simp only [ArkMc.values] at this ⊢
    rw [List.filterMap_cons, this, List.getElem?_map, List.getElem?_eq_getElem hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- **Open.** z-lean's `openProof` and `values` of `config` on a message of
`2^d` digests, for a valid query, are this repository's `open`: the coset level
by level, and the queried values. -/
theorem open_eq (H : List Std.U8 → Digest) (pid sid : Digest) (d cw : Nat) (hd : 1 ≤ d)
    (msg : List Digest) (hmsg : msg.length = 2 ^ d) (q : List Nat)
    (hq : ov_spec.validQuery q (2 ^ d) = true) :
    ArkMc.openProof (config H pid sid d cw) (msg.map digest) q =
      (ov_spec.open (commit_spec.commit H (pid.val ++ sid.val) d msg).1 msg q).2.map (·.map digest) ∧
    ArkMc.values (msg.map digest) q =
      (ov_spec.open (commit_spec.commit H (pid.val ++ sid.val) d msg).1 msg q).1.map digest := by
  obtain ⟨-, hs, hr⟩ := (validQuery_iff q _).mp hq
  have hc : ∀ m, (config H pid sid d cw).carry m = List.replicate d false := fun _ => rfl
  refine ⟨?_, ?_⟩
  · simp only [ArkMc.openProof, hc, plan_eq, ov_spec.open, commit, up_length, List.length_map]
    exact openUp_eq H pid sid d cw msg.length d msg q hmsg hs hr
  · simp only [ov_spec.open]
    exact values_eq msg q (fun i hi => by rw [hmsg]; exact hr i hi)

end ark_mc.zlean
