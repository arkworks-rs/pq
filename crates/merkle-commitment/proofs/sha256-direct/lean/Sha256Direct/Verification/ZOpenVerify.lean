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
        simp [ArkMc.emit, sibs, sib]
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
        simp [ArkMc.emit]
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
        simp [ArkMc.emit, hsib]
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
        sibs_cons_of (2 * k + 1) rest (fun j' _ => by simp [paired])]
      have hsib : sib (2 * k + 1) = 2 * k := by simp [sib]
      simp [ArkMc.emit, hsib]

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
by level, and the queried values. (`hd` is not used: the equality also holds
for `d = 0`.) -/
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

/-! ## Verify, one level -/

theorem lookup_head {β : Type} (m : Nat) (P : List Nat) (y : β) (Y : List β) :
    ((m :: P).zip (y :: Y)).lookup m = some y := by
  simp [List.zip_cons_cons]

theorem opt_head {β : Type} (k : Nat) (P : List Nat) (y : β) (Y : List β) (c : Nat) :
    opt (k :: P) (y :: Y) k (c + 1) = some y :: opt P Y (k + 1) c := by
  rw [opt_succ, opt_skip _ _ _ _ _ _ (by omega), lookup_head]

theorem opt_none {β : Type} (k : Nat) (P : List Nat) (Y : List β) (c : Nat) (h : ∀ p ∈ P, p ≠ k) :
    opt P Y k (c + 1) = none :: opt P Y (k + 1) c := by
  rw [opt_succ, lookup_none k P Y h]

/-- One run of z-lean's `verifyBlocks` over the dense option form of a sorted
index list `is` (values `X`) on blocks `k, …, k + c - 1`: it consumes the first
`(sibs is).length` stream digests, and gives the dense form of `parents is`
with the digests `hashPairs … (windowsOf is X s)`; it fails exactly when the
stream is too short. -/
theorem verifyBlocks_eq (H : List Std.U8 → Digest) (pid sid : Digest) (d cw n j : Nat) :
    ∀ (c k : Nat) (is : List Nat) (X s : List Digest),
      is.Pairwise (· < ·) → (∀ i ∈ is, 2 * k ≤ i ∧ i < 2 * k + 2 * c) → X.length = is.length →
      ArkMc.verifyBlocks (L H) ((config H pid sid d cw).sep n j) k
          (ArkMc.chunks 2 (opt is (X.map digest) (2 * k) (2 * c))) (s.map digest) =
        if (sibs is).length ≤ s.length then
          some (opt (parents is)
              ((hashPairs H (pid.val ++ sid.val) n j (parents is) (windowsOf is X s)).map digest) k c,
            (s.drop (sibs is).length).map digest)
        else none
  | 0, k, is, X, s, _, hr, hx => by
    have h0 : is = [] := List.eq_nil_iff_forall_not_mem.mpr (fun i hi => by have := hr i hi; omega)
    subst h0
    have : X = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
    subst this
    simp [chunks2_nil, ArkMc.verifyBlocks, sibs]
  | c + 1, k, is, X, s, hs, hr, hx => by
    rw [show 2 * (c + 1) = 2 * c + 1 + 1 by omega, opt_succ is _ (2 * k) (2 * c + 1),
      opt_succ is _ (2 * k + 1) (2 * c), chunks2, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    by_cases hA : ∀ x ∈ is, 2 * k + 2 ≤ x
    · -- block `k` is untouched
      rw [lookup_none (2 * k) is _ (fun p hp => by have := hA p hp; omega),
        lookup_none (2 * k + 1) is _ (fun p hp => by have := hA p hp; omega)]
      simp only [ArkMc.verifyBlocks, List.any_cons, List.any_nil, Option.isSome_none, Bool.or_false,
        Bool.false_eq_true, ite_false]
      rw [verifyBlocks_eq H pid sid d cw n j c (k + 1) is X s hs
          (fun i hi => ⟨by have := hA i hi; omega, by have := hr i hi; omega⟩) hx,
        opt_none k (parents is) _ c (fun p hp => by
          obtain ⟨i, hi, rfl⟩ := (mem_parents is p).mp hp; have := hA i hi; omega)]
      split_ifs <;> simp
    rcases is with _ | ⟨i, rest⟩
    · exact absurd (fun x hx => absurd hx List.not_mem_nil) hA
    have hgt : ∀ x ∈ rest, i < x := fun x hx => List.rel_of_pairwise_cons hs hx
    have hi2 : i < 2 * k + 2 := by
      by_contra hc
      exact hA (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := hgt x hx; omega)
    have hik := (hr i (by simp)).1
    have hrr : ∀ x ∈ rest, x < 2 * k + 2 * (c + 1) := fun x hx => (hr x (by simp [hx])).2
    rcases X with _ | ⟨x, X'⟩
    · simp at hx
    have hx' : X'.length = rest.length := by simpa using hx
    simp only [List.map_cons]
    by_cases h0 : i = 2 * k
    · subst h0
      by_cases hB : rest.head? = some (2 * k + 1)
      · -- `2k, 2k+1`: both children known
        rcases rest with _ | ⟨j', rest'⟩
        · simp at hB
        simp only [List.head?_cons, Option.some.injEq] at hB
        subst hB
        rcases X' with _ | ⟨x1, X''⟩
        · simp at hx'
        have hx'' : X''.length = rest'.length := by simpa using hx'
        have hgt' : ∀ x ∈ rest', 2 * k + 1 < x := fun x hx =>
          List.rel_of_pairwise_cons hs.of_cons hx
        simp only [List.map_cons]
        rw [lookup_head, lookup_skip (2 * k + 1) (2 * k) _ _ _ (by omega), lookup_head,
          opt_skip _ _ _ _ _ _ (by omega), opt_skip _ _ _ _ _ _ (by omega)]
        simp only [ArkMc.verifyBlocks, List.any_cons, Option.isSome_some, Bool.true_or, ite_true,
          ArkMc.fill, Option.map_some, Option.bind_some]
        rw [verifyBlocks_eq H pid sid d cw n j c (k + 1) rest' X'' s hs.of_cons.of_cons
            (fun i hi => ⟨by have := hgt' i hi; omega, by have := hrr i (by simp [hi]); omega⟩) hx'',
          sibs_paired _ _ (by omega), parents_paired _ _ (by omega),
          windowsOf_paired _ _ _ _ (by omega)]
        simp only [List.headD_cons, List.tail_cons]
        rw [show 2 * k / 2 = k by omega, hashPairs_cons, List.map_cons, opt_head]
        split_ifs <;> simp [level_hash]
      · -- `2k` alone: its sibling comes from the stream
        have hall : ∀ x ∈ rest, 2 * k + 2 ≤ x := by
          intro x hx
          rcases rest with _ | ⟨j', rest'⟩
          · simp at hx
          simp only [List.head?_cons, Option.some.injEq] at hB
          rcases List.mem_cons.mp hx with rfl | hx
          · have := hgt x (by simp); omega
          · have := List.rel_of_pairwise_cons hs.of_cons hx; have := hgt j' (by simp); omega
        have hun : ∀ j', rest.head? = some j' → ¬ paired (2 * k) j' := by
          intro j' hj' hp; obtain ⟨-, rfl⟩ := hp; exact hB hj'
        rw [lookup_head, lookup_skip _ _ _ _ _ (by omega),
          lookup_none (2 * k + 1) rest _ (fun p hp => by have := hall p hp; omega),
          opt_skip _ _ _ _ _ _ (by omega), sibs_cons_of _ _ hun, parents_cons_of _ _ hun,
          windowsOf_cons_of _ _ _ _ hun]
        rcases s with _ | ⟨p, s'⟩
        · simp [ArkMc.verifyBlocks, ArkMc.fill]
        simp only [List.map_cons, ArkMc.verifyBlocks, List.any_cons, Option.isSome_some,
          Bool.true_or, ite_true, ArkMc.fill, Option.map_some, Option.bind_some]
        rw [verifyBlocks_eq H pid sid d cw n j c (k + 1) rest X' s' hs.of_cons
            (fun i hi => ⟨by have := hall i hi; omega, by have := hrr i hi; omega⟩) hx']
        have hsib : sib (2 * k) = 2 * k + 1 := by simp [sib]
        simp only [List.headD_cons, List.tail_cons, single, show 2 * k % 2 = 0 by omega, ite_true,
          List.cons_append, List.nil_append]
        rw [show 2 * k / 2 = k by omega, hashPairs_cons, List.map_cons, opt_head]
        split_ifs with h1 h2 h2
        · simp [level_hash]
        · simp at h2; omega
        · simp at h2; omega
        · rfl
    · -- `2k+1` alone
      have h1 : i = 2 * k + 1 := by omega
      subst h1
      have hall : ∀ x ∈ rest, 2 * k + 2 ≤ x := fun x hx => by have := hgt x hx; omega
      have hun : ∀ j', rest.head? = some j' → ¬ paired (2 * k + 1) j' := by
        intro j' _ hp; obtain ⟨h, -⟩ := hp; omega
      rw [lookup_none (2 * k) ((2 * k + 1) :: rest) _ (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · omega
            · have := hall p hp; omega),
        lookup_head, opt_skip _ _ _ _ _ _ (by omega), sibs_cons_of _ _ hun,
        parents_cons_of _ _ hun, windowsOf_cons_of _ _ _ _ hun]
      rcases s with _ | ⟨p, s'⟩
      · simp [ArkMc.verifyBlocks, ArkMc.fill]
      simp only [List.map_cons, ArkMc.verifyBlocks, List.any_cons, Option.isSome_some,
        Option.isSome_none, Bool.false_or, Bool.true_or, ite_true, ArkMc.fill, Option.map_some,
        Option.bind_some]
      rw [verifyBlocks_eq H pid sid d cw n j c (k + 1) rest X' s' hs.of_cons
          (fun i hi => ⟨by have := hall i hi; omega, by have := hrr i hi; omega⟩) hx']
      simp only [List.headD_cons, List.tail_cons, single, show (2 * k + 1) % 2 = 1 by omega]
      rw [show (2 * k + 1) / 2 = k by omega]
      simp only [one_ne_zero, ite_false, List.cons_append, List.nil_append]
      rw [hashPairs_cons, List.map_cons, opt_head]
      split_ifs with h1 h2 h2
      · simp [level_hash]
      · simp at h2; omega
      · simp at h2; omega
      · rfl

/-- One level of z-lean's verify (`stepVerify`, closing, arity 2) on the dense
option form of a sorted query is `verifyLevel`'s recomputation: it succeeds
exactly when the level's stream has one digest per sibling. -/
theorem stepVerify_eq (H : List Std.U8 → Digest) (pid sid : Digest) (d cw n j W : Nat)
    (hW : W % 2 = 0) (is : List Nat) (X s : List Digest) (hs : is.Pairwise (· < ·))
    (hr : ∀ i ∈ is, i < W) (hx : X.length = is.length) :
    ArkMc.stepVerify (L H) ((config H pid sid d cw).sep n j) false (opt is (X.map digest) 0 W)
        (s.map digest) =
      if s.length = (sibs is).length then
        some (opt (parents is)
          ((hashPairs H (pid.val ++ sid.val) n j (parents is) (windowsOf is X s)).map digest) 0 (W / 2))
      else none := by
  obtain ⟨c, rfl⟩ : ∃ c, W = 2 * c := ⟨W / 2, by omega⟩
  have h := verifyBlocks_eq H pid sid d cw n j c 0 is X s hs
    (fun i hi => ⟨by omega, by have := hr i hi; omega⟩) hx
  simp only [Nat.mul_zero] at h
  simp only [ArkMc.stepVerify, ArkMc.split, Bool.false_eq_true, ite_false, List.append_nil]
  rw [show (L H).arity = 2 from rfl, h, show 2 * c / 2 = c by omega]
  by_cases h1 : (sibs is).length ≤ s.length
  · by_cases h2 : s.length = (sibs is).length
    · simp [h2]
    · have : ¬ s.length ≤ (sibs is).length := by omega
      simp [h1, h2, this]
  · have h2 : s.length ≠ (sibs is).length := by omega
    simp [h1, h2]

/-! ## Verify, every level -/

/-- z-lean's `verifyUp` along `l` closing levels, from the dense option form of
a valid query `is` of width `2^l` with values `X`, and a coset of `l` levels:
it fails exactly when `ov_spec.verifyUp` does, and otherwise both reach the
single top digest `y`, at index `0`. -/
theorem verifyUp_eq (H : List Std.U8 → Digest) (pid sid : Digest) (d cw n : Nat) :
    ∀ (l : Nat) (is : List Nat) (X : List Digest) (cs : List (List Digest)),
      is ≠ [] → is.Pairwise (· < ·) → (∀ i ∈ is, i < 2 ^ l) → X.length = is.length →
      cs.length = l →
      (ov_spec.verifyUp H (pid.val ++ sid.val) n l (2 ^ l) is X cs = none ∧
        ArkMc.verifyUp (config H pid sid d cw) n ((List.range l).reverse.map fun j => (j, L H, false))
          (opt is (X.map digest) 0 (2 ^ l)) (cs.map (·.map digest)) = none) ∨
      ∃ y, ov_spec.verifyUp H (pid.val ++ sid.val) n l (2 ^ l) is X cs = some ([y], [0], 1) ∧
        ArkMc.verifyUp (config H pid sid d cw) n ((List.range l).reverse.map fun j => (j, L H, false))
          (opt is (X.map digest) 0 (2 ^ l)) (cs.map (·.map digest)) = some [some (digest y)]
  | 0, is, X, cs, hne, hs, hr, hx, hc => by
    have : cs = [] := List.eq_nil_of_length_eq_zero hc
    subst this
    have his : is = [0] := by
      rcases is with _ | ⟨i, rest⟩
      · exact absurd rfl hne
      have hi := hr i (by simp)
      rcases rest with _ | ⟨j, rest'⟩
      · simp at hi; simp [hi]
      · have h1 := hr j (by simp)
        have h2 := List.rel_of_pairwise_cons hs (List.mem_cons_self (a := j) (l := rest'))
        simp at h1 hi; omega
    subst his
    rcases X with _ | ⟨y, _ | ⟨y', X'⟩⟩ <;> simp at hx
    right
    exact ⟨y, rfl, by simp [ArkMc.verifyUp, opt]⟩
  | l + 1, is, X, cs, hne, hs, hr, hx, hc => by
    rcases cs with _ | ⟨c, cs⟩
    · simp at hc
    have hc' : cs.length = l := by simpa using hc
    have hq : validQuery is (2 ^ (l + 1)) = true := (validQuery_iff _ _).mpr ⟨hne, hs, hr⟩
    rw [plan_succ]
    simp only [List.map_cons, ArkMc.verifyUp, ov_spec.verifyUp, ov_spec.verifyLevel]
    rw [stepVerify_eq H pid sid d cw n l (2 ^ (l + 1)) (by rw [Nat.pow_succ]; simp) is X c hs hr hx,
      show 2 ^ (l + 1) / 2 = 2 ^ l by rw [Nat.pow_succ]; simp]
    by_cases hlen : c.length = (sibs is).length
    · simp only [hq, hx, hlen, and_self, ite_true, Option.bind_some]
      exact verifyUp_eq H pid sid d cw n l (parents is) _ cs (parents_ne_nil is hne)
        (parents_pairwise is hs) (parents_lt is (2 ^ l) (by rw [← Nat.pow_succ']; exact hr))
        (by simp) hc'
    · left
      simp [hlen]

theorem verifyUp_len (c : ArkMc.Config ArkMc.Id) (n : Nat) :
    ∀ (plan : List (Nat × ArkMc.Level ArkMc.Id × Bool)) (p : List (Option ArkMc.Id))
      (ss : List (List ArkMc.Id)), ss.length ≠ plan.length → ArkMc.verifyUp c n plan p ss = none
  | [], _, [], h => absurd rfl h
  | [], _, _ :: _, _ => rfl
  | _ :: _, _, [], _ => rfl
  | (j, L, b) :: rest, p, s :: ss, h => by
    simp only [ArkMc.verifyUp]
    cases hs : ArkMc.stepVerify L (c.sep n j) b p s with
    | none => rfl
    | some p' =>
      simp only [Option.bind_some]
      exact verifyUp_len c n rest p' ss (by simpa using h)

/-! ## The configuration is valid -/

theorem nextWidth_two (m : Nat) : ArkMc.nextWidth 2 false (2 * m) = m := by
  simp only [ArkMc.nextWidth, ArkMc.split, Bool.false_eq_true, ite_false, List.length_nil,
    Nat.add_zero]
  induction m with
  | zero => simp [chunks2_nil]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.replicate_succ, List.replicate_succ, chunks2]
    simp [ih]

theorem topWidth_eq (H : List Std.U8 → Digest) (pid sid : Digest) (d cw : Nat) :
    (config H pid sid d cw).topWidth (2 ^ d) = 1 := by
  simp only [ArkMc.Config.topWidth]
  rw [show (config H pid sid d cw).carry (2 ^ d) = List.replicate d false from rfl, plan_eq]
  suffices h : ∀ l, List.foldl (fun w e => ArkMc.nextWidth e.2.1.arity e.2.2 w) (2 ^ l)
      ((List.range l).reverse.map fun j => (j, L H, false)) = 1 from h d
  intro l
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [plan_succ, List.foldl_cons]
    simp only
    rw [show (L H).arity = 2 from rfl, Nat.pow_succ, Nat.mul_comm, nextWidth_two]
    exact ih

/-- `config` is a valid shape for `2^d` symbols (`d ≥ 1`, cap width `≥ 1`). -/
theorem config_valid (H : List Std.U8 → Digest) (pid sid : Digest) (d cw : Nat) (hd : 1 ≤ d)
    (hcw : 1 ≤ cw) : (config H pid sid d cw).valid (2 ^ d) = true := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  simp only [ArkMc.Config.valid, topWidth_eq]
  simp [config, ArkMc.Config.depth, hcw, List.replicate_succ, ArkMc.sha256Level]

/-! ## Verify -/

theorem capMatches_eq (y : Digest) (cap : List Digest) :
    ArkMc.capMatches [some (digest y)] (cap.map digest) = capCheck cap [y] [0] 1 := by
  rcases cap with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
  · simp [ArkMc.capMatches, capCheck]
  · simp only [ArkMc.capMatches, capCheck, List.map_cons, List.map_nil, List.length_cons,
      List.length_nil, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
      Option.all_some, List.isEmpty_cons, List.getElem?_cons_zero]
    simp only [beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.not_false]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, Option.some.injEq]
    exact ⟨fun h => (digest_injective h).symm, fun h => by rw [h]⟩
  · simp [ArkMc.capMatches, capCheck]

/-- **Verify.** z-lean's `verify` of `config` (`d ≥ 1` levels, cap width
`cw ≥ 1`) on `2^d` symbols is this repository's `verify` of an unsalted opening
(`q.length` salts), for every cap, query, values and coset. -/
theorem verify_eq (H : List Std.U8 → Digest) (pid sid : Digest) (d cw : Nat) (hd : 1 ≤ d)
    (hcw : 1 ≤ cw) (cap : List Digest) (q : List Nat) (values : List Digest)
    (coset : List (List Digest)) :
    ArkMc.verify (config H pid sid d cw) (cap.map digest) (2 ^ d) q (values.map digest)
        (coset.map (·.map digest)) =
      ov_spec.verify H (pid.val ++ sid.val) d cap (2 ^ d) q values q.length coset := by
  have hv := config_valid H pid sid d cw hd hcw
  have hcarry : (config H pid sid d cw).carry (2 ^ d) = List.replicate d false := rfl
  have hzq : (!q.isEmpty && decide (q.Pairwise (· < ·)) && q.all (· < 2 ^ d)) =
      validQuery q (2 ^ d) := by
    rw [Bool.eq_iff_iff, validQuery_iff]
    simp
  simp only [ArkMc.verify, hv, hcarry, plan_eq, Bool.true_and, initial_eq, List.length_map, hzq,
    ov_spec.verify, beq_self_eq_true, Bool.and_true]
  by_cases hq : validQuery q (2 ^ d) = true
  swap
  · simp [hq]
  obtain ⟨hne, hs, hr⟩ := (validQuery_iff _ _).mp hq
  by_cases hc : coset.length = d
  swap
  · rw [verifyUp_len _ _ _ _ _ (by simpa using hc)]
    simp [hc]
  by_cases hl : values.length = q.length
  swap
  · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rcases coset with _ | ⟨c0, cs⟩
    · simp at hc
    simp [hl, ov_spec.verifyUp, ov_spec.verifyLevel]
  rcases verifyUp_eq H pid sid d cw (2 ^ d) d q values coset hne hs hr hl hc with
    ⟨h1, h2⟩ | ⟨y, h1, h2⟩
  · rw [h1, h2]; simp
  · rw [h1, h2]
    simp [hq, hl, hc, capMatches_eq]

end ark_mc.zlean
