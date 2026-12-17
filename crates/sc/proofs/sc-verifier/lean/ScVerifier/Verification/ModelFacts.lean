import ScVerifier.Verification.Model

/-! # Facts about the model of a round

Linearity of `sumFun` and of evaluation in the coordinates of `polyOf`, the
degree bound, and that a left-out coordinate makes the claim hold by
construction. -/

namespace ark_sc.refine

open Polynomial

variable {F : Type} [Field F]

namespace RoundModel

variable (M : RoundModel F)

/-! ## Helpers -/

theorem list_foldr_add_eq_sum {A : Type} [AddCommMonoid A] (f : ℕ → A) (l : List ℕ) :
    l.foldr (fun i p => f i + p) 0 = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem list_sum_map_range {A : Type} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem foldr_range_eq_sum {A : Type} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    (List.range n).foldr (fun i p => f i + p) 0 = ∑ i ∈ Finset.range n, f i := by
  rw [list_foldr_add_eq_sum, list_sum_map_range]

theorem list_filter_map_sum (g : ℕ → F) (p : ℕ → Bool) (l : List ℕ) :
    ((l.filter p).map g).sum = (l.map fun i => if p i then g i else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [h, ih]

theorem foldr_filter_eq_sum (g : ℕ → F) (o n : ℕ) :
    ((List.range n).filter (· ≠ o)).foldr (fun j s => g j + s) 0 =
      ∑ i ∈ Finset.range n, if i ≠ o then g i else 0 := by
  rw [list_foldr_add_eq_sum, list_filter_map_sum, list_sum_map_range]
  simp only [decide_eq_true_eq]

theorem polyOf_eq_sum (msg : List F) (claim : F) :
    M.polyOf msg claim = ∑ i ∈ Finset.range M.n, C (M.coords msg claim i) * M.basis i :=
  foldr_range_eq_sum (fun i => C (M.coords msg claim i) * M.basis i) M.n

theorem sumFun_zero : M.sumFun 0 = 0 := by
  unfold sumFun
  split_ifs
  · simp
  · cases M.eq <;> simp

theorem sumFun_add (p q : F[X]) : M.sumFun (p + q) = M.sumFun p + M.sumFun q := by
  unfold sumFun
  split_ifs
  · simp [List.sum_map_add]
  · cases M.eq <;> simp <;> ring

theorem sumFun_C_mul (a : F) (p : F[X]) : M.sumFun (C a * p) = a * M.sumFun p := by
  unfold sumFun
  split_ifs
  · simp [List.sum_map_mul_left]
  · cases M.eq <;> simp <;> ring

theorem sumFun_sum (f : ℕ → F[X]) (n : ℕ) :
    M.sumFun (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range n, M.sumFun (f i) := by
  induction n with
  | zero => simp [sumFun_zero]
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, sumFun_add, ih]

theorem natDegree_foldr_le (a : ℕ → F) (l : List ℕ) :
    (l.foldr (fun k p => (X - C (a k)) * p) 1).natDegree ≤ l.length := by
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.foldr_cons, List.length_cons]
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X_sub_C]
    omega

theorem natDegree_lagNum_le (xs : List F) (skip : Option ℕ) :
    (lagNum xs skip).natDegree ≤
      ((List.range xs.length).filter (fun k => some k ≠ skip)).length := by
  unfold lagNum
  exact natDegree_foldr_le _ _

theorem length_filter_some_le (n j : ℕ) (hj : j < n) :
    ((List.range n).filter (fun k => some k ≠ some j)).length ≤ n - 1 := by
  have h : ((List.range n).filter (fun k => some k ≠ some j)).length < (List.range n).length :=
    List.length_filter_lt_length_iff_exists.2 ⟨j, List.mem_range.2 hj, by simp⟩
  rw [List.length_range] at h
  omega

omit [Field F] in
theorem filterMap_id_length (l : List (Option F)) :
    (l.filterMap id).length = (l.filter Option.isSome).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp at ih ⊢ <;> omega

omit [Field F] in
theorem filterMap_id_length_add (l : List (Option F)) :
    (l.filterMap id).length + (l.filter Option.isNone).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp at ih ⊢ <;> omega

omit [Field F] in
theorem take_filter_lt (l : List (Option F)) (i : ℕ) (x : F) (h : l.getD i none = some x) :
    ((l.take i).filter Option.isSome).length < (l.filter Option.isSome).length := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      simp at h
      subst h
      simp
    | succ i =>
      simp at h
      have := ih i h
      cases a <;> simp <;> omega

/-! ## The theorems -/

/-- Every basis polynomial has degree `≤ n − 1`. -/
theorem natDegree_basis (hM : M.WellFormed) (i : ℕ) (hi : i < M.n) :
    (M.basis i).natDegree ≤ M.n - 1 := by
  rcases hM.pts with h0 | ⟨hlen, -, -, -⟩
  · simp [basis, h0]
    omega
  · have hne : M.pts ≠ [] := by
      intro h
      rw [h] at hlen
      simp at hlen
      have := hM.n_pos
      omega
    unfold basis
    simp only [hne, ↓reduceIte]
    have hfin : M.finite.length ≤ M.n := hlen ▸ List.length_filterMap_le id M.pts
    cases hx : M.pts.getD i none with
    | some x =>
      refine (natDegree_C_mul_le _ _).trans ?_
      have hfi : M.finIndex i < M.finite.length := by
        unfold finite finIndex
        rw [filterMap_id_length]
        exact take_filter_lt _ _ _ hx
      exact (natDegree_lagNum_le _ _).trans
        ((length_filter_some_le _ _ hfi).trans (by omega))
    | none =>
      refine (natDegree_lagNum_le _ _).trans ?_
      have hle : ((List.range M.finite.length).filter (fun k => some k ≠ (none : Option ℕ))).length
          ≤ M.finite.length := (List.length_filter_le _ _).trans (by simp)
      refine hle.trans ?_
      have hi' : i < M.pts.length := hlen ▸ hi
      rw [List.getD_eq_getElem _ _ hi'] at hx
      have hmem : (none : Option F) ∈ M.pts := hx ▸ List.getElem_mem hi'
      have hpos : 0 < (M.pts.filter Option.isNone).length :=
        List.length_pos_of_mem (List.mem_filter.2 ⟨hmem, rfl⟩)
      have hsum := filterMap_id_length_add M.pts
      unfold finite
      omega

/-- The polynomial a message describes has degree `≤ n − 1`. -/
theorem natDegree_polyOf (hM : M.WellFormed) (msg : List F) (claim : F) :
    (M.polyOf msg claim).natDegree ≤ M.n - 1 := by
  rw [polyOf_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  exact (natDegree_C_mul_le _ _).trans (M.natDegree_basis hM i (Finset.mem_range.1 hi))

/-- `sumFun` of the polynomial is the weighted sum of its coordinates. -/
theorem sumFun_polyOf (msg : List F) (claim : F) :
    M.sumFun (M.polyOf msg claim) =
      ∑ i ∈ Finset.range M.n, M.weight i * M.coords msg claim i := by
  rw [polyOf_eq_sum, sumFun_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sumFun_C_mul, weight, mul_comm]

/-- The polynomial at `r` is its coordinates against the basis at `r`. -/
theorem eval_polyOf (msg : List F) (claim r : F) :
    (M.polyOf msg claim).eval r =
      ∑ i ∈ Finset.range M.n, M.coords msg claim i * (M.basis i).eval r := by
  rw [polyOf_eq_sum, eval_finsetSum]
  simp

/-- With an entry left out, the claim holds by construction. -/
theorem sumFun_polyOf_left (hM : M.WellFormed) {o : ℕ} (ho : M.left = some o)
    (msg : List F) (claim : F) :
    M.sumFun (M.polyOf msg claim) = claim := by
  obtain ⟨hon, hw⟩ := hM.left o ho
  rw [sumFun_polyOf]
  set S := ∑ j ∈ Finset.range M.n,
    (if j ≠ o then M.weight j * msg.getD (M.slot j) 0 else 0) with hSdef
  have hS : ((List.range M.n).filter (· ≠ o)).foldr
      (fun j s => M.weight j * msg.getD (M.slot j) 0 + s) 0 = S :=
    foldr_filter_eq_sum (fun j => M.weight j * msg.getD (M.slot j) 0) o M.n
  have key : ∀ i ∈ Finset.range M.n, M.weight i * M.coords msg claim i =
      (if i = o then claim - S else 0) +
        (if i ≠ o then M.weight i * msg.getD (M.slot i) 0 else 0) := by
    intro i _
    by_cases hio : i = o
    · rw [hio]
      simp only [coords, ho, ↓reduceIte, hS, ne_eq, not_true_eq_false, add_zero]
      rw [mul_div_cancel₀ _ hw]
    · simp [coords, ho, hio]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← hSdef,
    Finset.sum_ite_eq' (Finset.range M.n) o]
  simp [Finset.mem_range.2 hon]

end RoundModel

end ark_sc.refine
