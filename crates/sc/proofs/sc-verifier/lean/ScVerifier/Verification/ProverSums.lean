import ScVerifier.Verification.ProverModel

/-! # Sums of the round polynomial

The identities the completeness proof needs about one round, on tables as
functions: the round polynomial sums to the claim over `{0, 1}`, its value
at the challenge is the claim of the bound tables, and its degree is at
most the number of tables. -/

namespace ark_sc.refine

open Polynomial

variable {F : Type} [Field F]

/-- The pairs of a round enumerate `{0, …, 2 · half − 1}` once. -/
theorem vc_sum_pairs (o : Order) (half : ℕ) (h : ℕ → F) :
    ∑ k ∈ Finset.range half, (h (pairIdx o k half).1 + h (pairIdx o k half).2) =
      ∑ b ∈ Finset.range (2 * half), h b := by
  cases o with
  | LowFirst =>
    simp only [pairIdx]
    induction half with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
  | HighFirst =>
    simp only [pairIdx]
    rw [Finset.sum_add_distrib, two_mul, Finset.sum_range_add]
    simp only [add_comm _ half]

theorem vc_eval_prod (gs : List (ℕ → F)) (a b : ℕ) (x : F) :
    ((gs.map fun (g : ℕ → F) => C (g a) + X * C (g b - g a)).prod).eval x =
      (gs.map fun (g : ℕ → F) => g a + x * (g b - g a)).prod := by
  rw [eval_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  simp

/-- The round polynomial sums to the claim over `{0, 1}`. -/
theorem roundPolyOf_sum (o : Order) (half : ℕ) (gs : List (ℕ → F)) :
    (roundPolyOf o half gs).eval 0 + (roundPolyOf o half gs).eval 1 = tabSum (2 * half) gs := by
  unfold roundPolyOf tabSum
  rw [eval_finsetSum, eval_finsetSum, ← Finset.sum_add_distrib,
    ← vc_sum_pairs o half (fun b => (gs.map fun g => g b).prod)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [vc_eval_prod, zero_mul, add_zero, one_mul, add_sub_cancel]

/-- Its value at the challenge is the claim of the bound tables. -/
theorem roundPolyOf_eval (o : Order) (half : ℕ) (gs : List (ℕ → F)) (r : F) :
    (roundPolyOf o half gs).eval r = tabSum half (gs.map (foldTab o half r)) := by
  unfold roundPolyOf tabSum
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < half := Finset.mem_range.1 hk
  rw [vc_eval_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  simp [foldTab, hk']

/-- Its degree is at most the number of tables. -/
theorem natDegree_roundPolyOf (o : Order) (half : ℕ) (gs : List (ℕ → F)) :
    (roundPolyOf o half gs).natDegree ≤ gs.length := by
  unfold roundPolyOf
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    refine natDegree_mul_le.trans ?_
    have h1 : (C (g (pairIdx o k half).1) +
        X * C (g (pairIdx o k half).2 - g (pairIdx o k half).1)).natDegree ≤ 1 := by
      compute_degree
    omega

end ark_sc.refine
