import Subspace.Verification.Affine

/-! # `W_i(β_i) ≠ 0` is linear independence over GF(2)

The constructor `affine` rejects a basis when some `W_L(β_L)` is zero
(`affine_spec`). Here that test is identified with linear independence over
GF(2), stated with subset sums so that no `Algebra (ZMod 2)` instance is
needed:

* `Wpoly_eval_eq_zero_iff_mem_span`: if the earlier `W_L(β_L)` are nonzero,
  the roots of `W_i` are exactly the subset sums of `β_0, …, β_{i-1}`;
* `independent_iff_Wpoly_ne_zero`: no nonempty subset of `β_0, …, β_{n-1}`
  sums to zero iff every `W_L(β_L)`, `L < n`, is nonzero;
* `affine_spec_independent`: `affine_spec` restated with that condition. -/

namespace ArkTransforms.SubspaceModel
open Polynomial LinearCodes.NovelBasis
open scoped BigOperators

variable {E : Type} [Field E]

/-- `x` is a sum of some of `β 0, …, β (i-1)`: the GF(2)-span of the first
`i` vectors, without an `Algebra (ZMod 2)` instance. -/
def InSubsetSpan (β : ℕ → E) (i : ℕ) (x : E) : Prop :=
  ∃ S ⊆ Finset.range i, x = ∑ j ∈ S, β j

/-- No nonempty subset of `β 0, …, β (n-1)` sums to zero: linear independence
over GF(2). -/
def SubsetSumIndependent (β : ℕ → E) (n : ℕ) : Prop :=
  ∀ S ⊆ Finset.range n, ∑ j ∈ S, β j = 0 → S = ∅

theorem SubsetSumIndependent.mono {β : ℕ → E} {m n : ℕ} (h : SubsetSumIndependent β n)
    (hmn : m ≤ n) : SubsetSumIndependent β m :=
  fun S hS hz => h S (hS.trans (Finset.range_subset_range.mpr hmn)) hz

theorem erase_subset_range {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.range (n + 1)) :
    S.erase n ⊆ Finset.range n := by
  intro j hj
  rw [Finset.mem_erase] at hj
  have := Finset.mem_range.mp (hS hj.2)
  exact Finset.mem_range.mpr (by omega)

theorem sum_split_top (β : ℕ → E) (S : Finset ℕ) (n : ℕ) :
    ∑ j ∈ S, β j = (if n ∈ S then β n else 0) + ∑ j ∈ S.erase n, β j := by
  by_cases hn : n ∈ S
  · rw [if_pos hn, Finset.add_sum_erase S β hn]
  · rw [if_neg hn, Finset.erase_eq_of_notMem hn, zero_add]

section CharTwo
variable [CharP E 2]

theorem Wpoly_eval_finset_sum (β : ℕ → E) (N : ℕ) (S : Finset ℕ) (f : ℕ → E) :
    (Wpoly β N).eval (∑ j ∈ S, f j) = ∑ j ∈ S, (Wpoly β N).eval (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Wpoly_eval_add, ih]

/-- `W_i` vanishes on the span of the first `i` vectors. -/
theorem Wpoly_eval_subset_sum (β : ℕ → E) (i : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range i) : (Wpoly β i).eval (∑ j ∈ S, β j) = 0 := by
  rw [Wpoly_eval_finset_sum]
  exact Finset.sum_eq_zero fun j hj => Wpoly_eval_lower β i j (Finset.mem_range.mp (hS hj))

/-- `W_n` on a sum of the first `n + 1` vectors reads whether `β n` is in it. -/
theorem Wpoly_eval_subset_sum_top (β : ℕ → E) (n : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (n + 1)) :
    (Wpoly β n).eval (∑ j ∈ S, β j) = if n ∈ S then (Wpoly β n).eval (β n) else 0 := by
  rw [sum_split_top β S n, Wpoly_eval_add, Wpoly_eval_subset_sum β n _ (erase_subset_range hS),
    add_zero]
  split_ifs <;> simp

/-- Under the nonvanishing hypotheses, distinct subsets of the first `n`
vectors have distinct sums. -/
theorem subset_sum_injective (β : ℕ → E) (n : ℕ) (h : ∀ L < n, (Wpoly β L).eval (β L) ≠ 0)
    (S : Finset ℕ) (hS : S ⊆ Finset.range n) (T : Finset ℕ) (hT : T ⊆ Finset.range n)
    (hsum : ∑ j ∈ S, β j = ∑ j ∈ T, β j) : S = T := by
  induction n generalizing S T with
  | zero =>
    rw [Finset.range_zero, Finset.subset_empty] at hS hT
    rw [hS, hT]
  | succ n ih =>
    have hW := h n (by omega)
    have hmem : n ∈ S ↔ n ∈ T := by
      have he := congrArg (fun x => (Wpoly β n).eval x) hsum
      simp only [Wpoly_eval_subset_sum_top β n S hS, Wpoly_eval_subset_sum_top β n T hT] at he
      by_cases hs : n ∈ S <;> by_cases ht : n ∈ T
      · exact iff_of_true hs ht
      · rw [if_pos hs, if_neg ht] at he; exact absurd he hW
      · rw [if_neg hs, if_pos ht] at he; exact absurd he.symm hW
      · exact iff_of_false hs ht
    have herase : S.erase n = T.erase n := by
      refine ih (fun L hL => h L (by omega)) _ (erase_subset_range hS) _ (erase_subset_range hT) ?_
      rw [sum_split_top β S n, sum_split_top β T n] at hsum
      have hite : (if n ∈ S then β n else 0) = (if n ∈ T then β n else 0) := by
        simp only [hmem]
      rw [hite] at hsum
      exact add_left_cancel hsum
    ext j
    by_cases hj : j = n
    · subst hj; exact hmem
    · have := congrArg (j ∈ ·) herase
      simpa [Finset.mem_erase, hj] using this

/-- (1) If `W_L(β_L) ≠ 0` for every `L < i`, the roots of `W_i` are exactly the
sums of subsets of `β 0, …, β (i-1)`. -/
theorem Wpoly_eval_eq_zero_iff_mem_span (β : ℕ → E) (i : ℕ)
    (h : ∀ L < i, (Wpoly β L).eval (β L) ≠ 0) (x : E) :
    (Wpoly β i).eval x = 0 ↔ InSubsetSpan β i x := by
  classical
  constructor
  · intro hx
    by_contra hne
    let Z := (Finset.range i).powerset.image (fun S => ∑ j ∈ S, β j)
    have hZ : Z.card = 2 ^ i := by
      rw [Finset.card_image_of_injOn, Finset.card_powerset, Finset.card_range]
      intro S hS T hT hST
      exact subset_sum_injective β i h S (Finset.mem_powerset.mp hS) T
        (Finset.mem_powerset.mp hT) hST
    have hxZ : x ∉ Z := by
      intro hxZ
      obtain ⟨S, hS, hSx⟩ := Finset.mem_image.mp hxZ
      exact hne ⟨S, Finset.mem_powerset.mp hS, hSx.symm⟩
    have hne0 : Wpoly β i ≠ 0 := (Wpoly_monic_degree β i).monic.ne_zero
    have hcard := card_le_degree_of_subset_roots (p := Wpoly β i) (Z := insert x Z) (by
      intro z hz
      rw [mem_roots hne0, IsRoot.def]
      rcases Finset.mem_insert.mp (Finset.mem_val.mp hz) with rfl | hz
      · exact hx
      · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hz
        exact Wpoly_eval_subset_sum β i S (Finset.mem_powerset.mp hS))
    rw [Finset.card_insert_of_notMem hxZ, hZ, Wpoly_natDegree] at hcard
    omega
  · rintro ⟨S, hS, rfl⟩
    exact Wpoly_eval_subset_sum β i S hS

/-- (2) The first `n` vectors are linearly independent over GF(2) iff every
`W_L(β_L)`, `L < n`, is nonzero. -/
theorem independent_iff_Wpoly_ne_zero (β : ℕ → E) (n : ℕ) :
    SubsetSumIndependent β n ↔ ∀ L < n, (Wpoly β L).eval (β L) ≠ 0 := by
  classical
  constructor
  · intro hind
    induction n with
    | zero => intro L hL; omega
    | succ n ih =>
      have hn := ih (hind.mono (by omega))
      intro L hL hz
      by_cases hLn : L < n
      · exact hn L hLn hz
      · have hL : L = n := by omega
        subst hL
        obtain ⟨S, hS, hx⟩ := (Wpoly_eval_eq_zero_iff_mem_span β L hn (β L)).mp hz
        have hLS : L ∉ S := fun hm => by simpa using hS hm
        have hsub : insert L S ⊆ Finset.range (L + 1) := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · simp
          · have := Finset.mem_range.mp (hS hj); exact Finset.mem_range.mpr (by omega)
        have hsum : ∑ j ∈ insert L S, β j = 0 := by
          rw [Finset.sum_insert hLS, ← hx, CharTwo.add_self_eq_zero]
        exact Finset.insert_ne_empty L S (hind _ hsub hsum)
  · intro h S hS hz
    exact subset_sum_injective β n h S hS ∅ (Finset.empty_subset _) (by simpa using hz)

end CharTwo

/-- (4) The powers `1, x, …, x^(n-1)` are linearly independent over GF(2)
when `n` is at most the degree of the minimal polynomial of `x` over GF(2).
Any `Algebra (ZMod 2) E` works; with `CharP E 2` Mathlib provides one. -/
theorem monomial_independent [Algebra (ZMod 2) E] (x : E) (n : ℕ)
    (hn : n ≤ (minpoly (ZMod 2) x).natDegree) :
    SubsetSumIndependent (fun j => x ^ j) n := by
  classical
  intro S hS hz
  by_contra hne
  obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  let p : (ZMod 2)[X] := ∑ j ∈ S, X ^ j
  have hcoeff : ∀ k, p.coeff k = if k ∈ S then 1 else 0 := by
    intro k
    simp only [p, finsetSum_coeff, coeff_X_pow]
    simp [Finset.sum_ite_eq, eq_comm]
  have hp0 : p ≠ 0 := by
    intro h0
    have := hcoeff j0
    rw [h0, if_pos hj0] at this
    exact one_ne_zero this.symm
  have hroot : aeval x p = 0 := by
    simp only [p, map_sum, aeval_X_pow]
    exact hz
  have hlt : p.natDegree ≤ n - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoeff, if_neg]
    intro hm
    have := Finset.mem_range.mp (hS hm)
    omega
  have hpos : 0 < n := by
    have := Finset.mem_range.mp (hS hj0); omega
  have hdeg := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero (ZMod 2) x hp0 hroot)
  omega

end ArkTransforms.SubspaceModel

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

namespace ark_transforms.refine
open ArkTransforms.SubspaceModel LinearCodes.NovelBasis Polynomial

variable {E : Type} [Field E]

/-- (3) `affine_spec` with `W_L(β_L) ≠ 0` replaced by linear independence
over GF(2): below `usize::BITS` vectors, `affine` returns `Err(Basis)` with a
GF(2)-dependent basis and `Ok(s)`, `s` well formed, with an independent one. -/
theorem affine_spec_independent [CharP E 2] (inst : ark_interop.FieldElement E) (hf : LawfulField inst)
    (basis : Slice E) (offset : E) :
    subspace.Subspace.affine inst basis offset ⦃ r =>
      (System.Platform.numBits ≤ basis.val.length ∧
        r = core.result.Result.Err Error.TooLarge) ∨
      (basis.val.length < System.Platform.numBits ∧
        ((r = core.result.Result.Err Error.Basis ∧
            ¬ SubsetSumIndependent (fn basis) basis.val.length) ∨
          ∃ s, r = core.result.Result.Ok s ∧ WF s (fn basis) offset basis.val.length ∧
            SubsetSumIndependent (fn basis) basis.val.length)) ⦄ := by
  refine WP.spec_mono (affine_spec inst hf basis offset) ?_
  intro r hr
  rcases hr with h | ⟨hlen, ⟨hr, L, hL, hz⟩ | ⟨s, hr, wf, hne⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨hlen, Or.inl ⟨hr, fun hi =>
      (independent_iff_Wpoly_ne_zero _ _).mp hi L hL hz⟩⟩
  · exact Or.inr ⟨hlen, Or.inr ⟨s, hr, wf, (independent_iff_Wpoly_ne_zero _ _).mpr hne⟩⟩

end ark_transforms.refine
