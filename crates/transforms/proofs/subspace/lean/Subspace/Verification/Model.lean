import LinearCodes.NovelBasisFFT

/-! # The layers of the additive transform, as mathematics

No extracted code here. `IsLayer` is the effect of one layer of butterflies on
an array; `layers_encode` says that running the layers from the largest block
to the smallest turns the coefficients of a polynomial in the basis of Lin,
Chung and Han into its values on the affine subspace, which is
`LinearCodes.NovelBasis.encode` of z-lean. -/

namespace ArkTransforms.SubspaceModel
open Polynomial LinearCodes.NovelBasis
open scoped BigOperators

variable {F : Type} [Field F]

/-- The point with index `i`: bit `s` of `i` chooses `β s`, for `s < m`. -/
def pt (β : ℕ → F) (offset : F) (m i : ℕ) : F :=
  offset + ∑ s ∈ Finset.range m, if i.testBit s then β s else 0

/-- The product of the normalized polynomials `What β (L + t)` over the set
bits `t < k` of `h`. -/
noncomputable def hb (β : ℕ → F) (L k h : ℕ) : F[X] :=
  ∏ t ∈ Finset.range k, if h.testBit t then What β (L + t) else 1

theorem hb_even (β : ℕ → F) (L k h : ℕ) :
    hb β L (k + 1) (2 * h) = hb β (L + 1) k h := by
  unfold hb
  rw [Finset.prod_range_succ']
  have h0 : (2 * h).testBit 0 = false := by simp [Nat.testBit_zero]
  simp only [h0, Bool.false_eq_true, ite_false, mul_one]
  refine Finset.prod_congr rfl (fun t _ => ?_)
  have ht : (2 * h).testBit (t + 1) = h.testBit t := by
    rw [Nat.testBit_succ]; congr 1; omega
  rw [ht, show L + (t + 1) = L + 1 + t by omega]

theorem hb_odd (β : ℕ → F) (L k h : ℕ) :
    hb β L (k + 1) (2 * h + 1) = What β L * hb β (L + 1) k h := by
  unfold hb
  rw [Finset.prod_range_succ']
  have h0 : (2 * h + 1).testBit 0 = true := by simp [Nat.testBit_zero]
  simp only [h0, ite_true, Nat.add_zero]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl (fun t _ => ?_)
  have ht : (2 * h + 1).testBit (t + 1) = h.testBit t := by
    rw [Nat.testBit_succ]; congr 1; omega
  rw [ht, show L + (t + 1) = L + 1 + t by omega]

theorem hb_zero_eq_basis (β : ℕ → F) (m h : ℕ) : hb β 0 m h = basis β m h := by
  unfold hb basis
  rw [Finset.prod_filter]
  simp

theorem sum_range_two_mul (n : ℕ) (f : ℕ → F) :
    ∑ h ∈ Finset.range (2 * n), f h = ∑ h ∈ Finset.range n, (f (2 * h) + f (2 * h + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

theorem testBit_odd (q k : ℕ) :
    (2 * q + 1).testBit k = (decide (k = 0) || (2 * q).testBit k) := by
  cases k with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    simp only [Nat.testBit_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
      Bool.false_or]
    congr 1; omega

/-- Setting bit `L` of the index adds `β L` to the point. -/
theorem pt_odd (β : ℕ → F) (offset : F) (m L q : ℕ) (hL : L < m) :
    pt β offset m (2 ^ L * (2 * q + 1)) = pt β offset m (2 ^ L * (2 * q)) + β L := by
  unfold pt
  have hterm : ∀ s ∈ Finset.range m,
      (if (2 ^ L * (2 * q + 1)).testBit s then β s else 0) =
        (if (2 ^ L * (2 * q)).testBit s then β s else 0) + (if s = L then β L else 0) := by
    intro s _
    rw [Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, testBit_odd]
    by_cases hs : s = L
    · subst hs
      simp [Nat.testBit_zero]
    · by_cases hge : s ≥ L
      · have : s - L ≠ 0 := by omega
        simp [hs, this]
      · simp [hs, hge]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range m) L]
  simp [hL, add_assoc]

section CharTwo
variable [CharP F 2]

theorem What_eval_shift (β : ℕ → F) (j L : ℕ) (hL : L < j) (x : F) :
    (What β j).eval (x + β L) = (What β j).eval x := by
  rw [What_eval_add, What_eval_lower β j L hL, add_zero]

theorem hb_eval_shift (β : ℕ → F) (L k h : ℕ) (x : F) :
    (hb β (L + 1) k h).eval (x + β L) = (hb β (L + 1) k h).eval x := by
  unfold hb
  rw [eval_prod, eval_prod]
  refine Finset.prod_congr rfl (fun t _ => ?_)
  split
  · exact What_eval_shift β (L + 1 + t) L (by omega) x
  · simp

/-- `What β L` at a point of the subspace: the image of the offset plus the
images of the basis elements `β s`, `L ≤ s`, picked by the bits of the index. -/
theorem What_eval_pt (β : ℕ → F) (offset : F) (m L i : ℕ) (hL : L ≤ m) :
    (What β L).eval (pt β offset m i) =
      (What β L).eval offset +
        ∑ s ∈ Finset.Ico L m, if i.testBit s then (What β L).eval (β s) else 0 := by
  have h0 : (What β L).eval 0 = 0 := by
    have := What_eval_add β L 0 0
    rw [add_zero] at this
    linear_combination -this
  have hsum : ∀ k, (What β L).eval (offset + ∑ s ∈ Finset.range k, if i.testBit s then β s else 0) =
      (What β L).eval offset +
        ∑ s ∈ Finset.range k, if i.testBit s then (What β L).eval (β s) else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, What_eval_add, ih, add_assoc]
      congr 2
      split <;> simp [h0]
  unfold pt
  rw [hsum, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le L) hL]
  have hz : ∑ s ∈ Finset.Ico 0 L, (if i.testBit s then (What β L).eval (β s) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun s hs => ?_)
    rw [What_eval_lower β L s (by simpa using hs)]
    simp
  rw [hz, zero_add]

/-- `g` is `f` after one layer: in block `q < B` of `2 * H` entries with
twiddle `t q`, the pair `(u, v)` at offsets `j` and `H + j` becomes
`(u + t·v, u + t·v + v)`. -/
def IsLayer (H B : ℕ) (t : ℕ → F) (f g : ℕ → F) : Prop :=
  ∀ q < B, ∀ j < H,
    g (2 * H * q + j) = f (2 * H * q + j) + t q * f (2 * H * q + H + j) ∧
    g (2 * H * q + H + j) =
      f (2 * H * q + j) + t q * f (2 * H * q + H + j) + f (2 * H * q + H + j)

/-- The array after the layers `L, L + 1, …, L + k - 1` have run: in the
block `q` of `2 ^ L` entries, entry `j` is the coefficient of basis polynomial
`j` of the restriction of the input polynomial to that block's coset. -/
def Inv (β : ℕ → F) (offset : F) (c : ℕ → F) (L k : ℕ) (D : ℕ → F) : Prop :=
  ∀ q < 2 ^ k, ∀ j < 2 ^ L,
    D (2 ^ L * q + j) =
      ∑ h ∈ Finset.range (2 ^ k),
        c (2 ^ L * h + j) * (hb β L k h).eval (pt β offset (L + k) (2 ^ L * q))

theorem inv_step (β : ℕ → F) (offset : F) (c : ℕ → F) (L k : ℕ) (D D' : ℕ → F)
    (hind : (Wpoly β L).eval (β L) ≠ 0)
    (hI : Inv β offset c (L + 1) k D)
    (hS : IsLayer (2 ^ L) (2 ^ k)
      (fun q => (What β L).eval (pt β offset (L + 1 + k) (2 ^ (L + 1) * q))) D D') :
    Inv β offset c L (k + 1) D' := by
  intro q hq j hj
  have hm : L + (k + 1) = L + 1 + k := by omega
  have hp : (2 : ℕ) ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
  have hj' : j < 2 ^ (L + 1) := by omega
  have hj'' : 2 ^ L + j < 2 ^ (L + 1) := by omega
  rw [show (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ]; ring, sum_range_two_mul, hm]
  simp only [hb_even, hb_odd, eval_mul]
  obtain ⟨q', rfl | rfl⟩ := Nat.even_or_odd' q
  · have hq' : q' < 2 ^ k := by rw [pow_succ] at hq; omega
    have h1 := (hS q' hq' j hj).1
    have hu := hI q' hq' j hj'
    have hv := hI q' hq' (2 ^ L + j) hj''
    rw [show 2 ^ L * (2 * q') + j = 2 * 2 ^ L * q' + j by ring, h1,
      show 2 * 2 ^ L * q' + j = 2 ^ (L + 1) * q' + j by rw [hp],
      show 2 * 2 ^ L * q' + 2 ^ L + j = 2 ^ (L + 1) * q' + (2 ^ L + j) by rw [hp]; ring,
      hu, hv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [show 2 ^ L * (2 * h) + j = 2 ^ (L + 1) * h + j by rw [hp]; ring,
      show 2 ^ L * (2 * h + 1) + j = 2 ^ (L + 1) * h + (2 ^ L + j) by rw [hp]; ring,
      show 2 ^ L * (2 * q') = 2 ^ (L + 1) * q' by rw [hp]; ring]
    beta_reduce
    ring
  · have hq' : q' < 2 ^ k := by rw [pow_succ] at hq; omega
    have h2 := (hS q' hq' j hj).2
    have hu := hI q' hq' j hj'
    have hv := hI q' hq' (2 ^ L + j) hj''
    have hpt := pt_odd β offset (L + 1 + k) L q' (by omega)
    rw [show 2 ^ L * (2 * q' + 1) + j = 2 * 2 ^ L * q' + 2 ^ L + j by ring, h2,
      show 2 * 2 ^ L * q' + j = 2 ^ (L + 1) * q' + j by rw [hp],
      show 2 * 2 ^ L * q' + 2 ^ L + j = 2 ^ (L + 1) * q' + (2 ^ L + j) by rw [hp]; ring,
      hu, hv, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hpt]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [hb_eval_shift, butterfly_shift β L _ hind,
      show 2 ^ L * (2 * h) + j = 2 ^ (L + 1) * h + j by rw [hp]; ring,
      show 2 ^ L * (2 * h + 1) + j = 2 ^ (L + 1) * h + (2 ^ L + j) by rw [hp]; ring,
      show 2 ^ L * (2 * q') = 2 ^ (L + 1) * q' by rw [hp]; ring]
    beta_reduce
    ring

/-- Running the layers `m - 1, …, 0` on the coefficients `c` gives the
novel-basis encoding of `c` at every point of the subspace. `D L` is the array
before layer `L - 1` runs, so `D m` is the input and `D 0` the output. -/
theorem layers_encode (β : ℕ → F) (offset : F) (m : ℕ) (c : ℕ → F) (D : ℕ → ℕ → F)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0)
    (h0 : ∀ i < 2 ^ m, D m i = c i)
    (hstep : ∀ L < m, IsLayer (2 ^ L) (2 ^ (m - L - 1))
      (fun q => (What β L).eval (pt β offset m (2 ^ (L + 1) * q))) (D (L + 1)) (D L))
    (i : Fin (2 ^ m)) :
    D 0 i = encode β m (2 ^ m) (2 ^ m) (fun x => pt β offset m x) (fun h => c h) i := by
  have key : ∀ k ≤ m, Inv β offset c (m - k) k (D (m - k)) := by
    intro k
    induction k with
    | zero =>
      intro _ q hq j hj
      have : q = 0 := by simpa using hq
      subst this
      simp [hb, h0 j (by simpa using hj)]
    | succ k ih =>
      intro hk
      have hL : m - (k + 1) < m := by omega
      have hI := ih (by omega)
      have e1 : m - k = m - (k + 1) + 1 := by omega
      have e2 : m - (m - (k + 1)) - 1 = k := by omega
      have e3 : m - (k + 1) + 1 + k = m := by omega
      have hS := hstep (m - (k + 1)) hL
      rw [e2] at hS
      rw [e1] at hI
      refine inv_step β offset c (m - (k + 1)) k _ _ (hind _ hL) hI ?_
      rw [e3]; exact hS
  have hfin := key m (le_refl m) i.val i.isLt 0 (by simp)
  simp only [Nat.sub_self, pow_zero, one_mul, add_zero, zero_add] at hfin
  rw [hfin, encode, ← Fin.sum_univ_eq_sum_range (fun h => c h * (hb β 0 m h).eval (pt β offset m i))]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [hb_zero_eq_basis]

end CharTwo
end ArkTransforms.SubspaceModel
