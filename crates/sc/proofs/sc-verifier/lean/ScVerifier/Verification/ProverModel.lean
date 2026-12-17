import ScVerifier.Verification.Sumcheck

/-! # The mathematics of the in-memory prover

`Vsbw` proves `∑_{x ∈ {0,1}^n} ∏_t f_t(x)` for tables `f_t` of size `2^n`
(shorter tables padded with zeros). Each round it sends the polynomial
`∑_k ∏_t (lo_{t,k} + X (hi_{t,k} − lo_{t,k}))` over the pairs `(lo, hi)` of
its tables, then binds the first variable of every table to the challenge.

This file states that procedure on tables as functions `ℕ → F` (zero past
the end), and ties it to z-lean's honest prover for the polynomial
`prodPoly o n fs = ∏_t mle_t`, where `mle_t` is the multilinear extension
of table `t`: variable `i` reads bit `i` of the index for `LowFirst` and bit
`n − 1 − i` for `HighFirst`, the first variable the prover binds being
variable `0` in both. -/

namespace ark_sc.refine

open Polynomial

variable {F : Type} [Field F]

/-- Entry `i` of a table, zero past its end. -/
def tab (f : List F) (i : ℕ) : F := f.getD i 0

/-- The indices of pair `k` of a table of logical size `2 · half` (Rust
`pair`). -/
def pairIdx : Order → ℕ → ℕ → ℕ × ℕ
  | .LowFirst, k, _ => (2 * k, 2 * k + 1)
  | .HighFirst, k, half => (k, k + half)

/-- Binds the first variable of a table of logical size `2 · half` to `r`. -/
def foldTab (o : Order) (half : ℕ) (r : F) (g : ℕ → F) : ℕ → F :=
  fun k =>
    if k < half then g (pairIdx o k half).1 + r * (g (pairIdx o k half).2 - g (pairIdx o k half).1)
    else 0

/-- The round polynomial of tables of logical size `2 · half`. -/
noncomputable def roundPolyOf (o : Order) (half : ℕ) (gs : List (ℕ → F)) : F[X] :=
  ∑ k ∈ Finset.range half,
    (gs.map fun g => C (g (pairIdx o k half).1) +
      X * C (g (pairIdx o k half).2 - g (pairIdx o k half).1)).prod

/-- The tables after binding the first `j` variables of `n` to `r 0, …, r (j-1)`. -/
def boundTabs (o : Order) (n : ℕ) (gs : List (ℕ → F)) (r : ℕ → F) : ℕ → List (ℕ → F)
  | 0 => gs
  | j + 1 => (boundTabs o n gs r j).map (foldTab o (2 ^ (n - j - 1)) (r j))

/-- The sum of the product of the tables over their first `size` entries:
the claim the prover's round answers. -/
def tabSum (size : ℕ) (gs : List (ℕ → F)) : F :=
  ∑ b ∈ Finset.range size, (gs.map fun g => g b).prod

/-- The bit of the index that variable `i` of `n` reads. -/
def bitPos : Order → ℕ → ℕ → ℕ
  | .LowFirst, _, i => i
  | .HighFirst, n, i => n - 1 - i

/-- The multilinear extension of a table of size `2^n`. -/
noncomputable def mle (o : Order) (n : ℕ) (f : List F) : MvPolynomial (Fin n) F :=
  ∑ b ∈ Finset.range (2 ^ n), MvPolynomial.C (tab f b) *
    ∏ i : Fin n, if b.testBit (bitPos o n i) then MvPolynomial.X i else 1 - MvPolynomial.X i

/-- The product of the multilinear extensions, as z-lean's polynomial. -/
noncomputable def prodPoly (o : Order) (n : ℕ) (fs : List (List F)) : CPoly.CMvPolynomial n F :=
  CPoly.toCMvPolynomial (fs.map (mle o n)).prod

/-- A challenge vector as a function on `ℕ` (zero past `n`). -/
def chalFn {n : ℕ} (r : Fin n → F) (k : ℕ) : F := if h : k < n then r ⟨k, h⟩ else 0


/-! ### Helpers: the multilinear extensions evaluated pointwise -/

/-- `mle o n f` evaluated at `x` along `φ`, written out. -/
noncomputable def pmE (o : Order) (n : ℕ) (f : List F) {R : Type} [CommRing R] (φ : F →+* R)
    (x : Fin n → R) : R :=
  ∑ b ∈ Finset.range (2 ^ n), φ (tab f b) *
    ∏ i : Fin n, if b.testBit (bitPos o n i) then x i else 1 - x i

theorem pm_eval₂Hom_mle (o : Order) (n : ℕ) (f : List F) {R : Type} [CommRing R] (φ : F →+* R)
    (x : Fin n → R) : MvPolynomial.eval₂Hom φ x (mle o n f) = pmE o n f φ x := by
  simp only [mle, pmE, map_sum, map_mul, map_prod, MvPolynomial.eval₂Hom_C]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp

theorem pm_affine (o : Order) (n : ℕ) (f : List F) {R : Type} [CommRing R] (φ : F →+* R)
    (x : Fin n → R) (j : Fin n) (y : R) :
    pmE o n f φ (Function.update x j y) = pmE o n f φ (Function.update x j 0) +
      y * (pmE o n f φ (Function.update x j 1) - pmE o n f φ (Function.update x j 0)) := by
  have key : ∀ (b : ℕ) (z : R),
      (∏ i : Fin n, if b.testBit (bitPos o n i) then Function.update x j z i
        else 1 - Function.update x j z i) =
      (if b.testBit (bitPos o n j) then z else 1 - z) *
        ∏ i ∈ Finset.univ.erase j, (if b.testBit (bitPos o n i) then x i else 1 - x i) := by
    intro b z
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · apply Finset.prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [pmE, key]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> ring

theorem pm_map (o : Order) (n : ℕ) (f : List F) {R S : Type} [CommRing R] [CommRing S]
    (φ : F →+* R) (ψ : R →+* S) (x : Fin n → R) :
    ψ (pmE o n f φ x) = pmE o n f (ψ.comp φ) (fun i => ψ (x i)) := by
  simp only [pmE, map_sum, map_mul, map_prod, RingHom.comp_apply]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp

theorem pm_bitPos_surj (o : Order) {n p : ℕ} (hp : p < n) : ∃ i : Fin n, bitPos o n i = p := by
  cases o
  · exact ⟨⟨p, hp⟩, rfl⟩
  · exact ⟨⟨n - 1 - p, by omega⟩, by simp only [bitPos]; omega⟩

theorem pm_point_bits (o : Order) (n : ℕ) (f : List F) {k : ℕ} (hk : k < 2 ^ n) :
    pmE o n f (RingHom.id F) (fun i => if k.testBit (bitPos o n i) then 1 else 0) = tab f k := by
  unfold pmE
  rw [Finset.sum_eq_single k]
  · rw [Finset.prod_eq_one, mul_one]
    · rfl
    · intro i _
      split_ifs <;> simp_all
  · intro b hb hbk
    rw [Finset.mem_range] at hb
    obtain ⟨p, hp⟩ : ∃ p, b.testBit p ≠ k.testBit p := by
      by_contra h
      push Not at h
      exact hbk (Nat.eq_of_testBit_eq h)
    have hpn : p < n := by
      by_contra h
      push Not at h
      have h2 : 2 ^ n ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) h
      exact hp (by rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)])
    obtain ⟨i, hi⟩ := pm_bitPos_surj o hpn
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    rw [hi]
    cases h1 : b.testBit p <;> cases h2 : k.testBit p <;> simp_all
  · intro h
    exact absurd (Finset.mem_range.mpr hk) h

/-- The bit of the index of a table bound in its first `j` variables that
variable `i ≥ j` reads. -/
def pmStage : Order → ℕ → ℕ → ℕ → ℕ
  | .LowFirst, _, j, i => i - j
  | .HighFirst, n, _, i => n - 1 - i

/-- The point at which entry `k` of a table bound in its first `j` variables
evaluates the extension. -/
def pmPt (o : Order) (n j : ℕ) (r : ℕ → F) (k : ℕ) : Fin n → F :=
  fun i => if i.val < j then r i.val else if k.testBit (pmStage o n j i.val) then 1 else 0

theorem pm_tb_double (k p : ℕ) : (2 * k).testBit (p + 1) = k.testBit p := by
  rw [Nat.testBit_succ]; congr 1; omega

theorem pm_tb_double_one (k p : ℕ) : (2 * k + 1).testBit (p + 1) = k.testBit p := by
  rw [Nat.testBit_succ]; congr 1; omega

theorem pm_pt_pair (o : Order) {n j : ℕ} (hj : j < n) (r : ℕ → F) {k : ℕ}
    (hk : k < 2 ^ (n - j - 1)) :
    pmPt o n j r (pairIdx o k (2 ^ (n - j - 1))).1 =
        Function.update (pmPt o n (j + 1) r k) ⟨j, hj⟩ 0 ∧
      pmPt o n j r (pairIdx o k (2 ^ (n - j - 1))).2 =
        Function.update (pmPt o n (j + 1) r k) ⟨j, hj⟩ 1 := by
  have hk' : k < 2 ^ (n - 1 - j) := by rwa [show n - 1 - j = n - j - 1 by omega]
  cases o
  · simp only [pairIdx]
    constructor <;> funext i <;> rcases lt_trichotomy i.val j with h | h | h
    · simp [pmPt, Fin.ext_iff, h, show i.val < j + 1 by omega,
        show i.val ≠ j by omega]
    · simp [pmPt, Function.update_apply, Fin.ext_iff, h, pmStage]
    · obtain ⟨p, hp⟩ : ∃ p, i.val - j = p + 1 := ⟨i.val - j - 1, by omega⟩
      simp [pmPt, Fin.ext_iff, show ¬ i.val < j by omega,
        show i.val ≠ j by omega, show ¬ i.val < j + 1 by omega, pmStage, hp, pm_tb_double,
        show i.val - (j + 1) = p by omega]
    · simp [pmPt, Fin.ext_iff, h, show i.val < j + 1 by omega,
        show i.val ≠ j by omega]
    · simp [pmPt, Function.update_apply, Fin.ext_iff, h, pmStage]
    · obtain ⟨p, hp⟩ : ∃ p, i.val - j = p + 1 := ⟨i.val - j - 1, by omega⟩
      simp [pmPt, Fin.ext_iff, show ¬ i.val < j by omega,
        show i.val ≠ j by omega, show ¬ i.val < j + 1 by omega, pmStage, hp, pm_tb_double_one,
        show i.val - (j + 1) = p by omega]
  · simp only [pairIdx]
    rw [show n - j - 1 = n - 1 - j by omega]
    constructor <;> funext i <;> rcases lt_trichotomy i.val j with h | h | h
    · simp [pmPt, Fin.ext_iff, h, show i.val < j + 1 by omega,
        show i.val ≠ j by omega]
    · simp [pmPt, Function.update_apply, Fin.ext_iff, h, pmStage, Nat.testBit_eq_false_of_lt hk']
    · simp [pmPt, Fin.ext_iff, show ¬ i.val < j by omega,
        show i.val ≠ j by omega, show ¬ i.val < j + 1 by omega, pmStage]
      split_ifs <;> simp_all
    · simp [pmPt, Fin.ext_iff, h, show i.val < j + 1 by omega,
        show i.val ≠ j by omega]
    · simp [pmPt, Function.update_apply, Fin.ext_iff, h, pmStage, Nat.add_comm k,
        Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hk']
    · simp [pmPt, Fin.ext_iff, show ¬ i.val < j by omega,
        show i.val ≠ j by omega, show ¬ i.val < j + 1 by omega, pmStage, Nat.add_comm k,
        Nat.testBit_two_pow_add_gt (show n - 1 - i.val < n - 1 - j by omega)]
      split_ifs <;> simp_all

/-- The bound tables are the extensions evaluated at the challenges and the
bits of the remaining index. -/
theorem pm_boundTabs (o : Order) (n : ℕ) (fs : List (List F))
    (hfs : ∀ f ∈ fs, f.length ≤ 2 ^ n) (r : ℕ → F) :
    ∀ j, j ≤ n → boundTabs o n (fs.map tab) r j =
      fs.map (fun f k => if k < 2 ^ (n - j) then pmE o n f (RingHom.id F) (pmPt o n j r k) else 0)
  | 0, _ => by
    simp only [boundTabs, List.map_inj_left]
    intro f hf
    funext k
    split_ifs with hk
    · rw [Nat.sub_zero] at hk
      rw [← pm_point_bits o n f hk]
      congr 1
      funext i
      cases o <;> simp [pmPt, pmStage, bitPos] <;> split_ifs <;> simp_all
    · rw [Nat.sub_zero] at hk
      unfold tab
      rw [List.getD_eq_default]
      have := hfs f hf
      omega
  | j + 1, hj => by
    rw [boundTabs, pm_boundTabs o n fs hfs r j (by omega), List.map_map, List.map_inj_left]
    intro f _
    funext k
    simp only [Function.comp, foldTab]
    have hn : n - j - 1 = n - (j + 1) := by omega
    have hpow : 2 ^ (n - j) = 2 * 2 ^ (n - j - 1) := by
      rw [← pow_succ']; congr 1; omega
    by_cases hk : k < 2 ^ (n - j - 1)
    · have hk2 : k < 2 ^ (n - (j + 1)) := hn ▸ hk
      simp only [hk, hk2, ↓reduceIte]
      obtain ⟨h1, h2⟩ := pm_pt_pair o (show j < n by omega) r hk
      have hp1 : (pairIdx o k (2 ^ (n - j - 1))).1 < 2 ^ (n - j) := by
        rw [hpow]; cases o <;> simp only [pairIdx] <;> omega
      have hp2 : (pairIdx o k (2 ^ (n - j - 1))).2 < 2 ^ (n - j) := by
        rw [hpow]; cases o <;> simp only [pairIdx] <;> omega
      simp only [hp1, hp2, ↓reduceIte]
      rw [h1, h2]
      have hx : pmPt o n (j + 1) r k =
          Function.update (pmPt o n (j + 1) r k) ⟨j, by omega⟩ (r j) := by
        rw [eq_comm]
        convert Function.update_eq_self (⟨j, by omega⟩ : Fin n) (pmPt o n (j + 1) r k) using 2
        simp [pmPt]
      conv_rhs => rw [hx, pm_affine]
    · have hk2 : ¬ k < 2 ^ (n - (j + 1)) := hn ▸ hk
      simp only [hk, hk2, ↓reduceIte]

theorem pm_eval_prodPoly (o : Order) (n : ℕ) (fs : List (List F)) (y : Fin n → F) :
    CPoly.CMvPolynomial.eval y (prodPoly o n fs) =
      (fs.map fun f => pmE o n f (RingHom.id F) y).prod := by
  rw [CPoly.eval_equiv, prodPoly, CPoly.fromCMvPolynomial_toCMvPolynomial]
  show MvPolynomial.eval₂Hom (RingHom.id F) y _ = _
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro f _
  exact pm_eval₂Hom_mle o n f _ y

theorem pm_E_upd_C (o : Order) {n : ℕ} (f : List F) (y : Fin n → F) (j : Fin n) (c : F) :
    pmE o n f Polynomial.C (Function.update (fun i => C (y i)) j (C c)) =
      C (pmE o n f (RingHom.id F) (Function.update y j c)) := by
  rw [pm_map, RingHom.comp_id]
  congr 1
  funext i
  rw [Function.update_apply, Function.update_apply]
  split_ifs <;> rfl

omit [Field F] in
theorem pm_addCases_elim0 {n m : ℕ} (h : n = 0 + m) (g : Fin m → F) (i : Fin n) :
    addCasesFun (Fin.elim0 : Fin 0 → F) g (Fin.cast h i) = g ⟨i.val, by omega⟩ := by
  unfold addCasesFun
  have : Fin.cast h i = Fin.natAdd 0 ⟨i.val, by omega⟩ := Fin.ext (by simp)
  rw [this, Fin.addCases_right]

/-! ### Helpers: Boolean sums -/

theorem pm_sum_bool {β : Type*} [AddCommMonoid β] (m : ℕ) (G : (Fin m → F) → β) :
    sumOverDomainRecursive [(0 : F), 1] (· + ·) 0 G =
      ∑ x : Fin m → Fin 2, G (fun s => if x s = 1 then 1 else 0) := by
  induction m with
  | zero =>
    rw [sumOverDomainRecursive.eq_zero, Fintype.sum_unique]
    congr 1
    funext s
    exact s.elim0
  | succ m ih =>
    rw [sumOverDomainRecursive.eq_succ]
    simp only [List.foldl_cons, List.foldl_nil, zero_add, ih]
    rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro x _ <;> congr 1 <;> funext s <;>
      cases s using Fin.cases <;> simp [Fin.consEquiv]

theorem pm_sum_range_bits {β : Type*} [AddCommMonoid β] {m : ℕ} (π : Fin m → ℕ)
    (hsurj : ∀ p < m, ∃ s, π s = p) (G : (Fin m → F) → β) :
    ∑ k ∈ Finset.range (2 ^ m), G (fun s => if k.testBit (π s) then 1 else 0) =
      ∑ x : Fin m → Fin 2, G (fun s => if x s = 1 then 1 else 0) := by
  rw [Finset.sum_range]
  let e : Fin (2 ^ m) → (Fin m → Fin 2) := fun k s => if k.val.testBit (π s) then 1 else 0
  have he : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    intro k k' hkk
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro p
    by_cases hp : p < m
    · obtain ⟨s, rfl⟩ := hsurj p hp
      have := congrFun hkk s
      simp only [e] at this
      cases h1 : k.val.testBit (π s) <;> cases h2 : k'.val.testBit (π s) <;> simp_all
    · have h2 : 2 ^ m ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
  rw [← he.sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  funext s
  simp only [e]
  split_ifs <;> simp_all

variable [DecidableEq F]


/-! ### Helpers: z-lean's symbolic message as a univariate polynomial -/

/-- `toUnivariate` as a ring homomorphism. -/
noncomputable def pmΦ : CPoly.CMvPolynomial 1 F →+* F[X] :=
  (MvPolynomial.uniqueAlgEquiv F (Fin 1)).toRingEquiv.toRingHom.comp
    (CPoly.polyRingEquiv (n := 1) (R := F)).toRingHom

theorem pm_toUnivariate (q : CPoly.CMvPolynomial 1 F) :
    EvalFormVerifier.toUnivariate q = pmΦ q := rfl

theorem pmΦ_c1 (c : F) : pmΦ (c1 c) = C c := by
  show MvPolynomial.uniqueAlgEquiv F (Fin 1) (CPoly.fromCMvPolynomial (c1 c)) = C c
  rw [fromCMvPolynomial_c1_eq_C]
  simp

theorem pmΦ_x0 : pmΦ (x0 (𝔽 := F)) = X := by
  show MvPolynomial.uniqueAlgEquiv F (Fin 1) (CPoly.fromCMvPolynomial x0) = X
  rw [fromCMvPolynomial_x0_eq_X]
  simp [MvPolynomial.uniqueAlgEquiv]

theorem pm_eval₂Poly {n : ℕ} (vs : Fin n → CPoly.CMvPolynomial 1 F) (p : CPoly.CMvPolynomial n F) :
    CPoly.eval₂Poly c1 vs p = CPoly.CMvPolynomial.eval₂ CPoly.CMvPolynomial.CHom vs p := by
  have hpow : ∀ (q : CPoly.CMvPolynomial 1 F) (e : ℕ), powUnivariate q e = q ^ e := by
    intro q e
    induction e with
    | zero => exact (CPoly.CMvPolynomial.CHom (n := 1) (R := F)).map_one
    | succ e ih => rw [powUnivariate, ih, pow_succ, mul_comm]
  have hfold : ∀ (l : List (Fin n)) (a : CPoly.CMvPolynomial 1 F)
      (g : Fin n → CPoly.CMvPolynomial 1 F),
      l.foldl (fun acc i => acc * g i) a = a * (l.map g).prod := by
    intro l
    induction l with
    | nil => intro a g; simp
    | cons i l ih => intro a g; simp [List.foldl, ih, mul_assoc]
  have hsub : ∀ m, substMonomial vs m = CPoly.MonoR.evalMonomial vs m := by
    intro m
    unfold substMonomial CPoly.MonoR.evalMonomial
    rw [hfold, Fin.prod_univ_def]
    simp only [hpow, extractExpVarI]
    rw [show (c1 (1 : F)) = 1 from (CPoly.CMvPolynomial.CHom (n := 1) (R := F)).map_one, one_mul]
  unfold CPoly.eval₂Poly CPoly.CMvPolynomial.eval₂
  congr 1
  funext acc m c
  rw [hsub]
  rfl

theorem pm_Φ_eval₂Poly (o : Order) {n : ℕ} (fs : List (List F))
    (vs : Fin n → CPoly.CMvPolynomial 1 F) :
    pmΦ (CPoly.eval₂Poly c1 vs (prodPoly o n fs)) =
      (fs.map fun f => pmE o n f Polynomial.C (fun i => pmΦ (vs i))).prod := by
  have hC : pmΦ.comp (CPoly.CMvPolynomial.CHom (n := 1) (R := F)) = Polynomial.C :=
    RingHom.ext pmΦ_c1
  rw [pm_eval₂Poly, CPoly.eval₂_equiv, prodPoly, CPoly.fromCMvPolynomial_toCMvPolynomial,
    ← MvPolynomial.coe_eval₂Hom, MvPolynomial.map_eval₂Hom, map_list_prod, List.map_map, hC]
  congr 1
  apply List.map_congr_left
  intro f _
  exact pm_eval₂Hom_mle o n f _ _

theorem pm_Φ_hcm {n : ℕ} (j : Fin n) (ch : Fin j.val → F) (b : Fin (numOpenVars j) → F)
    (i : Fin n) :
    pmΦ (honestCombinedMap j ch b i) =
      if h : i.val < j.val then C (ch ⟨i.val, h⟩)
      else if h2 : i.val = j.val then X
      else C (b ⟨i.val - j.val - 1, by have := i.isLt; unfold numOpenVars; omega⟩) := by
  rw [honest_combined_map_def]
  by_cases h : i.val < j.val
  · have : Fin.cast (honest_split_eq j).symm i = Fin.castAdd _ ⟨i.val, h⟩ := Fin.ext rfl
    rw [this, Fin.addCases_left, pmΦ_c1]
    simp only [h, ↓reduceDIte]
  · have hi : i.val - j.val < numOpenVars j + 1 := by
      have := i.isLt; unfold numOpenVars; omega
    have : Fin.cast (honest_split_eq j).symm i = Fin.natAdd j.val ⟨i.val - j.val, hi⟩ :=
      Fin.ext (by simp; omega)
    rw [this, Fin.addCases_right]
    simp only [h, ↓reduceDIte]
    by_cases h2 : i.val = j.val
    · have : (⟨i.val - j.val, hi⟩ : Fin _) = 0 := Fin.ext (by simp; omega)
      rw [this, honest_right_map_zero, pmΦ_x0]
      simp only [h2, ↓reduceDIte]
    · simp only [h2, ↓reduceDIte]
      obtain ⟨p, hp⟩ : ∃ p, i.val - j.val = p + 1 := ⟨i.val - j.val - 1, by omega⟩
      have : (⟨i.val - j.val, hi⟩ : Fin _) = ⟨p + 1, by omega⟩ := Fin.ext hp
      rw [this, honest_right_map_succ, pmΦ_c1]
      congr 3
      omega


/-- **The prover's round polynomial is z-lean's honest one.** -/
theorem roundPolyOf_eq_honest (o : Order) (n : ℕ) (fs : List (List F))
    (hfs : ∀ f ∈ fs, f.length ≤ 2 ^ n) (r : Fin n → F) (j : Fin n) :
    roundPolyOf o (2 ^ (n - j.val - 1)) (boundTabs o n (fs.map tab) (chalFn r) j.val) =
      EvalFormVerifier.toUnivariate
        (honestProverMessageAt [0, 1] (prodPoly o n fs) j (challengeSubset r j)) := by
  have hjn := j.isLt
  have hm : numOpenVars j = n - j.val - 1 := by unfold numOpenVars; omega
  let H : (Fin n → F) → F[X] := fun y =>
    (fs.map fun f => C (pmE o n f (RingHom.id F) (Function.update y j 0)) +
      X * C (pmE o n f (RingHom.id F) (Function.update y j 1) -
        pmE o n f (RingHom.id F) (Function.update y j 0))).prod
  let w : (Fin (numOpenVars j) → F) → Fin n → F := fun b i =>
    if h : i.val < j.val then r ⟨i.val, by omega⟩
    else if h2 : i.val = j.val then 0
    else b ⟨i.val - j.val - 1, by have := i.isLt; unfold numOpenVars; omega⟩
  have hR : EvalFormVerifier.toUnivariate
      (honestProverMessageAt [0, 1] (prodPoly o n fs) j (challengeSubset r j)) =
      sumOverDomainRecursive [(0 : F), 1] (· + ·) 0 (fun b => H (w b)) := by
    rw [pm_toUnivariate]
    unfold honestProverMessageAt
    rw [sum_over_domain_recursive_map _ _ _ (· + ·) 0 pmΦ (fun a b => map_add pmΦ a b)
      (by rw [pmΦ_c1, C_0])]
    apply sum_over_domain_recursive_congr
    intro b
    rw [pm_Φ_eval₂Poly]
    congr 1
    apply List.map_congr_left
    intro f _
    have hW : (fun i => pmΦ (honestCombinedMap j (challengeSubset r j) b i)) =
        Function.update (fun i => C (w b i)) j X := by
      funext i
      rw [pm_Φ_hcm, Function.update_apply]
      by_cases h : i.val < j.val
      · have hij : i ≠ j := fun e => by rw [e] at h; omega
        simp only [hij, h, w, challengeSubset, ↓reduceIte, ↓reduceDIte]
      · by_cases h2 : i.val = j.val
        · have hij : i = j := Fin.ext h2
          subst hij
          simp only [h, ↓reduceIte, ↓reduceDIte]
        · have hij : i ≠ j := fun e => h2 (congrArg Fin.val e)
          simp only [hij, h, h2, w, ↓reduceIte, ↓reduceDIte]
    rw [hW, pm_affine]
    have h0 := pm_E_upd_C o f (w b) j 0
    have h1 := pm_E_upd_C o f (w b) j 1
    rw [C_0] at h0
    rw [C_1] at h1
    rw [h0, h1, C_sub]
  have hL : roundPolyOf o (2 ^ (n - j.val - 1)) (boundTabs o n (fs.map tab) (chalFn r) j.val) =
      ∑ k ∈ Finset.range (2 ^ (n - j.val - 1)), H (pmPt o n (j.val + 1) (chalFn r) k) := by
    rw [pm_boundTabs o n fs hfs _ j.val (by omega)]
    unfold roundPolyOf
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hpow : 2 ^ (n - j.val) = 2 * 2 ^ (n - j.val - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hp1 : (pairIdx o k (2 ^ (n - j.val - 1))).1 < 2 ^ (n - j.val) := by
      rw [hpow]; cases o <;> simp only [pairIdx] <;> omega
    have hp2 : (pairIdx o k (2 ^ (n - j.val - 1))).2 < 2 ^ (n - j.val) := by
      rw [hpow]; cases o <;> simp only [pairIdx] <;> omega
    obtain ⟨h1, h2⟩ := pm_pt_pair o hjn (chalFn r) hk
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro f _
    simp only [Function.comp, hp1, hp2, ↓reduceIte]
    rw [h1, h2]
  have hsurj : ∀ p < numOpenVars j, ∃ s : Fin (numOpenVars j),
      pmStage o n (j.val + 1) (j.val + 1 + s.val) = p := by
    intro p hp
    cases o
    · exact ⟨⟨p, hp⟩, by simp [pmStage]⟩
    · refine ⟨⟨numOpenVars j - 1 - p, by omega⟩, ?_⟩
      simp only [pmStage]
      rw [hm]
      omega
  rw [hL, hR, pm_sum_bool, ← hm,
    ← pm_sum_range_bits (fun s => pmStage o n (j.val + 1) (j.val + 1 + s.val)) hsurj
      (fun y => H (w y))]
  · apply Finset.sum_congr rfl
    intro k _
    have hpt : ∀ c, Function.update (pmPt o n (j.val + 1) (chalFn r) k) j c =
        Function.update (w (fun s => if k.testBit (pmStage o n (j.val + 1) (j.val + 1 + s.val))
          then 1 else 0)) j c := by
      intro c
      funext i
      rw [Function.update_apply, Function.update_apply]
      split_ifs with hij
      · rfl
      · have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases h : i.val < j.val
        · simp only [pmPt, w, h, chalFn, show i.val < j.val + 1 by omega, i.isLt, ↓reduceIte,
            ↓reduceDIte]
        · simp only [pmPt, w, h, hij', show ¬ i.val < j.val + 1 by omega, ↓reduceIte, ↓reduceDIte,
            show j.val + 1 + (i.val - j.val - 1) = i.val by omega]
    simp only [H, hpt]

/-- The claim is z-lean's honest claim. -/
theorem tabSum_eq_honestClaim (o : Order) (n : ℕ) (fs : List (List F))
    (hfs : ∀ f ∈ fs, f.length ≤ 2 ^ n) :
    tabSum (2 ^ n) (fs.map tab) = honestClaim [0, 1] (prodPoly o n fs) := by
  unfold honestClaim residualSum
  rw [pm_sum_bool]
  simp only [pm_addCases_elim0]
  have hsurj : ∀ p < n - 0, ∃ s : Fin (n - 0), bitPos o n s.val = p := by
    intro p hp
    obtain ⟨i, hi⟩ := pm_bitPos_surj o (show p < n by omega)
    exact ⟨⟨i.val, by omega⟩, hi⟩
  refine Eq.trans ?_ (pm_sum_range_bits (F := F) (fun s : Fin (n - 0) => bitPos o n s.val) hsurj
    (fun y => CPoly.CMvPolynomial.eval (fun i : Fin n => y ⟨i.val, by omega⟩) (prodPoly o n fs)))
  unfold tabSum
  apply Finset.sum_congr (by rw [Nat.sub_zero])
  intro k hk
  rw [Finset.mem_range] at hk
  rw [pm_eval_prodPoly, List.map_map]
  congr 1
  apply List.map_congr_left
  intro f _
  exact (pm_point_bits o n f hk).symm

/-- After all `n` rounds, entry `0` of the tables is the extensions at `r`,
whose product is `p(r)`. -/
theorem boundTabs_last_eq_eval (o : Order) (n : ℕ) (fs : List (List F))
    (hfs : ∀ f ∈ fs, f.length ≤ 2 ^ n) (r : Fin n → F) :
    ((boundTabs o n (fs.map tab) (chalFn r) n).map fun g => g 0).prod =
      CPoly.CMvPolynomial.eval r (prodPoly o n fs) := by
  rw [pm_boundTabs o n fs hfs _ n le_rfl, List.map_map, pm_eval_prodPoly]
  congr 1
  apply List.map_congr_left
  intro f _
  simp only [Function.comp, Nat.sub_self, pow_zero, Nat.lt_one_iff, ↓reduceIte]
  congr 1
  funext i
  simp [pmPt, chalFn, i.isLt]

end ark_sc.refine
