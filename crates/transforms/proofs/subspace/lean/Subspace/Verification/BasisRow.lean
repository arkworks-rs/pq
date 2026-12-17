import Subspace.Verification.Affine
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # `basis_row`

The extracted `Domain::basis_row(index, out)` of `ark_transforms::subspace`
writes, for every `j < out.len()`, the value of z-lean's novel basis
polynomial `basis β m j` (the product of `Ŵ_L` over the set bits `L` of `j`)
at the point `pt β offset m index` (`basis_row_spec`). Entry `0` is `1`, and
the entries `2^L ≤ j < 2^(L+1)` are the entries `j - 2^L` times
`Ŵ_L(point)`, which `normalized_at` returns.

With `encode_eq_sum_basis` (the definition of `encode`), the row is the
generator row of the novel-basis Reed–Solomon code at position `index`. -/

namespace ArkTransforms.SubspaceModel
open Polynomial LinearCodes.NovelBasis
open scoped BigOperators

variable {F : Type} [Field F]

/-- Setting bit `L` of an index below `2 ^ L` multiplies the basis polynomial
by `What β L`. -/
theorem basis_two_pow_add (β : ℕ → F) (m L j : ℕ) (hL : L < m) (hj : j < 2 ^ L) :
    basis β m (2 ^ L + j) = What β L * basis β m j := by
  rw [← hb_zero_eq_basis, ← hb_zero_eq_basis]
  unfold hb
  have hbit : ∀ t, (2 ^ L + j).testBit t = (decide (L = t) || j.testBit t) := by
    intro t
    have := Nat.two_pow_add_eq_or_of_lt hj 1
    rw [mul_one] at this
    rw [this, Nat.testBit_or, Nat.testBit_two_pow]
  have hjL : j.testBit L = false := Nat.testBit_lt_two_pow hj
  have hterm : ∀ t ∈ Finset.range m,
      (if (2 ^ L + j).testBit t then What β (0 + t) else 1) =
        (if t = L then What β L else 1) * (if j.testBit t then What β (0 + t) else 1) := by
    intro t _
    rw [hbit]
    by_cases ht : t = L
    · subst ht; simp [hjL]
    · have : ¬ L = t := fun h => ht h.symm
      simp [ht, this]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq' (Finset.range m) L]
  simp [hL]

/-- The novel-basis encoding at a point is the sum of the coefficients times
the basis polynomials at that point (the definition of `encode`). -/
theorem encode_eq_sum_basis (β : ℕ → F) (offset : F) (m k : ℕ) (c : Fin k → F)
    (i : Fin (2 ^ m)) :
    encode β m k (2 ^ m) (fun x => pt β offset m x) c i =
      ∑ j : Fin k, c j * (basis β m j.val).eval (pt β offset m i.val) := rfl

end ArkTransforms.SubspaceModel

namespace ark_transforms.refine
open ArkTransforms.SubspaceModel LinearCodes.NovelBasis Polynomial

variable {E : Type} [Field E]

/-- The inner loop: `out[F + j] = out[j] · f` for `j < F` while `F + j` is in
range; the first `F` entries are unchanged. -/
theorem basis_row_inner_spec (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (out0 : Slice E) (F : Std.Usize) (f : E) (hF : 2 * F.val ≤ Std.Usize.max) :
    subspace.Subspace.Insts.Ark_transformsDomain.basis_row_loop0_loop0 inst out0 F f 0#usize
      ⦃ r => r.val.length = out0.val.length ∧ (∀ i < F.val, fn r i = fn out0 i) ∧
        ∀ i < F.val, F.val + i < out0.val.length → fn r (F.val + i) = fn out0 i * f ⦄ := by
  unfold subspace.Subspace.Insts.Ark_transformsDomain.basis_row_loop0_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => F.val - p.2.val)
    (fun p => p.2.val ≤ F.val ∧ p.1.val.length = out0.val.length ∧
      (∀ i < F.val, fn p.1 i = fn out0 i) ∧
      ∀ i < p.2.val, F.val + i < out0.val.length → fn p.1 (F.val + i) = fn out0 i * f)
  · rintro ⟨d, j⟩ ⟨hj, hlen, hlow, hdone⟩
    simp only at hj hlen hlow hdone
    unfold subspace.Subspace.Insts.Ark_transformsDomain.basis_row_loop0_loop0.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    by_cases hlt : j < F
    · rw [if_pos hlt]
      step as ⟨ i, hi ⟩
      by_cases hin : i < d.len
      · rw [if_pos hin]
        have hiv : i.val < d.val.length := by scalar_tac
        step as ⟨ t, ht1, ht ⟩
        rw [hl.mul]
        simp only [bind_ok]
        step as ⟨ s, hs1, hs ⟩
        step as ⟨ j1, hj1 ⟩
        have ht' : t = fn out0 j.val := by
          rw [ht, fn_eq d j.val (by scalar_tac)]
          exact hlow _ (by scalar_tac)
        refine ⟨by scalar_tac, by rw [hs]; simp [hlen], ?_, ?_, by scalar_tac⟩
        · intro n hn
          rw [hs, fn_set _ _ _ _ hiv, if_neg (by scalar_tac)]
          exact hlow n hn
        · intro n hn hnl
          rw [hs, fn_set _ _ _ _ hiv]
          rcases (show n < j.val ∨ n = j.val by scalar_tac) with h | h
          · rw [if_neg (by scalar_tac)]
            exact hdone n h hnl
          · rw [if_pos (by scalar_tac), ht', h]
      · rw [if_neg hin]
        simp only [WP.spec_ok]
        refine ⟨hlen, hlow, fun n hn hnl => ?_⟩
        rcases (show n < j.val ∨ j.val ≤ n by omega) with h | h
        · exact hdone n h hnl
        · exfalso; scalar_tac
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      refine ⟨hlen, hlow, fun n hn hnl => hdone n (by scalar_tac) hnl⟩
  · exact ⟨by scalar_tac, rfl, fun _ _ => rfl, fun n hn => by simp at hn⟩

/-- The outer loop: after the layers below `layer`, the first
`min(2 ^ layer, len)` entries are the basis polynomials at the point. -/
theorem basis_row_outer_spec [CharP E 2] (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (index : Std.Usize) (out0 : Slice E) (hlen : out0.val.length ≤ 2 ^ m)
    (h0 : fn out0 0 = 1) :
    subspace.Subspace.Insts.Ark_transformsDomain.basis_row_loop0 inst self index out0
      1#usize 0#usize ⦃ r => r.val.length = out0.val.length ∧
        ∀ j < out0.val.length, fn r j = (basis β m j).eval (pt β offset m index.val) ⦄ := by
  have hbits : m < System.Platform.numBits := by
    obtain ⟨h, -, -, -, -, -, -, -⟩ := wf; exact h
  have hpsize : 2 ^ m < Std.Usize.size := by
    have hpm : 2 ^ m < 2 ^ System.Platform.numBits := Nat.pow_lt_pow_right Nat.one_lt_two hbits
    have hsz := usize_size
    omega
  set x := pt β offset m index.val with hx
  unfold subspace.Subspace.Insts.Ark_transformsDomain.basis_row_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize × Std.Usize => m - p.2.2.val)
    (fun p => p.2.2.val ≤ m ∧ p.2.1.val = 2 ^ p.2.2.val ∧ p.1.val.length = out0.val.length ∧
      ∀ j < 2 ^ p.2.2.val, j < out0.val.length → fn p.1 j = (basis β m j).eval x)
  · rintro ⟨d, filled, layer⟩ ⟨hlay, hfil, hdl, hd⟩
    simp only at hlay hfil hdl hd
    unfold subspace.Subspace.Insts.Ark_transformsDomain.basis_row_loop0.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    by_cases hlt : filled < d.len
    · rw [if_pos hlt]
      have hfl : 2 ^ layer.val < out0.val.length := by scalar_tac
      have hlm : layer.val < m := by
        by_contra hc
        have : 2 ^ m ≤ 2 ^ layer.val := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have h2 : 2 ^ (layer.val + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hlm
      have h2' : 2 ^ (layer.val + 1) = 2 * 2 ^ layer.val := by rw [pow_succ]; omega
      have hf2 : filled.val * 2 ≤ Std.Usize.max := by
        have : 2 ^ m ≤ Std.Usize.max := by scalar_tac
        rw [hfil]; omega
      step with normalized_at_spec inst hl self β offset m wf layer index hlm as ⟨ f, hf ⟩
      step with basis_row_inner_spec inst hl d filled f (by omega)
        as ⟨ d1, hd1l, hd1lo, hd1hi ⟩
      have hl1 : layer.val + 1 ≤ Std.Usize.max := by
        have : layer.val < 2 ^ layer.val := Nat.lt_two_pow_self
        omega
      step as ⟨ filled1, hfilled1 ⟩
      step as ⟨ layer1, hlayer1 ⟩
      refine ⟨by scalar_tac, by rw [hfilled1, hlayer1, pow_succ, hfil], by rw [hd1l, hdl], ?_,
        by scalar_tac⟩
      intro j hj hjl
      rw [hlayer1] at hj
      rcases (show j < 2 ^ layer.val ∨ 2 ^ layer.val ≤ j by omega) with h | h
      · rw [hd1lo j (by rw [hfil]; exact h)]
        exact hd j h hjl
      · obtain ⟨j', rfl⟩ : ∃ j', j = 2 ^ layer.val + j' := ⟨j - 2 ^ layer.val, by omega⟩
        have hj' : j' < 2 ^ layer.val := by omega
        have := hd1hi j' (by rw [hfil]; exact hj') (by rw [hfil, hdl]; exact hjl)
        rw [hfil] at this
        rw [this, hd j' hj' (by omega), hf, basis_two_pow_add β m layer.val j' hlm hj', eval_mul,
          mul_comm]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      refine ⟨hdl, fun j hj => hd j (by scalar_tac) hj⟩
  · refine ⟨by scalar_tac, rfl, rfl, fun j hj _ => ?_⟩
    have : j = 0 := by simpa using hj
    subst this
    rw [h0, basis_zero_bits, eval_one]

/-- **`basis_row` writes the novel basis polynomials at the point.** On a
well formed `Subspace` of dimension `m`, for `index < 2 ^ m` and an `out` of
at most `2 ^ m` entries, `basis_row(index, out)` returns `Ok`, keeps the
length of `out`, and entry `j` is basis polynomial `j` at point `index`. -/
theorem basis_row_spec [CharP E 2] (inst : ark_interop.FieldElement E) (hf : LawfulField inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (index : Std.Usize) (out : Slice E) (hidx : index.val < 2 ^ m)
    (hlen : out.val.length ≤ 2 ^ m) :
    subspace.Subspace.Insts.Ark_transformsDomain.basis_row inst self index out ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = out.val.length ∧
      ∀ j < out.val.length, fn r.2 j = (basis β m j).eval (pt β offset m index.val) ⦄ := by
  unfold subspace.Subspace.Insts.Ark_transformsDomain.basis_row
  step with points_spec inst self β offset m wf as ⟨ pts, hpts ⟩
  rw [if_neg (by scalar_tac)]
  simp only [core.slice.Slice.len, core.slice.Slice.is_empty, rust_primitives.slice.slice_length,
    bind_tc_ok, bind_ok]
  rw [if_neg (by scalar_tac)]
  by_cases he : out.len = 0#usize
  · simp only [he, decide_true, ite_true]
    have : out.val.length = 0 := by scalar_tac
    exact (WP.spec_ok _).mpr ⟨rfl, rfl, fun j hj => by omega⟩
  · simp only [he, decide_false, Bool.false_eq_true, ite_false]
    have hpos : 0 < out.val.length := by scalar_tac
    rw [hf.one]
    simp only [bind_ok]
    step as ⟨ s, hs1, hs ⟩
    have hsl : s.val.length = out.val.length := by rw [hs]; simp
    have h0 : fn s 0 = 1 := by
      rw [hs, fn_set _ _ _ _ (by scalar_tac)]; simp
    step with basis_row_outer_spec inst hf.ring self β offset m wf index s (by omega) h0
      as ⟨ r, hrl, hr ⟩
    rw [hsl] at hrl hr
    exact ⟨hrl, hr⟩

/-- The error paths of `basis_row`: an index `≥ 2 ^ m` gives `Err(Index)`,
and an `out` longer than `2 ^ m` gives `Err(Length)`; `out` is unchanged. -/
theorem basis_row_error_spec (inst : ark_interop.FieldElement E)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (index : Std.Usize) (out : Slice E)
    (hbad : 2 ^ m ≤ index.val ∨ 2 ^ m < out.val.length) :
    subspace.Subspace.Insts.Ark_transformsDomain.basis_row inst self index out ⦃ r =>
      (2 ^ m ≤ index.val → r = (core.result.Result.Err Error.Index, out)) ∧
      (index.val < 2 ^ m → 2 ^ m < out.val.length →
        r = (core.result.Result.Err Error.Length, out)) ⦄ := by
  unfold subspace.Subspace.Insts.Ark_transformsDomain.basis_row
  step with points_spec inst self β offset m wf as ⟨ pts, hpts ⟩
  by_cases hi : 2 ^ m ≤ index.val
  · rw [if_pos (by scalar_tac)]
    exact (WP.spec_ok _).mpr ⟨fun _ => rfl, fun h => absurd h (by omega)⟩
  · rw [if_neg (by scalar_tac)]
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    have hl : 2 ^ m < out.val.length := hbad.resolve_left hi
    rw [if_pos (by scalar_tac)]
    exact (WP.spec_ok _).mpr ⟨fun h => absurd h hi, fun _ _ => rfl⟩

/-- `basis_row_spec` for any struct that `affine(basis, offset)` returned. -/
theorem basis_row_spec_of_affine [CharP E 2] (inst : ark_interop.FieldElement E) (hf : LawfulField inst)
    (basis : Slice E) (offset : E) (self : subspace.Subspace E)
    (h : AffinePost basis offset (core.result.Result.Ok self))
    (index : Std.Usize) (out : Slice E) (hidx : index.val < 2 ^ basis.val.length)
    (hlen : out.val.length ≤ 2 ^ basis.val.length) :
    subspace.Subspace.Insts.Ark_transformsDomain.basis_row inst self index out ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = out.val.length ∧
      ∀ j < out.val.length, fn r.2 j =
        (LinearCodes.NovelBasis.basis (fn basis) basis.val.length j).eval
          (pt (fn basis) offset basis.val.length index.val) ⦄ := by
  rcases h with ⟨h, -⟩ | ⟨s, hs, wf, -⟩
  · cases h
  · cases hs
    exact basis_row_spec inst hf self (fn basis) offset basis.val.length wf index out hidx hlen

end ark_transforms.refine
