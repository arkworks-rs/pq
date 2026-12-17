import TwoAdic.Verification.Construct
import TwoAdic.Verification.Model
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # `point`, `basis_row`, `log_size`

On a `TwoAdic` with `WF self ω shift n`: `point(i)` is `Some (shift · ω^i)`
for `i < 2^n` and `None` otherwise (`point_spec`), `basis_row(i, out)` writes
`(shift · ω^i)^j` to `out[j]` or returns `Err(Index)` / `Err(Length)`
(`basis_row_spec`), and `log_size()` is `n`. The order check of `coset` is
`IsPrimitiveRoot ω (2^n)` (`hasOrder_iff`). -/

namespace ark_transforms.refine
open ArkTransforms.TwoAdicModel

variable {E : Type} [Field E]

/-- The check `coset` makes is that `ω` is a primitive `2^n`-th root of unity. -/
theorem hasOrder_iff (ω : E) (n : ℕ) : HasOrder ω n ↔ IsPrimitiveRoot ω (2 ^ n) := by
  rw [← coset_check_iff]
  unfold HasOrder
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inl h
    · exact Or.inr (h2 h)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hn => ?_⟩
    rcases h2 with h | h
    · omega
    · exact h

theorem WF.primitive {self : two_adic.TwoAdic E} {ω shift : E} {n : ℕ}
    (wf : WF self ω shift n) : IsPrimitiveRoot ω (2 ^ n) :=
  (hasOrder_iff ω n).mp wf.order

theorem points_spec (inst : ark_interop.FieldElement E) (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ)
    (wf : WF self ω shift n) :
    two_adic.TwoAdic.points inst self ⦃ r => r.val = 2 ^ n ⦄ := by
  unfold two_adic.TwoAdic.points
  have hb := wf.bits
  have hls := wf.log_size
  step as ⟨ p, hp ⟩
  rw [hp, Nat.one_shiftLeft, hls]
  exact Nat.mod_eq_of_lt (pow_lt_size hb)

/-- `root_power(i)` is `ω^i` for `i < 2^n`. -/
theorem root_power_spec (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (index : Std.Usize) (hi : index.val < 2 ^ n) :
    two_adic.TwoAdic.root_power inst self index ⦃ r => r = ω ^ index.val ⦄ := by
  unfold two_adic.TwoAdic.root_power
  step with vec_len_spec as ⟨ half, hhalf ⟩
  have hhv : half.val = 2 ^ n / 2 := by rw [hhalf, wf.len_powers]
  by_cases h0 : half = 0#usize
  · rw [if_pos h0, hl.one]
    have hn : n = 0 := by
      have : half.val = 0 := by rw [h0]; rfl
      rw [hhv] at this
      by_contra hne
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    subst hn
    have : index.val = 0 := by simpa using hi
    refine (WP.spec_ok _).mpr ?_
    rw [this, pow_zero]
  · rw [if_neg h0]
    have hpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        exfalso; apply h0
        have : half.val = 0 := by rw [hhv]; rfl
        scalar_tac
      · exact h
    have hhalf2 : 2 ^ n / 2 = 2 ^ (n - 1) := by
      have : 2 ^ n = 2 ^ (n - 1) * 2 := by
        rw [← pow_succ]; congr 1; omega
      rw [this, Nat.mul_div_cancel _ (by norm_num)]
    by_cases hlt : index < half
    · rw [if_pos hlt]
      have hiv : index.val < self.powers.val.length := by rw [wf.len_powers, ← hhv]; scalar_tac
      step with vec_index_spec as ⟨ t, ht ⟩
      rw [ht, wf.powers _ (by rw [← hhv]; scalar_tac)]
    · rw [if_neg hlt]
      step as ⟨ i, hiv ⟩
      have hi2 : i.val < 2 ^ n / 2 := by
        have : 2 ^ n = 2 ^ (n - 1) * 2 := by rw [← pow_succ]; congr 1; omega
        rw [hhalf2]; scalar_tac
      step with vec_index_spec as ⟨ t, ht ⟩
      rw [hl.zero]
      simp only [bind_ok]
      rw [hl.sub]
      refine (WP.spec_ok _).mpr ?_
      rw [ht, wf.powers _ hi2, root_power_eq n ω wf.primitive hpos index.val
        (by rw [← hhalf2, ← hhv]; scalar_tac)]
      have : i.val = index.val - 2 ^ (n - 1) := by rw [hiv, hhv, hhalf2]
      rw [this, zero_sub]

open Classical in
theorem point_at_spec (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (index : Std.Usize) :
    two_adic.TwoAdic.point_at inst self index ⦃ r =>
      r = if index.val < 2 ^ n then core.option.Option.Some (shift * ω ^ index.val)
        else core.option.Option.None ⦄ := by
  unfold two_adic.TwoAdic.point_at
  step with points_spec inst self ω shift n wf as ⟨ p, hp ⟩
  by_cases hlt : index < p
  · rw [if_pos hlt]
    have hi : index.val < 2 ^ n := by rw [← hp]; scalar_tac
    step with root_power_spec inst hl self ω shift n wf index hi as ⟨ t, ht ⟩
    rw [hl.mul]
    simp only [bind_ok]
    refine (WP.spec_ok _).mpr ?_
    rw [if_pos hi, ht, wf.shift_eq]
  · rw [if_neg hlt]
    refine (WP.spec_ok _).mpr ?_
    rw [if_neg (by rw [← hp]; scalar_tac)]

open Classical in
/-- **`point(i)` is `shift · ω^i`**, and `None` past the end of the domain. -/
theorem point_spec (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (index : Std.Usize) :
    two_adic.TwoAdic.Insts.Ark_transformsDomain.point inst self index ⦃ r =>
      r = if index.val < 2 ^ n then core.option.Option.Some (shift * ω ^ index.val)
        else core.option.Option.None ⦄ := by
  unfold two_adic.TwoAdic.Insts.Ark_transformsDomain.point
  exact point_at_spec inst hl self ω shift n wf index

/-- `log_size()` is `n`. -/
theorem log_size_spec (inst : ark_interop.FieldElement E) (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ)
    (wf : WF self ω shift n) :
    two_adic.TwoAdic.Insts.Ark_transformsDomain.log_size inst self ⦃ r => r.val = n ⦄ := by
  unfold two_adic.TwoAdic.Insts.Ark_transformsDomain.log_size
  exact (WP.spec_ok _).mpr wf.log_size

theorem basis_row_loop_spec (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (out : Slice E) (x : E) :
    two_adic.TwoAdic.Insts.Ark_transformsDomain.basis_row_loop inst out x 1 0#usize ⦃ r =>
      r.val.length = out.val.length ∧ ∀ j < out.val.length, fn r j = x ^ j ⦄ := by
  unfold two_adic.TwoAdic.Insts.Ark_transformsDomain.basis_row_loop
  apply loop.spec_decr_nat (fun p : Slice E × E × Std.Usize => out.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ out.val.length ∧ p.1.val.length = out.val.length ∧
      (∀ j < p.2.2.val, fn p.1 j = x ^ j) ∧ p.2.1 = x ^ p.2.2.val)
  · rintro ⟨o, pw, j⟩ ⟨hj, hlen, hdone, hpw⟩
    simp only at hj hlen hdone hpw
    unfold two_adic.TwoAdic.Insts.Ark_transformsDomain.basis_row_loop.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    by_cases hlt : j < o.len
    · rw [if_pos hlt]
      have hjv : j.val < o.val.length := by scalar_tac
      step as ⟨ s, hs1, hs ⟩
      rw [hl.mul]
      simp only [bind_ok]
      step as ⟨ j1, hj1 ⟩
      refine ⟨by scalar_tac, by rw [hs]; simp [hlen], ?_, ?_, by scalar_tac⟩
      · intro k hk
        rw [hs, fn_set _ _ _ _ hjv]
        rcases (show k < j.val ∨ k = j.val by scalar_tac) with h | h
        · rw [if_neg (by omega)]; exact hdone k h
        · rw [if_pos h, hpw, h]
      · rw [hpw, hj1, pow_succ]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : j.val = out.val.length := by scalar_tac
      exact ⟨hlen, fun k hk => hdone k (by omega)⟩
  · exact ⟨by scalar_tac, rfl, fun j hj => by simp at hj, by simp⟩

/-- **`basis_row(i, out)`**: `Err(Index)` for `i ≥ 2^n`, then `Err(Length)`
for `out.len() > 2^n` (with `out` unchanged), and otherwise `Ok` with
`out[j] = (shift · ω^i)^j`, the monomials at `point(i)`. -/
theorem basis_row_spec (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (index : Std.Usize) (out : Slice E) :
    two_adic.TwoAdic.Insts.Ark_transformsDomain.basis_row inst self index out ⦃ r =>
      (2 ^ n ≤ index.val → r = (core.result.Result.Err Error.Index, out)) ∧
      (index.val < 2 ^ n → 2 ^ n < out.val.length →
        r = (core.result.Result.Err Error.Length, out)) ∧
      (index.val < 2 ^ n → out.val.length ≤ 2 ^ n →
        r.1 = core.result.Result.Ok () ∧ r.2.val.length = out.val.length ∧
        ∀ j < out.val.length, fn r.2 j = (shift * ω ^ index.val) ^ j) ⦄ := by
  unfold two_adic.TwoAdic.Insts.Ark_transformsDomain.basis_row
  step with point_at_spec inst hl self ω shift n wf index as ⟨ o, ho ⟩
  by_cases hi : index.val < 2 ^ n
  · rw [if_pos hi] at ho
    subst ho
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    step with points_spec inst self ω shift n wf as ⟨ p, hp ⟩
    by_cases hgt : out.len > p
    · rw [if_pos hgt]
      refine (WP.spec_ok _).mpr ⟨fun h => by omega, fun _ _ => rfl, fun _ h => ?_⟩
      exfalso; scalar_tac
    · rw [if_neg hgt, hl.one]
      simp only [bind_ok]
      step with basis_row_loop_spec inst hl out (shift * ω ^ index.val) as ⟨ o1, h1, h2 ⟩
      exact ⟨fun h => by omega, fun _ h => by exfalso; scalar_tac, fun _ _ => by first | exact ⟨rfl, h1, h2⟩ | exact ⟨h1, h2⟩⟩
  · rw [if_neg hi] at ho
    subst ho
    refine (WP.spec_ok _).mpr ⟨fun _ => rfl, fun h => absurd h hi, fun h => absurd h hi⟩

end ark_transforms.refine
