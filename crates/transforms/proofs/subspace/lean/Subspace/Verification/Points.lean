import Subspace.Verification.Affine
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # `point` and `log_size`

The extracted `Domain::point(index)` of `ark_transforms::subspace` returns
`Some (pt β offset m index)` for `index < 2^m` and `None` otherwise
(`point_spec`); `log_size` returns `m` (`log_size_spec`). Neither reads the
normalized tables, so the hypotheses are only about the basis, the offset and
the dimension, plus `add` being the field's. `point_spec_of_affine` discharges
them for any struct `affine` returned. -/

namespace ark_transforms.refine
open ArkTransforms.SubspaceModel LinearCodes.NovelBasis Polynomial

variable {E : Type} [Field E]

theorem point_loop_spec (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (v : alloc.vec.Vec E) (β : ℕ → E) (m : ℕ) (index : Std.Usize) (offset : E)
    (hlen : v.val.length = m) (hbits : m < System.Platform.numBits)
    (hb : ∀ s < m, v.val.getD s 0 = β s) :
    subspace.Subspace.Insts.Ark_transformsDomain.point_loop inst v index offset 0#usize ⦃ r =>
      r = pt β offset m index.val ⦄ := by
  unfold subspace.Subspace.Insts.Ark_transformsDomain.point_loop
  apply loop.spec_decr_nat (fun p : E × Std.Usize => m - p.2.val)
    (fun p => p.2.val ≤ m ∧
      p.1 = offset + ∑ t ∈ Finset.range p.2.val, if index.val.testBit t then β t else 0)
  · rintro ⟨pnt, s⟩ ⟨hs, hinv⟩
    simp only at hs hinv
    unfold subspace.Subspace.Insts.Ark_transformsDomain.point_loop.body
    step with vec_len_spec as ⟨ len, hlenv ⟩
    by_cases hlt : s < len
    · rw [if_pos hlt]
      have hsm : s.val < m := by scalar_tac
      step as ⟨ i, hi ⟩
      step as ⟨ i1, hi1 ⟩
      have hbit : (i1 = 1#usize) ↔ index.val.testBit s.val = true := by
        have hv : i1.val = (index.val >>> s.val) % 2 := by
          rw [hi1, UScalar.val_and, hi]; simp [Nat.and_one_is_mod]
        have ht : index.val.testBit s.val = decide (i1.val = 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, hv]
        rw [ht]
        constructor
        · intro h; simp [h]
        · intro h
          have : i1.val = 1 := by simpa using h
          scalar_tac
      by_cases hbt : i1 = 1#usize
      · rw [if_pos hbt]
        step with vec_index_spec as ⟨ t, ht ⟩
        rw [hl.add]
        step as ⟨ s1, hs1 ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hs1, Finset.sum_range_succ, hinv, ht, hb _ hsm, if_pos (hbit.mp hbt)]
        ring
      · rw [if_neg hbt]
        step as ⟨ s1, hs1 ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have : index.val.testBit s.val = false := by
          simpa using fun h => hbt (hbit.mpr h)
        rw [hs1, Finset.sum_range_succ, hinv, this]
        simp
    · rw [if_neg hlt]
      have : s.val = m := by scalar_tac
      simp only [WP.spec_ok]
      rw [hinv, this]
      rfl
  · exact ⟨by scalar_tac, by simp⟩

/-- **`point` returns the point `pt β offset m index`**, and `None` past the
end of the domain. Only the basis, the offset and the dimension are used. -/
theorem point_spec (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ)
    (hbits : m < System.Platform.numBits) (hlb : self.basis.val.length = m)
    (hb : ∀ s < m, self.basis.val.getD s 0 = β s) (hoff : self.offset = offset)
    (index : Std.Usize) :
    subspace.Subspace.Insts.Ark_transformsDomain.point inst self index ⦃ r =>
      r = if index.val < 2 ^ m then core.option.Option.Some (pt β offset m index.val)
        else core.option.Option.None ⦄ := by
  have hpsize : 2 ^ m < Std.Usize.size := by
    have hpm : 2 ^ m < 2 ^ System.Platform.numBits := Nat.pow_lt_pow_right Nat.one_lt_two hbits
    have hsz := usize_size
    omega
  unfold subspace.Subspace.Insts.Ark_transformsDomain.point subspace.Subspace.points
  step with vec_len_spec as ⟨ mm, hmm ⟩
  step as ⟨ pts, hpts ⟩
  have hptsv : pts.val = 2 ^ m := by
    rw [hpts, Nat.one_shiftLeft, hmm, hlb]
    exact Nat.mod_eq_of_lt hpsize
  by_cases hge : index ≥ pts
  · rw [if_pos hge]
    refine (WP.spec_ok _).mpr ?_
    rw [if_neg (by scalar_tac)]
  · rw [if_neg hge]
    step with point_loop_spec inst hl self.basis β m index self.offset hlb hbits hb as ⟨ p, hp ⟩
    rw [if_pos (by scalar_tac), hp, hoff]

/-- `point_spec` for a struct satisfying `WF`. -/
theorem point_spec_of_wf (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (index : Std.Usize) :
    subspace.Subspace.Insts.Ark_transformsDomain.point inst self index ⦃ r =>
      r = if index.val < 2 ^ m then core.option.Option.Some (pt β offset m index.val)
        else core.option.Option.None ⦄ := by
  obtain ⟨hbits, hlb, -, -, hb, hoff, -, -⟩ := wf
  exact point_spec inst hl self β offset m hbits hlb hb hoff index

/-- `point_spec` for any struct that `affine(basis, offset)` returned. -/
theorem point_spec_of_affine (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (basis : Slice E) (offset : E) (self : subspace.Subspace E)
    (h : AffinePost basis offset (core.result.Result.Ok self)) (index : Std.Usize) :
    subspace.Subspace.Insts.Ark_transformsDomain.point inst self index ⦃ r =>
      r = if index.val < 2 ^ basis.val.length
        then core.option.Option.Some (pt (fn basis) offset basis.val.length index.val)
        else core.option.Option.None ⦄ := by
  rcases h with ⟨h, -⟩ | ⟨s, hs, wf, -⟩
  · cases h
  · cases hs
    exact point_spec_of_wf inst hl self (fn basis) offset basis.val.length wf index

/-- `log_size` returns the dimension. -/
theorem log_size_spec (inst : ark_interop.FieldElement E) (self : subspace.Subspace E) (m : ℕ)
    (hbits : m < System.Platform.numBits) (hlb : self.basis.val.length = m) :
    subspace.Subspace.Insts.Ark_transformsDomain.log_size inst self ⦃ r => r.val = m ⦄ := by
  have hnb : System.Platform.numBits ≤ 64 := by
    have := System.Platform.numBits_eq; omega
  unfold subspace.Subspace.Insts.Ark_transformsDomain.log_size
  step with vec_len_spec as ⟨ mm, hmm ⟩
  rw [UScalar.cast_val_eq, hmm, hlb]
  exact Nat.mod_eq_of_lt (by simp; omega)

/-- `log_size` for any struct that `affine(basis, offset)` returned. -/
theorem log_size_spec_of_affine (inst : ark_interop.FieldElement E) (basis : Slice E) (offset : E)
    (self : subspace.Subspace E) (h : AffinePost basis offset (core.result.Result.Ok self)) :
    subspace.Subspace.Insts.Ark_transformsDomain.log_size inst self ⦃ r =>
      r.val = basis.val.length ⦄ := by
  rcases h with ⟨h, -⟩ | ⟨s, hs, wf, -⟩
  · cases h
  · cases hs
    obtain ⟨hbits, hlb, -, -, -, -, -, -⟩ := wf
    exact log_size_spec inst self basis.val.length hbits hlb

end ark_transforms.refine
