import ScVerifier.Verification.Basics
import ScVerifier.Verification.RoundSpec
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The constructors of `Round`

Every `Round` a constructor returns represents the round its arguments
describe, and that round is well formed. -/

namespace ark_sc.refine

open Polynomial

variable {E : Type} [Field E]

/-! ## Helpers -/

omit [Field E] in
theorem vec_clear_spec (v : alloc.vec.Vec E) :
    alloc.vec.Vec.clear v ⦃ r => r.val = [] ⦄ := by
  simp [alloc.vec.Vec.clear, rust_primitives.sequence.seq_empty]
  exact (WP.spec_ok _).mpr rfl

omit [Field E] in
theorem vec_is_empty_wp {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.is_empty v ⦃ b => (b = true ↔ v.val = []) ⦄ := by
  unfold alloc.vec.Vec.is_empty rust_primitives.sequence.seq_len
  simp only [bind_ok]
  refine (WP.spec_ok _).mpr ?_
  simp
  constructor
  · intro h
    have h1 : (Slice.len v).val = 0 := by rw [h]; rfl
    simp at h1
    exact h1
  · intro h
    have h1 : (Slice.len v).val = (0#usize).val := by simp [h]
    exact UScalar.eq_of_val_eq h1

theorem checked_add_spec (x y : Std.Usize) :
    core.num.Usize.checked_add x y ⦃ r =>
      ∀ z, r = core.option.Option.Some z → z.val = x.val + y.val ⦄ := by
  unfold core.num.Usize.checked_add core.num.Usize.overflowing_add
    rust_primitives.arithmetic.overflowing_add_usize
  have h := UScalar.overflowing_add_eq x y
  dsimp only at h
  generalize UScalar.overflowing_add x y = p at h ⊢
  obtain ⟨z, b⟩ := p
  simp only at h ⊢
  split_ifs at h with hc
  · simp [h.2, WP.spec_ok]
  · simp [h.2, WP.spec_ok, h.1]

/-- The fields of a `Round` that `basis_at` reads match `M`. -/
structure Fields (M : RoundModel E) (n : Std.Usize) (v : alloc.vec.Vec (Point E))
    (v1 v2 : alloc.vec.Vec E) : Prop where
  n : n.val = M.n
  points : v.val.map ofPoint = M.pts
  finite : v1.val = M.finite
  inv_denoms : v2.val =
    (List.range M.finite.length).map (fun a => (RoundModel.denom M.finite a)⁻¹)

/-- `basis_at_spec`, before the left-out entry is checked: evaluation does not
depend on `left`. -/
theorem basis_at_eval (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (M : RoundModel E) (hwf : ({ M with left := none } : RoundModel E).WellFormed)
    {n : Std.Usize} {v : alloc.vec.Vec (Point E)} {v1 v2 v3 v4 : alloc.vec.Vec E}
    {om : core.option.Option Std.Usize} {t : E} {o : core.option.Option E}
    (hF : Fields M n v v1 v2) (i : Std.Usize) (hi : i.val < M.n) (x : E) :
    round.Round.basis_at inst
      { n := n, points := v, finite := v1, inv_denoms := v2, domain := v3, claim_w := v4,
        «omit» := om, inv_w_omit := t, eq := o } i x
      ⦃ r => r = (M.basis i.val).eval x ⦄ :=
  basis_at_spec inst hf _ { M with left := none }
    ⟨hF.n, hF.points, hF.finite, hF.inv_denoms⟩ hwf i hi x

theorem finish_inner0_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (M : RoundModel E) (hwf : ({ M with left := none } : RoundModel E).WellFormed)
    {n : Std.Usize} {v : alloc.vec.Vec (Point E)} {v1 v2 : alloc.vec.Vec E}
    (hF : Fields M n v v1 v2) (v3 v4 : alloc.vec.Vec E) (t : E) (o : core.option.Option E)
    (i1 : Std.Usize) (hi1 : i1.val < M.n) :
    round.Round.finish_loop0_loop0 inst n v v1 v2 v3 v4 t o i1 0 0#usize ⦃ s =>
      s = (v3.val.map (M.basis i1.val).eval).sum ⦄ := by
  unfold round.Round.finish_loop0_loop0
  apply loop.spec_decr_nat (fun p : E × Std.Usize => v3.val.length - p.2.val)
    (fun p => p.2.val ≤ v3.val.length ∧
      p.1 = ((v3.val.take p.2.val).map (M.basis i1.val).eval).sum)
  · rintro ⟨s, k⟩ ⟨hk, hs⟩
    simp only at hk hs
    unfold round.Round.finish_loop0_loop0.body
    step with vec_len_spec as ⟨ len, hlen ⟩
    by_cases hlt : k < len
    · simp only [hlt, ↓reduceIte]
      have hkv : k.val < v3.val.length := by scalar_tac
      step with vec_index_spec v3 k hkv as ⟨ x, hx ⟩
      step with basis_at_eval inst hf M hwf hF i1 hi1 x as ⟨ b, hb ⟩
      rw [hf.ring.add]
      simp only [bind_ok]
      step as ⟨ k1, hk1 ⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hs, hb, hx, hk1, List.take_add_one, List.getElem?_eq_getElem hkv, List.map_append,
        List.sum_append]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkv]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : k.val = v3.val.length := by scalar_tac
      rw [hs, this, List.take_length]
  · exact ⟨by simp, by simp⟩

theorem finish_inner1_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (M : RoundModel E) (hwf : ({ M with left := none } : RoundModel E).WellFormed)
    {n : Std.Usize} {v : alloc.vec.Vec (Point E)} {v1 v2 : alloc.vec.Vec E}
    (hF : Fields M n v v1 v2) (v3 v4 : alloc.vec.Vec E) (om : Std.Usize) (t : E)
    (o : core.option.Option E) (i1 : Std.Usize) (hi1 : i1.val < M.n) :
    round.Round.finish_loop1_loop0 inst n v v1 v2 v3 v4 om t o i1 0 0#usize ⦃ s =>
      s = (v3.val.map (M.basis i1.val).eval).sum ⦄ := by
  unfold round.Round.finish_loop1_loop0
  apply loop.spec_decr_nat (fun p : E × Std.Usize => v3.val.length - p.2.val)
    (fun p => p.2.val ≤ v3.val.length ∧
      p.1 = ((v3.val.take p.2.val).map (M.basis i1.val).eval).sum)
  · rintro ⟨s, k⟩ ⟨hk, hs⟩
    simp only at hk hs
    unfold round.Round.finish_loop1_loop0.body
    step with vec_len_spec as ⟨ len, hlen ⟩
    by_cases hlt : k < len
    · simp only [hlt, ↓reduceIte]
      have hkv : k.val < v3.val.length := by scalar_tac
      step with vec_index_spec v3 k hkv as ⟨ x, hx ⟩
      step with basis_at_eval inst hf M hwf hF i1 hi1 x as ⟨ b, hb ⟩
      rw [hf.ring.add]
      simp only [bind_ok]
      step as ⟨ k1, hk1 ⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hs, hb, hx, hk1, List.take_add_one, List.getElem?_eq_getElem hkv, List.map_append,
        List.sum_append]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkv]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : k.val = v3.val.length := by scalar_tac
      rw [hs, this, List.take_length]
  · exact ⟨by simp, by simp⟩

theorem finish_outer0_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (M : RoundModel E) (hwf : ({ M with left := none } : RoundModel E).WellFormed)
    {n : Std.Usize} {v : alloc.vec.Vec (Point E)} {v1 v2 : alloc.vec.Vec E}
    (hF : Fields M n v v1 v2) (v3 v4 : alloc.vec.Vec E) (t : E) (o : core.option.Option E)
    (hdom : v3.val = M.domain) (heq : ofOpt o = M.eq) (hv4 : v4.val = []) :
    round.Round.finish_loop0 inst n v v1 v2 v3 v4 t o 0#usize ⦃ w =>
      w.val = (List.range M.n).map M.weight ⦄ := by
  unfold round.Round.finish_loop0
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec E × Std.Usize => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val ∧ p.1.val = (List.range p.2.val).map M.weight)
  · rintro ⟨w4, j⟩ ⟨hj, hw⟩
    simp only at hj hw
    unfold round.Round.finish_loop0.body
    have hn := hF.n
    by_cases hlt : j < n
    · simp only [hlt, ↓reduceIte]
      have hjM : j.val < M.n := by scalar_tac
      have hwl : w4.val.length < Std.Usize.max := by rw [hw]; simp; scalar_tac
      step with vec_is_empty_wp as ⟨ b, hb ⟩
      cases b
      · have hd : M.domain ≠ [] := by
          rw [← hdom]; intro h; exact Bool.false_ne_true (hb.mpr h)
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hf.ring.zero]
        simp only [bind_ok]
        step with finish_inner0_spec inst hf M hwf hF v3 w4 t o j hjM as ⟨ s, hs ⟩
        step with vec_push_spec w4 s hwl as ⟨ v5, hv5 ⟩
        step as ⟨ j1, hj1 ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have hwj : M.weight j.val = s := by
          simp only [RoundModel.weight, RoundModel.sumFun, hd, ne_eq, not_false_eq_true,
            ↓reduceIte, hs, hdom]
        rw [hv5, hw, hj1, List.range_succ, List.map_append]
        simp [hwj]
      · have hd : M.domain = [] := by rw [← hdom]; exact hb.mp rfl
        simp only [↓reduceIte]
        rw [hf.ring.zero]
        simp only [bind_ok]
        step with basis_at_eval inst hf M hwf hF j hjM as ⟨ e0, he0 ⟩
        rw [hf.ring.one]
        simp only [bind_ok]
        step with basis_at_eval inst hf M hwf hF j hjM as ⟨ e1, he1 ⟩
        cases o with
        | none =>
          simp only []
          rw [hf.ring.add]
          simp only [bind_ok]
          step with vec_push_spec w4 _ hwl as ⟨ v5, hv5 ⟩
          step as ⟨ j1, hj1 ⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          have hwj : M.weight j.val = e0 + e1 := by
            simp [RoundModel.weight, RoundModel.sumFun, hd, ← heq, ofOpt, he0, he1]
          rw [hv5, hw, hj1, List.range_succ, List.map_append]
          simp [hwj]
        | some w1 =>
          simp only []
          rw [hf.ring.sub]
          simp only [bind_ok]
          rw [hf.ring.mul]
          simp only [bind_ok]
          rw [hf.ring.mul]
          simp only [bind_ok]
          rw [hf.ring.add]
          simp only [bind_ok]
          step with vec_push_spec w4 _ hwl as ⟨ v5, hv5 ⟩
          step as ⟨ j1, hj1 ⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          have hwj : M.weight j.val = (1 - w1) * e0 + w1 * e1 := by
            simp [RoundModel.weight, RoundModel.sumFun, hd, ← heq, ofOpt, he0, he1]
          rw [hv5, hw, hj1, List.range_succ, List.map_append]
          simp [hwj]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : j.val = n.val := by scalar_tac
      rw [hw, this, hn]
  · exact ⟨by simp, by simp [hv4]⟩

theorem finish_outer1_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (M : RoundModel E) (hwf : ({ M with left := none } : RoundModel E).WellFormed)
    {n : Std.Usize} {v : alloc.vec.Vec (Point E)} {v1 v2 : alloc.vec.Vec E}
    (hF : Fields M n v v1 v2) (v3 v4 : alloc.vec.Vec E) (om : Std.Usize) (t : E) (o : core.option.Option E)
    (hdom : v3.val = M.domain) (heq : ofOpt o = M.eq) (hv4 : v4.val = []) :
    round.Round.finish_loop1 inst n v v1 v2 v3 v4 om t o 0#usize ⦃ w =>
      w.val = (List.range M.n).map M.weight ⦄ := by
  unfold round.Round.finish_loop1
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec E × Std.Usize => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val ∧ p.1.val = (List.range p.2.val).map M.weight)
  · rintro ⟨w4, j⟩ ⟨hj, hw⟩
    simp only at hj hw
    unfold round.Round.finish_loop1.body
    have hn := hF.n
    by_cases hlt : j < n
    · simp only [hlt, ↓reduceIte]
      have hjM : j.val < M.n := by scalar_tac
      have hwl : w4.val.length < Std.Usize.max := by rw [hw]; simp; scalar_tac
      step with vec_is_empty_wp as ⟨ b, hb ⟩
      cases b
      · have hd : M.domain ≠ [] := by
          rw [← hdom]; intro h; exact Bool.false_ne_true (hb.mpr h)
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hf.ring.zero]
        simp only [bind_ok]
        step with finish_inner1_spec inst hf M hwf hF v3 w4 om t o j hjM as ⟨ s, hs ⟩
        step with vec_push_spec w4 s hwl as ⟨ v5, hv5 ⟩
        step as ⟨ j1, hj1 ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have hwj : M.weight j.val = s := by
          simp only [RoundModel.weight, RoundModel.sumFun, hd, ne_eq, not_false_eq_true,
            ↓reduceIte, hs, hdom]
        rw [hv5, hw, hj1, List.range_succ, List.map_append]
        simp [hwj]
      · have hd : M.domain = [] := by rw [← hdom]; exact hb.mp rfl
        simp only [↓reduceIte]
        rw [hf.ring.zero]
        simp only [bind_ok]
        step with basis_at_eval inst hf M hwf hF j hjM as ⟨ e0, he0 ⟩
        rw [hf.ring.one]
        simp only [bind_ok]
        step with basis_at_eval inst hf M hwf hF j hjM as ⟨ e1, he1 ⟩
        cases o with
        | none =>
          simp only []
          rw [hf.ring.add]
          simp only [bind_ok]
          step with vec_push_spec w4 _ hwl as ⟨ v5, hv5 ⟩
          step as ⟨ j1, hj1 ⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          have hwj : M.weight j.val = e0 + e1 := by
            simp [RoundModel.weight, RoundModel.sumFun, hd, ← heq, ofOpt, he0, he1]
          rw [hv5, hw, hj1, List.range_succ, List.map_append]
          simp [hwj]
        | some w1 =>
          simp only []
          rw [hf.ring.sub]
          simp only [bind_ok]
          rw [hf.ring.mul]
          simp only [bind_ok]
          rw [hf.ring.mul]
          simp only [bind_ok]
          rw [hf.ring.add]
          simp only [bind_ok]
          step with vec_push_spec w4 _ hwl as ⟨ v5, hv5 ⟩
          step as ⟨ j1, hj1 ⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          have hwj : M.weight j.val = (1 - w1) * e0 + w1 * e1 := by
            simp [RoundModel.weight, RoundModel.sumFun, hd, ← heq, ofOpt, he0, he1]
          rw [hv5, hw, hj1, List.range_succ, List.map_append]
          simp [hwj]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : j.val = n.val := by scalar_tac
      rw [hw, this, hn]
  · exact ⟨by simp, by simp [hv4]⟩

/-- `finish` computes the claim weights of `M` and checks the left-out entry. -/
theorem finish_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (self : round.Round E) (M : RoundModel E)
    (hwf : ({ M with left := none } : RoundModel E).WellFormed)
    (hF : Fields M self.n self.points self.finite self.inv_denoms)
    (hdom : self.domain.val = M.domain) (heq : ofOpt self.eq = M.eq)
    (hleft : ofOptUsize self.omit = M.left) :
    round.Round.finish inst self ⦃ p =>
      p.1 = core.result.Result.Ok () → Represents p.2 M ⦄ := by
  unfold round.Round.finish
  have hn := hF.n
  split
  · rename_i hom
    step with vec_clear_spec as ⟨ c, hc ⟩
    step with finish_outer0_spec inst hf M hwf hF self.domain c self.inv_w_omit self.eq
      hdom heq hc as ⟨ w, hw ⟩
    rw [hf.ring.one]
    simp only [bind_ok]
    refine (WP.spec_ok _).mpr ?_
    intro _
    have hl : M.left = none := by rw [← hleft, hom]; rfl
    refine ⟨⟨hwf.n_pos, hwf.pts, hwf.domain_eq, fun o ho => ?_⟩,
      ⟨hF.n, hF.points, hF.finite, hF.inv_denoms⟩, hdom, hw, hleft, fun o ho => ?_, heq⟩
    · rw [hl] at ho; cases ho
    · rw [hl] at ho; cases ho
  · rename_i o hom
    have hl : M.left = some o.val := by rw [← hleft, hom]; rfl
    by_cases hge : o >= self.n
    · simp only [hge, ↓reduceIte]
      refine (WP.spec_ok _).mpr ?_
      intro h; cases h
    · simp only [hge, ↓reduceIte]
      have hoM : o.val < M.n := by scalar_tac
      step with vec_clear_spec as ⟨ c, hc ⟩
      step with finish_outer1_spec inst hf M hwf hF self.domain c o self.inv_w_omit self.eq
        hdom heq hc as ⟨ w, hw ⟩
      step with vec_index_spec w o (by rw [hw]; simp; exact hoM) as ⟨ t, ht ⟩
      have htw : t = M.weight o.val := by
        rw [ht, hw]; simp [List.getD_eq_getElem?_getD, hoM]
      rw [hf.inverse_spec]
      simp only [bind_ok]
      by_cases hz : t = 0
      · simp only [hz, ↓reduceIte, core.option.Option.ok_or, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
          core.convert.From.Blanket.from]
        refine (WP.spec_ok _).mpr ?_
        intro h; cases h
      · simp only [hz, ↓reduceIte, core.option.Option.ok_or, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
        refine (WP.spec_ok _).mpr ?_
        intro _
        refine ⟨⟨hwf.n_pos, hwf.pts, hwf.domain_eq, fun o' ho' => ?_⟩,
          ⟨hF.n, hF.points, hF.finite, hF.inv_denoms⟩, hdom, hw, hleft, fun o' ho' => ?_, heq⟩
        · rw [hl] at ho'; cases ho'
          exact ⟨hoM, by rw [← htw]; exact hz⟩
        · rw [hl] at ho'; cases ho'
          rw [htw]

omit [Field E] in
theorem vec_new_spec' (T : Type) : alloc.vec.Vec.new T ⦃ r => r.val = [] ⦄ := by
  simp [alloc.vec.Vec.new, rust_primitives.sequence.seq_empty]
  exact (WP.spec_ok _).mpr rfl

theorem empty_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (n : Std.Usize) (om : core.option.Option Std.Usize) :
    round.Round.empty inst n om ⦃ r =>
      r.n = n ∧ r.points.val = [] ∧ r.finite.val = [] ∧ r.inv_denoms.val = [] ∧
        r.domain.val = [] ∧ r.omit = om ∧ r.eq = core.option.Option.None ⦄ := by
  unfold round.Round.empty
  step with vec_new_spec' as ⟨ v, hv ⟩
  step with vec_new_spec' as ⟨ v1, hv1 ⟩
  rw [hf.ring.one]
  simp only [bind_ok]
  exact (WP.spec_ok _).mpr ⟨rfl, hv, hv1, hv1, hv1, rfl, rfl⟩

/-- The model of a coefficient-form round is well formed apart from `left`. -/
theorem coeff_wf (n : ℕ) (eq : Option E) (domain : List E) (hde : domain = [] ∨ eq = none) :
    ({ n := n + 1, pts := [], domain := domain, eq := eq, left := none } :
      RoundModel E).WellFormed :=
  ⟨by simp, Or.inl rfl, hde, fun o h => by cases h⟩

/-! ## `values_with` -/

omit [Field E] in
theorem slice_len_spec {T : Type} (s : Slice T) :
    core.slice.Slice.len s ⦃ r => r.val = s.val.length ⦄ := by
  unfold core.slice.Slice.len rust_primitives.slice.slice_length
  exact (WP.spec_ok _).mpr (by scalar_tac)

omit [Field E] in
/-- The first loop of `values_with`: copy the points, collect the finite ones and
count the infinities. -/
theorem values_loop0_spec (points : Slice (Point E)) (n : Std.Usize)
    (hn : n.val = points.val.length) (v : alloc.vec.Vec (Point E)) (v1 : alloc.vec.Vec E)
    (hv : v.val = []) (hv1 : v1.val = []) :
    round.Round.values_with_loop0 points n v v1 0#usize 0#usize ⦃ res =>
      res.1.val = points.val ∧ res.2.1.val = (points.val.map ofPoint).filterMap id ∧
      res.2.2.val = ((points.val.map ofPoint).filter Option.isNone).length ⦄ := by
  unfold round.Round.values_with_loop0
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec (Point E) × alloc.vec.Vec E × Std.Usize × Std.Usize =>
      n.val - p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ n.val ∧ p.1.val = points.val.take p.2.2.2.val ∧
      p.2.1.val = ((points.val.take p.2.2.2.val).map ofPoint).filterMap id ∧
      p.2.2.1.val = (((points.val.take p.2.2.2.val).map ofPoint).filter Option.isNone).length)
  · rintro ⟨w, w1, inf, i⟩ ⟨hi, hw, hw1, hinf⟩
    simp only at hi hw hw1 hinf
    unfold round.Round.values_with_loop0.body
    by_cases hlt : i < n
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < points.val.length := by scalar_tac
      have hwl : w.val.length < Std.Usize.max := by
        rw [hw]; simp; scalar_tac
      have hw1l : w1.val.length ≤ i.val := by
        rw [hw1]
        refine le_trans (List.length_filterMap_le _ _) ?_
        simp
      have hinfl : inf.val ≤ i.val := by
        rw [hinf]
        refine le_trans (List.length_filter_le _ _) ?_
        simp
      step as ⟨ p, hp, hpeq ⟩
      have htake : points.val.take (i.val + 1) = points.val.take i.val ++ [p] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hiv, ← hpeq]; rfl
      cases p with
      | Finite x =>
        simp only []
        step with vec_push_spec w1 x (by scalar_tac) as ⟨ w2, hw2 ⟩
        step with vec_push_spec w _ hwl as ⟨ w3, hw3 ⟩
        step as ⟨ i1, hi1 ⟩
        refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
        · rw [hw3, hw, hi1, htake]
        · rw [hw2, hw1, hi1, htake]; simp [ofPoint]
        · rw [hinf, hi1, htake]; simp [ofPoint]
      | Infinity =>
        simp only []
        step as ⟨ inf1, hinf1 ⟩
        step with vec_push_spec w _ hwl as ⟨ w3, hw3 ⟩
        step as ⟨ i1, hi1 ⟩
        refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
        · rw [hw3, hw, hi1, htake]
        · rw [hw1, hi1, htake]; simp [ofPoint]
        · rw [hinf1, hinf, hi1, htake]; simp [ofPoint]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : i.val = points.val.length := by scalar_tac
      rw [this, List.take_length] at hw hw1 hinf
      exact ⟨hw, hw1, hinf⟩
  · refine ⟨by scalar_tac, by simp [hv], by simp [hv1], by simp⟩

theorem foldr_mul_eq_prod {α : Type} (f : α → E) (l : List α) :
    l.foldr (fun b p => f b * p) 1 = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem denom_eq_prod (xs : List E) (a : ℕ) :
    RoundModel.denom xs a = (((List.range xs.length).filter (fun b => b ≠ a)).map
      (fun b => xs.getD a 0 - xs.getD b 0)).prod :=
  foldr_mul_eq_prod _ _

/-- Nonzero Lagrange denominators mean distinct points. -/
theorem nodup_of_denom (xs : List E) (h : ∀ a < xs.length, RoundModel.denom xs a ≠ 0) :
    xs.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j hij
  by_contra hne
  apply h i.val i.isLt
  rw [denom_eq_prod]
  apply List.prod_eq_zero
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  refine ⟨j.val, ⟨j.isLt, ?_⟩, ?_⟩
  · simp only [ne_eq, decide_eq_true_eq]
    intro e; exact hne (Fin.ext e.symm)
  · simp only [List.get_eq_getElem] at hij
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt]
    simp [hij]

theorem values_inner1_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (v : alloc.vec.Vec E) (m a : Std.Usize) (hm : m.val = v.val.length) (ha : a.val < m.val) :
    round.Round.values_with_loop1_loop0 inst v m a 1 0#usize ⦃ d =>
      d = RoundModel.denom v.val a.val ⦄ := by
  unfold round.Round.values_with_loop1_loop0
  apply loop.spec_decr_nat (fun p : E × Std.Usize => m.val - p.2.val)
    (fun p => p.2.val ≤ m.val ∧ p.1 = (((List.range p.2.val).filter (fun b => b ≠ a.val)).map
        (fun b => v.val.getD a.val 0 - v.val.getD b 0)).prod)
  · rintro ⟨d, b⟩ ⟨hb, hd⟩
    simp only at hb hd
    unfold round.Round.values_with_loop1_loop0.body
    by_cases hlt : b < m
    · simp only [hlt, ↓reduceIte]
      have hbv : b.val < v.val.length := by scalar_tac
      by_cases hba : b = a
      · subst hba
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        step as ⟨ b1, hb1 ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hd, hb1, List.range_succ, List.filter_append]
        simp
      · have hne : (b != a) = true := by simp [hba]
        simp only [hne, ↓reduceIte]
        step with vec_index_spec v a (by scalar_tac) as ⟨ t, ht ⟩
        step with vec_index_spec v b hbv as ⟨ t1, ht1 ⟩
        rw [hf.ring.sub]
        simp only [bind_ok]
        rw [hf.ring.mul]
        simp only [bind_ok]
        step as ⟨ b1, hb1 ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have hbav : b.val ≠ a.val := fun e => hba (UScalar.eq_of_val_eq e)
        rw [hd, hb1, List.range_succ, List.filter_append]
        simp [hbav, ht, ht1]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : b.val = m.val := by scalar_tac
      rw [hd, this, hm, denom_eq_prod]
  · exact ⟨by simp, by simp⟩

theorem values_outer1_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (v v1 : alloc.vec.Vec E) (m : Std.Usize) (hm : m.val = v.val.length) (hv1 : v1.val = []) :
    round.Round.values_with_loop1 inst v v1 m true 0#usize ⦃ res =>
      res.2 = true →
        res.1.val = (List.range v.val.length).map (fun a => (RoundModel.denom v.val a)⁻¹) ∧
        ∀ a < v.val.length, RoundModel.denom v.val a ≠ 0 ⦄ := by
  unfold round.Round.values_with_loop1
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec E × Bool × Std.Usize => m.val - p.2.2.val)
    (fun p => p.2.2.val ≤ m.val ∧ (p.2.1 = true →
      p.1.val = (List.range p.2.2.val).map (fun a => (RoundModel.denom v.val a)⁻¹) ∧
        ∀ a < p.2.2.val, RoundModel.denom v.val a ≠ 0))
  · rintro ⟨w, d, a⟩ ⟨ha, hinv⟩
    simp only at ha hinv
    unfold round.Round.values_with_loop1.body
    by_cases hlt : a < m
    · simp only [hlt, ↓reduceIte]
      cases d
      · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro h; cases h
      · simp only [↓reduceIte]
        obtain ⟨hw, hnz⟩ := hinv rfl
        rw [hf.ring.one]
        simp only [bind_ok]
        step with values_inner1_spec inst hf v m a hm (by scalar_tac) as ⟨ d1, hd1 ⟩
        rw [hf.inverse_spec]
        simp only [bind_ok]
        by_cases hz : d1 = 0
        · simp only [hz, ↓reduceIte]
          step as ⟨ a1, ha1 ⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          intro h; cases h
        · simp only [hz, ↓reduceIte]
          have hwl : w.val.length < Std.Usize.max := by rw [hw]; simp; scalar_tac
          step with vec_push_spec w _ hwl as ⟨ w2, hw2 ⟩
          step as ⟨ a1, ha1 ⟩
          refine ⟨by scalar_tac, fun _ => ⟨?_, ?_⟩, by scalar_tac⟩
          · rw [hw2, hw, ha1, List.range_succ, List.map_append, hd1]; rfl
          · intro a' ha'
            rcases (show a' < a.val ∨ a' = a.val by scalar_tac) with h | h
            · exact hnz a' h
            · rw [h, ← hd1]; exact hz
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : a.val = m.val := by scalar_tac
      rw [this, hm] at hinv
      exact hinv
  · exact ⟨by simp, fun _ => ⟨by simp [hv1], fun a h => by simp at h⟩⟩

theorem values_inner2_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (v : alloc.vec.Vec E) (m a : Std.Usize) (hm : m.val = v.val.length) (ha : a.val < m.val) :
    round.Round.values_with_loop2_loop0 inst v m a 1 0#usize ⦃ d =>
      d = RoundModel.denom v.val a.val ⦄ := by
  unfold round.Round.values_with_loop2_loop0
  apply loop.spec_decr_nat (fun p : E × Std.Usize => m.val - p.2.val)
    (fun p => p.2.val ≤ m.val ∧ p.1 = (((List.range p.2.val).filter (fun b => b ≠ a.val)).map
        (fun b => v.val.getD a.val 0 - v.val.getD b 0)).prod)
  · rintro ⟨d, b⟩ ⟨hb, hd⟩
    simp only at hb hd
    unfold round.Round.values_with_loop2_loop0.body
    by_cases hlt : b < m
    · simp only [hlt, ↓reduceIte]
      have hbv : b.val < v.val.length := by scalar_tac
      by_cases hba : b = a
      · subst hba
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        step as ⟨ b1, hb1 ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hd, hb1, List.range_succ, List.filter_append]
        simp
      · have hne : (b != a) = true := by simp [hba]
        simp only [hne, ↓reduceIte]
        step with vec_index_spec v a (by scalar_tac) as ⟨ t, ht ⟩
        step with vec_index_spec v b hbv as ⟨ t1, ht1 ⟩
        rw [hf.ring.sub]
        simp only [bind_ok]
        rw [hf.ring.mul]
        simp only [bind_ok]
        step as ⟨ b1, hb1 ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have hbav : b.val ≠ a.val := fun e => hba (UScalar.eq_of_val_eq e)
        rw [hd, hb1, List.range_succ, List.filter_append]
        simp [hbav, ht, ht1]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : b.val = m.val := by scalar_tac
      rw [hd, this, hm, denom_eq_prod]
  · exact ⟨by simp, by simp⟩

theorem values_outer2_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (v v1 : alloc.vec.Vec E) (m : Std.Usize) (hm : m.val = v.val.length) (hv1 : v1.val = []) :
    round.Round.values_with_loop2 inst v v1 m true 0#usize ⦃ res =>
      res.2 = true →
        res.1.val = (List.range v.val.length).map (fun a => (RoundModel.denom v.val a)⁻¹) ∧
        ∀ a < v.val.length, RoundModel.denom v.val a ≠ 0 ⦄ := by
  unfold round.Round.values_with_loop2
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec E × Bool × Std.Usize => m.val - p.2.2.val)
    (fun p => p.2.2.val ≤ m.val ∧ (p.2.1 = true →
      p.1.val = (List.range p.2.2.val).map (fun a => (RoundModel.denom v.val a)⁻¹) ∧
        ∀ a < p.2.2.val, RoundModel.denom v.val a ≠ 0))
  · rintro ⟨w, d, a⟩ ⟨ha, hinv⟩
    simp only at ha hinv
    unfold round.Round.values_with_loop2.body
    by_cases hlt : a < m
    · simp only [hlt, ↓reduceIte]
      cases d
      · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro h; cases h
      · simp only [↓reduceIte]
        obtain ⟨hw, hnz⟩ := hinv rfl
        rw [hf.ring.one]
        simp only [bind_ok]
        step with values_inner2_spec inst hf v m a hm (by scalar_tac) as ⟨ d1, hd1 ⟩
        rw [hf.inverse_spec]
        simp only [bind_ok]
        by_cases hz : d1 = 0
        · simp only [hz, ↓reduceIte]
          step as ⟨ a1, ha1 ⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          intro h; cases h
        · simp only [hz, ↓reduceIte]
          have hwl : w.val.length < Std.Usize.max := by rw [hw]; simp; scalar_tac
          step with vec_push_spec w _ hwl as ⟨ w2, hw2 ⟩
          step as ⟨ a1, ha1 ⟩
          refine ⟨by scalar_tac, fun _ => ⟨?_, ?_⟩, by scalar_tac⟩
          · rw [hw2, hw, ha1, List.range_succ, List.map_append, hd1]; rfl
          · intro a' ha'
            rcases (show a' < a.val ∨ a' = a.val by scalar_tac) with h | h
            · exact hnz a' h
            · rw [h, ← hd1]; exact hz
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : a.val = m.val := by scalar_tac
      rw [this, hm] at hinv
      exact hinv
  · exact ⟨by simp, fun _ => ⟨by simp [hv1], fun a h => by simp at h⟩⟩

theorem coefficients_with_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (degree : Std.Usize) (omit' : core.option.Option Std.Usize) (eq : core.option.Option E) :
    round.Round.coefficients_with inst degree omit' eq ⦃ res =>
      ∀ r, res = core.result.Result.Ok r →
        Represents r { n := degree.val + 1, pts := [], domain := [], eq := ofOpt eq,
                       left := ofOptUsize omit' } ⦄ := by
  unfold round.Round.coefficients_with
  step with checked_add_spec as ⟨ o, ho ⟩
  cases o with
  | none =>
    simp only [core.option.Option.ok_or, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket.from]
    exact (WP.spec_ok _).mpr (by intro r h; cases h)
  | some val =>
    have hval := ho val rfl
    simp only [core.option.Option.ok_or, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
    step with empty_spec inst hf as ⟨ r1, hn, hp, hfi, hinv, hd, hom, _ ⟩
    step with finish_spec inst hf { r1 with eq := eq }
      { n := degree.val + 1, pts := [], domain := [], eq := ofOpt eq, left := ofOptUsize omit' }
      (coeff_wf degree.val (ofOpt eq) [] (Or.inl rfl))
      ⟨by show r1.n.val = degree.val + 1; rw [hn, hval],
        by show r1.points.val.map ofPoint = []; rw [hp]; rfl,
        by show r1.finite.val = []; rw [hfi],
        by show r1.inv_denoms.val = _; rw [hinv]; rfl⟩
      hd rfl (by show ofOptUsize r1.omit = _; rw [hom]) as ⟨ r2, r3, hp' ⟩
    cases r2 with
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_ok]
      refine (WP.spec_ok _).mpr ?_
      intro r h
      cases h
      exact hp' rfl
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
        core.convert.From.Blanket.from]
      exact (WP.spec_ok _).mpr (by intro r h; cases h)

theorem values_with_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (points : Slice (Point E)) (omit' : core.option.Option Std.Usize)
    (eq : core.option.Option E) :
    round.Round.values_with inst points omit' eq ⦃ res =>
      ∀ r, res = core.result.Result.Ok r →
        Represents r { n := points.val.length, pts := points.val.map ofPoint, domain := [],
                       eq := ofOpt eq, left := ofOptUsize omit' } ⦄ := by
  unfold round.Round.values_with
  step with slice_len_spec as ⟨ n, hn ⟩
  by_cases hn0 : n = 0#usize
  · simp only [hn0, ↓reduceIte]
    exact (WP.spec_ok _).mpr (by intro r h; cases h)
  · simp only [hn0, ↓reduceIte]
    have hnpos : 0 < n.val := by
      rcases Nat.eq_zero_or_pos n.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) hn0
      · exact h
    step with empty_spec inst hf as ⟨ r, hrn, hrp, hrf, hri, hrd, hro, hre ⟩
    step with values_loop0_spec points n hn r.points r.finite hrp hrf as
      ⟨ v, v1, inf, hv, hv1, hinf ⟩
    by_cases hgt : inf > 1#usize
    · simp only [hgt, ↓reduceIte]
      exact (WP.spec_ok _).mpr (by intro r h; cases h)
    · simp only [hgt, ↓reduceIte]
      have hinf1 : ((points.val.map ofPoint).filter Option.isNone).length ≤ 1 := by
        rw [← hinf]; scalar_tac
      by_cases h1 : inf = 1#usize
      · simp only [h1, ↓reduceIte]
        by_cases hn1 : n = 1#usize
        · simp only [hn1, ↓reduceIte]
          exact (WP.spec_ok _).mpr (by intro r h; cases h)
        · simp only [hn1, ↓reduceIte]
          have hcond : ((points.val.map ofPoint).filter Option.isNone).length = 1 →
              2 ≤ points.val.length := by
            intro _
            have : n.val ≠ 1 := fun e => hn1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
            omega
          step with vec_len_spec as ⟨ m, hm ⟩
          step with values_outer1_spec inst hf v1 r.inv_denoms m hm hri as ⟨ v2, distinct, hd ⟩
          cases distinct
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact (WP.spec_ok _).mpr (by intro r h; cases h)
          · simp only [↓reduceIte]
            obtain ⟨hv2, hnz⟩ := hd rfl
            step with finish_spec inst hf
              { r with points := v, finite := v1, inv_denoms := v2, eq := eq }
              { n := points.val.length, pts := points.val.map ofPoint, domain := [], eq := ofOpt eq,
                left := ofOptUsize omit' }
              ⟨by show 0 < points.val.length; omega,
                Or.inr ⟨by simp, hinf1, hcond, by
                  show ((points.val.map ofPoint).filterMap id).Nodup
                  rw [← hv1]; exact nodup_of_denom _ hnz⟩,
                Or.inl rfl, fun o h => by cases h⟩
              ⟨by show r.n.val = _; rw [hrn, hn],
                by show v.val.map ofPoint = _; rw [hv],
                by show v1.val = _; rw [hv1]; rfl,
                by show v2.val = _; rw [hv2, hv1]; rfl⟩
              hrd rfl (by show ofOptUsize r.omit = _; rw [hro]) as ⟨ r2, r3, hp' ⟩
            cases r2 with
            | Ok u =>
              simp only [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_ok]
              refine (WP.spec_ok _).mpr ?_
              intro r h
              cases h
              exact hp' rfl
            | Err e =>
              simp only [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_ok,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
                core.convert.From.Blanket.from]
              exact (WP.spec_ok _).mpr (by intro r h; cases h)
      · simp only [h1, ↓reduceIte]
        have hcond : ((points.val.map ofPoint).filter Option.isNone).length = 1 →
            2 ≤ points.val.length := by
          intro h
          exfalso
          apply h1
          apply UScalar.eq_of_val_eq
          rw [hinf, h]
          rfl
        step with vec_len_spec as ⟨ m, hm ⟩
        step with values_outer2_spec inst hf v1 r.inv_denoms m hm hri as ⟨ v2, distinct, hd ⟩
        cases distinct
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (WP.spec_ok _).mpr (by intro r h; cases h)
        · simp only [↓reduceIte]
          obtain ⟨hv2, hnz⟩ := hd rfl
          step with finish_spec inst hf
            { r with points := v, finite := v1, inv_denoms := v2, eq := eq }
            { n := points.val.length, pts := points.val.map ofPoint, domain := [], eq := ofOpt eq,
              left := ofOptUsize omit' }
            ⟨by show 0 < points.val.length; omega,
              Or.inr ⟨by simp, hinf1, hcond, by
                show ((points.val.map ofPoint).filterMap id).Nodup
                rw [← hv1]; exact nodup_of_denom _ hnz⟩,
              Or.inl rfl, fun o h => by cases h⟩
            ⟨by show r.n.val = _; rw [hrn, hn],
              by show v.val.map ofPoint = _; rw [hv],
              by show v1.val = _; rw [hv1]; rfl,
              by show v2.val = _; rw [hv2, hv1]; rfl⟩
            hrd rfl (by show ofOptUsize r.omit = _; rw [hro]) as ⟨ r2, r3, hp' ⟩
          cases r2 with
          | Ok u =>
            simp only [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_ok]
            refine (WP.spec_ok _).mpr ?_
            intro r h
            cases h
            exact hp' rfl
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
              core.convert.From.Blanket.from]
            exact (WP.spec_ok _).mpr (by intro r h; cases h)

/-! ## `domain_sum` -/

omit [Field E] in
theorem slice_is_empty_spec {T : Type} (s : Slice T) :
    core.slice.Slice.is_empty s ⦃ b => (b = true ↔ s.val = []) ⦄ := by
  unfold core.slice.Slice.is_empty core.slice.Slice.len rust_primitives.slice.slice_length
  simp only [bind_ok]
  refine (WP.spec_ok _).mpr ?_
  simp
  constructor
  · intro h
    have h1 : (Slice.len s).val = 0 := by rw [h]; rfl
    simp at h1
    exact h1
  · intro h
    have h1 : (Slice.len s).val = (0#usize).val := by simp [h]
    exact UScalar.eq_of_val_eq h1

omit [Field E] in
theorem mapM_clone {T : Type} (cl : core.clone.Clone T) (h : ∀ x, cl.clone x = ok x)
    (l : List T) : l.mapM cl.clone = ok l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, h, ih]
    simp
    exact (map_pure (List.cons a) l : (List.cons a <$> (pure l : RustM _)) = pure (a :: l))

omit [Field E] in
theorem extend_spec {T : Type} (cl : core.clone.Clone T) (h : ∀ x, cl.clone x = ok x)
    (v : alloc.vec.Vec T) (s : Slice T) (hl : v.val.length + s.val.length ≤ Std.Usize.max) :
    alloc.vec.Vec.extend_from_slice cl v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice rust_primitives.sequence.seq_extend
  simp only [mapM_clone cl h, RustM.match.ok]
  simp [hl]
  exact (WP.spec_ok _).mpr (by simp)

/-- `domain_sum_spec` when `clone` on the field is the identity (as for every
`Copy` type in Rust). `domain_sum` copies the domain with `extend_from_slice`,
which calls `clone`; `FieldLawful` says nothing about `clone`. -/
theorem domain_sum_spec_of_clone (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (hclone : ∀ x, inst.RingElementInst.coremarkerCopyInst.cloneCloneInst.clone x = ok x)
    (domain : Slice E) (degree : Std.Usize) (omit' : core.option.Option Std.Usize) :
    round.Round.domain_sum inst domain degree omit' ⦃ res =>
      ∀ r, res = core.result.Result.Ok r →
        Represents r { n := degree.val + 1, pts := [], domain := domain.val, eq := none,
                       left := ofOptUsize omit' } ⦄ := by
  unfold round.Round.domain_sum
  step with slice_is_empty_spec as ⟨ b, hb ⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step with checked_add_spec as ⟨ o, ho ⟩
    cases o with
    | none =>
      simp only [core.option.Option.ok_or, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
        core.convert.From.Blanket.from]
      exact (WP.spec_ok _).mpr (by intro r h; cases h)
    | some val =>
      have hval := ho val rfl
      simp only [core.option.Option.ok_or, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
      step with empty_spec inst hf as ⟨ r1, hn, hp, hfi, hinv, hd, hom, hre ⟩
      step with extend_spec _ hclone r1.domain domain (by rw [hd]; simp) as ⟨ v, hv ⟩
      step with finish_spec inst hf { r1 with domain := v }
        { n := degree.val + 1, pts := [], domain := domain.val, eq := none,
          left := ofOptUsize omit' }
        (coeff_wf degree.val none domain.val (Or.inr rfl))
        ⟨by show r1.n.val = degree.val + 1; rw [hn, hval],
          by show r1.points.val.map ofPoint = []; rw [hp]; rfl,
          by show r1.finite.val = []; rw [hfi],
          by show r1.inv_denoms.val = _; rw [hinv]; rfl⟩
        (by show v.val = domain.val; rw [hv, hd]; rfl)
        (by show ofOpt r1.eq = none; rw [hre]; rfl)
        (by show ofOptUsize r1.omit = _; rw [hom]) as ⟨ r2, r3, hp' ⟩
      cases r2 with
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_ok]
        refine (WP.spec_ok _).mpr ?_
        intro r h
        cases h
        exact hp' rfl
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
          core.convert.From.Blanket.from]
        exact (WP.spec_ok _).mpr (by intro r h; cases h)
  · simp only [↓reduceIte]
    exact (WP.spec_ok _).mpr (by intro r h; cases h)

/-- `domain_sum` returns a round that represents the univariate-skip model. It
copies the domain with `extend_from_slice`, which calls `clone`; `RingLawful`
includes that `clone` is the identity. -/
theorem domain_sum_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (domain : Slice E) (degree : Std.Usize) (omit' : core.option.Option Std.Usize) :
    round.Round.domain_sum inst domain degree omit' ⦃ res =>
      ∀ r, res = core.result.Result.Ok r →
        Represents r { n := degree.val + 1, pts := [], domain := domain.val, eq := none,
                       left := ofOptUsize omit' } ⦄ :=
  domain_sum_spec_of_clone inst hf hf.ring.clone domain degree omit'

theorem set_eq_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (r : round.Round E) (M : RoundModel E) (hr : Represents r M) (w : E) :
    round.Round.set_eq inst r w ⦃ p =>
      p.1 = core.result.Result.Ok () → Represents p.2 { M with eq := some w } ⦄ := by
  unfold round.Round.set_eq
  step with vec_is_empty_wp as ⟨ b, hb ⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).mpr (by intro h; cases h)
  · simp only [↓reduceIte]
    have hd : M.domain = [] := by rw [← hr.domain]; exact hb.mp rfl
    exact finish_spec inst hf { r with eq := core.option.Option.Some w } { M with eq := some w }
      ⟨hr.wf.n_pos, hr.wf.pts, Or.inl hd, fun o h => by cases h⟩
      ⟨hr.basis.n, hr.basis.points, hr.basis.finite, hr.basis.inv_denoms⟩
      hr.domain rfl hr.left

theorem with_eq_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (r : round.Round E) (M : RoundModel E) (hr : Represents r M) (w : E) :
    round.Round.with_eq inst r w ⦃ res =>
      ∀ r', res = core.result.Result.Ok r' → Represents r' { M with eq := some w } ⦄ := by
  unfold round.Round.with_eq
  step with set_eq_spec inst hf r M hr w as ⟨ r2, r3, h ⟩
  cases r2 with
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_ok]
    refine (WP.spec_ok _).mpr ?_
    intro r' h'
    cases h'
    exact h rfl
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket.from]
    exact (WP.spec_ok _).mpr (by intro r' h'; cases h')

end ark_sc.refine
