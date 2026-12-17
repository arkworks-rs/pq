import ScVerifier.Verification.Basics
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The trait methods of `Round`

`basis_at` evaluates the model's basis polynomial; `message_len`,
`check_row` and `next_rows` are the model's message length, claim weights,
and next-claim rows. -/

namespace ark_sc.refine

open Polynomial

variable {E : Type} [Field E]

/-- The coefficient of the claim in the next claim, before the eq factor:
`B_o(r) / w_o` with entry `o` left out, else zero. -/
noncomputable def RoundModel.leftCoef (M : RoundModel E) (r : E) : E :=
  match M.left with
  | some o => (M.basis o).eval r * (M.weight o)⁻¹
  | none => 0

/-! ## Helpers -/

omit [Field E] in
theorem vec_index_spec' {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) v i ⦃ r => r = v.val[i.val] ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref
  simp only [alloc.vec.Vec.as_slice, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get, rust_primitives.slice.slice_length,
    rust_primitives.slice.slice_index, bind_ok]
  step with seq_to_slice_spec as ⟨ s, hs ⟩
  split
  · step as ⟨ t, ht, ht2 ⟩
    subst ht2
    simp [hs]
  · rename_i hn
    exfalso
    have : i.val < s.val.length := by rw [hs]; exact h
    scalar_tac

omit [Field E] in
theorem ne_some_some (k c : Std.Usize) :
    core.cmp.PartialEq.ne.default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.Usize.Insts.CoreCmpPartialEqUsize)
      (core.option.Option.Some k) (core.option.Option.Some c) =
      ok (decide (some k.val ≠ some c.val)) := by
  simp [core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.Usize.Insts.CoreCmpPartialEqUsize]
  by_cases h : k = c
  · subst h; simp
  · have : k.val ≠ c.val := fun h' => h (UScalar.eq_of_val_eq h')
    simp [h, this]

omit [Field E] in
theorem ne_some_none (k : Std.Usize) :
    core.cmp.PartialEq.ne.default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.Usize.Insts.CoreCmpPartialEqUsize)
      (core.option.Option.Some k) core.option.Option.None = ok true := by
  simp [core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq]

theorem message_len_spec' (inst : ark_interop.FieldElement E) (r : round.Round E)
    (M : RoundModel E) (hr : Represents r M) :
    round.Round.Insts.Ark_scStepRule.message_len inst r ⦃ v => v.val = M.msgLen ⦄ := by
  unfold round.Round.Insts.Ark_scStepRule.message_len RoundModel.msgLen
  have hn := hr.basis.n
  have hpos := hr.wf.n_pos
  have hl := hr.left
  cases ho : r.«omit» with
  | none =>
    rw [ho] at hl
    simp only [ofOptUsize] at hl
    simp only [core.option.Option.is_some, bind_ok, ← hl, Option.isSome_none]
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    exact hn
  | some o =>
    rw [ho] at hl
    simp only [ofOptUsize] at hl
    simp only [core.option.Option.is_some, bind_ok, ← hl, Option.isSome_some, ite_true]
    step as ⟨ m, hm ⟩
    scalar_tac

/-! ## `basis_at` loops -/

theorem basis_at_loop0_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (i : Std.Usize) (r : E) :
    round.Round.basis_at_loop0 inst i r 1 0#usize ⦃ v => v = r ^ i.val ⦄ := by
  unfold round.Round.basis_at_loop0
  apply loop.spec_decr_nat (fun p : E × Std.Usize => i.val - p.2.val)
    (fun p => p.2.val ≤ i.val ∧ p.1 = r ^ p.2.val)
  · rintro ⟨p, k⟩ ⟨hk, hp⟩
    simp only at hk hp
    unfold round.Round.basis_at_loop0.body
    simp only []
    by_cases hlt : k < i
    · simp only [hlt, ↓reduceIte, hf.ring.mul, bind_ok]
      step as ⟨ k1, hk1 ⟩
      split_ands
      · scalar_tac
      · rw [hp, hk1, pow_succ]
      · scalar_tac
    · simp only [hlt, ↓reduceIte]
      simp only [WP.spec_ok]
      have : k.val = i.val := by scalar_tac
      rw [hp, this]
  · exact ⟨by simp, by simp⟩

omit [Field E] in
theorem basis_at_loop1_spec (v : alloc.vec.Vec (Point E)) (i : Std.Usize)
    (hi : i.val ≤ v.val.length) :
    round.Round.basis_at_loop1 v i 0#usize 0#usize ⦃ c =>
      c.val = (((v.val.map ofPoint).take i.val).filter Option.isSome).length ⦄ := by
  unfold round.Round.basis_at_loop1
  apply loop.spec_decr_nat (fun p : Std.Usize × Std.Usize => i.val - p.2.val)
    (fun p => p.2.val ≤ i.val ∧ p.1.val ≤ p.2.val ∧
      p.1.val = (((v.val.map ofPoint).take p.2.val).filter Option.isSome).length)
  · rintro ⟨c, k⟩ ⟨hk, hck, hc⟩
    simp only at hk hck hc
    unfold round.Round.basis_at_loop1.body
    simp only []
    by_cases hlt : k < i
    · simp only [hlt, ↓reduceIte]
      have hkv : k.val < v.val.length := by scalar_tac
      step with vec_index_spec' v k hkv as ⟨ p, hp ⟩
      have htake : (v.val.map ofPoint).take (k.val + 1) =
          (v.val.map ofPoint).take k.val ++ [ofPoint v.val[k.val]] := by
        rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem hkv]
        simp
      cases hpv : p with
      | Finite y =>
        have hof : ofPoint v.val[k.val] = some y := by rw [← hp, hpv]; rfl
        simp only [bind_ok, ite_true]
        step as ⟨ c1, hc1 ⟩
        step as ⟨ k1, hk1 ⟩
        split_ands
        · scalar_tac
        · scalar_tac
        · rw [hk1, htake, List.filter_append, List.length_append, hof, hc1, hc]
          simp
        · scalar_tac
      | Infinity =>
        have hof : ofPoint v.val[k.val] = none := by rw [← hp, hpv]; rfl
        simp only [bind_ok, Bool.false_eq_true, ite_false]
        step as ⟨ k1, hk1 ⟩
        split_ands
        · scalar_tac
        · scalar_tac
        · rw [hk1, htake, List.filter_append, List.length_append, hof, hc]
          simp
        · scalar_tac
    · simp only [hlt, ↓reduceIte]
      simp only [WP.spec_ok]
      have : k.val = i.val := by scalar_tac
      rw [hc, this]
  · exact ⟨by simp, by simp, by simp⟩

/-- The product `∏ (r − xs[k])` over `k < K` with `some k ≠ skip`, left to right. -/
noncomputable def lagProd (xs : List E) (r : E) (skip : Option ℕ) (K : ℕ) : E :=
  (((List.range K).filter (fun k => some k ≠ skip)).map (fun k => r - xs.getD k 0)).prod

theorem lagProd_succ_pos (xs : List E) (r : E) (skip : Option ℕ) (K : ℕ) (h : some K ≠ skip) :
    lagProd xs r skip (K + 1) = lagProd xs r skip K * (r - xs.getD K 0) := by
  unfold lagProd
  rw [List.range_succ, List.filter_append]
  simp [h]

theorem lagProd_succ_neg (xs : List E) (r : E) (skip : Option ℕ) (K : ℕ) (h : ¬ some K ≠ skip) :
    lagProd xs r skip (K + 1) = lagProd xs r skip K := by
  unfold lagProd
  rw [List.range_succ, List.filter_append]
  simp [h]

theorem eval_lagNum (xs : List E) (skip : Option ℕ) (r : E) :
    (RoundModel.lagNum xs skip).eval r = lagProd xs r skip xs.length := by
  unfold RoundModel.lagNum lagProd
  generalize ((List.range xs.length).filter (fun k => some k ≠ skip)) = L
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, eval_mul, eval_sub, eval_X,
      eval_C, ih]

theorem basis_at_loop2_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (v : alloc.vec.Vec E) (r : E) (c : Std.Usize) :
    round.Round.basis_at_loop2 inst v r c 1 0#usize ⦃ p =>
      p = lagProd v.val r (some c.val) v.val.length ⦄ := by
  unfold round.Round.basis_at_loop2
  apply loop.spec_decr_nat (fun p : E × Std.Usize => v.val.length - p.2.val)
    (fun p => p.2.val ≤ v.val.length ∧ p.1 = lagProd v.val r (some c.val) p.2.val)
  · rintro ⟨p, k⟩ ⟨hk, hp⟩
    simp only at hk hp
    unfold round.Round.basis_at_loop2.body
    simp only []
    step with vec_len_spec as ⟨ n, hn ⟩
    by_cases hlt : k < n
    · simp only [hlt, ↓reduceIte, ne_some_some, bind_ok]
      have hkv : k.val < v.val.length := by scalar_tac
      by_cases hkc : some k.val ≠ some c.val
      · rw [decide_eq_true hkc]
        simp only [↓reduceIte]
        step with vec_index_spec v k hkv as ⟨ t, ht ⟩
        simp only [hf.ring.sub, hf.ring.mul, bind_ok]
        step as ⟨ k1, hk1 ⟩
        split_ands
        · scalar_tac
        · rw [hk1, lagProd_succ_pos _ _ _ _ hkc, hp, ht]
        · scalar_tac
      · rw [decide_eq_false hkc]
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨ k1, hk1 ⟩
        split_ands
        · scalar_tac
        · rw [hk1, lagProd_succ_neg _ _ _ _ hkc, hp]
        · scalar_tac
    · simp only [hlt, ↓reduceIte]
      simp only [WP.spec_ok]
      have : k.val = v.val.length := by scalar_tac
      rw [hp, this]
  · exact ⟨by simp, by simp [lagProd]⟩

theorem basis_at_loop3_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (v : alloc.vec.Vec E) (r : E) :
    round.Round.basis_at_loop3 inst v r 1 0#usize ⦃ p =>
      p = lagProd v.val r none v.val.length ⦄ := by
  unfold round.Round.basis_at_loop3
  apply loop.spec_decr_nat (fun p : E × Std.Usize => v.val.length - p.2.val)
    (fun p => p.2.val ≤ v.val.length ∧ p.1 = lagProd v.val r none p.2.val)
  · rintro ⟨p, k⟩ ⟨hk, hp⟩
    simp only at hk hp
    unfold round.Round.basis_at_loop3.body
    simp only []
    step with vec_len_spec as ⟨ n, hn ⟩
    by_cases hlt : k < n
    · simp only [hlt, ↓reduceIte, ne_some_none, bind_ok]
      have hkv : k.val < v.val.length := by scalar_tac
      step with vec_index_spec v k hkv as ⟨ t, ht ⟩
      simp only [hf.ring.sub, hf.ring.mul, bind_ok]
      step as ⟨ k1, hk1 ⟩
      split_ands
      · scalar_tac
      · rw [hk1, lagProd_succ_pos _ _ _ _ (by simp), hp, ht]
      · scalar_tac
    · simp only [hlt, ↓reduceIte]
      simp only [WP.spec_ok]
      have : k.val = v.val.length := by scalar_tac
      rw [hp, this]
  · exact ⟨by simp, by simp [lagProd]⟩

/-! ## `check_row` loop -/

theorem check_row_loop_spec' (n : Std.Usize) (v : alloc.vec.Vec E) (row : Slice E)
    (hv : n.val ≤ v.val.length) (hr : n.val ≤ row.val.length) :
    round.Round.Insts.Ark_scStepRule.check_row_loop n v row 0#usize ⦃ res =>
      res.val.length = row.val.length ∧
      ∀ m, fn res m = if m < n.val then v.val.getD m 0 else fn row m ⦄ := by
  unfold round.Round.Insts.Ark_scStepRule.check_row_loop
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val ∧ p.1.val.length = row.val.length ∧
      ∀ m, fn p.1 m = if m < p.2.val then v.val.getD m 0 else fn row m)
  · rintro ⟨d, i⟩ ⟨hi, hlen, hd⟩
    simp only at hi hlen hd
    unfold round.Round.Insts.Ark_scStepRule.check_row_loop.body
    simp only []
    by_cases hlt : i < n
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < v.val.length := by scalar_tac
      have hid : i.val < d.val.length := by scalar_tac
      step with vec_index_spec v i hiv as ⟨ t, ht ⟩
      step as ⟨ s, hs1, hs ⟩
      step as ⟨ i2, hi2 ⟩
      split_ands
      · scalar_tac
      · rw [hs]; simp [hlen]
      · intro m
        rw [hs, fn_set _ _ _ _ hid, hd]
        by_cases hm : m = i.val
        · subst hm
          have h1 : i.val < i2.val := by scalar_tac
          simp [ht, h1]
        · have h2 : (m < i2.val) = (m < i.val) := propext (by scalar_tac)
          simp only [hm, ↓reduceIte, h2]
      · scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      refine ⟨hlen, fun m => ?_⟩
      have : i.val = n.val := by scalar_tac
      rw [hd, this]
  · refine ⟨by scalar_tac, rfl, fun m => ?_⟩
    simp

omit [Field E] in
theorem vec_is_empty_spec {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.is_empty v = ok (decide (v.val = [])) := by
  simp only [alloc.vec.Vec.is_empty, rust_primitives.sequence.seq_len, bind_ok]
  congr 1
  apply decide_eq_decide.mpr
  constructor <;> intro h
  · have : v.val.length = 0 := by scalar_tac
    exact List.eq_nil_of_length_eq_zero this
  · have : v.val.length = 0 := by simp [h]
    scalar_tac

omit [Field E] in
theorem filterMap_id_length (l : List (Option E)) :
    (l.filterMap id).length = (l.filter Option.isSome).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp_all

omit [Field E] in
theorem finIndex_lt (l : List (Option E)) (i : ℕ) (hi : i < l.length) (y : E)
    (hy : l[i] = some y) :
    ((l.take i).filter Option.isSome).length < (l.filterMap id).length := by
  rw [filterMap_id_length]
  conv_rhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
  simp [List.filter_append, hy]

theorem basis_at_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (r : round.Round E) (M : RoundModel E) (hb : BasisOK r M) (hwf : M.WellFormed)
    (i : Std.Usize) (hi : i.val < M.n) (x : E) :
    round.Round.basis_at inst r i x ⦃ v => v = (M.basis i.val).eval x ⦄ := by
  unfold round.Round.basis_at
  have hpts := hb.points
  rw [vec_is_empty_spec]
  simp only [bind_ok]
  by_cases hemp : r.points.val = []
  · have hM : M.pts = [] := by rw [← hpts, hemp]; rfl
    simp only [hemp, decide_true, ↓reduceIte, hf.ring.one, bind_ok]
    step with basis_at_loop0_spec inst hf i x as ⟨ v, hv ⟩
    rw [hv]
    simp [RoundModel.basis, hM]
  · have hM : M.pts ≠ [] := by rw [← hpts]; simpa using hemp
    simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlen : M.pts.length = M.n := by
      rcases hwf.pts with h | h
      · exact absurd h hM
      · exact h.1
    have hiv : i.val < r.points.val.length := by
      have : (r.points.val.map ofPoint).length = M.n := by rw [hpts, hlen]
      simp at this; omega
    step with vec_index_spec' r.points i hiv as ⟨ p, hp ⟩
    have hget : M.pts.getD i.val none = ofPoint p := by
      rw [← hpts, hp, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hiv]
      rfl
    cases hpv : p with
    | Finite y =>
      simp only []
      have hget' : M.pts.getD i.val none = some y := by rw [hget, hpv]; rfl
      step with basis_at_loop1_spec r.points i (by omega) as ⟨ c, hc ⟩
      have hcf : c.val = M.finIndex i.val := by
        rw [hc, hpts]; rfl
      simp only [hf.ring.one, bind_ok]
      step with basis_at_loop2_spec inst hf r.finite x c as ⟨ p2, hp2 ⟩
      have hcl : c.val < M.finite.length := by
        rw [hcf]
        unfold RoundModel.finIndex RoundModel.finite
        have hi' : i.val < M.pts.length := by omega
        apply finIndex_lt M.pts i.val hi' y
        rw [← hget', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
        rfl
      have hcl' : c.val < r.inv_denoms.val.length := by rw [hb.inv_denoms]; simpa using hcl
      step with vec_index_spec r.inv_denoms c hcl' as ⟨ t, ht ⟩
      rw [hf.ring.mul]
      simp only [WP.spec_ok]
      simp only [RoundModel.basis, hM, ↓reduceIte, hget', eval_mul, eval_C, eval_lagNum]
      rw [hp2, ht, hb.inv_denoms, hb.finite, ← hcf, mul_comm]
      congr 1
      simp [List.getD_eq_getElem?_getD, hcl]
    | Infinity =>
      simp only []
      have hget' : M.pts.getD i.val none = none := by rw [hget, hpv]; rfl
      simp only [hf.ring.one, bind_ok]
      step with basis_at_loop3_spec inst hf r.finite x as ⟨ p3, hp3 ⟩
      simp only [RoundModel.basis, hM, ↓reduceIte, hget', eval_lagNum]
      rw [hp3, hb.finite]

/-! ## `next_rows` loop -/

omit [Field E] in
theorem ne_opt (o : core.option.Option Std.Usize) (j : Std.Usize) :
    core.cmp.PartialEq.ne.default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.Usize.Insts.CoreCmpPartialEqUsize)
      o (core.option.Option.Some j) = ok (decide (some j.val ≠ ofOptUsize o)) := by
  cases o with
  | none =>
    simp [core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      ofOptUsize]
  | some k =>
    rw [ne_some_some]
    simp only [ofOptUsize]
    congr 1
    exact decide_eq_decide.mpr ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩

omit [Field E] in
theorem filter_range_len (n o : ℕ) :
    ((List.range n).filter (fun j => some j ≠ some o)).length = if o < n then n - 1 else n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n = o
    · subst h; simp
    · simp [h]
      split_ifs <;> omega

theorem filter_range_msgLen (M : RoundModel E) (hwf : M.WellFormed) :
    ((List.range M.n).filter (fun j => some j ≠ M.left)).length = M.msgLen := by
  unfold RoundModel.msgLen
  cases hl : M.left with
  | none => simp
  | some o =>
    have := (hwf.left o hl).1
    rw [filter_range_len]
    simp [this]

theorem next_rows_loop_spec' (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (r : round.Round E) (M : RoundModel E) (hr : Represents r M)
    (om : core.option.Option Std.Usize) (hom : ofOptUsize om = M.left) (eqv : core.option.Option E)
    (c S eo : E) (rows : Slice E) (hrl : rows.val.length = M.msgLen) :
    round.Round.Insts.Ark_scStepRule.next_rows_loop inst r.n r.points r.finite r.inv_denoms
      r.domain r.claim_w om r.inv_w_omit eqv c rows S eo 0#usize 0#usize ⦃ res =>
      res.val = ((List.range M.n).filter (fun j => some j ≠ M.left)).map
        (fun j => S * ((M.basis j).eval c - eo * M.weight j)) ⦄ := by
  have hn := hr.basis.n
  have hcw := hr.claim_w
  have hB := fun (j : Std.Usize) (hj : j.val < M.n) =>
    basis_at_spec inst hf (round.Round.mk r.n r.points r.finite r.inv_denoms r.domain r.claim_w
      om r.inv_w_omit eqv) M ⟨hr.basis.n, hr.basis.points, hr.basis.finite, hr.basis.inv_denoms⟩
      hr.wf j hj c
  let P : ℕ → Prop := fun j => some j ≠ M.left
  let g : ℕ → E := fun j => S * ((M.basis j).eval c - eo * M.weight j)
  have hmono : ∀ j ≤ M.n, ((List.range j).filter (fun j => some j ≠ M.left)).length ≤ M.msgLen := by
    intro j hj
    rw [← filter_range_msgLen M hr.wf]
    exact ((List.range_sublist.mpr hj).filter _).length_le
  unfold round.Round.Insts.Ark_scStepRule.next_rows_loop
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize × Std.Usize => M.n - p.2.2.val)
    (fun p => p.2.2.val ≤ M.n ∧
      p.2.1.val = ((List.range p.2.2.val).filter (fun j => some j ≠ M.left)).length ∧
      p.1.val.length = rows.val.length ∧
      ∀ m, fn p.1 m = if m < p.2.1.val then
        (((List.range p.2.2.val).filter (fun j => some j ≠ M.left)).map g).getD m 0
        else fn rows m)
  · rintro ⟨d, pos, j⟩ ⟨hj, hpos, hlen, hd⟩
    simp only at hj hpos hlen hd
    unfold round.Round.Insts.Ark_scStepRule.next_rows_loop.body
    simp only []
    by_cases hlt : j < r.n
    · simp only [hlt, ↓reduceIte, ne_opt, hom, bind_ok]
      have hjn : j.val < M.n := by scalar_tac
      have hrange : List.range (j.val + 1) = List.range j.val ++ [j.val] := List.range_succ
      by_cases hP : some j.val ≠ M.left
      · rw [decide_eq_true hP]
        simp only [↓reduceIte]
        have hjc : j.val < r.claim_w.val.length := by rw [hcw]; simpa using hjn
        have hposl : pos.val < d.val.length := by
          have := hmono (j.val + 1) (by omega)
          rw [hrange, List.filter_append, List.length_append,
            List.filter_cons_of_pos (by simpa using hP), List.filter_nil,
            List.length_singleton] at this
          omega
        step with hB j hjn as ⟨ t1, ht1 ⟩
        step with vec_index_spec r.claim_w j hjc as ⟨ t2, ht2 ⟩
        simp only [hf.ring.mul, hf.ring.sub, bind_ok]
        step as ⟨ s, hs1, hs ⟩
        step as ⟨ pos2, hpos2 ⟩
        step as ⟨ j1, hj1 ⟩
        have hL : (List.range j1.val).filter (fun j => some j ≠ M.left) =
            (List.range j.val).filter (fun j => some j ≠ M.left) ++ [j.val] := by
          rw [hj1, hrange, List.filter_append]; simp [hP]
        split_ands
        · scalar_tac
        · rw [hL, List.length_append, hpos2, hpos]; simp
        · rw [hs]; simp [hlen]
        · intro m
          rw [hs, fn_set _ _ _ _ hposl, hd, hL, List.map_append]
          by_cases hm : m = pos.val
          · subst hm
            have h1 : pos.val < pos2.val := by scalar_tac
            simp only [↓reduceIte, h1]
            rw [List.getD_append_right _ _ _ _ (by simp [hpos])]
            simp [hpos, ht1, ht2, hcw, g, List.getD_eq_getElem?_getD, hjn]
          · have h2 : (m < pos2.val) = (m < pos.val) := propext (by scalar_tac)
            simp only [hm, ↓reduceIte, h2]
            split_ifs with h3
            · rw [List.getD_append _ _ _ _ (by rw [List.length_map, ← hpos]; exact h3)]
            · rfl
        · scalar_tac
      · rw [decide_eq_false hP]
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨ j1, hj1 ⟩
        have hL : (List.range j1.val).filter (fun j => some j ≠ M.left) =
            (List.range j.val).filter (fun j => some j ≠ M.left) := by
          rw [hj1, hrange, List.filter_append]; simp [hP]
        split_ands
        · scalar_tac
        · rw [hL, hpos]
        · exact hlen
        · intro m; rw [hd, hL]
        · scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hjn : j.val = M.n := by scalar_tac
      rw [hjn] at hpos hd
      have hL := filter_range_msgLen M hr.wf
      apply List.ext_getElem
      · rw [hlen, hrl, List.length_map, hL]
      · intro m h1 h2
        have hm : m < pos.val := by rw [hpos, hL, ← hrl, ← hlen]; exact h1
        rw [fn_eq d m h1, hd]
        simp only [hm, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
        rfl
  · refine ⟨by simp, by simp, rfl, fun m => ?_⟩
    simp

theorem message_len_spec (inst : ark_interop.FieldElement E) (r : round.Round E)
    (M : RoundModel E) (hr : Represents r M) :
    round.Round.Insts.Ark_scStepRule.message_len inst r ⦃ v => v.val = M.msgLen ⦄ :=
  message_len_spec' inst r M hr

theorem check_row_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (r : round.Round E) (M : RoundModel E) (hr : Represents r M)
    (row : Slice E) (hlen : row.val.length = M.msgLen) :
    round.Round.Insts.Ark_scStepRule.check_row inst r row ⦃ p =>
      (M.left = none → p.1 = core.result.Result.Ok true ∧
        p.2.val = (List.range M.n).map M.weight) ∧
      (M.left ≠ none → p.1 = core.result.Result.Ok false) ⦄ := by
  have _ := hf
  unfold round.Round.Insts.Ark_scStepRule.check_row
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
  step with message_len_spec' inst r M hr as ⟨ ml, hml ⟩
  have heq : Slice.len row = ml := UScalar.eq_of_val_eq (by rw [hml, Slice.len_val, ← hlen])
  simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hl := hr.left
  cases ho : r.«omit» with
  | some o =>
    rw [ho] at hl
    simp only [ofOptUsize] at hl
    simp only [core.option.Option.is_some, bind_ok, ↓reduceIte, WP.spec_ok]
    exact ⟨fun h => absurd (hl.trans h) (Option.some_ne_none _), fun _ => trivial⟩
  | none =>
    rw [ho] at hl
    simp only [ofOptUsize] at hl
    simp only [core.option.Option.is_some, bind_ok, Bool.false_eq_true, ↓reduceIte]
    have hmsg : M.msgLen = M.n := by unfold RoundModel.msgLen; rw [← hl]; simp
    have hn := hr.basis.n
    have hcw := hr.claim_w
    have hv : r.n.val ≤ r.claim_w.val.length := by rw [hcw]; simp [hn]
    have hrw : r.n.val ≤ row.val.length := by rw [hlen, hmsg, hn]
    step with check_row_loop_spec' r.n r.claim_w row hv hrw as ⟨ row1, hl1, hrow1 ⟩
    refine ⟨fun _ => ?_, fun h => absurd hl.symm h⟩
    apply List.ext_getElem
    · rw [hl1, hlen, hmsg]; simp
    · intro m h1 h2
      have hm : m < M.n := by simpa using h2
      have hm' : m < r.n.val := by rw [hn]; exact hm
      rw [fn_eq row1 m h1, hrow1]
      simp only [hm', ↓reduceIte]
      rw [hcw]
      simp [List.getD_eq_getElem?_getD, hm]

theorem next_rows_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (r : round.Round E) (M : RoundModel E) (hr : Represents r M) (c : E)
    (coefs rows : Slice E) (hc : coefs.val.length = 1) (hrl : rows.val.length = M.msgLen) :
    round.Round.Insts.Ark_scStepRule.next_rows inst r c coefs rows ⦃ p =>
      p.1 = core.result.Result.Ok () ∧
      p.2.1.val = [M.scale c * M.leftCoef c] ∧
      p.2.2.val = ((List.range M.n).filter (fun j => some j ≠ M.left)).map
        (fun j => M.scale c * ((M.basis j).eval c - M.leftCoef c * M.weight j)) ⦄ := by
  have hB := fun (om : core.option.Option Std.Usize) (eqv : core.option.Option E)
      (j : Std.Usize) (hj : j.val < M.n) =>
    basis_at_spec inst hf (round.Round.mk r.n r.points r.finite r.inv_denoms r.domain r.claim_w
      om r.inv_w_omit eqv) M ⟨hr.basis.n, hr.basis.points, hr.basis.finite, hr.basis.inv_denoms⟩
      hr.wf j hj c
  have hl := hr.left
  have hiw := hr.inv_w_omit
  unfold round.Round.Insts.Ark_scStepRule.next_rows
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
  have hc1 : Slice.len coefs = 1#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hc)
  simp only [hc1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step with message_len_spec' inst r M hr as ⟨ ml, hml ⟩
  have heq : Slice.len rows = ml := UScalar.eq_of_val_eq (by rw [hml, Slice.len_val, ← hrl])
  simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have he := hr.eq
  obtain ⟨a, ha⟩ : ∃ a, coefs.val = [a] := List.length_eq_one_iff.mp hc
  cases hre : r.eq <;> rw [hre] at he
  on_goal 1 =>
    have hS : (1 : E) = M.scale c := by simp [RoundModel.scale, ← he, ofOpt]
    simp only [hf.ring.one, hf.ring.mul, bind_ok]
    generalize (1 : E) = S at hS ⊢
  on_goal 2 =>
    rename_i w
    have hS : (1 - w) * (1 - c) + w * c = M.scale c := by simp [RoundModel.scale, ← he, ofOpt]
    simp only [hf.ring.one, hf.ring.sub, hf.ring.mul, hf.ring.add, bind_ok]
    generalize (1 - w) * (1 - c) + w * c = S at hS ⊢
  all_goals
    cases ho : r.«omit» with
    | none =>
      have hlN : M.left = none := by rw [← hl, ho]; rfl
      simp only [hf.ring.zero, bind_ok]
      step as ⟨ cc, hcc1, hcc ⟩
      step with next_rows_loop_spec' inst hf r M hr core.option.Option.None (by rw [hlN]; rfl)
        _ c S 0 rows hrl as ⟨ rows1, hrows1 ⟩
      refine ⟨?_, ?_⟩
      · rw [hcc, Slice.set_val_eq, ha]
        simp [RoundModel.leftCoef, hlN, hS]
      · rw [hrows1, hS]
        simp [RoundModel.leftCoef, hlN]
    | some o =>
      have hlS : M.left = some o.val := by rw [← hl, ho]; rfl
      have hoN : o.val < M.n := (hr.wf.left o.val hlS).1
      step with hB (core.option.Option.Some o) _ o hoN as ⟨ t, ht ⟩
      step as ⟨ cc, hcc1, hcc ⟩
      step with next_rows_loop_spec' inst hf r M hr (core.option.Option.Some o)
        (by rw [hlS]; rfl) _ c S (t * r.inv_w_omit) rows hrl as ⟨ rows1, hrows1 ⟩
      have hlc : M.leftCoef c = t * r.inv_w_omit := by
        simp [RoundModel.leftCoef, hlS, ht, hiw o.val hlS]
      refine ⟨?_, ?_⟩
      · rw [hcc, Slice.set_val_eq, ha, hlc, hS]
        simp
      · rw [hrows1, hS, hlc]

end ark_sc.refine
