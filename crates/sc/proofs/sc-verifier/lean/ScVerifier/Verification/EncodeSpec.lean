import ScVerifier.Verification.Sumcheck
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # `Round::encode_coefficients`

The prover writes its round polynomial `q`, given by coefficients, as a
message of the round: the coefficients, or the values at the round's points
(the leading coefficient at infinity), with the left-out entry dropped.
`encode_coefficients_spec`: the message describes `q` (`polyOf`) for any
claim that `q` satisfies, so the verifier recovers `q` exactly. -/

namespace ark_sc.refine

open Polynomial

variable {F : Type} [Field F]

/-- The coordinate of `q` at entry `j`: its coefficient, its value at point
`j`, or its leading coefficient at infinity. -/
noncomputable def enc_coord (M : RoundModel F) (q : F[X]) (j : ℕ) : F :=
  if M.pts = [] then q.coeff j
  else
    match M.pts.getD j none with
    | some x => q.eval x
    | none => q.coeff (M.n - 1)

theorem enc_filterMap_getD (l : List (Option F)) (j : ℕ) (x : F) (h : l.getD j none = some x) :
    (l.filterMap id).getD ((l.take j).filter Option.isSome).length 0 = x := by
  induction l generalizing j with
  | nil => simp at h
  | cons a l ih =>
    cases j with
    | zero => simp at h; subst h; simp
    | succ j =>
      simp at h
      have := ih j h
      cases a <;> simpa using this

omit [Field F] in
theorem enc_finIndex_lt (l : List (Option F)) (i j : ℕ) (hij : i < j) (y : F)
    (h : l.getD i none = some y) :
    ((l.take i).filter Option.isSome).length < ((l.take j).filter Option.isSome).length := by
  have h' : (l.take j).getD i none = some y := by
    rw [← h]
    simp [List.getD_eq_getElem?_getD, hij]
  have := RoundModel.take_filter_lt (l.take j) i y h'
  rwa [List.take_take, Nat.min_eq_left hij.le] at this

theorem enc_lagProd_zero (xs : List F) (x : F) (skip : Option ℕ) (a : ℕ) (ha : a < xs.length)
    (hx : xs.getD a 0 = x) (hs : some a ≠ skip) :
    lagProd xs x skip xs.length = 0 := by
  unfold lagProd
  apply List.prod_eq_zero
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  exact ⟨a, ⟨ha, by simpa using hs⟩, by rw [hx, sub_self]⟩

theorem enc_lagProd_denom (xs : List F) (hnd : xs.Nodup) (a : ℕ) (ha : a < xs.length) :
    lagProd xs (xs.getD a 0) (some a) xs.length * (RoundModel.denom xs a)⁻¹ = 1 := by
  have he : lagProd xs (xs.getD a 0) (some a) xs.length = RoundModel.denom xs a := by
    unfold lagProd RoundModel.denom
    have hf : (List.range xs.length).filter (fun k => some k ≠ some a) =
        (List.range xs.length).filter (fun b => b ≠ a) := by
      apply List.filter_congr; intro k _; simp
    rw [hf]
    generalize (List.range xs.length).filter (fun b => b ≠ a) = L
    induction L with
    | nil => rfl
    | cons b L ih => simp only [List.map_cons, List.prod_cons, List.foldr_cons, ih]
  have hne : lagProd xs (xs.getD a 0) (some a) xs.length ≠ 0 := by
    unfold lagProd
    rw [Ne, List.prod_eq_zero_iff]
    simp only [List.mem_map, List.mem_filter, List.mem_range, not_exists, not_and]
    intro k hk e
    have hka : k ≠ a := by simpa using hk.2
    apply hka
    rw [sub_eq_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk.1] at e
    simp only [Option.getD_some] at e
    exact ((hnd.getElem_inj_iff).mp e).symm
  rw [← he]
  exact mul_inv_cancel₀ hne

theorem enc_eval_basis (M : RoundModel F) (hM : M.WellFormed) (hne : M.pts ≠ [])
    (i j : ℕ) (x : F) (hj : M.pts.getD j none = some x) :
    (M.basis i).eval x = if i = j then 1 else 0 := by
  have hnd : M.finite.Nodup := by
    rcases hM.pts with h | h
    · exact absurd h hne
    · exact h.2.2.2
  have hx : M.finite.getD (M.finIndex j) 0 = x := enc_filterMap_getD M.pts j x hj
  have hal : M.finIndex j < M.finite.length := by
    unfold RoundModel.finite RoundModel.finIndex
    rw [RoundModel.filterMap_id_length]
    exact RoundModel.take_filter_lt _ _ _ hj
  unfold RoundModel.basis
  simp only [hne, ↓reduceIte]
  cases hi : M.pts.getD i none with
  | some y =>
    simp only [eval_mul, eval_C, eval_lagNum]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ← hx, mul_comm]
      exact enc_lagProd_denom _ hnd _ hal
    · rw [ite_eq_right hij]
      have hab : M.finIndex i ≠ M.finIndex j := by
        rcases Nat.lt_or_gt_of_ne hij with h | h
        · exact (enc_finIndex_lt M.pts i j h y hi).ne
        · exact (enc_finIndex_lt M.pts j i h x hj).ne'
      rw [enc_lagProd_zero M.finite x _ _ hal hx (by simpa using hab.symm), mul_zero]
  | none =>
    have hij : i ≠ j := by rintro rfl; rw [hi] at hj; cases hj
    simp only [eval_lagNum, ite_eq_right hij]
    exact enc_lagProd_zero M.finite x _ _ hal hx (by simp)

theorem enc_monic_foldr (g : ℕ → F) (L : List ℕ) :
    (L.foldr (fun k p => (X - C (g k)) * p) 1).Monic ∧
    (L.foldr (fun k p => (X - C (g k)) * p) 1).natDegree = L.length := by
  induction L with
  | nil => simp
  | cons k L ih =>
    simp only [List.foldr_cons, List.length_cons]
    refine ⟨(monic_X_sub_C _).mul ih.1, ?_⟩
    rw [(monic_X_sub_C _).natDegree_mul ih.1, natDegree_X_sub_C, ih.2]
    omega

theorem enc_coeff_lagNum_none (xs : List F) :
    (RoundModel.lagNum xs none).coeff xs.length = 1 := by
  unfold RoundModel.lagNum
  have hf : (List.range xs.length).filter (fun k => some k ≠ (none : Option ℕ)) =
      List.range xs.length := List.filter_eq_self.mpr (by simp)
  rw [hf]
  obtain ⟨h1, h2⟩ := enc_monic_foldr (fun k => xs.getD k 0) (List.range xs.length)
  rw [List.length_range] at h2
  have := h1.coeff_natDegree
  rwa [h2] at this

theorem enc_coeff_basis (M : RoundModel F) (hne : M.pts ≠ [])
    (hfin : M.finite.length = M.n - 1) (i : ℕ) :
    (M.basis i).coeff (M.n - 1) = if M.pts.getD i none = none then 1 else 0 := by
  unfold RoundModel.basis
  simp only [hne, ↓reduceIte]
  cases hi : M.pts.getD i none with
  | some y =>
    simp only [reduceCtorEq, ↓reduceIte]
    apply coeff_eq_zero_of_natDegree_lt
    have hfi : M.finIndex i < M.finite.length := by
      unfold RoundModel.finite RoundModel.finIndex
      rw [RoundModel.filterMap_id_length]
      exact RoundModel.take_filter_lt _ _ _ hi
    have h1 := RoundModel.natDegree_lagNum_le M.finite (some (M.finIndex i))
    have h2 := RoundModel.length_filter_some_le _ _ hfi
    have h3 := natDegree_C_mul_le (RoundModel.denom M.finite (M.finIndex i))⁻¹
      (RoundModel.lagNum M.finite (some (M.finIndex i)))
    omega
  | none =>
    simp only [↓reduceIte]
    rw [← hfin]
    exact enc_coeff_lagNum_none _

theorem enc_sum_getD (l : List (Option F)) (f : Option F → F) :
    ∑ i ∈ Finset.range l.length, f (l.getD i none) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [ih, add_comm]

theorem enc_sum_none (l : List (Option F)) (c : F) :
    (l.map (fun o => if o = none then c else 0)).sum = (l.filter Option.isNone).length * c := by
  induction l with
  | nil => simp
  | cons a l ih => cases a <;> simp [ih]; ring

theorem enc_sum_none' (l : List (Option F)) (c : F) :
    ∑ i ∈ Finset.range l.length, (if l.getD i none = none then c else 0) =
      (l.filter Option.isNone).length * c :=
  (enc_sum_getD l (fun o => if o = none then c else 0)).trans (enc_sum_none l c)

/-- The polynomial with coordinates `enc_coord`. -/
noncomputable def enc_sumPoly (M : RoundModel F) (q : F[X]) : F[X] :=
  ∑ i ∈ Finset.range M.n, C (enc_coord M q i) * M.basis i

/-- **The coordinates of `q` describe `q`.** -/
theorem enc_sum_basis (M : RoundModel F) (hM : M.WellFormed) (q : F[X])
    (hq : q.natDegree ≤ M.n - 1) : enc_sumPoly M q = q := by
  have hn := hM.n_pos
  unfold enc_sumPoly
  by_cases hne : M.pts = []
  · have : ∀ i, C (enc_coord M q i) * M.basis i = monomial i (q.coeff i) := by
      intro i
      simp [enc_coord, RoundModel.basis, hne, C_mul_X_pow_eq_monomial]
    simp only [this]
    exact (as_sum_range' q M.n (by omega)).symm
  obtain ⟨hlen, hnone, hn2, hnd⟩ := hM.pts.resolve_left hne
  have hsum := RoundModel.filterMap_id_length_add M.pts
  rw [← sub_eq_zero, ← enc_sumPoly]
  have hDdeg : (q - enc_sumPoly M q).natDegree ≤ M.n - 1 := by
    refine (natDegree_sub_le _ _).trans (max_le hq ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (natDegree_C_mul_le _ _).trans (M.natDegree_basis hM i (Finset.mem_range.1 hi))
  have hDev : ∀ x ∈ M.finite, (q - enc_sumPoly M q).eval x = 0 := by
    intro x hx
    unfold RoundModel.finite at hx
    rw [List.mem_filterMap] at hx
    obtain ⟨o, ho, hox⟩ := hx
    obtain ⟨j, hj, hjo⟩ := List.mem_iff_getElem.mp ho
    have hjx : M.pts.getD j none = some x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hjo]
      simpa using hox
    unfold enc_sumPoly
    rw [eval_sub, eval_finsetSum]
    simp only [eval_mul, eval_C, enc_eval_basis M hM hne _ j x hjx, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range M.n) j, ite_eq_left (Finset.mem_range.mpr (hlen ▸ hj))]
    simp only [enc_coord, hne, ↓reduceIte, hjx, sub_self]
  have key : (q - enc_sumPoly M q).natDegree < M.finite.length := by
    rcases (show (M.pts.filter Option.isNone).length = 0 ∨
        (M.pts.filter Option.isNone).length = 1 by omega) with h0 | h1
    · unfold RoundModel.finite
      omega
    · have hn2' := hn2 h1
      have hfin : M.finite.length = M.n - 1 := by
        unfold RoundModel.finite
        omega
      have hc : (q - enc_sumPoly M q).coeff (M.n - 1) = 0 := by
        unfold enc_sumPoly
        rw [coeff_sub, finsetSum_coeff]
        simp only [coeff_C_mul, enc_coeff_basis M hne hfin, mul_ite, mul_one, mul_zero]
        have : ∀ i, (if M.pts.getD i none = none then enc_coord M q i else 0) =
            (if M.pts.getD i none = none then q.coeff (M.n - 1) else 0) := by
          intro i
          cases h : M.pts.getD i none <;> simp only [enc_coord, hne, ↓reduceIte, h, reduceCtorEq]
        rw [Finset.sum_congr rfl (fun i _ => this i)]
        have h4 := enc_sum_none' M.pts (q.coeff (M.n - 1))
        rw [hlen, h1] at h4
        rw [h4]
        simp
      rw [hfin]
      by_contra hcon
      have hdeq : (q - enc_sumPoly M q).natDegree = M.n - 1 := by omega
      have hlc : (q - enc_sumPoly M q).leadingCoeff = 0 := by rw [leadingCoeff, hdeq, hc]
      rw [leadingCoeff_eq_zero] at hlc
      rw [hlc, natDegree_zero] at hdeq
      omega
  rw [← neg_eq_zero, neg_sub]
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun k : Fin M.finite.length => M.finite[k])
  · intro a b h
    exact Fin.ext ((hnd.getElem_inj_iff).mp h)
  · intro k
    exact hDev _ (List.getElem_mem _)
  · simpa using key

/-- **The message of coordinates describes `q` for any claim `q` satisfies.** -/
theorem enc_polyOf (M : RoundModel F) (hM : M.WellFormed) (q : F[X])
    (hq : q.natDegree ≤ M.n - 1) (claim : F) (hclaim : M.sumFun q = claim) :
    M.polyOf (((List.range M.n).filter (fun j => some j ≠ M.left)).map (enc_coord M q))
      claim = q := by
  set msg := ((List.range M.n).filter (fun j => some j ≠ M.left)).map (enc_coord M q) with hmsg
  have hco : ∀ i < M.n, M.coords msg claim i = enc_coord M q i := by
    intro i hi
    cases hl : M.left with
    | none =>
      simp only [RoundModel.coords, hl, hmsg]
      have : (List.range M.n).filter (fun j => some j ≠ (none : Option ℕ)) = List.range M.n :=
        List.filter_eq_self.mpr (by simp)
      rw [this]
      simp [List.getD_eq_getElem?_getD, hi]
    | some o =>
      have ho : o < M.n := (hM.left o hl).1
      have hw := (hM.left o hl).2
      have hfo : (List.range M.n).filter (fun j => some j ≠ M.left) =
          List.range o ++ (List.range (M.n - 1 - o)).map (fun p => p + o + 1) :=
        filter_omit M.n o ho _ (fun j => by simp [hl])
      have hslotget : ∀ j < M.n, j ≠ o → msg.getD (M.slot j) 0 = enc_coord M q j := by
        intro j hj hjo
        have hs : M.slot j < M.n - 1 := by
          simp only [RoundModel.slot, hl]
          split_ifs <;> omega
        rw [hmsg, hfo, getD_map_nat _ _ _ (by simp; omega), filter_omit_getD M.n o _ hs]
        congr 1
        simp only [unslot, RoundModel.slot, hl]
        split_ifs <;> omega
      by_cases hio : i = o
      · subst hio
        simp only [RoundModel.coords, hl, ite_true]
        rw [RoundModel.foldr_filter_eq_sum]
        have h1 : ∑ j ∈ Finset.range M.n,
            (if j ≠ i then M.weight j * msg.getD (M.slot j) 0 else 0) =
            ∑ j ∈ Finset.range M.n, (if j ≠ i then M.weight j * enc_coord M q j else 0) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          split_ifs with h
          · rw [hslotget j (Finset.mem_range.1 hj) h]
          · rfl
        have h2 : claim = ∑ j ∈ Finset.range M.n, M.weight j * enc_coord M q j := by
          rw [← hclaim]
          conv_lhs => rw [← enc_sum_basis M hM q hq]
          unfold enc_sumPoly
          rw [RoundModel.sumFun_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [RoundModel.sumFun_C_mul, RoundModel.weight, mul_comm]
        have h3 : ∑ j ∈ Finset.range M.n, M.weight j * enc_coord M q j =
            M.weight i * enc_coord M q i +
              ∑ j ∈ Finset.range M.n, (if j ≠ i then M.weight j * enc_coord M q j else 0) := by
          have : ∀ j ∈ Finset.range M.n, M.weight j * enc_coord M q j =
              (if j = i then M.weight j * enc_coord M q j else 0) +
                (if j ≠ i then M.weight j * enc_coord M q j else 0) := by
            intro j _
            by_cases h : j = i <;> simp [h]
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_range.2 ho)]
        rw [h1, h2, h3, add_sub_cancel_right, mul_div_cancel_left₀ _ hw]
      · simp only [RoundModel.coords, hl, ite_eq_right hio]
        exact hslotget i hi hio
  rw [RoundModel.polyOf_eq_sum]
  conv_rhs => rw [← enc_sum_basis M hM q hq]
  exact Finset.sum_congr rfl fun i hi => by rw [hco i (Finset.mem_range.1 hi)]

/-! ## Horner -/

/-- Horner's rule from the top coefficient down. -/
def enc_hl (x : F) (l : List F) : F := l.foldr (fun c a => a * x + c) 0

theorem enc_hl_eq (x : F) (l : List F) :
    enc_hl x l = ∑ k ∈ Finset.range l.length, l.getD k 0 * x ^ k := by
  induction l with
  | nil => simp [enc_hl]
  | cons c l ih =>
    unfold enc_hl at ih ⊢
    rw [List.foldr_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.sum_mul]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

theorem enc_hl_coeffs (q : F[X]) (n : ℕ) (hq : q.natDegree < n) (x : F) :
    enc_hl x ((List.range n).map q.coeff) = q.eval x := by
  rw [enc_hl_eq, eval_eq_sum_range' hq, List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp [List.getD_eq_getElem?_getD, hk]

theorem enc_horner_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (coeffs : Slice F) (x : F) :
    round.horner inst coeffs x ⦃ v => v = enc_hl x coeffs.val ⦄ := by
  unfold round.horner round.horner_loop
  simp only [hf.ring.zero, core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
  apply loop.spec_decr_nat (fun p : F × Std.Usize => p.2.val)
    (fun p => p.2.val ≤ coeffs.val.length ∧ p.1 = enc_hl x (coeffs.val.drop p.2.val))
  · rintro ⟨acc, i⟩ ⟨hi, hacc⟩
    simp only at hi hacc
    unfold round.horner_loop.body
    by_cases hpos : i > 0#usize
    · simp only [hpos, ↓reduceIte]
      step as ⟨ i1, hi1 ⟩
      simp only [hf.ring.mul, bind_ok]
      step as ⟨ t1, ht0, ht1 ⟩
      simp only [hf.ring.add, bind_ok, WP.spec_ok]
      have hi1l : i1.val < coeffs.val.length := by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [List.drop_eq_getElem_cons hi1l, hacc, ht1]
      have : i1.val + 1 = i.val := by scalar_tac
      rw [this]
      rfl
    · simp only [hpos, ↓reduceIte, WP.spec_ok]
      have : i.val = 0 := by scalar_tac
      rw [hacc, this, List.drop_zero]
  · refine ⟨by simp, ?_⟩
    simp [enc_hl]

/-! ## The loop of `encode_coefficients` -/

theorem enc_loop_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (r : round.Round F) (M : RoundModel F) (hr : Represents r M)
    (q : F[X]) (hq : q.natDegree ≤ M.n - 1)
    (coeffs : Slice F) (hc : coeffs.val = (List.range M.n).map q.coeff)
    (out : Slice F) (hrl : out.val.length = M.msgLen) :
    round.Round.encode_coefficients_loop inst r.n r.points r.«omit» coeffs out 0#usize 0#usize
      ⦃ res => res.val =
        ((List.range M.n).filter (fun j => some j ≠ M.left)).map (enc_coord M q) ⦄ := by
  have hn := hr.basis.n
  have hpts := hr.basis.points
  have hom := hr.left
  have hcl : coeffs.val.length = M.n := by rw [hc]; simp
  have hnpos := hr.wf.n_pos
  let g : ℕ → F := enc_coord M q
  have hmono : ∀ j ≤ M.n,
      ((List.range j).filter (fun j => some j ≠ M.left)).length ≤ M.msgLen := by
    intro j hj
    rw [← filter_range_msgLen M hr.wf]
    exact ((List.range_sublist.mpr hj).filter _).length_le
  unfold round.Round.encode_coefficients_loop
  apply loop.spec_decr_nat (fun p : Slice F × Std.Usize × Std.Usize => M.n - p.2.2.val)
    (fun p => p.2.2.val ≤ M.n ∧
      p.2.1.val = ((List.range p.2.2.val).filter (fun j => some j ≠ M.left)).length ∧
      p.1.val.length = out.val.length ∧
      ∀ m, fn p.1 m = if m < p.2.1.val then
        (((List.range p.2.2.val).filter (fun j => some j ≠ M.left)).map g).getD m 0
        else fn out m)
  · rintro ⟨d, pos, j⟩ ⟨hj, hpos, hlen, hd⟩
    simp only at hj hpos hlen hd
    unfold round.Round.encode_coefficients_loop.body
    simp only []
    by_cases hlt : j < r.n
    · simp only [hlt, ↓reduceIte, ne_opt, hom, bind_ok]
      have hjn : j.val < M.n := by scalar_tac
      have hrange : List.range (j.val + 1) = List.range j.val ++ [j.val] := List.range_succ
      by_cases hP : some j.val ≠ M.left
      · rw [decide_eq_true hP]
        simp only [↓reduceIte]
        have hposl : pos.val < d.val.length := by
          have := hmono (j.val + 1) (by omega)
          rw [hrange, List.filter_append, List.length_append,
            List.filter_cons_of_pos (by simpa using hP), List.filter_nil,
            List.length_singleton] at this
          omega
        rw [vec_is_empty_spec]
        simp only [bind_ok]
        by_cases hemp : r.points.val = []
        on_goal 1 =>
          have hM : M.pts = [] := by rw [← hpts, hemp]; rfl
          simp only [hemp, decide_true, ↓reduceIte]
          step as ⟨ t, ht0, ht1 ⟩
          have ht : t = g j.val := by
            rw [ht1]
            simp [g, enc_coord, hM, hc]
        on_goal 2 =>
          have hM : M.pts ≠ [] := by rw [← hpts]; simpa using hemp
          simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hlenp : M.pts.length = M.n := (hr.wf.pts.resolve_left hM).1
          have hiv : j.val < r.points.val.length := by
            have : (r.points.val.map ofPoint).length = M.n := by rw [hpts, hlenp]
            simp at this; omega
          step with vec_index_spec' r.points j hiv as ⟨ p, hp ⟩
          have hget : M.pts.getD j.val none = ofPoint p := by
            rw [← hpts, hp, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hiv]
            rfl
          cases hpv : p
        on_goal 2 =>
          rename_i y
          simp only []
          step with enc_horner_spec inst hf coeffs y as ⟨ t, ht1 ⟩
          have ht : t = g j.val := by
            rw [ht1, hc, enc_hl_coeffs q M.n (by omega) y]
            simp only [g, enc_coord, hM, ↓reduceIte, hget, hpv, ofPoint]
        on_goal 3 =>
          simp only []
          step as ⟨ i2, hi2 ⟩
          step as ⟨ t, ht0, ht1 ⟩
          have ht : t = g j.val := by
            rw [ht1]
            simp only [g, enc_coord, hM, ↓reduceIte, hget, hpv, ofPoint]
            simp [hc, hi2, hn]
        all_goals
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
              simp [hpos, ht]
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

/-- **`encode_coefficients` writes a message describing `q`.** -/
theorem encode_coefficients_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (r : round.Round F) (M : RoundModel F) (hr : Represents r M)
    (q : F[X]) (hq : q.natDegree ≤ M.n - 1)
    (coeffs : Slice F) (hc : coeffs.val = (List.range M.n).map q.coeff)
    (out : Slice F) (hout : out.val.length = M.msgLen) :
    round.Round.encode_coefficients inst r coeffs out ⦃ res =>
      res.1 = core.result.Result.Ok () ∧ res.2.val.length = M.msgLen ∧
      ∀ claim, M.sumFun q = claim → M.polyOf res.2.val claim = q ⦄ := by
  unfold round.Round.encode_coefficients
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
  have hcl : coeffs.val.length = M.n := by rw [hc]; simp
  have heq : Slice.len coeffs = r.n :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hcl.trans hr.basis.n.symm)
  simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step with message_len_spec' inst r M hr as ⟨ ml, hml ⟩
  have heq2 : Slice.len out = ml := UScalar.eq_of_val_eq (by rw [hml, Slice.len_val]; exact hout)
  simp only [heq2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step with enc_loop_spec inst hf r M hr q hq coeffs hc out hout as ⟨ res, hres ⟩
  refine ⟨?_, ?_⟩
  · rw [hres, List.length_map, filter_range_msgLen M hr.wf]
  · intro claim hcl
    rw [hres]
    exact enc_polyOf M hr.wf q hq claim hcl

end ark_sc.refine
