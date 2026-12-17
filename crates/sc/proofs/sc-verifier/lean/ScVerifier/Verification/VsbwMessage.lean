import ScVerifier.Verification.VsbwSpec
import ScVerifier.Verification.EncodeSpec
import ScVerifier.Verification.ProverSums
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # `Vsbw::message` with `Product`

`message` computes the round polynomial of its tables
(`round_coefficients`, with `Product::accumulate`) and writes it with
`encode_coefficients`. -/

namespace ark_sc.refine

open Polynomial

variable {F : Type} [Field F]

/-! ## `Product::accumulate` -/

theorem vm_getD_set (l : List F) (i m : ℕ) (x : F) (h : i < l.length) :
    (l.set i x).getD m 0 = if m = i then x else l.getD m 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hm : m = i
  · subst hm; simp [h]
  · simp [hm, Ne.symm hm]

theorem vm_if_pos {c : Prop} [Decidable c] (h : c) {α : Type} {a b : α} :
    (if c then a else b) = a := by simp [h]

theorem vm_if_neg {c : Prop} [Decidable c] (h : ¬ c) {α : Type} {a b : α} :
    (if c then a else b) = b := by simp [h]

theorem vm_getElem_eq_getD (l : List F) (i : ℕ) (h : i < l.length) : l[i] = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Factor `i` of the product, `lo_i + X (hi_i − lo_i)`. -/
noncomputable def vm_fac (lo hi : List F) (i : ℕ) : F[X] :=
  C (lo.getD i 0) + X * C (hi.getD i 0 - lo.getD i 0)

/-- `scale · ∏_{i' < i} (lo_{i'} + X (hi_{i'} − lo_{i'}))`. -/
noncomputable def vm_Q (scale : F) (lo hi : List F) (i : ℕ) : F[X] :=
  C scale * ((List.range i).map (vm_fac lo hi)).prod

theorem vm_Q_succ (scale : F) (lo hi : List F) (i : ℕ) :
    vm_Q scale lo hi (i + 1) = vm_Q scale lo hi i * vm_fac lo hi i := by
  unfold vm_Q
  rw [List.range_succ, List.map_append, List.prod_append]
  simp [mul_assoc]

theorem vm_coeff_mul_fac (Q : F[X]) (a b : F) (m : ℕ) :
    (Q * (C a + X * C b)).coeff m =
      Q.coeff m * a + (if m = 0 then 0 else Q.coeff (m - 1) * b) := by
  rw [mul_add, coeff_add, coeff_mul_C, ← mul_assoc, mul_comm Q X, mul_assoc]
  rcases m with _ | m
  · simp
  · rw [coeff_X_mul, coeff_mul_C]; simp

theorem vm_natDegree_fac (lo hi : List F) (i : ℕ) : (vm_fac lo hi i).natDegree ≤ 1 := by
  unfold vm_fac
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine (natDegree_mul_le).trans ?_
  have h1 := natDegree_X_le (R := F)
  simp only [natDegree_C, add_zero]
  exact h1

theorem vm_natDegree_Q (scale : F) (lo hi : List F) (i : ℕ) :
    (vm_Q scale lo hi i).natDegree ≤ i := by
  induction i with
  | zero => simp [vm_Q]
  | succ i ih =>
    rw [vm_Q_succ]
    exact (natDegree_mul_le).trans (by have := vm_natDegree_fac lo hi i; omega)

theorem vm_inner_spec (inst : ark_interop.RingElement F) (hl : RingLawful inst)
    (p : Array F 33#usize) (a b : F) (len : Std.Usize) (hlen : len.val < 33) :
    composition.Product.Insts.Ark_scComposition.accumulate_loop0_loop0 inst p a b len ⦃ q =>
      ∀ m < 33, q.val.getD m 0 =
        if 1 ≤ m ∧ m ≤ len.val then p.val.getD m 0 * a + p.val.getD (m - 1) 0 * b
        else p.val.getD m 0 ⦄ := by
  unfold composition.Product.Insts.Ark_scComposition.accumulate_loop0_loop0
  apply loop.spec_decr_nat (fun s : Array F 33#usize × Std.Usize => s.2.val)
    (fun s => s.2.val ≤ len.val ∧ ∀ m < 33, s.1.val.getD m 0 =
      if s.2.val < m ∧ m ≤ len.val then p.val.getD m 0 * a + p.val.getD (m - 1) 0 * b
      else p.val.getD m 0)
  · rintro ⟨q, j⟩ ⟨hj, hq⟩
    simp only at hj hq
    unfold composition.Product.Insts.Ark_scComposition.accumulate_loop0_loop0.body
    simp only []
    by_cases hpos : j > 0#usize
    · simp only [hpos, ↓reduceIte]
      have hjq : j.val < q.val.length := by simp; omega
      step as ⟨ x, hx0, hx ⟩
      rw [hl.mul]; simp only [bind_ok]
      step as ⟨ i, hi ⟩
      step as ⟨ y, hy0, hy ⟩
      rw [hl.mul]; simp only [bind_ok]
      rw [hl.add]; simp only [bind_ok]
      step as ⟨ q1, hq1 ⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro m hm
      have hxj : x = p.val.getD j.val 0 := by
        rw [hx, vm_getElem_eq_getD, hq j.val (by scalar_tac),
          vm_if_neg (by omega)]
      have hyj : y = p.val.getD (j.val - 1) 0 := by
        rw [hy, vm_getElem_eq_getD, hi, hq (j.val - 1) (by omega),
          vm_if_neg (by omega)]
      simp only [hq1, Array.set_val_eq]
      rw [vm_getD_set _ _ _ _ hjq]
      by_cases hmj : m = j.val
      · subst hmj
        rw [vm_if_pos rfl, vm_if_pos (by scalar_tac), hxj, hyj]
      · rw [vm_if_neg hmj, hq m hm]
        have : (j.val < m ∧ m ≤ len.val) ↔ (i.val < m ∧ m ≤ len.val) := by scalar_tac
        simp only [this]
    · simp only [hpos, ↓reduceIte]
      simp only [WP.spec_ok]
      intro m hm
      have hj0 : j.val = 0 := by scalar_tac
      rw [hq m hm, hj0]
      have : (0 < m ∧ m ≤ len.val) ↔ (1 ≤ m ∧ m ≤ len.val) := by omega
      simp only [this]
  · exact ⟨le_refl _, fun m hm => by
      by_cases h : len.val < m ∧ m ≤ len.val
      · omega
      · rw [vm_if_neg h]⟩

theorem vm_outer_spec (inst : ark_interop.RingElement F) (hl : RingLawful inst)
    (self : composition.Product) (lo hi : Slice F) (scale : F) (p : Array F 33#usize)
    (ha : self.arity.val ≤ 32) (hlo : self.arity.val ≤ lo.val.length)
    (hhi : self.arity.val ≤ hi.val.length)
    (hp : ∀ m < 33, p.val.getD m 0 = (vm_Q scale lo.val hi.val 0).coeff m) :
    composition.Product.Insts.Ark_scComposition.accumulate_loop0 inst 0 self lo hi p 1#usize
      0#usize ⦃ r => r.2.val = self.arity.val + 1 ∧
        ∀ m < 33, r.1.val.getD m 0 = (vm_Q scale lo.val hi.val self.arity.val).coeff m ⦄ := by
  unfold composition.Product.Insts.Ark_scComposition.accumulate_loop0
  apply loop.spec_decr_nat
    (fun s : Array F 33#usize × Std.Usize × Std.Usize => self.arity.val - s.2.2.val)
    (fun s => s.2.2.val ≤ self.arity.val ∧ s.2.1.val = s.2.2.val + 1 ∧
      ∀ m < 33, s.1.val.getD m 0 = (vm_Q scale lo.val hi.val s.2.2.val).coeff m)
  · rintro ⟨q, len, i⟩ ⟨hii, hlen, hq⟩
    simp only at hii hlen hq
    unfold composition.Product.Insts.Ark_scComposition.accumulate_loop0.body
    simp only []
    by_cases hlt : i < self.arity
    · simp only [hlt, ↓reduceIte]
      step as ⟨ a, ha0, hav ⟩
      step as ⟨ t1, ht0, ht1 ⟩
      rw [hl.sub]; simp only [bind_ok]
      step as ⟨ a1, ha1 ⟩
      step with vm_inner_spec inst hl a1 a (t1 - a) len (by scalar_tac) as ⟨ p1, hp1 ⟩
      step as ⟨ t2, ht20, ht2 ⟩
      rw [hl.mul]; simp only [bind_ok]
      step as ⟨ a2, ha2 ⟩
      step as ⟨ len1, hlen1 ⟩
      step as ⟨ i1, hi1 ⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      intro m hm
      have hlenq : len.val < q.val.length := by simp; scalar_tac
      -- `a1` is `q` with entry `len` zeroed, which is already zero.
      have hdeg := vm_natDegree_Q scale lo.val hi.val i.val
      have ha1m : ∀ m < 33, a1.val.getD m 0 = (vm_Q scale lo.val hi.val i.val).coeff m := by
        intro m hm
        rw [ha1, Array.set_val_eq, vm_getD_set _ _ _ _ hlenq]
        by_cases hml : m = len.val
        · rw [vm_if_pos hml, coeff_eq_zero_of_natDegree_lt (by omega)]
        · rw [vm_if_neg hml, hq m hm]
      have hav' : a = lo.val.getD i.val 0 := by rw [hav, vm_getElem_eq_getD]
      have ht1' : t1 = hi.val.getD i.val 0 := by rw [ht1, vm_getElem_eq_getD]
      have h0q : (0#usize).val < p1.val.length := by simp
      rw [ha2, Array.set_val_eq, vm_getD_set _ _ _ _ h0q, hi1, vm_Q_succ, vm_fac,
        vm_coeff_mul_fac, ← hav', ← ht1']
      by_cases hm0 : m = 0
      · rw [vm_if_pos hm0, vm_if_pos (show m = (0#usize).val by simp [hm0]), ht2, vm_getElem_eq_getD, hp1 0 (by omega),
          vm_if_neg (by omega), ha1m 0 (by omega), hm0]
        simp
      · rw [vm_if_neg hm0, vm_if_neg (show ¬ m = (0#usize).val by simpa using hm0), hp1 m hm]
        by_cases hml : m ≤ len.val
        · rw [vm_if_pos ⟨by omega, hml⟩, ha1m m hm, ha1m (m - 1) (by omega)]
        · rw [vm_if_neg (by omega), ha1m m hm,
            coeff_eq_zero_of_natDegree_lt (p := vm_Q scale lo.val hi.val i.val) (by omega),
            coeff_eq_zero_of_natDegree_lt (p := vm_Q scale lo.val hi.val i.val) (by omega)]
          simp
    · simp only [hlt, ↓reduceIte]
      simp only [WP.spec_ok]
      have : i.val = self.arity.val := by scalar_tac
      refine ⟨by omega, fun m hm => ?_⟩
      rw [hq m hm, this]
  · exact ⟨by simp, by simp, hp⟩

theorem vm_loop1_spec (inst : ark_interop.RingElement F) (hl : RingLawful inst)
    (acc : Slice F) (p : Array F 33#usize) (len : Std.Usize)
    (hlen : len.val ≤ acc.val.length) (hlen33 : len.val ≤ 33) :
    composition.Product.Insts.Ark_scComposition.accumulate_loop1 inst acc p len 0#usize ⦃ r =>
      r.val.length = acc.val.length ∧ ∀ m, r.val.getD m 0 =
        if m < len.val then acc.val.getD m 0 + p.val.getD m 0 else acc.val.getD m 0 ⦄ := by
  unfold composition.Product.Insts.Ark_scComposition.accumulate_loop1
  apply loop.spec_decr_nat (fun s : Slice F × Std.Usize => len.val - s.2.val)
    (fun s => s.2.val ≤ len.val ∧ s.1.val.length = acc.val.length ∧ ∀ m, s.1.val.getD m 0 =
        if m < s.2.val then acc.val.getD m 0 + p.val.getD m 0 else acc.val.getD m 0)
  · rintro ⟨a, j⟩ ⟨hj, hal, ha⟩
    simp only at hj hal ha
    unfold composition.Product.Insts.Ark_scComposition.accumulate_loop1.body
    simp only []
    by_cases hlt : j < len
    · simp only [hlt, ↓reduceIte]
      step as ⟨ x, hx0, hx ⟩
      step as ⟨ y, hy0, hy ⟩
      rw [hl.add]; simp only [bind_ok]
      step as ⟨ s, hs0, hs ⟩
      step as ⟨ j1, hj1 ⟩
      have hja : j.val < a.val.length := by scalar_tac
      refine ⟨by scalar_tac, by rw [hs, Slice.set_val_eq, List.length_set, hal], ?_, by scalar_tac⟩
      intro m
      rw [hs, Slice.set_val_eq, vm_getD_set _ _ _ _ hja, hj1]
      by_cases hmj : m = j.val
      · rw [vm_if_pos hmj, vm_if_pos (by omega), hx, hy, vm_getElem_eq_getD,
          vm_getElem_eq_getD, ha, vm_if_neg (by omega), hmj]
      · rw [vm_if_neg hmj, ha m]
        by_cases hm : m < j.val
        · rw [vm_if_pos hm, vm_if_pos (by omega)]
        · rw [vm_if_neg hm, vm_if_neg (by omega)]
    · simp only [hlt, ↓reduceIte]
      simp only [WP.spec_ok]
      have : j.val = len.val := by scalar_tac
      exact ⟨hal, fun m => by rw [ha m, this]⟩
  · exact ⟨by simp, rfl, fun m => by simp⟩

/-- **`Product::accumulate`** adds the coefficients of
`scale · ∏_{i < a} (lo_i + X (hi_i − lo_i))` to `acc`. -/
theorem vm_accumulate_spec (inst : ark_interop.RingElement F) (hl : RingLawful inst)
    (self : composition.Product) (lo hi : Slice F) (scale : F) (acc : Slice F)
    (ha : self.arity.val ≤ 32) (hlo : self.arity.val ≤ lo.val.length)
    (hhi : self.arity.val ≤ hi.val.length) (hacc : acc.val.length = self.arity.val + 1) :
    composition.Product.Insts.Ark_scComposition.accumulate inst self lo hi scale acc ⦃ r =>
      r.val.length = acc.val.length ∧ ∀ m < acc.val.length,
        r.val.getD m 0 = acc.val.getD m 0 + (vm_Q scale lo.val hi.val self.arity.val).coeff m ⦄ := by
  unfold composition.Product.Insts.Ark_scComposition.accumulate
  rw [hl.zero]; simp only [bind_ok]
  step as ⟨ p, hp ⟩
  have hp0 : ∀ m < 33, p.val.getD m 0 = (vm_Q scale lo.val hi.val 0).coeff m := by
    intro m hm
    have hrep : ∀ (n k : ℕ), (List.replicate n (0 : F)).getD k 0 = 0 := by
      intro n k
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    rw [hp, Array.set_val_eq, Array.repeat_val, vm_getD_set _ _ _ _ (by simp), hrep]
    simp only [vm_Q, List.range_zero, List.map_nil, List.prod_nil, mul_one, coeff_C]
    by_cases hm0 : m = 0
    · simp [hm0]
    · simp [hm0]
  step with vm_outer_spec inst hl self lo hi scale p ha hlo hhi hp0 as ⟨ q, len, hlen, hq ⟩
  step with vm_loop1_spec inst hl acc q len (by omega) (by omega) as ⟨ r, hr, hrm ⟩
  refine ⟨hr, fun m hm => ?_⟩
  rw [hrm m, vm_if_pos (by omega), hq m (by omega)]


/-! ## `round_coefficients` -/

omit [Field F] in
theorem vm_slice_len_spec {T : Type} (s : Slice T) :
    core.slice.Slice.len s ⦃ r => r.val = s.val.length ⦄ := by
  unfold core.slice.Slice.len rust_primitives.slice.slice_length
  exact (WP.spec_ok _).mpr (by scalar_tac)

theorem vm_at_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (t : Slice F) (i : Std.Usize) :
    vsbw.at inst t i ⦃ x => x = tab t.val i.val ⦄ := by
  unfold vsbw.at
  step with vm_slice_len_spec as ⟨ n, hn ⟩
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte]
    step as ⟨ x, hx0, hx ⟩
    rw [hx, vm_getElem_eq_getD]; rfl
  · simp only [hlt, ↓reduceIte]
    rw [hf.ring.zero]
    simp only [WP.spec_ok]
    unfold tab
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by scalar_tac)]
    rfl

omit [Field F] in
theorem vm_longest_spec (tables : Slice (alloc.vec.Vec F)) :
    vsbw.round_coefficients_loop0 tables 0#usize 0#usize ⦃ L =>
      ∀ t (h : t < tables.val.length), (tables.val[t]).val.length ≤ L.val ⦄ := by
  unfold vsbw.round_coefficients_loop0
  apply loop.spec_decr_nat (fun s : Std.Usize × Std.Usize => tables.val.length - s.2.val)
    (fun s => s.2.val ≤ tables.val.length ∧
      ∀ t (h : t < tables.val.length), t < s.2.val → (tables.val[t]).val.length ≤ s.1.val)
  · rintro ⟨L, t⟩ ⟨ht, hL⟩
    simp only at ht hL
    unfold vsbw.round_coefficients_loop0.body
    simp only []
    step with vm_slice_len_spec as ⟨ n, hn ⟩
    by_cases hlt : t < n
    · simp only [hlt, ↓reduceIte]
      step as ⟨ v, hv0, hv ⟩
      step with vec_len_spec as ⟨ i1, hi1 ⟩
      by_cases hc : i1 > L
      · simp only [hc, ↓reduceIte]
        step with vec_len_spec as ⟨ i2, hi2 ⟩
        step as ⟨ t1, ht1 ⟩
        refine ⟨by scalar_tac, fun t' h' ht' => ?_, by scalar_tac⟩
        by_cases he : t' = t.val
        · subst he; rw [hi2, hv]
        · have := hL t' h' (by omega); scalar_tac
      · simp only [hc, ↓reduceIte]
        step as ⟨ t1, ht1 ⟩
        refine ⟨by scalar_tac, fun t' h' ht' => ?_, by scalar_tac⟩
        by_cases he : t' = t.val
        · subst he; rw [← hv]; scalar_tac
        · exact hL t' h' (by omega)
    · simp only [hlt, ↓reduceIte]
      simp only [WP.spec_ok]
      intro t' h'
      exact hL t' h' (by scalar_tac)
  · exact ⟨by simp, fun t' _ h => by simp at h⟩

/-- How many pairs may hold a nonzero entry, before the cap at `half`. -/
def vm_liveNat : Order → ℕ → ℕ
  | .LowFirst, L => (L + 1) / 2
  | .HighFirst, L => L

theorem vm_live_spec (o : Order) (L half : Std.Usize) :
    vsbw.live_pairs o L half ⦃ live => live.val = min (vm_liveNat o L.val) half.val ⦄ := by
  unfold vsbw.live_pairs
  cases o
  · simp only [core.num.Usize.div_ceil]
    step as ⟨ d, hd ⟩
    step as ⟨ r, hr ⟩
    have hdc : ∀ c : Std.Usize, c.val = (L.val + 1) / 2 →
        (if c < half then ok c else ok half : RustM Std.Usize) ⦃ live =>
          live.val = min (vm_liveNat .LowFirst L.val) half.val ⦄ := by
      intro c hc
      by_cases h : c < half
      · simp only [h, ↓reduceIte, WP.spec_ok, vm_liveNat]; scalar_tac
      · simp only [h, ↓reduceIte, WP.spec_ok, vm_liveNat]; scalar_tac
    by_cases hr0 : r > 0#usize
    · simp only [hr0, ↓reduceIte]
      step as ⟨ d1, hd1 ⟩
      exact hdc d1 (by scalar_tac)
    · simp only [hr0, ↓reduceIte, bind_ok]
      exact hdc d (by scalar_tac)
  · simp only [bind_ok]
    by_cases h : L < half
    · simp only [h, ↓reduceIte, WP.spec_ok, vm_liveNat]; scalar_tac
    · simp only [h, ↓reduceIte, WP.spec_ok, vm_liveNat]; scalar_tac

omit [Field F] in
theorem vm_pair_spec (o : Order) (k half : Std.Usize)
    (h : (pairIdx o k.val half.val).2 ≤ Std.Usize.max) :
    vsbw.pair o k half ⦃ r =>
      r.1.val = (pairIdx o k.val half.val).1 ∧ r.2.val = (pairIdx o k.val half.val).2 ⦄ := by
  unfold vsbw.pair
  cases o
  · simp only [pairIdx] at h ⊢
    step as ⟨ i, hi ⟩
    step as ⟨ i1, hi1 ⟩
    exact ⟨hi, by scalar_tac⟩
  · simp only [pairIdx] at h ⊢
    step as ⟨ i, hi ⟩
    exact hi

theorem vm_load_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (tables : Slice (alloc.vec.Vec F)) (lo hi : Slice F) (i0 i1 : Std.Usize)
    (hlo : lo.val.length = tables.val.length) (hhi : hi.val.length = tables.val.length) :
    vsbw.round_coefficients_loop2_loop0 inst tables lo hi i0 i1 0#usize ⦃ r =>
      r.1.val.length = tables.val.length ∧ r.2.val.length = tables.val.length ∧
      ∀ t (h : t < tables.val.length),
        r.1.val.getD t 0 = tab (tables.val[t]).val i0.val ∧
        r.2.val.getD t 0 = tab (tables.val[t]).val i1.val ⦄ := by
  unfold vsbw.round_coefficients_loop2_loop0
  apply loop.spec_decr_nat
    (fun s : Slice F × Slice F × Std.Usize => tables.val.length - s.2.2.val)
    (fun s => s.2.2.val ≤ tables.val.length ∧ s.1.val.length = tables.val.length ∧
      s.2.1.val.length = tables.val.length ∧
      ∀ t (h : t < tables.val.length), t < s.2.2.val →
        s.1.val.getD t 0 = tab (tables.val[t]).val i0.val ∧
        s.2.1.val.getD t 0 = tab (tables.val[t]).val i1.val)
  · rintro ⟨l, h, t⟩ ⟨ht, hl, hh, hlh⟩
    simp only at ht hl hh hlh
    unfold vsbw.round_coefficients_loop2_loop0.body
    simp only []
    step with vm_slice_len_spec as ⟨ n, hn ⟩
    by_cases hlt : t < n
    · simp only [hlt, ↓reduceIte]
      step as ⟨ v, hv0, hv ⟩
      step with vec_deref_spec as ⟨ s, hs ⟩
      step with vm_at_spec inst hf as ⟨ x, hx ⟩
      step as ⟨ l1, hl10, hl1 ⟩
      step with vec_deref_spec as ⟨ s2, hs2 ⟩
      step with vm_at_spec inst hf as ⟨ y, hy ⟩
      step as ⟨ h1, hh10, hh1 ⟩
      step as ⟨ t1, ht1 ⟩
      have htl : t.val < l.val.length := by scalar_tac
      have hth : t.val < h.val.length := by scalar_tac
      refine ⟨by scalar_tac, by rw [hl1, Slice.set_val_eq, List.length_set, hl],
        by rw [hh1, Slice.set_val_eq, List.length_set, hh], fun t' h' ht' => ?_, by scalar_tac⟩
      rw [hl1, hh1, Slice.set_val_eq, Slice.set_val_eq, vm_getD_set _ _ _ _ htl,
        vm_getD_set _ _ _ _ hth]
      by_cases he : t' = t.val
      · subst he
        rw [vm_if_pos rfl, vm_if_pos rfl, hx, hy, hs, hs2, hv]
        exact ⟨rfl, rfl⟩
      · rw [vm_if_neg he, vm_if_neg he]
        exact hlh t' h' (by omega)
    · simp only [hlt, ↓reduceIte]
      simp only [WP.spec_ok]
      exact ⟨hl, hh, fun t' h' => hlh t' h' (by scalar_tac)⟩
  · exact ⟨by simp, hlo, hhi, fun t' _ h => by simp at h⟩

theorem vm_zero_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (acc : Slice F) :
    vsbw.round_coefficients_loop1 inst acc 0#usize ⦃ r =>
      r.val.length = acc.val.length ∧ ∀ m, r.val.getD m 0 = 0 ⦄ := by
  unfold vsbw.round_coefficients_loop1
  apply loop.spec_decr_nat (fun s : Slice F × Std.Usize => acc.val.length - s.2.val)
    (fun s => s.2.val ≤ acc.val.length ∧ s.1.val.length = acc.val.length ∧
      ∀ m, (m < s.2.val ∨ acc.val.length ≤ m) → s.1.val.getD m 0 = 0)
  · rintro ⟨a, j⟩ ⟨hj, hal, ha⟩
    simp only at hj hal ha
    unfold vsbw.round_coefficients_loop1.body
    simp only []
    step with vm_slice_len_spec as ⟨ n, hn ⟩
    by_cases hlt : j < n
    · simp only [hlt, ↓reduceIte]
      rw [hf.ring.zero]; simp only [bind_ok]
      step as ⟨ s, hs0, hs ⟩
      step as ⟨ j1, hj1 ⟩
      have hja : j.val < a.val.length := by scalar_tac
      refine ⟨by scalar_tac, by rw [hs, Slice.set_val_eq, List.length_set, hal],
        fun m hm => ?_, by scalar_tac⟩
      rw [hs, Slice.set_val_eq, vm_getD_set _ _ _ _ hja]
      by_cases he : m = j.val
      · rw [vm_if_pos he]
      · rw [vm_if_neg he]; exact ha m (by omega)
    · simp only [hlt, ↓reduceIte]
      simp only [WP.spec_ok]
      refine ⟨hal, fun m => ha m (by scalar_tac)⟩
  · refine ⟨by simp, rfl, fun m hm => ?_⟩
    rcases hm with hm | hm
    · simp at hm
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hm]; rfl

/-- Summand `k` of the round polynomial. -/
noncomputable def vm_term (o : Order) (half : ℕ) (gs : List (ℕ → F)) (k : ℕ) : F[X] :=
  (gs.map fun g => C (g (pairIdx o k half).1) +
    X * C (g (pairIdx o k half).2 - g (pairIdx o k half).1)).prod

theorem vm_Q_eq_prod (lo hi : List F) (gs : List (ℕ → F)) (i0 i1 : ℕ)
    (hlo : ∀ t (h : t < gs.length), lo.getD t 0 = gs[t] i0)
    (hhi : ∀ t (h : t < gs.length), hi.getD t 0 = gs[t] i1) :
    vm_Q 1 lo hi gs.length = (gs.map fun g => C (g i0) + X * C (g i1 - g i0)).prod := by
  unfold vm_Q
  rw [C_1, one_mul]
  congr 1
  apply List.ext_getElem (by simp)
  intro t h1 h2
  have ht : t < gs.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, vm_fac]
  rw [hlo t ht, hhi t ht]

/-- Pairs past the live ones are zero in every table, and there is at least one
table, so their summands vanish. -/
theorem vm_sum_live (o : Order) (half L : ℕ) (gs : List (ℕ → F)) (hne : gs ≠ [])
    (hz : ∀ g ∈ gs, ∀ i, L ≤ i → g i = 0) :
    ∑ k ∈ Finset.range (min (vm_liveNat o L) half), vm_term o half gs k =
      roundPolyOf o half gs := by
  rw [show roundPolyOf o half gs = ∑ k ∈ Finset.range half, vm_term o half gs k from rfl]
  apply Finset.sum_subset (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)
  intro k hk hnk
  simp only [Finset.mem_range, not_lt] at hk hnk
  have hL : L ≤ (pairIdx o k half).1 ∧ L ≤ (pairIdx o k half).2 := by
    cases o <;> simp only [vm_liveNat, pairIdx] at hnk ⊢ <;> omega
  unfold vm_term
  apply List.prod_eq_zero
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil gs hne
  rw [List.mem_map]
  exact ⟨g, hg, by rw [hz g hg _ hL.1, hz g hg _ hL.2]; simp⟩

theorem vm_main_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (tables : Slice (alloc.vec.Vec F)) (o : Order) (half : Std.Usize)
    (comp : composition.Product) (live : Std.Usize) (lo hi acc : Slice F)
    (hN : comp.arity.val = tables.val.length) (ha : comp.arity.val ≤ 32)
    (hlo : lo.val.length = tables.val.length) (hhi : hi.val.length = tables.val.length)
    (hacc : acc.val.length = tables.val.length + 1) (hacc0 : ∀ m, acc.val.getD m 0 = 0)
    (hpair : ∀ k < live.val, (pairIdx o k half.val).2 ≤ Std.Usize.max) :
    vsbw.round_coefficients_loop2 inst (prodInst inst) tables o half comp lo hi acc live
      0#usize ⦃ r =>
      r.1.val.length = tables.val.length ∧ r.2.1.val.length = tables.val.length ∧
      r.2.2.val.length = tables.val.length + 1 ∧
      ∀ m < tables.val.length + 1, r.2.2.val.getD m 0 =
        (∑ k ∈ Finset.range live.val,
          vm_term o half.val (tables.val.map fun v => tab v.val) k).coeff m ⦄ := by
  unfold vsbw.round_coefficients_loop2
  apply loop.spec_decr_nat
    (fun s : Slice F × Slice F × Slice F × Std.Usize => live.val - s.2.2.2.val)
    (fun s => s.2.2.2.val ≤ live.val ∧ s.1.val.length = tables.val.length ∧
      s.2.1.val.length = tables.val.length ∧ s.2.2.1.val.length = tables.val.length + 1 ∧
      ∀ m < tables.val.length + 1, s.2.2.1.val.getD m 0 =
        (∑ k ∈ Finset.range s.2.2.2.val,
          vm_term o half.val (tables.val.map fun v => tab v.val) k).coeff m)
  · rintro ⟨l, h, a, k⟩ ⟨hk, hl, hh, hal, ha'⟩
    simp only at hk hl hh hal ha'
    unfold vsbw.round_coefficients_loop2.body
    simp only []
    by_cases hlt : k < live
    · simp only [hlt, ↓reduceIte]
      step with vm_pair_spec o k half (hpair k.val (by scalar_tac)) as ⟨ i0, i1, hi0, hi1 ⟩
      step with vm_load_spec inst hf tables l h i0 i1 hl hh as ⟨ l1, h1, hl1, hh1, hlh ⟩
      rw [hf.ring.one]; simp only [bind_ok]
      step with vm_accumulate_spec inst.RingElementInst hf.ring comp l1 h1 1 a ha
        (by omega) (by omega) (by omega) as ⟨ a1, ha1l, ha1 ⟩
      step as ⟨ k1, hk1 ⟩
      refine ⟨by scalar_tac, hl1, hh1, by omega, fun m hm => ?_, by scalar_tac⟩
      rw [ha1 m (by omega), ha' m hm, hk1, Finset.sum_range_succ, coeff_add, hN]
      congr 2
      have hlen : (tables.val.map fun v => tab v.val).length = tables.val.length := by simp
      rw [← hlen, vm_Q_eq_prod l1.val h1.val _ i0.val i1.val
        (fun t ht => by rw [(hlh t (by simpa using ht)).1]; simp)
        (fun t ht => by rw [(hlh t (by simpa using ht)).2]; simp)]
      unfold vm_term
      rw [hi0, hi1]
    · simp only [hlt, ↓reduceIte]
      simp only [WP.spec_ok]
      have : k.val = live.val := by scalar_tac
      exact ⟨hl, hh, hal, fun m hm => by rw [ha' m hm, this]⟩
  · refine ⟨by simp, hlo, hhi, hacc, fun m _ => ?_⟩
    rw [hacc0 m]; simp

/-- **`round_coefficients` with `Product`** writes the coefficients of the round
polynomial of the tables. -/
theorem vm_round_coefficients_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (tables : Slice (alloc.vec.Vec F)) (o : Order) (half : Std.Usize)
    (comp : composition.Product) (lo hi acc : Slice F)
    (ha : 1 ≤ comp.arity.val ∧ comp.arity.val ≤ 32) (hN : comp.arity.val = tables.val.length)
    (hlo : lo.val.length = tables.val.length) (hhi : hi.val.length = tables.val.length)
    (hacc : acc.val.length = tables.val.length + 1)
    (hhalf : half.val + half.val ≤ Std.Usize.max + 1) :
    vsbw.round_coefficients inst (prodInst inst) tables o half comp lo hi acc ⦃ r =>
      r.1.val.length = tables.val.length ∧ r.2.1.val.length = tables.val.length ∧
      r.2.2.val = (List.range (tables.val.length + 1)).map
        (roundPolyOf o half.val (tables.val.map fun v => tab v.val)).coeff ⦄ := by
  unfold vsbw.round_coefficients
  step with vm_longest_spec as ⟨ L, hL ⟩
  step with vm_live_spec as ⟨ live, hlive ⟩
  step with vm_zero_spec inst hf as ⟨ a0, ha0l, ha0 ⟩
  have hpair : ∀ k < live.val, (pairIdx o k half.val).2 ≤ Std.Usize.max := by
    intro k hk
    have hLm : L.val ≤ Std.Usize.max := by scalar_tac
    cases o <;> simp only [vm_liveNat, pairIdx] at hlive ⊢ <;> omega
  step with vm_main_spec inst hf tables o half comp live lo hi a0 hN ha.2 hlo hhi
    (by omega) ha0 hpair as ⟨ r, hl1, hh1, ha1l, ha1 ⟩
  refine ⟨hl1, hh1, ?_⟩
  apply List.ext_getElem (by simp [ha1l])
  intro m h1' h2'
  rw [vm_getElem_eq_getD, ha1 m (by omega), hlive, vm_sum_live]
  · simp only [List.getElem_map, List.getElem_range]
  · intro hnil
    have : tables.val.length = 0 := by simpa using hnil
    omega
  · intro g hg i hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
    unfold tab
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by have := hL t ht; omega)]
    rfl


/-! ## `message` -/

theorem vm_usize_max : Std.Usize.max + 1 = 2 ^ System.Platform.numBits := by
  rw [Std.Usize.max_def]
  have : 0 < 2 ^ Std.Usize.numBits := Nat.two_pow_pos _
  simp only [Std.Usize.numBits, UScalarTy.Usize_numBits_eq] at this ⊢
  omega

omit [Field F] in
theorem vm_half_spec (inst : ark_interop.FieldElement F) (C : Composition composition.Product F)
    (s : vsbw.Vsbw F composition.Product) (n j : ℕ) (hn : s.num_vars.val = n)
    (hj : s.bound.val = j) (hjn : j < n) (hnb : n < System.Platform.numBits) :
    vsbw.Vsbw.half inst C s ⦃ h => h.val = 2 ^ (n - j - 1) ⦄ := by
  unfold vsbw.Vsbw.half
  step as ⟨ i, hi ⟩
  step as ⟨ i1, hi1 ⟩
  have hi1' : i1.val = n - j - 1 := by scalar_tac
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
  rw [vm_if_pos (by rw [hi1', UScalarTy.Usize_numBits_eq]; omega)]
  simp only [WP.spec_ok]
  have hlt : 2 ^ (n - j - 1) < 2 ^ System.Platform.numBits :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  show (BitVec.shiftLeft (1#usize).bv i1.val).toNat = _
  show ((1#usize).bv <<< i1.val).toNat = _
  rw [BitVec.toNat_shiftLeft]
  have h1 : (1#usize).bv.toNat = 1 := by simp
  rw [h1, hi1', Nat.one_shiftLeft, UScalarTy.Usize_numBits_eq, Nat.mod_eq_of_lt hlt]

theorem vm_tables_eq (s : vsbw.Vsbw F composition.Product) (o : Order) (n j : ℕ) (pending : Bool)
    (gs : List (ℕ → F)) (rule : round.Round F) (M : RoundModel F)
    (hs : VsbwInv s o n j pending gs rule M) :
    s.tables.val.map (fun v => tab v.val) = gs := by
  apply List.ext_getElem (by simp [hs.tables_len])
  intro t h1 h2
  rw [List.getElem_map, hs.tables t h2]

/-- `vsbw_message_spec` with `n < numBits`, under which `half` does not overflow. -/
theorem vm_message_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (s : vsbw.Vsbw F composition.Product) (o : Order) (n j : ℕ) (gs : List (ℕ → F))
    (rule : round.Round F) (M : RoundModel F)
    (hs : VsbwInv s o n j false gs rule M) (hj : j < n) (hnb : n < System.Platform.numBits)
    (out : Slice F) (hout : out.val.length = M.msgLen) :
    vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.message inst (prodInst inst) s out ⦃ res =>
      res.1 = core.result.Result.Ok () ∧ VsbwInv res.2.1 o n j true gs rule M ∧
      res.2.2.val.length = M.msgLen ∧
      ∀ claim, M.sumFun (roundPolyOf o (2 ^ (n - j - 1)) gs) = claim →
        M.polyOf res.2.2.val claim = roundPolyOf o (2 ^ (n - j - 1)) gs ⦄ := by
  unfold vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.message
  have hN := hs.tables_len
  have hr : Represents s.rule M := by rw [hs.rule_eq]; exact hs.represents
  have hb : ¬ (s.bound >= s.num_vars) := by
    have := hs.bound; have := hs.num_vars; scalar_tac
  simp only [hs.pending_eq, Bool.false_eq_true, ↓reduceIte, hb]
  step with vm_slice_len_spec as ⟨ i, hi ⟩
  step with message_len_spec' inst s.rule M hr as ⟨ i1, hi1 ⟩
  have hne : ¬ ((i != i1) = true) := by
    simp only [bne_iff_ne, ne_eq, not_not]; scalar_tac
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  step with vec_deref_spec as ⟨ t, ht ⟩
  step with vm_half_spec inst (prodInst inst) s n j hs.num_vars hs.bound hj hnb as ⟨ h, hh ⟩
  step with deref_mut_spec' as ⟨ s1, b1, hs1, hb1 ⟩
  step with deref_mut_spec' as ⟨ s2, b2, hs2, hb2 ⟩
  step with deref_mut_spec' as ⟨ s3, b3, hs3, hb3 ⟩
  have hhalf : h.val + h.val ≤ Std.Usize.max + 1 := by
    rw [vm_usize_max, hh, ← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have htl : t.val.length = gs.length := by rw [ht, hN]
  step with vm_round_coefficients_spec inst hf t s.order h s.comp s1 s2 s3
    (by rw [hs.arity]; exact hs.arity_pos) (by rw [hs.arity, htl])
    (by rw [hs1, hs.lo, htl]) (by rw [hs2, hs.hi, htl]) (by rw [hs3, hs.acc, htl])
    hhalf as ⟨ l1, h1, a1, hl1, hh1, ha1 ⟩
  have hgs : t.val.map (fun v => tab v.val) = gs := by
    rw [ht]; exact vm_tables_eq s o n j false gs rule M hs
  rw [hgs, hh, hs.order, htl] at ha1
  step with vec_deref_spec as ⟨ s7, hs7 ⟩
  have hMn : M.n = gs.length + 1 := hs.degree
  have hq : (roundPolyOf o (2 ^ (n - j - 1)) gs).natDegree ≤ M.n - 1 := by
    rw [hMn, Nat.add_sub_cancel]; exact natDegree_roundPolyOf _ _ _
  step with encode_coefficients_spec inst hf s.rule M hr _ hq s7
    (by rw [hs7, hb3, ha1, hMn]) out hout as ⟨ e, out1, he, hout1, hpoly ⟩
  subst he
  simp only [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_ok,
    WP.spec_ok]
  refine ⟨trivial, ?_, hout1, hpoly⟩
  exact ⟨hs.num_vars, hs.bound, hs.le, hs.n_lt, hs.order, rfl, hs.rule_eq, hs.represents,
    hs.boolean, hs.arity, hs.arity_pos, hs.degree, hs.tables_len, hs.tables, hs.short,
    by rw [hb1, hl1, htl], by rw [hb2, hh1, htl], by rw [hb3, ha1]; simp⟩

/-- `message` sends the round polynomial. -/
theorem vsbw_message_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (s : vsbw.Vsbw F composition.Product) (o : Order) (n j : ℕ) (gs : List (ℕ → F))
    (rule : round.Round F) (M : RoundModel F)
    (hs : VsbwInv s o n j false gs rule M) (hj : j < n)
    (out : Slice F) (hout : out.val.length = M.msgLen) :
    vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.message inst (prodInst inst) s out ⦃ res =>
      res.1 = core.result.Result.Ok () ∧ VsbwInv res.2.1 o n j true gs rule M ∧
      res.2.2.val.length = M.msgLen ∧
      ∀ claim, M.sumFun (roundPolyOf o (2 ^ (n - j - 1)) gs) = claim →
        M.polyOf res.2.2.val claim = roundPolyOf o (2 ^ (n - j - 1)) gs ⦄ := by
  exact vm_message_spec inst hf s o n j gs rule M hs hj hs.n_lt out hout

end ark_sc.refine
