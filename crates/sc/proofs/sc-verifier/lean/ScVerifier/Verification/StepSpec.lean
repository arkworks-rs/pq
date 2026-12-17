import ScVerifier.Verification.RoundSpec
import ScVerifier.Verification.ModelFacts
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # One verifier step with a `Round`

`verify_step` with a `Round` that represents `M` accepts exactly when the
polynomial the message describes has the claimed `sumFun`, and returns the
model's next claim at the challenge the transcript gives. -/

namespace ark_sc.refine

variable {E : Type} [Field E]

theorem dot_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (a b : Slice E) (h : a.val.length ≤ b.val.length) :
    core_fns.dot inst a b ⦃ v =>
      v = ∑ i ∈ Finset.range a.val.length, a.val.getD i 0 * b.val.getD i 0 ⦄ := by
  unfold core_fns.dot
  rw [hf.ring.zero]
  simp only [bind_ok]
  unfold core_fns.dot_loop
  apply loop.spec_decr_nat (fun p : E × Std.Usize => a.val.length - p.2.val)
    (fun p => p.2.val ≤ a.val.length ∧
      p.1 = ∑ i ∈ Finset.range p.2.val, a.val.getD i 0 * b.val.getD i 0)
  · rintro ⟨s, i⟩ ⟨hi, hs⟩
    simp only at hi hs
    unfold core_fns.dot_loop.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
    by_cases hlt : i < a.len
    · rw [if_pos hlt]
      have hia : i.val < a.val.length := by scalar_tac
      have hib : i.val < b.val.length := by omega
      step as ⟨ x, hx0, hx ⟩
      step as ⟨ y, hy0, hy ⟩
      rw [hf.ring.mul]
      simp only [bind_ok]
      rw [hf.ring.add]
      simp only [bind_ok]
      step as ⟨ i2, hi2 ⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi2, Finset.sum_range_succ, hs]
      congr 2
      · rw [hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia, Option.getD_some]
      · rw [hy, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hib, Option.getD_some]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : i.val = a.val.length := by scalar_tac
      rw [hs, this]
  · exact ⟨by scalar_tac, by simp⟩

omit [Field E] in
theorem mapM_clone_eq (cl : core.clone.Clone E) (hclone : ∀ a, cl.clone a = ok a) (l : List E) :
    l.mapM cl.clone = ok l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [List.mapM_cons, hclone, ih]
    exact map_pure (List.cons a) l

omit [Field E] in
theorem from_elem_spec' (cl : core.clone.Clone E) (hclone : ∀ a, cl.clone a = ok a)
    (x : E) (n : Std.Usize) :
    alloc.vec.from_elem cl x n ⦃ v => v.val = List.replicate n.val x ⦄ := by
  unfold alloc.vec.from_elem rust_primitives.sequence.seq_create
  by_cases hn : n.val = 0
  · simp [hn]
    exact (WP.spec_ok _).mpr (by simp)
  · simp only [hn, if_false]
    rw [mapM_clone_eq cl hclone]
    simp
    rw [dif_pos (by scalar_tac)]
    obtain ⟨m, hm⟩ : ∃ m, n.val = m + 1 := ⟨n.val - 1, by omega⟩
    refine (WP.spec_ok _).mpr ?_
    simp [hm, List.replicate_succ']

omit [Field E] in
theorem deref_mut_spec' (v : alloc.vec.Vec E) :
    alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut v ⦃ r =>
      r.1.val = v.val ∧ ∀ s' : Slice E, (r.2 s').val = s'.val ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut alloc.vec.Vec.as_mut_slice
  have h0 : rust_primitives.sequence.seq_to_slice_mut v ⦃ r =>
      r.1.val = v.val ∧ ∀ s' : Slice E, (r.2 s').val = s'.val ⦄ := by
    unfold rust_primitives.sequence.seq_to_slice_mut
    exact (WP.spec_ok _).mpr ⟨rfl, fun _ => rfl⟩
  step with h0 as ⟨ s, back, hs, hb ⟩
  exact ⟨hs, fun s' => hb s'⟩

omit [Field E] in
theorem vec_index_range_spec (v : alloc.vec.Vec E) (a b : Std.Usize) (ha : a.val = 0)
    (hb : b.val = v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice E) v
      { start := a, «end» := b } ⦃ s => s.val = v.val ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref
  simp only [alloc.vec.Vec.as_slice,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice]
  step with seq_to_slice_spec as ⟨ s, hs ⟩
  have h1 : a ≤ b := by scalar_tac
  have h2 : b ≤ s.len := by scalar_tac
  have h3 : a.val ≤ b.val ∧ b.val ≤ s.length := by scalar_tac
  rw [if_pos h1, if_pos h2, if_pos h3]
  simp only [bind_ok, WP.spec_ok]
  simp [List.slice, ha, hb, hs]

theorem loop0_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (claim : E) (msg next : Slice E) (len outs : Std.Usize) (coefs rows : alloc.vec.Vec E)
    (a : E) (hcoefs : coefs.val = [a]) (houts : outs.val = 1)
    (hrows : rows.val.length = len.val) (hmsg : msg.val.length = len.val)
    (hnext : next.val.length = 1) :
    core_fns.verify_step_outputs_loop0 inst claim msg next len outs coefs rows 0#usize ⦃ r =>
      r.val = [a * claim + ∑ i ∈ Finset.range len.val, rows.val.getD i 0 * msg.val.getD i 0] ⦄ := by
  unfold core_fns.verify_step_outputs_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => 1 - p.2.val)
    (fun p => (p.2.val = 0 ∧ p.1 = next) ∨ (p.2.val = 1 ∧
      p.1.val = [a * claim + ∑ i ∈ Finset.range len.val, rows.val.getD i 0 * msg.val.getD i 0]))
  · rintro ⟨nx, k⟩ hinv
    simp only at hinv
    unfold core_fns.verify_step_outputs_loop0.body
    simp only []
    by_cases hlt : k < outs
    · rw [if_pos hlt]
      have hk0 : k.val = 0 := by scalar_tac
      have hnx : nx = next := by rcases hinv with h | h <;> [exact h.2; omega]
      have hnxl : nx.val.length = 1 := by rw [hnx]; exact hnext
      step with vec_index_spec as ⟨ t, ht ⟩
      rw [hf.ring.mul]
      simp only [bind_ok]
      step as ⟨ i, hi ⟩
      step as ⟨ i1, hi1 ⟩
      step as ⟨ i2, hi2 ⟩
      step with vec_index_range_spec rows i i2 (by scalar_tac) (by scalar_tac) as ⟨ sl, hsl ⟩
      step with dot_spec inst hf sl msg (by scalar_tac) as ⟨ d, hd ⟩
      rw [hf.ring.add]
      simp only [bind_ok]
      step as ⟨ nx1, hnxb, hnx1 ⟩
      refine ⟨Or.inr ⟨by scalar_tac, ?_⟩, by scalar_tac⟩
      rw [hnx1, Slice.set_val_eq]
      obtain ⟨x0, hx0⟩ : ∃ x0, nx.val = [x0] := by
        match h : nx.val, hnxl with
        | [x0], _ => exact ⟨x0, rfl⟩
      rw [hx0, hk0, hd, ht, hcoefs, hk0, hsl, hrows]
      simp
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      rcases hinv with h | h
      · exfalso; scalar_tac
      · exact h.2
  · exact Or.inl ⟨rfl, rfl⟩

theorem loop1_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst)
    (claim : E) (msg next : Slice E) (len outs : Std.Usize) (coefs rows : alloc.vec.Vec E)
    (a : E) (hcoefs : coefs.val = [a]) (houts : outs.val = 1)
    (hrows : rows.val.length = len.val) (hmsg : msg.val.length = len.val)
    (hnext : next.val.length = 1) :
    core_fns.verify_step_outputs_loop1 inst claim msg next len outs coefs rows 0#usize ⦃ r =>
      r.val = [a * claim + ∑ i ∈ Finset.range len.val, rows.val.getD i 0 * msg.val.getD i 0] ⦄ := by
  unfold core_fns.verify_step_outputs_loop1
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => 1 - p.2.val)
    (fun p => (p.2.val = 0 ∧ p.1 = next) ∨ (p.2.val = 1 ∧
      p.1.val = [a * claim + ∑ i ∈ Finset.range len.val, rows.val.getD i 0 * msg.val.getD i 0]))
  · rintro ⟨nx, k⟩ hinv
    simp only at hinv
    unfold core_fns.verify_step_outputs_loop1.body
    simp only []
    by_cases hlt : k < outs
    · rw [if_pos hlt]
      have hk0 : k.val = 0 := by scalar_tac
      have hnx : nx = next := by rcases hinv with h | h <;> [exact h.2; omega]
      have hnxl : nx.val.length = 1 := by rw [hnx]; exact hnext
      step with vec_index_spec as ⟨ t, ht ⟩
      rw [hf.ring.mul]
      simp only [bind_ok]
      step as ⟨ i, hi ⟩
      step as ⟨ i1, hi1 ⟩
      step as ⟨ i2, hi2 ⟩
      step with vec_index_range_spec rows i i2 (by scalar_tac) (by scalar_tac) as ⟨ sl, hsl ⟩
      step with dot_spec inst hf sl msg (by scalar_tac) as ⟨ d, hd ⟩
      rw [hf.ring.add]
      simp only [bind_ok]
      step as ⟨ nx1, hnxb, hnx1 ⟩
      refine ⟨Or.inr ⟨by scalar_tac, ?_⟩, by scalar_tac⟩
      rw [hnx1, Slice.set_val_eq]
      obtain ⟨x0, hx0⟩ : ∃ x0, nx.val = [x0] := by
        match h : nx.val, hnxl with
        | [x0], _ => exact ⟨x0, rfl⟩
      rw [hx0, hk0, hd, ht, hcoefs, hk0, hsl, hrows]
      simp
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      rcases hinv with h | h
      · exfalso; scalar_tac
      · exact h.2
  · exact Or.inl ⟨rfl, rfl⟩

/-! ## The algebra of a left-out entry -/

/-- The coordinate held by message entry `p` when entry `o` is left out. -/
def unslot (o p : ℕ) : ℕ := if p < o then p else p + 1

theorem foldr_sum (L : List ℕ) (h : ℕ → E) :
    L.foldr (fun j s => h j + s) 0 = ∑ p ∈ Finset.range L.length, h (L.getD p 0) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.foldr_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem filter_omit (n o : ℕ) (ho : o < n) (q : ℕ → Bool) (hq : ∀ j, q j = decide (j ≠ o)) :
    (List.range n).filter q =
      List.range o ++ (List.range (n - 1 - o)).map (fun p => p + o + 1) := by
  have hqe : q = fun j => decide (j ≠ o) := funext hq
  subst hqe
  induction n, ho using Nat.le_induction with
  | base =>
    rw [List.range_succ, List.filter_append,
      List.filter_eq_self.mpr (fun j hj => by simp at hj; simp; omega)]
    simp
  | succ n hn ih =>
    rw [List.range_succ, List.filter_append, ih,
      show n + 1 - 1 - o = (n - 1 - o) + 1 by omega, List.range_succ, List.map_append]
    simp only [List.append_assoc, List.map_cons, List.map_nil]
    have : n ≠ o := by omega
    simp [this]
    omega

theorem filter_omit_getD (n o : ℕ) (p : ℕ) (hp : p < n - 1) :
    (List.range o ++ (List.range (n - 1 - o)).map (fun p => p + o + 1)).getD p 0 =
      unslot o p := by
  unfold unslot
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_range, List.getElem?_map]
    rw [List.getElem?_range (by omega)]
    simp
    omega

theorem getD_map_nat (L : List ℕ) (f : ℕ → E) (p : ℕ) (hp : p < L.length) :
    (L.map f).getD p 0 = f (L.getD p 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]

theorem sum_omit (g : ℕ → E) (n o : ℕ) (ho : o < n) :
    ∑ j ∈ Finset.range n, g j = g o + ∑ p ∈ Finset.range (n - 1), g (unslot o p) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = o + 1 + m := ⟨n - o - 1, by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_succ, show o + 1 + m - 1 = o + m by omega,
    Finset.sum_range_add]
  have h1 : ∑ p ∈ Finset.range o, g (unslot o p) = ∑ p ∈ Finset.range o, g p :=
    Finset.sum_congr rfl (fun p hp => by
      rw [Finset.mem_range] at hp; simp [unslot, hp])
  have h2 : ∑ x ∈ Finset.range m, g (unslot o (o + x)) = ∑ x ∈ Finset.range m, g (o + 1 + x) :=
    Finset.sum_congr rfl (fun x _ => by
      unfold unslot; rw [if_neg (by omega)]; congr 1; omega)
  rw [h1, h2]
  ring

theorem final_alg (S t claim wo Bo : E) (N : ℕ) (B W m : ℕ → E) (ht : t = Bo * wo⁻¹) :
    S * t * claim + ∑ p ∈ Finset.range N, S * (B p - t * W p) * m p =
      S * ((claim - ∑ p ∈ Finset.range N, W p * m p) / wo * Bo +
        ∑ p ∈ Finset.range N, m p * B p) := by
  have h1 : ∑ p ∈ Finset.range N, S * (B p - t * W p) * m p =
      S * ∑ p ∈ Finset.range N, m p * B p - S * t * ∑ p ∈ Finset.range N, W p * m p := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [h1, ht]
  ring

/-- The rows `next_rows` writes. -/
noncomputable def nextRowList (M : RoundModel E) (c : E) : List E :=
  ((List.range M.n).filter (fun j => some j ≠ M.left)).map
    (fun j => M.scale c * ((M.basis j).eval c - M.leftCoef c * M.weight j))

theorem nextRowList_length (M : RoundModel E) (hwf : M.WellFormed) (c : E) :
    (nextRowList M c).length = M.msgLen := by
  unfold nextRowList
  cases hl : M.left with
  | none => simp [RoundModel.msgLen, hl]
  | some o =>
    have ho : o < M.n := (hwf.left o hl).1
    rw [List.length_map, filter_omit M.n o ho _ (fun j => by simp)]
    simp [RoundModel.msgLen, hl]
    omega

theorem check_alg (M : RoundModel E) (hl : M.left = none) (msg : List E) (claim : E) :
    ∑ i ∈ Finset.range M.n, ((List.range M.n).map M.weight).getD i 0 * msg.getD i 0 =
      M.sumFun (M.polyOf msg claim) := by
  rw [M.sumFun_polyOf]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hco : M.coords msg claim i = msg.getD i 0 := by simp [RoundModel.coords, hl]
  rw [hco]
  simp [List.getD_eq_getElem?_getD, hi]

theorem next_alg (M : RoundModel E) (hwf : M.WellFormed) (msg : List E) (claim c : E) :
    M.scale c * M.leftCoef c * claim +
      ∑ i ∈ Finset.range M.msgLen, (nextRowList M c).getD i 0 * msg.getD i 0 =
      M.nextFun (M.polyOf msg claim) c := by
  unfold RoundModel.nextFun
  rw [M.eval_polyOf]
  cases hl : M.left with
  | none =>
    have hlc : M.leftCoef c = 0 := by simp [RoundModel.leftCoef, hl]
    have hml : M.msgLen = M.n := by simp [RoundModel.msgLen, hl]
    rw [hml, hlc, Finset.mul_sum, mul_zero, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hrow : (nextRowList M c).getD i 0 =
        M.scale c * ((M.basis i).eval c - 0 * M.weight i) := by
      unfold nextRowList
      rw [hlc, getD_map_nat _ _ _ (by simp [hl]; exact hi)]
      simp [hl, List.getD_eq_getElem?_getD, hi]
    have hco : M.coords msg claim i = msg.getD i 0 := by simp [RoundModel.coords, hl]
    rw [hrow, hco]
    ring
  | some o =>
    have ho : o < M.n := (hwf.left o hl).1
    have hml : M.msgLen = M.n - 1 := by simp [RoundModel.msgLen, hl]
    have hlc : M.leftCoef c = (M.basis o).eval c * (M.weight o)⁻¹ := by
      simp [RoundModel.leftCoef, hl]
    have hslot : ∀ p, M.slot (unslot o p) = p := by
      intro p; simp only [RoundModel.slot, hl, unslot]; split_ifs <;> omega
    have hrow : ∀ p < M.n - 1, (nextRowList M c).getD p 0 =
        M.scale c * ((M.basis (unslot o p)).eval c - M.leftCoef c * M.weight (unslot o p)) := by
      intro p hp
      unfold nextRowList
      rw [filter_omit M.n o ho _ (fun j => by simp [hl]), getD_map_nat _ _ _ (by simp; omega),
        filter_omit_getD M.n o p hp]
    have hco : ∀ p, M.coords msg claim (unslot o p) = msg.getD p 0 := by
      intro p
      have hne : unslot o p ≠ o := by unfold unslot; split_ifs <;> omega
      simp only [RoundModel.coords, hl, if_neg hne, hslot]
    have hco0 : M.coords msg claim o = (claim - ∑ p ∈ Finset.range (M.n - 1),
        M.weight (unslot o p) * msg.getD p 0) / M.weight o := by
      simp only [RoundModel.coords, hl, if_true]
      rw [foldr_sum, filter_omit M.n o ho _ (fun j => rfl)]
      have hlen' : (List.range o ++ (List.range (M.n - 1 - o)).map
          (fun p => p + o + 1)).length = M.n - 1 := by simp; omega
      rw [hlen']
      congr 2
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mem_range] at hp
      rw [filter_omit_getD M.n o p hp, hslot]
    have hs1 : ∑ p ∈ Finset.range (M.n - 1), (nextRowList M c).getD p 0 * msg.getD p 0 =
        ∑ p ∈ Finset.range (M.n - 1), M.scale c * ((M.basis (unslot o p)).eval c -
          M.leftCoef c * M.weight (unslot o p)) * msg.getD p 0 :=
      Finset.sum_congr rfl (fun p hp => by rw [hrow p (Finset.mem_range.mp hp)])
    rw [hml, hs1, sum_omit _ M.n o ho, hco0]
    simp only [hco]
    exact final_alg (M.scale c) (M.leftCoef c) claim (M.weight o) ((M.basis o).eval c) (M.n - 1)
      (fun p => (M.basis (unslot o p)).eval c) (fun p => M.weight (unslot o p))
      (fun p => msg.getD p 0) hlc

theorem vso_round {T : Type} (inst : ark_interop.FieldElement E)
    (hf : FieldLawful inst)
    (hclone : ∀ a, inst.RingElementInst.coremarkerCopyInst.cloneCloneInst.clone a = ok a)
    (tinst : Transcript T E)
    (habs : ∀ t m, ∃ t', tinst.absorb t m = ok t')
    (hsq : ∀ t, ∃ c t', tinst.squeeze t = ok (c, t'))
    (r : round.Round E) (M : RoundModel E) (hr : Represents r M)
    (t : T) (claim : E) (msg : Slice E) (hlen : msg.val.length = M.msgLen)
    (next : Slice E) (hnext : next.val.length = 1) :
    core_fns.verify_step_outputs inst (round.Round.Insts.Ark_scStepRule inst) tinst r t claim
      msg next ⦃ res =>
      match res.1 with
      | core.result.Result.Ok c =>
        res.2.2.val = [M.nextFun (M.polyOf msg.val claim) c] ∧
        M.sumFun (M.polyOf msg.val claim) = claim ∧
        ∃ t1, tinst.absorb t msg = ok t1 ∧ tinst.squeeze t1 = ok (c, res.2.1)
      | core.result.Result.Err e =>
        e = Error.Rejected ∧ M.sumFun (M.polyOf msg.val claim) ≠ claim ⦄ := by
  unfold core_fns.verify_step_outputs
  simp only [round.Round.Insts.Ark_scStepRule, StepRule.outputs.default, bind_ok,
    core.slice.Slice.len, rust_primitives.slice.slice_length]
  step with message_len_spec inst r M hr as ⟨ len, hlenv ⟩
  have hc1 : ¬ ((msg.len != len) = true) := by
    simp only [bne_iff_ne, ne_eq, not_not]; scalar_tac
  have hc2 : ¬ ((next.len != 1#usize) = true) := by
    simp only [bne_iff_ne, ne_eq, not_not]; scalar_tac
  rw [if_neg hc1, if_neg hc2, hf.ring.zero]
  simp only [bind_ok]
  step with from_elem_spec' _ hclone as ⟨ row, hrow ⟩
  step with deref_mut_spec' as ⟨ s, back, hs, hb ⟩
  step with check_row_spec inst hf r M hr s (by rw [hs, hrow]; simp [hlenv]) as ⟨ rr, s1, hcr1, hcr2 ⟩
  by_cases hl : M.left = none
  · obtain ⟨hrr, hs1⟩ := hcr1 hl
    rw [hrr]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, if_true]
    step with vec_deref_spec as ⟨ s2, hs2 ⟩
    have hn : M.msgLen = M.n := by simp [RoundModel.msgLen, hl]
    step with dot_spec inst hf s2 msg (by rw [hs2, hb, hs1, hlen, hn]; simp) as ⟨ d, hd ⟩
    have hdv : d = M.sumFun (M.polyOf msg.val claim) := by
      rw [hd, hs2, hb, hs1, ← check_alg M hl msg.val claim]; simp
    rw [hf.ring.ne_spec]
    simp only [bind_ok]
    by_cases hdc : d = claim
    · have hsum : M.sumFun (M.polyOf msg.val claim) = claim := by rw [← hdv, hdc]
      rw [if_neg (by simp [hdc])]
      obtain ⟨t1, ht1⟩ := habs t msg
      rw [ht1]
      simp only [bind_ok]
      obtain ⟨c, t2, hc⟩ := hsq t1
      simp only [round.Round.Insts.Ark_scStepRule.sample, hc, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
      step with from_elem_spec' _ hclone as ⟨ coefs, hcoefs ⟩
      step as ⟨ i2, hi2 ⟩
      step with from_elem_spec' _ hclone as ⟨ rows, hrows ⟩
      step with deref_mut_spec' as ⟨ s3, back1, hs3, hb1 ⟩
      step with deref_mut_spec' as ⟨ s4, back2, hs4, hb2 ⟩
      step with next_rows_spec inst hf r M hr c s3 s4 (by rw [hs3, hcoefs]; simp)
        (by rw [hs4, hrows, List.length_replicate, hi2, hlenv, one_mul]) as ⟨ rr2, s5, s6, hn1, hn2, hn3 ⟩
      rw [hn1]
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
      step with loop0_spec inst hf claim msg next len 1#usize (back1 s5) (back2 s6)
        (M.scale c * M.leftCoef c) (by rw [hb1, hn2]) rfl
        (by rw [hb2, hn3, hlenv]; exact nextRowList_length M hr.wf c) (by rw [hlen, hlenv]) hnext
        as ⟨ nx, hnx ⟩
      rw [hnx, hb2, hn3, hlenv]
      exact ⟨congrArg (fun x => [x]) (next_alg M hr.wf msg.val claim c), hsum, hc⟩
    · rw [if_pos (by simp [hdc])]
      simp only [WP.spec_ok]
      exact ⟨by simp, by rw [← hdv]; exact hdc⟩
  · have hrr := hcr2 hl
    obtain ⟨o, ho⟩ : ∃ o, M.left = some o := Option.ne_none_iff_exists'.mp hl
    have hsum : M.sumFun (M.polyOf msg.val claim) = claim :=
      M.sumFun_polyOf_left hr.wf ho msg.val claim
    rw [hrr]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
    rw [if_neg (by simp)]
    · obtain ⟨t1, ht1⟩ := habs t msg
      rw [ht1]
      simp only [bind_ok]
      obtain ⟨c, t2, hc⟩ := hsq t1
      simp only [round.Round.Insts.Ark_scStepRule.sample, hc, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
      step with from_elem_spec' _ hclone as ⟨ coefs, hcoefs ⟩
      step as ⟨ i2, hi2 ⟩
      step with from_elem_spec' _ hclone as ⟨ rows, hrows ⟩
      step with deref_mut_spec' as ⟨ s3, back1, hs3, hb1 ⟩
      step with deref_mut_spec' as ⟨ s4, back2, hs4, hb2 ⟩
      step with next_rows_spec inst hf r M hr c s3 s4 (by rw [hs3, hcoefs]; simp)
        (by rw [hs4, hrows, List.length_replicate, hi2, hlenv, one_mul]) as ⟨ rr2, s5, s6, hn1, hn2, hn3 ⟩
      rw [hn1]
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
      step with loop1_spec inst hf claim msg next len 1#usize (back1 s5) (back2 s6)
        (M.scale c * M.leftCoef c) (by rw [hb1, hn2]) rfl
        (by rw [hb2, hn3, hlenv]; exact nextRowList_length M hr.wf c) (by rw [hlen, hlenv]) hnext
        as ⟨ nx, hnx ⟩
      rw [hnx, hb2, hn3, hlenv]
      exact ⟨congrArg (fun x => [x]) (next_alg M hr.wf msg.val claim c), hsum, hc⟩

theorem verify_step_round_of_clone {T : Type} (inst : ark_interop.FieldElement E)
    (hf : FieldLawful inst)
    (hclone : ∀ a, inst.RingElementInst.coremarkerCopyInst.cloneCloneInst.clone a = ok a)
    (tinst : Transcript T E)
    (habs : ∀ t m, ∃ t', tinst.absorb t m = ok t')
    (hsq : ∀ t, ∃ c t', tinst.squeeze t = ok (c, t'))
    (r : round.Round E) (M : RoundModel E) (hr : Represents r M)
    (t : T) (claim : E) (msg : Slice E) (hlen : msg.val.length = M.msgLen) :
    core_fns.verify_step inst (round.Round.Insts.Ark_scStepRule inst) tinst r t claim msg ⦃ res =>
      match res.1 with
      | core.result.Result.Ok (next, c) =>
        M.sumFun (M.polyOf msg.val claim) = claim ∧
        next = M.nextFun (M.polyOf msg.val claim) c ∧
        ∃ t1, tinst.absorb t msg = ok t1 ∧ tinst.squeeze t1 = ok (c, res.2)
      | core.result.Result.Err e =>
        e = Error.Rejected ∧ M.sumFun (M.polyOf msg.val claim) ≠ claim ⦄ := by
  unfold core_fns.verify_step
  have hout : (round.Round.Insts.Ark_scStepRule inst).outputs r = ok 1#usize := rfl
  rw [hout, hf.ring.zero]
  simp only [bind_ok]
  rw [if_neg (by simp)]
  step as ⟨ s, back, hs, hback ⟩
  step with vso_round inst hf hclone tinst habs hsq r M hr t claim msg hlen s
    (by rw [hs]; simp) as ⟨ res, t1, s1, hres ⟩
  cases res with
  | Ok c =>
    obtain ⟨hs1, hsum, t', ha, hsq'⟩ := hres
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
    step as ⟨ x, hx0, hx ⟩
    have hv : (back s1).val = s1.val := by
      rw [hback]; exact Array.from_slice_val _ _ (by rw [hs1]; rfl)
    refine ⟨hsum, ?_, t', ha, hsq'⟩
    rw [hx]
    simp [hv, hs1]
  | Err e =>
    obtain ⟨he, hne⟩ := hres
    simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket.from, he, hne]

/-- **One verifier step with a `Round`.** The
step accepts exactly when the polynomial the message describes has the
claimed `sumFun`; the next claim is the model's at the challenge the
transcript squeezes after absorbing the message. -/
theorem verify_step_round {T : Type} (inst : ark_interop.FieldElement E)
    (hf : FieldLawful inst) (tinst : Transcript T E)
    (habs : ∀ t m, ∃ t', tinst.absorb t m = ok t')
    (hsq : ∀ t, ∃ c t', tinst.squeeze t = ok (c, t'))
    (r : round.Round E) (M : RoundModel E) (hr : Represents r M)
    (t : T) (claim : E) (msg : Slice E) (hlen : msg.val.length = M.msgLen) :
    core_fns.verify_step inst (round.Round.Insts.Ark_scStepRule inst) tinst r t claim msg ⦃ res =>
      match res.1 with
      | core.result.Result.Ok (next, c) =>
        M.sumFun (M.polyOf msg.val claim) = claim ∧
        next = M.nextFun (M.polyOf msg.val claim) c ∧
        ∃ t1, tinst.absorb t msg = ok t1 ∧ tinst.squeeze t1 = ok (c, res.2)
      | core.result.Result.Err e =>
        e = Error.Rejected ∧ M.sumFun (M.polyOf msg.val claim) ≠ claim ⦄ :=
  verify_step_round_of_clone inst hf hf.ring.clone tinst habs hsq r M hr t claim msg hlen

end ark_sc.refine
