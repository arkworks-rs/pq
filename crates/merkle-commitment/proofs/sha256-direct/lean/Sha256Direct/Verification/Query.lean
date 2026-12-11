import Sha256Direct.Extraction
import Sha256Direct.Verification.OpenVerifySpec
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # `is_valid_query` and `queried_values`

`tree::verify::is_valid_query` computes `ov_spec.validQuery` and never fails;
`tree::open::queried_values` at the digest type reads `message[q[j]]` for
every `j`, under the precondition that every query index is in range. -/

namespace ark_mc.ov_query
open ov_spec

/-- The first entry of a valid query is in range. -/
theorem validQuery_head_lt : ∀ (x : Nat) (r : List Nat) (w : Nat),
    validQuery (x :: r) w = true → x < w
  | x, [], w, h => by simpa [validQuery] using h
  | x, y :: r, w, h => by
    simp only [validQuery, Bool.and_eq_true, decide_eq_true_eq] at h
    have := validQuery_head_lt y r w h.2
    omega

/-- Every entry of a valid query is in range (so `queried_values_spec`'s
precondition holds after `open_direct`'s `is_valid_query` check). -/
theorem validQuery_all_lt : ∀ (l : List Nat) (w : Nat), validQuery l w = true → ∀ i ∈ l, i < w
  | [], _, _, _, h => by simp at h
  | [x], w, hv, i, h => by
    simp only [List.mem_singleton] at h; subst h; simpa [validQuery] using hv
  | x :: y :: r, w, hv, i, h => by
    simp only [validQuery, Bool.and_eq_true] at hv
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact validQuery_head_lt _ (y :: r) w (by
        simp only [validQuery, Bool.and_eq_true]; exact hv)
    · exact validQuery_all_lt (y :: r) w hv.2 i h

theorem validQuery_drop_succ (l : List Nat) (w k : Nat) (hk : k + 1 < l.length) :
    validQuery (l.drop k) w =
      (decide (l[k] < l[k + 1]) && validQuery (l.drop (k + 1)) w) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hk]
  rfl

theorem is_valid_query_spec (q : Slice Std.Usize) (len : Std.Usize) :
    tree.verify.is_valid_query q len ⦃ b => b = validQuery (q.val.map (·.val)) len.val ⦄ := by
  unfold tree.verify.is_valid_query tree.verify.is_valid_query_loop
  simp only [core.slice.Slice.is_empty, core.slice.Slice.len, rust_primitives.slice.slice_length,
    bind_tc_ok, bind_ok]
  split
  · rename_i h
    have : q.val = [] := by
      apply List.eq_nil_of_length_eq_zero; simp at h; scalar_tac
    simp [WP.spec_ok, this, validQuery]
  · rename_i h
    have hne : 0 < q.val.length := by
      rcases Nat.eq_zero_or_pos q.val.length with h0 | h0
      · exfalso; apply h; simp; scalar_tac
      · exact h0
    step as ⟨ x0, hb0, hx0 ⟩
    set l := q.val.map (·.val) with hldef
    have hl : l.length = q.val.length := by simp [l]
    have hget : ∀ k (hk : k < q.val.length), l[k]'(by omega) = (q.val[k]).val := by
      intro k hk; simp [l]
    apply loop.spec_decr_nat (fun p : Bool × Std.Usize => q.val.length - p.2.val)
      (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ q.val.length ∧
        (p.1 = true → l.getD (p.2.val - 1) 0 < len.val ∧
          validQuery (l.drop (p.2.val - 1)) len.val = validQuery l len.val) ∧
        (p.1 = false → validQuery l len.val = false))
    · rintro ⟨valid, i⟩ ⟨hi1, hi2, ht, hf⟩
      simp only at hi1 hi2 ht hf
      unfold tree.verify.is_valid_query_loop.body
      simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
      split
      · rename_i hlt
        have hlt' : i.val < q.val.length := by scalar_tac
        split
        · rename_i hv
          obtain ⟨hlast, hdrop⟩ := ht hv
          step as ⟨ i2, hi2v ⟩
          step as ⟨ a, hba, ha ⟩
          step as ⟨ b, hbb, hbv0 ⟩
          have hd := validQuery_drop_succ l len.val (i.val - 1) (by omega)
          have hi1' : i.val - 1 + 1 = i.val := by omega
          simp only [hi1'] at hd
          rw [hget _ (by omega), hget _ (by omega)] at hd
          have hav : a.val = (q.val[i.val - 1]).val := by
            rw [ha]; congr 1; simp [hi2v]
          have hbv : b.val = (q.val[i.val]).val := by rw [hbv0]
          split
          · rename_i hab
            have hab' : a.val < b.val := by scalar_tac
            step as ⟨ i5, hi5 ⟩
            refine ⟨by omega, by omega, ?_, ?_, by omega⟩
            · intro hbl
              simp only [decide_eq_true_eq] at hbl
              have : i5.val - 1 = i.val := by omega
              simp only [this, List.getD_eq_getElem _ _ (show i.val < l.length by omega),
                hget _ hlt']
              refine ⟨by rw [← hbv]; scalar_tac, ?_⟩
              rw [← hdrop, hd, ← hav, ← hbv]; simp [hab']
            · intro hbl
              simp only [decide_eq_false_iff_not] at hbl
              rw [← hdrop, hd]
              have hdi : l.drop i.val = l[i.val]'(by omega) :: l.drop (i.val + 1) :=
                List.drop_eq_getElem_cons (by omega)
              cases hv2 : validQuery (l.drop i.val) len.val
              · simp
              · rw [hdi] at hv2
                have := validQuery_head_lt _ _ _ hv2
                rw [hget _ hlt', ← hbv] at this
                scalar_tac
          · rename_i hab
            have hab' : ¬ a.val < b.val := by scalar_tac
            step as ⟨ i5, hi5 ⟩
            refine ⟨by omega, by omega, by simp, ?_, by omega⟩
            intro _
            rw [← hdrop, hd, ← hav, ← hbv]; simp [hab']
        · rename_i hv
          simp only [Bool.not_eq_true] at hv
          simp [WP.spec_ok, hf hv]
      · rename_i hge
        have hieq : i.val = q.val.length := by scalar_tac
        simp only [WP.spec_ok]
        cases valid
        · simp [hf rfl]
        · obtain ⟨hlast, hdrop⟩ := ht rfl
          rw [← hdrop]
          have : l.drop (i.val - 1) = [l[i.val - 1]'(by omega)] := by
            rw [List.drop_eq_getElem_cons (by omega)]
            simp only [List.cons.injEq, true_and]
            apply List.eq_nil_of_length_eq_zero; simp; omega
          rw [this]
          rw [List.getD_eq_getElem _ _ (by omega)] at hlast
          simp [validQuery, hlast]
    · refine ⟨by simp, by simp; omega, ?_, ?_⟩
      · intro h0
        simp only [decide_eq_true_eq] at h0
        have hx : x0.val = l[0]'(by omega) := by rw [hget 0 hne, hx0]
        refine ⟨?_, by simp⟩
        have h1 : (1#usize).val - 1 = 0 := by simp
        rw [h1, List.getD_eq_getElem _ _ (by omega), ← hx]; scalar_tac
      · intro h0
        simp only [decide_eq_false_iff_not] at h0
        cases hv : validQuery l len.val
        · rfl
        · have hdi : l = l[0]'(by omega) :: l.drop 1 := by
            have := List.drop_eq_getElem_cons (l := l) (i := 0) (by omega)
            simpa using this
          rw [hdi] at hv
          have := validQuery_head_lt _ _ _ hv
          rw [hget 0 hne, ← hx0] at this
          exact absurd this h0

/-- `[u8; 32]::clone` returns its argument. -/
theorem digest_clone_eq (x : Array Std.U8 32#usize) :
    (core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone).clone x = ok x := by
  exact arr_clone_ok x

theorem digest_clone_eq' (x : Array Std.U8 32#usize) :
    core.Array.Insts.CoreCloneClone.clone core.U8.Insts.CoreCloneClone x = ok x := by
  exact arr_clone_ok x

/-- `queried_values` at the digest type, with every query index in range:
the values at the queried positions, in query order. -/
theorem queried_values_spec (message : Slice (Array Std.U8 32#usize)) (q : Slice Std.Usize)
    (hq : ∀ i ∈ q.val, i.val < message.val.length) :
    tree.open.queried_values (core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone)
        message q ⦃ v => v.val = q.val.map (fun i => message.val.getD i.val default) ⦄ := by
  unfold tree.open.queried_values tree.open.queried_values_loop
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, alloc.vec.Vec.with_capacity,
    alloc.vec.Vec.new, rust_primitives.sequence.seq_empty, bind_tc_ok]
  repeat erw [bind_ok]
  let f := fun i : Std.Usize => message.val.getD i.val default
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec (Array Std.U8 32#usize) × Std.Usize => q.val.length - p.2.val)
    (fun p => p.2.val ≤ q.val.length ∧ p.1.val = (q.val.take p.2.val).map f)
  · rintro ⟨vs, j⟩ ⟨hj, hvs⟩
    simp only at hj hvs
    unfold tree.open.queried_values_loop.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    split
    · rename_i hlt
      have hlt' : j.val < q.val.length := by scalar_tac
      step as ⟨ i1, hb1, hi1 ⟩
      have hin : i1.val < message.val.length := hq _ (by rw [hi1]; apply List.getElem_mem)
      step as ⟨ t, hb2, ht ⟩
      simp only [digest_clone_eq', bind_tc_ok]
      have hvl : vs.val.length < Std.Usize.max := by
        have := q.property; rw [hvs]; simp; omega
      step with commit_proof.vec_push_spec as ⟨ vs1, hvs1 ⟩
      step as ⟨ j1, hj1 ⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hvs1, hvs, hj1, List.take_succ_eq_append_getElem hlt', List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil, f, ht, hi1]
      rw [List.getD_eq_getElem _ _ (by rw [← hi1]; exact hin)]
    · rename_i hge
      have : j.val = q.val.length := by scalar_tac
      simp only [WP.spec_ok, hvs, this, List.take_length]
      rfl
  · simp [Slice.new_val]

end ark_mc.ov_query
