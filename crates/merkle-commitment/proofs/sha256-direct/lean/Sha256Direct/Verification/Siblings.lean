import Sha256Direct.Extraction
import Sha256Direct.Verification.Level
import Sha256Direct.Verification.Commit
import Sha256Direct.Verification.OpenVerifySpec
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.unusedSimpArgs false

/-! # `select_siblings` at arity 2, no carry

Rust: `select_siblings` in `src/tree/open.rs`; `open_input`,
`Collection::select_siblings_dispatch` and `LayerBackend::select_siblings` in
`src/macros/collection.rs`.

Family F: arity 2, `carry = false`, even width `w`, `w / 2` digests. The
arrivals are `input` followed by a promoted `tail`; family F promotes nothing,
so the backend is called with no tail. Main theorems: `select_siblings_spec`
(generic `T` with a clone that returns its argument, any `tail`;
`select_siblings_digest_spec` at `T = [u8; 32]` with an empty tail) and
`layer_select_siblings_spec` (the backend on layers, no tail).

1. Pure facts about `ov_spec.validQuery`, `sibs`, `parents`: suffixes of a
   valid query are valid, every sibling index is below the (even) width, and
   one group step of the Rust walk (`sibs_step`, `parents_step`).
2. `is_valid_query_spec`: `is_valid_query` returns `true` on a valid query.
3. `inner_spec`: the `for node in start..end` loop (two nodes) is one group.
4. `outer_spec`: the `while t < tracked.len()` loop computes `sibs`, `parents`.
5. `selected_spec`: the copy loop reads `(input ++ tail)[siblings[s]]`.

The promoting branch (the copy of the last `width % arity` arrivals) is not
taken here. -/

namespace ark_mc.ov_siblings
open ov_spec

/-! ## 1. Pure facts -/

theorem validQuery_head_lt : ∀ (i : Nat) (l : List Nat) (w : Nat),
    validQuery (i :: l) w = true → i < w
  | i, [], w, h => by simpa [validQuery] using h
  | i, j :: l, w, h => by
    simp only [validQuery, Bool.and_eq_true, decide_eq_true_eq] at h
    have := validQuery_head_lt j l w h.2
    omega

theorem validQuery_tail {i j : Nat} {l : List Nat} {w : Nat}
    (h : validQuery (i :: j :: l) w = true) : i < j ∧ validQuery (j :: l) w = true := by
  simpa [validQuery] using h

theorem validQuery_drop : ∀ (L : List Nat) (w t : Nat), validQuery L w = true →
    t < L.length → validQuery (L.drop t) w = true
  | L, w, 0, h, _ => by simpa using h
  | [], _, _ + 1, _, ht => by simp at ht
  | [_], _, t + 1, _, ht => by simp at ht
  | i :: j :: l, w, t + 1, h, ht => by
    simp only [List.drop_succ_cons]
    exact validQuery_drop (j :: l) w t (validQuery_tail h).2 (by simp at ht ⊢; omega)

theorem validQuery_mem_lt : ∀ (L : List Nat) (w : Nat), validQuery L w = true →
    ∀ x ∈ L, x < w
  | [], _, _, x, hx => by simp at hx
  | [i], w, h, x, hx => by
    simp at hx; subst hx; exact validQuery_head_lt _ [] w h
  | i :: j :: l, w, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact validQuery_head_lt _ _ w h
    · exact validQuery_mem_lt (j :: l) w (validQuery_tail h).2 x hx

theorem sib_lt {i w : Nat} (hi : i < w) (hw : w % 2 = 0) : sib i < w := by
  unfold sib; split <;> omega

theorem sibs_lt : ∀ (L : List Nat) (w : Nat), validQuery L w = true → w % 2 = 0 →
    ∀ x ∈ sibs L, x < w
  | [], _, _, _, x, hx => by simp [sibs] at hx
  | [i], w, h, hw, x, hx => by
    simp [sibs] at hx; subst hx; exact sib_lt (validQuery_head_lt _ [] w h) hw
  | i :: j :: l, w, h, hw, x, hx => by
    have ⟨_, h2⟩ := validQuery_tail h
    simp only [sibs] at hx
    split at hx
    · cases l with
      | nil => simp [sibs] at hx
      | cons k l => exact sibs_lt (k :: l) w (validQuery_tail h2).2 hw x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact sib_lt (validQuery_head_lt _ _ w h) hw
      · exact sibs_lt (j :: l) w h2 hw x hx

theorem sibs_length_le : ∀ L : List Nat, (sibs L).length ≤ L.length
  | [] => by simp [sibs]
  | [_] => by simp [sibs]
  | i :: j :: l => by
    simp only [sibs]
    split
    · have := sibs_length_le l; simp; omega
    · have := sibs_length_le (j :: l); simp at this ⊢; omega

theorem parents_length_le : ∀ L : List Nat, (parents L).length ≤ L.length
  | [] => by simp [parents]
  | [_] => by simp [parents]
  | i :: j :: l => by
    simp only [parents]
    split
    · have := parents_length_le l; simp; omega
    · have := parents_length_le (j :: l); simp at this ⊢; omega

/-- A group of one tracked index (its next entry, if any, is not its pair). -/
theorem sibs_single (i : Nat) (l : List Nat) (h : ∀ j r, l = j :: r → ¬ paired i j) :
    sibs (i :: l) = sib i :: sibs l := by
  cases l with
  | nil => simp [sibs]
  | cons j r => simp [sibs, h j r rfl]

theorem parents_single (i : Nat) (l : List Nat) (h : ∀ j r, l = j :: r → ¬ paired i j) :
    parents (i :: l) = i / 2 :: parents l := by
  cases l with
  | nil => simp [parents]
  | cons j r => simp [parents, h j r rfl]

theorem sibs_pair (i : Nat) (r : List Nat) (h : i % 2 = 0) :
    sibs (i :: (i + 1) :: r) = sibs r := by
  simp [sibs, paired, h]

theorem parents_pair (i : Nat) (r : List Nat) (h : i % 2 = 0) :
    parents (i :: (i + 1) :: r) = i / 2 :: parents r := by
  simp [parents, paired, h]

theorem validQuery_ne_nil {L : List Nat} {w : Nat} (h : validQuery L w = true) : L ≠ [] := by
  rintro rfl; simp [validQuery] at h

/-- Consecutive entries of a valid query increase. -/
theorem validQuery_getElem_lt {L : List Nat} {w : Nat} (h : validQuery L w = true) (k : Nat)
    (hk : k + 1 < L.length) : L[k] < L[k + 1] := by
  have hd := validQuery_drop L w k h (by omega)
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)] at hd
  exact (validQuery_tail hd).1

/-! ## 2. `is_valid_query` -/

theorem is_valid_query_spec (q : Slice Std.Usize) (w : Std.Usize)
    (h : validQuery (q.val.map (·.val)) w.val = true) :
    tree.verify.is_valid_query q w ⦃ b => b = true ⦄ := by
  have hne := validQuery_ne_nil h
  have hlen : 0 < q.val.length := by
    rcases hq : q.val with _ | ⟨a, l⟩
    · simp [hq] at hne
    · simp
  have hlt : ∀ k (hk : k < q.val.length), q.val[k].val < w.val := fun k hk =>
    validQuery_mem_lt _ _ h _ (List.mem_map.mpr ⟨q.val[k], List.getElem_mem hk, rfl⟩)
  have hinc : ∀ k (hk : k + 1 < q.val.length), q.val[k].val < q.val[k + 1].val := by
    intro k hk
    have := validQuery_getElem_lt h k (by simpa using hk)
    simpa using this
  unfold tree.verify.is_valid_query tree.verify.is_valid_query_loop
  have hb' : ¬ (Slice.len q = 0#usize) := by
    intro h0; have := congrArg UScalar.val h0; simp only [Slice.len] at this; scalar_tac
  simp only [core.slice.Slice.is_empty, core.slice.Slice.len, rust_primitives.slice.slice_length,
    bind_tc_ok, bind_ok, hb', decide_false, Bool.false_eq_true, ite_false]
  step as ⟨ x0, hb0, hx0 ⟩
  apply loop.spec_decr_nat (fun p : Bool × Std.Usize => q.val.length - p.2.val)
    (fun p => p.1 = true ∧ 1 ≤ p.2.val ∧ p.2.val ≤ q.val.length)
  · rintro ⟨v, i⟩ ⟨hv, hi1, hi2⟩
    simp only at hv hi1 hi2
    cases v with
    | false => simp at hv
    | true =>
    simp only
    unfold tree.verify.is_valid_query_loop.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    split
    · rename_i hilt
      have hilt' : i.val < q.val.length := by scalar_tac
      simp only [ite_true]
      step as ⟨ i2, hi2' ⟩
      step as ⟨ x3, hb3, hx3 ⟩
      step as ⟨ x4, hb4, hx4 ⟩
      have hc := hinc i2.val (by omega)
      have hw := hlt i.val hilt'
      have e : i2.val + 1 = i.val := by omega
      simp only [e] at hc
      have h34 : x3 < x4 := by rw [hx3, hx4]; scalar_tac
      have h4w : x4 < w := by rw [hx4]; scalar_tac
      rw [if_pos h34, decide_eq_true h4w]
      step as ⟨ i5, hi5 ⟩
      refine ⟨by omega, by scalar_tac, by scalar_tac⟩
    · simp [WP.spec_ok]
  · refine ⟨?_, by simp, by simp; omega⟩
    rw [hx0]; simp only [decide_eq_true_eq]
    have := hlt 0 hlen; scalar_tac

/-! ## 3. The inner loop: one group -/

theorem loop_cont_eq {α β : Type} (body : α → RustM (ControlFlow α β)) (x y : α)
    (h : body x = ok (cont y)) : loop body x = loop body y := by
  rw [loop.eq_1, h]; erw [bind_ok]

theorem loop_done_eq {α β : Type} (body : α → RustM (ControlFlow α β)) (x : α) (z : β)
    (h : body x = ok (done z)) : loop body x = ok z := by
  rw [loop.eq_1, h]; erw [bind_ok]

theorem inner_cont (tracked : Slice Std.Usize) (it it' : core.ops.range.Range Std.Usize)
    (sib sib' : alloc.vec.Vec Std.Usize) (path path' : Std.Usize)
    (h : tree.open.select_siblings_loop0_loop1.body tracked it sib path =
      ok (cont (it', sib', path'))) :
    tree.open.select_siblings_loop0_loop1 it tracked sib path =
      tree.open.select_siblings_loop0_loop1 it' tracked sib' path' := by
  unfold tree.open.select_siblings_loop0_loop1
  rw [loop.eq_1]
  simp only [h]; erw [bind_ok]

theorem inner_done (tracked : Slice Std.Usize) (it : core.ops.range.Range Std.Usize)
    (sib sib' : alloc.vec.Vec Std.Usize) (path path' : Std.Usize)
    (h : tree.open.select_siblings_loop0_loop1.body tracked it sib path =
      ok (done (sib', path'))) :
    tree.open.select_siblings_loop0_loop1 it tracked sib path = ok (sib', path') := by
  unfold tree.open.select_siblings_loop0_loop1
  rw [loop.eq_1]
  simp only [h]; erw [bind_ok]

/-- `node == tracked[path]`: advance `path`. -/
theorem body_hit (tracked : Slice Std.Usize) (st en : Std.Usize) (sib : alloc.vec.Vec Std.Usize)
    (path : Std.Usize) (h : st.val < en.val) (hp : path.val < tracked.val.length)
    (hx : tracked.val[path.val].val = st.val) :
    ∃ s' p' : Std.Usize, s'.val = st.val + 1 ∧ p'.val = path.val + 1 ∧
      tree.open.select_siblings_loop0_loop1.body tracked { start := st, «end» := en } sib path =
        ok (cont ({ start := s', «end» := en }, sib, p')) := by
  obtain ⟨s', hs', hnext⟩ := level_spec.range_next_lt { start := st, «end» := en } h
  have hp' : path < Slice.len tracked := by simp only [Slice.len]; scalar_tac
  have hpm : path.val + 1 ≤ Std.Usize.max := by have := tracked.property; omega
  have hspec : tree.open.select_siblings_loop0_loop1.body tracked { start := st, «end» := en }
      sib path ⦃ r => ∃ p' : Std.Usize, p'.val = path.val + 1 ∧
        r = cont ({ start := s', «end» := en }, sib, p') ⦄ := by
    unfold tree.open.select_siblings_loop0_loop1.body
    simp only [hnext, bind_tc_ok, bind_ok, core.slice.Slice.len, rust_primitives.slice.slice_length,
      if_pos hp']
    step as ⟨ x, hb, hx1 ⟩
    have hxe : x = st := UScalar.eq_of_val_eq (by rw [hx1]; exact hx)
    simp only [hxe, ite_true]
    step as ⟨ p', hp'' ⟩
    exact ⟨p', hp'', rfl⟩
  obtain ⟨r, hr, p', hp'', rfl⟩ := level_spec.exists_of_spec hspec
  exact ⟨s', p', hs', hp'', hr⟩

/-- `node != tracked[path]` (or `path` at the end): push `node`. -/
theorem body_miss (tracked : Slice Std.Usize) (st en : Std.Usize) (sib : alloc.vec.Vec Std.Usize)
    (path : Std.Usize) (h : st.val < en.val)
    (hx : ∀ hp : path.val < tracked.val.length, tracked.val[path.val].val ≠ st.val)
    (hsib : sib.val.length < Std.Usize.max) :
    ∃ (s' : Std.Usize) (sib' : alloc.vec.Vec Std.Usize), s'.val = st.val + 1 ∧
      sib'.val = sib.val ++ [st] ∧
      tree.open.select_siblings_loop0_loop1.body tracked { start := st, «end» := en } sib path =
        ok (cont ({ start := s', «end» := en }, sib', path)) := by
  obtain ⟨s', hs', hnext⟩ := level_spec.range_next_lt { start := st, «end» := en } h
  have hspec : tree.open.select_siblings_loop0_loop1.body tracked { start := st, «end» := en }
      sib path ⦃ r => ∃ sib' : alloc.vec.Vec Std.Usize, sib'.val = sib.val ++ [st] ∧
        r = cont ({ start := s', «end» := en }, sib', path) ⦄ := by
    unfold tree.open.select_siblings_loop0_loop1.body
    simp only [hnext, bind_tc_ok, bind_ok, core.slice.Slice.len, rust_primitives.slice.slice_length]
    split
    · step as ⟨ x, hb, hx1 ⟩
      have hp : path.val < tracked.val.length := by scalar_tac
      have hxe : ¬ x = st := by
        intro he; apply hx hp; rw [← hx1, he]
      simp only [hxe, ite_false]
      step with commit_proof.vec_push_spec as ⟨ sib', hsib' ⟩
      exact ⟨sib', hsib', rfl⟩
    · step with commit_proof.vec_push_spec as ⟨ sib', hsib' ⟩
      exact ⟨sib', hsib', rfl⟩
  obtain ⟨r, hr, sib', hsib', rfl⟩ := level_spec.exists_of_spec hspec
  exact ⟨s', sib', hs', hsib', hr⟩

theorem body_end (tracked : Slice Std.Usize) (st en : Std.Usize) (sib : alloc.vec.Vec Std.Usize)
    (path : Std.Usize) (h : ¬ st.val < en.val) :
    tree.open.select_siblings_loop0_loop1.body tracked { start := st, «end» := en } sib path =
      ok (done (sib, path)) := by
  unfold tree.open.select_siblings_loop0_loop1.body
  simp only [level_spec.range_next_ge { start := st, «end» := en } h, bind_tc_ok, bind_ok]
  rfl

/-- The tracked indices from position `k` on, as naturals. -/
def rest (tracked : Slice Std.Usize) (k : Nat) : List Nat := (tracked.val.drop k).map (·.val)

theorem rest_cons (tracked : Slice Std.Usize) (k : Nat) (hk : k < tracked.val.length) :
    rest tracked k = tracked.val[k].val :: rest tracked (k + 1) := by
  unfold rest; rw [List.drop_eq_getElem_cons hk]; rfl

theorem rest_length (tracked : Slice Std.Usize) (k : Nat) :
    (rest tracked k).length = tracked.val.length - k := by
  simp [rest]

theorem rest_valid (tracked : Slice Std.Usize) (w t k : Nat)
    (h : validQuery (rest tracked t) w = true) (hk : t + k < tracked.val.length) :
    validQuery (rest tracked (t + k)) w = true := by
  have := validQuery_drop (rest tracked t) w k h (by rw [rest_length]; omega)
  have e : rest tracked (t + k) = (rest tracked t).drop k := by
    unfold rest; rw [← List.map_drop, List.drop_drop]
  rw [e]; exact this

/-- The inner loop `for node in start..start + 2` handles one group: it pushes
the group's missing sibling (if any) and moves `path` past the group. -/
theorem inner_eq (tracked : Slice Std.Usize) (w : Nat)
    (t : Std.Usize) (ht : t.val < tracked.val.length)
    (hv : validQuery (rest tracked t.val) w = true)
    (st en : Std.Usize) (hst : st.val = tracked.val[t.val].val / 2 * 2)
    (hen : en.val = st.val + 2) (sib : alloc.vec.Vec Std.Usize)
    (hsl : sib.val.length + (sibs (rest tracked t.val)).length ≤ Std.Usize.max) :
    ∃ (sib' : alloc.vec.Vec Std.Usize) (path : Std.Usize),
      tree.open.select_siblings_loop0_loop1 { start := st, «end» := en } tracked sib t =
        ok (sib', path) ∧
      ∃ extra, sib'.val.map (·.val) = sib.val.map (·.val) ++ extra ∧
        t.val < path.val ∧ path.val ≤ tracked.val.length ∧
        sibs (rest tracked t.val) = extra ++ sibs (rest tracked path.val) ∧
        parents (rest tracked t.val) =
          tracked.val[t.val].val / 2 :: parents (rest tracked path.val) ∧
        (path.val < tracked.val.length → validQuery (rest tracked path.val) w = true) := by
  have hrc := rest_cons tracked t.val ht
  obtain ⟨x, hxdef⟩ : ∃ x, tracked.val[t.val] = x := ⟨_, rfl⟩
  rw [hxdef] at hrc hst
  rw [hxdef]
  by_cases hx2 : x.val % 2 = 0
  · -- `x` is a left child: node `x` is tracked; node `x + 1` may be.
    have hsx : st.val = x.val := by omega
    obtain ⟨s1, p1, hs1, hp1, e1⟩ := body_hit tracked st en sib t (by omega) ht (by rw [hxdef]; omega)
    rw [inner_cont tracked _ _ _ _ _ _ e1]
    by_cases hpair : ∃ hp : p1.val < tracked.val.length, tracked.val[p1.val].val = s1.val
    · obtain ⟨hp, hpx⟩ := hpair
      obtain ⟨s2, p2, hs2, hp2, e2⟩ := body_hit tracked s1 en sib p1 (by omega) hp hpx
      rw [inner_cont tracked _ _ _ _ _ _ e2,
        inner_done tracked _ _ _ _ _ (body_end tracked s2 en sib p2 (by omega))]
      have hr1 := rest_cons tracked (t.val + 1) (by omega)
      have hp1' : p1.val = t.val + 1 := hp1
      have hpx' : tracked.val[t.val + 1].val = x.val + 1 := by
        have := hpx; simp only [hp1'] at this; omega
      have hp2' : p2.val = t.val + 2 := by omega
      rw [hpx'] at hr1
      have hr : rest tracked t.val = x.val :: (x.val + 1) :: rest tracked (t.val + 2) := by
        rw [hrc, hr1]
      refine ⟨sib, p2, rfl, [], by simp, by omega, by omega, ?_, ?_, ?_⟩
      · rw [hr, sibs_pair _ _ hx2, hp2']; simp
      · rw [hr, parents_pair _ _ hx2, hp2']
      · intro hlt; rw [hp2']; exact rest_valid tracked w t.val 2 hv (by omega)
    · have hlen : sib.val.length < Std.Usize.max := by
        have : 1 ≤ (sibs (rest tracked t.val)).length := by
          rw [hrc, sibs_single]; · simp
          intro j r hjr hpj
          apply hpair
          have hlt : t.val + 1 < tracked.val.length := by
            have := congrArg List.length hjr; simp [rest_length] at this; omega
          refine ⟨by omega, ?_⟩
          rw [rest_cons tracked _ hlt] at hjr
          simp only [List.cons.injEq] at hjr
          simp only [hp1]; rw [hjr.1, hpj.2, hs1]; omega
        omega
      obtain ⟨s2, sib2, hs2, hsib2, e2⟩ := body_miss tracked s1 en sib p1 (by omega)
        (fun hp hpx => hpair ⟨hp, hpx⟩) hlen
      rw [inner_cont tracked _ _ _ _ _ _ e2,
        inner_done tracked _ _ _ _ _ (body_end tracked s2 en sib2 p1 (by omega))]
      have hp1' : p1.val = t.val + 1 := hp1
      have hns : ∀ j r, rest tracked (t.val + 1) = j :: r → ¬ paired x.val j := by
        intro j r hjr hpj
        apply hpair
        have hlt : t.val + 1 < tracked.val.length := by
          have := congrArg List.length hjr; simp [rest_length] at this; omega
        refine ⟨by omega, ?_⟩
        rw [rest_cons tracked _ hlt] at hjr
        simp only [List.cons.injEq] at hjr
        simp only [hp1']; rw [hjr.1, hpj.2, hs1]; omega
      refine ⟨sib2, p1, rfl, [s1.val], by simp [hsib2], by omega, by omega, ?_, ?_, ?_⟩
      · rw [hrc, sibs_single _ _ hns, hp1']; simp [ov_spec.sib, hx2, hs1]; omega
      · rw [hrc, parents_single _ _ hns, hp1']
      · intro hlt; rw [hp1']; exact rest_valid tracked w t.val 1 hv (by omega)
  · -- `x` is a right child: node `x - 1` is missing, node `x` is tracked.
    have hsx : st.val + 1 = x.val := by omega
    have hlen : sib.val.length < Std.Usize.max := by
      have : 1 ≤ (sibs (rest tracked t.val)).length := by
        rw [hrc, sibs_single]; · simp
        intro j r _ hpj; exact hx2 hpj.1
      omega
    obtain ⟨s1, sib1, hs1, hsib1, e1⟩ := body_miss tracked st en sib t (by omega)
      (fun _ h => by rw [hxdef] at h; omega) hlen
    rw [inner_cont tracked _ _ _ _ _ _ e1]
    obtain ⟨s2, p2, hs2, hp2, e2⟩ := body_hit tracked s1 en sib1 t (by omega) ht (by rw [hxdef]; omega)
    rw [inner_cont tracked _ _ _ _ _ _ e2,
      inner_done tracked _ _ _ _ _ (body_end tracked s2 en sib1 p2 (by omega))]
    have hns : ∀ j r, rest tracked (t.val + 1) = j :: r → ¬ paired x.val j :=
      fun _ _ _ hpj => hx2 hpj.1
    refine ⟨sib1, p2, rfl, [st.val], by simp [hsib1], by omega, by omega, ?_, ?_, ?_⟩
    · rw [hrc, sibs_single _ _ hns, hp2]; simp [ov_spec.sib, hx2]; omega
    · rw [hrc, parents_single _ _ hns, hp2]
    · intro hlt; rw [hp2]; exact rest_valid tracked w t.val 1 hv (by omega)

/-! ## 4. The outer loop -/

theorem rest_end (tracked : Slice Std.Usize) (k : Nat) (hk : tracked.val.length ≤ k) :
    rest tracked k = [] := by
  simp [rest, List.drop_eq_nil_of_le hk]

/-- The `while t < tracked.len()` loop at arity 2, `carry = false`, even width:
the pushed siblings and indices are `sibs` and `parents` of the query. -/
theorem outer_spec (tracked : Slice Std.Usize) (width remainder vertices : Std.Usize)
    (hw : width.val % 2 = 0) (hv : validQuery (rest tracked 0) width.val = true)
    (siblings indices : alloc.vec.Vec Std.Usize)
    (hs0 : siblings.val = []) (hi0 : indices.val = []) :
    tree.open.select_siblings_loop0 vertices tracked 2#usize false width remainder
        siblings indices 0#usize ⦃ r =>
      r.1 = false ∧ r.2.1.val.map (·.val) = sibs (rest tracked 0) ∧
        r.2.2.val.map (·.val) = parents (rest tracked 0) ⦄ := by
  have hS : (sibs (rest tracked 0)).length ≤ Std.Usize.max := by
    have := sibs_length_le (rest tracked 0); rw [rest_length] at this
    have := tracked.property; omega
  have hP : (parents (rest tracked 0)).length ≤ Std.Usize.max := by
    have := parents_length_le (rest tracked 0); rw [rest_length] at this
    have := tracked.property; omega
  unfold tree.open.select_siblings_loop0
  apply loop.spec_decr_nat
    (fun p : Bool × alloc.vec.Vec Std.Usize × alloc.vec.Vec Std.Usize × Std.Usize =>
      tracked.val.length - p.2.2.2.val)
    (fun p => p.1 = false ∧ p.2.2.2.val ≤ tracked.val.length ∧
      (p.2.2.2.val < tracked.val.length → validQuery (rest tracked p.2.2.2.val) width.val = true) ∧
      p.2.1.val.map (·.val) ++ sibs (rest tracked p.2.2.2.val) = sibs (rest tracked 0) ∧
      p.2.2.1.val.map (·.val) ++ parents (rest tracked p.2.2.2.val) = parents (rest tracked 0))
  · rintro ⟨c, sib, ind, t⟩ ⟨hc, ht, hvt, hsib, hind⟩
    simp only at hc ht hvt hsib hind
    cases c with
    | true => simp at hc
    | false =>
    simp only
    unfold tree.open.select_siblings_loop0.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    split
    · rename_i hlt
      have hlt' : t.val < tracked.val.length := by scalar_tac
      have hvt' := hvt hlt'
      have hx := validQuery_mem_lt _ _ hvt' tracked.val[t.val].val
        (by rw [rest_cons tracked _ hlt']; simp)
      step as ⟨ x, hb, hx1 ⟩
      simp only [Bool.false_eq_true, ite_false]
      step as ⟨ i1, hi1 ⟩
      step as ⟨ st, hst ⟩
      step as ⟨ i2, hi2 ⟩
      step with level_spec.min_usize_spec as ⟨ i3, hi3 ⟩
      have hxw : x.val < width.val := by rw [hx1]; exact hx
      have hi3' : i3.val = 2 := by
        rw [hi3, hi2, hst, hi1]; simp; omega
      step as ⟨ en, hen ⟩
      have hS' : sib.val.length + (sibs (rest tracked t.val)).length ≤ Std.Usize.max := by
        have := congrArg List.length hsib; simp only [List.length_append, List.length_map] at this
        omega
      obtain ⟨sib', path, hinner, extra, hsib', htp, hpl, hse, hpe, hvp⟩ :=
        inner_eq tracked width.val t hlt' hvt' st en
          (by rw [hst, hi1, hx1]) (by omega) sib hS'
      rw [hinner]
      simp only [bind_tc_ok, bind_ok]
      step as ⟨ i4, hi4 ⟩
      have hI : ind.val.length < Std.Usize.max := by
        have := congrArg List.length hind
        simp only [List.length_append, List.length_map, hpe, List.length_cons] at this
        omega
      step with commit_proof.vec_push_spec as ⟨ ind', hind' ⟩
      refine ⟨hpl, hvp, ?_, ?_, by omega⟩
      · rw [hsib', List.append_assoc, ← hse, hsib]
      · rw [← hind, hpe, hind', hx1] at *; simp [hi4, hx1]
    · rename_i hge
      have hge' : tracked.val.length ≤ t.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [rest_end tracked _ hge'] at hsib hind
      simp only [sibs, parents, List.append_nil] at hsib hind
      exact ⟨trivial, hsib, hind⟩
  · exact ⟨rfl, by simp, fun _ => hv, by simp [hs0], by simp [hi0]⟩

/-! ## 5. The copy loop and `select_siblings` -/

/-- `selected.push(arrivals[siblings[s]].clone())` for every `s`, where the
arrivals are `input` followed by `tail` and `split = input.len()`. -/
theorem selected_spec {T : Type} [Inhabited T] (cl : core.clone.Clone T)
    (hcl : ∀ x, cl.clone x = ok x) (input tail : Slice T) (split : Std.Usize)
    (hsplit : split.val = input.val.length) (siblings : alloc.vec.Vec Std.Usize)
    (hlt : ∀ i ∈ siblings.val, i.val < input.val.length + tail.val.length)
    (selected : alloc.vec.Vec T) (h0 : selected.val = []) :
    tree.open.select_siblings_loop1 cl input tail split siblings selected 0#usize ⦃ r =>
      r.val = siblings.val.map (fun i => (input.val ++ tail.val).getD i.val default) ⦄ := by
  unfold tree.open.select_siblings_loop1
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec T × Std.Usize => siblings.val.length - p.2.val)
    (fun p => p.2.val ≤ siblings.val.length ∧
      p.1.val = (siblings.val.take p.2.val).map
        (fun i => (input.val ++ tail.val).getD i.val default))
  · rintro ⟨sel, k⟩ ⟨hk, hsel⟩
    simp only at hk hsel
    unfold tree.open.select_siblings_loop1.body
    simp only [alloc.vec.Vec.len, rust_primitives.sequence.seq_len, bind_tc_ok, bind_ok]
    split
    · rename_i hlt'
      have hk' : k.val < siblings.val.length := by scalar_tac
      rw [commit_proof.vec_index_usize_eq _ _ hk']
      simp only [bind_tc_ok, bind_ok]
      have hi := hlt _ (List.getElem_mem hk')
      have hsl : sel.val.length < Std.Usize.max := by
        have := congrArg List.length hsel; simp at this
        have := siblings.property; omega
      by_cases hc : siblings.val[k.val] < split
      · have hc' : (siblings.val[k.val]).val < input.val.length := by
          rw [← hsplit]; exact hc
        simp only [hc, ite_true]
        step as ⟨ x, hb, hx ⟩
        simp only [hcl, bind_tc_ok, bind_ok]
        step with commit_proof.vec_push_spec as ⟨ sel', hsel' ⟩
        step as ⟨ k', hk'' ⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hsel', hsel, hk'', List.take_succ_eq_append_getElem hk', List.map_append, hx]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hc',
          List.getElem?_eq_getElem hc']
      · have hc' : input.val.length ≤ (siblings.val[k.val]).val := by
          have : ¬ (siblings.val[k.val]).val < split.val := hc
          omega
        simp only [hc, ite_false]
        step as ⟨ i2, hi2 ⟩
        have hi2' : i2.val < tail.val.length := by omega
        step as ⟨ x, hb, hx ⟩
        simp only [hcl, bind_tc_ok, bind_ok]
        step with commit_proof.vec_push_spec as ⟨ sel', hsel' ⟩
        step as ⟨ k', hk'' ⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hsel', hsel, hk'', List.take_succ_eq_append_getElem hk', List.map_append, hx]
        have hsub : (siblings.val[k.val]).val - input.val.length = i2.val := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hc', hsub,
          List.getElem?_eq_getElem hi2']
    · rename_i hge
      have hk' : siblings.val.length ≤ k.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hsel, List.take_of_length_le hk']
  · exact ⟨by simp, by simp [h0]⟩

theorem rest_zero (tracked : Slice Std.Usize) : rest tracked 0 = tracked.val.map (·.val) := by
  simp [rest]

/-- `select_siblings` at arity 2 without carry, generic in `T`, on the arrivals
`input ++ tail`: the selected siblings are the arrivals read at `sibs q`,
nothing is carried, and the next tracked indices are `parents q`. Both
`assert!`s hold. -/
theorem select_siblings_spec {T : Type} [Inhabited T] (cl : core.clone.Clone T)
    (hcl : ∀ x, cl.clone x = ok x) (input tail : Slice T) (vertices : Std.Usize)
    (tracked : Slice Std.Usize)
    (hw : input.val.length + tail.val.length ≤ Std.Usize.max)
    (hv : validQuery (tracked.val.map (·.val)) (input.val.length + tail.val.length) = true)
    (he : (input.val.length + tail.val.length) % 2 = 0)
    (hd : vertices.val = (input.val.length + tail.val.length) / 2) :
    tree.open.select_siblings cl input tail vertices tracked 2#usize false ⦃ r =>
      r.1.val = (sibs (tracked.val.map (·.val))).map
        (fun i => (input.val ++ tail.val).getD i default) ∧
      r.2.1 = .None ∧ r.2.2.val.map (·.val) = parents (tracked.val.map (·.val)) ⦄ := by
  unfold tree.open.select_siblings
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  have hli : (Slice.len input).val = input.val.length := by simp [Slice.len]
  have hlt : (Slice.len tail).val = tail.val.length := by simp [Slice.len]
  step as ⟨ width, hwidth ⟩
  have hwv : width.val = input.val.length + tail.val.length := by rw [hwidth, hli, hlt]
  step with is_valid_query_spec tracked width (by rw [hwv]; exact hv) as ⟨ b, hb ⟩
  simp only [hb, massert, ite_true, bind_tc_ok, bind_ok, decide_true]
  step as ⟨ rem, hrem ⟩
  have hrem0 : rem.val = 0 := by rw [hrem, hwv]; simpa using he
  step as ⟨ i, hi ⟩
  have hrem' : ¬ rem > 0#usize := by scalar_tac
  simp only [hrem', ite_false, bind_tc_ok, bind_ok]
  step with commitloop.from_bool_spec as ⟨ i1, hi1 ⟩
  step as ⟨ vert, hvert ⟩
  have hdv : vertices = vert := by
    apply UScalar.eq_of_val_eq; simp at hi1; rw [hvert, hi, hi1, hd, hwv]; simp
  simp only [hdv, massert, ite_true, bind_tc_ok, bind_ok, decide_true]
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.with_capacity, rust_primitives.sequence.seq_empty,
    bind_tc_ok, bind_ok]
  repeat erw [bind_ok]
  obtain ⟨⟨c1, sib1, ind1⟩, hy_eq, hc1, hsib1, hind1⟩ := level_spec.exists_of_spec
    (outer_spec tracked width rem vert
      (by rw [hwv]; exact he) (by rw [rest_zero, hwv]; exact hv)
      (Slice.new Std.Usize : alloc.vec.Vec Std.Usize) (Slice.new Std.Usize : alloc.vec.Vec Std.Usize)
      (by simp [Slice.new_val]) (by simp [Slice.new_val]))
  simp only at hc1 hsib1 hind1
  erw [hy_eq, bind_ok, uncurry_apply_pair]
  simp only [alloc.vec.Vec.len, rust_primitives.sequence.seq_len, bind_tc_ok, bind_ok]
  have hlt' : ∀ i ∈ sib1.val, i.val < input.val.length + tail.val.length := by
    intro i hi
    exact sibs_lt _ _ hv he i.val (by
      rw [← rest_zero, ← hsib1]; exact List.mem_map.mpr ⟨i, hi, rfl⟩)
  obtain ⟨sel, hy_eq2, hsel⟩ := level_spec.exists_of_spec
    (selected_spec cl hcl input tail (Slice.len input) hli sib1 hlt'
      (Slice.new T : alloc.vec.Vec T) (by simp [Slice.new_val]))
  simp only [uncurry_apply_pair]
  erw [bind_ok, hy_eq2, bind_ok]
  subst hc1
  try simp only [Bool.false_eq_true, ite_false]
  refine (Aeneas.Std.WP.spec_ok _).mpr ⟨?_, rfl, ?_⟩
  rotate_left
  · simp only; rw [hind1, rest_zero]
  simp only
  rw [hsel, ← rest_zero, ← hsib1, List.map_map]
  rfl

open commit_spec (Digest)

/-- The clone instance the extraction passes for `[u8; 32]`. -/
abbrev digestClone : core.clone.Clone Digest :=
  core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone

/-- `select_siblings` at `T = [u8; 32]`, arity 2, no carry, with no promoted
tail: it returns `ok` of the siblings read at `sibs q`, `None`, and
`parents q`. -/
theorem select_siblings_digest_spec (input : Slice Digest) (vertices : Std.Usize)
    (tracked : Slice Std.Usize)
    (hv : validQuery (tracked.val.map (·.val)) input.val.length = true)
    (he : input.val.length % 2 = 0) (hd : vertices.val = input.val.length / 2) :
    ∃ (s : alloc.vec.Vec Digest) (ix : alloc.vec.Vec Std.Usize),
      tree.open.select_siblings digestClone input (Slice.new Digest) vertices tracked
          2#usize false = ok (s, .None, ix) ∧
        s.val = (sibs (tracked.val.map (·.val))).map (fun i => input.val.getD i default) ∧
        ix.val.map (·.val) = parents (tracked.val.map (·.val)) := by
  have hn : (Slice.new Digest).val = [] := by simp [Slice.new_val]
  obtain ⟨⟨s, c, ix⟩, hr, hs, hc, hix⟩ := level_spec.exists_of_spec
    (select_siblings_spec digestClone (fun x => arr_clone_ok x) input (Slice.new Digest) vertices
      tracked (by rw [hn]; simpa using input.property) (by rw [hn]; simpa using hv)
      (by rw [hn]; simpa using he) (by rw [hn]; simpa using hd))
  simp only [hn, List.append_nil] at hs hc hix
  subst hc
  exact ⟨s, ix, hr, hs, hix⟩

open hashers.sha256_byte_layout.collection in
/-- The SHA-256 collection's `LayerBackend::select_siblings` on digest layers,
arity 2, no carry and no promoted tail: the siblings of `q` read from `xs`,
nothing carried, and the parents of `q`. -/
theorem layer_select_siblings_spec (c : Collection) (xs ds : alloc.vec.Vec Digest)
    (tracked : Slice Std.Usize)
    (hv : validQuery (tracked.val.map (·.val)) xs.val.length = true)
    (he : xs.val.length % 2 = 0) (hd : ds.val.length = xs.val.length / 2) :
    ∃ (s : alloc.vec.Vec Digest) (ix : alloc.vec.Vec Std.Usize),
      Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.select_siblings
          c (.Digests xs) .None (.Digests ds) tracked 2#usize false = ok (.Digests s, .None, ix) ∧
        s.val = (sibs (tracked.val.map (·.val))).map (fun i => xs.val.getD i default) ∧
        ix.val.map (·.val) = parents (tracked.val.map (·.val)) := by
  have hdl : (Slice.len (ds : Slice Digest)).val = xs.val.length / 2 := by simp [Slice.len, hd]
  obtain ⟨e, he_eq, he_val⟩ := level_spec.exists_of_spec
    (level_spec.slice_index_range_spec (xs : Slice Digest) 0#usize 0#usize (by simp) (by simp))
  have he_nil : e = Slice.new Digest := by
    apply Slice.ext; rw [he_val]; simp [Slice.new_val]
  subst he_nil
  obtain ⟨s, ix, hr, hs, hix⟩ := select_siblings_digest_spec xs (Slice.len (ds : Slice Digest))
    tracked hv he hdl
  refine ⟨s, ix, ?_, hs, hix⟩
  simp only [Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.select_siblings,
    Collection.select_siblings_dispatch, open_input, Layer.as_layer_ref,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, bind_tc_ok, bind_ok,
    LayerRef.Insts.CoreConvertFromSharedASliceArrayU832,
    LayerRef.Insts.CoreConvertFromSharedASliceArrayU832.from,
    Layer.len, LayerRef.Insts.CoreConvertFromSharedALayer.from, LayerRef.len,
    core.slice.Slice.len, rust_primitives.slice.slice_length]
  repeat erw [bind_ok]
  erw [he_eq, bind_ok]
  repeat erw [bind_ok]
  rw [show core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone = digestClone
    from rfl, hr]
  simp only [bind_tc_ok, bind_ok, core.convert.Into.Blanket.into, Layer.Insts.CoreConvertFromVecArrayU832.from]
  simp only [uncurry_apply_pair]
  erw [bind_ok]

/-! ## The hypotheses are satisfiable

In `open_direct` for family F, level `j` calls `select_siblings` with the
arrivals of width `2^(d-j)` (even), the trapdoor layer below it of width
`2^(d-j-1)` (`commit` produces it, `commit_proof.commit_spec`), and a tracked
query that `open` has validated (`is_valid_query` of the message query, and
then `parents` of a valid query, which is again valid; not proved in this
file). A small instance: -/

example : validQuery [1, 2, 3] 4 = true := by decide
example : sibs [1, 2, 3] = [0] ∧ parents [1, 2, 3] = [0, 1] := by decide

end ark_mc.ov_siblings
