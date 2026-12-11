import Sha256Direct.Extraction
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # Shape computations of the extracted tree

Pure specifications (on `Nat`, `List`, `Bool`, in `ark_mc.shape`) of
`placement_flags`, `level_step`, `layer_shape` and `arrivals_at`
(`src/core/placement.rs`, `src/tree/tree.rs`), and proofs that each extracted
function returns `ok` of its specification under the Rust preconditions. -/

namespace ark_mc.shape

/-- `level_step`: (hashed vertices, arrival width of the level above). -/
def levelStep (width arity : Nat) (carry : Bool) : Nat × Nat :=
  if carry then (width / arity, width / arity + width % arity)
  else
    let v := width / arity + (if width % arity > 0 then 1 else 0)
    (v, v)

/-- Promoting the remainder never widens: `w / a + w % a ≤ w` for `a ≥ 1`. -/
theorem div_add_mod_le (w a : Nat) (ha : 0 < a) : w / a + w % a ≤ w := by
  have h1 := Nat.div_add_mod w a
  have h2 : w / a ≤ a * (w / a) := Nat.le_mul_of_pos_left _ ha
  omega

/-- Closing a nonzero remainder never widens: `w / a + 1 ≤ w` when `w % a > 0`. -/
theorem div_add_one_le (w a : Nat) (ha : 0 < a) (hr : 0 < w % a) : w / a + 1 ≤ w := by
  have := div_add_mod_le w a ha
  omega

end ark_mc.shape

namespace ark_mc
open shape

/-- `level_step` never panics when `arity > 0` (division by zero is the only
failure: the sums are at most `width`, so they cannot overflow). -/
theorem level_step_spec (width arity : Std.Usize) (carry : Bool) (ha : 0 < arity.val) :
    core_1.placement.level_step width arity carry ⦃ r =>
      (r.1.val, r.2.val) = levelStep width.val arity.val carry ⦄ := by
  unfold core_1.placement.level_step
  step as ⟨ full, hfull ⟩
  step as ⟨ rem, hrem ⟩
  split
  · have := div_add_mod_le width.val arity.val ha
    step as ⟨ s, hs ⟩
    simp [levelStep, *]
  · rename_i hc
    simp only [core.Usize.Insts.CoreConvertFromBool.from]
    split
    · rename_i hr
      have := div_add_one_le width.val arity.val ha (by simp at hr; scalar_tac)
      step as ⟨ s, hs ⟩
      simp_all [levelStep]
    · rename_i hr
      step as ⟨ s, hs ⟩
      simp_all [levelStep]

/-! ## placement_flags -/

theorem vec_with_capacity_eq (T : Type) (c : Std.Usize) :
    alloc.vec.Vec.with_capacity T c = @ok (alloc.vec.Vec T) (Slice.new T) := by
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, rust_primitives.sequence.seq_empty]
  exact bind_ok _ _

theorem vec_push_eq {T : Type} (v : alloc.vec.Vec T) (x : T)
    (h : (v.val ++ [x]).length ≤ Usize.max) :
    alloc.vec.Vec.push v x = @ok (alloc.vec.Vec T) (Slice.from (v.val ++ [x]) h) := by
  unfold alloc.vec.Vec.push rust_primitives.sequence.seq_push
  simp only [dite_eq_left_of_eq_true (eq_true h)]
  exact bind_ok _ _

theorem placement_flags_loop_spec {P : Type} (inst : core_1.placement.PlacementOracle P)
    (oracle : P) (depth : Std.Usize) (f : Nat → Bool)
    (hf : ∀ l : Std.Usize, l.val < depth.val → inst.place oracle l = ok (f l.val))
    (flags : alloc.vec.Vec Bool) (level : Std.Usize) (hl : level.val ≤ depth.val)
    (hlen : flags.val.length + (depth.val - level.val) ≤ Usize.max) :
    core_1.placement.placement_flags_loop inst oracle depth flags level ⦃ r =>
      r.val = flags.val ++ (List.range' level.val (depth.val - level.val)).map f ⦄ := by
  unfold core_1.placement.placement_flags_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec Bool × Std.Usize => depth.val - p.2.val)
    (fun p => p.2.val ≤ depth.val ∧
      p.1.val.length + (depth.val - p.2.val) ≤ Usize.max ∧
      p.1.val ++ (List.range' p.2.val (depth.val - p.2.val)).map f =
        flags.val ++ (List.range' level.val (depth.val - level.val)).map f)
  · rintro ⟨fl, lv⟩ ⟨hlv, hfl, hinv⟩
    dsimp only
    unfold core_1.placement.placement_flags_loop.body
    simp only at hlv hfl hinv
    split
    · rename_i hlt
      have hpush : (fl.val ++ [f lv.val]).length ≤ Usize.max := by
        simp; scalar_tac
      rw [hf lv (by scalar_tac), bind_ok, vec_push_eq fl _ hpush]; erw [bind_ok]
      step as ⟨ lv2, hlv2 ⟩
      refine ⟨by scalar_tac, by simp; scalar_tac, ?_, by scalar_tac⟩
      rw [← hinv]
      have hd : depth.val - lv.val = (depth.val - lv2.val) + 1 := by scalar_tac
      rw [hd, List.range'_succ, hlv2]
      simp
    · rename_i hge
      simp only [WP.spec_ok]
      have : depth.val - lv.val = 0 := by scalar_tac
      rw [← hinv, this]; simp
  · exact ⟨hl, hlen, rfl⟩

/-- `placement_flags oracle depth` lists `place oracle l` for `l = 0, …, depth - 1`.

The hypothesis `hf` says the instance's `place` is a pure total function `f` on
the levels used. It is satisfiable: `MinHashes` (and `NeverCarry`) return
`ok false` at every level, so `f = fun _ => false` works
(`placement_flags_hyp_minHashes`); for the `&[bool]` instance `f l = s[l]`
works whenever `depth ≤ s.len` (`placement_flags_hyp_slice`). -/
theorem placement_flags_spec {P : Type} (inst : core_1.placement.PlacementOracle P)
    (oracle : P) (depth : Std.Usize) (f : Nat → Bool)
    (hf : ∀ l : Std.Usize, l.val < depth.val → inst.place oracle l = ok (f l.val)) :
    core_1.placement.placement_flags inst oracle depth ⦃ r =>
      r.val = (List.range depth.val).map f ⦄ := by
  unfold core_1.placement.placement_flags
  rw [vec_with_capacity_eq]; erw [bind_ok]
  apply WP.spec_mono (placement_flags_loop_spec inst oracle depth f hf _ 0#usize
    (by simp) (by simp only [Slice.new_val]; simp; scalar_tac))
  intro r hr
  rw [hr]
  simp [Slice.new_val, List.range_eq_range']

theorem placement_flags_hyp_minHashes (m : core_1.placement.MinHashes) (depth : Std.Usize) :
    ∀ l : Std.Usize, l.val < depth.val →
      core_1.placement.MinHashes.Insts.Ark_mcCore_1PlacementPlacementOracle.place m l =
        ok ((fun _ => false) l.val) := by
  intro l _; rfl

theorem placement_flags_hyp_slice (s : Slice Bool) (depth : Std.Usize)
    (hd : depth.val ≤ s.length) :
    ∀ l : Std.Usize, l.val < depth.val →
      Shared0SliceBool.Insts.Ark_mcCore_1PlacementPlacementOracle.place s l =
        ok ((fun i => s.val.getD i false) l.val) := by
  intro l hl
  unfold Shared0SliceBool.Insts.Ark_mcCore_1PlacementPlacementOracle.place
  have hl' : l.val < s.val.length := by simp at hd; omega
  simp [Slice.index_usize, hl']

/-! ## arrivals_at -/

/-- `arrivals_at`: the carried layer if any, else the last completed layer, else
the message. (`core.option.Option` is a reducible alias of `Option`.) -/
def shape.arrivalsAt {L : Type} (carried : Option L) (completed : List L) (message : L) : L :=
  match carried with
  | some layer => layer
  | none => completed.getLastD message

theorem arrivals_at_spec {L : Type} (carried : core.option.Option L) (completed : Slice L)
    (message : L) :
    tree.tree.arrivals_at carried completed message ⦃ r =>
      r = arrivalsAt carried completed.val message ⦄ := by
  rcases carried with _ | layer
  · simp only [tree.tree.arrivals_at, arrivalsAt, core.slice.Slice.last,
      core.slice.Slice.is_empty, core.slice.Slice.len, rust_primitives.slice.slice_length,
      bind_ok]
    split
    · rename_i h
      simp only [decide_eq_true_eq] at h
      have h1 : completed.val.length = 0 := by scalar_tac
      simp [List.length_eq_zero_iff.mp h1]
    · rename_i h
      simp only [decide_eq_true_eq] at h
      have h1 : completed.val.length ≠ 0 := by scalar_tac
      step as ⟨ i, hi ⟩
      simp only [rust_primitives.slice.slice_index]
      step as ⟨ hlt, t, ht ⟩
      rw [ht, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
      have : i.val = completed.val.length - 1 := by scalar_tac
      simp only [this]
      rw [List.getElem?_eq_getElem (by omega)]
      rfl
  · simp [tree.tree.arrivals_at, arrivalsAt]

/-! ## layer_shape -/

theorem slice_index_mut_core_eq {T : Type} (s : Slice T) (i : Std.Usize)
    (h : i.val < s.val.length) :
    core.Slice.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i =
      (ok (s.val[i.val], fun x => Slice.set s i x)) := by
  have h' : (s.val)[i.val]? = some s.val[i.val] := List.getElem?_eq_getElem h
  simp only [core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_unchecked_mut,
    rust_primitives.slice.slice_index_mut, Slice.index_mut_usize, Slice.index_usize,
    Slice.getElem?_Usize_eq, h']
  exact bind_ok _ _

theorem vec_index_mut_usize_eq {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) v i =
      (ok (v.val[i.val], fun x => Slice.set v i x) : RustM (T × (T → alloc.vec.Vec T))) := by
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
    rust_primitives.sequence.seq_to_slice_mut
  erw [bind_ok]
  change (do
    let p ← core.Slice.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) (v : Slice T) i
    (ok (p.1, fun t1 => p.2 t1) : RustM (T × (T → alloc.vec.Vec T)))) = _
  rw [slice_index_mut_core_eq _ _ h]
  exact bind_ok _ _

theorem from_elem_builtin_eq {T : Type} (x : T) (n : Std.Usize) :
    alloc.vec.from_elem (BuiltinClone T) x n = ok (Slice.from (List.replicate n.val x) (by simp; scalar_tac)) := by
  have hm : ∀ m, (List.replicate m x).mapM (BuiltinClone T).clone = ok (List.replicate m x) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [BuiltinClone] at ih ⊢
      simp only [List.replicate_succ, List.mapM_cons, ih, bind_tc_ok]
      rfl
  unfold alloc.vec.from_elem rust_primitives.sequence.seq_create
  by_cases h0 : n.val = 0
  · simp only [h0, ite_true]
    erw [bind_ok]
    congr 1
  · simp only [h0, ite_false, hm, RustM.match.ok]
    have : List.replicate (n.val - 1) x ++ [x] = List.replicate n.val x := by
      rw [← List.replicate_succ']; congr 1; omega
    have hl : (List.replicate (n.val - 1) x ++ [x]).length ≤ Usize.max := by simp; scalar_tac
    rw [dite_eq_left_of_eq_true (eq_true hl)]
    erw [bind_ok]
    congr 1; apply Slice.ext; simp only [Slice.from_val, this]

namespace shape

/-- One level of `layer_shape` at arrival width `w`, arity `a`, carry flag `f`:
the vertex count. -/
def shapeVertices (w a : Nat) (f : Bool) : Nat :=
  w / a + (if w % a > 0 ∧ f = false then 1 else 0)

/-- The arrival width of the level above. -/
def shapeNext (w a : Nat) (f : Bool) : Nat :=
  shapeVertices w a f + (if f then w % a else 0)

/-- `layer_shape` on bottom-first lists: `(width, vertices)` per level, bottom first. -/
def shapeUp : List Nat → List Bool → Nat → List (Nat × Nat)
  | a :: rest, f :: fs, w => (w, shapeVertices w a f) :: shapeUp rest fs (shapeNext w a f)
  | _, _, _ => []

/-- `layer_shape arities flags n`: `(width, vertices)` per level, level 0 (top) first. -/
def layerShape (arities : List Nat) (flags : List Bool) (n : Nat) : List (Nat × Nat) :=
  (shapeUp arities.reverse flags.reverse n).reverse

theorem shapeNext_le (w a : Nat) (f : Bool) (ha : 0 < a) : shapeNext w a f ≤ w := by
  have h1 := Nat.div_add_mod w a
  have h2 : w / a ≤ a * (w / a) := Nat.le_mul_of_pos_left _ ha
  unfold shapeNext shapeVertices
  cases f <;> split <;> simp_all <;> omega

end shape

def pairVal (p : Std.Usize × Std.Usize) : Nat × Nat := (p.1.val, p.2.val)

/-- The arities `0, …, k-1` bottom first, as naturals. -/
def revTake (l : List Std.Usize) (k : Nat) : List Nat := ((l.take k).map (·.val)).reverse

theorem revTake_succ (l : List Std.Usize) (k : Nat) (h : k < l.length) :
    revTake l (k + 1) = l[k].val :: revTake l k := by
  unfold revTake
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList_some, List.map_append, List.reverse_append, List.map_cons,
    List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]

theorem revTake_succ_bool (l : List Bool) (k : Nat) (h : k < l.length) :
    (l.take (k + 1)).reverse = l[k] :: (l.take k).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp

theorem list_drop_set_self {α} (l : List α) (k : Nat) (x : α) (h : k < l.length) :
    (l.set k x).drop k = x :: l.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp [List.drop_set]

/-- One iteration of the `layer_shape` loop preserves the loop invariant. -/
theorem layer_shape_inv_step (ar : List Std.Usize) (fl : List Bool) (s : List (Std.Usize × Std.Usize))
    (k : Nat) (hka : k < ar.length) (hkf : k < fl.length) (hks : k < s.length)
    (w : Nat) (v w' : Std.Usize) (wu : Std.Usize) (hwu : wu.val = w)
    (hv : v.val = shapeVertices w ar[k].val fl[k]) (hw' : w'.val = shapeNext w ar[k].val fl[k]) :
    (shapeUp (revTake ar k) (fl.take k).reverse w'.val).reverse ++
        ((s.set k (wu, v)).drop k).map pairVal =
      (shapeUp (revTake ar (k + 1)) (fl.take (k + 1)).reverse w).reverse ++
        (s.drop (k + 1)).map pairVal := by
  rw [revTake_succ ar k hka, revTake_succ_bool fl k hkf, list_drop_set_self s k _ hks]
  simp [shapeUp, pairVal, hwu, hv, hw']

set_option linter.unusedSimpArgs false in
theorem layer_shape_loop_spec (arities : Slice Std.Usize) (flags : Slice Bool)
    (shape : alloc.vec.Vec (Std.Usize × Std.Usize)) (width j : Std.Usize)
    (hja : j.val ≤ arities.val.length) (hjf : j.val ≤ flags.val.length)
    (hjs : j.val ≤ shape.val.length) (ha : ∀ a ∈ arities.val, 0 < a.val) :
    tree.tree.layer_shape_loop arities flags shape width j ⦃ r =>
      r.val.map pairVal =
        (shapeUp (revTake arities.val j.val) (flags.val.take j.val).reverse width.val).reverse ++
          (shape.val.drop j.val).map pairVal ⦄ := by
  unfold tree.tree.layer_shape_loop
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec (Std.Usize × Std.Usize) × Std.Usize × Std.Usize => p.2.2.val)
    (fun p => p.2.2.val ≤ j.val ∧ p.1.val.length = shape.val.length ∧
      (shapeUp (revTake arities.val p.2.2.val) (flags.val.take p.2.2.val).reverse p.2.1.val).reverse ++
          (p.1.val.drop p.2.2.val).map pairVal =
        (shapeUp (revTake arities.val j.val) (flags.val.take j.val).reverse width.val).reverse ++
          (shape.val.drop j.val).map pairVal)
  · rintro ⟨s, w, k⟩ ⟨hk, hs, hinv⟩
    dsimp only
    unfold tree.tree.layer_shape_loop.body
    simp only at hk hs hinv
    split
    · rename_i hpos
      step as ⟨ k1, hk1 ⟩
      step as ⟨ a, hka, ha1 ⟩
      have hapos : 0 < a.val := ha a (by rw [ha1]; exact List.getElem_mem _)
      step as ⟨ rem, hrem ⟩
      step as ⟨ q, hq ⟩
      have hkf : k1.val < flags.val.length := by scalar_tac
      have hks : k1.val < s.val.length := by scalar_tac
      have hfl : flags.index_usize k1 = ok flags.val[k1.val] := by
        simp [Slice.index_usize, hkf]
      have hnext := shapeNext_le w.val a.val flags.val[k1.val] hapos
      have hkk : k.val = k1.val + 1 := by scalar_tac
      rw [vec_index_mut_usize_eq s k1 hks]
      generalize hP : ((s.val[k1.val], fun x => Slice.set s k1 x) :
        (Std.Usize × Std.Usize) × (Std.Usize × Std.Usize → alloc.vec.Vec (Std.Usize × Std.Usize))) = P
      rcases P with ⟨t, back⟩
      have hback := (Prod.mk.inj hP).2
      clear hP
      simp only [hfl, bind_ok, bind_tc_ok, core.Usize.Insts.CoreConvertFromBool.from]
      have h1 : q.val + rem.val ≤ w.val := by
        have := Nat.div_add_mod w.val a.val
        have : w.val / a.val ≤ a.val * (w.val / a.val) := Nat.le_mul_of_pos_left _ hapos
        omega
      have hstep := layer_shape_inv_step arities.val flags.val s.val k1.val hka hkf hks w.val
      simp only [← ha1] at hstep
      rw [hkk] at hinv
      generalize flags.val[k1.val] = f at hstep hnext ⊢
      by_cases hr : rem > 0#usize
      · have hr' : 0 < rem.val := hr
        have h2 : q.val + 1 ≤ w.val := by omega
        cases f
        all_goals
          simp only [hr, ↓reduceIte, bind_ok, bind_tc_ok, decide_not, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, decide_true, decide_false]
          step as ⟨ v, hv ⟩
          step as ⟨ w1, hw1 ⟩
          subst hback
          beta_reduce
          erw [Slice.set_val_eq]
          refine ⟨by omega, by simp [hs], ?_, by omega⟩
          rw [← hinv]
          refine hstep v w1 w rfl ?_ ?_
          · simp only [shapeVertices, hv, hq, ← hrem, hr']; simp; try omega
          · simp only [shapeNext, shapeVertices, hw1, hv, hq, ← hrem, hr']; simp; try omega
      · have hr' : rem.val = 0 := by
          have : ¬ (0 < rem.val) := hr
          omega
        cases f
        all_goals
          simp only [hr, ↓reduceIte, bind_ok, bind_tc_ok, decide_not, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, decide_true, decide_false]
          step as ⟨ v, hv ⟩
          step as ⟨ w1, hw1 ⟩
          subst hback
          beta_reduce
          erw [Slice.set_val_eq]
          refine ⟨by omega, by simp [hs], ?_, by omega⟩
          rw [← hinv]
          refine hstep v w1 w rfl ?_ ?_
          · simp only [shapeVertices, hv, hq, ← hrem, hr']; simp; try omega
          · simp only [shapeNext, shapeVertices, hw1, hv, hq, ← hrem, hr']; simp; try omega
    · rename_i hz
      simp only [WP.spec_ok]
      have h0 : k.val = 0 := by scalar_tac
      rw [← hinv, h0]
      simp [revTake, shapeUp]
  · exact ⟨le_refl _, rfl, rfl⟩

/-- `layer_shape arities flags n` returns `(width, vertices)` for every level,
level 0 (the top, nearest the cap) first, as `layerShape` computes it.

Preconditions: every arity is at least 1 (otherwise `width % a` panics), and
`flags.len = arities.len` (the Rust reads `flags[j]` for every `j < arities.len`;
`arities.len ≤ flags.len` would suffice, equality is what every caller passes).
No overflow hypothesis is needed: `n` is a `usize`, and with arities `≥ 1` the
width never grows from one level to the next (`shapeNext_le`), so every sum the
loop forms is at most `n`. -/
theorem layer_shape_spec (arities : Slice Std.Usize) (flags : Slice Bool) (n : Std.Usize)
    (hlen : flags.val.length = arities.val.length) (ha : ∀ a ∈ arities.val, 0 < a.val) :
    tree.tree.layer_shape arities flags n ⦃ r =>
      r.val.map pairVal = layerShape (arities.val.map (·.val)) flags.val n.val ⦄ := by
  unfold tree.tree.layer_shape
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
  rw [from_elem_builtin_eq]; erw [bind_ok]
  apply WP.spec_mono (layer_shape_loop_spec arities flags _ n arities.len
    (by simp) (by simp [hlen]) (by simp) ha)
  intro r hr
  rw [hr]
  simp [layerShape, revTake, hlen, List.take_of_length_le]

theorem shapeUp_pow2 (m : Nat) :
    shapeUp (List.replicate m 2) (List.replicate m false) (2 ^ m) =
      ((List.range m).map fun l => (2 ^ (l + 1), 2 ^ l)).reverse := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hv : shapeVertices (2 ^ (m + 1)) 2 false = 2 ^ m := by
      simp [shapeVertices, Nat.pow_succ]
    have hn : shapeNext (2 ^ (m + 1)) 2 false = 2 ^ m := by
      simp [shapeNext, hv]
    rw [List.replicate_succ, List.replicate_succ, shapeUp, hv, hn, ih, List.range_succ]
    simp

/-- The perfect binary tree: `d` levels of arity 2, no promotion, `2^d` symbols.
Level `l` (0 = top, nearest the cap) receives `2^(l+1)` arrivals and hashes
them into `2^l` vertices. -/
theorem layer_shape_pow2 (arities : Slice Std.Usize) (flags : Slice Bool) (n : Std.Usize)
    (d : Nat) (har : arities.val = List.replicate d 2#usize)
    (hfl : flags.val = List.replicate d false) (hn : n.val = 2 ^ d) :
    tree.tree.layer_shape arities flags n ⦃ r =>
      r.val.map pairVal = (List.range d).map fun l => (2 ^ (l + 1), 2 ^ l) ⦄ := by
  apply WP.spec_mono (layer_shape_spec arities flags n (by simp [har, hfl])
    (by intro a h; rw [har] at h; rw [List.eq_of_mem_replicate h]; simp))
  intro r hr
  rw [hr, layerShape, har, hfl, hn]
  simp [shapeUp_pow2]
end ark_mc
