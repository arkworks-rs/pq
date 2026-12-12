import Sha256Direct.Verification.HashClosure
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.unusedSimpArgs false

/-! # The opening's trapdoor check and coset loop

Rust: `src/tree/open.rs` (`check_layer_lengths`, `Tree::check_trapdoor`,
`collect_coset`, `Tree::coset`).

1. `check_layer_lengths_spec`: over any backend whose `layer_len` is a pure
   `len`, the check returns `Ok(())` exactly when there is one layer per shape
   entry and layer `d-1-j` has `shape[j].1` digests (`lengthsOk`), else
   `Err(Trapdoor)`. `check_trapdoor_spec`: for the SHA-256 tree of family F
   (`d` arity-2 levels, flags all false, message length `2^d`), `lengthsOk`
   reads: `d` layers, layer `d-1-j` has `2^j` digests.
2. `collect_coset_spec`: over any backend whose `select_siblings` at carry
   flag `false` is a pure `sel` (on the arguments the loop reaches, and
   returning no carried layer there), the coset is the pure fold `cosetFrom`.
   `coset_spec`: the same for `Tree::coset`. -/

namespace ark_mc.ov_openloop

/-! ## `check_layer_lengths` -/

/-- One layer per shape entry, and layer `d-1-j` has length `shape[j].1`. -/
def lengthsOk {L : Type} (len : L → Std.Usize) (layers : List L)
    (shape : List (Std.Usize × Std.Usize)) : Prop :=
  layers.length = shape.length ∧
    ∀ j < shape.length, (layers[shape.length - 1 - j]?).map len = (shape[j]?).map Prod.snd

instance {L : Type} (len : L → Std.Usize) (layers : List L) (shape : List (Std.Usize × Std.Usize)) :
    Decidable (lengthsOk len layers shape) := by unfold lengthsOk; infer_instance

theorem check_layer_lengths_loop_spec {B AK HK L : Type} {N : Std.Usize}
    (inst : core_1.layer_backend.LayerBackend B AK HK L N) (backend : B)
    (len : L → Std.Usize) (hlen : ∀ x, inst.layer_len backend x = ok (len x))
    (layers : Slice L) (shape : Slice (Std.Usize × Std.Usize)) (d : Std.Usize)
    (hd : d.val = shape.val.length) (hld : layers.val.length = d.val) :
    tree.open.check_layer_lengths_loop inst backend layers shape d 0#usize ⦃ r =>
      r.val ≤ d.val ∧
      (∀ i < r.val, (layers.val[d.val - 1 - i]?).map len = (shape.val[i]?).map Prod.snd) ∧
      (r.val < d.val → (layers.val[d.val - 1 - r.val]?).map len ≠ (shape.val[r.val]?).map Prod.snd) ⦄ := by
  unfold tree.open.check_layer_lengths_loop
  apply loop.spec_decr_nat (fun j : Std.Usize => d.val - j.val)
    (fun j => j.val ≤ d.val ∧
      ∀ i < j.val, (layers.val[d.val - 1 - i]?).map len = (shape.val[i]?).map Prod.snd)
  · intro j ⟨hjd, hall⟩
    unfold tree.open.check_layer_lengths_loop.body
    split
    · rename_i hlt
      have hlt' : j.val < d.val := by scalar_tac
      step as ⟨ i, hi ⟩
      step as ⟨ i1, hi1 ⟩
      step as ⟨ t, hb1, ht ⟩
      simp only [hlen, bind_tc_ok, bind_ok]
      step as ⟨ p1, p2, hb2, hp ⟩
      have hlay : (layers.val[d.val - 1 - j.val]?).map len = some (len t) := by
        rw [← hi, ← hi1] at *; rw [List.getElem?_eq_getElem (by omega)]; simp [ht]
      have hsh : (shape.val[j.val]?).map Prod.snd = some p2 := by
        rw [List.getElem?_eq_getElem (by scalar_tac), ← hp]; rfl
      by_cases heq : len t = p2
      · simp only [heq, ↓reduceIte]
        step as ⟨ j1, hj1 ⟩
        refine ⟨by omega, ?_, by omega⟩
        intro i hi'
        rcases Nat.lt_or_ge i j.val with h | h
        · exact hall i h
        · have : i = j.val := by omega
          subst this; rw [hlay, hsh, heq]
      · simp only [heq, ↓reduceIte, WP.spec_ok]
        refine ⟨hjd, hall, fun _ => ?_⟩
        rw [hlay, hsh]; simpa using heq
    · rename_i hge
      have : j.val = d.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨hjd, hall, by omega⟩
  · simp

/-- **`check_layer_lengths`**, over any backend whose `layer_len` is the pure
`len` (the SHA-256 collection: `commit_proof.layer_len_spec`). -/
theorem check_layer_lengths_spec {B AK HK L : Type} {N : Std.Usize}
    (inst : core_1.layer_backend.LayerBackend B AK HK L N) (backend : B)
    (len : L → Std.Usize) (hlen : ∀ x, inst.layer_len backend x = ok (len x))
    (layers : Slice L) (shape : Slice (Std.Usize × Std.Usize)) :
    tree.open.check_layer_lengths inst backend layers shape =
      ok (if lengthsOk len layers.val shape.val then .Ok () else .Err .Trapdoor) := by
  apply level_spec.eq_ok_of_spec
  unfold tree.open.check_layer_lengths
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  have hsl : (Slice.len shape).val = shape.val.length := by simp [Slice.len_val]
  by_cases hne : (Slice.len layers != Slice.len shape) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]
    have : layers.val.length ≠ shape.val.length := by
      intro h
      have : Slice.len layers = Slice.len shape :=
        UScalar.eq_of_val_eq (by simp [Slice.len_val, h])
      simp [this] at hne
    simp only [Aeneas.Std.WP.spec_ok, lengthsOk, this, false_and, ↓reduceIte]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    have hl : layers.val.length = shape.val.length := by
      simpa using hne
    step with check_layer_lengths_loop_spec inst backend len hlen layers shape (Slice.len shape)
      (by simp [Slice.len_val]) (by simp [Slice.len_val, hl]) as ⟨ j, hjd, hall, hstop ⟩
    rw [hsl] at hjd hall hstop
    by_cases hj : j = Slice.len shape
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
      have hjv : j.val = shape.val.length := by rw [hj, hsl]
      have hok : lengthsOk len layers.val shape.val := ⟨hl, fun i hi => hall i (by omega)⟩
      simp [Aeneas.Std.WP.spec_ok, hok]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
      have hjv : j.val < shape.val.length := by
        have : j.val ≠ shape.val.length := by
          intro h; apply hj; apply UScalar.eq_of_val_eq; rw [h, hsl]
        omega
      have hnok : ¬ lengthsOk len layers.val shape.val := fun ⟨_, h⟩ => hstop hjv (h _ hjv)
      simp [Aeneas.Std.WP.spec_ok, hnok]

/-! ## `collect_coset` -/

/-- `&s[..en]` on a slice. -/
theorem slice_index_rangeTo_spec {T : Type} (s : Slice T) (en : Std.Usize)
    (h : en.val ≤ s.val.length) :
    core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) s
      { «end» := en } ⦃ r => r.val = s.val.take en.val ⦄ := by
  have h' : en ≤ Slice.len s := by
    have : (Slice.len s).val = s.val.length := by simp [Slice.len]
    scalar_tac
  simp only [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice,
    h', ite_true, bind_tc_ok, bind_ok]
  have : (0#usize).val ≤ en.val ∧ en.val ≤ s.length := by
    simp [Slice.length]; omega
  simp only [this, and_self, ite_true, bind_tc_ok, bind_ok, Aeneas.Std.WP.spec_ok, List.slice, h]
  simp [Slice.from_val]

/-- `q.to_vec()` on indices. -/
theorem to_vec_usize_eq (q : Slice Std.Usize) :
    alloc.slice.Slice.to_vec core.Usize.Insts.CoreCloneClone q = ok q := by
  simp only [alloc.slice.Slice.to_vec, alloc.slice.Dummy.to_vec,
    rust_primitives.sequence.seq_empty, rust_primitives.sequence.seq_extend,
    alloc.vec.from_seq, bind_tc_ok]
  rw [level_spec.mapM_ok_eq core.Usize.Insts.CoreCloneClone.clone (fun _ => rfl)]
  have h : ((Slice.new Std.Usize).val ++ q.val).length ≤ Std.Usize.max := by
    simp only [Slice.new_val, List.nil_append]; exact q.property
  erw [bind_ok]
  rw [RustM.match.ok]
  simp only [h, ↓reduceDIte]
  erw [bind_ok]
  congr 1
  apply Slice.ext
  simp [Slice.from_val, Slice.new_val]

/-- The arrivals of level `j` of a `d`-level tree with no carries: the message
at the bottom level `d - 1`, else trapdoor layer `d - 2 - j` (the layer level
`j + 1` produced). -/
def inputAt {L : Type} (message : L) (layers : List L) (d j : Nat) : L :=
  if j = d - 1 then message else layers.getD (d - 2 - j) message

/-- The coset, as a pure fold: levels `k - 1` down to `0` of a `d`-level tree,
starting from tracked indices `tr`. Level `j` selects with
`sel (arities[j]) (inputAt … j) (layers[d-1-j]) tr` (the backend's
`select_siblings` at carry flag `false`, as a pure function), contributes its
siblings, and passes its new indices up. Called as
`cosetFrom sel arities message layers d d q`. -/
def cosetFrom {L : Type}
    (sel : Nat → L → L → alloc.vec.Vec Std.Usize → L × Option L × alloc.vec.Vec Std.Usize)
    (arities : List Std.Usize) (message : L) (layers : List L) (d : Nat) :
    Nat → alloc.vec.Vec Std.Usize → List L
  | 0, _ => []
  | j + 1, tr =>
    let r := sel (arities.getD j 0#usize).val (inputAt message layers d j)
      (layers.getD (d - 1 - j) message) tr
    r.1 :: cosetFrom sel arities message layers d j r.2.2

/-- The tracked indices entering level `d - 1 - k`, i.e. after the `k`
bottom levels have been processed, from the query `q` (entering level `d - 1`). -/
def trackedAfter {L : Type}
    (sel : Nat → L → L → alloc.vec.Vec Std.Usize → L × Option L × alloc.vec.Vec Std.Usize)
    (arities : List Std.Usize) (message : L) (layers : List L) (d : Nat)
    (q : alloc.vec.Vec Std.Usize) : Nat → alloc.vec.Vec Std.Usize
  | 0 => q
  | k + 1 =>
    (sel (arities.getD (d - 1 - k) 0#usize).val (inputAt message layers d (d - 1 - k))
      (layers.getD k message) (trackedAfter sel arities message layers d q k)).2.2

theorem cosetFrom_succ {L : Type}
    (sel : Nat → L → L → alloc.vec.Vec Std.Usize → L × Option L × alloc.vec.Vec Std.Usize)
    (arities : List Std.Usize) (message : L) (layers : List L) (d j : Nat)
    (tr : alloc.vec.Vec Std.Usize) :
    cosetFrom sel arities message layers d (j + 1) tr =
      (sel (arities.getD j 0#usize).val (inputAt message layers d j)
        (layers.getD (d - 1 - j) message) tr).1 ::
      cosetFrom sel arities message layers d j
        (sel (arities.getD j 0#usize).val (inputAt message layers d j)
          (layers.getD (d - 1 - j) message) tr).2.2 := rfl

/-- **`collect_coset`** over any backend, with no carries.

Hypotheses on the backend's `select_siblings`, through an invariant `R j tr`
on the tracked indices `tr` entering level `j` (choose `R` as tightly as
needed; `R j tr := tr = <the indices the loop reaches>` is allowed, and the
intended one is "`tr` is a valid query of the level's width"):
* `hR0`: the query `q` satisfies `R (d - 1)`;
* `hsel`: at a level `j < d` and indices satisfying `R j`, `select_siblings`
  with carry flag `false` returns `sel …` and carries nothing (in Rust,
  `carried` is `None` whenever `carry` is false);
* `hR`: `R` passes to the next level up.

These hold for the real code: with `carry = false`, Rust's `select_siblings`
returns `carried = None` (`if carry && remainder > 0 { … } else { None }`), and
it succeeds when `tracked` is a valid query of the input's width and the digest
layer has the shape's vertex count; that concrete proof is a separate file's.
`collect_coset_spec_reached` takes `R` to be "the indices the loop reaches".

Other hypotheses: one flag per level, all `false` (family F), and at least
`d` trapdoor layers (`check_trapdoor` ensures exactly `d`). -/
theorem collect_coset_spec {B AK HK L : Type} {N : Std.Usize}
    (inst : core_1.layer_backend.LayerBackend B AK HK L N) (backend : B)
    (arities : Slice Std.Usize) (message : L) (layers : Slice L) (flags : Slice Bool)
    (q : Slice Std.Usize)
    (sel : Nat → L → L → alloc.vec.Vec Std.Usize → L × Option L × alloc.vec.Vec Std.Usize)
    (R : Nat → alloc.vec.Vec Std.Usize → Prop)
    (hflags_len : arities.val.length ≤ flags.val.length)
    (hflags : ∀ b ∈ flags.val, b = false)
    (hlayers : arities.val.length ≤ layers.val.length)
    (hR0 : 0 < arities.val.length → R (arities.val.length - 1) q)
    (hsel : ∀ j < arities.val.length, ∀ tr, R j tr →
      inst.select_siblings backend (inputAt message layers.val arities.val.length j) .None
          (layers.val.getD (arities.val.length - 1 - j) message) tr
          (arities.val.getD j 0#usize) false =
        ok (sel (arities.val.getD j 0#usize).val (inputAt message layers.val arities.val.length j)
          (layers.val.getD (arities.val.length - 1 - j) message) tr) ∧
      (sel (arities.val.getD j 0#usize).val (inputAt message layers.val arities.val.length j)
          (layers.val.getD (arities.val.length - 1 - j) message) tr).2.1 = none)
    (hR : ∀ j, 0 < j → j < arities.val.length → ∀ tr, R j tr →
      R (j - 1) (sel (arities.val.getD j 0#usize).val
        (inputAt message layers.val arities.val.length j)
        (layers.val.getD (arities.val.length - 1 - j) message) tr).2.2) :
    tree.open.collect_coset inst backend arities message layers flags q ⦃ r =>
      r.val = cosetFrom sel arities.val message layers.val arities.val.length
        arities.val.length q ⦄ := by
  unfold tree.open.collect_coset tree.open.collect_coset_loop
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, to_vec_usize_eq,
    alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, rust_primitives.sequence.seq_empty, bind_tc_ok]
  have hdv : (Slice.len arities).val = arities.val.length := by simp [Slice.len]
  generalize hD : arities.val.length = D at *
  let full := cosetFrom sel arities.val message layers.val D D q
  repeat erw [bind_ok]
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec L × core.option.Option L × alloc.vec.Vec Std.Usize × Std.Usize =>
      p.2.2.2.val)
    (fun p => p.2.1 = none ∧ p.2.2.2.val ≤ D ∧ p.1.val.length + p.2.2.2.val = D ∧
      (0 < p.2.2.2.val → R (p.2.2.2.val - 1) p.2.2.1) ∧
      p.1.val ++ cosetFrom sel arities.val message layers.val D p.2.2.2.val p.2.2.1 = full)
  · rintro ⟨cs, c, tr, j⟩ ⟨hc, hjD, hlen, hRj, hacc⟩
    simp only at hc hjD hlen hRj hacc
    match c, hc with
    | none, _ =>
    unfold tree.open.collect_coset_loop.body
    split
    · rename_i hpos
      have hpos' : 0 < j.val := by scalar_tac
      step as ⟨ j1, hj1 ⟩
      step as ⟨ i, hi ⟩
      step as ⟨ i1, hi1 ⟩
      have hi1v : i1.val = D - 1 - j1.val := by rw [hi1, hi, hdv]
      step with slice_index_rangeTo_spec as ⟨ s, hs ⟩
      step with arrivals_at_spec as ⟨ arr, harr ⟩
      have harr' : arr = inputAt message layers.val D j1.val := by
        rw [harr, shape.arrivalsAt, hs, hi1v, inputAt]
        split
        · rename_i h; rw [show D - 1 - j1.val = 0 by omega]; simp
        · rename_i h
          rw [List.getLastD_eq_getLast?, List.getLast?_take]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), List.getD_eq_getElem?_getD]
          rw [show D - 1 - j1.val - 1 = D - 2 - j1.val by omega,
            List.getElem?_eq_getElem (show D - 2 - j1.val < layers.val.length by omega)]
          rfl
      step as ⟨ i2, hi2 ⟩
      step as ⟨ t, hb1, ht ⟩
      simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
        rust_primitives.sequence.seq_to_slice, bind_tc_ok]
      erw [bind_ok]
      step as ⟨ a, hb2, ha ⟩
      step as ⟨ b, hb3, hb ⟩
      have hj1D : j1.val < D := by omega
      have hbf : b = false := hflags _ (by rw [hb]; apply List.getElem_mem)
      have ht' : t = layers.val.getD (D - 1 - j1.val) message := by
        rw [ht, List.getD_eq_getElem _ _ (by omega)]
        congr 1; rw [hi2, hi, hdv]
      have ha' : a = arities.val.getD j1.val 0#usize := by
        rw [ha, List.getD_eq_getElem _ _ (by omega)]
      obtain ⟨hss, hnone⟩ := hsel j1.val hj1D tr (by
        have := hRj hpos'; rwa [show j.val - 1 = j1.val by omega] at this)
      rw [harr', ht', ha', hbf, hss, bind_ok]
      generalize hres : sel (arities.val.getD j1.val 0#usize).val
        (inputAt message layers.val D j1.val) (layers.val.getD (D - 1 - j1.val) message) tr = res
        at hnone
      obtain ⟨sib, nxt, ix⟩ := res
      simp only at hnone
      subst hnone
      have hpush : cs.val.length < Std.Usize.max := by
        have := arities.property; omega
      step with commit_proof.vec_push_spec as ⟨ cs1, hcs1 ⟩
      refine ⟨by omega, by rw [hcs1]; simp; omega, ?_, ?_, by omega⟩
      · intro h0
        have := hR j1.val h0 hj1D tr (by
          have := hRj hpos'; rwa [show j.val - 1 = j1.val by omega] at this)
        rw [hres] at this
        exact this
      · rw [hcs1, ← hacc, show j.val = j1.val + 1 by omega, cosetFrom_succ, hres]
        simp
    · rename_i hz
      have : j.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      simp only [full] at hacc
      rw [← hacc, this]
      simp [cosetFrom]
  · refine ⟨rfl, by simp [hdv], by simp [hdv, Slice.new_val], ?_, ?_⟩
    · intro h; rw [hdv] at h ⊢; exact hR0 h
    · simp [hdv, Slice.new_val, full]

/-- `collect_coset_spec` with the hypothesis on `select_siblings` required
exactly at the arguments the loop reaches: level `j` sees the indices
`trackedAfter … (d - 1 - j)`. -/
theorem collect_coset_spec_reached {B AK HK L : Type} {N : Std.Usize}
    (inst : core_1.layer_backend.LayerBackend B AK HK L N) (backend : B)
    (arities : Slice Std.Usize) (message : L) (layers : Slice L) (flags : Slice Bool)
    (q : Slice Std.Usize)
    (sel : Nat → L → L → alloc.vec.Vec Std.Usize → L × Option L × alloc.vec.Vec Std.Usize)
    (hflags_len : arities.val.length ≤ flags.val.length)
    (hflags : ∀ b ∈ flags.val, b = false)
    (hlayers : arities.val.length ≤ layers.val.length)
    (hsel : ∀ j < arities.val.length,
      let tr := trackedAfter sel arities.val message layers.val arities.val.length q
        (arities.val.length - 1 - j)
      inst.select_siblings backend (inputAt message layers.val arities.val.length j) .None
          (layers.val.getD (arities.val.length - 1 - j) message) tr
          (arities.val.getD j 0#usize) false =
        ok (sel (arities.val.getD j 0#usize).val (inputAt message layers.val arities.val.length j)
          (layers.val.getD (arities.val.length - 1 - j) message) tr) ∧
      (sel (arities.val.getD j 0#usize).val (inputAt message layers.val arities.val.length j)
          (layers.val.getD (arities.val.length - 1 - j) message) tr).2.1 = none) :
    tree.open.collect_coset inst backend arities message layers flags q ⦃ r =>
      r.val = cosetFrom sel arities.val message layers.val arities.val.length
        arities.val.length q ⦄ := by
  apply collect_coset_spec inst backend arities message layers flags q sel
    (fun j tr => tr = trackedAfter sel arities.val message layers.val arities.val.length q
      (arities.val.length - 1 - j)) hflags_len hflags hlayers
  · intro h; rw [show arities.val.length - 1 - (arities.val.length - 1) = 0 by omega]; rfl
  · rintro j hj tr rfl; exact hsel j hj
  · rintro j h0 hj tr rfl
    rw [show arities.val.length - 1 - (j - 1) = (arities.val.length - 1 - j) + 1 by omega]
    erw [trackedAfter.eq_2]
    rw [show arities.val.length - 1 - (arities.val.length - 1 - j) = j by omega,
      show arities.val.length - 1 - j = arities.val.length - 1 - j from rfl]

/-- **`Tree::coset`**: `collect_coset` on the tree's arities and backend. -/
theorem coset_spec {B Leaf P AK HK L : Type} {N : Std.Usize}
    (inst : core_1.layer_backend.LayerBackend B AK HK L N)
    (pinst : core_1.placement.PlacementOracle P)
    (self : tree.tree.Tree B Leaf P AK HK L N) (message : L) (layers : Slice L)
    (flags : Slice Bool) (q : Slice Std.Usize)
    (sel : Nat → L → L → alloc.vec.Vec Std.Usize → L × Option L × alloc.vec.Vec Std.Usize)
    (hflags_len : self.arities.val.length ≤ flags.val.length)
    (hflags : ∀ b ∈ flags.val, b = false)
    (hlayers : self.arities.val.length ≤ layers.val.length)
    (hsel : ∀ j < self.arities.val.length,
      let tr := trackedAfter sel self.arities.val message layers.val self.arities.val.length q
        (self.arities.val.length - 1 - j)
      inst.select_siblings self.layer_backend (inputAt message layers.val self.arities.val.length j) .None
          (layers.val.getD (self.arities.val.length - 1 - j) message) tr
          (self.arities.val.getD j 0#usize) false =
        ok (sel (self.arities.val.getD j 0#usize).val
          (inputAt message layers.val self.arities.val.length j)
          (layers.val.getD (self.arities.val.length - 1 - j) message) tr) ∧
      (sel (self.arities.val.getD j 0#usize).val (inputAt message layers.val self.arities.val.length j)
          (layers.val.getD (self.arities.val.length - 1 - j) message) tr).2.1 = none) :
    tree.open.Tree.coset inst pinst self message layers flags q ⦃ r =>
      r.val = cosetFrom sel self.arities.val message layers.val self.arities.val.length
        self.arities.val.length q ⦄ := by
  unfold tree.open.Tree.coset
  simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, bind_tc_ok]
  erw [bind_ok]
  exact collect_coset_spec_reached inst self.layer_backend self.arities message layers flags q sel
    hflags_len hflags hlayers hsel

section sha256
open hashers.sha256_byte_layout.collection level_spec commit_proof

theorem option_map_usize_iff {L : Type} (o : Option L) (f : L → Std.Usize) (s : Std.Usize) :
    o.map f = some s ↔ o.map (fun x => (f x).val) = some s.val := by
  cases o with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩

/-- The trapdoor check for the perfect binary tree: `d` layers, layer `d-1-j`
(level `j`, 0 = top) of `2^j` digests. -/
def trapdoorOk (layers : List Layer) (d : Nat) : Prop :=
  layers.length = d ∧ ∀ j < d, (layers[d - 1 - j]?).map (fun x => (layerVal x).length) = some (2 ^ j)

instance (layers : List Layer) (d : Nat) : Decidable (trapdoorOk layers d) := by
  unfold trapdoorOk; infer_instance

/-- **`Tree::check_trapdoor`** for the SHA-256 tree of family F: `d` arity-2
levels (`arities = [2; d]`, as `config_tree_spec` builds it), placement flags
all `false` and message length `2^d` (what `placement_for` returns for such a
message, `Placement.lean`). It returns `Ok(())` exactly when the trapdoor has
`d` layers and layer `d-1-j` has `2^j` digests (the bottom layer, index 0,
`2^(d-1)`; the top, index `d-1`, one), else `Err(Trapdoor)`. -/
theorem check_trapdoor_spec (t : Sha256Tree) (d : Nat)
    (har : t.arities.val = List.replicate d 2#usize) (flags : Slice Bool)
    (hfl : flags.val = List.replicate d false) (n : Std.Usize) (hn : n.val = 2 ^ d)
    (layers : Slice Layer) :
    tree.open.Tree.check_trapdoor
      Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83
      core_1.placement.MinHashes.Insts.Ark_mcCore_1PlacementPlacementOracle t layers flags n ⦃ r =>
      r = if trapdoorOk layers.val d then .Ok () else .Err .Trapdoor ⦄ := by
  unfold tree.open.Tree.check_trapdoor tree.tree.Tree.shape
  simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, bind_tc_ok]
  erw [bind_ok]
  step with layer_shape_pow2 _ flags n d har hfl hn as ⟨ shape, hsh ⟩
  erw [bind_ok]
  erw [check_layer_lengths_spec _ _ layerLen (layer_len_spec t.layer_backend)]
  simp only [WP.spec_ok]
  have hlen : shape.val.length = d := by
    have := congrArg List.length hsh; simpa using this
  have hiff : lengthsOk layerLen layers.val shape.val ↔ trapdoorOk layers.val d := by
    unfold lengthsOk trapdoorOk
    rw [hlen]
    refine and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun hj => ?_
    have hsj : (shape.val[j]?).map Prod.snd = some (shape.val[j]'(by omega)).2 := by
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    have hv : (shape.val[j]'(by omega)).2.val = 2 ^ j := by
      have := congrArg (fun l => l[j]?) hsh
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show j < shape.val.length by omega),
        List.getElem?_range hj, Option.map_some, Option.some.injEq, pairVal] at this
      exact (Prod.mk.inj this).2
    rw [hsj, option_map_usize_iff, hv]
    simp only [layerLen, Slice.len]
    constructor <;> intro h <;> (convert h using 2; funext x; cases x; simp [layerVal])
  simp only [hiff]

end sha256

end ark_mc.ov_openloop
