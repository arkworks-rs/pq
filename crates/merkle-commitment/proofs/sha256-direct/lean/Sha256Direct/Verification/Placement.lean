import Sha256Direct.Extraction
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

namespace ark_mc

/-! # Placement for the perfect binary family

Family F: every level has arity 2, the message has `2^d` symbols where `d` is
the number of levels, `1 ≤ d < 65535`, and the cap holds at least one digest
(the family fixes cap width 1; only `1 ≤ cap_width` is needed). The carry
flags `carry_allowed` are arbitrary, but must have one entry per level.
`Sha256Config::tree` builds them with `direct_levels`, which always gives one
entry per level (`false` at the top, otherwise whether the tree stays well
formed with that level as the only carrying one).

In F every arrival width is a power of two, so no level has a remainder.
`MinHashes::resolve` first calls `only_close`, which walks the levels from
the bottom up to level 1 and reports that no level can promote anything; it
then returns `vec![false; d]` without running the dynamic programme
`min_hashes`. `valid_placement` accepts that all-false placement: the arrival
count halves at each level, from `2^d` to `1 ≤ cap_width`.

So `min_hashes` itself is never reached for F and is not specified here. -/

/-- `only_close`'s loop from level `level` with `2^level` arrivals: no level
below `level` has a remainder, so it stays `forced` and returns `true`. -/
theorem only_close_loop_spec (arities : Slice Std.Usize) (carry_allowed : Slice Bool)
    (harr : ∀ x ∈ arities.val, x.val = 2)
    (width level : Std.Usize) (hlev : level.val ≤ arities.length)
    (hw : width.val = 2 ^ level.val) :
    core_1.placement.only_close_loop arities carry_allowed width level true ⦃ b => b = true ⦄ := by
  unfold core_1.placement.only_close_loop
  apply loop.spec_decr_nat (fun p : Std.Usize × Std.Usize × Bool => p.2.1.val)
    (fun p => p.2.2 = true ∧ p.2.1.val ≤ arities.length ∧ p.1.val = 2 ^ p.2.1.val)
  · rintro ⟨w', l', f'⟩ ⟨hf, hl, hw'⟩
    simp only at hf hl hw' ⊢
    unfold core_1.placement.only_close_loop.body
    simp only [hf, ite_true]
    split
    · 
      step as ⟨ l1, hl1 ⟩
      step as ⟨ a, hlt, ha ⟩
      have ha2 : a.val = 2 := harr a (by rw [ha]; exact List.getElem_mem _)
      have hl1v : l1.val = l'.val - 1 := by scalar_tac
      have hpow : w'.val = 2 * 2 ^ l1.val := by
        rw [hw', ← Nat.pow_succ']; congr 1; omega
      split
      · rename_i h0
        exfalso; have := congrArg UScalar.val h0; simp at this; omega
      · step as ⟨ r, hr ⟩
        have hr0 : r.val = 0 := by rw [hr, ha2, hpow]; simp
        have hrz : (r != 0#usize) = false := by simp; scalar_tac
        simp only [hrz, Bool.false_eq_true, ite_false]
        step as ⟨ q, hq ⟩
        simp only [core.Usize.Insts.CoreConvertFromBool.from, Bool.false_eq_true, ite_false,
          bind_tc_ok, bind_ok]
        step as ⟨ w1, hw1 ⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hw1, hq, ha2, hpow]; simp
    · simp [WP.spec_ok]
  · exact ⟨rfl, hlev, hw⟩

/-- `only_close` returns `true` in family F, whatever `carry_allowed` holds. -/
theorem only_close_spec (arities : Slice Std.Usize) (carry_allowed : Slice Bool)
    (harr : ∀ x ∈ arities.val, x.val = 2) (hcarry : carry_allowed.length = arities.length)
    (width : Std.Usize) (hw : width.val = 2 ^ arities.length) :
    core_1.placement.only_close arities carry_allowed width ⦃ b => b = true ⦄ := by
  unfold core_1.placement.only_close
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  have heq : (Slice.len arities = Slice.len carry_allowed) = True := by
    simp only [eq_iff_iff, iff_true]
    apply UScalar.eq_of_val_eq; simp [hcarry]
  have : decide (Slice.len arities = Slice.len carry_allowed) = true := by simp [heq]
  rw [this]
  exact only_close_loop_spec arities carry_allowed harr _ _ (by simp) (by simpa using hw)

private theorem mapM_clone_replicate (n : Nat) :
    List.mapM core.Bool.Insts.CoreCloneClone.clone (List.replicate n false) =
      ok (List.replicate n false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.mapM_cons, ih, core.Bool.Insts.CoreCloneClone.clone]
    simp [pure_tc_eq]

private theorem match_ok' {α} (x : α) : (ok x : RustM α).match = MatchResult.ok x := rfl

private theorem spec_bind_ok_ok {α} (x : α) (p : α → Prop) :
    Aeneas.Std.WP.spec (do let s ← (ok x : RustM α); ok s) p ↔ p x := by
  simp only [bind_ok, Aeneas.Std.WP.spec_ok]

/-- `vec![false; n]`. -/
theorem from_elem_false_spec (n : Std.Usize) :
    alloc.vec.from_elem core.Bool.Insts.CoreCloneClone false n ⦃ v =>
      v.val = List.replicate n.val false ⦄ := by
  unfold alloc.vec.from_elem rust_primitives.sequence.seq_create
  split
  · rename_i h
    exact (spec_bind_ok_ok (p := fun v : alloc.vec.Vec Bool => v.val = List.replicate n.val false)
      (Slice.new Bool)).mpr (by show (Slice.new Bool).val = _; simp [h])
  · rename_i h
    simp only [mapM_clone_replicate, match_ok']
    have hb : (List.replicate (n.val - 1) false ++ [false]).length ≤ Usize.max := by
      simp only [List.length_append, List.length_replicate, List.length_singleton]
      have := n.hBounds; simp only [Usize.max]; scalar_tac
    rw [dite_eq_left_of_eq_true (eq_true hb)]
    refine (spec_bind_ok_ok (p := fun v : alloc.vec.Vec Bool => v.val = List.replicate n.val false)
      (Slice.from _ hb)).mpr ?_
    show (Slice.from _ hb).val = _
    rw [Slice.from_val, ← List.replicate_succ']; congr 1; omega

/-- `MinHashes::resolve` returns `d` false flags in family F (through the
`only_close` shortcut). -/
theorem min_hashes_resolve_spec (self : core_1.placement.MinHashes)
    (inputs : core_1.placement.PlacementInputs) (message_len : Std.Usize)
    (harr : ∀ x ∈ inputs.arities.val, x.val = 2)
    (hcarry : inputs.carry_allowed.length = inputs.arities.length)
    (hlen : message_len.val = 2 ^ inputs.arities.length) :
    core_1.placement.MinHashes.Insts.Ark_mcCore_1PlacementPlacementOracle.resolve self inputs
      message_len ⦃ flags => flags.val = List.replicate inputs.arities.length false ⦄ := by
  unfold core_1.placement.MinHashes.Insts.Ark_mcCore_1PlacementPlacementOracle.resolve
  step with only_close_spec inputs.arities inputs.carry_allowed harr hcarry message_len hlen
    as ⟨ b, hb ⟩
  simp only [hb, ite_true, core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  apply WP.spec_mono (from_elem_false_spec _)
  intro v hv; rw [hv]; simp

/-- `valid_placement`'s loop with all flags false, from level `j` with `2^j`
arrivals: ends valid with one item. -/
theorem valid_placement_loop_spec (arities : Slice Std.Usize) (flags : Slice Bool)
    (harr : ∀ x ∈ arities.val, x.val = 2)
    (hflags : flags.val = List.replicate arities.length false)
    (n j : Std.Usize) (hj : j.val ≤ arities.length) (hn : n.val = 2 ^ j.val) :
    tree.tree.valid_placement_loop arities flags n j true ⦃ r =>
      r.1.val = 1 ∧ r.2 = true ⦄ := by
  unfold tree.tree.valid_placement_loop
  apply loop.spec_decr_nat (fun p : Std.Usize × Std.Usize × Bool => p.2.1.val)
    (fun p => p.2.2 = true ∧ p.2.1.val ≤ arities.length ∧ p.1.val = 2 ^ p.2.1.val)
  · rintro ⟨n', j', v'⟩ ⟨hv, hl, hn'⟩
    simp only at hv hl hn' ⊢
    unfold tree.tree.valid_placement_loop.body
    simp only [hv, ite_true]
    split
    · step as ⟨ j1, hj1 ⟩
      step as ⟨ a, hlt, ha ⟩
      have ha2 : a.val = 2 := harr a (by rw [ha]; exact List.getElem_mem _)
      have hpow : n'.val = 2 * 2 ^ j1.val := by
        rw [hn', ← Nat.pow_succ']; congr 1; omega
      split
      · rename_i h0; exfalso; simp at h0; omega
      · step as ⟨ m, hm ⟩
        have hm' : m.val = 255 := by
          rw [hm]
          simp [UScalar.cast_val_eq, U8.rMax, core.num.U8.MAX]
          apply Nat.mod_eq_of_lt
          rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
        split
        · rename_i hgt; exfalso; simp at hgt; omega
        · step as ⟨ r, hr ⟩
          have hr0 : r.val = 0 := by rw [hr, ha2, hpow]; simp
          step as ⟨ q, hq ⟩
          step as ⟨ b, hlt2, hb ⟩
          have hbf : b = false := by
            rw [hb]; simp only [hflags, List.getElem_replicate]
          rw [if_neg (by rw [hbf]; decide)]
          have hrz : decide (r > 0#usize) = false := by
            have : r = 0#usize := UScalar.eq_of_val_eq (by simp [hr0])
            rw [this]; decide
          rw [hrz]
          unfold core.Usize.Insts.CoreConvertFromBool.from
          rw [if_neg (by decide)]
          simp only [bind_tc_ok, bind_ok]
          step as ⟨ n1, hn1 ⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hn1, hq, ha2, hpow]; simp
    · simp only [WP.spec_ok]
      refine ⟨?_, trivial⟩
      have : j'.val = 0 := by scalar_tac
      rw [hn', this]; rfl
  · exact ⟨rfl, hj, hn⟩

/-- `valid_placement` accepts the all-false placement in family F. -/
theorem valid_placement_spec (cap_width : Std.Usize) (arities : Slice Std.Usize)
    (flags : Slice Bool) (message_len : Std.Usize)
    (harr : ∀ x ∈ arities.val, x.val = 2)
    (hd : 1 ≤ arities.length ∧ arities.length < 65535)
    (hcap : 1 ≤ cap_width.val)
    (hlen : message_len.val = 2 ^ arities.length)
    (hflags : flags.val = List.replicate arities.length false) :
    tree.tree.valid_placement cap_width arities flags message_len ⦃ b => b = true ⦄ := by
  have hfl : flags.length = arities.length := by simp [Slice.length, hflags]
  unfold tree.tree.valid_placement
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  rw [if_neg (by scalar_tac)]
  have hm1 : 1 ≤ message_len.val := by rw [hlen]; exact Nat.one_le_two_pow
  rw [if_neg (by scalar_tac)]
  rw [if_neg (by intro h; simp at h; exact h (by simpa [Slice.length] using hfl))]
  rw [if_neg (by scalar_tac)]
  step as ⟨ b, hlt, hb ⟩
  have hbf : b = false := by
    rw [hb]; simp only [hflags, List.getElem_replicate]
  rw [if_neg (by rw [hbf]; decide)]
  step as ⟨ m, hm ⟩
  have hm' : m.val = 65535 := by
    rw [hm]
    simp [UScalar.cast_val_eq, U16.rMax, core.num.U16.MAX]
    apply Nat.mod_eq_of_lt
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
  rw [if_neg (by clear hb hbf hflags; scalar_tac)]
  step with valid_placement_loop_spec arities flags harr hflags message_len
    (Slice.len arities) (by simp) (by simpa using hlen) as ⟨ n, v, hn, hv ⟩
  rw [if_pos hv, WP.spec_ok, decide_eq_true_eq]
  clear hb hbf hflags
  scalar_tac

/-- `Tree::placement_for` with the `MinHashes` oracle returns
`Some vec![false; d]` in family F, for every layer backend, when the
message is within the tree's `max_message_len`. -/
theorem placement_for_spec {B LeafLayer AdapterKey HasherKey Layer : Type} {N : Std.Usize}
    (backendInst : core_1.layer_backend.LayerBackend B AdapterKey HasherKey Layer N)
    (self : tree.tree.Tree B LeafLayer core_1.placement.MinHashes AdapterKey HasherKey Layer N)
    (message_len : Std.Usize)
    (harr : ∀ x ∈ self.arities.val, x.val = 2)
    (hd : 1 ≤ self.arities.val.length ∧ self.arities.val.length < 65535)
    (hcarry : self.carry_allowed.val.length = self.arities.val.length)
    (hcap : 1 ≤ self.cap_width.val)
    (hlen : message_len.val = 2 ^ self.arities.val.length)
    (hmax : message_len.val ≤ self.max_message_len.val) :
    tree.tree.Tree.placement_for backendInst
        core_1.placement.MinHashes.Insts.Ark_mcCore_1PlacementPlacementOracle self message_len
      ⦃ r => ∃ flags : alloc.vec.Vec Bool, r = core.option.Option.Some flags ∧
        flags.val = List.replicate self.arities.val.length false ⦄ := by
  unfold tree.tree.Tree.placement_for
  have hnot : ¬ (message_len > self.max_message_len) := by scalar_tac
  rw [if_neg hnot]
  simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice]
  erw [bind_ok, bind_ok]
  step with min_hashes_resolve_spec self.placement
    { arities := self.arities, carry_allowed := self.carry_allowed, cap_width := self.cap_width }
    message_len harr hcarry hlen as ⟨ flags, hflags ⟩
  erw [bind_ok]
  step with valid_placement_spec self.cap_width self.arities flags message_len harr hd hcap hlen
    hflags as ⟨ b, hb ⟩
  rw [if_pos hb, WP.spec_ok]
  exact ⟨flags, rfl, hflags⟩

/-- The hypotheses of `placement_for_spec` are satisfiable (d = 1). -/
example : ∃ (arities : Slice Std.Usize) (carry_allowed : Slice Bool) (cap_width message_len : Std.Usize),
    (∀ x ∈ arities.val, x.val = 2) ∧ (1 ≤ arities.val.length ∧ arities.val.length < 65535) ∧
    carry_allowed.val.length = arities.val.length ∧ 1 ≤ cap_width.val ∧
    message_len.val = 2 ^ arities.val.length :=
  ⟨Slice.from [2#usize] (by simp; scalar_tac), Slice.from [false] (by simp; scalar_tac), 1#usize, 2#usize, by simp⟩

end ark_mc
