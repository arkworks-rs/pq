import Sha256Direct.Extraction
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The commit level loop, over an abstract layer backend

Generic in the `LayerBackend` instance: the specs of `tree::arrivals_at`,
`lower_width` (no lower layers), `hash_levels` in the case where no level
carries leftovers, and `commit_direct` (through `commit_above`). Facts about
the concrete backend, placement, shape and separator are hypotheses here and
are discharged in other files (see `commit_direct_spec`). -/

namespace ark_mc.commitloop

/-! ## Pure specification of the level loop (no carries) -/

namespace spec

/-- `⌈w / a⌉` written as Rust computes `parent_count`:
`w / a + usize::from(w % a != 0)`. -/
def ceilDiv (w a : Nat) : Nat := w / a + (if w % a = 0 then 0 else 1)

/-- Hash levels `l - 1` down to `0`, starting from the arrivals `prev` of
width `w` at level `l - 1`. Each level `k` hashes the previous layer with
key pair `levels[k]` under separator `sepAt k` into `⌈w / arities[k]⌉`
digests. Returns the produced layers, bottom (level `l - 1`) first. Indices
out of range end the list (they do not occur when the lists have length at
least `l`). -/
def hashLevelsFrom {AK HK L : Type} {N : Std.Usize}
    (hashRange : AK → HK → L → Nat → core_1.separator.Separator N → L)
    (sepAt : Nat → core_1.separator.Separator N)
    (levels : List (AK × HK)) (arities : List Std.Usize) : Nat → L → Nat → List L
  | 0, _, _ => []
  | l + 1, prev, w =>
    match levels[l]?, arities[l]? with
    | some (a, h), some ar =>
      let next := hashRange a h prev w (sepAt l)
      next :: hashLevelsFrom hashRange sepAt levels arities l next (ceilDiv w ar.val)
    | _, _ => []

/-- All levels, from the bottom (`levels.length - 1`, whose arrivals are the
message of width `width`) to the top (level 0). -/
def hashLevels {AK HK L : Type} {N : Std.Usize}
    (hashRange : AK → HK → L → Nat → core_1.separator.Separator N → L)
    (sepAt : Nat → core_1.separator.Separator N)
    (levels : List (AK × HK)) (arities : List Std.Usize) (message : L) (width : Nat) :
    List L :=
  hashLevelsFrom hashRange sepAt levels arities levels.length message width

theorem hashLevelsFrom_length {AK HK L : Type} {N : Std.Usize}
    (hashRange : AK → HK → L → Nat → core_1.separator.Separator N → L)
    (sepAt : Nat → core_1.separator.Separator N)
    (levels : List (AK × HK)) (arities : List Std.Usize) :
    ∀ (l : Nat) (prev : L) (w : Nat), l ≤ levels.length → l ≤ arities.length →
      (hashLevelsFrom hashRange sepAt levels arities l prev w).length = l
  | 0, _, _, _, _ => rfl
  | l + 1, prev, w, h1, h2 => by
    simp only [hashLevelsFrom, List.getElem?_eq_getElem (show l < levels.length by omega),
      List.getElem?_eq_getElem (show l < arities.length by omega)]
    simp [hashLevelsFrom_length hashRange sepAt levels arities l _ _ (by omega) (by omega)]

end spec


/-- `Slice::last` in the hax core models. -/
theorem slice_last_spec {T : Type} (s : Slice T) :
    core.slice.Slice.last s ⦃ r => r = s.val.getLast? ⦄ := by
  unfold core.slice.Slice.last core.slice.Slice.is_empty core.slice.Slice.len
    rust_primitives.slice.slice_length rust_primitives.slice.slice_index
  simp only [bind_tc_ok]
  split
  · rename_i h
    have : s.val = [] := by
      simp at h; apply List.eq_nil_of_length_eq_zero; scalar_tac
    simp [WP.spec_ok, this]
  · rename_i h
    have hne : s.val.length ≠ 0 := by
      intro h'; apply h; scalar_tac
    step as ⟨ i1, hi1 ⟩
    step as ⟨ t, ht ⟩
    rename_i hx
    have hi : i1.val = s.val.length - 1 := by scalar_tac
    rw [hx, List.getLast?_eq_getElem?]
    simp [hi]

theorem arrivals_at_spec {L : Type} (carried : core.option.Option L) (completed : Slice L)
    (message : L) :
    tree.tree.arrivals_at carried completed message ⦃ r =>
      r = match carried with
        | .Some x => x
        | .None => completed.val.getLast?.getD message ⦄ := by
  unfold tree.tree.arrivals_at
  match carried with
  | .some x => simp [WP.spec_ok]
  | .none =>
    step with slice_last_spec as ⟨ o, ho ⟩
    revert ho; cases o <;> intro ho <;> simp [WP.spec_ok, ← ho]

/-- `lower_width` with no precomputed lower layers returns the message length
(the only call `commit_direct` makes). -/
theorem lower_width_empty_spec {B AK HK L : Type} {N : Std.Usize}
    (inst : core_1.layer_backend.LayerBackend B AK HK L N) (backend : B)
    (lower : Slice L) (flags : Slice Bool) (shape : Slice (Std.Usize × Std.Usize))
    (message_len : Std.Usize) (hlower : lower.val = []) :
    tree.commit.lower_width inst backend lower flags shape message_len ⦃ r =>
      r = .Ok message_len ⦄ := by
  unfold tree.commit.lower_width tree.commit.lower_width_loop
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok]
  apply loop.spec_decr_nat (fun _ => 0) (fun p => p = (message_len, 0#usize))
  · rintro ⟨w, d⟩ hinv
    simp only [Prod.mk.injEq] at hinv
    obtain ⟨hw, hd⟩ := hinv
    unfold tree.commit.lower_width_loop.body
    have h0 : ¬ (d < Slice.len lower) := by
      have : (Slice.len lower).val = 0 := by simp [Slice.len, hlower]
      scalar_tac
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok]
    split
    · exact absurd ‹_› h0
    · simp [WP.spec_ok, hw]
  · rfl

theorem from_bool_spec (b : Bool) :
    core.Usize.Insts.CoreConvertFromBool.from b ⦃ r => r.val = if b then 1 else 0 ⦄ := by
  unfold core.Usize.Insts.CoreConvertFromBool.from
  match b with
  | true => simp [WP.spec_ok]
  | false => simp [WP.spec_ok]

/-- `hash_levels` with no carries, starting with no precomputed layers. -/
theorem hash_levels_spec {B AK HK L : Type} {N : Std.Usize}
    (inst : core_1.layer_backend.LayerBackend B AK HK L N) (backend : B)
    (levels : Slice (AK × HK)) (arities : Slice Std.Usize) (pfx : Array Std.U8 N)
    (message : L) (message_len : Std.Usize) (flags : Slice Bool) (layers : alloc.vec.Vec L)
    (hashRange : AK → HK → L → Nat → core_1.separator.Separator N → L)
    (len : L → Std.Usize) (sepAt : Nat → core_1.separator.Separator N)
    (hlayers : layers.val = [])
    (harities_len : arities.val.length = levels.val.length)
    (hflags_len : flags.val.length = levels.val.length)
    (hflags : ∀ b ∈ flags.val, b = false)
    (harity : ∀ a ∈ arities.val, 1 ≤ a.val)
    (hlen : ∀ x, inst.layer_len backend x = ok (len x))
    (hsep : ∀ l : Std.Usize, l.val < levels.val.length →
      core_1.separator.Separator.for_layer pfx message_len (UScalar.cast .U16 l) =
        ok (sepAt l.val))
    (hhash : ∀ (l : Nat) (hl : l < levels.val.length) (x : L) (w : Std.Usize), len x = w →
      inst.adapt_and_hash_range backend levels.val[l].1 levels.val[l].2 x
          { start := 0#usize, «end» := w } (sepAt l) =
        ok (hashRange levels.val[l].1 levels.val[l].2 x w.val (sepAt l)))
    (hout : ∀ (l : Nat) (hl : l < levels.val.length) (x : L) (w : Std.Usize), len x = w →
      (len (hashRange levels.val[l].1 levels.val[l].2 x w.val (sepAt l))).val =
        spec.ceilDiv w.val (arities.val[l]'(by omega)).val)
    (hmsg : len message = message_len) :
    tree.commit.hash_levels inst backend levels arities pfx message message_len flags
        message_len layers ⦃ r =>
      ∃ v, r = .Ok v ∧
        v.val = spec.hashLevels hashRange sepAt levels.val arities.val message
          message_len.val ⦄ := by
  unfold tree.commit.hash_levels tree.commit.hash_levels_loop
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, alloc.vec.Vec.len,
    rust_primitives.sequence.seq_len, bind_tc_ok]
  have hl0 : (Slice.len layers).val = 0 := by simp [Slice.len, hlayers]
  step as ⟨ lv0, hlv0 ⟩
  let full := spec.hashLevels hashRange sepAt levels.val arities.val message message_len.val
  apply loop.spec_decr_nat
    (fun p : Std.Usize × alloc.vec.Vec L × core.option.Option L × Std.Usize => p.2.2.2.val)
    (fun p => p.2.2.1 = none ∧ p.2.2.2.val ≤ levels.val.length ∧
      p.2.1.val.length + p.2.2.2.val = levels.val.length ∧
      len (p.2.1.val.getLast?.getD message) = p.1 ∧
      p.2.1.val ++ spec.hashLevelsFrom hashRange sepAt levels.val arities.val p.2.2.2.val
        (p.2.1.val.getLast?.getD message) p.1.val = full)
  · rintro ⟨w, ls, c, lv⟩ ⟨hc, hlv, hls, hprev, hacc⟩
    simp only at hc hlv hls hprev hacc
    match c, hc with
    | none, _ =>
    unfold tree.commit.hash_levels_loop.body
    split
    · rename_i hpos
      simp only [gt_iff_lt] at hpos
      simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
        rust_primitives.sequence.seq_to_slice, lift, bind_tc_ok]
      step as ⟨ l1, hl1 ⟩
      have hl1lt : l1.val < levels.val.length := by scalar_tac
      step with arrivals_at_spec as ⟨ arr, harr ⟩
      step as ⟨ hb1, p, hp ⟩
      obtain ⟨a, h⟩ := p
      simp only [hsep l1 hl1lt, bind_tc_ok]
      step as ⟨ hb2, ar, har ⟩
      step as ⟨ hb3, cr, hcr ⟩
      have hcrf : cr = false := hflags _ (by rw [hcr]; apply List.getElem_mem)
      have har1 : 1 ≤ ar.val := harity _ (by rw [har]; apply List.getElem_mem)
      simp only [hcrf, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
      step as ⟨ rem, hrem ⟩
      have hlv_eq : lv.val = l1.val + 1 := by scalar_tac
      have hprev' : len arr = w := by rw [harr]; exact hprev
      have hh := hhash l1.val hl1lt arr w hprev'
      have ho := hout l1.val hl1lt arr w hprev'
      simp only [← hp, ← har] at hh ho
      simp only [hh, bind_tc_ok]
      step as ⟨ q, hq ⟩
      step as ⟨ r2, hr2 ⟩
      step with from_bool_spec as ⟨ i3, hi3 ⟩
      have hle : q.val + i3.val ≤ w.val := by
        rw [hi3, hq]
        split
        · rename_i hne
          have hr0 : r2.val ≠ 0 := by
            intro h0; simp only [bne_iff_ne, ne_eq] at hne; apply hne
            apply UScalar.eq_of_val_eq; simp [h0]
          have har2 : 2 ≤ ar.val := by
            rcases Nat.lt_or_ge ar.val 2 with h2 | h2
            · exfalso; apply hr0; rw [hr2]; have : ar.val = 1 := by omega
              rw [this, Nat.mod_one]
            · exact h2
          have := Nat.div_add_mod w.val ar.val
          have : w.val / ar.val * 1 < w.val / ar.val * ar.val + w.val % ar.val := by
            rw [hr2] at hr0
            have : w.val / ar.val * 1 ≤ w.val / ar.val * ar.val :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          rw [Nat.mul_comm (w.val / ar.val) ar.val] at this
          omega
        · simpa using Nat.div_le_self w.val ar.val
      step as ⟨ pc, hpc ⟩
      simp only [hlen, bind_tc_ok]
      have hpc_eq : len (hashRange a h arr w.val (sepAt l1.val)) = pc := by
        apply UScalar.eq_of_val_eq
        rw [ho, hpc, hi3, hq, spec.ceilDiv]
        congr 1
        by_cases hz : w.val % ar.val = 0
        · have h0 : r2 = 0#usize := by apply UScalar.eq_of_val_eq; rw [hr2, hz]; rfl
          simp only [h0, bne_self_eq_false, Bool.false_eq_true, if_false, if_pos hz]
        · have h0 : r2 ≠ 0#usize := by intro h0; apply hz; rw [← hr2, h0]; rfl
          rw [if_neg hz, if_pos (by simpa using h0)]
      simp only [hpc_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hpush : (ls.val ++ [hashRange a h arr w.val (sepAt l1.val)]).length ≤ Usize.max := by
        have := levels.property
        rw [List.length_append, List.length_singleton]; omega
      simp only [alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hpush, ↓reduceDIte,
        bind_tc_ok]
      step as ⟨ w', hw' ⟩
      have hw'v : w'.val = spec.ceilDiv w.val ar.val := by rw [hw', ← ho, hpc_eq]; simp
      have hlast : (ls.val ++ [hashRange a h arr w.val (sepAt l1.val)]).getLast?.getD message =
          hashRange a h arr w.val (sepAt l1.val) := by simp
      rw [hlast]
      refine ⟨by omega, by simp; omega, ?_, ?_, by omega⟩
      · apply UScalar.eq_of_val_eq; rw [hw'v, ho]
      · rw [← hacc, hlv_eq, ← harr, hw'v]
        simp only [spec.hashLevelsFrom, List.getElem?_eq_getElem hl1lt,
          List.getElem?_eq_getElem (show l1.val < arities.val.length by omega), ← hp, ← har]
        simp
    · rename_i hz
      simp only [WP.spec_ok]
      refine ⟨ls, rfl, ?_⟩
      have : lv.val = 0 := by scalar_tac
      simp only [full] at hacc
      rw [← hacc, this]
      simp [spec.hashLevelsFrom]
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp [hlayers, hlv0, Slice.len, hmsg, full,
      spec.hashLevels]

/-- `commit_direct` (through `commit_above` with no lower layers) in the
no-carry case: the trapdoor layers are `spec.hashLevels` over the message,
bottom first, and the commitment is the `TryFrom` image of the last (top) layer.

Hypotheses and where they are meant to be discharged:
* `hlen`, `hhash`, `hout`: the concrete layer backend (SHA-256 collection).
* `hsep`: `Separator.lean` (`Separator::for_layer` succeeds).
* `hplace`, `hflags`, `hflags_len`: `Placement.lean` (placement for a
  power-of-two message gives all-false flags, one per level).
* `hshape`: `Shape.lean` (`Tree::shape` returns; its value is unused here).
* `harities_len`, `harity`, `hD`: the concrete tree configuration (`Level.lean`).
* `htop`: the concrete backend's `Clone` and the `Cap: TryFrom<Layer>` instance,
  for the top layer only. -/
theorem commit_direct_spec {B Leaf P Cap AK HK L E : Type} {N : Std.Usize}
    (inst : core_1.layer_backend.LayerBackend B AK HK L N)
    (pinst : core_1.placement.PlacementOracle P)
    (tinst : core.convert.TryFrom Cap L E)
    (self : tree.tree.Tree B Leaf P AK HK L N) (message : L)
    (flags : alloc.vec.Vec Bool) (shape : alloc.vec.Vec (Std.Usize × Std.Usize))
    (hashRange : AK → HK → L → Nat → core_1.separator.Separator N → L)
    (len : L → Std.Usize) (sepAt : Nat → core_1.separator.Separator N) (cap : Cap)
    (hD : 0 < self.floorplan.levels.val.length)
    (harities_len : self.arities.val.length = self.floorplan.levels.val.length)
    (hflags_len : flags.val.length = self.floorplan.levels.val.length)
    (hflags : ∀ b ∈ flags.val, b = false)
    (harity : ∀ a ∈ self.arities.val, 1 ≤ a.val)
    (hlen : ∀ x, inst.layer_len self.layer_backend x = ok (len x))
    (hplace : tree.tree.Tree.placement_for inst pinst self (len message) = ok (some flags))
    (hshape : tree.tree.Tree.shape inst pinst self flags (len message) = ok shape)
    (hsep : ∀ l : Std.Usize, l.val < self.floorplan.levels.val.length →
      core_1.separator.Separator.for_layer self.separator_prefix (len message)
        (UScalar.cast .U16 l) = ok (sepAt l.val))
    (hhash : ∀ (l : Nat) (hl : l < self.floorplan.levels.val.length) (x : L) (w : Std.Usize),
      len x = w →
      inst.adapt_and_hash_range self.layer_backend self.floorplan.levels.val[l].1
          self.floorplan.levels.val[l].2 x { start := 0#usize, «end» := w } (sepAt l) =
        ok (hashRange self.floorplan.levels.val[l].1 self.floorplan.levels.val[l].2 x w.val
          (sepAt l)))
    (hout : ∀ (l : Nat) (hl : l < self.floorplan.levels.val.length) (x : L) (w : Std.Usize),
      len x = w →
      (len (hashRange self.floorplan.levels.val[l].1 self.floorplan.levels.val[l].2 x w.val
          (sepAt l))).val =
        spec.ceilDiv w.val (self.arities.val[l]'(by omega)).val)
    (htop : ∀ top, (spec.hashLevels hashRange sepAt self.floorplan.levels.val self.arities.val
        message (len message).val).getLast? = some top →
      inst.corecloneCloneInst.clone top = ok top ∧ tinst.try_from top = ok (.Ok cap)) :
    tree.commit.Tree.commit_direct inst pinst tinst self message ⦃ r =>
      ∃ out, r = .Ok out ∧
        out.trapdoor.layers.val = spec.hashLevels hashRange sepAt self.floorplan.levels.val
          self.arities.val message (len message).val ∧
        out.commitment = cap ∧ out.trapdoor.salts.val = [] ⦄ := by
  unfold tree.commit.Tree.commit_direct tree.commit.Tree.commit_above
  simp only [alloc.vec.Vec.new, rust_primitives.sequence.seq_empty, bind_tc_ok, hlen, hplace,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core_1.floorplan.Floorplan.depth, alloc.vec.Vec.len, rust_primitives.sequence.seq_len]
  have hnew : (Slice.new L).val = [] := rfl
  have hnot : ¬ ((Slice.new L).len > Slice.len self.floorplan.levels) := by
    have : (Slice.new L).len.val = 0 := by simp [Slice.len, hnew]
    scalar_tac
  simp only [hnot, ↓reduceIte, alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice, bind_tc_ok, hshape]
  step with lower_width_empty_spec as ⟨ r1, hr1 ⟩
  simp only [hr1, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, rust_primitives.sequence.seq_empty,
    alloc.vec.Vec.append, rust_primitives.sequence.seq_concat, bind_tc_ok,
    core_1.floorplan.Floorplan.impl.levels, alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice]
  have hcat : ((Slice.new L).val ++ (Slice.new L).val).length ≤ Usize.max := by
    rw [hnew]; simp
  simp only [hcat, ↓reduceDIte, bind_tc_ok]
  step with hash_levels_spec (hashRange := hashRange) (len := len) (sepAt := sepAt)
    as ⟨ r2, v, hr2, hv ⟩
  have hlen2 : r2.val.length = self.floorplan.levels.val.length := by
    rw [hv, spec.hashLevels]
    exact spec.hashLevelsFrom_length _ _ _ _ _ _ _ le_rfl (by omega)
  have hne : r2.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : r2.val.getLast? = some (r2.val.getLast hne) := List.getLast?_eq_some_getLast hne
  obtain ⟨hcl, htry⟩ := htop (r2.val.getLast hne) (by rw [← hv]; exact hlast)
  simp only [hr2, bind_tc_ok]
  step with slice_last_spec as ⟨ o1, ho1 ⟩
  simp only [ho1, hlast, bind_tc_ok, hcl, htry, core.result.Result.map_err]
  simp only [WP.spec_ok]
  exact ⟨_, rfl, hv, rfl, rfl⟩

end ark_mc.commitloop
