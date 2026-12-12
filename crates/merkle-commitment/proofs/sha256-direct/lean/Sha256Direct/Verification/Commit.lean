import Sha256Direct.Extraction
import Sha256Direct.Verification.CommitLoop
import Sha256Direct.Verification.Placement
import Sha256Direct.Verification.Shape
import Sha256Direct.Verification.Separator
import Sha256Direct.Verification.Level
import Sha256Direct.Verification.CommitSpec
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.unusedSimpArgs false

/-! # Stage 3: `extraction::direct::commit` computes the Merkle commitment

Family F: every floorplan level is `(Identity, binary)` (the arity-2 SHA-256
node `Sha256Node<2, 147>`), `d ≥ 1` levels, a message of `2^d` digests, cap
width at least 1. Main theorem: `commit_proof.commit_spec`.

1. `config_tree_spec`: `Sha256Config::tree` (through `Tree::direct`,
   `is_well_formed_tree`, `direct_levels`) succeeds with arities `[2; d]`.
2. `adapt_binary_eq`, `layer_len_spec`: the concrete backend on a whole layer
   is the pure `hashRange` (from `hash_layer_hashes_vertices`, `H = sha256Bytes`).
3. `tree_commit_direct_spec`: discharges the hypotheses of
   `commit_direct_spec_bounded`, whose `hhash`/`hout` are required only for
   widths `≤ len message` (unguarded ones would be false for this backend: it
   overflows on layers of length near `usize::MAX`).
4. `commit_spec.*`: the pure spec copied from the sha256-arity2 project;
   `production_layout_nodeInput`, `vertexInput_eq_nodeInput`,
   `hashDigests_eq_level`, `hashLevelsFrom_eq_up`: agreement with it.
5. `commit_spec`: the composition. -/


namespace ark_mc.commit_proof

open hashers.sha256_byte_layout.collection in
theorem checked_output_ok (a : AdapterKey) (h : HasherKey) (arr : Layer) (c : Bool) :
    ∃ nx, checked_output a h arr c = ok (.Some nx) := by
  cases h <;> cases arr <;> cases c <;>
    simp [checked_output, core.convert.Into.Blanket, core.convert.Into.Blanket.into, alloc.vec.Vec.new, rust_primitives.sequence.seq_empty, Layer.as_layer_ref,
      LayerRef.Insts.CoreConvertFromSharedALayer.from,
      SliceArrayU832.Insts.Ark_mcHashersSha256_byte_layoutCollectionLayerInput.borrow_layer,
      core.option.Option.is_some, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      Layer.Insts.CoreConvertFromVecArrayU832.from, alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
      alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice, bind_ok] <;>
    (erw [bind_ok, bind_ok]; exact ⟨_, rfl⟩)

open hashers.sha256_byte_layout.collection in
/-- The well-formedness loop of the SHA-256 collection never finds an error:
`checked_output` always returns `Some` (every hasher key accepts digest
layers). Needs `place` to succeed at every level it is asked about. -/
theorem iwft_loop_spec {P : Type} (pinst : core_1.placement.PlacementOracle P)
    (fp : core_1.floorplan.Floorplan AdapterKey HasherKey) (pl : P) (n : Nat)
    (hn : fp.levels.val.length = n)
    (hplace : ∀ i : Std.Usize, i.val < n → ∃ b, pinst.place pl i = ok b)
    (arr : Layer) (level : Std.Usize) (hl : level.val ≤ n) :
    Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.is_well_formed_tree_loop
      pinst fp pl arr level .None ⦃ r => r = .None ⦄ := by
  unfold Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.is_well_formed_tree_loop
  apply loop.spec_decr_nat (fun p : Layer × Std.Usize × core.option.Option Std.Usize => p.2.1.val)
    (fun p => p.2.2 = .None ∧ p.2.1.val ≤ n)
  · rintro ⟨a, l, e⟩ ⟨he, hl'⟩
    simp only at he hl'
    match e, he with
    | .None, _ =>
    unfold Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.is_well_formed_tree_loop.body
    simp only [core.option.Option.is_none, core_1.floorplan.Floorplan.impl.levels, bind_tc_ok]
    split
    · rename_i hpos
      simp only [core.option.Option.is_some, bind_ok, decide_true, ite_true]
      step as ⟨ l1, hl1 ⟩
      simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
        rust_primitives.sequence.seq_to_slice, bind_tc_ok]
      erw [bind_ok]
      have hlt : l1.val < fp.levels.val.length := by scalar_tac
      have hidx : Slice.index_usize (fp.levels : Slice _) l1 = ok (fp.levels.val[l1.val]) := by
        simp only [Slice.index_usize]; erw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt]
      erw [hidx, bind_ok]
      generalize fp.levels.val[l1.val] = p
      obtain ⟨ak, hk⟩ := p
      have hpl : pinst.place pl l1 ⦃ _ => True ⦄ := by
        obtain ⟨b, hb⟩ := hplace l1 (by scalar_tac)
        rw [hb, Aeneas.Std.WP.spec_ok]; trivial
      step with hpl as ⟨ b ⟩
      obtain ⟨nx, hnx⟩ := checked_output_ok ak hk a b
      rw [hnx]; erw [bind_ok]
      refine (Aeneas.Std.WP.spec_ok _).mpr ⟨rfl, by scalar_tac, by scalar_tac⟩
    · simp [Aeneas.Std.WP.spec_ok]
  · exact ⟨rfl, hl⟩

open hashers.sha256_byte_layout.collection in
/-- `is_well_formed_tree` of the SHA-256 collection accepts every non-empty
floorplan (for a placement whose `place` succeeds on each level). -/
theorem iwft_spec {P : Type} (pinst : core_1.placement.PlacementOracle P) (c : Collection)
    (fp : core_1.floorplan.Floorplan AdapterKey HasherKey) (pl : P) (arr : Layer)
    (hne : fp.levels.val ≠ [])
    (hplace : ∀ i : Std.Usize, i.val < fp.levels.val.length → ∃ b, pinst.place pl i = ok b) :
    Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.is_well_formed_tree
      pinst c fp pl arr ⦃ r => r = .Ok () ⦄ := by
  unfold Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.is_well_formed_tree
  simp only [core_1.floorplan.Floorplan.is_empty, core_1.floorplan.Floorplan.depth,
    alloc.vec.Vec.is_empty, alloc.vec.Vec.len, rust_primitives.sequence.seq_len, bind_tc_ok]
  have h0 : ¬ (Slice.len fp.levels = 0#usize) := by
    intro h; apply hne
    have := congrArg UScalar.val h
    simp [Slice.len] at this; exact this
  erw [bind_ok, bind_ok]
  rw [decide_eq_false h0]
  simp only [Bool.false_eq_true, ite_false]
  erw [bind_ok]
  step with iwft_loop_spec pinst fp pl _ rfl hplace arr (Slice.len fp.levels) (by scalar_tac) as ⟨ e, he ⟩
  subst he
  exact (Aeneas.Std.WP.spec_ok _).mpr rfl

theorem vec_index_usize_eq {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) v i = ok (v.val[i.val]) := by
  have h' : (v.val)[i.val]? = some v.val[i.val] := List.getElem?_eq_getElem h
  have h'' : i < Slice.len (v : Slice T) := by simp [Slice.len]; scalar_tac
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndex.index alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref
    alloc.vec.Vec.as_slice rust_primitives.sequence.seq_to_slice
  erw [bind_ok]
  simp [core.Slice.Insts.CoreOpsIndexIndex.index, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.index,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get, rust_primitives.slice.slice_length,
    rust_primitives.slice.slice_index, Slice.index_usize, h, h', h'', bind_ok, Slice.getElem?_Usize_eq]
  erw [Slice.getElem?_Usize_eq, h']

theorem vec_push_spec {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Std.Usize.max) :
    alloc.vec.Vec.push v x ⦃ r => r.val = v.val ++ [x] ⦄ := by
  have h' : (v.val ++ [x]).length ≤ Std.Usize.max := by simp; omega
  rw [vec_push_eq _ _ h']
  exact (Aeneas.Std.WP.spec_ok _).mpr (by simp [Slice.from_val])

open hashers.sha256_byte_layout.collection in
theorem floorplan_arity_binary (c : Collection)
    (fp : core_1.floorplan.Floorplan AdapterKey HasherKey) (level : Std.Usize)
    (hl : level.val < fp.levels.val.length) (hb : (fp.levels.val[level.val]).2 = .binary) :
    core_1.floorplan.Floorplan.arity AdapterKey.Insts.CoreMarkerCopy HasherKey.Insts.CoreMarkerCopy
      Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83 fp c level =
      ok 2#usize := by
  unfold core_1.floorplan.Floorplan.arity
  rw [vec_index_usize_eq _ _ hl]
  generalize fp.levels.val[level.val] = p at hb ⊢
  obtain ⟨a, t⟩ := p
  simp only at hb
  subst hb
  erw [bind_ok]
  rfl

open hashers.sha256_byte_layout.collection in
/-- `promotable_levels` of the SHA-256 collection returns one flag per level
(their values are not needed). -/
theorem promotable_levels_spec (c : Collection)
    (fp : core_1.floorplan.Floorplan AdapterKey HasherKey) (arr : Layer) :
    Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.promotable_levels
      c fp arr ⦃ r => r.val.length = fp.levels.val.length ⦄ := by
  unfold Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.promotable_levels
    Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.promotable_levels_loop
  simp only [core_1.floorplan.Floorplan.depth, alloc.vec.Vec.len, rust_primitives.sequence.seq_len,
    bind_tc_ok]
  erw [bind_ok]
  step with from_elem_false_spec as ⟨ v, hv ⟩
  apply loop.spec_decr_nat
    (fun p : Layer × alloc.vec.Vec Bool × Std.Usize × Bool => p.2.2.1.val)
    (fun p => p.2.1.val.length = fp.levels.val.length ∧ p.2.2.1.val ≤ fp.levels.val.length)
  · rintro ⟨a, pr, l, w⟩ ⟨hpr, hl⟩
    simp only at hpr hl
    unfold Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.promotable_levels_loop.body
    split
    · split
      · step as ⟨ l1, hl1 ⟩
        simp only [core_1.floorplan.Floorplan.impl.levels, alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
          alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice, bind_tc_ok]
        erw [bind_ok]
        have hlt : l1.val < fp.levels.val.length := by scalar_tac
        have hidx : Slice.index_usize (fp.levels : Slice _) l1 = ok (fp.levels.val[l1.val]) := by
          simp only [Slice.index_usize]; erw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt]
        erw [hidx, bind_ok]
        generalize fp.levels.val[l1.val] = p
        obtain ⟨ak, hk⟩ := p
        obtain ⟨nx, hnx⟩ := checked_output_ok ak hk a true
        have hco : checked_output ak hk a true ⦃ r => r = .Some nx ⦄ := by
          rw [hnx, Aeneas.Std.WP.spec_ok]
        step with hco as ⟨ o, ho ⟩
        subst ho
        try simp only
        rw [vec_index_mut_usize_eq pr l1 (by omega)]
        generalize hP : ((pr.val[l1.val], fun x => Slice.set pr l1 x) :
          Bool × (Bool → alloc.vec.Vec Bool)) = P
        rcases P with ⟨t, back⟩
        have hback := (Prod.mk.inj hP).2
        clear hP
        erw [bind_ok, uncurry_apply_pair]
        have hpr2 : (back true).val.length = fp.levels.val.length := by
          rw [← hback]; erw [Slice.set_val_eq]; simp [hpr]
        generalize back true = pr2 at hpr2 ⊢
        refine (Aeneas.Std.WP.spec_ok _).mpr ⟨hpr2, by scalar_tac, by scalar_tac⟩
      · simpa [Aeneas.Std.WP.spec_ok] using hpr
    · simpa [Aeneas.Std.WP.spec_ok] using hpr
  · exact ⟨by simp [hv], by simp [Slice.len]⟩

open hashers.sha256_byte_layout.collection in
/-- `level_shapes` for a floorplan of `d` arity-2 SHA-256 levels and `d`
promotion flags: arities `[2; d]`, one carry flag per level, and no
message-length limit. -/
theorem level_shapes_spec (c : Collection)
    (fp : core_1.floorplan.Floorplan AdapterKey HasherKey) (d : Nat)
    (hfp : fp.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (pr : Slice Bool) (hpr : pr.val.length = d) :
    tree.tree.level_shapes
      Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83 c fp pr ⦃ r =>
      r.1.val = List.replicate d 2#usize ∧ r.2.1.val.length = d ∧
      r.2.2 = core.num.Usize.MAX ⦄ := by
  have hlen : fp.levels.val.length = d := by simp [hfp]
  have hdmax : d ≤ Std.Usize.max := by have := fp.levels.property; omega
  unfold tree.tree.level_shapes tree.tree.level_shapes_loop
  simp only [core_1.floorplan.Floorplan.depth, alloc.vec.Vec.len, rust_primitives.sequence.seq_len,
    alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, rust_primitives.sequence.seq_empty, bind_tc_ok]
  have hD : (Slice.len fp.levels).val = d := by simp [Slice.len, hlen]
  generalize Slice.len fp.levels = S at *
  repeat erw [bind_ok]
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec Std.Usize × alloc.vec.Vec Bool × Std.Usize × Std.Usize =>
      d - p.2.2.2.val)
    (fun p => p.2.2.1 = core.num.Usize.MAX ∧ p.1.val = List.replicate p.2.2.2.val 2#usize ∧
      p.2.1.val.length = p.2.2.2.val ∧ p.2.2.2.val ≤ d)
  · rintro ⟨ar, ca, mm, lv⟩ ⟨hmm, har, hca, hlv⟩
    simp only at hmm har hca hlv
    subst hmm
    unfold tree.tree.level_shapes_loop.body
    split
    · rename_i hlt
      have hlt' : lv.val < d := by scalar_tac
      rw [floorplan_arity_binary c fp lv (by omega) (by simp [hfp])]
      simp only [bind_tc_ok]
      step with vec_push_spec as ⟨ ar1, har1 ⟩
      have hget : (fp.levels.val)[lv.val]? = some (AdapterKey.Identity, HasherKey.binary) := by
        rw [List.getElem?_eq_getElem (by omega)]; simp [hfp]
      simp only [core_1.floorplan.Floorplan.impl.levels, alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
        alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice, bind_tc_ok, Slice.index_usize]
      erw [bind_ok]
      erw [Slice.getElem?_Usize_eq, hget]
      simp only [Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.max_message_len,
        hashers.sha256_byte_layout.Sha256Node.Insts.Ark_mcCore_1HasherInternalLayerHasherSliceArrayU832VecArrayU83283.max_message_len,
        bind_tc_ok]
      erw [bind_ok]
      step with ark_mc.level_spec.min_usize_spec as ⟨ mm1, hmm1 ⟩
      have hmm : mm1 = core.num.Usize.MAX := by
        apply UScalar.eq_of_val_eq; simpa using hmm1
      subst hmm
      split
      · have hpl : lv.val < pr.val.length := by omega
        erw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hpl]
        simp only [bind_tc_ok]
        erw [bind_ok]
        step with vec_push_spec as ⟨ ca1, hca1 ⟩
        step as ⟨ lv1, hlv1 ⟩
        refine ⟨?_, ?_, by omega, by omega⟩
        · rw [har1, har, hlv1, List.replicate_succ']
        · simp [hca1, hca, hlv1]
      · step with vec_push_spec as ⟨ ca1, hca1 ⟩
        step as ⟨ lv1, hlv1 ⟩
        refine ⟨?_, ?_, by omega, by omega⟩
        · rw [har1, har, hlv1, List.replicate_succ']
        · simp [hca1, hca, hlv1]
    · simp only [Aeneas.Std.WP.spec_ok]
      have : lv.val = d := by scalar_tac
      exact ⟨by rw [har, this], by rw [hca, this], trivial⟩
  · simp [Slice.new_val]

open hashers.sha256_byte_layout.collection in
/-- `direct_levels` for a floorplan of `d` arity-2 SHA-256 levels: arities
`[2; d]`, and one carry flag per level (their values are not needed). -/
theorem direct_levels_spec (c : Collection)
    (fp : core_1.floorplan.Floorplan AdapterKey HasherKey) (d : Nat)
    (hfp : fp.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary)) :
    tree.tree.direct_levels
      Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83
      (alloc.vec.Vec.Insts.CoreDefaultDefault (Array Std.U8 32#usize))
      (core.convert.Into.Blanket Layer.Insts.CoreConvertFromVecArrayU832) c fp ⦃ r =>
      r.1.val = List.replicate d 2#usize ∧ r.2.1.val.length = d ∧
      r.2.2 = core.num.Usize.MAX ⦄ := by
  have hlen : fp.levels.val.length = d := by simp [hfp]
  unfold tree.tree.direct_levels
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, alloc.vec.Vec.new,
    rust_primitives.sequence.seq_empty, core.convert.Into.Blanket.into,
    Layer.Insts.CoreConvertFromVecArrayU832.from, bind_tc_ok]
  repeat erw [bind_ok]
  step with promotable_levels_spec as ⟨ pr, hpr ⟩
  simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, bind_tc_ok]
  erw [bind_ok]
  exact level_shapes_spec c fp d hfp _ (by simp [hpr, hlen])

open hashers.sha256_byte_layout.collection in
/-- Step 1. `Sha256Config::tree` for a floorplan of `d ≥ 1` arity-2 SHA-256
levels: it succeeds, with arities `[2; d]`, `d` carry flags, the config's cap
width, floorplan and collection, and the separator prefix
`pid ‖ sid ‖ 0^19`. -/
theorem config_tree_spec (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat)
    (hd : 1 ≤ d) (hd16 : d < 65535)
    (hfp : config.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary)) :
    hashers.sha256_byte_layout.Sha256Config.tree config ⦃ r => ∃ t, r = .Ok t ∧
      t.arities.val = List.replicate d 2#usize ∧ t.carry_allowed.val.length = d ∧
      t.cap_width = config.cap_width ∧ t.floorplan = config.floorplan ∧
      t.layer_backend = config.collection ∧
      t.separator_prefix.val =
        config.protocol_id.val ++ config.session_id.val ++ List.replicate 19 0#u8 ∧
      t.max_message_len.val = Std.Usize.max ⦄ := by
  unfold hashers.sha256_byte_layout.Sha256Config.tree
  step with prefix_spec 83#usize config.protocol_id config.session_id (by scalar_tac) as ⟨ o, ho ⟩
  rcases o with _ | b
  · exact absurd (by simp) ho
  obtain ⟨-, hb⟩ := ho
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_tc_ok, bind_ok]
  unfold tree.tree.TreeABDirectLeafLayerPlacementClause0_AdapterKeyClause0_HasherKeyClause0_LayerN.direct
  have hne : config.floorplan.levels.val ≠ [] := by
    rw [hfp]; intro h; have := congrArg List.length h; simp at this; omega
  have h0 : ¬ (Slice.len config.floorplan.levels = 0#usize) := by
    intro h; apply hne
    have := congrArg UScalar.val h
    simp only [Slice.len] at this
    exact List.eq_nil_of_length_eq_zero (by simpa using this)
  simp only [core_1.floorplan.Floorplan.is_empty, alloc.vec.Vec.is_empty,
    rust_primitives.sequence.seq_len, bind_tc_ok, bind_ok,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, alloc.vec.Vec.new,
    rust_primitives.sequence.seq_empty, core.convert.Into.Blanket.into,
    Layer.Insts.CoreConvertFromVecArrayU832.from]
  rw [decide_eq_false h0]
  simp only [Bool.false_eq_true, ite_false]
  have hlen : config.floorplan.levels.val.length = d := by simp [hfp]
  simp only [core_1.floorplan.Floorplan.depth, alloc.vec.Vec.len, rust_primitives.sequence.seq_len,
    bind_tc_ok]
  erw [bind_ok]
  have hcast : (UScalar.cast .Usize core.num.U16.MAX).val = 65535 := by
    simp only [UScalar.cast_val_eq, core.num.U16.MAX]
    rcases System.Platform.numBits_eq with h | h <;> simp [U16.max, U16.rMax, h]
  simp only [lift, bind_tc_ok]
  erw [bind_ok]
  have hdepth : ¬ (Slice.len config.floorplan.levels ≥ UScalar.cast .Usize core.num.U16.MAX) := by
    intro h
    have := (UScalar.le_equiv _ _).mp h
    have hL : (Slice.len config.floorplan.levels).val = d := by simp [Slice.len, hlen]
    rw [hL, hcast] at this
    omega
  simp only [hdepth, ite_false]
  repeat erw [bind_ok]
  have hpl : ∀ i : Std.Usize, i.val < config.floorplan.levels.val.length → ∃ b,
      core_1.placement.MinHashes.Insts.Ark_mcCore_1PlacementPlacementOracle.place () i = ok b := by
    intro i _
    exact ⟨false, rfl⟩
  erw [ark_mc.level_spec.eq_ok_of_spec (iwft_spec _ config.collection config.floorplan () _ hne hpl), bind_ok]
  dsimp only
  step with direct_levels_spec _ _ d hfp as ⟨ ar, ca, mm, har, hca, hmm ⟩
  simp only [core_1.leaf_layer.DirectLeafLayer.new, bind_tc_ok, bind_ok]
  erw [bind_ok]
  exact (Aeneas.Std.WP.spec_ok _).mpr
    ⟨_, rfl, har, hca, rfl, rfl, rfl, hb, by simp [hmm, core.num.Usize.MAX]⟩

open ark_mc.commitloop

/-- `hash_levels` with no carries: `hhash` and `hout` are required only for
widths `w ≤ message_len` (the widths the loop reaches, since every arity is at
least 1). The concrete SHA-256 backend panics on layers of length close to
`usize::MAX` (`v·ARITY + ARITY` overflows), so the unguarded hypotheses are
false for it. -/
theorem hash_levels_spec_bounded {B AK HK L : Type} {N : Std.Usize}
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
      w.val ≤ message_len.val →
      inst.adapt_and_hash_range backend levels.val[l].1 levels.val[l].2 x
          { start := 0#usize, «end» := w } (sepAt l) =
        ok (hashRange levels.val[l].1 levels.val[l].2 x w.val (sepAt l)))
    (hout : ∀ (l : Nat) (hl : l < levels.val.length) (x : L) (w : Std.Usize), len x = w →
      w.val ≤ message_len.val →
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
    (fun p => p.2.2.1 = none ∧ p.2.2.2.val ≤ levels.val.length ∧ p.1.val ≤ message_len.val ∧
      p.2.1.val.length + p.2.2.2.val = levels.val.length ∧
      len (p.2.1.val.getLast?.getD message) = p.1 ∧
      p.2.1.val ++ spec.hashLevelsFrom hashRange sepAt levels.val arities.val p.2.2.2.val
        (p.2.1.val.getLast?.getD message) p.1.val = full)
  · rintro ⟨w, ls, c, lv⟩ ⟨hc, hlv, hwle, hls, hprev, hacc⟩
    simp only at hc hlv hwle hls hprev hacc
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
      erw [bind_ok]
      obtain ⟨arr, harr_eq, harr⟩ := ark_mc.level_spec.exists_of_spec
        (ark_mc.commitloop.arrivals_at_spec none (ls : Slice L) message)
      erw [harr_eq, bind_ok]
      replace harr : arr = ls.val.getLast?.getD message := harr
      step as ⟨ p, hb1, hp ⟩
      obtain ⟨a, h⟩ := p
      simp only [hsep l1 hl1lt, bind_tc_ok]
      step as ⟨ ar, hb2, har ⟩
      step as ⟨ cr, hb3, hcr ⟩
      have hcrf : cr = false := hflags _ (by rw [hcr]; apply List.getElem_mem)
      have har1 : 1 ≤ ar.val := harity _ (by rw [har]; apply List.getElem_mem)
      simp only [hcrf, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
      step as ⟨ rem, hrem ⟩
      have hlv_eq : lv.val = l1.val + 1 := by scalar_tac
      have hprev' : len arr = w := by rw [harr]; exact hprev
      have hh := hhash l1.val hl1lt arr w hprev' hwle
      have ho := hout l1.val hl1lt arr w hprev' hwle
      simp only [← hp, ← har] at hh ho
      simp only [hh, bind_tc_ok]
      step as ⟨ q, hq ⟩
      step as ⟨ r2, hr2 ⟩
      step with ark_mc.commitloop.from_bool_spec as ⟨ i3, hi3 ⟩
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
      have hbne : (pc != pc) = false := by simp
      erw [bind_ok, hbne, if_neg Bool.false_ne_true, vec_push_eq _ _ hpush, bind_ok]
      step as ⟨ w', hw' ⟩
      simp only [Slice.from_val]
      have hw'v : w'.val = spec.ceilDiv w.val ar.val := by rw [hw', ← ho, hpc_eq]; simp
      have hlast : (ls.val ++ [hashRange a h arr w.val (sepAt l1.val)]).getLast?.getD message =
          hashRange a h arr w.val (sepAt l1.val) := by simp
      rw [hlast]
      refine ⟨by omega, ?_, by simp; omega, ?_, ?_, by omega⟩
      · rw [hw'v, ← ho, hpc_eq]; omega
      · apply UScalar.eq_of_val_eq; rw [hw'v, ho]
      · rw [← hacc, hlv_eq, ← harr, hw'v]
        simp only [spec.hashLevelsFrom, List.getElem?_eq_getElem hl1lt,
          List.getElem?_eq_getElem (show l1.val < arities.val.length by omega), ← hp, ← har]
        simp
    · rename_i hz
      simp only [Aeneas.Std.WP.spec_ok]
      refine ⟨ls, rfl, ?_⟩
      have : lv.val = 0 := by scalar_tac
      simp only [full] at hacc
      rw [← hacc, this]
      simp [spec.hashLevelsFrom]
  · refine ⟨rfl, ?_, le_rfl, ?_, ?_, ?_⟩ <;> simp [hlayers, hlv0, Slice.len, hmsg, full,
      spec.hashLevels]

/-- `commit_direct` with no lower layers; `hhash`, `hout` guarded by
`w ≤ len message` (see `hash_levels_spec_bounded`). `commit_direct` (through
`commit_above` with no lower layers) in the no-carry case: the trapdoor layers are `spec.hashLevels` over the message,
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
theorem commit_direct_spec_bounded {B M P Cap AK HK L E : Type} {N : Std.Usize}
    (inst : core_1.layer_backend.LayerBackend B AK HK L N)
    (pinst : core_1.placement.PlacementOracle P)
    (tinst : core.convert.TryFrom Cap L E)
    (self : tree.tree.Tree B (core_1.leaf_layer.DirectLeafLayer M) P AK HK L N) (message : L)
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
      len x = w → w.val ≤ (len message).val →
      inst.adapt_and_hash_range self.layer_backend self.floorplan.levels.val[l].1
          self.floorplan.levels.val[l].2 x { start := 0#usize, «end» := w } (sepAt l) =
        ok (hashRange self.floorplan.levels.val[l].1 self.floorplan.levels.val[l].2 x w.val
          (sepAt l)))
    (hout : ∀ (l : Nat) (hl : l < self.floorplan.levels.val.length) (x : L) (w : Std.Usize),
      len x = w → w.val ≤ (len message).val →
      (len (hashRange self.floorplan.levels.val[l].1 self.floorplan.levels.val[l].2 x w.val
          (sepAt l))).val =
        spec.ceilDiv w.val (self.arities.val[l]'(by omega)).val)
    (htop : ∀ top, (spec.hashLevels hashRange sepAt self.floorplan.levels.val self.arities.val
        message (len message).val).getLast? = some top →
      inst.corecloneCloneInst.clone top = ok top ∧ tinst.try_from top = ok (.Ok cap)) :
    tree.commit.TreeABDirectLeafLayerPClause0_AdapterKeyClause0_HasherKeyClause0_LayerN.commit_direct inst pinst tinst self message ⦃ r =>
      ∃ out, r = .Ok out ∧
        out.trapdoor.layers.val = spec.hashLevels hashRange sepAt self.floorplan.levels.val
          self.arities.val message (len message).val ∧
        out.commitment = cap ∧ out.trapdoor.salts.val = [] ⦄ := by
  unfold tree.commit.TreeABDirectLeafLayerPClause0_AdapterKeyClause0_HasherKeyClause0_LayerN.commit_direct tree.commit.Tree.commit_above
  simp only [alloc.vec.Vec.new, rust_primitives.sequence.seq_empty, bind_tc_ok, hlen, hplace,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core_1.floorplan.Floorplan.depth, alloc.vec.Vec.len, rust_primitives.sequence.seq_len]
  have hnew : (Slice.new L).val = [] := rfl
  have hnot : ¬ ((Slice.new L).len > Slice.len self.floorplan.levels) := by
    have : (Slice.new L).len.val = 0 := by simp [Slice.len, hnew]
    scalar_tac
  erw [bind_ok (Slice.new L : alloc.vec.Vec L), bind_ok (Slice.new L : alloc.vec.Vec L),
    bind_ok (len message), hplace, bind_ok]
  simp only [bind_ok]
  simp only [hnot, ↓reduceIte, alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice, bind_tc_ok, bind_ok, hshape]
  repeat erw [bind_ok]
  erw [hshape]
  repeat erw [bind_ok]
  erw [ark_mc.level_spec.eq_ok_of_spec (ark_mc.commitloop.lower_width_empty_spec inst self.layer_backend
    (Slice.new L) (flags : Slice Bool) (shape : Slice _) (len message) hnew), bind_ok]
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, rust_primitives.sequence.seq_empty,
    alloc.vec.Vec.append, rust_primitives.sequence.seq_concat, bind_tc_ok, bind_ok,
    core_1.floorplan.Floorplan.impl.levels, alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice]
  have hcat : ((Slice.new L).val ++ (Slice.new L).val).length ≤ Usize.max := by
    rw [hnew]; simp
  repeat erw [bind_ok]
  erw [uncurry_apply_pair]
  repeat erw [bind_ok]
  erw [uncurry_apply_pair]
  repeat erw [bind_ok]
  obtain ⟨r2, hr2eq, v, hr2, hv⟩ := ark_mc.level_spec.exists_of_spec
    (hash_levels_spec_bounded inst self.layer_backend (self.floorplan.levels : Slice _)
      (self.arities : Slice _) self.separator_prefix message (len message) (flags : Slice Bool)
      (Slice.from _ hcat) hashRange len sepAt (by simp [Slice.from_val, hnew]) harities_len hflags_len
      hflags harity hlen hsep hhash hout rfl)
  erw [hr2eq, bind_ok]
  subst hr2
  simp only [bind_ok]
  have hlen2 : v.val.length = self.floorplan.levels.val.length := by
    rw [hv, spec.hashLevels]
    exact spec.hashLevelsFrom_length _ _ _ _ _ _ _ le_rfl (by omega)
  have hne : v.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : v.val.getLast? = some (v.val.getLast hne) := List.getLast?_eq_some_getLast hne
  obtain ⟨hcl, htry⟩ := htop (v.val.getLast hne) (by rw [← hv]; exact hlast)
  repeat erw [bind_ok]
  erw [ark_mc.level_spec.eq_ok_of_spec (ark_mc.commitloop.slice_last_spec (v : Slice L)), bind_ok]
  rw [hlast]
  simp only [bind_ok, hcl, htry, core.result.Result.map_err]
  exact (Aeneas.Std.WP.spec_ok _).mpr ⟨_, rfl, hv, rfl, Slice.new_val _⟩


/-! ## The concrete SHA-256 layer backend (step 2) -/

section backend
open hashers.sha256_byte_layout.collection level_spec

/-- The digests of a layer. -/
def layerVal : Layer → List Digest
  | .Digests v => v.val

/-- The digest vector of a layer (the `Layer → Vec<Digest>` conversion). -/
def layerVec : Layer → alloc.vec.Vec Digest
  | .Digests v => v

/-- `Layer::len`. -/
def layerLen : Layer → Std.Usize
  | .Digests v => Slice.len v

theorem layerVal_length_le (x : Layer) : (layerVal x).length ≤ Std.Usize.max := by
  cases x with | Digests v => exact v.property

/-- The 83 separator bytes `for_node(v, k)` returns: the layer bytes, the
global index of `v` (8 bytes) and the child count `k` (1 byte). -/
def nodeSep (sep : core_1.separator.Separator 83#usize) (v k : Nat) : Array Std.U8 83#usize :=
  Array.from (sep.buf.val.take 74 ++ spec.le 8 (spec.indexVal sep v) ++ spec.le 1 k) (by
    have := sep.buf.property; simp [spec.le_length, this])

/-- One level of `Sha256Node<2, 147>` hashing as a pure function: vertex `v`
hashes `for_node(v, k_v) ‖ children ‖ 0…0` with the extracted SHA-256. -/
def hashDigests (sep : core_1.separator.Separator 83#usize) (xs : List Digest) : List Digest :=
  (List.range ((xs.length + 2 - 1) / 2)).map fun v =>
    sha256Bytes (vertexInput (nodeSep sep v (vertexChildren xs 2 v).length).val xs 2 v)

theorem hashDigests_length (sep : core_1.separator.Separator 83#usize) (xs : List Digest) :
    (hashDigests sep xs).length = (xs.length + 1) / 2 := by
  simp [hashDigests]

/-- `adapt_and_hash_range` on a whole layer, as a pure function (the adapter
and hasher keys are ignored: it is only used with the arity-2 key). -/
def hashRange (_a : AdapterKey) (_h : HasherKey) (x : Layer) (_w : Nat)
    (sep : core_1.separator.Separator 83#usize) : Layer :=
  .Digests (Slice.from (hashDigests sep (layerVal x)) (by
    have := layerVal_length_le x; rw [hashDigests_length]; omega))

theorem layer_len_spec (c : Collection) (x : Layer) :
    Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.layer_len c x =
      ok (layerLen x) := by
  cases x with
  | Digests v =>
    simp [Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.layer_len,
      Layer.len, LayerRef.Insts.CoreConvertFromSharedALayer.from, Layer.as_layer_ref,
      alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
      rust_primitives.sequence.seq_to_slice, LayerRef.len, core.slice.Slice.len,
      rust_primitives.slice.slice_length, layerLen]
    erw [bind_ok]

/-- The child count of vertex `v` (at most 2) as a `usize`. -/
def childCount (xs : List Digest) (v : Nat) : Std.Usize :=
  UScalar.ofNat (vertexChildren xs 2 v).length (by
    have : (vertexChildren xs 2 v).length ≤ 2 := by simp [vertexChildren]
    scalar_tac)

theorem childCount_val (xs : List Digest) (v : Nat) :
    (childCount xs v).val = (vertexChildren xs 2 v).length := by
  simp [childCount]

/-- The arity-2 key of the SHA-256 collection hashes a whole layer into
`hashRange`. Preconditions: the separator is a layer separator (no queried
indices, offset 0, as `for_layer` returns), and the layer length `w` satisfies
`w + 18 ≤ usize::MAX` (no overflow in `v·2 + 2` and in `hash_all`'s chunk
loop). -/
theorem adapt_binary_eq (c : Collection) (a : AdapterKey) (x : Layer) (w : Std.Usize)
    (hw : layerLen x = w) (hov : w.val + 18 ≤ Std.Usize.max)
    (sep : core_1.separator.Separator 83#usize) (hind : sep.indices = .None)
    (hfirst : sep.first.val = 0) :
    Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.adapt_and_hash_range
      c a .binary x { start := 0#usize, «end» := w } sep = ok (hashRange a .binary x w.val sep) := by
  apply eq_ok_of_spec
  cases x with
  | Digests xs =>
  have hwv : w.val = xs.val.length := by rw [← hw]; simp [layerLen, Slice.len]
  unfold Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.adapt_and_hash_range
  simp only [Layer.slice, alloc.vec.Vec.Insts.CoreOpsIndexIndex.index,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, bind_tc_ok]
  erw [bind_ok]
  obtain ⟨s, hs_eq, hs⟩ := exists_of_spec (slice_index_range_spec (xs : Slice Digest) 0#usize w
    (by scalar_tac) (by scalar_tac))
  erw [hs_eq, bind_ok]
  have hsv : s.val = xs.val := by rw [hs, hwv]; simp
  simp only [hash_input,
    SliceArrayU832.Insts.Ark_mcHashersSha256_byte_layoutCollectionLayerInput.borrow_layer,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, bind_tc_ok]
  step with hash_layer_hashes_vertices sha256Bytes hash_all_hashes (ARITY := 2#usize)
    (ENCODED := 147#usize) c.binary sep s
    (fun v => nodeSep sep v (vertexChildren s.val 2 v).length) (fun v => childCount s.val v)
    as ⟨ out, hout ⟩
  · intro v; simp [childCount_val]
  · intro v hv
    have hidx : spec.indexPre sep v.val := by
      have hvm : v.val ≤ Std.Usize.max := by
        have := v.hBounds; simp only [Std.Usize.max_def, Std.Usize.numBits_def]; omega
      unfold spec.indexPre; rw [hind]; simp only [hfirst, Nat.zero_add]; exact hvm
    have hc : (childCount s.val v.val).val < 256 := by
      rw [childCount_val]
      have : (vertexChildren s.val 2 v.val).length ≤ 2 := by simp [vertexChildren]
      omega
    obtain ⟨y, hy, hyv⟩ := exists_of_spec (for_node_spec sep v (childCount s.val v.val)
      (by simp) hidx hc)
    rw [hy]; congr 1; apply Aeneas.Std.Array.ext
    simp only [nodeSep, Array.from_val]
    rw [hyv, childCount_val]; rfl
  · intro v hv
    have hb : sep.buf.val.length = 83 := by simp
    simp only [nodeSep, Array.from_val]
    rw [List.append_assoc, List.take_append_of_le_length (by simp [hb]), List.take_take]
    rfl
  simp only [core.option.Option.unwrap, core.convert.Into.Blanket.into,
    Layer.Insts.CoreConvertFromVecArrayU832.from, bind_tc_ok, Aeneas.Std.WP.spec_ok]
  erw [bind_ok]
  refine (Aeneas.Std.WP.spec_ok _).mpr ?_
  simp only [hashRange, layerVal]
  congr 1
  apply Slice.ext
  rw [Slice.from_val]
  rw [hout, hsv]
  rfl

/-- The layer separator `for_layer(n, l)` builds from the prefix `pre`:
`pre[..64] ‖ n(8) ‖ l(2) ‖ pre[74..]`, no queried indices, offset 0. -/
def sepAt (pre : Array Std.U8 83#usize) (n l : Nat) : core_1.separator.Separator 83#usize :=
  { buf := Array.from (pre.val.take 64 ++ spec.le 8 n ++ spec.le 2 l ++ pre.val.drop 74) (by
      have : pre.val.length = 83 := by simp
      simp [spec.le_length, this])
    indices := .None
    first := 0#usize }

theorem cast_u16_val (l : Std.Usize) (hl : l.val < 65536) : (UScalar.cast .U16 l).val = l.val := by
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.U16_numBits_eq]
  exact Nat.mod_eq_of_lt hl

/-- Step 3, `hsep`: `for_layer` returns `sepAt`. -/
theorem for_layer_eq (pre : Array Std.U8 83#usize) (n l : Std.Usize) (hl : l.val < 65536) :
    core_1.separator.Separator.for_layer pre n (UScalar.cast .U16 l) = ok (sepAt pre n.val l.val) := by
  obtain ⟨y, hy, hb, hi, hf⟩ := exists_of_spec (for_layer_spec pre n (UScalar.cast .U16 l) (by simp))
  rw [hy]
  congr 1
  obtain ⟨buf, ind, first⟩ := y
  simp only at hb hi hf
  subst hi
  have hf' : first = 0#usize := UScalar.eq_of_val_eq (by simp [hf])
  subst hf'
  simp only [sepAt, core_1.separator.Separator.mk.injEq, and_true]
  apply Aeneas.Std.Array.ext
  rw [hb, Array.from_val, cast_u16_val l hl]
  rfl

/-- `Layer::clone` returns its argument (`Vec::clone` of digests). -/
theorem layer_clone_eq (x : Layer) : Layer.Insts.CoreCloneClone.clone x = ok x := by
  cases x with
  | Digests v =>
  unfold Layer.Insts.CoreCloneClone.clone alloc.vec.Vec.Insts.CoreCloneClone.clone
    alloc.vec.Vec.Insts.CoreCloneClone.clone_loop
  simp only [rust_primitives.sequence.seq_empty, alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice, core.slice.Slice.iter,
    rust_primitives.sequence.seq_from_slice, bind_tc_ok, bind_ok]
  have hl : (loop (fun x => alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body
      (core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone) x.1 x.2)
      ((v : Slice Digest), Slice.new Digest)) ⦃ r => r.val = v.val ⦄ := by
    apply loop.spec_decr_nat (fun p : Slice Digest × Slice Digest => p.1.val.length)
      (fun p => p.2.val ++ p.1.val = v.val)
    · rintro ⟨it, acc⟩ hinv
      simp only at hinv
      unfold alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body
      simp only [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
        rust_primitives.sequence.seq_len, bind_tc_ok, bind_ok]
      by_cases h0 : Slice.len it = 0#usize
      · have : it.val = [] := by
          have := congrArg UScalar.val h0
          simp only [Slice.len] at this
          exact List.eq_nil_of_length_eq_zero (by simpa using this)
        simp only [h0, ite_true]
        erw [bind_ok, uncurry_apply_pair]
        apply (Aeneas.Std.WP.spec_ok _).mpr
        simp [← hinv, this]
      · have hne : 0 < it.val.length := by
          rcases Nat.eq_zero_or_pos it.val.length with h | h
          · exfalso; apply h0; apply UScalar.eq_of_val_eq; simp [Slice.len, h]
          · exact h
        simp only [h0, ite_false]
        have h0' : (0#usize).val < it.val.length := by simpa using hne
        simp only [rust_primitives.sequence.seq_remove, h0', dite_eq_left_of_eq_true (eq_true h0')]
        erw [bind_ok, uncurry_apply_pair, bind_ok, uncurry_apply_pair]
        split
        · rename_i heq; cases heq
        rename_i _ x heq
        cases heq
        have hcl : ∀ x : Digest, core.Array.Insts.CoreCloneClone.clone core.U8.Insts.CoreCloneClone x =
            ok x := fun x => arr_clone_ok x
        erw [hcl, bind_ok]
        have hpush : (acc.val ++ [it.val.get ⟨(0#usize).val, h0'⟩]).length ≤ Std.Usize.max := by
          have := congrArg List.length hinv
          have hv := v.property
          simp only [List.length_append] at this
          simp; omega
        have hsp : rust_primitives.sequence.seq_push acc (it.val.get ⟨(0#usize).val, h0'⟩) =
            ok (Slice.from _ hpush) := by
          have : acc.val.length < Usize.max := by simp at hpush; omega
          simp [rust_primitives.sequence.seq_push, this]
          rfl
        erw [hsp, bind_ok]
        apply (Aeneas.Std.WP.spec_ok _).mpr
        refine ⟨?_, by simp; omega⟩
        rw [← hinv]
        simp only [Slice.from_val]
        rw [List.append_assoc]; congr 1
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_length_pos hne
        simp [hx]
    · simp [Slice.new_val]
  obtain ⟨r, hr_eq, hr⟩ := exists_of_spec hl
  repeat erw [bind_ok]
  erw [hr_eq, bind_ok]
  congr 2
  rw [Slice.ext _ _ hr]
  erw [bind_ok]

/-- The commitment conversion `Vec<Digest>: TryFrom<Layer>` (blanket over
`From<Layer> for Vec<Digest>`, trusted model) returns the layer's digests. -/
theorem try_from_eq (x : Layer) :
    (core.convert.TryFromTUInfallible.Blanket
      (core.convert.Into.Blanket alloc.vec.VecArrayU832.Insts.CoreConvertFromLayer)).try_from x =
      ok (.Ok (layerVec x)) := by
  cases x with
  | Digests v =>
    simp [core.convert.TryFromTUInfallible.Blanket, core.convert.Into.Blanket,
      core.convert.Into.Blanket.into, alloc.vec.VecArrayU832.Insts.CoreConvertFromLayer.from, layerVec]

/-- A width at most a power of two that fits in a `usize` leaves room for 18. -/
theorem pow2_add_le (d w : Nat) (hd : 2 ^ d ≤ Std.Usize.max) (hw : w ≤ 2 ^ d) :
    w + 18 ≤ Std.Usize.max := by
  rw [Std.Usize.max_def, Std.Usize.numBits_def, UScalarTy.Usize_numBits_eq] at *
  rcases System.Platform.numBits_eq with h | h <;> rw [h] at hd ⊢
  · have hd' : d < 32 := by
      by_contra hc
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.mp hc)
      omega
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show d ≤ 31 by omega)
    omega
  · have hd' : d < 64 := by
      by_contra hc
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.mp hc)
      omega
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show d ≤ 63 by omega)
    omega

theorem d_lt_64 (d : Nat) (hd : 2 ^ d ≤ Std.Usize.max) : d < 64 := by
  rw [Std.Usize.max_def, Std.Usize.numBits_def, UScalarTy.Usize_numBits_eq] at hd
  by_contra hc
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.mp hc)
  rcases System.Platform.numBits_eq with h | h <;> rw [h] at hd <;> omega

end backend

section concrete
open hashers.sha256_byte_layout.collection level_spec

/-- The production tree type of `Sha256Config::tree`. -/
abbrev Sha256Tree := tree.tree.Tree Collection
  (core_1.leaf_layer.DirectLeafLayer (alloc.vec.Vec (Array Std.U8 32#usize)))
  core_1.placement.MinHashes AdapterKey HasherKey Layer 83#usize

/-- The layers `commit_direct` computes for the arity-2 tree over `msg`. -/
def treeLayers (t : Sha256Tree) (msg : alloc.vec.Vec Digest) (d : Nat) : List Layer :=
  commitloop.spec.hashLevels hashRange (sepAt t.separator_prefix (2 ^ d)) t.floorplan.levels.val
    t.arities.val (.Digests msg) (2 ^ d)

/-- Step 3: `commit_direct` on a tree of `d` arity-2 SHA-256 levels (as
`Sha256Config::tree` builds it) and a message of `2^d` digests returns the
pure layers `treeLayers`, and the top one as the commitment. -/
theorem tree_commit_direct_spec (t : Sha256Tree) (d : Nat) (hd : 1 ≤ d)
    (har : t.arities.val = List.replicate d 2#usize) (hca : t.carry_allowed.val.length = d)
    (hcap : 1 ≤ t.cap_width.val)
    (hfp : t.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (msg : alloc.vec.Vec Digest) (hmsg : msg.val.length = 2 ^ d)
    (hmaxlen : 2 ^ d ≤ t.max_message_len.val) :
    tree.commit.TreeABDirectLeafLayerPClause0_AdapterKeyClause0_HasherKeyClause0_LayerN.commit_direct
      Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83
      core_1.placement.MinHashes.Insts.Ark_mcCore_1PlacementPlacementOracle
      (core.convert.TryFromTUInfallible.Blanket
        (core.convert.Into.Blanket alloc.vec.VecArrayU832.Insts.CoreConvertFromLayer))
      t (.Digests msg) ⦃ r => ∃ out, r = .Ok out ∧
        out.trapdoor.layers.val = treeLayers t msg d ∧
        out.commitment = layerVec ((treeLayers t msg d).getLast?.getD (.Digests msg)) ⦄ := by
  have hmax : 2 ^ d ≤ Std.Usize.max := hmsg ▸ msg.property
  have hd64 := d_lt_64 d hmax
  have hlenm : (layerLen (.Digests msg)).val = 2 ^ d := by simp [layerLen, Slice.len, hmsg]
  have harl : t.arities.val.length = d := by simp [har]
  have hfpl : t.floorplan.levels.val.length = d := by simp [hfp]
  have harr : ∀ x ∈ t.arities.val, x.val = 2 := by
    intro x hx; rw [har] at hx; rw [List.eq_of_mem_replicate hx]; rfl
  obtain ⟨o, hpo, flags, hof, hfl⟩ := exists_of_spec
    (placement_for_spec Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83
      t (layerLen (.Digests msg)) harr (by omega) (by omega) hcap (by rw [hlenm, harl]) (by rw [hlenm]; exact hmaxlen))
  subst hof
  have hshape : tree.tree.Tree.shape
      Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83
      core_1.placement.MinHashes.Insts.Ark_mcCore_1PlacementPlacementOracle t flags
      (layerLen (.Digests msg)) ⦃ _ => True ⦄ := by
    unfold tree.tree.Tree.shape
    simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
      rust_primitives.sequence.seq_to_slice, bind_tc_ok]
    erw [bind_ok]
    exact Aeneas.Std.WP.spec_mono (layer_shape_pow2 t.arities flags _ d har (by rw [hfl, harl]) hlenm)
      (fun _ _ => trivial)
  obtain ⟨sh, hsh, -⟩ := exists_of_spec hshape
  apply Aeneas.Std.WP.spec_mono (commit_direct_spec_bounded
    Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83
    core_1.placement.MinHashes.Insts.Ark_mcCore_1PlacementPlacementOracle
    (core.convert.TryFromTUInfallible.Blanket
      (core.convert.Into.Blanket alloc.vec.VecArrayU832.Insts.CoreConvertFromLayer))
    t (.Digests msg) flags sh hashRange layerLen (sepAt t.separator_prefix (2 ^ d))
    (layerVec ((treeLayers t msg d).getLast?.getD (.Digests msg)))
    (by omega) (by omega) (by rw [hfl]; simp; omega) (by rw [hfl]; intro b hb; exact List.eq_of_mem_replicate hb)
    (by intro a ha; rw [harr a ha]; decide) (layer_len_spec t.layer_backend) hpo hsh ?hsep ?hhash ?hout ?htop)
  · rintro r ⟨out, h1, h2, h3, -⟩
    exact ⟨out, h1, by rw [h2, hlenm]; rfl, h3⟩
  case hsep =>
    intro l hl
    rw [for_layer_eq _ _ _ (by omega), hlenm]
  case hhash =>
    intro l hl x w hw hwle
    have hlv : t.floorplan.levels.val[l] = (AdapterKey.Identity, HasherKey.binary) := by
      simp only [hfp, List.getElem_replicate]
    simp only [hlv]
    exact adapt_binary_eq t.layer_backend _ x w hw
      (pow2_add_le d w.val hmax (by rw [hlenm] at hwle; exact hwle)) _ rfl rfl
  case hout =>
    intro l hl x w hw hwle
    cases x with
    | Digests v =>
    simp only [layerLen] at hw
    have hwv : w.val = v.val.length := by rw [← hw]; simp [Slice.len]
    have hal : (t.arities.val[l]'(by omega)).val = 2 := harr _ (List.getElem_mem _)
    rw [hal]
    have : ∀ a b, (layerLen (hashRange a b (.Digests v) w.val
        (sepAt t.separator_prefix (2 ^ d) l))).val = (v.val.length + 1) / 2 := by
      intro a b; simp [hashRange, layerLen, layerVal, Slice.len, hashDigests_length, Slice.from_val]
    rw [this, commitloop.spec.ceilDiv]
    split <;> omega
  case htop =>
    intro top htop
    refine ⟨layer_clone_eq top, ?_⟩
    rw [try_from_eq]
    have : (treeLayers t msg d).getLast? = some top := by
      have h' := htop; rw [hlenm] at h'; exact h'
    rw [this]; rfl

end concrete

/-! ## Agreement of the byte layouts and of the level loop with the spec -/

section agreement
open hashers.sha256_byte_layout.collection level_spec

theorem le_eq : ∀ w v, commit_spec.le w v = spec.le w v
  | 0, _ => rfl
  | w + 1, v => by simp only [commit_spec.le, spec.le, le_eq w (v / 256)]

/-- The production separator layout (`separator_production_layout`, with
child count 2) followed by the two children is `nodeInput`. -/
theorem production_layout_nodeInput (pid sid : Array Std.U8 32#usize) (n level index : Nat)
    (l r : Digest) :
    pid.val ++ sid.val ++ spec.le 8 n ++ spec.le 2 level ++ spec.le 8 index ++ spec.le 1 2 ++
      l.val ++ r.val = commit_spec.nodeInput (pid.val ++ sid.val) n level index l r := by
  simp only [commit_spec.nodeInput, le_eq]

/-- The vertex input `hash_layer` builds (`vertexInput` with arity 2 and the
`for_node` bytes of the layer separator `sepAt pre n lvl`) is `nodeInput`,
for a vertex with two children. -/
theorem vertexInput_eq_nodeInput (pre : Array Std.U8 83#usize) (ids : List Std.U8)
    (hids : pre.val.take 64 = ids) (n lvl : Nat) (xs : List Digest) (v : Nat)
    (hv : 2 * v + 1 < xs.length) :
    vertexInput (nodeSep (sepAt pre n lvl) v (vertexChildren xs 2 v).length).val xs 2 v =
      commit_spec.nodeInput ids n lvl v (xs.getD (2 * v) default) (xs.getD (2 * v + 1) default) := by
  have hch : vertexChildren xs 2 v = [xs[2 * v], xs[2 * v + 1]] := by
    simp only [vertexChildren]
    rw [show v * 2 = 2 * v by ring]
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp at h2
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
  have hpl : pre.val.length = 83 := by simp
  have hids' : ids.length = 64 := by rw [← hids]; simp [hpl]
  simp only [vertexInput, nodeSep, sepAt, flat, spec.indexVal]
  rw [hch]
  simp only [commit_spec.nodeInput, le_eq, ← hids, List.getD_eq_getElem _ _ (show 2 * v < xs.length by omega),
    List.getD_eq_getElem _ _ hv]
  simp [List.take_append, spec.le_length, hpl, List.take_take,
    List.take_of_length_le (show (spec.le 8 n).length ≤ 10 by simp [spec.le_length])]

/-- One arity-2 level of the production backend on an even-length layer is
the spec's `level`. -/
theorem hashDigests_eq_level (pre : Array Std.U8 83#usize) (ids : List Std.U8)
    (hids : pre.val.take 64 = ids) (n lvl : Nat) (xs : List Digest) (heven : xs.length % 2 = 0) :
    hashDigests (sepAt pre n lvl) xs = commit_spec.level sha256Bytes ids n lvl xs := by
  simp only [hashDigests, commit_spec.level]
  rw [show (xs.length + 2 - 1) / 2 = xs.length / 2 by omega]
  apply List.map_congr_left
  intro v hv
  simp only [List.mem_range] at hv
  rw [vertexInput_eq_nodeInput pre ids hids n lvl xs v (by omega)]

theorem up_last (H : List Std.U8 → Digest) (ids : List Std.U8) (n : Nat) :
    ∀ (l : Nat) (xs : List Digest) (acc : List (List Digest)), 1 ≤ l →
      (commit_spec.up H ids n l xs acc).1.getLast? = some (commit_spec.up H ids n l xs acc).2
  | 0, _, _, h => absurd h (by omega)
  | 1, xs, acc, _ => by simp [commit_spec.up]
  | l + 2, xs, acc, _ => by
    simp only [commit_spec.up] at *
    exact up_last H ids n (l + 1) _ _ (by omega)

theorem layerVec_val (x : Layer) : (layerVec x).val = layerVal x := by
  cases x; rfl

/-- The level loop over `d` arity-2 levels is the spec's `up`. -/
theorem hashLevelsFrom_eq_up (pre : Array Std.U8 83#usize) (ids : List Std.U8)
    (hids : pre.val.take 64 = ids) (n d : Nat) :
    ∀ (l : Nat), l ≤ d → ∀ (xs : alloc.vec.Vec Digest), xs.val.length = 2 ^ l →
      ∀ acc : List (List Digest),
      acc ++ (commitloop.spec.hashLevelsFrom hashRange (sepAt pre n)
          (List.replicate d (AdapterKey.Identity, HasherKey.binary)) (List.replicate d 2#usize) l
          (.Digests xs) (2 ^ l)).map layerVal =
        (commit_spec.up sha256Bytes ids n l xs.val acc).1
  | 0, _, _, _, acc => by simp [commitloop.spec.hashLevelsFrom, commit_spec.up]
  | l + 1, hl, xs, hxs, acc => by
    have hlev := hashDigests_eq_level pre ids hids n l xs.val (by rw [hxs, Nat.pow_succ]; simp)
    have hlen : (hashDigests (sepAt pre n l) xs.val).length = 2 ^ l := by
      rw [hashDigests_length, hxs, Nat.pow_succ]; omega
    have hcd : commitloop.spec.ceilDiv (2 ^ (l + 1)) (2#usize).val = 2 ^ l := by
      simp [commitloop.spec.ceilDiv, Nat.pow_succ]
    simp only [commitloop.spec.hashLevelsFrom,
      List.getElem?_replicate_of_lt (show l < d by omega), hcd, List.map_cons]
    have ih := hashLevelsFrom_eq_up pre ids hids n d l (by omega)
      (Slice.from (hashDigests (sepAt pre n l) xs.val) (by
        have := layerVal_length_le (.Digests xs); rw [hashDigests_length]; simp [layerVal] at this
        omega)) (by rw [Slice.from_val]; exact hlen) (acc ++ [commit_spec.level sha256Bytes ids n l xs.val])
    simp only [commit_spec.up]
    simp only [hashRange, layerVal, Slice.from_val] at ih ⊢
    rw [← hlev] at ih ⊢
    rw [← ih]
    simp

end agreement

/-! ## Main theorem (step 5) -/

section main
open hashers.sha256_byte_layout.collection level_spec

/-- The pure layers of `commit_direct` are the spec's, and the top one is the
spec's commitment. -/
theorem treeLayers_spec (t : Sha256Tree) (d : Nat) (hd : 1 ≤ d)
    (har : t.arities.val = List.replicate d 2#usize)
    (hfp : t.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (msg : alloc.vec.Vec Digest) (hmsg : msg.val.length = 2 ^ d) (ids : List Std.U8)
    (hids : t.separator_prefix.val.take 64 = ids) :
    (treeLayers t msg d).map layerVal = (commit_spec.commit sha256Bytes ids d msg.val).1 ∧
    (treeLayers t msg d).getLast?.map layerVal = some (commit_spec.commit sha256Bytes ids d msg.val).2 := by
  have h := hashLevelsFrom_eq_up t.separator_prefix ids hids (2 ^ d) d d le_rfl msg hmsg []
  simp only [List.nil_append] at h
  have e : (treeLayers t msg d).map layerVal = (commit_spec.commit sha256Bytes ids d msg.val).1 := by
    rw [treeLayers, commitloop.spec.hashLevels, hfp, har, List.length_replicate, h,
      commit_spec.commit, hmsg]
  refine ⟨e, ?_⟩
  rw [← List.getLast?_map, e, commit_spec.commit]
  exact up_last _ _ _ d _ _ hd

/-- **Stage 3.** For the family F (every level of the floorplan is the
arity-2 SHA-256 hasher, `d ≥ 1` levels, a message of `2^d` digests, cap width
at least 1; family F fixes it to 1), the extracted production entry point
`extraction::direct::commit` succeeds, its commitment is the spec's
`commit sha256Bytes (pid ‖ sid) d msg` digest list (one digest), and its
trapdoor layers (bottom first) are the spec's layers.

`d ≤ 63` is not a hypothesis: it follows from `2^d` digests fitting in a
`Vec` (`d_lt_64`). `sha256Bytes` is the extracted one-shot SHA-256 as a pure
function (`Level.lean`); that it equals FIPS 180-4 SHA-256 is not proved. -/
theorem commit_spec (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) (hd : 1 ≤ d)
    (hfp : config.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (hcap : 1 ≤ config.cap_width.val)
    (msg : alloc.vec.Vec Digest) (hmsg : msg.val.length = 2 ^ d) :
    extraction.direct.commit config (.Digests msg) ⦃ r => ∃ out, r = .Ok out ∧
      out.commitment.val = (commit_spec.commit sha256Bytes
        (config.protocol_id.val ++ config.session_id.val) d msg.val).2 ∧
      out.trapdoor.layers.val.map layerVal = (commit_spec.commit sha256Bytes
        (config.protocol_id.val ++ config.session_id.val) d msg.val).1 ⦄ := by
  unfold extraction.direct.commit
  step with config_tree_spec config d hd (by have := d_lt_64 d (hmsg ▸ msg.property); omega) hfp as ⟨ r, t, hr, har, hca, hcw, hfpt, hlb, hpre, htmax ⟩
  simp only [hr, core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_tc_ok, bind_ok]
  have hids : t.separator_prefix.val.take 64 = config.protocol_id.val ++ config.session_id.val := by
    have h1 : config.protocol_id.val.length = 32 := by simp
    have h2 : config.session_id.val.length = 32 := by simp
    rw [hpre, List.take_append_of_le_length (by simp [h1, h2])]
    exact List.take_of_length_le (by simp [h1, h2])
  obtain ⟨hl, ht⟩ := treeLayers_spec t d hd har (hfpt ▸ hfp) msg hmsg _ hids
  apply Aeneas.Std.WP.spec_mono (tree_commit_direct_spec t d hd har hca (hcw ▸ hcap) (hfpt ▸ hfp) msg hmsg
    (by rw [htmax, ← hmsg]; exact msg.property))
  rintro r ⟨out, h1, h2, h3⟩
  refine ⟨out, h1, ?_, by rw [h2, hl]⟩
  rw [h3, layerVec_val]
  revert ht
  cases (treeLayers t msg d).getLast? with
  | none => intro ht; cases ht
  | some top => intro ht; simp only [Option.map_some, Option.some.injEq] at ht; simpa using ht

/-- The hypotheses of `commit_spec` are satisfiable: `d = 1`, one arity-2
level, cap width 1, a message of two digests. -/
example : ∃ (config : hashers.sha256_byte_layout.Sha256Config) (msg : alloc.vec.Vec Digest),
    config.floorplan.levels.val = List.replicate 1 (AdapterKey.Identity, HasherKey.binary) ∧
    1 ≤ config.cap_width.val ∧ msg.val.length = 2 ^ 1 :=
  ⟨{ collection := ⟨(), (), ()⟩
     floorplan := ⟨Slice.from [(AdapterKey.Identity, HasherKey.binary)] (by simp; scalar_tac)⟩
     protocol_id := Array.repeat 32#usize 0#u8
     session_id := Array.repeat 32#usize 0#u8
     cap_width := 1#usize },
   Slice.from [Array.repeat 32#usize 0#u8, Array.repeat 32#usize 0#u8] (by simp; scalar_tac),
   by simp [Slice.from_val], by simp, by simp [Slice.from_val]⟩

end main

end ark_mc.commit_proof
