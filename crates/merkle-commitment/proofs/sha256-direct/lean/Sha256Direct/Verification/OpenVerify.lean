import Sha256Direct.Verification.OpenVerifyComplete
import Sha256Direct.Verification.OpenLoop
import Sha256Direct.Verification.Siblings
import Sha256Direct.Verification.Query
import Sha256Direct.Verification.Cap
import Sha256Direct.Verification.VerifyLoop
import Sha256Direct.Verification.Reconstruct
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.unusedSimpArgs false

/-! # `extraction::direct::open` and `verify` equal the specification

Family F (as `commit_proof.commit_spec`). Main theorems: `open_spec`,
`verify_spec`, `commit_open_verify_complete`. -/

namespace ark_mc.ov_main
open hashers.sha256_byte_layout.collection commit_proof level_spec

/-- `Vec<[u8; 32]>::clone` returns its argument. -/
theorem vec_digest_clone_eq (v : alloc.vec.Vec Digest) :
    alloc.vec.Vec.Insts.CoreCloneClone.clone
      (core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone) v = ok v := by
  have h := layer_clone_eq (.Digests v)
  unfold Layer.Insts.CoreCloneClone.clone at h
  simp only at h
  generalize alloc.vec.Vec.Insts.CoreCloneClone.clone
      (core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone) v = m at h ⊢
  cases hm : m.match with
  | ok w =>
    rw [RustM.match.isOk] at hm; subst hm
    simp only [bind_tc_ok, bind_ok, RustM.ok.injEq, Layer.Digests.injEq] at h
    rw [h]
  | vis e k => rw [RustM.match.isVis] at hm; subst hm; simp at h
  | div => rw [RustM.match.isDiv] at hm; subst hm; simp at h

/-! ## The coset loop on the SHA-256 backend -/

abbrev CInst := Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83

/-- The backend's `select_siblings` at arity 2, no carry, as a pure function
(its result where the call succeeds, which `layer_select_siblings_spec` shows
on every argument the coset loop reaches). -/
def selF (c : Collection) (_a : Nat) (x y : Layer) (tr : alloc.vec.Vec Std.Usize) :
    Layer × Option Layer × alloc.vec.Vec Std.Usize :=
  match (CInst.select_siblings c x .None y tr 2#usize false).match with
  | .ok r => r
  | _ => (x, none, tr)

/-- The layer at `inputAt` is the message or a trapdoor layer below the cap. -/
theorem inputAt_val (msg : alloc.vec.Vec Digest) (Ls : List Layer) (d j : Nat) (hj : j < d)
    (hL : Ls.length = d) :
    layerVal (ov_openloop.inputAt (Layer.Digests msg) Ls d j) =
      ((msg.val :: Ls.map layerVal).take d).getD (d - 1 - j) default := by
  unfold ov_openloop.inputAt
  split
  · rename_i h; subst h
    have : d - 1 - (d - 1) = 0 := by omega
    rw [this]; cases d with
    | zero => omega
    | succ d => simp [layerVal]
  · rename_i h
    have hk : d - 1 - j = (d - 2 - j) + 1 := by omega
    rw [hk]
    have hlt : d - 2 - j < Ls.length := by omega
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_cons_succ, List.getElem?_map,
      List.getElem?_eq_getElem hlt]
    simp

theorem inputAt_length (msg : alloc.vec.Vec Digest) (Ls : List Layer) (d j : Nat) (hj : j < d)
    (hmsg : msg.val.length = 2 ^ d) (hL : Ls.length = d)
    (hLk : ∀ k (hk : k < Ls.length), (layerVal Ls[k]).length = 2 ^ (d - 1 - k)) :
    (layerVal (ov_openloop.inputAt (Layer.Digests msg) Ls d j)).length = 2 ^ (j + 1) := by
  unfold ov_openloop.inputAt
  split
  · rename_i h; simp only [layerVal, hmsg]; congr 1; omega
  · rename_i h
    have hlt : d - 2 - j < Ls.length := by omega
    rw [List.getD_eq_getElem _ _ hlt, hLk _ hlt]; congr 1; omega

theorem digestsAt_length (msg : alloc.vec.Vec Digest) (Ls : List Layer) (d j : Nat) (hj : j < d)
    (hL : Ls.length = d)
    (hLk : ∀ k (hk : k < Ls.length), (layerVal Ls[k]).length = 2 ^ (d - 1 - k)) :
    (layerVal (Ls.getD (d - 1 - j) (Layer.Digests msg))).length = 2 ^ j := by
  have hlt : d - 1 - j < Ls.length := by omega
  rw [List.getD_eq_getElem _ _ hlt, hLk _ hlt]; congr 1; omega

theorem selF_eq (c : Collection) (xs ds : alloc.vec.Vec Digest) (tr : alloc.vec.Vec Std.Usize)
    (hv : ov_spec.validQuery (tr.val.map (·.val)) xs.val.length = true)
    (he : xs.val.length % 2 = 0) (hd : ds.val.length = xs.val.length / 2) :
    ∃ s ix, CInst.select_siblings c (.Digests xs) .None (.Digests ds) tr 2#usize false =
        ok (.Digests s, .None, ix) ∧
      selF c 2 (.Digests xs) (.Digests ds) tr = (.Digests s, none, ix) ∧
      s.val = (ov_spec.sibs (tr.val.map (·.val))).map (fun i => xs.val.getD i default) ∧
      ix.val.map (·.val) = ov_spec.parents (tr.val.map (·.val)) := by
  obtain ⟨s, ix, h, hs, hix⟩ := ov_siblings.layer_select_siblings_spec c xs ds tr hv he hd
  exact ⟨s, ix, h, by simp only [selF, h, RustM.match.ok], hs, hix⟩

/-- The coset loop's pure fold, on the SHA-256 backend over a well-shaped
trapdoor, is the specification's `openCoset`. -/
theorem cosetFrom_eq (c : Collection) (msg : alloc.vec.Vec Digest) (Ls : List Layer) (d : Nat)
    (hmsg : msg.val.length = 2 ^ d) (hL : Ls.length = d)
    (hLk : ∀ k (hk : k < Ls.length), (layerVal Ls[k]).length = 2 ^ (d - 1 - k)) :
    ∀ k, k ≤ d → ∀ tr : alloc.vec.Vec Std.Usize,
      (0 < k → ov_spec.validQuery (tr.val.map (·.val)) (2 ^ k) = true) →
      (ov_openloop.cosetFrom (selF c) (List.replicate d 2#usize) (.Digests msg) Ls d k tr).map
          layerVal =
        ov_spec.openCoset (((msg.val :: Ls.map layerVal).take d).drop (d - k))
          (tr.val.map (·.val)) := by
  intro k
  induction k with
  | zero =>
    intro _ tr _
    have : ((msg.val :: Ls.map layerVal).take d).drop (d - 0) = [] := by
      apply List.drop_of_length_le; simp
    rw [this]; rfl
  | succ k ih =>
    intro hk tr hv
    have hv' := hv (by omega)
    rw [ov_openloop.cosetFrom_succ]
    have har : (List.replicate d 2#usize).getD k 0#usize = 2#usize := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, show k < d by omega]
    rw [har]
    have hxl := inputAt_length msg Ls d k (by omega) hmsg hL hLk
    have hdl := digestsAt_length msg Ls d k (by omega) hL hLk
    have hxv := inputAt_val msg Ls d k (by omega) hL
    generalize hX : ov_openloop.inputAt (Layer.Digests msg) Ls d k = X at hxl hxv
    generalize hY : Ls.getD (d - 1 - k) (Layer.Digests msg) = Y at hdl
    cases X with | Digests xs =>
    cases Y with | Digests ds =>
    simp only [layerVal] at hxl hdl hxv
    obtain ⟨s, ix, -, hsel, hs, hix⟩ := selF_eq c xs ds tr (by rw [hxl]; exact hv')
      (by rw [hxl]; simp [Nat.pow_succ]) (by rw [hxl, hdl]; simp [Nat.pow_succ])
    have h2 : (2#usize : Std.Usize).val = 2 := rfl
    rw [h2, hsel]
    simp only [List.map_cons, layerVal]
    have hlen : ((msg.val :: Ls.map layerVal).take d).length = d := by simp; omega
    rw [show d - (k + 1) = d - 1 - k by omega,
      List.drop_eq_getElem_cons (by rw [hlen]; omega)]
    simp only [ov_spec.openCoset]
    congr 1
    · rw [hs]; congr 1; funext i; congr 1
      rw [hxv, List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
    · rw [show d - 1 - k + 1 = d - k by omega, ← hix]
      apply ih (by omega) ix
      intro hk0
      rw [hix]
      have := ov_complete.validQuery_parents hv' (by simp [Nat.pow_succ])
      simpa [Nat.pow_succ] using this

/-- `trapdoorOk` gives each layer's length, bottom first. -/
theorem trapdoorOk_lengths (Ls : List Layer) (d : Nat) (h : ov_openloop.trapdoorOk Ls d) :
    Ls.length = d ∧ ∀ k (hk : k < Ls.length), (layerVal Ls[k]).length = 2 ^ (d - 1 - k) := by
  obtain ⟨hl, hj⟩ := h
  refine ⟨hl, fun k hk => ?_⟩
  have := hj (d - 1 - k) (by omega)
  rw [show d - 1 - (d - 1 - k) = k by omega, List.getElem?_eq_getElem hk] at this
  simpa using this

/-- `Tree::coset` on the SHA-256 tree of family F, over a well-shaped
trapdoor and a valid query: the specification's coset. -/
theorem coset_tree_spec (t : Sha256Tree) (d : Nat) (har : t.arities.val = List.replicate d 2#usize)
    (msg : alloc.vec.Vec Digest) (hmsg : msg.val.length = 2 ^ d) (layers : Slice Layer)
    (hok : ov_openloop.trapdoorOk layers.val d) (flags : Slice Bool)
    (hfl : flags.val = List.replicate d false) (q : Slice Std.Usize)
    (hq : ov_spec.validQuery (q.val.map (·.val)) (2 ^ d) = true) :
    tree.open.Tree.coset CInst core_1.placement.MinHashes.Insts.Ark_mcCore_1PlacementPlacementOracle
      t (.Digests msg) layers flags q ⦃ r =>
      r.val.map layerVal = ov_spec.openCoset ((msg.val :: layers.val.map layerVal).take d)
        (q.val.map (·.val)) ⦄ := by
  obtain ⟨hL, hLk⟩ := trapdoorOk_lengths layers.val d hok
  have hd : t.arities.val.length = d := by simp [har]
  unfold tree.open.Tree.coset
  simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, bind_tc_ok, bind_ok]
  erw [bind_ok]
  apply Aeneas.Std.WP.spec_mono (ov_openloop.collect_coset_spec CInst t.layer_backend t.arities (.Digests msg)
    layers flags q (selF t.layer_backend)
    (fun j tr => ov_spec.validQuery (tr.val.map (·.val)) (2 ^ (j + 1)) = true)
    (by rw [hfl, hd]; simp) (by rw [hfl]; intro b hb; exact List.eq_of_mem_replicate hb)
    (by rw [hd, hL]) ?h0 ?hsel ?hR)
  · intro r hr
    rw [hr, hd, har]
    have := cosetFrom_eq t.layer_backend msg layers.val d hmsg hL hLk d le_rfl
      (Slice.from q.val q.property) (fun _ => by simpa [Slice.from_val] using hq)
    simpa using this
  case h0 =>
    intro h0; rw [hd] at h0 ⊢; rw [show d - 1 + 1 = d by omega]; simpa using hq
  case hsel =>
    intro j hj tr htr
    rw [hd] at hj ⊢
    have har' : t.arities.val.getD j 0#usize = 2#usize := by
      simp [har, List.getD_eq_getElem?_getD, List.getElem?_replicate, hj]
    rw [har']
    have hxl := inputAt_length msg layers.val d j hj hmsg hL hLk
    have hdl := digestsAt_length msg layers.val d j hj hL hLk
    generalize ov_openloop.inputAt (Layer.Digests msg) layers.val d j = X at hxl
    generalize layers.val.getD (d - 1 - j) (Layer.Digests msg) = Y at hdl
    cases X with | Digests xs =>
    cases Y with | Digests ds =>
    simp only [layerVal] at hxl hdl
    obtain ⟨s, ix, hcall, hsel, -, -⟩ := selF_eq t.layer_backend xs ds tr (by rw [hxl]; exact htr)
      (by rw [hxl]; simp [Nat.pow_succ]) (by rw [hxl, hdl]; simp [Nat.pow_succ])
    have h2 : (2#usize : Std.Usize).val = 2 := rfl
    rw [h2, hsel]
    exact ⟨hcall, rfl⟩
  case hR =>
    intro j hj0 hj tr htr
    rw [hd] at hj ⊢
    have har' : t.arities.val.getD j 0#usize = 2#usize := by
      simp [har, List.getD_eq_getElem?_getD, List.getElem?_replicate, hj]
    rw [har']
    have hxl := inputAt_length msg layers.val d j hj hmsg hL hLk
    have hdl := digestsAt_length msg layers.val d j hj hL hLk
    generalize ov_openloop.inputAt (Layer.Digests msg) layers.val d j = X at hxl
    generalize layers.val.getD (d - 1 - j) (Layer.Digests msg) = Y at hdl
    cases X with | Digests xs =>
    cases Y with | Digests ds =>
    simp only [layerVal] at hxl hdl
    obtain ⟨s, ix, -, hsel, -, hix⟩ := selF_eq t.layer_backend xs ds tr (by rw [hxl]; exact htr)
      (by rw [hxl]; simp [Nat.pow_succ]) (by rw [hxl, hdl]; simp [Nat.pow_succ])
    have h2 : (2#usize : Std.Usize).val = 2 := rfl
    rw [h2, hsel]
    show ov_spec.validQuery (ix.val.map (·.val)) (2 ^ (j - 1 + 1)) = true
    rw [hix, show j - 1 + 1 = j by omega]
    have := ov_complete.validQuery_parents htr (by simp [Nat.pow_succ])
    simpa [Nat.pow_succ] using this

abbrev MHInst := core_1.placement.MinHashes.Insts.Ark_mcCore_1PlacementPlacementOracle
abbrev IntoInst := core.convert.Into.Blanket Layer.Insts.CoreConvertFromVecArrayU832
abbrev DClone := core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone

/-- `open_direct_at` on the SHA-256 tree of family F, for a message of `2^d`
digests, a valid query and one value per query index: `Err(Trapdoor)` if the
trapdoor is not shaped like a commitment's, else the opening with the given
values, one salt per index and the specification's coset. -/
theorem open_direct_at_spec (t : Sha256Tree) (d : Nat) (hd : 1 ≤ d)
    (har : t.arities.val = List.replicate d 2#usize) (hca : t.carry_allowed.val.length = d)
    (hcap : 1 ≤ t.cap_width.val) (hmax : t.max_message_len.val = Std.Usize.max)
    (msg : alloc.vec.Vec Digest) (hmsg : msg.val.length = 2 ^ d) (values : alloc.vec.Vec Digest)
    (trapdoor : tree.output.Trapdoor Unit Layer) (q : Slice Std.Usize)
    (hq : ov_spec.validQuery (q.val.map (·.val)) (2 ^ d) = true)
    (hvl : values.val.length = q.val.length) :
    tree.open.TreeABDirectLeafLayerVecPClause0_AdapterKeyClause0_HasherKeyClause0_LayerN.open_direct_at
      CInst DClone MHInst IntoInst t (.Digests msg) values trapdoor q ⦃ r =>
      if ov_openloop.trapdoorOk trapdoor.layers.val d then
        ∃ o, r = .Ok o ∧ o.values = values ∧ o.salts.val.length = q.val.length ∧
          o.coset.val.map layerVal =
            ov_spec.openCoset ((msg.val :: trapdoor.layers.val.map layerVal).take d)
              (q.val.map (·.val))
      else r = .Err .Trapdoor ⦄ := by
  have hmaxd : 2 ^ d ≤ Std.Usize.max := hmsg ▸ msg.property
  have hd64 := d_lt_64 d hmaxd
  have harl : t.arities.val.length = d := by simp [har]
  have harr : ∀ x ∈ t.arities.val, x.val = 2 := by
    intro x hx; rw [har] at hx; rw [List.eq_of_mem_replicate hx]; rfl
  have hlenm : (layerLen (.Digests msg)).val = 2 ^ d := by simp [layerLen, Slice.len, hmsg]
  unfold tree.open.TreeABDirectLeafLayerVecPClause0_AdapterKeyClause0_HasherKeyClause0_LayerN.open_direct_at
  have hll : CInst.layer_len t.layer_backend (.Digests msg) = ok (layerLen (.Digests msg)) :=
    layer_len_spec t.layer_backend (.Digests msg)
  rw [hll]
  simp only [bind_tc_ok, bind_ok]
  obtain ⟨o, hpo, flags, hof, hfl⟩ := exists_of_spec (placement_for_spec CInst t
    (layerLen (.Digests msg)) harr (by omega) (by omega) hcap
    (by rw [hlenm, harl]) (by rw [hlenm, hmax]; exact hmaxd))
  subst hof
  rw [hpo]
  simp only [bind_tc_ok, bind_ok]
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_tc_ok, bind_ok]
  rw [eq_ok_of_spec (ov_siblings.is_valid_query_spec q (layerLen (.Digests msg))
    (by rw [hlenm]; exact hq))]
  simp only [bind_tc_ok, bind_ok, ite_true, alloc.vec.Vec.len, rust_primitives.sequence.seq_len,
    core.slice.Slice.len, rust_primitives.slice.slice_length]
  have hne : (Slice.len values != Slice.len q) = false := by
    have : Slice.len values = Slice.len q := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, hvl]
    simp [this]
  simp only [hne, Bool.false_eq_true, ite_false, alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice, bind_tc_ok, bind_ok]
  have hfl' : flags.val = List.replicate d false := by rw [hfl, harl]
  repeat erw [bind_ok]
  rw [eq_ok_of_spec (ov_openloop.check_trapdoor_spec t d har flags hfl'
    (layerLen (.Digests msg)) hlenm trapdoor.layers)]
  by_cases hok : ov_openloop.trapdoorOk trapdoor.layers.val d
  · simp only [hok, ite_true, bind_tc_ok, bind_ok]
    step with coset_tree_spec t d har msg hmsg trapdoor.layers hok flags hfl' q hq as ⟨ cs, hcs ⟩
    rw [from_elem_builtin_eq]
    repeat erw [bind_ok]
    apply (Aeneas.Std.WP.spec_ok _).mpr
    exact ⟨_, rfl, rfl, by simp [Slice.len], hcs⟩
  · simp only [hok, ite_false, bind_tc_ok, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket, core.convert.From.Blanket.from, Aeneas.Std.WP.spec_ok]

/-- What `open` returns on the SHA-256 tree of family F, for a message of
`2^d` digests, any trapdoor and any query: `Err(InvalidQuery)` for an invalid
query, else `Err(Trapdoor)` for a trapdoor not shaped like a commitment's, else
the specification's opening (`ov_spec.open`) with one salt per index. -/
def OpenResult (d : Nat) (msg : alloc.vec.Vec Digest) (trapdoor : tree.output.Trapdoor Unit Layer)
    (q : Slice Std.Usize)
    (r : core.result.Result (tree.open.Opening (alloc.vec.Vec Digest) Unit Layer) tree.tree.TreeError) :
    Prop :=
  if ov_spec.validQuery (q.val.map (·.val)) (2 ^ d) = true then
    if ov_openloop.trapdoorOk trapdoor.layers.val d then
      ∃ o, r = .Ok o ∧
        o.values.val = (ov_spec.open (trapdoor.layers.val.map layerVal) msg.val (q.val.map (·.val))).1 ∧
        o.salts.val.length = q.val.length ∧
        o.coset.val.map layerVal =
          (ov_spec.open (trapdoor.layers.val.map layerVal) msg.val (q.val.map (·.val))).2
    else r = .Err .Trapdoor
  else r = .Err .InvalidQuery

theorem open_direct_spec (t : Sha256Tree) (d : Nat) (hd : 1 ≤ d)
    (har : t.arities.val = List.replicate d 2#usize) (hca : t.carry_allowed.val.length = d)
    (hcap : 1 ≤ t.cap_width.val) (hmax : t.max_message_len.val = Std.Usize.max)
    (msg : alloc.vec.Vec Digest) (hmsg : msg.val.length = 2 ^ d)
    (trapdoor : tree.output.Trapdoor Unit Layer) (q : Slice Std.Usize) :
    tree.open.TreeABDirectLeafLayerVecPClause0_AdapterKeyClause0_HasherKeyClause0_LayerN.open_direct
      CInst DClone MHInst IntoInst t msg trapdoor q ⦃ r => OpenResult d msg trapdoor q r ⦄ := by
  unfold tree.open.TreeABDirectLeafLayerVecPClause0_AdapterKeyClause0_HasherKeyClause0_LayerN.open_direct
  simp only [alloc.vec.Vec.len, rust_primitives.sequence.seq_len, bind_tc_ok, bind_ok]
  have hlen : (Slice.len msg).val = 2 ^ d := by simp [Slice.len, hmsg]
  rw [eq_ok_of_spec (ov_query.is_valid_query_spec q (Slice.len msg))]
  simp only [bind_tc_ok, bind_ok, hlen]
  unfold OpenResult
  by_cases hq : ov_spec.validQuery (q.val.map (·.val)) (2 ^ d) = true
  · simp only [hq, ite_true, alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
      rust_primitives.sequence.seq_to_slice, bind_tc_ok, bind_ok]
    have hin : ∀ i ∈ q.val, i.val < (msg : Slice Digest).val.length := by
      intro i hi
      have := ov_complete.validQuery_mem_lt hq i.val (List.mem_map_of_mem hi)
      simpa [hmsg] using this
    erw [bind_ok]
    step with ov_query.queried_values_spec msg q hin as ⟨ values, hv ⟩
    simp only [IntoInst, core.convert.Into.Blanket, core.convert.Into.Blanket.into,
      Layer.Insts.CoreConvertFromVecArrayU832.from, bind_tc_ok, bind_ok]
    apply Aeneas.Std.WP.spec_mono (open_direct_at_spec t d hd har hca hcap hmax msg hmsg values trapdoor q hq
      (by rw [hv]; simp))
    intro r hr
    have hL : ov_openloop.trapdoorOk trapdoor.layers.val d → (trapdoor.layers.val.map layerVal).length = d :=
      fun h => by simpa using h.1
    split
    · rename_i hok
      rw [ite_eq_left_of_eq_true _ _ (eq_true hok)] at hr
      obtain ⟨o, h1, h2, h3, h4⟩ := hr
      refine ⟨o, h1, ?_, h3, ?_⟩
      · rw [h2, hv]; simp [ov_spec.open]
      · rw [h4]; simp only [ov_spec.open, hL hok]
    · rename_i hok
      rw [ite_eq_right_of_eq_false _ _ (eq_false hok)] at hr; exact hr
  · simp only [Bool.not_eq_true] at hq
    simp only [hq, Bool.false_eq_true, ite_false, Aeneas.Std.WP.spec_ok]

/-- **`open`.** `extraction::direct::open` on a config of family F (as in
`commit_proof.commit_spec`), a message of `2^d` digests, any trapdoor and any
query returns what `OpenResult` says. -/
theorem open_spec (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) (hd : 1 ≤ d)
    (hfp : config.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (hcap : 1 ≤ config.cap_width.val)
    (msg : alloc.vec.Vec Digest) (hmsg : msg.val.length = 2 ^ d)
    (trapdoor : tree.output.Trapdoor Unit Layer) (query : Slice Std.Usize) :
    extraction.direct.open config msg trapdoor query ⦃ r => OpenResult d msg trapdoor query r ⦄ := by
  unfold extraction.direct.open
  step with config_tree_spec config d hd (by have := commit_proof.d_lt_64 d (hmsg ▸ msg.property); omega) hfp as ⟨ r, t, hr, har, hca, hcw, hfpt, hlb, hpre, htmax ⟩
  simp only [hr, core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_tc_ok, bind_ok]
  exact open_direct_spec t d hd har hca (hcw ▸ hcap) htmax msg hmsg trapdoor query

/-! ## The verify loop's fold is the specification's `verifyUp` -/

/-- The loop's fold over a per-level `recon` that agrees with
`ov_spec.verifyLevel` (on layers of width `2^(j+1)` at level `j`) equals the
specification's `verifyUp` followed by the cap check. -/
theorem verifyFold_eq (H : List Std.U8 → Digest) (ids : List Std.U8) (n : Nat)
    (recon : Nat → Layer → Layer → alloc.vec.Vec Std.Usize → Std.Usize →
      core.option.Option (Layer × alloc.vec.Vec Std.Usize × Std.Usize))
    (cv : Layer → alloc.vec.Vec Std.Usize → Std.Usize → Bool)
    (hR : ∀ j (xs pf : alloc.vec.Vec Digest) (idx : alloc.vec.Vec Std.Usize) (w : Std.Usize),
      w.val = 2 ^ (j + 1) → ov_spec.validQuery (idx.val.map (·.val)) w.val = true →
      match recon j (.Digests xs) (.Digests pf) idx w with
      | .None => ov_spec.verifyLevel H ids n j w.val (idx.val.map (·.val)) xs.val pf.val = none
      | .Some (a, b, c) =>
        ov_spec.verifyLevel H ids n j w.val (idx.val.map (·.val)) xs.val pf.val =
          some (layerVal a, b.val.map (·.val)) ∧ c.val = w.val / 2)
    (cvP : List Digest → List Nat → Nat → Bool)
    (hcv : ∀ items idx w, cv items idx w = cvP (layerVal items) (idx.val.map (·.val)) w.val) :
    ∀ (cs : List Layer) (items : Layer) (idx : alloc.vec.Vec Std.Usize) (w : Std.Usize),
      w.val = 2 ^ cs.length → ov_spec.validQuery (idx.val.map (·.val)) w.val = true →
      ov_verifyloop.verifyFold recon cv cs items idx w =
        match ov_spec.verifyUp H ids n cs.length w.val (idx.val.map (·.val)) (layerVal items)
            (cs.map layerVal) with
        | none => false
        | some (ys, is, w') => cvP ys is w' := by
  intro cs
  induction cs with
  | nil =>
    intro items idx w _ _
    simp [ov_verifyloop.verifyFold, ov_spec.verifyUp, hcv]
  | cons c cs ih =>
    intro items idx w hw hv
    cases items with | Digests xs =>
    cases c with | Digests pf =>
    have h := hR cs.length xs pf idx w (by simpa using hw) hv
    simp only [ov_verifyloop.verifyFold, List.length_cons, List.map_cons, ov_spec.verifyUp]
    revert h
    cases recon cs.length (.Digests xs) (.Digests pf) idx w with
    | none => intro h; simp only [layerVal] at h ⊢; rw [h]
    | some r =>
      obtain ⟨a, b, c'⟩ := r
      intro h
      obtain ⟨h1, h2⟩ := h
      simp only [layerVal] at h1 ⊢
      rw [h1]
      simp only
      have hb : b.val.map (·.val) = ov_spec.parents (idx.val.map (·.val)) := by
        unfold ov_spec.verifyLevel at h1
        split at h1
        · simp only [Option.some.injEq, Prod.mk.injEq] at h1; exact h1.2.symm
        · cases h1
      have hw' : w.val = 2 ^ (cs.length + 1) := by simpa using hw
      rw [ih a b c' (by rw [h2, hw', Nat.pow_succ]; simp)
        (by rw [hb, h2]; exact ov_complete.validQuery_parents hv (by rw [hw', Nat.pow_succ]; simp)), h2]
      cases a; rfl

/-- Layers with the lengths `commit` produces pass the trapdoor check. -/
theorem trapdoorOk_of_commit (H : List Std.U8 → Digest) (ids : List Std.U8) (d : Nat)
    (msg : List Digest) (hmsg : msg.length = 2 ^ d) (Ls : List Layer)
    (hL : Ls.map layerVal = (commit_spec.commit H ids d msg).1) :
    ov_openloop.trapdoorOk Ls d := by
  have hlen : Ls.length = d := by
    have := congrArg List.length hL
    rw [List.length_map, ov_complete.commit_layers_length] at this; exact this
  refine ⟨hlen, fun j hj => ?_⟩
  have hk : d - 1 - j < Ls.length := by omega
  rw [List.getElem?_eq_getElem hk]
  simp only [Option.map_some, Option.some.injEq]
  have hk' : d - 1 - j < (commit_spec.commit H ids d msg).1.length := by
    rw [ov_complete.commit_layers_length]; omega
  have := ov_complete.commit_layer_length H ids d msg hmsg (d - 1 - j) hk'
  have hx : layerVal Ls[d - 1 - j] = (commit_spec.commit H ids d msg).1[d - 1 - j] := by
    simp only [← hL, List.getElem_map]
  rw [hx, this]; congr 1; omega

/-! ## One verification level on the SHA-256 backend -/

/-- `reconstruct_parents` of the SHA-256 backend at a level of width `2^(j+1)`,
with a valid query of that width (what the verifier's loop passes): it returns,
and its result is `ov_spec.verifyLevel` (`None` exactly when that is `none`). -/
theorem recon_level (c : Collection) (pre : Array Std.U8 83#usize) (n j : Nat)
    (xs pf : alloc.vec.Vec Digest) (idx : alloc.vec.Vec Std.Usize) (w : Std.Usize)
    (hw : w.val = 2 ^ (j + 1)) (hv : ov_spec.validQuery (idx.val.map (·.val)) w.val = true) :
    ∃ r, CInst.reconstruct_parents c .Identity .binary (.Digests xs) (.Digests pf) idx w false
        (sepAt pre n j) = ok r ∧
      match r with
      | .None => ov_spec.verifyLevel sha256Bytes (pre.val.take 64) n j w.val
          (idx.val.map (·.val)) xs.val pf.val = none
      | .Some (a, b, c) => ov_spec.verifyLevel sha256Bytes (pre.val.take 64) n j w.val
          (idx.val.map (·.val)) xs.val pf.val = some (layerVal a, b.val.map (·.val)) ∧
          c.val = w.val / 2 := by
  set is := idx.val.map (·.val) with his
  have hw2 : w.val % 2 = 0 := by rw [hw, Nat.pow_succ]; simp
  have hVQ := (ov_recon.validQuery_iff is w.val).mp hv
  have hne : is ≠ [] := ov_complete.validQuery_ne_nil hv
  have hP2 : 2 * (ov_spec.parents is).length ≤ w.val := by
    have := ov_recon.parents_bound is w.val hVQ hw2 0 (by
      rcases is with _ | ⟨a, l⟩; exact absurd rfl hne; simp)
    simp at this; omega
  have hwmax : 2 ^ (j + 1) ≤ Std.Usize.max := by rw [← hw]; scalar_tac
  set ws0 := ov_spec.windowsOf is xs.val pf.val with hws0
  have hws0l : ws0.length = 2 * (ov_spec.parents is).length := ov_recon.windowsOf_length _ _ _
  have hov : ws0.length + 18 ≤ Std.Usize.max :=
    pow2_add_le (j + 1) ws0.length hwmax (by rw [hws0l, ← hw]; exact hP2)
  set hp := ov_spec.hashPairs sha256Bytes (pre.val.take 64) n j (ov_spec.parents is) ws0 with hhp
  have hhpl : hp.length ≤ Std.Usize.max := by
    simp only [hhp, ov_spec.hashPairs, List.length_map, List.length_range]; omega
  let out : core.option.Option (alloc.vec.Vec Digest) := .Some (Slice.from hp hhpl)
  have hhash : ∀ (ws : Slice Digest) (ps : Slice Std.Usize),
      ws.val = ov_spec.windowsOf is xs.val pf.val → ps.val.map (·.val) = ov_spec.parents is →
      ov_closure.cloInst.call_once (ov_closure.clo c .Identity (sepAt pre n j)) (ws, ps) = ok out := by
    intro ws ps hws hps
    have hpl : ps.val.length = (ov_spec.parents is).length := by rw [← hps]; simp
    obtain ⟨v, hc, hvv⟩ := ov_closure.closure_eq c pre n j ws ps
      (by rw [hws, ← hws0, hws0l, hpl]) (by rw [hws, ← hws0]; exact hov)
    rw [hc]; congr 2; apply Slice.ext
    rw [Slice.from_val, hvv, hps, hws]
  obtain ⟨r, hr, hnc, hc⟩ := ov_recon.reconstruct_parents_spec ov_closure.cloInst
    (ov_closure.clo c .Identity (sepAt pre n j)) (.Some xs) xs pf idx w hw2 out hhash
  have he : CInst.reconstruct_parents c .Identity .binary (.Digests xs) (.Digests pf) idx w false
      (sepAt pre n j) = _ := ov_closure.reconstruct_parents_eq c .Identity xs pf idx w false
      (sepAt pre n j)
  rw [he]
  have hr' : tree.verify.reconstruct_parents ov_closure.digestClone ov_closure.digestClone
      ov_closure.cloInst xs pf (.Some xs) idx w 2#usize false
      (ov_closure.clo c .Identity (sepAt pre n j)) = ok r := hr
  rw [hr']
  simp only [bind_tc_ok, bind_ok]
  by_cases hcond : ov_spec.validQuery is w.val = true ∧ xs.val.length = is.length ∧
      pf.val.length = (ov_spec.sibs is).length
  · obtain ⟨-, -, hsome⟩ := hc hcond
    obtain ⟨ix, w', hrr, hix, hw'⟩ := hsome (Slice.from hp hhpl) rfl
      (by simp only [Slice.from_val, hhp, ov_spec.hashPairs, List.length_map, List.length_range, his])
    subst hrr
    refine ⟨_, rfl, ?_⟩
    simp only [layerVal]
    unfold ov_spec.verifyLevel
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hix, Slice.from_val]
    exact ⟨rfl, hw'⟩
  · have := hnc hcond
    subst this
    refine ⟨_, rfl, ?_⟩
    unfold ov_spec.verifyLevel
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]

/-! ## `verify` -/

abbrev CapInst := Collection.Insts.Ark_mcCore_1Layer_backendCapVerifierCapLayer
  LayerRef.Insts.CoreConvertFromSharedAVecArrayU832

/-- The backend's `reconstruct_parents` at level `j` (arity 2, no carry,
separator `for_layer(pre, n, j)`), as a pure function: its result where the
call succeeds (`recon_level` shows it does on every state the loop reaches). -/
def reconF (c : Collection) (pre : Array Std.U8 83#usize) (n j : Nat) (items proof : Layer)
    (idx : alloc.vec.Vec Std.Usize) (w : Std.Usize) :
    core.option.Option (Layer × alloc.vec.Vec Std.Usize × Std.Usize) :=
  match (CInst.reconstruct_parents c .Identity .binary items proof idx w false (sepAt pre n j)).match with
  | .ok r => r
  | _ => .None

theorem reconF_level (c : Collection) (pre : Array Std.U8 83#usize) (n j : Nat)
    (xs pf : alloc.vec.Vec Digest) (idx : alloc.vec.Vec Std.Usize) (w : Std.Usize)
    (hw : w.val = 2 ^ (j + 1)) (hv : ov_spec.validQuery (idx.val.map (·.val)) w.val = true) :
    CInst.reconstruct_parents c .Identity .binary (.Digests xs) (.Digests pf) idx w false
        (sepAt pre n j) = ok (reconF c pre n j (.Digests xs) (.Digests pf) idx w) ∧
      match reconF c pre n j (.Digests xs) (.Digests pf) idx w with
      | .None => ov_spec.verifyLevel sha256Bytes (pre.val.take 64) n j w.val
          (idx.val.map (·.val)) xs.val pf.val = none
      | .Some (a, b, c) => ov_spec.verifyLevel sha256Bytes (pre.val.take 64) n j w.val
          (idx.val.map (·.val)) xs.val pf.val = some (layerVal a, b.val.map (·.val)) ∧
          c.val = w.val / 2 := by
  obtain ⟨r, hr, hm⟩ := recon_level c pre n j xs pf idx w hw hv
  have : reconF c pre n j (.Digests xs) (.Digests pf) idx w = r := by unfold reconF; rw [hr, RustM.match.ok]
  rw [this]; exact ⟨hr, hm⟩

/-- `verify_direct` on the SHA-256 tree of family F, for a claimed length
`len = 2^d` and **every** cap, query and opening: the specification's verdict. -/
theorem verify_direct_spec (t : Sha256Tree) (d : Nat) (hd : 1 ≤ d)
    (har : t.arities.val = List.replicate d 2#usize) (hca : t.carry_allowed.val.length = d)
    (hcap : 1 ≤ t.cap_width.val) (hmax : t.max_message_len.val = Std.Usize.max)
    (hfp : t.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (cap : alloc.vec.Vec Digest) (len : Std.Usize) (hlen : len.val = 2 ^ d) (q : Slice Std.Usize)
    (opening : tree.open.Opening (alloc.vec.Vec Digest) Unit Layer) :
    tree.verify.TreeABDirectLeafLayerVecPClause0_AdapterKeyClause0_HasherKeyClause0_LayerN.verify_direct
      CInst DClone MHInst IntoInst CapInst t cap len q opening =
      ok (ov_spec.verify sha256Bytes (t.separator_prefix.val.take 64) d cap.val len.val
        (q.val.map (·.val)) opening.values.val opening.salts.val.length
        (opening.coset.val.map layerVal)) := by
  have hmaxd : 2 ^ d ≤ Std.Usize.max := by rw [← hlen]; scalar_tac
  have hd64 := d_lt_64 d hmaxd
  have harl : t.arities.val.length = d := by simp [har]
  have hfpl : t.floorplan.levels.val.length = d := by simp [hfp]
  have harr : ∀ x ∈ t.arities.val, x.val = 2 := by
    intro x hx; rw [har] at hx; rw [List.eq_of_mem_replicate hx]; rfl
  unfold tree.verify.TreeABDirectLeafLayerVecPClause0_AdapterKeyClause0_HasherKeyClause0_LayerN.verify_direct
  simp only [core_1.floorplan.Floorplan.depth, alloc.vec.Vec.len, rust_primitives.sequence.seq_len,
    bind_tc_ok, bind_ok]
  rw [eq_ok_of_spec (ov_query.is_valid_query_spec q len)]
  simp only [bind_tc_ok, bind_ok]
  unfold ov_spec.verify
  by_cases hq : ov_spec.validQuery (q.val.map (·.val)) len.val = true
  swap
  · simp only [Bool.not_eq_true] at hq; simp [hq]
  simp only [hq, ite_true, Bool.true_and, core.slice.Slice.len, rust_primitives.slice.slice_length,
    bind_tc_ok, bind_ok]
  -- Rust rejects a wrong value count up front; the specification rejects it
  -- at the bottom level, which needs one value per queried index.
  by_cases hv : opening.values.val.length = q.val.length
  swap
  · have : (Slice.len opening.values != Slice.len q) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; apply hv
      have := congrArg UScalar.val h; simpa [Slice.len] using this
    by_cases hc0 : opening.coset.val.length = d
    swap
    · simp [this, hc0]
    have hnone : ov_spec.verifyUp sha256Bytes (t.separator_prefix.val.take 64) len.val d len.val
        (q.val.map (·.val)) opening.values.val (opening.coset.val.map layerVal) = none := by
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      cases hcs : opening.coset.val.map layerVal with
      | nil => simp [ov_spec.verifyUp]
      | cons c cs => simp [ov_spec.verifyUp, ov_spec.verifyLevel, hv]
    simp [this, hnone]
  have hv' : (Slice.len opening.values != Slice.len q) = false := by
    have : Slice.len opening.values = Slice.len q := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, hv]
    simp [this]
  simp only [hv', Bool.false_eq_true, ite_false]
  by_cases hs : opening.salts.val.length = q.val.length
  swap
  · have : (Slice.len opening.salts != Slice.len q) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; apply hs
      have := congrArg UScalar.val h; simpa [Slice.len] using this
    simp [this, hs]
  have hs' : (Slice.len opening.salts != Slice.len q) = false := by
    have : Slice.len opening.salts = Slice.len q := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, hs]
    simp [this]
  simp only [hs', Bool.false_eq_true, ite_false, hs, beq_self_eq_true, Bool.true_and]
  by_cases hc : opening.coset.val.length = d
  swap
  · have : (Slice.len opening.coset != Slice.len t.floorplan.levels) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; apply hc
      have := congrArg UScalar.val h; simp [Slice.len] at this; rw [this, hfpl]
    simp [this, hc]
  have hc' : (Slice.len opening.coset != Slice.len t.floorplan.levels) = false := by
    have : Slice.len opening.coset = Slice.len t.floorplan.levels := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, hc, hfpl]
    simp [this]
  simp only [hc', Bool.false_eq_true, ite_false, List.length_map, hc, beq_self_eq_true,
    Bool.true_and]
  obtain ⟨o, hpo, flags, hof, hfl⟩ := exists_of_spec (placement_for_spec CInst t len harr
    (by omega) (by omega) hcap (by rw [hlen, harl]) (by rw [hmax]; scalar_tac))
  subst hof
  rw [hpo]
  simp only [bind_tc_ok, bind_ok, core_1.floorplan.Floorplan.impl.levels,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, vec_digest_clone_eq, IntoInst,
    core.convert.Into.Blanket, core.convert.Into.Blanket.into,
    Layer.Insts.CoreConvertFromVecArrayU832.from]
  have hfl' : flags.val = List.replicate d false := by rw [hfl, harl]
  have hlev : ∀ j (hj : j < t.floorplan.levels.val.length),
      t.floorplan.levels.val[j] = (AdapterKey.Identity, HasherKey.binary) := by
    intro j hj; simp only [hfp, List.getElem_replicate]
  have hflj : ∀ j (hj : j < flags.val.length), flags.val[j] = false := by
    intro j hj; simp only [hfl', List.getElem_replicate]
  have hpar : ∀ (j : Nat) (w : Std.Usize) (idx : alloc.vec.Vec Std.Usize) (xs pf : List Digest)
      (ys : List Digest) (ps : List Nat),
      ov_spec.verifyLevel sha256Bytes (t.separator_prefix.val.take 64) len.val j w.val
        (idx.val.map (·.val)) xs pf = some (ys, ps) → ps = ov_spec.parents (idx.val.map (·.val)) := by
    intro j w idx xs pf ys ps h
    unfold ov_spec.verifyLevel at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · cases h
  repeat erw [bind_ok]
  rw [ov_verifyloop.verify_levels_spec_inv CInst CapInst t.layer_backend t.floorplan.levels
    t.separator_prefix flags cap len q (.Digests opening.values) opening.coset
    (fun j => sepAt t.separator_prefix len.val j) (reconF t.layer_backend t.separator_prefix len.val)
    (fun items idx w => ov_spec.capCheck cap.val (layerVal items) (idx.val.map (·.val)) w.val)
    (fun k _ idx w => w.val = 2 ^ k ∧ ov_spec.validQuery (idx.val.map (·.val)) w.val = true)
    (by rw [hc, hfpl]) (by rw [hfl', hfpl]; simp)
    (fun l hl => for_layer_eq _ _ _ (by omega))
    ⟨by rw [hfpl, hlen], by simpa [ov_verifyloop.toVec] using hq⟩ ?hrec ?hpres ?hcv]
  · congr 1
    rw [verifyFold_eq sha256Bytes (t.separator_prefix.val.take 64) len.val
      (reconF t.layer_backend t.separator_prefix len.val)
      (fun items idx w => ov_spec.capCheck cap.val (layerVal items) (idx.val.map (·.val)) w.val)
      ?hR (ov_spec.capCheck cap.val) (fun _ _ _ => rfl) opening.coset.val (.Digests opening.values)
      (ov_verifyloop.toVec q) len (by rw [hc, hlen]) (by simpa [ov_verifyloop.toVec] using hq)]
    · simp only [ov_verifyloop.toVec, layerVal, hc, List.length_map, Slice.from_val]
      rfl
    case hR =>
      intro j xs pf idx w hw hv
      exact (reconF_level t.layer_backend t.separator_prefix len.val j xs pf idx w hw hv).2
  case hrec =>
    intro j hj items idx w hP
    rw [hlev j hj, hflj j (by rw [hfl']; simp; omega)]
    cases items with | Digests xs =>
    generalize opening.coset.val[t.floorplan.levels.val.length - 1 - j]'(by omega) = cj
    cases cj with | Digests pf =>
    exact (reconF_level t.layer_backend t.separator_prefix len.val j xs pf idx w hP.1 hP.2).1
  case hpres =>
    intro j hj items idx w next ni nw hP hrec
    cases items with | Digests xs =>
    revert hrec
    generalize opening.coset.val[t.floorplan.levels.val.length - 1 - j]'(by omega) = cj
    cases cj with | Digests pf =>
    intro hrec
    have h := (reconF_level t.layer_backend t.separator_prefix len.val j xs pf idx w hP.1 hP.2).2
    rw [hrec] at h
    obtain ⟨h1, h2⟩ := h
    have hni := hpar j w idx _ _ _ _ h1
    have hw2 : w.val % 2 = 0 := by rw [hP.1, Nat.pow_succ]; simp
    refine ⟨by rw [h2, hP.1, Nat.pow_succ]; simp, ?_⟩
    rw [hni, h2]
    exact ov_complete.validQuery_parents hP.2 hw2
  case hcv =>
    intro items idx w _
    cases items with | Digests v =>
    exact eq_ok_of_spec (ov_cap.collection_verify_cap_spec t.layer_backend cap v idx w)

/-- `pid ‖ sid`: the first 64 bytes of the separator prefix `Sha256Config::tree` builds. -/
theorem ids_eq (config : hashers.sha256_byte_layout.Sha256Config) (t : Sha256Tree)
    (hpre : t.separator_prefix.val =
      config.protocol_id.val ++ config.session_id.val ++ List.replicate 19 0#u8) :
    t.separator_prefix.val.take 64 = config.protocol_id.val ++ config.session_id.val := by
  have h1 : config.protocol_id.val.length = 32 := by simp
  have h2 : config.session_id.val.length = 32 := by simp
  rw [hpre, List.take_append_of_le_length (by simp [h1, h2])]
  exact List.take_of_length_le (by simp [h1, h2])

/-- **`verify`.** `extraction::direct::verify` on a config of family F, for the
claimed length `len = 2^d` and **every** cap, query and opening, malformed
ones included, returns `Ok` of the specification's verdict `ov_spec.verify`
(with `H = sha256Bytes`, `ids = pid ‖ sid`). The Rust verifier accepts
exactly what the specification accepts. -/
theorem verify_spec (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) (hd : 1 ≤ d)
    (hfp : config.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (hcap : 1 ≤ config.cap_width.val)
    (cap : alloc.vec.Vec Digest) (len : Std.Usize) (hlen : len.val = 2 ^ d)
    (query : Slice Std.Usize) (opening : tree.open.Opening (alloc.vec.Vec Digest) Unit Layer) :
    extraction.direct.verify config cap len query opening ⦃ r =>
      r = .Ok (ov_spec.verify sha256Bytes (config.protocol_id.val ++ config.session_id.val) d
        cap.val len.val (query.val.map (·.val)) opening.values.val opening.salts.val.length
        (opening.coset.val.map layerVal)) ⦄ := by
  unfold extraction.direct.verify
  step with config_tree_spec config d hd (by have := commit_proof.d_lt_64 d (by rw [← hlen]; scalar_tac); omega) hfp as ⟨ r, t, hr, har, hca, hcw, hfpt, hlb, hpre, htmax ⟩
  simp only [hr, core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_tc_ok, bind_ok]
  have hv := verify_direct_spec t d hd har hca (hcw ▸ hcap) htmax (hfpt ▸ hfp) cap len hlen query
    opening
  rw [ids_eq config t hpre] at hv
  rw [show tree.verify.TreeABDirectLeafLayerVecPClause0_AdapterKeyClause0_HasherKeyClause0_LayerN.verify_direct
      CInst DClone MHInst IntoInst CapInst t cap len query opening = _ from hv]
  simp only [bind_tc_ok, bind_ok, Aeneas.Std.WP.spec_ok]

/-- **Round trip.** On a config of family F and a message of `2^d` digests,
`commit` succeeds; `open` at any valid query, with the trapdoor `commit`
returned, succeeds; and `verify` of that opening against the commitment, at the
message length, returns `Ok(true)`. -/
theorem commit_open_verify_complete (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat)
    (hd : 1 ≤ d)
    (hfp : config.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (hcap : 1 ≤ config.cap_width.val)
    (msg : alloc.vec.Vec Digest) (hmsg : msg.val.length = 2 ^ d) (query : Slice Std.Usize)
    (hq : ov_spec.validQuery (query.val.map (·.val)) (2 ^ d) = true) (len : Std.Usize)
    (hlen : len.val = 2 ^ d) :
    ∃ out, extraction.direct.commit config (.Digests msg) = ok (.Ok out) ∧
      ∃ opening, extraction.direct.open config msg out.trapdoor query = ok (.Ok opening) ∧
        extraction.direct.verify config out.commitment len query opening = ok (.Ok true) := by
  set ids := config.protocol_id.val ++ config.session_id.val
  obtain ⟨c, hc, out, rfl, hcm, hlay⟩ := exists_of_spec (commit_proof.commit_spec config d hd hfp hcap msg hmsg)
  refine ⟨out, hc, ?_⟩
  have hok := trapdoorOk_of_commit sha256Bytes ids d msg.val hmsg out.trapdoor.layers.val hlay
  obtain ⟨o, ho, hor⟩ := exists_of_spec (open_spec config d hd hfp hcap msg hmsg out.trapdoor query)
  unfold OpenResult at hor
  rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ite_eq_left_of_eq_true _ _ (eq_true hok)] at hor
  obtain ⟨opening, rfl, hv, hs, hcs⟩ := hor
  refine ⟨opening, ho, ?_⟩
  obtain ⟨r, hr, hrv⟩ := exists_of_spec (verify_spec config d hd hfp hcap out.commitment len hlen query opening)
  rw [hr, hrv, hv, hs, hcs, hcm, hlay, hlen]
  congr 2
  have := ov_complete.complete sha256Bytes ids d msg.val hmsg (query.val.map (·.val)) hq
  simpa using this

/-- The query and length hypotheses of the main theorems can be met (with the
config and message of `commit_proof.commit_spec`'s example, `d = 1`): query
`[0]` and length `2`. -/
example : ∃ (query : Slice Std.Usize) (len : Std.Usize),
    ov_spec.validQuery (query.val.map (·.val)) (2 ^ 1) = true ∧ len.val = 2 ^ 1 :=
  ⟨Slice.from [0#usize] (by simp; scalar_tac), 2#usize, by decide, by simp⟩

end ark_mc.ov_main
