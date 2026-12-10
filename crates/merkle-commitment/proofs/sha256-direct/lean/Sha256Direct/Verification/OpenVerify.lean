import Sha256Direct.Verification.OpenVerifyComplete
import Sha256Direct.Verification.OpenLoop
import Sha256Direct.Verification.Siblings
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
  cases hc : alloc.vec.Vec.Insts.CoreCloneClone.clone
      (core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone) v with
  | ok w =>
    rw [hc] at h
    simp only [bind_tc_ok] at h
    have : Layer.Digests w = Layer.Digests v := by injection h
    injection this with h'
    rw [h']
  | fail e => rw [hc] at h; cases h
  | div => rw [hc] at h; cases h

/-! ## The coset loop on the SHA-256 backend -/

abbrev CInst := Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83

/-- The backend's `select_siblings` at arity 2, no carry, as a pure function
(its result where the call succeeds, which `layer_select_siblings_spec` shows
on every argument the coset loop reaches). -/
def selF (c : Collection) (_a : Nat) (x y : Layer) (tr : alloc.vec.Vec Std.Usize) :
    Layer × Option Layer × alloc.vec.Vec Std.Usize :=
  match CInst.select_siblings c x y tr 2#usize false with
  | ok r => r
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
    ∃ s ix, CInst.select_siblings c (.Digests xs) (.Digests ds) tr 2#usize false =
        ok (.Digests s, .None, ix) ∧
      selF c 2 (.Digests xs) (.Digests ds) tr = (.Digests s, none, ix) ∧
      s.val = (ov_spec.sibs (tr.val.map (·.val))).map (fun i => xs.val.getD i default) ∧
      ix.val.map (·.val) = ov_spec.parents (tr.val.map (·.val)) := by
  obtain ⟨s, ix, h, hs, hix⟩ := ov_siblings.layer_select_siblings_spec c xs ds tr hv he hd
  exact ⟨s, ix, h, by simp only [selF, h], hs, hix⟩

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
    rust_primitives.sequence.seq_to_slice, bind_tc_ok]
  apply WP.spec_mono (ov_openloop.collect_coset_spec CInst t.layer_backend t.arities (.Digests msg)
    layers flags q (selF t.layer_backend)
    (fun j tr => ov_spec.validQuery (tr.val.map (·.val)) (2 ^ (j + 1)) = true)
    (by rw [hfl, hd]; simp) (by rw [hfl]; intro b hb; exact List.eq_of_mem_replicate hb)
    (by rw [hd, hL]) ?h0 ?hsel ?hR)
  · intro r hr
    rw [hr, hd, har]
    have := cosetFrom_eq t.layer_backend msg layers.val d hmsg hL hLk d le_rfl
      ⟨q.val, by have := q.property; simpa using this⟩ (fun _ => hq)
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

end ark_mc.ov_main
