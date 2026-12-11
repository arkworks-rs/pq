import Sha256Direct.Verification.OpenVerifySpec
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.unusedSimpArgs false

/-! # The verifier's per-level hashing for the SHA-256 collection

Rust: `src/macros/collection.rs` (`hash_input`, `reconstruct_with_hasher` and
its closure, `reconstruct`, `Collection::reconstruct_parents_dispatch`, the
`LayerBackend` instance's `reconstruct_parents`).

1. `closure_spec`: the closure `reconstruct_parents` calls on
   `(windows, parents)`, for the arity-2 hasher and a layer separator
   `sepAt pre n lvl`, returns `Some` of `ov_spec.hashPairs`.
2. `reconstruct_parents_eq`: the backend's `reconstruct_parents` at
   `(Identity, binary)`, `carry = false`, is `tree.verify.reconstruct_parents`
   at arity `2` with that closure, its result mapped into `Layer::Digests`.
   `binary_arity_eq`, `backend_arity_binary_eq`: the binary hasher's arity is 2. -/

namespace ark_mc.ov_closure
open hashers.sha256_byte_layout.collection level_spec commit_proof

/-- `Clone` of a digest (`[u8; 32]`). -/
abbrev digestClone : core.clone.Clone Digest :=
  core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone

/-- The arity-2 SHA-256 node's `InternalLayerHasher` instance. -/
abbrev binInst := hashers.sha256_byte_layout.Sha256Node.Insts.Ark_mcCore_1HasherInternalLayerHasherSliceArrayU832VecArrayU83283
  2#usize 147#usize

/-- The closure type of `reconstruct_with_hasher` at `T = U = Digest`, arity 2. -/
abbrev Clo := reconstruct_with_hasher.closure Digest Digest
  (hashers.sha256_byte_layout.Sha256Node 2#usize 147#usize) (Slice Digest)

/-- The closure's `FnOnce` instance, with the instances `reconstruct` passes
for `HasherKey::binary` (and `reconstruct_parents_dispatch` for `T`). -/
abbrev cloInst : core.ops.function.FnOnce Clo (Slice Digest × Slice Std.Usize)
    (core.option.Option (alloc.vec.Vec Digest)) :=
  reconstruct_with_hasher.closure.Insts.CoreOpsFunctionFnOncePairSharedSliceSharedSliceUsizeOptionVec
    digestClone digestClone binInst
    SliceArrayU832.Insts.Ark_mcHashersSha256_byte_layoutCollectionLayerInput
    SliceArrayU832.Insts.Ark_mcHashersSha256_byte_layoutCollectionLayerInput
    (core.convert.Into.Blanket Layer.Insts.CoreConvertFromVecArrayU832)
    LayerRef.Insts.CoreConvertFromSharedASliceArrayU832

/-- The closure value `reconstruct_with_hasher` builds: the collection, the
adapter key, the hasher and the layer separator. -/
def clo (c : Collection) (a : AdapterKey) (sep : core_1.separator.Separator 83#usize) : Clo :=
  (c, a, c.binary, sep)

/-- The queried separator `sep.for_queried(parents)` of a layer separator. -/
def qsep (pre : Array Std.U8 83#usize) (n lvl : Nat) (ps : Slice Std.Usize) :
    core_1.separator.Separator 83#usize :=
  { sepAt pre n lvl with indices := .Some ps, first := 0#usize }

theorem for_queried_eq (pre : Array Std.U8 83#usize) (n lvl : Nat) (ps : Slice Std.Usize) :
    core_1.separator.Separator.for_queried (sepAt pre n lvl) ps = ok (qsep pre n lvl ps) := rfl

theorem indexVal_qsep (pre : Array Std.U8 83#usize) (n lvl : Nat) (ps : Slice Std.Usize) (v : Nat) :
    spec.indexVal (qsep pre n lvl ps) v = (ps.val.getD v 0#usize).val := by
  simp [spec.indexVal, qsep]

/-- The vertex input `hash_layer` builds for vertex `v` under the queried
separator is `nodeInput` at the global index `ps[v]`, for a vertex with two
children. -/
theorem vertexInput_qsep (pre : Array Std.U8 83#usize) (ids : List Std.U8)
    (hids : pre.val.take 64 = ids) (n lvl : Nat) (ps : Slice Std.Usize) (xs : List Digest) (v : Nat)
    (hv : 2 * v + 1 < xs.length) :
    vertexInput (nodeSep (qsep pre n lvl ps) v (vertexChildren xs 2 v).length).val xs 2 v =
      commit_spec.nodeInput ids n lvl (ps.val.getD v 0#usize).val (xs.getD (2 * v) default)
        (xs.getD (2 * v + 1) default) := by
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
  simp only [vertexInput, nodeSep, indexVal_qsep]
  simp only [qsep, sepAt, flat]
  rw [hch]
  simp only [commit_spec.nodeInput, commit_proof.le_eq, ← hids,
    List.getD_eq_getElem _ _ (show 2 * v < xs.length by omega), List.getD_eq_getElem _ _ hv]
  simp [List.take_append, spec.le_length, hpl, List.take_take,
    List.take_of_length_le (show (spec.le 8 n).length ≤ 10 by simp [spec.le_length])]

/-- `hashPairs` written as `hash_layer` computes it (`⌈2p / 2⌉ = p` vertices). -/
theorem hashPairs_eq (pre : Array Std.U8 83#usize) (ids : List Std.U8)
    (hids : pre.val.take 64 = ids) (n lvl : Nat) (ps : Slice Std.Usize) (ws : List Digest)
    (hw : ws.length = 2 * ps.val.length) :
    (List.range ((ws.length + 2 - 1) / 2)).map
        (fun v => sha256Bytes (vertexInput (nodeSep (qsep pre n lvl ps) v
          (vertexChildren ws 2 v).length).val ws 2 v)) =
      ov_spec.hashPairs sha256Bytes ids n lvl (ps.val.map (·.val)) ws := by
  simp only [ov_spec.hashPairs, List.length_map]
  rw [show (ws.length + 2 - 1) / 2 = ps.val.length by omega]
  apply List.map_congr_left
  intro v hv
  simp only [List.mem_range] at hv
  rw [vertexInput_qsep pre ids hids n lvl ps ws v (by omega)]
  congr 2
  simp [List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem hv]; rfl

/-- **The closure.** `reconstruct_with_hasher`'s closure for the collection
`c`, the identity adapter, the arity-2 hasher `c.binary` and the layer
separator `sepAt pre n lvl` (what `for_layer` returns, `for_layer_eq`), called
on windows `ws` and parents `ps`, returns `Some` of `hashPairs`: parent `ps[k]`
hashed from `ws[2k]`, `ws[2k+1]`.

Preconditions, both met by every call `reconstruct_parents` makes at arity 2
(it pushes two windows per parent) on a layer that fits in memory:
`|ws| = 2·|ps|` and `|ws| + 18 ≤ usize::MAX` (no overflow in `hash_layer`'s
`v·2 + 2` and `hash_all`'s chunk loop). -/
theorem closure_spec (c : Collection) (pre : Array Std.U8 83#usize) (n lvl : Nat)
    (ws : Slice Digest) (ps : Slice Std.Usize)
    (hw : ws.val.length = 2 * ps.val.length) (hov : ws.val.length + 18 ≤ Std.Usize.max) :
    cloInst.call_once (clo c .Identity (sepAt pre n lvl)) (ws, ps) ⦃ r => ∃ v, r = .Some v ∧
      v.val = ov_spec.hashPairs sha256Bytes (pre.val.take 64) n lvl (ps.val.map (·.val)) ws.val ⦄ := by
  simp only [cloInst, clo,
    reconstruct_with_hasher.closure.Insts.CoreOpsFunctionFnOncePairSharedSliceSharedSliceUsizeOptionVec.call_once,
    LayerRef.Insts.CoreConvertFromSharedASliceArrayU832.from, for_queried_eq, hash_input,
    SliceArrayU832.Insts.Ark_mcHashersSha256_byte_layoutCollectionLayerInput.borrow_layer,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, bind_tc_ok, bind_ok,
    uncurry_apply_pair]
  change (do
    let t ← hashers.sha256_byte_layout.Sha256Node.Insts.Ark_mcCore_1HasherInternalLayerHasherSliceArrayU832VecArrayU83283.hash_layer
          c.binary (qsep pre n lvl ps) ws
    ok (core.option.Option.Some t)) ⦃ r => _ ⦄
  step with hash_layer_hashes_vertices sha256Bytes hash_all_hashes (ARITY := 2#usize)
    (ENCODED := 147#usize) c.binary (qsep pre n lvl ps) ws
    (fun v => nodeSep (qsep pre n lvl ps) v (vertexChildren ws.val 2 v).length)
    (fun v => childCount ws.val v)
    as ⟨ out, hout ⟩
  · intro v; simp [childCount_val]
  · intro v hv
    have hidx : spec.indexPre (qsep pre n lvl ps) v.val := by
      simp only [spec.indexPre, qsep]
      have : (2#usize).val = 2 := by simp
      rw [this] at hv
      simp; omega
    have hc : (childCount ws.val v.val).val < 256 := by
      rw [childCount_val]
      have : (vertexChildren ws.val 2 v.val).length ≤ 2 := by simp [vertexChildren]
      omega
    obtain ⟨y, hy, hyv⟩ := exists_of_spec (for_node_spec (qsep pre n lvl ps) v
      (childCount ws.val v.val) (by simp) hidx hc)
    rw [hy]; congr 1; apply Aeneas.Std.Array.ext
    simp only [nodeSep, Array.from_val]
    rw [hyv, childCount_val]; rfl
  · intro v hv
    have hb : (qsep pre n lvl ps).buf.val.length = 83 := by simp
    simp only [nodeSep, Array.from_val]
    rw [List.append_assoc, List.take_append_of_le_length (by simp [hb]), List.take_take]
    rfl
  refine ⟨out, rfl, ?_⟩
  rw [hout]
  exact hashPairs_eq pre _ rfl n lvl ps ws.val hw

/-- `closure_spec` as an equation. -/
theorem closure_eq (c : Collection) (pre : Array Std.U8 83#usize) (n lvl : Nat)
    (ws : Slice Digest) (ps : Slice Std.Usize)
    (hw : ws.val.length = 2 * ps.val.length) (hov : ws.val.length + 18 ≤ Std.Usize.max) :
    ∃ v : alloc.vec.Vec Digest,
      cloInst.call_once (clo c .Identity (sepAt pre n lvl)) (ws, ps) = ok (.Some v) ∧
      v.val = ov_spec.hashPairs sha256Bytes (pre.val.take 64) n lvl (ps.val.map (·.val)) ws.val := by
  obtain ⟨r, hr, v, rfl, hv⟩ := exists_of_spec (closure_spec c pre n lvl ws ps hw hov)
  exact ⟨v, hr, hv⟩

/-- The hypotheses of `closure_spec` are satisfiable: two windows, one parent. -/
example : ∃ (ws : Slice Digest) (ps : Slice Std.Usize),
    ws.val.length = 2 * ps.val.length ∧ ws.val.length + 18 ≤ Std.Usize.max :=
  ⟨Slice.from [default, default] (by simp; scalar_tac), Slice.from [0#usize] (by simp; scalar_tac),
    by simp [Slice.from_val], by simp [Slice.from_val]; scalar_tac⟩

/-- The arity-2 SHA-256 node's `arity()` is 2. -/
theorem binary_arity_eq (h : hashers.sha256_byte_layout.Sha256Node 2#usize 147#usize) :
    binInst.arity h = ok 2#usize := rfl

/-- The backend's `arity(HasherKey::binary)` is 2. -/
theorem backend_arity_binary_eq (c : Collection) :
    Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.arity c
      .binary = ok 2#usize := rfl

/-- **The wrappers.** The SHA-256 collection's `LayerBackend::reconstruct_parents`
at the arity-2 key, on digest layers `xs` (tracked values) and `pf` (proof),
is `tree::verify::reconstruct_parents` at arity 2 with the extracted `Clone`
instances, the closure instance `cloInst` and the closure value
`clo c a sep`, on the same slices (`carried_items = Some xs`), its digest
vector put back into `Layer::Digests`. Holds for every adapter key, width,
carry flag and separator; compose with a spec of
`tree.verify.reconstruct_parents` and with `closure_spec`. -/
theorem reconstruct_parents_eq (c : Collection) (a : AdapterKey) (xs pf : alloc.vec.Vec Digest)
    (indices : Slice Std.Usize) (width : Std.Usize) (carry : Bool)
    (sep : core_1.separator.Separator 83#usize) :
    Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.reconstruct_parents
        c a .binary (.Digests xs) (.Digests pf) indices width carry sep =
      (do
        let r ← tree.verify.reconstruct_parents digestClone digestClone cloInst xs pf (.Some xs)
          indices width 2#usize carry (clo c a sep)
        ok (match r with
          | .None => .None
          | .Some (v, ix, w) => .Some (Layer.Digests v, ix, w))) := by
  simp only [Collection.Insts.Ark_mcCore_1Layer_backendLayerBackendAdapterKeyHasherKeyLayer83.reconstruct_parents,
    Collection.reconstruct_parents_dispatch, Layer.as_layer_ref, reconstruct, reconstruct_with_hasher,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, bind_tc_ok,
    LayerRef.Insts.CoreConvertFromSharedASliceArrayU832.from,
    SliceArrayU832.Insts.Ark_mcHashersSha256_byte_layoutCollectionLayerInput.borrow_layer,
    hashers.sha256_byte_layout.Sha256Node.Insts.Ark_mcCore_1HasherInternalLayerHasherSliceArrayU832VecArrayU83283.arity]
  simp only [clo, cloInst, digestClone, binInst]
  repeat erw [bind_ok]
  congr 1
  funext r
  rcases r with _ | ⟨v, ix, w⟩ <;>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
      core.convert.Into.Blanket.into, Layer.Insts.CoreConvertFromVecArrayU832.from]

end ark_mc.ov_closure
