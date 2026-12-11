import Sha256Direct.Extraction
import Sha256Direct.Verification.OvSpec
import Sha256Direct.Verification.Level
import Sha256Direct.Verification.Cap
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.unusedSimpArgs false

/-! # The verify level loop, over an abstract layer backend

`tree::verify::verify_levels` for any `LayerBackend` and `CapVerifier`: the
backend calls are hypotheses (`hsep`, `hrec`, `hcv`), and the conclusion is
that the function returns `ok` of the pure fold `verifyFold`.

Where the hypotheses come from for the SHA-256 tree (`extraction::direct`):
* `hcoset`: `verify_direct` returns `false` before the loop unless
  `opening.coset.len() == d`; `hflags`: `placement_for` (`Placement.lean`).
* `hsep`: `Commit.lean`'s `for_layer_eq` (levels below `65536`).
* `hcv`: `Cap.lean`'s `collection_verify_cap_spec`, with no precondition
  (see the `example` at the end of this file).
* `hrec`/`hpres`: the concrete `reconstruct_parents`; not discharged here. The
  Rust function never panics on its arguments (it returns `None`), but its Lean
  model can fail on extreme inputs (e.g. a `Vec::push` past `usize::MAX`), so
  for that backend use `verify_levels_spec_inv` with a `P` that bounds the
  state rather than the universal `verify_levels_spec`. -/

namespace ark_mc.ov_verifyloop

/-- The levels `d-1` down to `0`, consuming the coset bottom first: the head of
`cs` is the proof of level `cs.length - 1`. Stops with `false` at the first
`None`; at the end, compares the cap with `cv`. -/
def verifyFold {L : Type}
    (recon : Nat → L → L → alloc.vec.Vec Std.Usize → Std.Usize →
      core.option.Option (L × alloc.vec.Vec Std.Usize × Std.Usize))
    (cv : L → alloc.vec.Vec Std.Usize → Std.Usize → Bool) :
    List L → L → alloc.vec.Vec Std.Usize → Std.Usize → Bool
  | [], items, indices, width => cv items indices width
  | c :: cs, items, indices, width =>
    match recon cs.length items c indices width with
    | .None => false
    | .Some (next, nextIndices, nextWidth) => verifyFold recon cv cs next nextIndices nextWidth

/-- The query as the vector `q.to_vec()` returns. -/
def toVec (q : Slice Std.Usize) : alloc.vec.Vec Std.Usize := Slice.from q.val q.property

theorem to_vec_spec (q : Slice Std.Usize) :
    alloc.slice.Slice.to_vec core.Usize.Insts.CoreCloneClone q = ok (toVec q) := by
  simp only [alloc.slice.Slice.to_vec, alloc.slice.Dummy.to_vec,
    rust_primitives.sequence.seq_empty, rust_primitives.sequence.seq_extend,
    alloc.vec.from_seq]
  rw [level_spec.mapM_ok_eq core.Usize.Insts.CoreCloneClone.clone (fun x => rfl)]
  have h : ((Slice.new Std.Usize).val ++ q.val).length ≤ Std.Usize.max := by
    simp only [Slice.new_val, List.nil_append]; exact q.property
  erw [bind_ok]
  rw [RustM.match.ok]
  simp only [h, ↓reduceDIte]
  erw [bind_ok]
  congr 1

/-- `verify_levels` returns `ok` of the pure fold `verifyFold`, for any
backend, under hypotheses on the backend calls the loop actually makes.

`P j items indices width` is an invariant of the loop state on entry to level
`j - 1` (so `P d` holds of the initial state and `P 0` of the state handed to
`verify_cap`); the backend hypotheses are required only for states satisfying
it, and at level `j` only with the proof the loop passes, `coset[d-1-j]`. With
`P` constantly `True` this is `verify_levels_spec` below; a concrete backend
whose calls can fail on some inputs (e.g. by overflowing on layers of length
near `usize::MAX`) picks a `P` that bounds the state. -/
theorem verify_levels_spec_inv {B Cap AK HK L : Type} {N : Std.Usize}
    (inst : core_1.layer_backend.LayerBackend B AK HK L N)
    (capInst : core_1.layer_backend.CapVerifier B Cap L) (backend : B)
    (levels : Slice (AK × HK)) (pfx : Array Std.U8 N) (flags : Slice Bool) (cap : Cap)
    (len : Std.Usize) (q : Slice Std.Usize) (initial : L) (coset : Slice L)
    (seps : Nat → core_1.separator.Separator N)
    (recon : Nat → L → L → alloc.vec.Vec Std.Usize → Std.Usize →
      core.option.Option (L × alloc.vec.Vec Std.Usize × Std.Usize))
    (cv : L → alloc.vec.Vec Std.Usize → Std.Usize → Bool)
    (P : Nat → L → alloc.vec.Vec Std.Usize → Std.Usize → Prop)
    (hcoset : coset.val.length = levels.val.length)
    (hflags : flags.val.length = levels.val.length)
    (hsep : ∀ l : Std.Usize, l.val < levels.val.length →
      core_1.separator.Separator.for_layer pfx len (UScalar.cast .U16 l) = ok (seps l.val))
    (hP : P levels.val.length initial (toVec q) len)
    (hrec : ∀ (j : Nat) (hj : j < levels.val.length) (items : L)
      (indices : alloc.vec.Vec Std.Usize) (width : Std.Usize),
      P (j + 1) items indices width →
      inst.reconstruct_parents backend levels.val[j].1 levels.val[j].2 items
          (coset.val[levels.val.length - 1 - j]'(by omega))
          (indices : Slice Std.Usize) width (flags.val[j]'(by omega)) (seps j) =
        ok (recon j items (coset.val[levels.val.length - 1 - j]'(by omega)) indices width))
    (hpres : ∀ (j : Nat) (hj : j < levels.val.length) (items : L)
      (indices : alloc.vec.Vec Std.Usize) (width : Std.Usize) (next : L)
      (nextIndices : alloc.vec.Vec Std.Usize) (nextWidth : Std.Usize),
      P (j + 1) items indices width →
      recon j items (coset.val[levels.val.length - 1 - j]'(by omega)) indices width =
        .Some (next, nextIndices, nextWidth) →
      P j next nextIndices nextWidth)
    (hcv : ∀ (items : L) (indices : alloc.vec.Vec Std.Usize) (width : Std.Usize),
      P 0 items indices width →
      capInst.verify_cap backend cap items (indices : Slice Std.Usize) width =
        ok (cv items indices width)) :
    tree.verify.verify_levels inst capInst backend levels pfx flags cap len q initial coset =
      ok (verifyFold recon cv coset.val initial (toVec q) len) := by
  apply level_spec.eq_ok_of_spec
  unfold tree.verify.verify_levels tree.verify.verify_levels_loop
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, to_vec_spec, bind_tc_ok, bind_ok]
  have hd : (Slice.len levels).val = levels.val.length := by simp [Slice.len]
  set full := verifyFold recon cv coset.val initial (toVec q) len with hfull
  apply loop.spec_decr_nat
    (fun p : L × Std.Usize × alloc.vec.Vec Std.Usize × Std.Usize => p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ levels.val.length ∧ P p.2.2.2.val p.1 p.2.2.1 p.2.1 ∧
      verifyFold recon cv (coset.val.drop (levels.val.length - p.2.2.2.val)) p.1 p.2.2.1 p.2.1 =
        full)
  · rintro ⟨items, width, indices, j⟩ ⟨hj, hPj, hinv⟩
    simp only at hj hPj hinv
    unfold tree.verify.verify_levels_loop.body
    split
    · rename_i hpos
      simp only [gt_iff_lt] at hpos
      have hpos' : 0 < j.val := by scalar_tac
      simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
        rust_primitives.sequence.seq_to_slice, lift, bind_tc_ok, bind_ok]
      step as ⟨ j1, hj1 ⟩
      have hj1lt : j1.val < levels.val.length := by omega
      step as ⟨ p, hb1, hp ⟩
      obtain ⟨a, h⟩ := p
      simp only [hsep j1 hj1lt, bind_tc_ok, bind_ok]
      step as ⟨ i1, hi1 ⟩
      step as ⟨ i2, hi2 ⟩
      have hi2v : i2.val = levels.val.length - j.val := by scalar_tac
      step as ⟨ t, hb2, ht ⟩
      erw [bind_ok]
      step as ⟨ b, hb3, hb ⟩
      have hjj : j1.val + 1 = j.val := by omega
      have hPj' : P (j1.val + 1) items indices width := by rw [hjj]; exact hPj
      have htc : coset.val[levels.val.length - 1 - j1.val]'(by omega) = t := by
        rw [ht]; congr 1; omega
      have hr := hrec j1.val hj1lt items indices width hPj'
      have hpr := hpres j1.val hj1lt items indices width
      simp only [← hp, ← hb, htc] at hr hpr
      simp only [hr, bind_tc_ok, bind_ok]
      have hdrop : coset.val.drop (levels.val.length - j.val) =
          t :: coset.val.drop (levels.val.length - j1.val) := by
        rw [ht, List.drop_eq_getElem_cons (by omega)]
        congr 2 <;> omega
      have hlen : (coset.val.drop (levels.val.length - j1.val)).length = j1.val := by
        simp; omega
      rw [hdrop, verifyFold, hlen] at hinv
      revert hinv
      cases hrc : recon j1.val items t indices width with
      | none => intro hinv; simp [WP.spec_ok, hinv]
      | some r =>
        obtain ⟨nx, ni, nw⟩ := r
        intro hinv
        simp only at hinv
        simp only [WP.spec_ok]
        simp only [uncurry_apply_pair, WP.uncurry'_pair, Aeneas.Std.WP.spec_ok]
        refine ⟨by omega, hpr nx ni nw hPj' hrc, hinv, by omega⟩
    · rename_i hz
      have hj0 : j.val = 0 := by scalar_tac
      rw [hj0] at hPj
      simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
        rust_primitives.sequence.seq_to_slice, bind_tc_ok, bind_ok]
      erw [bind_ok]
      rw [hcv _ _ _ hPj, bind_ok, Aeneas.Std.WP.spec_ok]
      rw [← hinv, hj0, Nat.sub_zero, List.drop_of_length_le (by omega)]
      rfl
  · refine ⟨by simp [hd], by simpa [hd] using hP, ?_⟩
    simp [hd, full]

/-- `verify_levels` with the backend hypotheses stated for all arguments: the
shape of `Commit.lean`'s `hash_levels_spec_bounded`. These universal hypotheses hold for a
backend whose `reconstruct_parents` and `verify_cap` never fail (the Rust
functions return `None`/`false` rather than panic); when the backend's Lean
model can fail on extreme inputs, use `verify_levels_spec_inv` instead. -/
theorem verify_levels_spec {B Cap AK HK L : Type} {N : Std.Usize}
    (inst : core_1.layer_backend.LayerBackend B AK HK L N)
    (capInst : core_1.layer_backend.CapVerifier B Cap L) (backend : B)
    (levels : Slice (AK × HK)) (pfx : Array Std.U8 N) (flags : Slice Bool) (cap : Cap)
    (len : Std.Usize) (q : Slice Std.Usize) (initial : L) (coset : Slice L)
    (seps : Nat → core_1.separator.Separator N)
    (recon : Nat → L → L → alloc.vec.Vec Std.Usize → Std.Usize →
      core.option.Option (L × alloc.vec.Vec Std.Usize × Std.Usize))
    (cv : L → alloc.vec.Vec Std.Usize → Std.Usize → Bool)
    (hcoset : coset.val.length = levels.val.length)
    (hflags : flags.val.length = levels.val.length)
    (hsep : ∀ l : Std.Usize, l.val < levels.val.length →
      core_1.separator.Separator.for_layer pfx len (UScalar.cast .U16 l) = ok (seps l.val))
    (hrec : ∀ (j : Nat) (hj : j < levels.val.length) (items proof : L)
      (indices : alloc.vec.Vec Std.Usize) (width : Std.Usize),
      inst.reconstruct_parents backend levels.val[j].1 levels.val[j].2 items proof
          (indices : Slice Std.Usize) width (flags.val[j]'(by omega)) (seps j) =
        ok (recon j items proof indices width))
    (hcv : ∀ (items : L) (indices : alloc.vec.Vec Std.Usize) (width : Std.Usize),
      capInst.verify_cap backend cap items (indices : Slice Std.Usize) width =
        ok (cv items indices width)) :
    tree.verify.verify_levels inst capInst backend levels pfx flags cap len q initial coset =
      ok (verifyFold recon cv coset.val initial (toVec q) len) :=
  verify_levels_spec_inv inst capInst backend levels pfx flags cap len q initial coset seps recon
    cv (fun _ _ _ _ => True) hcoset hflags hsep trivial
    (fun j hj items indices width _ => hrec j hj items _ indices width)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun items indices width _ => hcv items indices width)

open hashers.sha256_byte_layout.collection in
/-- `hcv` holds for the SHA-256 collection at `Cap = Vec<Digest>` for every
argument, with `cv` the pure `capCheck`. -/
example (self : Collection) (cap : alloc.vec.Vec (Array Std.U8 32#usize)) :
    ∀ (items : Layer) (indices : alloc.vec.Vec Std.Usize) (width : Std.Usize),
      (Collection.Insts.Ark_mcCore_1Layer_backendCapVerifierCapLayer
          LayerRef.Insts.CoreConvertFromSharedAVecArrayU832).verify_cap self cap items
          (indices : Slice Std.Usize) width =
        ok (match items with
          | .Digests v => ov_spec.capCheck cap.val v.val (indices.val.map (·.val)) width.val) := by
  intro items indices width
  cases items with
  | Digests v => exact level_spec.eq_ok_of_spec (ov_cap.collection_verify_cap_spec self cap v _ _)

end ark_mc.ov_verifyloop
