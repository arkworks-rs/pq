import Sha256Direct.Extraction
import Sha256Direct.Verification.OvSpec
import Sha256Direct.Verification.Level
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.unusedSimpArgs false

/-! # `verify_cap`

`tree::verify::verify_cap` computes `ov_spec.capCheck` and never fails, for any
element type whose extracted `PartialEq` is `==` (`verify_cap_spec_generic`);
the extracted `PartialEq` on `[u8; 32]` is `==` (`array_eq_eq`), giving
`verify_cap_spec` at the digest type and `collection_verify_cap_spec` for the
SHA-256 collection's `CapVerifier` at `Cap = Vec<Digest>`. -/

namespace ark_mc.ov_cap
open ov_spec

/-- `bind (ok x) f`, matched up to definitional unfolding (for binds whose
type is a `def` over `Slice`, such as `Iter T`, where `simp`/`rw` see no match). -/
theorem spec_bind_ok_intro {α β : Type} (x : α) (f : α → RustM β) (P : β → Prop)
    (h : f x ⦃ r => P r ⦄) : (Std.bind (ok x) f) ⦃ r => P r ⦄ := by
  rw [bind_ok]; exact h

theorem u8_eq_eq (x y : Std.U8) : core.U8.Insts.CoreCmpPartialEqU8.eq x y = ok (x == y) := by
  simp [core.U8.Insts.CoreCmpPartialEqU8]

/-- The extracted `PartialEq` on `[u8; N]` is equality. -/
theorem array_eq_eq {N : Std.Usize} (a b : Array Std.U8 N) :
    core.Array.Insts.CoreCmpPartialEqArray.eq core.U8.Insts.CoreCmpPartialEqU8 a b =
      ok (a == b) := by
  apply level_spec.eq_ok_of_spec
  unfold core.Array.Insts.CoreCmpPartialEqArray.eq core.Array.Insts.CoreCmpPartialEqArray.eq_loop
  have ha := a.property
  have hb := b.property
  apply loop.spec_decr_nat (fun i : Std.Usize => N.val - i.val)
    (fun i => i.val ≤ N.val ∧ ∀ k < i.val, a.val[k]? = b.val[k]?)
  · rintro i ⟨hi, hpre⟩
    unfold core.Array.Insts.CoreCmpPartialEqArray.eq_loop.body
    split
    · rename_i hlt
      have hlt' : i.val < N.val := by scalar_tac
      simp only [rust_primitives.slice.array_index, Array.to_slice]
      step as ⟨ x, hxl, hx ⟩
      step as ⟨ y, hyl, hy ⟩
      simp only [u8_eq_eq, bind_tc_ok, bind_ok]
      split
      · rename_i hxy
        step as ⟨ i1, hi1 ⟩
        refine ⟨by omega, ?_, by omega⟩
        intro k hk
        rcases Nat.lt_or_ge k i.val with h | h
        · exact hpre k h
        · have : k = i.val := by omega
          subst this
          simp only [beq_iff_eq] at hxy
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
          simp only [Slice.from_val] at hx hy
          simp only [Option.some.injEq]
          rw [← hx, ← hy, hxy]
      · rename_i hxy
        simp only [WP.spec_ok]
        symm
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro hab
        apply hxy
        simp only [Slice.from_val] at hx hy
        simp [hx, hy, hab]
    · rename_i hge
      have : i.val = N.val := by scalar_tac
      simp only [WP.spec_ok]
      symm
      simp only [beq_iff_eq]
      apply Aeneas.Std.Array.ext
      apply List.ext_getElem?
      intro k
      rcases Nat.lt_or_ge k N.val with h | h
      · exact hpre k (by omega)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · simp

/-- The remaining elements of a slice iterator (`Iter T` is `Seq T`, which is
`Slice T`; a definition keeps the coercion type-correct for `simp`). -/
def ivals {T : Type} (s : core.slice.iter.Iter T) : List T := Slice.val (s : Slice T)

/-- `s[i]?` on a slice, behind a definition for the same reason as `ivals`. -/
def sget {T : Type} (s : Slice T) (i : Nat) : Option T := s.val[i]?

/-- `Iter::next` on an empty slice iterator. -/
theorem iter_next_nil {T : Type} (s : core.slice.iter.Iter T) (h : ivals s = []) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next s = ok (.None, s) := by
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
  have h0 : Slice.len s = 0#usize := by
    apply UScalar.eq_of_val_eq; simp only [ivals] at h; simp [Slice.len, h]
  simp only [rust_primitives.sequence.seq_len, h0, bind_ok, ↓reduceIte]

/-- `Iter::next` on a non-empty slice iterator: the head and the tail. -/
theorem iter_next_cons {T : Type} (s : core.slice.iter.Iter T) (x : T) (xs : List T)
    (h : ivals s = x :: xs) :
    ∃ s' : core.slice.iter.Iter T, ivals s' = xs ∧
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next s = ok (.Some x, s') := by
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
  have h0 : ¬ (Slice.len s = 0#usize) := by
    intro h'; have := congrArg UScalar.val h'; simp only [ivals] at h; simp [Slice.len, h] at this
  have hl : 0 < (s : Slice T).val.length := by simp only [ivals] at h; simp [h]
  simp only [ivals] at h
  refine ⟨(Slice.from xs (by have := (s : Slice T).property; rw [h] at this; simp at this; omega) :
    Slice T), by simp [ivals, Slice.from_val], ?_⟩
  simp only [rust_primitives.sequence.seq_len, h0, bind_ok, ↓reduceIte,
    rust_primitives.sequence.seq_remove]
  rw [dite_eq_left_of_eq_true (eq_true (by simpa using hl))]
  simp only [bind_ok, uncurry_apply_pair]
  show ok (core.option.Option.Some _, _) = ok (core.option.Option.Some _, _)
  congr 3
  · simp [h]
  · simp [h]

/-- `Iterator::all` over `indices.iter().zip(computed)` with the closure
`|(&i, value)| cap.get(i) == Some(value)`. -/
theorem all_loop_spec {T : Type} [BEq T] (inst : core.cmp.PartialEq T T)
    (heq : ∀ a b, inst.eq a b = ok (a == b))
    (cap : Slice T) (z : core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.Usize)
      (core.slice.iter.Iter T)) :
    core.iter.traits.iterator.Iterator.all.default
      (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Std.Usize)
        (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T))
      (tree.verify.verify_cap.closure.Insts.CoreOpsFunctionFnMutTuplePairSharedUsizeSharedTBool inst)
      z cap ⦃ r => r.1 = ((ivals z.it1).zip (ivals z.it2)).all
        (fun p => sget cap p.1.val == some p.2) ⦄ := by
  unfold core.iter.traits.iterator.Iterator.all.default core.iter.traits.iterator.iter_all
    core.iter.traits.iterator.iter_all_loop
  apply loop.spec_decr_nat (fun p : core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.Usize)
      (core.slice.iter.Iter T) × tree.verify.verify_cap.closure T => (ivals p.1.it1).length)
    (fun p => p.2 = cap ∧ ((ivals p.1.it1).zip (ivals p.1.it2)).all
      (fun p => sget cap p.1.val == some p.2) =
      ((ivals z.it1).zip (ivals z.it2)).all (fun p => sget cap p.1.val == some p.2))
  · rintro ⟨⟨it1, it2⟩, c⟩ ⟨hc, hinv⟩
    simp only at hc hinv
    subst hc
    unfold core.iter.traits.iterator.iter_all_loop.body
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair,
      core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT, bind_tc_ok, bind_ok]
    rcases hl1 : ivals it1 with _ | ⟨i, is⟩
    · rw [iter_next_nil it1 hl1]
      simp only [bind_tc_ok, bind_ok]
      simp [WP.spec_ok, ← hinv, hl1]
    rcases hl2 : ivals it2 with _ | ⟨y, ys⟩
    · obtain ⟨t1, ht1, he1⟩ := iter_next_cons it1 i is hl1
      simp only [he1, iter_next_nil it2 hl2, bind_tc_ok, bind_ok]
      simp [WP.spec_ok, ← hinv, hl1, hl2]
    obtain ⟨t1, ht1, he1⟩ := iter_next_cons it1 i is hl1
    obtain ⟨t2, ht2, he2⟩ := iter_next_cons it2 y ys hl2
    rw [← hinv, hl1, hl2]
    simp [he1, he2,
      tree.verify.verify_cap.closure.Insts.CoreOpsFunctionFnMutTuplePairSharedUsizeSharedTBool.call_mut,
      core.slice.Slice.get, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
      rust_primitives.slice.slice_length, rust_primitives.slice.slice_index, ht1, ht2]
    split
    · rename_i hlt
      step as ⟨ t, hbt, htv ⟩
      have hs : sget c i.val = some t := by
        simp only [sget]; rw [List.getElem?_eq_getElem hlt]; simp [htv]
      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        core.Shared1A.Insts.CoreCmpPartialEqShared0B, heq, bind_tc_ok, bind_ok]
      split
      · rename_i hb
        simp [WP.spec_ok, hs, hb, ht1, ht2]
      · rename_i hb
        simp [WP.spec_ok, hs, hb]
    · rename_i hge
      have hs : sget c i.val = none := by
        simp only [sget]; exact List.getElem?_eq_none (Nat.le_of_not_lt hge)
      simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, WP.spec_ok, hs]
  · simp

theorem all_zip_map {T : Type} [BEq T] (cap : Slice T) :
    ∀ (is : List Std.Usize) (ys : List T),
      ((is.map (·.val)).zip ys).all (fun p => cap.val[p.1]? == some p.2) =
        (is.zip ys).all (fun p => sget cap p.1.val == some p.2)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | i :: is, y :: ys => by
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, all_zip_map cap is ys, sget]

/-- `verify_cap` for any element type whose extracted `PartialEq` is `==`. -/
theorem verify_cap_spec_generic {T : Type} [BEq T] (inst : core.cmp.PartialEq T T)
    (heq : ∀ a b, inst.eq a b = ok (a == b))
    (cap computed : Slice T) (indices : Slice Std.Usize) (width : Std.Usize) :
    tree.verify.verify_cap inst cap computed indices width ⦃ b =>
      b = (cap.val.length == width.val && computed.val.length == indices.val.length &&
        !indices.val.isEmpty &&
        ((indices.val.map (·.val)).zip computed.val).all
          (fun p => cap.val[p.1]? == some p.2)) ⦄ := by
  unfold tree.verify.verify_cap
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  split
  · rename_i h1
    have h1' : cap.val.length = width.val := by
      have := congrArg UScalar.val h1; simpa [Slice.len] using this
    split
    · rename_i h2
      have h2' : computed.val.length = indices.val.length := by
        have := congrArg UScalar.val h2; simpa [Slice.len] using this
      simp only [core.slice.Slice.is_empty, core.slice.Slice.len, rust_primitives.slice.slice_length,
        bind_tc_ok, bind_ok]
      split
      · rename_i h3
        have h3' : indices.val = [] := by
          apply List.eq_nil_of_length_eq_zero
          have := congrArg UScalar.val (of_decide_eq_true h3); simpa [Slice.len] using this
        simp [WP.spec_ok, h3']
      · rename_i h3
        have h3' : indices.val ≠ [] := by
          intro h0; apply h3; simp only [decide_eq_true_eq]
          apply UScalar.eq_of_val_eq; simp [Slice.len, h0]
        simp only [core.slice.Slice.iter, rust_primitives.sequence.seq_from_slice,
          core.iter.traits.iterator.Iterator.zip.default,
          core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter,
          core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
          core.iter.adapters.zip.Zip.new, bind_tc_ok, bind_ok]
        repeat erw [bind_ok]
        step with all_loop_spec inst heq cap
        rw [b1_post]; simp only [ivals]; rw [all_zip_map]
        have hne : (indices.val.isEmpty) = false := by simpa using h3'
        simp only [h1', h2', beq_self_eq_true, hne, Bool.not_false, Bool.true_and]
    · rename_i h2
      have h2' : computed.val.length ≠ indices.val.length := by
        intro h0; apply h2; apply UScalar.eq_of_val_eq; simpa [Slice.len] using h0
      simp [WP.spec_ok, h2']
  · rename_i h1
    have h1' : cap.val.length ≠ width.val := by
      intro h0; apply h1; apply UScalar.eq_of_val_eq; simpa [Slice.len] using h0
    simp [WP.spec_ok, h1']

/-- `verify_cap` at the digest type, with the `PartialEq` instance the
extraction passes (`[u8; 32]` over `u8`): no preconditions. -/
theorem verify_cap_spec (cap computed : Slice (Array Std.U8 32#usize))
    (indices : Slice Std.Usize) (width : Std.Usize) :
    tree.verify.verify_cap
        (core.Array.Insts.CoreCmpPartialEqArray 32#usize core.U8.Insts.CoreCmpPartialEqU8)
        cap computed indices width ⦃ b =>
      b = capCheck cap.val computed.val (indices.val.map (·.val)) width.val ⦄ := by
  apply WP.spec_mono (verify_cap_spec_generic _ (fun a b => array_eq_eq a b) cap computed indices
    width)
  intro b hb
  rw [hb, capCheck]
  simp [List.isEmpty_iff]

open hashers.sha256_byte_layout.collection in
/-- The SHA-256 collection's `CapVerifier::verify_cap` at `Cap = Vec<Digest>`
(the instance `extraction::direct::verify` passes), on computed digests
`Layer::Digests v`: no preconditions. -/
theorem collection_verify_cap_spec (self : Collection)
    (cap : alloc.vec.Vec (Array Std.U8 32#usize)) (v : alloc.vec.Vec (Array Std.U8 32#usize))
    (indices : Slice Std.Usize) (width : Std.Usize) :
    (Collection.Insts.Ark_mcCore_1Layer_backendCapVerifierCapLayer
        LayerRef.Insts.CoreConvertFromSharedAVecArrayU832).verify_cap self cap (.Digests v)
        indices width ⦃ b =>
      b = capCheck cap.val v.val (indices.val.map (·.val)) width.val ⦄ := by
  simp only [Collection.Insts.Ark_mcCore_1Layer_backendCapVerifierCapLayer,
    Collection.Insts.Ark_mcCore_1Layer_backendCapVerifierCapLayer.verify_cap,
    LayerRef.Insts.CoreConvertFromSharedAVecArrayU832,
    LayerRef.Insts.CoreConvertFromSharedAVecArrayU832.from, Layer.as_layer_ref,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, bind_tc_ok, bind_ok]
  repeat erw [bind_ok]
  exact verify_cap_spec _ _ indices width

end ark_mc.ov_cap
