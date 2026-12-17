import ScVerifier.Extraction
import ScVerifier.Verification.Model
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # Hypotheses on the caller's arithmetic, slice helpers, and `Represents`

`RingLawful` and `FieldLawful` say the caller's `RingElement` and
`FieldElement` impls are the operations of a Lean field `E`. The slice and
vector helpers are copies of the ones in the two-adic project
(`crates/transforms/proofs/two-adic/lean/TwoAdic/Verification/Basics.lean`),
which this project does not depend on.

`BasisOK r M` says the fields of a Rust `Round` that `basis_at` reads match
the model `M`; `Represents r M` says every field does. -/

namespace ark_sc.refine

variable {E : Type} [Field E]

/-- The trait methods of `RingElement` are the operations of the field `E`. -/
structure RingLawful (inst : ark_interop.RingElement E) : Prop where
  add : ∀ a b : E, inst.add a b = ok (a + b)
  sub : ∀ a b : E, inst.sub a b = ok (a - b)
  mul : ∀ a b : E, inst.mul a b = ok (a * b)
  zero : inst.ZERO = ok 0
  one : inst.ONE = ok 1
  eq : ∀ a b : E, ∃ r : Bool,
    inst.corecmpEqInst.PartialEqInst.eq a b = ok r ∧ (r = true ↔ a = b)
  ne : ∀ a b : E, ∃ r : Bool,
    inst.corecmpEqInst.PartialEqInst.ne a b = ok r ∧ (r = true ↔ a ≠ b)
  /-- `clone` returns its argument, as for every `Copy` type. The extracted
  code clones field elements when it fills or copies a vector. -/
  clone : ∀ a : E, inst.coremarkerCopyInst.cloneCloneInst.clone a = ok a

/-- `RingLawful`, and `inverse` returns `None` on zero and `Some a⁻¹`
otherwise. -/
structure FieldLawful (inst : ark_interop.FieldElement E) : Prop where
  ring : RingLawful inst.RingElementInst
  inv_zero : inst.inverse 0 = ok core.option.Option.None
  inv : ∀ a : E, a ≠ 0 → inst.inverse a = ok (core.option.Option.Some a⁻¹)

open Classical in
theorem RingLawful.eq_spec {inst : ark_interop.RingElement E} (hl : RingLawful inst) (a b : E) :
    inst.corecmpEqInst.PartialEqInst.eq a b = ok (decide (a = b)) := by
  obtain ⟨r, hr, hiff⟩ := hl.eq a b
  rw [hr]
  congr 1
  cases r <;> simp_all

open Classical in
theorem RingLawful.ne_spec {inst : ark_interop.RingElement E} (hl : RingLawful inst) (a b : E) :
    inst.corecmpEqInst.PartialEqInst.ne a b = ok (decide (a ≠ b)) := by
  obtain ⟨r, hr, hiff⟩ := hl.ne a b
  rw [hr]
  congr 1
  cases r <;> simp_all

open Classical in
theorem FieldLawful.inverse_spec {inst : ark_interop.FieldElement E} (hf : FieldLawful inst) (a : E) :
    inst.inverse a =
      ok (if a = 0 then core.option.Option.None else core.option.Option.Some a⁻¹) := by
  by_cases h : a = 0
  · subst h; rw [hf.inv_zero, if_pos rfl]
  · rw [hf.inv a h, if_neg h]

/-! ## Slices and vectors -/

/-- A slice read as a function on all of `ℕ` (zero past the end). -/
def fn (d : Slice E) (n : ℕ) : E := d.val.getD n 0

theorem fn_eq (d : Slice E) (n : ℕ) (h : n < d.val.length) : d.val[n] = fn d n := by
  unfold fn
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem fn_set (d : Slice E) (i : Std.Usize) (x : E) (n : ℕ) (hi : i.val < d.val.length) :
    fn (d.set i x) n = if n = i.val then x else fn d n := by
  unfold fn
  simp only [Slice.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : n = i.val
  · subst h; simp [hi]
  · simp [h, Ne.symm h]

theorem getD_append_left' (a b : List E) (n : ℕ) (h : n < a.length) :
    (a ++ b).getD n 0 = a.getD n 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' (a b : List E) (n : ℕ) (h : a.length ≤ n) :
    (a ++ b).getD n 0 = b.getD (n - a.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

omit [Field E] in
theorem seq_to_slice_spec (v : rust_primitives.sequence.Seq E) :
    rust_primitives.sequence.seq_to_slice v ⦃ r => r.val = v.val ⦄ := by
  unfold rust_primitives.sequence.seq_to_slice
  exact (WP.spec_ok _).mpr rfl

/-- Indexing a vector in range returns the element. -/
theorem vec_index_spec (v : alloc.vec.Vec E) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT E) v i ⦃ r => r = v.val.getD i.val 0 ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref
  simp only [alloc.vec.Vec.as_slice, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get, rust_primitives.slice.slice_length,
    rust_primitives.slice.slice_index, bind_ok]
  step with seq_to_slice_spec as ⟨ s, hs ⟩
  split
  · step as ⟨ t, ht, ht2 ⟩
    have hlen : i.val < v.val.length := h
    simp only [ht2, ← hs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac), Option.getD_some]
  · rename_i hn
    exfalso
    have : i.val < s.val.length := by rw [hs]; exact h
    scalar_tac

omit [Field E] in
theorem vec_len_spec (v : alloc.vec.Vec E) :
    alloc.vec.Vec.len v ⦃ r => r.val = v.val.length ⦄ := by
  unfold alloc.vec.Vec.len rust_primitives.sequence.seq_len
  exact (WP.spec_ok _).mpr (by scalar_tac)

omit [Field E] in
theorem vec_push_spec (v : alloc.vec.Vec E) (x : E) (h : v.val.length < Std.Usize.max) :
    alloc.vec.Vec.push v x ⦃ r => r.val = v.val ++ [x] ⦄ := by
  unfold alloc.vec.Vec.push rust_primitives.sequence.seq_push
  have hle : (v.val ++ [x]).length ≤ Std.Usize.max := by
    simp only [List.length_append, List.length_singleton]; scalar_tac
  rw [dif_pos hle]
  simp
  exact (WP.spec_ok _).mpr (Slice.from_val _ hle)

omit [Field E] in
theorem vec_new_spec (n : Std.Usize) :
    alloc.vec.Vec.with_capacity E n ⦃ r => r.val = [] ⦄ := by
  simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, rust_primitives.sequence.seq_empty]
  exact (WP.spec_ok _).mpr rfl

omit [Field E] in
theorem vec_deref_spec (v : alloc.vec.Vec E) :
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v ⦃ r => r.val = v.val ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref
  simp only [alloc.vec.Vec.as_slice]
  exact seq_to_slice_spec v

/-! ## A Rust `Round` and its model -/

/-- A Rust point as an optional field element (`none` for infinity). -/
def ofPoint : Point E → Option E
  | Point.Finite x => some x
  | Point.Infinity => none

/-- A Rust `Option<usize>` as an optional natural number. -/
def ofOptUsize : core.option.Option Std.Usize → Option ℕ
  | core.option.Option.Some o => some o.val
  | core.option.Option.None => none

/-- A Rust `Option<F>` as a Lean option. -/
def ofOpt : core.option.Option E → Option E
  | core.option.Option.Some w => some w
  | core.option.Option.None => none

/-- The fields `basis_at` reads: the number of entries, the points, the finite
points and the inverted Lagrange denominators. -/
structure BasisOK (r : round.Round E) (M : RoundModel E) : Prop where
  n : r.n.val = M.n
  points : r.points.val.map ofPoint = M.pts
  finite : r.finite.val = M.finite
  inv_denoms : r.inv_denoms.val =
    (List.range M.finite.length).map (fun a => (RoundModel.denom M.finite a)⁻¹)

/-- A Rust `Round` is the round `M`. -/
structure Represents (r : round.Round E) (M : RoundModel E) : Prop where
  wf : M.WellFormed
  basis : BasisOK r M
  domain : r.domain.val = M.domain
  claim_w : r.claim_w.val = (List.range M.n).map M.weight
  left : ofOptUsize r.«omit» = M.left
  inv_w_omit : ∀ o, M.left = some o → r.inv_w_omit = (M.weight o)⁻¹
  eq : ofOpt r.eq = M.eq

end ark_sc.refine
