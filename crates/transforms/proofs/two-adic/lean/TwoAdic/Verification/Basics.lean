import TwoAdic.Extraction
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # Hypotheses on the caller's arithmetic, and slice helpers

`RingLawful` says the trait methods of the caller's `RingElement` impl are
the operations of a Lean field `E`; `FieldLawful` adds `inverse`. Every
theorem about the extracted `TwoAdic` takes one of them as a hypothesis.

The slice and vector helpers (`fn`, `fn_set`, `vec_index_spec`, …) are copies
of the ones in the subspace project (`Subspace/Verification/{Refine,Affine,
Rows,Inverse}.lean`), which this project does not depend on. -/

namespace ark_transforms.refine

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

theorem usize_size : Std.Usize.size = 2 ^ System.Platform.numBits := by
  scalar_tac

theorem numBits_le : System.Platform.numBits ≤ 64 := by
  have := System.Platform.numBits_eq; omega

theorem numBits_ge : 32 ≤ System.Platform.numBits := by
  have := System.Platform.numBits_eq; omega

/-- `2^n` fits in a `usize` for `n < usize::BITS`. -/
theorem pow_lt_size {n : ℕ} (h : n < System.Platform.numBits) : 2 ^ n < Std.Usize.size := by
  rw [usize_size]; exact Nat.pow_lt_pow_right Nat.one_lt_two h

theorem pow_le_max {n : ℕ} (h : n < System.Platform.numBits) : 2 ^ n ≤ Std.Usize.max := by
  have := pow_lt_size h
  have hmax : Std.Usize.max + 1 = Std.Usize.size := by scalar_tac
  omega

/-! ## `check_shape` -/

theorem check_shape_spec (size rows len : Std.Usize) :
    check_shape size rows len ⦃ r =>
      r = if rows.val = 0 then core.result.Result.Err Error.Rows
        else if size.val * rows.val = len.val then core.result.Result.Ok ()
        else core.result.Result.Err Error.Length ⦄ := by
  unfold check_shape
  by_cases hr : rows = 0#usize
  · have : rows.val = 0 := by rw [hr]; rfl
    simp [hr, this, WP.spec_ok]
  · have : rows.val ≠ 0 := by intro e; apply hr; scalar_tac
    simp [hr, this, core.num.Usize.checked_mul, core.cmp.PartialEq.ne.default,
      core.num.Usize.overflowing_mul, rust_primitives.arithmetic.overflowing_mul_usize,
      uoverflowing_mul, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.Usize.Insts.CoreCmpPartialEqUsize, WP.spec_ok]
    have hlen : len.val < 2 ^ System.Platform.numBits := by
      have := len.hBounds; simpa using this
    by_cases ho : 2 ^ System.Platform.numBits ≤ size.val * rows.val
    · have hne : size.val * rows.val ≠ len.val := by omega
      simp [ho, hne, WP.spec_ok]
    · have hv : (size.bv * rows.bv#uscalar : Std.Usize).val = size.val * rows.val := by
        show (size.bv * rows.bv).toNat = size.bv.toNat * rows.bv.toNat
        rw [BitVec.toNat_mul]
        apply Nat.mod_eq_of_lt
        exact lt_of_not_ge ho
      have hiff : ((size.bv * rows.bv#uscalar : Std.Usize) == len) =
          decide (size.val * rows.val = len.val) := by
        rw [← hv, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, UScalar.eq_equiv]
      simp only [ho, hiff]
      by_cases he : size.val * rows.val = len.val <;> simp [he, hv, WP.spec_ok]

end ark_transforms.refine
