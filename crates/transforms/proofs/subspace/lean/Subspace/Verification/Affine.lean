import Subspace.Verification.Refine
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

namespace ark_transforms.refine
open ArkTransforms.SubspaceModel LinearCodes.NovelBasis Polynomial

variable {E : Type} [Field E]

/-- Every trait method `affine` calls is the field's. -/
structure LawfulField (inst : ark_interop.FieldElement E) : Prop where
  ring : Lawful inst
  zero : inst.RingElementInst.ZERO = ok 0
  one : inst.RingElementInst.ONE = ok 1
  ne : ∀ a b : E, ∃ r : Bool,
    inst.RingElementInst.corecmpEqInst.PartialEqInst.ne a b = ok r ∧ (r = true ↔ a ≠ b)
  inv_zero : inst.inverse 0 = ok core.option.Option.None
  inv : ∀ a : E, a ≠ 0 → inst.inverse a = ok (core.option.Option.Some a⁻¹)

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
/-- `copied` returns the slice's elements. -/
theorem copied_spec (c : core.marker.Copy E) (slice : Slice E) :
    subspace.copied c slice ⦃ r => r.val = slice.val ⦄ := by
  unfold subspace.copied
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  step with vec_new_spec as ⟨ out, hout ⟩
  unfold subspace.copied_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec E × Std.Usize => slice.val.length - p.2.val)
    (fun p => p.2.val ≤ slice.val.length ∧ p.1.val = slice.val.take p.2.val)
  · rintro ⟨o, i⟩ ⟨hi, ho⟩
    simp only at hi ho
    unfold subspace.copied_loop.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    by_cases hlt : i < slice.len
    · rw [if_pos hlt]
      step as ⟨ t, ht, ht2 ⟩
      have hol : o.val.length < Std.Usize.max := by
        rw [ho, List.length_take]; scalar_tac
      step with vec_push_spec as ⟨ o1, ho1 ⟩
      step as ⟨ i2, hi2 ⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [ho1, ho, hi2, List.take_succ, ht2]
      have hlen : i.val < slice.val.length := by scalar_tac
      simp [List.getElem?_eq_getElem hlen]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : i.val = slice.val.length := by scalar_tac
      rw [ho, this, List.take_length]
  · exact ⟨by scalar_tac, by simp [hout]⟩

/-- The first inner loop of `affine` appends `values[s] * scale` for every `s`. -/
theorem affine_push_spec (inst : ark_interop.FieldElement E) (hl : Lawful inst) (dim : Std.Usize)
    (values normalized : alloc.vec.Vec E) (scale : E) (hv : values.val.length = dim.val)
    (hcap : normalized.val.length + dim.val < Std.Usize.max) :
    subspace.Subspace.affine_loop0_loop0 inst dim values normalized scale 0#usize ⦃ r =>
      r.val = normalized.val ++ values.val.map (· * scale) ⦄ := by
  unfold subspace.Subspace.affine_loop0_loop0
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec E × Std.Usize => dim.val - p.2.val)
    (fun p => p.2.val ≤ dim.val ∧
      p.1.val = normalized.val ++ (values.val.take p.2.val).map (· * scale))
  · rintro ⟨n, s⟩ ⟨hs, hn⟩
    simp only at hs hn
    unfold subspace.Subspace.affine_loop0_loop0.body
    simp only []
    by_cases hlt : s < dim
    · rw [if_pos hlt]
      have hsl : s.val < values.val.length := by scalar_tac
      step with vec_index_spec as ⟨ t, ht ⟩
      rw [hl.mul]
      have hnl : n.val.length < Std.Usize.max := by
        rw [hn]; simp only [List.length_append, List.length_map, List.length_take]; scalar_tac
      step with vec_push_spec as ⟨ n1, hn1 ⟩
      step as ⟨ s1, hs1 ⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hn1, hn, hs1, List.take_add_one, ht]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsl]
      rw [List.take_add_one]
      simp [List.getElem?_eq_getElem hsl]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : s.val = values.val.length := by scalar_tac
      rw [hn, this, List.take_length]
  · exact ⟨by scalar_tac, by simp⟩

omit [Field E] in
theorem seq_to_slice_mut_spec (v : rust_primitives.sequence.Seq E) :
    rust_primitives.sequence.seq_to_slice_mut v ⦃ r =>
      r.1.val = v.val ∧ ∀ s' : Slice E, (r.2 s').val = s'.val ⦄ := by
  unfold rust_primitives.sequence.seq_to_slice_mut
  exact (WP.spec_ok _).mpr ⟨rfl, fun _ => rfl⟩

omit [Field E] in
/-- Writing through `IndexMut` replaces one element. -/
theorem vec_index_mut_spec (v : alloc.vec.Vec E) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT E) v i ⦃ r =>
        ∀ x, (r.2 x).val = v.val.set i.val x ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
  simp only [core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_unchecked_mut,
    rust_primitives.slice.slice_index_mut]
  step with seq_to_slice_mut_spec as ⟨ s, back0, hs, hb0 ⟩
  step as ⟨ t, back, hlt, ht, hback ⟩
  intro x
  rw [hb0, hback, Slice.set_val_eq, hs]

/-- The second inner loop of `affine` replaces every `values[s]` by
`values[s] * (values[s] + pivot)`. -/
theorem affine_update_spec (inst : ark_interop.FieldElement E) (hl : Lawful inst) (dim : Std.Usize)
    (values : alloc.vec.Vec E) (pivot : E) (hv : values.val.length = dim.val) :
    subspace.Subspace.affine_loop0_loop1 inst dim values pivot 0#usize ⦃ r =>
      r.val.length = dim.val ∧ ∀ j < dim.val,
        r.val.getD j 0 = values.val.getD j 0 * (values.val.getD j 0 + pivot) ⦄ := by
  unfold subspace.Subspace.affine_loop0_loop1
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec E × Std.Usize => dim.val - p.2.val)
    (fun p => p.2.val ≤ dim.val ∧ p.1.val.length = dim.val ∧ ∀ j < dim.val,
      p.1.val.getD j 0 = if j < p.2.val
        then values.val.getD j 0 * (values.val.getD j 0 + pivot) else values.val.getD j 0)
  · rintro ⟨v, s⟩ ⟨hs, hlen, hv'⟩
    simp only at hs hlen hv'
    unfold subspace.Subspace.affine_loop0_loop1.body
    simp only []
    by_cases hlt : s < dim
    · rw [if_pos hlt]
      have hsl : s.val < v.val.length := by scalar_tac
      step with vec_index_spec as ⟨ t, ht ⟩
      rw [hl.add]
      simp only [bind_ok]
      rw [hl.mul]
      simp only [bind_ok]
      step with vec_index_mut_spec as ⟨ t0, back, hback ⟩
      step as ⟨ s1, hs1 ⟩
      have hts : t = values.val.getD s.val 0 := by
        rw [ht, hv' s.val (by scalar_tac), if_neg (lt_irrefl _)]
      refine ⟨by scalar_tac, by rw [hback, List.length_set]; exact hlen, ?_, by scalar_tac⟩
      intro j hj
      rw [hback, hs1, List.getD_eq_getElem?_getD, List.getElem?_set]
      by_cases hjs : s.val = j
      · subst hjs
        simp [hsl, hts]
      · have := hv' j hj
        rw [List.getD_eq_getElem?_getD] at this
        rw [if_neg hjs, this]
        by_cases h1 : j < s.val
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      refine ⟨hlen, fun j hj => ?_⟩
      rw [hv' j hj, if_pos (by scalar_tac)]
  · exact ⟨by scalar_tac, hv, fun j hj => by simp⟩

/-- What `affine` returns once the dimension and the characteristic are
accepted: `Error::Basis` when some `W_L(β_L)` is zero, and otherwise a struct
with the tables `WF` asks for. `β` is the basis slice read as a function. -/
def AffinePost (basis : Slice E) (offset : E)
    (r : core.result.Result (subspace.Subspace E) Error) : Prop :=
  (r = core.result.Result.Err Error.Basis ∧
      ∃ L < basis.val.length, (Wpoly (fn basis) L).eval (fn basis L) = 0) ∨
  ∃ s, r = core.result.Result.Ok s ∧ WF s (fn basis) offset basis.val.length ∧
    ∀ L < basis.val.length, (Wpoly (fn basis) L).eval (fn basis L) ≠ 0

theorem getD_append_left' (a b : List E) (n : ℕ) (h : n < a.length) :
    (a ++ b).getD n 0 = a.getD n 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' (a b : List E) (n : ℕ) (h : a.length ≤ n) :
    (a ++ b).getD n 0 = b.getD (n - a.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem affine_loop_spec (inst : ark_interop.FieldElement E) (hf : LawfulField inst)
    (basis : Slice E) (offset : E) (dim : Std.Usize)
    (hdim : dim.val = basis.val.length) (hbits : dim.val < System.Platform.numBits)
    (values normalized normalized_offset : alloc.vec.Vec E)
    (hv : values.val = basis.val) (hn : normalized.val = []) (hno : normalized_offset.val = []) :
    subspace.Subspace.affine_loop0 inst basis offset dim values offset normalized
      normalized_offset 0#usize ⦃ r => AffinePost basis offset r ⦄ := by
  have hl := hf.ring
  have hnb : System.Platform.numBits ≤ 64 := by
    have := System.Platform.numBits_eq; omega
  have hmax : 4294967295 ≤ Std.Usize.max := by scalar_tac
  unfold subspace.Subspace.affine_loop0
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec E × E × alloc.vec.Vec E × alloc.vec.Vec E × Std.Usize =>
      dim.val - p.2.2.2.2.val)
    (fun p => p.2.2.2.2.val ≤ dim.val ∧ p.1.val.length = dim.val ∧
      (∀ s < dim.val, p.1.val.getD s 0 = (Wpoly (fn basis) p.2.2.2.2.val).eval (fn basis s)) ∧
      p.2.1 = (Wpoly (fn basis) p.2.2.2.2.val).eval offset ∧
      p.2.2.1.val.length = p.2.2.2.2.val * dim.val ∧
      (∀ L < p.2.2.2.2.val, ∀ s < dim.val,
        p.2.2.1.val.getD (L * dim.val + s) 0 = (What (fn basis) L).eval (fn basis s)) ∧
      p.2.2.2.1.val.length = p.2.2.2.2.val ∧
      (∀ L < p.2.2.2.2.val, p.2.2.2.1.val.getD L 0 = (What (fn basis) L).eval offset) ∧
      ∀ L < p.2.2.2.2.val, (Wpoly (fn basis) L).eval (fn basis L) ≠ 0)
  · rintro ⟨v, at', n, no, i⟩ ⟨hi, hvl, hvv, hat, hnl, hnv, hnol, hnov, hnz⟩
    simp only at hi hvl hvv hat hnl hnv hnol hnov hnz
    unfold subspace.Subspace.affine_loop0.body
    simp only []
    by_cases hlt : i < dim
    · rw [if_pos hlt]
      have hiv : i.val < dim.val := by scalar_tac
      step with vec_index_spec as ⟨ pivot, hpivot ⟩
      have hpw : pivot = (Wpoly (fn basis) i.val).eval (fn basis i.val) := by
        rw [hpivot, hvv i.val hiv]
      by_cases hp : pivot = 0
      · rw [hp, hf.inv_zero]
        simp only [bind_ok, WP.spec_ok]
        left
        exact ⟨rfl, i.val, by omega, by rw [← hpw, hp]⟩
      · rw [hf.inv pivot hp]
        simp only [bind_ok]
        have hcap : n.val.length + dim.val < Std.Usize.max := by
          rw [hnl]
          have : i.val * dim.val + dim.val ≤ 64 * 64 := by nlinarith
          omega
        step with affine_push_spec inst hl dim v n pivot⁻¹ hvl hcap as ⟨ n1, hn1 ⟩
        rw [hl.mul]
        simp only [bind_ok]
        step with vec_push_spec as ⟨ no1, hno1 ⟩
        step with affine_update_spec inst hl dim v pivot hvl as ⟨ v1, hv1l, hv1 ⟩
        rw [hl.add]
        simp only [bind_ok]
        rw [hl.mul]
        simp only [bind_ok]
        step as ⟨ i1, hi1 ⟩
        refine ⟨by scalar_tac, hv1l, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by scalar_tac⟩
        · intro s hs
          rw [hv1 s hs, hvv s hs, hpw, hi1, Wpoly_succ]
          simp only [eval_mul, eval_add, eval_C]
        · rw [hat, hpw, hi1, Wpoly_succ]
          simp only [eval_mul, eval_add, eval_C]
        · rw [hn1, List.length_append, List.length_map, hnl, hvl, hi1]; ring
        · intro L hL s hs
          rw [hn1]
          by_cases hLi : L < i.val
          · rw [getD_append_left' _ _ _ (by rw [hnl]; nlinarith)]
            exact hnv L hLi s hs
          · have hLe : L = i.val := by omega
            subst hLe
            rw [getD_append_right' _ _ _ (by rw [hnl]; omega), hnl]
            have : i.val * dim.val + s - i.val * dim.val = s := by omega
            rw [this, List.getD_eq_getElem?_getD, List.getElem?_map]
            have hsv : s < v.val.length := by omega
            have hvs := hvv s hs
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsv, Option.getD_some] at hvs
            rw [List.getElem?_eq_getElem hsv, Option.map_some, Option.getD_some, hvs, hpw]
            simp only [What, eval_mul, eval_C]
            ring
        · rw [hno1, List.length_append, List.length_singleton, hnol, hi1]
        · intro L hL
          rw [hno1]
          by_cases hLi : L < i.val
          · rw [getD_append_left' _ _ _ (by rw [hnol]; exact hLi)]
            exact hnov L hLi
          · have hLe : L = i.val := by omega
            subst hLe
            rw [getD_append_right' _ _ _ (by rw [hnol]), hnol, Nat.sub_self, hat, hpw]
            simp only [List.getD_cons_zero, What, eval_mul, eval_C]
            ring
        · intro L hL
          by_cases hLi : L < i.val
          · exact hnz L hLi
          · have hLe : L = i.val := by omega
            subst hLe
            rw [← hpw]; exact hp
    · rw [if_neg hlt]
      have hie : i.val = dim.val := by scalar_tac
      step with copied_spec as ⟨ b, hb ⟩
      right
      refine ⟨_, rfl, ⟨by omega, by rw [hb], ?_, ?_, ?_, rfl, ?_, ?_⟩, ?_⟩
      · simp only; rw [hnl, hie, hdim]
      · simp only; rw [hnol, hie, hdim]
      · intro s hs; simp only [hb]; rfl
      · intro L hL s hs
        simp only
        rw [← hdim]
        exact hnv L (by omega) s (by omega)
      · intro L hL
        exact hnov L (by omega)
      · intro L hL
        exact hnz L (by omega)
  · refine ⟨by scalar_tac, by rw [hv, hdim], ?_, ?_, by simp [hn], ?_, by simp [hno], ?_, ?_⟩
    · intro s hs
      simp [hv, fn]
    · simp
    · intro L hL; exact absurd hL (by simp)
    · intro L hL; exact absurd hL (by simp)
    · intro L hL; exact absurd hL (by simp)

/-- `Subspace::affine` over a field of characteristic 2: it returns, with
`Error::TooLarge` for `usize::BITS` vectors or more, with `Error::Basis` when
some `W_L(β_L)` is zero, and otherwise with a struct whose tables are the
ones `WF` asks for. -/
theorem affine_spec [CharP E 2] (inst : ark_interop.FieldElement E) (hf : LawfulField inst)
    (basis : Slice E) (offset : E) :
    subspace.Subspace.affine inst basis offset ⦃ r =>
      (System.Platform.numBits ≤ basis.val.length ∧
        r = core.result.Result.Err Error.TooLarge) ∨
      (basis.val.length < System.Platform.numBits ∧ AffinePost basis offset r) ⦄ := by
  unfold subspace.Subspace.affine
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  step as ⟨ bits, hbits ⟩
  have hbv : bits.val = System.Platform.numBits := by
    rw [hbits]
    simp [core.num.Usize.BITS]
  by_cases hge : basis.len ≥ bits
  · rw [if_pos hge]
    simp only [WP.spec_ok]
    left
    exact ⟨by scalar_tac, trivial⟩
  · rw [if_neg hge]
    have hlen : basis.val.length < System.Platform.numBits := by scalar_tac
    rw [hf.one]
    simp only [bind_ok]
    rw [hf.ring.add]
    simp only [bind_ok]
    rw [hf.zero]
    simp only [bind_ok]
    obtain ⟨b, hb, hbne⟩ := hf.ne (1 + 1) 0
    rw [hb]
    simp only [bind_ok]
    have hbf : b = false := by
      cases b with
      | false => rfl
      | true => exact absurd (CharTwo.add_self_eq_zero (1 : E)) (hbne.mp rfl)
    subst hbf
    simp only [Bool.false_eq_true, if_false]
    step with copied_spec as ⟨ values, hvalues ⟩
    have hnb : System.Platform.numBits ≤ 64 := by
      have := System.Platform.numBits_eq; omega
    have hsq : basis.val.length * basis.val.length ≤ 64 * 64 := by nlinarith
    step as ⟨ i1, hi1 ⟩
    step with vec_new_spec as ⟨ n, hn ⟩
    step with vec_new_spec as ⟨ no, hno ⟩
    have h := affine_loop_spec inst hf basis offset basis.len (by scalar_tac) (by scalar_tac)
      values n no hvalues hn hno
    step with h as ⟨ r, hr ⟩
    right
    exact ⟨hlen, hr⟩

/-- The headline theorem without the assumption on the tables: for any
`Subspace` that `affine` returned, `forward_rows` with one row computes the
novel-basis encoding over the basis and offset `affine` was given. -/
theorem forward_rows_encode_of_affine [CharP E 2] (inst : ark_interop.FieldElement E)
    (hf : LawfulField inst) (basis : Slice E) (offset : E) (self : subspace.Subspace E)
    (h : AffinePost basis offset (core.result.Result.Ok self))
    (data : Slice E) (hlen : data.val.length = 2 ^ basis.val.length) :
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows inst self 1#usize data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = 2 ^ basis.val.length ∧
      ∀ i : Fin (2 ^ basis.val.length), fn r.2 i =
        encode (fn basis) basis.val.length (2 ^ basis.val.length) (2 ^ basis.val.length)
          (fun x => pt (fn basis) offset basis.val.length x) (fun h => fn data h) i ⦄ := by
  rcases h with ⟨h, -⟩ | ⟨s, hs, wf, hind⟩
  · cases h
  · cases hs
    exact forward_rows_encode inst hf.ring self (fn basis) offset basis.val.length wf hind data hlen

end ark_transforms.refine
