import Sha256Direct.Extraction
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.unusedSimpArgs false

/-! # One level of hashing, production SHA-256 byte layout

Rust: `src/hashers/sha256_byte_layout.rs`, `src/hashers/staging.rs`,
`src/macros/collection.rs`.

1. `write_children_spec`: `write_children` puts the children digests end to
   end at byte 83 and leaves the rest of the slot unchanged.
2. `hash_layer_vertex_spec`: the bytes built for vertex `v` (the closure that
   `hash_input` → `Sha256Node::hash_layer` → `hash_all` hashes) are
   `for_node(v, k) ‖ children ‖ 0…0`; `for_node`'s output is taken as given.
3. `HashAllSpec H`: `hash_all` returns `H(encode(i))` for every slot `i`.
   `hash_all_hashes` proves it for `H = sha256Bytes`, the extracted one-shot
   SHA-256 (shared-prefix path) as a pure function; this includes that the
   extracted SHA-256 never panics on these inputs and that the 4/16-wide
   staging and `compress_many` compute the same as hashing each input alone.
   `hash_layer_hashes_vertices` combines 2 and 3 for a whole level.

Not proved: that `sha256Bytes` equals FIPS 180-4 SHA-256. -/

namespace ark_mc.level_spec

abbrev Digest := Array Std.U8 32#usize

/-- `Range<usize>::next`: yields `start` and advances it when `start < end`. -/
@[step]
theorem range_next_spec (r : core.ops.range.Range Std.Usize) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep r ⦃ p =>
      if r.start.val < r.end.val then
        ∃ s : Std.Usize, s.val = r.start.val + 1 ∧
          p = (core.option.Option.Some r.start, { r with start := s })
      else p = (core.option.Option.None, r) ⦄ := by
  simp only [core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    core.IteratorRange.next]
  simp only [core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd,
    core.Usize.Insts.CoreIterRangeStep.forward_checked, core.Usize.Insts.CoreCloneClone.clone,
    core.convert.TryFromUTInfallible.Blanket.try_from,
    core.convert.From.Blanket.from, core.num.Usize.checked_add, core.num.Usize.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_usize, bind_tc_ok, bind_ok]
  have hov := UScalar.overflowing_add_eq r.start 1#usize
  rcases hp : UScalar.overflowing_add r.start 1#usize with ⟨res, ov⟩
  simp only [hp] at hov
  rcases hc : compare r.start.val r.end.val
  · have h : r.start.val < r.end.val := Nat.compare_eq_lt.mp hc
    have hmax : ¬ r.start.val + (1#usize).val > UScalar.max .Usize := by
      have := r.end.hBounds; simp [UScalar.max] at *; omega
    simp only [hmax, ite_false] at hov
    simp only [h, ite_true, hov.2, Bool.false_eq_true, ite_false, Aeneas.Std.WP.spec_ok, bind_tc_ok, bind_ok, hp]
    simpa using hov.1
  · have h : ¬ r.start.val < r.end.val := by
      have := Nat.compare_eq_eq.mp hc; omega
    simp [h]
  · have h : ¬ r.start.val < r.end.val := by
      have := Nat.compare_eq_gt.mp hc; omega
    simp [h]


theorem mapM_ok_eq {T : Type} (f : T → RustM T) (hf : ∀ x, f x = ok x) (l : List T) :
    l.mapM f = ok l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM_cons, hf, ih, bind_tc_ok, bind_ok]; rfl

/-- `dest.copy_from_slice(src)` on bytes: `src`, when the lengths agree. -/
theorem copy_from_slice_u8 (dest src : Slice Std.U8) (h : dest.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy dest src = ok src := by
  simp only [core.slice.Slice.copy_from_slice, rust_primitives.slice.slice_clone_from_slice,
    core.U8.Insts.CoreMarkerCopy, core.U8.Insts.CoreCloneClone, core.U8.Insts.CoreCloneClone.clone]
  have hl : dest.length = src.length := by simp [Slice.length, h]
  simp only [hl, ite_true]
  split
  · rename_i cloned heq
    rw [mapM_ok_eq core.U8.Insts.CoreCloneClone.clone (fun _ => rfl)] at heq
    simp only [RustM.match.ok, MatchResult.ok.injEq] at heq
    subst heq; simp
  · rename_i e _ heq; rw [mapM_ok_eq core.U8.Insts.CoreCloneClone.clone (fun _ => rfl)] at heq
    simp [RustM.match.ok] at heq
  · rename_i heq; rw [mapM_ok_eq core.U8.Insts.CoreCloneClone.clone (fun _ => rfl)] at heq
    simp [RustM.match.ok] at heq

/-- `&mut a[st..en]` on an array: the subrange, and a write-back that splices. -/
theorem array_index_mut_range {T : Type} {N : Std.Usize} (a : Array T N) (st en : Std.Usize)
    (h1 : st.val ≤ en.val) (h2 : en.val ≤ N.val) :
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T))
      a { start := st, «end» := en } ⦃ p =>
      p.1.val = (a.val.drop st.val).take (en.val - st.val) ∧
      ∀ t : Slice T, (p.2 t).val = a.val.setSlice! st.val t.val ⦄ := by
  simp only [core.Array.Insts.CoreOpsIndexIndexMut.index_mut, core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice, core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    rust_primitives.slice.slice_slice_mut, Slice.subslice, bind_tc_ok, bind_ok,
    Array.to_slice_mut]
  have : st.val ≤ en.val ∧ en.val ≤ (Array.to_slice a).length := by
    simp [Array.to_slice, Slice.length]; omega
  simp only [this, and_self, ite_true, bind_tc_ok, bind_ok, Aeneas.Std.WP.spec_ok, uncurry_apply_pair]
  refine ⟨by simp [Array.to_slice, List.slice], fun t => ?_⟩
  simp [Array.to_slice, Array.from_slice]

/-- `&mut a[..en]` on an array. -/
theorem array_index_mut_rangeTo {T : Type} {N : Std.Usize} (a : Array T N) (en : Std.Usize)
    (h2 : en.val ≤ N.val) :
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T))
      a { «end» := en } ⦃ p =>
      p.1.val = a.val.take en.val ∧
      ∀ t : Slice T, (p.2 t).val = a.val.setSlice! 0 t.val ⦄ := by
  simp only [core.Array.Insts.CoreOpsIndexIndexMut.index_mut, core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice, core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    rust_primitives.slice.slice_slice_mut, Slice.subslice, bind_tc_ok, bind_ok,
    Array.to_slice_mut]
  have : (0#usize).val ≤ en.val ∧ en.val ≤ (Array.to_slice a).length := by
    simp [Array.to_slice, Slice.length]; omega
  simp only [this, and_self, ite_true, bind_tc_ok, bind_ok, Aeneas.Std.WP.spec_ok, uncurry_apply_pair]
  refine ⟨by simp [Array.to_slice, List.slice], fun t => ?_⟩
  simp [Array.to_slice, Array.from_slice]


theorem range_next_lt (r : core.ops.range.Range Std.Usize) (h : r.start.val < r.end.val) :
    ∃ s : Std.Usize, s.val = r.start.val + 1 ∧
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
        core.Usize.Insts.CoreIterRangeStep r = ok (core.option.Option.Some r.start, { r with start := s }) := by
  have := range_next_spec r
  simp only [h, ite_true] at this
  revert this
  generalize core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
        core.Usize.Insts.CoreIterRangeStep r = m
  intro hm
  obtain ⟨p, rfl, s, hs, rfl⟩ := WP.spec_imp_exists hm
  exact ⟨s, hs, rfl⟩

theorem range_next_ge (r : core.ops.range.Range Std.Usize) (h : ¬ r.start.val < r.end.val) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
        core.Usize.Insts.CoreIterRangeStep r = ok (core.option.Option.None, r) := by
  have := range_next_spec r
  simp only [h, ite_false] at this
  revert this
  generalize core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
        core.Usize.Insts.CoreIterRangeStep r = m
  intro hm
  obtain ⟨p, rfl, rfl⟩ := WP.spec_imp_exists hm
  rfl

/-- Children digests laid end to end. -/
def flat (cs : List Digest) : List Std.U8 := cs.flatMap (·.val)

@[simp] theorem flat_nil : flat [] = [] := rfl
theorem flat_append (a b : List Digest) : flat (a ++ b) = flat a ++ flat b := by
  simp [flat]
@[simp] theorem flat_length (cs : List Digest) : (flat cs).length = 32 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [flat] at *; omega

theorem eq_ok_of_spec {α : Type} {m : RustM α} {x : α} (h : m ⦃ r => r = x ⦄) : m = ok x := by
  obtain ⟨y, rfl, rfl⟩ := WP.spec_imp_exists h
  rfl

theorem SEPARATOR_LEN_eq : hashers.sha256_byte_layout.SEPARATOR_LEN = ok 83#usize := by
  apply eq_ok_of_spec
  simp only [hashers.sha256_byte_layout.SEPARATOR_LEN, core_1.separator.separator_len_bytes]
  step as ⟨ a, ha ⟩
  step as ⟨ b, hb ⟩
  apply UScalar.eq_of_val_eq
  rw [hb, ha]; rfl


theorem setSlice_append {T : Type} (P D c : List T) (h : c.length ≤ D.length) :
    (P ++ D).setSlice! P.length c = P ++ c ++ D.drop c.length := by
  simp only [List.setSlice!, List.length_append]
  have hmin : min c.length (P.length + D.length - P.length) = c.length := by omega
  rw [hmin, List.take_of_length_le (le_refl _), List.take_left, List.drop_append]
  simp

theorem splice_step (slot0 F c : List Std.U8) (k : Nat) (hF : F.length = 32 * k)
    (hc : c.length = 32) (hlen : 83 + 32 * (k + 1) ≤ slot0.length) :
    (slot0.take 83 ++ F ++ slot0.drop (83 + 32 * k)).setSlice! (83 + 32 * k) c =
      slot0.take 83 ++ (F ++ c) ++ slot0.drop (83 + 32 * (k + 1)) := by
  have hA : (slot0.take 83).length = 83 := by simp; omega
  have hP : (slot0.take 83 ++ F).length = 83 + 32 * k := by simp [hA, hF]
  rw [← hP, setSlice_append _ _ _ (by simp [hc]; omega), hc, List.drop_drop]
  simp only [List.append_assoc, hP]
  congr 4


@[step]
theorem copy_from_slice_u8_spec (dest src : Slice Std.U8) (h : dest.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy dest src ⦃ r => r = src ⦄ := by
  rw [copy_from_slice_u8 dest src h, Aeneas.Std.WP.spec_ok]

/-- The `write_children` loop from child `k` on, given that children `0..k`
are already in place. -/
theorem write_children_loop_spec {ENCODED : Std.Usize} (children : Slice Digest)
    (slot0 : Array Std.U8 ENCODED) (len : Std.Usize) (hl : len.val = children.val.length)
    (hlen : 83 + 32 * children.val.length ≤ ENCODED.val)
    (k : Std.Usize) (slot : Array Std.U8 ENCODED) (hk : k.val ≤ len.val)
    (hslot : slot.val = slot0.val.take 83 ++ flat (children.val.take k.val) ++
      slot0.val.drop (83 + 32 * k.val)) :
    hashers.sha256_byte_layout.write_children_loop { start := k, «end» := len } slot children ⦃ r =>
      r.val = slot0.val.take 83 ++ flat children.val ++ slot0.val.drop (83 + 32 * len.val) ⦄ := by
  unfold hashers.sha256_byte_layout.write_children_loop
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Array Std.U8 ENCODED => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = len ∧ p.1.start.val ≤ len.val ∧
      p.2.val = slot0.val.take 83 ++ flat (children.val.take p.1.start.val) ++
        slot0.val.drop (83 + 32 * p.1.start.val))
  · rintro ⟨⟨st, en⟩, sl⟩ ⟨hen, hst, hsl⟩
    simp only at hen hst hsl
    subst hen
    simp only
    unfold hashers.sha256_byte_layout.write_children_loop.body
    by_cases hlt : st.val < en.val
    · obtain ⟨st', hst', hnext⟩ := range_next_lt { start := st, «end» := en } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair, SEPARATOR_LEN_eq,
        hashers.sha256_byte_layout.DIGEST_LEN]
      step as ⟨ i, hi ⟩
      step as ⟨ at', hat ⟩
      step as ⟨ i2, hi2 ⟩
      step with array_index_mut_range as ⟨ s, back, hs, hback ⟩
      step as ⟨ c, hc1, hc ⟩
      step as ⟨ s1, hs1 ⟩
      step as ⟨ s2, hs2 ⟩
      · rw [hs1]
        have : sl.val.length = ENCODED.val := by simp
        simp only [hs, List.length_take, List.length_drop, Array.to_slice]
        simp; omega
      · simp only at hst'
        have hat' : at'.val = 83 + 32 * st.val := by omega
        refine ⟨by omega, ?_, by omega⟩
        rw [hback, hs2, hs1, hsl, hat']
        have hF : (flat (children.val.take st.val)).length = 32 * st.val := by
          simp; omega
        rw [splice_step _ _ _ _ hF (by simp [Array.to_slice]) (by simp; omega)]
        rw [hst', List.take_succ_eq_append_getElem hc1, flat_append, ← hc]
        simp [flat, Array.to_slice]
    · rw [range_next_ge _ hlt]
      simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, Aeneas.Std.WP.spec_ok]
      have : st.val = en.val := by omega
      rw [hsl, this, hl, List.take_of_length_le (le_refl _)]
  · exact ⟨rfl, hk, hslot⟩


@[step]
theorem min_usize_spec (a b : Std.Usize) :
    core.cmp.min core.Usize.Insts.CoreCmpOrd a b ⦃ r => r.val = min a.val b.val ⦄ := by
  simp only [core.cmp.min, core.Usize.Insts.CoreCmpOrd, core.mkUOrd, bind_tc_ok, bind_ok]
  rcases hc : compare a.val b.val
  · simp [Nat.compare_eq_lt.mp hc |>.le]
  · simp [Nat.compare_eq_eq.mp hc]
  · have := Nat.compare_eq_gt.mp hc
    simp; omega

/-- `&s[st..en]` on a slice. -/
@[step]
theorem slice_index_range_spec {T : Type} (s : Slice T) (st en : Std.Usize)
    (h1 : st.val ≤ en.val) (h2 : en.val ≤ s.val.length) :
    core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) s
      { start := st, «end» := en } ⦃ r => r.val = (s.val.drop st.val).take (en.val - st.val) ⦄ := by
  have h2' : en ≤ Slice.len s := by
    have : (Slice.len s).val = s.val.length := by simp [Slice.len]
    scalar_tac
  have h1' : st ≤ en := by scalar_tac
  simp only [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice,
    h1', h2', ite_true, bind_tc_ok, bind_ok]
  have : st.val ≤ en.val ∧ en.val ≤ s.length := ⟨h1, by simpa [Slice.length] using h2⟩
  simp only [this, and_self, ite_true, bind_tc_ok, bind_ok, Aeneas.Std.WP.spec_ok, List.slice, Slice.from_val]

/-- The children of vertex `v` at arity `a`: arrivals `a·v .. min(a·v + a, n)`. -/
def vertexChildren (xs : List Digest) (a v : Nat) : List Digest := (xs.drop (v * a)).take a

/-- The bytes hashed for vertex `v`: its separator bytes `sep`, then its
children end to end, then zeros up to `a` children. -/
def vertexInput (sep : List Std.U8) (xs : List Digest) (a v : Nat) : List Std.U8 :=
  sep ++ flat (vertexChildren xs a v) ++
    List.replicate (32 * (a - (vertexChildren xs a v).length)) 0#u8

end ark_mc.level_spec

namespace ark_mc
open level_spec

/-- Item 1. `write_children(slot, children)` puts the children digests end to end
at byte 83 (`SEPARATOR_LEN`) and leaves every other byte of `slot` unchanged.
Precondition: the children fit, `83 + 32·k ≤ ENCODED` (in Rust `slot[at..at+32]`
would panic otherwise). -/
theorem write_children_spec {ENCODED : Std.Usize} (slot : Array Std.U8 ENCODED)
    (children : Slice Digest) (hlen : 83 + 32 * children.val.length ≤ ENCODED.val) :
    hashers.sha256_byte_layout.write_children slot children ⦃ r =>
      r.val = slot.val.take 83 ++ flat children.val ++
        slot.val.drop (83 + 32 * children.val.length) ⦄ := by
  unfold hashers.sha256_byte_layout.write_children
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  apply write_children_loop_spec children slot _ (by simp [Slice.len]) hlen 0#usize slot
    (by simp) (by simp)

/-- Item 2. The bytes `hash_input` (through `Sha256Node::hash_layer`) builds for
vertex `v`: the per-vertex closure of `hash_layer` returns
`sep ‖ children ‖ 0…0`, where `sep` is whatever `separator.for_node(v, k)`
returns (taken as given here, not unfolded) and `k` is the number of genuine
children.

Preconditions, all real: `ENCODED = 83 + 32·ARITY` (asserted by `hash_layer`
before it calls the closure), `v·ARITY + ARITY` fits in a `usize` (else the
Rust arithmetic overflows), and `v·ARITY ≤ input.len()` (else
`input[start..]` panics; `hash_all` only calls `v < ⌈len/ARITY⌉`). -/
theorem hash_layer_vertex_spec {ARITY ENCODED : Std.Usize}
    (input : Slice Digest) (sep : core_1.separator.Separator 83#usize) (v : Std.Usize)
    (hE : ENCODED.val = 83 + 32 * ARITY.val)
    (hov : v.val * ARITY.val + ARITY.val ≤ Std.Usize.max)
    (hstart : v.val * ARITY.val ≤ input.val.length)
    (sb : Array Std.U8 83#usize) (k : Std.Usize)
    (hk : k.val = (vertexChildren input.val ARITY.val v.val).length)
    (hsep : core_1.separator.Separator.for_node sep v k = ok sb) :
    hashers.sha256_byte_layout.InternalLayerHasherSha256NodeSliceArrayU832VecArrayU83283.hash_layer.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayU8ENCODED.call
      (ARITY := ARITY) (ENCODED := ENCODED) (input, sep) v ⦃ r =>
      r.val = vertexInput sb.val input.val ARITY.val v.val ⦄ := by
  unfold hashers.sha256_byte_layout.InternalLayerHasherSha256NodeSliceArrayU832VecArrayU83283.hash_layer.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayU8ENCODED.call
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok, SEPARATOR_LEN_eq]
  step as ⟨ start, hstart' ⟩
  step as ⟨ e, he ⟩
  step as ⟨ m, hm ⟩
  step as ⟨ children, hch ⟩
  have hlenI : input.len.val = input.val.length := by simp [Slice.len]
  have hchv : children.val = vertexChildren input.val ARITY.val v.val := by
    rw [hch, vertexChildren, ← hstart', List.take_eq_take_min,
      List.take_eq_take_min (i := ARITY.val)]
    congr 1
    simp only [List.length_drop]
    omega
  have hkc : children.len = k := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, hchv, hk]
  rw [hkc, hsep]
  step with array_index_mut_rangeTo as ⟨ s2, back, hs2, hback ⟩
  step as ⟨ s3, hs3 ⟩
  step as ⟨ s4, hs4 ⟩
  · have hk' : k.val ≤ ARITY.val := by
      rw [hk, vertexChildren]; simp
    apply WP.spec_mono (write_children_spec _ children (by rw [hchv, ← hk]; omega))
    intro r hr
    rw [hr, hback, hs4, hs3, hchv]
    have hsb : sb.val.length = 83 := by simp
    have hb : (List.replicate ENCODED.val 0#u8).setSlice! 0 sb.val =
        sb.val ++ List.replicate (ENCODED.val - 83) 0#u8 := by
      have := setSlice_append [] (List.replicate ENCODED.val 0#u8) sb.val (by simp; omega)
      simpa [hsb] using this
    simp only [Array.to_slice, Slice.from_val, Array.repeat_val, hb, vertexInput, ← hk]
    rw [List.take_left' hsb, List.drop_append, List.drop_replicate,
      List.drop_of_length_le (by omega), hsb]
    simp only [List.nil_append]
    congr 2
    omega

end ark_mc

namespace ark_mc.level_spec
open ark_hashers.sha256.fips_180_4

/-! ### Total CoreModels scalar operations, as step lemmas -/

@[step] theorem u32_from_be_bytes_spec (a : Array Std.U8 4#usize) :
    core.num.U32.from_be_bytes a ⦃ r => r = Aeneas.Std.core.num.U32.from_be_bytes a ⦄ := by
  simp [core.num.U32.from_be_bytes, rust_primitives.arithmetic.from_be_bytes_u32]
@[step] theorem u32_to_be_bytes_spec (x : Std.U32) :
    core.num.U32.to_be_bytes x ⦃ r => r = Aeneas.Std.core.num.U32.to_be_bytes x ⦄ := by
  simp [core.num.U32.to_be_bytes, rust_primitives.arithmetic.to_be_bytes_u32]
@[step] theorem u64_to_be_bytes_spec (x : Std.U64) :
    core.num.U64.to_be_bytes x ⦃ r => r = Aeneas.Std.core.num.U64.to_be_bytes x ⦄ := by
  simp [core.num.U64.to_be_bytes, rust_primitives.arithmetic.to_be_bytes_u64]
@[step] theorem u32_wrapping_add_spec (x y : Std.U32) :
    core.num.U32.wrapping_add x y ⦃ r => r = Aeneas.Std.U32.wrapping_add x y ⦄ := by
  simp [core.num.U32.wrapping_add, rust_primitives.arithmetic.wrapping_add_u32]
theorem rotr_xor_aux (x : BitVec 32) (m : Nat) (hm : m < 32) :
    (x >>> m) ^^^ (x <<< (32 - m)) = x.rotateRight m := by
  rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt hm]
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_or, BitVec.getElem_ushiftRight,
    BitVec.getElem_shiftLeft]
  by_cases h : i < 32 - m
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge x (m + i) (by omega)]

@[step] theorem u32_rotate_right_spec (x n : Std.U32) :
    core.num.U32.rotate_right x n ⦃ r => r = UScalar.rotate_right x n ⦄ := by
  unfold core.num.U32.rotate_right
  step as ⟨m, hm⟩
  split
  · rename_i h0
    rw [Aeneas.Std.WP.spec_ok]
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    have : n.val % 32 = 0 := by rw [← hm, h0]; rfl
    simp only [UScalar.rotate_right]
    rw [← BitVec.rotateRight_mod_eq_rotateRight]
    simp [this, BitVec.rotateRight, BitVec.rotateRightAux]
  · step as ⟨a, ha, hab⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc, hcb⟩
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    simp only [UScalar.bv_xor, hab, hcb, UScalar.rotate_right]
    rw [← BitVec.rotateRight_mod_eq_rotateRight]
    have hbv : (b.val : Nat) = 32 - m.val := hb
    rw [hbv, show n.val % UScalarTy.U32.numBits = m.val from hm.symm]
    exact rotr_xor_aux _ _ (by omega)

theorem compress_block_loop0_ok (block : Array Std.U8 64#usize) (k : Std.Usize) (hk : k.val ≤ 16)
    (sched : Array Std.U32 64#usize) :
    compress_block_loop0 { start := k, «end» := 16#usize } block sched ⦃ _ => True ⦄ := by
  unfold compress_block_loop0
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Array Std.U32 64#usize => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = 16#usize ∧ p.1.start.val ≤ 16)
  · rintro ⟨⟨st, en⟩, sc⟩ ⟨hen, hst⟩
    simp only at hen hst ⊢
    simp only [hen]
    unfold compress_block_loop0.body
    by_cases hlt : st.val < (16#usize).val
    · obtain ⟨st', hst', hnext⟩ := range_next_lt { start := st, «end» := 16#usize } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair]
      step*
    · rw [range_next_ge _ hlt]
      simp
  · exact ⟨rfl, hk⟩

theorem compress_block_loop1_ok (k : Std.Usize) (hk : 16 ≤ k.val ∧ k.val ≤ 64)
    (sched : Array Std.U32 64#usize) :
    compress_block_loop1 { start := k, «end» := 64#usize } sched ⦃ _ => True ⦄ := by
  unfold compress_block_loop1
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Array Std.U32 64#usize => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = 64#usize ∧ 16 ≤ p.1.start.val ∧ p.1.start.val ≤ 64)
  · rintro ⟨⟨st, en⟩, sc⟩ ⟨hen, hst⟩
    simp only at hen hst ⊢
    simp only [hen]
    unfold compress_block_loop1.body
    by_cases hlt : st.val < (64#usize).val
    · obtain ⟨st', hst', hnext⟩ := range_next_lt { start := st, «end» := 64#usize } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair]
      step*
    · rw [range_next_ge _ hlt]
      simp
  · exact ⟨rfl, hk⟩

theorem compress_block_loop2_ok (k : Std.Usize) (hk : k.val ≤ 64)
    (sched : Array Std.U32 64#usize) (w : Array Std.U32 8#usize) :
    compress_block_loop2 { start := k, «end» := 64#usize } sched w ⦃ _ => True ⦄ := by
  unfold compress_block_loop2
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Array Std.U32 8#usize => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = 64#usize ∧ p.1.start.val ≤ 64)
  · rintro ⟨⟨st, en⟩, sc⟩ ⟨hen, hst⟩
    simp only at hen hst ⊢
    simp only [hen]
    unfold compress_block_loop2.body
    by_cases hlt : st.val < (64#usize).val
    · obtain ⟨st', hst', hnext⟩ := range_next_lt { start := st, «end» := 64#usize } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair]
      step*
    · rw [range_next_ge _ hlt]
      simp
  · exact ⟨rfl, hk⟩

theorem compress_block_loop3_ok (k : Std.Usize) (hk : k.val ≤ 8)
    (st0 w : Array Std.U32 8#usize) :
    compress_block_loop3 { start := k, «end» := 8#usize } st0 w ⦃ _ => True ⦄ := by
  unfold compress_block_loop3
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Array Std.U32 8#usize => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = 8#usize ∧ p.1.start.val ≤ 8)
  · rintro ⟨⟨st, en⟩, sc⟩ ⟨hen, hst⟩
    simp only at hen hst ⊢
    simp only [hen]
    unfold compress_block_loop3.body
    by_cases hlt : st.val < (8#usize).val
    · obtain ⟨st', hst', hnext⟩ := range_next_lt { start := st, «end» := 8#usize } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair]
      step*
    · rw [range_next_ge _ hlt]
      simp
  · exact ⟨rfl, hk⟩

theorem compress_block_ok (state : Array Std.U32 8#usize) (block : Array Std.U8 64#usize) :
    compress_block state block ⦃ _ => True ⦄ := by
  unfold compress_block
  step with compress_block_loop0_ok as ⟨ s1 ⟩
  step with compress_block_loop1_ok as ⟨ s2 ⟩
  step with compress_block_loop2_ok as ⟨ w ⟩
  exact compress_block_loop3_ok _ (by simp) _ _

/-! ### Range indexing of arrays and slices -/

/-- `&a[..en]` on an array. -/
@[step]
theorem array_index_rangeTo_spec {T : Type} {N : Std.Usize} (a : Array T N) (en : Std.Usize)
    (h : en.val ≤ N.val) :
    core.Array.Insts.CoreOpsIndexIndex.index
      (core.Slice.Insts.CoreOpsIndexIndex
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T))
      a { «end» := en } ⦃ r => r.val = a.val.take en.val ⦄ := by
  have h' : en ≤ Slice.len (Array.to_slice a) := by
    have : (Slice.len (Array.to_slice a)).val = N.val := by simp [Slice.len, Array.to_slice]
    scalar_tac
  simp only [core.Array.Insts.CoreOpsIndexIndex.index, core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice,
    h', ite_true, bind_tc_ok, bind_ok]
  have : (0#usize).val ≤ en.val ∧ en.val ≤ (Array.to_slice a).length := by
    simp [Array.to_slice, Slice.length]; omega
  simp only [this, and_self, ite_true, bind_tc_ok, bind_ok, Aeneas.Std.WP.spec_ok, List.slice, Slice.from_val]
  simp [Array.to_slice]

/-- `&s[st..]` on a slice. -/
@[step]
theorem slice_index_rangeFrom_spec {T : Type} (s : Slice T) (st : Std.Usize)
    (h : st.val ≤ s.val.length) :
    core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) s
      { start := st } ⦃ r => r.val = s.val.drop st.val ⦄ := by
  have h' : st ≤ Slice.len s := by
    have : (Slice.len s).val = s.val.length := by simp [Slice.len]
    scalar_tac
  simp only [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice,
    h', ite_true, bind_tc_ok, bind_ok]
  have : st.val ≤ (Slice.len s).val ∧ (Slice.len s).val ≤ s.length := by
    simp [Slice.len, Slice.length]; omega
  simp only [this, and_self, ite_true, bind_tc_ok, bind_ok, Aeneas.Std.WP.spec_ok, List.slice, Slice.from_val]
  simp [Slice.len]

/-- `&mut a[st..]` on an array. -/
theorem array_index_mut_rangeFrom {T : Type} {N : Std.Usize} (a : Array T N) (st : Std.Usize)
    (h1 : st.val ≤ N.val) :
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T))
      a { start := st } ⦃ p =>
      p.1.val = a.val.drop st.val ∧
      ∀ t : Slice T, (p.2 t).val = a.val.setSlice! st.val t.val ⦄ := by
  simp only [core.Array.Insts.CoreOpsIndexIndexMut.index_mut, core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice, core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    rust_primitives.slice.slice_length,
    rust_primitives.slice.slice_slice_mut, Slice.subslice, bind_tc_ok, bind_ok, Array.to_slice_mut]
  have : st.val ≤ (Slice.len (Array.to_slice a)).val ∧
      (Slice.len (Array.to_slice a)).val ≤ (Array.to_slice a).length := by
    simp [Array.to_slice, Slice.length, Slice.len]; omega
  simp only [this, and_self, ite_true, bind_tc_ok, bind_ok, Aeneas.Std.WP.spec_ok, uncurry_apply_pair]
  refine ⟨by simp [Array.to_slice, List.slice, Slice.len], fun t => ?_⟩
  simp [Array.to_slice, Array.from_slice]

/-- `&mut s[st..en]` on a slice. -/
theorem slice_index_mut_range {T : Type} (s : Slice T) (st en : Std.Usize)
    (h1 : st.val ≤ en.val) (h2 : en.val ≤ s.val.length) :
    core.Slice.Insts.CoreOpsIndexIndexMut.index_mut
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T)
      s { start := st, «end» := en } ⦃ p =>
      p.1.val = (s.val.drop st.val).take (en.val - st.val) ∧
      ∀ t : Slice T, (p.2 t).val = s.val.setSlice! st.val t.val ⦄ := by
  simp only [core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    rust_primitives.slice.slice_slice_mut, Slice.subslice, bind_tc_ok, bind_ok]
  have : st.val ≤ en.val ∧ en.val ≤ s.length := by simp [Slice.length]; omega
  simp only [this, and_self, ite_true, bind_tc_ok, bind_ok, Aeneas.Std.WP.spec_ok, uncurry_apply_pair]
  exact ⟨by simp [List.slice], fun t => by simp⟩

/-! ### The rest of single-input SHA-256 never panics -/

theorem compress_whole_blocks_loop_ok (input : Slice Std.U8) (n : Std.Usize)
    (hn : n.val = input.val.length / 64) (k : Std.Usize) (hk : k.val ≤ n.val)
    (state : Array Std.U32 8#usize) (block : Array Std.U8 64#usize) :
    compress_whole_blocks_loop { start := k, «end» := n } state input block ⦃ _ => True ⦄ := by
  unfold compress_whole_blocks_loop
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Array Std.U32 8#usize × Array Std.U8 64#usize =>
      p.1.end.val - p.1.start.val)
    (fun p => p.1.end = n ∧ p.1.start.val ≤ n.val)
  · rintro ⟨⟨st, en⟩, sc, bl⟩ ⟨hen, hst⟩
    simp only at hen hst ⊢
    simp only [hen]
    unfold compress_whole_blocks_loop.body
    by_cases hlt : st.val < n.val
    · obtain ⟨st', hst', hnext⟩ := range_next_lt { start := st, «end» := n } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair, MESSAGE_BLOCK_BYTES]
      step as ⟨ s, back, hs, hback ⟩
      step as ⟨ i, hi ⟩
      step as ⟨ i1, hi1 ⟩
      step as ⟨ i2, hi2 ⟩
      step as ⟨ s1, hs1 ⟩
      step as ⟨ s2, hs2 ⟩
      · simp [hs, hs1, Array.to_slice]; omega
      · step with compress_block_ok as ⟨ st1 ⟩
        simp only at hst'
        refine ⟨by omega, by omega⟩
    · rw [range_next_ge _ hlt]
      simp
  · exact ⟨rfl, hk⟩

theorem compress_whole_blocks_ok (state : Array Std.U32 8#usize) (input : Slice Std.U8)
    (first : Std.Usize) (h : first.val ≤ input.val.length / 64) :
    compress_whole_blocks state input first ⦃ _ => True ⦄ := by
  unfold compress_whole_blocks
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok,
    MESSAGE_BLOCK_BYTES]
  step as ⟨ n, hn ⟩
  have : input.len.val = input.val.length := by simp [Slice.len]
  exact compress_whole_blocks_loop_ok input n (by omega) first (by omega) _ _

theorem after_whole_blocks_spec (input : Slice Std.U8) :
    after_whole_blocks input ⦃ r => r.val = input.val.drop (input.val.length / 64 * 64) ⦄ := by
  unfold after_whole_blocks
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok,
    MESSAGE_BLOCK_BYTES]
  step as ⟨ a, ha ⟩
  step as ⟨ b, hb ⟩
  step as ⟨ r, hr ⟩
  simp [Slice.len] at *; rw [hr, hb, ha]

theorem final_block_ok (tail : Slice Std.U8) (mb : Std.Usize) (ht : tail.val.length ≤ 55)
    (hmb : mb.val * 8 < 2 ^ 64) :
    final_block tail mb ⦃ _ => True ⦄ := by
  unfold final_block
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  have hl : tail.len.val = tail.val.length := by simp [Slice.len]
  step as ⟨ _ ⟩
  step with array_index_mut_rangeTo as ⟨ s, back, hs, hback ⟩
  step as ⟨ s1, hs1 ⟩
  · have : (64#usize).val = 64 := rfl
    rw [hs, Array.repeat_val, List.length_take, List.length_replicate]; omega
  step as ⟨ b2, hb2 ⟩
  step with array_index_mut_rangeFrom as ⟨ s2, back1, hs2, hback1 ⟩
  step as ⟨ i1, hi1 ⟩
  step as ⟨ i2, hi2 ⟩
  step as ⟨ a, ha ⟩
  step as ⟨ s3, hs3 ⟩
  step as ⟨ s4, hs4 ⟩

theorem digest_loop_ok (hv : Array Std.U32 8#usize) (k : Std.Usize) (hk : k.val ≤ 8)
    (d : Array Std.U8 32#usize) :
    digest_bytes_from_hash_value_loop { start := k, «end» := 8#usize } hv d ⦃ _ => True ⦄ := by
  unfold digest_bytes_from_hash_value_loop
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Array Std.U8 32#usize => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = 8#usize ∧ p.1.start.val ≤ 8)
  · rintro ⟨⟨st, en⟩, dd⟩ ⟨hen, hst⟩
    simp only at hen hst ⊢
    simp only [hen]
    unfold digest_bytes_from_hash_value_loop.body
    by_cases hlt : st.val < (8#usize).val
    · obtain ⟨st', hst', hnext⟩ := range_next_lt { start := st, «end» := 8#usize } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair]
      have h8 : (8#usize).val = 8 := rfl
      step as ⟨ i, hi ⟩
      step as ⟨ i1, hi1 ⟩
      step with array_index_mut_range as ⟨ s, back, hs, hback ⟩
      step as ⟨ x, hx ⟩
      step as ⟨ a, ha ⟩
      step as ⟨ s1, hs1 ⟩
      step as ⟨ s2, hs2 ⟩
      · rw [hs, hs1]; simp [Array.to_slice]; omega
      · simp only at hst'; omega
    · rw [range_next_ge _ hlt]
      simp
  · exact ⟨rfl, hk⟩

theorem digest_ok (hv : Array Std.U32 8#usize) :
    digest_bytes_from_hash_value hv ⦃ _ => True ⦄ := by
  unfold digest_bytes_from_hash_value
  exact digest_loop_ok _ _ (by simp) _

/-- `slice == array` on bytes is `true` when the contents agree. -/
theorem slice_eq_array_true {N : Std.Usize} (s : Slice Std.U8) (a : Array Std.U8 N)
    (h : s.val = a.val) :
    core.Slice.Insts.CoreCmpPartialEqArray.eq core.U8.Insts.CoreCmpPartialEqU8 s a ⦃ b => b = true ⦄ := by
  unfold core.Slice.Insts.CoreCmpPartialEqArray.eq
  have hlen : Slice.len s = N := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, h]
  simp only [rust_primitives.slice.slice_length, bind_tc_ok, bind_ok, hlen, bne_self_eq_false,
    Bool.false_eq_true, ite_false]
  unfold core.Slice.Insts.CoreCmpPartialEqArray.eq_loop
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Bool => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = N ∧ p.2 = true)
  · rintro ⟨⟨st, en⟩, b⟩ ⟨hen, hb⟩
    simp only at hen hb ⊢
    simp only [hen, hb]
    unfold core.Slice.Insts.CoreCmpPartialEqArray.eq_loop.body
    by_cases hlt : st.val < N.val
    · obtain ⟨st', hst', hnext⟩ := range_next_lt { start := st, «end» := N } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair, ite_true,
        rust_primitives.slice.slice_index, rust_primitives.slice.array_index]
      step as ⟨ x, hx1, hx ⟩
      step as ⟨ y, hy1, hy ⟩
      have hxy : x = y := by
        rw [hx, hy]; simp [Array.to_slice, h]
      simp only [core.U8.Insts.CoreCmpPartialEqU8, hxy, beq_self_eq_true, ite_true, bind_tc_ok, bind_ok,
        Aeneas.Std.WP.spec_ok]
      simp only at hst'
      exact ⟨trivial, trivial, by omega⟩
    · rw [range_next_ge _ hlt]
      simp
  · exact ⟨rfl, rfl⟩

theorem shared_compress_ok {n : Std.Usize} (ssp : ark_hashers.sha256.Sha256SharedPrefix n)
    (input : Array Std.U8 n) (h64 : 64 ≤ n.val) (h55 : n.val % 64 ≤ 55)
    (hpre : input.val.take 64 = ssp.prefix.val) (h8 : n.val * 8 < 2 ^ 64) :
    ark_hashers.sha256.Sha256SharedPrefix.Insts.Ark_hashersBatch_compressionBatchCompressionINPUT_BYTES32.compress
      ssp input ⦃ _ => True ⦄ := by
  unfold ark_hashers.sha256.Sha256SharedPrefix.Insts.Ark_hashersBatch_compressionBatchCompressionINPUT_BYTES32.compress
  simp only [MESSAGE_BLOCK_BYTES]
  have h64' : (64#usize).val = 64 := rfl
  step as ⟨ _ ⟩
  step as ⟨ i, hi ⟩
  step as ⟨ _ ⟩
  step as ⟨ s, hs ⟩
  step with slice_eq_array_true as ⟨ b, hb ⟩
  step as ⟨ _ ⟩
  step as ⟨ s1, hs1 ⟩
  step with compress_whole_blocks_ok as ⟨ st ⟩
  step as ⟨ s2, hs2 ⟩
  step with after_whole_blocks_spec as ⟨ s3, hs3 ⟩
  step with final_block_ok as ⟨ fb ⟩
  · rw [hs3, hs2]; simp [Array.to_slice]
    have := Nat.mod_add_div n.val 64
    omega
  step with compress_block_ok as ⟨ st1 ⟩
  exact digest_ok _

theorem shared_new_ok (n : Std.Usize) (p : Array Std.U8 64#usize) :
    ark_hashers.sha256.Sha256SharedPrefix.new n p ⦃ r => r.prefix = p ⦄ := by
  unfold ark_hashers.sha256.Sha256SharedPrefix.new
  step with compress_block_ok as ⟨ st ⟩

/-! ### Batching: `compress_many` and the staging loops -/

theorem set_at_length {α : Type} (A D : List α) (x : α) (h : 0 < D.length) :
    (A ++ D).set A.length x = (A ++ [x]) ++ D.drop 1 := by
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self]
  cases D with
  | nil => simp at h
  | cons d D => simp

/-- The default `compress_many`: output `j` is `compress(inputs[j])`. -/
theorem compress_many_spec {Self : Type} {E D : Std.Usize}
    (inst : ark_hashers.batch_compression.BatchCompression Self E D) (self : Self)
    (inputs : Slice (Array Std.U8 E)) (outputs : Slice (Array Std.U8 D))
    (hl : inputs.val.length = outputs.val.length) (G : Nat → Array Std.U8 D)
    (hG : ∀ j (hj : j < inputs.val.length), inst.compress self (inputs.val[j]) = ok (G j)) :
    ark_hashers.batch_compression.BatchCompression.compress_many.default inst self inputs outputs
      ⦃ r => r.val = (List.range inputs.val.length).map G ⦄ := by
  unfold ark_hashers.batch_compression.BatchCompression.compress_many.default
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  have hlen : Slice.len inputs = Slice.len outputs := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hl]
  simp only [hlen, massert, ite_true, bind_tc_ok, bind_ok, decide_true]
  unfold ark_hashers.batch_compression.BatchCompression.compress_many.default_loop
  have hL : (Slice.len outputs).val = inputs.val.length := by simp [Slice.len, hl]
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Slice (Array Std.U8 D) => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = Slice.len outputs ∧ p.1.start.val ≤ inputs.val.length ∧
      p.2.val = (List.range p.1.start.val).map G ++ outputs.val.drop p.1.start.val)
  · rintro ⟨⟨st, en⟩, os⟩ ⟨hen, hst, hos⟩
    simp only at hen hst hos ⊢
    simp only [hen]
    unfold ark_hashers.batch_compression.BatchCompression.compress_many.default_loop.body
    by_cases hlt : st.val < (Slice.len outputs).val
    · obtain ⟨st', hst', hnext⟩ := range_next_lt { start := st, «end» := Slice.len outputs } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair]
      step as ⟨ x, hx1, hx ⟩
      simp only [hx, hG _ hx1, bind_tc_ok, bind_ok]
      have hosl : os.val.length = inputs.val.length := by simp [hos, hl]; omega
      step as ⟨ o, hol, ho ⟩
      · simp only at hst'
        refine ⟨by omega, ?_, by omega⟩
        have hA : (List.map G (List.range st.val)).length = st.val := by simp
        rw [ho]
        simp only [Slice.set_val_eq, hos]
        have := set_at_length (List.map G (List.range st.val)) (outputs.val.drop st.val) (G st.val)
          (by simp; omega)
        rw [hA] at this
        rw [this, hst', List.range_succ, List.map_append, List.drop_drop]
        simp [Nat.add_comm]
    · rw [range_next_ge _ hlt]
      simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, Aeneas.Std.WP.spec_ok]
      have : st.val = inputs.val.length := by omega
      rw [hos, this, hl, List.drop_of_length_le (le_refl _), List.append_nil]
  · refine ⟨rfl, by simp, by simp⟩

/-- The inner staging loop of `staged`: lane `j < n` gets `encode(start + j)`. -/
theorem staged_inner_spec {T4 : Type} {S E : Std.Usize}
    (inst : core.ops.function.Fn T4 Std.Usize (Array Std.U8 E)) (encode : T4)
    (enc : Nat → Array Std.U8 E) (start n : Std.Usize) (hn : n.val ≤ S.val)
    (hov : start.val + n.val ≤ Std.Usize.max)
    (hcall : ∀ i : Std.Usize, start.val ≤ i.val → i.val < start.val + n.val →
      inst.call encode i = ok (enc i.val))
    (staging0 : Array (Array Std.U8 E) S) :
    hashers.staging.staged_loop0_loop0 inst { start := 0#usize, «end» := n } 0#usize encode
      staging0 start ⦃ r =>
      r.val = (List.range n.val).map (fun j => enc (start.val + j)) ++ staging0.val.drop n.val ⦄ := by
  unfold hashers.staging.staged_loop0_loop0
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Array (Array Std.U8 E) S =>
      p.1.end.val - p.1.start.val)
    (fun p => p.1.end = n ∧ p.1.start.val ≤ n.val ∧
      p.2.val = (List.range p.1.start.val).map (fun j => enc (start.val + j)) ++
        staging0.val.drop p.1.start.val)
  · rintro ⟨⟨k, en⟩, stg⟩ ⟨hen, hk, hstg⟩
    simp only at hen hk hstg ⊢
    simp only [hen]
    unfold hashers.staging.staged_loop0_loop0.body
    by_cases hlt : k.val < n.val
    · obtain ⟨k', hk', hnext⟩ := range_next_lt { start := k, «end» := n } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair]
      step as ⟨ i, hi ⟩
      step as ⟨ i1, hi1 ⟩
      simp only [hcall i1 (by simp at hi; omega) (by simp at hi; omega), bind_tc_ok, bind_ok]
      have hsl : stg.val.length = S.val := by simp
      step as ⟨ a1, ha1 ⟩
      simp only at hk'
      refine ⟨by omega, ?_, by omega⟩
      have hA : (List.map (fun j => enc (start.val + j)) (List.range k.val)).length = k.val := by simp
      rw [ha1]
      simp only [Array.set_val_eq, hstg]
      have := set_at_length (List.map (fun j => enc (start.val + j)) (List.range k.val))
        (staging0.val.drop k.val) (enc i1.val) (by simp; omega)
      rw [hA] at this
      rw [this, hk', List.range_succ, List.map_append, List.drop_drop]
      simp only [hi1, hi, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
        List.nil_append, Nat.zero_add]
    · rw [range_next_ge _ hlt]
      simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, Aeneas.Std.WP.spec_ok]
      have : k.val = n.val := by omega
      rw [hstg, this]
  · refine ⟨rfl, by simp, by simp⟩

/-- `staged`: output `j` is `compress(encode(j))`. -/
theorem staged_spec {H T4 : Type} (S : Std.Usize) (hS : 0 < S.val) {E D : Std.Usize}
    (binst : ark_hashers.batch_compression.BatchCompression H E D)
    (hcm : binst.compress_many = ark_hashers.batch_compression.BatchCompression.compress_many.default binst)
    (inst : core.ops.function.Fn T4 Std.Usize (Array Std.U8 E)) (hasher : H)
    (out : Slice (Array Std.U8 D)) (encode : T4)
    (enc : Nat → Array Std.U8 E) (G : Nat → Array Std.U8 D)
    (hov : out.val.length + S.val ≤ Std.Usize.max)
    (hcall : ∀ i : Std.Usize, i.val < out.val.length → inst.call encode i = ok (enc i.val))
    (hG : ∀ j, j < out.val.length → binst.compress hasher (enc j) = ok (G j)) :
    hashers.staging.staged S binst inst hasher 0#usize out encode
      ⦃ r => r.val = (List.range out.val.length).map G ⦄ := by
  unfold hashers.staging.staged hashers.staging.staged_loop0
  apply loop.spec_decr_nat
    (fun p : Slice (Array Std.U8 D) × Array (Array Std.U8 E) S × Std.Usize =>
      out.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ out.val.length ∧
      p.1.val = (List.range p.2.2.val).map G ++ out.val.drop p.2.2.val)
  · rintro ⟨o1, stg, st⟩ ⟨hst, ho1⟩
    simp only at hst ho1 ⊢
    unfold hashers.staging.staged_loop0.body
    have hlo : o1.val.length = out.val.length := by simp [ho1]; omega
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    have hlen : (Slice.len o1).val = out.val.length := by simp [Slice.len, hlo]
    split
    · rename_i hlt
      have hlt' : st.val < out.val.length := by scalar_tac
      step as ⟨ i1, hi1 ⟩
      step as ⟨ en, hen ⟩
      step as ⟨ n, hn ⟩
      have hen2 : en.val = min out.val.length (st.val + S.val) := by
        rw [hen, hlen, hi1]; omega
      have hn' : n.val = min (out.val.length - st.val) S.val := by omega
      step with staged_inner_spec (S := S) inst encode enc st n (by omega) (by omega)
        (fun i h1 h2 => hcall i (by omega)) as ⟨ stg1, hstg1 ⟩
      step as ⟨ sl, hsl ⟩
      have hA : (List.map (fun j => enc (st.val + j)) (List.range n.val)).length = n.val := by simp
      have hslv : sl.val = (List.range n.val).map (fun j => enc (st.val + j)) := by
        rw [hsl, hstg1, List.take_left' hA]
      step with slice_index_mut_range as ⟨ s1, back, hs1, hback ⟩
      rw [hcm]
      have hs1l : s1.val.length = n.val := by
        rw [hs1, List.length_take, List.length_drop, hlo]; omega
      step with compress_many_spec binst hasher sl s1 (by
          rw [hslv, hs1l]; simp) (fun j => G (st.val + j)) (by
          intro j hj
          have hj' : j < n.val := by rw [hslv] at hj; simpa using hj
          have : sl.val[j] = enc (st.val + j) := by
            simp only [hslv, List.getElem_map, List.getElem_range]
          rw [this]
          exact hG _ (by omega)) as ⟨ s2, hs2 ⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hback, hs2, ho1]
      have hP : (List.map G (List.range st.val)).length = st.val := by simp
      have := setSlice_append (List.map G (List.range st.val)) (out.val.drop st.val)
        (List.map (fun j => G (st.val + j)) (List.range sl.val.length)) (by
          simp [hslv]; omega)
      rw [hP] at this
      rw [this, List.drop_drop, hslv]
      simp only [List.length_map, List.length_range, List.append_assoc]
      have hen' : en.val = st.val + n.val := by omega
      rw [hen', List.range_add, List.map_append, List.map_map]
      simp only [List.append_assoc]
      congr 2
    · rename_i hge
      simp only [Aeneas.Std.WP.spec_ok]
      have : st.val = out.val.length := by
        have : ¬ st.val < out.val.length := by scalar_tac
        omega
      rw [ho1, this, List.drop_of_length_le (le_refl _), List.append_nil]
  · refine ⟨by simp, by simp⟩

/-! ### `hash_all`'s prefix block -/

theorem from_fn_go_prefix {T1 : Type} {ENCODED : Std.Usize}
    (inst : core.ops.function.Fn T1 Std.Usize (Array Std.U8 ENCODED)) (lb : Slice Std.U8)
    (n : Nat) (hn : n ≤ lb.val.length) (hn' : n ≤ 64) :
    rust_primitives.slice.array_from_fn_go
      (hashers.sha256_byte_layout.hash_all.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8 inst)
      lb n = ok (lb.val.take n, lb) := by
  induction n with
  | zero => simp [rust_primitives.slice.array_from_fn_go]
  | succ k ih =>
    simp only [rust_primitives.slice.array_from_fn_go, ih (by omega) (by omega), bind_tc_ok, bind_ok,
      hashers.sha256_byte_layout.hash_all.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8,
      hashers.sha256_byte_layout.hash_all.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut]
    have hk : (⟨BitVec.ofNat _ k⟩ : Std.Usize).val = k := by
      simp only [UScalar.val, BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      have := System.Platform.numBits_eq
      rcases this with h | h <;> simp [UScalarTy.numBits, h] <;> omega
    have hlt : k < lb.val.length := by omega
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hk, List.getElem?_eq_getElem hlt,
      bind_tc_ok, bind_ok, List.take_succ_eq_append_getElem hlt]

theorem from_fn_prefix {T1 : Type} {ENCODED : Std.Usize}
    (inst : core.ops.function.Fn T1 Std.Usize (Array Std.U8 ENCODED)) (lb : Slice Std.U8)
    (hn : 64 ≤ lb.val.length) :
    core.array.from_fn 64#usize
      (hashers.sha256_byte_layout.hash_all.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8 inst)
      lb ⦃ r => r.val = lb.val.take 64 ⦄ := by
  simp only [core.array.from_fn, rust_primitives.slice.array_from_fn]
  have h64 : (64#usize).val = 64 := rfl
  have hgo := from_fn_go_prefix inst lb (64#usize).val (by rw [h64]; exact hn) (by rw [h64])
  rw [hgo]; erw [bind_ok]
  have : (lb.val.take (64#usize).val).length = (64#usize).val := by simp; omega
  rw [dif_pos this, Aeneas.Std.WP.spec_ok, Array.from_val, h64]

/-- The first 64 bytes of `l`, padded with zeros if `l` is shorter. -/
def prefixOf (l : List Std.U8) : Array Std.U8 64#usize :=
  Array.from ((l ++ List.replicate 64 0#u8).take 64) (by simp)

/-- The extracted single-input SHA-256 as a pure function of an `n`-byte
array: `Sha256SharedPrefix::new(a[..64]).compress(a)`, the one-shot path that
`hash_all` runs (first block precomputed, then the remaining blocks and the
FIPS 180-4 padding). Where the extracted code would panic it is given an
arbitrary value; `HashAllSpec` only uses it where it does not. -/
def sha256Shared (n : Std.Usize) (a : Array Std.U8 n) : Digest :=
  match (do
      let ssp ← ark_hashers.sha256.Sha256SharedPrefix.new n (prefixOf a.val)
      ark_hashers.sha256.Sha256SharedPrefix.Insts.Ark_hashersBatch_compressionBatchCompressionINPUT_BYTES32.compress
        ssp a).match with
  | .ok d => d
  | _ => Array.repeat 32#usize 0#u8

/-- `sha256Shared` on a byte list (of any length that fits a `usize`). -/
def sha256Bytes (l : List Std.U8) : Digest :=
  if h : l.length < 2 ^ UScalarTy.Usize.numBits then
    sha256Shared (UScalar.ofNatCore l.length h) (Array.from l (by simp [UScalar.ofNatCore_val_eq]))
  else Array.repeat 32#usize 0#u8

theorem sha256Bytes_val {n : Std.Usize} (a : Array Std.U8 n) :
    sha256Bytes a.val = sha256Shared n a := by
  have hlt : a.val.length < 2 ^ UScalarTy.Usize.numBits := by
    have := n.hBounds; simp at this ⊢; omega
  simp only [sha256Bytes, hlt, _root_.dite_true]
  have hm : UScalar.ofNatCore (ty := .Usize) a.val.length hlt = n := by
    apply UScalar.eq_of_val_eq; simp [UScalar.ofNatCore_val_eq]
  have key : ∀ (m : Std.Usize) (hmn : m = n) (b : Array Std.U8 m), b.val = a.val →
      sha256Shared m b = sha256Shared n a := by
    intro m hmn b hb
    subst hmn
    have : b = a := Aeneas.Std.Array.ext _ _ hb
    rw [this]
  exact key _ hm _ (by simp)

theorem exists_of_spec {α : Type} {m : RustM α} {P : α → Prop} (h : m ⦃ r => P r ⦄) :
    ∃ x, m = ok x ∧ P x := by
  exact WP.spec_imp_exists h

/-- `Sha256SharedPrefix::compress` with the prefix state of `a`'s own first
block returns `sha256Shared n a`. -/
theorem shared_compress_eq {n : Std.Usize} (a : Array Std.U8 n) (h64 : 64 ≤ n.val)
    (h55 : n.val % 64 ≤ 55) (h8 : n.val * 8 < 2 ^ 64)
    (ssp : ark_hashers.sha256.Sha256SharedPrefix n)
    (hssp : ark_hashers.sha256.Sha256SharedPrefix.new n (prefixOf a.val) = ok ssp) :
    ark_hashers.sha256.Sha256SharedPrefix.Insts.Ark_hashersBatch_compressionBatchCompressionINPUT_BYTES32.compress
      ssp a = ok (sha256Shared n a) := by
  have hp : ssp.prefix = prefixOf a.val := by
    have := shared_new_ok n (prefixOf a.val)
    rw [hssp, Aeneas.Std.WP.spec_ok] at this; exact this
  have hpre : a.val.take 64 = ssp.prefix.val := by
    rw [hp, prefixOf]
    have : a.val.length = n.val := by simp
    simp [List.take_append_of_le_length (by omega : 64 ≤ a.val.length)]
  obtain ⟨d, hd, -⟩ := exists_of_spec (shared_compress_ok ssp a h64 h55 hpre h8)
  have hc : (do
      let ssp ← ark_hashers.sha256.Sha256SharedPrefix.new n (prefixOf a.val)
      ark_hashers.sha256.Sha256SharedPrefix.Insts.Ark_hashersBatch_compressionBatchCompressionINPUT_BYTES32.compress
        ssp a) = ok d := by rw [hssp, bind_ok, hd]
  rw [hd, sha256Shared]
  split
  · rename_i d' heq
    have h2 : MatchResult.ok d = MatchResult.ok d' :=
      ((congrArg RustM.match hc).trans RustM.match.ok).symm.trans heq
    cases h2; rfl
  · rename_i hne
    exact (hne d ((congrArg RustM.match hc).trans RustM.match.ok)).elim

end ark_mc.level_spec

namespace ark_mc
open level_spec

/-- `Separator::layer_bytes`: the first `83 - 9 = 74` bytes of the buffer. -/
theorem layer_bytes_spec_83 (sep : core_1.separator.Separator 83#usize) :
    core_1.separator.Separator.layer_bytes sep ⦃ r => r.val = sep.buf.val.take 74 ⦄ := by
  unfold core_1.separator.Separator.layer_bytes
  step as ⟨ i, hi ⟩
  step as ⟨ r, hr ⟩
  rw [hr, hi]

/-- Item 3. `hash_all` hashes each encoding with `H`: for every output slot
`i`, digest `i` is `H` of the bytes `encode(i)` returns.

The quantified arguments are all of `hash_all`'s, under its real
preconditions:
* `64 ≤ ENCODED`, `ENCODED % 64 ≤ 55` and `8·ENCODED < 2^64`: asserted (or,
  for the last, needed to avoid overflow of the bit length) by
  `Sha256SharedPrefix::compress`. The production encodings are 147, 211 and
  339 bytes (`ENCODED % 64 = 19`).
* `encode(i)` returns, for each `i < out.len()`, an encoding whose first 64
  bytes are the separator's (`pid ‖ sid`); `compress` asserts this.
* `out.len() + 16 ≤ usize::MAX`: the chunk loop computes `start + 16`. This
  is slightly stronger than needed (the exact condition depends on the last
  multiple of 16 below `out.len()`) and holds for every slice that fits in
  memory, since a digest is 32 bytes.

Not vacuous: for each such argument list the hypotheses are about the
arguments only (e.g. the arity-2 closure with `ENCODED = 147` meets them), and
the conclusion pins `H` down on every byte list `l` with `64 ≤ |l|`,
`|l| % 64 ≤ 55`, `8|l| < 2^64` (take `out` of length 1 and `encode` constant
`l`, with a separator starting with `l[..64]`). FIPS 180-4 SHA-256 meets it
exactly when the extracted `compress_block` and padding compute SHA-256, which
is what the code is (the shared prefix block is the input's own first block);
that equation is not proved here. -/
def HashAllSpec (H : List Std.U8 → Digest) : Prop :=
  ∀ (T1 : Type) (ENCODED : Std.Usize)
    (inst : core.ops.function.Fn T1 Std.Usize (Array Std.U8 ENCODED))
    (sep : core_1.separator.Separator 83#usize) (out : Slice Digest) (encode : T1)
    (enc : Nat → Array Std.U8 ENCODED),
    64 ≤ ENCODED.val → ENCODED.val % 64 ≤ 55 → ENCODED.val * 8 < 2 ^ 64 →
    out.val.length + 16 ≤ Std.Usize.max →
    (∀ i : Std.Usize, i.val < out.val.length → inst.call encode i = ok (enc i.val)) →
    (∀ i, i < out.val.length → (enc i).val.take 64 = sep.buf.val.take 64) →
    hashers.sha256_byte_layout.hash_all inst sep out encode ⦃ r =>
      r.val = (List.range out.val.length).map (fun i => H (enc i).val) ⦄

/-- Item 3: the extracted single-input SHA-256 (`sha256Bytes`, the one-shot
shared-prefix path as a pure function) satisfies `HashAllSpec`: the staged,
batched path computes the same digests as hashing each input on its own. -/
theorem hash_all_hashes : HashAllSpec sha256Bytes := by
  intro T1 ENCODED inst sep out encode enc h64 h55 h8 hov hcall hpre
  unfold hashers.sha256_byte_layout.hash_all
  step with layer_bytes_spec_83 as ⟨ lb, hlb ⟩
  step with from_fn_prefix as ⟨ p, hp ⟩
  · rw [hlb]; simp
  have hp' : p.val = sep.buf.val.take 64 := by
    rw [hp, hlb, List.take_take]; rfl
  obtain ⟨ssp, hssp, -⟩ := exists_of_spec (shared_new_ok ENCODED p)
  rw [hssp]; erw [bind_ok]
  have hG : ∀ j, j < out.val.length →
      ark_hashers.sha256.Sha256SharedPrefix.Insts.Ark_hashersBatch_compressionBatchCompressionINPUT_BYTES32.compress
        ssp (enc j) = ok (sha256Bytes (enc j).val) := by
    intro j hj
    have hpj : p = prefixOf (enc j).val := by
      apply Aeneas.Std.Array.ext
      rw [hp', prefixOf, Array.from_val]
      have : (enc j).val.length = ENCODED.val := by simp
      simp only [List.take_append_of_le_length (by omega : 64 ≤ (enc j).val.length)]
      exact (hpre j hj).symm
    rw [sha256Bytes_val]
    exact shared_compress_eq (enc j) h64 h55 h8 ssp (hpj ▸ hssp)
  unfold hashers.staging.hash_staged
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  split
  · exact staged_spec 4#usize (by simp) _ rfl inst ssp out encode enc _
      (by simp at *; omega) hcall hG
  · exact staged_spec 16#usize (by simp) _ rfl inst ssp out encode enc _ hov hcall hG

/-- Item 3 as asked: some `H` satisfies `HashAllSpec`. -/
theorem hash_all_exists : ∃ H, HashAllSpec H := ⟨sha256Bytes, hash_all_hashes⟩


theorem ceil_div_aux (x y : Nat) (hy : 0 < y) :
    (x + y - 1) / y = x / y + (if 0 < x % y then 1 else 0) := by
  have h := Nat.div_add_mod x y
  have hlt := Nat.mod_lt x hy
  apply Nat.div_eq_of_lt_le
  · generalize x / y = q at *
    generalize x % y = r at *
    subst h
    have e : (q + (if 0 < r then 1 else 0)) * y = y * q + (if 0 < r then y else 0) := by
      split <;> ring
    rw [e]
    generalize y * q = M
    split <;> omega
  · generalize x / y = q at *
    generalize x % y = r at *
    subst h
    have e : (q + (if 0 < r then 1 else 0) + 1) * y = y * q + (if 0 < r then y else 0) + y := by
      split <;> ring
    rw [e]
    generalize y * q = M
    split <;> omega

theorem div_ceil_spec (x y : Std.Usize) (hy : 0 < y.val) :
    core.num.Usize.div_ceil x y ⦃ r => r.val = (x.val + y.val - 1) / y.val ⦄ := by
  unfold core.num.Usize.div_ceil
  step as ⟨ d, hd ⟩
  step as ⟨ m, hm ⟩
  rw [ceil_div_aux _ _ hy]
  split
  · rename_i hpos
    have hm0 : 0 < x.val % y.val := by scalar_tac
    have hy2 : 2 ≤ y.val := by
      rcases Nat.lt_or_ge y.val 2 with h | h
      · have : y.val = 1 := by omega
        rw [this, Nat.mod_one] at hm0; omega
      · exact h
    have hdx : d.val * 2 ≤ x.val := by
      rw [hd]
      calc x.val / y.val * 2 ≤ x.val / y.val * y.val := Nat.mul_le_mul_left _ hy2
        _ ≤ x.val := Nat.div_mul_le_self _ _
    have hx1 : 1 ≤ x.val := by
      rcases Nat.eq_zero_or_pos x.val with h | h
      · rw [h, Nat.zero_mod] at hm0; omega
      · exact h
    step as ⟨ r, hr ⟩
    rw [hr, hd, if_pos hm0]
  · rename_i hpos
    have hm0 : ¬ 0 < x.val % y.val := by scalar_tac
    simp only [Aeneas.Std.WP.spec_ok, if_neg hm0, hd]; rfl

theorem clone_u8_fold {N : Std.Usize} (l acc : List Std.U8) (c : core.array.CloneArray.clone.closure Std.U8 N) :
    l.foldlM (fun (s : List Std.U8 × core.array.CloneArray.clone.closure Std.U8 N) (x : Std.U8) => do
      let __x ← core.array.CloneArray.clone.closure.Insts.CoreOpsFunctionFnMutTupleTT.call_mut (N := N)
          core.U8.Insts.CoreCloneClone s.2 x
      ok (s.1 ++ [__x.1], __x.2)) (acc, c) = ok (acc ++ l, c) := by
  induction l generalizing acc with
  | nil => simp; rfl
  | cons x xs ih =>
    simp only [List.foldlM_cons,
      core.array.CloneArray.clone.closure.Insts.CoreOpsFunctionFnMutTupleTT.call_mut,
      core.U8.Insts.CoreCloneClone, core.U8.Insts.CoreCloneClone.clone, bind_tc_ok, bind_ok] at ih ⊢
    simp [ih]

theorem arr_clone_ok (x : Array Std.U8 32#usize) :
    (core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone).clone x = ok x := by
  simp only [core.Array.Insts.CoreCloneClone, core.Array.Insts.CoreCloneClone.clone,
    core.array.Array.map, rust_primitives.slice.array_map]
  split
  · rename_i e _ h; erw [clone_u8_fold] at h; rw [RustM.match.ok] at h; simp at h
  · rename_i h; erw [clone_u8_fold] at h; rw [RustM.match.ok] at h; simp at h
  · rename_i r h
    erw [clone_u8_fold] at h; rw [RustM.match.ok] at h
    simp only [MatchResult.ok.injEq] at h
    subst h
    simp

theorem from_elem_digest_spec (a : Digest) (n : Std.Usize) :
    alloc.vec.from_elem (core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone) a n
      ⦃ r => (show Slice Digest from r).val.length = n.val ⦄ := by
  simp only [alloc.vec.from_elem, rust_primitives.sequence.seq_create, bind_tc_ok, bind_ok]
  split
  · rename_i h0; erw [bind_ok]; exact (Aeneas.Std.WP.spec_ok (p := fun r => (show Slice Digest from r).val.length = n.val) (Slice.new Digest)).mpr (by rw [h0]; rfl)
  · rw [mapM_ok_eq (core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone).clone
      arr_clone_ok]
    have hl : (List.replicate (n.val - 1) a ++ [a]).length ≤ Std.Usize.max := by
      have : n.val ≤ Std.Usize.max := by scalar_tac
      simp; omega
    rw [RustM.match.ok]
    simp only [hl, _root_.dite_true]
    erw [bind_ok]
    exact (Aeneas.Std.WP.spec_ok (p := fun r => (show Slice Digest from r).val.length = n.val) _).mpr
      (by simp; omega)


theorem vertexInput_length (sep : List Std.U8) (xs : List Digest) (a v : Nat) :
    (vertexInput sep xs a v).length = sep.length + 32 * a := by
  have : (vertexChildren xs a v).length ≤ a := by simp [vertexChildren]
  simp [vertexInput]; omega

/-- Items 2 and 3 together: one level of `Sha256Node<ARITY, ENCODED>` hashing
(what `hash_input` returns, through `hash_layer`) is, vertex by vertex, `H` of
`sep_v ‖ children_v ‖ 0…0`, for any `H` meeting `HashAllSpec`.

`sbs v` is what `separator.for_node(v, k_v)` returns for vertex `v` (taken as
given; it is the other proof's subject), and its first 64 bytes are the
separator's own (`pid ‖ sid`, which `for_node` does not touch). Preconditions:
`1 ≤ ARITY ≤ 255` and `ENCODED = 83 + 32·ARITY` (both asserted by
`hash_layer`), and `input.len() + ARITY + 16 ≤ usize::MAX` (no overflow in
`v·ARITY + ARITY` and in the chunk loop; true of every slice in memory). -/
theorem hash_layer_hashes_vertices (H : List Std.U8 → Digest) (hH : HashAllSpec H)
    {ARITY ENCODED : Std.Usize} (self : hashers.sha256_byte_layout.Sha256Node ARITY ENCODED)
    (sep : core_1.separator.Separator 83#usize) (input : Slice Digest)
    (sbs : Nat → Array Std.U8 83#usize) (ks : Nat → Std.Usize)
    (hA : 1 ≤ ARITY.val ∧ ARITY.val ≤ 255) (hE : ENCODED.val = 83 + 32 * ARITY.val)
    (hov : input.val.length + ARITY.val + 16 ≤ Std.Usize.max)
    (hk : ∀ v, (ks v).val = (vertexChildren input.val ARITY.val v).length)
    (hsep : ∀ v : Std.Usize, v.val * ARITY.val < input.val.length →
      core_1.separator.Separator.for_node sep v (ks v.val) = ok (sbs v.val))
    (hpre : ∀ v, v * ARITY.val < input.val.length → (sbs v).val.take 64 = sep.buf.val.take 64) :
    hashers.sha256_byte_layout.Sha256Node.Insts.Ark_mcCore_1HasherInternalLayerHasherSliceArrayU832VecArrayU83283.hash_layer
      self sep input ⦃ r =>
      (show Slice Digest from r).val =
        (List.range ((input.val.length + ARITY.val - 1) / ARITY.val)).map
          (fun v => H (vertexInput (sbs v).val input.val ARITY.val v)) ⦄ := by
  unfold hashers.sha256_byte_layout.Sha256Node.Insts.Ark_mcCore_1HasherInternalLayerHasherSliceArrayU832VecArrayU83283.hash_layer
  simp only [SEPARATOR_LEN_eq, hashers.sha256_byte_layout.DIGEST_LEN, core.slice.Slice.len,
    rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  step as ⟨ _ ⟩
  step as ⟨ _ ⟩
  step as ⟨ i, hi ⟩
  step as ⟨ i2, hi2 ⟩
  step as ⟨ _ ⟩
  step with div_ceil_spec as ⟨ nv, hnv ⟩
  step with from_elem_digest_spec as ⟨ digests, hdig ⟩
  simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut, alloc.vec.Vec.as_mut_slice,
    rust_primitives.sequence.seq_to_slice_mut, bind_tc_ok, bind_ok, uncurry_apply_pair]
  have hlenI : input.len.val = input.val.length := by simp [Slice.len]
  have hA1 : 0 < ARITY.val := by omega
  -- a vertex below `⌈len / ARITY⌉` starts inside the input
  have hvert : ∀ v : Nat, v < nv.val → v * ARITY.val < input.val.length := by
    intro v hv
    rw [hnv, hlenI] at hv
    have h1 : (v + 1) * ARITY.val ≤ input.val.length + ARITY.val - 1 :=
      (Nat.le_div_iff_mul_le hA1).mp hv
    have : (v + 1) * ARITY.val = v * ARITY.val + ARITY.val := by ring
    omega
  have hnv_le : nv.val ≤ input.val.length + ARITY.val := by
    rw [hnv, hlenI]
    exact le_trans (Nat.div_le_self _ _) (by omega)
  have hElen : ∀ v, (vertexInput (sbs v).val input.val ARITY.val v).length = ENCODED.val := by
    intro v; rw [vertexInput_length, hE]; simp
  let enc : Nat → Array Std.U8 ENCODED := fun v =>
    Array.from (vertexInput (sbs v).val input.val ARITY.val v) (hElen v)
  have hcall : ∀ i : Std.Usize, i.val < digests.val.length →
      (hashers.sha256_byte_layout.InternalLayerHasherSha256NodeSliceArrayU832VecArrayU83283.hash_layer.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayU8ENCODED
        ARITY ENCODED).call (input, sep) i = ok (enc i.val) := by
    intro i hi
    rw [hdig] at hi
    have hiv := hvert i.val hi
    have hspec := hash_layer_vertex_spec (ARITY := ARITY) (ENCODED := ENCODED) input sep i hE
      (by have : i.val * ARITY.val ≤ input.val.length := by omega
          omega) (by omega) (sbs i.val) (ks i.val) (hk i.val) (hsep i hiv)
    obtain ⟨x, hx, hxv⟩ := exists_of_spec hspec
    exact hx.trans (congrArg ok (Aeneas.Std.Array.ext _ _ (by rw [hxv]; simp [enc])))
  have hpre' : ∀ i, i < digests.val.length → (enc i).val.take 64 = sep.buf.val.take 64 := by
    intro i hi
    rw [hdig] at hi
    simp only [enc, Array.from_val]
    rw [vertexInput, List.append_assoc, List.take_append_of_le_length (by simp)]
    exact hpre i (hvert i hi)
  have hall := hH _ ENCODED _ sep digests (input, sep) enc (by omega) (by omega)
    (by omega) (by omega) hcall hpre'
  apply WP.spec_bind (Pₘ := fun p => p.1 = digests ∧ ∀ x, p.2 x = x)
  · exact (Aeneas.Std.WP.spec_ok (digests, fun s1 => s1)).mpr ⟨rfl, fun _ => rfl⟩
  rintro ⟨s, back⟩ ⟨hs, hback⟩
  simp only at hs hback
  subst hs
  apply WP.spec_bind hall
  intro r hr
  refine (Aeneas.Std.WP.spec_ok (back r)).mpr ?_
  erw [hback]
  rw [hr, hdig, hnv, hlenI]
  simp only [enc, Array.from_val]

end ark_mc
