import Sha256Direct.Extraction
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The domain separator, byte for byte

Specifications of `src/core/separator.rs` as extracted: `separator_len_bytes`,
`Separator::prefix`, `for_layer`, `index`, `layer_bytes` and `for_node`, each as
"for every input meeting the bounds, the call returns `ok r` and `r` is this list", and
the production SHA-256 layout (`pid ‖ sid ‖ n ‖ level ‖ index ‖ count`, 83 bytes) as a
corollary. -/

namespace ark_mc.spec

/-- `width` bytes of `v`, least significant first. -/
def le : Nat → Nat → List Std.U8
  | 0, _ => []
  | w + 1, v => UScalar.ofNat (v % 256) (by scalar_tac) :: le w (v / 256)

theorem le_length (w v : Nat) : (le w v).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih => simp [le, ih]

end ark_mc.spec

namespace ark_mc.separator_proofs
open ark_mc.spec

/-- Little-endian bytes of a bit vector, as `le`. -/
theorem toLEBytes_map_eq_le (w : Nat) (b : BitVec w) :
    b.toLEBytes.map (@UScalar.mk UScalarTy.U8) = le ((w + 7) / 8) b.toNat := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  unfold BitVec.toLEBytes
  by_cases hw : w > 0
  · obtain ⟨k, hk⟩ : ∃ k, (w + 7) / 8 = k + 1 := ⟨(w + 7) / 8 - 1, by omega⟩
    simp only [hw, ↓reduceIte, List.map_cons, hk, le]
    congr 1
    · apply UScalar.eq_equiv_bv_eq _ _ |>.mpr
      apply BitVec.eq_of_toNat_eq
      simp [UScalar.ofNat, UScalar.ofNatCore]
    · have hb := b.isLt
      rw [ih (w - 8) (by omega)]
      have : (w - 8 + 7) / 8 = k := by omega
      rw [this]
      congr 1
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.mod_eq_of_lt
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add]
      calc b.toNat < 2 ^ w := hb
        _ ≤ 2 ^ (8 + (w - 8)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have : w = 0 := by omega
    subst this
    simp [le]


/-- A byte list whose `i`-th entry is byte `i` of `v` is `le`. -/
theorem eq_le_of_getElem (w : Nat) : ∀ (l : List Std.U8) (v : Nat) (_ : l.length = w),
    (∀ i (hi : i < w), (l[i]'(by omega)).val = v / 256 ^ i % 256) → l = le w v := by
  induction w with
  | zero => intro l v hl _; simp only [le]; exact List.eq_nil_of_length_eq_zero hl
  | succ w ih =>
    intro l v hl h
    match l, hl with
    | a :: t, hl =>
      simp only [le]
      congr 1
      · apply UScalar.eq_equiv _ _ |>.mpr
        have := h 0 (by omega)
        simp only [List.getElem_cons_zero, pow_zero, Nat.div_one] at this
        simp [this, UScalar.ofNat, UScalar.ofNatCore]
        rfl
      · apply ih t (v / 256) (by simpa using hl)
        intro i hi
        have := h (i + 1) (by omega)
        simp only [List.getElem_cons_succ] at this
        rw [this, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]

/-- `rust_primitives::slice::array_from_fn_go` with a closure that does not change its state. -/
theorem array_from_fn_go_spec' {T F : Type}
    (inst : CoreModels.core.ops.function.FnMut F Std.Usize T)
    (c : F) (P : Nat → T → Prop) (n : Nat)
    (h : ∀ k < n, inst.call_mut c ⟨BitVec.ofNat _ k⟩ ⦃ r => P k r.1 ∧ r.2 = c ⦄) :
    CoreModels.rust_primitives.slice.array_from_fn_go inst c n
      ⦃ r => r.2 = c ∧ ∃ hl : r.1.length = n, ∀ i (hi : i < n), P i (r.1[i]'(by omega)) ⦄ := by
  induction n with
  | zero =>
    simp only [CoreModels.rust_primitives.slice.array_from_fn_go, Aeneas.Std.WP.spec_ok]
    exact ⟨by simp, rfl, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    simp only [CoreModels.rust_primitives.slice.array_from_fn_go]
    apply Aeneas.Std.WP.spec_bind (ih fun k hk => h k (by omega))
    rintro ⟨l, c'⟩ ⟨hc, hl, hP⟩
    dsimp only at hc hl hP ⊢
    subst hc
    apply Aeneas.Std.WP.spec_bind (h n (by omega))
    rintro ⟨t, c''⟩ ⟨ht, hc⟩
    simp only [Aeneas.Std.WP.spec_ok]
    refine ⟨hc, by simp [hl], fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · rw [List.getElem_append_left (by omega)]; exact hP i hlt
    · subst heq; rw [List.getElem_append_right (by omega)]; simpa [hl] using ht

/-- `rust_primitives::slice::array_from_fn` with a closure that does not change its state. -/
theorem array_from_fn_spec' {T F : Type} (N : Std.Usize)
    (inst : CoreModels.core.ops.function.FnMut F Std.Usize T)
    (c : F) (P : Nat → T → Prop)
    (h : ∀ k < N.val, inst.call_mut c ⟨BitVec.ofNat _ k⟩ ⦃ r => P k r.1 ∧ r.2 = c ⦄) :
    CoreModels.rust_primitives.slice.array_from_fn N inst c
      ⦃ a => ∀ i (hi : i < N.val), P i (a.val[i]'(by have := a.property; omega)) ⦄ := by
  unfold CoreModels.rust_primitives.slice.array_from_fn
  apply Aeneas.Std.WP.spec_bind (array_from_fn_go_spec' inst c P N.val h)
  rintro ⟨l, c'⟩ ⟨_, hl, hP⟩
  dsimp only at hl hP ⊢
  rw [dite_eq_left_of_eq_true (eq_true hl), Aeneas.Std.WP.spec_ok]
  intro i hi; simpa [Array.from_val] using hP i hi

theorem usize_ofNat_cast_u32 (k : Nat) (hk : k < 256) :
    (UScalar.cast .U32 (⟨BitVec.ofNat _ k⟩ : Std.Usize)).val = k := by
  rw [UScalar.cast_val_eq]
  have : (⟨BitVec.ofNat _ k⟩ : Std.Usize).val = k := by
    show (BitVec.ofNat _ k).toNat = k
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt
    calc k < 2 ^ 8 := by omega
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num)
        (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])
  rw [this]; simp [UScalarTy.numBits]; omega

theorem u64_to_le_bytes_closure_spec (x : Std.U64) (k : Nat) (hk : k < 8) :
    CoreModels.core.num.U64.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
      x ⟨BitVec.ofNat _ k⟩ ⦃ r => r.1.val = x.val / 256 ^ k % 256 ∧ r.2 = x ⦄ := by
  unfold CoreModels.core.num.U64.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
  simp only [lift, bind_ok]
  have hj := usize_ofNat_cast_u32 k (by omega)
  generalize UScalar.cast .U32 (⟨BitVec.ofNat _ k⟩ : Std.Usize) = j at hj ⊢
  step as ⟨ i1, hi1 ⟩
  step as ⟨ i2, hi2 ⟩
  step as ⟨ i3, hi3 ⟩
  all_goals
    simp only [UScalar.cast_val_eq, hi3, Nat.shiftRight_eq_div_pow, hi2, hi1, hj,
      UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega : 8 * k < 64), pow_mul]
    norm_num

theorem u16_to_le_bytes_closure_spec (x : Std.U16) (k : Nat) (hk : k < 2) :
    CoreModels.core.num.U16.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
      x ⟨BitVec.ofNat _ k⟩ ⦃ r => r.1.val = x.val / 256 ^ k % 256 ∧ r.2 = x ⦄ := by
  unfold CoreModels.core.num.U16.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
  simp only [lift, bind_ok]
  have hj := usize_ofNat_cast_u32 k (by omega)
  generalize UScalar.cast .U32 (⟨BitVec.ofNat _ k⟩ : Std.Usize) = j at hj ⊢
  step as ⟨ i1, hi1 ⟩
  step as ⟨ i2, hi2 ⟩
  step as ⟨ i3, hi3 ⟩
  all_goals
    simp only [UScalar.cast_val_eq, hi3, Nat.shiftRight_eq_div_pow, hi2, hi1, hj,
      UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega : 8 * k < 16), pow_mul]
    norm_num

theorem u64_to_le_bytes_spec (x : Std.U64) :
    CoreModels.core.num.U64.to_le_bytes x ⦃ a => a.val = le 8 x.val ⦄ := by
  unfold CoreModels.core.num.U64.to_le_bytes
  apply Aeneas.Std.WP.spec_mono (array_from_fn_spec' 8#usize _ x (fun k (b : Std.U8) => b.val = x.val / 256 ^ k % 256)
    (fun k hk => u64_to_le_bytes_closure_spec x k (by simpa using hk)))
  intro a ha
  exact eq_le_of_getElem 8 a.val x.val (by simp) (fun i hi => ha i (by simpa using hi))

theorem u16_to_le_bytes_spec (x : Std.U16) :
    CoreModels.core.num.U16.to_le_bytes x ⦃ a => a.val = le 2 x.val ⦄ := by
  unfold CoreModels.core.num.U16.to_le_bytes
  apply Aeneas.Std.WP.spec_mono (array_from_fn_spec' 2#usize _ x (fun k (b : Std.U8) => b.val = x.val / 256 ^ k % 256)
    (fun k hk => u16_to_le_bytes_closure_spec x k (by simpa using hk)))
  intro a ha
  exact eq_le_of_getElem 2 a.val x.val (by simp) (fun i hi => ha i (by simpa using hi))

theorem mapM_clone_u8 (l : List Std.U8) :
    l.mapM CoreModels.core.U8.Insts.CoreMarkerCopy.cloneCloneInst.clone = ok l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons] at ih ⊢
    simp [CoreModels.core.U8.Insts.CoreCloneClone.clone, ih]
    exact map_pure _ _

/-- `copy_from_slice` on bytes returns the source when the lengths agree. -/
theorem copy_from_slice_u8_spec (s src : Slice Std.U8) (h : s.val.length = src.val.length) :
    CoreModels.core.slice.Slice.copy_from_slice CoreModels.core.U8.Insts.CoreMarkerCopy s src
      ⦃ r => r = src ⦄ := by
  simp only [CoreModels.core.slice.Slice.copy_from_slice,
    CoreModels.rust_primitives.slice.slice_clone_from_slice]
  have hl : s.length = src.length := by simp [Slice.length, h]
  rw [if_pos hl]
  split
  · rename_i cloned hc
    rw [mapM_clone_u8, RustM.match.ok] at hc
    cases hc
    simp [Aeneas.Std.WP.spec_ok, Slice.val_from]
  · rename_i e hc; rw [mapM_clone_u8, RustM.match.ok] at hc; cases hc
  · rename_i hc; rw [mapM_clone_u8, RustM.match.ok] at hc; cases hc


/-- `rust_primitives::slice::slice_slice_mut`: the subslice `[b, e)` and its write-back. -/
theorem slice_slice_mut_spec {T : Type} (s : Slice T) (b e : Std.Usize)
    (h1 : b.val ≤ e.val) (h2 : e.val ≤ s.val.length) :
    CoreModels.rust_primitives.slice.slice_slice_mut s b e
    ⦃ sub back => sub.val.length = e.val - b.val ∧
      ∀ ss : Slice T, (back ss).val = s.val.setSlice! b.val ss.val ⦄ := by
  unfold CoreModels.rust_primitives.slice.slice_slice_mut Slice.subslice
  split
  · simp only [bind_ok, Aeneas.Std.WP.spec_ok, WP.uncurry'_pair, Slice.from_val]
    refine ⟨?_, fun ss => by simp⟩
    rw [List.slice_length]; omega
  · rename_i h; exact absurd ⟨h1, by simpa [Slice.length] using h2⟩ h

theorem setSlice!_eq {T : Type} (l s : List T) (b e : Nat) (h1 : b ≤ e) (h2 : e ≤ l.length)
    (hs : s.length = e - b) : l.setSlice! b s = l.take b ++ s ++ l.drop e := by
  simp only [List.setSlice!]
  have : min s.length (l.length - b) = s.length := by omega
  rw [this, List.take_of_length_le (le_refl _)]
  congr 2
  omega

/-- `&mut a[b..e]` on an array: the subslice and the write-back. -/
theorem array_index_mut_range_spec {T : Type} {N : Std.Usize} (a : Array T N) (b e : Std.Usize)
    (h1 : b.val ≤ e.val) (h2 : e.val ≤ N.val) :
    CoreModels.core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (CoreModels.core.Slice.Insts.CoreOpsIndexIndexMut
        (CoreModels.core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T))
      a { start := b, «end» := e }
    ⦃ s back => s.val.length = e.val - b.val ∧
      ∀ ss : Slice T, ss.val.length = e.val - b.val →
        (back ss).val = a.val.take b.val ++ ss.val ++ a.val.drop e.val ⦄ := by
  have ha := a.property
  unfold CoreModels.core.Array.Insts.CoreOpsIndexIndexMut.index_mut
  apply Aeneas.Std.WP.spec_bind (Pₘ := fun p => p.1.val = a.val ∧
    ∀ s' : Slice T, s'.val.length = N.val → (p.2 s').val = s'.val)
  · simp only [CoreModels.core.array.Array.as_mut_slice,
      CoreModels.rust_primitives.slice.array_as_mut_slice, Aeneas.Std.WP.spec_ok,
      Array.to_slice_mut, Array.to_slice, Slice.from_val]
    exact ⟨trivial, fun s' hs' => Array.from_slice_val _ _ hs'⟩
  rintro ⟨s, back⟩ ⟨hs, hback⟩
  dsimp only at hs hback
  apply Aeneas.Std.WP.spec_bind (slice_slice_mut_spec s b e h1 (by rw [hs]; omega))
  rintro ⟨t, tback⟩ ⟨ht, htback⟩
  refine (Aeneas.Std.WP.spec_ok _).mpr ?_
  simp only [WP.uncurry'_pair]
  refine ⟨ht, fun ss hss => ?_⟩
  rw [hback _ (by rw [htback]; simp [hs]), htback, hs]
  exact setSlice!_eq _ _ _ _ h1 (by omega) hss

/-- `&mut a[..e]` on an array: the subslice and the write-back. -/
theorem array_index_mut_range_to_spec {T : Type} {N : Std.Usize} (a : Array T N) (e : Std.Usize)
    (h2 : e.val ≤ N.val) :
    CoreModels.core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (CoreModels.core.Slice.Insts.CoreOpsIndexIndexMut
        (CoreModels.core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T))
      a { «end» := e }
    ⦃ s back => s.val.length = e.val ∧
      ∀ ss : Slice T, ss.val.length = e.val →
        (back ss).val = ss.val ++ a.val.drop e.val ⦄ := by
  have ha := a.property
  unfold CoreModels.core.Array.Insts.CoreOpsIndexIndexMut.index_mut
  apply Aeneas.Std.WP.spec_bind (Pₘ := fun p => p.1.val = a.val ∧
    ∀ s' : Slice T, s'.val.length = N.val → (p.2 s').val = s'.val)
  · simp only [CoreModels.core.array.Array.as_mut_slice,
      CoreModels.rust_primitives.slice.array_as_mut_slice, Aeneas.Std.WP.spec_ok,
      Array.to_slice_mut, Array.to_slice, Slice.from_val]
    exact ⟨trivial, fun s' hs' => Array.from_slice_val _ _ hs'⟩
  rintro ⟨s, back⟩ ⟨hs, hback⟩
  dsimp only at hs hback
  apply Aeneas.Std.WP.spec_bind (slice_slice_mut_spec s 0#usize e (by simp) (by rw [hs]; omega))
  rintro ⟨t, tback⟩ ⟨ht, htback⟩
  refine (Aeneas.Std.WP.spec_ok _).mpr ?_
  simp only [WP.uncurry'_pair]
  refine ⟨by simpa using ht, fun ss hss => ?_⟩
  rw [hback _ (by rw [htback]; simp [hs]), htback, hs]
  have := setSlice!_eq a.val ss.val 0 e.val (by omega) (by omega) (by simpa using hss)
  simpa using this

/-- Two adjacent writes, `A` at `[p, p+k)` then `B` at `[p+k, p+k+m)`. -/
theorem splice_two {T : Type} (l A B : List T) (p k m : Nat) (hA : A.length = k)
    (hl : p + k + m ≤ l.length) :
    (l.take p ++ (A ++ l.drop (p + k))).take (p + k) ++
      (B ++ (l.take p ++ (A ++ l.drop (p + k))).drop (p + k + m)) =
    l.take p ++ (A ++ (B ++ l.drop (p + k + m))) := by
  have h1 : (l.take p).length = p := by simp; omega
  rw [List.take_append, List.drop_append, h1]
  simp only [List.take_append, List.drop_append, hA, List.take_take, List.drop_drop]
  simp [List.take_of_length_le, hA, show p + k - p = k by omega,
    show p + k + m - p = k + m by omega]
  omega

theorem usize_cast_u64_val (x : Std.Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have hx := x.hBounds
  have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ UScalarTy.U64.numBits := by
    apply Nat.pow_le_pow_right (by norm_num)
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  exact lt_of_lt_of_le hx this

/-- `u8::try_from(usize)` succeeds below 256 and keeps the value. -/
theorem u8_try_from_usize_ok (c : Std.Usize) (h : c.val < 256) :
    ∃ b : Std.U8, b.val = c.val ∧
      CoreModels.core.U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from c =
        ok (.Ok b) := by
  have hmax : (UScalar.cast .Usize Std.core.num.U8.MAX).val = 255 := by
    simp [UScalar.cast_val_eq, Std.core.num.U8.MAX]
    rcases System.Platform.numBits_eq with h | h <;> simp [h, U8.rMax]
  have hmin : (UScalar.cast .Usize Std.core.num.U8.MIN).val = 0 := by
    simp [UScalar.cast_val_eq, Std.core.num.U8.MIN]
  refine ⟨UScalar.cast .U8 c, by simp [UScalar.cast_val_eq]; omega, ?_⟩
  unfold CoreModels.core.U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  simp only [lift, bind_tc_ok, bind_ok]
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]

/-- `&a[..e]` on an array. -/
theorem array_index_range_to_spec {T : Type} {N : Std.Usize} (a : Array T N) (e : Std.Usize)
    (h : e.val ≤ N.val) :
    CoreModels.core.Array.Insts.CoreOpsIndexIndex.index
      (CoreModels.core.Slice.Insts.CoreOpsIndexIndex
        (CoreModels.core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T))
      a { «end» := e }
    ⦃ s => s.val = a.val.take e.val ⦄ := by
  have ha := a.property
  unfold CoreModels.core.Array.Insts.CoreOpsIndexIndex.index
  simp only [CoreModels.core.Slice.Insts.CoreOpsIndexIndex.index,
    CoreModels.core.array.Array.as_slice, CoreModels.rust_primitives.slice.array_as_slice,
    bind_tc_ok, bind_ok, CoreModels.core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    CoreModels.rust_primitives.slice.slice_length, CoreModels.rust_primitives.slice.slice_slice]
  rw [if_pos (by simp [Array.to_slice, Slice.len]; scalar_tac)]
  unfold Slice.subslice
  rw [if_pos (by simp [Array.to_slice, Slice.length]; omega)]
  simp [Array.to_slice, List.slice]

end ark_mc.separator_proofs

namespace ark_mc.spec

/-- When `Separator::index` succeeds: the position, offset by `first`, must not overflow,
and must lie inside `indices` when the separator names queried indices. -/
def indexPre {S : Std.Usize} (sep : core_1.separator.Separator S) (position : Nat) : Prop :=
  match sep.indices with
  | none => sep.first.val + position ≤ Std.Usize.max
  | some ix => sep.first.val + position < ix.val.length

/-- The global vertex index of the node at `position`. -/
def indexVal {S : Std.Usize} (sep : core_1.separator.Separator S) (position : Nat) : Nat :=
  match sep.indices with
  | none => sep.first.val + position
  | some ix => (ix.val.getD (sep.first.val + position) 0#usize).val

end ark_mc.spec

namespace ark_mc
open spec separator_proofs

/-- `separator_len_bytes λ = 4λ + 19`, when that does not overflow a `usize`. -/
theorem separator_len_bytes_spec (lam : Std.Usize) (h : 4 * lam.val + 19 ≤ Std.Usize.max) :
    core_1.separator.separator_len_bytes lam ⦃ r => r.val = 4 * lam.val + 19 ⦄ := by
  unfold core_1.separator.separator_len_bytes
  step as ⟨ i, hi ⟩
  step as ⟨ r, hr ⟩
  simp only [hr, hi]

/-- `Separator::index`. -/
theorem index_spec {S : Std.Usize} (sep : core_1.separator.Separator S) (position : Std.Usize)
    (h : indexPre sep position.val) :
    core_1.separator.Separator.index sep position ⦃ r => r.val = indexVal sep position.val ⦄ := by
  unfold core_1.separator.Separator.index
  unfold indexPre at h
  unfold indexVal
  split
  · rename_i hn
    rw [hn] at h ⊢
    step as ⟨ r, hr ⟩
    simp only [hr]
  · rename_i ix hs
    rw [hs] at h ⊢
    have := ix.property
    step as ⟨ i, hi ⟩
    step as ⟨ v, hlt, hv ⟩
    have hlt' : i.val < ix.val.length := by simpa [Slice.length] using hlt
    rw [hv, ← hi, List.getD_eq_getElem _ _ hlt']

/-- `Separator::layer_bytes`: the first `SEP_LEN_BYTES - 9` bytes. Needs `SEP_LEN_BYTES ≥ 9`. -/
theorem layer_bytes_spec {S : Std.Usize} (sep : core_1.separator.Separator S) (hS : 9 ≤ S.val) :
    core_1.separator.Separator.layer_bytes sep ⦃ r => r.val = sep.buf.val.take (S.val - 9) ⦄ := by
  unfold core_1.separator.Separator.layer_bytes
  step as ⟨ i, hi ⟩
  step with array_index_range_to_spec as ⟨ r, hr ⟩
  rw [hr, hi]

/-- `Separator::for_layer`: the message length (8 bytes) and the layer (2 bytes), little
endian, written at `p = SEP_LEN_BYTES - 19` of the prefix. Needs `SEP_LEN_BYTES ≥ 19`
(otherwise `SEP_LEN_BYTES - 19` underflows and the call panics). -/
theorem for_layer_spec {S : Std.Usize} (pre : Array Std.U8 S) (n : Std.Usize) (layer : Std.U16)
    (hS : 19 ≤ S.val) :
    core_1.separator.Separator.for_layer pre n layer ⦃ r =>
      r.buf.val = pre.val.take (S.val - 19) ++ le 8 n.val ++ le 2 layer.val ++
        pre.val.drop (S.val - 19 + 10) ∧
      r.indices = none ∧ r.first.val = 0 ⦄ := by
  have hpre := pre.property
  unfold core_1.separator.Separator.for_layer
  step as ⟨ p, hp ⟩
  step as ⟨ i, hi ⟩
  step with array_index_mut_range_spec as ⟨ s, back, hs, hback ⟩
  step as ⟨ i1, hi1 ⟩
  step with u64_to_le_bytes_spec as ⟨ a, ha ⟩
  step as ⟨ s1, hs1 ⟩
  step with copy_from_slice_u8_spec as ⟨ s2, hs2 ⟩
  step as ⟨ i2, hi2 ⟩
  step with array_index_mut_range_spec as ⟨ s3, back1, hs3, hback1 ⟩
  step with u16_to_le_bytes_spec as ⟨ a1, ha1 ⟩
  step as ⟨ s4, hs4 ⟩
  step with copy_from_slice_u8_spec as ⟨ s5, hs5 ⟩
  subst hs5 hs4 hs2 hs1 hi1
  refine ⟨?_, rfl⟩
  have hb : (back a.to_slice).val = pre.val.take p.val ++ le 8 n.val ++ pre.val.drop i.val := by
    rw [hback _ (by simp [Array.to_slice, ha, le_length]; omega), usize_cast_u64_val] at *
    simp [Array.to_slice, ha]
  rw [hback1 _ (by simp [Array.to_slice, ha1, le_length]; omega), hb]
  simp only [Array.to_slice, ha1, hi, hi2, hp, List.append_assoc]
  exact splice_two _ _ _ _ 8 2 (le_length _ _) (by omega)

/-- `Separator::prefix`: `None` iff `SEP_LEN_BYTES ≠ 2 * TWO_LAMBDA_BYTES + 19`, otherwise
`pid ‖ sid ‖ 0^19`. Needs `2 * TWO_LAMBDA_BYTES + 19` to fit in a `usize` (otherwise the
length computation overflows and the call panics). -/
theorem prefix_spec (S : Std.Usize) {T : Std.Usize} (pid sid : Array Std.U8 T)
    (hT : 2 * T.val + 19 ≤ Std.Usize.max) :
    core_1.separator.Separator.prefix S pid sid ⦃ r =>
      match r with
      | none => S.val ≠ 2 * T.val + 19
      | some b => S.val = 2 * T.val + 19 ∧
          b.val = pid.val ++ sid.val ++ List.replicate 19 0#u8 ⦄ := by
  have hpid := pid.property
  have hsid := sid.property
  unfold core_1.separator.Separator.prefix
  step as ⟨ i, hi ⟩
  step as ⟨ i1, hi1 ⟩
  split
  · rename_i hne
    simp only [Aeneas.Std.WP.spec_ok]
    intro h
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne (by scalar_tac)
  · rename_i heq
    have hS : S.val = 2 * T.val + 19 := by simp at heq; simp [heq, hi1, hi]
    step with array_index_mut_range_to_spec as ⟨ s, back, hs, hback ⟩
    step as ⟨ s1, hs1 ⟩
    step with copy_from_slice_u8_spec as ⟨ s2, hs2 ⟩
    step with array_index_mut_range_spec as ⟨ s3, back1, hs3, hback1 ⟩
    step as ⟨ s4, hs4 ⟩
    have hl : s3.val.length = s4.val.length := by
      simp [hs4, Array.to_slice, hsid, hs3, hi]; omega
    step with copy_from_slice_u8_spec as ⟨ s5, hs5 ⟩
    subst hs5 hs4 hs2 hs1
    refine ⟨hS, ?_⟩
    have hb : (back pid.to_slice).val = pid.val ++ List.replicate (T.val + 19) 0#u8 := by
      rw [hback _ (by simp [Array.to_slice, hpid])]
      simp [Array.to_slice, Array.repeat_val, hS, List.drop_replicate]
      omega
    rw [hback1 _ (by simp [Array.to_slice, hsid, hi]; omega), hb]
    simp [Array.to_slice, hi, hpid, List.drop_append, List.drop_replicate]
    rw [List.drop_eq_nil_of_le (by omega), show T.val + 19 - (2 * T.val - T.val) = 19 by omega]
    rfl

/-- `Separator::for_node`: the vertex index (8 bytes, little endian) and the child count
(1 byte) written at `p = SEP_LEN_BYTES - 9`, the last nine bytes. Needs `SEP_LEN_BYTES ≥ 9`,
`Separator::index` to succeed, and `count < 256` (otherwise `unwrap` panics). -/
theorem for_node_spec {S : Std.Usize} (sep : core_1.separator.Separator S)
    (position count : Std.Usize) (hS : 9 ≤ S.val) (hidx : indexPre sep position.val)
    (hc : count.val < 256) :
    core_1.separator.Separator.for_node sep position count ⦃ r =>
      r.val = sep.buf.val.take (S.val - 9) ++ le 8 (indexVal sep position.val) ++
        le 1 count.val ⦄ := by
  have hbuf := sep.buf.property
  unfold core_1.separator.Separator.for_node
  step with index_spec as ⟨ index, hindex ⟩
  step as ⟨ p, hp ⟩
  step as ⟨ i, hi ⟩
  step with array_index_mut_range_spec as ⟨ s, back, hs, hback ⟩
  step as ⟨ i1, hi1 ⟩
  step with u64_to_le_bytes_spec as ⟨ a, ha ⟩
  step as ⟨ s1, hs1 ⟩
  step with copy_from_slice_u8_spec as ⟨ s2, hs2 ⟩
  obtain ⟨b, hb, htry⟩ := u8_try_from_usize_ok count hc
  rw [htry]
  simp only [bind_tc_ok, CoreModels.core.result.Result.ok, CoreModels.core.option.Option.unwrap]
  have hb2 : (back s2).val =
      sep.buf.val.take p.val ++ le 8 (indexVal sep position.val) ++ sep.buf.val.drop i.val := by
    rw [hback _ (by simp [hs2, hs1, Array.to_slice, ha, le_length]; omega)]
    simp [hs2, hs1, Array.to_slice, ha, hi1, hindex]
  obtain ⟨x, hx⟩ : ∃ x, sep.buf.val.drop i.val = [x] :=
    List.length_eq_one_iff.mp (by simp [hbuf]; omega)
  step as ⟨ r, hr ⟩
  rw [hr, Array.set_val_eq, hb2, hx, hp]
  have hlen : (sep.buf.val.take (S.val - 9) ++ le 8 (indexVal sep position.val)).length = i.val := by
    simp [le_length, hbuf, hi, hp]
  rw [← hlen, List.set_append_right _ _ (le_refl _), Nat.sub_self]
  simp only [List.set_cons_zero, le, List.append_assoc]
  congr
  simp [UScalar.eq_equiv, hb, Nat.mod_eq_of_lt hc]

/-- The production SHA-256 separator (`TWO_LAMBDA_BYTES = 32`, `SEP_LEN_BYTES = 83`):
`prefix`, then `for_layer n level`, then `for_node position count` is the 83 bytes
`pid ‖ sid ‖ n(8) ‖ level(2) ‖ position(8) ‖ count(1)`, matching the Rust test
`separator_layout`. -/
theorem separator_production_layout (pid sid : Array Std.U8 32#usize)
    (n position count : Std.Usize) (level : Std.U16) (hc : count.val < 256) :
    core_1.separator.Separator.prefix 83#usize pid sid ⦃ o => ∃ b, o = some b ∧
      core_1.separator.Separator.for_layer b n level ⦃ sep =>
        core_1.separator.Separator.for_node sep position count ⦃ r =>
          r.val = pid.val ++ sid.val ++ le 8 n.val ++ le 2 level.val ++
            le 8 position.val ++ le 1 count.val ⦄ ⦄ ⦄ := by
  have hpid := pid.property
  have hsid := sid.property
  apply Aeneas.Std.WP.spec_mono (prefix_spec 83#usize pid sid (by scalar_tac))
  rintro (_ | b) hb
  · exact absurd (by simp) hb
  refine ⟨b, rfl, ?_⟩
  obtain ⟨-, hbv⟩ := hb
  apply Aeneas.Std.WP.spec_mono (for_layer_spec b n level (by simp))
  rintro sep ⟨hbuf, hind, hfirst⟩
  have hpre : indexPre sep position.val := by
    simp only [indexPre, hind, hfirst, Nat.zero_add]; scalar_tac
  apply Aeneas.Std.WP.spec_mono (for_node_spec sep position count (by simp) hpre hc)
  intro r hr
  have hval : indexVal sep position.val = position.val := by simp [indexVal, hind, hfirst]
  rw [hr, hval, hbuf, hbv]
  simp only [List.append_assoc]
  have hp : pid.val.length = 32 := by simp [hpid]
  have hs : sid.val.length = 32 := by simp [hsid]
  simp [List.take_append, List.drop_append, hp, hs, le_length]
  rw [List.take_of_length_le (by simp [hp]), List.take_of_length_le (by omega),
    List.take_of_length_le (by simp [hs]),
    List.take_of_length_le (show (le 8 n.val).length ≤ 10 by simp [le_length])]

end ark_mc
