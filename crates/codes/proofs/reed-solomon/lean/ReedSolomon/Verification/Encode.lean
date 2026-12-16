import ReedSolomon.Extraction
import ReedSolomon.Verification.SubspaceRows
import Subspace.Verification.Affine
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # `ReedSolomon<Subspace>` encodes

The extracted `ReedSolomon::encode` and `encode_rows_in_place`, with the
binary-subspace domain of ark-transforms, compute
`LinearCodes.NovelBasis.encode`. They pad (or zero) the message and call
`forward_rows`, so the theorems here reduce to the ones about `forward_rows`
in the subspace project (`forward_rows_encode_message` for one row,
`forward_rows_encode_message_rows` for several). -/

namespace ark_codes.refine
open ark_transforms.refine ArkTransforms.SubspaceModel LinearCodes.NovelBasis Polynomial

variable {E : Type} [Field E]

/-- The `Domain` impl of `Subspace`, for a `FieldElement` impl. -/
abbrev Dom (finst : ark_transforms.FieldElement E) :
    ark_transforms.Domain (ark_transforms.subspace.Subspace E) E :=
  ark_transforms.subspace.Subspace.Insts.Ark_transformsDomain finst

omit [Field E] in
theorem seq_to_slice_mut_spec' (v : rust_primitives.sequence.Seq E) :
    rust_primitives.sequence.seq_to_slice_mut v ⦃ r =>
      r.1.val = v.val ∧ ∀ s' : Slice E, (r.2 s').val = s'.val ⦄ := by
  unfold rust_primitives.sequence.seq_to_slice_mut
  exact (WP.spec_ok _).mpr ⟨rfl, fun _ => rfl⟩

omit [Field E] in
theorem deref_mut_spec (v : alloc.vec.Vec E) :
    alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut v ⦃ r =>
      r.1.val = v.val ∧ ∀ s' : Slice E, (r.2 s').val = s'.val ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut alloc.vec.Vec.as_mut_slice
  step with seq_to_slice_mut_spec' as ⟨ s, back, hs, hb ⟩
  exact ⟨hs, fun s' => hb s'⟩

/-- `log_size()` of a well formed `Subspace` of dimension `m` is `m`. -/
theorem log_size_spec (finst : ark_transforms.FieldElement E)
    (self : ark_transforms.subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ)
    (wf : WF self β offset m) :
    ark_transforms.subspace.Subspace.Insts.Ark_transformsDomain.log_size finst self ⦃ r =>
      r.val = m ⦄ := by
  obtain ⟨hbits, hlb, -, -, -, -, -, -⟩ := wf
  unfold ark_transforms.subspace.Subspace.Insts.Ark_transformsDomain.log_size
  step with vec_len_spec as ⟨ n, hn ⟩
  have hnb : System.Platform.numBits ≤ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  have hn32 : n.val < 2 ^ 32 := by rw [hn, hlb]; omega
  have hc : (UScalar.cast UScalarTy.U32 n).val = n.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ n (by simpa using hn32)
  rw [hc, hn, hlb]

/-- `1 << m` for the `m` of a well formed `Subspace` is `2 ^ m`. -/
theorem one_shl_spec (m : ℕ) (hbits : m < System.Platform.numBits) (x : Std.U32)
    (hx : x.val = m) :
    (1#usize <<< x : RustM Std.Usize) ⦃ r => r.val = 2 ^ m ⦄ := by
  have hpsize : 2 ^ m < Std.Usize.size := by
    have hpm : 2 ^ m < 2 ^ System.Platform.numBits := Nat.pow_lt_pow_right Nat.one_lt_two hbits
    have hsz := usize_size
    omega
  step as ⟨ r, hr ⟩
  rw [hr, hx, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt hpsize

/-- `padded(slice, len, fill)`: `len` entries, those of `slice` first, then
`fill`. -/
theorem padded_spec (cp : core.marker.Copy E) (slice : Slice E) (len : Std.Usize) (fill : E) :
    ark_codes.reed_solomon.padded cp slice len fill ⦃ r =>
      r.val.length = len.val ∧ ∀ j < len.val,
        r.val.getD j 0 = if j < slice.val.length then slice.val.getD j 0 else fill ⦄ := by
  unfold ark_codes.reed_solomon.padded
  step with vec_new_spec as ⟨ out, hout ⟩
  unfold ark_codes.reed_solomon.padded_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec E × Std.Usize => len.val - p.2.val)
    (fun p => p.2.val ≤ len.val ∧ p.1.val.length = p.2.val ∧ ∀ j < p.2.val,
      p.1.val.getD j 0 = if j < slice.val.length then slice.val.getD j 0 else fill)
  · rintro ⟨o, i⟩ ⟨hi, hol, ho⟩
    simp only at hi hol ho
    unfold ark_codes.reed_solomon.padded_loop.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    by_cases hlt : i < len
    · rw [if_pos hlt]
      have hcap : o.val.length < Std.Usize.max := by rw [hol]; scalar_tac
      by_cases hs : i < slice.len
      · rw [if_pos hs]
        step as ⟨ t, ht, ht2 ⟩
        step with vec_push_spec as ⟨ o1, ho1 ⟩
        step as ⟨ i2, hi2 ⟩
        have hsv : i.val < slice.val.length := by scalar_tac
        refine ⟨by scalar_tac, by rw [ho1]; simp [hol, hi2], fun j hj => ?_, by scalar_tac⟩
        rw [ho1]
        rcases (show j < i.val ∨ j = i.val by scalar_tac) with h | h
        · rw [getD_append_left' _ _ _ (by rw [hol]; exact h)]; exact ho j h
        · subst h
          rw [getD_append_right' _ _ _ (by rw [hol]), hol, Nat.sub_self, if_pos hsv, ht2]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsv]
      · rw [if_neg hs]
        step with vec_push_spec as ⟨ o1, ho1 ⟩
        step as ⟨ i2, hi2 ⟩
        have hsv : ¬ i.val < slice.val.length := by scalar_tac
        refine ⟨by scalar_tac, by rw [ho1]; simp [hol, hi2], fun j hj => ?_, by scalar_tac⟩
        rw [ho1]
        rcases (show j < i.val ∨ j = i.val by scalar_tac) with h | h
        · rw [getD_append_left' _ _ _ (by rw [hol]; exact h)]; exact ho j h
        · subst h
          rw [getD_append_right' _ _ _ (by rw [hol]), hol, Nat.sub_self, if_neg hsv]
          simp
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : i.val = len.val := by scalar_tac
      exact ⟨by rw [hol, this], fun j hj => ho j (by omega)⟩
  · exact ⟨by scalar_tac, by simp [hout], fun j hj => by simp at hj⟩

/-- `fill_from(buf, from, value)` sets the entries from `from` on to `value`. -/
theorem fill_from_spec (cp : core.marker.Copy E) (buf : Slice E) (fr : Std.Usize) (value : E) :
    ark_codes.reed_solomon.fill_from cp buf fr value ⦃ r =>
      r.val.length = buf.val.length ∧ ∀ j < buf.val.length,
        fn r j = if j < fr.val then fn buf j else value ⦄ := by
  unfold ark_codes.reed_solomon.fill_from ark_codes.reed_solomon.fill_from_loop
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => buf.val.length - p.2.val)
    (fun p => fr.val ≤ p.2.val ∧ p.1.val.length = buf.val.length ∧ ∀ j < buf.val.length,
      fn p.1 j = if j < fr.val ∨ p.2.val ≤ j then fn buf j else value)
  · rintro ⟨d, i⟩ ⟨hi, hdl, hd⟩
    simp only at hi hdl hd
    unfold ark_codes.reed_solomon.fill_from_loop.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    by_cases hlt : i < d.len
    · rw [if_pos hlt]
      step as ⟨ d1, hd1, hd2 ⟩
      step as ⟨ i2, hi2 ⟩
      have hiv : i.val < d.val.length := by scalar_tac
      refine ⟨by scalar_tac, by rw [hd2]; simp [hdl], fun j hj => ?_, by scalar_tac⟩
      rw [hd2, fn_set _ _ _ _ hiv]
      by_cases hj' : j = i.val
      · subst hj'
        rw [if_pos rfl, if_neg (by omega)]
      · rw [if_neg hj', hd j hj]
        by_cases h1 : j < fr.val
        · simp [h1]
        · have : (i.val ≤ j ↔ i2.val ≤ j) := by constructor <;> intro <;> scalar_tac
          simp only [h1, false_or, this]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      refine ⟨hdl, fun j hj => ?_⟩
      rw [hd j hj]
      have : ¬ i.val ≤ j := by scalar_tac
      simp only [this, or_false]
  · refine ⟨le_refl _, rfl, fun j hj => ?_⟩
    by_cases h : j < fr.val <;> simp [h] <;> omega

/-- **`ReedSolomon::encode` over a binary subspace is the novel-basis
encoding.** For a code whose domain is a well formed `Subspace` of dimension
`m` over a linearly independent basis, and whose dimension `k` is at most
`2 ^ m`, `encode(message)` on a message of `k` symbols returns `Ok(w)` with
`w` of length `2 ^ m`, and `w[i]` is `encode β m k (2 ^ m) pt message i`. -/
theorem encode_spec [CharP E 2] (finst : ark_transforms.FieldElement E) (hf : LawfulField finst)
    (self : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self.domain β offset m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0)
    (hk : self.dimension.val ≤ 2 ^ m)
    (message : Slice E) (hmsg : message.val.length = self.dimension.val) :
    ark_codes.reed_solomon.ReedSolomon.encode (Dom finst) self message ⦃ r =>
      ∃ w, r = core.result.Result.Ok w ∧ w.val.length = 2 ^ m ∧
        ∀ i : Fin (2 ^ m), w.val.getD i 0 =
          encode β m self.dimension.val (2 ^ m) (fun x => pt β offset m x)
            (fun j => fn message j) i ⦄ := by
  unfold ark_codes.reed_solomon.ReedSolomon.encode
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  have hc : ¬ ((message.len != self.dimension) = true) := by
    have : message.len.val = self.dimension.val := by rw [Slice.len_val]; exact hmsg
    simp only [bne_iff_ne, ne_eq, not_not]
    scalar_tac
  rw [if_neg hc]
  have hbits : m < System.Platform.numBits := by
    obtain ⟨h, -, -, -, -, -, -, -⟩ := wf; exact h
  step with log_size_spec finst self.domain β offset m wf as ⟨ x, hx ⟩
  step with one_shl_spec m hbits x hx as ⟨ sz, hsz ⟩
  simp only [hf.zero, bind_ok]
  step with padded_spec as ⟨ word, hwl, hw ⟩
  step with deref_mut_spec as ⟨ s, back, hs, hb ⟩
  have hlen : s.val.length = 2 ^ m := by rw [hs, hwl, hsz]
  have hdata : ∀ h : Fin (2 ^ m), fn s h =
      LinearCodes.NovelBasis.FFT.zeroExtend
        (fun j : Fin self.dimension.val => fn message j) h := by
    intro h
    unfold fn
    rw [hs, hw h.val (by rw [hsz]; exact h.isLt)]
    unfold LinearCodes.NovelBasis.FFT.zeroExtend
    by_cases hh : h.val < self.dimension.val
    · rw [if_pos (by rw [hmsg]; exact hh), dif_pos hh]
    · rw [if_neg (by rw [hmsg]; exact hh), dif_neg hh]
  step with forward_rows_encode_message finst hf.ring self.domain β offset m wf hind s hlen
    self.dimension.val hk _ hdata as ⟨ r, s1, h1, h2, h3 ⟩
  subst h1
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_tc_ok, bind_ok]
  refine (WP.spec_ok _).mpr (Exists.intro (back s1) (And.intro rfl (And.intro
    (by rw [hb, h2]) (fun i => ?_))))
  rw [hb]
  exact h3 i

/-- `encode` refuses a message whose length is not the dimension, for any
domain. -/
theorem encode_length_error {D : Type} (dinst : ark_transforms.Domain D E)
    (self : ark_codes.reed_solomon.ReedSolomon D) (message : Slice E)
    (hmsg : message.val.length ≠ self.dimension.val) :
    ark_codes.reed_solomon.ReedSolomon.encode dinst self message ⦃ r =>
      r = core.result.Result.Err ark_codes.Error.Length ⦄ := by
  unfold ark_codes.reed_solomon.ReedSolomon.encode
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  have hc : (message.len != self.dimension) = true := by
    have : message.len.val ≠ self.dimension.val := by rw [Slice.len_val]; exact hmsg
    simp only [bne_iff_ne, ne_eq]
    intro h; apply this; rw [h]
  rw [if_pos hc]
  exact (WP.spec_ok _).mpr rfl

/-- `ReedSolomon::new(domain, k)` over a well formed `Subspace` of dimension
`m` returns the code exactly when `0 < k ≤ 2 ^ m`, and `Err(Dimension)`
otherwise. -/
theorem new_spec (finst : ark_transforms.FieldElement E)
    (domain : ark_transforms.subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ)
    (wf : WF domain β offset m) (k : Std.Usize) :
    ark_codes.reed_solomon.ReedSolomon.new (Dom finst) domain k ⦃ r =>
      r = if 0 < k.val ∧ k.val ≤ 2 ^ m
        then core.result.Result.Ok { domain := domain, dimension := k }
        else core.result.Result.Err ark_codes.Error.Dimension ⦄ := by
  unfold ark_codes.reed_solomon.ReedSolomon.new
  by_cases h0 : k = 0#usize
  · rw [if_pos h0]
    have : ¬ (0 < k.val ∧ k.val ≤ 2 ^ m) := by
      have : k.val = 0 := by rw [h0]; rfl
      omega
    rw [if_neg this]
    exact (WP.spec_ok _).mpr rfl
  · rw [if_neg h0]
    have hk0 : 0 < k.val := by
      have : k.val ≠ 0 := by intro e; apply h0; scalar_tac
      omega
    have hbits : m < System.Platform.numBits := by
      obtain ⟨h, -, -, -, -, -, -, -⟩ := wf; exact h
    step with log_size_spec finst domain β offset m wf as ⟨ x, hx ⟩
    step with one_shl_spec m hbits x hx as ⟨ sz, hsz ⟩
    by_cases hgt : k > sz
    · rw [if_pos hgt]
      have : ¬ (0 < k.val ∧ k.val ≤ 2 ^ m) := by
        have : sz.val < k.val := by scalar_tac
        omega
      rw [if_neg this]
      exact (WP.spec_ok _).mpr rfl
    · rw [if_neg hgt]
      have : 0 < k.val ∧ k.val ≤ 2 ^ m := by
        have : k.val ≤ sz.val := by scalar_tac
        omega
      rw [if_pos this]
      exact (WP.spec_ok _).mpr rfl

/-- `encode_spec` for a code that `new` returned: the bound `k ≤ 2 ^ m` is
discharged by `new_spec`. -/
theorem encode_spec_of_new [CharP E 2] (finst : ark_transforms.FieldElement E)
    (hf : LawfulField finst) (domain : ark_transforms.subspace.Subspace E)
    (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF domain β offset m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0) (k : Std.Usize)
    (code : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (hnew : ark_codes.reed_solomon.ReedSolomon.new (Dom finst) domain k =
      ok (core.result.Result.Ok code))
    (message : Slice E) (hmsg : message.val.length = k.val) :
    ark_codes.reed_solomon.ReedSolomon.encode (Dom finst) code message ⦃ r =>
      ∃ w, r = core.result.Result.Ok w ∧ w.val.length = 2 ^ m ∧
        ∀ i : Fin (2 ^ m), w.val.getD i 0 =
          encode β m k.val (2 ^ m) (fun x => pt β offset m x) (fun j => fn message j) i ⦄ := by
  have h := new_spec finst domain β offset m wf k
  rw [hnew] at h
  have h' := (WP.spec_ok _).mp h
  by_cases hb : 0 < k.val ∧ k.val ≤ 2 ^ m
  · rw [if_pos hb] at h'
    cases h'
    exact encode_spec finst hf _ β offset m wf hind hb.2 message hmsg
  · rw [if_neg hb] at h'
    cases h'

theorem checked_mul_eq (a b c : Std.Usize) (h : a.val * b.val = c.val) :
    core.num.Usize.checked_mul a b = ok (core.option.Option.Some c) := by
  simp [core.num.Usize.checked_mul, core.num.Usize.overflowing_mul,
    rust_primitives.arithmetic.overflowing_mul_usize, port.uoverflowing_mul_eq a b c h]

theorem ne_some_self (c : Std.Usize) :
    core.cmp.PartialEq.ne.default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.Usize.Insts.CoreCmpPartialEqUsize)
      (core.option.Option.Some c) (core.option.Option.Some c) = ok false := by
  simp [core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.Usize.Insts.CoreCmpPartialEqUsize]

/-- **`encode_rows_in_place` over a binary subspace is the novel-basis
encoding of every row.** The buffer holds `rows` rows entry-major (entry `j`
of row `r` at `j * rows + r`) and has `2 ^ m * rows` entries; on entry the
first `k * rows` are the messages, the rest anything. It returns `Ok(())`,
and entry `i` of row `r` of the result is `encode β m k (2 ^ m) pt c_r i`,
where `c_r j` is entry `j` of row `r` on entry. -/
theorem encode_rows_in_place_spec [CharP E 2] (finst : ark_transforms.FieldElement E)
    (hf : LawfulField finst)
    (self : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self.domain β offset m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0)
    (hk : self.dimension.val ≤ 2 ^ m)
    (rows : Std.Usize) (hrows : 0 < rows.val)
    (buf : Slice E) (hlen : buf.val.length = 2 ^ m * rows.val) :
    ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesEncoder.encode_rows_in_place
        (Dom finst) self rows buf ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = 2 ^ m * rows.val ∧
      ∀ row < rows.val, ∀ i : Fin (2 ^ m), fn r.2 (i.val * rows.val + row) =
        encode β m self.dimension.val (2 ^ m) (fun x => pt β offset m x)
          (fun j => fn buf (j.val * rows.val + row)) i ⦄ := by
  have hbits : m < System.Platform.numBits := by
    obtain ⟨h, -, -, -, -, -, -, -⟩ := wf; exact h
  unfold ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesEncoder.encode_rows_in_place
  have h0 : ¬ rows = 0#usize := by intro e; rw [e] at hrows; simp at hrows
  rw [if_neg h0]
  simp only [Dom, ark_transforms.subspace.Subspace.Insts.Ark_transformsDomain,
    ark_transforms.Domain.size.default]
  step with log_size_spec finst self.domain β offset m wf as ⟨ x, hx ⟩
  step with one_shl_spec m hbits x hx as ⟨ sz, hsz ⟩
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  have hbl : buf.len.val = buf.val.length := Slice.len_val buf
  rw [checked_mul_eq sz rows buf.len (by rw [hsz, hbl, hlen])]
  simp only [bind_ok]
  rw [ne_some_self]
  simp only [bind_ok, Bool.false_eq_true, if_false]
  have hdr : self.dimension.val * rows.val ≤ 2 ^ m * rows.val := Nat.mul_le_mul_right _ hk
  step as ⟨ dr, hdr' ⟩
  simp only [hf.zero, bind_ok]
  step with fill_from_spec as ⟨ b1, hb1l, hb1 ⟩
  have hlen1 : b1.val.length = 2 ^ m * rows.val := by rw [hb1l, hlen]
  have hdata : ∀ row < rows.val, ∀ h : Fin (2 ^ m), fn b1 (h.val * rows.val + row) =
      LinearCodes.NovelBasis.FFT.zeroExtend
        (fun j : Fin self.dimension.val => fn buf (j.val * rows.val + row)) h := by
    intro row hrow h
    have hidx : h.val * rows.val + row < buf.val.length := by
      rw [hlen]
      have : (h.val + 1) * rows.val ≤ 2 ^ m * rows.val := Nat.mul_le_mul_right _ h.isLt
      nlinarith
    rw [hb1 _ hidx]
    unfold LinearCodes.NovelBasis.FFT.zeroExtend
    by_cases hh : h.val < self.dimension.val
    · have : h.val * rows.val + row < dr.val := by
        rw [hdr']
        have : (h.val + 1) * rows.val ≤ self.dimension.val * rows.val :=
          Nat.mul_le_mul_right _ hh
        nlinarith
      rw [if_pos this, dif_pos hh]
    · have : ¬ h.val * rows.val + row < dr.val := by
        rw [hdr']
        have : self.dimension.val * rows.val ≤ h.val * rows.val :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      rw [if_neg this, dif_neg hh]
  step with port.forward_rows_encode_message_rows finst hf.ring self.domain β offset m wf hind
    rows hrows b1 hlen1 self.dimension.val hk _ hdata as ⟨ r, s1, h1, h2, h3 ⟩
  subst h1
  simp only [core.result.Result.map_err, bind_tc_ok, bind_ok]
  exact (WP.spec_ok _).mpr (And.intro rfl (And.intro h2 h3))

/-- `encode_rows_in_place` with zero rows returns `Err(Rows)` and leaves the
buffer alone, for any domain. -/
theorem encode_rows_in_place_zero_rows {D : Type} (dinst : ark_transforms.Domain D E)
    (self : ark_codes.reed_solomon.ReedSolomon D) (buf : Slice E) :
    ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesEncoder.encode_rows_in_place
        dinst self 0#usize buf ⦃ r => r = (core.result.Result.Err ark_codes.Error.Rows, buf) ⦄ := by
  unfold ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesEncoder.encode_rows_in_place
  rw [if_pos rfl]
  exact (WP.spec_ok _).mpr rfl

/-- `encode_rows_in_place` on a buffer whose length is not `2 ^ m * rows`
returns `Err(Length)` and leaves the buffer alone. -/
theorem encode_rows_in_place_length_error (finst : ark_transforms.FieldElement E)
    (self : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self.domain β offset m)
    (rows : Std.Usize) (hrows : 0 < rows.val)
    (buf : Slice E) (hlen : buf.val.length ≠ 2 ^ m * rows.val) :
    ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesEncoder.encode_rows_in_place
        (Dom finst) self rows buf ⦃ r =>
      r = (core.result.Result.Err ark_codes.Error.Length, buf) ⦄ := by
  have hbits : m < System.Platform.numBits := by
    obtain ⟨h, -, -, -, -, -, -, -⟩ := wf; exact h
  unfold ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesEncoder.encode_rows_in_place
  have h0 : ¬ rows = 0#usize := by intro e; rw [e] at hrows; simp at hrows
  rw [if_neg h0]
  simp only [Dom, ark_transforms.subspace.Subspace.Insts.Ark_transformsDomain,
    ark_transforms.Domain.size.default]
  step with log_size_spec finst self.domain β offset m wf as ⟨ x, hx ⟩
  step with one_shl_spec m hbits x hx as ⟨ sz, hsz ⟩
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  have hbl : buf.len.val = buf.val.length := Slice.len_val buf
  have hne : sz.val * rows.val ≠ buf.len.val := by rw [hsz, hbl]; exact fun e => hlen e.symm
  have hl : buf.len.val < 2 ^ System.Platform.numBits := by
    have := buf.len.hBounds; simpa using this
  by_cases ho : 2 ^ System.Platform.numBits ≤ sz.val * rows.val
  · have e1 : core.num.Usize.checked_mul sz rows = ok core.option.Option.None := by
      simp [core.num.Usize.checked_mul, core.num.Usize.overflowing_mul,
        rust_primitives.arithmetic.overflowing_mul_usize, uoverflowing_mul, ho]
    have e2 : core.cmp.PartialEq.ne.default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.Usize.Insts.CoreCmpPartialEqUsize)
        core.option.Option.None (core.option.Option.Some buf.len) = ok true := by
      simp [core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq]
    rw [e1]; simp only [bind_ok]; rw [e2]; simp only [bind_ok, if_true]
    exact (WP.spec_ok _).mpr rfl
  · have hv : (sz.bv * rows.bv#uscalar : Std.Usize).val = sz.val * rows.val := by
      show (sz.bv * rows.bv).toNat = sz.bv.toNat * rows.bv.toNat
      rw [BitVec.toNat_mul]
      apply Nat.mod_eq_of_lt
      exact lt_of_not_ge ho
    have e1 : core.num.Usize.checked_mul sz rows =
        ok (core.option.Option.Some (sz.bv * rows.bv#uscalar : Std.Usize)) := by
      simp [core.num.Usize.checked_mul, core.num.Usize.overflowing_mul,
        rust_primitives.arithmetic.overflowing_mul_usize, uoverflowing_mul, ho]
    have hiff : ((sz.bv * rows.bv#uscalar : Std.Usize) == buf.len) = false := by
      rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
      intro e; apply hne; rw [← hv, e]
    have e2 : core.cmp.PartialEq.ne.default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.Usize.Insts.CoreCmpPartialEqUsize)
        (core.option.Option.Some (sz.bv * rows.bv#uscalar : Std.Usize))
        (core.option.Option.Some buf.len) = ok true := by
      simp [core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        core.Usize.Insts.CoreCmpPartialEqUsize, hiff]
    rw [e1]; simp only [bind_ok]; rw [e2]; simp only [bind_ok, if_true]
    exact (WP.spec_ok _).mpr rfl

/-- `encode_rows_in_place_spec` for a code that `new` returned. -/
theorem encode_rows_in_place_spec_of_new [CharP E 2] (finst : ark_transforms.FieldElement E)
    (hf : LawfulField finst) (domain : ark_transforms.subspace.Subspace E)
    (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF domain β offset m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0) (k : Std.Usize)
    (code : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (hnew : ark_codes.reed_solomon.ReedSolomon.new (Dom finst) domain k =
      ok (core.result.Result.Ok code))
    (rows : Std.Usize) (hrows : 0 < rows.val)
    (buf : Slice E) (hlen : buf.val.length = 2 ^ m * rows.val) :
    ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesEncoder.encode_rows_in_place
        (Dom finst) code rows buf ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = 2 ^ m * rows.val ∧
      ∀ row < rows.val, ∀ i : Fin (2 ^ m), fn r.2 (i.val * rows.val + row) =
        encode β m k.val (2 ^ m) (fun x => pt β offset m x)
          (fun j => fn buf (j.val * rows.val + row)) i ⦄ := by
  have h := new_spec finst domain β offset m wf k
  rw [hnew] at h
  have h' := (WP.spec_ok _).mp h
  by_cases hb : 0 < k.val ∧ k.val ≤ 2 ^ m
  · rw [if_pos hb] at h'
    cases h'
    exact encode_rows_in_place_spec finst hf _ β offset m wf hind hb.2 rows hrows buf hlen
  · rw [if_neg hb] at h'
    cases h'

end ark_codes.refine
