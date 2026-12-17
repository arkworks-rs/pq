import ReedSolomon.Verification.Encode
import Subspace.Verification.Decode
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # `ReedSolomon<Subspace>`: decoder, distance, and codes built by `affine`

Over the binary-subspace domain:

* `decode_spec`: `decode(word)` on `2 ^ m` symbols returns `Ok(Some(msg))`
  when the word is a codeword, `msg` being the unique message of length `k`
  that encodes to it, and `Ok(None)` otherwise (`inverse_rows_accepts_iff_codeword`
  in the subspace project does the mathematics).
* `min_distance_spec`: `min_distance()` returns `2 ^ m - k + 1`, the least
  Hamming distance between two codewords (`encode_minDistance`).
* `radius_spec`, the error paths of `decode` and `generator_row`.
* `*_of_affine`: the encode and decode theorems for a domain that
  `Subspace::affine` returned, with no hypothesis on the struct. -/

namespace ark_codes.refine
open ark_transforms.refine ArkTransforms.SubspaceModel LinearCodes.NovelBasis Polynomial

variable {E : Type} [Field E]

/-- `all_equal_from(slice, from, value)` returns whether every entry from
`from` on is `value`, when `!=` is lawful. -/
theorem all_equal_from_spec (cp : core.marker.Copy E) (eq : core.cmp.Eq E)
    (hne : ∀ a b : E, ∃ r : Bool, eq.PartialEqInst.ne a b = ok r ∧ (r = true ↔ a ≠ b))
    (slice : Slice E) (fr : Std.Usize) (value : E) :
    ark_codes.reed_solomon.all_equal_from cp eq slice fr value ⦃ b =>
      (b = true ↔ ∀ j, fr.val ≤ j → j < slice.val.length → fn slice j = value) ⦄ := by
  unfold ark_codes.reed_solomon.all_equal_from ark_codes.reed_solomon.all_equal_from_loop
  apply loop.spec_decr_nat (fun i : Std.Usize => slice.val.length - i.val)
    (fun i => fr.val ≤ i.val ∧
      ∀ j, fr.val ≤ j → j < i.val → j < slice.val.length → fn slice j = value)
  · intro i ⟨hi, hdone⟩
    unfold ark_codes.reed_solomon.all_equal_from_loop.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    by_cases hlt : i < slice.len
    · rw [if_pos hlt]
      have hiv : i.val < slice.val.length := by scalar_tac
      step as ⟨ t, ht, ht2 ⟩
      obtain ⟨b, hb, hbiff⟩ := hne t value
      rw [hb]
      simp only [bind_ok]
      by_cases hbt : b = true
      · rw [if_pos hbt]
        simp only [WP.spec_ok]
        have hneq : t ≠ value := hbiff.mp hbt
        refine ⟨fun h => absurd h (by simp), fun h => ?_⟩
        exfalso
        apply hneq
        rw [ht2, fn_eq slice i.val hiv]
        exact h i.val hi hiv
      · rw [if_neg hbt]
        step as ⟨ i2, hi2 ⟩
        have heq : t = value := by
          by_contra h; exact hbt (hbiff.mpr h)
        refine ⟨by scalar_tac, fun j hj1 hj2 hj3 => ?_, by scalar_tac⟩
        rcases (show j < i.val ∨ j = i.val by scalar_tac) with h | h
        · exact hdone j hj1 h hj3
        · subst h
          rw [← fn_eq slice _ hiv, ← ht2, heq]
    · rw [if_neg hlt]
      simp only [WP.spec_ok, true_iff]
      intro j hj1 hj2
      exact hdone j hj1 (by scalar_tac) hj2
  · exact ⟨le_refl _, fun j h1 h2 => by omega⟩

theorem vec_deref_spec (v : alloc.vec.Vec E) :
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v ⦃ r => r.val = v.val ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref alloc.vec.Vec.as_slice
  exact seq_to_slice_spec v

/-- The `2 ^ m` symbols of a word, as the function the specification reads. -/
abbrev wordFn (m : ℕ) (word : Slice E) : Fin (2 ^ m) → E := fun i => fn word i

/-- **`decode` over a binary subspace is exact.** For a code whose domain is
a well formed `Subspace` of dimension `m` over a linearly independent basis,
with dimension `k ≤ 2 ^ m`, and a word of `2 ^ m` symbols: if the word is a
codeword (in the range of `encode β m k (2 ^ m) pt`), `decode` returns
`Ok(Some(v))` with `v` of length `k`, `v` encodes to the word, and every
message that encodes to the word is `v`; otherwise it returns `Ok(None)`. -/
theorem decode_spec [CharP E 2] (finst : ark_transforms.FieldElement E) (hf : LawfulField finst)
    (self : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self.domain β offset m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0)
    (hk : self.dimension.val ≤ 2 ^ m)
    (word : Slice E) (hlen : word.val.length = 2 ^ m) :
    ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesDecoder.decode (Dom finst) self word ⦃ r =>
      (wordFn m word ∈ Set.range (encode β m self.dimension.val (2 ^ m) (fun x => pt β offset m x)) →
        ∃ v : alloc.vec.Vec E, r = core.result.Result.Ok (core.option.Option.Some v) ∧
          v.val.length = self.dimension.val ∧
          encode β m self.dimension.val (2 ^ m) (fun x => pt β offset m x)
              (fun j : Fin self.dimension.val => v.val.getD j 0) = wordFn m word ∧
          ∀ c : Fin self.dimension.val → E,
            encode β m self.dimension.val (2 ^ m) (fun x => pt β offset m x) c = wordFn m word →
              c = fun j : Fin self.dimension.val => v.val.getD j 0) ∧
      (wordFn m word ∉ Set.range (encode β m self.dimension.val (2 ^ m) (fun x => pt β offset m x)) →
        r = core.result.Result.Ok core.option.Option.None) ⦄ := by
  have hbits : m < System.Platform.numBits := by
    obtain ⟨h, -, -, -, -, -, -, -⟩ := wf; exact h
  unfold ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesDecoder.decode
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  step with ark_codes.refine.log_size_spec finst self.domain β offset m wf as ⟨ x, hx ⟩
  step with one_shl_spec m hbits x hx as ⟨ sz, hsz ⟩
  have hwl : word.len.val = word.val.length := Slice.len_val word
  have hc : ¬ ((word.len != sz) = true) := by
    simp only [bne_iff_ne, ne_eq, not_not]
    scalar_tac
  rw [if_neg hc]
  simp only [hf.zero, bind_ok]
  step with padded_spec as ⟨ cw, hcl, hcw ⟩
  step with deref_mut_spec as ⟨ s, back, hs, hb ⟩
  have hslen : s.val.length = 2 ^ m := by rw [hs, hcl, hwl, hlen]
  have hfs : ∀ i : ℕ, fn s i = fn word i := by
    intro i
    by_cases hi : i < 2 ^ m
    · unfold fn
      rw [hs, hcw i (by rw [hwl, hlen]; exact hi), if_pos (by rw [hlen]; exact hi)]
    · unfold fn
      rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  have hsw : (fun i : Fin (2 ^ m) => fn s i) = wordFn m word := funext fun i => hfs i
  step with inverse_rows_accepts_iff_codeword finst hf.ring self.domain β offset m wf hind
    self.dimension.val hk s hslen as ⟨ r, s1, h1, h2, hiff, hdec ⟩
  rw [hsw] at hiff hdec
  subst h1
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_tc_ok, bind_ok]
  step with vec_deref_spec as ⟨ s2, hs2 ⟩
  have hs21 : s2.val = s1.val := by rw [hs2, hb]
  have hfs2 : ∀ i, fn s2 i = fn s1 i := fun i => by unfold fn; rw [hs21]
  step with all_equal_from_spec _ _ hf.ne s2 self.dimension 0 as ⟨ b, hbiff ⟩
  have hzero : b = true ↔ ∀ i : ℕ, self.dimension.val ≤ i → fn s1 i = 0 := by
    rw [hbiff]
    constructor
    · intro h i hi
      by_cases hi2 : i < s2.val.length
      · rw [← hfs2]; exact h i hi hi2
      · unfold fn
        exact List.getD_eq_default _ _ (by rw [← hs21]; omega)
    · intro h i hi hi2
      rw [hfs2]; exact h i hi
  by_cases hbt : b = true
  · rw [if_pos hbt]
    step with padded_spec as ⟨ v, hvl, hv ⟩
    have hz := hzero.mp hbt
    obtain ⟨henc, huniq⟩ := hdec hz
    have hvf : (fun j : Fin self.dimension.val => v.val.getD j 0) =
        fun j : Fin self.dimension.val => fn s1 j := by
      funext j
      rw [hv j.val j.isLt, if_pos (by rw [hs21, h2]; exact lt_of_lt_of_le j.isLt hk), hs21]
      rfl
    refine And.intro (fun _ => ?_) (fun hn => absurd (hiff.mp hz) hn)
    refine Exists.intro v (And.intro rfl (And.intro hvl (And.intro ?_ ?_)))
    · rw [hvf]; exact henc
    · intro c hc; rw [hvf]; exact huniq c hc
  · rw [if_neg hbt]
    refine (WP.spec_ok _).mpr (And.intro (fun hin => ?_) (fun _ => rfl))
    exact absurd (hzero.mpr (hiff.mpr hin)) hbt

/-- `decode` refuses a word whose length is not `2 ^ m`. -/
theorem decode_length_error (finst : ark_transforms.FieldElement E)
    (self : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self.domain β offset m)
    (word : Slice E) (hlen : word.val.length ≠ 2 ^ m) :
    ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesDecoder.decode (Dom finst) self word ⦃ r =>
      r = core.result.Result.Err ark_codes.Error.Length ⦄ := by
  have hbits : m < System.Platform.numBits := by
    obtain ⟨h, -, -, -, -, -, -, -⟩ := wf; exact h
  unfold ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesDecoder.decode
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  step with ark_codes.refine.log_size_spec finst self.domain β offset m wf as ⟨ x, hx ⟩
  step with one_shl_spec m hbits x hx as ⟨ sz, hsz ⟩
  have hwl : word.len.val = word.val.length := Slice.len_val word
  have hc : (word.len != sz) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro e; apply hlen; rw [← hwl, e, hsz]
  rw [if_pos hc]
  exact (WP.spec_ok _).mpr rfl

/-- **Minimum distance.** For a code over a well formed `Subspace` of
dimension `m` over a linearly independent basis, with `0 < k ≤ 2 ^ m` (what
`new` checks), `min_distance()` returns `2 ^ m - k + 1`, and that number is
the least Hamming distance between the encodings of two distinct messages. -/
theorem min_distance_spec [CharP E 2] [DecidableEq E] (finst : ark_transforms.FieldElement E)
    (self : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self.domain β offset m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0)
    (hk0 : 0 < self.dimension.val) (hk : self.dimension.val ≤ 2 ^ m) :
    ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesDistance.min_distance (Dom finst) self ⦃ r =>
      r.val = 2 ^ m - self.dimension.val + 1 ∧
      IsLeast {d | ∃ c c' : Fin self.dimension.val → E, c ≠ c' ∧
        LinearCodes.hammingDistance (encode β m self.dimension.val (2 ^ m) (fun x => pt β offset m x) c)
          (encode β m self.dimension.val (2 ^ m) (fun x => pt β offset m x) c') = d} r.val ⦄ := by
  have hbits : m < System.Platform.numBits := by
    obtain ⟨h, -, -, -, -, -, -, -⟩ := wf; exact h
  have hpsize : 2 ^ m < Std.Usize.size := by
    have hpm : 2 ^ m < 2 ^ System.Platform.numBits := Nat.pow_lt_pow_right Nat.one_lt_two hbits
    have hsz := usize_size
    omega
  unfold ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesDistance.min_distance
  simp only [Dom, ark_transforms.subspace.Subspace.Insts.Ark_transformsDomain,
    ark_transforms.Domain.size.default]
  step with ark_codes.refine.log_size_spec finst self.domain β offset m wf as ⟨ x, hx ⟩
  step with one_shl_spec m hbits x hx as ⟨ sz, hsz ⟩
  step as ⟨ i1, hi1 ⟩
  step as ⟨ i2, hi2 ⟩
  have hv : i2.val = 2 ^ m - self.dimension.val + 1 := by scalar_tac
  refine ⟨hv, ?_⟩
  rw [hv]
  exact encode_minDistance β offset m self.dimension.val hk0 hk hind

/-- The decoder corrects no errors: `radius()` is 0, for any domain. -/
theorem radius_spec {D : Type} (dinst : ark_transforms.Domain D E)
    (self : ark_codes.reed_solomon.ReedSolomon D) :
    ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesDecoder.radius dinst self ⦃ r =>
      r.val = 0 ⦄ := by
  unfold ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesDecoder.radius
  exact (WP.spec_ok _).mpr rfl

/-- The error paths of `generator_row`: a position `≥ 2 ^ m` gives
`Err(Position)`, an output of a length other than `k` gives `Err(Length)`,
and in both cases `out` is returned unchanged. -/
theorem generator_row_error_spec (finst : ark_transforms.FieldElement E)
    (self : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self.domain β offset m)
    (position : Std.Usize) (out : Slice E)
    (hbad : 2 ^ m ≤ position.val ∨ out.val.length ≠ self.dimension.val) :
    ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesLinearCode.generator_row
        (Dom finst) self position out ⦃ r =>
      (2 ^ m ≤ position.val → r = (core.result.Result.Err ark_codes.Error.Position, out)) ∧
      (position.val < 2 ^ m → out.val.length ≠ self.dimension.val →
        r = (core.result.Result.Err ark_codes.Error.Length, out)) ⦄ := by
  have hbits : m < System.Platform.numBits := by
    obtain ⟨h, -, -, -, -, -, -, -⟩ := wf; exact h
  unfold ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesLinearCode.generator_row
  simp only [Dom, ark_transforms.subspace.Subspace.Insts.Ark_transformsDomain,
    ark_transforms.Domain.size.default]
  step with ark_codes.refine.log_size_spec finst self.domain β offset m wf as ⟨ x, hx ⟩
  step with one_shl_spec m hbits x hx as ⟨ sz, hsz ⟩
  by_cases hp : 2 ^ m ≤ position.val
  · rw [if_pos (by scalar_tac)]
    exact (WP.spec_ok _).mpr (And.intro (fun _ => rfl) (fun h => absurd h (by omega)))
  · rw [if_neg (by scalar_tac)]
    have hl : out.val.length ≠ self.dimension.val := hbad.resolve_left hp
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    have hc : (out.len != self.dimension) = true := by
      have : out.len.val = out.val.length := Slice.len_val out
      simp only [bne_iff_ne, ne_eq]
      intro e; apply hl; rw [← this, e]
    rw [if_pos hc]
    exact (WP.spec_ok _).mpr (And.intro (fun h => absurd h hp) (fun _ _ => rfl))

/-! ## Codes over a domain that `affine` returned -/

/-- `encode_spec` for a domain that `Subspace::affine(basis, offset)` returned. -/
theorem encode_spec_of_affine [CharP E 2] (finst : ark_transforms.FieldElement E)
    (hf : LawfulField finst) (basis : Slice E) (offset : E)
    (self : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (h : AffinePost basis offset (core.result.Result.Ok self.domain))
    (hk : self.dimension.val ≤ 2 ^ basis.val.length)
    (message : Slice E) (hmsg : message.val.length = self.dimension.val) :
    ark_codes.reed_solomon.ReedSolomon.encode (Dom finst) self message ⦃ r =>
      ∃ w, r = core.result.Result.Ok w ∧ w.val.length = 2 ^ basis.val.length ∧
        ∀ i : Fin (2 ^ basis.val.length), w.val.getD i 0 =
          encode (fn basis) basis.val.length self.dimension.val (2 ^ basis.val.length)
            (fun x => pt (fn basis) offset basis.val.length x) (fun j => fn message j) i ⦄ := by
  rcases h with ⟨h, -⟩ | ⟨s, hs, wf, hind⟩
  · cases h
  · cases hs
    exact encode_spec finst hf self (fn basis) offset basis.val.length wf hind hk message hmsg

/-- `encode_rows_in_place_spec` for a domain that `Subspace::affine(basis,
offset)` returned. -/
theorem encode_rows_in_place_spec_of_affine [CharP E 2] (finst : ark_transforms.FieldElement E)
    (hf : LawfulField finst) (basis : Slice E) (offset : E)
    (self : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (h : AffinePost basis offset (core.result.Result.Ok self.domain))
    (hk : self.dimension.val ≤ 2 ^ basis.val.length)
    (rows : Std.Usize) (hrows : 0 < rows.val)
    (buf : Slice E) (hlen : buf.val.length = 2 ^ basis.val.length * rows.val) :
    ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesEncoder.encode_rows_in_place
        (Dom finst) self rows buf ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = 2 ^ basis.val.length * rows.val ∧
      ∀ row < rows.val, ∀ i : Fin (2 ^ basis.val.length), fn r.2 (i.val * rows.val + row) =
        encode (fn basis) basis.val.length self.dimension.val (2 ^ basis.val.length)
          (fun x => pt (fn basis) offset basis.val.length x)
          (fun j => fn buf (j.val * rows.val + row)) i ⦄ := by
  rcases h with ⟨h, -⟩ | ⟨s, hs, wf, hind⟩
  · cases h
  · cases hs
    exact encode_rows_in_place_spec finst hf self (fn basis) offset basis.val.length wf hind hk
      rows hrows buf hlen

/-- `decode_spec` for a domain that `Subspace::affine(basis, offset)` returned. -/
theorem decode_spec_of_affine [CharP E 2] (finst : ark_transforms.FieldElement E)
    (hf : LawfulField finst) (basis : Slice E) (offset : E)
    (self : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (h : AffinePost basis offset (core.result.Result.Ok self.domain))
    (hk : self.dimension.val ≤ 2 ^ basis.val.length)
    (word : Slice E) (hlen : word.val.length = 2 ^ basis.val.length) :
    ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesDecoder.decode (Dom finst) self word ⦃ r =>
      (wordFn basis.val.length word ∈ Set.range (encode (fn basis) basis.val.length
          self.dimension.val (2 ^ basis.val.length)
          (fun x => pt (fn basis) offset basis.val.length x)) →
        ∃ v : alloc.vec.Vec E, r = core.result.Result.Ok (core.option.Option.Some v) ∧
          v.val.length = self.dimension.val ∧
          encode (fn basis) basis.val.length self.dimension.val (2 ^ basis.val.length)
              (fun x => pt (fn basis) offset basis.val.length x)
              (fun j : Fin self.dimension.val => v.val.getD j 0) = wordFn basis.val.length word ∧
          ∀ c : Fin self.dimension.val → E,
            encode (fn basis) basis.val.length self.dimension.val (2 ^ basis.val.length)
                (fun x => pt (fn basis) offset basis.val.length x) c =
                wordFn basis.val.length word →
              c = fun j : Fin self.dimension.val => v.val.getD j 0) ∧
      (wordFn basis.val.length word ∉ Set.range (encode (fn basis) basis.val.length
          self.dimension.val (2 ^ basis.val.length)
          (fun x => pt (fn basis) offset basis.val.length x)) →
        r = core.result.Result.Ok core.option.Option.None) ⦄ := by
  rcases h with ⟨h, -⟩ | ⟨s, hs, wf, hind⟩
  · cases h
  · cases hs
    exact decode_spec finst hf self (fn basis) offset basis.val.length wf hind hk word hlen

end ark_codes.refine
