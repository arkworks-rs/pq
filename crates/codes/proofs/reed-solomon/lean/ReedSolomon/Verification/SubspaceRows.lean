import Subspace.Extraction
import Subspace.Verification.Model
import Subspace.Verification.Refine
import Subspace.Verification.Affine
/- PORTED COPY. This file is subagent B's `Subspace/Verification/Rows.lean`
(multi-row `forward_rows`) copied into this project until it lands in the
subspace project. Only the names changed: `IsLayer.row` is `IsLayer.row_port`
and the theorems live in `ark_transforms.refine.port`. When `Rows.lean` is in
the subspace project, delete this file, import `Subspace.Verification.Rows`
instead, and drop `.port` from the names used in `Encode.lean`. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The transform on several rows

`forward_rows(rows, data)` keeps the rows entry-major: entry `j` of row `r`
is at index `j * rows + r`. One layer on `rows` rows is, on each row read
with stride `rows`, one layer on a single row (`IsLayer.row_port`), so the
composition of `Refine.lean` applies to every row and `layers_encode` gives
the encoding of each row (`forward_rows_encode_rows`). -/

namespace ArkTransforms.SubspaceModel

variable {F : Type} [Field F]

/-- A layer on `R` interleaved rows acts on row `r` (the entries `i * R + r`)
as the same layer on one row. -/
theorem IsLayer.row_port {H B R r : ℕ} {t : ℕ → F} {f g : ℕ → F} (hr : r < R)
    (h : IsLayer (H * R) B t f g) :
    IsLayer H B t (fun i => f (i * R + r)) (fun i => g (i * R + r)) := by
  intro q hq j hj
  have hjr : j * R + r < H * R := by
    have : (j + 1) * R ≤ H * R := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨h1, h2⟩ := h q hq (j * R + r) hjr
  have e1 : 2 * (H * R) * q + (j * R + r) = (2 * H * q + j) * R + r := by ring
  have e2 : 2 * (H * R) * q + H * R + (j * R + r) = (2 * H * q + H + j) * R + r := by ring
  rw [e1, e2] at h1 h2
  exact ⟨h1, h2⟩

end ArkTransforms.SubspaceModel

namespace ark_transforms.refine.port
open ArkTransforms.SubspaceModel LinearCodes.NovelBasis Polynomial

variable {E : Type} [Field E]

theorem uoverflowing_mul_eq (x y z : Std.Usize) (h : x.val * y.val = z.val) :
    uoverflowing_mul x y = (z, false) := by
  unfold uoverflowing_mul
  have h2 : z.val < 2 ^ Std.UScalarTy.Usize.numBits := by
    have := z.hBounds
    simpa using this
  rw [h]
  refine Prod.ext ?_ ?_
  · simp only
    cases z with | mk bv => simp [Std.UScalar.val]
  · simp only [decide_eq_false_iff_not, not_le]
    exact h2

/-- A nonzero number of rows whose product with the size is the length passes
the shape check. -/
theorem check_shape_ok (size rows len : Std.Usize) (hrows : rows.val ≠ 0)
    (h : size.val * rows.val = len.val) :
    check_shape size rows len ⦃ r => r = core.result.Result.Ok () ⦄ := by
  unfold check_shape
  have hr : ¬ rows = 0#usize := by intro e; apply hrows; rw [e]; rfl
  simp [hr, core.num.Usize.checked_mul, core.cmp.PartialEq.ne.default,
    core.num.Usize.overflowing_mul, rust_primitives.arithmetic.overflowing_mul_usize,
    uoverflowing_mul_eq size rows len h, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.Usize.Insts.CoreCmpPartialEqUsize, WP.spec_ok]

/-- The layers loop on `rows` rows: every row reaches the end of the layers. -/
theorem forward_rows_loop_spec_rows [CharP E 2] (inst : FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (rows : Std.Usize) (data : Slice E) (layer : Std.Usize) (hlayer : layer.val = m)
    (hlen : data.val.length = 2 ^ m * rows.val) :
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows_loop inst self.basis self.offset
        self.normalized self.normalized_offset rows data layer ⦃ r =>
      r.val.length = 2 ^ m * rows.val ∧
      ∀ row < rows.val, Reach β offset m (fun i => fn data (i * rows.val + row)) 0
        (fun i => fn r (i * rows.val + row)) ⦄ := by
  unfold subspace.Subspace.Insts.Ark_transformsDomain.forward_rows_loop
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => p.2.val)
    (fun p => p.2.val ≤ m ∧ p.1.val.length = 2 ^ m * rows.val ∧
      ∀ row < rows.val, Reach β offset m (fun i => fn data (i * rows.val + row)) p.2.val
        (fun i => fn p.1 (i * rows.val + row)))
  · rintro ⟨d, L⟩ ⟨hL, hlen', hreach⟩
    simp only at hL hlen' hreach
    unfold subspace.Subspace.Insts.Ark_transformsDomain.forward_rows_loop.body
    simp only []
    by_cases hlt : L > 0#usize
    · simp only [hlt, ite_true]
      have hLv : 0 < L.val := by scalar_tac
      step as ⟨ layer1, hlayer1 ⟩
      have h := forward_layer_spec inst hl self β offset m wf layer1 rows d (by omega) hlen'
      step with h as ⟨ data1, h1, h2 ⟩
      have hL1 : L.val = layer1.val + 1 := by omega
      rw [hL1] at hreach
      refine ⟨by omega, h1.trans hlen', fun row hrow => ?_, by omega⟩
      exact reach_step β offset m _ layer1.val _ _ (by omega) (hreach row hrow)
        (IsLayer.row_port hrow h2)
    · simp only [hlt, ite_false]
      have : L.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at hreach
      exact ⟨hlen', hreach⟩
  · refine ⟨le_of_eq hlayer, hlen, fun row _ => ?_⟩
    show Reach β offset m _ layer.val _
    rw [hlayer]
    exact ⟨fun _ => fun i => fn data (i * rows.val + row), rfl, rfl, fun L' h1 h2 => by omega⟩

/-- **`forward_rows` on several rows is the novel-basis encoding of each
row.**  The rows are entry-major (entry `j` of row `r` at index
`j * rows + r`), as the shape check `2 ^ m * rows = len` lays them out. On a
well formed `Subspace` over a linearly independent basis the transform
returns `Ok`, and entry `i` of row `r` of the result is the value at point
`i` of the polynomial whose novel-basis coefficients are row `r` of `data`. -/
theorem forward_rows_encode_rows [CharP E 2] (inst : FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0)
    (rows : Std.Usize) (hrows : 0 < rows.val)
    (data : Slice E) (hlen : data.val.length = 2 ^ m * rows.val) :
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows inst self rows data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = 2 ^ m * rows.val ∧
      ∀ row < rows.val, ∀ i : Fin (2 ^ m), fn r.2 (i.val * rows.val + row) =
        encode β m (2 ^ m) (2 ^ m) (fun x => pt β offset m x)
          (fun h => fn data (h.val * rows.val + row)) i ⦄ := by
  have hlb : self.basis.val.length = m := by
    obtain ⟨-, h, -, -, -, -, -, -⟩ := wf; exact h
  unfold subspace.Subspace.Insts.Ark_transformsDomain.forward_rows
  step with points_spec inst self β offset m wf as ⟨ pts, hpts ⟩
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  have hpl : pts.val * rows.val = data.len.val := by
    rw [hpts, Slice.len_val, ← hlen]
  step with check_shape_ok pts rows data.len (by omega) hpl as ⟨ r, hr ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_tc_ok, bind_ok]
  step with vec_len_spec as ⟨ layer, hlayer ⟩
  have h := forward_rows_loop_spec_rows inst hl self β offset m wf rows data layer
    (by rw [hlayer, hlb]) hlen
  step with h as ⟨ data1, h1, h2 ⟩
  refine ⟨h1, fun row hrow i => ?_⟩
  obtain ⟨D, hm, h0, hD⟩ := h2 row hrow
  have := layers_encode β offset m (fun i => fn data (i * rows.val + row)) D hind
    (fun i _ => by rw [hm]) (fun L hL => hD L (Nat.zero_le _) hL) i
  rw [h0] at this
  exact this

/-- The same with every row a message of `k ≤ 2 ^ m` entries followed by
zeros, as `ark-codes` lays out the rows before the transform: entry `i` of
row `r` of the result is the encoding of message `c r`. -/
theorem forward_rows_encode_message_rows [CharP E 2] (inst : FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0)
    (rows : Std.Usize) (hrows : 0 < rows.val)
    (data : Slice E) (hlen : data.val.length = 2 ^ m * rows.val)
    (k : ℕ) (hk : k ≤ 2 ^ m) (c : ℕ → Fin k → E)
    (hdata : ∀ row < rows.val, ∀ h : Fin (2 ^ m),
      fn data (h.val * rows.val + row) = LinearCodes.NovelBasis.FFT.zeroExtend (c row) h) :
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows inst self rows data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = 2 ^ m * rows.val ∧
      ∀ row < rows.val, ∀ i : Fin (2 ^ m), fn r.2 (i.val * rows.val + row) =
        encode β m k (2 ^ m) (fun x => pt β offset m x) (c row) i ⦄ := by
  refine WP.spec_mono
    (forward_rows_encode_rows inst hl self β offset m wf hind rows hrows data hlen) ?_
  rintro r ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun row hrow i => ?_⟩
  rw [h3 row hrow i, ← LinearCodes.NovelBasis.FFT.encode_zeroExtend β m k (2 ^ m) (2 ^ m) hk]
  congr 1
  funext h
  exact hdata row hrow h

/-- `forward_rows_encode_rows` for any `Subspace` that `affine` returned:
`WF` and the nonzero hypotheses are discharged by `affine_spec`. -/
theorem forward_rows_encode_rows_of_affine [CharP E 2] (inst : FieldElement E)
    (hf : LawfulField inst) (basis : Slice E) (offset : E) (self : subspace.Subspace E)
    (h : AffinePost basis offset (core.result.Result.Ok self))
    (rows : Std.Usize) (hrows : 0 < rows.val)
    (data : Slice E) (hlen : data.val.length = 2 ^ basis.val.length * rows.val) :
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows inst self rows data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = 2 ^ basis.val.length * rows.val ∧
      ∀ row < rows.val, ∀ i : Fin (2 ^ basis.val.length), fn r.2 (i.val * rows.val + row) =
        encode (fn basis) basis.val.length (2 ^ basis.val.length) (2 ^ basis.val.length)
          (fun x => pt (fn basis) offset basis.val.length x)
          (fun h => fn data (h.val * rows.val + row)) i ⦄ := by
  rcases h with ⟨h, -⟩ | ⟨s, hs, wf, hind⟩
  · cases h
  · cases hs
    exact forward_rows_encode_rows inst hf.ring self (fn basis) offset basis.val.length wf hind
      rows hrows data hlen

/-- `forward_rows_encode_message_rows` for any `Subspace` that `affine`
returned. -/
theorem forward_rows_encode_message_rows_of_affine [CharP E 2] (inst : FieldElement E)
    (hf : LawfulField inst) (basis : Slice E) (offset : E) (self : subspace.Subspace E)
    (h : AffinePost basis offset (core.result.Result.Ok self))
    (rows : Std.Usize) (hrows : 0 < rows.val)
    (data : Slice E) (hlen : data.val.length = 2 ^ basis.val.length * rows.val)
    (k : ℕ) (hk : k ≤ 2 ^ basis.val.length) (c : ℕ → Fin k → E)
    (hdata : ∀ row < rows.val, ∀ h : Fin (2 ^ basis.val.length),
      fn data (h.val * rows.val + row) = LinearCodes.NovelBasis.FFT.zeroExtend (c row) h) :
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows inst self rows data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = 2 ^ basis.val.length * rows.val ∧
      ∀ row < rows.val, ∀ i : Fin (2 ^ basis.val.length), fn r.2 (i.val * rows.val + row) =
        encode (fn basis) basis.val.length k (2 ^ basis.val.length)
          (fun x => pt (fn basis) offset basis.val.length x) (c row) i ⦄ := by
  rcases h with ⟨h, -⟩ | ⟨s, hs, wf, hind⟩
  · cases h
  · cases hs
    exact forward_rows_encode_message_rows inst hf.ring self (fn basis) offset
      basis.val.length wf hind rows hrows data hlen k hk c hdata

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
      have hiff : ((size.bv * rows.bv#uscalar : Std.Usize) == len) = decide (size.val * rows.val = len.val) := by
        rw [← hv, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, UScalar.eq_equiv]
      simp only [ho, hiff]
      by_cases he : size.val * rows.val = len.val <;> simp [he, hv, WP.spec_ok]

/-- The error paths of `forward_rows`: zero rows give `Err(Rows)`, a length
other than `2 ^ m * rows` gives `Err(Length)`, and in both cases `data` is
returned unchanged. -/
theorem forward_rows_error_spec (inst : FieldElement E) (self : subspace.Subspace E)
    (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (rows : Std.Usize) (data : Slice E)
    (hbad : rows.val = 0 ∨ data.val.length ≠ 2 ^ m * rows.val) :
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows inst self rows data ⦃ r =>
      (rows.val = 0 → r = (core.result.Result.Err Error.Rows, data)) ∧
      (rows.val ≠ 0 → data.val.length ≠ 2 ^ m * rows.val →
        r = (core.result.Result.Err Error.Length, data)) ⦄ := by
  unfold subspace.Subspace.Insts.Ark_transformsDomain.forward_rows
  step with points_spec inst self β offset m wf as ⟨ pts, hpts ⟩
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  step with check_shape_spec as ⟨ r, hr ⟩
  have hl : data.len.val = data.val.length := Slice.len_val data
  by_cases h0 : rows.val = 0
  · simp only [h0, if_true] at hr
    subst hr
    simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket.from, h0, WP.spec_ok]
  · by_cases hm : data.val.length = 2 ^ m * rows.val
    · exact absurd hm (hbad.resolve_left h0)
    · have : ¬ pts.val * rows.val = data.len.val := by rw [hpts, hl]; exact fun e => hm e.symm
      simp only [h0, this, if_false] at hr
      subst hr
      simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
        core.convert.From.Blanket.from, h0, hm, WP.spec_ok]

end ark_transforms.refine.port
