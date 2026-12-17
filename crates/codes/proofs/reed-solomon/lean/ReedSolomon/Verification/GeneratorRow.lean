import ReedSolomon.Verification.Decode
import Subspace.Verification.BasisRow
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # `generator_row` of `ReedSolomon<Subspace>`

`generator_row(position, out)` checks the position and the length of `out`
and calls `basis_row` of the domain, so entry `j` of the row is z-lean's
novel basis polynomial `basis β m j` at point `position`
(`generator_row_spec`). Since `encode` is by definition the sum of the
coefficients times these basis polynomials, symbol `position` of the codeword
of any message `c` is `∑_j c_j · out[j]` (`encode_agrees_with_generator_row`):
the law of the `LinearCode` trait. `encode_spec` in `Encode.lean` says the
codeword `encode` returns is this `encode`. The error paths are
`generator_row_error_spec` in `Decode.lean`. -/

namespace ark_codes.refine
open ark_transforms.refine ArkTransforms.SubspaceModel LinearCodes.NovelBasis Polynomial

variable {E : Type} [Field E]

/-- **`generator_row` writes the generator row.** For a code of dimension
`k ≤ 2 ^ m` over a well formed `Subspace` of dimension `m`, a position below
`2 ^ m` and an `out` of `k` entries, `generator_row(position, out)` returns
`Ok`, and entry `j` of `out` is basis polynomial `j` at point `position`. -/
theorem generator_row_spec [CharP E 2] (finst : ark_transforms.FieldElement E)
    (hf : LawfulField finst)
    (self : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self.domain β offset m)
    (hk : self.dimension.val ≤ 2 ^ m)
    (position : Std.Usize) (out : Slice E) (hpos : position.val < 2 ^ m)
    (hlen : out.val.length = self.dimension.val) :
    ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesLinearCode.generator_row
        (Dom finst) self position out ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = self.dimension.val ∧
      ∀ j < self.dimension.val, fn r.2 j = (basis β m j).eval (pt β offset m position.val) ⦄ := by
  have hbits : m < System.Platform.numBits := by
    obtain ⟨h, -, -, -, -, -, -, -⟩ := wf; exact h
  unfold ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesLinearCode.generator_row
  simp only [Dom, ark_transforms.subspace.Subspace.Insts.Ark_transformsDomain,
    ark_transforms.Domain.size.default]
  step with ark_codes.refine.log_size_spec finst self.domain β offset m wf as ⟨ x, hx ⟩
  step with one_shl_spec m hbits x hx as ⟨ sz, hsz ⟩
  rw [if_neg (by scalar_tac)]
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  have hc : ¬ ((out.len != self.dimension) = true) := by
    have : out.len.val = self.dimension.val := by rw [Slice.len_val]; exact hlen
    simp only [bne_iff_ne, ne_eq, not_not]
    scalar_tac
  rw [if_neg hc]
  step with basis_row_spec finst hf self.domain β offset m wf position out hpos (by omega)
    as ⟨ res, out1, hres, hol, hov ⟩
  subst hres
  simp only [core.result.Result.map_err, bind_tc_ok, bind_ok]
  exact (WP.spec_ok _).mpr ⟨rfl, by rw [hol, hlen], fun j hj => hov j (by omega)⟩

/-- **The `LinearCode` law.** With `out` the row `generator_row(position,
out)` writes, symbol `position` of the codeword of any message `c` of `k`
symbols is `∑_j c_j · out[j]`. -/
theorem encode_agrees_with_generator_row [CharP E 2] (finst : ark_transforms.FieldElement E)
    (hf : LawfulField finst)
    (self : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self.domain β offset m)
    (hk : self.dimension.val ≤ 2 ^ m)
    (position : Std.Usize) (out : Slice E) (hpos : position.val < 2 ^ m)
    (hlen : out.val.length = self.dimension.val) :
    ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesLinearCode.generator_row
        (Dom finst) self position out ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = self.dimension.val ∧
      ∀ c : Fin self.dimension.val → E,
        encode β m self.dimension.val (2 ^ m) (fun x => pt β offset m x) c ⟨position.val, hpos⟩ =
          ∑ j : Fin self.dimension.val, c j * fn r.2 j ⦄ := by
  refine WP.spec_mono (generator_row_spec finst hf self β offset m wf hk position out hpos hlen) ?_
  rintro r ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun c => ?_⟩
  rw [encode_eq_sum_basis]
  exact Finset.sum_congr rfl (fun j _ => by rw [h3 j.val j.isLt])

/-- `generator_row_spec` for a domain that `Subspace::affine(basis, offset)`
returned. -/
theorem generator_row_spec_of_affine [CharP E 2] (finst : ark_transforms.FieldElement E)
    (hf : LawfulField finst) (basis : Slice E) (offset : E)
    (self : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (h : AffinePost basis offset (core.result.Result.Ok self.domain))
    (hk : self.dimension.val ≤ 2 ^ basis.val.length)
    (position : Std.Usize) (out : Slice E) (hpos : position.val < 2 ^ basis.val.length)
    (hlen : out.val.length = self.dimension.val) :
    ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesLinearCode.generator_row
        (Dom finst) self position out ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = self.dimension.val ∧
      ∀ j < self.dimension.val, fn r.2 j =
        (LinearCodes.NovelBasis.basis (fn basis) basis.val.length j).eval
          (pt (fn basis) offset basis.val.length position.val) ⦄ := by
  rcases h with ⟨h, -⟩ | ⟨s, hs, wf, -⟩
  · cases h
  · cases hs
    exact generator_row_spec finst hf self (fn basis) offset basis.val.length wf hk position out
      hpos hlen

/-- `encode_agrees_with_generator_row` for a domain that
`Subspace::affine(basis, offset)` returned. -/
theorem encode_agrees_with_generator_row_of_affine [CharP E 2]
    (finst : ark_transforms.FieldElement E) (hf : LawfulField finst) (basis : Slice E)
    (offset : E)
    (self : ark_codes.reed_solomon.ReedSolomon (ark_transforms.subspace.Subspace E))
    (h : AffinePost basis offset (core.result.Result.Ok self.domain))
    (hk : self.dimension.val ≤ 2 ^ basis.val.length)
    (position : Std.Usize) (out : Slice E) (hpos : position.val < 2 ^ basis.val.length)
    (hlen : out.val.length = self.dimension.val) :
    ark_codes.reed_solomon.ReedSolomon.Insts.Ark_codesLinearCode.generator_row
        (Dom finst) self position out ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = self.dimension.val ∧
      ∀ c : Fin self.dimension.val → E,
        encode (fn basis) basis.val.length self.dimension.val (2 ^ basis.val.length)
            (fun x => pt (fn basis) offset basis.val.length x) c ⟨position.val, hpos⟩ =
          ∑ j : Fin self.dimension.val, c j * fn r.2 j ⦄ := by
  rcases h with ⟨h, -⟩ | ⟨s, hs, wf, -⟩
  · cases h
  · cases hs
    exact encode_agrees_with_generator_row finst hf self (fn basis) offset basis.val.length wf hk
      position out hpos hlen

end ark_codes.refine
