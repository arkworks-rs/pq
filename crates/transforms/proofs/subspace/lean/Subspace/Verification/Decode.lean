import Subspace.Verification.Inverse
import Subspace.Verification.Distance
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The radius-0 decoder, one row

`Decoder::decode` in `ark-codes` runs `inverse_rows(1, word)` and accepts iff
the coefficients from index `dimension` on are zero, returning the first
`dimension` of them. `inverse_rows_accepts_iff_codeword` says that this test
is exact: the coefficients vanish from `k` on iff the word is a codeword of the
dimension-`k` code, and then the first `k` coefficients are the unique message
that encodes to the word. -/

namespace ark_transforms.refine
open ArkTransforms.SubspaceModel LinearCodes.NovelBasis Polynomial

variable {E : Type} [Field E]

theorem inverse_rows_accepts_iff_codeword [CharP E 2] (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0)
    (k : ℕ) (hk : k ≤ 2 ^ m)
    (data : Slice E) (hlen : data.val.length = 2 ^ m) :
    subspace.Subspace.Insts.Ark_transformsDomain.inverse_rows inst self 1#usize data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = 2 ^ m ∧
      ((∀ i : ℕ, k ≤ i → fn r.2 i = 0) ↔
        (fun i : Fin (2 ^ m) => fn data i) ∈
          Set.range (encode β m k (2 ^ m) (fun x => pt β offset m x))) ∧
      ((∀ i : ℕ, k ≤ i → fn r.2 i = 0) →
        encode β m k (2 ^ m) (fun x => pt β offset m x) (fun j : Fin k => fn r.2 j) =
            (fun i : Fin (2 ^ m) => fn data i) ∧
          ∀ c : Fin k → E, encode β m k (2 ^ m) (fun x => pt β offset m x) c =
              (fun i : Fin (2 ^ m) => fn data i) → c = fun j : Fin k => fn r.2 j) ⦄ := by
  refine WP.spec_mono (inverse_rows_decode inst hl self β offset m wf hind data hlen) ?_
  rintro r ⟨h1, h2, henc⟩
  have hw : encode β m (2 ^ m) (2 ^ m) (fun x => pt β offset m x) (fun h => fn r.2 h) =
      fun i : Fin (2 ^ m) => fn data i := funext henc
  have hiff : (∀ i : ℕ, k ≤ i → fn r.2 i = 0) ↔
      ∀ i : Fin (2 ^ m), k ≤ i.val → fn r.2 i = 0 := by
    refine ⟨fun h i hi => h i hi, fun h i hi => ?_⟩
    by_cases hi2 : i < 2 ^ m
    · exact h ⟨i, hi2⟩ hi
    · unfold fn
      exact List.getD_eq_default _ _ (by omega)
  refine ⟨h1, h2, hiff.trans (mem_code_iff_high_coeffs_zero β offset m k hk hind _ _ hw).symm,
    fun hz => ?_⟩
  exact encode_truncate β offset m k hk hind _ _ hw (hiff.mp hz)

end ark_transforms.refine
