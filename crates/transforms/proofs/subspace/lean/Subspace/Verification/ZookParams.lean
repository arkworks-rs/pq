import Subspace.Verification.Independence
import Subspace.Verification.Rows
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The code shapes of the Zook prover

Zook (design Q) encodes four levels over a binary field `E` with the basis
`β_j = x^j`, where `x` generates `E` over GF(2):

| level | dimension `m` | offset  | message `k` | rows |
|-------|---------------|---------|-------------|------|
| 0     | 21            | 0       | 786,761     | 32   |
| 1     | 17            | `x^17`  | 49,329      | 16   |
| 2     | 14            | `x^14`  | 3,198       | 16   |
| 3     | 11            | `x^11`  | 367         | 17   |

(level 3 has 16 data lanes and one merged blinder lane). Level 0 keeps only
the entries in sixteenths `7..15` of its domain: indices
`7·2^17 ≤ i < 2^21`, `9·2^17 = 1,179,648` of them. Levels 1–3 are, in Zook,
the upper half of a domain of dimension `m + 1`: `upper_half_pt` and
`upper_half_encode` show that this is the affine subspace of dimension `m`
with offset `x^m` used here.

`zook_level` is the generic statement: `affine(x^0..x^(m-1), offset)` returns
`Ok(s)`, and `forward_rows` on `s` with `R` rows of zero-padded messages of
length `k` returns `Ok` with every row the novel-basis encoding of its
message. `zook_level0` … `zook_level3` instantiate it; `level0_restrict`
states which entries of the level-0 codeword are kept. The only hypothesis on
the field is that `x` has degree at least 21 over GF(2) (equivalently,
`x^0, …, x^20` are GF(2)-independent: `zook_level_of_independent`). -/

namespace ArkTransforms.SubspaceModel
open Polynomial LinearCodes.NovelBasis
open scoped BigOperators

variable {F : Type} [Field F]

/-! ## Everything depends only on the first `m` basis vectors -/

theorem Wpoly_congr {β β' : ℕ → F} {n : ℕ} (h : ∀ j < n, β j = β' j) :
    ∀ L ≤ n, Wpoly β L = Wpoly β' L := by
  intro L hL
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [Wpoly_succ, Wpoly_succ, ih (by omega), h L (by omega)]

theorem What_congr {β β' : ℕ → F} {n : ℕ} (h : ∀ j < n, β j = β' j) (L : ℕ) (hL : L < n) :
    What β L = What β' L := by
  unfold What
  rw [Wpoly_congr h L (le_of_lt hL), h L hL]

theorem basis_congr {β β' : ℕ → F} {m : ℕ} (h : ∀ j < m, β j = β' j) (i : ℕ) :
    basis β m i = basis β' m i := by
  unfold basis
  refine Finset.prod_congr rfl (fun j hj => ?_)
  exact What_congr h j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)

theorem encode_congr {β β' : ℕ → F} {m : ℕ} (h : ∀ j < m, β j = β' j) (k D : ℕ)
    (dom : Fin D → F) (c : Fin k → F) :
    encode β m k D dom c = encode β' m k D dom c := by
  funext y
  unfold encode
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [basis_congr h]

theorem pt_congr {β β' : ℕ → F} {m : ℕ} (h : ∀ j < m, β j = β' j) (offset : F) (i : ℕ) :
    pt β offset m i = pt β' offset m i := by
  unfold pt
  congr 1
  refine Finset.sum_congr rfl (fun s hs => ?_)
  rw [h s (Finset.mem_range.mp hs)]

/-! ## The upper half of a domain of dimension `d + 1`

Zook's levels 1–3 evaluate at ambient indices `2^d ≤ a < 2^(d+1)` of the
linear subspace of dimension `d + 1`, with the novel basis of dimension
`d + 1`. That is the affine subspace of dimension `d` with offset `β d`, with
the novel basis of dimension `d`, at index `a - 2^d`. -/

theorem upper_half_pt (β : ℕ → F) (d b : ℕ) (hb : b < 2 ^ d) :
    pt β 0 (d + 1) (2 ^ d + b) = pt β (β d) d b := by
  unfold pt
  rw [Finset.sum_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hb]
  simp only [Bool.not_false, ite_true, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun s hs => ?_)
  rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hs)]

theorem upper_half_basis (β : ℕ → F) (d h : ℕ) (hh : h < 2 ^ d) :
    basis β (d + 1) h = basis β d h := by
  unfold basis
  rw [Finset.range_add_one, Finset.filter_insert, if_neg (by simp [Nat.testBit_lt_two_pow hh])]

/-- Zook's level-`s` codeword at ambient index `2^d + b` (dimension `d + 1`,
offset 0) is the codeword of dimension `d` with offset `β d` at index `b`. -/
theorem upper_half_encode (β : ℕ → F) (d k : ℕ) (hk : k ≤ 2 ^ d) (c : Fin k → F)
    (b : Fin (2 ^ d)) (hab : 2 ^ d + b.val < 2 ^ (d + 1)) :
    encode β (d + 1) k (2 ^ (d + 1)) (fun y => pt β 0 (d + 1) y) c ⟨2 ^ d + b.val, hab⟩ =
      encode β d k (2 ^ d) (fun y => pt β (β d) d y) c b := by
  unfold encode
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi : i.val < 2 ^ d := lt_of_lt_of_le i.isLt hk
  show c i * (basis β (d + 1) i).eval (pt β 0 (d + 1) (2 ^ d + b.val)) =
    c i * (basis β d i).eval (pt β (β d) d b.val)
  rw [upper_half_basis β d i.val hi, upper_half_pt β d b.val b.isLt]

/-! ## Level 0: the kept sixteenths -/

/-- The index `i` of the level-0 domain lies in sixteenths `7..15` (each of
`2^17` points) exactly when `7·2^17 ≤ i < 2^21`. -/
theorem level0_sixteenths_iff (i : ℕ) :
    (7 * 2 ^ 17 ≤ i ∧ i < 2 ^ 21) ↔ (7 ≤ i / 2 ^ 17 ∧ i / 2 ^ 17 < 16) := by
  norm_num
  omega

theorem level0_kept_card : 2 ^ 21 - 7 * 2 ^ 17 = 1179648 ∧ 9 * 2 ^ 17 = 1179648 := by
  norm_num

/-- Position `j` of the kept level-0 codeword: index `7·2^17 + j` of the domain. -/
def keep0 (j : Fin 1179648) : Fin (2 ^ 21) := ⟨7 * 2 ^ 17 + j.val, by have := j.isLt; norm_num; omega⟩

theorem keep0_range (j : Fin 1179648) :
    7 * 2 ^ 17 ≤ (keep0 j).val ∧ (keep0 j).val < 2 ^ 21 :=
  ⟨by simp [keep0], (keep0 j).isLt⟩

theorem keep0_surj (i : Fin (2 ^ 21)) (hi : 7 * 2 ^ 17 ≤ i.val) :
    ∃ j : Fin 1179648, keep0 j = i :=
  ⟨⟨i.val - 7 * 2 ^ 17, by have := i.isLt; norm_num at *; omega⟩,
    Fin.ext (by simp [keep0]; omega)⟩

/-- The kept entries of a level-0 codeword are the encoding on the
`1,179,648` points of sixteenths `7..15`. -/
theorem level0_restrict (β : ℕ → F) (offset : F) (k : ℕ) (c : Fin k → F) (j : Fin 1179648) :
    encode β 21 k (2 ^ 21) (fun y => pt β offset 21 y) c (keep0 j) =
      encode β 21 k 1179648 (fun j => pt β offset 21 (7 * 2 ^ 17 + j.val)) c j := rfl

end ArkTransforms.SubspaceModel

namespace ark_transforms.refine
open ArkTransforms.SubspaceModel LinearCodes.NovelBasis Polynomial

variable {E : Type} [Field E]

/-- The basis slice `x^0, …, x^(m-1)` read as a function. -/
theorem fn_powers (x : E) (m : ℕ) (basis : Slice E)
    (hbasis : basis.val = (List.range m).map (fun j => x ^ j)) (j : ℕ) (hj : j < m) :
    fn basis j = x ^ j := by
  unfold fn
  rw [hbasis, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem numBits_ge_32 : 32 ≤ System.Platform.numBits := by
  have := System.Platform.numBits_eq; omega

/-- `2^m · R` entries fit in a `usize` when `m ≤ 21` and `R ≤ 32`; in
particular for all four levels. -/
theorem len_fits (m R : ℕ) (hm : m ≤ 21) (hR : R ≤ 32) : 2 ^ m * R ≤ Std.Usize.max := by
  have hmax : 4294967295 ≤ Std.Usize.max := by scalar_tac
  have : 2 ^ m * R ≤ 2 ^ 21 * 32 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hm) hR
  omega

/-- What `forward_rows` does on `s` with `R` rows: on zero-padded messages
`c row` of length `k`, laid out entry-major (entry `h` of row `row` at
`h · R + row`), it returns `Ok`, and entry `i` of row `row` is the
novel-basis encoding of `c row` at the point `i` of the subspace with basis
`β`, offset `offset`, dimension `m`. -/
def EncodesRows (inst : ark_interop.FieldElement E) (s : subspace.Subspace E) (β : ℕ → E) (offset : E)
    (m k R : ℕ) : Prop :=
  ∀ (rows : Std.Usize), rows.val = R → ∀ (data : Slice E), data.val.length = 2 ^ m * R →
    ∀ (c : ℕ → Fin k → E),
    (∀ row < R, ∀ h : Fin (2 ^ m),
      fn data (h.val * R + row) = LinearCodes.NovelBasis.FFT.zeroExtend (c row) h) →
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows inst s rows data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = 2 ^ m * R ∧
      ∀ row < R, ∀ i : Fin (2 ^ m), fn r.2 (i.val * R + row) =
        encode β m k (2 ^ m) (fun y => pt β offset m y) (c row) i ⦄

/-- **One Zook level, generic.** If `x^0, …, x^(m-1)` are GF(2)-independent,
`affine` on the slice of those powers returns `Ok(s)`, and `forward_rows` on
`s` encodes every row (`EncodesRows`), for any `k ≤ 2^m` and `R ≥ 1`. -/
theorem zook_level_of_independent [CharP E 2] (inst : ark_interop.FieldElement E) (hf : LawfulField inst)
    (x : E) (m : ℕ) (hm : m ≤ 21) (hx : SubsetSumIndependent (fun j => x ^ j) m)
    (offset : E) (basis : Slice E) (hbasis : basis.val = (List.range m).map (fun j => x ^ j))
    (k R : ℕ) (hk : k ≤ 2 ^ m) (hR : 0 < R) :
    subspace.Subspace.affine inst basis offset ⦃ r =>
      ∃ s, r = core.result.Result.Ok s ∧ EncodesRows inst s (fun j => x ^ j) offset m k R ⦄ := by
  have hlen : basis.val.length = m := by rw [hbasis]; simp
  have hfn : ∀ j < m, fn basis j = x ^ j := fn_powers x m basis hbasis
  have hbits : m < System.Platform.numBits := by have := numBits_ge_32; omega
  refine WP.spec_mono (affine_spec inst hf basis offset) ?_
  rintro r (⟨hge, -⟩ | ⟨-, ⟨-, L, hL, hz⟩ | ⟨s, hr, wf, hind⟩⟩)
  · rw [hlen] at hge; omega
  · exfalso
    rw [hlen] at hL
    have hne := (independent_iff_Wpoly_ne_zero _ m).mp hx L hL
    rw [Wpoly_congr hfn L (le_of_lt hL), hfn L hL] at hz
    exact hne hz
  · refine ⟨s, hr, ?_⟩
    intro rows hrows data hdlen c hdata
    subst hrows
    have h := forward_rows_encode_message_rows_of_affine inst hf basis offset s
      (Or.inr ⟨s, rfl, wf, hind⟩) rows hR data (by rw [hlen]; exact hdlen) k
      (by rw [hlen]; exact hk) c (by rw [hlen]; exact hdata)
    rw [hlen] at h
    refine WP.spec_mono h ?_
    rintro r ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun row hrow i => ?_⟩
    rw [h3 row hrow i, encode_congr hfn]
    congr 2
    funext y
    exact pt_congr hfn offset y

/-- **One Zook level, generic**, with the field hypothesis as the degree of
`x` over GF(2). -/
theorem zook_level [CharP E 2] [Algebra (ZMod 2) E] (inst : ark_interop.FieldElement E)
    (hf : LawfulField inst) (x : E) (hx : 21 ≤ (minpoly (ZMod 2) x).natDegree)
    (m : ℕ) (hm : m ≤ 21)
    (offset : E) (basis : Slice E) (hbasis : basis.val = (List.range m).map (fun j => x ^ j))
    (k R : ℕ) (hk : k ≤ 2 ^ m) (hR : 0 < R) :
    subspace.Subspace.affine inst basis offset ⦃ r =>
      ∃ s, r = core.result.Result.Ok s ∧ EncodesRows inst s (fun j => x ^ j) offset m k R ⦄ :=
  zook_level_of_independent inst hf x m hm (monomial_independent x m (by omega)) offset basis
    hbasis k R hk hR

/-- **Level 0**: dimension 21, offset 0, `k = 786,761`, 32 rows. -/
theorem zook_level0 [CharP E 2] [Algebra (ZMod 2) E] (inst : ark_interop.FieldElement E)
    (hf : LawfulField inst) (x : E) (hx : 21 ≤ (minpoly (ZMod 2) x).natDegree)
    (basis : Slice E) (hbasis : basis.val = (List.range 21).map (fun j => x ^ j)) :
    subspace.Subspace.affine inst basis 0 ⦃ r =>
      ∃ s, r = core.result.Result.Ok s ∧ EncodesRows inst s (fun j => x ^ j) 0 21 786761 32 ⦄ :=
  zook_level inst hf x hx 21 le_rfl 0 basis hbasis 786761 32 (by norm_num) (by norm_num)

/-- **Level 1**: dimension 17, offset `x^17`, `k = 49,329`, 16 rows. -/
theorem zook_level1 [CharP E 2] [Algebra (ZMod 2) E] (inst : ark_interop.FieldElement E)
    (hf : LawfulField inst) (x : E) (hx : 21 ≤ (minpoly (ZMod 2) x).natDegree)
    (basis : Slice E) (hbasis : basis.val = (List.range 17).map (fun j => x ^ j)) :
    subspace.Subspace.affine inst basis (x ^ 17) ⦃ r =>
      ∃ s, r = core.result.Result.Ok s ∧
        EncodesRows inst s (fun j => x ^ j) (x ^ 17) 17 49329 16 ⦄ :=
  zook_level inst hf x hx 17 (by norm_num) _ basis hbasis 49329 16 (by norm_num) (by norm_num)

/-- **Level 2**: dimension 14, offset `x^14`, `k = 3,198`, 16 rows. -/
theorem zook_level2 [CharP E 2] [Algebra (ZMod 2) E] (inst : ark_interop.FieldElement E)
    (hf : LawfulField inst) (x : E) (hx : 21 ≤ (minpoly (ZMod 2) x).natDegree)
    (basis : Slice E) (hbasis : basis.val = (List.range 14).map (fun j => x ^ j)) :
    subspace.Subspace.affine inst basis (x ^ 14) ⦃ r =>
      ∃ s, r = core.result.Result.Ok s ∧
        EncodesRows inst s (fun j => x ^ j) (x ^ 14) 14 3198 16 ⦄ :=
  zook_level inst hf x hx 14 (by norm_num) _ basis hbasis 3198 16 (by norm_num) (by norm_num)

/-- **Level 3**: dimension 11, offset `x^11`, `k = 367`, 17 rows. -/
theorem zook_level3 [CharP E 2] [Algebra (ZMod 2) E] (inst : ark_interop.FieldElement E)
    (hf : LawfulField inst) (x : E) (hx : 21 ≤ (minpoly (ZMod 2) x).natDegree)
    (basis : Slice E) (hbasis : basis.val = (List.range 11).map (fun j => x ^ j)) :
    subspace.Subspace.affine inst basis (x ^ 11) ⦃ r =>
      ∃ s, r = core.result.Result.Ok s ∧
        EncodesRows inst s (fun j => x ^ j) (x ^ 11) 11 367 17 ⦄ :=
  zook_level inst hf x hx 11 (by norm_num) _ basis hbasis 367 17 (by norm_num) (by norm_num)

/-- **The W2 code**: dimension 11, offset `x^11` (the upper half of
dimension 12), `k = 265`, 2 rows. -/
theorem zook_w2 [CharP E 2] [Algebra (ZMod 2) E] (inst : ark_interop.FieldElement E)
    (hf : LawfulField inst) (x : E) (hx : 21 ≤ (minpoly (ZMod 2) x).natDegree)
    (basis : Slice E) (hbasis : basis.val = (List.range 11).map (fun j => x ^ j)) :
    subspace.Subspace.affine inst basis (x ^ 11) ⦃ r =>
      ∃ s, r = core.result.Result.Ok s ∧
        EncodesRows inst s (fun j => x ^ j) (x ^ 11) 11 265 2 ⦄ :=
  zook_level inst hf x hx 11 (by norm_num) _ basis hbasis 265 2 (by norm_num) (by norm_num)

/-- **Level 0, the kept entries.** After `forward_rows` on a level-0 struct,
entry `7·2^17 + j` of row `row` (for `j < 1,179,648`, i.e. the sixteenths
`7..15`) is the encoding of `c row` on the 1,179,648 kept points. -/
theorem level0_kept (β : ℕ → E) (k : ℕ) (c : ℕ → Fin k → E) (out : Slice E)
    (h : ∀ row < 32, ∀ i : Fin (2 ^ 21), fn out (i.val * 32 + row) =
      encode β 21 k (2 ^ 21) (fun y => pt β 0 21 y) (c row) i) :
    ∀ row < 32, ∀ j : Fin 1179648, fn out ((7 * 2 ^ 17 + j.val) * 32 + row) =
      encode β 21 k 1179648 (fun j => pt β 0 21 (7 * 2 ^ 17 + j.val)) (c row) j := by
  intro row hrow j
  rw [← level0_restrict]
  exact h row hrow (keep0 j)

end ark_transforms.refine
