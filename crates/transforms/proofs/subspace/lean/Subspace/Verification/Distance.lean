import Subspace.Verification.Model
import LinearCodes.NovelEvaluation
import LinearCodes.MCA.RS.Submodule

/-! # Minimum distance of the code the transform computes, and the radius-0 decoder

No extracted code here. The code is the image of messages `c` of length `k`
under `encode β m k (2^m) pt`, the evaluation on the `2^m` points `pt` of the
affine subspace of the novel-basis polynomial with coefficients `c`
(`forward_rows_encode_message` in `Refine.lean`).

* `pt_injective`: the `2^m` points are pairwise distinct when `W_L(β_L) ≠ 0`
  for every `L < m`.
* `range_encode_eq_reedSolomon`: the code is z-lean's Reed–Solomon submodule
  (`LinearCodes.reedSolomonSubmodule`, monomial basis) on those points.
* `encode_minDistance`: for `1 ≤ k ≤ 2^m` the smallest Hamming distance between
  the encodings of two distinct messages is `2^m - k + 1`, the number
  `ReedSolomon::min_distance` returns (`domain.size() - dimension + 1`).
* `mem_code_iff_high_coeffs_zero`, `encode_truncate`: the pure part of
  `Decoder::decode`. A word is a codeword of dimension `k` iff its interpolated
  coefficients (the unique `c` with `encode β m (2^m) (2^m) pt c = w`,
  `interpolate_existsUnique`) vanish from index `k` on, and then the first `k`
  coefficients encode to the word. -/

namespace ArkTransforms.SubspaceModel
open Polynomial LinearCodes LinearCodes.NovelBasis
open scoped BigOperators

variable {F : Type} [Field F]

section CharTwo
variable [CharP F 2]

/-- Distinct indices below `2^m` give distinct points of the affine subspace,
when `W_L(β_L) ≠ 0` for `L < m`. Apply `Ŵ_L` for the highest bit `L` where the
indices differ: the bits above `L` contribute equally, bit `L` contributes
`Ŵ_L(β_L) = 1` to one side only, the bits below contribute nothing. -/
theorem pt_ne (β : ℕ → F) (offset : F) (m : ℕ)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0) {i j : ℕ}
    (hi : i < 2 ^ m) (hj : j < 2 ^ m) (hij : i ≠ j) :
    pt β offset m i ≠ pt β offset m j := by
  classical
  have hex : ∃ n, ∀ s, n ≤ s → i.testBit s = j.testBit s := ⟨m, fun s hs => by
    have h2 : 2 ^ m ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hi h2),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hj h2)]⟩
  have hn := Nat.find_spec hex
  have hnm : Nat.find hex ≤ m := Nat.find_min' hex (fun s hs => by
    have h2 : 2 ^ m ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hi h2),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hj h2)])
  have hn0 : Nat.find hex ≠ 0 := by
    intro h
    apply hij
    exact Nat.eq_of_testBit_eq (fun s => hn s (by omega))
  set L := Nat.find hex - 1 with hLdef
  have hLm : L < m := by omega
  have habove : ∀ s, L + 1 ≤ s → i.testBit s = j.testBit s := fun s hs => hn s (by omega)
  have hbit : i.testBit L ≠ j.testBit L := by
    intro h
    have hmin := Nat.find_min hex (show L < Nat.find hex by omega)
    apply hmin
    intro s hs
    rcases Nat.lt_or_ge L s with h' | h'
    · exact habove s h'
    · rw [show s = L by omega]; exact h
  intro heq
  have he := congrArg (fun x => (What β L).eval x) heq
  rw [What_eval_pt β offset m L i hLm.le, What_eval_pt β offset m L j hLm.le,
    Finset.sum_eq_sum_Ico_succ_bot hLm, Finset.sum_eq_sum_Ico_succ_bot hLm,
    What_eval_self β L (hind L hLm)] at he
  have htail : ∑ s ∈ Finset.Ico (L + 1) m, (if i.testBit s then (What β L).eval (β s) else 0)
      = ∑ s ∈ Finset.Ico (L + 1) m, (if j.testBit s then (What β L).eval (β s) else 0) :=
    Finset.sum_congr rfl (fun s hs => by rw [habove s (Finset.mem_Ico.mp hs).1])
  rw [htail] at he
  have he' := add_right_cancel (add_left_cancel he)
  cases hbi : i.testBit L <;> cases hbj : j.testBit L <;> simp_all

/-- The `2^m` points of the affine subspace, as an embedding. -/
def ptEmb (β : ℕ → F) (offset : F) (m : ℕ)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0) : Fin (2 ^ m) ↪ F :=
  ⟨fun x => pt β offset m x, fun x y h => by
    by_contra hne
    exact pt_ne β offset m hind x.isLt y.isLt (fun h' => hne (Fin.ext h')) h⟩

theorem pt_injective (β : ℕ → F) (offset : F) (m : ℕ)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0) :
    Function.Injective (fun x : Fin (2 ^ m) => pt β offset m x) :=
  (ptEmb β offset m hind).injective

end CharTwo

/-- z-lean's Reed–Solomon configuration on the `2^m` points of the affine
subspace, with message length `k`. -/
noncomputable abbrev rsConfig (β : ℕ → F) (offset : F) (m k : ℕ) : ReedSolomonConfig F where
  messageLength := k
  codeLength := 2 ^ m
  domain := Array.ofFn (fun x : Fin (2 ^ m) => pt β offset m x)

theorem rsConfig_getD (β : ℕ → F) (offset : F) (m k : ℕ) (x : Fin (2 ^ m)) :
    (rsConfig β offset m k).domain.getD x.val 0 = pt β offset m x := by
  simp [rsConfig, Array.getD, x.isLt]

theorem funMessagePoly_degree_lt {k : ℕ} (c : Fin k → F) :
    (funMessagePoly c).degree < k := by
  unfold funMessagePoly
  exact degree_sum_fin_lt _

theorem funMessagePoly_of_coeff {k : ℕ} (p : F[X]) (hp : p.degree < k) :
    funMessagePoly (fun i : Fin k => p.coeff i) = p := by
  ext n
  by_cases hn : n < k
  · exact funMessagePoly_coeff (fun i : Fin k => p.coeff i) ⟨n, hn⟩
  · rw [funMessagePoly_coeff_of_le _ n (by omega)]
    symm
    exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hp (by exact_mod_cast (by omega : k ≤ n)))

section CharTwo
variable [CharP F 2]

/-- The code the transform computes is z-lean's Reed–Solomon code of
dimension `k` on the points of the affine subspace. -/
theorem range_encode_eq_reedSolomon (β : ℕ → F) (offset : F) (m k : ℕ) (hk : k ≤ 2 ^ m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0) (w : Fin (2 ^ m) → F) :
    w ∈ Set.range (encode β m k (2 ^ m) (fun x => pt β offset m x)) ↔
      w ∈ reedSolomonSubmodule (rsConfig β offset m k) := by
  rw [mem_encoder_image β hk hind]
  refine Iff.trans ?_ (mem_reedSolomonSubmodule_iff (rsConfig β offset m k) w).symm
  constructor
  · rintro ⟨p, hp, hw⟩
    refine ⟨fun i : Fin k => p.coeff i, fun x => ?_⟩
    rw [funMessagePoly_of_coeff p hp, rsConfig_getD]
    exact (hw x).symm
  · rintro ⟨c, hc⟩
    refine ⟨funMessagePoly c, funMessagePoly_degree_lt c, fun x => ?_⟩
    rw [hc x, rsConfig_getD]

theorem rsConfig_distinct (β : ℕ → F) (offset : F) (m k : ℕ)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0) :
    ∀ i j : Fin (rsConfig β offset m k).domain.size, i ≠ j →
      (rsConfig β offset m k).domain.getD i.val 0 ≠
        (rsConfig β offset m k).domain.getD j.val 0 := by
  intro i j hij
  have hs : (rsConfig β offset m k).domain.size = 2 ^ m := by simp [rsConfig]
  have hi : i.val < 2 ^ m := hs ▸ i.isLt
  have hj : j.val < 2 ^ m := hs ▸ j.isLt
  rw [rsConfig_getD β offset m k ⟨i.val, hi⟩, rsConfig_getD β offset m k ⟨j.val, hj⟩]
  exact pt_ne β offset m hind hi hj (fun h => hij (Fin.ext h))

/-- Two different codewords differ in at least `2^m - k + 1` positions. -/
theorem encode_hammingDistance_ge [DecidableEq F] (β : ℕ → F) (offset : F) (m k : ℕ) (hk : k ≤ 2 ^ m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0) (c c' : Fin k → F)
    (hne : encode β m k (2 ^ m) (fun x => pt β offset m x) c ≠
      encode β m k (2 ^ m) (fun x => pt β offset m x) c') :
    2 ^ m - k + 1 ≤ hammingDistance (encode β m k (2 ^ m) (fun x => pt β offset m x) c)
      (encode β m k (2 ^ m) (fun x => pt β offset m x) c') := by
  have hmd := reedSolomonSubmodule_minDist (rsConfig β offset m k) (by simp [rsConfig])
    (rsConfig_distinct β offset m k hind)
  have hmem : ∀ d : Fin k → F, encode β m k (2 ^ m) (fun x => pt β offset m x) d ∈
      reedSolomonSubmodule (rsConfig β offset m k) := by
    intro d
    exact (range_encode_eq_reedSolomon β offset m k hk hind _).mp ⟨d, rfl⟩
  rw [hammingDistance_eq_hammingWeight_sub]
  exact hmd _ (Submodule.sub_mem _ (hmem c) (hmem c')) (sub_ne_zero.mpr hne)

/-- The same for two different messages: the encoding is injective. -/
theorem encode_hammingDistance_ge_of_ne [DecidableEq F] (β : ℕ → F) (offset : F) (m k : ℕ) (hk : k ≤ 2 ^ m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0) (c c' : Fin k → F) (hne : c ≠ c') :
    2 ^ m - k + 1 ≤ hammingDistance (encode β m k (2 ^ m) (fun x => pt β offset m x) c)
      (encode β m k (2 ^ m) (fun x => pt β offset m x) c') :=
  encode_hammingDistance_ge β offset m k hk hind c c' (fun h =>
    hne (encoder_injective β hk hind (ptEmb β offset m hind) hk h))

/-- **Minimum distance.** For `1 ≤ k ≤ 2^m`, the least Hamming distance between
the encodings of two distinct messages of length `k` is `2^m - k + 1`. -/
theorem encode_minDistance [DecidableEq F] (β : ℕ → F) (offset : F) (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0) :
    IsLeast {d | ∃ c c' : Fin k → F, c ≠ c' ∧
        hammingDistance (encode β m k (2 ^ m) (fun x => pt β offset m x) c)
          (encode β m k (2 ^ m) (fun x => pt β offset m x) c') = d}
      (2 ^ m - k + 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw, hw0, hwt⟩ := reedSolomonSubmodule_minWeight_attained
      (rsConfig β offset m k) (by simp [rsConfig]) (rsConfig_distinct β offset m k hind) hk hk1
    have hw' : w ∈ Set.range (encode β m k (2 ^ m) (fun x => pt β offset m x)) :=
      (range_encode_eq_reedSolomon β offset m k hk hind w).mpr hw
    obtain ⟨c, rfl⟩ := hw'
    have h0 : encode β m k (2 ^ m) (fun x => pt β offset m x) (fun _ => 0) = 0 :=
      funext fun x => encode_zero β m k (2 ^ m) _ x
    refine ⟨c, fun _ => 0, fun h => hw0 (h ▸ h0), ?_⟩
    rw [h0, hammingDistance_eq_hammingWeight_sub, sub_zero]
    exact hwt
  · rintro d ⟨c, c', hne, rfl⟩
    exact encode_hammingDistance_ge_of_ne β offset m k hk hind c c' hne

/-! ### The radius-0 decoder, pure part -/

/-- A message of length `k ≤ 2^m` followed by zeros. -/
def extendMsg {k n : ℕ} (c : Fin k → F) : Fin n → F :=
  fun i => if h : i.val < k then c ⟨i.val, h⟩ else 0

/-- The first `k` coefficients. -/
def truncateMsg {k n : ℕ} (hk : k ≤ n) (c : Fin n → F) : Fin k → F :=
  fun i => c ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

omit [CharP F 2] in
/-- Padding a message with zeros does not change its encoding. -/
theorem encode_extendMsg (β : ℕ → F) (m k n D : ℕ) (dom : Fin D → F) (hk : k ≤ n)
    (c : Fin k → F) :
    encode β m n D dom (extendMsg c) = encode β m k D dom c := by
  funext x
  let f : ℕ → F := fun i => (if h : i < k then c ⟨i, h⟩ else 0) * (basis β m i).eval (dom x)
  calc encode β m n D dom (extendMsg c) x
      = ∑ i : Fin n, f i := rfl
    _ = ∑ i ∈ Finset.range n, f i := Fin.sum_univ_eq_sum_range f n
    _ = ∑ i ∈ Finset.range k, f i := by
        symm
        refine Finset.sum_subset (Finset.range_subset_range.mpr hk) (fun i _ hi => ?_)
        have : ¬ i < k := by simpa using hi
        simp [f, this]
    _ = ∑ i : Fin k, f i := (Fin.sum_univ_eq_sum_range f k).symm
    _ = encode β m k D dom c x := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [f, i.isLt]

/-- Interpolation: every word of length `2^m` has exactly one coefficient
vector of length `2^m` (the output of the inverse transform). -/
theorem interpolate_existsUnique (β : ℕ → F) (offset : F) (m : ℕ)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0) (w : Fin (2 ^ m) → F) :
    ∃! c : Fin (2 ^ m) → F, encode β m (2 ^ m) (2 ^ m) (fun x => pt β offset m x) c = w := by
  obtain ⟨c, hc⟩ := prefix_evaluation_surjective β m (2 ^ m) (2 ^ m) le_rfl le_rfl hind
    (fun x => pt β offset m x) (pt_injective β offset m hind) w
  exact ⟨c, hc, fun c' hc' =>
    encoder_injective β le_rfl hind (ptEmb β offset m hind) le_rfl (hc'.trans hc.symm)⟩

/-- **Decoder acceptance.** If `c` is the interpolation of the word `w` (the
coefficients `inverse_rows` should return), then `w` is a codeword of
dimension `k` iff `c` vanishes from index `k` on. -/
theorem mem_code_iff_high_coeffs_zero (β : ℕ → F) (offset : F) (m k : ℕ) (hk : k ≤ 2 ^ m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0) (c w : Fin (2 ^ m) → F)
    (hw : encode β m (2 ^ m) (2 ^ m) (fun x => pt β offset m x) c = w) :
    w ∈ Set.range (encode β m k (2 ^ m) (fun x => pt β offset m x)) ↔
      ∀ i : Fin (2 ^ m), k ≤ i.val → c i = 0 := by
  constructor
  · rintro ⟨c', rfl⟩ i hi
    rw [← encode_extendMsg β m k (2 ^ m) (2 ^ m) _ hk c'] at hw
    have := encoder_injective β le_rfl hind (ptEmb β offset m hind) le_rfl hw
    rw [this]
    simp [extendMsg, show ¬ i.val < k by omega]
  · intro hhi
    refine ⟨truncateMsg hk c, ?_⟩
    rw [← encode_extendMsg β m k (2 ^ m) (2 ^ m) _ hk, ← hw]
    congr 1
    funext i
    unfold extendMsg truncateMsg
    split
    · rfl
    · exact (hhi i (by omega)).symm

/-- **Decoder output.** When the interpolation `c` of `w` vanishes from `k` on,
its first `k` entries (what `decode` returns after `truncate`) encode to `w`,
and they are the only message of length `k` that does. -/
theorem encode_truncate (β : ℕ → F) (offset : F) (m k : ℕ) (hk : k ≤ 2 ^ m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0) (c w : Fin (2 ^ m) → F)
    (hw : encode β m (2 ^ m) (2 ^ m) (fun x => pt β offset m x) c = w)
    (hhi : ∀ i : Fin (2 ^ m), k ≤ i.val → c i = 0) :
    encode β m k (2 ^ m) (fun x => pt β offset m x) (truncateMsg hk c) = w ∧
      ∀ c' : Fin k → F, encode β m k (2 ^ m) (fun x => pt β offset m x) c' = w →
        c' = truncateMsg hk c := by
  have hext : extendMsg (n := 2 ^ m) (truncateMsg hk c) = c := by
    funext i
    unfold extendMsg truncateMsg
    split
    · rfl
    · exact (hhi i (by omega)).symm
  have h1 : encode β m k (2 ^ m) (fun x => pt β offset m x) (truncateMsg hk c) = w := by
    rw [← encode_extendMsg β m k (2 ^ m) (2 ^ m) _ hk, hext, hw]
  exact ⟨h1, fun c' hc' => encoder_injective β hk hind (ptEmb β offset m hind) hk
    (hc'.trans h1.symm)⟩

end CharTwo
end ArkTransforms.SubspaceModel
