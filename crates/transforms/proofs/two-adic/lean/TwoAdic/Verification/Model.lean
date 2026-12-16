import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Field.GeomSum
import LinearCodes.MCA.RS.Submodule

/-! # The radix-2 transform of `two_adic.rs`, as mathematics

No extracted code here, and no import of the subspace files: this file only
needs Mathlib and z-lean. It follows `TwoAdic::transform` step by step.

* `bitrev n i`: the `n`-bit reversal of `i` (kept incrementally by
  `next_reversed` in Rust). `SwapInv` is the invariant of the swap loop (`swapInv_zero`,
  `swapInv_step`, `swapInv_done`), whose result is `IsBitRevPerm`.
* `IsLayer2 H B tw f g`: one layer of butterflies, `B` blocks of `2 H`
  entries, twiddle `tw j` at offset `j < H`; `(u, v) ↦ (u + v·tw, u − v·tw)`.
* `Stage`: the loop invariant of the layer loop (`stage_zero`, `stage_step`,
  `stage_last`); `layers_eval` composes them (Cooley–Tukey, decimation in
  time): the result is `∑_j c_j ω^(i j)`.
* `forward_eval`, `forward_eq_reedSolomonEncode`: with the coefficients first
  scaled by `shift^j`, the result is the evaluation at `shift · ω^i`, which is
  z-lean's `reedSolomonEncode` on the coset.
* `inverse_eval`, `forward_inverse`: `inverse_rows` (layers with `ω⁻¹`, then
  `· (2^n)⁻¹`, then `· shift⁻¹^j`) inverts the evaluation, in both directions.
* `root_half`, `root_power_eq`, `coset_check_iff`: the facts behind
  `root_power` and the root check of `coset`.
* `point_injective`, `evalCode_minDistance`: the `2^n` points are distinct and
  the code has minimum distance `2^n − k + 1`. -/

namespace ArkTransforms.TwoAdicModel
open LinearCodes
open scoped BigOperators

variable {E : Type} [Field E]

/-! ### Bit reversal and the swap loop -/

/-- The `n`-bit reversal of `i`: bit `0` of `i` goes to bit `n - 1`. Bits of
`i` at or above `n` are ignored. -/
def bitrev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i => 2 ^ n * (i % 2) + bitrev n (i / 2)

theorem bitrev_lt (n i : ℕ) : bitrev n i < 2 ^ n := by
  induction n generalizing i with
  | zero => simp [bitrev]
  | succ n ih =>
    have h1 := ih (i / 2)
    have h2 : i % 2 ≤ 1 := by omega
    have h3 := Nat.mul_le_mul_left (2 ^ n) h2
    simp only [bitrev, pow_succ]
    omega

theorem testBit_bitrev (n i k : ℕ) :
    (bitrev n i).testBit k = (decide (k < n) && i.testBit (n - 1 - k)) := by
  induction n generalizing i k with
  | zero => simp [bitrev]
  | succ n ih =>
    simp only [bitrev]
    rw [Nat.testBit_two_pow_mul_add _ (bitrev_lt n (i / 2))]
    split_ifs with hk
    · rw [ih, Nat.testBit_div_two]
      simp [hk, show k < n + 1 by omega, show n - 1 - k + 1 = n + 1 - 1 - k by omega]
    · rcases Nat.eq_or_lt_of_le (not_lt.mp hk) with h | h
      · subst h
        simp [Nat.testBit_zero]
      · have h2 : i % 2 < 2 ^ (k - n) :=
          lt_of_lt_of_le (Nat.mod_lt _ (by decide))
            (by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (k - n) := Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow h2]
        simp [show ¬ k < n + 1 by omega]

/-- `bitrev n` is an involution on `[0, 2^n)`. -/
theorem bitrev_bitrev (n i : ℕ) (hi : i < 2 ^ n) : bitrev n (bitrev n i) = i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_bitrev, testBit_bitrev]
  by_cases hk : k < n
  · simp [hk, show n - 1 - k < n by omega, show n - 1 - (n - 1 - k) = k by omega]
  · simp only [hk, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (not_lt.mp hk)))).symm

theorem bitrev_even (m q : ℕ) : bitrev (m + 1) (2 * q) = bitrev m q := by
  simp only [bitrev]
  rw [show 2 * q % 2 = 0 by omega, show 2 * q / 2 = q by omega]
  ring

theorem bitrev_odd (m q : ℕ) : bitrev (m + 1) (2 * q + 1) = 2 ^ m + bitrev m q := by
  simp only [bitrev]
  rw [show (2 * q + 1) % 2 = 1 by omega, show (2 * q + 1) / 2 = q by omega]
  ring

/-- `g` is `f` permuted by bit reversal on the indices below `2^n`. -/
def IsBitRevPerm (n : ℕ) (f g : ℕ → E) : Prop :=
  ∀ i < 2 ^ n, g i = f (bitrev n i)

/-- With `n = 0` the transform skips the swap loop: nothing to permute. -/
theorem isBitRevPerm_zero (f : ℕ → E) : IsBitRevPerm 0 f f := by
  intro i hi
  have : i = 0 := by simpa using hi
  subst this
  rfl

/-- The invariant of the swap loop after the indices `i < p` have been
processed: an entry whose index or reversed index is below `p` has been
swapped, the others are untouched. -/
def SwapInv (n : ℕ) (f : ℕ → E) (p : ℕ) (g : ℕ → E) : Prop :=
  ∀ k < 2 ^ n, g k = if min k (bitrev n k) < p then f (bitrev n k) else f k

theorem swapInv_zero (n : ℕ) (f : ℕ → E) : SwapInv n f 0 f := by
  intro k _
  simp

/-- One iteration of the swap loop at index `p`: if `p < bitrev n p`, swap the
entries `p` and `bitrev n p`, else do nothing. -/
theorem swapInv_step (n : ℕ) (f g g' : ℕ → E) (p : ℕ) (hp : p < 2 ^ n)
    (h : SwapInv n f p g)
    (hg' : ∀ k < 2 ^ n, g' k =
      if p < bitrev n p then
        (if k = p then g (bitrev n p) else if k = bitrev n p then g p else g k)
      else g k) :
    SwapInv n f (p + 1) g' := by
  intro k hk
  have hr : bitrev n p < 2 ^ n := bitrev_lt n p
  have hrr : bitrev n (bitrev n p) = p := bitrev_bitrev n p hp
  have key : min k (bitrev n k) = p → k = p ∨ k = bitrev n p := by
    intro hm
    rcases min_choice k (bitrev n k) with h1 | h1
    · left; omega
    · right
      rw [hm] at h1
      rw [h1, bitrev_bitrev n k hk]
  rw [hg' k hk]
  by_cases hpr : p < bitrev n p
  · rw [if_pos hpr]
    by_cases hkp : k = p
    · rw [if_pos hkp, hkp, h _ hr, hrr]
      rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_neg hkp]
      by_cases hkr : k = bitrev n p
      · rw [if_pos hkr, h p hp, hkr, hrr]
        rw [if_neg (by omega), if_pos (by omega)]
      · rw [if_neg hkr, h k hk]
        have hne : min k (bitrev n k) ≠ p := fun hm => (key hm).elim hkp hkr
        by_cases hlt : min k (bitrev n k) < p
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
  · rw [if_neg hpr, h k hk]
    by_cases hlt : min k (bitrev n k) < p
    · rw [if_pos hlt, if_pos (by omega)]
    · rw [if_neg hlt]
      by_cases hm : min k (bitrev n k) = p
      · rw [if_pos (by omega)]
        rcases key hm with h1 | h1
        · have : bitrev n k = k := by
            rw [h1] at hm ⊢
            omega
          rw [this]
        · rw [h1, hrr]
          have : bitrev n p = p := by
            rw [h1, hrr] at hm
            omega
          rw [this]
      · rw [if_neg (by omega)]

/-- After the swap loop has visited every index, the array is permuted. -/
theorem swapInv_done (n : ℕ) (f g : ℕ → E) (h : SwapInv n f (2 ^ n) g) :
    IsBitRevPerm n f g := by
  intro i hi
  rw [h i hi, if_pos (lt_of_le_of_lt (min_le_left _ _) hi)]

/-! ### The butterfly layers -/

/-- `g` is `f` after one layer: in each of the `B` blocks of `2 * H` entries,
the pair `(u, v)` at offsets `j` and `H + j` becomes `(u + v·tw j, u − v·tw j)`
(`t = v.mul(twiddle); *v = u.sub(t); *u = u.add(t)` in Rust). -/
def IsLayer2 (H B : ℕ) (tw : ℕ → E) (f g : ℕ → E) : Prop :=
  ∀ q < B, ∀ j < H,
    g (2 * H * q + j) = f (2 * H * q + j) + f (2 * H * q + H + j) * tw j ∧
    g (2 * H * q + H + j) = f (2 * H * q + j) - f (2 * H * q + H + j) * tw j

/-- A layer on `R` interleaved rows acts on row `r` (the entries `i * R + r`)
as the same layer on one row. -/
theorem IsLayer2.row {H B R r : ℕ} {tw : ℕ → E} {f g : ℕ → E} (hr : r < R)
    (h : IsLayer2 (H * R) B (fun j => tw (j / R)) f g) :
    IsLayer2 H B tw (fun i => f (i * R + r)) (fun i => g (i * R + r)) := by
  intro q hq j hj
  have hR : 0 < R := by omega
  have hjr : j * R + r < H * R := by
    have : (j + 1) * R ≤ H * R := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨h1, h2⟩ := h q hq (j * R + r) hjr
  have hdiv : (j * R + r) / R = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hr, zero_add]
  have e1 : 2 * (H * R) * q + (j * R + r) = (2 * H * q + j) * R + r := by ring
  have e2 : 2 * (H * R) * q + H * R + (j * R + r) = (2 * H * q + H + j) * R + r := by ring
  beta_reduce at h1 h2 ⊢
  rw [e1, e2, hdiv] at h1 h2
  exact ⟨h1, h2⟩

/-- Copy of `ArkTransforms.SubspaceModel.sum_range_two_mul` (Model.lean). -/
theorem sum_range_two_mul' (n : ℕ) (f : ℕ → E) :
    ∑ h ∈ Finset.range (2 * n), f h = ∑ h ∈ Finset.range n, (f (2 * h) + f (2 * h + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

/-- The array after the first `s` layers: block `q` of `2^s` entries holds the
transform of size `2^s` (root `ω^(2^(n-s))`) of the subsequence of `c` with
indices `≡ bitrev (n - s) q (mod 2^(n-s))`. -/
def Stage (n : ℕ) (ω : E) (c : ℕ → E) (s : ℕ) (f : ℕ → E) : Prop :=
  ∀ q < 2 ^ (n - s), ∀ j < 2 ^ s,
    f (2 ^ s * q + j) = ∑ t ∈ Finset.range (2 ^ s),
      c (bitrev (n - s) q + 2 ^ (n - s) * t) * (ω ^ 2 ^ (n - s)) ^ (j * t)

theorem stage_zero (n : ℕ) (ω : E) (c f : ℕ → E) (h : IsBitRevPerm n c f) :
    Stage n ω c 0 f := by
  intro q hq j hj
  have hj0 : j = 0 := by simpa using hj
  subst hj0
  simp only [Nat.sub_zero] at hq ⊢
  simp [h q hq]

theorem stage_last (n : ℕ) (ω : E) (c f : ℕ → E) (h : Stage n ω c n f) (i : ℕ)
    (hi : i < 2 ^ n) :
    f i = ∑ j ∈ Finset.range (2 ^ n), c j * ω ^ (i * j) := by
  have := h 0 (by simp) i hi
  simpa [bitrev] using this

/-- `ω^(2^(n-1)) = -1` for a primitive `2^n`-th root of unity, `n ≥ 1`. -/
theorem root_half (n : ℕ) (ω : E) (hω : IsPrimitiveRoot ω (2 ^ n)) (hn : 0 < n) :
    ω ^ 2 ^ (n - 1) = -1 := by
  have h2 : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  exact (hω.pow (by positivity) h2).eq_neg_one_of_two_right

/-- One layer of the loop: from `Stage s` to `Stage (s + 1)`, with
`H = 2^s`, `B = 2^(n-s-1)` blocks and twiddle `ω^(j · 2^(n-s-1))`
(`table[j * stride]`, `stride = size / (2 · half)`). Only `ω^(2^(n-1)) = -1`
is used, not primitivity. -/
theorem stage_step (n : ℕ) (ω : E) (c f g : ℕ → E) (s : ℕ) (hs : s < n)
    (hneg : ω ^ 2 ^ (n - 1) = -1) (hS : Stage n ω c s f)
    (hL : IsLayer2 (2 ^ s) (2 ^ (n - s - 1)) (fun j => ω ^ (j * 2 ^ (n - s - 1))) f g) :
    Stage n ω c (s + 1) g := by
  set m := n - s - 1 with hmdef
  have hn : n - s = m + 1 := by omega
  have hn' : n - (s + 1) = m := by omega
  obtain ⟨a, hadef⟩ : ∃ a, a = ω ^ 2 ^ m := ⟨_, rfl⟩
  have hA : ω ^ 2 ^ (m + 1) = a ^ 2 := by rw [hadef, pow_succ, pow_mul]
  have haH : a ^ 2 ^ s = -1 := by
    rw [hadef, ← pow_mul, ← pow_add, show m + s = n - 1 by omega, hneg]
  have ha2H : a ^ (2 * 2 ^ s) = 1 := by
    rw [pow_mul, show a ^ 2 = a * a by ring, mul_pow, haH]; norm_num
  have e_even : ∀ j u : ℕ, a ^ (j * (2 * u)) = (a ^ 2) ^ (j * u) := by
    intro j u; rw [← pow_mul]; congr 1; ring
  have e_odd : ∀ j u : ℕ, a ^ (j * (2 * u + 1)) = (a ^ 2) ^ (j * u) * a ^ j := by
    intro j u; rw [← pow_mul, ← pow_add]; congr 1; ring
  have e_even' : ∀ j u : ℕ, a ^ ((2 ^ s + j) * (2 * u)) = (a ^ 2) ^ (j * u) := by
    intro j u
    rw [show (2 ^ s + j) * (2 * u) = 2 * 2 ^ s * u + 2 * (j * u) by ring, pow_add,
      pow_mul a (2 * 2 ^ s), ha2H, one_pow, one_mul, pow_mul]
  have e_odd' : ∀ j u : ℕ, a ^ ((2 ^ s + j) * (2 * u + 1)) = -((a ^ 2) ^ (j * u) * a ^ j) := by
    intro j u
    rw [show (2 ^ s + j) * (2 * u + 1) = 2 * 2 ^ s * u + 2 ^ s + (2 * (j * u) + j) by ring,
      pow_add, pow_add, pow_add, pow_mul a (2 * 2 ^ s), ha2H, one_pow, one_mul, haH, pow_mul]
    ring
  unfold Stage at hS ⊢
  rw [hn] at hS
  intro q hq j' hj'
  rw [hn'] at hq ⊢
  have hq2 : 2 * q < 2 ^ (m + 1) := by rw [pow_succ]; omega
  have hq2' : 2 * q + 1 < 2 ^ (m + 1) := by rw [pow_succ]; omega
  obtain ⟨j, hj, hj'' | hj''⟩ : ∃ j, j < 2 ^ s ∧ (j' = j ∨ j' = 2 ^ s + j) := by
    rcases Nat.lt_or_ge j' (2 ^ s) with h | h
    · exact ⟨j', h, Or.inl rfl⟩
    · refine ⟨j' - 2 ^ s, ?_, Or.inr (by omega)⟩
      rw [pow_succ] at hj'; omega
  all_goals
    subst j'
    have hl := hL q hq j hj
    beta_reduce at hl
    rw [show 2 * 2 ^ s * q + j = 2 ^ s * (2 * q) + j by ring,
      show 2 * 2 ^ s * q + 2 ^ s + j = 2 ^ s * (2 * q + 1) + j by ring,
      hS (2 * q) hq2 j hj, hS (2 * q + 1) hq2' j hj, bitrev_even, bitrev_odd, hA,
      mul_comm j, pow_mul ω, ← hadef, Finset.sum_mul] at hl
    rw [← hadef]
    rw [show 2 ^ (s + 1) = 2 * 2 ^ s by ring, sum_range_two_mul']
  · rw [show 2 * 2 ^ s * q + j = 2 ^ s * (2 * q) + j by ring, hl.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [e_even, e_odd, show bitrev m q + 2 ^ m * (2 * u) = bitrev m q + 2 ^ (m + 1) * u by ring,
      show bitrev m q + 2 ^ m * (2 * u + 1) = 2 ^ m + bitrev m q + 2 ^ (m + 1) * u by ring]
    ring
  · rw [show 2 * 2 ^ s * q + (2 ^ s + j) = 2 ^ s * (2 * q + 1) + j by ring]
    rw [hl.2, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [e_even', e_odd', show bitrev m q + 2 ^ m * (2 * u) = bitrev m q + 2 ^ (m + 1) * u by ring,
      show bitrev m q + 2 ^ m * (2 * u + 1) = 2 ^ m + bitrev m q + 2 ^ (m + 1) * u by ring]
    ring

/-- The layers, under the weakest hypothesis on `ω` they need:
`ω^(2^(n-1)) = -1` when `n ≥ 1` (no hypothesis when `n = 0`). -/
theorem layers_eval_of_neg (n : ℕ) (ω : E) (hneg : 0 < n → ω ^ 2 ^ (n - 1) = -1)
    (c : ℕ → E) (D : ℕ → ℕ → E)
    (h0 : IsBitRevPerm n c (D 0))
    (hstep : ∀ s < n, IsLayer2 (2 ^ s) (2 ^ (n - s - 1)) (fun j => ω ^ (j * 2 ^ (n - s - 1)))
      (D s) (D (s + 1)))
    (i : ℕ) (hi : i < 2 ^ n) :
    D n i = ∑ j ∈ Finset.range (2 ^ n), c j * ω ^ (i * j) := by
  have key : ∀ s ≤ n, Stage n ω c s (D s) := by
    intro s
    induction s with
    | zero => intro _; exact stage_zero n ω c (D 0) h0
    | succ s ih =>
      intro hs
      exact stage_step n ω c (D s) (D (s + 1)) s hs (hneg (by omega)) (ih (by omega))
        (hstep s hs)
  exact stage_last n ω c (D n) (key n le_rfl) i hi

/-- **The transform.** Bit-reversal permutation of `c`, then the layers
`s = 0, …, n - 1` (`half = 2^s`) with twiddles `ω^(j · 2^(n-s-1))`, give
`∑_j c_j ω^(i j)` at every index `i < 2^n`. -/
theorem layers_eval (n : ℕ) (ω : E) (hω : IsPrimitiveRoot ω (2 ^ n))
    (c : ℕ → E) (D : ℕ → ℕ → E)
    (h0 : IsBitRevPerm n c (D 0))
    (hstep : ∀ s < n, IsLayer2 (2 ^ s) (2 ^ (n - s - 1)) (fun j => ω ^ (j * 2 ^ (n - s - 1)))
      (D s) (D (s + 1)))
    (i : ℕ) (hi : i < 2 ^ n) :
    D n i = ∑ j ∈ Finset.range (2 ^ n), c j * ω ^ (i * j) :=
  layers_eval_of_neg n ω (root_half n ω hω) c D h0 hstep i hi

/-! ### Forward: evaluation on the coset -/

/-- **`forward_rows`, one row.** Scaling coefficient `j` by `shift^j`, then the
transform, evaluates the polynomial `∑_j c_j X^j` at `shift · ω^i`. -/
theorem forward_eval (n : ℕ) (ω shift : E) (hω : IsPrimitiveRoot ω (2 ^ n))
    (c : ℕ → E) (D : ℕ → ℕ → E)
    (h0 : IsBitRevPerm n (fun j => c j * shift ^ j) (D 0))
    (hstep : ∀ s < n, IsLayer2 (2 ^ s) (2 ^ (n - s - 1)) (fun j => ω ^ (j * 2 ^ (n - s - 1)))
      (D s) (D (s + 1)))
    (i : ℕ) (hi : i < 2 ^ n) :
    D n i = ∑ j ∈ Finset.range (2 ^ n), c j * (shift * ω ^ i) ^ j := by
  rw [layers_eval n ω hω _ D h0 hstep i hi]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_pow, ← pow_mul]
  ring

/-- z-lean's Reed–Solomon configuration on the coset `shift · <ω>`, in the
order `shift · ω^0, shift · ω^1, …` (`point(i)`), message length `k`. -/
noncomputable abbrev cosetConfig (ω shift : E) (n k : ℕ) : ReedSolomonConfig E where
  messageLength := k
  codeLength := 2 ^ n
  domain := Array.ofFn (fun x : Fin (2 ^ n) => shift * ω ^ (x : ℕ))

theorem cosetConfig_getD (ω shift : E) (n k i : ℕ) (hi : i < 2 ^ n) :
    (cosetConfig ω shift n k).domain.getD i 0 = shift * ω ^ i := by
  simp [cosetConfig, Array.getD, hi]

/-- The coefficient sum over `2^n` entries of a message padded with zeros is
`reedSolomonEncode` on the coset. -/
theorem sum_eq_reedSolomonEncode (n : ℕ) (ω shift : E) (msg : Array E)
    (hk : msg.size ≤ 2 ^ n) (i : ℕ) (hi : i < 2 ^ n) :
    ∑ j ∈ Finset.range (2 ^ n), msg.getD j 0 * (shift * ω ^ i) ^ j =
      (reedSolomonEncode (cosetConfig ω shift n msg.size) msg).getD i 0 := by
  have hsz : i < (cosetConfig ω shift n msg.size).domain.size := by simp [hi]
  have hget := reedSolomonEncode_getD (cosetConfig ω shift n msg.size) msg ⟨i, hsz⟩
  simp only at hget
  rw [hget, cosetConfig_getD ω shift n msg.size i hi, evalPoly_eq_sum_fin]
  have h1 : ∑ j : Fin msg.size, msg[j] * (shift * ω ^ i) ^ (j : ℕ) =
      ∑ j ∈ Finset.range msg.size, msg.getD j 0 * (shift * ω ^ i) ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => msg.getD j 0 * (shift * ω ^ i) ^ j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [Array.getD, j.isLt]
  rw [h1]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr hk) (fun j _ hj => ?_)
  have : ¬ j < msg.size := by simpa using hj
  simp [Array.getD, this]

/-- **`forward_rows` is z-lean's Reed–Solomon encoding** on the coset, for a
message of length `k ≤ 2^n` padded with zeros to `2^n` entries. -/
theorem forward_eq_reedSolomonEncode (n : ℕ) (ω shift : E) (hω : IsPrimitiveRoot ω (2 ^ n))
    (msg : Array E) (hk : msg.size ≤ 2 ^ n) (D : ℕ → ℕ → E)
    (h0 : IsBitRevPerm n (fun j => msg.getD j 0 * shift ^ j) (D 0))
    (hstep : ∀ s < n, IsLayer2 (2 ^ s) (2 ^ (n - s - 1)) (fun j => ω ^ (j * 2 ^ (n - s - 1)))
      (D s) (D (s + 1)))
    (i : ℕ) (hi : i < 2 ^ n) :
    D n i = (reedSolomonEncode (cosetConfig ω shift n msg.size) msg).getD i 0 := by
  rw [forward_eval n ω shift hω (fun j => msg.getD j 0) D h0 hstep i hi,
    sum_eq_reedSolomonEncode n ω shift msg hk i hi]

/-! ### Inverse: interpolation -/

theorem two_pow_ne_zero (n : ℕ) (ω : E) (hω : IsPrimitiveRoot ω (2 ^ n)) :
    (2 : E) ^ n ≠ 0 := by
  haveI : NeZero (2 ^ n) := ⟨by positivity⟩
  have := (hω.neZero').out
  simpa using this

/-- Orthogonality: `∑_{j < 2^n} (ω^k · ω⁻¹^i)^j` is `2^n` if `k = i`, else `0`. -/
theorem sum_root_pow (n : ℕ) (ω : E) (hω : IsPrimitiveRoot ω (2 ^ n)) (i k : ℕ)
    (hi : i < 2 ^ n) (hk : k < 2 ^ n) :
    ∑ j ∈ Finset.range (2 ^ n), (ω ^ k * ω⁻¹ ^ i) ^ j = if k = i then (2 : E) ^ n else 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by positivity)
  split_ifs with h
  · subst h
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hω0)]
    simp
  · have hx1 : ω ^ k * ω⁻¹ ^ i ≠ 1 := by
      intro hx
      rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hω0)] at hx
      exact h (hω.pow_inj hk hi hx)
    have hxN : (ω ^ k * ω⁻¹ ^ i) ^ 2 ^ n = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm i, pow_mul, pow_mul,
        hω.pow_eq_one, inv_pow, hω.pow_eq_one]
      simp
    rw [geom_sum_eq hx1, hxN, sub_self, zero_div]

/-- **`inverse_rows`, one row.** If `w` is the evaluation of `c` on the coset,
then the transform with `ω⁻¹`, times `(2^n)⁻¹`, times `shift⁻¹^i`, gives back
`c_i`. -/
theorem inverse_eval (n : ℕ) (ω shift : E) (hω : IsPrimitiveRoot ω (2 ^ n)) (hshift : shift ≠ 0)
    (c w : ℕ → E) (hw : ∀ i < 2 ^ n, w i = ∑ j ∈ Finset.range (2 ^ n), c j * (shift * ω ^ i) ^ j)
    (D : ℕ → ℕ → E) (h0 : IsBitRevPerm n w (D 0))
    (hstep : ∀ s < n, IsLayer2 (2 ^ s) (2 ^ (n - s - 1)) (fun j => ω⁻¹ ^ (j * 2 ^ (n - s - 1)))
      (D s) (D (s + 1)))
    (i : ℕ) (hi : i < 2 ^ n) :
    D n i * ((2 : E) ^ n)⁻¹ * shift⁻¹ ^ i = c i := by
  rw [layers_eval n ω⁻¹ hω.inv w D h0 hstep i hi]
  have hsum : ∑ j ∈ Finset.range (2 ^ n), w j * ω⁻¹ ^ (i * j) =
      ∑ k ∈ Finset.range (2 ^ n), c k * shift ^ k *
        ∑ j ∈ Finset.range (2 ^ n), (ω ^ k * ω⁻¹ ^ i) ^ j := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [hw j (Finset.mem_range.mp hj)]),
      Finset.sum_congr rfl (fun j _ => Finset.sum_mul _ _ _), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [mul_pow, ← pow_mul]
    ring
  rw [hsum, Finset.sum_congr rfl (fun k hk => by
      rw [sum_root_pow n ω hω i k hi (Finset.mem_range.mp hk)])]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range, hi, if_true]
  rw [inv_pow]
  field_simp [two_pow_ne_zero n ω hω, pow_ne_zero i hshift]

/-- **Interpolation.** The output `c` of `inverse_rows` on any word `w` (with
`2^n` entries) evaluates back to `w` on the coset. -/
theorem forward_inverse (n : ℕ) (ω shift : E) (hω : IsPrimitiveRoot ω (2 ^ n)) (hshift : shift ≠ 0)
    (w : ℕ → E) (D : ℕ → ℕ → E) (h0 : IsBitRevPerm n w (D 0))
    (hstep : ∀ s < n, IsLayer2 (2 ^ s) (2 ^ (n - s - 1)) (fun j => ω⁻¹ ^ (j * 2 ^ (n - s - 1)))
      (D s) (D (s + 1)))
    (i : ℕ) (hi : i < 2 ^ n) :
    ∑ j ∈ Finset.range (2 ^ n), (D n j * ((2 : E) ^ n)⁻¹ * shift⁻¹ ^ j) * (shift * ω ^ i) ^ j =
      w i := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by positivity)
  have hD : ∀ j ∈ Finset.range (2 ^ n), D n j * ((2 : E) ^ n)⁻¹ * shift⁻¹ ^ j * (shift * ω ^ i) ^ j
      = ((2 : E) ^ n)⁻¹ * ∑ k ∈ Finset.range (2 ^ n), w k * (ω ^ i * ω⁻¹ ^ k) ^ j := by
    intro j hj
    rw [layers_eval n ω⁻¹ hω.inv w D h0 hstep j (Finset.mem_range.mp hj), Finset.sum_mul,
      Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hs : shift⁻¹ ^ j * shift ^ j = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hshift)]
    simp only [mul_pow, ← pow_mul]
    linear_combination (w k * ω⁻¹ ^ (j * k) * ((2 : E) ^ n)⁻¹ * ω ^ (i * j)) * hs
  rw [Finset.sum_congr rfl hD, ← Finset.mul_sum, Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun k hk => by
      rw [← Finset.mul_sum, sum_root_pow n ω hω k i (Finset.mem_range.mp hk) hi])]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_range, hi, if_true]
  field_simp [two_pow_ne_zero n ω hω]

/-! ### The root of unity: `root_power` and the check in `coset` -/

/-- `root_power(i)` above `half = 2^(n-1)`: `ω^i = -ω^(i - half)`. -/
theorem root_power_eq (n : ℕ) (ω : E) (hω : IsPrimitiveRoot ω (2 ^ n)) (hn : 0 < n) (i : ℕ)
    (hi : 2 ^ (n - 1) ≤ i) : ω ^ i = -ω ^ (i - 2 ^ (n - 1)) := by
  conv_lhs => rw [show i = 2 ^ (n - 1) + (i - 2 ^ (n - 1)) by omega]
  rw [pow_add, root_half n ω hω hn]
  ring

/-- The check of `coset`: `root^(2^n) = 1`, and `root^(2^(n-1)) ≠ 1` when
`n > 0`, holds exactly for a primitive `2^n`-th root of unity. -/
theorem coset_check_iff (n : ℕ) (ω : E) :
    (ω ^ 2 ^ n = 1 ∧ (n = 0 ∨ ω ^ 2 ^ (n - 1) ≠ 1)) ↔ IsPrimitiveRoot ω (2 ^ n) := by
  cases n with
  | zero => simp [IsPrimitiveRoot.one_right_iff]
  | succ m =>
    simp only [Nat.add_one_ne_zero, false_or, Nat.add_sub_cancel]
    constructor
    · rintro ⟨h1, h2⟩
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime_pow h2 h1)
    · intro hω
      refine ⟨hω.pow_eq_one, hω.pow_ne_one_of_pos_of_lt (by positivity) ?_⟩
      rw [pow_succ]; have : 0 < 2 ^ m := by positivity
      omega

/-! ### The points and the minimum distance -/

/-- The `2^n` points `shift · ω^i` are pairwise distinct. -/
theorem point_injective (n : ℕ) (ω shift : E) (hω : IsPrimitiveRoot ω (2 ^ n)) (hshift : shift ≠ 0)
    {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (h : shift * ω ^ i = shift * ω ^ j) : i = j :=
  hω.pow_inj hi hj (mul_left_cancel₀ hshift h)

theorem cosetConfig_distinct (n k : ℕ) (ω shift : E) (hω : IsPrimitiveRoot ω (2 ^ n))
    (hshift : shift ≠ 0) :
    ∀ i j : Fin (cosetConfig ω shift n k).domain.size, i ≠ j →
      (cosetConfig ω shift n k).domain.getD i.val 0 ≠
        (cosetConfig ω shift n k).domain.getD j.val 0 := by
  intro i j hij
  have hs : (cosetConfig ω shift n k).domain.size = 2 ^ n := by simp [cosetConfig]
  have hi : i.val < 2 ^ n := hs ▸ i.isLt
  have hj : j.val < 2 ^ n := hs ▸ j.isLt
  rw [cosetConfig_getD ω shift n k _ hi, cosetConfig_getD ω shift n k _ hj]
  exact fun h => hij (Fin.ext (point_injective n ω shift hω hshift hi hj h))

/-- The codeword of a message `c` of length `k`: its polynomial evaluated at
the `2^n` points of the coset. -/
def evalCode (n : ℕ) (ω shift : E) {k : ℕ} (c : Fin k → E) : Fin (2 ^ n) → E :=
  fun i => ∑ j : Fin k, c j * (shift * ω ^ (i : ℕ)) ^ (j : ℕ)

theorem evalCode_eq_linearMap (n : ℕ) (ω shift : E) {k : ℕ} (c : Fin k → E) :
    evalCode n ω shift c = reedSolomonLinearMap (cosetConfig ω shift n k) c := by
  funext i
  rw [reedSolomonLinearMap_apply]
  simp only [cosetConfig_getD ω shift n k i.val i.isLt]
  simp [evalCode, funMessagePoly, Polynomial.eval_finset_sum]

/-- A message of length `k` followed by zeros, as the coefficients the
transform reads. -/
def pad {k : ℕ} (c : Fin k → E) : ℕ → E := fun j => if h : j < k then c ⟨j, h⟩ else 0

theorem sum_pad_eq_evalCode (n : ℕ) (ω shift : E) {k : ℕ} (hk : k ≤ 2 ^ n) (c : Fin k → E)
    (i : Fin (2 ^ n)) :
    ∑ j ∈ Finset.range (2 ^ n), pad c j * (shift * ω ^ (i : ℕ)) ^ j = evalCode n ω shift c i := by
  let f : ℕ → E := fun j => pad c j * (shift * ω ^ (i : ℕ)) ^ j
  have h1 : evalCode n ω shift c i = ∑ j ∈ Finset.range k, f j := by
    rw [← Fin.sum_univ_eq_sum_range f k]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [f, pad, j.isLt]
  rw [h1]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr hk) (fun j _ hj => ?_)
  have : ¬ j < k := by simpa using hj
  simp [f, pad, this]

/-- **`forward_rows` computes the codeword** of a message `c` of length
`k ≤ 2^n` (padded with zeros to `2^n` entries). -/
theorem forward_eq_evalCode (n : ℕ) (ω shift : E) (hω : IsPrimitiveRoot ω (2 ^ n))
    {k : ℕ} (hk : k ≤ 2 ^ n) (c : Fin k → E) (D : ℕ → ℕ → E)
    (h0 : IsBitRevPerm n (fun j => pad c j * shift ^ j) (D 0))
    (hstep : ∀ s < n, IsLayer2 (2 ^ s) (2 ^ (n - s - 1)) (fun j => ω ^ (j * 2 ^ (n - s - 1)))
      (D s) (D (s + 1)))
    (i : Fin (2 ^ n)) :
    D n i = evalCode n ω shift c i := by
  rw [forward_eval n ω shift hω (pad c) D h0 hstep i i.isLt, sum_pad_eq_evalCode n ω shift hk]

/-- Two different messages of length `k ≤ 2^n` have codewords differing in at
least `2^n - k + 1` positions. -/
theorem evalCode_hammingDistance_ge [DecidableEq E] (n k : ℕ) (ω shift : E)
    (hω : IsPrimitiveRoot ω (2 ^ n)) (hshift : shift ≠ 0) (hk : k ≤ 2 ^ n)
    (c c' : Fin k → E) (hne : c ≠ c') :
    2 ^ n - k + 1 ≤ hammingDistance (evalCode n ω shift c) (evalCode n ω shift c') := by
  have hsz : (cosetConfig ω shift n k).domain.size = (cosetConfig ω shift n k).codeLength := by
    simp [cosetConfig]
  have hmd := reedSolomonSubmodule_minDist (cosetConfig ω shift n k) hsz
    (cosetConfig_distinct n k ω shift hω hshift)
  have hinj := reedSolomonLinearMap_injective (cosetConfig ω shift n k) hsz
    (cosetConfig_distinct n k ω shift hω hshift) hk
  rw [evalCode_eq_linearMap, evalCode_eq_linearMap, hammingDistance_eq_hammingWeight_sub,
    ← map_sub]
  exact hmd _ ⟨_, rfl⟩ (fun h => hne (sub_eq_zero.mp (hinj (h.trans (map_zero _).symm))))

/-- **Minimum distance.** For `1 ≤ k ≤ 2^n`, the least Hamming distance between
the codewords of two distinct messages of length `k` is `2^n - k + 1`. -/
theorem evalCode_minDistance [DecidableEq E] (n k : ℕ) (ω shift : E)
    (hω : IsPrimitiveRoot ω (2 ^ n)) (hshift : shift ≠ 0) (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ n) :
    IsLeast {d | ∃ c c' : Fin k → E, c ≠ c' ∧
        hammingDistance (evalCode n ω shift c) (evalCode n ω shift c') = d}
      (2 ^ n - k + 1) := by
  refine ⟨?_, ?_⟩
  · have hsz : (cosetConfig ω shift n k).domain.size = (cosetConfig ω shift n k).codeLength := by
      simp [cosetConfig]
    obtain ⟨w, hw, hw0, hwt⟩ := reedSolomonSubmodule_minWeight_attained
      (cosetConfig ω shift n k) hsz (cosetConfig_distinct n k ω shift hω hshift) hk hk1
    obtain ⟨c, rfl⟩ := hw
    refine ⟨c, 0, fun h => hw0 (by rw [h, map_zero]), ?_⟩
    rw [evalCode_eq_linearMap, evalCode_eq_linearMap, map_zero,
      hammingDistance_eq_hammingWeight_sub, sub_zero]
    exact hwt
  · rintro d ⟨c, c', hne, rfl⟩
    exact evalCode_hammingDistance_ge n k ω shift hω hshift hk c c' hne

end ArkTransforms.TwoAdicModel
