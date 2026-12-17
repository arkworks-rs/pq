import TwoAdic.Verification.Scale
import TwoAdic.Verification.Model
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The bit-reversal permutation

`next_reversed(j, 2^n)` with `j = bitrev n i` returns `bitrev n (i + 1)` when
`i + 1 < 2^n` (`next_reversed_spec`); the swap loop exchanges entries `i` and
`j` of every row (`swap_spec`); and `bit_reverse(2^n, rows, data)` permutes
every row by bit reversal (`bit_reverse_spec`, the model's `IsBitRevPerm`,
through its loop invariant `SwapInv`). -/

namespace ark_transforms.refine
open ArkTransforms.TwoAdicModel

variable {E : Type} [Field E]

/-- Row `k` of a buffer with `R` rows: its entry `x` is at `x * R + k`. -/
def row (d : Slice E) (R k : ℕ) : ℕ → E := fun x => fn d (x * R + k)

/-- The invariant of the loop of `next_reversed` for `j = bitrev n i`: either
the bits above `bit = 2^m` are settled and `j` is the reversal of `i'` on
`m + 1` bits, or every bit was cleared (then `i` was the last index). -/
def NRInv (n i j bit : ℕ) : Prop :=
  (∃ m i', m < n ∧ bit = 2 ^ m ∧ i' < 2 ^ (m + 1) ∧ j = bitrev (m + 1) i' ∧
    (i' + 1 < 2 ^ (m + 1) → bitrev (m + 1) (i' + 1) = bitrev n (i + 1)) ∧
    (¬ i' + 1 < 2 ^ (m + 1) → ¬ i + 1 < 2 ^ n)) ∨
  (bit = 0 ∧ j = 0 ∧ ¬ i + 1 < 2 ^ n)

theorem testBit_bitrev_top (m i : ℕ) : (bitrev (m + 1) i).testBit m = i.testBit 0 := by
  rw [testBit_bitrev]
  simp [show m + 1 - 1 - m = 0 by omega]

theorem next_reversed_loop_spec (n i : ℕ) (hn : n < System.Platform.numBits)
    (j bit : Std.Usize) (h : NRInv n i j.val bit.val) :
    two_adic.next_reversed_loop j bit ⦃ r =>
      r.1.val + r.2.val < 2 ^ n ∧ (i + 1 < 2 ^ n → r.1.val + r.2.val = bitrev n (i + 1)) ⦄ := by
  unfold two_adic.next_reversed_loop
  apply loop.spec_decr_nat (fun p : Std.Usize × Std.Usize => p.2.val)
    (fun p => NRInv n i p.1.val p.2.val)
  · rintro ⟨j, bit⟩ hinv
    simp only at hinv
    unfold two_adic.next_reversed_loop.body
    step as ⟨ a, ha1, ha2 ⟩
    rcases hinv with ⟨m, i', hm, hbit, hi', hj, hT, hlast⟩ | ⟨hbit, hj, hlast⟩
    · obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' i'
      · -- `i'` even: bit `m` of `j` is clear, the loop stops.
        subst hq
        rw [bitrev_even] at hj
        have hlt : bitrev m q < 2 ^ m := bitrev_lt m q
        have haz : a.val = 0 := by
          rw [ha1, UScalar.val_and, hj, hbit, Nat.and_two_pow, Nat.testBit_lt_two_pow hlt]
          simp
        have : (a != 0#usize) = false := by
          simp only [bne_eq_false_iff_eq]; scalar_tac
        rw [this]
        simp only [Bool.false_eq_true, if_false, WP.spec_ok]
        have hodd : bitrev (m + 1) (2 * q + 1) = 2 ^ m + bitrev m q := bitrev_odd m q
        have hsum : j.val + bit.val = bitrev (m + 1) (2 * q + 1) := by
          rw [hodd, hj, hbit]; ring
        refine ⟨?_, fun hi => ?_⟩
        · rw [hsum]
          exact lt_of_lt_of_le (bitrev_lt _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))
        · rw [hsum]
          exact hT (by omega)
      · -- `i'` odd: bit `m` of `j` is set; clear it and go down one bit.
        subst hq
        rw [bitrev_odd] at hj
        have hlt : bitrev m q < 2 ^ m := bitrev_lt m q
        have hav : a.val = 2 ^ m := by
          rw [ha1, UScalar.val_and, hj, hbit, Nat.and_two_pow, Nat.testBit_two_pow_add_eq,
            Nat.testBit_lt_two_pow hlt]
          simp
        have : (a != 0#usize) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro e
          have : a.val = 0 := by rw [e]; rfl
          have : 0 < 2 ^ m := by positivity
          omega
        rw [this]
        simp only [if_true]
        step as ⟨ j1, hj1 ⟩
        step as ⟨ bit1, hb1 ⟩
        have hb1v : bit1.val = 2 ^ m / 2 := by
          rw [hb1, hbit]; simp [Nat.shiftRight_eq_div_pow]
        refine ⟨?_, by rw [hb1v, hbit]; exact Nat.div_lt_self (by positivity) (by norm_num)⟩
        rcases Nat.eq_zero_or_pos m with hm0 | hm0
        · subst hm0
          right
          refine ⟨by rw [hb1v]; norm_num, ?_, ?_⟩
          · rw [hj1, hj, hbit]; simp [bitrev]
          · apply hlast; simp at hi' ⊢; try omega
        · left
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          refine ⟨m', q, by omega, by rw [hb1v, pow_succ]; simp, ?_, ?_, ?_, ?_⟩
          · rw [pow_succ] at hi' ⊢; rw [pow_succ] at hi'; omega
          · rw [hj1, hj, hbit]; omega
          · intro hq1
            rw [← hT (by rw [pow_succ] at hq1 ⊢; omega),
              show 2 * q + 1 + 1 = 2 * (q + 1) by ring, bitrev_even]
          · intro hq1
            apply hlast
            rw [pow_succ] at hq1 ⊢; omega
    · -- every bit cleared: `bit = 0`, the loop stops.
      have haz : a.val = 0 := by rw [ha1, UScalar.val_and, hbit]; simp
      have : (a != 0#usize) = false := by
        simp only [bne_eq_false_iff_eq]; scalar_tac
      rw [this]
      simp only [Bool.false_eq_true, if_false, WP.spec_ok]
      refine ⟨by rw [hj, hbit]; positivity, fun hi => absurd hi hlast⟩
  · exact h

/-- **`next_reversed`**: from `j = bitrev n i` it returns `bitrev n (i + 1)`
when `i + 1 < 2^n`, and some value below `2^n` for the last index. -/
theorem next_reversed_spec (n i : ℕ) (hn : n < System.Platform.numBits) (hi : i < 2 ^ n)
    (j size : Std.Usize) (hj : j.val = bitrev n i) (hsize : size.val = 2 ^ n) :
    two_adic.next_reversed j size ⦃ r =>
      r.val < 2 ^ n ∧ (i + 1 < 2 ^ n → r.val = bitrev n (i + 1)) ⦄ := by
  unfold two_adic.next_reversed
  step as ⟨ bit, hb ⟩
  case h_fail_2 => have := numBits_ge; simp; omega
  have hbv : bit.val = 2 ^ n / 2 := by
    rw [hb, hsize]; simp [Nat.shiftRight_eq_div_pow]
  have hinv : NRInv n i j.val bit.val := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      right
      refine ⟨by rw [hbv]; norm_num, by rw [hj]; rfl, by simp⟩
    · left
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact ⟨m, i, by omega, by rw [hbv, pow_succ]; simp, hi, hj, fun _ => rfl, id⟩
  step with next_reversed_loop_spec n i hn j bit hinv as ⟨ j1, bit1, hr1, hr2 ⟩
  have hmax := pow_le_max hn
  step as ⟨ s, hs ⟩
  rw [hs]
  exact ⟨hr1, hr2⟩

/-- The swap loop exchanges entries `i` and `j` of every row. -/
theorem swap_spec (rows : Std.Usize) (data0 : Slice E) (j i : Std.Usize) (N : ℕ)
    (hlen : data0.val.length = N * rows.val) (hi : i.val < N) (hj : j.val < N)
    (hij : i.val ≠ j.val) :
    two_adic.bit_reverse_loop0_loop0 rows data0 j i 0#usize ⦃ r =>
      r.val.length = data0.val.length ∧
      ∀ x < N, ∀ k < rows.val, fn r (x * rows.val + k) =
        if x = i.val then fn data0 (j.val * rows.val + k)
        else if x = j.val then fn data0 (i.val * rows.val + k)
        else fn data0 (x * rows.val + k) ⦄ := by
  unfold two_adic.bit_reverse_loop0_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => rows.val - p.2.val)
    (fun p => p.2.val ≤ rows.val ∧ p.1.val.length = data0.val.length ∧
      ∀ x < N, ∀ k < rows.val, fn p.1 (x * rows.val + k) =
        if k < p.2.val then
          (if x = i.val then fn data0 (j.val * rows.val + k)
          else if x = j.val then fn data0 (i.val * rows.val + k)
          else fn data0 (x * rows.val + k))
        else fn data0 (x * rows.val + k))
  · rintro ⟨d, r⟩ ⟨hr, hdl, hd⟩
    simp only at hr hdl hd
    unfold two_adic.bit_reverse_loop0_loop0.body
    simp only []
    by_cases hlt : r < rows
    · rw [if_pos hlt]
      have hrv : r.val < rows.val := by scalar_tac
      have hiR := idx_lt hi hrv
      have hjR := idx_lt hj hrv
      step as ⟨ i1, hi1 ⟩
      step as ⟨ i2, hi2 ⟩
      step as ⟨ a, ha1, ha ⟩
      step as ⟨ i3, hi3 ⟩
      step as ⟨ i4, hi4 ⟩
      step as ⟨ b, hb1, hb ⟩
      step as ⟨ i5, hi5 ⟩
      step as ⟨ d1, hd11, hd1 ⟩
      step as ⟨ i6, hi6 ⟩
      step as ⟨ s, hs1, hs ⟩
      step as ⟨ r1, hr1 ⟩
      have e2 : i2.val = i.val * rows.val + r.val := by scalar_tac
      have e4 : i4.val = j.val * rows.val + r.val := by scalar_tac
      have e5 : i5.val = i.val * rows.val + r.val := by scalar_tac
      have e6 : i6.val = j.val * rows.val + r.val := by scalar_tac
      have hav : a = fn data0 (i.val * rows.val + r.val) := by
        rw [ha, fn_eq d _ (by scalar_tac), e2, hd _ hi _ hrv, if_neg (lt_irrefl _)]
      have hbv : b = fn data0 (j.val * rows.val + r.val) := by
        rw [hb, fn_eq d _ (by scalar_tac), e4, hd _ hj _ hrv, if_neg (lt_irrefl _)]
      refine ⟨by scalar_tac, by rw [hs, hd1]; simp [hdl], ?_, by scalar_tac⟩
      intro x hx k hk
      have hxR := idx_lt hx hk
      rw [hs, fn_set _ _ _ _ (by rw [hd1]; simp; scalar_tac), hd1,
        fn_set _ _ _ _ (by scalar_tac), e5, e6]
      by_cases h1 : x * rows.val + k = j.val * rows.val + r.val
      · obtain ⟨rfl, rfl⟩ := idx_inj hk hrv h1
        rw [if_pos rfl, hav, if_pos (by scalar_tac : r.val < r1.val), if_neg (Ne.symm hij),
          if_pos rfl]
      · rw [if_neg h1]
        by_cases h2 : x * rows.val + k = i.val * rows.val + r.val
        · obtain ⟨rfl, rfl⟩ := idx_inj hk hrv h2
          rw [if_pos rfl, hbv, if_pos (by scalar_tac : r.val < r1.val), if_pos rfl]
        · rw [if_neg h2, hd x hx k hk]
          by_cases hkr : k < r.val
          · rw [if_pos hkr, if_pos (by scalar_tac : k < r1.val)]
          · rw [if_neg hkr]
            by_cases hk1 : k < r1.val
            · have hk' : k = r.val := by scalar_tac
              subst hk'
              have hxi : x ≠ i.val := fun e => h2 (by rw [e])
              have hxj : x ≠ j.val := fun e => h1 (by rw [e])
              rw [if_pos hk1, if_neg hxi, if_neg hxj]
            · rw [if_neg hk1]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      refine ⟨hdl, fun x hx k hk => ?_⟩
      rw [hd x hx k hk, if_pos (by scalar_tac)]
  · refine ⟨by scalar_tac, rfl, fun x hx k hk => ?_⟩
    rw [if_neg]
    simp

theorem bitrev_zero_right (n : ℕ) : bitrev n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitrev, ih]

/-- **`bit_reverse(2^n, rows, data)`**: every row is permuted by bit reversal
(`IsBitRevPerm` of the model). -/
theorem bit_reverse_spec (c : core.marker.Copy E) (n : ℕ) (hn : n < System.Platform.numBits)
    (size rows : Std.Usize) (data : Slice E) (hsize : size.val = 2 ^ n)
    (hlen : data.val.length = 2 ^ n * rows.val) :
    two_adic.bit_reverse c size rows data ⦃ r =>
      r.val.length = data.val.length ∧
      ∀ k < rows.val, IsBitRevPerm n (row data rows.val k) (row r rows.val k) ⦄ := by
  unfold two_adic.bit_reverse two_adic.bit_reverse_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize × Std.Usize => 2 ^ n - p.2.2.val)
    (fun p => p.2.2.val ≤ 2 ^ n ∧ (p.2.2.val < 2 ^ n → p.2.1.val = bitrev n p.2.2.val) ∧
      p.1.val.length = data.val.length ∧
      ∀ k < rows.val, SwapInv n (row data rows.val k) p.2.2.val (row p.1 rows.val k))
  · rintro ⟨d, j, i⟩ ⟨hi, hj, hdl, hinv⟩
    simp only at hi hj hdl hinv
    unfold two_adic.bit_reverse_loop0.body
    simp only []
    by_cases hlt : i < size
    · rw [if_pos hlt]
      have hiv : i.val < 2 ^ n := by scalar_tac
      have hjv := hj hiv
      have hjlt : j.val < 2 ^ n := by rw [hjv]; exact bitrev_lt n i.val
      by_cases hij : i < j
      · rw [if_pos hij]
        step with swap_spec rows d j i (2 ^ n) (by rw [hdl, hlen]) hiv hjlt (by scalar_tac)
          as ⟨ d1, hd1l, hd1 ⟩
        step with next_reversed_spec n i.val hn hiv j size hjv hsize as ⟨ j1, hj1a, hj1b ⟩
        step as ⟨ i1, hi1 ⟩
        refine ⟨by scalar_tac, fun h => by rw [hi1]; exact hj1b (by scalar_tac), hd1l.trans hdl,
          fun k hk => ?_, by scalar_tac⟩
        rw [hi1]
        apply swapInv_step n _ (row d rows.val k) _ i.val hiv (hinv k hk)
        intro x hx
        rw [if_pos (by rw [← hjv]; scalar_tac)]
        simp only [row]
        rw [hd1 x hx k hk, hjv]
      · rw [if_neg hij]
        step with next_reversed_spec n i.val hn hiv j size hjv hsize as ⟨ j1, hj1a, hj1b ⟩
        step as ⟨ i1, hi1 ⟩
        refine ⟨by scalar_tac, fun h => by rw [hi1]; exact hj1b (by scalar_tac), hdl,
          fun k hk => ?_, by scalar_tac⟩
        rw [hi1]
        apply swapInv_step n _ (row d rows.val k) _ i.val hiv (hinv k hk)
        intro x hx
        rw [if_neg (by rw [← hjv]; scalar_tac)]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : i.val = 2 ^ n := by scalar_tac
      exact ⟨hdl, fun k hk => swapInv_done n _ _ (by rw [← this]; exact hinv k hk)⟩
  · refine ⟨by simp, fun _ => by simp [bitrev_zero_right], rfl, fun k hk => swapInv_zero n _⟩

end ark_transforms.refine
