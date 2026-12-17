import TwoAdic.Verification.Scale
import TwoAdic.Verification.Model
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The bit-reversal permutation

`reverse_bits_u64` reverses the 64 bits of its argument
(`reverse_bits_u64_spec`, through `BitVec.reverse`), so shifting its result
right by `64 - n` gives `bitrev n i` for `i < 2^n` (`reversed_index`); the
swap loop exchanges entries `i` and `j` of every row (`swap_spec`); and
`bit_reverse(n, 2^n, rows, data)` permutes every row by bit reversal
(`bit_reverse_spec`, the model's `IsBitRevPerm`, through its loop invariant
`SwapInv`). -/

namespace ark_transforms.refine
open ArkTransforms.TwoAdicModel

variable {E : Type} [Field E]

/-- Row `k` of a buffer with `R` rows: its entry `x` is at `x * R + k`. -/
def row (d : Slice E) (R k : ℕ) : ℕ → E := fun x => fn d (x * R + k)

/-- The shift-and-mask reversal of `reverse_bits_u64`, on bit vectors. -/
def swar (x : BitVec 64) : BitVec 64 :=
  let x := ((x >>> 1) &&& 0x5555555555555555#64) ||| ((x &&& 0x5555555555555555#64) <<< 1)
  let x := ((x >>> 2) &&& 0x3333333333333333#64) ||| ((x &&& 0x3333333333333333#64) <<< 2)
  let x := ((x >>> 4) &&& 0x0F0F0F0F0F0F0F0F#64) ||| ((x &&& 0x0F0F0F0F0F0F0F0F#64) <<< 4)
  let x := ((x >>> 8) &&& 0x00FF00FF00FF00FF#64) ||| ((x &&& 0x00FF00FF00FF00FF#64) <<< 8)
  let x := ((x >>> 16) &&& 0x0000FFFF0000FFFF#64) ||| ((x &&& 0x0000FFFF0000FFFF#64) <<< 16)
  (x >>> 32) ||| (x <<< 32)

/-- Bit `k` of `swar x` is bit `63 - k` of `x`: checked for each of the 64
bits by `simp`, so the kernel checks it (no `bv_decide`, which would add
axioms). -/
theorem swar_getLsbD (x : BitVec 64) (k : ℕ) (hk : k < 64) :
    (swar x).getLsbD k = x.getLsbD (63 - k) := by
  interval_cases k <;>
    simp [swar, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit]

/-- The six swaps reverse the bits. -/
theorem swar_eq_reverse (x : BitVec 64) : swar x = x.reverse := by
  ext k hk
  rw [BitVec.getElem_reverse, BitVec.getMsbD_eq_getLsbD, ← BitVec.getLsbD_eq_getElem,
    swar_getLsbD x k hk]
  simp [hk]

/-- **`reverse_bits_u64`** reverses the 64 bits of its argument. -/
theorem reverse_bits_u64_spec (x : Std.U64) :
    two_adic.reverse_bits_u64 x ⦃ r => r.bv = x.bv.reverse ⦄ := by
  unfold two_adic.reverse_bits_u64
  step*
  rw [← swar_eq_reverse]
  simp_all [swar]

/-- Bit reversal on 64 bits, then a shift right by `64 - n`, is `bitrev n`
on `[0, 2^n)`. -/
theorem reversed_index (n i : ℕ) (hn : 0 < n) (hn64 : n ≤ 64) (hi : i < 2 ^ n) :
    (BitVec.ofNat 64 i).reverse.toNat >>> (64 - n) = bitrev n i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, BitVec.testBit_toNat, BitVec.getLsbD_reverse,
    BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_ofNat, testBit_bitrev]
  by_cases hk : k < n
  · simp only [show 64 - n + k < 64 by omega, decide_true, Bool.true_and, hk,
      show 64 - 1 - (64 - n + k) < 64 by omega]
    congr 1; omega
  · simp [show ¬ 64 - n + k < 64 by omega, hk]

/-- The swap loop exchanges entries `i` and `j` of every row. -/
theorem swap_spec (rows : Std.Usize) (data0 : Slice E) (i j : Std.Usize) (N : ℕ)
    (hlen : data0.val.length = N * rows.val) (hi : i.val < N) (hj : j.val < N)
    (hij : i.val ≠ j.val) :
    two_adic.bit_reverse_loop0_loop0 rows data0 i j 0#usize ⦃ r =>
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

/-- One index of the loop of `bit_reverse`: `j`, computed from `i` by a
cast, `reverse_bits_u64` and a shift right by `64 - n`, is `bitrev n i`. -/
theorem reversed_index_val (n : ℕ) (hn : 0 < n) (hn64 : n ≤ 64) (i : ℕ) (hi : i < 2 ^ n)
    (i1 i2 : Std.U64) (hi1 : i1.val = i) (hi2 : i2.bv = i1.bv.reverse) :
    i2.val >>> (64 - n) = bitrev n i := by
  have hb : i1.bv = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UScalar.bv_toNat, hi1]
    exact (Nat.mod_eq_of_lt (by rw [← hi1]; scalar_tac)).symm
  rw [← reversed_index n i hn hn64 hi, ← UScalar.bv_toNat]
  simp only [hi2, hb]

/-- **`bit_reverse(n, 2^n, rows, data)`**: every row is permuted by bit
reversal (`IsBitRevPerm` of the model). -/
theorem bit_reverse_spec (c : core.marker.Copy E) (n : ℕ) (hn : n < System.Platform.numBits)
    (log_size : Std.U32) (hlog : log_size.val = n)
    (size rows : Std.Usize) (data : Slice E) (hsize : size.val = 2 ^ n)
    (hlen : data.val.length = 2 ^ n * rows.val) :
    two_adic.bit_reverse c log_size size rows data ⦃ r =>
      r.val.length = data.val.length ∧
      ∀ k < rows.val, IsBitRevPerm n (row data rows.val k) (row r rows.val k) ⦄ := by
  unfold two_adic.bit_reverse
  by_cases h0 : log_size = 0#u32
  · rw [if_pos h0]
    simp only [WP.spec_ok]
    have hn0 : n = 0 := by rw [← hlog, h0]; rfl
    subst hn0
    refine ⟨by simp, fun k _ x hx => ?_⟩
    have : x = 0 := by simpa using hx
    subst this
    rfl
  rw [if_neg h0]
  have hnpos : 0 < n := by
    rw [← hlog]
    by_contra hc
    exact h0 (by scalar_tac)
  have h64 := numBits_le
  step as ⟨ unused, hunused ⟩
  unfold two_adic.bit_reverse_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => 2 ^ n - p.2.val)
    (fun p => p.2.val ≤ 2 ^ n ∧ p.1.val.length = data.val.length ∧
      ∀ k < rows.val, SwapInv n (row data rows.val k) p.2.val (row p.1 rows.val k))
  · rintro ⟨d, i⟩ ⟨hi, hdl, hinv⟩
    simp only at hi hdl hinv
    unfold two_adic.bit_reverse_loop0.body
    simp only []
    by_cases hlt : i < size
    · rw [if_pos hlt]
      have hiv : i.val < 2 ^ n := by scalar_tac
      have h2n : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hi64 : i.val ≤ UScalar.max .U64 := by
        have : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
        rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]; omega
      step with UScalar.cast_inBounds_spec .U64 i hi64 as ⟨ i1, hi1 ⟩
      step with reverse_bits_u64_spec i1 as ⟨ i2, hi2 ⟩
      step as ⟨ i3, hi3v, hi3bv, hu64 ⟩
      have hi3 : i3.val = bitrev n i.val := by
        rw [hi3v, hunused, hlog]
        exact reversed_index_val n hnpos (by omega) i.val hiv i1 i2 hi1 hi2
      have hmax := pow_le_max hn
      have hi3m : i3.val ≤ Std.Usize.max := by
        rw [hi3]; have := bitrev_lt n i.val; omega
      step with UScalar.cast_inBounds_spec .Usize i3 (by rw [UScalar.max_USize_eq]; exact hi3m)
        as ⟨ j, hj ⟩
      have hjv : j.val = bitrev n i.val := by rw [hj, hi3]
      have hjlt : j.val < 2 ^ n := by rw [hjv]; exact bitrev_lt n i.val
      by_cases hij : i < j
      · rw [if_pos hij]
        step with swap_spec rows d i j (2 ^ n) (by rw [hdl, hlen]) hiv hjlt (by scalar_tac)
          as ⟨ d1, hd1l, hd1 ⟩
        step as ⟨ i1, hi1 ⟩
        refine ⟨by scalar_tac, hd1l.trans hdl, fun k hk => ?_, by scalar_tac⟩
        rw [hi1]
        apply swapInv_step n _ (row d rows.val k) _ i.val hiv (hinv k hk)
        intro x hx
        rw [if_pos (by rw [← hjv]; scalar_tac)]
        simp only [row]
        rw [hd1 x hx k hk, hjv]
      · rw [if_neg hij]
        step as ⟨ i1, hi1 ⟩
        refine ⟨by scalar_tac, hdl, fun k hk => ?_, by scalar_tac⟩
        rw [hi1]
        apply swapInv_step n _ (row d rows.val k) _ i.val hiv (hinv k hk)
        intro x hx
        rw [if_neg (by rw [← hjv]; scalar_tac)]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : i.val = 2 ^ n := by scalar_tac
      exact ⟨hdl, fun k hk => swapInv_done n _ _ (by rw [← this]; exact hinv k hk)⟩
  · refine ⟨by simp, rfl, fun k hk => swapInv_zero n _⟩

end ark_transforms.refine
