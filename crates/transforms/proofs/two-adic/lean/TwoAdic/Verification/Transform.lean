import TwoAdic.Verification.Points
import TwoAdic.Verification.BitRev
import TwoAdic.Verification.Layer
import TwoAdic.Verification.LayerOne
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # `transform`, `forward_rows`, `inverse_rows`

`transform` is the bit reversal followed by the layers `half = 2^s`,
`s = 0, …, n - 1` (`transform_spec`, row by row, in the model's terms).
With the model's `forward_eval`, `forward_rows` evaluates every row's
polynomial at the points `shift · ω^i` (`forward_rows_eval`); with
`forward_inverse` and `inverse_eval`, `inverse_rows` interpolates
(`inverse_rows_interpolate`) and undoes `forward_rows`
(`inverse_rows_forward_rows`). The error paths return the input unchanged. -/

namespace ark_transforms.refine
open ArkTransforms.TwoAdicModel

variable {E : Type} [Field E]

/-- `g` is `f` after the layers `0, …, s - 1` on `R` interleaved rows, with
twiddle table `tw`. -/
def Chain (n R : ℕ) (tw : ℕ → E) (f : ℕ → E) (s : ℕ) (g : ℕ → E) : Prop :=
  ∃ D : ℕ → ℕ → E, D 0 = f ∧ D s = g ∧ ∀ s' < s,
    IsLayer2 (2 ^ s' * R) (2 ^ (n - s' - 1)) (fun m => tw (2 ^ s' - 1 + m / R))
      (D s') (D (s' + 1))

theorem chain_step (n R : ℕ) (tw f g g' : ℕ → E) (s : ℕ) (h : Chain n R tw f s g)
    (hs : IsLayer2 (2 ^ s * R) (2 ^ (n - s - 1)) (fun m => tw (2 ^ s - 1 + m / R)) g g') :
    Chain n R tw f (s + 1) g' := by
  obtain ⟨D, h0, hs', hD⟩ := h
  refine ⟨Function.update D (s + 1) g', ?_, by rw [Function.update_self], ?_⟩
  · rw [Function.update_of_ne (by omega), h0]
  · intro s' hs1
    rw [Function.update_of_ne (by omega : s' ≠ s + 1)]
    rcases (show s' < s ∨ s' = s by omega) with h | h
    · rw [Function.update_of_ne (by omega : s' + 1 ≠ s + 1)]
      exact hD s' h
    · subst h
      rw [Function.update_self, hs']
      exact hs

theorem IsLayer2.congr {H B : ℕ} {tw tw' f g : ℕ → E} (h : IsLayer2 H B tw f g)
    (heq : ∀ j < H, tw j = tw' j) : IsLayer2 H B tw' f g := by
  intro q hq j hj
  rw [← heq j hj]
  exact h q hq j hj

theorem IsBitRevPerm.congr {n : ℕ} {f f' g : ℕ → E} (h : IsBitRevPerm n f g)
    (heq : ∀ x < 2 ^ n, f x = f' x) : IsBitRevPerm n f' g := by
  intro i hi
  rw [h i hi, heq _ (bitrev_lt n i)]

theorem two_pow_split (n s : ℕ) (hs : s < n) : 2 ^ n = 2 * 2 ^ s * 2 ^ (n - s - 1) := by
  rw [show 2 * 2 ^ s = 2 ^ (s + 1) by ring, ← pow_add]
  congr 1; omega

/-- The layers loop of `transform`. -/
theorem transform_loop_spec (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (n : ℕ) (hn : n < System.Platform.numBits) (rows : Std.Usize) (hrows : 0 < rows.val)
    (data table : Slice E) (size : Std.Usize) (hsize : size.val = 2 ^ n)
    (hlen : data.val.length = 2 ^ n * rows.val) (htab : 2 ^ n - 1 ≤ table.val.length)
    (htab0 : 0 < n → fn table 0 = 1) :
    two_adic.TwoAdic.transform_loop inst rows data table size 1#usize ⦃ r =>
      r.val.length = data.val.length ∧ Chain n rows.val (fn table) (fn data) n (fn r) ⦄ := by
  unfold two_adic.TwoAdic.transform_loop
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => 2 ^ n - p.2.val)
    (fun p => ∃ s, s ≤ n ∧ p.2.val = 2 ^ s ∧ p.1.val.length = data.val.length ∧
      Chain n rows.val (fn table) (fn data) s (fn p.1))
  · rintro ⟨d, half⟩ ⟨s, hs, hhalf, hdl, hchain⟩
    simp only at hhalf hdl hchain
    unfold two_adic.TwoAdic.transform_loop.body
    simp only []
    by_cases hlt : half < size
    · rw [if_pos hlt]
      have hsn : s < n := by
        by_contra hc
        have : 2 ^ n ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
        scalar_tac
      have hsplit := two_pow_split n s hsn
      have hmax := pow_le_max hn
      have h2h : 2 * half.val ≤ Std.Usize.max := by
        have : 2 ^ (s + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [hhalf, ← pow_succ']; omega
      have hdec : 2 ^ n - 2 ^ (s + 1) < 2 ^ n - half.val := by
        have : 2 ^ s < 2 ^ (s + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        have : 2 ^ (s + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [hhalf]; omega
      by_cases hone : rows = 1#usize
      · have hb : (rows != 1#usize) = false := by simp [hone]
        rw [hb]
        simp only [Bool.false_eq_true, if_false]
        have hr1 : rows.val = 1 := by rw [hone]; rfl
        by_cases hh1 : half = 1#usize
        · -- The first layer: `butterfly_first`, twiddle `table[0] = 1`.
          rw [if_pos hh1]
          have hs0 : s = 0 := by
            have h1 : half.val = 1 := by rw [hh1]; rfl
            rw [hhalf] at h1
            exact (Nat.pow_eq_one.mp h1).resolve_left (by norm_num)
          subst hs0
          have hn1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
            rw [← pow_succ']; congr 1; omega
          have hlt' : d.val.length < Std.Usize.max := by
            have h1 : 2 ^ (n + 1) ≤ 2 ^ System.Platform.numBits :=
              Nat.pow_le_pow_right (by norm_num) hn
            have := usize_size
            rw [hdl, hlen, hr1, Nat.mul_one]
            rw [pow_succ] at h1
            scalar_tac
          step with butterfly_first_spec inst.RingElementInst hl d (2 ^ (n - 1))
            (by rw [hdl, hlen, hr1, Nat.mul_one, hn1]) hlt' as ⟨ d1, hd1l, hd1' ⟩
          have hd1 : IsLayer2 (2 ^ 0 * rows.val) (2 ^ (n - 0 - 1))
              (fun m => fn table (2 ^ 0 - 1 + m / rows.val)) (fn d) (fn d1) := by
            rw [hr1]
            simp only [pow_zero, Nat.mul_one, Nat.sub_zero, Nat.div_one, Nat.sub_self,
              Nat.zero_add]
            apply IsLayer2.congr hd1'
            intro j hj
            rw [show j = 0 by omega, htab0 hsn]
          step as ⟨ half1, hhalf1 ⟩
          refine ⟨⟨0 + 1, by omega, by rw [hhalf1, hhalf]; simp, hd1l.trans hdl, ?_⟩, ?_⟩
          · exact chain_step n rows.val (fn table) (fn data) (fn d) (fn d1) 0 hchain hd1
          · show 2 ^ n - half1.val < 2 ^ n - half.val
            rw [hhalf1, hhalf] at *
            simpa using hdec
        · -- One row: `butterfly_layer_one`.
          rw [if_neg hh1]
          step as ⟨ i, hi ⟩
          have hiv : i.val = 2 ^ (s + 1) := by rw [hi, hhalf, pow_succ]; ring
          step as ⟨ i1, hi1 ⟩
          have hi1v : i1.val = 2 ^ (n - s - 1) := by
            rw [hi1, hiv, hsize, hsplit, show 2 * 2 ^ s = 2 ^ (s + 1) by ring,
              Nat.mul_div_cancel_left _ (by positivity)]
          have hB : 0 < 2 ^ (n - s - 1) := by positivity
          step with butterfly_layer_one_spec inst.RingElementInst hl half i1 d table
            (by rw [hi1v]; exact hB) (by rw [hhalf]; positivity)
            (by rw [hdl, hlen, hhalf, hi1v, hsplit, hr1]; ring)
            (by
              rw [hhalf]
              have : 2 ^ (s + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
              rw [pow_succ] at this
              omega)
            as ⟨ d1, hd1l, hd1' ⟩
          have hd1 : IsLayer2 (half.val * rows.val) i1.val
              (fun m => fn table (half.val - 1 + m / rows.val)) (fn d) (fn d1) := by
            rw [hr1, Nat.mul_one]
            simpa only [Nat.div_one] using hd1'
          step as ⟨ half1, hhalf1 ⟩
          refine ⟨⟨s + 1, by omega, by rw [hhalf1, hhalf, pow_succ], hd1l.trans hdl, ?_⟩, ?_⟩
          · apply chain_step n rows.val (fn table) (fn data) (fn d) (fn d1) s hchain
            rw [hhalf, hi1v] at hd1
            exact hd1
          · show 2 ^ n - half1.val < 2 ^ n - half.val
            rw [hhalf1, hhalf, pow_succ] at *
            omega
      · have hb : (rows != 1#usize) = true := by simp [hone]
        rw [hb]
        simp only [if_true]
        step as ⟨ i, hi ⟩
        have hiv : i.val = 2 ^ (s + 1) := by rw [hi, hhalf, pow_succ]; ring
        step as ⟨ i1, hi1 ⟩
        have hi1v : i1.val = 2 ^ (n - s - 1) := by
          rw [hi1, hiv, hsize, hsplit, show 2 * 2 ^ s = 2 ^ (s + 1) by ring,
            Nat.mul_div_cancel_left _ (by positivity)]
        have hB : 0 < 2 ^ (n - s - 1) := by positivity
        step with butterfly_layer_spec inst.RingElementInst hl half i1 rows d table
          (by rw [hi1v]; exact hB) (by rw [hhalf]; positivity)
          (by rw [hdl, hlen, hhalf, hi1v, hsplit]; ring)
          (by
            intro j hj
            rw [hhalf] at hj ⊢
            have : 2 ^ (s + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
            rw [pow_succ] at this
            omega)
          as ⟨ d1, hd1l, hd1 ⟩
        step as ⟨ half1, hhalf1 ⟩
        refine ⟨⟨s + 1, by omega, by rw [hhalf1, hhalf, pow_succ], hd1l.trans hdl, ?_⟩, ?_⟩
        · apply chain_step n rows.val (fn table) (fn data) (fn d) (fn d1) s hchain
          rw [hhalf, hi1v] at hd1
          exact hd1
        · show 2 ^ n - half1.val < 2 ^ n - half.val
          rw [hhalf1, hhalf, pow_succ] at *
          omega
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have hsn : s = n := by
        by_contra hc
        have : 2 ^ s < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
        scalar_tac
      subst hsn
      exact ⟨hdl, hchain⟩
  · exact ⟨0, by omega, by simp, rfl, fun _ => fn data, rfl, rfl, fun s' h => by omega⟩

/-- A chain on `R` rows with a table of twiddles laid out layer by layer is,
on each row, the chain of the model with twiddles `ω^(j · 2^(n-s-1))`. -/
theorem chain_row (n R : ℕ) (hR : 0 < R) (ω : E) (tw f g : ℕ → E)
    (htw : ∀ s < n, ∀ j < 2 ^ s, tw (2 ^ s - 1 + j) = ω ^ (j * 2 ^ (n - s - 1)))
    (h : Chain n R tw f n g) (k : ℕ) (hk : k < R) :
    ∃ D : ℕ → ℕ → E, D 0 = (fun x => f (x * R + k)) ∧ D n = (fun x => g (x * R + k)) ∧
      ∀ s < n, IsLayer2 (2 ^ s) (2 ^ (n - s - 1)) (fun j => ω ^ (j * 2 ^ (n - s - 1)))
        (D s) (D (s + 1)) := by
  obtain ⟨D, h0, hn, hD⟩ := h
  refine ⟨fun s x => D s (x * R + k), by beta_reduce; rw [h0], by beta_reduce; rw [hn],
    fun s hs => ?_⟩
  have hrow := IsLayer2.row (tw := fun j => tw (2 ^ s - 1 + j)) hk (hD s hs)
  exact IsLayer2.congr hrow (fun j hj => htw s hs j hj)

/-- **`transform`**, row by row: the bit-reversal permutation of the row,
then the layers with twiddles `ω^(j · 2^(n-s-1))`, read from a table laid out
layer by layer: `table[2^s - 1 + j] = ω^(j · 2^(n-s-1))`. -/
theorem transform_spec (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (self : two_adic.TwoAdic E) (ω₀ shift : E) (n : ℕ) (wf : WF self ω₀ shift n)
    (rows : Std.Usize) (hrows : 0 < rows.val) (data table : Slice E)
    (hlen : data.val.length = 2 ^ n * rows.val) (ω : E) (htabl : 2 ^ n - 1 ≤ table.val.length)
    (htab : ∀ s < n, ∀ j < 2 ^ s, fn table (2 ^ s - 1 + j) = ω ^ (j * 2 ^ (n - s - 1))) :
    two_adic.TwoAdic.transform inst self rows data table ⦃ r =>
      r.val.length = data.val.length ∧ ∀ k < rows.val, ∃ D : ℕ → ℕ → E,
        IsBitRevPerm n (row data rows.val k) (D 0) ∧ D n = row r rows.val k ∧
        ∀ s < n, IsLayer2 (2 ^ s) (2 ^ (n - s - 1)) (fun j => ω ^ (j * 2 ^ (n - s - 1)))
          (D s) (D (s + 1)) ⦄ := by
  unfold two_adic.TwoAdic.transform
  step with points_spec inst self ω₀ shift n wf as ⟨ size, hsize ⟩
  step with bit_reverse_spec _ n wf.bits self.log_size wf.log_size size rows data hsize hlen as ⟨ d1, hd1l, hd1 ⟩
  step with transform_loop_spec inst hl n wf.bits rows hrows d1 table size hsize
    (by rw [hd1l, hlen]) htabl
    (fun hn => by simpa using htab 0 hn 0 (by norm_num)) as ⟨ d2, hd2l, hd2 ⟩
  refine ⟨hd2l.trans hd1l, fun k hk => ?_⟩
  obtain ⟨D, h0, hn, hD⟩ := chain_row n rows.val hrows ω (fn table) (fn d1) (fn d2) htab hd2 k hk
  refine ⟨D, ?_, by rw [hn]; rfl, hD⟩
  rw [h0]
  exact hd1 k hk

end ark_transforms.refine
