import TwoAdic.Verification.Basics
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # `TwoAdic::coset` and `TwoAdic::new`

`coset(root, log_size, shift)` returns `Err(TooLarge)` exactly when
`log_size ≥ usize::BITS`, then `Err(Root)` exactly when `root` does not have
order `2^log_size` (`root^(2^n) = 1` and, for `n > 0`, `root^(2^(n-1)) ≠ 1`),
then `Err(Shift)` exactly when `shift = 0`, then `Err(Characteristic)`
exactly when `2^n = 0` in the field, and otherwise `Ok(s)` with `WF s root
shift n` (`coset_spec`). `new` is `coset` with shift `1` (`new_spec`). -/

namespace ark_transforms.refine

variable {E : Type} [Field E]

/-- `root` has order exactly `2^n`, in the form `coset` checks. -/
def HasOrder (root : E) (n : ℕ) : Prop :=
  root ^ (2 ^ n) = 1 ∧ (0 < n → root ^ (2 ^ (n - 1)) ≠ 1)

/-- What a `TwoAdic` built by `coset(ω, n, shift)` holds. -/
structure WF (t : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) : Prop where
  bits : n < System.Platform.numBits
  log_size : t.log_size.val = n
  order : HasOrder ω n
  shift_eq : t.shift = shift
  shift_ne : shift ≠ 0
  shift_inverse : t.shift_inverse = shift⁻¹
  size_ne : (2 : E) ^ n ≠ 0
  size_inverse : t.size_inverse = ((2 : E) ^ n)⁻¹
  len_powers : t.powers.val.length = 2 ^ n / 2
  powers : ∀ j < 2 ^ n / 2, t.powers.val.getD j 0 = ω ^ j
  len_layers : 2 ^ n - 1 ≤ t.layers.val.length
  layers : ∀ s < n, ∀ j < 2 ^ s, t.layers.val.getD (2 ^ s - 1 + j) 0 = ω ^ (j * 2 ^ (n - s - 1))
  len_inverse_layers : 2 ^ n - 1 ≤ t.inverse_layers.val.length
  inverse_layers : ∀ s < n, ∀ j < 2 ^ s,
    t.inverse_layers.val.getD (2 ^ s - 1 + j) 0 = ω⁻¹ ^ (j * 2 ^ (n - s - 1))
  len_shift_powers : shift ≠ 1 → t.shift_powers.val.length = 2 ^ n
  shift_powers : ∀ j < t.shift_powers.val.length, t.shift_powers.val.getD j 0 = shift ^ j
  len_inverse_scale : shift ≠ 1 → t.inverse_scale.val.length = 2 ^ n
  inverse_scale : ∀ j < t.inverse_scale.val.length,
    t.inverse_scale.val.getD j 0 = ((2 : E) ^ n)⁻¹ * shift⁻¹ ^ j

/-- `powers(base, count)` is `base^0, …, base^(count-1)`. -/
theorem powers_spec (inst : ark_interop.RingElement E) (hl : RingLawful inst) (base : E)
    (count : Std.Usize) :
    two_adic.powers inst base count ⦃ r =>
      r.val.length = count.val ∧ ∀ j < count.val, r.val.getD j 0 = base ^ j ⦄ := by
  unfold two_adic.powers
  step with vec_new_spec as ⟨ out, hout ⟩
  rw [hl.one]
  simp only [bind_ok]
  unfold two_adic.powers_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec E × E × Std.Usize => count.val - p.2.2.val)
    (fun p => p.2.2.val ≤ count.val ∧ p.1.val.length = p.2.2.val ∧
      (∀ j < p.2.2.val, p.1.val.getD j 0 = base ^ j) ∧ p.2.1 = base ^ p.2.2.val)
  · rintro ⟨o, pw, i⟩ ⟨hi, hlen, hval, hpw⟩
    simp only at hi hlen hval hpw
    unfold two_adic.powers_loop.body
    simp only []
    by_cases hlt : i < count
    · rw [if_pos hlt]
      have hol : o.val.length < Std.Usize.max := by rw [hlen]; scalar_tac
      step with vec_push_spec as ⟨ o1, ho1 ⟩
      rw [hl.mul]
      simp only [bind_ok]
      step as ⟨ i1, hi1 ⟩
      refine ⟨by scalar_tac, by rw [ho1]; simp [hlen, hi1], ?_, ?_, by scalar_tac⟩
      · intro j hj
        rw [ho1]
        rcases (show j < i.val ∨ j = i.val by scalar_tac) with h | h
        · rw [getD_append_left' _ _ _ (by rw [hlen]; exact h)]
          exact hval j h
        · subst h
          rw [getD_append_right' _ _ _ (by rw [hlen]), hlen, Nat.sub_self, hpw]
          simp
      · rw [hi1, hpw, pow_succ]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : i.val = count.val := by scalar_tac
      exact ⟨by rw [hlen, this], fun j hj => hval j (by omega)⟩
  · exact ⟨by scalar_tac, by simp [hout], fun j hj => by simp at hj, by simp⟩

/-- The inner loop of `layered`: `half` entries of `table`, `stride` apart,
are appended. -/
theorem layered_inner_spec (table : Slice E) (out0 : alloc.vec.Vec E) (half stride : Std.Usize)
    (htab : ∀ j < half.val, j * stride.val < table.val.length)
    (hroom : out0.val.length + half.val ≤ Std.Usize.max) :
    two_adic.layered_loop0_loop0 table out0 half stride 0#usize ⦃ r =>
      r.val.length = out0.val.length + half.val ∧
      (∀ k < out0.val.length, r.val.getD k 0 = out0.val.getD k 0) ∧
      ∀ j < half.val, r.val.getD (out0.val.length + j) 0 = fn table (j * stride.val) ⦄ := by
  unfold two_adic.layered_loop0_loop0
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec E × Std.Usize => half.val - p.2.val)
    (fun p => p.2.val ≤ half.val ∧ p.1.val.length = out0.val.length + p.2.val ∧
      (∀ k < out0.val.length, p.1.val.getD k 0 = out0.val.getD k 0) ∧
      ∀ j < p.2.val, p.1.val.getD (out0.val.length + j) 0 = fn table (j * stride.val))
  · rintro ⟨o, j⟩ ⟨hj, hlen, hpre, hval⟩
    simp only at hj hlen hpre hval
    unfold two_adic.layered_loop0_loop0.body
    simp only []
    by_cases hlt : j < half
    · rw [if_pos hlt]
      have hjv : j.val < half.val := by scalar_tac
      have hts := htab j.val hjv
      step as ⟨ i, hi ⟩
      step as ⟨ t, ht1, ht ⟩
      have hol : o.val.length < Std.Usize.max := by rw [hlen]; omega
      step with vec_push_spec as ⟨ o1, ho1 ⟩
      step as ⟨ j1, hj1 ⟩
      have htv : t = fn table (j.val * stride.val) := by
        rw [ht, fn_eq table _ (by scalar_tac), hi]
      have ho1l : o1.val.length = out0.val.length + j1.val := by
        rw [ho1, List.length_append, hlen, hj1]
        simp only [List.length_singleton]
        omega
      refine ⟨by scalar_tac, ho1l, ?_, ?_, by scalar_tac⟩
      · intro k hk
        rw [ho1, getD_append_left' _ _ _ (by rw [hlen]; omega)]
        exact hpre k hk
      · intro j' hj'
        rw [ho1]
        rcases (show j' < j.val ∨ j' = j.val by scalar_tac) with h | h
        · rw [getD_append_left' _ _ _ (by rw [hlen]; omega)]
          exact hval j' h
        · subst h
          rw [getD_append_right' _ _ _ (by rw [hlen]), hlen, Nat.sub_self, htv]
          simp
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : j.val = half.val := by scalar_tac
      rw [this] at hlen hval
      exact ⟨hlen, hpre, hval⟩
  · exact ⟨by scalar_tac, by simp, fun k hk => rfl, fun j hj => by simp at hj⟩

/-- `layered(table)`, for a table whose length is zero or a power of two:
for each `half = 2^s` up to the length, entries `2^s - 1 + j`, `j < 2^s`, are
`table[j · (len / 2^s)]`. -/
theorem layered_spec (cp : core.marker.Copy E) (table : Slice E) (m : ℕ)
    (hlen : table.val.length = 0 ∨ table.val.length = 2 ^ m)
    (hmax : 2 * table.val.length ≤ Std.Usize.max) :
    two_adic.layered cp table ⦃ r =>
      2 * table.val.length - 1 ≤ r.val.length ∧
      ∀ s, 2 ^ s ≤ table.val.length → ∀ j < 2 ^ s,
        r.val.getD (2 ^ s - 1 + j) 0 = fn table (j * (table.val.length / 2 ^ s)) ⦄ := by
  unfold two_adic.layered
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  step with vec_new_spec as ⟨ out, hout ⟩
  unfold two_adic.layered_loop0
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec E × Std.Usize => 2 * table.val.length + 1 - p.2.val)
    (fun p => ∃ s, p.2.val = 2 ^ s ∧ (s = 0 ∨ 2 ^ s ≤ 2 * table.val.length) ∧
      p.1.val.length = 2 ^ s - 1 ∧
      ∀ s' < s, ∀ j < 2 ^ s',
        p.1.val.getD (2 ^ s' - 1 + j) 0 = fn table (j * (table.val.length / 2 ^ s')))
  · rintro ⟨o, half⟩ ⟨s, hh, hbound, hol, hval⟩
    simp only at hh hbound hol hval
    unfold two_adic.layered_loop0.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    have hpos : 0 < half.val := by rw [hh]; positivity
    by_cases hle : half ≤ table.len
    · rw [if_pos hle]
      have hlev : half.val ≤ table.val.length := by scalar_tac
      step as ⟨ stride, hstride ⟩
      have hsv : stride.val = table.val.length / 2 ^ s := by rw [hstride, hh]; rfl
      have hspos : 0 < stride.val := by
        rw [hsv]; exact Nat.div_pos (by rw [← hh]; exact hlev) (by positivity)
      step with layered_inner_spec table o half stride
        (by
          intro j hj
          have h1 : j * stride.val < half.val * stride.val := Nat.mul_lt_mul_of_pos_right hj hspos
          have h2 : half.val * stride.val ≤ table.val.length := by
            rw [hsv, hh]; exact Nat.mul_div_le _ _
          omega)
        (by rw [hol, ← hh]; omega) as ⟨ o1, ho1l, ho1pre, ho1 ⟩
      step as ⟨ half1, hhalf1 ⟩
      have h1v : half1.val = 2 ^ (s + 1) := by rw [hhalf1, hh, pow_succ]
      refine ⟨⟨s + 1, h1v, Or.inr (by rw [pow_succ, ← hh]; omega),
        by rw [ho1l, hol, pow_succ, ← hh]; omega, ?_⟩, ?_⟩
      · intro s' hs' j hj
        rcases (show s' < s ∨ s' = s by omega) with h | h
        · have h2 : 2 ^ (s' + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) h
          rw [pow_succ] at h2
          rw [ho1pre _ (by rw [hol]; omega)]
          exact hval s' h j hj
        · subst h
          have := ho1 j (by rw [hh]; exact hj)
          rw [hol] at this
          rw [this, hsv]
      · show 2 * table.val.length + 1 - half1.val < 2 * table.val.length + 1 - half.val
        rw [hhalf1]
        omega
    · rw [if_neg hle]
      simp only [WP.spec_ok]
      have hL : table.val.length < 2 ^ s := by rw [← hh]; scalar_tac
      refine ⟨?_, fun s' hs' j hj =>
        hval s' ((Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp (lt_of_le_of_lt hs' hL)) j hj⟩
      rw [hol]
      rcases hlen with h0 | hm
      · rw [h0]; omega
      · have hms : m < s := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp (by rw [← hm]; exact hL)
        have h2 : 2 ^ (m + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hms
        rw [pow_succ] at h2
        omega
  · exact ⟨0, rfl, Or.inl rfl, by simp [hout], fun s' h => by omega⟩

/-- A table of `ω^j`, `j < 2^n / 2`, laid out by `layered`, holds
`ω^(j · 2^(n-s-1))` at `2^s - 1 + j`. -/
theorem layered_powers {n : ℕ} {ω : E} (sl : Slice E) (lay : alloc.vec.Vec E)
    (hsl : sl.val.length = 2 ^ n / 2) (hv : ∀ j < 2 ^ n / 2, fn sl j = ω ^ j)
    (hlayl : 2 * sl.val.length - 1 ≤ lay.val.length)
    (hlay : ∀ s, 2 ^ s ≤ sl.val.length → ∀ j < 2 ^ s,
      lay.val.getD (2 ^ s - 1 + j) 0 = fn sl (j * (sl.val.length / 2 ^ s))) :
    2 ^ n - 1 ≤ lay.val.length ∧
    ∀ s < n, ∀ j < 2 ^ s, lay.val.getD (2 ^ s - 1 + j) 0 = ω ^ (j * 2 ^ (n - s - 1)) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    exact ⟨by simp, fun s hs => by omega⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hL : sl.val.length = 2 ^ k := by
      rw [hsl, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    rw [hL] at hlayl
    refine ⟨by rw [pow_succ]; omega, fun s hs j hj => ?_⟩
    have hsk : s ≤ k := by omega
    have hle : 2 ^ s ≤ sl.val.length := by rw [hL]; exact Nat.pow_le_pow_right (by norm_num) hsk
    have hdiv : sl.val.length / 2 ^ s = 2 ^ (k - s) := by
      rw [hL, Nat.pow_div hsk (by norm_num)]
    have hlt : j * 2 ^ (k - s) < 2 ^ (k + 1) / 2 := by
      have h1 : j * 2 ^ (k - s) < 2 ^ s * 2 ^ (k - s) :=
        Nat.mul_lt_mul_of_pos_right hj (by positivity)
      rw [← pow_add, Nat.add_sub_cancel' hsk] at h1
      rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
      exact h1
    rw [hlay s hle j hj, hdiv, hv _ hlt]
    have : k + 1 - s - 1 = k - s := by omega
    rw [this]

/-- `powers_from(start, base, count)` is `start · base^0, …,
start · base^(count-1)`. -/
theorem powers_from_spec (inst : ark_interop.RingElement E) (hl : RingLawful inst) (start base : E)
    (count : Std.Usize) :
    two_adic.powers_from inst start base count ⦃ r =>
      r.val.length = count.val ∧ ∀ j < count.val, r.val.getD j 0 = start * base ^ j ⦄ := by
  unfold two_adic.powers_from
  step with vec_new_spec as ⟨ out, hout ⟩
  unfold two_adic.powers_from_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec E × E × Std.Usize => count.val - p.2.2.val)
    (fun p => p.2.2.val ≤ count.val ∧ p.1.val.length = p.2.2.val ∧
      (∀ j < p.2.2.val, p.1.val.getD j 0 = start * base ^ j) ∧ p.2.1 = start * base ^ p.2.2.val)
  · rintro ⟨o, pw, i⟩ ⟨hi, hlen, hval, hpw⟩
    simp only at hi hlen hval hpw
    unfold two_adic.powers_from_loop.body
    simp only []
    by_cases hlt : i < count
    · rw [if_pos hlt]
      have hol : o.val.length < Std.Usize.max := by rw [hlen]; scalar_tac
      step with vec_push_spec as ⟨ o1, ho1 ⟩
      rw [hl.mul]
      simp only [bind_ok]
      step as ⟨ i1, hi1 ⟩
      refine ⟨by scalar_tac, by rw [ho1]; simp [hlen, hi1], ?_, ?_, by scalar_tac⟩
      · intro j hj
        rw [ho1]
        rcases (show j < i.val ∨ j = i.val by scalar_tac) with h | h
        · rw [getD_append_left' _ _ _ (by rw [hlen]; exact h)]
          exact hval j h
        · subst h
          rw [getD_append_right' _ _ _ (by rw [hlen]), hlen, Nat.sub_self, hpw]
          simp
      · rw [hi1, hpw, pow_succ, mul_assoc]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : i.val = count.val := by scalar_tac
      exact ⟨by rw [hlen, this], fun j hj => hval j (by omega)⟩
  · exact ⟨by scalar_tac, by simp [hout], fun j hj => by simp at hj, by simp⟩

/-- The loop of `has_order`: `before` squared up to `root^(2^(n-1))`. -/
theorem has_order_loop_spec (inst : ark_interop.RingElement E) (hl : RingLawful inst)
    (log_size : Std.U32) (root : E) (hn : 0 < log_size.val) :
    two_adic.has_order_loop inst log_size root 1#u32 ⦃ r =>
      r = root ^ (2 ^ (log_size.val - 1)) ⦄ := by
  unfold two_adic.has_order_loop
  apply loop.spec_decr_nat (fun p : E × Std.U32 => log_size.val - p.2.val)
    (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ log_size.val ∧ p.1 = root ^ (2 ^ (p.2.val - 1)))
  · rintro ⟨b, i⟩ ⟨hi1, hi2, hb⟩
    simp only at hi1 hi2 hb
    unfold two_adic.has_order_loop.body
    simp only []
    by_cases hlt : i < log_size
    · rw [if_pos hlt]
      rw [hl.mul]
      simp only [bind_ok]
      step as ⟨ i1, hi1' ⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have e : 2 ^ (i1.val - 1) = 2 ^ (i.val - 1) + 2 ^ (i.val - 1) := by
        have : i1.val - 1 = (i.val - 1) + 1 := by scalar_tac
        rw [this, pow_succ]; ring
      rw [e, pow_add, hb]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : i.val = log_size.val := by scalar_tac
      rw [hb, this]
  · exact ⟨by simp, by scalar_tac, by simp⟩

open Classical in
/-- `has_order(root, n)` is the order check. -/
theorem has_order_spec (inst : ark_interop.RingElement E) (hl : RingLawful inst) (root : E)
    (log_size : Std.U32) :
    two_adic.has_order inst root log_size ⦃ r => (r = true ↔ HasOrder root log_size.val) ⦄ := by
  unfold two_adic.has_order HasOrder
  by_cases h0 : log_size = 0#u32
  · have hv : log_size.val = 0 := by rw [h0]; rfl
    rw [if_pos h0, hl.one]
    simp only [bind_ok]
    rw [hl.eq_spec]
    refine (WP.spec_ok _).mpr ?_
    simp [hv]
  · have hv : 0 < log_size.val := by
      have : log_size.val ≠ 0 := by intro e; apply h0; scalar_tac
      omega
    rw [if_neg h0]
    step with has_order_loop_spec inst hl log_size root hv as ⟨ before, hbefore ⟩
    rw [hl.one]
    simp only [bind_ok]
    rw [hl.ne_spec]
    simp only [bind_ok]
    have hsq : before * before = root ^ (2 ^ log_size.val) := by
      have : 2 ^ log_size.val = 2 ^ (log_size.val - 1) + 2 ^ (log_size.val - 1) := by
        have e : log_size.val = (log_size.val - 1) + 1 := by omega
        conv_lhs => rw [e]
        rw [pow_succ]; ring
      rw [this, pow_add, hbefore]
    by_cases hb : before = 1
    · have : decide (before ≠ 1) = false := by simp [hb]
      rw [this]
      simp only [Bool.false_eq_true, if_false]
      refine (WP.spec_ok _).mpr ?_
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨_, h2⟩
        exact absurd (by rw [← hbefore]; exact hb) (h2 hv)
    · have : decide (before ≠ 1) = true := by simp [hb]
      rw [this]
      simp only [if_true]
      rw [hl.mul, bind_ok, hl.eq_spec]
      refine (WP.spec_ok _).mpr ?_
      rw [hsq, ← hbefore]
      simp [hb]

/-- The second loop of `coset`: `size = 2^n` in the field. -/
theorem coset_loop_spec (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (log_size : Std.U32) :
    two_adic.TwoAdic.coset_loop inst log_size (1 + 1) 1 0#u32 ⦃ r =>
      r = (2 : E) ^ log_size.val ⦄ := by
  unfold two_adic.TwoAdic.coset_loop
  apply loop.spec_decr_nat (fun p : E × Std.U32 => log_size.val - p.2.val)
    (fun p => p.2.val ≤ log_size.val ∧ p.1 = (2 : E) ^ p.2.val)
  · rintro ⟨s, i⟩ ⟨hi, hs⟩
    simp only at hi hs
    unfold two_adic.TwoAdic.coset_loop.body
    simp only []
    by_cases hlt : i < log_size
    · rw [if_pos hlt, hl.mul]
      simp only [bind_ok]
      step as ⟨ i1, hi1 ⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hs, hi1, pow_succ, one_add_one_eq_two]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : i.val = log_size.val := by scalar_tac
      rw [hs, this]
  · exact ⟨by scalar_tac, by simp⟩

theorem HasOrder.ne_zero {ω : E} {n : ℕ} (h : HasOrder ω n) : ω ≠ 0 := by
  intro h0
  have := h.1
  rw [h0, zero_pow (by positivity)] at this
  exact zero_ne_one this

open Classical in
/-- **`coset` accepts exactly a root of order `2^n`, a nonzero shift and an
invertible `2^n`**, checked in that order, and then returns a struct with
the tables `WF` describes. -/
theorem coset_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst) (root : E)
    (log_size : Std.U32) (shift : E) :
    two_adic.TwoAdic.coset inst root log_size shift ⦃ r =>
      if System.Platform.numBits ≤ log_size.val then r = core.result.Result.Err Error.TooLarge
      else if ¬ HasOrder root log_size.val then r = core.result.Result.Err Error.Root
      else if shift = 0 then r = core.result.Result.Err Error.Shift
      else if (2 : E) ^ log_size.val = 0 then r = core.result.Result.Err Error.Characteristic
      else ∃ s, r = core.result.Result.Ok s ∧ WF s root shift log_size.val ⦄ := by
  have hl := hf.ring
  unfold two_adic.TwoAdic.coset
  have hbits : (core.num.Usize.BITS).val = System.Platform.numBits := by
    simp [core.num.Usize.BITS]
  by_cases hge : log_size ≥ core.num.Usize.BITS
  · rw [if_pos hge]
    refine (WP.spec_ok _).mpr ?_
    rw [if_pos (by scalar_tac)]
  · rw [if_neg hge]
    have hlt : log_size.val < System.Platform.numBits := by scalar_tac
    step with has_order_spec inst.RingElementInst hl root log_size as ⟨ b, hb ⟩
    by_cases hord : HasOrder root log_size.val
    · have hbt : b = true := hb.mpr hord
      rw [if_pos hbt, hf.inv root hord.ne_zero]
      simp only [bind_ok]
      rw [hf.inverse_spec shift]
      by_cases hs : shift = 0
      · rw [if_pos hs]
        simp only [bind_ok]
        refine (WP.spec_ok _).mpr ?_
        rw [if_neg (by omega), if_neg (by simp [hord]), if_pos hs]
      · rw [if_neg hs]
        simp only [bind_ok]
        rw [hl.one]
        simp only [bind_ok]
        rw [hl.add]
        simp only [bind_ok]
        step with coset_loop_spec inst hl log_size as ⟨ size, hsize ⟩
        rw [hf.inverse_spec size]
        by_cases hz : size = 0
        · rw [if_pos hz]
          simp only [bind_ok]
          refine (WP.spec_ok _).mpr ?_
          rw [if_neg (by omega), if_neg (by simp [hord]), if_neg hs, if_pos (by rw [← hsize]; exact hz)]
        · rw [if_neg hz]
          simp only [bind_ok]
          step as ⟨ i, hi ⟩
          have hiv : i.val = 2 ^ log_size.val := by
            rw [hi, Nat.one_shiftLeft]
            exact Nat.mod_eq_of_lt (pow_lt_size hlt)
          step as ⟨ half, hhalf ⟩
          rw [hl.ne_spec]
          simp only [bind_ok]
          have hscaled : (if decide (shift ≠ 1) = true then (ok i : RustM Std.Usize)
              else ok 0#usize) = ok (if shift ≠ 1 then i else 0#usize) := by
            by_cases h : shift = 1 <;> simp [h]
          rw [hscaled]
          simp only [bind_ok]
          have hhv : half.val = 2 ^ log_size.val / 2 := by rw [hhalf, hiv]
          have hpowmax := pow_le_max hlt
          have hhalfpow : half.val = 0 ∨ half.val = 2 ^ (log_size.val - 1) := by
            rw [hhv]
            rcases Nat.eq_zero_or_pos log_size.val with h | h
            · left; rw [h]; rfl
            · right
              obtain ⟨k, hk⟩ : ∃ k, log_size.val = k + 1 := ⟨log_size.val - 1, by omega⟩
              rw [hk, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
              simp
          have hhalfmax : 2 * half.val ≤ Std.Usize.max := by
            have := Nat.mul_div_le (2 ^ log_size.val) 2
            rw [hhv]; omega
          step with powers_spec inst.RingElementInst hl root half as ⟨ v, hvl, hv ⟩
          step with vec_deref_spec as ⟨ sl, hsl ⟩
          step with layered_spec _ sl (log_size.val - 1) (by rw [hsl, hvl]; exact hhalfpow)
            (by rw [hsl, hvl]; exact hhalfmax) as ⟨ lay, hlayl, hlay ⟩
          step with powers_spec inst.RingElementInst hl root⁻¹ half as ⟨ v1, hv1l, hv1 ⟩
          step with vec_deref_spec as ⟨ sl1, hsl1 ⟩
          step with layered_spec _ sl1 (log_size.val - 1) (by rw [hsl1, hv1l]; exact hhalfpow)
            (by rw [hsl1, hv1l]; exact hhalfmax) as ⟨ lay1, hlay1l, hlay1 ⟩
          obtain ⟨hL1, hL2⟩ := layered_powers (n := log_size.val) (ω := root) sl lay
            (by rw [hsl, hvl, hhv])
            (fun j hj => by unfold fn; rw [hsl]; exact hv j (by omega)) hlayl hlay
          obtain ⟨hI1, hI2⟩ := layered_powers (n := log_size.val) (ω := root⁻¹) sl1 lay1
            (by rw [hsl1, hv1l, hhv])
            (fun j hj => by unfold fn; rw [hsl1]; exact hv1 j (by omega)) hlay1l hlay1
          step with powers_from_spec inst.RingElementInst hl _ _ _ as ⟨ v2, hv2l, hv2 ⟩
          step with powers_from_spec inst.RingElementInst hl _ _ _ as ⟨ v3, hv3l, hv3 ⟩
          rw [if_neg (by omega), if_neg (by simp [hord]), if_neg hs,
            if_neg (by rw [← hsize]; exact hz)]
          refine ⟨_, rfl, ⟨hlt, rfl, hord, rfl, hs, rfl, by rw [← hsize]; exact hz,
            by rw [hsize], by rw [hvl, hhv], fun j hj => hv j (by omega),
            hL1, hL2, hI1, hI2,
            fun h => by rw [hv2l, if_pos h, hiv],
            fun j hj => by rw [hv2 j (by rw [← hv2l]; exact hj), one_mul],
            fun h => by rw [hv3l, if_pos h, hiv],
            fun j hj => by rw [hv3 j (by rw [← hv3l]; exact hj), hsize]⟩⟩
    · have hbf : b = false := by
        cases b with
        | false => rfl
        | true => exact absurd (hb.mp rfl) hord
      rw [if_neg (by simp [hbf])]
      refine (WP.spec_ok _).mpr ?_
      rw [if_neg (by omega), if_pos hord]

open Classical in
/-- `new(root, n)` is `coset(root, n, 1)`. -/
theorem new_spec (inst : ark_interop.FieldElement E) (hf : FieldLawful inst) (root : E)
    (log_size : Std.U32) :
    two_adic.TwoAdic.new inst root log_size ⦃ r =>
      if System.Platform.numBits ≤ log_size.val then r = core.result.Result.Err Error.TooLarge
      else if ¬ HasOrder root log_size.val then r = core.result.Result.Err Error.Root
      else if (2 : E) ^ log_size.val = 0 then r = core.result.Result.Err Error.Characteristic
      else ∃ s, r = core.result.Result.Ok s ∧ WF s root 1 log_size.val ⦄ := by
  unfold two_adic.TwoAdic.new
  rw [hf.ring.one]
  simp only [bind_ok]
  refine WP.spec_mono (coset_spec inst hf root log_size 1) ?_
  intro r hr
  simpa using hr

end ark_transforms.refine
