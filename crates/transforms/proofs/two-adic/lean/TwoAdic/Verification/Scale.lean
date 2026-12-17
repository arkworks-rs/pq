import TwoAdic.Verification.Basics
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # `scale_entries` and the scaling loop of `inverse_rows`

`scale_entries(rows, data, table)` multiplies entry `x` of every row (index
`x * rows + k`) by `table[x]` (`scale_entries_spec`); the loop of
`inverse_rows`, run when there is no shift, multiplies every entry by
`size_inverse` (`inverse_rows_loop_spec`). -/

namespace ark_transforms.refine

variable {E : Type} [Field E]

/-- Index `x * R + k` with `k < R` determines `x` and `k`. -/
theorem idx_inj {R x y k l : ℕ} (hk : k < R) (hl : l < R) (h : x * R + k = y * R + l) :
    x = y ∧ k = l := by
  have hR : 0 < R := by omega
  have h1 : (x * R + k) / R = x := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hk, zero_add]
  have h2 : (y * R + l) / R = y := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hl, zero_add]
  have hxy : x = y := by rw [← h1, ← h2, h]
  subst hxy
  exact ⟨rfl, by omega⟩

theorem idx_lt {R N x k : ℕ} (hx : x < N) (hk : k < R) : x * R + k < N * R := by
  have : (x + 1) * R ≤ N * R := Nat.mul_le_mul_right _ hx
  rw [Nat.succ_mul] at this
  omega

/-- The inner loop of `scale_entries`: the `rows` entries from `start` on are
multiplied by `power`. -/
theorem scale_inner_spec (inst : ark_interop.RingElement E) (hl : RingLawful inst)
    (rows : Std.Usize) (data0 : Slice E) (power : E) (start : Std.Usize)
    (hfit : start.val + rows.val ≤ data0.val.length) :
    two_adic.scale_entries_loop0_loop0 inst rows data0 start power 0#usize ⦃ r =>
      r.val.length = data0.val.length ∧
      ∀ m, fn r m = if start.val ≤ m ∧ m < start.val + rows.val then fn data0 m * power
        else fn data0 m ⦄ := by
  unfold two_adic.scale_entries_loop0_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => rows.val - p.2.val)
    (fun p => p.2.val ≤ rows.val ∧ p.1.val.length = data0.val.length ∧
      ∀ m, fn p.1 m = if start.val ≤ m ∧ m < start.val + p.2.val then fn data0 m * power
        else fn data0 m)
  · rintro ⟨d, r⟩ ⟨hr, hlen, hd⟩
    simp only at hr hlen hd
    unfold two_adic.scale_entries_loop0_loop0.body
    simp only []
    by_cases hlt : r < rows
    · rw [if_pos hlt]
      step as ⟨ i, hi ⟩
      step as ⟨ t, ht1, ht ⟩
      rw [hl.mul]
      simp only [bind_ok]
      step as ⟨ s, hs1, hs ⟩
      step as ⟨ r1, hr1 ⟩
      have hiv : i.val < d.val.length := by scalar_tac
      have htv : t = fn data0 i.val := by
        rw [ht, fn_eq d i.val hiv, hd, if_neg (by scalar_tac)]
      refine ⟨by scalar_tac, by rw [hs]; simp [hlen], ?_, by scalar_tac⟩
      intro m
      rw [hs, fn_set _ _ _ _ hiv, hd]
      by_cases hm : m = i.val
      · rw [if_pos hm, if_pos (by scalar_tac), htv, hm]
      · rw [if_neg hm]
        by_cases h1 : start.val ≤ m ∧ m < start.val + r.val
        · rw [if_pos h1, if_pos (by scalar_tac)]
        · rw [if_neg h1, if_neg (by scalar_tac)]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : r.val = rows.val := by scalar_tac
      rw [this] at hd
      exact ⟨hlen, hd⟩
  · refine ⟨by scalar_tac, rfl, fun m => ?_⟩
    rw [if_neg]
    intro h; simp at h; omega

/-- `scale_entries(rows, data, table)` with `rows > 0`, `data.len() = N * rows`
and at least `N` table entries: entry `x * rows + k` is multiplied by
`table[x]`. -/
theorem scale_entries_spec (inst : ark_interop.RingElement E) (hl : RingLawful inst)
    (rows : Std.Usize) (data table : Slice E) (N : ℕ) (hrows : 0 < rows.val)
    (hlen : data.val.length = N * rows.val) (htab : N ≤ table.val.length) :
    two_adic.scale_entries inst rows data table ⦃ r =>
      r.val.length = data.val.length ∧
      ∀ x < N, ∀ k < rows.val, fn r (x * rows.val + k) = fn data (x * rows.val + k) * fn table x ⦄ := by
  unfold two_adic.scale_entries
  unfold two_adic.scale_entries_loop0
  apply loop.spec_decr_nat
    (fun p : Slice E × Std.Usize × Std.Usize => data.val.length - p.2.2.val)
    (fun p => ∃ q, q ≤ N ∧ p.2.2.val = q * rows.val ∧ p.2.1.val = q ∧
      p.1.val.length = data.val.length ∧
      ∀ x < N, ∀ k < rows.val, fn p.1 (x * rows.val + k) =
        if x < q then fn data (x * rows.val + k) * fn table x else fn data (x * rows.val + k))
  · rintro ⟨d, j, st⟩ ⟨q, hq, hst, hj, hdl, hd⟩
    simp only at hst hj hdl hd
    unfold two_adic.scale_entries_loop0.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    by_cases hlt : st < d.len
    · rw [if_pos hlt]
      have hqN : q < N := by
        by_contra hc
        have : N * rows.val ≤ q * rows.val := Nat.mul_le_mul_right _ (by omega)
        scalar_tac
      have hfit : st.val + rows.val ≤ d.val.length := by
        have : (q + 1) * rows.val ≤ N * rows.val := Nat.mul_le_mul_right _ hqN
        rw [Nat.succ_mul] at this
        rw [hst, hdl, hlen]; omega
      have hjt : j.val < table.val.length := by omega
      step as ⟨ factor, hf1, hfac ⟩
      have hfacv : factor = fn table q := by
        rw [hfac, fn_eq table _ hjt, hj]
      step with scale_inner_spec inst hl rows d factor st hfit as ⟨ d1, hd1l, hd1 ⟩
      step as ⟨ j1, hj1 ⟩
      step as ⟨ st1, hst1 ⟩
      refine ⟨⟨q + 1, by omega, by rw [hst1, hst, Nat.succ_mul], by rw [hj1, hj],
        hd1l.trans hdl, ?_⟩, by scalar_tac⟩
      intro x hx k hk
      rw [hd1, hd x hx k hk, hst]
      rcases (show x < q ∨ x = q ∨ q < x by omega) with h | h | h
      · have : x * rows.val + k < q * rows.val := by
          have := idx_lt h hk; exact this
        rw [if_neg (by omega), if_pos h, if_pos (by omega)]
      · subst h
        rw [if_pos (by omega), if_neg (lt_irrefl _), if_pos (by omega), hfacv]
      · have : (q + 1) * rows.val ≤ x * rows.val := Nat.mul_le_mul_right _ h
        rw [Nat.succ_mul] at this
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have hqN : N ≤ q := by
        by_contra hc
        have : (q + 1) * rows.val ≤ N * rows.val := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this
        scalar_tac
      refine ⟨hdl, fun x hx k hk => ?_⟩
      rw [hd x hx k hk, if_pos (by omega)]
  · refine ⟨0, by omega, by simp, by simp, rfl, fun x hx k hk => ?_⟩
    rw [if_neg (by omega)]

/-- The loop of `inverse_rows`: every entry is multiplied by `c`. -/
theorem inverse_rows_loop_spec (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (c : E) (data : Slice E) :
    two_adic.TwoAdic.Insts.Ark_transformsDomain.inverse_rows_loop inst c data 0#usize ⦃ r =>
      r.val.length = data.val.length ∧ ∀ m < data.val.length, fn r m = fn data m * c ⦄ := by
  unfold two_adic.TwoAdic.Insts.Ark_transformsDomain.inverse_rows_loop
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => data.val.length - p.2.val)
    (fun p => p.2.val ≤ data.val.length ∧ p.1.val.length = data.val.length ∧
      ∀ m, fn p.1 m = if m < p.2.val then fn data m * c else fn data m)
  · rintro ⟨d, i⟩ ⟨hi, hlen, hd⟩
    simp only at hi hlen hd
    unfold two_adic.TwoAdic.Insts.Ark_transformsDomain.inverse_rows_loop.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    by_cases hlt : i < d.len
    · rw [if_pos hlt]
      have hiv : i.val < d.val.length := by scalar_tac
      step as ⟨ t, ht1, ht ⟩
      rw [hl.mul]
      simp only [bind_ok]
      step as ⟨ s, hs1, hs ⟩
      step as ⟨ i2, hi2 ⟩
      have htv : t = fn data i.val := by
        rw [ht, fn_eq d i.val hiv, hd, if_neg (lt_irrefl _)]
      refine ⟨by scalar_tac, by rw [hs]; simp [hlen], ?_, by scalar_tac⟩
      intro m
      rw [hs, fn_set _ _ _ _ hiv, hd]
      by_cases hm : m = i.val
      · rw [if_pos hm, if_pos (by scalar_tac), htv, hm]
      · rw [if_neg hm]
        by_cases h1 : m < i.val
        · rw [if_pos h1, if_pos (by scalar_tac)]
        · rw [if_neg h1, if_neg (by scalar_tac)]
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      refine ⟨hlen, fun m hm => ?_⟩
      rw [hd, if_pos (by scalar_tac)]
  · refine ⟨by scalar_tac, rfl, fun m => ?_⟩
    rw [if_neg]
    intro h; simp at h

end ark_transforms.refine
