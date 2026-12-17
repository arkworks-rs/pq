import TwoAdic.Verification.Scale
import TwoAdic.Verification.Model
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # One butterfly layer

`butterfly_layer(half, stride, rows, data, table)` on `2 · half · rows ·
stride` entries is the model's `IsLayer2` with `H = half · rows` and the
twiddle `table[half - 1 + m / rows]` at offset `m` (`butterfly_layer_spec`);
per row that is `IsLayer2 half stride (j ↦ table[half - 1 + j])`
(`IsLayer2.row`). -/

namespace ark_transforms.refine
open ArkTransforms.TwoAdicModel

variable {E : Type} [Field E]

/-- The innermost loop: `rows` butterflies between `low + k` and `high + k`. -/
theorem butterfly_block_spec (inst : ark_interop.RingElement E) (hl : RingLawful inst)
    (rows : Std.Usize) (data0 : Slice E) (tw : E) (low high : Std.Usize)
    (hlh : low.val + rows.val ≤ high.val) (hfit : high.val + rows.val ≤ data0.val.length) :
    two_adic.butterfly_layer_loop0_loop0_loop0 inst rows data0 tw low high 0#usize ⦃ r =>
      r.val.length = data0.val.length ∧
      (∀ k < rows.val,
        fn r (low.val + k) = fn data0 (low.val + k) + fn data0 (high.val + k) * tw ∧
        fn r (high.val + k) = fn data0 (low.val + k) - fn data0 (high.val + k) * tw) ∧
      ∀ m, (m < low.val ∨ (low.val + rows.val ≤ m ∧ m < high.val) ∨ high.val + rows.val ≤ m) →
        fn r m = fn data0 m ⦄ := by
  unfold two_adic.butterfly_layer_loop0_loop0_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => rows.val - p.2.val)
    (fun p => p.2.val ≤ rows.val ∧ p.1.val.length = data0.val.length ∧
      (∀ k < p.2.val,
        fn p.1 (low.val + k) = fn data0 (low.val + k) + fn data0 (high.val + k) * tw ∧
        fn p.1 (high.val + k) = fn data0 (low.val + k) - fn data0 (high.val + k) * tw) ∧
      ∀ m, (m < low.val ∨ (low.val + p.2.val ≤ m ∧ m < high.val) ∨ high.val + p.2.val ≤ m) →
        fn p.1 m = fn data0 m)
  · rintro ⟨d, r⟩ ⟨hr, hdl, hdone, hrest⟩
    simp only at hr hdl hdone hrest
    unfold two_adic.butterfly_layer_loop0_loop0_loop0.body
    simp only []
    by_cases hlt : r < rows
    · rw [if_pos hlt]
      have hrv : r.val < rows.val := by scalar_tac
      step as ⟨ i, hi ⟩
      step as ⟨ u, hu1, hu ⟩
      step as ⟨ i1, hi1 ⟩
      step as ⟨ t, ht1, ht ⟩
      rw [hl.mul]
      simp only [bind_ok]
      rw [hl.sub]
      simp only [bind_ok]
      step as ⟨ d1, hd11, hd1 ⟩
      rw [hl.add]
      simp only [bind_ok]
      step as ⟨ s, hs1, hs ⟩
      step as ⟨ r1, hr1 ⟩
      have huv : u = fn data0 (low.val + r.val) := by
        rw [hu, fn_eq d _ (by scalar_tac), hi]
        exact hrest _ (Or.inr (Or.inl ⟨le_refl _, by omega⟩))
      have htv : t = fn data0 (high.val + r.val) := by
        rw [ht, fn_eq d _ (by scalar_tac), hi1]
        exact hrest _ (Or.inr (Or.inr (le_refl _)))
      have key : ∀ m, fn s m = if m = low.val + r.val then u + t * tw
          else if m = high.val + r.val then u - t * tw else fn d m := by
        intro m
        rw [hs, fn_set _ _ _ _ (by rw [hd1]; simp; scalar_tac), hd1,
          fn_set _ _ _ _ (by scalar_tac), hi, hi1]
      refine ⟨by scalar_tac, by rw [hs, hd1]; simp [hdl], ?_, ?_, by scalar_tac⟩
      · intro k hk
        rcases (show k < r.val ∨ k = r.val by scalar_tac) with h | h
        · rw [key, key, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega)]
          exact hdone k h
        · subst h
          rw [key, key, if_pos rfl, if_neg (by omega), if_pos rfl, huv, htv]
          exact ⟨rfl, rfl⟩
      · intro m hm
        rw [key, if_neg (by scalar_tac), if_neg (by scalar_tac)]
        exact hrest m (by scalar_tac)
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : r.val = rows.val := by scalar_tac
      refine ⟨hdl, fun k hk => hdone k (by omega), fun m hm => hrest m (by omega)⟩
  · refine ⟨by scalar_tac, rfl, fun k hk => by simp at hk, fun m _ => rfl⟩

/-- The middle loop: block at `base`, offsets `m < span = half · rows`. -/
theorem butterfly_mid_spec (inst : ark_interop.RingElement E) (hl : RingLawful inst)
    (half stride rows : Std.Usize) (data0 table : Slice E) (span base : Std.Usize)
    (hspan : span.val = half.val * rows.val) (hfit : base.val + 2 * span.val ≤ data0.val.length)
    (htab : ∀ j < half.val, half.val - 1 + j < table.val.length) :
    two_adic.butterfly_layer_loop0_loop0 inst half rows data0 table span base 0#usize ⦃ r =>
      r.val.length = data0.val.length ∧
      (∀ m < span.val,
        fn r (base.val + m) = fn data0 (base.val + m) +
          fn data0 (base.val + span.val + m) * fn table (half.val - 1 + m / rows.val) ∧
        fn r (base.val + span.val + m) = fn data0 (base.val + m) -
          fn data0 (base.val + span.val + m) * fn table (half.val - 1 + m / rows.val)) ∧
      ∀ m, (m < base.val ∨ base.val + 2 * span.val ≤ m) → fn r m = fn data0 m ⦄ := by
  unfold two_adic.butterfly_layer_loop0_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => half.val - p.2.val)
    (fun p => p.2.val ≤ half.val ∧ p.1.val.length = data0.val.length ∧
      (∀ m < p.2.val * rows.val,
        fn p.1 (base.val + m) = fn data0 (base.val + m) +
          fn data0 (base.val + span.val + m) * fn table (half.val - 1 + m / rows.val) ∧
        fn p.1 (base.val + span.val + m) = fn data0 (base.val + m) -
          fn data0 (base.val + span.val + m) * fn table (half.val - 1 + m / rows.val)) ∧
      ∀ m, (m < base.val ∨ (base.val + p.2.val * rows.val ≤ m ∧ m < base.val + span.val) ∨
        base.val + span.val + p.2.val * rows.val ≤ m) → fn p.1 m = fn data0 m)
  · rintro ⟨d, j⟩ ⟨hj, hdl, hdone, hrest⟩
    simp only at hj hdl hdone hrest
    unfold two_adic.butterfly_layer_loop0_loop0.body
    simp only []
    by_cases hlt : j < half
    · rw [if_pos hlt]
      have hjv : j.val < half.val := by scalar_tac
      have hj1 : (j.val + 1) * rows.val ≤ span.val := by
        rw [hspan]; exact Nat.mul_le_mul_right _ hjv
      rw [Nat.succ_mul] at hj1
      have hts := htab j.val hjv
      step as ⟨ i, hi ⟩
      step as ⟨ i0, hi0 ⟩
      step as ⟨ tw, htw1, htw ⟩
      step as ⟨ i1, hi1 ⟩
      step as ⟨ low, hlow ⟩
      step as ⟨ high, hhigh ⟩
      have hlowv : low.val = base.val + j.val * rows.val := by rw [hlow, hi1]
      have hhighv : high.val = base.val + span.val + j.val * rows.val := by
        rw [hhigh, hlowv]; ring
      step with butterfly_block_spec inst hl rows d tw low high (by omega)
        (by rw [hdl]; omega) as ⟨ d1, hd1l, hd1done, hd1rest ⟩
      step as ⟨ j1, hj1' ⟩
      have htwv : tw = fn table (half.val - 1 + j.val) := by
        rw [htw, fn_eq table _ (by scalar_tac), hi0, hi]
      refine ⟨by scalar_tac, hd1l.trans hdl, ?_, ?_, by scalar_tac⟩
      · intro m hm
        rw [hj1', Nat.succ_mul] at hm
        rcases (show m < j.val * rows.val ∨ j.val * rows.val ≤ m by omega) with h | h
        · rw [hd1rest _ (Or.inl (by omega)), hd1rest _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]
          exact hdone m h
        · obtain ⟨k, rfl⟩ : ∃ k, m = j.val * rows.val + k := ⟨m - j.val * rows.val, by omega⟩
          have hk : k < rows.val := by omega
          obtain ⟨e1, e2⟩ := hd1done k hk
          have hdiv : (j.val * rows.val + k) / rows.val = j.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
          rw [hlowv, hhighv] at e1 e2
          rw [hrest _ (Or.inr (Or.inl ⟨by omega, by omega⟩)),
            hrest _ (Or.inr (Or.inr (by omega)))] at e1 e2
          rw [hdiv, ← htwv, show base.val + (j.val * rows.val + k) = base.val + j.val * rows.val + k
            by ring, show base.val + span.val + (j.val * rows.val + k) =
              base.val + span.val + j.val * rows.val + k by ring]
          exact ⟨e1, e2⟩
      · intro m hm
        rw [hj1', Nat.succ_mul] at hm
        rw [hd1rest m (by omega)]
        exact hrest m (by omega)
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have hjh : j.val = half.val := by scalar_tac
      rw [hjh, ← hspan] at hdone hrest
      exact ⟨hdl, hdone, fun m hm => hrest m (by omega)⟩
  · refine ⟨by scalar_tac, rfl, fun m hm => by simp at hm, fun m _ => rfl⟩

/-- **One butterfly layer** is `IsLayer2` with `H = half · rows`, `B = stride`
and the twiddle `table[half - 1 + m / rows]` at offset `m`. -/
theorem butterfly_layer_spec (inst : ark_interop.RingElement E) (hl : RingLawful inst)
    (half stride rows : Std.Usize) (data table : Slice E)
    (hstride : 0 < stride.val) (hpos : 0 < half.val * rows.val)
    (hlen : data.val.length = 2 * (half.val * rows.val) * stride.val)
    (htab : ∀ j < half.val, half.val - 1 + j < table.val.length) :
    two_adic.butterfly_layer inst half stride rows data table ⦃ r =>
      r.val.length = data.val.length ∧
      IsLayer2 (half.val * rows.val) stride.val (fun m => fn table (half.val - 1 + m / rows.val))
        (fn data) (fn r) ⦄ := by
  unfold two_adic.butterfly_layer
  have hmax : data.val.length ≤ Std.Usize.max := by scalar_tac
  have hspan_le : half.val * rows.val ≤ Std.Usize.max := by
    have : half.val * rows.val ≤ 2 * (half.val * rows.val) * stride.val := by
      nlinarith
    omega
  step as ⟨ span, hspan ⟩
  unfold two_adic.butterfly_layer_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => stride.val - p.2.val)
    (fun p => p.2.val ≤ stride.val ∧ p.1.val.length = data.val.length ∧
      (∀ q < p.2.val, ∀ m < span.val,
        fn p.1 (2 * span.val * q + m) = fn data (2 * span.val * q + m) +
          fn data (2 * span.val * q + span.val + m) * fn table (half.val - 1 + m / rows.val) ∧
        fn p.1 (2 * span.val * q + span.val + m) = fn data (2 * span.val * q + m) -
          fn data (2 * span.val * q + span.val + m) * fn table (half.val - 1 + m / rows.val)) ∧
      ∀ m, 2 * span.val * p.2.val ≤ m → fn p.1 m = fn data m)
  · rintro ⟨d, block⟩ ⟨hb, hdl, hdone, hrest⟩
    simp only at hb hdl hdone hrest
    unfold two_adic.butterfly_layer_loop0.body
    simp only []
    by_cases hlt : block < stride
    · rw [if_pos hlt]
      have hbv : block.val < stride.val := by scalar_tac
      have hb1 : 2 * span.val * (block.val + 1) ≤ data.val.length := by
        rw [hlen, ← hspan]; exact Nat.mul_le_mul_left _ hbv
      rw [Nat.mul_succ] at hb1
      have hb2 : block.val * 2 ≤ Std.Usize.max := by
        have : block.val * 2 ≤ 2 * span.val * block.val := by
          rw [hspan]; nlinarith
        omega
      step as ⟨ i, hi ⟩
      have hpre : i.val * span.val ≤ Std.Usize.max := by
        have : i.val * span.val = 2 * span.val * block.val := by rw [hi]; ring
        omega
      step as ⟨ base, hbase ⟩
      have hbasev : base.val = 2 * span.val * block.val := by rw [hbase, hi]; ring
      step with butterfly_mid_spec inst hl half stride rows d table span base hspan
        (by rw [hdl, hbasev]; omega) htab as ⟨ d1, hd1l, hd1done, hd1rest ⟩
      step as ⟨ block1, hblock1 ⟩
      refine ⟨by scalar_tac, hd1l.trans hdl, ?_, ?_, by scalar_tac⟩
      · intro q hq m hm
        rcases (show q < block.val ∨ q = block.val by scalar_tac) with h | h
        · have : 2 * span.val * (q + 1) ≤ 2 * span.val * block.val := Nat.mul_le_mul_left _ h
          rw [Nat.mul_succ] at this
          rw [hd1rest _ (Or.inl (by omega)), hd1rest _ (Or.inl (by omega))]
          exact hdone q h m hm
        · subst h
          obtain ⟨e1, e2⟩ := hd1done m hm
          rw [hbasev, hrest _ (by omega), hrest _ (by omega)] at e1 e2
          exact ⟨e1, e2⟩
      · intro m hm
        rw [hblock1, Nat.mul_succ] at hm
        rw [hd1rest m (Or.inr (by omega))]
        exact hrest m (by omega)
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : block.val = stride.val := by scalar_tac
      refine ⟨hdl, fun q hq j hj => ?_⟩
      rw [← hspan] at hj
      have := hdone q (by omega) j hj
      rw [← hspan]
      exact this
  · refine ⟨by scalar_tac, rfl, fun q hq => by simp at hq, fun m _ => rfl⟩

end ark_transforms.refine
