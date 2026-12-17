import TwoAdic.Verification.Layer
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # One butterfly layer on a single row

`butterfly_layer_one(half, stride, data, table)` is `butterfly_layer` for one
row, without the loop over rows. On `2 · half · stride` entries it is the
model's `IsLayer2 half stride (j ↦ table[half - 1 + j])`
(`butterfly_layer_one_spec`). -/

namespace ark_transforms.refine
open ArkTransforms.TwoAdicModel

variable {E : Type} [Field E]

/-- The inner loop: the block at `base`, offsets `m < half`. -/
theorem butterfly_one_mid_spec (inst : RingElement E) (hl : RingLawful inst)
    (half stride : Std.Usize) (data0 table : Slice E) (base : Std.Usize)
    (hfit : base.val + 2 * half.val ≤ data0.val.length)
    (htab : ∀ j < half.val, half.val - 1 + j < table.val.length) :
    two_adic.butterfly_layer_one_loop0_loop0 inst half data0 table base 0#usize ⦃ r =>
      r.val.length = data0.val.length ∧
      (∀ m < half.val,
        fn r (base.val + m) = fn data0 (base.val + m) +
          fn data0 (base.val + half.val + m) * fn table (half.val - 1 + m) ∧
        fn r (base.val + half.val + m) = fn data0 (base.val + m) -
          fn data0 (base.val + half.val + m) * fn table (half.val - 1 + m)) ∧
      ∀ m, (m < base.val ∨ base.val + 2 * half.val ≤ m) → fn r m = fn data0 m ⦄ := by
  unfold two_adic.butterfly_layer_one_loop0_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => half.val - p.2.val)
    (fun p => p.2.val ≤ half.val ∧ p.1.val.length = data0.val.length ∧
      (∀ m < p.2.val,
        fn p.1 (base.val + m) = fn data0 (base.val + m) +
          fn data0 (base.val + half.val + m) * fn table (half.val - 1 + m) ∧
        fn p.1 (base.val + half.val + m) = fn data0 (base.val + m) -
          fn data0 (base.val + half.val + m) * fn table (half.val - 1 + m)) ∧
      ∀ m, (m < base.val ∨ (base.val + p.2.val ≤ m ∧ m < base.val + half.val) ∨
        base.val + half.val + p.2.val ≤ m) → fn p.1 m = fn data0 m)
  · rintro ⟨d, j⟩ ⟨hj, hdl, hdone, hrest⟩
    simp only at hj hdl hdone hrest
    unfold two_adic.butterfly_layer_one_loop0_loop0.body
    simp only []
    by_cases hlt : j < half
    · rw [if_pos hlt]
      have hjv : j.val < half.val := by scalar_tac
      have hts := htab j.val hjv
      step as ⟨ i, hi ⟩
      step as ⟨ i0, hi0 ⟩
      step as ⟨ tw, htw1, htw ⟩
      step as ⟨ low, hlow ⟩
      step as ⟨ high, hhigh ⟩
      have hhighv : high.val = base.val + half.val + j.val := by rw [hhigh, hlow]; ring
      step as ⟨ u, hu1, hu ⟩
      step as ⟨ t, ht1, ht ⟩
      rw [hl.mul]
      simp only [bind_ok]
      rw [hl.sub]
      simp only [bind_ok]
      step as ⟨ d1, hd11, hd1 ⟩
      rw [hl.add]
      simp only [bind_ok]
      step as ⟨ s, hs1, hs ⟩
      step as ⟨ j1, hj1 ⟩
      have htwv : tw = fn table (half.val - 1 + j.val) := by
        rw [htw, fn_eq table _ (by scalar_tac), hi0, hi]
      have huv : u = fn data0 (base.val + j.val) := by
        rw [hu, fn_eq d _ (by scalar_tac), hlow]
        exact hrest _ (Or.inr (Or.inl ⟨le_refl _, by omega⟩))
      have htv : t = fn data0 (base.val + half.val + j.val) := by
        rw [ht, fn_eq d _ (by scalar_tac), hhighv]
        exact hrest _ (Or.inr (Or.inr (le_refl _)))
      have key : ∀ m, fn s m = if m = base.val + j.val then u + t * tw
          else if m = base.val + half.val + j.val then u - t * tw else fn d m := by
        intro m
        rw [hs, fn_set _ _ _ _ (by rw [hd1]; simp; scalar_tac), hd1,
          fn_set _ _ _ _ (by scalar_tac), hlow, hhighv]
      refine ⟨by scalar_tac, by rw [hs, hd1]; simp [hdl], ?_, ?_, by scalar_tac⟩
      · intro m hm
        rcases (show m < j.val ∨ m = j.val by scalar_tac) with h | h
        · rw [key, key, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega)]
          exact hdone m h
        · subst h
          rw [key, key, if_pos rfl, if_neg (by omega), if_pos rfl, huv, htv, htwv]
          exact ⟨rfl, rfl⟩
      · intro m hm
        rw [key, if_neg (by scalar_tac), if_neg (by scalar_tac)]
        exact hrest m (by scalar_tac)
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have hjh : j.val = half.val := by scalar_tac
      rw [hjh] at hdone hrest
      exact ⟨hdl, hdone, fun m hm => hrest m (by omega)⟩
  · refine ⟨by scalar_tac, rfl, fun m hm => by simp at hm, fun m _ => rfl⟩

/-- **One butterfly layer on a single row** is `IsLayer2` with `H = half`,
`B = stride` and the twiddle `table[half - 1 + j]` at offset `j`. -/
theorem butterfly_layer_one_spec (inst : RingElement E) (hl : RingLawful inst)
    (half stride : Std.Usize) (data table : Slice E)
    (hstride : 0 < stride.val) (hpos : 0 < half.val)
    (hlen : data.val.length = 2 * half.val * stride.val)
    (htab : ∀ j < half.val, half.val - 1 + j < table.val.length) :
    two_adic.butterfly_layer_one inst half stride data table ⦃ r =>
      r.val.length = data.val.length ∧
      IsLayer2 half.val stride.val (fun m => fn table (half.val - 1 + m)) (fn data) (fn r) ⦄ := by
  unfold two_adic.butterfly_layer_one
  have hmax : data.val.length ≤ Std.Usize.max := by scalar_tac
  unfold two_adic.butterfly_layer_one_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => stride.val - p.2.val)
    (fun p => p.2.val ≤ stride.val ∧ p.1.val.length = data.val.length ∧
      (∀ q < p.2.val, ∀ m < half.val,
        fn p.1 (2 * half.val * q + m) = fn data (2 * half.val * q + m) +
          fn data (2 * half.val * q + half.val + m) * fn table (half.val - 1 + m) ∧
        fn p.1 (2 * half.val * q + half.val + m) = fn data (2 * half.val * q + m) -
          fn data (2 * half.val * q + half.val + m) * fn table (half.val - 1 + m)) ∧
      ∀ m, 2 * half.val * p.2.val ≤ m → fn p.1 m = fn data m)
  · rintro ⟨d, block⟩ ⟨hb, hdl, hdone, hrest⟩
    simp only at hb hdl hdone hrest
    unfold two_adic.butterfly_layer_one_loop0.body
    simp only []
    by_cases hlt : block < stride
    · rw [if_pos hlt]
      have hbv : block.val < stride.val := by scalar_tac
      have hb1 : 2 * half.val * (block.val + 1) ≤ data.val.length := by
        rw [hlen]; exact Nat.mul_le_mul_left _ hbv
      rw [Nat.mul_succ] at hb1
      have hb2 : block.val * 2 ≤ Std.Usize.max := by
        have : block.val * 2 ≤ 2 * half.val * block.val := by nlinarith
        omega
      step as ⟨ i, hi ⟩
      have hpre : i.val * half.val ≤ Std.Usize.max := by
        have : i.val * half.val = 2 * half.val * block.val := by rw [hi]; ring
        omega
      step as ⟨ base, hbase ⟩
      have hbasev : base.val = 2 * half.val * block.val := by rw [hbase, hi]; ring
      step with butterfly_one_mid_spec inst hl half stride d table base
        (by rw [hdl, hbasev]; omega) htab as ⟨ d1, hd1l, hd1done, hd1rest ⟩
      step as ⟨ block1, hblock1 ⟩
      refine ⟨by scalar_tac, hd1l.trans hdl, ?_, ?_, by scalar_tac⟩
      · intro q hq m hm
        rcases (show q < block.val ∨ q = block.val by scalar_tac) with h | h
        · have : 2 * half.val * (q + 1) ≤ 2 * half.val * block.val := Nat.mul_le_mul_left _ h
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
      exact ⟨hdl, fun q hq j hj => hdone q (by omega) j hj⟩
  · refine ⟨by scalar_tac, rfl, fun q hq => by simp at hq, fun m _ => rfl⟩

end ark_transforms.refine
