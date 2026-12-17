import TwoAdic.Verification.Layer
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The butterfly layers on a single row

`butterfly_halves((low, high), twiddles)` replaces `low[j], high[j]` by
`u + t·v, u - t·v` (`butterfly_halves_spec`). `butterfly_block` cuts the block
at `base` into its two halves with `split_at_mut` and calls it, which is the
same as the butterflies of the block in place (`block_halves_spec`).
`butterfly_layer_one(half, stride, data, table)` runs it on every block and is
the model's `IsLayer2 half stride (j ↦ table[half - 1 + j])`
(`butterfly_layer_one_spec`). `butterfly_first` is the layer `half = 1` with
twiddle one (`butterfly_first_spec`). -/

namespace ark_transforms.refine
open ArkTransforms.TwoAdicModel

variable {E : Type} [Field E]

theorem fn_take (l : Slice E) (k n : ℕ) (s : Slice E) (hs : s.val = l.val.take k) (hn : n < k) :
    fn s n = fn l n := by
  unfold fn
  rw [hs]
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hn]

theorem fn_drop (l : Slice E) (k n : ℕ) (s : Slice E) (hs : s.val = l.val.drop k) :
    fn s n = fn l (k + n) := by
  unfold fn
  rw [hs]
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **`butterfly_halves`** on halves of length `H`, with at least `H`
twiddles. -/
theorem butterfly_halves_spec (inst : ark_interop.RingElement E) (hl : RingLawful inst)
    (low high twiddles : Slice E) (H : ℕ) (hlow : low.length = H) (hhigh : high.length = H)
    (htw : H ≤ twiddles.length) :
    two_adic.butterfly_halves inst (low, high) twiddles ⦃ low' high' =>
      low'.length = H ∧ high'.length = H ∧
      ∀ m < H, fn low' m = fn low m + fn high m * fn twiddles m ∧
        fn high' m = fn low m - fn high m * fn twiddles m ⦄ := by
  unfold two_adic.butterfly_halves
  simp only [Aeneas.Std.uncurry_apply_pair, core.slice.Slice.len,
    rust_primitives.slice.slice_length, bind_ok]
  have e0 := Slice.len_val low
  have e1 := Slice.len_val high
  have e2 := Slice.len_val twiddles
  rw [if_neg (by scalar_tac)]
  simp only [bind_ok]
  rw [if_neg (by scalar_tac)]
  simp only [bind_ok]
  generalize hc : Slice.len low = c0
  have hc0v : c0.val = H := by rw [← hc, e0, hlow]
  unfold two_adic.butterfly_halves_loop
  apply loop.spec_decr_nat (fun p : Slice E × Slice E × Std.Usize => H - p.2.2.val)
    (fun p => p.2.2.val ≤ H ∧ p.1.length = H ∧ p.2.1.length = H ∧
      (∀ m < p.2.2.val, fn p.1 m = fn low m + fn high m * fn twiddles m ∧
        fn p.2.1 m = fn low m - fn high m * fn twiddles m) ∧
      ∀ m, p.2.2.val ≤ m → fn p.1 m = fn low m ∧ fn p.2.1 m = fn high m)
  · rintro ⟨l, h, j⟩ ⟨hj, hll, hhl, hdone, hrest⟩
    simp only at hj hll hhl hdone hrest
    unfold two_adic.butterfly_halves_loop.body
    simp only []
    by_cases hlt : j < c0
    · rw [if_pos hlt]
      have hjv : j.val < H := by scalar_tac
      step as ⟨ u, hu1, hu ⟩
      step as ⟨ t, ht1, ht ⟩
      step as ⟨ tw, htw1, htwv ⟩
      rw [hl.mul]
      simp only [bind_ok]
      rw [hl.sub]
      simp only [bind_ok]
      step as ⟨ h1, hh11, hh1 ⟩
      rw [hl.add]
      simp only [bind_ok]
      step as ⟨ l1, hl11, hl1 ⟩
      step as ⟨ j1, hj1 ⟩
      have huv : u = fn low j.val := by
        rw [hu, fn_eq l _ (by scalar_tac)]; exact (hrest _ (le_refl _)).1
      have htv : t = fn high j.val := by
        rw [ht, fn_eq h _ (by scalar_tac)]; exact (hrest _ (le_refl _)).2
      have htwv' : tw = fn twiddles j.val := by
        rw [htwv, fn_eq twiddles _ (by scalar_tac)]
      have kl : ∀ m, fn l1 m = if m = j.val then u + t * tw else fn l m := by
        intro m; rw [hl1, fn_set _ _ _ _ (by scalar_tac)]
      have kh : ∀ m, fn h1 m = if m = j.val then u - t * tw else fn h m := by
        intro m; rw [hh1, fn_set _ _ _ _ (by scalar_tac)]
      refine ⟨by scalar_tac, by rw [hl1]; simp [hll], by rw [hh1]; simp [hhl], ?_, ?_,
        by scalar_tac⟩
      · intro m hm
        rcases (show m < j.val ∨ m = j.val by scalar_tac) with hmj | hmj
        · rw [kl, kh, if_neg (by omega), if_neg (by omega)]
          exact hdone m hmj
        · subst hmj
          rw [kl, kh, if_pos rfl, if_pos rfl, huv, htv, htwv']
          exact ⟨rfl, rfl⟩
      · intro m hm
        rw [kl, kh, if_neg (by scalar_tac), if_neg (by scalar_tac)]
        exact hrest m (by scalar_tac)
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have hjh : j.val = H := by scalar_tac
      rw [hjh] at hdone
      exact ⟨hll, hhl, hdone⟩
  · exact ⟨by simp, hlow, hhigh, fun m hm => by simp at hm, fun m _ => ⟨rfl, rfl⟩⟩

/-- **`butterfly_block`**: the butterflies of the block of `2 · half` entries
at `base`, with twiddle `table[half - 1 + m]` at offset `m`; the entries
outside the block are unchanged. -/
theorem block_halves_spec (inst : ark_interop.RingElement E) (hl : RingLawful inst)
    (data0 : Slice E) (base half : Std.Usize) (table : Slice E) (hpos : 0 < half.val)
    (hfit : base.val + 2 * half.val ≤ data0.val.length)
    (htab : 2 * half.val - 1 ≤ table.val.length) :
    two_adic.butterfly_block inst data0 base half table ⦃ r =>
      r.val.length = data0.val.length ∧
      (∀ m < half.val,
        fn r (base.val + m) = fn data0 (base.val + m) +
          fn data0 (base.val + half.val + m) * fn table (half.val - 1 + m) ∧
        fn r (base.val + half.val + m) = fn data0 (base.val + m) -
          fn data0 (base.val + half.val + m) * fn table (half.val - 1 + m)) ∧
      ∀ m, (m < base.val ∨ base.val + 2 * half.val ≤ m) → fn r m = fn data0 m ⦄ := by
  unfold two_adic.butterfly_block
  simp only [core.slice.Slice.split_at_mut, rust_primitives.slice.slice_split_at_mut,
    core.slice.Slice.split_at, rust_primitives.slice.slice_split_at]
  step as ⟨ s0, r0, back0, hs0l, hr0l, hs0, hr0, hback0 ⟩
  step as ⟨ lo, r1, back1, hlowl, hr1l, hlow, hr1, hback1 ⟩
  step as ⟨ hi0, s1, back2, hhighl, hs1l, hhigh, hs1, hback2 ⟩
  step as ⟨ i, hi ⟩
  step as ⟨ t0, tw, ht0l, htwl, ht0, htw ⟩
  step with butterfly_halves_spec inst hl lo hi0 tw half.val hlowl hhighl (by scalar_tac)
    as ⟨ low1, high1, hlow1l, hhigh1l, hbf ⟩
  obtain ⟨hr2v, hr2l⟩ := hback2 high1 s1 hhigh1l hs1l
  obtain ⟨hr3v, hr3l⟩ := hback1 low1 (back2 (high1, s1)) hlow1l (by rw [hr2l]; exact hr1l)
  obtain ⟨hrv, hrl⟩ := hback0 s0 (back1 (low1, back2 (high1, s1))) hs0l
    (by rw [hr3l]; exact hr0l)
  -- The entries of the result, piece by piece.
  have hlen0 : s0.val.length = base.val := hs0l
  have hlenl : low1.val.length = half.val := hlow1l
  have hlenh : high1.val.length = half.val := hhigh1l
  have fr : ∀ m, fn (back0 (s0, back1 (low1, back2 (high1, s1)))) m =
      if m < base.val then fn s0 m
      else if m < base.val + half.val then fn low1 (m - base.val)
      else if m < base.val + 2 * half.val then fn high1 (m - base.val - half.val)
      else fn s1 (m - base.val - 2 * half.val) := by
    intro m
    unfold fn
    rw [hrv, hr3v, hr2v]
    by_cases h1 : m < base.val
    · rw [if_pos h1, getD_append_left' _ _ _ (by omega)]
    · rw [if_neg h1, getD_append_right' _ _ _ (by omega), hlen0]
      by_cases h2 : m < base.val + half.val
      · rw [if_pos h2, getD_append_left' _ _ _ (by omega)]
      · rw [if_neg h2, getD_append_right' _ _ _ (by omega), hlenl]
        by_cases h3 : m < base.val + 2 * half.val
        · rw [if_pos h3, getD_append_left' _ _ _ (by omega)]
          try (congr 1; omega)
        · rw [if_neg h3, getD_append_right' _ _ _ (by omega), hlenh]
          try (congr 1; omega)
  -- The pieces in terms of `data0` and `table`.
  have fs0 : ∀ m < base.val, fn s0 m = fn data0 m := fun m hm =>
    fn_take data0 base.val m s0 hs0 hm
  have flow : ∀ m < half.val, fn lo m = fn data0 (base.val + m) := by
    intro m hm
    rw [fn_take r0 half.val m lo hlow hm, fn_drop data0 base.val m r0 hr0]
  have fhigh : ∀ m < half.val, fn hi0 m = fn data0 (base.val + half.val + m) := by
    intro m hm
    rw [fn_take r1 half.val m hi0 hhigh hm, fn_drop r0 half.val m r1 hr1,
      fn_drop data0 base.val _ r0 hr0, Nat.add_assoc]
  have fs1 : ∀ m, fn s1 m = fn data0 (base.val + 2 * half.val + m) := by
    intro m
    rw [fn_drop r1 half.val m s1 hs1, fn_drop r0 half.val _ r1 hr1,
      fn_drop data0 base.val _ r0 hr0]
    congr 1; omega
  have ftw : ∀ m < half.val, fn tw m = fn table (half.val - 1 + m) := by
    intro m _
    rw [fn_drop table i.val m tw htw, hi]
  refine ⟨hrl, fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨e1, e2⟩ := hbf m hm
    rw [fr, fr, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), show base.val + m - base.val = m by omega,
      show base.val + half.val + m - base.val - half.val = m by omega, e1, e2, flow m hm,
      fhigh m hm, ftw m hm]
    exact ⟨rfl, rfl⟩
  · rw [fr]
    rcases hm with hm | hm
    · rw [if_pos hm, fs0 m hm]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), fs1]
      congr 1; omega

/-- **One butterfly layer on a single row** is `IsLayer2` with `H = half`,
`B = stride` and the twiddle `table[half - 1 + j]` at offset `j`. -/
theorem butterfly_layer_one_spec (inst : ark_interop.RingElement E) (hl : RingLawful inst)
    (half stride : Std.Usize) (data table : Slice E)
    (hstride : 0 < stride.val) (hpos : 0 < half.val)
    (hlen : data.val.length = 2 * half.val * stride.val)
    (htab : 2 * half.val - 1 ≤ table.val.length) :
    two_adic.butterfly_layer_one inst half stride data table ⦃ r =>
      r.val.length = data.val.length ∧
      IsLayer2 half.val stride.val (fun m => fn table (half.val - 1 + m)) (fn data) (fn r) ⦄ := by
  unfold two_adic.butterfly_layer_one
  have hmax : data.val.length ≤ Std.Usize.max := by scalar_tac
  unfold two_adic.butterfly_layer_one_loop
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
    unfold two_adic.butterfly_layer_one_loop.body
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
      step with block_halves_spec inst hl d base half table hpos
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

/-- **`butterfly_first`**: on `2 · B` entries, the layer `half = 1` with
twiddle one. -/
theorem butterfly_first_spec (inst : ark_interop.RingElement E) (hl : RingLawful inst)
    (data : Slice E) (B : ℕ) (hlen : data.val.length = 2 * B)
    (hmax : data.val.length < Std.Usize.max) :
    two_adic.butterfly_first inst data ⦃ r =>
      r.val.length = data.val.length ∧ IsLayer2 1 B (fun _ => 1) (fn data) (fn r) ⦄ := by
  unfold two_adic.butterfly_first two_adic.butterfly_first_loop
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => 2 * B - p.2.val)
    (fun p => ∃ q, p.2.val = 2 * q ∧ q ≤ B ∧ p.1.val.length = data.val.length ∧
      (∀ q' < q, fn p.1 (2 * q') = fn data (2 * q') + fn data (2 * q' + 1) ∧
        fn p.1 (2 * q' + 1) = fn data (2 * q') - fn data (2 * q' + 1)) ∧
      ∀ m, 2 * q ≤ m → fn p.1 m = fn data m)
  · rintro ⟨d, i⟩ ⟨q, hiq, hq, hdl, hdone, hrest⟩
    simp only at hiq hdl hdone hrest
    unfold two_adic.butterfly_first_loop.body
    simp only []
    step as ⟨ i1, hi1 ⟩
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    have hlenv := Slice.len_val d
    by_cases hlt : i1 < Slice.len d
    · rw [if_pos hlt]
      have hqB : q < B := by scalar_tac
      step as ⟨ u, hu1, hu ⟩
      step as ⟨ v, hv1, hv ⟩
      rw [hl.add]
      simp only [bind_ok]
      step as ⟨ d1, hd11, hd1 ⟩
      rw [hl.sub]
      simp only [bind_ok]
      step as ⟨ s, hs1, hs ⟩
      step as ⟨ i2, hi2 ⟩
      have huv : u = fn data (2 * q) := by
        rw [hu, fn_eq d _ (by scalar_tac), hiq]; exact hrest _ (le_refl _)
      have hvv : v = fn data (2 * q + 1) := by
        rw [hv, fn_eq d _ (by scalar_tac), hi1, hiq]; exact hrest _ (by omega)
      have key : ∀ m, fn s m = if m = 2 * q + 1 then u - v
          else if m = 2 * q then u + v else fn d m := by
        intro m
        rw [hs, fn_set _ _ _ _ (by rw [hd1]; simp; scalar_tac), hd1,
          fn_set _ _ _ _ (by scalar_tac), hi1, hiq]
      refine ⟨⟨q + 1, by rw [hi2, hiq]; ring, by omega, by rw [hs, hd1]; simp [hdl], ?_, ?_⟩,
        by scalar_tac⟩
      · intro q' hq'
        rcases (show q' < q ∨ q' = q by omega) with h | h
        · rw [key, key, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega)]
          exact hdone q' h
        · subst h
          rw [key, key, if_neg (by omega), if_pos rfl, if_pos rfl, huv, hvv]
          exact ⟨rfl, rfl⟩
      · intro m hm
        rw [key, if_neg (by omega), if_neg (by omega)]
        exact hrest m (by omega)
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have hqB : q = B := by scalar_tac
      subst hqB
      refine ⟨hdl, fun q' hq' j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      obtain ⟨e1, e2⟩ := hdone q' hq'
      simp only [Nat.mul_one, Nat.add_zero, mul_one]
      exact ⟨e1, e2⟩
  · exact ⟨0, by simp, by omega, rfl, fun q' hq' => by omega, fun m _ => rfl⟩

end ark_transforms.refine
