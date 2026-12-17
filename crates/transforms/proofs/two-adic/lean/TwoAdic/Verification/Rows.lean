import TwoAdic.Verification.Transform
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # `forward_rows` and `inverse_rows`

The layout is entry-major: entry `j` of row `k` is at `j * rows + k`.

* `forward_rows_eval`: entry `i` of every row becomes `∑_j c_j (shift ω^i)^j`
  for the row's coefficients `c`.
* `forward_rows_evalCode`: for a message `c` of length `k ≤ 2^n` padded with
  zeros, that is the model's `evalCode` (z-lean's Reed–Solomon codeword).
* `inverse_rows_interpolate`: the output `c` of `inverse_rows` evaluates back
  to the input; `inverse_rows_eval`: on an evaluation of `c` it returns `c`.
* `inverse_rows_forward_rows`, `forward_rows_inverse_rows`: each undoes the
  other.
* `forward_rows_error_spec`, `inverse_rows_error_spec`: zero rows give
  `Err(Rows)`, a length other than `2^n · rows` gives `Err(Length)`, and the
  data comes back unchanged. -/

namespace ark_transforms.refine
open ArkTransforms.TwoAdicModel

variable {E : Type} [Field E]

theorem slice_ext_fn (a b : Slice E) (hl : a.val.length = b.val.length)
    (h : ∀ n < a.val.length, fn a n = fn b n) : a = b := by
  apply Slice.ext
  refine List.ext_getElem hl (fun n h1 h2 => ?_)
  rw [fn_eq a n h1, fn_eq b n h2]
  exact h n h1

/-- Every index below `N * R` is `x * R + k` with `x < N`, `k < R`. -/
theorem idx_split {N R m : ℕ} (h : m < N * R) :
    m / R < N ∧ m % R < R ∧ m = m / R * R + m % R := by
  have hR : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0] at h; simp at h
    · exact h0
  refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h), Nat.mod_lt _ hR, ?_⟩
  rw [mul_comm, Nat.div_add_mod]

theorem table_fn (v : alloc.vec.Vec E) (s : Slice E) (hs : s.val = v.val) (len : ℕ) (ω : E)
    (hlen : v.val.length = len) (hv : ∀ j < len, v.val.getD j 0 = ω ^ j) :
    len ≤ s.val.length ∧ ∀ j < len, fn s j = ω ^ j := by
  refine ⟨by rw [hs, hlen], fun j hj => ?_⟩
  unfold fn
  rw [hs]
  exact hv j hj

theorem check_shape_ok' (size rows len : Std.Usize) (hrows : 0 < rows.val)
    (h : size.val * rows.val = len.val) :
    check_shape size rows len ⦃ r => r = core.result.Result.Ok () ⦄ := by
  refine WP.spec_mono (check_shape_spec size rows len) ?_
  intro r hr
  rw [if_neg (by omega), if_pos h] at hr
  exact hr

open Classical in
/-- `forward_rows` runs the scaling by `shift^j` and the transform with the
powers of `ω`, row by row in the model's terms. -/
theorem forward_rows_spec (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (rows : Std.Usize) (hrows : 0 < rows.val) (data : Slice E)
    (hlen : data.val.length = 2 ^ n * rows.val) :
    two_adic.TwoAdic.Insts.Ark_transformsDomain.forward_rows inst self rows data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = data.val.length ∧
      ∀ k < rows.val, ∃ D : ℕ → ℕ → E,
        IsBitRevPerm n (fun j => fn data (j * rows.val + k) * shift ^ j) (D 0) ∧
        D n = row r.2 rows.val k ∧
        ∀ s < n, IsLayer2 (2 ^ s) (2 ^ (n - s - 1)) (fun j => ω ^ (j * 2 ^ (n - s - 1)))
          (D s) (D (s + 1)) ⦄ := by
  unfold two_adic.TwoAdic.Insts.Ark_transformsDomain.forward_rows
  step with points_spec inst self ω shift n wf as ⟨ pts, hpts ⟩
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  step with check_shape_ok' pts rows data.len hrows (by rw [hpts, ← hlen]; simp) as ⟨ r, hr ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_tc_ok, bind_ok]
  rw [hl.one]
  simp only [bind_ok]
  rw [hl.ne_spec]
  simp only [bind_ok]
  -- After the optional scaling, row `k` holds `c_j · shift^j`.
  have hscaled : (if decide (self.shift ≠ 1) = true then
      (do
        let s ← alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref self.shift_powers
        two_adic.scale_entries inst.RingElementInst rows data s) else ok data) ⦃ d1 =>
      d1.val.length = data.val.length ∧ ∀ k < rows.val, ∀ x < 2 ^ n,
        row d1 rows.val k x = fn data (x * rows.val + k) * shift ^ x ⦄ := by
    by_cases hs : self.shift = 1
    · have : decide (self.shift ≠ 1) = false := by simp [hs]
      rw [this]
      simp only [Bool.false_eq_true, if_false]
      refine (WP.spec_ok _).mpr ⟨rfl, fun k hk x hx => ?_⟩
      rw [← wf.shift_eq, hs, one_pow, mul_one]
      rfl
    · have : decide (self.shift ≠ 1) = true := by simp [hs]
      rw [this, if_pos rfl]
      have hne : shift ≠ 1 := by rw [← wf.shift_eq]; exact hs
      step with vec_deref_spec as ⟨ t, ht ⟩
      have htl : t.val.length = 2 ^ n := by rw [ht]; exact wf.len_shift_powers hne
      refine WP.spec_mono (scale_entries_spec inst.RingElementInst hl rows data t (2 ^ n)
        hrows hlen (by rw [htl])) ?_
      rintro d1 ⟨h1, h2⟩
      refine ⟨h1, fun k hk x hx => ?_⟩
      rw [row, h2 x hx k hk]
      congr 1
      unfold fn
      rw [ht]
      exact wf.shift_powers x (by rw [wf.len_shift_powers hne]; exact hx)
  step with hscaled as ⟨ d1, hd1l, hd1 ⟩
  step with vec_deref_spec as ⟨ s, hs ⟩
  have htabl : 2 ^ n - 1 ≤ s.val.length := by rw [hs]; exact wf.len_layers
  have htab : ∀ s' < n, ∀ j < 2 ^ s', fn s (2 ^ s' - 1 + j) = ω ^ (j * 2 ^ (n - s' - 1)) := by
    intro s' hs' j hj
    unfold fn
    rw [hs]
    exact wf.layers s' hs' j hj
  step with transform_spec inst hl self ω shift n wf rows hrows d1 s (by rw [hd1l, hlen]) ω
    htabl htab as ⟨ d2, hd2l, hd2 ⟩
  refine ⟨hd2l.trans hd1l, fun k hk => ?_⟩
  obtain ⟨D, h0, hn, hD⟩ := hd2 k hk
  exact ⟨D, IsBitRevPerm.congr h0 (fun x hx => hd1 k hk x hx), hn, hD⟩

/-- **`forward_rows` evaluates every row.** On a `TwoAdic` that `coset(ω, n,
shift)` built, with `rows ≥ 1` and `2^n · rows` entries, `forward_rows`
returns `Ok`, and entry `i` of row `k` becomes `∑_{j < 2^n} c_j · (shift ·
ω^i)^j`, where `c` is row `k` of the input. -/
theorem forward_rows_eval (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (rows : Std.Usize) (hrows : 0 < rows.val) (data : Slice E)
    (hlen : data.val.length = 2 ^ n * rows.val) :
    two_adic.TwoAdic.Insts.Ark_transformsDomain.forward_rows inst self rows data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = data.val.length ∧
      ∀ k < rows.val, ∀ i < 2 ^ n, fn r.2 (i * rows.val + k) =
        ∑ j ∈ Finset.range (2 ^ n), fn data (j * rows.val + k) * (shift * ω ^ i) ^ j ⦄ := by
  refine WP.spec_mono (forward_rows_spec inst hl self ω shift n wf rows hrows data hlen) ?_
  rintro r ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun k hk i hi => ?_⟩
  obtain ⟨D, h0, hn, hD⟩ := h3 k hk
  have := forward_eval n ω shift wf.primitive (fun j => fn data (j * rows.val + k)) D h0 hD i hi
  rw [hn] at this
  exact this

/-- **`forward_rows` computes the Reed–Solomon codeword** of a message of
length `k ≤ 2^n` padded with zeros: row `r` of the output is the model's
`evalCode n ω shift c_r`, the evaluations of the polynomial `∑_j c_r j X^j`
at the points `shift · ω^i` (z-lean's `reedSolomonLinearMap` by
`evalCode_eq_linearMap`). -/
theorem forward_rows_evalCode (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (rows : Std.Usize) (hrows : 0 < rows.val) (data : Slice E)
    (hlen : data.val.length = 2 ^ n * rows.val) (k : ℕ) (hk : k ≤ 2 ^ n)
    (c : ℕ → Fin k → E)
    (hdata : ∀ r < rows.val, ∀ j < 2 ^ n, fn data (j * rows.val + r) = pad (c r) j) :
    two_adic.TwoAdic.Insts.Ark_transformsDomain.forward_rows inst self rows data ⦃ res =>
      res.1 = core.result.Result.Ok () ∧ res.2.val.length = data.val.length ∧
      ∀ r < rows.val, ∀ i : Fin (2 ^ n),
        fn res.2 (i * rows.val + r) = evalCode n ω shift (c r) i ⦄ := by
  refine WP.spec_mono (forward_rows_eval inst hl self ω shift n wf rows hrows data hlen) ?_
  rintro res ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun r hr i => ?_⟩
  rw [h3 r hr i i.isLt, ← sum_pad_eq_evalCode n ω shift hk (c r) i]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [hdata r hr j (Finset.mem_range.mp hj)]

open Classical in
/-- `inverse_rows` runs the transform with the powers of `ω⁻¹`, then the
scaling by `(2^n)⁻¹ · shift⁻¹^j`, row by row in the model's terms. -/
theorem inverse_rows_spec (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (rows : Std.Usize) (hrows : 0 < rows.val) (data : Slice E)
    (hlen : data.val.length = 2 ^ n * rows.val) :
    two_adic.TwoAdic.Insts.Ark_transformsDomain.inverse_rows inst self rows data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = data.val.length ∧
      ∀ k < rows.val, ∃ D : ℕ → ℕ → E,
        IsBitRevPerm n (row data rows.val k) (D 0) ∧
        (∀ s < n, IsLayer2 (2 ^ s) (2 ^ (n - s - 1)) (fun j => ω⁻¹ ^ (j * 2 ^ (n - s - 1)))
          (D s) (D (s + 1))) ∧
        ∀ i < 2 ^ n, fn r.2 (i * rows.val + k) = D n i * ((2 : E) ^ n)⁻¹ * shift⁻¹ ^ i ⦄ := by
  unfold two_adic.TwoAdic.Insts.Ark_transformsDomain.inverse_rows
  step with points_spec inst self ω shift n wf as ⟨ pts, hpts ⟩
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  step with check_shape_ok' pts rows data.len hrows (by rw [hpts, ← hlen]; simp) as ⟨ r, hr ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_tc_ok, bind_ok]
  step with vec_deref_spec as ⟨ s, hs ⟩
  have htabl : 2 ^ n - 1 ≤ s.val.length := by rw [hs]; exact wf.len_inverse_layers
  have htab : ∀ s' < n, ∀ j < 2 ^ s', fn s (2 ^ s' - 1 + j) = ω⁻¹ ^ (j * 2 ^ (n - s' - 1)) := by
    intro s' hs' j hj
    unfold fn
    rw [hs]
    exact wf.inverse_layers s' hs' j hj
  step with transform_spec inst hl self ω shift n wf rows hrows data s hlen ω⁻¹
    htabl htab as ⟨ d1, hd1l, hd1 ⟩
  rw [hl.one]
  simp only [bind_ok]
  rw [hl.ne_spec]
  simp only [bind_ok]
  have finish : ∀ d3 : Slice E, d3.val.length = data.val.length →
      (∀ k < rows.val, ∀ i < 2 ^ n,
        fn d3 (i * rows.val + k) = fn d1 (i * rows.val + k) * (((2 : E) ^ n)⁻¹ * shift⁻¹ ^ i)) →
      ∀ k < rows.val, ∃ D : ℕ → ℕ → E,
        IsBitRevPerm n (row data rows.val k) (D 0) ∧
        (∀ s < n, IsLayer2 (2 ^ s) (2 ^ (n - s - 1)) (fun j => ω⁻¹ ^ (j * 2 ^ (n - s - 1)))
          (D s) (D (s + 1))) ∧
        ∀ i < 2 ^ n, fn d3 (i * rows.val + k) = D n i * ((2 : E) ^ n)⁻¹ * shift⁻¹ ^ i := by
    intro d3 _ h3 k hk
    obtain ⟨D, h0, hn, hD⟩ := hd1 k hk
    refine ⟨D, h0, hD, fun i hi => ?_⟩
    rw [h3 k hk i hi, hn, mul_assoc]
    rfl
  by_cases hs1 : self.shift = 1
  · -- No shift: one multiplication by `size_inverse`.
    have : decide (self.shift ≠ 1) = false := by simp [hs1]
    rw [this]
    simp only [Bool.false_eq_true, if_false]
    step with inverse_rows_loop_spec inst hl self.size_inverse d1 as ⟨ d2, hd2l, hd2 ⟩
    refine ⟨hd2l.trans hd1l, finish d2 (hd2l.trans hd1l) ?_⟩
    intro k hk i hi
    rw [hd2 _ (by rw [hd1l, hlen]; exact idx_lt hi hk), wf.size_inverse, ← wf.shift_eq, hs1,
      inv_one, one_pow, mul_one]
  · -- A shift: the table holds `size_inverse · shift⁻¹^i`.
    have : decide (self.shift ≠ 1) = true := by simp [hs1]
    rw [this, if_pos rfl]
    have hne : shift ≠ 1 := by rw [← wf.shift_eq]; exact hs1
    step with vec_deref_spec as ⟨ t, ht ⟩
    have htl : t.val.length = 2 ^ n := by rw [ht]; exact wf.len_inverse_scale hne
    step with scale_entries_spec inst.RingElementInst hl rows d1 t (2 ^ n)
      hrows (by rw [hd1l, hlen]) (by rw [htl]) as ⟨ d3, hd3l, hd3 ⟩
    refine ⟨hd3l.trans hd1l, finish d3 (hd3l.trans hd1l) ?_⟩
    intro k hk i hi
    rw [hd3 i hi k hk]
    congr 1
    unfold fn
    rw [ht]
    exact wf.inverse_scale i (by rw [wf.len_inverse_scale hne]; exact hi)

/-- **`inverse_rows` interpolates.** It returns `Ok(c)` whose rows evaluate
back to the input rows: `∑_{j < 2^n} c_j (shift · ω^i)^j` is entry `i` of the
row. -/
theorem inverse_rows_interpolate (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (rows : Std.Usize) (hrows : 0 < rows.val) (data : Slice E)
    (hlen : data.val.length = 2 ^ n * rows.val) :
    two_adic.TwoAdic.Insts.Ark_transformsDomain.inverse_rows inst self rows data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = data.val.length ∧
      ∀ k < rows.val, ∀ i < 2 ^ n,
        ∑ j ∈ Finset.range (2 ^ n), fn r.2 (j * rows.val + k) * (shift * ω ^ i) ^ j =
          fn data (i * rows.val + k) ⦄ := by
  refine WP.spec_mono (inverse_rows_spec inst hl self ω shift n wf rows hrows data hlen) ?_
  rintro r ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun k hk i hi => ?_⟩
  obtain ⟨D, h0, hD, he⟩ := h3 k hk
  rw [Finset.sum_congr rfl (fun j hj => by rw [he j (Finset.mem_range.mp hj)])]
  exact forward_inverse n ω shift wf.primitive wf.shift_ne _ D h0 hD i hi

/-- **`inverse_rows` returns the coefficients.** If row `k` of the input is
the evaluation of the polynomial `∑_j c_j X^j` at the points, the output row
is `c`. -/
theorem inverse_rows_eval (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (rows : Std.Usize) (hrows : 0 < rows.val) (data : Slice E)
    (hlen : data.val.length = 2 ^ n * rows.val) (c : ℕ → ℕ → E)
    (hdata : ∀ k < rows.val, ∀ i < 2 ^ n, fn data (i * rows.val + k) =
      ∑ j ∈ Finset.range (2 ^ n), c k j * (shift * ω ^ i) ^ j) :
    two_adic.TwoAdic.Insts.Ark_transformsDomain.inverse_rows inst self rows data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = data.val.length ∧
      ∀ k < rows.val, ∀ i < 2 ^ n, fn r.2 (i * rows.val + k) = c k i ⦄ := by
  refine WP.spec_mono (inverse_rows_spec inst hl self ω shift n wf rows hrows data hlen) ?_
  rintro r ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun k hk i hi => ?_⟩
  obtain ⟨D, h0, hD, he⟩ := h3 k hk
  rw [he i hi]
  exact inverse_eval n ω shift wf.primitive wf.shift_ne (c k) (row data rows.val k)
    (fun i hi => hdata k hk i hi) D h0 hD i hi

/-- **`inverse_rows` undoes `forward_rows`.** Both return `Ok` and the data
comes back unchanged. -/
theorem inverse_rows_forward_rows (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (rows : Std.Usize) (hrows : 0 < rows.val) (data : Slice E)
    (hlen : data.val.length = 2 ^ n * rows.val) :
    (do
      let r1 ← two_adic.TwoAdic.Insts.Ark_transformsDomain.forward_rows inst self rows data
      let r2 ← two_adic.TwoAdic.Insts.Ark_transformsDomain.inverse_rows inst self rows r1.2
      ok (r1.1, r2)) ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.1 = core.result.Result.Ok () ∧ r.2.2 = data ⦄ := by
  step with forward_rows_eval inst hl self ω shift n wf rows hrows data hlen as ⟨ r1, h1, hl1, hf ⟩
  step with inverse_rows_eval inst hl self ω shift n wf rows hrows r1.2 (by rw [hl1, hlen])
    (fun k j => fn data (j * rows.val + k)) hf as ⟨ r2, h2, hl2, hi ⟩
  refine ⟨h1, h2, slice_ext_fn _ _ (by rw [hl2, hl1]) (fun m hm => ?_)⟩
  rw [hl2, hl1, hlen] at hm
  obtain ⟨h1', h2', e⟩ := idx_split hm
  rw [e]
  exact hi _ h2' _ h1'

/-- **`forward_rows` undoes `inverse_rows`.** Both return `Ok` and the data
comes back unchanged. -/
theorem forward_rows_inverse_rows (inst : ark_interop.FieldElement E) (hl : RingLawful inst.RingElementInst)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (rows : Std.Usize) (hrows : 0 < rows.val) (data : Slice E)
    (hlen : data.val.length = 2 ^ n * rows.val) :
    (do
      let r1 ← two_adic.TwoAdic.Insts.Ark_transformsDomain.inverse_rows inst self rows data
      let r2 ← two_adic.TwoAdic.Insts.Ark_transformsDomain.forward_rows inst self rows r1.2
      ok (r1.1, r2)) ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.1 = core.result.Result.Ok () ∧ r.2.2 = data ⦄ := by
  step with inverse_rows_interpolate inst hl self ω shift n wf rows hrows data hlen
    as ⟨ r1, h1, hl1, hi ⟩
  step with forward_rows_eval inst hl self ω shift n wf rows hrows r1.2 (by rw [hl1, hlen])
    as ⟨ r2, h2, hl2, hf ⟩
  refine ⟨h1, h2, slice_ext_fn _ _ (by rw [hl2, hl1]) (fun m hm => ?_)⟩
  rw [hl2, hl1, hlen] at hm
  obtain ⟨h1', h2', e⟩ := idx_split hm
  rw [e, hf _ h2' _ h1', hi _ h2' _ h1']

/-! ## Error paths -/

theorem forward_rows_err (inst : ark_interop.FieldElement E)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (rows : Std.Usize) (data : Slice E) (e : Error)
    (hc : ∀ pts : Std.Usize, pts.val = 2 ^ n →
      check_shape pts rows data.len ⦃ r => r = core.result.Result.Err e ⦄) :
    two_adic.TwoAdic.Insts.Ark_transformsDomain.forward_rows inst self rows data ⦃ r =>
      r = (core.result.Result.Err e, data) ⦄ := by
  unfold two_adic.TwoAdic.Insts.Ark_transformsDomain.forward_rows
  step with points_spec inst self ω shift n wf as ⟨ pts, hpts ⟩
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  step with hc pts hpts as ⟨ r, hr ⟩
  subst hr
  simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket, core.convert.From.Blanket.from, WP.spec_ok]

theorem inverse_rows_err (inst : ark_interop.FieldElement E)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (rows : Std.Usize) (data : Slice E) (e : Error)
    (hc : ∀ pts : Std.Usize, pts.val = 2 ^ n →
      check_shape pts rows data.len ⦃ r => r = core.result.Result.Err e ⦄) :
    two_adic.TwoAdic.Insts.Ark_transformsDomain.inverse_rows inst self rows data ⦃ r =>
      r = (core.result.Result.Err e, data) ⦄ := by
  unfold two_adic.TwoAdic.Insts.Ark_transformsDomain.inverse_rows
  step with points_spec inst self ω shift n wf as ⟨ pts, hpts ⟩
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  step with hc pts hpts as ⟨ r, hr ⟩
  subst hr
  simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket, core.convert.From.Blanket.from, WP.spec_ok]

theorem check_shape_bad (size rows len : Std.Usize) :
    check_shape size rows len ⦃ r =>
      (rows.val = 0 → r = core.result.Result.Err Error.Rows) ∧
      (rows.val ≠ 0 → size.val * rows.val ≠ len.val → r = core.result.Result.Err Error.Length) ⦄ := by
  refine WP.spec_mono (check_shape_spec size rows len) ?_
  intro r hr
  refine ⟨fun h0 => by rw [if_pos h0] at hr; exact hr, fun h0 hm => ?_⟩
  rw [if_neg h0, if_neg hm] at hr
  exact hr

/-- **The error paths of `forward_rows`**: zero rows give `Err(Rows)`; rows
but a length other than `2^n · rows` give `Err(Length)`; `data` is returned
unchanged. -/
theorem forward_rows_error_spec (inst : ark_interop.FieldElement E)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (rows : Std.Usize) (data : Slice E) :
    (rows.val = 0 →
      two_adic.TwoAdic.Insts.Ark_transformsDomain.forward_rows inst self rows data ⦃ r =>
        r = (core.result.Result.Err Error.Rows, data) ⦄) ∧
    (rows.val ≠ 0 → data.val.length ≠ 2 ^ n * rows.val →
      two_adic.TwoAdic.Insts.Ark_transformsDomain.forward_rows inst self rows data ⦃ r =>
        r = (core.result.Result.Err Error.Length, data) ⦄) := by
  refine ⟨fun h0 => forward_rows_err inst self ω shift n wf rows data _ (fun pts _ =>
      WP.spec_mono (check_shape_bad pts rows data.len) (fun r hr => hr.1 h0)),
    fun h0 hm => forward_rows_err inst self ω shift n wf rows data _ (fun pts hpts =>
      WP.spec_mono (check_shape_bad pts rows data.len)
        (fun r hr => hr.2 h0 (by rw [hpts]; simpa using Ne.symm hm)))⟩

/-- **The error paths of `inverse_rows`**, as for `forward_rows`. -/
theorem inverse_rows_error_spec (inst : ark_interop.FieldElement E)
    (self : two_adic.TwoAdic E) (ω shift : E) (n : ℕ) (wf : WF self ω shift n)
    (rows : Std.Usize) (data : Slice E) :
    (rows.val = 0 →
      two_adic.TwoAdic.Insts.Ark_transformsDomain.inverse_rows inst self rows data ⦃ r =>
        r = (core.result.Result.Err Error.Rows, data) ⦄) ∧
    (rows.val ≠ 0 → data.val.length ≠ 2 ^ n * rows.val →
      two_adic.TwoAdic.Insts.Ark_transformsDomain.inverse_rows inst self rows data ⦃ r =>
        r = (core.result.Result.Err Error.Length, data) ⦄) := by
  refine ⟨fun h0 => inverse_rows_err inst self ω shift n wf rows data _ (fun pts _ =>
      WP.spec_mono (check_shape_bad pts rows data.len) (fun r hr => hr.1 h0)),
    fun h0 hm => inverse_rows_err inst self ω shift n wf rows data _ (fun pts hpts =>
      WP.spec_mono (check_shape_bad pts rows data.len)
        (fun r hr => hr.2 h0 (by rw [hpts]; simpa using Ne.symm hm)))⟩

end ark_transforms.refine
