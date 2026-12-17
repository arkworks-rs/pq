import Subspace.Extraction
import Subspace.Verification.Model
import Subspace.Verification.Refine
import Subspace.Verification.Rows
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The inverse transform

`inverse_layer` undoes one layer of butterflies (`IsInvLayer`, the inverse
of `IsLayer` in characteristic 2), `inverse_rows` runs the layers `0, …, m - 1`,
and so `inverse_rows` and `forward_rows` undo each other for any number of
rows (`inverse_rows_forward_rows`, `forward_rows_inverse_rows`). With one row,
`inverse_rows` interpolates: its output is the novel-basis coefficient vector
whose encoding is the input (`inverse_rows_decode`). -/

namespace ArkTransforms.SubspaceModel
open Polynomial LinearCodes.NovelBasis

variable {F : Type} [Field F]

/-- `g` is `f` after one inverse layer: in block `q < B` of `2 * H` entries
with twiddle `t q`, the pair `(u, w)` at offsets `j` and `H + j` becomes
`(u + t·(u + w), u + w)`. This is the butterfly of `inverse_layer`. -/
def IsInvLayer (H B : ℕ) (t : ℕ → F) (f g : ℕ → F) : Prop :=
  ∀ q < B, ∀ j < H,
    g (2 * H * q + j) = f (2 * H * q + j) + t q * (f (2 * H * q + j) + f (2 * H * q + H + j)) ∧
    g (2 * H * q + H + j) = f (2 * H * q + j) + f (2 * H * q + H + j)

/-- Every index below `2 * H * B` is the first or the second entry of a pair
of some block. -/
theorem block_cases (H B n : ℕ) (hn : n < 2 * H * B) :
    ∃ q < B, ∃ j < H, n = 2 * H * q + j ∨ n = 2 * H * q + H + j := by
  have hH : 0 < 2 * H := by
    rcases Nat.eq_zero_or_pos H with h | h
    · subst h; simp at hn
    · omega
  refine ⟨n / (2 * H), ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hH]; linarith [mul_comm (2 * H) B]
  · have hd := Nat.div_add_mod n (2 * H)
    have hm := Nat.mod_lt n hH
    by_cases hr : n % (2 * H) < H
    · exact ⟨n % (2 * H), hr, Or.inl hd.symm⟩
    · exact ⟨n % (2 * H) - H, by omega, Or.inr (by omega)⟩

theorem pair_lt (H B q j : ℕ) (hq : q < B) (hj : j < H) :
    2 * H * q + j < 2 * H * B ∧ 2 * H * q + H + j < 2 * H * B := by
  have : 2 * H * (q + 1) ≤ 2 * H * B := Nat.mul_le_mul_left _ hq
  constructor <;> nlinarith

/-- `IsInvLayer` determines its output on the blocks from its input there. -/
theorem isInvLayer_unique (H B : ℕ) (t : ℕ → F) (f f' g g' : ℕ → F)
    (h : IsInvLayer H B t f g) (h' : IsInvLayer H B t f' g')
    (hf : ∀ n < 2 * H * B, f n = f' n) : ∀ n < 2 * H * B, g n = g' n := by
  intro n hn
  obtain ⟨q, hq, j, hj, rfl | rfl⟩ := block_cases H B n hn
  · obtain ⟨p1, p2⟩ := pair_lt H B q j hq hj
    rw [(h q hq j hj).1, (h' q hq j hj).1, hf _ p1, hf _ p2]
  · obtain ⟨p1, p2⟩ := pair_lt H B q j hq hj
    rw [(h q hq j hj).2, (h' q hq j hj).2, hf _ p1, hf _ p2]

/-- `IsLayer` determines its output on the blocks from its input there. -/
theorem isLayer_unique (H B : ℕ) (t : ℕ → F) (f f' g g' : ℕ → F)
    (h : IsLayer H B t f g) (h' : IsLayer H B t f' g')
    (hf : ∀ n < 2 * H * B, f n = f' n) : ∀ n < 2 * H * B, g n = g' n := by
  intro n hn
  obtain ⟨q, hq, j, hj, rfl | rfl⟩ := block_cases H B n hn
  · obtain ⟨p1, p2⟩ := pair_lt H B q j hq hj
    rw [(h q hq j hj).1, (h' q hq j hj).1, hf _ p1, hf _ p2]
  · obtain ⟨p1, p2⟩ := pair_lt H B q j hq hj
    rw [(h q hq j hj).2, (h' q hq j hj).2, hf _ p1, hf _ p2]

section CharTwo
variable [CharP F 2]

/-- In characteristic 2, `g` is one layer applied to `f` exactly when `f` is
one inverse layer (same twiddles) applied to `g`. -/
theorem isLayer_iff_isInvLayer (H B : ℕ) (t : ℕ → F) (f g : ℕ → F) :
    IsLayer H B t f g ↔ IsInvLayer H B t g f := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  constructor
  · intro h q hq j hj
    obtain ⟨e1, e2⟩ := h q hq j hj
    rw [e1, e2]
    constructor
    · linear_combination (-(t q * f (2 * H * q + j) + t q * f (2 * H * q + H + j) +
        t q ^ 2 * f (2 * H * q + H + j))) * h2
    · linear_combination (-(f (2 * H * q + j) + t q * f (2 * H * q + H + j))) * h2
  · intro h q hq j hj
    obtain ⟨e1, e2⟩ := h q hq j hj
    rw [e1, e2]
    constructor
    · linear_combination (-(t q * (g (2 * H * q + j) + g (2 * H * q + H + j)))) * h2
    · linear_combination (-(t q * (g (2 * H * q + j) + g (2 * H * q + H + j)) +
        g (2 * H * q + j))) * h2

/-- One layer followed by the inverse layer is the identity on the blocks. -/
theorem isInvLayer_after_isLayer (H B : ℕ) (t : ℕ → F) (f g g' h : ℕ → F)
    (h1 : IsLayer H B t f g) (h2 : IsInvLayer H B t g' h)
    (hg : ∀ n < 2 * H * B, g n = g' n) : ∀ n < 2 * H * B, h n = f n :=
  isInvLayer_unique H B t g' g h f h2 ((isLayer_iff_isInvLayer H B t f g).mp h1)
    (fun n hn => (hg n hn).symm)

/-- The inverse layer followed by one layer is the identity on the blocks. -/
theorem isLayer_after_isInvLayer (H B : ℕ) (t : ℕ → F) (f g g' h : ℕ → F)
    (h1 : IsInvLayer H B t f g) (h2 : IsLayer H B t g' h)
    (hg : ∀ n < 2 * H * B, g n = g' n) : ∀ n < 2 * H * B, h n = f n :=
  isLayer_unique H B t g' g h f h2 ((isLayer_iff_isInvLayer H B t g f).mpr h1)
    (fun n hn => (hg n hn).symm)

end CharTwo
end ArkTransforms.SubspaceModel

namespace ark_transforms.refine
open ArkTransforms.SubspaceModel LinearCodes.NovelBasis Polynomial

variable {E : Type} [Field E]

/-- One block of one inverse layer. -/
theorem inverse_block_spec (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (data0 : Slice E) (half : Std.Usize) (tw : E) (base : Std.Usize)
    (hfit : base.val + 2 * half.val ≤ data0.val.length) :
    subspace.Subspace.inverse_layer_loop0_loop0 inst data0 half tw base 0#usize ⦃ r =>
      r.val.length = data0.val.length ∧
      (∀ k < half.val,
        fn r (base.val + k) = fn data0 (base.val + k) +
          tw * (fn data0 (base.val + k) + fn data0 (base.val + half.val + k)) ∧
        fn r (base.val + half.val + k) =
          fn data0 (base.val + k) + fn data0 (base.val + half.val + k)) ∧
      ∀ n, (n < base.val ∨ base.val + 2 * half.val ≤ n) → fn r n = fn data0 n ⦄ := by
  unfold subspace.Subspace.inverse_layer_loop0_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => half.val - p.2.val)
    (fun p => p.2.val ≤ half.val ∧ p.1.val.length = data0.val.length ∧
      (∀ k < p.2.val,
        fn p.1 (base.val + k) = fn data0 (base.val + k) +
          tw * (fn data0 (base.val + k) + fn data0 (base.val + half.val + k)) ∧
        fn p.1 (base.val + half.val + k) =
          fn data0 (base.val + k) + fn data0 (base.val + half.val + k)) ∧
      ∀ n, (n < base.val ∨ (base.val + p.2.val ≤ n ∧ n < base.val + half.val) ∨
        base.val + half.val + p.2.val ≤ n) → fn p.1 n = fn data0 n)
  · rintro ⟨d, j⟩ ⟨hj, hlen, hdone, hrest⟩
    simp only at hj hlen hdone hrest
    unfold subspace.Subspace.inverse_layer_loop0_loop0.body
    simp only []
    by_cases hlt : j < half
    · simp only [hlt, ite_true]
      have hjv : j.val < half.val := by scalar_tac
      step as ⟨ i, hi ⟩
      step as ⟨ u, hu1, hu ⟩
      step as ⟨ i1, hi1 ⟩
      step as ⟨ i2, hi2 ⟩
      step as ⟨ w, hw1, hw ⟩
      rw [hl.add]
      simp only [bind_tc_ok, bind_ok]
      step as ⟨ i3, hi3 ⟩
      step as ⟨ data1, hd1, hdata1 ⟩
      rw [hl.mul]
      simp only [bind_tc_ok, bind_ok, hl.add]
      step as ⟨ s, hs1, hs ⟩
      step as ⟨ j1, hj1 ⟩
      have e2 : i2.val = base.val + half.val + j.val := by scalar_tac
      have e3 : i3.val = base.val + half.val + j.val := by scalar_tac
      have hw' : w = fn data0 (base.val + half.val + j.val) := by
        rw [hw, fn_eq d i2.val (by scalar_tac), e2]
        exact hrest _ (by omega)
      have hu' : u = fn data0 (base.val + j.val) := by
        rw [hu, fn_eq d i.val (by scalar_tac), hi]
        exact hrest _ (by omega)
      have key : ∀ n, fn s n = if n = base.val + j.val then u + (u + w) * tw
          else if n = base.val + half.val + j.val then u + w else fn d n := by
        intro n
        rw [hs, fn_set _ _ _ _ (by scalar_tac), hdata1, fn_set _ _ _ _ (by scalar_tac), e3, hi]
      refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
      · rw [hs, hdata1]; simp [hlen]
      · intro k hk
        rcases (show k < j.val ∨ k = j.val by omega) with h | h
        · have := hdone k h
          rw [key, key, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega)]
          exact this
        · subst h
          rw [key, key, if_pos rfl, if_neg (by omega), if_pos rfl, hw', hu']
          constructor <;> ring
      · intro n hn
        rw [key, if_neg (by omega), if_neg (by omega)]
        exact hrest n (by omega)
    · simp only [hlt, ite_false]
      have : j.val = half.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨hlen, ?_, ?_⟩
      · intro k hk; exact hdone k (by omega)
      · intro n hn; exact hrest n (by omega)
  · refine ⟨by scalar_tac, rfl, ?_, fun n _ => rfl⟩
    intro k hk; simp at hk

/-- One inverse layer, with the twiddles given by any `t`. -/
theorem inverse_layer_loop_spec (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (layer : Std.Usize) (data0 : Slice E)
    (half blocks : Std.Usize) (t : ℕ → E)
    (hshift : blocks.val * 2 ^ (layer.val + 1) ≤ Std.Usize.size)
    (hlayer : layer.val + 1 < System.Platform.numBits)
    (hb2 : 2 * blocks.val ≤ Std.Usize.max)
    (htw : ∀ (i1 : Std.Usize) (q : ℕ), q < blocks.val → i1.val = q * 2 ^ (layer.val + 1) →
      subspace.Subspace.normalized_at inst self layer i1 ⦃ r => r = t q ⦄)
    (hfit : 2 * half.val * blocks.val ≤ data0.val.length) :
    subspace.Subspace.inverse_layer_loop0 inst self layer data0 half blocks 0#usize ⦃ r =>
      r.val.length = data0.val.length ∧ IsInvLayer half.val blocks.val t (fn data0) (fn r) ⦄ := by
  unfold subspace.Subspace.inverse_layer_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => blocks.val - p.2.val)
    (fun p => p.2.val ≤ blocks.val ∧ p.1.val.length = data0.val.length ∧
      (∀ q < p.2.val, ∀ j < half.val,
        fn p.1 (2 * half.val * q + j) =
          fn data0 (2 * half.val * q + j) + t q * (fn data0 (2 * half.val * q + j) +
            fn data0 (2 * half.val * q + half.val + j)) ∧
        fn p.1 (2 * half.val * q + half.val + j) =
          fn data0 (2 * half.val * q + j) + fn data0 (2 * half.val * q + half.val + j)) ∧
      ∀ n, 2 * half.val * p.2.val ≤ n → fn p.1 n = fn data0 n)
  · rintro ⟨d, block⟩ ⟨hblk, hlen, hdone, hrest⟩
    simp only at hblk hlen hdone hrest
    unfold subspace.Subspace.inverse_layer_loop0.body
    simp only []
    by_cases hlt : block < blocks
    · simp only [hlt, ite_true]
      have hbv : block.val < blocks.val := by scalar_tac
      have hnb : System.Platform.numBits ≤ 64 := by
        have := System.Platform.numBits_eq; omega
      have hl1 : layer.val + 1 ≤ Std.Usize.max := by scalar_tac
      step as ⟨ i, hi ⟩
      step as ⟨ i1, hi1 ⟩
      have hbf := block_fit half.val block.val blocks.val hbv
      have hlt2 : block.val * 2 ^ (layer.val + 1) < blocks.val * 2 ^ (layer.val + 1) :=
        Nat.mul_lt_mul_of_pos_right hbv (by positivity)
      have hi1v : i1.val = block.val * 2 ^ (layer.val + 1) := by
        rw [hi1, hi, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by omega)
      have htw' := htw i1 block.val hbv hi1v
      step with htw' as ⟨ tw, htq ⟩
      have hlenmax : data0.val.length ≤ Std.Usize.max := by scalar_tac
      step as ⟨ i2, hi2 ⟩
      have hpre : i2.val * half.val ≤ Std.Usize.max := by
        have : i2.val * half.val = 2 * half.val * block.val := by rw [hi2]; ring
        omega
      step as ⟨ base, hbase ⟩
      have hbv2 : base.val = 2 * half.val * block.val := by rw [hbase, hi2]; ring
      have hb := inverse_block_spec inst hl d half tw base (by rw [hbv2, hlen]; omega)
      step with hb as ⟨ data1, hlen1, hbdone, hbrest ⟩
      step as ⟨ block1, hblock1 ⟩
      have hsucc : 2 * half.val * block1.val = 2 * half.val * block.val + 2 * half.val := by
        rw [hblock1]; ring
      refine ⟨by scalar_tac, hlen1.trans hlen, ?_, ?_, by scalar_tac⟩
      · intro q hq j hj
        rcases (show q < block.val ∨ q = block.val by omega) with h | h
        · have hq' := block_fit half.val q block.val h
          rw [hbrest _ (Or.inl (by omega)), hbrest _ (Or.inl (by omega))]
          exact hdone q h j hj
        · subst h
          have := hbdone j hj
          rw [hbv2, hrest _ (by omega), hrest _ (by omega), htq] at this
          exact this
      · intro n hn
        rw [hbrest n (Or.inr (by omega))]
        exact hrest n (by omega)
    · simp only [hlt, ite_false]
      have : block.val = blocks.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨hlen, ?_⟩
      intro q hq j hj
      exact hdone q (by omega) j hj
  · refine ⟨by scalar_tac, rfl, ?_, fun n _ => rfl⟩
    intro q hq; simp at hq

/-- **One inverse layer.** For any number of rows, `inverse_layer` returns and
is the inverse butterfly of the same layer as `forward_layer_spec`: the same
blocks and the same twiddles. -/
theorem inverse_layer_spec [CharP E 2] (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (layer rows : Std.Usize) (data : Slice E) (hlayer : layer.val < m)
    (hlen : data.val.length = 2 ^ m * rows.val) :
    subspace.Subspace.inverse_layer inst self layer rows data ⦃ r =>
      r.val.length = data.val.length ∧
      IsInvLayer (2 ^ layer.val * rows.val) (2 ^ (m - layer.val - 1))
        (fun q => (What β layer.val).eval (pt β offset m (2 ^ (layer.val + 1) * q)))
        (fn data) (fn r) ⦄ := by
  have hbits : m < System.Platform.numBits := by
    obtain ⟨h, -, -, -, -, -, -, -⟩ := wf; exact h
  have hlb : self.basis.val.length = m := by
    obtain ⟨-, h, -, -, -, -, -, -⟩ := wf; exact h
  have hlenmax : data.val.length ≤ Std.Usize.max := by scalar_tac
  have hl1 : layer.val + 1 ≤ Std.Usize.max := by
    have hnb : System.Platform.numBits ≤ 64 := by
      have := System.Platform.numBits_eq; omega
    scalar_tac
  have hpmax : 2 ^ m ≤ Std.Usize.max := by
    have hmax : Std.Usize.max + 1 = Std.Usize.size := by scalar_tac
    have hpm : 2 ^ m < 2 ^ System.Platform.numBits := Nat.pow_lt_pow_right Nat.one_lt_two hbits
    have hsz := usize_size
    omega
  have hpsize : 2 ^ m < Std.Usize.size := by
    have hmax : Std.Usize.max + 1 = Std.Usize.size := by scalar_tac
    omega
  have hpl : 2 ^ layer.val ≤ 2 ^ m := Nat.pow_le_pow_right Nat.two_pos (le_of_lt hlayer)
  have hsplit : 2 ^ m = 2 ^ layer.val * 2 ^ (m - layer.val - 1) * 2 := by
    have e : m = layer.val + (m - layer.val - 1) + 1 := by omega
    conv_lhs => rw [e]
    rw [pow_succ, pow_add]
  unfold subspace.Subspace.inverse_layer
  step as ⟨ i, hi ⟩
  have hiv : i.val = 2 ^ layer.val := by
    rw [hi, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (by omega)
  have hpre : i.val * rows.val ≤ Std.Usize.max := by
    have : 2 ^ layer.val * rows.val ≤ 2 ^ m * rows.val := Nat.mul_le_mul_right _ hpl
    rw [hiv]; omega
  step as ⟨ half, hhalf ⟩
  step with points_spec inst self β offset m wf as ⟨ pts, hptsv ⟩
  step as ⟨ i2, hi2 ⟩
  step as ⟨ blocks, hblocks ⟩
  have hbv : blocks.val = 2 ^ (m - layer.val - 1) := by
    rw [hblocks, hptsv, hi2, Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) Nat.two_pos,
      Nat.sub_sub]
  have hhv : half.val = 2 ^ layer.val * rows.val := by rw [hhalf, hiv]
  have h := inverse_layer_loop_spec inst hl self layer data half blocks
    (fun q => (What β layer.val).eval (pt β offset m (2 ^ (layer.val + 1) * q)))
    (by
      have : blocks.val * 2 ^ (layer.val + 1) = 2 ^ m := by
        rw [hbv, hsplit, pow_succ]; ring
      omega)
    (by omega)
    (by
      have : 2 * blocks.val ≤ 2 ^ m := by
        rw [hbv, hsplit]
        have := Nat.mul_le_mul_right (2 ^ (m - layer.val - 1) * 2)
          (Nat.one_le_two_pow (n := layer.val))
        linarith
      omega)
    (by
      intro i1 q hq hi1
      have h := normalized_at_spec inst hl self β offset m wf layer i1 hlayer
      rw [hi1, mul_comm] at h
      exact h)
    (by
      have : 2 * half.val * blocks.val = 2 ^ m * rows.val := by
        rw [hhv, hbv, hsplit]; ring
      omega)
  step with h as ⟨ r, h1, h2 ⟩
  rw [hhv, hbv] at h2
  exact ⟨h1, h2⟩

/-- The twiddles of layer `L`. -/
noncomputable def twL (β : ℕ → E) (offset : E) (m L : ℕ) : ℕ → E :=
  fun q => (What β L).eval (pt β offset m (2 ^ (L + 1) * q))

/-- `g` is `c` after the forward layers `m - 1, …, L`, with `rows` rows. -/
def FwdChain (β : ℕ → E) (offset : E) (m rows : ℕ) (c : ℕ → E) (L : ℕ) (g : ℕ → E) : Prop :=
  ∃ D : ℕ → ℕ → E, D m = c ∧ D L = g ∧
    ∀ L', L ≤ L' → L' < m →
      IsLayer (2 ^ L' * rows) (2 ^ (m - L' - 1)) (twL β offset m L') (D (L' + 1)) (D L')

/-- `g` is `c` after the inverse layers `0, …, L - 1`, with `rows` rows. -/
def InvChain (β : ℕ → E) (offset : E) (m rows : ℕ) (c : ℕ → E) (L : ℕ) (g : ℕ → E) : Prop :=
  ∃ D : ℕ → ℕ → E, D 0 = c ∧ D L = g ∧
    ∀ L' < L,
      IsInvLayer (2 ^ L' * rows) (2 ^ (m - L' - 1)) (twL β offset m L') (D L') (D (L' + 1))

theorem fwdChain_step (β : ℕ → E) (offset : E) (m rows : ℕ) (c : ℕ → E) (L : ℕ)
    (g g' : ℕ → E) (hL : L < m) (hr : FwdChain β offset m rows c (L + 1) g)
    (hs : IsLayer (2 ^ L * rows) (2 ^ (m - L - 1)) (twL β offset m L) g g') :
    FwdChain β offset m rows c L g' := by
  obtain ⟨D, hm, hg, hD⟩ := hr
  refine ⟨Function.update D L g', ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega), hm]
  · rw [Function.update_self]
  · intro L' h1 h2
    rw [Function.update_of_ne (by omega : L' + 1 ≠ L)]
    rcases (show L' = L ∨ L + 1 ≤ L' by omega) with h | h
    · subst h
      rw [Function.update_self, hg]
      exact hs
    · rw [Function.update_of_ne (by omega : L' ≠ L)]
      exact hD L' h h2

theorem invChain_step (β : ℕ → E) (offset : E) (m rows : ℕ) (c : ℕ → E) (L : ℕ)
    (g g' : ℕ → E) (hr : InvChain β offset m rows c L g)
    (hs : IsInvLayer (2 ^ L * rows) (2 ^ (m - L - 1)) (twL β offset m L) g g') :
    InvChain β offset m rows c (L + 1) g' := by
  obtain ⟨D, h0, hg, hD⟩ := hr
  refine ⟨Function.update D (L + 1) g', ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega), h0]
  · rw [Function.update_self]
  · intro L' h1
    rw [Function.update_of_ne (by omega : L' ≠ L + 1)]
    rcases (show L' = L ∨ L' < L by omega) with h | h
    · subst h
      rw [Function.update_self, hg]
      exact hs
    · rw [Function.update_of_ne (by omega : L' + 1 ≠ L + 1)]
      exact hD L' h

/-- The layer loop of `forward_rows`, for any number of rows. -/
theorem forward_rows_loop_rows_spec [CharP E 2] (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (rows : Std.Usize) (data : Slice E) (layer : Std.Usize) (hlayer : layer.val = m)
    (hlen : data.val.length = 2 ^ m * rows.val) :
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows_loop inst self.basis self.offset
        self.normalized self.normalized_offset rows data layer ⦃ r =>
      r.val.length = 2 ^ m * rows.val ∧ FwdChain β offset m rows.val (fn data) 0 (fn r) ⦄ := by
  unfold subspace.Subspace.Insts.Ark_transformsDomain.forward_rows_loop
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => p.2.val)
    (fun p => p.2.val ≤ m ∧ p.1.val.length = 2 ^ m * rows.val ∧
      FwdChain β offset m rows.val (fn data) p.2.val (fn p.1))
  · rintro ⟨d, L⟩ ⟨hL, hlen', hreach⟩
    simp only at hL hlen' hreach
    unfold subspace.Subspace.Insts.Ark_transformsDomain.forward_rows_loop.body
    simp only []
    by_cases hlt : L > 0#usize
    · simp only [hlt, ite_true]
      have hLv : 0 < L.val := by scalar_tac
      step as ⟨ layer1, hlayer1 ⟩
      have h := forward_layer_spec inst hl self β offset m wf layer1 rows d (by omega) hlen'
      step with h as ⟨ data1, h1, h2 ⟩
      have hL1 : L.val = layer1.val + 1 := by omega
      rw [hL1] at hreach
      exact ⟨by omega, h1.trans hlen',
        fwdChain_step β offset m rows.val (fn data) layer1.val (fn d) (fn data1) (by omega)
          hreach h2,
        by omega⟩
    · simp only [hlt, ite_false]
      have : L.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at hreach
      exact ⟨hlen', hreach⟩
  · refine ⟨le_of_eq hlayer, hlen, ?_⟩
    show FwdChain β offset m rows.val (fn data) layer.val (fn data)
    rw [hlayer]
    exact ⟨fun _ => fn data, rfl, rfl, fun L' h1 h2 => by omega⟩

/-- The layer loop of `inverse_rows`, for any number of rows. -/
theorem inverse_rows_loop_spec [CharP E 2] (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (rows : Std.Usize) (data : Slice E) (hlen : data.val.length = 2 ^ m * rows.val) :
    subspace.Subspace.Insts.Ark_transformsDomain.inverse_rows_loop inst self rows data
        0#usize ⦃ r =>
      r.val.length = 2 ^ m * rows.val ∧ InvChain β offset m rows.val (fn data) m (fn r) ⦄ := by
  have hlb : self.basis.val.length = m := by
    obtain ⟨-, h, -, -, -, -, -, -⟩ := wf; exact h
  unfold subspace.Subspace.Insts.Ark_transformsDomain.inverse_rows_loop
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => m - p.2.val)
    (fun p => p.2.val ≤ m ∧ p.1.val.length = 2 ^ m * rows.val ∧
      InvChain β offset m rows.val (fn data) p.2.val (fn p.1))
  · rintro ⟨d, L⟩ ⟨hL, hlen', hreach⟩
    simp only at hL hlen' hreach
    unfold subspace.Subspace.Insts.Ark_transformsDomain.inverse_rows_loop.body
    step with vec_len_spec as ⟨ dim, hdim ⟩
    have hd : dim.val = m := by rw [hdim, hlb]
    by_cases hlt : L < dim
    · simp only [hlt, ite_true]
      have hLv : L.val < m := by scalar_tac
      have h := inverse_layer_spec inst hl self β offset m wf L rows d hLv hlen'
      step with h as ⟨ data1, h1, h2 ⟩
      step as ⟨ L1, hL1 ⟩
      have e : L1.val = L.val + 1 := by scalar_tac
      refine ⟨by omega, h1.trans hlen', ?_, by omega⟩
      rw [e]
      exact invChain_step β offset m rows.val (fn data) L.val (fn d) (fn data1) hreach h2
    · simp only [hlt, ite_false]
      have : L.val = m := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at hreach
      exact ⟨hlen', hreach⟩
  · refine ⟨by simp, hlen, ?_⟩
    exact ⟨fun _ => fn data, rfl, rfl, fun L' h1 => by simp at h1⟩

theorem slice_ext_fn (a b : Slice E) (hl : a.val.length = b.val.length)
    (h : ∀ n < a.val.length, fn a n = fn b n) : a = b := by
  apply Slice.ext
  refine List.ext_getElem hl (fun n h1 h2 => ?_)
  rw [fn_eq a n h1, fn_eq b n h2]
  exact h n h1

/-- `forward_rows` with any number `rows ≥ 1` of rows on `2^m · rows` entries
returns `Ok` and runs the forward layers `m - 1, …, 0`. -/
theorem forward_rows_spec [CharP E 2] (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (rows : Std.Usize) (hrows : 0 < rows.val)
    (data : Slice E) (hlen : data.val.length = 2 ^ m * rows.val) :
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows inst self rows data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = 2 ^ m * rows.val ∧
      FwdChain β offset m rows.val (fn data) 0 (fn r.2) ⦄ := by
  have hlb : self.basis.val.length = m := by
    obtain ⟨-, h, -, -, -, -, -, -⟩ := wf; exact h
  unfold subspace.Subspace.Insts.Ark_transformsDomain.forward_rows
  step with points_spec inst self β offset m wf as ⟨ pts, hpts ⟩
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  have hpl : pts.val * rows.val = data.len.val := by rw [hpts]; scalar_tac
  step with check_shape_ok pts rows data.len (by omega) hpl as ⟨ r, hr ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_tc_ok, bind_ok]
  step with vec_len_spec as ⟨ layer, hlayer ⟩
  have h := forward_rows_loop_rows_spec inst hl self β offset m wf rows data layer
    (by rw [hlayer, hlb]) hlen
  step with h as ⟨ data1, h1, h2 ⟩
  exact ⟨h1, h2⟩

/-- `inverse_rows` with any number `rows ≥ 1` of rows on `2^m · rows` entries
returns `Ok` and runs the inverse layers `0, …, m - 1`. -/
theorem inverse_rows_spec [CharP E 2] (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (rows : Std.Usize) (hrows : 0 < rows.val)
    (data : Slice E) (hlen : data.val.length = 2 ^ m * rows.val) :
    subspace.Subspace.Insts.Ark_transformsDomain.inverse_rows inst self rows data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = 2 ^ m * rows.val ∧
      InvChain β offset m rows.val (fn data) m (fn r.2) ⦄ := by
  unfold subspace.Subspace.Insts.Ark_transformsDomain.inverse_rows
  step with points_spec inst self β offset m wf as ⟨ pts, hpts ⟩
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  have hpl : pts.val * rows.val = data.len.val := by rw [hpts]; scalar_tac
  step with check_shape_ok pts rows data.len (by omega) hpl as ⟨ r, hr ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_tc_ok, bind_ok]
  have h := inverse_rows_loop_spec inst hl self β offset m wf rows data hlen
  step with h as ⟨ data1, h1, h2 ⟩
  exact ⟨h1, h2⟩

theorem two_H_B (m L rows : ℕ) (hL : L < m) :
    2 * (2 ^ L * rows) * 2 ^ (m - L - 1) = 2 ^ m * rows := by
  have e : m = L + (m - L - 1) + 1 := by omega
  conv_rhs => rw [e]
  rw [pow_succ, pow_add]; ring

/-- The inverse layers undo the forward layers, on the first `2^m · rows`
entries. -/
theorem invChain_fwdChain [CharP E 2] (β : ℕ → E) (offset : E) (m rows : ℕ) (x y z : ℕ → E)
    (hf : FwdChain β offset m rows x 0 y) (hi : InvChain β offset m rows y m z) :
    ∀ n < 2 ^ m * rows, z n = x n := by
  obtain ⟨D, hDm, hD0, hD⟩ := hf
  obtain ⟨D', hD'0, hD'm, hD'⟩ := hi
  have key : ∀ L ≤ m, ∀ n < 2 ^ m * rows, D' L n = D L n := by
    intro L
    induction L with
    | zero => intro _ n _; rw [hD'0, hD0]
    | succ L ih =>
      intro hL n hn
      have e := two_H_B m L rows (by omega)
      have := isInvLayer_after_isLayer _ _ _ (D (L + 1)) (D L) (D' L) (D' (L + 1))
        (hD L (Nat.zero_le _) (by omega)) (hD' L (by omega))
        (fun n hn => (ih (by omega) n (by rw [e] at hn; exact hn)).symm)
      exact this n (by rw [e]; exact hn)
  intro n hn
  rw [← hD'm, ← hDm]
  exact key m (le_refl m) n hn

/-- The forward layers undo the inverse layers, on the first `2^m · rows`
entries. -/
theorem fwdChain_invChain [CharP E 2] (β : ℕ → E) (offset : E) (m rows : ℕ) (x y z : ℕ → E)
    (hi : InvChain β offset m rows x m y) (hf : FwdChain β offset m rows y 0 z) :
    ∀ n < 2 ^ m * rows, z n = x n := by
  obtain ⟨D', hD'0, hD'm, hD'⟩ := hi
  obtain ⟨D, hDm, hD0, hD⟩ := hf
  have key : ∀ k ≤ m, ∀ n < 2 ^ m * rows, D (m - k) n = D' (m - k) n := by
    intro k
    induction k with
    | zero => intro _ n _; rw [Nat.sub_zero, hDm, hD'm]
    | succ k ih =>
      intro hk n hn
      have e := two_H_B m (m - (k + 1)) rows (by omega)
      have e1 : m - (k + 1) + 1 = m - k := by omega
      have h1 := hD' (m - (k + 1)) (by omega)
      have h2 := hD (m - (k + 1)) (Nat.zero_le _) (by omega)
      rw [e1] at h1 h2
      have := isLayer_after_isInvLayer _ _ _ (D' (m - (k + 1))) (D' (m - k)) (D (m - k))
        (D (m - (k + 1))) h1 h2
        (fun n hn => (ih (by omega) n (by rw [e] at hn; exact hn)).symm)
      exact this n (by rw [e]; exact hn)
  intro n hn
  have := key m (le_refl m) n hn
  rw [Nat.sub_self] at this
  rw [← hD0, ← hD'0]
  exact this

/-- **`inverse_rows` undoes `forward_rows`.** For any number `rows ≥ 1` of
rows on `2^m · rows` entries, both calls return `Ok` and the data comes back
unchanged. -/
theorem inverse_rows_forward_rows [CharP E 2] (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (rows : Std.Usize) (hrows : 0 < rows.val)
    (data : Slice E) (hlen : data.val.length = 2 ^ m * rows.val) :
    (do
      let r1 ← subspace.Subspace.Insts.Ark_transformsDomain.forward_rows inst self rows data
      let r2 ← subspace.Subspace.Insts.Ark_transformsDomain.inverse_rows inst self rows r1.2
      ok (r1.1, r2)) ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.1 = core.result.Result.Ok () ∧ r.2.2 = data ⦄ := by
  step with forward_rows_spec inst hl self β offset m wf rows hrows data hlen
    as ⟨ r1, h1, hl1, hf ⟩
  step with inverse_rows_spec inst hl self β offset m wf rows hrows r1.2 hl1
    as ⟨ r2, h2, hl2, hi ⟩
  refine ⟨h1, h2, ?_⟩
  refine slice_ext_fn _ _ (by rw [hl2, hlen]) (fun n hn => ?_)
  rw [hl2] at hn
  exact invChain_fwdChain β offset m rows.val _ _ _ hf hi n hn

/-- **`forward_rows` undoes `inverse_rows`.** For any number `rows ≥ 1` of
rows on `2^m · rows` entries, both calls return `Ok` and the data comes back
unchanged. -/
theorem forward_rows_inverse_rows [CharP E 2] (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (rows : Std.Usize) (hrows : 0 < rows.val)
    (data : Slice E) (hlen : data.val.length = 2 ^ m * rows.val) :
    (do
      let r1 ← subspace.Subspace.Insts.Ark_transformsDomain.inverse_rows inst self rows data
      let r2 ← subspace.Subspace.Insts.Ark_transformsDomain.forward_rows inst self rows r1.2
      ok (r1.1, r2)) ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.1 = core.result.Result.Ok () ∧ r.2.2 = data ⦄ := by
  step with inverse_rows_spec inst hl self β offset m wf rows hrows data hlen
    as ⟨ r1, h1, hl1, hi ⟩
  step with forward_rows_spec inst hl self β offset m wf rows hrows r1.2 hl1
    as ⟨ r2, h2, hl2, hf ⟩
  refine ⟨h1, h2, ?_⟩
  refine slice_ext_fn _ _ (by rw [hl2, hlen]) (fun n hn => ?_)
  rw [hl2] at hn
  exact fwdChain_invChain β offset m rows.val _ _ _ hi hf n hn

/-- **`inverse_rows` with one row interpolates.** On a well formed `Subspace`
over a linearly independent basis, `inverse_rows(1, data)` on `2^m` entries
returns `Ok(c)`, and the novel-basis encoding of `c` is `data`: entry `i` of
`data` is the value at point `i` of the polynomial with novel-basis
coefficients `c`. -/
theorem inverse_rows_decode [CharP E 2] (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0)
    (data : Slice E) (hlen : data.val.length = 2 ^ m) :
    subspace.Subspace.Insts.Ark_transformsDomain.inverse_rows inst self 1#usize data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = 2 ^ m ∧
      ∀ i : Fin (2 ^ m),
        encode β m (2 ^ m) (2 ^ m) (fun x => pt β offset m x) (fun h => fn r.2 h) i =
          fn data i ⦄ := by
  refine WP.spec_mono (inverse_rows_spec inst hl self β offset m wf 1#usize (by simp) data
    (by simpa using hlen)) ?_
  rintro r ⟨h1, h2, D, hD0, hDm, hD⟩
  refine ⟨h1, by simpa using h2, fun i => ?_⟩
  have := layers_encode β offset m (fn r.2) D hind (fun i _ => by rw [hDm])
    (fun L hL => by
      have h := (isLayer_iff_isInvLayer _ _ _ _ _).mpr (hD L hL)
      have e : 2 ^ L * (1#usize : Std.Usize).val = 2 ^ L := by simp
      rw [e] at h
      exact h) i
  rw [← this, hD0]

/-! ## Error paths -/

/-- The shape check fails with `Rows` when there are no rows. -/
theorem check_shape_rows (size rows len : Std.Usize) (hrows : rows.val = 0) :
    check_shape size rows len ⦃ r => r = core.result.Result.Err Error.Rows ⦄ := by
  have hr : rows = 0#usize := by scalar_tac
  unfold check_shape
  simp [hr, WP.spec_ok]

/-- The shape check fails with `Length` when there are rows but
`size · rows ≠ len` (including when `size · rows` overflows). -/
theorem check_shape_length (size rows len : Std.Usize) (hrows : rows.val ≠ 0)
    (h : size.val * rows.val ≠ len.val) :
    check_shape size rows len ⦃ r => r = core.result.Result.Err Error.Length ⦄ := by
  have hr : rows ≠ 0#usize := by
    intro e; apply hrows; rw [e]; rfl
  unfold check_shape
  by_cases ov : 2 ^ System.Platform.numBits ≤ size.val * rows.val
  · simp [hr, core.num.Usize.checked_mul, core.cmp.PartialEq.ne.default,
      core.num.Usize.overflowing_mul, rust_primitives.arithmetic.overflowing_mul_usize,
      uoverflowing_mul, ov, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.Usize.Insts.CoreCmpPartialEqUsize, WP.spec_ok]
  · simp [hr, core.num.Usize.checked_mul, core.cmp.PartialEq.ne.default,
      core.num.Usize.overflowing_mul, rust_primitives.arithmetic.overflowing_mul_usize,
      uoverflowing_mul, ov, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.Usize.Insts.CoreCmpPartialEqUsize, WP.spec_ok]
    rw [if_neg]
    · exact (WP.spec_ok _).mpr rfl
    · intro e
      apply h
      rw [← e]
      change _ = (size.bv * rows.bv).toNat
      rw [BitVec.toNat_mul]
      change _ = (size.val * rows.val) % _
      rw [Nat.mod_eq_of_lt]
      simpa using ov

theorem forward_rows_err (inst : ark_interop.FieldElement E)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (rows : Std.Usize) (data : Slice E) (e : Error)
    (hc : ∀ pts : Std.Usize, pts.val = 2 ^ m →
      check_shape pts rows data.len ⦃ r => r = core.result.Result.Err e ⦄) :
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows inst self rows data ⦃ r =>
      r = (core.result.Result.Err e, data) ⦄ := by
  unfold subspace.Subspace.Insts.Ark_transformsDomain.forward_rows
  step with points_spec inst self β offset m wf as ⟨ pts, hpts ⟩
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  step with hc pts hpts as ⟨ r, hr ⟩
  subst hr
  simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket, core.convert.From.Blanket.from, WP.spec_ok]

theorem inverse_rows_err (inst : ark_interop.FieldElement E)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (rows : Std.Usize) (data : Slice E) (e : Error)
    (hc : ∀ pts : Std.Usize, pts.val = 2 ^ m →
      check_shape pts rows data.len ⦃ r => r = core.result.Result.Err e ⦄) :
    subspace.Subspace.Insts.Ark_transformsDomain.inverse_rows inst self rows data ⦃ r =>
      r = (core.result.Result.Err e, data) ⦄ := by
  unfold subspace.Subspace.Insts.Ark_transformsDomain.inverse_rows
  step with points_spec inst self β offset m wf as ⟨ pts, hpts ⟩
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  step with hc pts hpts as ⟨ r, hr ⟩
  subst hr
  simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket, core.convert.From.Blanket.from, WP.spec_ok]

/-- `forward_rows` with zero rows returns `Err(Rows)` and leaves `data` as it was. -/
theorem forward_rows_rows_zero (inst : ark_interop.FieldElement E)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (rows : Std.Usize) (hrows : rows.val = 0) (data : Slice E) :
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows inst self rows data ⦃ r =>
      r = (core.result.Result.Err Error.Rows, data) ⦄ :=
  forward_rows_err inst self β offset m wf rows data _
    (fun pts _ => check_shape_rows pts rows data.len hrows)

/-- `forward_rows` with rows but a length other than `2^m · rows` returns
`Err(Length)` and leaves `data` as it was. -/
theorem forward_rows_length (inst : ark_interop.FieldElement E)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (rows : Std.Usize) (hrows : rows.val ≠ 0) (data : Slice E)
    (hlen : data.val.length ≠ 2 ^ m * rows.val) :
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows inst self rows data ⦃ r =>
      r = (core.result.Result.Err Error.Length, data) ⦄ :=
  forward_rows_err inst self β offset m wf rows data _
    (fun pts hpts => check_shape_length pts rows data.len hrows
      (by rw [hpts]; simpa using Ne.symm hlen))

/-- `inverse_rows` with zero rows returns `Err(Rows)` and leaves `data` as it was. -/
theorem inverse_rows_rows_zero (inst : ark_interop.FieldElement E)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (rows : Std.Usize) (hrows : rows.val = 0) (data : Slice E) :
    subspace.Subspace.Insts.Ark_transformsDomain.inverse_rows inst self rows data ⦃ r =>
      r = (core.result.Result.Err Error.Rows, data) ⦄ :=
  inverse_rows_err inst self β offset m wf rows data _
    (fun pts _ => check_shape_rows pts rows data.len hrows)

/-- `inverse_rows` with rows but a length other than `2^m · rows` returns
`Err(Length)` and leaves `data` as it was. -/
theorem inverse_rows_length (inst : ark_interop.FieldElement E)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (rows : Std.Usize) (hrows : rows.val ≠ 0) (data : Slice E)
    (hlen : data.val.length ≠ 2 ^ m * rows.val) :
    subspace.Subspace.Insts.Ark_transformsDomain.inverse_rows inst self rows data ⦃ r =>
      r = (core.result.Result.Err Error.Length, data) ⦄ :=
  inverse_rows_err inst self β offset m wf rows data _
    (fun pts hpts => check_shape_length pts rows data.len hrows
      (by rw [hpts]; simpa using Ne.symm hlen))

end ark_transforms.refine

