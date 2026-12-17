import Subspace.Extraction
import Subspace.Verification.Model
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The extracted transform refines the model

The extracted `forward_rows` of `ark_transforms::subspace` with one row
computes `LinearCodes.NovelBasis.encode` (`forward_rows_encode`). The loops
are shown to be the layers of `Model.lean`, and `layers_encode` there does
the mathematics. `WF` is a hypothesis here; `Affine.lean` proves that
`Subspace::affine` establishes it. See `../../../NOTES.md`. -/

namespace ark_transforms.refine
open ArkTransforms.SubspaceModel LinearCodes.NovelBasis Polynomial

/-- The trait methods the transform calls are the operations of a field. -/
structure Lawful {E : Type} [Field E] (inst : ark_interop.FieldElement E) : Prop where
  add : ∀ a b : E, inst.RingElementInst.add a b = ok (a + b)
  mul : ∀ a b : E, inst.RingElementInst.mul a b = ok (a * b)

variable {E : Type} [Field E]

theorem seq_to_slice_spec (v : rust_primitives.sequence.Seq E) :
    rust_primitives.sequence.seq_to_slice v ⦃ r => r.val = v.val ⦄ := by
  unfold rust_primitives.sequence.seq_to_slice
  exact (WP.spec_ok _).mpr rfl

/-- Indexing a vector in range returns the element. -/
theorem vec_index_spec (v : alloc.vec.Vec E) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT E) v i ⦃ r => r = v.val.getD i.val 0 ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref
  simp only [alloc.vec.Vec.as_slice, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get, rust_primitives.slice.slice_length,
    rust_primitives.slice.slice_index, bind_ok]
  step with seq_to_slice_spec as ⟨ s, hs ⟩
  split
  · step as ⟨ t, ht, ht2 ⟩
    have hlen : i.val < v.val.length := h
    simp only [ht2, ← hs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac), Option.getD_some]
  · rename_i hn
    exfalso
    have : i.val < s.val.length := by rw [hs]; exact h
    scalar_tac

/-- The term of `normalized_at` for bit `t`. -/
def term (v : alloc.vec.Vec E) (layer dim index t : ℕ) : E :=
  if index.testBit t then v.val.getD (layer * dim + t) 0 else 0

theorem normalized_at_loop_spec (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (v : alloc.vec.Vec E) (layer index dim : Std.Usize) (value : E) (s : Std.Usize)
    (hsd : s.val ≤ dim.val) (hlen : layer.val * dim.val + dim.val ≤ v.val.length)
    (hbits : dim.val ≤ System.Platform.numBits) :
    subspace.Subspace.normalized_at_loop inst v layer index dim value s ⦃ r =>
      r = value + ∑ t ∈ Finset.Ico s.val dim.val, term v layer.val dim.val index.val t ⦄ := by
  unfold subspace.Subspace.normalized_at_loop
  apply loop.spec_decr_nat (fun p : E × Std.Usize => dim.val - p.2.val)
    (fun p => p.2.val ≤ dim.val ∧
      p.1 + ∑ t ∈ Finset.Ico p.2.val dim.val, term v layer.val dim.val index.val t =
        value + ∑ t ∈ Finset.Ico s.val dim.val, term v layer.val dim.val index.val t)
  · rintro ⟨val', s'⟩ ⟨hs', hinv⟩
    simp only at hs' hinv
    unfold subspace.Subspace.normalized_at_loop.body
    simp only []
    by_cases hlt : s' < dim
    · rw [if_pos hlt]
      step as ⟨ i, hi ⟩
      step as ⟨ i1, hi1 ⟩
      have hbit : (i1 = 1#usize) ↔ index.val.testBit s'.val = true := by
        have hv : i1.val = (index.val >>> s'.val) % 2 := by
          rw [hi1, UScalar.val_and, hi]; simp [Nat.and_one_is_mod]
        have ht : index.val.testBit s'.val = decide (i1.val = 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, hv]
        rw [ht]
        constructor
        · intro h; simp [h]
        · intro h
          have : i1.val = 1 := by simpa using h
          scalar_tac
      have hsum := Finset.sum_eq_sum_Ico_succ_bot (show s'.val < dim.val by scalar_tac)
        (term v layer.val dim.val index.val)
      by_cases hb : i1 = 1#usize
      · rw [if_pos hb]
        step as ⟨ i2, hi2 ⟩
        step as ⟨ i3, hi3 ⟩
        step with vec_index_spec as ⟨ t, ht ⟩
        rw [hl.add]
        step as ⟨ s1, hs1 ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [← hinv, hsum, hs1]
        simp only [term, hbit.mp hb, ite_true, ht, hi3, hi2]
        ring
      · rw [if_neg hb]
        step as ⟨ s1, hs1 ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [← hinv, hsum, hs1]
        have : index.val.testBit s'.val = false := by
          simpa using fun h => hb (hbit.mpr h)
        simp [term, this]
    · rw [if_neg hlt]
      have : s'.val = dim.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [this, Finset.Ico_self, Finset.sum_empty, add_zero] at hinv
      exact hinv
  · exact ⟨hsd, rfl⟩

/-- A slice read as a function on all of `ℕ` (zero past the end). -/
def fn (d : Slice E) (n : ℕ) : E := d.val.getD n 0

theorem fn_eq (d : Slice E) (n : ℕ) (h : n < d.val.length) : d.val[n] = fn d n := by
  unfold fn
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem fn_set (d : Slice E) (i : Std.Usize) (x : E) (n : ℕ) (hi : i.val < d.val.length) :
    fn (d.set i x) n = if n = i.val then x else fn d n := by
  unfold fn
  simp only [Slice.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : n = i.val
  · subst h; simp [hi]
  · simp [h, Ne.symm h]

/-- One block of one layer. -/
theorem forward_block_spec (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (data0 : Slice E) (half : Std.Usize) (tw : E) (base : Std.Usize)
    (hfit : base.val + 2 * half.val ≤ data0.val.length) :
    subspace.Subspace.forward_layer_loop0_loop0 inst data0 half tw base 0#usize ⦃ r =>
      r.val.length = data0.val.length ∧
      (∀ k < half.val,
        fn r (base.val + k) = fn data0 (base.val + k) + tw * fn data0 (base.val + half.val + k) ∧
        fn r (base.val + half.val + k) =
          fn data0 (base.val + k) + tw * fn data0 (base.val + half.val + k) +
            fn data0 (base.val + half.val + k)) ∧
      ∀ n, (n < base.val ∨ base.val + 2 * half.val ≤ n) → fn r n = fn data0 n ⦄ := by
  unfold subspace.Subspace.forward_layer_loop0_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => half.val - p.2.val)
    (fun p => p.2.val ≤ half.val ∧ p.1.val.length = data0.val.length ∧
      (∀ k < p.2.val,
        fn p.1 (base.val + k) = fn data0 (base.val + k) + tw * fn data0 (base.val + half.val + k) ∧
        fn p.1 (base.val + half.val + k) =
          fn data0 (base.val + k) + tw * fn data0 (base.val + half.val + k) +
            fn data0 (base.val + half.val + k)) ∧
      ∀ n, (n < base.val ∨ (base.val + p.2.val ≤ n ∧ n < base.val + half.val) ∨
        base.val + half.val + p.2.val ≤ n) → fn p.1 n = fn data0 n)
  · rintro ⟨d, j⟩ ⟨hj, hlen, hdone, hrest⟩
    simp only at hj hlen hdone hrest
    unfold subspace.Subspace.forward_layer_loop0_loop0.body
    simp only []
    by_cases hlt : j < half
    · simp only [hlt, ite_true]
      have hjv : j.val < half.val := by scalar_tac
      step as ⟨ i, hi ⟩
      step as ⟨ i1, hi1 ⟩
      step as ⟨ v, hv1, hv ⟩
      step as ⟨ i2, hi2 ⟩
      step as ⟨ t, ht1, ht ⟩
      rw [hl.mul]
      simp only [bind_tc_ok, bind_ok, hl.add]
      step as ⟨ data1, hd1, hdata1 ⟩
      step as ⟨ i3, hi3 ⟩
      step as ⟨ s, hs1, hs ⟩
      step as ⟨ j1, hj1 ⟩
      have e1 : i1.val = base.val + half.val + j.val := by scalar_tac
      have e3 : i3.val = base.val + half.val + j.val := by scalar_tac
      have hv' : v = fn data0 (base.val + half.val + j.val) := by
        rw [hv, fn_eq d i1.val (by scalar_tac), e1]
        exact hrest _ (by omega)
      have ht' : t = fn data0 (base.val + j.val) := by
        rw [ht, fn_eq d i2.val (by scalar_tac), hi2]
        exact hrest _ (by omega)
      have key : ∀ n, fn s n = if n = base.val + half.val + j.val then t + v * tw + v
          else if n = base.val + j.val then t + v * tw else fn d n := by
        intro n
        rw [hs, fn_set _ _ _ _ (by scalar_tac), hdata1, fn_set _ _ _ _ (by scalar_tac), e3, hi2]
      refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
      · rw [hs, hdata1]; simp [hlen]
      · intro k hk
        rcases (show k < j.val ∨ k = j.val by omega) with h | h
        · have := hdone k h
          rw [key, key, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega)]
          exact this
        · subst h
          rw [key, key, if_neg (by omega), if_pos rfl, if_pos rfl, hv', ht']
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

theorem vec_len_spec (v : alloc.vec.Vec E) :
    alloc.vec.Vec.len v ⦃ r => r.val = v.val.length ⦄ := by
  unfold alloc.vec.Vec.len rust_primitives.sequence.seq_len
  exact (WP.spec_ok _).mpr (by scalar_tac)

/-- The tables of a `Subspace` hold what `affine` stores: the basis `β`, the
offset, and the normalized vanishing polynomials at both. The theorems below
assume it; `affine_spec` in `Affine.lean` proves it of every struct that
`affine` returns. -/
structure WF (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) : Prop where
  bits : m < System.Platform.numBits
  len_basis : self.basis.val.length = m
  len_norm : self.normalized.val.length = m * m
  len_off : self.normalized_offset.val.length = m
  basis : ∀ s < m, self.basis.val.getD s 0 = β s
  offset_eq : self.offset = offset
  norm : ∀ L < m, ∀ s < m, self.normalized.val.getD (L * m + s) 0 = (What β L).eval (β s)
  off : ∀ L < m, self.normalized_offset.val.getD L 0 = (What β L).eval offset

/-- `normalized_at` returns the normalized vanishing polynomial at the point. -/
theorem normalized_at_spec [CharP E 2] (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (layer index : Std.Usize) (hlayer : layer.val < m) :
    subspace.Subspace.normalized_at inst self layer index ⦃ r =>
      r = (What β layer.val).eval (pt β offset m index.val) ⦄ := by
  obtain ⟨hbits, hlb, hln, hlo, -, -, hnorm, hoff⟩ := wf
  unfold subspace.Subspace.normalized_at
  step with vec_len_spec as ⟨ dim, hdim ⟩
  have hd : dim.val = m := by rw [hdim, hlb]
  step with vec_index_spec as ⟨ value, hvalue ⟩
  have h := normalized_at_loop_spec inst hl self.normalized layer index dim value layer
    (by rw [hd]; exact le_of_lt hlayer) (by rw [hln, hd]; nlinarith)
    (by rw [hd]; exact le_of_lt hbits)
  step with h as ⟨ r, hr ⟩
  rw [hr, hvalue, hd, What_eval_pt β offset m layer.val index.val (le_of_lt hlayer),
    hoff _ hlayer]
  congr 1
  refine Finset.sum_congr rfl (fun t ht => ?_)
  unfold term
  rw [hnorm _ hlayer t (by simpa using (Finset.mem_Ico.mp ht).2)]

theorem usize_size : Std.Usize.size = 2 ^ System.Platform.numBits := by
  scalar_tac

theorem block_fit (H q b : ℕ) (h : q < b) : 2 * H * q + 2 * H ≤ 2 * H * b := by
  have : 2 * H * (q + 1) ≤ 2 * H * b := Nat.mul_le_mul_left _ h
  linarith

/-- One layer, with the twiddles given by any `t`. -/
theorem forward_layer_loop_spec (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (layer : Std.Usize) (data0 : Slice E)
    (half blocks : Std.Usize) (t : ℕ → E)
    (hshift : blocks.val * 2 ^ (layer.val + 1) ≤ Std.Usize.size)
    (hlayer : layer.val + 1 < System.Platform.numBits)
    (hb2 : 2 * blocks.val ≤ Std.Usize.max)
    (htw : ∀ (i1 : Std.Usize) (q : ℕ), q < blocks.val → i1.val = q * 2 ^ (layer.val + 1) →
      subspace.Subspace.normalized_at inst self layer i1 ⦃ r => r = t q ⦄)
    (hfit : 2 * half.val * blocks.val ≤ data0.val.length) :
    subspace.Subspace.forward_layer_loop0 inst self layer data0 half blocks 0#usize ⦃ r =>
      r.val.length = data0.val.length ∧ IsLayer half.val blocks.val t (fn data0) (fn r) ⦄ := by
  unfold subspace.Subspace.forward_layer_loop0
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => blocks.val - p.2.val)
    (fun p => p.2.val ≤ blocks.val ∧ p.1.val.length = data0.val.length ∧
      (∀ q < p.2.val, ∀ j < half.val,
        fn p.1 (2 * half.val * q + j) =
          fn data0 (2 * half.val * q + j) + t q * fn data0 (2 * half.val * q + half.val + j) ∧
        fn p.1 (2 * half.val * q + half.val + j) =
          fn data0 (2 * half.val * q + j) + t q * fn data0 (2 * half.val * q + half.val + j) +
            fn data0 (2 * half.val * q + half.val + j)) ∧
      ∀ n, 2 * half.val * p.2.val ≤ n → fn p.1 n = fn data0 n)
  · rintro ⟨d, block⟩ ⟨hblk, hlen, hdone, hrest⟩
    simp only at hblk hlen hdone hrest
    unfold subspace.Subspace.forward_layer_loop0.body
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
      have hb := forward_block_spec inst hl d half tw base (by rw [hbv2, hlen]; omega)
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

/-- One layer of the transform is one layer of the model, with the twiddle of
block `q` equal to `What β layer` at the first point of the block. -/
theorem forward_layer_spec [CharP E 2] (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (layer rows : Std.Usize) (data : Slice E) (hlayer : layer.val < m)
    (hlen : data.val.length = 2 ^ m * rows.val) :
    subspace.Subspace.forward_layer inst self layer rows data ⦃ r =>
      r.val.length = data.val.length ∧
      IsLayer (2 ^ layer.val * rows.val) (2 ^ (m - layer.val - 1))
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
  unfold subspace.Subspace.forward_layer
  step as ⟨ i, hi ⟩
  have hiv : i.val = 2 ^ layer.val := by
    rw [hi, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (by omega)
  have hpre : i.val * rows.val ≤ Std.Usize.max := by
    have : 2 ^ layer.val * rows.val ≤ 2 ^ m * rows.val := Nat.mul_le_mul_right _ hpl
    rw [hiv]; omega
  step as ⟨ half, hhalf ⟩
  simp only [subspace.Subspace.points]
  step with vec_len_spec as ⟨ mm, hmm ⟩
  step as ⟨ pts, hpts ⟩
  have hptsv : pts.val = 2 ^ m := by
    rw [hpts, Nat.one_shiftLeft, hmm, hlb]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨ i2, hi2 ⟩
  step as ⟨ blocks, hblocks ⟩
  have hbv : blocks.val = 2 ^ (m - layer.val - 1) := by
    rw [hblocks, hptsv, hi2, Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) Nat.two_pos,
      Nat.sub_sub]
  have hhv : half.val = 2 ^ layer.val * rows.val := by rw [hhalf, hiv]
  have h := forward_layer_loop_spec inst hl self layer data half blocks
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

/-- `g` is the array after the layers `m - 1, …, L` have run on `c`. -/
def Reach (β : ℕ → E) (offset : E) (m : ℕ) (c : ℕ → E) (L : ℕ) (g : ℕ → E) : Prop :=
  ∃ D : ℕ → ℕ → E, D m = c ∧ D L = g ∧
    ∀ L', L ≤ L' → L' < m → IsLayer (2 ^ L') (2 ^ (m - L' - 1))
      (fun q => (What β L').eval (pt β offset m (2 ^ (L' + 1) * q))) (D (L' + 1)) (D L')

theorem reach_step (β : ℕ → E) (offset : E) (m : ℕ) (c : ℕ → E) (L : ℕ) (g g' : ℕ → E)
    (hL : L < m) (hr : Reach β offset m c (L + 1) g)
    (hs : IsLayer (2 ^ L) (2 ^ (m - L - 1))
      (fun q => (What β L).eval (pt β offset m (2 ^ (L + 1) * q))) g g') :
    Reach β offset m c L g' := by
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

theorem forward_rows_loop_spec [CharP E 2] (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (data : Slice E) (layer : Std.Usize) (hlayer : layer.val = m)
    (hlen : data.val.length = 2 ^ m) :
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows_loop inst self.basis self.offset
        self.normalized self.normalized_offset 1#usize data layer ⦃ r =>
      r.val.length = 2 ^ m ∧ Reach β offset m (fn data) 0 (fn r) ⦄ := by
  unfold subspace.Subspace.Insts.Ark_transformsDomain.forward_rows_loop
  apply loop.spec_decr_nat (fun p : Slice E × Std.Usize => p.2.val)
    (fun p => p.2.val ≤ m ∧ p.1.val.length = 2 ^ m ∧ Reach β offset m (fn data) p.2.val (fn p.1))
  · rintro ⟨d, L⟩ ⟨hL, hlen', hreach⟩
    simp only at hL hlen' hreach
    unfold subspace.Subspace.Insts.Ark_transformsDomain.forward_rows_loop.body
    simp only []
    by_cases hlt : L > 0#usize
    · simp only [hlt, ite_true]
      have hLv : 0 < L.val := by scalar_tac
      step as ⟨ layer1, hlayer1 ⟩
      have h := forward_layer_spec inst hl self β offset m wf layer1 1#usize d (by omega)
        (by rw [hlen']; simp)
      step with h as ⟨ data1, h1, h2 ⟩
      rw [mul_one] at h2
      have hL1 : L.val = layer1.val + 1 := by omega
      rw [hL1] at hreach
      exact ⟨by omega, h1.trans hlen',
        reach_step β offset m (fn data) layer1.val (fn d) (fn data1) (by omega) hreach h2,
        by omega⟩
    · simp only [hlt, ite_false]
      have : L.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at hreach
      exact ⟨hlen', hreach⟩
  · refine ⟨le_of_eq hlayer, hlen, ?_⟩
    show Reach β offset m (fn data) layer.val (fn data)
    rw [hlayer]
    exact ⟨fun _ => fn data, rfl, rfl, fun L' h1 h2 => by omega⟩

theorem uoverflowing_mul_one (x : Std.Usize) : uoverflowing_mul x 1#usize = (x, false) := by
  unfold uoverflowing_mul
  have h1 : x.val * (1#usize : Std.Usize).val = x.val := by simp
  have h2 : x.val < 2 ^ Std.UScalarTy.Usize.numBits := by
    have := x.hBounds
    simpa using this
  rw [h1]
  refine Prod.ext ?_ ?_
  · simp only
    cases x with | mk bv => simp [Std.UScalar.val]
  · simp only [decide_eq_false_iff_not, not_le]
    exact h2

/-- One row of the right length passes the shape check. -/
theorem check_shape_one (size len : Std.Usize) (h : size = len) :
    check_shape size 1#usize len ⦃ r => r = core.result.Result.Ok () ⦄ := by
  subst h
  unfold check_shape
  simp [core.num.Usize.checked_mul, core.cmp.PartialEq.ne.default,
    core.num.Usize.overflowing_mul, rust_primitives.arithmetic.overflowing_mul_usize,
    uoverflowing_mul_one, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.Usize.Insts.CoreCmpPartialEqUsize, WP.spec_ok]

theorem points_spec (inst : ark_interop.FieldElement E) (self : subspace.Subspace E) (β : ℕ → E)
    (offset : E) (m : ℕ) (wf : WF self β offset m) :
    subspace.Subspace.points inst self ⦃ r => r.val = 2 ^ m ⦄ := by
  have hbits : m < System.Platform.numBits := by
    obtain ⟨h, -, -, -, -, -, -, -⟩ := wf; exact h
  have hlb : self.basis.val.length = m := by
    obtain ⟨-, h, -, -, -, -, -, -⟩ := wf; exact h
  have hpsize : 2 ^ m < Std.Usize.size := by
    have hpm : 2 ^ m < 2 ^ System.Platform.numBits := Nat.pow_lt_pow_right Nat.one_lt_two hbits
    have hsz := usize_size
    omega
  unfold subspace.Subspace.points
  step with vec_len_spec as ⟨ mm, hmm ⟩
  step as ⟨ pts, hpts ⟩
  rw [hpts, Nat.one_shiftLeft, hmm, hlb]
  exact Nat.mod_eq_of_lt hpsize

/-- **`forward_rows` with one row is the novel-basis encoding.**  On a well
formed `Subspace` over a linearly independent basis, the transform of `data`
returns `Ok`, and entry `i` of the result is the value at the point `i` of
the polynomial whose novel-basis coefficients are `data`. -/
theorem forward_rows_encode [CharP E 2] (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0)
    (data : Slice E) (hlen : data.val.length = 2 ^ m) :
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows inst self 1#usize data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = 2 ^ m ∧
      ∀ i : Fin (2 ^ m), fn r.2 i =
        encode β m (2 ^ m) (2 ^ m) (fun x => pt β offset m x) (fun h => fn data h) i ⦄ := by
  have hlb : self.basis.val.length = m := by
    obtain ⟨-, h, -, -, -, -, -, -⟩ := wf; exact h
  unfold subspace.Subspace.Insts.Ark_transformsDomain.forward_rows
  step with points_spec inst self β offset m wf as ⟨ pts, hpts ⟩
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  have hpl : pts = data.len := by scalar_tac
  step with check_shape_one pts data.len hpl as ⟨ r, hr ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, bind_tc_ok, bind_ok]
  step with vec_len_spec as ⟨ layer, hlayer ⟩
  have h := forward_rows_loop_spec inst hl self β offset m wf data layer (by rw [hlayer, hlb]) hlen
  step with h as ⟨ data1, h1, h2 ⟩
  obtain ⟨D, hm, h0, hD⟩ := h2
  refine ⟨h1, fun i => ?_⟩
  rw [← h0]
  exact layers_encode β offset m (fn data) D hind (fun i _ => by rw [hm])
    (fun L hL => hD L (Nat.zero_le _) hL) i

/-- The same with the message zero-extended to the domain, as `ark-codes`
does before the transform: the result is the encoding of the message. -/
theorem forward_rows_encode_message [CharP E 2] (inst : ark_interop.FieldElement E) (hl : Lawful inst)
    (self : subspace.Subspace E) (β : ℕ → E) (offset : E) (m : ℕ) (wf : WF self β offset m)
    (hind : ∀ L < m, (Wpoly β L).eval (β L) ≠ 0)
    (data : Slice E) (hlen : data.val.length = 2 ^ m)
    (k : ℕ) (hk : k ≤ 2 ^ m) (c : Fin k → E)
    (hdata : ∀ h : Fin (2 ^ m), fn data h = LinearCodes.NovelBasis.FFT.zeroExtend c h) :
    subspace.Subspace.Insts.Ark_transformsDomain.forward_rows inst self 1#usize data ⦃ r =>
      r.1 = core.result.Result.Ok () ∧ r.2.val.length = 2 ^ m ∧
      ∀ i : Fin (2 ^ m), fn r.2 i = encode β m k (2 ^ m) (fun x => pt β offset m x) c i ⦄ := by
  refine WP.spec_mono (forward_rows_encode inst hl self β offset m wf hind data hlen) ?_
  rintro r ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun i => ?_⟩
  rw [h3 i, ← LinearCodes.NovelBasis.FFT.encode_zeroExtend β m k (2 ^ m) (2 ^ m) hk]
  congr 1
  funext h
  exact hdata h

end ark_transforms.refine
