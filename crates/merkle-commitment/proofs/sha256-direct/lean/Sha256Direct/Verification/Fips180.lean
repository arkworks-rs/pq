import Sha256Direct.Verification.Sha256Chain
import Sha256Direct.Verification.FipsSpec
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.unusedSimpArgs false

/-! # FIPS 180-4 SHA-256, and the extracted compression function

**The specification in this file is hand-transcribed from FIPS 180-4**
(Secure Hash Standard, August 2015, https://doi.org/10.6028/NIST.FIPS.180-4),
independently of the Rust code and of its extraction:

* §4.1.2: the functions `Ch`, `Maj`, `Σ₀ = Sigma0`, `Σ₁ = Sigma1`,
  `σ₀ = sigma0`, `σ₁ = sigma1` on 32-bit words (`BitVec 32`);
* §4.2.2: the 64 constants `K`;
* §5.1.1 / §5.2.1: padding and parsing of a byte message into 512-bit
  blocks of 16 big-endian words;
* §5.3.3: the initial hash value `H0`;
* §6.2.2: the message schedule, the 64 rounds and the final addition
  (`compress`), and the whole hash (`hash`).

It is checked against the FIPS 180-2 Appendix B example "abc" (one block; as
words and as bytes) and the digest of the empty message, by kernel evaluation
(`decide +kernel`: the kernel reduces `decide p` to `true`; no
`Lean.ofReduceBool`, no native code).

Then `compressFn_eq` proves that the extracted `compress_block`
(`ark_mc.sha_chain.compressFn`) is FIPS 180-4 `compress`, with states read as
8 words and the block read as 16 big-endian words; it is proved loop by loop
(`loop0_spec`: reading the block, `loop1_spec`: the schedule, `loop2_spec`:
the rounds, `loop3_spec`: the final addition), with no `bv_decide`.

Corollary `sha256Bytes_147_fips`: on a 147-byte input (the tree's node input)
the extracted one-shot SHA-256 `sha256Bytes` is FIPS 180-4 `hash`. Only this
length is stated; the tree hashes no other length on the covered path. -/


/-! ## The extracted compression function is FIPS 180-4 `compress` -/

namespace ark_mc.fips180
open ark_mc.level_spec ark_mc.sha_chain ark_hashers.sha256.fips_180_4

/-- Words of a `U32` array. -/
def words {n : Std.Usize} (a : Array Std.U32 n) : List Word := a.val.map (·.bv)
/-- Bytes of a `U8` array. -/
def bytes {n : Std.Usize} (a : Array Std.U8 n) : List (BitVec 8) := a.val.map (·.bv)

/-! ### Word-level facts about the extracted `U32` operations -/

theorem fromBEBytes4 (a b c d : BitVec 8) :
    (BitVec.fromBEBytes [a, b, c, d]).cast (by simp) = word a b c d := by
  ext j hj
  simp only [BitVec.getElem_cast, BitVec.fromBEBytes, BitVec.fromLEBytes_getElem, word]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Byte.testBit, ← BitVec.getLsbD_eq_getElem, BitVec.testBit_toNat, BitVec.getLsbD_append]
  rcases (by omega : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32)) with
    h | h | h | h
  · simp only [show j / 8 = 0 by omega, show j % 8 = j by omega]
    simp [h]
  · simp only [show j / 8 = 1 by omega, show j % 8 = j - 8 by omega]
    simp [show ¬ j < 8 by omega, show j - 8 < 8 by omega]
  · simp only [show j / 8 = 2 by omega, show j % 8 = j - 16 by omega]
    simp [show ¬ j < 8 by omega, show ¬ j - 8 < 8 by omega, show j - 8 - 8 < 8 by omega,
      show j - 8 - 8 = j - 16 by omega]
    omega
  · simp only [show j / 8 = 3 by omega, show j % 8 = j - 24 by omega]
    simp [show ¬ j < 8 by omega, show ¬ j - 8 < 8 by omega, show ¬ j - 8 - 8 < 8 by omega,
      show j - 8 - 8 - 8 = j - 24 by omega]

theorem take_set_succ {α : Type} (l : List α) (k : Nat) (x : α) (h : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (le_refl _)]
  simp [h]

theorem take_map_range_succ {α : Type} (f : Nat → α) (n k : Nat) (h : k < n) :
    ((List.range n).map f).take (k + 1) = ((List.range n).map f).take k ++ [f k] := by
  rw [← List.map_take, ← List.map_take, List.take_range, List.take_range,
    show min (k + 1) n = k + 1 by omega, show min k n = k by omega, List.range_succ]
  simp

theorem getD_map_bv (l : List Std.U8) (i : Nat) (h : i < l.length) :
    (l.map (·.bv)).getD i 0 = (l[i]'h).bv := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem from_be_bytes_make (a b c d : Std.U8) (h : [a, b, c, d].length = (4#usize).val) :
    (Aeneas.Std.core.num.U32.from_be_bytes (Array.make 4#usize [a, b, c, d] h)).bv =
      word a.bv b.bv c.bv d.bv := by
  have key : ∀ (l : List (BitVec 8)) (hl : l = [a.bv, b.bv, c.bv, d.bv])
      (h1 : 8 * l.length = 32) (h2 : 8 * [a.bv, b.bv, c.bv, d.bv].length = 32),
      (BitVec.fromBEBytes l).cast h1 = (BitVec.fromBEBytes [a.bv, b.bv, c.bv, d.bv]).cast h2 := by
    intro l hl h1 h2; subst hl; rfl
  exact (key _ (by simp [Array.make_val]) (by simp [Array.make_val]) (by simp)).trans
    (fromBEBytes4 _ _ _ _)

/-! ### Loop 0: reading the block as 16 big-endian words -/

theorem loop0_spec (block : Array Std.U8 64#usize) (k : Std.Usize) (hk : k.val ≤ 16)
    (sched : Array Std.U32 64#usize)
    (hs : (words sched).take k.val = (blockWords (bytes block)).take k.val) :
    compress_block_loop0 { start := k, «end» := 16#usize } block sched ⦃ r =>
      (words r).take 16 = blockWords (bytes block) ⦄ := by
  unfold compress_block_loop0
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Array Std.U32 64#usize => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = 16#usize ∧ p.1.start.val ≤ 16 ∧
      (words p.2).take p.1.start.val = (blockWords (bytes block)).take p.1.start.val)
  · rintro ⟨⟨st, en⟩, sc⟩ ⟨hen, hst, hsc⟩
    simp only at hen hst hsc ⊢
    simp only [hen]
    unfold compress_block_loop0.body
    by_cases hlt : st.val < (16#usize).val
    · obtain ⟨st', hst', hnext⟩ := range_next_lt { start := st, «end» := 16#usize } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair]
      step as ⟨ i, hi ⟩
      step as ⟨ x0, _, hx0 ⟩
      step as ⟨ i2, hi2 ⟩
      step as ⟨ x1, _, hx1 ⟩
      step as ⟨ i4, hi4 ⟩
      step as ⟨ x2, _, hx2 ⟩
      step as ⟨ i6, hi6 ⟩
      step as ⟨ x3, _, hx3 ⟩
      step as ⟨ i8, hi8 ⟩
      step as ⟨ a, ha ⟩
      simp only at hst'
      have hst16 : st.val < 16 := by simpa using hlt
      have h16 : (16#usize).val = 16 := rfl
      refine ⟨by omega, ?_, by omega⟩
      have hl : st.val < (words sc).length := by simp [words]; omega
      rw [hst', ha]
      simp only [words, Array.set_val_eq, List.map_set] at hsc hl ⊢
      rw [take_set_succ _ _ _ hl, hsc, blockWords, take_map_range_succ _ _ _ hst16]
      congr 2
      rw [hi8]
      try simp only [hx0, hx1, hx2, hx3]
      rw [from_be_bytes_make]
      have hb : block.val.length = 64 := by simp
      simp only [bytes]
      rw [getD_map_bv block.val _ (by omega : 4 * st.val < block.val.length),
        getD_map_bv block.val _ (by omega : 4 * st.val + 1 < block.val.length),
        getD_map_bv block.val _ (by omega : 4 * st.val + 2 < block.val.length),
        getD_map_bv block.val _ (by omega : 4 * st.val + 3 < block.val.length)]
      congr <;> omega
    · rw [range_next_ge _ hlt]
      simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, Aeneas.Std.WP.spec_ok]
      have h16 : st.val = 16 := by simp at hlt; omega
      rw [← h16, hsc, List.take_of_length_le (by simp [blockWords]; omega)]
  · exact ⟨rfl, hk, hs⟩

/-! ### Loop 1: the message schedule -/

/-- `W_{t+16}` from `W_0 … W_{t+15}` (§6.2.2 step 1). -/
def nextW (W : List Word) (t : Nat) : Word :=
  sigma1 (W.getD (t + 14) 0) + W.getD (t + 9) 0 + sigma0 (W.getD (t + 1) 0) + W.getD t 0

theorem schedFrom_succ (n : Nat) (M : List Word) :
    schedFrom (n + 1) M = schedFrom n M ++ [nextW (schedFrom n M) n] := by
  simp [schedFrom, List.range_succ, List.foldl_append, nextW]

theorem schedFrom_length (n : Nat) (M : List Word) : (schedFrom n M).length = M.length + n := by
  induction n with
  | zero => simp [schedFrom]
  | succ n ih => rw [schedFrom_succ]; simp [ih]; omega

theorem schedFrom_take (M : List Word) (n m : Nat) (h : n ≤ m) :
    (schedFrom m M).take (M.length + n) = schedFrom n M := by
  induction m with
  | zero => rw [show n = 0 by omega]; simp [schedFrom]
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · rw [schedFrom_succ, List.take_append_of_le_length (by rw [schedFrom_length]; omega),
        ih (by omega)]
    · rw [show n = m + 1 by omega, List.take_of_length_le (by rw [schedFrom_length])]

@[simp] theorem rotate_right_bv (x n : Std.U32) :
    (UScalar.rotate_right x n).bv = x.bv.rotateRight n.val := rfl

theorem loop1_spec (M : List Word) (k : Std.Usize)
    (hk : 16 ≤ k.val ∧ k.val ≤ 64) (sched : Array Std.U32 64#usize)
    (hs : (words sched).take k.val = schedFrom (k.val - 16) M) :
    compress_block_loop1 { start := k, «end» := 64#usize } sched ⦃ r =>
      words r = schedule M ⦄ := by
  unfold compress_block_loop1
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Array Std.U32 64#usize => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = 64#usize ∧ 16 ≤ p.1.start.val ∧ p.1.start.val ≤ 64 ∧
      (words p.2).take p.1.start.val = schedFrom (p.1.start.val - 16) M)
  · rintro ⟨⟨st, en⟩, sc⟩ ⟨hen, hst0, hst, hsc⟩
    simp only at hen hst0 hst hsc ⊢
    simp only [hen]
    unfold compress_block_loop1.body
    by_cases hlt : st.val < (64#usize).val
    · obtain ⟨st', hst', hnext⟩ := range_next_lt { start := st, «end» := 64#usize } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair]
      step as ⟨ j15, hj15, _ ⟩
      step as ⟨ a15, _, ha15 ⟩
      step as ⟨ r7, hr7 ⟩
      step as ⟨ a15', _, ha15' ⟩
      step as ⟨ r18, hr18 ⟩
      step as ⟨ x1, _, hx1 ⟩
      step as ⟨ a15'', _, ha15'' ⟩
      step as ⟨ sh3, _, hsh3, _ ⟩
      step as ⟨ s0, _, hs0 ⟩
      step as ⟨ j2, hj2, _ ⟩
      step as ⟨ a2, _, ha2 ⟩
      step as ⟨ r17, hr17 ⟩
      step as ⟨ a2', _, ha2' ⟩
      step as ⟨ r19, hr19 ⟩
      step as ⟨ x2, _, hx2 ⟩
      step as ⟨ a2'', _, ha2'' ⟩
      step as ⟨ sh10, _, hsh10, _ ⟩
      step as ⟨ s1, _, hs1 ⟩
      step as ⟨ j16, hj16, _ ⟩
      step as ⟨ a16, _, ha16 ⟩
      step as ⟨ w1, hw1 ⟩
      step as ⟨ j7, hj7, _ ⟩
      step as ⟨ a7, _, ha7 ⟩
      step as ⟨ w2, hw2 ⟩
      step as ⟨ w3, hw3 ⟩
      step as ⟨ a, ha ⟩
      simp only at hst'
      have hst64 : st.val < 64 := by simpa using hlt
      have h64 : (64#usize).val = 64 := rfl
      refine ⟨by omega, by omega, ?_, by omega⟩
      have hl : st.val < (words sc).length := by simp [words]; omega
      have rd : ∀ (j : Std.Usize) (hj : j.val < st.val) (hjl : j.val < sc.val.length),
          (sc.val[j.val]'hjl).bv = (schedFrom (st.val - 16) M).getD j.val 0 := by
        intro j hj hjl
        rw [← hsc, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
        simp [words, List.getElem?_eq_getElem hjl]
      have hw : w3.bv = nextW (schedFrom (st.val - 16) M) (st.val - 16) := by
        rw [hw3, hw2, hw1]
        simp only [Aeneas.Std.U32.wrapping_add_bv_eq, hs1, hx2, hsh10, hr17, hr19, hs0, hx1, hsh3,
          hr7, hr18, rotate_right_bv, ha2, ha2', ha2'', ha15, ha15', ha15'', ha16, ha7]
        rw [rd j2 (by omega), rd j15 (by omega), rd j16 (by omega), rd j7 (by omega)]
        rw [hj2, hj15, hj16, hj7]
        simp only [nextW, sigma0, sigma1, ROTR, SHR, show st.val - 16 + 14 = st.val - 2 by omega,
          show st.val - 16 + 9 = st.val - 7 by omega, show st.val - 16 + 1 = st.val - 15 by omega]
        have e7 : (7#u32).val = 7 := rfl
        have e17 : (17#u32).val = 17 := rfl
        have e18 : (18#u32).val = 18 := rfl
        have e19 : (19#u32).val = 19 := rfl
        rw [e7, e17, e18, e19]
        ac_rfl
      rw [hst', ha]
      simp only [words, Array.set_val_eq, List.map_set] at hsc hl ⊢
      rw [take_set_succ _ _ _ hl, hsc, hw, show st.val + 1 - 16 = (st.val - 16) + 1 by omega,
        schedFrom_succ]
    · rw [range_next_ge _ hlt]
      simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, Aeneas.Std.WP.spec_ok]
      have h64 : st.val = 64 := by simp at hlt; omega
      rw [h64, List.take_of_length_le (by simp [words])] at hsc
      rw [hsc, schedule]
  · exact ⟨rfl, hk.1, hk.2, hs⟩

/-! ### Loop 2: the 64 rounds -/

theorem words_ROUND_CONSTANTS : words ROUND_CONSTANTS = K := by
  unfold ROUND_CONSTANTS
  decide +kernel

theorem rounds_succ (n : Nat) (W H : List Word) :
    rounds (n + 1) W H = round (rounds n W H) (K.getD n 0) (W.getD n 0) := by
  simp [rounds, List.range_succ, List.foldl_append]

theorem arr8 (w : Array Std.U32 8#usize) :
    ∃ a b c d e f g h, w.val = [a, b, c, d, e, f, g, h] := by
  have hl : w.val.length = 8 := by simp
  generalize w.val = l at hl ⊢
  match l, hl with
  | [a, b, c, d, e, f, g, h], _ => exact ⟨a, b, c, d, e, f, g, h, rfl⟩

theorem loop2_spec (sched : Array Std.U32 64#usize) (H : List Word) (k : Std.Usize)
    (hk : k.val ≤ 64) (w : Array Std.U32 8#usize) (hw : words w = rounds k.val (words sched) H) :
    compress_block_loop2 { start := k, «end» := 64#usize } sched w ⦃ r =>
      words r = rounds 64 (words sched) H ⦄ := by
  unfold compress_block_loop2
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Array Std.U32 8#usize => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = 64#usize ∧ p.1.start.val ≤ 64 ∧
      words p.2 = rounds p.1.start.val (words sched) H)
  · rintro ⟨⟨st, en⟩, wk⟩ ⟨hen, hst, hwk⟩
    simp only at hen hst hwk ⊢
    simp only [hen]
    unfold compress_block_loop2.body
    by_cases hlt : st.val < (64#usize).val
    · obtain ⟨st', hst', hnext⟩ := range_next_lt { start := st, «end» := 64#usize } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair]
      obtain ⟨a, b, c, d, e, f, g, h, h8⟩ := arr8 wk
      step*
      have hst64 : st.val < 64 := by simpa using hlt
      have h64 : (64#usize).val = 64 := rfl
      simp only at hst'
      refine ⟨by omega, ?_, by omega⟩
      rw [hst', rounds_succ, ← hwk]
      have hK : (words ROUND_CONSTANTS).getD st.val 0 = K.getD st.val 0 := by
        rw [words_ROUND_CONSTANTS]
      rw [← hK]
      subst_vars
      have l0 : (0#usize).val = 0 := rfl
      have l1 : (1#usize).val = 1 := rfl
      have l2 : (2#usize).val = 2 := rfl
      have l3 : (3#usize).val = 3 := rfl
      have l4 : (4#usize).val = 4 := rfl
      have l5 : (5#usize).val = 5 := rfl
      have l6 : (6#usize).val = 6 := rfl
      have l7 : (7#usize).val = 7 := rfl
      simp only [words, Array.set_val_eq, h8, l0, l1, l2, l3, l4, l5, l6, l7]
      have hr : st.val < ROUND_CONSTANTS.val.length := by simp; omega
      have hs : st.val < sched.val.length := by simp; omega
      simp [List.set, round, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hs]
      simp only [Sigma1, Sigma0, Ch, Maj, ROTR, *, UScalar.bv_xor, UScalar.bv_and, UScalar.bv_not,
        rotate_right_bv]
      have r2 : (2#u32).val = 2 := rfl
      have r6 : (6#u32).val = 6 := rfl
      have r11 : (11#u32).val = 11 := rfl
      have r13 : (13#u32).val = 13 := rfl
      have r22 : (22#u32).val = 22 := rfl
      have r25 : (25#u32).val = 25 := rfl
      simp [r2, r6, r11, r13, r22, r25]
    · rw [range_next_ge _ hlt]
      simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, Aeneas.Std.WP.spec_ok]
      have h64 : st.val = 64 := by simp at hlt; omega
      rw [hwk, h64]
  · exact ⟨rfl, hk, hw⟩

/-! ### Loop 3: the final addition -/

theorem set_take_drop {α : Type} (Z B : List α) (k : Nat) (x : α) (hk : k < Z.length)
    (hB : k < B.length) (hx : x = Z[k]) :
    (Z.take k ++ B.drop k).set k x = Z.take (k + 1) ++ B.drop (k + 1) := by
  have := set_at_length (Z.take k) (B.drop k) x (by simp; omega)
  rw [List.length_take, Nat.min_eq_left (by omega)] at this
  rw [this, List.take_succ_eq_append_getElem hk, hx, List.drop_drop]

theorem loop3_spec (st0 working : Array Std.U32 8#usize) (k : Std.Usize) (hk : k.val ≤ 8)
    (s : Array Std.U32 8#usize)
    (hs : words s = (List.zipWith (· + ·) (words st0) (words working)).take k.val ++
      (words st0).drop k.val) :
    compress_block_loop3 { start := k, «end» := 8#usize } s working ⦃ r =>
      words r = List.zipWith (· + ·) (words st0) (words working) ⦄ := by
  unfold compress_block_loop3
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Array Std.U32 8#usize => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = 8#usize ∧ p.1.start.val ≤ 8 ∧
      words p.2 = (List.zipWith (· + ·) (words st0) (words working)).take p.1.start.val ++
        (words st0).drop p.1.start.val)
  · rintro ⟨⟨st, en⟩, sc⟩ ⟨hen, hst, hsc⟩
    simp only at hen hst hsc ⊢
    simp only [hen]
    unfold compress_block_loop3.body
    by_cases hlt : st.val < (8#usize).val
    · obtain ⟨st', hst', hnext⟩ := range_next_lt { start := st, «end» := 8#usize } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair]
      step as ⟨ x, _, hx ⟩
      step as ⟨ y, _, hy ⟩
      step as ⟨ z, hz ⟩
      step as ⟨ a, ha ⟩
      simp only at hst'
      have hst8 : st.val < 8 := by simpa using hlt
      have h8 : (8#usize).val = 8 := rfl
      refine ⟨by omega, ?_, by omega⟩
      set Z := List.zipWith (· + ·) (words st0) (words working) with hZ
      have hZl : Z.length = 8 := by simp [hZ, words]
      have hP : (Z.take st.val).length = st.val := by simp [hZl]; omega
      have hD : 0 < ((words st0).drop st.val).length := by simp [words]; omega
      have hxv : x.bv = (words st0)[st.val]'(by simp [words]; omega) := by
        have : (words sc)[st.val]'(by simp [words]; omega) = x.bv := by simp [words, hx]
        rw [← this]; simp only [hsc]
        rw [List.getElem_append_right (by omega)]
        simp [hP]
      have hz : z.bv = Z[st.val]'(by omega) := by
        rw [hz, Aeneas.Std.U32.wrapping_add_bv_eq, hxv, hy]
        simp [hZ, words]
      rw [hst', ha]
      simp only [words, Array.set_val_eq, List.map_set] at hsc ⊢
      rw [hsc, set_take_drop _ _ _ _ (by omega) (by simp; omega) hz]
    · rw [range_next_ge _ hlt]
      simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, Aeneas.Std.WP.spec_ok]
      have h8 : st.val = 8 := by simp at hlt; omega
      rw [hsc, h8, List.take_of_length_le (by simp [words]), List.drop_of_length_le (by simp [words])]
      simp
  · exact ⟨rfl, hk, hs⟩

/-! ### The whole compression function -/

theorem compress_block_fips (s : Array Std.U32 8#usize) (b : Array Std.U8 64#usize) :
    compress_block s b ⦃ r => words r = compress (words s) (blockWords (bytes b)) ⦄ := by
  unfold compress_block
  step with loop0_spec as ⟨ s1, hs1 ⟩
  · simp
  step with loop1_spec (blockWords (bytes b)) as ⟨ s2, hs2 ⟩
  · simp only [show (16#usize).val = 16 from rfl, Nat.sub_self, hs1]; rfl
  step with loop2_spec s2 (words s) as ⟨ w, hw ⟩
  · rfl
  apply WP.spec_mono (loop3_spec s w _ (by simp) s (by simp))
  intro r hr
  rw [hr, hw, hs2]
  rfl

/-- **B2.** The extracted SHA-256 compression function is FIPS 180-4 `compress`
(§6.2.2 steps 1–4), with the state read as 8 words and the block as 16
big-endian words. -/
theorem compressFn_eq (s : Array Std.U32 8#usize) (b : Array Std.U8 64#usize) :
    words (compressFn s b) = compress (words s) (blockWords (bytes b)) := by
  have h := compress_block_fips s b
  rw [compress_block_eq, WP.spec_ok] at h
  exact h

/-! ### Corollary: the tree's 147-byte node input is hashed with FIPS 180-4 SHA-256

`sha_chain.sha256Bytes_147` (three compression calls) and `compressFn_eq`. -/

theorem words_iv : words iv = H0 := by
  unfold iv INITIAL_HASH_VALUE
  decide +kernel

theorem bytes_digestOf (s : Array Std.U32 8#usize) :
    bytes (digestOf s) = (words s).flatMap
      (fun w => [w.extractLsb' 24 8, w.extractLsb' 16 8, w.extractLsb' 8 8, w.extractLsb' 0 8]) := by
  obtain ⟨a, b, c, d, e, f, g, h, h8⟩ := arr8 s
  simp only [bytes, words, digestOf, h8]
  rfl

theorem blockWords_take (L : List (BitVec 8)) : blockWords L = blockWords (L.take 64) := by
  unfold blockWords
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  simp [show 4 * j < 64 by omega, show 4 * j + 1 < 64 by omega, show 4 * j + 2 < 64 by omega,
    show 4 * j + 3 < 64 by omega]

theorem sha256Bytes_147_fips (x : List Std.U8) (hx : x.length = 147) :
    bytes (sha256Bytes x) = hash (x.map (·.bv)) := by
  rw [sha256Bytes_147 x hx, bytes_digestOf, compressFn_eq, compressFn_eq, compressFn_eq, words_iv]
  set m := x.map (·.bv) with hm
  have hml : m.length = 147 := by simp [hm, hx]
  have hpad : pad m = m ++ [0x80#8] ++ List.replicate 36 0#8 ++
      (List.range 8).map (fun k => (BitVec.ofNat 64 (8 * 147)).extractLsb' (8 * (7 - k)) 8) := by
    simp only [pad, hml]
  have hPl : (pad m).length = 192 := by rw [hpad]; simp [hml]
  have hparse : parse (pad m) =
      [blockWords (pad m), blockWords ((pad m).drop 64), blockWords ((pad m).drop 128)] := by
    simp only [parse, hPl]; rfl
  have hblk : ∀ i, 64 * i + 64 ≤ x.length →
      bytes (blockAt x i) = ((m.drop (64 * i)).take 64) := by
    intro i hi
    simp only [bytes, blockAt, prefixOf, hm, Array.from_val]
    rw [List.take_append_of_le_length (by simp; omega)]
    simp [List.map_take, List.map_drop]
  have h0 : blockWords (bytes (blockAt x 0)) = blockWords (pad m) := by
    rw [hblk 0 (by omega), blockWords_take (pad m), hpad]
    simp only [List.append_assoc]
    rw [List.take_append_of_le_length (by omega)]
    simp
  have h1 : blockWords (bytes (blockAt x 1)) = blockWords ((pad m).drop 64) := by
    rw [hblk 1 (by omega), blockWords_take ((pad m).drop 64), hpad]
    simp only [List.append_assoc]
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  have h2 : bytes (finalBlock (x.drop 128) 147) = (pad m).drop 128 := by
    rw [hpad]
    simp only [List.append_assoc]
    rw [List.drop_append_of_le_length (by omega)]
    simp only [bytes, finalBlock, Array.from_val, be64, List.map_append, List.map_take, List.map_map,
      List.map_replicate]
    have e1 : List.map (fun x : Std.U8 => x.bv) [128#u8] = [128#8] := rfl
    have e2 : U8.bv 0#u8 = 0#8 := rfl
    have e3 : List.replicate 55 (0#8 : BitVec 8) = List.replicate 36 0#8 ++ List.replicate 19 0#8 := by
      simp [List.replicate_append_replicate]
    rw [e1, e2, e3, ← List.append_assoc, ← List.append_assoc,
      List.take_left' (by simp; omega), hm, List.map_drop]
    simp only [List.append_assoc]
    rfl
  simp only [hash, hashWords, hparse, h0, h1, h2, List.foldl]

end ark_mc.fips180
