import Sha256Direct.Verification.Level
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.unusedSimpArgs false

/-! # SHA-256 of a fixed-length input as a fixed chain of compressions

Rust: `crates/hashers/src/sha256/{mod.rs,fips_180_4.rs}`.

The tree never hashes a message of unknown length: every digest it computes
is `Sha256SharedPrefix::<N>::new(input[..64]).compress(input)` for a constant
`N`, i.e. a fixed chain of compression calls. This file states that chain with
pure functions taken from the extraction:

* `compressFn s b`: the extracted `compress_block` as a total function
  (`compress_block_eq`: the extracted code returns `ok (compressFn s b)`);
* `iv`: the extracted `INITIAL_HASH_VALUE`;
* `finalBlock tail totalLen`: `tail ‖ 0x80 ‖ 0…0 ‖ be64(8·totalLen)`
  (`final_block_eq`: the extracted `final_block` returns it when
  `tail.length ≤ 55`);
* `digestOf s`: the 32 big-endian bytes of the state
  (`digest_eq`).

Main results:
* `sha256Bytes_chain`: for any input of length `N` with `64 ≤ N`,
  `N % 64 ≤ 55` and `8·N < 2^64`, `sha256Bytes x` is a left fold of
  `compressFn` over the whole 64-byte blocks, then the final block.
* `sha256Bytes_147`: the three-call chain for a 147-byte input.

`compressFn` is related to FIPS 180-4 in `Fips180.lean`. -/

namespace ark_mc.sha_chain
open ark_mc.level_spec ark_hashers.sha256.fips_180_4

/-! ### Definitions -/

/-- The extracted `compress_block` as a total function. It never fails
(`compress_block_ok`), so the default branch is unreachable. -/
def compressFn (s : Array Std.U32 8#usize) (b : Array Std.U8 64#usize) : Array Std.U32 8#usize :=
  match (compress_block s b).match with
  | .ok r => r
  | _ => s

/-- The extracted initial hash value. -/
def iv : Array Std.U32 8#usize := INITIAL_HASH_VALUE

/-- Byte `k` (`k = 0` most significant) of the 64-bit big-endian encoding of `m mod 2^64`. -/
def be64 (m : Nat) : List Std.U8 :=
  (List.range 8).map (fun k => ⟨(BitVec.ofNat 64 m).extractLsb' (8 * (7 - k)) 8⟩)

/-- The padded last block: the tail bytes, `0x80`, zeros, then the bit length
`8·totalLen` as a 64-bit big-endian integer (FIPS 180-4 §5.1.1). Meaningful
for `tail.length ≤ 55`; longer tails are cut at byte 56. -/
def finalBlock (tail : List Std.U8) (totalLen : Nat) : Array Std.U8 64#usize :=
  Array.from ((tail ++ [128#u8] ++ List.replicate 55 0#u8).take 56 ++ be64 (8 * totalLen)) (by
    simp [be64])

/-- The 32 big-endian bytes of the 8 state words. -/
def digestOf (s : Array Std.U32 8#usize) : Digest :=
  Array.from ((List.range 32).map (fun i => ⟨(s.val[i / 4]!).bv.extractLsb' (8 * (3 - i % 4)) 8⟩)) (by simp)

/-- Whole block `i` of `x` (bytes `64i … 64i+63`, zero-padded past the end). -/
def blockAt (x : List Std.U8) (i : Nat) : Array Std.U8 64#usize := prefixOf (x.drop (64 * i))

/-! ### The extracted pieces return these values -/

theorem compress_block_eq (s : Array Std.U32 8#usize) (b : Array Std.U8 64#usize) :
    compress_block s b = ok (compressFn s b) := by
  obtain ⟨r, hr, -⟩ := exists_of_spec (compress_block_ok s b)
  rw [compressFn, hr, RustM.match.ok]

@[step]
theorem compress_block_spec (s : Array Std.U32 8#usize) (b : Array Std.U8 64#usize) :
    compress_block s b ⦃ r => r = compressFn s b ⦄ := by
  rw [compress_block_eq, WP.spec_ok]

theorem toBEBytes_32 (x : BitVec 32) :
    x.toBEBytes = [x.extractLsb' 24 8, x.extractLsb' 16 8, x.extractLsb' 8 8, x.extractLsb' 0 8] := by
  simp [BitVec.toBEBytes, BitVec.toLEBytes]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i hi; simp; try (simp (disch := omega) only [decide_eq_true, Bool.true_and]; congr 1; omega))

theorem toBEBytes_64 (x : BitVec 64) :
    x.toBEBytes = (List.range 8).map (fun k => x.extractLsb' (8 * (7 - k)) 8) := by
  simp [BitVec.toBEBytes, BitVec.toLEBytes, List.range_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i hi; simp; try (simp (disch := omega) only [decide_eq_true, Bool.true_and]; congr 1; omega))


theorem pad_eq {α : Type} (T B : List α) (z x : α) (hT : T.length ≤ 55) (hB : B.length = 8) :
    (((List.replicate 64 z).setSlice! 0 T).set T.length x).setSlice! 56 B =
      (T ++ [x] ++ List.replicate 55 z).take 56 ++ B := by
  have e64 : List.replicate 64 z =
      List.replicate T.length z ++ ([z] ++ List.replicate (55 - T.length) z ++ List.replicate 8 z) := by
    simp only [List.singleton_append, ← List.replicate_succ, List.replicate_append_replicate]
    congr 1; omega
  have h1 : (List.replicate 64 z).setSlice! 0 T =
      T ++ ([z] ++ List.replicate (55 - T.length) z ++ List.replicate 8 z) := by
    rw [e64]
    have := setSlice_append [] (List.replicate T.length z ++
      ([z] ++ List.replicate (55 - T.length) z ++ List.replicate 8 z)) T
      (by simp only [List.length_append, List.length_replicate]; omega)
    simp only [List.nil_append, List.length_nil] at this
    rw [this, List.drop_left' (List.length_replicate ..)]
  have h3 : (T ++ [x] ++ List.replicate 55 z).take 56 =
      T ++ [x] ++ List.replicate (55 - T.length) z := by
    have : List.replicate 55 z = List.replicate (55 - T.length) z ++ List.replicate T.length z := by
      rw [List.replicate_append_replicate]; congr 1; omega
    have hl : (T ++ [x] ++ List.replicate (55 - T.length) z).length = 56 := by
      simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
    rw [this, ← List.append_assoc, List.take_left' hl]
  have h2 : ((T ++ ([z] ++ List.replicate (55 - T.length) z ++ List.replicate 8 z)).set T.length x)
      = (T ++ [x] ++ List.replicate (55 - T.length) z) ++ List.replicate 8 z := by
    rw [List.append_assoc [z], set_at_length _ _ _ (by simp)]
    simp
  have hP : (T ++ [x] ++ List.replicate (55 - T.length) z).length = 56 := by
    simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
  have h4 := setSlice_append (T ++ [x] ++ List.replicate (55 - T.length) z)
    (List.replicate 8 z) B (by simp [hB])
  rw [hP, hB, List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil] at h4
  rw [h1, h2, h4, h3]

theorem final_block_spec (tail : Slice Std.U8) (mb : Std.Usize) (ht : tail.val.length ≤ 55)
    (hmb : mb.val * 8 < 2 ^ 64) :
    final_block tail mb ⦃ r => r = finalBlock tail.val mb.val ⦄ := by
  unfold final_block
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok]
  have hl : tail.len.val = tail.val.length := by simp [Slice.len]
  step as ⟨ _ ⟩
  step with array_index_mut_rangeTo as ⟨ s, back, hs, hback ⟩
  step as ⟨ s1, hs1 ⟩
  · have : (64#usize).val = 64 := rfl
    rw [hs, Array.repeat_val, List.length_take, List.length_replicate]; omega
  step as ⟨ b2, hb2 ⟩
  step with array_index_mut_rangeFrom as ⟨ s2, back1, hs2, hback1 ⟩
  step as ⟨ i1, hi1 ⟩
  step as ⟨ i2, hi2 ⟩
  step as ⟨ a, ha ⟩
  step as ⟨ s3, hs3 ⟩
  step as ⟨ s4, hs4 ⟩
  apply Aeneas.Std.Array.ext
  rw [hback1, hs4, hs3, ha, hb2]
  simp only [Array.set_val_eq, hback, hs1, Array.repeat_val, hl]
  have h64 : (64#usize).val = 64 := rfl
  have hB : (Array.to_slice (Aeneas.Std.core.num.U64.to_be_bytes i2)).val = be64 (8 * mb.val) := by
    have hbv : i2.bv = BitVec.ofNat 64 (8 * mb.val) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : i1.val = mb.val := by
        rw [hi1]; simp [UScalar.cast_val_eq]; omega
      have : i2.bv.toNat = i2.val := rfl
      rw [this, hi2, h1]; simp; omega
    simp only [Array.to_slice, Aeneas.Std.core.num.U64.to_be_bytes, be64]
    simp [hbv, toBEBytes_64]
  rw [hB]
  simp only [h64]
  rw [pad_eq _ _ _ _ ht (by simp [be64]), finalBlock, Array.from_val]


theorem digestOf_chunk (hv : Array Std.U32 8#usize) (k : Nat) (hk : k < 8) :
    ((digestOf hv).val.drop (4 * k)).take 4 =
      (Aeneas.Std.core.num.U32.to_be_bytes (hv.val[k]!)).val := by
  simp only [Aeneas.Std.core.num.U32.to_be_bytes, toBEBytes_32, Array.from_val]
  apply List.ext_getElem
  · simp [digestOf]; omega
  · intro j h1 h2
    simp at h2
    simp only [digestOf, Array.from_val, List.getElem_take, List.getElem_drop, List.getElem_map,
      List.getElem_range]
    have e1 : (4 * k + j) / 4 = k := by omega
    have e2 : (4 * k + j) % 4 = j := by omega
    rw [e1, e2]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem digest_loop_spec (hv : Array Std.U32 8#usize) (d0 : Array Std.U8 32#usize)
    (k : Std.Usize) (hk : k.val ≤ 8) (d : Array Std.U8 32#usize)
    (hd : d.val = (digestOf hv).val.take (4 * k.val) ++ d0.val.drop (4 * k.val)) :
    digest_bytes_from_hash_value_loop { start := k, «end» := 8#usize } hv d ⦃ r =>
      r = digestOf hv ⦄ := by
  unfold digest_bytes_from_hash_value_loop
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Array Std.U8 32#usize => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = 8#usize ∧ p.1.start.val ≤ 8 ∧
      p.2.val = (digestOf hv).val.take (4 * p.1.start.val) ++ d0.val.drop (4 * p.1.start.val))
  · rintro ⟨⟨st, en⟩, dd⟩ ⟨hen, hst, hdd⟩
    simp only at hen hst hdd ⊢
    simp only [hen]
    unfold digest_bytes_from_hash_value_loop.body
    by_cases hlt : st.val < (8#usize).val
    · obtain ⟨st', hst', hnext⟩ := range_next_lt { start := st, «end» := 8#usize } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair]
      have h8 : (8#usize).val = 8 := rfl
      step as ⟨ i, hi ⟩
      step as ⟨ i1, hi1 ⟩
      step with array_index_mut_range as ⟨ s, back, hs, hback ⟩
      step as ⟨ x, hxl, hx ⟩
      step as ⟨ a, ha ⟩
      step as ⟨ s1, hs1 ⟩
      step as ⟨ s2, hs2 ⟩
      · rw [hs, hs1]; simp [Array.to_slice]; omega
      · simp only at hst'
        refine ⟨by omega, ?_⟩
        rw [hback, hs2, hs1, hdd, hst', ha, hi]
        have hA : ((digestOf hv).val.take (4 * st.val)).length = 4 * st.val := by
          simp; omega
        have hlen : (Array.to_slice (Aeneas.Std.core.num.U32.to_be_bytes x)).val.length ≤
            (d0.val.drop (4 * st.val)).length := by
          simp [Array.to_slice]; omega
        have := setSlice_append ((digestOf hv).val.take (4 * st.val)) _ _ hlen
        rw [hA] at this
        rw [this]
        have hx' : x = hv.val[st.val]! := by
          rw [hx]; simp [List.getElem?_eq_getElem hxl]
        have hc : (Array.to_slice (Aeneas.Std.core.num.U32.to_be_bytes x)).val =
            ((digestOf hv).val.drop (4 * st.val)).take 4 := by
          rw [digestOf_chunk _ _ (by omega), hx']; simp [Array.to_slice, Slice.from_val]
        rw [hc, List.append_assoc, ← List.append_assoc (List.take _ _), ← List.take_add]
        simp [Array.to_slice]; ring_nf
        refine ⟨?_, by omega⟩
        congr 2; omega
    · rw [range_next_ge _ hlt]
      simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, Aeneas.Std.WP.spec_ok]
      have : st.val = 8 := by simp at hlt; omega
      apply Aeneas.Std.Array.ext
      rw [hdd, this, List.take_of_length_le (by simp)]
      simp
  · exact ⟨rfl, hk, hd⟩

theorem digest_spec (hv : Array Std.U32 8#usize) :
    digest_bytes_from_hash_value hv ⦃ r => r = digestOf hv ⦄ := by
  unfold digest_bytes_from_hash_value
  exact digest_loop_spec hv (Array.repeat 32#usize 0#u8) _ (by simp) _ (by simp)


/-- The state after compressing whole blocks `first … first+m-1` of `x` into `s`. -/
def chain (x : List Std.U8) (s : Array Std.U32 8#usize) (first m : Nat) : Array Std.U32 8#usize :=
  (List.range' first m).foldl (fun st i => compressFn st (blockAt x i)) s

theorem chain_succ (x : List Std.U8) (s : Array Std.U32 8#usize) (first m : Nat) :
    chain x s first (m + 1) = compressFn (chain x s first m) (blockAt x (first + m)) := by
  simp [chain, List.range'_concat, List.foldl_append]

theorem compress_whole_blocks_loop_spec (input : Slice Std.U8) (n : Std.Usize)
    (hn : n.val = input.val.length / 64) (first : Nat) (s0 : Array Std.U32 8#usize)
    (k : Std.Usize) (hk1 : first ≤ k.val) (hk : k.val ≤ n.val)
    (state : Array Std.U32 8#usize) (hs0 : state = chain input.val s0 first (k.val - first))
    (block : Array Std.U8 64#usize) :
    compress_whole_blocks_loop { start := k, «end» := n } state input block ⦃ r =>
      r = chain input.val s0 first (n.val - first) ⦄ := by
  unfold compress_whole_blocks_loop
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Array Std.U32 8#usize × Array Std.U8 64#usize =>
      p.1.end.val - p.1.start.val)
    (fun p => p.1.end = n ∧ first ≤ p.1.start.val ∧ p.1.start.val ≤ n.val ∧
      p.2.1 = chain input.val s0 first (p.1.start.val - first))
  · rintro ⟨⟨st, en⟩, sc, bl⟩ ⟨hen, hst1, hst, hsc⟩
    simp only at hen hst1 hst hsc ⊢
    simp only [hen]
    unfold compress_whole_blocks_loop.body
    by_cases hlt : st.val < n.val
    · obtain ⟨st', hst', hnext⟩ := range_next_lt { start := st, «end» := n } hlt
      simp only [hnext, bind_tc_ok, bind_ok, uncurry_apply_pair, MESSAGE_BLOCK_BYTES]
      step as ⟨ s, back, hs, hback ⟩
      step as ⟨ i, hi ⟩
      step as ⟨ i1, hi1 ⟩
      step as ⟨ i2, hi2 ⟩
      step as ⟨ s1, hs1 ⟩
      step as ⟨ s2, hs2 ⟩
      · rw [hs, hs1]; simp only [List.length_take, List.length_drop, Array.length]
        have : bl.val.length = 64 := by simp
        omega
      · step as ⟨ st1, hst1' ⟩
        simp only at hst'
        have hlen : s1.val.length = (64#usize).val := by
          rw [hs1]; simp only [List.length_take, List.length_drop]
          have : (64#usize).val = 64 := rfl
          omega
        have hb : back s2 = blockAt input.val st.val := by
          apply Aeneas.Std.Array.ext
          rw [hback, hs2, Array.from_slice_val _ _ hlen, hs1, blockAt, prefixOf]
          have h64 : 64 ≤ (input.val.drop (64 * st.val)).length := by simp; omega
          rw [Array.from_val]
          rw [List.take_append_of_le_length h64]
          have h64v : (64#usize).val = 64 := rfl
          congr 1
          · omega
          · congr 1; omega
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hst1', hsc, hb, show st'.val - first = (st.val - first) + 1 by omega, chain_succ,
          show first + (st.val - first) = st.val by omega]
    · rw [range_next_ge _ hlt]
      simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, Aeneas.Std.WP.spec_ok]
      have : st.val = n.val := by omega
      rw [hsc, this]
  · exact ⟨rfl, hk1, hk, hs0⟩


theorem compress_whole_blocks_spec (state : Array Std.U32 8#usize) (input : Slice Std.U8)
    (first : Std.Usize) (h : first.val ≤ input.val.length / 64) :
    compress_whole_blocks state input first ⦃ r =>
      r = chain input.val state first.val (input.val.length / 64 - first.val) ⦄ := by
  unfold compress_whole_blocks
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok,
    MESSAGE_BLOCK_BYTES]
  step as ⟨ n, hn ⟩
  have : input.len.val = input.val.length := by simp [Slice.len]
  have hn' : n.val = input.val.length / 64 := by rw [hn, this]
  rw [← hn']
  exact compress_whole_blocks_loop_spec input n hn' first.val state first (le_refl _)
    (by omega) state (by simp [chain]) _

theorem chain_cons (x : List Std.U8) (s : Array Std.U32 8#usize) (first m : Nat) :
    chain x s first (m + 1) = chain x (compressFn s (blockAt x first)) (first + 1) m := by
  simp [chain, List.range'_succ]

theorem shared_new_eq (n : Std.Usize) (p : Array Std.U8 64#usize) :
    ark_hashers.sha256.Sha256SharedPrefix.new n p = ok ⟨p, compressFn iv p⟩ := by
  unfold ark_hashers.sha256.Sha256SharedPrefix.new
  rw [compress_block_eq, bind_ok]; rfl

theorem shared_compress_spec {n : Std.Usize} (ssp : ark_hashers.sha256.Sha256SharedPrefix n)
    (input : Array Std.U8 n) (h64 : 64 ≤ n.val) (h55 : n.val % 64 ≤ 55)
    (hpre : input.val.take 64 = ssp.prefix.val) (h8 : n.val * 8 < 2 ^ 64) :
    ark_hashers.sha256.Sha256SharedPrefix.Insts.Ark_hashersBatch_compressionBatchCompressionINPUT_BYTES32.compress
      ssp input ⦃ r => r = digestOf (compressFn (chain input.val ssp.state 1 (n.val / 64 - 1))
        (finalBlock (input.val.drop (n.val / 64 * 64)) n.val)) ⦄ := by
  unfold ark_hashers.sha256.Sha256SharedPrefix.Insts.Ark_hashersBatch_compressionBatchCompressionINPUT_BYTES32.compress
  simp only [MESSAGE_BLOCK_BYTES]
  have h64' : (64#usize).val = 64 := rfl
  have hlen : input.val.length = n.val := by simp
  step as ⟨ _ ⟩
  step as ⟨ i, hi ⟩
  step as ⟨ _ ⟩
  step as ⟨ s, hs ⟩
  step with slice_eq_array_true as ⟨ b, hb ⟩
  step as ⟨ _ ⟩
  step as ⟨ s1, hs1 ⟩
  step with compress_whole_blocks_spec as ⟨ st, hst ⟩
  step as ⟨ s2, hs2 ⟩
  step with after_whole_blocks_spec as ⟨ s3, hs3 ⟩
  step with final_block_spec as ⟨ fb, hfb ⟩
  · rw [hs3, hs2]; simp [Array.to_slice]
    have := Nat.mod_add_div n.val 64
    omega
  step as ⟨ st1, hst1 ⟩
  step with digest_spec as ⟨ d, hd ⟩
  rw [hd, hst1, hfb, hst, hs3, hs2, hs1]
  simp [Array.to_slice, hlen]

/-- `sha256Shared` (the extracted one-shot SHA-256, shared-prefix path) as the
compression chain. -/
theorem sha256Shared_chain {n : Std.Usize} (a : Array Std.U8 n) (h64 : 64 ≤ n.val)
    (h55 : n.val % 64 ≤ 55) (h8 : n.val * 8 < 2 ^ 64) :
    sha256Shared n a = digestOf (compressFn (chain a.val iv 0 (n.val / 64))
      (finalBlock (a.val.drop (n.val / 64 * 64)) n.val)) := by
  have hpre : a.val.take 64 = (prefixOf a.val).val := by
    have : a.val.length = n.val := by simp
    simp [prefixOf, List.take_append_of_le_length (by omega : 64 ≤ a.val.length)]
  have hc := shared_compress_spec ⟨prefixOf a.val, compressFn iv (prefixOf a.val)⟩ a h64 h55 hpre h8
  obtain ⟨d, hd, hd'⟩ := exists_of_spec hc
  rw [sha256Shared, shared_new_eq, bind_tc_ok, hd]
  simp only at hd' ⊢
  rw [hd']
  have : n.val / 64 = (n.val / 64 - 1) + 1 := by omega
  rw [this, chain_cons]
  rfl

/-- **B1, general form.** For an input `x` of length `N` with `64 ≤ N`,
`N % 64 ≤ 55` and `8·N < 2^64` that fits a `usize`, the extracted SHA-256
(`sha256Bytes`) is: fold `compressFn` from `iv` over the `⌊N/64⌋` whole
64-byte blocks, compress the padded final block, output the big-endian bytes.

The hypotheses hold for every input length the tree hashes: the node inputs
are 147 bytes (`sha256Bytes_147`); the length condition `N % 64 ≤ 55` is the
`const` assertion in `Sha256SharedPrefix::compress`. -/
theorem sha256Bytes_chain (x : List Std.U8) (h64 : 64 ≤ x.length) (h55 : x.length % 64 ≤ 55)
    (h8 : x.length * 8 < 2 ^ 64) (hN : x.length < 2 ^ UScalarTy.Usize.numBits) :
    sha256Bytes x = digestOf (compressFn
      ((List.range (x.length / 64)).foldl (fun s i => compressFn s (blockAt x i)) iv)
      (finalBlock (x.drop (x.length / 64 * 64)) x.length)) := by
  have hv : (UScalar.ofNatCore (ty := .Usize) x.length hN).val = x.length :=
    UScalar.ofNatCore_val_eq hN
  simp only [sha256Bytes, hN, _root_.dite_true]
  rw [sha256Shared_chain _ (by rw [hv]; exact h64) (by rw [hv]; exact h55) (by rw [hv]; exact h8)]
  simp only [hv, chain, List.range_eq_range', Array.from_val]

/-- Every input length below `2^32` fits a `usize` (`usize` has 32 or 64 bits). -/
theorem lt_usize (N : Nat) (h : N < 2 ^ 32) : N < 2 ^ UScalarTy.Usize.numBits := by
  have : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [this]
  rcases System.Platform.numBits_eq with h' | h' <;> rw [h'] <;> omega

/-- **B1, the tree's node input.** A 147-byte input is hashed by exactly three
compression calls: whole blocks 0 and 1, then the padded final block made of
bytes `128 … 146`. -/
theorem sha256Bytes_147 (x : List Std.U8) (hx : x.length = 147) :
    sha256Bytes x = digestOf (compressFn (compressFn (compressFn iv (blockAt x 0)) (blockAt x 1))
      (finalBlock (x.drop 128) 147)) := by
  rw [sha256Bytes_chain x (by omega) (by omega) (by omega) (lt_usize _ (by omega)), hx]
  rfl

end ark_mc.sha_chain
