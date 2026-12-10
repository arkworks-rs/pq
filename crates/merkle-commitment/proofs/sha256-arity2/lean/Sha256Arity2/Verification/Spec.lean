import Sha256Arity2.Extraction
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # Specification of the perfect binary SHA-256 tree, at the byte level

The configuration `Sha256Config::arity2` restricted to `2^depth` symbols: the
same tree as `ArkMc.commit` in z-lean's `VectorCommitment/Instances/ArkMc`
for one SHA-256 level of arity 2 at every depth, cap width 1, never-promote
placement. (z-lean uses Lean 4.35, this project Lean 4.31, so the
specification is restated here rather than imported.)

The hash function is a parameter `H` from bytes to a 32-byte digest. -/
namespace ark_mc.spec

abbrev Digest := Array Std.U8 32#usize

/-- `width` bytes of `v`, least significant first. -/
def le : Nat → Nat → List Std.U8
  | 0, _ => []
  | w + 1, v => UScalar.ofNat (v % 256) (by scalar_tac) :: le w (v / 256)

/-- The 147 bytes hashed for vertex `index` of level `level` (cap = 0):
`pid ‖ sid ‖ n(8) ‖ level(2) ‖ index(8) ‖ 2 ‖ left ‖ right`. `ids` holds
`pid ‖ sid` (the first 64 bytes of `separator_prefix`). -/
def nodeInput (ids : List Std.U8) (n level index : Nat) (l r : Digest) : List Std.U8 :=
  ids ++ le 8 n ++ le 2 level ++ le 8 index ++ le 1 2 ++ l.val ++ r.val

/-- One level: pairs of arrivals hashed left to right. -/
def level (H : List Std.U8 → Digest) (ids : List Std.U8) (n lvl : Nat) (xs : List Digest) :
    List Digest :=
  (List.range (xs.length / 2)).map fun i =>
    H (nodeInput ids n lvl i (xs.getD (2 * i) default) (xs.getD (2 * i + 1) default))

theorem level_length (H ids n lvl xs) : (level H ids n lvl xs).length = xs.length / 2 := by
  simp [level]

/-- From level `lvl` up to the cap: `(layers, cap)`, layers bottom first,
appended to `acc`. -/
def up (H : List Std.U8 → Digest) (ids : List Std.U8) (n : Nat) :
    Nat → List Digest → List (List Digest) → List (List Digest) × List Digest
  | 0, xs, acc => (acc, xs)
  | l + 1, xs, acc => let ys := level H ids n l xs; up H ids n l ys (acc ++ [ys])

/-- The commitment (one digest) and the trapdoor layers, bottom first. -/
def commit (H : List Std.U8 → Digest) (ids : List Std.U8) (depth : Nat) (msg : List Digest) :
    List (List Digest) × List Digest :=
  up H ids msg.length depth msg []

end ark_mc.spec

namespace ark_mc
open spec

/-! ## The shape check -/

theorem is_perfect_loop_spec (w j : Std.Usize) :
    extraction.sha256_arity2.is_perfect_loop w j ⦃ b => b = true ↔ w.val = 2 ^ j.val ⦄ := by
  unfold extraction.sha256_arity2.is_perfect_loop
  apply loop.spec_decr_nat (fun p : Std.Usize × Std.Usize => p.2.val)
    (fun p => (p.1.val = 2 ^ p.2.val ↔ w.val = 2 ^ j.val))
  · rintro ⟨w', j'⟩ hinv
    unfold extraction.sha256_arity2.is_perfect_loop.body
    simp only [extraction.sha256_arity2.ARITY]
    split
    · step as ⟨ r, hr ⟩
      split
      · rename_i hj hne
        simp only [WP.spec_ok]
        have hr0 : r.val ≠ 0 := by simp at hne; scalar_tac
        have hj0 : 0 < j'.val := by scalar_tac
        simp only at hinv
        rw [← hinv]
        simp only [Bool.false_eq_true, false_iff]
        intro hw
        apply hr0
        rw [hr, hw]
        obtain ⟨k, hk⟩ : ∃ k, j'.val = k + 1 := ⟨j'.val - 1, by omega⟩
        rw [hk, Nat.pow_succ]; simp
      · rename_i hj hne
        step as ⟨ w2, hw2 ⟩
        step as ⟨ j2, hj2 ⟩
        simp only at hinv
        have hr0 : r.val = 0 := by simp at hne; scalar_tac
        refine ⟨?_, by omega⟩
        rw [← hinv, hw2, hj2]
        obtain ⟨k, hk⟩ : ∃ k, j'.val = k + 1 := ⟨j'.val - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, Nat.pow_succ]
        omega
    · rename_i hj
      simp only [WP.spec_ok]
      simp only at hinv
      have : j'.val = 0 := by scalar_tac
      rw [← hinv, this, Nat.pow_zero, decide_eq_true_iff]
      constructor <;> intro h
      · subst h; simp
      · scalar_tac
  · simp

/-- `is_perfect depth n` holds iff `1 ≤ depth < 2^16 - 1` and `n = 2^depth`. -/
theorem is_perfect_spec (depth n : Std.Usize) :
    extraction.sha256_arity2.is_perfect depth n ⦃ b =>
      b = true ↔ (1 ≤ depth.val ∧ depth.val < 65535 ∧ n.val = 2 ^ depth.val) ⦄ := by
  unfold extraction.sha256_arity2.is_perfect
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
  · step as ⟨ m, hm ⟩
    have hm' : m.val = 65535 := by
      subst hm
      simp [UScalar.cast_val_eq, U16.rMax, core.num.U16.MAX]
      apply Nat.mod_eq_of_lt
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
    clear hm
    split
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      scalar_tac
    · apply WP.spec_mono (is_perfect_loop_spec n depth)
      intro b hb
      rw [hb]
      constructor
      · intro h; exact ⟨by scalar_tac, by scalar_tac, h⟩
      · exact fun h => h.2.2

/-! ## Commit -/

/-- Extracted `commit` rejects every message that is not `2^depth` symbols
with `1 ≤ depth < 2^16 - 1`. -/
theorem commit_rejects (p : Array Std.U8 83#usize) (depth : Std.Usize) (msg : Slice Digest)
    (h : ¬ (1 ≤ depth.val ∧ depth.val < 65535 ∧ msg.val.length = 2 ^ depth.val)) :
    extraction.sha256_arity2.commit p depth msg ⦃ r =>
      r = .Err tree.tree.TreeError.InvalidPlacement ⦄ := by
  unfold extraction.sha256_arity2.commit
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok]
  step with is_perfect_spec as ⟨ b, hb ⟩
  split
  · rename_i hb'
    exact absurd (by simpa using hb.mp hb') h
  · simp

/-- One level of extracted hashing computes `spec.level H`: digest `i` is `H`
of the 147 bytes `nodeInput` of vertex `i`. -/
def HashLevelSpec (H : List Std.U8 → Digest) : Prop :=
  ∀ (p : Array Std.U8 83#usize) (n lvl : Std.Usize) (xs : Slice Digest),
    xs.val.length % 2 = 0 → lvl.val < 65535 →
    extraction.sha256_arity2.hash_level p n lvl xs ⦃ ys =>
      ys.val = spec.level H (p.val.take 64) n.val lvl.val xs.val ⦄

/-- The extracted level hasher hashes exactly the specified bytes.

Missing (`sorry`): the byte layout of `Separator::for_layer` and `for_node`
(bytes 64–82), the `staged` and `write_children` loops, and that
`Sha256SharedPrefix::compress` (the first block precomputed) is a function of
the whole 147-byte input. The intended `H` is FIPS 180-4 SHA-256, taken as
`fips-180-4-lean`'s function: that `H` equals it (padding and chaining of the
extracted `compress_block` loop) is also unproved, and `fips-180-4-lean` is not
a dependency of this project, so this statement only asks for some `H`. -/
theorem hash_level_hashes_node_bytes : ∃ H, HashLevelSpec H := by
  sorry

/-- Extracted `commit` equals the specification for every `H` that the level
hasher implements.

Missing (`sorry`): step lemmas for the CoreModels vector operations the loop
uses (`Vec::len`, `Vec::push`, `Vec::clone`, whose model is itself a loop over
a slice iterator, `Slice::to_vec` and `Deref`); with them the proof is a
`loop.spec_decr_nat` induction on the level with invariant
`spec.up … level arrivals layers = spec.commit …`. -/
theorem commit_spec (H : List Std.U8 → Digest) (hH : HashLevelSpec H)
    (p : Array Std.U8 83#usize) (depth : Std.Usize) (msg : Slice Digest)
    (hd : 1 ≤ depth.val ∧ depth.val < 65535) (hn : msg.val.length = 2 ^ depth.val) :
    extraction.sha256_arity2.commit p depth msg ⦃ r =>
      ∃ out, r = .Ok out ∧
        out.commitment.val = (spec.commit H (p.val.take 64) depth.val msg.val).2 ∧
        out.trapdoor.layers.val.map (·.val) = (spec.commit H (p.val.take 64) depth.val msg.val).1 ⦄ := by
  sorry

/-! ## Open and verify -/

/-- Completeness of the extracted code: for a valid shape and a nonempty,
strictly increasing, in-range query set, commit and open succeed and verify
accepts the opening against the commitment.

Missing (`sorry`): specifications of `open` (`check_trapdoor`, `coset`,
`select_siblings`) and `verify` (`reconstruct_parents`, `verify_level`,
`verify_cap`, `is_valid_query`) against z-lean's `ArkMc.openProof` and
`ArkMc.verify`, from which this follows as `ArkMc.complete` does. -/
theorem commit_open_verify_complete (p : Array Std.U8 83#usize) (depth : Std.Usize)
    (msg : Slice Digest) (q : Slice Std.Usize)
    (hd : 1 ≤ depth.val ∧ depth.val < 65535) (hn : msg.val.length = 2 ^ depth.val)
    (hq : q.val ≠ []) (hs : q.val.Pairwise (fun a b => a.val < b.val))
    (hr : ∀ i ∈ q.val, i.val < msg.val.length) :
    extraction.sha256_arity2.commit p depth msg ⦃ r => ∃ out, r = .Ok out ∧
      extraction.sha256_arity2.open depth msg out.trapdoor q ⦃ r' => ∃ o, r' = .Ok o ∧
        ∀ (cap : Slice Digest) (len : Std.Usize), cap.val = out.commitment.val →
          len.val = msg.val.length →
          extraction.sha256_arity2.verify p depth cap len q o ⦃ b => b = true ⦄ ⦄ ⦄ := by
  sorry

end ark_mc
