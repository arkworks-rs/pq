import Sha256Direct.Extraction
import Sha256Direct.Verification.Commit
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

namespace ark_mc.ov_insert

/-! # `insert_sorted` (core/placement.rs)

Pure model `insertSorted` on lists of naturals, its two properties (strictly
increasing output, set = input ∪ {v}), and the theorem that the extracted
`core_1.placement.insert_sorted` returns `ok` of a vector whose values are
exactly `insertSorted (sorted.val.map (·.val)) value.val`. -/

/-- Insert `v` into a list, keeping it sorted and without duplicates. -/
def insertSorted : List Nat → Nat → List Nat
  | [], v => [v]
  | x :: xs, v => if x < v then x :: insertSorted xs v else if x = v then x :: xs else v :: x :: xs

theorem mem_insertSorted (l : List Nat) (v x : Nat) :
    x ∈ insertSorted l v ↔ x ∈ l ∨ x = v := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    split
    · simp [ih]; tauto
    · split
      · subst_vars; simp; tauto
      · simp; tauto

theorem sorted_insertSorted (l : List Nat) (v : Nat) (h : l.Pairwise (· < ·)) :
    (insertSorted l v).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    unfold insertSorted
    split
    · rename_i hy
      rw [List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro z hz
      rw [mem_insertSorted] at hz
      rcases hz with hz | hz
      · exact h.1 z hz
      · omega
    · split
      · exact List.pairwise_cons.2 h
      · rename_i h1 h2
        refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 h⟩
        intro z hz
        simp at hz
        rcases hz with hz | hz
        · omega
        · have := h.1 z hz; omega

/-- The shape the Rust code computes: copy the prefix below `v`, push `v`
unless the next element equals it, copy the rest. Needs no sortedness. -/
theorem insertSorted_split (l : List Nat) (v i : Nat) (hi : i ≤ l.length)
    (hbelow : ∀ x ∈ l.take i, x < v) (hstop : ∀ x, l[i]? = some x → ¬ x < v) :
    insertSorted l v = l.take i ++ (if l[i]? ≠ some v then [v] else []) ++ l.drop i := by
  induction l generalizing i with
  | nil =>
    have : i = 0 := by simp at hi; omega
    subst this; simp [insertSorted]
  | cons y ys ih =>
    cases i with
    | zero =>
      have hy : ¬ y < v := hstop y (by simp)
      simp only [insertSorted, hy, if_false, List.take_zero, List.drop_zero, List.nil_append]
      by_cases hyv : y = v
      · simp [hyv]
      · simp [hyv]
    | succ k =>
      have hy : y < v := hbelow y (by simp)
      have := ih k (by simp at hi; omega) (fun x hx => hbelow x (by simp [hx]))
        (fun x hx => hstop x (by simpa using hx))
      simp only [insertSorted, hy, if_true, this]
      simp

/-! ## The extracted code -/

/-- First loop: copies the elements below `value`. On exit `i` is the first
index whose element is not below `value` (or the length). -/
theorem loop0_spec (sorted : Slice Std.Usize) (value : Std.Usize) :
    core_1.placement.insert_sorted_loop0 sorted value (Slice.new Std.Usize)
      0#usize true ⦃ r =>
      r.2.val ≤ sorted.val.length ∧ r.1.val = sorted.val.take r.2.val ∧
      (∀ x ∈ sorted.val.take r.2.val, x.val < value.val) ∧
      (∀ x, sorted.val[r.2.val]? = some x → ¬ x.val < value.val) ⦄ := by
  unfold core_1.placement.insert_sorted_loop0
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec Std.Usize × Std.Usize × Bool =>
      sorted.val.length - p.2.1.val + (if p.2.2 then 1 else 0))
    (fun p => p.2.1.val ≤ sorted.val.length ∧ p.1.val = sorted.val.take p.2.1.val ∧
      (∀ x ∈ sorted.val.take p.2.1.val, x.val < value.val) ∧
      (p.2.2 = false → p.2.1.val < sorted.val.length ∧
        ∀ x, sorted.val[p.2.1.val]? = some x → ¬ x.val < value.val))
  · rintro ⟨out, i, below⟩ ⟨hi, hout, hbelow, hstop⟩
    simp only at hi hout hbelow hstop ⊢
    unfold core_1.placement.insert_sorted_loop0.body
    cases below with
    | false =>
      obtain ⟨_, h'⟩ := hstop rfl
      simp only [Bool.false_eq_true, if_false, WP.spec_ok]
      exact ⟨hi, hout, hbelow, h'⟩
    | true =>
      simp only [if_true, core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
      split
      · rename_i hlt
        have hlt' : i.val < sorted.val.length := by scalar_tac
        step as ⟨ x, _, hx ⟩
        split
        · rename_i hxv
          have hlen : out.val.length < Std.Usize.max := by
            have := sorted.property; simp [hout]; omega
          step with commit_proof.vec_push_spec as ⟨ out1, hout1 ⟩
          step as ⟨ i1, hi1 ⟩
          refine ⟨by omega, ?_, ?_, by simp, by simp; omega⟩
          · rw [hout1, hout, hi1, hx, List.take_succ_eq_append_getElem hlt']
          · have : x.val < value.val := by scalar_tac
            rw [hi1, List.take_succ_eq_append_getElem hlt']
            intro y hy
            rw [List.mem_append] at hy
            rcases hy with hy | hy
            · exact hbelow y hy
            · simp at hy; subst hy; rw [← hx]; exact this
        · rename_i hxv
          simp only [WP.spec_ok]
          refine ⟨hi, hout, hbelow, fun _ => ⟨hlt', ?_⟩, by simp⟩
          have : ¬ x.val < value.val := by scalar_tac
          intro y hy
          rw [List.getElem?_eq_getElem hlt'] at hy
          simp at hy; subst hy; rw [← hx]; exact this
      · rename_i hge
        have : sorted.val.length ≤ i.val := by scalar_tac
        simp only [WP.spec_ok]
        refine ⟨hi, hout, hbelow, fun x hx => ?_⟩
        rw [List.getElem?_eq_none this] at hx; cases hx
  · simp [Slice.new_val]

/-- Second loop: appends `sorted[i..]` to `out`. -/
theorem loop1_spec (sorted : Slice Std.Usize) (out : alloc.vec.Vec Std.Usize) (i : Std.Usize)
    (hi : i.val ≤ sorted.val.length)
    (hlen : out.val.length + (sorted.val.length - i.val) ≤ Std.Usize.max) :
    core_1.placement.insert_sorted_loop1 sorted out i ⦃ r =>
      r.val = out.val ++ sorted.val.drop i.val ⦄ := by
  unfold core_1.placement.insert_sorted_loop1
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec Std.Usize × Std.Usize => sorted.val.length - p.2.val)
    (fun p => p.2.val ≤ sorted.val.length ∧
      p.1.val.length + (sorted.val.length - p.2.val) ≤ Std.Usize.max ∧
      p.1.val ++ sorted.val.drop p.2.val = out.val ++ sorted.val.drop i.val)
  · rintro ⟨o, j⟩ ⟨hj, hl, heq⟩
    simp only at hj hl heq ⊢
    unfold core_1.placement.insert_sorted_loop1.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    split
    · rename_i hlt
      have hlt' : j.val < sorted.val.length := by scalar_tac
      step as ⟨ x, _, hx ⟩
      step with commit_proof.vec_push_spec as ⟨ o1, ho1 ⟩
      step as ⟨ j1, hj1 ⟩
      refine ⟨by omega, by simp [ho1]; omega, ?_, by omega⟩
      rw [ho1, hj1, ← heq, hx, List.drop_eq_getElem_cons hlt']
      simp
    · rename_i hge
      have : sorted.val.length ≤ j.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [← heq, List.drop_of_length_le this, List.append_nil]
  · exact ⟨hi, hlen, rfl⟩

/-- Main theorem. `sorted` need not be sorted for the equation; the hypothesis
`sorted.val.length + 1 ≤ Std.Usize.max` keeps `sorted.len() + 1` (the
capacity) and the pushes from overflowing. Every slice in memory satisfies it:
a `&[usize]` occupies `8 * len ≤ isize::MAX` bytes, so `len < usize::MAX / 8`. -/
theorem insert_sorted_eq (sorted : Slice Std.Usize) (value : Std.Usize)
    (hlen : sorted.val.length + 1 ≤ Std.Usize.max) :
    ∃ out, core_1.placement.insert_sorted sorted value = ok out ∧
      out.val.map (·.val) = insertSorted (sorted.val.map (·.val)) value.val := by
  apply level_spec.exists_of_spec
  unfold core_1.placement.insert_sorted
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  step as ⟨ n1, hn1 ⟩
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, rust_primitives.sequence.seq_empty,
    bind_tc_ok]
  erw [bind_ok (Slice.new Std.Usize : alloc.vec.Vec Std.Usize)]
  erw [bind_ok (Slice.new Std.Usize : alloc.vec.Vec Std.Usize)]
  step with loop0_spec as ⟨ out, i, hi, hout, hbelow, hstop ⟩
  have hmid : (if i = Slice.len sorted then alloc.vec.Vec.push out value
      else do
        let i4 ← Slice.index_usize sorted i
        if (i4 != value) = true then alloc.vec.Vec.push out value else ok out) ⦃ o =>
      o.val = out.val ++ (if sorted.val[i.val]? ≠ some value then [value] else []) ⦄ := by
    have hl : out.val.length < Std.Usize.max := by simp [hout]; omega
    split
    · rename_i hei
      have : sorted.val.length ≤ i.val := by
        have := congrArg UScalar.val hei; simp [Slice.len] at this; omega
      rw [List.getElem?_eq_none this]
      step with commit_proof.vec_push_spec as ⟨ o, ho ⟩
      simp [ho]
    · rename_i hne
      have hlt : i.val < sorted.val.length := by
        have : i.val ≠ sorted.val.length := by
          intro h; apply hne; apply UScalar.eq_of_val_eq; simp [Slice.len, h]
        omega
      step as ⟨ x, _, hx ⟩
      rw [List.getElem?_eq_getElem hlt, ← hx]
      split
      · rename_i hxv
        have : x ≠ value := by simpa using hxv
        step with commit_proof.vec_push_spec as ⟨ o, ho ⟩
        simp [ho, this]
      · rename_i hxv
        have : x = value := UScalar.eq_of_val_eq (by simpa using hxv)
        simp [WP.spec_ok, this]
  step with hmid as ⟨ out2, hout2 ⟩
  step with loop1_spec as ⟨ r, hr ⟩
  · simp only [hout2, List.length_append, hout, List.length_take]
    split <;> simp <;> omega
  rw [hr, hout2, hout]
  rw [insertSorted_split (sorted.val.map (·.val)) value.val i.val (by simp; omega)
    (by intro x hx; rw [← List.map_take] at hx; simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx; exact hbelow y hy)
    (by intro x hx; simp only [List.getElem?_map, Option.map_eq_some_iff] at hx
        obtain ⟨y, hy, rfl⟩ := hx; exact hstop y hy)]
  have hiff : ((sorted.val.map (·.val))[i.val]? ≠ some value.val) ↔ sorted.val[i.val]? ≠ some value := by
    simp only [List.getElem?_map, ne_eq]
    constructor
    · intro h h'; apply h; simp [h']
    · intro h h'; apply h
      simp only [Option.map_eq_some_iff] at h'
      obtain ⟨y, hy, hyv⟩ := h'
      rw [hy, UScalar.eq_of_val_eq hyv]
  by_cases hc : sorted.val[i.val]? ≠ some value
  · rw [if_pos hc, if_pos (hiff.2 hc)]
    simp only [List.map_append, List.map_take, List.map_drop, List.map_cons, List.map_nil]
  · rw [if_neg hc, if_neg (mt hiff.1 hc)]
    simp only [List.map_append, List.map_take, List.map_drop, List.map_nil]

theorem mem_iff_val_mem (l : List Std.Usize) (x : Std.Usize) :
    x ∈ l ↔ x.val ∈ l.map (·.val) := by
  constructor
  · intro h; exact List.mem_map_of_mem h
  · intro h
    simp only [List.mem_map] at h
    obtain ⟨y, hy, hyx⟩ := h
    rwa [← UScalar.eq_of_val_eq hyx]

/-- Main theorem: for strictly increasing `sorted`, `insert_sorted` succeeds and
returns `insertSorted` of the values, a strictly increasing vector whose set of
elements is `sorted ∪ {value}`. The length hypothesis holds for every slice in
memory (see `insert_sorted_eq`). -/
theorem insert_sorted_spec (sorted : Slice Std.Usize) (value : Std.Usize)
    (hsorted : sorted.val.Pairwise (·.val < ·.val))
    (hlen : sorted.val.length + 1 ≤ Std.Usize.max) :
    ∃ out, core_1.placement.insert_sorted sorted value = ok out ∧
      out.val.map (·.val) = insertSorted (sorted.val.map (·.val)) value.val ∧
      out.val.Pairwise (·.val < ·.val) ∧
      ∀ x, x ∈ out.val ↔ x ∈ sorted.val ∨ x = value := by
  obtain ⟨out, hok, heq⟩ := insert_sorted_eq sorted value hlen
  refine ⟨out, hok, heq, ?_, ?_⟩
  · have h := sorted_insertSorted (sorted.val.map (·.val)) value.val
      (List.pairwise_map.2 hsorted)
    rw [← heq] at h
    exact List.pairwise_map.1 h
  · intro x
    rw [mem_iff_val_mem, heq, mem_insertSorted, ← mem_iff_val_mem]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (UScalar.eq_of_val_eq h)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by rw [h])

/-- The hypotheses can be met: `[1, 3]` is strictly increasing and short. -/
example : ∃ out, core_1.placement.insert_sorted
    (Slice.from [1#usize, 3#usize] (by simp; scalar_tac) : Slice Std.Usize) 2#usize = ok out ∧
    out.val.map (·.val) = [1, 2, 3] := by
  obtain ⟨out, hok, heq, -, -⟩ := insert_sorted_spec
    (Slice.from [1#usize, 3#usize] (by simp; scalar_tac) : Slice Std.Usize) 2#usize (by simp) (by simp; scalar_tac)
  exact ⟨out, hok, by rw [heq]; rfl⟩

/-- The pure function drops a duplicate. -/
example : insertSorted [1, 2, 3] 2 = [1, 2, 3] := rfl

end ark_mc.ov_insert
