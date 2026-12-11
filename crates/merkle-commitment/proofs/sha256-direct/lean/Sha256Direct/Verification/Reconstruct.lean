import Sha256Direct.Extraction
import Sha256Direct.Verification.OpenVerifySpec
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.unusedSimpArgs false

/-! # `reconstruct_parents` at arity 2, no carry, equals the pure specification

Rust: `reconstruct_parents` and `is_valid_query` in `src/tree/verify.rs`.
Extracted: `tree.verify.reconstruct_parents`, its loops `_loop0` (the walk over
the query), `_loop0_loop2` (`end`), `_loop0_loop3` (the nodes of one group), and
`tree.verify.is_valid_query`. The carry-branch loops `_loop0_loop0`,
`_loop0_loop1` are not reached (`carry = false`).

1. `is_valid_query_spec`: `is_valid_query` is `ov_spec.validQuery`.
2. `end_loop_spec`, `group_end`: the `end` of the group starting at `t` is
   `t + gsz (is.drop t)` (two when `is[t], is[t+1]` are `2p, 2p+1`).
3. `nodes_spec`: the node loop of one group pushes that group's window
   (`gwinN`) and consumes `2 - gsz` proof digests, or ends with `valid = false`
   exactly when the proof runs out.
4. `walk_spec`: the outer loop builds `windowsOf`, consumes `sibs` proof
   digests and pushes `parents`; `valid` ends true iff the proof is not too short.
5. `reconstruct_parents_spec`: the whole function, for every input. -/

namespace ark_mc.ov_recon
open ark_mc.ov_spec
open commit_spec (Digest)

/-! ## Pure facts about the specification -/

/-- `VQ l w`: the characterisation of `validQuery`. -/
def VQ (l : List Nat) (w : Nat) : Prop :=
  l ≠ [] ∧ (∀ k (h : k + 1 < l.length), l[k] < l[k + 1]) ∧ ∀ k (h : k < l.length), l[k] < w

theorem validQuery_iff (l : List Nat) (w : Nat) : validQuery l w = true ↔ VQ l w := by
  induction l with
  | nil => simp [validQuery, VQ]
  | cons i rest ih =>
    cases rest with
    | nil =>
      simp only [validQuery, decide_eq_true_eq, VQ]
      constructor
      · intro h; refine ⟨by simp, fun k hk => by simp at hk, fun k hk => ?_⟩
        simp at hk; subst hk; simpa using h
      · rintro ⟨_, _, h⟩; simpa using h 0 (by simp)
    | cons j rest =>
      simp only [validQuery, Bool.and_eq_true, decide_eq_true_eq, ih, VQ]
      constructor
      · rintro ⟨hij, -, hc, hw⟩
        refine ⟨by simp, fun k hk => ?_, fun k hk => ?_⟩
        · cases k with
          | zero => simpa using hij
          | succ k =>
            have := hc k (by simp at hk ⊢; omega)
            simp only [List.getElem_cons_succ] at this ⊢; exact this
        · cases k with
          | zero => have := hw 0 (by simp); simp at this ⊢; omega
          | succ k => simpa using hw k (by simp at hk ⊢; omega)
      · rintro ⟨-, hc, hw⟩
        refine ⟨by simpa using hc 0 (by simp), by simp, fun k hk => ?_, fun k hk => ?_⟩
        · have := hc (k + 1) (by simp at hk ⊢; omega)
          simp only [List.getElem_cons_succ] at this; exact this
        · have := hw (k + 1) (by simp at hk ⊢; omega)
          simp only [List.getElem_cons_succ] at this; exact this

theorem VQ.lt {l : List Nat} {w : Nat} (h : VQ l w) :
    ∀ a b (hb : b < l.length) (hab : a < b), l[a]'(by omega) < l[b] := by
  intro a b hb hab
  induction b with
  | zero => omega
  | succ b ih =>
    have h1 := h.2.1 b hb
    rcases Nat.lt_or_ge a b with h2 | h2
    · exact Nat.lt_trans (ih (by omega) h2) h1
    · have : a = b := by omega
      subst this; exact h1

/-- Size of the group at the head of a query: two when its first two entries
are the children `2p`, `2p+1` of one parent. -/
def gsz : List Nat → Nat
  | i :: j :: _ => if paired i j then 2 else 1
  | _ => 1

theorem gsz_pos (l : List Nat) : 1 ≤ gsz l ∧ gsz l ≤ 2 := by
  unfold gsz; split
  · split <;> omega
  · omega

theorem sibs_cons (l : List Nat) (h : l ≠ []) :
    sibs l = (if gsz l = 2 then [] else [sib (l.head h)]) ++ sibs (l.drop (gsz l)) := by
  match l, h with
  | [i], _ => simp [sibs, gsz]
  | i :: j :: rest, _ =>
    by_cases hp : paired i j
    · simp [sibs, gsz, hp]
    · simp [sibs, gsz, hp]

theorem parents_cons (l : List Nat) (h : l ≠ []) :
    parents l = l.head h / 2 :: parents (l.drop (gsz l)) := by
  match l, h with
  | [i], _ => simp [parents, gsz]
  | i :: j :: rest, _ =>
    by_cases hp : paired i j
    · simp [parents, gsz, hp]
    · simp [parents, gsz, hp]

/-- The window of the group at the head of `l`. -/
def gwin (l : List Nat) (h : l ≠ []) (xs ps : List Digest) : List Digest :=
  if gsz l = 2 then [xs.headD default, xs.tail.headD default]
  else single (l.head h) (xs.headD default) (ps.headD default)

theorem windowsOf_cons (l : List Nat) (h : l ≠ []) (xs ps : List Digest) :
    windowsOf l xs ps =
      gwin l h xs ps ++ windowsOf (l.drop (gsz l)) (xs.drop (gsz l)) (ps.drop (2 - gsz l)) := by
  match l, h with
  | [i], _ => simp [windowsOf, gwin, gsz]
  | i :: j :: rest, _ =>
    by_cases hp : paired i j
    · simp [windowsOf, gwin, gsz, hp, List.drop_eq_nil_of_le, List.tail_drop]
      rw [← List.drop_one, ← List.drop_one, List.drop_drop]
    · simp [windowsOf, gwin, gsz, hp, List.drop_one]

theorem windowsOf_length (l : List Nat) (xs ps : List Digest) :
    (windowsOf l xs ps).length = 2 * (parents l).length := by
  induction l, xs, ps using windowsOf.induct with
  | case1 => simp [windowsOf, parents]
  | case2 i xs ps => simp [windowsOf, parents, single]; split <;> simp
  | case3 i j rest xs ps hp ih => simp [windowsOf, parents, hp, ih]; omega
  | case4 i j rest xs ps hp ih =>
    simp [windowsOf, parents, hp, ih, single]; split <;> simp <;> omega


/-! ## `is_valid_query` -/

theorem is_valid_query_spec (indices : Slice Std.Usize) (width : Std.Usize) :
    tree.verify.is_valid_query indices width ⦃ r =>
      r = validQuery (indices.val.map (·.val)) width.val ⦄ := by
  unfold tree.verify.is_valid_query
  simp only [core.slice.Slice.is_empty, core.slice.Slice.len,
    rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  set is := indices.val.map (·.val) with his
  have hlen : is.length = indices.val.length := by simp [is]
  have hget : ∀ k (h : k < indices.val.length), indices.val[k].val = is.getD k 0 := by
    intro k h; simp [is, List.getD_eq_getElem?_getD, h]
  have hgetE : ∀ k (h : k < is.length), is[k] = is.getD k 0 := by
    intro k h; simp [List.getD_eq_getElem?_getD, h]
  split
  · rename_i h0
    simp only [decide_eq_true_eq] at h0
    have : indices.val = [] := by
      have := congrArg UScalar.val h0; simpa [Slice.len] using this
    simp [WP.spec_ok, is, this, validQuery]
  · rename_i h0
    simp only [decide_eq_true_eq] at h0
    have hn : 0 < indices.val.length := by
      rcases Nat.eq_zero_or_pos indices.val.length with h | h
      · exfalso; apply h0; apply UScalar.eq_of_val_eq; simp [Slice.len, h]
      · exact h
    step as ⟨ i0, hb0, hi0 ⟩
    unfold tree.verify.is_valid_query_loop
    apply loop.spec_decr_nat (fun p : Bool × Std.Usize => indices.val.length - p.2.val)
      (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ indices.val.length ∧
        (p.1 = true ↔ (∀ k, k + 1 < p.2.val → is.getD k 0 < is.getD (k + 1) 0) ∧
          ∀ k, k < p.2.val → is.getD k 0 < width.val))
    · rintro ⟨valid, i⟩ ⟨h1, h2, hv⟩
      simp only at h1 h2 hv
      unfold tree.verify.is_valid_query_loop.body
      simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
      split
      · rename_i hlt
        have hlt' : i.val < indices.val.length := by simpa [Slice.len] using hlt
        split
        · rename_i hvt
          step as ⟨ i2, hi2 ⟩
          step as ⟨ i3, hb3, hi3 ⟩
          step as ⟨ i4, hb4, hi4 ⟩
          obtain ⟨hv1, hv2⟩ := hv.1 hvt
          have e3 : i3.val = is.getD (i.val - 1) 0 := by
            rw [hi3, hget _ hb3, hi2]
          have e4 : i4.val = is.getD i.val 0 := by
            rw [hi4, hget _ hb4]
          split
          · rename_i hc
            step as ⟨ i5, hi5 ⟩
            try simp only [WP.spec_ok]
            refine ⟨by omega, by omega, ?_, by omega⟩
            have hc' : is.getD (i.val - 1) 0 < is.getD i.val 0 := by
              rw [← e3, ← e4]; scalar_tac
            simp only [decide_eq_true_eq]
            constructor
            · intro hw
              refine ⟨fun k hk => ?_, fun k hk => ?_⟩
              · rcases Nat.lt_or_ge (k + 1) i.val with h | h
                · exact hv1 k h
                · have : k = i.val - 1 := by omega
                  subst this
                  have e : i.val - 1 + 1 = i.val := by omega
                  rw [e]; exact hc'
              · rcases Nat.lt_or_ge k i.val with h | h
                · exact hv2 k h
                · have : k = i.val := by omega
                  subst this; rw [← e4]; scalar_tac
            · rintro ⟨-, hw⟩
              have := hw i.val (by omega); rw [← e4] at this; scalar_tac
          · rename_i hc
            step as ⟨ i5, hi5 ⟩
            try simp only [WP.spec_ok]
            refine ⟨by omega, by omega, ?_, by omega⟩
            simp only [Bool.false_eq_true, false_iff, not_and]
            intro hc1 _
            have := hc1 (i.val - 1) (by omega)
            have e : i.val - 1 + 1 = i.val := by omega
            rw [e, ← e3, ← e4] at this
            apply hc; scalar_tac
        · rename_i hvf
          simp only [WP.spec_ok]
          symm; rw [Bool.eq_false_iff]; intro hq
          rw [validQuery_iff] at hq
          have : valid = true := by
            rw [hv]
            exact ⟨fun k hk => by rw [← hgetE _ (by omega), ← hgetE _ (by omega)]; exact hq.2.1 k (by omega),
              fun k hk => by rw [← hgetE _ (by omega)]; exact hq.2.2 k (by omega)⟩
          simp_all
      · rename_i hge
        have hge' : indices.val.length ≤ i.val := by simpa [Slice.len] using hge
        simp only [WP.spec_ok]
        have hi : i.val = indices.val.length := by omega
        cases hq : validQuery is width.val
        · rw [Bool.eq_false_iff]; intro hvt
          have := hv.1 hvt
          have : validQuery is width.val = true := by
            rw [validQuery_iff]
            refine ⟨by intro h; have : is.length = 0 := by simp [h]
                       omega, fun k hk => ?_, fun k hk => ?_⟩
            · rw [hgetE _ (by omega), hgetE _ (by omega)]; exact this.1 k (by omega)
            · rw [hgetE _ (by omega)]; exact this.2 k (by omega)
          simp_all
        · rw [validQuery_iff] at hq
          exact hv.2 ⟨fun k hk => by rw [← hgetE _ (by omega), ← hgetE _ (by omega)]; exact hq.2.1 k (by omega),
            fun k hk => by rw [← hgetE _ (by omega)]; exact hq.2.2 k (by omega)⟩
    · have h1v : (1#usize : Std.Usize).val = 1 := rfl
      simp only [decide_eq_true_eq, h1v]
      refine ⟨le_refl _, hn, ?_⟩
      have e0 : i0.val = is.getD 0 0 := by rw [hi0, hget _ hn]
      constructor
      · intro h; refine ⟨fun k hk => by omega, fun k hk => ?_⟩
        have : k = 0 := by omega
        subst this
        rw [← e0]; scalar_tac
      · rintro ⟨-, h⟩; have := h 0 (by simp)
        rw [← e0] at this; scalar_tac

/-! ## The group end (`end` loop) -/

theorem VQ.getD_lt {l : List Nat} {w : Nat} (h : VQ l w) :
    ∀ a b, a < b → b < l.length → l.getD a 0 < l.getD b 0 := by
  intro a b hab hb
  have := h.lt a b hb hab
  simpa [List.getD_eq_getElem?_getD, hb, show a < l.length by omega] using this

theorem VQ.getD_w {l : List Nat} {w : Nat} (h : VQ l w) :
    ∀ k, k < l.length → l.getD k 0 < w := by
  intro k hk
  simpa [List.getD_eq_getElem?_getD, hk] using h.2.2 k hk

/-- `while end < indices.len() && indices[end] < start + count { end += 1 }`. -/
theorem end_loop_spec (indices : Slice Std.Usize) (start count t : Std.Usize)
    (ht : t.val ≤ indices.val.length) (hsc : start.val + count.val ≤ Std.Usize.max) :
    tree.verify.reconstruct_parents_loop0_loop2 indices start count t ⦃ e =>
      t.val ≤ e.val ∧ e.val ≤ indices.val.length ∧
      (∀ k, t.val ≤ k → k < e.val → (indices.val.map (·.val)).getD k 0 < start.val + count.val) ∧
      (e.val < indices.val.length →
        start.val + count.val ≤ (indices.val.map (·.val)).getD e.val 0) ⦄ := by
  unfold tree.verify.reconstruct_parents_loop0_loop2
  apply loop.spec_decr_nat (fun e : Std.Usize => indices.val.length - e.val)
    (fun e => t.val ≤ e.val ∧ e.val ≤ indices.val.length ∧
      ∀ k, t.val ≤ k → k < e.val → (indices.val.map (·.val)).getD k 0 < start.val + count.val)
  · rintro e ⟨h1, h2, h3⟩
    unfold tree.verify.reconstruct_parents_loop0_loop2.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    split
    · rename_i hlt
      have hlt' : e.val < indices.val.length := by simpa [Slice.len] using hlt
      step as ⟨ i1, hb, hi1 ⟩
      step as ⟨ i2, hi2 ⟩
      have hg : (indices.val.map (·.val)).getD e.val 0 = i1.val := by
        simp [List.getD_eq_getElem?_getD, hlt', hi1]
      split
      · rename_i hc
        step as ⟨ e1, he1 ⟩
        refine ⟨by omega, by omega, fun k hk1 hk2 => ?_, by omega⟩
        rcases Nat.lt_or_ge k e.val with h | h
        · exact h3 k hk1 h
        · have : k = e.val := by omega
          subst this; rw [hg, ← hi2]; scalar_tac
      · rename_i hc
        simp only [WP.spec_ok]
        refine ⟨h1, h2, h3, fun _ => ?_⟩
        rw [hg, ← hi2]; scalar_tac
    · rename_i hge
      have hge' : indices.val.length ≤ e.val := by simpa [Slice.len] using hge
      simp only [WP.spec_ok]
      exact ⟨h1, h2, h3, fun h => by omega⟩
  · exact ⟨le_refl _, ht, fun k h1 h2 => by omega⟩

/-- The `end` the Rust walk computes for the group starting at `t` is
`t + gsz (is.drop t)`; a group of two is `2p, 2p+1`. -/
theorem group_end (is : List Nat) (w t e : Nat) (hq : VQ is w)
    (ht : t < is.length) (h1 : t ≤ e) (h2 : e ≤ is.length)
    (h3 : ∀ k, t ≤ k → k < e → is.getD k 0 < 2 * (is.getD t 0 / 2) + 2)
    (h4 : e < is.length → 2 * (is.getD t 0 / 2) + 2 ≤ is.getD e 0) :
    e = t + gsz (is.drop t) ∧
      (gsz (is.drop t) = 2 → is.getD t 0 % 2 = 0 ∧ t + 1 < is.length ∧
        is.getD (t + 1) 0 = is.getD t 0 + 1) := by
  have hlt := hq.getD_lt
  have hd : is.drop t = is.getD t 0 :: is.drop (t + 1) := by
    rw [List.drop_eq_getElem_cons ht]; simp [List.getD_eq_getElem?_getD, ht]
  have he1 : t + 1 ≤ e := by
    rcases Nat.lt_or_ge t e with h | h
    · omega
    · have := h4 (by omega); have : e = t := by omega
      subst this; omega
  rcases Nat.lt_or_ge (t + 1) is.length with hn | hn
  · have hd1 : is.drop (t + 1) = is.getD (t + 1) 0 :: is.drop (t + 2) := by
      rw [List.drop_eq_getElem_cons hn]; simp [List.getD_eq_getElem?_getD, hn]
    have hab := hlt t (t + 1) (by omega) hn
    rw [hd, hd1]
    by_cases hp : paired (is.getD t 0) (is.getD (t + 1) 0)
    · simp only [gsz, hp, if_true]
      obtain ⟨hp1, hp2⟩ := hp
      refine ⟨?_, fun _ => ⟨hp1, hn, hp2⟩⟩
      have he2 : t + 2 ≤ e := by
        rcases Nat.lt_or_ge (t + 1) e with h | h
        · omega
        · have := h4 (by omega); have : e = t + 1 := by omega
          subst this; omega
      rcases Nat.lt_or_ge (t + 2) e with h | h
      · have := h3 (t + 2) (by omega) h
        have := hlt (t + 1) (t + 2) (by omega) (by omega)
        omega
      · omega
    · simp only [gsz, hp, if_false]
      refine ⟨?_, fun h => by omega⟩
      simp only [paired, not_and] at hp
      rcases Nat.lt_or_ge (t + 1) e with h | h
      · have := h3 (t + 1) (by omega) h
        rcases Nat.mod_two_eq_zero_or_one (is.getD t 0) with hm | hm
        · have := hp hm; omega
        · omega
      · omega
  · have : is.drop (t + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd, this]
    simp only [gsz]
    refine ⟨by omega, fun h => by omega⟩

/-! ## The node loop of one group -/

/-- Node `k` of a group of size `g` whose first index is `a` is tracked (read
from `items`) rather than read from the proof. -/
def trk (g a k : Nat) : Prop := g = 2 ∨ a % 2 = k

instance (g a k : Nat) : Decidable (trk g a k) := by unfold trk; infer_instance

/-- Tracked nodes among the first `k` nodes of the group. -/
def TB (g a k : Nat) : Nat := if g = 2 then k else if a % 2 < k then 1 else 0

/-- The group window, from the group size and first index. -/
def gwinN (g a : Nat) (xs ps : List Digest) : List Digest :=
  if g = 2 then [xs.headD default, xs.tail.headD default]
  else single a (xs.headD default) (ps.headD default)

theorem gwin_eq (l : List Nat) (h : l ≠ []) (xs ps : List Digest) :
    gwin l h xs ps = gwinN (gsz l) (l.head h) xs ps := rfl

theorem TB_succ (g a k : Nat) (hg : g = 1 ∨ g = 2) (hk : k < 2) :
    TB g a (k + 1) = TB g a k + (if trk g a k then 1 else 0) := by
  unfold TB trk
  rcases hg with rfl | rfl <;> rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
    ((obtain rfl | rfl : k = 0 ∨ k = 1 := by omega) <;> simp [h])

theorem TB_zero (g a : Nat) : TB g a 0 = 0 := by unfold TB; split <;> simp

theorem TB_two (g a : Nat) (hg : g = 1 ∨ g = 2) : TB g a 2 = g := by
  unfold TB; rcases hg with rfl | rfl <;> simp
  have := Nat.mod_lt a (by omega : 2 > 0); omega

theorem TB_le (g a k : Nat) (hg : g = 1 ∨ g = 2) (hk : k ≤ 2) :
    TB g a k ≤ k ∧ k - TB g a k ≤ 2 - g ∧ TB g a k ≤ g := by
  unfold TB; rcases hg with rfl | rfl <;> rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
    (obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega) <;> simp [h]

theorem trk_lt (g a k : Nat) (hg : g = 1 ∨ g = 2) (hk : k < 2) (ht : trk g a k) :
    TB g a k < g := by
  unfold TB; unfold trk at ht
  rcases hg with rfl | rfl <;> rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
    ((obtain rfl | rfl : k = 0 ∨ k = 1 := by omega) <;> simp_all)

/-- The Rust test `path < end && indices[path] == start + node`, at
`path = t + TB node`, is `trk`. -/
theorem trk_iff (g a k t : Nat) (x : Nat → Nat) (hg : g = 1 ∨ g = 2) (hga : g = 2 → a % 2 = 0)
    (hk : k < 2) (ha : x t = a) (ha1 : g = 2 → x (t + 1) = a + 1) :
    (t + TB g a k < t + g ∧ x (t + TB g a k) = 2 * (a / 2) + k) ↔ trk g a k := by
  unfold TB trk
  rcases hg with rfl | rfl
  · simp only [show (1 : Nat) ≠ 2 by omega, if_false, false_or]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
      ((obtain rfl | rfl : k = 0 ∨ k = 1 := by omega) <;> simp [h, ha] <;> omega)
  · have h := hga rfl
    simp only [if_true, true_or, iff_true]
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp [ha]; omega
    · simp [ha1 rfl]; omega

theorem gwinN_getElem? (g a k t c : Nat) (items proof : List Digest) (hg : g = 1 ∨ g = 2)
    (hga : g = 2 → a % 2 = 0) (hk : k < 2) :
    (gwinN g a (items.drop t) (proof.drop c))[k]? =
      some (if trk g a k then items.getD (t + TB g a k) default
        else proof.getD (c + k - TB g a k) default) := by
  unfold gwinN trk TB single
  rcases hg with rfl | rfl
  · rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
      ((obtain rfl | rfl : k = 0 ∨ k = 1 := by omega) <;> simp [h, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD])
  · have h := hga rfl
    (obtain rfl | rfl : k = 0 ∨ k = 1 := by omega) <;>
      simp [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop,
        List.tail_drop, List.getElem?_drop]

theorem gwinN_length (g a : Nat) (xs ps : List Digest) : (gwinN g a xs ps).length = 2 := by
  unfold gwinN single; split <;> [simp; split <;> simp]

abbrev cl : core.clone.Clone Digest :=
  core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone

theorem cl_clone (x : Digest) : cl.clone x = ok x := arr_clone_ok x

theorem cl_clone' (x : Digest) :
    core.Array.Insts.CoreCloneClone.clone core.U8.Insts.CoreCloneClone x = ok x := arr_clone_ok x

/-- The node loop of one group (arity 2): reads the group's window from
`items` and `proof`; `valid` ends false exactly when the proof runs out. -/
theorem nodes_spec (items proof : Slice Digest) (indices : Slice Std.Usize)
    (start count e t ci0 : Std.Usize) (w0 : alloc.vec.Vec Digest) (g a : Nat)
    (hg : g = 1 ∨ g = 2) (hga : g = 2 → a % 2 = 0)
    (hcount : count.val = 2) (hstart : start.val = 2 * (a / 2)) (he : e.val = t.val + g)
    (hen : e.val ≤ indices.val.length) (hitems : e.val ≤ items.val.length)
    (ha : (indices.val.map (·.val)).getD t.val 0 = a)
    (ha1 : g = 2 → (indices.val.map (·.val)).getD (t.val + 1) 0 = a + 1)
    (hci : ci0.val ≤ proof.val.length) (hcimax : ci0.val + (2 - g) ≤ Std.Usize.max)
    (hw : w0.val.length + 2 ≤ Std.Usize.max) (hsw : start.val + 2 ≤ Std.Usize.max) :
    tree.verify.reconstruct_parents_loop0_loop3 cl items proof indices w0 ci0 t true start count
        e t 0#usize ⦃ r =>
      (r.2.2.2 = true ↔ ci0.val + (2 - g) ≤ proof.val.length) ∧
      (r.2.2.2 = true →
        r.1.val = w0.val ++ gwinN g a (items.val.drop t.val) (proof.val.drop ci0.val) ∧
        r.2.1.val = ci0.val + (2 - g) ∧ r.2.2.1.val = t.val + g) ⦄ := by
  set W := gwinN g a (items.val.drop t.val) (proof.val.drop ci0.val) with hW
  set x : Nat → Nat := fun j => (indices.val.map (·.val)).getD j 0 with hx
  unfold tree.verify.reconstruct_parents_loop0_loop3
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec Digest × Std.Usize × Std.Usize × Bool × Std.Usize × Std.Usize =>
      2 - p.2.2.2.2.2.val)
    (fun p => p.2.2.2.2.2.val ≤ 2 ∧
      p.2.2.2.2.1.val = t.val + TB g a p.2.2.2.2.2.val ∧
      p.2.2.1.val = t.val + TB g a p.2.2.2.2.2.val ∧
      p.2.1.val = ci0.val + p.2.2.2.2.2.val - TB g a p.2.2.2.2.2.val ∧
      (p.2.2.2.1 = true → p.1.val = w0.val ++ W.take p.2.2.2.2.2.val ∧
        p.2.1.val ≤ proof.val.length) ∧
      (p.2.2.2.1 = false → proof.val.length < p.2.1.val))
  · rintro ⟨w, ci, ti, valid, path, node⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    simp only at h1 h2 h3 h4 h5 h6
    have hTB := TB_le g a node.val hg h1
    simp only
    unfold tree.verify.reconstruct_parents_loop0_loop3.body
    split
    · rename_i hlt
      have hlt' : node.val < 2 := by scalar_tac
      have hsucc := TB_succ g a node.val hg hlt'
      have hTB1 := TB_le g a (node.val + 1) hg (by omega)
      have hiff := trk_iff g a node.val t.val x hg hga hlt' ha ha1
      have hW1 : W.take (node.val + 1) = W.take node.val ++
          [if trk g a node.val then items.val.getD (t.val + TB g a node.val) default
            else proof.val.getD (ci0.val + node.val - TB g a node.val) default] := by
        rw [List.take_add_one, hW, gwinN_getElem? g a node.val t.val ci0.val items.val proof.val hg hga hlt']
        rfl
      split
      · rename_i hv
        obtain ⟨hw5, hc5⟩ := h5 hv
        -- the proof-read branch, shared by two cases
        have proofRead : ¬ trk g a node.val →
            (do
              let i ← core.slice.Slice.len proof
              let (windows2, valid2) ←
                if ci < i then do
                  let t ← Slice.index_usize proof ci
                  let t1 ← cl.clone t
                  let windows3 ← alloc.vec.Vec.push w t1
                  ok (windows3, true)
                else ok (w, false)
              let ci2 ← ci + 1#usize
              ok (windows2, ci2, ti, valid2, path) : RustM _) ⦃ q =>
              q.2.1.val = ci.val + 1 ∧ q.2.2.1 = ti ∧ q.2.2.2.2 = path ∧
              (q.2.2.2.1 = true → q.1.val = w.val ++
                [proof.val.getD (ci0.val + node.val - TB g a node.val) default] ∧
                q.2.1.val ≤ proof.val.length) ∧
              (q.2.2.2.1 = false → proof.val.length < q.2.1.val) ⦄ := by
          intro hnt
          simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
          have hcm : ci.val + 1 ≤ Std.Usize.max := by
            have := hTB1.2.1; simp only [hsucc, hnt, if_false] at this; omega
          split
          · rename_i hcl
            have hcl' : ci.val < proof.val.length := by simpa [Slice.len] using hcl
            step as ⟨ p0, hb, hp0 ⟩
            erw [cl_clone', bind_ok]
            have hwl : w.val.length < Std.Usize.max := by
              have := congrArg List.length hw5
              simp [List.length_take, gwinN_length] at this; omega
            step with commit_proof.vec_push_spec as ⟨ w3, hw3 ⟩
            step as ⟨ ci2, hci2 ⟩
            refine ⟨hci2, fun _ => ⟨?_, by omega⟩, fun h => by simp at h⟩
            rw [hw3, hp0]
            simp [List.getD_eq_getElem?_getD, hcl', ← h4]
          · rename_i hcl
            have hcl' : proof.val.length ≤ ci.val := by
              have : ¬ ci.val < proof.val.length := by simpa [Slice.len] using hcl
              omega
            step as ⟨ ci2, hci2 ⟩
            refine ⟨hci2, fun h => by simp at h, fun _ => by omega⟩
        -- the invariant after an untracked node
        have untracked : ¬ trk g a node.val → ∀ (w' : alloc.vec.Vec Digest) (ci' : Std.Usize)
            (v' : Bool) (node1 : Std.Usize), node1.val = node.val + 1 → ci'.val = ci.val + 1 →
            (v' = true → w'.val = w.val ++
                [proof.val.getD (ci0.val + node.val - TB g a node.val) default] ∧
                ci'.val ≤ proof.val.length) →
            (v' = false → proof.val.length < ci'.val) →
            (node1.val ≤ 2 ∧ path.val = t.val + TB g a node1.val ∧
              ti.val = t.val + TB g a node1.val ∧
              ci'.val = ci0.val + node1.val - TB g a node1.val ∧
              (v' = true → w'.val = w0.val ++ W.take node1.val ∧ ci'.val ≤ proof.val.length) ∧
              (v' = false → proof.val.length < ci'.val)) ∧ 2 - node1.val < 2 - node.val := by
          intro hnt w' ci' v' node1 hn1 hci' hv1 hv2
          have hs : TB g a node1.val = TB g a node.val := by rw [hn1, hsucc]; simp [hnt]
          refine ⟨⟨by omega, by omega, by omega, by omega, fun hv => ⟨?_, (hv1 hv).2⟩, hv2⟩, by omega⟩
          rw [(hv1 hv).1, hw5, hn1, hW1]; simp [hnt]
        split
        · rename_i hpe
          have hpe' : path.val < e.val := by scalar_tac
          step as ⟨ i, hb, hi ⟩
          step as ⟨ i1, hi1 ⟩
          have hxi : i.val = x path.val := by
            simp [hx, hi, List.getD_eq_getElem?_getD, show path.val < indices.val.length by omega]
          split
          · rename_i heq
            have htr : trk g a node.val := by
              rw [← hiff]; refine ⟨by omega, ?_⟩
              rw [← h2, ← hxi, heq, hi1, hstart]
            step as ⟨ path2, hpath2 ⟩
            simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
            have hti : ti < Slice.len items := by
              have := trk_lt g a node.val hg hlt' htr
              simp only [Slice.len]; scalar_tac
            simp only [hti, if_true]
            step as ⟨ xi, hb2, hxi2 ⟩
            erw [cl_clone', bind_ok]
            have hwl : w.val.length < Std.Usize.max := by
              have := congrArg List.length hw5
              simp [List.length_take, gwinN_length] at this; omega
            step with commit_proof.vec_push_spec as ⟨ w3, hw3 ⟩
            step as ⟨ ti2, hti2 ⟩
            step as ⟨ node1, hnode1 ⟩
            have hs : TB g a node1.val = TB g a node.val + 1 := by rw [hnode1, hsucc]; simp [htr]
            try simp only [and_assoc]
            refine ⟨by omega, by omega, by omega, by omega, fun _ => ⟨?_, hc5⟩,
              fun h => by simp at h, by omega⟩
            rw [hw3, hw5, hnode1, hW1, hxi2]
            have : ti.val < items.val.length := by
              have := trk_lt g a node.val hg hlt' htr; omega
            have this' : t.val + TB g a node.val < items.val.length := by omega
            simp [htr, List.getD_eq_getElem?_getD, this', h3]
          · rename_i hne
            have hnt : ¬ trk g a node.val := by
              rw [← hiff]; rintro ⟨-, h⟩; apply hne
              apply UScalar.eq_of_val_eq; rw [hxi, h2, h, hi1, hstart]
            refine WP.spec_bind (proofRead hnt) ?_
            rintro ⟨w', ci', ti', v', path'⟩ ⟨hq1, hq2, hq3, hq4, hq5⟩
            simp only at hq1 hq2 hq3 hq4 hq5
            subst hq2 hq3
            try simp only
            step as ⟨ node1, hnode1 ⟩
            obtain ⟨⟨u1, u2, u3, u4, u5, u6⟩, u7⟩ := untracked hnt _ _ _ _ hnode1 hq1 hq4 hq5
            exact ⟨u1, u2, u3, u4, u5, u6, u7⟩
        · rename_i hpe
          have hnt : ¬ trk g a node.val := by
            rw [← hiff]; rintro ⟨h, -⟩; apply hpe; scalar_tac
          refine WP.spec_bind (proofRead hnt) ?_
          rintro ⟨w', ci', ti', v', path'⟩ ⟨hq1, hq2, hq3, hq4, hq5⟩
          simp only at hq1 hq2 hq3 hq4 hq5
          subst hq2 hq3
          try simp only
          step as ⟨ node1, hnode1 ⟩
          obtain ⟨⟨u1, u2, u3, u4, u5, u6⟩, u7⟩ := untracked hnt _ _ _ _ hnode1 hq1 hq4 hq5
          exact ⟨u1, u2, u3, u4, u5, u6, u7⟩
      · rename_i hv
        simp only [WP.spec_ok]
        have hv' : valid = false := by simpa using hv
        have := h6 hv'
        refine ⟨by simp; omega, fun h => by simp at h⟩
    · rename_i hge
      have hn2 : node.val = 2 := by scalar_tac
      simp only [WP.spec_ok]
      rw [hn2, TB_two g a hg] at h4
      rw [hn2, TB_two g a hg] at h3
      cases valid
      · have := h6 rfl
        refine ⟨by simp; omega, fun h => by simp at h⟩
      · obtain ⟨hw5, hc5⟩ := h5 rfl
        refine ⟨by simp; omega, fun _ => ⟨?_, by omega, h3⟩⟩
        rw [hw5, hn2, List.take_of_length_le (by simp [hW, gwinN_length])]
  · refine ⟨by simp, by simp [TB_zero], by simp [TB_zero], by simp [TB_zero], fun _ => ?_,
      fun h => by simp at h⟩
    simp [hci]

/-! ## Facts on suffixes of a valid query -/

theorem drop_cons (is : List Nat) (t : Nat) (ht : t < is.length) :
    is.drop t = is.getD t 0 :: is.drop (t + 1) := by
  rw [List.drop_eq_getElem_cons ht]; simp [List.getD_eq_getElem?_getD, ht]

theorem drop_ne_nil (is : List Nat) (t : Nat) (ht : t < is.length) : is.drop t ≠ [] := by
  rw [drop_cons is t ht]; simp

theorem drop_head (is : List Nat) (t : Nat) (ht : t < is.length) :
    (is.drop t).head (drop_ne_nil is t ht) = is.getD t 0 := by
  simp [drop_cons is t ht]

theorem sibs_length_le (l : List Nat) : (sibs l).length ≤ l.length := by
  induction l using sibs.induct with
  | case1 => simp [sibs]
  | case2 i => simp [sibs]
  | case3 i j rest hp ih => simp [sibs, hp]; omega
  | case4 i j rest hp ih => simp [sibs, hp] at ih ⊢; omega

/-- The next group starts at a new parent. -/
theorem next_group_ge (is : List Nat) (w t : Nat) (hq : VQ is w) (ht : t < is.length)
    (hn : t + gsz (is.drop t) < is.length) :
    2 * (is.getD t 0 / 2) + 2 ≤ is.getD (t + gsz (is.drop t)) 0 := by
  have hlt := hq.getD_lt
  have h1 : t + 1 < is.length := by have := gsz_pos (is.drop t); omega
  have hd1 := drop_cons is (t + 1) h1
  rw [drop_cons is t ht, hd1] at hn ⊢
  have hab := hlt t (t + 1) (by omega) h1
  by_cases hp : paired (is.getD t 0) (is.getD (t + 1) 0)
  · simp only [gsz, hp, if_true] at hn ⊢
    obtain ⟨hp1, hp2⟩ := hp
    have := hlt (t + 1) (t + 2) (by omega) hn
    omega
  · simp only [gsz, hp, if_false] at hn ⊢
    simp only [paired, not_and] at hp
    rcases Nat.mod_two_eq_zero_or_one (is.getD t 0) with hm | hm
    · have := hp hm; omega
    · omega

/-- At most `w / 2` parents. -/
theorem parents_bound (is : List Nat) (w : Nat) (hq : VQ is w) (hw : w % 2 = 0) :
    ∀ t, t < is.length →
      2 * (parents (is.drop t)).length + 2 * (is.getD t 0 / 2) ≤ w := by
  intro t ht
  induction h : is.length - t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
    have hne := drop_ne_nil is t ht
    rw [parents_cons _ hne, List.length_cons, List.drop_drop]
    have hg := gsz_pos (is.drop t)
    have hwt := hq.getD_w t ht
    rcases Nat.lt_or_ge (t + gsz (is.drop t)) is.length with hn | hn
    · have := ih (is.length - (t + gsz (is.drop t))) (by omega) (t + gsz (is.drop t)) hn rfl
      have := next_group_ge is w t hq ht hn
      omega
    · rw [List.drop_eq_nil_of_le (by omega)]
      simp only [parents, List.length_nil]; omega

/-! ## The walk over the query (outer loop) -/

/-- The outer `while t < indices.len() && valid` loop at arity 2, no carry:
`valid` ends true exactly when the proof is long enough, and then the loop
has built `windowsOf`, consumed `sibs` proof entries and every item, and
pushed `parents` twice. -/
theorem walk_spec (items proof : Slice Digest) (carried : core.option.Option (Slice Digest))
    (indices : Slice Std.Usize) (width remainder vertices : Std.Usize)
    (nidx0 parents0 : alloc.vec.Vec Std.Usize) (co0 w0 : alloc.vec.Vec Digest)
    (hw2 : width.val % 2 = 0)
    (hq : validQuery (indices.val.map (·.val)) width.val = true)
    (hlen : items.val.length = indices.val.length)
    (hn0 : nidx0.val = []) (hp0 : parents0.val = []) (hc0 : co0.val = []) (hw0 : w0.val = []) :
    tree.verify.reconstruct_parents_loop0 cl cl items proof carried indices width 2#usize false
        remainder vertices nidx0 co0 w0 parents0 0#usize 0#usize 0#usize true ⦃ r =>
      (r.2.2.2.2.2.2.2 = true ↔ (sibs (indices.val.map (·.val))).length ≤ proof.val.length) ∧
      (r.2.2.2.2.2.2.2 = true →
        r.1 = false ∧ r.2.2.1.val = [] ∧
        r.2.2.2.1.val = windowsOf (indices.val.map (·.val)) items.val proof.val ∧
        r.2.2.2.2.1.val.map (·.val) = parents (indices.val.map (·.val)) ∧
        r.2.1.val.map (·.val) = parents (indices.val.map (·.val)) ∧
        r.2.2.2.2.2.1.val = (sibs (indices.val.map (·.val))).length ∧
        r.2.2.2.2.2.2.1.val = items.val.length) ⦄ := by
  set is := indices.val.map (·.val) with his
  have hisl : is.length = indices.val.length := by simp [is]
  have hVQ : VQ is width.val := (validQuery_iff _ _).1 hq
  have hPB := parents_bound is width.val hVQ hw2
  have hnmax : indices.val.length ≤ Std.Usize.max := indices.property
  have hpar_le : 2 * (parents is).length ≤ width.val := by
    have := hPB 0 (List.length_pos_iff.mpr hVQ.1)
    simp only [List.drop_zero] at this; omega
  have hwmax : width.val ≤ Std.Usize.max := by scalar_tac
  have hsibs_le := sibs_length_le is
  unfold tree.verify.reconstruct_parents_loop0
  apply loop.spec_decr_nat
    (fun p : Bool × alloc.vec.Vec Std.Usize × alloc.vec.Vec Digest × alloc.vec.Vec Digest ×
        alloc.vec.Vec Std.Usize × Std.Usize × Std.Usize × Std.Usize × Bool =>
      indices.val.length - p.2.2.2.2.2.2.2.1.val)
    (fun p => p.1 = false ∧ p.2.2.1.val = [] ∧ p.2.2.2.2.2.2.2.1.val ≤ indices.val.length ∧
      (p.2.2.2.2.2.2.2.2 = true →
        p.2.2.2.2.2.2.1.val = p.2.2.2.2.2.2.2.1.val ∧
        p.2.2.2.2.2.1.val ≤ proof.val.length ∧
        p.2.2.2.1.val ++ windowsOf (is.drop p.2.2.2.2.2.2.2.1.val)
            (items.val.drop p.2.2.2.2.2.2.2.1.val) (proof.val.drop p.2.2.2.2.2.1.val) =
          windowsOf is items.val proof.val ∧
        p.2.2.2.2.2.1.val + (sibs (is.drop p.2.2.2.2.2.2.2.1.val)).length = (sibs is).length ∧
        p.2.2.2.2.1.val.map (·.val) ++ parents (is.drop p.2.2.2.2.2.2.2.1.val) = parents is ∧
        p.2.1.val.map (·.val) ++ parents (is.drop p.2.2.2.2.2.2.2.1.val) = parents is) ∧
      (p.2.2.2.2.2.2.2.2 = false → proof.val.length < (sibs is).length))
  · rintro ⟨carry, nidx, co, w, par, ci, ti, t, valid⟩ ⟨hcarry, hco, ht, hv, hnv⟩
    simp only at hcarry hco ht hv hnv
    simp only
    cases carry
    case true => simp at hcarry
    unfold tree.verify.reconstruct_parents_loop0.body
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    split
    · rename_i htn
      have htn' : t.val < indices.val.length := by simpa [Slice.len] using htn
      split
      · rename_i hvt
        obtain ⟨hti, hci, hwin, hsib, hpar, hnid⟩ := hv hvt
        step as ⟨ index, hb, hindex ⟩
        try simp only [Bool.false_eq_true, if_false]
        set a := is.getD t.val 0 with ha
        have hia : index.val = a := by
          simp [a, is, List.getD_eq_getElem?_getD, htn', hindex]
        have haw : a < width.val := hVQ.getD_w t.val (by omega)
        step as ⟨ parent, hparent ⟩
        step as ⟨ start, hstart ⟩
        step as ⟨ i1, hi1 ⟩
        step with level_spec.min_usize_spec as ⟨ count, hcount ⟩
        have hcount2 : count.val = 2 := by
          rw [hcount, hi1, hstart, hparent, hia]; (try simp); omega
        have hsc : start.val + count.val ≤ Std.Usize.max := by
          rw [hcount2, hstart, hparent, hia]; omega
        step with end_loop_spec indices start count t (by omega) hsc as ⟨ e, he1, he2, he3, he4 ⟩
        have hsv : start.val + count.val = 2 * (a / 2) + 2 := by
          rw [hcount2, hstart, hparent, hia]; (try simp); omega
        rw [hsv] at he3 he4
        obtain ⟨heg, hg2⟩ := group_end is width.val t.val e.val hVQ (by omega) he1
          (by omega) (fun k h1 h2 => he3 k h1 h2) (fun h => he4 (by omega))
        have hgp := gsz_pos (is.drop t.val)
        have hne := drop_ne_nil is t.val (by omega)
        have hsc' := sibs_cons (is.drop t.val) hne
        have hpc := parents_cons (is.drop t.val) hne
        have hwc := windowsOf_cons (is.drop t.val) hne (items.val.drop t.val)
          (proof.val.drop ci.val)
        rw [drop_head is t.val (by omega), List.drop_drop] at hsc' hpc
        rw [gwin_eq, drop_head is t.val (by omega), List.drop_drop, List.drop_drop, List.drop_drop] at hwc
        set g := gsz (is.drop t.val) with hgdef
        have hsl : (sibs (is.drop t.val)).length =
            (if g = 2 then 0 else 1) + (sibs (is.drop (t.val + g))).length := by
          rw [hsc']; split <;> (simp; try omega)
        have htit : ti = t := UScalar.eq_of_val_eq hti
        subst htit
        have hwlen : w.val.length + 2 * (parents (is.drop ti.val)).length =
            2 * (parents is).length := by
          have := congrArg List.length hwin
          simp only [List.length_append, windowsOf_length] at this; exact this
        have hparlen : par.val.length + (parents (is.drop ti.val)).length = (parents is).length := by
          have := congrArg List.length hpar; simp at this; omega
        have hnidlen : nidx.val.length + (parents (is.drop ti.val)).length =
            (parents is).length := by
          have := congrArg List.length hnid; simp at this; omega
        have hpd : 1 ≤ (parents (is.drop ti.val)).length := by rw [hpc]; simp
        step with nodes_spec items proof indices start count e ti ci w g a
          (by omega) (fun h => (hg2 h).1) hcount2 (by rw [hstart, hparent, hia]; omega)
          (by omega) (by omega) (by omega) rfl (fun h => (hg2 h).2.2) hci
          (by split at hsl <;> omega) (by omega) (by rw [hstart, hparent, hia]; omega)
          as ⟨ w1, ci1, ti1, v1, hv1, hv2 ⟩
        step with commit_proof.vec_push_spec as ⟨ par1, hpar1 ⟩
        step with commit_proof.vec_push_spec as ⟨ nidx1, hnidx1 ⟩
        refine ⟨hco, by omega, fun hv1t => ?_, fun hv1f => ?_, by omega⟩
        · obtain ⟨hw1, hci1, hti1⟩ := hv2 hv1t
          have hcp := hv1.1 hv1t
          have hep : e.val = ti.val + g := heg
          have hci1' : ci1.val = ci.val + (2 - g) := hci1
          have hw1' : w1.val = w.val ++ gwinN g a (items.val.drop ti.val)
              (proof.val.drop ci.val) := hw1
          rw [hep]
          refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
          · rw [hw1', hci1', ← hwin, hwc, List.append_assoc]
          · rw [hci1', ← hsib, hsl]; split <;> omega
          · rw [hpar1, ← hpar, hpc]; simp [hparent, hia, ha]
          · rw [hnidx1, ← hnid, hpc]; simp [hparent, hia, ha]
        · have : ¬ (ci.val + (2 - g) ≤ proof.val.length) := by
            intro h; have := hv1.2 h; simp_all
          rw [← hsib, hsl]; split at hsl <;> split <;> omega
      · rename_i hvf
        simp only [WP.spec_ok]
        have hvf' : valid = false := by simpa using hvf
        have := hnv hvf'
        refine ⟨by simp; omega, fun h => by simp at h⟩
    · rename_i htn
      have htn' : indices.val.length ≤ t.val := by simpa [Slice.len] using htn
      simp only [WP.spec_ok]
      have htn2 : t.val = indices.val.length := by omega
      have hd : is.drop t.val = [] := List.drop_eq_nil_of_le (by omega)
      cases valid
      · have := hnv rfl
        refine ⟨by simp; omega, fun h => by simp at h⟩
      · obtain ⟨hti, hci, hwin, hsib, hpar, hnid⟩ := hv rfl
        rw [hd] at hwin hsib hpar hnid
        simp only [windowsOf, sibs, parents, List.append_nil, List.length_nil, Nat.add_zero]
          at hwin hsib hpar hnid
        refine ⟨by simp; omega, fun _ => ⟨by simp, hco, hwin, hpar, hnid, hsib, by omega⟩⟩
  · refine ⟨rfl, hc0, by simp, fun _ => ?_, fun h => by simp at h⟩
    simp [hw0, hp0, hn0]

/-! ## Main theorem -/

/-- `reconstruct_parents` at arity 2, no carry, on 32-byte digests, for any
closure `hash` (any `FnOnce` instance). Every input has its result described:

* the query, items and proof are well formed (`validQuery`, one item per index,
  exactly one proof digest per `sibs` entry) or the result is `None`, without
  calling the closure;
* otherwise the closure is called once, on windows `windowsOf …` and parents
  `parents is` (hypothesis `hhash` says what it returns there); `None` from the
  closure, or a result of the wrong length, gives `None`; otherwise the result
  is the closure's vector, the parent indices and width `width / 2`.

`ix` and `w'` are determined by the stated equations (a `Usize` by its value, a
vector of `Usize` by its list of values). -/
theorem reconstruct_parents_spec {T2 : Type}
    (inst : core.ops.function.FnOnce T2 ((Slice Digest) × (Slice Std.Usize))
      (core.option.Option (alloc.vec.Vec Digest)))
    (hash : T2) (carried : core.option.Option (Slice Digest))
    (items proof : Slice Digest) (indices : Slice Std.Usize) (width : Std.Usize)
    (hw2 : width.val % 2 = 0) (out : core.option.Option (alloc.vec.Vec Digest))
    (hhash : ∀ (ws : Slice Digest) (ps : Slice Std.Usize),
      ws.val = windowsOf (indices.val.map (·.val)) items.val proof.val →
      ps.val.map (·.val) = parents (indices.val.map (·.val)) →
      inst.call_once hash (ws, ps) = ok out) :
    ∃ r, tree.verify.reconstruct_parents cl cl inst items proof carried indices width 2#usize
        false hash = ok r ∧
      (¬ (validQuery (indices.val.map (·.val)) width.val = true ∧
          items.val.length = (indices.val.map (·.val)).length ∧
          proof.val.length = (sibs (indices.val.map (·.val))).length) → r = .None) ∧
      (validQuery (indices.val.map (·.val)) width.val = true ∧
          items.val.length = (indices.val.map (·.val)).length ∧
          proof.val.length = (sibs (indices.val.map (·.val))).length →
        (out = .None → r = .None) ∧
        (∀ v, out = .Some v → v.val.length ≠ (parents (indices.val.map (·.val))).length →
          r = .None) ∧
        (∀ v, out = .Some v → v.val.length = (parents (indices.val.map (·.val))).length →
          ∃ ix w', r = .Some (v, ix, w') ∧
            ix.val.map (·.val) = parents (indices.val.map (·.val)) ∧ w'.val = width.val / 2)) := by
  apply level_spec.exists_of_spec
  set is := indices.val.map (·.val) with his
  have hisl : is.length = indices.val.length := by simp [is]
  unfold tree.verify.reconstruct_parents
  have h2 : ¬ (2#usize : Std.Usize) = 0#usize := by decide
  simp only [h2, if_false, core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  split
  · rename_i hne
    simp only [WP.spec_ok]
    have : items.val.length ≠ is.length := by
      rw [hisl]; simp only [bne_iff_ne, ne_eq] at hne
      intro h; apply hne; apply UScalar.eq_of_val_eq; simpa [Slice.len] using h
    exact ⟨fun _ => trivial, fun h => absurd h.2.1 this⟩
  · rename_i hne
    have hlen : items.val.length = indices.val.length := by
      simp only [bne_iff_ne, ne_eq, not_not] at hne
      have := congrArg UScalar.val hne; simpa [Slice.len] using this
    step with is_valid_query_spec as ⟨ b, hb ⟩
    split
    · rename_i hbt
      have hq : validQuery is width.val = true := by rw [← hb]; exact hbt
      have hVQ : VQ is width.val := (validQuery_iff _ _).1 hq
      have hisne : is ≠ [] := hVQ.1
      have hparne : (parents is).length ≥ 1 := by
        have := parents_cons is hisne; rw [this]; simp
      step as ⟨ rem, hrem ⟩
      step as ⟨ i2, hi2 ⟩
      have hrem0 : ¬ rem > 0#usize := by
        have : rem.val = 0 := by rw [hrem]; simpa using hw2
        scalar_tac
      simp only [hrem0, if_false, bind_tc_ok, bind_ok]
      step with commitloop.from_bool_spec as ⟨ i3, hi3 ⟩
      step as ⟨ vertices, hvert ⟩
      simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new,
        rust_primitives.sequence.seq_empty, bind_tc_ok, bind_ok]
      repeat erw [bind_ok]
      step with walk_spec items proof carried indices width rem vertices (Slice.new Std.Usize)
        (Slice.new Std.Usize) (Slice.new Digest) (Slice.new Digest) hw2 hq hlen
        (by simp [Slice.new_val]) (by simp [Slice.new_val]) (by simp [Slice.new_val]) (by simp [Slice.new_val])
        as ⟨ carry1, nidx1, co1, w1, par1, ci, ti, valid, hres1, hres2 ⟩
      cases valid
      · simp only [Bool.false_eq_true, if_false, WP.spec_ok]
        have : ¬ (sibs is).length ≤ proof.val.length := by simpa using hres1
        refine ⟨fun _ => trivial, fun _ _ h => by omega⟩
      · obtain ⟨hc1, hco1, hw1, hpar1, hnidx1, hci, hti⟩ := hres2 rfl
        subst hc1
        rw [← his] at hw1 hpar1 hnidx1 hci
        simp only [if_true]
        have hpl : (par1.val).length = (parents is).length := by
          have := congrArg List.length hpar1; simpa using this
        split
        · rename_i hcne
          simp only [WP.spec_ok]
          have : proof.val.length ≠ (sibs is).length := by
            simp only [bne_iff_ne, ne_eq] at hcne
            intro h; apply hcne; apply UScalar.eq_of_val_eq; simp [Slice.len]; omega
          exact ⟨fun _ => trivial, fun _ _ h => absurd h this⟩
        · rename_i hceq
          have hps : proof.val.length = (sibs is).length := by
            simp only [bne_iff_ne, ne_eq, not_not] at hceq
            have := congrArg UScalar.val hceq; simp [Slice.len] at this; omega
          have htin : ¬ (ti != items.len) = true := by
            simp only [bne_iff_ne, ne_eq, not_not]; apply UScalar.eq_of_val_eq
            simp [Slice.len]; omega
          simp only [htin, if_false]
          simp only [alloc.vec.Vec.is_empty, rust_primitives.sequence.seq_len, bind_tc_ok, bind_ok]
          have hpe : ¬ (Slice.len par1 = 0#usize) := by
            intro h
            have h' := congrArg UScalar.val h
            have e1 : (Slice.len par1).val = par1.val.length := by simp [Slice.len]
            have e0 : (0#usize : Std.Usize).val = 0 := rfl
            rw [e1, e0] at h'; omega
          simp only [hpe, decide_false, Bool.false_eq_true, if_false]
          simp only [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
            rust_primitives.sequence.seq_to_slice, bind_tc_ok, bind_ok]
          repeat erw [bind_ok]
          rw [hhash w1 par1 hw1 hpar1]
          simp only [bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
            core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
          have hcond : validQuery is width.val = true ∧ items.val.length = is.length ∧
              proof.val.length = (sibs is).length := ⟨hq, by omega, hps⟩
          cases out with
          | none =>
            simp only [bind_tc_ok, bind_ok,
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
              WP.spec_ok]
            refine ⟨fun _ => trivial, fun _ _ _ => ⟨fun _ => trivial, ?_, ?_⟩⟩
            · intro v h; simp at h
            · intro v h; simp at h
          | some v =>
            simp only [bind_tc_ok, bind_ok, alloc.vec.Vec.len, rust_primitives.sequence.seq_len]
            repeat erw [bind_ok]
            split
            · rename_i hvne
              simp only [WP.spec_ok]
              have : v.val.length ≠ (parents is).length := by
                simp only [bne_iff_ne, ne_eq] at hvne
                intro h; apply hvne; apply UScalar.eq_of_val_eq; simp [Slice.len]; omega
              refine ⟨fun _ => trivial, fun _ _ _ => ⟨fun _ => trivial, fun _ _ _ => trivial, ?_⟩⟩
              intro v' h h'
              have : v = v' := by simpa using h
              subst this; exact absurd h' ‹v.val.length ≠ _›
            · rename_i hveq
              have : v.val.length = (parents is).length := by
                simp only [bne_iff_ne, ne_eq, not_not] at hveq
                have := congrArg UScalar.val hveq; simp [Slice.len] at this; omega
              have happ : (v.val ++ co1.val).length ≤ Std.Usize.max := by
                rw [hco1]; simpa using v.property
              simp only [alloc.vec.Vec.append, rust_primitives.sequence.seq_concat, happ,
                _root_.dite_true, bind_tc_ok, rust_primitives.sequence.seq_empty, Bool.false_eq_true,
                if_false, bind_ok]
              erw [uncurry_apply_pair]
              repeat erw [bind_ok]
              erw [uncurry_apply_pair]
              step as ⟨ i8, hi8 ⟩
              refine ⟨fun h => absurd hcond h, fun _ _ _ => ⟨fun h => by simp at h, ?_, ?_⟩⟩
              · intro v' h h'
                have : v = v' := by simpa using h
                subst this; exact absurd ‹v.val.length = _› h'
              · intro v' h _
                have : v = v' := by simpa using h
                subst this
                refine ⟨nidx1, i8, ?_, hnidx1, ?_⟩
                · congr; apply Slice.ext; simp [hco1, Slice.from_val]
                · rw [hi8, hvert, hi3, hi2]; simp
    · rename_i hbf
      simp only [WP.spec_ok]
      have : ¬ validQuery is width.val = true := by rw [← hb]; simpa using hbf
      exact ⟨fun _ => trivial, fun h => absurd h this⟩

/-- `hhash` is satisfiable: e.g. by any closure whose `call_once` returns
`ok out` (here a constant one). For a real closure whose `call_once` succeeds on
those arguments, take `out` to be its result: a `Slice` is determined by its
`val`, so `hhash` then holds. -/
example (out : core.option.Option (alloc.vec.Vec Digest)) (items proof : Slice Digest)
    (indices : Slice Std.Usize) :
    let inst : core.ops.function.FnOnce Unit ((Slice Digest) × (Slice Std.Usize))
      (core.option.Option (alloc.vec.Vec Digest)) := { call_once := fun _ _ => ok out }
    ∀ (ws : Slice Digest) (ps : Slice Std.Usize),
      ws.val = windowsOf (indices.val.map (·.val)) items.val proof.val →
      ps.val.map (·.val) = parents (indices.val.map (·.val)) →
      inst.call_once () (ws, ps) = ok out := by
  intro inst _ _ _ _; rfl

end ark_mc.ov_recon
