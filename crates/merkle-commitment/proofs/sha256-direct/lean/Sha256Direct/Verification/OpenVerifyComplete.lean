import Sha256Direct.Verification.OpenVerifySpec
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc

/-! # Completeness of the pure open/verify specification

Pure Lean, no Rust. An opening produced by `ov_spec.open` from the layers of
`commit_spec.commit` verifies against the commitment's cap (`complete`).

Also exported for the Rust-level proofs: the shape of `commit` (number and
length of layers, length of the cap), the `validQuery` characterisation,
`validQuery_parents`, `open_coset_length`, and the one-level lemma
`verifyLevel_level`. -/

namespace ark_mc.ov_complete
open commit_spec (Digest nodeInput)
open ov_spec

/-! ## `validQuery` -/

theorem validQuery_ne_nil {is : List Nat} {w : Nat} (h : validQuery is w = true) : is ≠ [] := by
  rintro rfl; simp [validQuery] at h

theorem validQuery_tail {i j : Nat} {rest : List Nat} {w : Nat}
    (h : validQuery (i :: j :: rest) w = true) : i < j ∧ validQuery (j :: rest) w = true := by
  simpa [validQuery] using h

theorem validQuery_mem_lt : ∀ {is : List Nat} {w : Nat}, validQuery is w = true → ∀ i ∈ is, i < w
  | [], _, h, _, _ => by simp [validQuery] at h
  | [i], w, h, k, hk => by simp [validQuery] at h; simp at hk; omega
  | i :: j :: rest, w, h, k, hk => by
    obtain ⟨hij, h'⟩ := validQuery_tail h
    have ih := validQuery_mem_lt h'
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact Nat.lt_trans hij (ih j (by simp))
    · exact ih k (by simpa using hk)

/-- Prop characterisation: non-empty, strictly increasing, all below `w`. -/
theorem validQuery_iff : ∀ (is : List Nat) (w : Nat),
    validQuery is w = true ↔ is ≠ [] ∧ is.Pairwise (· < ·) ∧ ∀ i ∈ is, i < w
  | [], w => by simp [validQuery]
  | [i], w => by simp [validQuery]
  | i :: j :: rest, w => by
    have ih := validQuery_iff (j :: rest) w
    constructor
    · intro h
      obtain ⟨hij, h'⟩ := validQuery_tail h
      obtain ⟨-, hp, hlt⟩ := ih.mp h'
      refine ⟨by simp, ?_, validQuery_mem_lt h⟩
      refine List.Pairwise.cons ?_ hp
      intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact hij
      · exact Nat.lt_trans hij (List.rel_of_pairwise_cons hp hk)
    · rintro ⟨-, hp, hlt⟩
      have hij : i < j := List.rel_of_pairwise_cons hp (by simp)
      have h' : validQuery (j :: rest) w = true :=
        ih.mpr ⟨by simp, hp.of_cons, fun k hk => hlt k (List.mem_cons_of_mem _ hk)⟩
      simp [validQuery, hij, h']

/-- In width 1 the only valid query is `[0]`. -/
theorem validQuery_one : ∀ {is : List Nat}, validQuery is 1 = true → is = [0]
  | [], h => by simp [validQuery] at h
  | [i], h => by simp [validQuery] at h; simp [h]
  | i :: j :: rest, h => by
    obtain ⟨hij, h'⟩ := validQuery_tail h
    have := validQuery_one h'
    simp at this; omega

/-- `validQuery_parents` together with the head of `parents`. -/
theorem validQuery_parents_aux : ∀ (is : List Nat) (w : Nat), validQuery is w = true → w % 2 = 0 →
    validQuery (parents is) (w / 2) = true ∧ (parents is).head? = is.head?.map (· / 2)
  | [], _, h, _ => by simp [validQuery] at h
  | [i], w, h, hw => by
    simp [validQuery, parents] at h ⊢; omega
  | i :: j :: rest, w, h, hw => by
    obtain ⟨hij, h'⟩ := validQuery_tail h
    by_cases hp : paired i j
    · obtain ⟨hi, rfl⟩ := hp
      simp only [parents, paired, hi, if_true, List.head?_cons, Option.map_some, and_true]
      match rest, h' with
      | [], h' =>
        have : i + 1 < w := by simpa [validQuery] using h'
        simp only [parents, validQuery, decide_eq_true_eq]
        omega
      | k :: rest', h' =>
        obtain ⟨hjk, h''⟩ := validQuery_tail h'
        obtain ⟨ih1, ih2⟩ := validQuery_parents_aux (k :: rest') w h'' hw
        obtain ⟨p0, ps, hps⟩ : ∃ p0 ps, parents (k :: rest') = p0 :: ps := by
          cases hq : parents (k :: rest') with
          | nil => simp [hq] at ih2
          | cons p0 ps => exact ⟨p0, ps, rfl⟩
        rw [hps] at ih1 ih2 ⊢
        simp at ih2
        simp only [validQuery, ih1, Bool.and_true, decide_eq_true_eq]
        omega
    · obtain ⟨ih1, ih2⟩ := validQuery_parents_aux (j :: rest) w h' hw
      have hpp : ¬ (i % 2 = 0 ∧ j = i + 1) := hp
      simp only [parents, show ¬ paired i j from hp, if_false, List.head?_cons, Option.map_some]
      obtain ⟨p0, ps, hps⟩ : ∃ p0 ps, parents (j :: rest) = p0 :: ps := by
        cases hq : parents (j :: rest) with
        | nil => simp [hq] at ih2
        | cons p0 ps => exact ⟨p0, ps, rfl⟩
      rw [hps] at ih1 ih2 ⊢
      simp at ih2
      simp only [validQuery, ih1, Bool.and_true, decide_eq_true_eq, and_true]
      omega

theorem validQuery_parents {is : List Nat} {w : Nat} (h : validQuery is w = true) (hw : w % 2 = 0) :
    validQuery (parents is) (w / 2) = true :=
  (validQuery_parents_aux is w h hw).1

/-! ## One level -/

theorem single_eq (f : Nat → Digest) (i : Nat) :
    single i (f i) (f (sib i)) = [f (2 * (i / 2)), f (2 * (i / 2) + 1)] := by
  unfold single sib
  split
  · rw [show 2 * (i / 2) = i by omega]
  · rw [show i - 1 = 2 * (i / 2) by omega, show 2 * (i / 2) + 1 = i by omega]

/-- The windows of an honest opening are the two children of each parent. -/
theorem windowsOf_map (f : Nat → Digest) : ∀ is : List Nat,
    windowsOf is (is.map f) ((sibs is).map f) = (parents is).flatMap fun p => [f (2 * p), f (2 * p + 1)]
  | [] => by simp [windowsOf, parents]
  | [i] => by simp [windowsOf, sibs, parents, single_eq]
  | i :: j :: rest => by
    by_cases hp : paired i j
    · have ih := windowsOf_map f rest
      obtain ⟨hi, rfl⟩ := hp
      simp only [windowsOf, sibs, parents, paired, hi, true_and, if_true, List.map_cons,
        List.headD_cons, List.tail_cons, ih, List.flatMap_cons, List.cons_append, List.nil_append]
      rw [show 2 * (i / 2) = i by omega]
    · have ih := windowsOf_map f (j :: rest)
      simp only [windowsOf, sibs, parents, hp, if_false, List.map_cons, List.headD_cons,
        List.tail_cons, single_eq]
      rw [← List.map_cons, ih]
      simp [List.flatMap_cons]

theorem getD_flatMap_pair (a b : Nat → Digest) : ∀ (par : List Nat) (k : Nat), k < par.length →
    (par.flatMap fun p => [a p, b p]).getD (2 * k) default = a (par.getD k 0) ∧
    (par.flatMap fun p => [a p, b p]).getD (2 * k + 1) default = b (par.getD k 0)
  | [], _, h => by simp at h
  | p :: ps, 0, _ => by simp
  | p :: ps, k + 1, h => by
    have ih := getD_flatMap_pair a b ps k (by simp at h; omega)
    simpa [List.flatMap_cons, show 2 * (k + 1) = 2 * k + 2 by omega, List.getD_eq_getElem?_getD,
      List.getElem?_append_right] using ih

theorem hashPairs_flatMap (H : List Std.U8 → Digest) (ids : List Std.U8) (n lvl : Nat)
    (par : List Nat) (a b : Nat → Digest) :
    hashPairs H ids n lvl par (par.flatMap fun p => [a p, b p]) =
      par.map fun p => H (nodeInput ids n lvl p (a p) (b p)) := by
  apply List.ext_getElem
  · simp [hashPairs]
  · intro k h1 h2
    simp only [hashPairs, List.getElem_map, List.getElem_range]
    obtain ⟨e1, e2⟩ := getD_flatMap_pair a b par k (by simpa [hashPairs] using h1)
    rw [e1, e2, List.getD_eq_getElem _ _ (by simpa [hashPairs] using h1)]

theorem mem_parents : ∀ {is : List Nat} {p : Nat}, p ∈ parents is → ∃ i ∈ is, p = i / 2
  | [], _, h => by simp [parents] at h
  | [i], p, h => by simp [parents] at h; exact ⟨i, by simp, h⟩
  | i :: j :: rest, p, h => by
    by_cases hp : paired i j
    · simp only [parents, hp, if_true, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨i, by simp, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := mem_parents h
        exact ⟨k, by simp [hk], rfl⟩
    · simp only [parents, hp, if_false, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨i, by simp, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := mem_parents h
        exact ⟨k, List.mem_cons_of_mem _ hk, rfl⟩

/-- One level of an honest opening: the parents' digests are the next layer's. -/
theorem verifyLevel_level (H : List Std.U8 → Digest) (ids : List Std.U8) (n lvl : Nat)
    (xs : List Digest) (is : List Nat) (hw : xs.length % 2 = 0)
    (hq : validQuery is xs.length = true) :
    verifyLevel H ids n lvl xs.length is (is.map (xs.getD · default))
        ((sibs is).map (xs.getD · default)) =
      some ((parents is).map (fun p => (commit_spec.level H ids n lvl xs).getD p default),
        parents is) := by
  simp only [verifyLevel, hq, List.length_map, and_self, if_true, windowsOf_map, hashPairs_flatMap,
    Option.some.injEq, Prod.mk.injEq, and_true]
  apply List.map_congr_left
  intro p hp
  obtain ⟨i, hi, rfl⟩ := mem_parents hp
  have hlt := validQuery_mem_lt hq i hi
  simp only [commit_spec.level, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show i / 2 < xs.length / 2 by omega), Option.map_some, Option.getD_some]

/-! ## Shape of `commit` -/

theorem up_acc (H : List Std.U8 → Digest) (ids : List Std.U8) (n : Nat) :
    ∀ (l : Nat) (xs : List Digest) (acc : List (List Digest)),
      commit_spec.up H ids n l xs acc =
        (acc ++ (commit_spec.up H ids n l xs []).1, (commit_spec.up H ids n l xs []).2)
  | 0, xs, acc => by simp [commit_spec.up]
  | l + 1, xs, acc => by
    simp only [commit_spec.up]
    rw [up_acc H ids n l _ (acc ++ _), up_acc H ids n l _ ([] ++ _)]
    simp

theorem up_succ (H : List Std.U8 → Digest) (ids : List Std.U8) (n l : Nat) (xs : List Digest) :
    commit_spec.up H ids n (l + 1) xs [] =
      (commit_spec.level H ids n l xs :: (commit_spec.up H ids n l (commit_spec.level H ids n l xs) []).1,
        (commit_spec.up H ids n l (commit_spec.level H ids n l xs) []).2) := by
  rw [commit_spec.up, up_acc]; simp

theorem up_length (H : List Std.U8 → Digest) (ids : List Std.U8) (n : Nat) :
    ∀ (l : Nat) (xs : List Digest), (commit_spec.up H ids n l xs []).1.length = l
  | 0, xs => by simp [commit_spec.up]
  | l + 1, xs => by rw [up_succ]; simp [up_length H ids n l]

theorem up_layer_length (H : List Std.U8 → Digest) (ids : List Std.U8) (n : Nat) :
    ∀ (l : Nat) (xs : List Digest) (k : Nat) (hk : k < (commit_spec.up H ids n l xs []).1.length),
      ((commit_spec.up H ids n l xs []).1[k]).length = xs.length / 2 ^ (k + 1)
  | 0, xs, k, hk => by simp [commit_spec.up] at hk
  | l + 1, xs, 0, hk => by simp [up_succ, commit_spec.level_length]
  | l + 1, xs, k + 1, hk => by
    simp only [up_succ, List.getElem_cons_succ]
    rw [up_layer_length H ids n l _ k, commit_spec.level_length, Nat.div_div_eq_div_mul, Nat.pow_succ,
      Nat.pow_succ, Nat.pow_succ]
    ring_nf

theorem up_cap_length (H : List Std.U8 → Digest) (ids : List Std.U8) (n : Nat) :
    ∀ (l : Nat) (xs : List Digest), xs.length = 2 ^ l → (commit_spec.up H ids n l xs []).2.length = 1
  | 0, xs, h => by simpa [commit_spec.up] using h
  | l + 1, xs, h => by
    rw [up_succ]
    exact up_cap_length H ids n l _ (by rw [commit_spec.level_length, h, Nat.pow_succ]; simp)

theorem commit_layers_length (H : List Std.U8 → Digest) (ids : List Std.U8) (d : Nat)
    (msg : List Digest) : (commit_spec.commit H ids d msg).1.length = d :=
  up_length H ids _ d msg

/-- Layer `k` (bottom first) of a `2^d`-digest message has `2^(d-k-1)` digests. -/
theorem commit_layer_length (H : List Std.U8 → Digest) (ids : List Std.U8) (d : Nat)
    (msg : List Digest) (hmsg : msg.length = 2 ^ d) (k : Nat)
    (hk : k < (commit_spec.commit H ids d msg).1.length) :
    ((commit_spec.commit H ids d msg).1[k]).length = 2 ^ (d - k - 1) := by
  have hkd : k < d := by rwa [commit_layers_length] at hk
  unfold commit_spec.commit at hk ⊢
  rw [up_layer_length, hmsg, Nat.pow_div (by omega) (by omega)]
  congr 1

theorem commit_cap_length (H : List Std.U8 → Digest) (ids : List Std.U8) (d : Nat)
    (msg : List Digest) (hmsg : msg.length = 2 ^ d) :
    (commit_spec.commit H ids d msg).2.length = 1 :=
  up_cap_length H ids _ d msg hmsg

/-! ## `open` -/

theorem openCoset_length : ∀ (L : List (List Digest)) (is : List Nat), (openCoset L is).length = L.length
  | [], _ => rfl
  | _ :: rest, is => by simp [openCoset, openCoset_length rest]

theorem open_coset_length (layers : List (List Digest)) (msg : List Digest) (q : List Nat) :
    (ov_spec.open layers msg q).2.length = layers.length := by
  simp [ov_spec.open, openCoset_length]

theorem open_values_length (layers : List (List Digest)) (msg : List Digest) (q : List Nat) :
    (ov_spec.open layers msg q).1.length = q.length := by
  simp [ov_spec.open]

/-! ## Completeness -/

/-- Verification of an honest opening, from level `l` (width `2^l`) to the cap. -/
theorem verifyUp_up (H : List Std.U8 → Digest) (ids : List Std.U8) (n : Nat) :
    ∀ (l : Nat) (xs : List Digest) (is : List Nat), xs.length = 2 ^ l →
      validQuery is (2 ^ l) = true →
      verifyUp H ids n l (2 ^ l) is (is.map (xs.getD · default))
          (openCoset ((xs :: (commit_spec.up H ids n l xs []).1).take
            (commit_spec.up H ids n l xs []).1.length) is) =
        some ([(commit_spec.up H ids n l xs []).2.getD 0 default], [0], 1)
  | 0, xs, is, _, hq => by
    have := validQuery_one hq
    subst this
    simp [verifyUp, commit_spec.up]
  | l + 1, xs, is, hxs, hq => by
    have hw : xs.length % 2 = 0 := by rw [hxs, Nat.pow_succ]; simp
    have hys : (commit_spec.level H ids n l xs).length = 2 ^ l := by
      rw [commit_spec.level_length, hxs, Nat.pow_succ]; simp
    have hq' : validQuery (parents is) (2 ^ l) = true := by
      have := validQuery_parents hq (by rw [Nat.pow_succ]; simp)
      rwa [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)] at this
    have ih := verifyUp_up H ids n l _ (parents is) hys hq'
    rw [up_succ]
    simp only [List.length_cons, up_length, List.take_succ_cons, openCoset]
    rw [up_length] at ih
    rw [verifyUp, ← hxs, verifyLevel_level H ids n l xs is hw (by rwa [hxs])]
    simp only
    rw [hxs, Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
    exact ih

/-- Completeness. Hypotheses are satisfiable: any `msg` of `2^d` digests
(`List.replicate (2 ^ d) default`) and, e.g., `q = [0]` (see the `example` below). -/
theorem complete (H : List Std.U8 → Digest) (ids : List Std.U8) (d : Nat)
    (msg : List commit_spec.Digest) (hmsg : msg.length = 2 ^ d)
    (q : List Nat) (hq : ov_spec.validQuery q (2 ^ d) = true) :
    ov_spec.verify H ids d (commit_spec.commit H ids d msg).2 (2 ^ d) q
      (ov_spec.open (commit_spec.commit H ids d msg).1 msg q).1 q.length
      (ov_spec.open (commit_spec.commit H ids d msg).1 msg q).2 = true := by
  have hcap := commit_cap_length H ids d msg hmsg
  have hup := verifyUp_up H ids (2 ^ d) d msg q hmsg hq
  unfold commit_spec.commit at hcap ⊢
  rw [hmsg] at hcap ⊢
  simp only [verify, hq, ov_spec.open, openCoset_length, List.length_take, List.length_cons,
    up_length]
  rw [up_length] at hup
  rw [hup]
  obtain ⟨c, hc⟩ : ∃ c, (commit_spec.up H ids (2 ^ d) d msg []).2 = [c] := by
    match (commit_spec.up H ids (2 ^ d) d msg []).2, hcap with
    | [c], _ => exact ⟨c, rfl⟩
  simp [capCheck, hc]

example (d : Nat) : validQuery [0] (2 ^ d) = true := by simp [validQuery]

end ark_mc.ov_complete
