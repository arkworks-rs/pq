import VectorCommitment.Instances.ArkMc.Deterministic.Binding

/-! # Colliding paths with a bounded child count (internal)

Internal. This is a theorem about z-lean's unmodified `ArkMc.verify` (z-lean
commit 9a3b678). It strengthens z-lean's `ArkMc.colliding_paths` by the
child-count bound `cs.length ≤ L.arity`, which is needed to place the colliding
vertices at 147 bytes (83 separator bytes plus at most two 32-byte children
at arity 2). No new specification is introduced: every definition the final
theorem mentions (`Config`, `Level`, `Config.levels`, `Config.sep`,
`Level.arity`, `Level.hash`, `verify`) is z-lean's, taken unmodified.

`CollidesBounded` below is an internal helper predicate (z-lean's `Collides`
plus the bound); it does not appear in the final statement, which spells the
bound out.

Route: z-lean's chain `verifyBlocks_disagree` → `stepVerify_disagree` →
`verifyUp_disagree` → `colliding_paths`, re-proved step for step with the
strengthened predicate. The one new fact is `chunks_length_le`: every block
of `chunks a xs` has at most `a` items, so every block `split` hands to
`verifyBlocks` does too, and a filled block has its block's length
(`fill_length`).

Hypotheses of `colliding_paths_bounded`: exactly those of z-lean's
`colliding_paths` (two accepting runs of z-lean's `verify` on one `(cap, n)`
and a position `i` where the claimed values differ); nothing is added.
-/
namespace ArkMc.bound

open ArkMc

variable {α β : Type}

/-- Every block of `chunks a xs` has at most `a` items. -/
theorem chunks_length_le (a : Nat) (xs : List β) : ∀ B ∈ chunks a xs, B.length ≤ a := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | _ m ih =>
    intro B hB
    rw [chunks_eq] at hB
    split_ifs at hB with hc
    · rcases List.mem_cons.mp hB with rfl | hB
      · exact List.length_take_le _ _
      · have hlt : (xs.drop a).length < m := by
          have := List.length_pos_of_ne_nil hc.2
          simp only [List.length_drop]; omega
        exact ih _ hlt _ rfl B hB
    · simp at hB

/-- Every block `split` hands to `verifyBlocks` has at most `a` items. -/
theorem split_length_le (a : Nat) (b : Bool) (xs : List β) :
    ∀ B ∈ (split a b xs).1, B.length ≤ a := by
  unfold split
  cases b
  · exact chunks_length_le a xs
  · exact chunks_length_le a _

/-- Internal helper: z-lean's `Collides` with the child count bounded by the arity. -/
def CollidesBounded (c : Config α) (n : Nat) (L : Level α) : Prop :=
  ∃ (j k : Nat) (cs cs' : List α), cs ≠ cs' ∧ cs.length = cs'.length ∧ cs.length ≤ L.arity ∧
    L.hash (c.sep n j k cs.length) cs = L.hash (c.sep n j k cs.length) cs'

theorem verifyBlocks_disagree (c : Config α) (n j : Nat) (L : Level α) {x y : α} (hxy : x ≠ y) :
    ∀ (Bs : List (List (Option α × Option α))), (∀ B ∈ Bs, B.length ≤ L.arity) →
      ∀ (i : Nat) (s₁ s₂ : List α) {o₁ o₂ r₁ r₂},
      verifyBlocks L (c.sep n j) i (Bs.map (List.map Prod.fst)) s₁ = some (o₁, r₁) →
      verifyBlocks L (c.sep n j) i (Bs.map (List.map Prod.snd)) s₂ = some (o₂, r₂) →
      (∃ B ∈ Bs, (some x, some y) ∈ B) → CollidesBounded c n L ∨ Disagree o₁ o₂
  | [], _, _, _, _, _, _, _, _, _, _, hB => by simp at hB
  | B :: Bs, hBs, i, s₁, s₂, o₁, o₂, r₁, r₂, h₁, h₂, hB => by
    rw [List.map_cons] at h₁ h₂
    obtain ⟨hd₁, s₁', t₁, ht₁, rfl, hf₁⟩ := verifyBlocks_cons h₁
    obtain ⟨hd₂, s₂', t₂, ht₂, rfl, hf₂⟩ := verifyBlocks_cons h₂
    obtain ⟨B', hB', hm⟩ := hB
    rcases List.mem_cons.mp hB' with rfl | hB'
    · obtain ⟨ys₁, hfill₁, rfl⟩ := hf₁ (any_fst hm)
      obtain ⟨ys₂, hfill₂, rfl⟩ := hf₂ (any_snd hm)
      have hz := fill_zip B' hfill₁ hfill₂ hm
      have hne : ys₁ ≠ ys₂ := by
        rintro rfl; exact hxy (eq_of_mem_zip_self hz)
      have hlen : ys₁.length = ys₂.length := by
        rw [fill_length hfill₁, fill_length hfill₂, List.length_map, List.length_map]
      have hle : ys₁.length ≤ L.arity := by
        rw [fill_length hfill₁, List.length_map]
        exact hBs _ List.mem_cons_self
      by_cases he : L.hash (c.sep n j i ys₁.length) ys₁ = L.hash (c.sep n j i ys₁.length) ys₂
      · exact Or.inl ⟨j, i, ys₁, ys₂, hne, hlen, hle, he⟩
      · refine Or.inr ⟨_, _, he, ?_⟩
        rw [List.zip_cons_cons, ← hlen]
        exact List.mem_cons_self
    · rcases verifyBlocks_disagree c n j L hxy Bs (fun B hB => hBs B (List.mem_cons_of_mem _ hB))
          (i + 1) s₁' s₂' ht₁ ht₂ ⟨B', hB', hm⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (h.cons _ _)

/-- One level: a disagreement below gives a bounded collision at this level or
a disagreement above. -/
theorem stepVerify_disagree (c : Config α) (n j : Nat) (L : Level α) (b : Bool) (ha : 0 < L.arity)
    {p₁ p₂ p₁' p₂' : List (Option α)} {s₁ s₂ : List α} (hlen : p₁.length = p₂.length)
    (h₁ : stepVerify L (c.sep n j) b p₁ s₁ = some p₁')
    (h₂ : stepVerify L (c.sep n j) b p₂ s₂ = some p₂') (hd : Disagree p₁ p₂) :
    p₁'.length = p₂'.length ∧ (CollidesBounded c n L ∨ Disagree p₁' p₂') := by
  obtain ⟨x, y, hxy, hm⟩ := hd
  set pz := p₁.zip p₂ with hpz
  have e₁ : p₁ = pz.map Prod.fst := by simp [hpz, List.map_fst_zip, hlen]
  have e₂ : p₂ = pz.map Prod.snd := by simp [hpz, List.map_snd_zip, hlen]
  rw [e₁] at h₁; rw [e₂] at h₂
  simp only [stepVerify, split_map, Option.bind_eq_some_iff] at h₁ h₂
  obtain ⟨⟨o₁, r₁⟩, hv₁, h₁⟩ := h₁
  obtain ⟨⟨o₂, r₂⟩, hv₂, h₂⟩ := h₂
  split_ifs at h₁ h₂
  cases h₁; cases h₂
  have l₁ := verifyBlocks_length L _ hv₁
  have l₂ := verifyBlocks_length L _ hv₂
  simp only [List.length_map] at l₁ l₂
  refine ⟨by simp [l₁, l₂], ?_⟩
  rcases mem_split L.arity ha b pz _ hm with hB | hP
  · rcases verifyBlocks_disagree c n j L hxy _ (split_length_le L.arity b pz) 0 s₁ s₂ hv₁ hv₂ hB
      with h | ⟨u, v, huv, hm'⟩
    · exact Or.inl h
    · refine Or.inr ⟨u, v, huv, ?_⟩
      rw [List.zip_append (by rw [l₁, l₂])]
      exact List.mem_append_left _ hm'
  · refine Or.inr ⟨x, y, hxy, ?_⟩
    have hzz : ((split L.arity b pz).2.map Prod.fst).zip ((split L.arity b pz).2.map Prod.snd) =
        (split L.arity b pz).2 := by
      rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
    rw [List.zip_append (by rw [l₁, l₂]), hzz, List.mem_append]
    exact Or.inr hP

/-- All levels. -/
theorem verifyUp_disagree (c : Config α) (n : Nat) :
    ∀ (plan : List (Nat × Level α × Bool)), (∀ e ∈ plan, 0 < e.2.1.arity) →
      ∀ {p₁ p₂ t₁ t₂ : List (Option α)} {ss₁ ss₂ : List (List α)}, p₁.length = p₂.length →
      verifyUp c n plan p₁ ss₁ = some t₁ → verifyUp c n plan p₂ ss₂ = some t₂ →
      Disagree p₁ p₂ →
        (∃ e ∈ plan, CollidesBounded c n e.2.1) ∨ (t₁.length = t₂.length ∧ Disagree t₁ t₂)
  | [], _, p₁, p₂, t₁, t₂, ss₁, ss₂, hlen, h₁, h₂, hd => by
    cases ss₁ <;> cases ss₂ <;> simp [verifyUp] at h₁ h₂
    subst h₁; subst h₂
    exact Or.inr ⟨hlen, hd⟩
  | (j, L, b) :: rest, ha, p₁, p₂, t₁, t₂, ss₁, ss₂, hlen, h₁, h₂, hd => by
    cases ss₁ with
    | nil => simp [verifyUp] at h₁
    | cons s₁ ss₁ =>
    cases ss₂ with
    | nil => simp [verifyUp] at h₂
    | cons s₂ ss₂ =>
    simp only [verifyUp, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨p₁', hs₁, h₁⟩ := h₁
    obtain ⟨p₂', hs₂, h₂⟩ := h₂
    obtain ⟨hlen', hstep⟩ := stepVerify_disagree c n j L b (ha _ List.mem_cons_self) hlen hs₁ hs₂ hd
    rcases hstep with hc | hd'
    · exact Or.inl ⟨_, List.mem_cons_self, hc⟩
    · rcases verifyUp_disagree c n rest (fun e he => ha e (List.mem_cons_of_mem _ he)) hlen' h₁ h₂ hd'
        with ⟨e, he, hc⟩ | h
      · exact Or.inl ⟨e, List.mem_cons_of_mem _ he, hc⟩
      · exact Or.inr h

/-- **Colliding paths, bounded.** z-lean's `ArkMc.colliding_paths` with the
extra conjunct `cs.length ≤ L.arity`. Same hypotheses: two accepting runs of
z-lean's `verify` on one commitment `(cap, n)` and a common position `i` with
different claimed values `x ≠ y`. -/
theorem colliding_paths_bounded [DecidableEq α] (c : Config α) (cap : List α) (n : Nat)
    {qs₁ qs₂ : List Nat} {vs₁ vs₂ : List α} {pf₁ pf₂ : List (List α)}
    (h₁ : verify c cap n qs₁ vs₁ pf₁ = true) (h₂ : verify c cap n qs₂ vs₂ pf₂ = true)
    {i : Nat} {x y : α} (hx : (i, x) ∈ qs₁.zip vs₁) (hy : (i, y) ∈ qs₂.zip vs₂) (hxy : x ≠ y) :
    ∃ L ∈ c.levels, ∃ (j k : Nat) (cs cs' : List α), cs ≠ cs' ∧ cs.length = cs'.length ∧
      cs.length ≤ L.arity ∧
      L.hash (c.sep n j k cs.length) cs = L.hash (c.sep n j k cs.length) cs' := by
  simp only [verify, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h₁ h₂
  obtain ⟨⟨⟨⟨⟨hv, _⟩, hs₁⟩, hr₁⟩, _⟩, hm₁⟩ := h₁
  obtain ⟨⟨⟨⟨⟨_, _⟩, hs₂⟩, _⟩, _⟩, hm₂⟩ := h₂
  have ha : ∀ e ∈ c.plan (c.carry n), 0 < e.2.1.arity := by
    intro e he
    simp only [Config.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    exact hv.1.2 _ (mem_plan he)
  split at hm₁ <;> rename_i t₁ ht₁
  · split at hm₂ <;> rename_i t₂ ht₂
    · rcases verifyUp_disagree c n _ ha (by simp [initial]) ht₁ ht₂
          (initial_disagree hs₁ hs₂ hr₁ hx hy hxy) with ⟨e, he, hc⟩ | ⟨_, hd⟩
      · exact ⟨e.2.1, mem_plan he, hc⟩
      · exact absurd hd (not_disagree_of_capMatches hm₁ hm₂)
    · simp at hm₂
  · simp at hm₁

end ArkMc.bound
