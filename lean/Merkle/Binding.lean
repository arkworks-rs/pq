import Merkle.Spec

/-!
# Position binding

Two accepted openings of one commitment `(cap, n)` that disagree on the value
at some index yield an explicit collision of the layer hash: two different
child lists of the same length hashed under the same separator `(j, i, k)`.
-/

namespace Merkle

/-! ## Association-list facts -/

theorem lookup_map_self {β : Type} (g : Nat → β) (l : List Nat) (i : Nat) (h : i ∈ l) :
    (l.map fun i => (i, g i)).lookup i = some (g i) := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    by_cases hia : i = a
    · subst hia; simp [List.lookup]
    · have : i ∈ t := by
        cases h with
        | head => exact absurd rfl hia
        | tail _ h => exact h
      have hbeq : (i == a) = false := by simpa using hia
      simp [List.lookup, hbeq, ih this]

theorem lookup_map_none {β : Type} (g : Nat → β) (l : List Nat) (k : Nat) (h : ∀ x ∈ l, x ≠ k) :
    (l.map fun i => (i, g i)).lookup k = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hka : (k == a) = false := by
      have := h a (by simp)
      simpa using fun e => this e.symm
    simp [List.lookup, hka]
    intro x hx e
    exact h x (List.mem_cons_of_mem _ hx) e.symm

theorem lookup_append_left {β : Type} (l₁ l₂ : List (Nat × β)) (k : Nat) (v : β)
    (h : l₁.lookup k = some v) : (l₁ ++ l₂).lookup k = some v := by
  induction l₁ with
  | nil => cases h
  | cons a t ih =>
    obtain ⟨q, y⟩ := a
    by_cases hkq : (k == q) = true
    · simp [List.lookup, hkq] at h ⊢; exact h
    · have hkq' : (k == q) = false := by simpa using hkq
      simp [List.lookup, hkq'] at h ⊢; exact ih h

theorem lookup_append_right {β : Type} (l₁ l₂ : List (Nat × β)) (k : Nat)
    (h : l₁.lookup k = none) : (l₁ ++ l₂).lookup k = l₂.lookup k := by
  induction l₁ with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨q, y⟩ := a
    by_cases hkq : (k == q) = true
    · simp [List.lookup, hkq] at h
    · have hkq' : (k == q) = false := by simpa using hkq
      simp only [List.cons_append, List.lookup, hkq'] at h ⊢; exact ih h

theorem mem_of_lookup {β : Type} (l : List (Nat × β)) (k : Nat) (v : β)
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    obtain ⟨q, y⟩ := a
    by_cases hkq : (k == q) = true
    · simp [List.lookup, hkq] at h
      have : k = q := by simpa using hkq
      subst this; subst h; simp
    · have hkq' : (k == q) = false := by simpa using hkq
      simp [List.lookup, hkq'] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Promotion preserves the value recorded at a leftover position. -/
theorem lookup_carried {β : Type} (c v : Nat) (l : List (Nat × β)) (p : Nat) (x : β)
    (hp : c ≤ p) (h : l.lookup p = some x) :
    (l.filterMap fun e => if c ≤ e.1 then some (v + (e.1 - c), e.2) else none).lookup
      (v + (p - c)) = some x := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    obtain ⟨q, y⟩ := a
    by_cases hpq : p = q
    · subst hpq
      simp [List.lookup] at h
      simp [List.filterMap, hp, List.lookup, h]
    · have hbeq : (p == q) = false := by simpa using hpq
      simp [List.lookup, hbeq] at h
      by_cases hcq : c ≤ q
      · have hkey : (v + (p - c) == v + (q - c)) = false := by
          simp; omega
        simp [List.filterMap, hcq, List.lookup, hkey]
        exact ih h
      · simp [List.filterMap, hcq]
        exact ih h

/-- Two knowledge maps disagree at a position below `w`. -/
def Disagree {α : Type} (w : Nat) (K₁ K₂ : List (Nat × α)) : Prop :=
  ∃ p x x', p < w ∧ K₁.lookup p = some x ∧ K₂.lookup p = some x' ∧ x ≠ x'

namespace Params

variable {α : Type} (P : Params α)

/-- A collision of the layer hash under one separator. -/
def Collision : Prop :=
  ∃ j i k, ∃ cs cs' : List α, cs.length = cs'.length ∧ cs ≠ cs' ∧ P.hash j i k cs = P.hash j i k cs'


theorem touched_of_lookup (j w : Nat) (K : List (Nat × α)) (p : Nat) (x : α)
    (h : K.lookup p = some x) (hv : p / P.arity j < P.vertices j w) :
    p / P.arity j ∈ P.touched j w (K.map (·.1)) := by
  unfold touched
  rw [List.mem_eraseDups]
  rw [List.mem_filter]
  refine ⟨?_, by simpa using hv⟩
  rw [List.mem_map]
  refine ⟨p, ?_, rfl⟩
  rw [List.mem_map]
  exact ⟨(p, x), mem_of_lookup K p x h, rfl⟩

theorem touched_lt (j w : Nat) (pos : List Nat) (i : Nat) (h : i ∈ P.touched j w pos) :
    i < P.vertices j w := by
  unfold touched at h
  rw [List.mem_eraseDups, List.mem_filter] at h
  simpa using h.2

variable [Inhabited α]

/-- The label the checker computes for a touched vertex. -/
theorem verifyStep_digest (j w : Nat) (K K' : List (Nat × α)) (row : List α)
    (h : P.verifyStep j w K row = some K') (i : Nat)
    (hi : i ∈ P.touched j w (K.map (·.1))) :
    ∃ all : List (Nat × α), (∀ p x, K.lookup p = some x → all.lookup p = some x) ∧
      K'.lookup i = some (P.hash j i (P.childCount j w i)
        ((P.childPositions j w i).map fun p => (all.lookup p).getD default)) := by
  unfold verifyStep at h
  split at h
  · cases h
  · injection h with h
    subst h
    refine ⟨K ++ (P.needed j w (K.map (·.1))).zip row, ?_, ?_⟩
    · intro p x hx; exact lookup_append_left _ _ _ _ hx
    · apply lookup_append_left
      unfold stepDigests
      exact lookup_map_self (fun i => P.hash j i (P.childCount j w i)
        ((P.childPositions j w i).map fun p =>
          ((K ++ (P.needed j w (K.map (·.1))).zip row).lookup p).getD default)) _ i hi

/-- A known promoted leftover is known, unchanged, at the next layer. -/
theorem verifyStep_carried (j w : Nat) (K K' : List (Nat × α)) (row : List α)
    (h : P.verifyStep j w K row = some K') (hc : P.carry j = true) (p : Nat) (x : α)
    (hp : P.full j w * P.arity j ≤ p) (hx : K.lookup p = some x) :
    K'.lookup (P.vertices j w + (p - P.full j w * P.arity j)) = some x := by
  unfold verifyStep at h
  split at h
  · cases h
  · injection h with h
    subst h
    rw [lookup_append_right]
    · unfold stepCarried
      rw [if_pos hc]
      exact lookup_carried _ _ K p x hp hx
    · unfold stepDigests
      apply lookup_map_none
      intro i hi
      have := P.touched_lt j w _ i hi
      omega

/-- One layer preserves disagreement, or exhibits a collision. -/
theorem step_disagree (j w : Nat) (ha : 0 < P.arity j)
    (K₁ K₂ K₁' K₂' : List (Nat × α)) (r₁ r₂ : List α)
    (h₁ : P.verifyStep j w K₁ r₁ = some K₁') (h₂ : P.verifyStep j w K₂ r₂ = some K₂')
    (hd : Disagree w K₁ K₂) : P.Collision ∨ Disagree (P.nextWidth j w) K₁' K₂' := by
  obtain ⟨p, x, x', hpw, hx, hx', hne⟩ := hd
  have hdm : P.arity j * (p / P.arity j) + p % P.arity j = p := Nat.div_add_mod p (P.arity j)
  have hmod : p % P.arity j < P.arity j := Nat.mod_lt _ ha
  have hwdm : P.arity j * (w / P.arity j) + w % P.arity j = w := Nat.div_add_mod w (P.arity j)
  have hwmod : w % P.arity j < P.arity j := Nat.mod_lt _ ha
  have hle : p / P.arity j ≤ w / P.arity j := Nat.div_le_div_right (Nat.le_of_lt hpw)
  by_cases hv : p / P.arity j < P.vertices j w
  · -- the position is a child of a hashed vertex
    have t₁ := P.touched_of_lookup j w K₁ p x hx hv
    have t₂ := P.touched_of_lookup j w K₂ p x' hx' hv
    obtain ⟨all₁, hall₁, hd₁⟩ := P.verifyStep_digest j w K₁ K₁' r₁ h₁ _ t₁
    obtain ⟨all₂, hall₂, hd₂⟩ := P.verifyStep_digest j w K₂ K₂' r₂ h₂ _ t₂
    have hcomm : p / P.arity j * P.arity j = P.arity j * (p / P.arity j) := Nat.mul_comm _ _
    have hcount : p % P.arity j < P.childCount j w (p / P.arity j) := by
      unfold childCount
      rw [Nat.lt_min]
      exact ⟨hmod, by omega⟩
    have hpos : p / P.arity j * P.arity j + p % P.arity j = p := by omega
    have hcs : (P.childPositions j w (p / P.arity j)).map (fun q => (all₁.lookup q).getD default)
        ≠ (P.childPositions j w (p / P.arity j)).map (fun q => (all₂.lookup q).getD default) := by
      intro heq
      have := congrArg (fun l => l[p % P.arity j]?) heq
      simp [childPositions, List.getElem?_map, List.getElem?_range hcount, hpos,
        hall₁ p x hx, hall₂ p x' hx'] at this
      exact hne this
    by_cases hh : P.hash j (p / P.arity j) (P.childCount j w (p / P.arity j))
          ((P.childPositions j w (p / P.arity j)).map fun q => (all₁.lookup q).getD default)
        = P.hash j (p / P.arity j) (P.childCount j w (p / P.arity j))
          ((P.childPositions j w (p / P.arity j)).map fun q => (all₂.lookup q).getD default)
    · exact Or.inl ⟨j, _, _, _, _, by simp, hcs, hh⟩
    · refine Or.inr ⟨p / P.arity j, _, _, ?_, hd₁, hd₂, hh⟩
      unfold nextWidth; omega
  · -- the position is a promoted leftover
    have hfull : p / P.arity j = P.full j w := by
      unfold vertices at hv; unfold full
      split at hv <;> (unfold full at hv; omega)
    have hcl : P.closes j w = false := by
      unfold vertices at hv
      cases hcl : P.closes j w
      · rfl
      · rw [hcl] at hv; simp at hv; unfold full at hv hfull; omega
    have hvert : P.vertices j w = P.full j w := by unfold vertices; simp [hcl]
    have hge : P.full j w * P.arity j ≤ p := by
      rw [← hfull, Nat.mul_comm]; omega
    have hrem : 0 < P.rem j w := by
      unfold rem; unfold full at hfull hge
      rw [Nat.mul_comm] at hge; omega
    have hc : P.carry j = true := by
      unfold closes at hcl
      cases hc : P.carry j
      · simp [hc, hrem] at hcl
      · rfl
    refine Or.inr ⟨P.vertices j w + (p - P.full j w * P.arity j), x, x', ?_,
      P.verifyStep_carried j w K₁ K₁' r₁ h₁ hc p x hge hx,
      P.verifyStep_carried j w K₂ K₂' r₂ h₂ hc p x' hge hx', hne⟩
    unfold nextWidth
    rw [if_pos hc]
    have hm := Nat.mul_comm (P.arity j) (w / P.arity j)
    simp only [rem, full] at hge ⊢
    omega

/-- Running the remaining layers preserves disagreement, or exhibits a collision. -/
theorem run_disagree (fuel w : Nat) (ha : ∀ j, j < fuel → 0 < P.arity j)
    (K₁ K₂ T₁ T₂ : List (Nat × α)) (π₁ π₂ : List (List α))
    (h₁ : P.run fuel w K₁ π₁ = some T₁) (h₂ : P.run fuel w K₂ π₂ = some T₂)
    (hd : Disagree w K₁ K₂) : P.Collision ∨ Disagree (P.topWidth fuel w) T₁ T₂ := by
  induction fuel generalizing w K₁ K₂ π₁ π₂ with
  | zero =>
    cases π₁ <;> cases π₂ <;> simp [run] at h₁ h₂
    subst h₁; subst h₂
    exact Or.inr hd
  | succ j ih =>
    cases π₁ with
    | nil => simp [run] at h₁
    | cons r₁ π₁ =>
      cases π₂ with
      | nil => simp [run] at h₂
      | cons r₂ π₂ =>
        simp only [run] at h₁ h₂
        cases hs₁ : P.verifyStep j w K₁ r₁ with
        | none => simp [hs₁] at h₁
        | some K₁' =>
          cases hs₂ : P.verifyStep j w K₂ r₂ with
          | none => simp [hs₂] at h₂
          | some K₂' =>
            simp only [hs₁] at h₁
            simp only [hs₂] at h₂
            rcases P.step_disagree j w (ha j (Nat.lt_succ_self j)) K₁ K₂ K₁' K₂' r₁ r₂ hs₁ hs₂ hd with
              hcol | hd'
            · exact Or.inl hcol
            · exact ih (P.nextWidth j w) (fun i hi => ha i (Nat.lt_succ_of_lt hi))
                K₁' K₂' π₁ π₂ h₁ h₂ hd'

/-- **Position binding.** If the checker accepts two openings of the same
commitment `(cap, n)` and they assign different values to some index, then the
layer hash has a collision under a single separator. -/
theorem binding [DecidableEq α] (ha : ∀ j, j < P.depth → 0 < P.arity j)
    (cap : List α) (n : Nat) (o₁ o₂ : List (Nat × α)) (π₁ π₂ : List (List α))
    (h₁ : P.verify cap n o₁ π₁ = true) (h₂ : P.verify cap n o₂ π₂ = true)
    (p : Nat) (x x' : α) (hx : o₁.lookup p = some x) (hx' : o₂.lookup p = some x')
    (hne : x ≠ x') : P.Collision := by
  unfold verify at h₁ h₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
  obtain ⟨⟨⟨⟨⟨_, hin₁⟩, _⟩, _⟩, _⟩, hrun₁⟩ := h₁
  obtain ⟨_, hrun₂⟩ := h₂
  have hpn : p < n := by
    have := mem_of_lookup o₁ p x hx
    rw [List.all_eq_true] at hin₁
    simpa using hin₁ _ this
  cases hr₁ : P.run P.depth n o₁ π₁ with
  | none => simp [hr₁] at hrun₁
  | some T₁ =>
    cases hr₂ : P.run P.depth n o₂ π₂ with
    | none => simp [hr₂] at hrun₂
    | some T₂ =>
      simp only [hr₁] at hrun₁
      simp only [hr₂] at hrun₂
      rcases P.run_disagree P.depth n ha o₁ o₂ T₁ T₂ π₁ π₂ hr₁ hr₂ ⟨p, x, x', hpn, hx, hx', hne⟩ with
        hcol | ⟨q, y, y', _, hy, hy', hyne⟩
      · exact hcol
      · rw [List.all_eq_true] at hrun₁ hrun₂
        have e₁ := hrun₁ _ (mem_of_lookup T₁ q y hy)
        have e₂ := hrun₂ _ (mem_of_lookup T₂ q y' hy')
        simp only [decide_eq_true_eq] at e₁ e₂
        rw [e₁] at e₂
        exact absurd (Option.some.inj e₂) hyne

end Params

end Merkle
