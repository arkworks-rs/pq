import Merkle.Spec

/-!
# The minimum-hash placement is optimal

A placement decides, at every layer, whether the leftover arrivals are closed
into one padded vertex or promoted unhashed to the layer above. This file
defines the cost of a placement, the dynamic program `best`, and the placement
`plan` it selects, and proves:

* `best_le`: no valid placement costs less than `best`;
* `plan_cost`: the placement `plan` is valid and costs exactly `best`;
* `optimal`: hence `plan` costs no more than any valid placement;
* `cost_eq_hashes`: the cost is the weighted number of hashed vertices of the
  shape in `Merkle.Spec`, and a valid placement's top width fits the cap.

Layers are numbered from the top; `fuel` counts the layers `fuel - 1, …, 0`
still to run, as in `Params.topWidth`.
-/

namespace Merkle.Placement

/-- What a placement may depend on. -/
structure Cfg where
  /-- Arity of each layer. -/
  arity : Nat → Nat
  /-- Whether the leftovers of a layer may be promoted unchanged. -/
  allowed : Nat → Bool
  /-- Cost of one hash evaluation at a layer. -/
  weight : Nat → Nat
  /-- Maximum number of digests in the cap. -/
  capWidth : Nat

variable (G : Cfg)

/-- Vertices of a layer that closes: full blocks, plus one for a leftover block. -/
def closeV (j w : Nat) : Nat := w / G.arity j + (if 0 < w % G.arity j then 1 else 0)

/-- Arrival width of the layer above after promoting the leftovers. -/
def carryNext (j w : Nat) : Nat := w / G.arity j + w % G.arity j

/-- Promotion is possible: there are leftovers, this is not the top layer, and
the layer above accepts them. -/
def canCarry (j w : Nat) : Bool :=
  decide (0 < w % G.arity j) && decide (j ≠ 0) && G.allowed j

/-- Weighted hash evaluations of the placement `c`, or `none` if it is invalid:
a promotion that is not possible, or more top digests than the cap holds.
A carry flag at a layer without leftovers has no effect. -/
def cost (c : Nat → Bool) : Nat → Nat → Option Nat
  | 0, w => if w ≤ G.capWidth then some 0 else none
  | j + 1, w =>
    if (c j && decide (0 < w % G.arity j)) = true then
      if canCarry G j w = true then
        (cost c j (carryNext G j w)).map (· + G.weight j * (w / G.arity j))
      else none
    else (cost c j (closeV G j w)).map (· + G.weight j * closeV G j w)

/-- The cheaper of two optional costs. -/
def optMin : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- The dynamic program: cheapest cost of the remaining layers on `w` arrivals. -/
def best : Nat → Nat → Option Nat
  | 0, w => if w ≤ G.capWidth then some 0 else none
  | j + 1, w =>
    optMin ((best j (closeV G j w)).map (· + G.weight j * closeV G j w))
      (if canCarry G j w = true then
        (best j (carryNext G j w)).map (· + G.weight j * (w / G.arity j))
      else none)

/-- Cheapest cost when layer `j` closes. -/
def closeOpt (j w : Nat) : Option Nat :=
  (best G j (closeV G j w)).map (· + G.weight j * closeV G j w)

/-- Cheapest cost when layer `j` promotes. -/
def carryOpt (j w : Nat) : Option Nat :=
  if canCarry G j w = true then
    (best G j (carryNext G j w)).map (· + G.weight j * (w / G.arity j))
  else none

theorem best_succ (j w : Nat) : best G (j + 1) w = optMin (closeOpt G j w) (carryOpt G j w) := rfl

/-- Promote only when strictly cheaper than closing: ties go to closing. -/
def prefersCarry : Option Nat → Option Nat → Bool
  | some a, some b => decide (b < a)
  | none, some _ => true
  | _, _ => false

/-- The placement the dynamic program selects, as a carry flag per layer. -/
def plan : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | j + 1, w, i =>
    if i = j then prefersCarry (closeOpt G j w) (carryOpt G j w)
    else
      plan j
        (if prefersCarry (closeOpt G j w) (carryOpt G j w) = true then carryNext G j w
          else closeV G j w) i

/-! ## Lower bound -/

theorem optMin_right (x : Option Nat) (b : Nat) : ∃ m, optMin x (some b) = some m ∧ m ≤ b := by
  cases x with
  | none => exact ⟨b, rfl, Nat.le_refl b⟩
  | some a => exact ⟨min a b, rfl, Nat.min_le_right a b⟩

theorem optMin_left (a : Nat) (y : Option Nat) : ∃ m, optMin (some a) y = some m ∧ m ≤ a := by
  cases y with
  | none => exact ⟨a, rfl, Nat.le_refl a⟩
  | some b => exact ⟨min a b, rfl, Nat.min_le_left a b⟩

/-- **Lower bound.** Every valid placement costs at least `best`. -/
theorem best_le (c : Nat → Bool) (fuel w k : Nat) (h : cost G c fuel w = some k) :
    ∃ b, best G fuel w = some b ∧ b ≤ k := by
  induction fuel generalizing w k with
  | zero => exact ⟨k, h, Nat.le_refl k⟩
  | succ j ih =>
    rw [best_succ]
    unfold cost at h
    split at h
    · split at h
      · rename_i hcan
        cases hc : cost G c j (carryNext G j w) with
        | none => simp [hc] at h
        | some k' =>
          simp [hc] at h
          obtain ⟨b', hb', hle⟩ := ih (carryNext G j w) k' hc
          have hY : carryOpt G j w = some (b' + G.weight j * (w / G.arity j)) := by
            simp [carryOpt, hcan, hb']
          obtain ⟨m, hm, hmle⟩ := optMin_right (closeOpt G j w) (b' + G.weight j * (w / G.arity j))
          rw [hY]
          exact ⟨m, hm, by omega⟩
      · cases h
    · cases hc : cost G c j (closeV G j w) with
      | none => simp [hc] at h
      | some k' =>
        simp [hc] at h
        obtain ⟨b', hb', hle⟩ := ih (closeV G j w) k' hc
        have hX : closeOpt G j w = some (b' + G.weight j * closeV G j w) := by
          simp [closeOpt, hb']
        obtain ⟨m, hm, hmle⟩ := optMin_left (b' + G.weight j * closeV G j w) (carryOpt G j w)
        rw [hX]
        exact ⟨m, hm, by omega⟩

/-! ## The selected placement attains the bound -/

/-- The cost of the remaining layers only reads the flags of those layers. -/
theorem cost_congr (c c' : Nat → Bool) (fuel w : Nat) (h : ∀ i, i < fuel → c i = c' i) :
    cost G c fuel w = cost G c' fuel w := by
  induction fuel generalizing w with
  | zero => rfl
  | succ j ih =>
    have hj := h j (Nat.lt_succ_self j)
    have ih' := fun w => ih w (fun i hi => h i (Nat.lt_succ_of_lt hi))
    unfold cost
    rw [hj, ih', ih']

theorem plan_self (j w : Nat) :
    plan G (j + 1) w j = prefersCarry (closeOpt G j w) (carryOpt G j w) := by
  simp [plan]

theorem plan_below (j w i : Nat) (hi : i < j) :
    plan G (j + 1) w i =
      plan G j
        (if prefersCarry (closeOpt G j w) (carryOpt G j w) = true then carryNext G j w
          else closeV G j w) i := by
  have : i ≠ j := Nat.ne_of_lt hi
  simp [plan, this]

theorem carryOpt_some (j w y : Nat) (h : carryOpt G j w = some y) :
    canCarry G j w = true ∧
      ∃ y₀, best G j (carryNext G j w) = some y₀ ∧ y = y₀ + G.weight j * (w / G.arity j) := by
  unfold carryOpt at h
  split at h
  · rename_i hcan
    refine ⟨hcan, ?_⟩
    cases hb : best G j (carryNext G j w) with
    | none => simp [hb] at h
    | some y₀ => simp [hb] at h; exact ⟨y₀, rfl, h.symm⟩
  · cases h

theorem closeOpt_some (j w a : Nat) (h : closeOpt G j w = some a) :
    ∃ a₀, best G j (closeV G j w) = some a₀ ∧ a = a₀ + G.weight j * closeV G j w := by
  unfold closeOpt at h
  cases hb : best G j (closeV G j w) with
  | none => simp [hb] at h
  | some a₀ => simp [hb] at h; exact ⟨a₀, rfl, h.symm⟩

theorem canCarry_rem (j w : Nat) (h : canCarry G j w = true) : 0 < w % G.arity j := by
  unfold canCarry at h
  simp at h
  exact h.1.1

/-- Cost of `plan` when it promotes at layer `j`. -/
theorem plan_cost_carry (j w y : Nat)
    (ih : ∀ w b, best G j w = some b → cost G (plan G j w) j w = some b)
    (hp : prefersCarry (closeOpt G j w) (carryOpt G j w) = true)
    (hY : carryOpt G j w = some y) : cost G (plan G (j + 1) w) (j + 1) w = some y := by
  obtain ⟨hcan, y₀, hy₀, rfl⟩ := carryOpt_some G j w y hY
  have hrem := canCarry_rem G j w hcan
  unfold cost
  rw [plan_self, hp]
  simp only [Bool.true_and, decide_eq_true_eq, hrem, ite_true, hcan]
  rw [cost_congr G (plan G (j + 1) w) (plan G j (carryNext G j w)) j (carryNext G j w)
    (fun i hi => by rw [plan_below G j w i hi, hp]; simp)]
  rw [ih _ _ hy₀]
  rfl

/-- Cost of `plan` when it closes at layer `j`. -/
theorem plan_cost_close (j w a : Nat)
    (ih : ∀ w b, best G j w = some b → cost G (plan G j w) j w = some b)
    (hp : prefersCarry (closeOpt G j w) (carryOpt G j w) = false)
    (hX : closeOpt G j w = some a) : cost G (plan G (j + 1) w) (j + 1) w = some a := by
  obtain ⟨a₀, ha₀, rfl⟩ := closeOpt_some G j w a hX
  unfold cost
  rw [plan_self, hp]
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  rw [cost_congr G (plan G (j + 1) w) (plan G j (closeV G j w)) j (closeV G j w)
    (fun i hi => by rw [plan_below G j w i hi, hp]; simp)]
  rw [ih _ _ ha₀]
  rfl

/-- **Attainment.** When some placement is valid, `plan` is valid and costs `best`. -/
theorem plan_cost (fuel w b : Nat) (h : best G fuel w = some b) :
    cost G (plan G fuel w) fuel w = some b := by
  induction fuel generalizing w b with
  | zero => exact h
  | succ j ih =>
    rw [best_succ] at h
    cases hX : closeOpt G j w with
    | none =>
      cases hY : carryOpt G j w with
      | none => rw [hX, hY] at h; cases h
      | some y =>
        rw [hX, hY] at h
        have hb : y = b := by simpa [optMin] using h
        subst hb
        exact plan_cost_carry G j w y ih (by rw [hX, hY]; rfl) hY
    | some a =>
      cases hY : carryOpt G j w with
      | none =>
        rw [hX, hY] at h
        have hb : a = b := by simpa [optMin] using h
        subst hb
        exact plan_cost_close G j w a ih (by rw [hX, hY]; rfl) hX
      | some y =>
        rw [hX, hY] at h
        have hb : min a y = b := by simpa [optMin] using h
        by_cases hlt : y < a
        · have : y = b := by omega
          subst this
          exact plan_cost_carry G j w y ih (by rw [hX, hY]; simp [prefersCarry, hlt]) hY
        · have : a = b := by omega
          subst this
          exact plan_cost_close G j w a ih (by rw [hX, hY]; simp [prefersCarry, hlt]) hX

/-- **Optimality.** If any placement `c` is valid for `n` symbols under `depth`
layers, the selected placement is valid and costs no more than `c`. -/
theorem optimal (c : Nat → Bool) (depth n k : Nat) (h : cost G c depth n = some k) :
    ∃ b, cost G (plan G depth n) depth n = some b ∧ b ≤ k := by
  obtain ⟨b, hb, hle⟩ := best_le G c depth n k h
  exact ⟨b, plan_cost G depth n b hb, hle⟩

/-- If the dynamic program finds nothing, no placement is valid. -/
theorem none_valid (c : Nat → Bool) (depth n : Nat) (h : best G depth n = none) :
    cost G c depth n = none := by
  cases hc : cost G c depth n with
  | none => rfl
  | some k =>
    obtain ⟨b, hb, _⟩ := best_le G c depth n k hc
    rw [h] at hb; cases hb

/-! ## The cost is the hash count of the specified shape -/

/-- Weighted number of hashed vertices of the shape of `Merkle.Spec`. -/
def hashes {α : Type} (P : Params α) (weight : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, w => hashes P weight j (P.nextWidth j w) + weight j * P.vertices j w

/-- A valid placement's cost is the weighted hash count of the shape that
`Merkle.Spec` assigns to it, and its top width fits the cap. -/
theorem cost_eq_hashes {α : Type} (P : Params α) (c : Nat → Bool) (hc : P.carry = c)
    (ha : P.arity = G.arity) (fuel w k : Nat) (h : cost G c fuel w = some k) :
    k = hashes P G.weight fuel w ∧ P.topWidth fuel w ≤ G.capWidth := by
  induction fuel generalizing w k with
  | zero =>
    unfold cost at h
    split at h
    · rename_i hle
      cases h
      exact ⟨rfl, hle⟩
    · cases h
  | succ j ih =>
    unfold cost at h
    by_cases hr : 0 < w % G.arity j
    · cases hcj : c j with
      | true =>
        simp only [hcj, Bool.true_and, decide_eq_true_eq, hr, ite_true] at h
        split at h
        · cases hk : cost G c j (carryNext G j w) with
          | none => simp [hk] at h
          | some k' =>
            simp [hk] at h
            have hv : P.vertices j w = w / G.arity j := by
              simp [Params.vertices, Params.closes, Params.rem, Params.full, ha, hc, hcj]
            have hn : P.nextWidth j w = carryNext G j w := by
              simp [Params.nextWidth, hv, Params.rem, ha, hc, hcj, carryNext]
            obtain ⟨e, t⟩ := ih (carryNext G j w) k' hk
            refine ⟨?_, ?_⟩
            · simp only [hashes, hn, hv]; omega
            · simpa [Params.topWidth, hn] using t
        · cases h
      | false =>
        simp only [hcj, Bool.false_and, Bool.false_eq_true, ite_false] at h
        cases hk : cost G c j (closeV G j w) with
        | none => simp [hk] at h
        | some k' =>
          simp [hk] at h
          have hv : P.vertices j w = closeV G j w := by
            simp [Params.vertices, Params.closes, Params.rem, Params.full, ha, hc, hcj, hr, closeV]
          have hn : P.nextWidth j w = closeV G j w := by
            simp [Params.nextWidth, hv, hc, hcj]
          obtain ⟨e, t⟩ := ih (closeV G j w) k' hk
          refine ⟨?_, ?_⟩
          · simp only [hashes, hn, hv]; omega
          · simpa [Params.topWidth, hn] using t
    · have hr0 : w % G.arity j = 0 := by omega
      simp only [hr, decide_false, Bool.and_false, Bool.false_eq_true, ite_false] at h
      cases hk : cost G c j (closeV G j w) with
      | none => simp [hk] at h
      | some k' =>
        simp [hk] at h
        have hv : P.vertices j w = closeV G j w := by
          simp [Params.vertices, Params.closes, Params.rem, Params.full, ha, hr0, closeV]
        have hn : P.nextWidth j w = closeV G j w := by
          simp [Params.nextWidth, hv, Params.rem, ha, hr0]
        obtain ⟨e, t⟩ := ih (closeV G j w) k' hk
        refine ⟨?_, ?_⟩
        · simp only [hashes, hn, hv]; omega
        · simpa [Params.topWidth, hn] using t

/-! ## The document's examples -/

/-- Arities `(2, 2, 2, 5)` from the top; promotion allowed below the top. -/
def mixed : Cfg :=
  { arity := fun j => if j = 3 then 5 else 2, allowed := fun j => j != 0,
    weight := fun _ => 1, capWidth := 1 }

/-- Ten binary layers. -/
def binary : Cfg :=
  { arity := fun _ => 2, allowed := fun j => j != 0, weight := fun _ => 1, capWidth := 1 }

#guard cost mixed (fun _ => false) 4 19 = some 8
#guard cost mixed (fun j => j == 2 || j == 3) 4 19 = some 9
#guard best mixed 4 19 = some 8
#guard cost binary (fun _ => false) 10 513 = some 521
#guard best binary 10 513 = some 512
#guard cost binary (plan binary 10 513) 10 513 = some 512
#guard best binary 10 1025 = none

end Merkle.Placement
