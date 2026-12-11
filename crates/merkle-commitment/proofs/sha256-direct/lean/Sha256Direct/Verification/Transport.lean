import VectorCommitment.Instances.ArkMc.Spec.Tree

/-! # Transport of z-lean's `ArkMc.verify` along a bijection of digests

Internal. A theorem about z-lean's unmodified `ArkMc.verify`
(<https://github.com/z-tech/z-lean>, commit
`9a3b678842b359ad00c875cb9472db87aa11a143`,
`VectorCommitment/Instances/ArkMc/Spec/Tree.lean`): relabelling every digest by
a bijection `e : α ≃ α'` (in the configuration's hashers, the cap, the opened
values and the proof) does not change the verdict. No new specification is
introduced: every statement below is about z-lean's definitions only. -/

namespace ArkMc.transport
open ArkMc

variable {α α' β γ : Type}

/-- `L'` is `L` with every digest carried through `e`. -/
def RelLevel (e : α ≃ α') (L : Level α) (L' : Level α') : Prop :=
  L'.arity = L.arity ∧ ∀ s cs, L'.hash s (cs.map e) = e (L.hash s cs)

/-- `c'` is `c` with every digest carried through `e`. -/
structure Related (e : α ≃ α') (c : Config α) (c' : Config α') : Prop where
  pid : c'.pid = c.pid
  sid : c'.sid = c.sid
  capWidth : c'.capWidth = c.capWidth
  carry : c'.carry = c.carry
  levels : List.Forall₂ (fun (L : Level α) (L' : Level α') => L'.arity = L.arity ∧
      ∀ s cs, L'.hash s (cs.map e) = e (L.hash s cs)) c.levels c'.levels

/-- The hypothesis is satisfiable: every configuration is related to itself by
the identity bijection. -/
example (c : Config α) : Related (Equiv.refl α) c c where
  pid := rfl
  sid := rfl
  capWidth := rfl
  carry := rfl
  levels := by
    induction c.levels with
    | nil => exact List.Forall₂.nil
    | cons L ls ih => exact List.Forall₂.cons ⟨rfl, fun s cs => by simp⟩ ih

/-! ## Blocks -/

theorem chunks_map (f : β → γ) (a : Nat) (xs : List β) :
    chunks a (xs.map f) = (chunks a xs).map (·.map f) := by
  conv_lhs => rw [chunks]
  conv_rhs => rw [chunks]
  by_cases h : 0 < a ∧ xs ≠ []
  · have h' : 0 < a ∧ xs.map f ≠ [] := by simpa using h
    rw [dite_eq_left h, dite_eq_left h', List.map_cons, ← List.map_drop, chunks_map f a (xs.drop a),
      List.map_take]
  · have h' : ¬(0 < a ∧ xs.map f ≠ []) := by simpa using h
    rw [dite_eq_right h, dite_eq_right h']; rfl
termination_by xs.length
decreasing_by
  have := List.length_pos_of_ne_nil h.2
  simp only [List.length_drop]
  omega

theorem split_map (f : β → γ) (a : Nat) (b : Bool) (xs : List β) :
    split a b (xs.map f) = ((split a b xs).1.map (·.map f), (split a b xs).2.map f) := by
  cases b
  · simp only [split, Bool.false_eq_true, ↓reduceIte, chunks_map, List.map_nil]
  · simp only [split, ↓reduceIte, List.length_map]
    rw [← List.map_take, chunks_map, List.map_drop]

/-! ## Plans and validity -/

/-- Related plan entries: same level number and carry bit, related levels. -/
def RelEntry (e : α ≃ α') (x : Nat × Level α × Bool) (y : Nat × Level α' × Bool) : Prop :=
  y.1 = x.1 ∧ RelLevel e x.2.1 y.2.1 ∧ y.2.2 = x.2.2

theorem forall₂_zip (e : α ≃ α') {ls : List (Level α)} {ls' : List (Level α')}
    (h : List.Forall₂ (RelLevel e) ls ls') :
    ∀ (ns : List Nat) (cr : List Bool),
      List.Forall₂ (RelEntry e) (ns.zip (ls.zip cr)) (ns.zip (ls'.zip cr)) := by
  induction h with
  | nil => intro ns cr; simp
  | cons hL _ ih =>
    intro ns cr
    cases ns with
    | nil => simp
    | cons n ns =>
      cases cr with
      | nil => simp
      | cons b cr =>
        simp only [List.zip_cons_cons]
        exact List.Forall₂.cons ⟨rfl, hL, rfl⟩ (ih ns cr)

theorem levels_rel (e : α ≃ α') {c : Config α} {c' : Config α'} (h : Related e c c') :
    List.Forall₂ (RelLevel e) c.levels c'.levels := h.levels

theorem depth_eq (e : α ≃ α') {c : Config α} {c' : Config α'} (h : Related e c c') :
    c'.depth = c.depth := (h.levels.length_eq).symm

theorem plan_rel (e : α ≃ α') {c : Config α} {c' : Config α'} (h : Related e c c')
    (cr : List Bool) : List.Forall₂ (RelEntry e) (c.plan cr) (c'.plan cr) := by
  unfold Config.plan
  rw [depth_eq e h, List.forall₂_reverse_iff]
  exact forall₂_zip e (levels_rel e h) _ _

theorem map_eq_of_forall₂ {R : β → γ → Prop} {δ : Type} (g : β → δ) (g' : γ → δ)
    (hg : ∀ x y, R x y → g' y = g x) {l : List β} {l' : List γ} (h : List.Forall₂ R l l') :
    l'.map g' = l.map g := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp [hg _ _ hxy, ih]

theorem arities_eq (e : α ≃ α') {c : Config α} {c' : Config α'} (h : Related e c c') :
    c'.levels.map Level.arity = c.levels.map Level.arity :=
  map_eq_of_forall₂ _ _ (fun _ _ hr => hr.1) h.levels

theorem topWidth_eq (e : α ≃ α') {c : Config α} {c' : Config α'} (h : Related e c c')
    (n : Nat) : c'.topWidth n = c.topWidth n := by
  have hm := map_eq_of_forall₂ (fun x => (x.2.1.arity, x.2.2)) (fun y => (y.2.1.arity, y.2.2))
    (fun x y (hr : RelEntry e x y) => by rw [hr.2.1.1, hr.2.2]) (plan_rel e h (c.carry n))
  unfold Config.topWidth
  rw [h.carry]
  have k : ∀ {δ : Type} (l : List (Nat × Level δ × Bool)),
      l.foldl (fun w e => nextWidth e.2.1.arity e.2.2 w) n =
        (l.map (fun x => (x.2.1.arity, x.2.2))).foldl (fun w p => nextWidth p.1 p.2 w) n := by
    intro δ l; rw [List.foldl_map]
  rw [k, k, hm]

theorem valid_eq (e : α ≃ α') {c : Config α} {c' : Config α'} (h : Related e c c')
    (n : Nat) : c'.valid n = c.valid n := by
  have ha : c'.levels.all (0 < ·.arity) = c.levels.all (0 < ·.arity) := by
    have k : ∀ {δ : Type} (l : List (Level δ)),
        l.all (0 < ·.arity) = (l.map Level.arity).all (0 < ·) := by
      intro δ l; rw [List.all_map]; rfl
    rw [k, k, arities_eq e h]
  unfold Config.valid
  rw [h.carry, depth_eq e h, ha, topWidth_eq e h, h.capWidth]

theorem sep_eq (e : α ≃ α') {c : Config α} {c' : Config α'} (h : Related e c c') :
    c'.sep = c.sep := by
  funext n j i k
  simp [Config.sep, h.pid, h.sid]

/-! ## Verification steps -/

theorem fill_map (e : α ≃ α') (b : List (Option α)) (s : List α) :
    fill (b.map (Option.map e)) (s.map e) = (fill b s).map (fun r => (r.1.map e, r.2.map e)) := by
  induction b generalizing s with
  | nil => simp [fill]
  | cons x b ih =>
    cases x with
    | some x => simp [fill, ih, Option.map_map, Function.comp_def]
    | none =>
      cases s with
      | nil => simp [fill]
      | cons y s => simp [fill, ih, Option.map_map, Function.comp_def]

theorem verifyBlocks_map (e : α ≃ α') {L : Level α} {L' : Level α'} (hL : RelLevel e L L')
    (sep : Nat → Nat → Sep) (bs : List (List (Option α))) :
    ∀ (i : Nat) (s : List α),
      verifyBlocks L' sep i (bs.map (·.map (Option.map e))) (s.map e) =
        (verifyBlocks L sep i bs s).map (fun t => (t.1.map (Option.map e), t.2.map e)) := by
  induction bs with
  | nil => intro i s; simp [verifyBlocks]
  | cons b bs ih =>
    intro i s
    have hany : (b.map (Option.map e)).any Option.isSome = b.any Option.isSome := by
      simp [List.any_map, Function.comp_def]
    simp only [List.map_cons, verifyBlocks, hany]
    split
    · rw [fill_map]
      cases hf : fill b s with
      | none => simp
      | some r =>
        simp only [Option.map_some, Option.bind_some]
        rw [ih]
        cases verifyBlocks L sep (i + 1) bs r.2 with
        | none => simp
        | some t => simp [List.length_map, hL.2]
    · rw [ih]
      cases verifyBlocks L sep (i + 1) bs s with
      | none => simp
      | some t => simp

theorem stepVerify_map (e : α ≃ α') {L : Level α} {L' : Level α'} (hL : RelLevel e L L')
    (sep : Nat → Nat → Sep) (b : Bool) (p : List (Option α)) (s : List α) :
    stepVerify L' sep b (p.map (Option.map e)) (s.map e) =
      (stepVerify L sep b p s).map (List.map (Option.map e)) := by
  unfold stepVerify
  rw [hL.1, split_map]
  simp only
  rw [verifyBlocks_map e hL]
  cases verifyBlocks L sep 0 (split L.arity b p).1 s with
  | none => simp
  | some r =>
    simp only [Option.map_some, Option.bind_some, List.map_eq_nil_iff]
    split <;> simp

theorem verifyUp_map (e : α ≃ α') {c : Config α} {c' : Config α'} (h : Related e c c') (n : Nat)
    {pl : List (Nat × Level α × Bool)} {pl' : List (Nat × Level α' × Bool)}
    (hp : List.Forall₂ (RelEntry e) pl pl') :
    ∀ (p : List (Option α)) (ss : List (List α)),
      verifyUp c' n pl' (p.map (Option.map e)) (ss.map (·.map e)) =
        (verifyUp c n pl p ss).map (List.map (Option.map e)) := by
  induction hp with
  | nil =>
    intro p ss
    cases ss with
    | nil => simp [verifyUp]
    | cons s ss => simp [verifyUp]
  | @cons x y pl pl' hxy _ ih =>
    intro p ss
    obtain ⟨j, L, b⟩ := x
    obtain ⟨j', L', b'⟩ := y
    obtain ⟨hj, hL, hb⟩ := hxy
    simp only at hj hb hL
    subst hj hb
    cases ss with
    | nil => simp [verifyUp]
    | cons s ss =>
      simp only [List.map_cons, verifyUp]
      rw [sep_eq e h, stepVerify_map e hL]
      cases stepVerify L (c.sep n j') b' p s with
      | none => simp
      | some p' => simp only [Option.map_some, Option.bind_some]; exact ih p' ss

theorem lookup_map (e : α ≃ α') (l : List (Nat × α)) (i : Nat) :
    (l.map (fun q => (q.1, e q.2))).lookup i = (l.lookup i).map e := by
  induction l with
  | nil => simp [List.lookup]
  | cons q l ih =>
    obtain ⟨k, v⟩ := q
    simp only [List.map_cons, List.lookup]
    cases i == k <;> simp [ih]

theorem initial_map (e : α ≃ α') (n : Nat) (qs : List Nat) (vs : List α) :
    initial n qs (vs.map e) = (initial n qs vs).map (Option.map e) := by
  unfold initial
  rw [List.zip_map_right, List.map_map]
  congr 1
  funext i
  exact lookup_map e _ i

theorem capMatches_map [DecidableEq α] [DecidableEq α'] (e : α ≃ α') (top : List (Option α)) (cap : List α) :
    capMatches (top.map (Option.map e)) (cap.map e) = capMatches top cap := by
  unfold capMatches
  rw [List.zip_map, List.all_map, List.length_map, List.length_map]
  congr 2
  funext q
  obtain ⟨o, x⟩ := q
  cases o <;> simp [e.injective.eq_iff]

/-! ## The verdict -/

/-- Relabelling every digest by a bijection does not change z-lean's verdict. -/
theorem verify_map [DecidableEq α] [DecidableEq α'] (e : α ≃ α') (c : Config α) (c' : Config α') (h : Related e c c')
    (cap : List α) (n : Nat) (qs : List Nat) (vs : List α) (pf : List (List α)) :
    verify c' (cap.map e) n qs (vs.map e) (pf.map (·.map e)) = verify c cap n qs vs pf := by
  unfold verify
  rw [valid_eq e h, List.length_map, initial_map, h.carry,
    verifyUp_map e h n (plan_rel e h (c.carry n))]
  cases verifyUp c n (c.plan (c.carry n)) (initial n qs vs) pf with
  | none => rfl
  | some top => simp only [Option.map_some]; rw [capMatches_map]

end ArkMc.transport
