import ScVerifier.Verification.ProverModel
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The extracted `Vsbw` with `Product`

`VsbwInv s o n j pending gs M` says the Rust prover state `s` has bound `j`
of its `n` variables and holds the tables `gs` (as functions, zero past the
end, of logical size `2^(n-j)`), with the composition `Product` of their
number and the rule `M`. `new`, `bind` and `finish` are specified here, `message` in
`VsbwMessage.lean`. -/

namespace ark_sc.refine

open Polynomial

variable {F : Type} [Field F]

/-- The composition instance of `Product`. -/
abbrev prodInst (inst : ark_interop.FieldElement F) : Composition composition.Product F :=
  composition.Product.Insts.Ark_scComposition inst.RingElementInst

/-- The state of the prover after binding `j` of `n` variables. -/
structure VsbwInv (s : vsbw.Vsbw F composition.Product) (o : Order) (n j : ℕ) (pending : Bool)
    (gs : List (ℕ → F)) (rule : round.Round F) (M : RoundModel F) : Prop where
  num_vars : s.num_vars.val = n
  bound : s.bound.val = j
  le : j ≤ n
  /-- `half` shifts `1usize` by up to `n − 1`. -/
  n_lt : n < System.Platform.numBits
  order : s.order = o
  pending_eq : s.pending = pending
  rule_eq : s.rule = rule
  represents : Represents rule M
  boolean : M.domain = [] ∧ M.eq = none
  arity : s.comp.arity.val = gs.length
  arity_pos : 1 ≤ gs.length ∧ gs.length ≤ 32
  degree : M.n = gs.length + 1
  tables_len : s.tables.val.length = gs.length
  tables : ∀ t (h : t < gs.length), tab (s.tables.val[t]'(by omega)).val = gs[t]
  short : ∀ t (h : t < gs.length), (s.tables.val[t]'(by omega)).val.length ≤ 2 ^ (n - j)
  lo : s.lo.val.length = gs.length
  hi : s.hi.val.length = gs.length
  acc : s.acc.val.length = gs.length + 1

/-! ## Helpers -/

theorem vs_at_eq (inst : ark_interop.FieldElement F) (hf : FieldLawful inst) (s : Slice F)
    (i : Std.Usize) : vsbw.at inst s i = ok (tab s.val i) := by
  unfold vsbw.at
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
  split
  · rename_i h
    have h' : i.val < s.val.length := by scalar_tac
    simp [Slice.index_usize, tab, h']
  · rename_i h
    have h' : ¬ i.val < s.val.length := by scalar_tac
    rw [hf.ring.zero]
    simp [tab, h']

/-- The live pairs, as `live_pairs` computes them. -/
def vs_live (o : Order) (len half : ℕ) : ℕ :=
  match o with
  | .LowFirst => min ((len + 1) / 2) half
  | .HighFirst => min len half

omit [Field F] in
theorem vs_live_pairs_eq (o : Order) (len half : Std.Usize) :
    vsbw.live_pairs o len half ⦃ r => r.val = vs_live o len.val half.val ⦄ := by
  unfold vsbw.live_pairs
  cases o
  · simp only [core.num.Usize.div_ceil]
    step as ⟨ d, hd ⟩
    step as ⟨ m, hm ⟩
    by_cases hx : m > 0#usize
    · simp only [hx, ↓reduceIte]
      step as ⟨ d1, hd1 ⟩
      split <;> simp [WP.spec_ok, vs_live] <;> scalar_tac
    · simp only [hx, ↓reduceIte, bind_ok]
      split <;> simp [WP.spec_ok, vs_live] <;> scalar_tac
  · simp only [bind_ok]
    split <;> simp [WP.spec_ok, vs_live] <;> scalar_tac

omit [Field F] in
theorem vs_pair_spec (o : Order) (k half : Std.Usize) (h1 : 2 * k.val + 1 ≤ Std.Usize.max)
    (h2 : k.val + half.val ≤ Std.Usize.max) :
    vsbw.pair o k half ⦃ p => p.1.val = (pairIdx o k.val half.val).1 ∧
      p.2.val = (pairIdx o k.val half.val).2 ⦄ := by
  unfold vsbw.pair
  cases o
  · step*
    simp [pairIdx]; scalar_tac
  · step*
    simp [pairIdx]; scalar_tac


/-- The value `fold` writes at pair `k`. -/
def vs_foldVal (o : Order) (half : ℕ) (r : F) (g : ℕ → F) (k : ℕ) : F :=
  g (pairIdx o k half).1 + r * (g (pairIdx o k half).2 - g (pairIdx o k half).1)

omit [Field F] in
theorem vs_pairIdx_ge (o : Order) (k half : ℕ) :
    k ≤ (pairIdx o k half).1 ∧ k ≤ (pairIdx o k half).2 := by
  cases o <;> simp [pairIdx]; omega

theorem vs_tab_set (l : List F) (k : ℕ) (x : F) (hk : k < l.length) (m : ℕ) :
    tab (l.set k x) m = if m = k then x else tab l m := by
  unfold tab
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : m = k
  · subst h; simp [hk]
  · simp [h, Ne.symm h]

theorem vs_tab_ge (l : List F) (m : ℕ) (h : l.length ≤ m) : tab l m = 0 := by
  unfold tab
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem vs_tab_take (l : List F) (L m : ℕ) :
    tab (l.take L) m = if m < L then tab l m else 0 := by
  unfold tab
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split <;> simp

omit [Field F] in
theorem vs_seq_to_slice_mut_spec {T : Type} (v : rust_primitives.sequence.Seq T) :
    rust_primitives.sequence.seq_to_slice_mut v ⦃ p => p.1.val = v.val ∧ ∀ s, (p.2 s).val = s.val ⦄ := by
  unfold rust_primitives.sequence.seq_to_slice_mut
  exact (WP.spec_ok _).mpr ⟨rfl, fun _ => rfl⟩

omit [Field F] in
theorem vs_index_mut_spec {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) v i ⦃ p =>
        ∀ x, (p.2 x).val = v.val.set i.val x ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
  step with vs_seq_to_slice_mut_spec as ⟨ s, back, hs, hback ⟩
  simp only [core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_unchecked_mut,
    rust_primitives.slice.slice_index_mut]
  have h' : i.val < s.length := by simp [Slice.length, hs]; exact h
  step as ⟨ x, b2, hx, hx2, hb2 ⟩
  intro y
  simp [hback, hb2, hs]

omit [Field F] in
theorem vs_truncate_spec {T : Type} (v : alloc.vec.Vec T) (n : Std.Usize) :
    alloc.vec.Vec.truncate v n ⦃ r => r.val = v.val.take n.val ⦄ := by
  unfold alloc.vec.Vec.truncate
  simp only [rust_primitives.sequence.seq_len, bind_ok]
  split
  · rename_i h
    simp only [rust_primitives.sequence.seq_drain]
    have h1 : n.val ≤ (Slice.len v).val ∧ (Slice.len v).val ≤ Slice.length v := by
      constructor <;> scalar_tac
    split
    · simp only [bind_ok]
      exact (WP.spec_ok _).mpr (by simp)
    · exact absurd h1 ‹_›
  · rename_i h
    simp only [WP.spec_ok]
    rw [List.take_of_length_le (by scalar_tac)]


theorem vs_fold_loop_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (t0 : alloc.vec.Vec F) (o : Order) (half : Std.Usize) (r : F)
    (L : Std.Usize) (hL : L.val ≤ t0.val.length) (h1 : 2 * L.val ≤ Std.Usize.max)
    (h2 : L.val + half.val ≤ Std.Usize.max) :
    vsbw.fold_loop inst t0 o half r L 0#usize ⦃ t1 =>
      t1.val.length = t0.val.length ∧
      (∀ m < L.val, tab t1.val m = vs_foldVal o half.val r (tab t0.val) m) ⦄ := by
  unfold vsbw.fold_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec F × Std.Usize => L.val - p.2.val)
    (fun p => p.2.val ≤ L.val ∧ p.1.val.length = t0.val.length ∧
      (∀ m < p.2.val, tab p.1.val m = vs_foldVal o half.val r (tab t0.val) m) ∧
      (∀ m, p.2.val ≤ m → tab p.1.val m = tab t0.val m))
  · rintro ⟨t1, k⟩ ⟨hk, hlen, hlo, hhi⟩
    simp only at hk hlen hlo hhi
    unfold vsbw.fold_loop.body
    by_cases hlt : k < L
    · simp only [hlt, ↓reduceIte]
      have hkL : k.val < L.val := by scalar_tac
      step with vs_pair_spec o k half (by scalar_tac) (by scalar_tac) as ⟨ i, j, hi, hj ⟩
      step with vec_deref_spec as ⟨ sl, hsl ⟩
      rw [vs_at_eq inst hf, vs_at_eq inst hf]
      simp only [bind_ok]
      rw [hf.ring.sub]
      simp only [bind_ok]
      rw [hf.ring.mul]
      simp only [bind_ok]
      rw [hf.ring.add]
      simp only [bind_ok]
      have hkt : k.val < t1.val.length := by scalar_tac
      step with vs_index_mut_spec t1 k hkt as ⟨ x, back, hback ⟩
      step as ⟨ k1, hk1 ⟩
      have hge := vs_pairIdx_ge o k.val half.val
      refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
      · simp only [hback, List.length_set, hlen]
      · intro m hm
        rw [hback, vs_tab_set _ _ _ hkt]
        by_cases hmk : m = k.val
        · subst hmk
          simp only [↓reduceIte, vs_foldVal, hsl, hi, hj]
          rw [hhi _ hge.1, hhi _ hge.2]
        · simp only [hmk, ↓reduceIte]
          exact hlo m (by scalar_tac)
      · intro m hm
        have hne : m ≠ k.val := by scalar_tac
        rw [hback, vs_tab_set _ _ _ hkt]
        simp only [hne, ↓reduceIte]
        exact hhi m (by scalar_tac)
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : k.val = L.val := by scalar_tac
      exact ⟨hlen, fun m hm => hlo m (by omega)⟩
  · exact ⟨by simp, rfl, fun m hm => by simp at hm, fun m _ => rfl⟩


theorem vs_fold_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (t : alloc.vec.Vec F) (o : Order) (half : Std.Usize) (r : F)
    (hh : 2 * half.val ≤ Std.Usize.max) :
    vsbw.fold inst t o half r ⦃ t' => tab t'.val = foldTab o half.val r (tab t.val) ∧
      t'.val.length ≤ half.val ⦄ := by
  unfold vsbw.fold
  step with vec_len_spec as ⟨ len, hlen ⟩
  step with vs_live_pairs_eq as ⟨ L, hL ⟩
  have hLh : L.val ≤ half.val := by cases o <;> simp [vs_live] at hL <;> omega
  have hLt : L.val ≤ t.val.length := by cases o <;> simp [vs_live] at hL <;> omega
  step with vs_fold_loop_spec inst hf t o half r L hLt (by omega) (by omega) as ⟨ t1, h1len, h1 ⟩
  step with vs_truncate_spec as ⟨ t2, ht2 ⟩
  refine ⟨?_, ?_⟩
  · funext m
    rw [ht2, vs_tab_take]
    unfold foldTab
    by_cases hm : m < L.val
    · have hmh : m < half.val := by omega
      simp only [hm, hmh, ↓reduceIte, h1 m hm, vs_foldVal]
    · simp only [hm, ↓reduceIte]
      by_cases hmh : m < half.val
      · simp only [hmh, ↓reduceIte]
        have hp : t.val.length ≤ (pairIdx o m half.val).1 ∧
            t.val.length ≤ (pairIdx o m half.val).2 := by
          cases o <;> simp [vs_live, pairIdx] at hL ⊢ <;> omega
        rw [vs_tab_ge _ _ hp.1, vs_tab_ge _ _ hp.2]
        simp
      · simp only [hmh, ↓reduceIte]
  · rw [ht2]; simp; omega

omit [Field F] in
theorem vs_deref_mut_spec {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut v ⦃ p =>
      p.1.val = v.val ∧ ∀ s, (p.2 s).val = s.val ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut alloc.vec.Vec.as_mut_slice
  step with vs_seq_to_slice_mut_spec as ⟨ s, back, hs, hback ⟩
  exact ⟨hs, hback⟩

omit [Field F] in
theorem vs_slice_len_spec {T : Type} (s : Slice T) :
    core.slice.Slice.len s ⦃ r => r.val = s.val.length ⦄ := by
  unfold core.slice.Slice.len rust_primitives.slice.slice_length
  exact (WP.spec_ok _).mpr (by scalar_tac)

theorem vs_fold_all_loop_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (ts : Slice (alloc.vec.Vec F)) (o : Order) (half : Std.Usize) (r : F)
    (hh : 2 * half.val ≤ Std.Usize.max) :
    vsbw.fold_all_loop inst ts o half r 0#usize ⦃ ts' => ts'.val.length = ts.val.length ∧
      ∀ t (h1 : t < ts'.val.length) (h2 : t < ts.val.length),
        tab (ts'.val[t]).val = foldTab o half.val r (tab (ts.val[t]).val) ∧
        (ts'.val[t]).val.length ≤ half.val ⦄ := by
  unfold vsbw.fold_all_loop
  apply loop.spec_decr_nat (fun p : Slice (alloc.vec.Vec F) × Std.Usize => ts.val.length - p.2.val)
    (fun p => p.2.val ≤ ts.val.length ∧ p.1.val.length = ts.val.length ∧
      (∀ t (h1 : t < p.1.val.length) (h2 : t < ts.val.length), t < p.2.val →
        tab (p.1.val[t]).val = foldTab o half.val r (tab (ts.val[t]).val) ∧
        (p.1.val[t]).val.length ≤ half.val) ∧
      (∀ t (h1 : t < p.1.val.length) (h2 : t < ts.val.length), p.2.val ≤ t →
        p.1.val[t] = ts.val[t]))
  · rintro ⟨ts1, k⟩ ⟨hk, hlen, hlo, hhi⟩
    simp only at hk hlen hlo hhi
    unfold vsbw.fold_all_loop.body
    step with vs_slice_len_spec as ⟨ i, hi ⟩
    by_cases hlt : k < i
    · simp only [hlt, ↓reduceIte]
      step as ⟨ v, back, hkv, hv, hback ⟩
      step with vs_fold_spec inst hf v o half r hh as ⟨ v1, hv1, hv1l ⟩
      step as ⟨ k1, hk1 ⟩
      have hkt : k.val < ts.val.length := by scalar_tac
      refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
      · simp [hback, hlen]
      · intro t h1 h2 htk
        simp only [hback, Slice.set_val_eq, List.getElem_set]
        split
        · rename_i heq
          subst heq
          rw [hv1, hv, hhi _ (by scalar_tac) h2 (le_refl _)]
          exact ⟨rfl, hv1l⟩
        · exact hlo t (by simp [hback] at h1; exact h1) h2 (by scalar_tac)
      · intro t h1 h2 htk
        simp only [hback, Slice.set_val_eq, List.getElem_set]
        have hne : ¬ k.val = t := by scalar_tac
        simp only [hne, ↓reduceIte]
        exact hhi t (by simp [hback] at h1; exact h1) h2 (by scalar_tac)
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      refine ⟨hlen, fun t h1 h2 => hlo t h1 h2 (by scalar_tac)⟩
  · exact ⟨by simp, rfl, fun t _ _ h => by simp at h, fun t _ _ _ => rfl⟩


omit [Field F] in
theorem vs_pow_lt_size (k : ℕ) (h : k < System.Platform.numBits) : 2 ^ k < Usize.size := by
  rw [Usize.size_def, Usize.numBits_def]
  exact Nat.pow_lt_pow_right (by norm_num) (by simpa using h)

omit [Field F] in
theorem vs_pow_le_max (k : ℕ) (h : k < System.Platform.numBits) : 2 ^ k ≤ Usize.max := by
  have h1 := vs_pow_lt_size k h
  rw [Usize.size_def] at h1
  rw [Usize.max_def]
  omega

theorem vs_finish_loop_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (v : alloc.vec.Vec (alloc.vec.Vec F)) (out : alloc.vec.Vec F) (hout : out.val = []) :
    vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.finish_loop inst v out 0#usize ⦃ w =>
      w.val = v.val.map fun x => tab x.val 0 ⦄ := by
  unfold vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.finish_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec F × Std.Usize => v.val.length - p.2.val)
    (fun p => p.2.val ≤ v.val.length ∧ p.1.val = (v.val.take p.2.val).map fun x => tab x.val 0)
  · rintro ⟨o1, k⟩ ⟨hk, ho⟩
    simp only at hk ho
    unfold vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.finish_loop.body
    step with vec_len_spec as ⟨ i, hi ⟩
    by_cases hlt : k < i
    · simp only [hlt, ↓reduceIte]
      have hkv : k.val < v.val.length := by scalar_tac
      step with vec_index_spec' v k hkv as ⟨ x, hx ⟩
      step with vec_deref_spec as ⟨ sx, hsx ⟩
      rw [vs_at_eq inst hf]
      simp only [bind_ok]
      have hol : o1.val.length < Std.Usize.max := by
        rw [ho]; simp; scalar_tac
      step with vec_push_spec o1 _ hol as ⟨ o2, ho2 ⟩
      step as ⟨ k1, hk1 ⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [ho2, ho, hk1, List.take_succ_eq_append_getElem hkv, List.map_append]
      simp [hsx, hx]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : k.val = v.val.length := by scalar_tac
      rw [ho, this, List.take_length]
  · exact ⟨by simp, by simp [hout]⟩

omit [Field F] in
theorem vs_mapM_clone {T : Type} (cl : core.clone.Clone T) (h : ∀ x, cl.clone x = ok x)
    (l : List T) : l.mapM cl.clone = ok l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, h, ih]
    simp
    exact (map_pure (List.cons a) l : (List.cons a <$> (pure l : RustM _)) = pure (a :: l))

omit [Field F] in
theorem vs_from_elem_spec {T : Type} (cl : core.clone.Clone T) (h : ∀ x, cl.clone x = ok x)
    (x : T) (n : Std.Usize) :
    alloc.vec.from_elem cl x n ⦃ v => v.val = List.replicate n.val x ⦄ := by
  unfold alloc.vec.from_elem rust_primitives.sequence.seq_create
  split
  · rename_i hn
    erw [bind_ok]
    exact (WP.spec_ok _).mpr (by simp [hn])
  · rename_i hn
    simp only [vs_mapM_clone cl h, RustM.match.ok]
    have hl : (List.replicate (n.val - 1) x ++ [x]).length ≤ Usize.max := by
      simp; scalar_tac
    simp only [hl, _root_.dite_true]
    erw [bind_ok]
    refine (WP.spec_ok _).mpr ?_
    rw [Slice.from_val, ← List.replicate_succ']
    congr 1
    omega

theorem vs_bind_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (s : vsbw.Vsbw F composition.Product) (o : Order) (n j : ℕ) (gs : List (ℕ → F))
    (rule : round.Round F) (M : RoundModel F)
    (hs : VsbwInv s o n j true gs rule M) (hj : j < n) (hn : n < System.Platform.numBits)
    (c : F) :
    vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.bind inst (prodInst inst) s c ⦃ res =>
      res.1 = core.result.Result.Ok () ∧
        VsbwInv res.2 o n (j + 1) false (gs.map (foldTab o (2 ^ (n - j - 1)) c)) rule M ⦄ := by
  unfold vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.bind vsbw.Vsbw.half
  have hnv := hs.num_vars
  have hbd := hs.bound
  simp only [hs.pending_eq, ↓reduceIte]
  step as ⟨ d, hd ⟩
  step as ⟨ d1, hd1 ⟩
  step as ⟨ half, hhalf ⟩
  have hhalf' : half.val = 2 ^ (n - j - 1) := by
    rw [hhalf, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (vs_pow_lt_size _ (by omega))]
    congr 1
    omega
  have hh : 2 * half.val ≤ Usize.max := by
    rw [hhalf', ← pow_succ']
    exact vs_pow_le_max _ (by omega)
  step with vs_deref_mut_spec as ⟨ sl, back, hsl, hback ⟩
  step with vs_fold_all_loop_spec inst hf sl s.order half c hh as ⟨ s1, hs1l, hs1 ⟩
  step as ⟨ b1, hb1 ⟩
  have htl := hs.tables_len
  have hlen1 : s1.val.length = gs.length := by rw [hs1l, hsl, htl]
  have hfold : ∀ t (h : t < gs.length),
      tab (s1.val[t]'(by omega)).val = foldTab o (2 ^ (n - j - 1)) c gs[t] ∧
        (s1.val[t]'(by omega)).val.length ≤ 2 ^ (n - j - 1) := by
    intro t ht
    obtain ⟨ha, hb⟩ := hs1 t (by omega) (by rw [hsl]; omega)
    simp only [hsl, hs.order, hhalf'] at ha hb
    rw [hs.tables t ht] at ha
    exact ⟨ha, hb⟩
  refine
    { num_vars := hnv
      bound := by simp only; omega
      le := by omega
      n_lt := hs.n_lt
      order := hs.order
      pending_eq := rfl
      rule_eq := hs.rule_eq
      represents := hs.represents
      boolean := hs.boolean
      arity := by simpa using hs.arity
      arity_pos := by simpa using hs.arity_pos
      degree := by simpa using hs.degree
      tables_len := by simp [hback, hlen1]
      tables := ?_
      short := ?_
      lo := by simpa using hs.lo
      hi := by simpa using hs.hi
      acc := by simpa using hs.acc }
  · intro t ht
    simp only [List.length_map] at ht
    simp only [hback, List.getElem_map]
    exact (hfold t ht).1
  · intro t ht
    simp only [List.length_map] at ht
    simp only [hback]
    have := (hfold t ht).2
    have he : n - (j + 1) = n - j - 1 := by omega
    rw [he]
    exact this


/-- `new` accepts tables of size at most `2^n`, one per factor. -/
theorem vsbw_new_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (tables : alloc.vec.Vec (alloc.vec.Vec F)) (num_vars : Std.U32) (o : Order)
    (comp : composition.Product) (rule : round.Round F) (M : RoundModel F)
    (hr : Represents rule M) (hb : M.domain = [] ∧ M.eq = none)
    (ha : 1 ≤ comp.arity.val ∧ comp.arity.val ≤ 32)
    (htl : tables.val.length = comp.arity.val) (hM : M.n = comp.arity.val + 1)
    (hn : num_vars.val < System.Platform.numBits)
    (hlen : ∀ t ∈ tables.val, t.val.length ≤ 2 ^ num_vars.val) :
    vsbw.Vsbw.new inst (prodInst inst) tables num_vars o comp rule ⦃ res =>
      ∃ s, res = core.result.Result.Ok s ∧
        VsbwInv s o num_vars.val 0 false (tables.val.map fun t => tab t.val) rule M ⦄ := by
  unfold vsbw.Vsbw.new
  step with vec_len_spec as ⟨ i, hi ⟩
  simp only [prodInst, composition.Product.Insts.Ark_scComposition,
    composition.Product.Insts.Ark_scComposition.arity,
    composition.Product.Insts.Ark_scComposition.degree, bind_ok]
  have hi' : i = comp.arity := UScalar.eq_of_val_eq (by omega)
  simp only [hi', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold round.Round.degree
  have hrn := hr.basis.n
  step as ⟨ dg, hdg ⟩
  have hdg' : dg = comp.arity := UScalar.eq_of_val_eq (by omega)
  simp only [hdg', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold round.Round.is_boolean
  have hdom : rule.domain.val = [] := by rw [hr.domain, hb.1]
  have heqn : rule.eq = core.option.Option.None := by
    have := hr.eq
    rw [hb.2] at this
    cases h : rule.eq <;> simp_all [ofOpt]
  rw [vec_is_empty_spec]
  simp only [hdom, decide_true, bind_ok, ↓reduceIte, heqn]
  simp only [core.option.Option.is_none, core.option.Option.is_some, bind_ok, decide_true,
    ↓reduceIte]
  have hbits : ¬ (num_vars ≥ core.num.Usize.BITS) := by
    have hB : core.num.Usize.BITS.val = System.Platform.numBits := by
      unfold core.num.Usize.BITS UScalar.ofNat
      rw [UScalar.ofNatCore_val_eq]
      rfl
    intro h
    have h' : core.num.Usize.BITS.val ≤ num_vars.val := h
    omega
  simp only [hbits, ↓reduceIte]
  clear hbits
  step as ⟨ size, hsize1, hsize2 ⟩
  have hsize : size.val = 2 ^ num_vars.val := by
    rw [hsize1, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (vs_pow_lt_size _ hn)]
  clear hsize1 hsize2
  generalize hP : 2 ^ num_vars.val = P at hsize hlen
  unfold vsbw.Vsbw.new_loop
  apply loop.spec_decr_nat (fun k : Std.Usize => tables.val.length - k.val)
    (fun k => k.val ≤ tables.val.length)
  · intro k hk
    unfold vsbw.Vsbw.new_loop.body
    step with vec_len_spec as ⟨ i1, hi1 ⟩
    by_cases hlt : k < i1
    · simp only [hlt, ↓reduceIte]
      have hkv : k.val < tables.val.length := by
        have : k.val < i1.val := hlt
        omega
      step with vec_index_spec' tables k hkv as ⟨ v, hv ⟩
      step with vec_len_spec as ⟨ l, hl ⟩
      have hle : ¬ (l > size) := by
        have := hlen _ (List.getElem_mem hkv)
        rw [← hv] at this
        intro h
        have h' : size.val < l.val := h
        omega
      simp only [hle, ↓reduceIte]
      step as ⟨ k1, hk1 ⟩
      refine ⟨by omega, by omega⟩
    · simp only [hlt, ↓reduceIte, composition.Product.Insts.Ark_scComposition.arity,
        composition.Product.Insts.Ark_scComposition.degree, bind_ok]
      rw [hf.ring.zero]
      simp only [bind_ok]
      step with vs_from_elem_spec _ hf.ring.clone as ⟨ v, hv ⟩
      step with vs_from_elem_spec _ hf.ring.clone as ⟨ v1, hv1 ⟩
      step as ⟨ d1, hd1 ⟩
      step with vs_from_elem_spec _ hf.ring.clone as ⟨ v2, hv2 ⟩
      refine ⟨_, rfl, ?_⟩
      exact
        { num_vars := rfl
          bound := rfl
          le := Nat.zero_le _
          n_lt := hn
          order := rfl
          pending_eq := rfl
          rule_eq := rfl
          represents := hr
          boolean := hb
          arity := by simp [htl]
          arity_pos := by simpa [htl] using ha
          degree := by simp [htl, hM]
          tables_len := by simp
          tables := fun t ht => by simp
          short := fun t ht => by
            simp only [Nat.sub_zero, hP]
            exact hlen _ (List.getElem_mem _)
          lo := by simp [hv, htl]
          hi := by simp [hv1, htl]
          acc := by simp [hv2, hd1, htl] }
  · simp

/-- `bind` binds the first variable of every table. -/
theorem vsbw_bind_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (s : vsbw.Vsbw F composition.Product) (o : Order) (n j : ℕ) (gs : List (ℕ → F))
    (rule : round.Round F) (M : RoundModel F)
    (hs : VsbwInv s o n j true gs rule M) (hj : j < n) (c : F) :
    vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.bind inst (prodInst inst) s c ⦃ res =>
      res.1 = core.result.Result.Ok () ∧
        VsbwInv res.2 o n (j + 1) false (gs.map (foldTab o (2 ^ (n - j - 1)) c)) rule M ⦄ :=
  vs_bind_spec inst hf s o n j gs rule M hs hj hs.n_lt c

/-- `finish` returns entry `0` of every table. -/
theorem vsbw_finish_spec (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (s : vsbw.Vsbw F composition.Product) (o : Order) (n : ℕ) (gs : List (ℕ → F))
    (rule : round.Round F) (M : RoundModel F)
    (hs : VsbwInv s o n n false gs rule M) :
    vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.finish inst (prodInst inst) s ⦃ res =>
      ∃ v, res = core.result.Result.Ok v ∧ v.val = gs.map fun g => g 0 ⦄ := by
  unfold vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.finish
  have hnv := hs.num_vars
  have hbd := hs.bound
  have heq : s.bound = s.num_vars := UScalar.eq_of_val_eq (by omega)
  simp only [hs.pending_eq, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step with vec_len_spec as ⟨ i, hi ⟩
  step with vec_new_spec as ⟨ out, hout ⟩
  step with vs_finish_loop_spec inst hf s.tables out hout as ⟨ w, hw ⟩
  refine ⟨w, rfl, ?_⟩
  rw [hw]
  have htl := hs.tables_len
  apply List.ext_getElem
  · simp [htl]
  · intro t h1 h2
    simp only [List.getElem_map]
    rw [hs.tables t (by simpa using h2)]

end ark_sc.refine
