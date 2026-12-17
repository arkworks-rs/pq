import ScVerifier.Verification.VsbwMessage
import ScVerifier.Verification.ProverSums
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # Completeness of `Vsbw` with `Product`

The honest run: `new`, then for each round `j` a `message` into the
caller's buffer and a `bind` to challenge `r j`, then `finish`. Run against
the extracted verifier (`RustAccepts`, `Soundness.lean`) from the true sum.

`vsbw_complete`: for every challenge vector `r`, every call of the run
returns `Ok`; the verifier accepts every message and ends with `p(r)`,
where `p = prodPoly o n fs` is the product of the tables' multilinear
extensions; the polynomial each message describes is z-lean's honest
round polynomial (`honestProverMessageAt`); the initial claim is z-lean's
`honestClaim`; and the product of what `finish` returns is `p(r)`.

`vsbw_perfect_completeness`: so the verifier accepts the honest run with
probability `1` over uniform challenges. -/

namespace ark_sc.refine

open Polynomial

variable {F : Type} [Field F] [DecidableEq F]

/-- The honest run on challenges `r`: states before each round (`s`) and
after each message (`s'`), the messages, and the output of `finish`. -/
def VsbwRun (inst : ark_interop.FieldElement F) (tables : alloc.vec.Vec (alloc.vec.Vec F))
    (num_vars : Std.U32) (o : Order) (comp : composition.Product) (rule : round.Round F)
    {n : ℕ} (bufs : Fin n → Slice F) (r : Fin n → F)
    (s : Fin (n + 1) → vsbw.Vsbw F composition.Product)
    (s' : Fin n → vsbw.Vsbw F composition.Product) (msgs : Fin n → Slice F)
    (outs : alloc.vec.Vec F) : Prop :=
  vsbw.Vsbw.new inst (prodInst inst) tables num_vars o comp rule =
      ok (core.result.Result.Ok (s 0)) ∧
    (∀ j : Fin n,
      vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.message inst (prodInst inst) (s j.castSucc) (bufs j) =
          ok (core.result.Result.Ok (), s' j, msgs j) ∧
        vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.bind inst (prodInst inst) (s' j) (r j) =
          ok (core.result.Result.Ok (), s j.succ)) ∧
    vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.finish inst (prodInst inst) (s (Fin.last n)) =
      ok (core.result.Result.Ok outs)

omit [DecidableEq F] in
/-- A value from a WP triple. -/
theorem vc_extract {α : Type} {m : RustM α} {P : α → Prop} (h : m ⦃ v => P v ⦄) :
    ∃ v, m = ok v ∧ P v :=
  triple_iff_exists_ok.1 (WP.spec_to_mvcgen h)

omit [DecidableEq F] in
/-- The tables after one more round are the tables folded at the challenge. -/
theorem vc_boundTabs_succ (o : Order) (n : ℕ) (gs : List (ℕ → F)) (r : Fin n → F) (j : ℕ)
    (hj : j < n) :
    boundTabs o n gs (chalFn r) (j + 1) =
      (boundTabs o n gs (chalFn r) j).map (foldTab o (2 ^ (n - j - 1)) (r ⟨j, hj⟩)) := by
  simp only [boundTabs, chalFn, hj, _root_.dite_true]

omit [DecidableEq F] in
/-- The rest of the honest run, from a state that has bound `k` variables. -/
theorem vc_tail (inst : ark_interop.FieldElement F) (hf : FieldLawful inst) (o : Order) (n : ℕ)
    (gs : List (ℕ → F)) (rule : round.Round F) (M : RoundModel F)
    (bufs : Fin n → Slice F) (hbufs : ∀ j, (bufs j).val.length = M.msgLen) (r : Fin n → F) :
    ∀ d k, k + d = n → ∀ σ, VsbwInv σ o n k false (boundTabs o n gs (chalFn r) k) rule M →
      ∃ (s s' : ℕ → vsbw.Vsbw F composition.Product) (msgs : ℕ → Slice F)
        (outs : alloc.vec.Vec F),
        s k = σ ∧
        (∀ j (hj : j < n), k ≤ j →
          vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.message inst (prodInst inst) (s j)
              (bufs ⟨j, hj⟩) = ok (core.result.Result.Ok (), s' j, msgs j) ∧
          vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.bind inst (prodInst inst) (s' j) (r ⟨j, hj⟩) =
              ok (core.result.Result.Ok (), s (j + 1)) ∧
          (msgs j).val.length = M.msgLen ∧
          ∀ claim, M.sumFun (roundPolyOf o (2 ^ (n - j - 1)) (boundTabs o n gs (chalFn r) j)) =
              claim →
            M.polyOf (msgs j).val claim =
              roundPolyOf o (2 ^ (n - j - 1)) (boundTabs o n gs (chalFn r) j)) ∧
        vsbw.Vsbw.Insts.Ark_scStrategyFRoundVecF.finish inst (prodInst inst) (s n) =
          ok (core.result.Result.Ok outs) ∧
        outs.val = (boundTabs o n gs (chalFn r) n).map fun g => g 0 := by
  intro d
  induction d with
  | zero =>
    intro k hk σ hσ
    have hkn : k = n := by omega
    subst hkn
    obtain ⟨res, hres, v, hv, hvv⟩ :=
      vc_extract (vsbw_finish_spec inst hf σ o k _ rule M hσ)
    subst hv
    exact ⟨fun _ => σ, fun _ => σ, fun _ => Slice.new F, v, rfl,
      fun j hj hkj => absurd hj (by omega), hres, hvv⟩
  | succ d ih =>
    intro k hk σ hσ
    have hkn : k < n := by omega
    obtain ⟨⟨u, σ', m⟩, hmsg, hu, hσ', hml, hpoly⟩ :=
      vc_extract (vsbw_message_spec inst hf σ o n k _ rule M hσ hkn (bufs ⟨k, hkn⟩)
        (hbufs _))
    obtain ⟨⟨u2, σ''⟩, hbind, hu2, hσ''⟩ :=
      vc_extract (vsbw_bind_spec inst hf σ' o n k _ rule M hσ' hkn (r ⟨k, hkn⟩))
    simp only at hu hu2 hσ' hml hpoly hσ''
    subst hu hu2
    rw [← vc_boundTabs_succ o n gs r k hkn] at hσ''
    obtain ⟨s, s', msgs, outs, hs0, hrounds, hfin, houts⟩ := ih (k + 1) (by omega) σ'' hσ''
    refine ⟨Function.update s k σ, Function.update s' k σ', Function.update msgs k m, outs,
      by simp, fun j hj hkj => ?_, ?_, houts⟩
    · rcases Nat.eq_or_lt_of_le hkj with h | h
      · subst h
        simp only [Function.update_self, ne_eq, Nat.succ_ne_self, not_false_eq_true,
          Function.update_of_ne, hs0]
        exact ⟨hmsg, hbind, hml, hpoly⟩
      · have h1 : j ≠ k := by omega
        have h2 : j + 1 ≠ k := by omega
        simp only [ne_eq, h1, h2, not_false_eq_true, Function.update_of_ne]
        exact hrounds j hj (by omega)
    · rw [Function.update_of_ne (by omega)]
      exact hfin

/-- **Completeness of `Vsbw`.** -/
theorem vsbw_complete (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (tables : alloc.vec.Vec (alloc.vec.Vec F)) (n : ℕ) (num_vars : Std.U32) (hnv : num_vars.val = n)
    (o : Order) (comp : composition.Product) (rule : round.Round F) (M : RoundModel F)
    (hr : Represents rule M) (hb : M.domain = [] ∧ M.eq = none)
    (ha : 1 ≤ comp.arity.val ∧ comp.arity.val ≤ 32)
    (htl : tables.val.length = comp.arity.val) (hM : M.n = comp.arity.val + 1)
    (hn : n < System.Platform.numBits)
    (hlen : ∀ t ∈ tables.val, t.val.length ≤ 2 ^ n)
    (bufs : Fin n → Slice F) (hbufs : ∀ j, (bufs j).val.length = M.msgLen) (r : Fin n → F) :
    let fs := tables.val.map (·.val)
    let p := prodPoly o n fs
    ∃ s s' msgs outs, VsbwRun inst tables num_vars o comp rule bufs r s s' msgs outs ∧
      RustAccepts inst (fun _ => rule) (fun j _ => msgs j) (honestClaim [0, 1] p) r
        (CPoly.CMvPolynomial.eval r p) ∧
      (∀ j : Fin n,
        M.polyOf (msgs j).val
            (runClaim (fun _ => M) (fun j _ => msgs j) (honestClaim [0, 1] p) r j.val) =
          EvalFormVerifier.toUnivariate
            (honestProverMessageAt [0, 1] p j (challengeSubset r j))) ∧
      tabSum (2 ^ n) (fs.map tab) = honestClaim [0, 1] p ∧
      outs.val.prod = CPoly.CMvPolynomial.eval r p := by
  intro fs p
  have hfs : ∀ f ∈ fs, f.length ≤ 2 ^ n := by
    intro f hf'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hf'
    exact hlen t ht
  set gs := fs.map tab with hgs
  have hgs' : tables.val.map (fun t => tab t.val) = gs := by
    simp [gs, fs, List.map_map, Function.comp_def]
  set G := boundTabs o n gs (chalFn r) with hG
  -- The run.
  obtain ⟨res, hnew, s0, hs0, hinv0⟩ :=
    vc_extract (vsbw_new_spec inst hf tables num_vars o comp rule M hr hb ha htl hM
      (by omega) (by rw [hnv]; exact hlen))
  subst hs0
  rw [hnv, hgs'] at hinv0
  obtain ⟨s, s', msgs, outs, hs0, hrounds, hfin, houts⟩ :=
    vc_tail inst hf o n gs rule M bufs hbufs r n 0 (by omega) s0 hinv0
  -- The claims.
  set Q : ℕ → F[X] := fun j => roundPolyOf o (2 ^ (n - j - 1)) (G j) with hQ
  set cl : ℕ → F := fun j => tabSum (2 ^ (n - j)) (G j) with hcl
  have hsumFun : ∀ q : F[X], M.sumFun q = q.eval 0 + q.eval 1 := by
    intro q
    simp [RoundModel.sumFun, hb.1, hb.2]
  have hnextFun : ∀ (q : F[X]) (x : F), M.nextFun q x = q.eval x := by
    intro q x
    simp [RoundModel.nextFun, RoundModel.scale, hb.2]
  have hQsum : ∀ j, j < n → M.sumFun (Q j) = cl j := by
    intro j hj
    rw [hsumFun, roundPolyOf_sum]
    simp only [cl]
    congr 1
    rw [← pow_succ']
    congr 1
    omega
  have hQeval : ∀ j (hj : j < n), (Q j).eval (r ⟨j, hj⟩) = cl (j + 1) := by
    intro j hj
    simp only [Q, cl, roundPolyOf_eval, G, vc_boundTabs_succ o n gs r j hj]
    congr 2
  set mf : (j : Fin n) → (Fin n → F) → Slice F := fun j _ => msgs j.val with hmf
  set C0 := honestClaim [0, 1] p
  have hC0 : cl 0 = C0 := by
    simp only [cl, G, boundTabs, Nat.sub_zero]
    exact tabSum_eq_honestClaim o n fs hfs
  have hpoly : ∀ j (hj : j < n), M.polyOf (msgs j).val (cl j) = Q j :=
    fun j hj => (hrounds j hj (Nat.zero_le _)).2.2.2 _ (hQsum j hj)
  have hrun : ∀ j, j ≤ n → runClaim (fun _ => M) mf C0 r j = cl j := by
    intro j
    induction j with
    | zero => intro _; exact hC0.symm
    | succ j ih =>
      intro hj
      have hjn : j < n := by omega
      simp only [runClaim, hjn, _root_.dite_true, mf]
      rw [ih (by omega), hpoly j hjn, hnextFun, hQeval j hjn]
  have hlast : cl n = CPoly.CMvPolynomial.eval r p := by
    simp only [cl, Nat.sub_self, pow_zero, tabSum, Finset.sum_range_one]
    exact boundTabs_last_eq_eval o n fs hfs r
  refine ⟨fun i => s i.val, fun j => s' j.val, fun j => msgs j.val, outs, ?_, ?_, ?_,
    tabSum_eq_honestClaim o n fs hfs, ?_⟩
  · refine ⟨by rw [hnew]; exact congrArg _ (congrArg _ hs0.symm), fun j => ?_, by simpa using hfin⟩
    obtain ⟨h1, h2, -⟩ := hrounds j.val j.isLt (Nat.zero_le _)
    exact ⟨h1, h2⟩
  · refine ⟨runClaim (fun _ => M) mf C0 r, rfl, by rw [hrun n le_rfl, hlast], fun j => ?_⟩
    refine (sc_iff_step inst hf (fun _ => M) (fun _ => rule) (fun _ => hr) mf
      (fun j _ => (hrounds j.val j.isLt (Nat.zero_le _)).2.2.1) r j _ _).2 ⟨?_, ?_⟩
    · simp only [mf]
      rw [hrun j.val j.isLt.le, hpoly j.val j.isLt]
      exact hQsum j.val j.isLt
    · simp only [runClaim, j.isLt, _root_.dite_true]
  · intro j
    show M.polyOf (msgs j.val).val (runClaim (fun _ => M) mf C0 r j.val) = _
    rw [hrun j.val j.isLt.le, hpoly j.val j.isLt]
    exact roundPolyOf_eq_honest o n fs hfs r j
  · rw [houts]
    exact boundTabs_last_eq_eval o n fs hfs r

variable [Fintype F]

/-- **Perfect completeness.** Over uniform challenges, the honest run of
`Vsbw` succeeds and the extracted verifier accepts it from the true sum
with final claim `p(r)`, with probability `1`. -/
theorem vsbw_perfect_completeness (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (tables : alloc.vec.Vec (alloc.vec.Vec F)) (n : ℕ) (num_vars : Std.U32) (hnv : num_vars.val = n)
    (o : Order) (comp : composition.Product) (rule : round.Round F) (M : RoundModel F)
    (hr : Represents rule M) (hb : M.domain = [] ∧ M.eq = none)
    (ha : 1 ≤ comp.arity.val ∧ comp.arity.val ≤ 32)
    (htl : tables.val.length = comp.arity.val) (hM : M.n = comp.arity.val + 1)
    (hn : n < System.Platform.numBits)
    (hlen : ∀ t ∈ tables.val, t.val.length ≤ 2 ^ n)
    (bufs : Fin n → Slice F) (hbufs : ∀ j, (bufs j).val.length = M.msgLen) :
    probOverChallenges (𝔽 := F) (n := n) (fun r =>
      ∃ s s' msgs outs, VsbwRun inst tables num_vars o comp rule bufs r s s' msgs outs ∧
        RustAccepts inst (fun _ => rule) (fun j _ => msgs j)
          (honestClaim [0, 1] (prodPoly o n (tables.val.map (·.val)))) r
          (CPoly.CMvPolynomial.eval r (prodPoly o n (tables.val.map (·.val))))) = 1 := by
  classical
  have hE : ∀ r : Fin n → F,
      ∃ s s' msgs outs, VsbwRun inst tables num_vars o comp rule bufs r s s' msgs outs ∧
        RustAccepts inst (fun _ => rule) (fun j _ => msgs j)
          (honestClaim [0, 1] (prodPoly o n (tables.val.map (·.val)))) r
          (CPoly.CMvPolynomial.eval r (prodPoly o n (tables.val.map (·.val)))) := by
    intro r
    obtain ⟨s, s', msgs, outs, h1, h2, -⟩ :=
      vsbw_complete inst hf tables n num_vars hnv o comp rule M hr hb ha htl hM hn hlen bufs
        hbufs r
    exact ⟨s, s', msgs, outs, h1, h2⟩
  have hfilter : (Finset.univ.filter fun r : Fin n → F =>
      ∃ s s' msgs outs, VsbwRun inst tables num_vars o comp rule bufs r s s' msgs outs ∧
        RustAccepts inst (fun _ => rule) (fun j _ => msgs j)
          (honestClaim [0, 1] (prodPoly o n (tables.val.map (·.val)))) r
          (CPoly.CMvPolynomial.eval r (prodPoly o n (tables.val.map (·.val))))) =
      Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hE r
  simp only [probOverChallenges, probEvent, allChallenges]
  rw [hfilter]
  have hpos : (Finset.univ : Finset (Fin n → F)).card ≠ 0 :=
    Finset.card_ne_zero.2 Finset.univ_nonempty
  field_simp

end ark_sc.refine
