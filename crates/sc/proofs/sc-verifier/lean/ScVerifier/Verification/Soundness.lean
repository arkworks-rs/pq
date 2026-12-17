import ScVerifier.Verification.StepSpec
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # Soundness of a run of the Rust verifier

A run is `n` calls of the extracted `verify_step`, step `j` with a Rust
`Round` that represents the model round `Ms j`. The challenges are uniform
coins: the transcript (`coinTranscript`) returns coin `j` at the `j`-th
squeeze, which is the interactive protocol. Fiat–Shamir is out of scope.

`verifier_soundness`: if the initial claim is false, then for every prover
whose messages depend only on earlier coins, the probability that the Rust
verifier accepts every step and ends with the true final value is at most
`∑ j, err_j / |F|`, where `err_j` is the degree of round `j` (plus one for
Gruen's eq factor), the Rust `agreement_bound`. The bound is z-lean's
`IOPKnowledge.StepSequence.sequence_soundness_prob`, applied to the steps
`roundStep (Ms j)`; `verify_step_round` carries it to the Rust. -/

namespace ark_sc.refine

open Polynomial IOPKnowledge.StepSequence

variable {F : Type} [Field F] {n : ℕ}

/-- The transcript of an interactive run: absorbing does nothing, and the
squeeze at state `t` returns coin `t`. -/
def coinTranscript (r : Fin n → F) : Transcript ℕ F where
  absorb t _ := ok t
  squeeze t := ok (if h : t < n then r ⟨t, h⟩ else 0, t + 1)

/-- The claim entering step `j` when the verifier follows the model: the
initial claim, then the next claim of each step's polynomial. -/
noncomputable def runClaim (Ms : Fin n → RoundModel F)
    (msgs : (j : Fin n) → (Fin n → F) → Slice F) (claim : F) (r : Fin n → F) : ℕ → F
  | 0 => claim
  | j + 1 =>
    if h : j < n then
      (Ms ⟨j, h⟩).nextFun ((Ms ⟨j, h⟩).polyOf (msgs ⟨j, h⟩ r).val (runClaim Ms msgs claim r j))
        (r ⟨j, h⟩)
    else claim

/-- The polynomial the message of step `j` describes. -/
noncomputable def runPoly (Ms : Fin n → RoundModel F)
    (msgs : (j : Fin n) → (Fin n → F) → Slice F) (claim : F) (j : Fin n) (r : Fin n → F) :
    F[X] :=
  (Ms j).polyOf (msgs j r).val (runClaim Ms msgs claim r j)

/-- The Rust verifier accepts every step of the run with challenges `r`,
starting from `claim` and ending with `final`. -/
def RustAccepts (inst : ark_interop.FieldElement F) (rs : Fin n → round.Round F)
    (msgs : (j : Fin n) → (Fin n → F) → Slice F) (claim : F) (r : Fin n → F) (final : F) :
    Prop :=
  ∃ cl : ℕ → F, cl 0 = claim ∧ cl n = final ∧
    ∀ j : Fin n, ∃ t' : ℕ,
      core_fns.verify_step inst (round.Round.Insts.Ark_scStepRule inst) (coinTranscript r)
        (rs j) j.val (cl j.val) (msgs j r) =
        ok (core.result.Result.Ok (cl (j.val + 1), r j), t')

/-- `runClaim` at `j` depends only on the coins before `j`. -/
theorem runClaim_causal (Ms : Fin n → RoundModel F)
    (msgs : (j : Fin n) → (Fin n → F) → Slice F)
    (hmc : ∀ (j : Fin n) (r r' : Fin n → F), (∀ i, i < j → r i = r' i) → msgs j r = msgs j r')
    (claim : F) (r r' : Fin n → F) :
    ∀ j : ℕ, (∀ i : Fin n, i.val < j → r i = r' i) → runClaim Ms msgs claim r j = runClaim Ms msgs claim r' j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hr
    simp only [runClaim]
    split
    · rename_i h
      have hj : ∀ i : Fin n, i.val < j → r i = r' i := fun i hi => hr i (by omega)
      rw [ih hj, hmc ⟨j, h⟩ r r' (fun i hi => hr i (by simp [Fin.lt_def] at hi; omega)),
        hr ⟨j, h⟩ (by simp)]
    · rfl

variable [Fintype F] [DecidableEq F]

/-- The verifier's claims are the targets of the step sequence. -/
theorem target_runPoly (Ms : Fin n → RoundModel F)
    (msgs : (j : Fin n) → (Fin n → F) → Slice F) (claim : F) (r : Fin n → F) :
    ∀ j : ℕ, target (fun j => roundStep (Ms j)) claim (runPoly Ms msgs claim) r j =
      runClaim Ms msgs claim r j := by
  intro j
  induction j with
  | zero => rfl
  | succ j _ =>
    simp only [IOPKnowledge.StepSequence.target, runClaim]
    split <;> rfl

open Classical in
/-- **Soundness of the Rust verifier over a run of rounds.** -/
theorem verifier_soundness (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (Ms : Fin n → RoundModel F) (rs : Fin n → round.Round F)
    (hr : ∀ j, Represents (rs j) (Ms j))
    (msgs : (j : Fin n) → (Fin n → F) → Slice F)
    (hmc : ∀ (j : Fin n) (r r' : Fin n → F), (∀ i, i < j → r i = r' i) → msgs j r = msgs j r')
    (hlen : ∀ j r, (msgs j r).val.length = (Ms j).msgLen)
    {claim trueClaim : F} (hne : claim ≠ trueClaim)
    (tr : (j : Fin n) → (Fin n → F) → F[X])
    (htc : ∀ (j : Fin n) (r r' : Fin n → F), (∀ i, i < j → r i = r' i) → tr j r = tr j r')
    (htv : ∀ j r, (tr j r).natDegree ≤ (Ms j).n - 1)
    (hts : ∀ j r, (Ms j).sumFun (tr j r) =
      target (fun j => roundStep (Ms j)) trueClaim tr r j) :
    IOPContract.prob (fun r : Fin n → F =>
      decide (∃ final, RustAccepts inst rs msgs claim r final ∧
        final = target (fun j => roundStep (Ms j)) trueClaim tr r n)) ≤
      ∑ j, ((Ms j).err : ℚ) / Fintype.card F := by
  have hsound := sequence_soundness_prob (fun j => roundStep (Ms j)) hne
    (ms := runPoly Ms msgs claim) (tr := tr)
    (fun j r r' h => by
      unfold runPoly
      rw [hmc j r r' h, runClaim_causal Ms msgs hmc claim r r' j.val (fun i hi => h i hi)])
    htc htv hts
  refine le_trans (IOPKnowledge.Conditioning.prob_mono ?_) hsound
  intro r hacc
  simp only [decide_eq_true_eq] at hacc ⊢
  obtain ⟨final, ⟨cl, hcl0, hcln, hsteps⟩, hfin⟩ := hacc
  -- Each accepted step: the check holds and the claim moves by the model.
  have hstep : ∀ j : Fin n,
      (Ms j).sumFun ((Ms j).polyOf (msgs j r).val (cl j.val)) = cl j.val ∧
      cl (j.val + 1) = (Ms j).nextFun ((Ms j).polyOf (msgs j r).val (cl j.val)) (r j) := by
    intro j
    obtain ⟨t', hrun⟩ := hsteps j
    have hspec := verify_step_round inst hf (coinTranscript r)
      (fun t m => ⟨t, rfl⟩) (fun t => ⟨_, _, rfl⟩) (rs j) (Ms j) (hr j) j.val (cl j.val)
      (msgs j r) (hlen j r)
    rw [hrun, WP.spec_ok] at hspec
    obtain ⟨hsum, hnext, -⟩ := hspec
    exact ⟨hsum, hnext⟩
  -- So the Rust claims are the model's.
  have hcl : ∀ j : ℕ, j ≤ n → cl j = runClaim Ms msgs claim r j := by
    intro j
    induction j with
    | zero => intro _; exact hcl0
    | succ j ih =>
      intro hj
      have hjn : j < n := by omega
      rw [(hstep ⟨j, hjn⟩).2, ih (by omega)]
      simp only [runClaim, hjn, _root_.dite_true]
  refine ⟨fun j => ⟨(Ms j).natDegree_polyOf (hr j).wf _ _, ?_⟩, ?_⟩
  · show (Ms j).sumFun (runPoly Ms msgs claim j r) = _
    rw [target_runPoly, runPoly, ← hcl j.val j.isLt.le]
    exact (hstep j).1
  · rw [target_runPoly, ← hcl n le_rfl, hcln, hfin]

end ark_sc.refine
