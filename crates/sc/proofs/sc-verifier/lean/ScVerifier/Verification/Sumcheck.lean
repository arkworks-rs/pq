import ScVerifier.Verification.Soundness
import SumcheckProtocol.Properties.EvalFormVerifier
import SumcheckProtocol.Properties.Theorems.Soundness
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # A run of the Rust verifier is a run of z-lean's sumcheck

`Soundness.lean` bounds a run of the extracted `verify_step` by the abstract
step-sequence theorem. This file says what that run is: the sumcheck
protocol of z-lean (`SumcheckProtocol`, `sumcheckProtocol`), for a
polynomial `p` in `n` variables over a domain `D`.

Round `j` of the Rust run checks a polynomial against the claim. Two kinds
of round fit z-lean's protocol, which sums every variable over one domain:

* a plain round (`eq = none`) with domain `D` (`[0, 1]` for a Boolean
  round): its polynomial `q` is z-lean's round polynomial;
* a Gruen round (`eq = some w`, Boolean): it sends `q` without the factor
  `L_w(X) = (1 − w)(1 − X) + wX`, and checks and reduces exactly as the plain
  round for `L_w · q`, whose degree is one more. So z-lean's round
  polynomial is `L_w · q`, of degree at most `err`.

`RoundModel.full` is that round polynomial, and `RoundModel.dom` the domain
(`[0, 1]` for a Boolean round). A run whose rounds mix domains (a univariate
skip, then Boolean rounds) is not one z-lean protocol; `verifier_soundness`
still bounds it.

* `rustProver`: the z-lean prover that sends, in round `j`, the round
  polynomial of the Rust message.
* `rust_accepts_iff`: the Rust verifier accepts every step and ends with
  `p(r)` exactly when z-lean's verifier accepts that prover's transcript.
* `rust_sumcheck_soundness`: if the claim is false, the Rust verifier
  accepts with probability at most `n · maxIndDegree p / |F|`, z-lean's
  `soundnessError`, from z-lean's `soundness_dishonest`. -/

namespace ark_sc.refine

open Polynomial

variable {F : Type} [Field F]

namespace RoundModel

variable (M : RoundModel F)

/-- `L_w(X) = (1 − w)(1 − X) + wX`, the eq factor Gruen's form leaves out. -/
noncomputable def eqLin (w : F) : F[X] := C (1 - w) * (1 - X) + C w * X

/-- The round polynomial in z-lean's sense: `q`, or `L_w · q` for Gruen. -/
noncomputable def full (q : F[X]) : F[X] :=
  match M.eq with
  | none => q
  | some w => eqLin w * q

/-- The domain the round sums over. -/
def dom : List F := if M.domain = [] then [0, 1] else M.domain

theorem sumFun_full (hw : M.WellFormed) (q : F[X]) :
    M.sumFun q = (M.dom.map (M.full q).eval).sum := by
  unfold sumFun dom full
  by_cases hd : M.domain = []
  · simp only [hd, ne_eq, not_true_eq_false, ite_false, ite_true, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    cases M.eq with
    | none => rfl
    | some w => simp [eqLin]
  · have he : M.eq = none := hw.domain_eq.resolve_left hd
    simp only [hd, ne_eq, not_false_eq_true, ite_true, ite_false, he]

theorem nextFun_full (q : F[X]) (r : F) : M.nextFun q r = (M.full q).eval r := by
  unfold nextFun scale full
  cases M.eq with
  | none => simp
  | some w => simp [eqLin]

theorem natDegree_full (q : F[X]) (hq : q.natDegree ≤ M.n - 1) :
    (M.full q).natDegree ≤ M.err := by
  unfold full err
  cases M.eq with
  | none => exact hq
  | some w =>
    have hL : (eqLin w).natDegree ≤ 1 := by
      unfold eqLin
      compute_degree
    refine natDegree_mul_le.trans ?_
    show _ ≤ M.n - 1 + 1
    omega

end RoundModel

variable [Fintype F] [DecidableEq F] {n : ℕ}

open EvalFormVerifier in
/-- The prover of z-lean's sumcheck whose round `j` message is the round
polynomial of the Rust message `msgs j`. It sees only the earlier coins;
the later ones are set to `0`, which `msgs` does not read. -/
noncomputable def rustProver (Ms : Fin n → RoundModel F)
    (msgs : (j : Fin n) → (Fin n → F) → Slice F) :
    Prover (sumcheckProtocol (𝔽 := F) (n := n) ⟨n, Nat.lt_succ_self n⟩) where
  respond st i chs :=
    ofUnivariate ((Ms i).full (runPoly Ms msgs st.claim i
      (fun k => if h : k.val < i.val then chs ⟨k.val, h⟩ else 0)))

/-! ### Helpers for `rust_accepts_iff` -/

omit [Fintype F] [DecidableEq F] in
/-- A left fold of additions is the sum. -/
theorem sc_iff_foldl (D : List F) (f : F → F) (acc : F) :
    D.foldl (fun acc a => acc + f a) acc = acc + (D.map f).sum := by
  induction D generalizing acc with
  | nil => simp
  | cons a D ih => simp [ih, add_assoc]

omit [Fintype F] in
open EvalFormVerifier in
/-- z-lean's round check on the round polynomial of a model round is the
model's sum check: the degree part always holds. -/
theorem sc_iff_check (M : RoundModel F) (hw : M.WellFormed) (D : List F) (hD : M.dom = D)
    (d : ℕ) (hd : M.err ≤ d) (q : F[X]) (hq : q.natDegree ≤ M.n - 1) (c : F) :
    verifierCheck D d c (ofUnivariate (M.full q)) = true ↔ M.sumFun q = c := by
  have hdeg : CPoly.CMvPolynomial.degreeOf ⟨0, by decide⟩ (ofUnivariate (M.full q)) ≤ d := by
    rw [show (⟨0, by decide⟩ : Fin 1) = 0 from rfl, degreeOf_ofUnivariate]
    exact (M.natDegree_full q hq).trans hd
  simp only [verifierCheck, Bool.and_eq_true, decide_eq_true_eq, hdeg, and_true,
    eval_ofUnivariate, sc_iff_foldl, zero_add, M.sumFun_full hw, hD]

/-- z-lean's full-run acceptance, unfolded: every round check holds and the
last claim is `p(r)`. -/
theorem sc_iff_accepts (D : List F) (p : CPoly.CMvPolynomial n F) (claim : F)
    (t : _root_.Transcript F n) :
    AcceptsEvent ⟨n, Nat.lt_succ_self n⟩ D p claim t ↔
      (∀ i : Fin n, verifierCheck D (indDegreeK p i) (t.claims claim i.castSucc)
        (t.roundPolys i) = true) ∧
      t.claims claim (Fin.last n) = CPoly.CMvPolynomial.eval t.challenges p := by
  have hnc : ∀ i : Fin n, t.claims claim i.succ = nextClaim (t.challenges i) (t.roundPolys i) :=
    fun i => rfl
  unfold AcceptsEvent isVerifierAccepts
  simp only [residualSum_full_eq_eval, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq, hnc, and_true, Fin.eta]

/-- The round polynomials of `rustProver`'s transcript are those of the
Rust messages on the challenges `r`. -/
theorem sc_iff_roundPolys (Ms : Fin n → RoundModel F)
    (msgs : (j : Fin n) → (Fin n → F) → Slice F)
    (hmc : ∀ (j : Fin n) (r r' : Fin n → F), (∀ i, i < j → r i = r' i) → msgs j r = msgs j r')
    (st : SumcheckProtocolStatement F n) (r : Fin n → F) (j : Fin n) :
    (proverTranscript ⟨n, Nat.lt_succ_self n⟩ st (rustProver Ms msgs) r).roundPolys j =
      EvalFormVerifier.ofUnivariate ((Ms j).full (runPoly Ms msgs st.claim j r)) := by
  rw [proverTranscript_round_polys]
  simp only [rustProver]
  congr 2
  unfold runPoly
  have hag : ∀ i : Fin n, i < j →
      (fun k : Fin n => if h : k.val < j.val then challengeSubset r j ⟨k.val, h⟩ else 0) i =
        r i := by
    intro i hi
    have hi' : i.val < j.val := hi
    simp [hi', challengeSubset]
  rw [hmc j _ r hag, runClaim_causal Ms msgs hmc st.claim _ r j.val (fun i hi => hag i hi)]

/-- The claims of `rustProver`'s transcript are the Rust run's claims. -/
theorem sc_iff_claims (Ms : Fin n → RoundModel F)
    (msgs : (j : Fin n) → (Fin n → F) → Slice F)
    (hmc : ∀ (j : Fin n) (r r' : Fin n → F), (∀ i, i < j → r i = r' i) → msgs j r = msgs j r')
    (st : SumcheckProtocolStatement F n) (r : Fin n → F) (j : ℕ) (h : j < n + 1) :
    (proverTranscript ⟨n, Nat.lt_succ_self n⟩ st (rustProver Ms msgs) r).claims st.claim
      ⟨j, h⟩ = runClaim Ms msgs st.claim r j := by
  cases j with
  | zero => rfl
  | succ j =>
    have hj : j < n := by omega
    show nextClaim (r ⟨j, hj⟩)
      ((proverTranscript ⟨n, Nat.lt_succ_self n⟩ st (rustProver Ms msgs) r).roundPolys
        ⟨j, hj⟩) = _
    rw [sc_iff_roundPolys Ms msgs hmc st r, nextClaim, EvalFormVerifier.eval_ofUnivariate,
      ← RoundModel.nextFun_full]
    simp only [runClaim, hj, _root_.dite_true, runPoly]

omit [Fintype F] [DecidableEq F] in
/-- One Rust step on the coin transcript accepts with next claim `c'` and
challenge `r j` iff the model's sum check holds and `c'` is the model's next
claim. -/
theorem sc_iff_step (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (Ms : Fin n → RoundModel F) (rs : Fin n → round.Round F)
    (hr : ∀ j, Represents (rs j) (Ms j))
    (msgs : (j : Fin n) → (Fin n → F) → Slice F)
    (hlen : ∀ j r, (msgs j r).val.length = (Ms j).msgLen)
    (r : Fin n → F) (j : Fin n) (c c' : F) :
    (∃ t' : ℕ, core_fns.verify_step inst (round.Round.Insts.Ark_scStepRule inst)
        (coinTranscript r) (rs j) j.val c (msgs j r) =
        ok (core.result.Result.Ok (c', r j), t')) ↔
      ((Ms j).sumFun ((Ms j).polyOf (msgs j r).val c) = c ∧
        c' = (Ms j).nextFun ((Ms j).polyOf (msgs j r).val c) (r j)) := by
  have hspec := verify_step_round inst hf (coinTranscript r)
    (fun t m => ⟨t, rfl⟩) (fun t => ⟨_, _, rfl⟩) (rs j) (Ms j) (hr j) j.val c
    (msgs j r) (hlen j r)
  constructor
  · rintro ⟨t', hrun⟩
    rw [hrun, WP.spec_ok] at hspec
    obtain ⟨hsum, hnext, -⟩ := hspec
    exact ⟨hsum, hnext⟩
  · rintro ⟨hsum, hnext⟩
    obtain ⟨⟨res, t'⟩, ha, hpa⟩ := triple_iff_exists_ok.1 (WP.spec_to_mvcgen hspec)
    cases res with
    | Ok p =>
      obtain ⟨next, ch⟩ := p
      obtain ⟨-, hn, t1, habs, hsq⟩ := hpa
      simp only [coinTranscript, ok.injEq] at habs
      subst habs
      simp only [coinTranscript, j.isLt, _root_.dite_true, ok.injEq, Prod.mk.injEq] at hsq
      obtain ⟨hch, -⟩ := hsq
      subst hch
      exact ⟨t', by rw [ha, hn, ← hnext]⟩
    | Err e => exact absurd hsum hpa.2

/-- **A run of the Rust verifier is a run of z-lean's sumcheck.** With
rounds whose domain is `st.domain` and whose degree bound `err` is at most
that of the variable in `p`, the extracted verifier accepts every step from
`st.claim` and ends with `p(r)` iff z-lean's verifier accepts the transcript
of `rustProver` on challenges `r`. -/
theorem rust_accepts_iff (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (Ms : Fin n → RoundModel F) (rs : Fin n → round.Round F)
    (hr : ∀ j, Represents (rs j) (Ms j))
    (msgs : (j : Fin n) → (Fin n → F) → Slice F)
    (hmc : ∀ (j : Fin n) (r r' : Fin n → F), (∀ i, i < j → r i = r' i) → msgs j r = msgs j r')
    (hlen : ∀ j r, (msgs j r).val.length = (Ms j).msgLen)
    (st : SumcheckProtocolStatement F n)
    (hdom : ∀ j, (Ms j).dom = st.domain)
    (hdeg : ∀ j, (Ms j).err ≤ indDegreeK st.polynomial j)
    (r : Fin n → F) :
    RustAccepts inst rs msgs st.claim r (CPoly.CMvPolynomial.eval r st.polynomial) ↔
      AcceptsOnChallenges ⟨n, Nat.lt_succ_self n⟩ st (rustProver Ms msgs) r := by
  rw [AcceptsOnChallenges_unfold, sc_iff_accepts]
  have hcl := sc_iff_claims Ms msgs hmc st r
  have hchk : ∀ i : Fin n,
      verifierCheck st.domain (indDegreeK st.polynomial i)
        ((proverTranscript ⟨n, Nat.lt_succ_self n⟩ st (rustProver Ms msgs) r).claims st.claim
          i.castSucc)
        ((proverTranscript ⟨n, Nat.lt_succ_self n⟩ st (rustProver Ms msgs) r).roundPolys i)
        = true ↔
      (Ms i).sumFun (runPoly Ms msgs st.claim i r) = runClaim Ms msgs st.claim r i.val := by
    intro i
    rw [sc_iff_roundPolys Ms msgs hmc st r i, show i.castSucc = ⟨i.val, by omega⟩ from rfl, hcl]
    exact sc_iff_check (Ms i) (hr i).wf _ (hdom i) _ (hdeg i) _
      ((Ms i).natDegree_polyOf (hr i).wf _ _) _
  have hlast : (proverTranscript ⟨n, Nat.lt_succ_self n⟩ st (rustProver Ms msgs) r).claims
      st.claim (Fin.last n) = runClaim Ms msgs st.claim r n := hcl n (by omega)
  simp only [hchk]
  rw [hlast, proverTranscript_challenges]
  have hstep := sc_iff_step inst hf Ms rs hr msgs hlen r
  unfold RustAccepts
  constructor
  · rintro ⟨cl, hcl0, hcln, hsteps⟩
    have hs := fun j : Fin n => (hstep j _ _).1 (hsteps j)
    have hcl' : ∀ j : ℕ, j ≤ n → cl j = runClaim Ms msgs st.claim r j := by
      intro j
      induction j with
      | zero => intro _; exact hcl0
      | succ j ih =>
        intro hj
        have hjn : j < n := by omega
        rw [(hs ⟨j, hjn⟩).2, ih (by omega)]
        simp only [runClaim, hjn, _root_.dite_true]
    refine ⟨fun i => ?_, ?_⟩
    · rw [runPoly, ← hcl' i i.isLt.le]
      exact (hs i).1
    · rw [← hcl' n le_rfl, hcln]
  · rintro ⟨hsum, hfin⟩
    refine ⟨runClaim Ms msgs st.claim r, rfl, hfin, fun j => (hstep j _ _).2 ⟨hsum j, ?_⟩⟩
    simp only [runClaim, j.isLt, _root_.dite_true]

/-- **Soundness of the Rust verifier as sumcheck.** If `st.claim` is not the
sum of `p` over `D^n`, then for every prover whose message in round `j`
depends only on the coins before `j`, the extracted verifier accepts every
step and ends with `p(r)` with probability at most `n · maxIndDegree p / |F|`
over uniform `r`. -/
theorem rust_sumcheck_soundness (inst : ark_interop.FieldElement F) (hf : FieldLawful inst)
    (Ms : Fin n → RoundModel F) (rs : Fin n → round.Round F)
    (hr : ∀ j, Represents (rs j) (Ms j))
    (msgs : (j : Fin n) → (Fin n → F) → Slice F)
    (hmc : ∀ (j : Fin n) (r r' : Fin n → F), (∀ i, i < j → r i = r' i) → msgs j r = msgs j r')
    (hlen : ∀ j r, (msgs j r).val.length = (Ms j).msgLen)
    (st : SumcheckProtocolStatement F n)
    (hdom : ∀ j, (Ms j).dom = st.domain)
    (hdeg : ∀ j, (Ms j).err ≤ indDegreeK st.polynomial j)
    (hne : st.claim ≠ honestClaim st.domain st.polynomial) :
    probOverChallenges (𝔽 := F) (n := n)
      (fun r => RustAccepts inst rs msgs st.claim r (CPoly.CMvPolynomial.eval r st.polynomial)) ≤
      soundnessError st.polynomial :=
  le_trans (prob_over_challenges_mono fun r hacc =>
      (rust_accepts_iff inst hf Ms rs hr msgs hmc hlen st hdom hdeg r).1 hacc)
    (soundness_dishonest st (rustProver Ms msgs) hne)

end ark_sc.refine
