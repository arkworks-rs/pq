import Mathlib
import IOPKnowledge.StepSequence

/-! # The mathematics of one `Round`

A `Round` of ark-sc is one step of a claim reduction whose prover message
describes a polynomial `q` of degree `≤ n − 1` in a basis `B_0, …, B_{n−1}`:

* coefficient form: `B_i = X^i`;
* value form at points `x_0, …, x_{n−1}` (one may be infinity): `B_i` is the
  Lagrange polynomial of point `i` over the finite points, or, for infinity,
  `∏_k (X − x_k)` over the finite points (its coefficient is the leading
  coefficient of `q`).

The message is the coordinates `u_i` of `q`, with entry `omit` left out and
derived from the claim. The claim says `sumFun q = claim`, where `sumFun` is
`q(0) + q(1)`, `(1 − w) q(0) + w q(1)` (eq-factored, Gruen), or
`∑_{x ∈ domain} q(x)` (univariate skip). The next claim is
`scale r · q(r)` with `scale r = 1`, or `eq(w, r)` for the eq-factored form.

`roundStep` packages this as an `IOPKnowledge.StepSequence.Step`, so a chain
of rounds inherits `sequence_soundness_prob`.

Nothing here refers to the extraction: `Represents` in `Refines.lean` ties
the Rust struct to a `RoundModel`. -/

namespace ark_sc.refine

open Polynomial

variable {F : Type} [Field F]

/-- The parameters of a round, as its constructor received them. -/
structure RoundModel (F : Type) where
  /-- The number of basis entries: degree plus one. -/
  n : ℕ
  /-- The points of the value form (`none` is infinity); `[]` for the
  coefficient form. -/
  pts : List (Option F)
  /-- The summation domain of a univariate skip; `[]` for a Boolean round. -/
  domain : List F
  /-- The eq coordinate of Gruen's form. -/
  eq : Option F
  /-- The left-out entry (`omit` in the Rust). -/
  left : Option ℕ

namespace RoundModel

variable (M : RoundModel F)

/-- The finite points, in order. -/
def finite : List F := M.pts.filterMap id

/-- `∏_{k ≠ skip} (X − x_k)` over the finite points `xs`. -/
noncomputable def lagNum (xs : List F) (skip : Option ℕ) : F[X] :=
  ((List.range xs.length).filter (fun k => some k ≠ skip)).foldr
    (fun k p => (X - C (xs.getD k 0)) * p) 1

/-- `∏_{b ≠ a} (x_a − x_b)`. -/
def denom (xs : List F) (a : ℕ) : F :=
  ((List.range xs.length).filter (fun b => b ≠ a)).foldr
    (fun b p => (xs.getD a 0 - xs.getD b 0) * p) 1

/-- The index among the finite points of point `i`. -/
def finIndex (i : ℕ) : ℕ := ((M.pts.take i).filter Option.isSome).length

/-- The basis polynomial of entry `i`. -/
noncomputable def basis (i : ℕ) : F[X] :=
  if M.pts = [] then X ^ i
  else
    match M.pts.getD i none with
    | some _ => C (denom M.finite (M.finIndex i))⁻¹ * lagNum M.finite (some (M.finIndex i))
    | none => lagNum M.finite none

/-- The quantity the claim is about. -/
noncomputable def sumFun (q : F[X]) : F :=
  if M.domain ≠ [] then (M.domain.map q.eval).sum
  else
    match M.eq with
    | none => q.eval 0 + q.eval 1
    | some w => (1 - w) * q.eval 0 + w * q.eval 1

/-- The factor of the next claim: `1`, or `eq(w, r)`. -/
def scale (r : F) : F :=
  match M.eq with
  | none => 1
  | some w => (1 - w) * (1 - r) + w * r

/-- The weight of entry `i` in the claim. -/
noncomputable def weight (i : ℕ) : F := M.sumFun (M.basis i)

/-- The length of the message. -/
def msgLen : ℕ := if M.left.isSome then M.n - 1 else M.n

/-- The message entry that holds coordinate `i` (`i ≠ omit`). -/
def slot (i : ℕ) : ℕ :=
  match M.left with
  | some o => if i < o then i else i - 1
  | none => i

/-- The coordinates of the polynomial a message describes; the left-out one
is derived from the claim. -/
noncomputable def coords (msg : List F) (claim : F) (i : ℕ) : F :=
  match M.left with
  | some o =>
    if i = o then
      (claim - ((List.range M.n).filter (· ≠ o)).foldr
        (fun j s => M.weight j * msg.getD (M.slot j) 0 + s) 0) / M.weight o
    else msg.getD (M.slot i) 0
  | none => msg.getD i 0

/-- The polynomial a message describes. -/
noncomputable def polyOf (msg : List F) (claim : F) : F[X] :=
  (List.range M.n).foldr (fun i p => C (M.coords msg claim i) * M.basis i + p) 0

/-- The next claim from the polynomial and the challenge. -/
noncomputable def nextFun (q : F[X]) (r : F) : F := M.scale r * q.eval r

/-- The error count: the degree `n − 1`, plus one for the eq factor. Equal
to the Rust `agreement_bound` (`d` or `d + 1`). -/
def err : ℕ := match M.eq with
  | none => M.n - 1
  | some _ => M.n - 1 + 1

/-- The parameters every constructor of `Round` checks. -/
structure WellFormed : Prop where
  n_pos : 0 < M.n
  pts : M.pts = [] ∨
    (M.pts.length = M.n ∧ (M.pts.filter Option.isNone).length ≤ 1 ∧
      ((M.pts.filter Option.isNone).length = 1 → 2 ≤ M.n) ∧ M.finite.Nodup)
  domain_eq : M.domain = [] ∨ M.eq = none
  left : ∀ o, M.left = some o → o < M.n ∧ M.weight o ≠ 0

end RoundModel

open IOPKnowledge.StepRule IOPKnowledge.StepSequence

variable [Fintype F] [DecidableEq F]

/-- `nextFun` separates polynomials of degree `≤ n − 1` with error count
`err`. -/
theorem RoundModel.separates (M : RoundModel F) :
    Separates (Chal := F) M.nextFun (fun q : F[X] => q.natDegree ≤ M.n - 1) M.err := by
  intro h g hh hg hne
  have hd : (h - g).natDegree ≤ M.n - 1 := (natDegree_sub_le h g).trans (max_le hh hg)
  unfold RoundModel.err
  cases heq : M.eq with
  | none =>
    refine IOPKnowledge.RoundReduction.card_agree_le_poly h g _ hne hd _ fun a ha => ?_
    simpa [RoundModel.nextFun, RoundModel.scale, heq] using ha
  | some w =>
    set L : F[X] := C (1 - w) * (1 - X) + C w * X with hLdef
    have hL : ∀ r, L.eval r = (1 - w) * (1 - r) + w * r := by
      intro r
      simp [L]
    have hL0 : L ≠ 0 := by
      intro h0
      have h0' := hL 0
      have h1' := hL 1
      rw [h0] at h0' h1'
      simp at h0' h1'
      rw [← h1'] at h0'
      simp at h0'
    have hLd : L.natDegree ≤ 1 := by
      rw [hLdef]
      compute_degree
    refine IOPKnowledge.RoundReduction.card_agree_le_poly (L * h) (L * g) _
      (fun e => hne (mul_left_cancel₀ hL0 e)) ?_ _ fun a ha => ?_
    · rw [← mul_sub]
      refine natDegree_mul_le.trans ?_
      show _ ≤ M.n - 1 + 1
      omega
    · simp only [RoundModel.nextFun, RoundModel.scale, heq] at ha
      simp only [eval_mul, hL, ha]

/-- A round as a step of a claim reduction. -/
noncomputable def roundStep (M : RoundModel F) : Step F where
  Obj := F[X]
  Chal := F
  valid q := q.natDegree ≤ M.n - 1
  sum := M.sumFun
  next := M.nextFun
  err := M.err
  sep := M.separates

end ark_sc.refine
