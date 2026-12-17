/- Handwritten proofs about the extracted definitions.

hax creates this file once and never modifies anything under
`Verification/`.

* `Model.lean`: a round as a step of a claim reduction (`roundStep`), with
  its error count proved (`RoundModel.separates`).
* `ModelFacts.lean`: linearity and the degree bound of the polynomial a
  message describes; a left-out entry makes the claim hold.
* `Basics.lean`: the hypotheses on the caller's field impl; `Represents`,
  which ties a Rust `Round` to its model.
* `RoundSpec.lean`: `basis_at`, `message_len`, `check_row`, `next_rows`.
* `Constructors.lean`: every `Round` a constructor returns represents a
  well-formed model round.
* `StepSpec.lean`: one `verify_step` with a `Round` (`verify_step_round`).
* `Soundness.lean`: a run of `verify_step` calls is sound, with the bound
  of z-lean's `sequence_soundness_prob` (`verifier_soundness`).
* `Sumcheck.lean`: such a run is a run of z-lean's sumcheck protocol
  (`rust_accepts_iff`), so it has z-lean's soundness bound
  (`rust_sumcheck_soundness`).
* `ProverModel.lean`, `ProverSums.lean`: the in-memory prover on tables, and
  its round polynomial as z-lean's honest one (`roundPolyOf_eq_honest`).
* `EncodeSpec.lean`: `Round::encode_coefficients` writes a message that
  describes its polynomial.
* `VsbwSpec.lean`, `VsbwMessage.lean`: `Vsbw::new`, `bind`, `finish` and
  `message` with `Product`.
* `VsbwComplete.lean`: completeness of `Vsbw` against the extracted
  verifier (`vsbw_complete`, `vsbw_perfect_completeness`).
See `../NOTES.md` for what is and is not proved. -/
import ScVerifier.Extraction
import ScVerifier.Verification.Model
import ScVerifier.Verification.ModelFacts
import ScVerifier.Verification.Basics
import ScVerifier.Verification.RoundSpec
import ScVerifier.Verification.Constructors
import ScVerifier.Verification.StepSpec
import ScVerifier.Verification.Soundness
import ScVerifier.Verification.Sumcheck
import ScVerifier.Verification.ProverModel
import ScVerifier.Verification.ProverSums
import ScVerifier.Verification.EncodeSpec
import ScVerifier.Verification.VsbwSpec
import ScVerifier.Verification.VsbwMessage
import ScVerifier.Verification.VsbwComplete
