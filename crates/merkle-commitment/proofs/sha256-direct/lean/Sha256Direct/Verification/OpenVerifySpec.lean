import Sha256Direct.Verification.Commit
import Sha256Direct.Verification.OvSpec

/-! The pure open/verify definitions are in `OvSpec.lean`, which depends only
on `CommitSpec.lean`; this file keeps the former import path for the proofs
that also need `Commit.lean`. -/
