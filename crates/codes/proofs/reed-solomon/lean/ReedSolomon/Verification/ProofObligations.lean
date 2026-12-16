/- Handwritten proofs about the extracted definitions.

hax creates this file once and never modifies anything under
`Verification/`.

* `Encode.lean`: `ReedSolomon::encode` and `encode_rows_in_place` over the
  subspace domain compute the novel-basis encoding. -/
import ReedSolomon.Extraction
import ReedSolomon.Verification.Encode
