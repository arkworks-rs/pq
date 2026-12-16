/- Handwritten proofs about the extracted definitions.

hax creates this file once and never modifies anything under
`Verification/`.

* `SubspaceRows.lean`: `forward_rows` of the subspace domain on several rows
  (a ported copy; see its header).
* `Encode.lean`: `ReedSolomon::encode` and `encode_rows_in_place` over the
  subspace domain compute the novel-basis encoding. -/
import ReedSolomon.Extraction
import ReedSolomon.Verification.SubspaceRows
import ReedSolomon.Verification.Encode
