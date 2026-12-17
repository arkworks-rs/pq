/- Handwritten proofs about the extracted definitions.

hax creates this file once and never modifies anything under
`Verification/`.

* `Encode.lean`: `ReedSolomon::encode` and `encode_rows_in_place` over the
  subspace domain compute the novel-basis encoding.
* `Decode.lean`: `decode` is exact, `min_distance` is the minimum distance,
  and the encode and decode theorems for a domain built by `affine`.
* `GeneratorRow.lean`: `generator_row` writes the generator row, so the
  `LinearCode` law holds. -/
import ReedSolomon.Extraction
import ReedSolomon.Verification.Encode
import ReedSolomon.Verification.Decode
import ReedSolomon.Verification.GeneratorRow
