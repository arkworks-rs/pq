/- Handwritten proofs about the extracted definitions.

hax creates this file once and never modifies anything under
`Verification/`.

* `Model.lean`: the layered butterfly computes the novel-basis encoding.
* `Refine.lean`: the extracted `forward_rows` (one row) runs those layers,
  so it computes the encoding.
* `Affine.lean`: the extracted `affine` builds the tables `Refine.lean`
  assumes.
* `Independence.lean`: `affine` rejects a basis exactly when it is linearly
  dependent over GF(2).
* `Rows.lean`: `forward_rows` on any number of rows encodes every row.

See `../NOTES.md` for what is and is not proved. -/
import Subspace.Extraction
import Subspace.Verification.Model
import Subspace.Verification.Refine
import Subspace.Verification.Affine
import Subspace.Verification.Independence
import Subspace.Verification.Rows
