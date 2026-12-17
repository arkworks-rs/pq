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
* `Inverse.lean`: `inverse_rows` undoes `forward_rows` and interpolates.
* `Points.lean`: `point(i)` is the `i`-th point of the affine subspace.
* `ZookParams.lean`: the four code shapes of the Zook prover.
* `Distance.lean`: the code is z-lean's Reed–Solomon code, of minimum
  distance `2^m - k + 1`.
* `Decode.lean`: `inverse_rows` decides membership in the code.
* `BasisRow.lean`: `basis_row(i)` is the novel basis polynomials at point `i`.

See `../NOTES.md` for what is and is not proved. -/
import Subspace.Extraction
import Subspace.Verification.Model
import Subspace.Verification.Refine
import Subspace.Verification.Affine
import Subspace.Verification.Independence
import Subspace.Verification.Rows
import Subspace.Verification.Inverse
import Subspace.Verification.Distance
import Subspace.Verification.Points
import Subspace.Verification.ZookParams
import Subspace.Verification.Decode
import Subspace.Verification.BasisRow
