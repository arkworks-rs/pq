/- Handwritten proofs about the extracted definitions.

hax creates this file once and never modifies anything under
`Verification/`.

* `Model.lean`: the radix-2 transform as mathematics (bit reversal, the
  butterfly layers, evaluation on the coset, interpolation, distance).
* `Basics.lean`: the hypotheses on the caller's arithmetic, slice helpers,
  `check_shape`.
* `Construct.lean`: `coset` and `new`.
* `Points.lean`: `point`, `basis_row`, `log_size`.
* `Scale.lean`: `scale_entries` and the scaling of `inverse_rows`.
* `BitRev.lean`: the bit-reversal permutation.
* `Layer.lean`: one butterfly layer.
* `LayerOne.lean`: one butterfly layer on a single row.
* `Transform.lean`: `transform`.
* `Rows.lean`: `forward_rows` evaluates, `inverse_rows` interpolates, each
  undoes the other, and the error paths.
-/
import TwoAdic.Extraction
import TwoAdic.Verification.Basics
import TwoAdic.Verification.Model
import TwoAdic.Verification.Construct
import TwoAdic.Verification.Points
import TwoAdic.Verification.Scale
import TwoAdic.Verification.BitRev
import TwoAdic.Verification.Layer
import TwoAdic.Verification.LayerOne
import TwoAdic.Verification.Transform
import TwoAdic.Verification.Rows
