#!/usr/bin/env bash
# Print the axioms of the headline theorems of the subspace proofs and fail
# unless each depends on exactly Lean's three standard axioms. Run from
# anywhere after `lake build` in proofs/subspace/lean.
set -euo pipefail

theorems=(
  ArkTransforms.SubspaceModel.layers_encode
  ark_transforms.refine.forward_rows_encode
  ark_transforms.refine.forward_rows_encode_message
  ark_transforms.refine.affine_spec
  ark_transforms.refine.forward_rows_encode_of_affine
  ArkTransforms.SubspaceModel.Wpoly_eval_eq_zero_iff_mem_span
  ArkTransforms.SubspaceModel.independent_iff_Wpoly_ne_zero
  ArkTransforms.SubspaceModel.monomial_independent
  ark_transforms.refine.affine_spec_independent
  ark_transforms.refine.forward_rows_encode_rows
  ark_transforms.refine.forward_rows_encode_message_rows
  ark_transforms.refine.forward_rows_encode_rows_of_affine
  ark_transforms.refine.forward_rows_encode_message_rows_of_affine
  ark_transforms.refine.forward_rows_error_spec
  ark_transforms.refine.inverse_layer_spec
  ark_transforms.refine.inverse_rows_forward_rows
  ark_transforms.refine.forward_rows_inverse_rows
  ark_transforms.refine.inverse_rows_decode
  ark_transforms.refine.inverse_rows_rows_zero
  ark_transforms.refine.inverse_rows_length
  ArkTransforms.SubspaceModel.pt_ne
  ArkTransforms.SubspaceModel.range_encode_eq_reedSolomon
  ArkTransforms.SubspaceModel.encode_minDistance
  ArkTransforms.SubspaceModel.mem_code_iff_high_coeffs_zero
  ArkTransforms.SubspaceModel.encode_truncate
  ark_transforms.refine.inverse_rows_accepts_iff_codeword
  ark_transforms.refine.point_spec
  ark_transforms.refine.point_spec_of_affine
  ark_transforms.refine.log_size_spec_of_affine
  ark_transforms.refine.zook_level
  ark_transforms.refine.zook_level0
  ark_transforms.refine.zook_level1
  ark_transforms.refine.zook_level2
  ark_transforms.refine.zook_level3
  ark_transforms.refine.zook_w2
  ark_transforms.refine.level0_kept
  ark_transforms.refine.basis_row_spec
  ark_transforms.refine.basis_row_error_spec
  ark_transforms.refine.basis_row_spec_of_affine
  ArkTransforms.SubspaceModel.encode_eq_sum_basis
)
standard='[propext, Classical.choice, Quot.sound]'

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
{
  echo 'import Subspace'
  for t in "${theorems[@]}"; do echo "#print axioms $t"; done
} > "$work/axioms.lean"
for t in "${theorems[@]}"; do
  echo "'$t' depends on axioms: $standard"
done > "$work/expected"

cd "$(dirname "$0")/subspace/lean"
# Lean wraps a long line; join continuation lines (they start with a space).
lake env lean "$work/axioms.lean" | perl -0pe 's/\n / /g' > "$work/actual"
cat "$work/actual"
if ! diff -u "$work/expected" "$work/actual"; then
  echo "axiom check failed: output differs from the expected lines above" >&2
  exit 1
fi
echo "axiom check passed: ${#theorems[@]} theorems"
