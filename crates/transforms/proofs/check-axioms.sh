#!/usr/bin/env bash
# Print the axioms of the headline theorems of the subspace and two-adic
# proofs and fail unless each depends on exactly Lean's three standard
# axioms. Run from anywhere after `lake build` in proofs/subspace/lean and
# proofs/two-adic/lean.
set -euo pipefail

subspace=(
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
two_adic=(
  ArkTransforms.TwoAdicModel.layers_eval
  ArkTransforms.TwoAdicModel.forward_eval
  ArkTransforms.TwoAdicModel.forward_eq_reedSolomonEncode
  ArkTransforms.TwoAdicModel.inverse_eval
  ArkTransforms.TwoAdicModel.forward_inverse
  ArkTransforms.TwoAdicModel.coset_check_iff
  ArkTransforms.TwoAdicModel.point_injective
  ArkTransforms.TwoAdicModel.evalCode_eq_linearMap
  ArkTransforms.TwoAdicModel.evalCode_minDistance
  ark_transforms.refine.coset_spec
  ark_transforms.refine.new_spec
  ark_transforms.refine.hasOrder_iff
  ark_transforms.refine.point_spec
  ark_transforms.refine.log_size_spec
  ark_transforms.refine.basis_row_spec
  ark_transforms.refine.forward_rows_eval
  ark_transforms.refine.forward_rows_evalCode
  ark_transforms.refine.inverse_rows_interpolate
  ark_transforms.refine.inverse_rows_eval
  ark_transforms.refine.inverse_rows_forward_rows
  ark_transforms.refine.forward_rows_inverse_rows
  ark_transforms.refine.forward_rows_error_spec
  ark_transforms.refine.inverse_rows_error_spec
)
standard='[propext, Classical.choice, Quot.sound]'
here=$(cd "$(dirname "$0")" && pwd)

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# check <project directory> <library> <theorem>...
check() {
  local project=$1 library=$2
  shift 2
  {
    echo "import $library"
    for t in "$@"; do echo "#print axioms $t"; done
  } > "$work/axioms.lean"
  for t in "$@"; do
    echo "'$t' depends on axioms: $standard"
  done > "$work/expected"
  # Lean wraps a long line; join continuation lines (they start with a space).
  (cd "$here/$project/lean" && lake env lean "$work/axioms.lean") \
    | perl -0pe 's/\n / /g' > "$work/actual"
  cat "$work/actual"
  if ! diff -u "$work/expected" "$work/actual"; then
    echo "axiom check failed ($project): output differs from the expected lines above" >&2
    exit 1
  fi
  echo "axiom check passed ($project): $# theorems"
}

check subspace Subspace "${subspace[@]}"
check two-adic TwoAdic "${two_adic[@]}"
