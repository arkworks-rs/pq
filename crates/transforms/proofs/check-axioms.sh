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
lake env lean "$work/axioms.lean" > "$work/actual"
cat "$work/actual"
if ! diff -u "$work/expected" "$work/actual"; then
  echo "axiom check failed: output differs from the expected lines above" >&2
  exit 1
fi
echo "axiom check passed: ${#theorems[@]} theorems"
