#!/usr/bin/env bash
# Print the axioms of the headline theorems of the Reed–Solomon proofs and fail
# unless each depends on exactly Lean's three standard axioms. Run from
# anywhere after `lake build` in proofs/reed-solomon/lean.
set -euo pipefail

theorems=(
  ark_codes.refine.new_spec
  ark_codes.refine.encode_spec
  ark_codes.refine.encode_spec_of_new
  ark_codes.refine.encode_length_error
  ark_codes.refine.encode_rows_in_place_spec
  ark_codes.refine.encode_rows_in_place_spec_of_new
  ark_codes.refine.encode_rows_in_place_zero_rows
  ark_codes.refine.encode_rows_in_place_length_error
  ark_codes.refine.decode_spec
  ark_codes.refine.decode_length_error
  ark_codes.refine.min_distance_spec
  ark_codes.refine.radius_spec
  ark_codes.refine.generator_row_error_spec
  ark_codes.refine.encode_spec_of_affine
  ark_codes.refine.encode_rows_in_place_spec_of_affine
  ark_codes.refine.decode_spec_of_affine
  ark_codes.refine.generator_row_spec
  ark_codes.refine.encode_agrees_with_generator_row
  ark_codes.refine.generator_row_spec_of_affine
  ark_codes.refine.encode_agrees_with_generator_row_of_affine
)
standard='[propext, Classical.choice, Quot.sound]'

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
{
  echo 'import ReedSolomon'
  for t in "${theorems[@]}"; do echo "#print axioms $t"; done
} > "$work/axioms.lean"
for t in "${theorems[@]}"; do
  echo "'$t' depends on axioms: $standard"
done > "$work/expected"

cd "$(dirname "$0")/reed-solomon/lean"
# Lean wraps a long line; join continuation lines (they start with a space).
lake env lean "$work/axioms.lean" | perl -0pe 's/\n / /g' > "$work/actual"
cat "$work/actual"
if ! diff -u "$work/expected" "$work/actual"; then
  echo "axiom check failed: output differs from the expected lines above" >&2
  exit 1
fi
echo "axiom check passed: ${#theorems[@]} theorems"
