#!/usr/bin/env bash
# Print the axioms of the headline theorems of the ark-sc verifier proofs and
# fail unless each depends on exactly Lean's three standard axioms. Run from
# anywhere after `lake build` in proofs/sc-verifier/lean.
set -euo pipefail

theorems=(
  ark_sc.refine.verifier_soundness
  ark_sc.refine.rust_accepts_iff
  ark_sc.refine.rust_sumcheck_soundness
  ark_sc.refine.vsbw_complete
  ark_sc.refine.vsbw_perfect_completeness
  ark_sc.refine.roundPolyOf_eq_honest
  ark_sc.refine.encode_coefficients_spec
  ark_sc.refine.vsbw_new_spec
  ark_sc.refine.vsbw_message_spec
  ark_sc.refine.vsbw_bind_spec
  ark_sc.refine.vsbw_finish_spec
  ark_sc.refine.verify_step_round
  ark_sc.refine.roundStep
  ark_sc.refine.coefficients_with_spec
  ark_sc.refine.values_with_spec
  ark_sc.refine.domain_sum_spec
  ark_sc.refine.set_eq_spec
  ark_sc.refine.with_eq_spec
)
standard='[propext, Classical.choice, Quot.sound]'

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
{
  echo 'import ScVerifier'
  for t in "${theorems[@]}"; do echo "#print axioms $t"; done
} > "$work/axioms.lean"
for t in "${theorems[@]}"; do
  echo "'$t' depends on axioms: $standard"
done > "$work/expected"

cd "$(dirname "$0")/sc-verifier/lean"
# Lean wraps a long line; join continuation lines (they start with a space).
lake env lean "$work/axioms.lean" | perl -0pe 's/\n / /g' > "$work/actual"
cat "$work/actual"
if ! diff -u "$work/expected" "$work/actual"; then
  echo "axiom check failed: output differs from the expected lines above" >&2
  exit 1
fi
echo "axiom check passed: ${#theorems[@]} theorems"
