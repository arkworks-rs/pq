#!/usr/bin/env bash
# Print the axioms of the headline theorems of the sha256-direct proofs and
# fail unless each depends on exactly Lean's three standard axioms. Run from
# anywhere after `lake build` in proofs/sha256-direct/lean.
set -euo pipefail

theorems=(
  ark_mc.zmain.binding_collision
  ark_mc.rom.verify_rom
  ark_mc.rom.non_hiding_rom
  ark_mc.zmain.verify_z
  ark_mc.zmain.commit_z
  ark_mc.zmain.open_z
)
standard='[propext, Classical.choice, Quot.sound]'

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
{
  echo 'import Sha256Direct'
  for t in "${theorems[@]}"; do echo "#print axioms $t"; done
} > "$work/axioms.lean"
for t in "${theorems[@]}"; do
  echo "'$t' depends on axioms: $standard"
done > "$work/expected"

cd "$(dirname "$0")/sha256-direct/lean"
lake env lean "$work/axioms.lean" > "$work/actual"
cat "$work/actual"
if ! diff -u "$work/expected" "$work/actual"; then
  echo "axiom check failed: output differs from the expected lines above" >&2
  exit 1
fi
echo "axiom check passed: ${#theorems[@]} theorems"
