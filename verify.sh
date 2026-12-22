#!/usr/bin/env bash
# Run under "lake env bash verify.sh" or with the pinned Lean and mathlib in the environment.
set -euo pipefail
mkdir -p .check
export LEAN_PATH="$PWD/.check:${LEAN_PATH:-}"
lean --version
for src in Pivot Moments Fusion Local Blocks Transfer TV Power Two Witness Lower Ranges Dual Triples Batches Rigidity Five; do
  echo "checking $src"
  lean -j2 -DwarningAsError=true -o ".check/$src.olean" "$src.lean"
done
