#!/usr/bin/env bash
# Run all standalone Python symbolic checks (also called by the library part of check_all.sh).
# Needs NumPy, SymPy, mpmath and Node, but no Rust build or Wolfram licence.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
py="${1:-${PYTHON:-python3}}"
# Every top-level Python file in tests/symbolic/ is a standalone check, without arguments.
# Keep helpers and scripts that require extra tools or arguments elsewhere; fixture-writing flags are never passed here.
for derivation in tests/symbolic/*.py; do
  printf '\n== %s\n' "$derivation"
  "$py" "$derivation"
done
