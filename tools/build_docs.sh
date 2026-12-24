#!/usr/bin/env bash
# Builds the documentation into a folder that any static host can serve. Needs Node 20.19 or later.
#     tools/build_docs.sh OUT
# The first time it fetches two small packages from npm, pinned in tools/docs/package-lock.json: marked reads the Markdown and temml
# turns LaTeX into MathML. They run here only, and nothing of them is in the pages.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
out="${1:?usage: tools/build_docs.sh OUT}"
lock="$root/tools/docs/package-lock.json"
have="$root/tools/docs/node_modules/.qmkit-lock"
if ! cmp -s "$lock" "$have"; then
  npm ci --prefix "$root/tools/docs" --ignore-scripts --no-audit --no-fund --silent
  cp "$lock" "$have"
fi
node "$root/tools/docs/build.mjs" "$out"
