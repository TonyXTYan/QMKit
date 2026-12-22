#!/usr/bin/env bash
# Collects the demo gallery and the one library file it needs into a folder that any static host can serve.
#     tools/build_gallery.sh OUT
# To run it from the repository instead: python3 -m http.server, then open /demos/. It has no build step.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
out="${1:?usage: tools/build_gallery.sh OUT}"
mkdir -p "$out/kit"
cd "$root/demos"
for f in index.html style.css *.js kit/*.js; do
  case "$f" in index.js|bundle.js|texcast.js) continue ;; esac # for other projects, not for this page
  sed 's#"\.\./js/qmkit\.js"#"./qmkit.js"#' "$f" > "$out/$f"
done
cp "$root/js/qmkit.js" "$out/qmkit.js"
printf 'gallery written to %s\n' "$out"
