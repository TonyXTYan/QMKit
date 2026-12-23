#!/usr/bin/env bash
# Builds the pages of the WebXR scenes into a folder beside the demos, whose scripts they share. tools/build_site.sh runs it.
#     tools/build_xr.sh OUT        with the demos already in OUT/../demo
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
out="${1:?usage: tools/build_xr.sh OUT}"
mkdir -p "$out/kit" "$out/thumbs"
for f in "$root"/xr/*.js "$root"/xr/kit/*.js; do
  sed -e 's#"\(\.\./\)\{1,2\}js/qmkit\.js"#"\1demo/qmkit.js"#' -e 's#"\(\(\.\./\)\{1,2\}\)demos/#"\1demo/#' "$f" > "$out/${f#"$root"/xr/}"
done
cp "$root/xr/style.css" "$out/style.css"
for f in "$root"/xr/thumbs/*.{mp4,webp}; do
  if [[ -e "$f" ]]; then cp "$f" "$out/thumbs/"; fi
done
node "$root/tools/xr_pages.mjs" "$out"
printf 'WebXR scenes written to %s\n' "$out"
