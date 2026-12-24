#!/usr/bin/env bash
# Builds the pages of the WebXR scenes into a folder that any static host can serve. tools/build_site.sh runs it.
#     tools/build_xr.sh OUT
# What the scenes share with the demos is copied to OUT/demo/, so that one mark covers all that a page here loads: tools/fresh.mjs.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
out="${1:?usage: tools/build_xr.sh OUT}"
mkdir -p "$out/kit" "$out/thumbs" "$out/demo/kit"
for f in "$root"/xr/*.js "$root"/xr/kit/*.js; do
  sed -e 's#"\.\./js/qmkit\.js"#"./demo/qmkit.js"#' -e 's#"\.\./demos/#"./demo/#' -e 's#"\.\./\.\./demos/#"../demo/#' "$f" > "$out/${f#"$root"/xr/}"
done
for f in "$root"/demos/*.js "$root"/demos/kit/*.js "$root"/demos/style.css; do
  f="${f#"$root"/demos/}"
  case "$f" in index.js|bundle.js|texcast.js|main.js|page.js|embed.js) continue ;; esac # for other pages than these
  sed 's#"\.\./js/#"./#; s#"\.\./\.\./js/#"../#; s#"\.\./\.\./rust/qmkit-wasm/js/#"../#' "$root/demos/$f" > "$out/demo/$f"
done
cp "$root"/js/*.js "$root/rust/qmkit-wasm/js/qmkit_wasm.js" "$root/LICENSE" "$root/rust/THIRD-PARTY.txt" "$out/demo/"
cp "$root/xr/style.css" "$out/style.css"
for f in "$root"/xr/thumbs/*.{mp4,webp}; do
  if [[ -e "$f" ]]; then cp "$f" "$out/thumbs/"; fi
done
node "$root/tools/xr_pages.mjs" "$out"
printf 'WebXR scenes written to %s\n' "$out"
