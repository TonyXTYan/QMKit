#!/usr/bin/env bash
# Builds the pages of the WebXR scenes into a folder that any static host can serve. tools/build_site.sh runs it.
#     tools/build_xr.sh OUT
# What the scenes share with the demos is copied to OUT/demo/, so that one mark covers all that a page here loads: tools/fresh.mjs.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
out="${1:?usage: tools/build_xr.sh OUT}"
. "$root/tools/demo_modules.sh"
mkdir -p "$out/kit" "$out/thumbs"
node "$root/tools/media.mjs"
for f in "$root"/xr/*.js "$root"/xr/kit/*.js; do
  sed -e 's#"\.\./js/qmkit\.js"#"./demo/qmkit.js"#' -e 's#"\.\./demos/#"./demo/#' -e 's#"\.\./\.\./demos/#"../demo/#' "$f" > "$out/${f#"$root"/xr/}"
done
demo_modules "$out/demo" index.js bundle.js texcast.js main.js page.js embed.js # these are for other pages
cp "$root/xr/style.css" "$out/style.css"
for f in "$root"/xr/thumbs/*.{mp4,webp}; do
  if [[ -e "$f" ]]; then cp "$f" "$out/thumbs/"; fi
done
node "$root/tools/strip_comments.mjs" "$out"
node "$root/tools/xr_pages.mjs" "$out"
printf 'WebXR scenes written to %s\n' "$out"
