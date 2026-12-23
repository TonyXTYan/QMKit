#!/usr/bin/env bash
# Builds the demos' site, a grid and a page for each demo, into a folder that any static host can serve. Needs Node 18 or later.
#     tools/build_gallery.sh OUT             the site
#     tools/build_gallery.sh OUT FORWARD     and in FORWARD a page that sends old links on to it
#     tools/build_gallery.sh OUT FORWARD FRONT   the grid in FRONT instead: tools/build_site.sh does this
# The folders have to end up in the same places relative to each other as they are here. To look at it:
#     tools/build_gallery.sh /tmp/site/demo /tmp/site/demos && python3 -m http.server -d /tmp/site
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
out="${1:?usage: tools/build_gallery.sh OUT [FORWARD [FRONT]]}"
mkdir -p "$out/kit" "$out/thumbs"
for f in "$root"/demos/*.js "$root"/demos/kit/*.js "$root"/demos/style.css; do
  f="${f#"$root"/demos/}"
  case "$f" in index.js|bundle.js|texcast.js) continue ;; esac # for other projects, not for this page
  sed 's#"\.\./js/#"./#; s#"\.\./\.\./js/#"../#; s#"\.\./\.\./rust/qmkit-wasm/js/#"../#' "$root/demos/$f" > "$out/$f"
done
cp "$root"/js/*.js "$out/"
mkdir -p "$out/gpu" # a page that is not a demo: PAGES in tools/pages.mjs
for f in "$root"/demos/gpu/*.js; do sed 's#"\.\./\.\./js/#"../#; s#"\.\./\.\./rust/qmkit-wasm/js/#"../#' "$f" > "$out/gpu/${f##*/}"; done
cp "$root/rust/qmkit-wasm/js/qmkit_wasm.js" "$out/"
# Standalone pump game: no embeddable-demo bundle or recorded thumbnail required.
mkdir -p "$out/topological-conveyor"
cp "$root/demos/topological-conveyor/conveyor.css" "$out/topological-conveyor/"
for f in "$root"/demos/topological-conveyor/*.js; do sed 's#"\.\./\.\./js/#"../#' "$f" > "$out/topological-conveyor/${f##*/}"; done
cp "$root/demos/topological-conveyor/thumbnail.svg" "$out/thumbs/topological-conveyor.svg"
cp "$root/LICENSE" "$out/LICENSE"
for f in "$root"/demos/thumbs/*.{mp4,webp}; do
  if [[ -e "$f" ]]; then cp "$f" "$out/thumbs/"; fi
done
node "$root/tools/pages.mjs" "$@"
printf 'site written to %s\n' "$out"
