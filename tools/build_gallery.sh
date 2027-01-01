#!/usr/bin/env bash
# Builds the demos' site, a grid and a page for each demo, into a folder that any static host can serve. Needs Node 20.19 or later.
#     tools/build_gallery.sh OUT             the site
#     tools/build_gallery.sh OUT FORWARD     and in FORWARD a page that sends old links on to it
#     tools/build_gallery.sh OUT FORWARD FRONT   the grid in FRONT instead
#     tools/build_gallery.sh OUT FORWARD FRONT WAS   and in WAS, where the demos were before, a page for each that goes on to the new one: tools/build_site.sh does this
# The folders have to end up in the same places relative to each other as they are here. To look at it:
#     tools/build_gallery.sh /tmp/site/lab /tmp/site/demos && python3 -m http.server -d /tmp/site
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
out="${1:?usage: tools/build_gallery.sh OUT [FORWARD [FRONT [WAS]]]}"
. "$root/tools/demo_modules.sh"
mkdir -p "$out/thumbs" "$out/gpu"
node "$root/tools/media.mjs"
demo_modules "$out" index.js bundle.js texcast.js # these are for other projects
for f in "$root"/demos/gpu/*.js; do beside "$f" "$out/gpu/${f##*/}"; done # a page that is not a demo: PAGES in tools/pages.mjs
for f in "$root"/demos/thumbs/*.{mp4,webp}; do
  if [[ -e "$f" ]]; then cp "$f" "$out/thumbs/"; fi
done
node "$root/tools/strip_comments.mjs" "$out"
node "$root/tools/pages.mjs" "$@"
printf 'site written to %s\n' "$out"
