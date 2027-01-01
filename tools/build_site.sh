#!/usr/bin/env bash
# Builds the whole site, as it stands at tonyxtyan.github.io/QMKit/, into a folder that any static host can serve. Needs Node 20.19 or later,
# and Rust for the WebAssembly of the benchmark page.
#     tools/build_site.sh OUT        OUT/ is the grid, OUT/lab/<name>/ each lab, OUT/embed/<name>/ the same by itself, for a
#                                    frame on another page, OUT/xr/<name>/ each WebXR scene, OUT/revolutions/ the front page's film to play with and
#                                    OUT/docs/ the documentation.
#                                    OUT/demo/<name>/, where a lab was until January 2027, goes on to its new address, and OUT/demos/ to the grid. OUT/llms.txt lists the documentation as Markdown
# To look at it:
#     tools/build_site.sh /tmp/site && python3 -m http.server -d /tmp/site
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
out="${1:?usage: tools/build_site.sh OUT}"
"$root/tools/build_gallery.sh" "$out/lab" "$out/demos" "$out" "$out/demo"
"$root/tools/build_xr.sh" "$out/xr"
node "$root/tools/film_page.mjs" "$out/revolutions" "../lab/thumbs"
# For the demos in Rust and the benchmark page. Where it is missing JavaScript does the work, and they say so. So a site can be built without Rust, and a broken build of this part
# does not hold back the rest.
if ! command -v cargo > /dev/null || ! "$root/tools/build_wasm.sh" "$out/lab/gpu/wasm"; then
  rm -rf "$out/lab/gpu/wasm"
  echo "warning: the site has no WebAssembly, so its labs run in JavaScript alone" >&2
fi
# Read by tonyxtyan.github.io/previews/, which lists every site of the account.
sha="$(git -C "$root" rev-parse --short=7 HEAD 2>/dev/null || true)"
printf '{\n  "schema": 1,\n  "site": "QMKit",\n  "visibility": "public",\n  "previews": [\n    { "path": "./", "label": "QMKit labs", "branch": "main"%s }\n  ]\n}\n' \
  "${sha:+, \"sha\": \"$sha\"}" > "$out/previews.json"
"$root/tools/build_docs.sh" "$out/docs"
mv "$out/docs/llms.txt" "$out/llms.txt" # the list of the documentation for AI agents and other programs, at the top of the site
node "$root/tools/pages/lasting.mjs" "$out" # the last step: every picture, film and font has an address that changes only with it, so a visitor fetches it once
