#!/bin/sh
# Writes the slides that the labs come with and builds them with TeXCast, as PDF and as HTML, with its strict check.
#
#     tools/build_slides.sh PATH/TO/TeXCast OUT [name]     OUT/build/bloch.html, OUT/build/bloch.pdf and so on. Every lab with a slide, or the one named
#
# Needs what TeXCast needs for HTML and for figures drawn by a script: its docs/GETTING-STARTED.md says what.
set -eu
texcast="$(cd "$1" && pwd)/tools/texcast"
mkdir -p "$2"
out="$(cd "$2" && pwd)"
cd "$(dirname "$0")/.."
node tools/bundle.mjs --slide "${3:-all}" "$out"
cd "$out"
for deck in *.tex; do
  "$texcast" -S -m slides -H -P "$deck" > "$deck.log" 2>&1 || { tail -n 40 "$deck.log"; exit 1; }
  echo "built ${deck%.tex}"
done
