# The scripts of the demos and all that they import, as a site has them: demos/ itself in one folder with js/ and the loader of the
# WebAssembly, so that the site needs no folders above it. build_gallery.sh and build_xr.sh read this file.
#     demo_modules OUT SKIP…     SKIP are files of demos/ that this site has no use for
demo_modules() {
  local out="$1" f skip
  shift
  mkdir -p "$out/kit" "$out/parts" "$out/fonts"
  cp "$root"/demos/fonts/* "$out/fonts/"
  for f in "$root"/demos/*.js "$root"/demos/{kit,parts}/*.js; do
    f="${f#"$root"/demos/}"
    for skip in "$@"; do [[ "$f" != "$skip" ]] || continue 2; done
    beside "$root/demos/$f" "$out/$f"
  done
  cp "$root"/js/*.js "$root/rust/qmkit-wasm/js/qmkit_wasm.js" "$out/"
  # All labs load qmkit.js. Omit its single-line API comments on the site only, keeping the licence and the line numbers.
  sed 's@^[[:blank:]]*/\*\*[^*]*\*/[[:blank:]]*$@@' "$root/js/qmkit.js" > "$out/qmkit.js"
  cp "$root/LICENSE" "$root/rust/THIRD-PARTY.txt" "$out/" # the second for the WebAssembly
}
# One script, with the addresses of js/ and of the loader changed to where demo_modules puts them.
beside() { sed 's#"\.\./js/#"./#; s#"\.\./\.\./js/#"../#; s#"\.\./\.\./rust/qmkit-wasm/js/#"../#' "$1" > "$2"; }
