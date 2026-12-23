#!/usr/bin/env bash
# Everything that must pass before a change is committed. No workflow runs it yet.
#     tools/check_all.sh            all checks, both tracks
#     tools/check_all.sh --oracle   also regenerate oracle/oracle.csv and fail if it changed
# Run from anywhere. Needs the pinned Rust toolchain (rust/rust-toolchain.toml, with the wasm32 target), Python 3.10 or later with
# NumPy, pytest, Hypothesis and maturin (mpmath for --oracle), and Node 18 or later with npm. Julia 1.10 or later and a wolframscript
# with a licence are optional: without them those packages are skipped, and the last line says so. The Rust track's Python module is
# built into a throwaway virtual environment under rust/target/, so nothing is installed into your own Python.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
step() { printf '\n== %s\n' "$*"; }
py="${PYTHON:-python3}"

if [[ "${1:-}" == "--oracle" ]]; then
  step "oracle regenerates unchanged"
  "$py" -I "$root/oracle/generate.py"
  git -C "$root" diff --exit-code -- oracle/oracle.csv
fi

cd "$root/rust"
step "format";       cargo fmt --all -- --check && (cd qmkit-py && cargo fmt -- --check)
step "lint";         cargo clippy --workspace --all-targets --locked -- -D warnings
                     cargo clippy -p qmkit-wasm --target wasm32-unknown-unknown --locked -- -D warnings
                     (cd qmkit-py && cargo clippy --locked -- -D warnings)
step "Rust tests";   cargo test --workspace --locked -q
step "wasm build";   cargo build --release --locked --target wasm32-unknown-unknown -p qmkit-wasm
step "qmkit_rs";
venv="$root/rust/target/check-venv"
[[ -x "$venv/bin/python" ]] || "$py" -m venv --system-site-packages "$venv"
# If $py is itself in a virtual environment, "system" is the Python under it, so say where its packages are.
"$py" -c 'import sysconfig; print("\n".join({sysconfig.get_path(p) for p in ("purelib", "platlib")}))' \
  > "$("$venv/bin/python" -c 'import sysconfig; print(sysconfig.get_path("purelib"))')/caller.pth"
mkdir -p "$root/rust/target/wheels"
wheels="$(mktemp -d "$root/rust/target/wheels/XXXXXX")"   # a folder of its own: pip refuses two wheels of one version
(cd qmkit-py && maturin build -q --release --locked -i "$venv/bin/python" -o "$wheels")
"$venv/bin/python" -m pip install -q --force-reinstall --no-deps "$wheels"/qmkit_rs-*.whl

cd "$root"
step "Python suite: qmkit and qmkit_rs"; QMKIT_STRICT=1 "$venv/bin/python" -m pytest -q tests/python
step "JS suite: qmkit.js and wasm";     QMKIT_STRICT=1 node tests/js/test.mjs
step "2D steps on the GPU";             node tests/js/webgpu.test.mjs   # against a GPU only where the npm package webgpu is there
step "Formulas proved in lean/";        QMKIT_STRICT=1 "$venv/bin/python" lean/bridge/compare.py
step "GPU check";                       node tests/js/gpu-page.test.mjs
step "Bundles";                         node tools/bundle.mjs --check
step "Demo physics";                    node tests/js/demos.test.mjs
step "Demo physics, the later five";    node tests/js/more-demos.test.mjs
step "Demo physics, quantum computing"; node tests/js/quantum-computing.test.mjs
step "Demo physics, five more";         node tests/js/five-demos.test.mjs
step "Demos anywhere";                  node tests/js/kit.test.mjs
step "Demos to play with";              node tests/js/play.test.mjs
step "More demos to play with";         node tests/js/play-more.test.mjs
step "Bragg pulses";                    node tests/js/bragg.test.mjs
step "Superposed Bragg pulses";         node tests/js/superposed-bragg.test.mjs
step "The interferometer puzzle";       node tests/js/interferometer.test.mjs
step "WebXR scenes";                    node tests/js/xr.test.mjs
step "Demo pages";                      node tests/js/gallery.test.mjs
step "Documentation: pages and links";  docs="$(mktemp -d)"; tools/build_docs.sh "$docs"; rm -r "$docs"; node tests/docs/pages.test.mjs
step "Documentation: examples";         for track in qmkit qmkit_rs; do MPLBACKEND=agg "$venv/bin/python" tests/docs/examples.py "$track"; done
                                        node tests/docs/examples.mjs
                                        node tests/docs/examples.mjs rust/target/wasm32-unknown-unknown/release/qmkit_wasm.wasm
skipped=""
step "Julia package"
if command -v julia > /dev/null; then julia --project=julia --startup-file=no -e 'using Pkg; Pkg.test()'
else skipped+=" Julia"; echo "skipped: there is no julia on this machine"; fi
step "Wolfram paclet: Python's values";   "$venv/bin/python" wolfram/Tests/python.py --check      # needs no Wolfram
step "Wolfram paclet"
if [[ "$(wolframscript -code 1+1 2> /dev/null)" == 2 ]]; then wolframscript -file wolfram/Tests/run.wls
else skipped+=" Wolfram"; echo "skipped: there is no wolframscript with a licence on this machine"; fi

printf '\nall checks passed%s\n' "${skipped:+, but these were skipped:$skipped}"
