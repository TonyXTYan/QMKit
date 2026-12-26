#!/usr/bin/env bash
# Everything that must pass before a change is merged. .github/workflows/tests.yml runs it on every pull request, part by part.
#     tools/check_all.sh               library, demos, settings, pulses, julia and wolfram, one after the other: about a quarter of an hour
#     tools/check_all.sh demos pulses  only the parts named
#     tools/check_all.sh reference     regenerate oracle/oracle.csv and fail if it changed: about five minutes
#     tools/check_all.sh --oracle      the reference values, then everything else
# Run from anywhere. Node 20.19 or later is needed throughout. `library` also needs the pinned Rust toolchain (rust/rust-toolchain.toml,
# with the wasm32 target) and npm, and Python 3.10 or later with NumPy, SymPy, pytest, Hypothesis and maturin; `reference` needs Python with
# mpmath. Julia 1.10 or later and a wolframscript with a licence are optional: without them those packages are skipped, and the last line
# says so, but a part that was asked for by name fails. The Rust track's Python module is built into a throwaway virtual environment
# under rust/target/, so nothing is installed into your own Python.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
step() { printf '\n== %s\n' "$*"; }
py="${PYTHON:-python3}"
everything="library demos settings pulses julia wolfram"
case "${1:-}" in
  "")       parts=" $everything " ;;
  --oracle) parts=" reference $everything " ;;
  *)        parts=" $* "
            for part in "$@"; do
              [[ " reference $everything " == *" $part "* ]] || { echo "no part called $part; there are: reference $everything" >&2; exit 2; }
            done ;;
esac
part() { [[ "$parts" == *" $1 "* ]]; }
skipped=""
# Without its tool a part is left out, unless it was asked for by name.
skip() { [[ "$named" == no ]] || { echo "$2" >&2; exit 1; }; skipped+=" $1"; echo "skipped: $2"; }
named=no; [[ -z "${1:-}" || "$1" == --oracle ]] || named=yes

if part reference; then
step "oracle regenerates unchanged"
"$py" -I "$root/oracle/generate.py"
git -C "$root" diff --exit-code -- oracle/oracle.csv
fi

if part library; then
cd "$root/rust"
step "format";       cargo fmt --all -- --check; (cd qmkit-py && cargo fmt -- --check)
step "lint";         cargo clippy --workspace --all-targets --locked -- -D warnings
                     cargo clippy -p qmkit-wasm -p qmkit-stepper -p qmkit-rows --target wasm32-unknown-unknown --locked -- -D warnings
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
step "JS suite: qmkit.js and wasm";     QMKIT_STRICT=1 node tests/js/library.test.mjs
step "2D steps on the GPU";             node tests/js/webgpu.test.mjs   # on a GPU only where the npm package webgpu is there
step "Formulas proved in lean/";        QMKIT_STRICT=1 "$venv/bin/python" lean/bridge/compare.py
step "Feedback, derived with SymPy";    "$venv/bin/python" tests/symbolic/monitor.py; "$venv/bin/python" tests/symbolic/feedback.py
step "Quantum fluid, derived with SymPy"; "$venv/bin/python" tests/symbolic/fluid.py
step "The EPR argument, derived with SymPy"; "$venv/bin/python" tests/symbolic/epr.py
step "The Fermi sea, derived with SymPy";  "$venv/bin/python" tests/symbolic/fermi-sea.py
step "Three polarisers, derived with SymPy"; "$venv/bin/python" tests/symbolic/polarisers.py
step "Crystals and photon pairs";       node tests/js/crystals.test.mjs; "$venv/bin/python" tests/symbolic/spdc.py
step "Hofstadter butterfly, derived with SymPy"; "$venv/bin/python" tests/symbolic/hofstadter.py
step "Build a laser, derived with SymPy"; "$venv/bin/python" tests/symbolic/laser.py; "$venv/bin/python" tests/symbolic/laser-amplifier.py; "$venv/bin/python" tests/symbolic/laser-doubling.py
step "Perturbation theory, derived with SymPy"; "$venv/bin/python" tests/symbolic/perturb.py
step "Gauge theories";                  node tests/js/gauge.test.mjs; "$venv/bin/python" tests/symbolic/gauge.py; "$venv/bin/python" tests/symbolic/universe-dark.py; "$venv/bin/python" tests/symbolic/galaxy.py
step "Standard Model, derived with SymPy"; "$venv/bin/python" tests/symbolic/standard-model.py; "$venv/bin/python" tests/symbolic/standard-model-equations.py; "$venv/bin/python" tests/symbolic/two-loops.py
step "Quantum pool, derived with SymPy"; "$venv/bin/python" tests/symbolic/pool.py
step "A quantum field, derived with SymPy"; "$venv/bin/python" tests/symbolic/quantum-field.py
step "Teleportation, derived with SymPy"; "$venv/bin/python" tests/symbolic/teleport.py
step "Laser cooling, derived with SymPy"; "$venv/bin/python" tests/symbolic/cooling.py
step "Noether and symmetry, derived with SymPy"; "$venv/bin/python" tests/symbolic/noether.py
step "Benchmark: all tracks agree";     "$venv/bin/python" tools/bench.py run --tracks "python,js,wasm,rust,rust-python${WEBGPU_MODULE:+,webgpu}" --rounds 1 --repeats 1 --warmups 0 --min-ms 0
step "CPU and GPU benchmark";           tools/build_wasm.sh demos/gpu/wasm; QMKIT_STRICT=1 node tests/js/gpu-page.test.mjs
step "every demo on every backend";    QMKIT_STRICT=1 node tests/js/backends.test.mjs
step "Documentation: examples";         for track in qmkit qmkit_rs; do MPLBACKEND=agg "$venv/bin/python" tests/docs/examples.py "$track"; done
                                        node tests/docs/examples.mjs
                                        node tests/docs/examples.mjs rust/target/wasm32-unknown-unknown/release/qmkit_wasm.wasm
step "Wolfram paclet: Python's values";   "$venv/bin/python" wolfram/Tests/python.py --check      # needs no Wolfram
fi

cd "$root"
if part demos; then
step "Bundles";                         node tools/bundle.mjs --check
step "Every demo, the kit, the pages"
# A test file is found by its place, so a new one needs no line here. Each runs in a process of its own, several at a time.
node --test $(ls tests/js/demos/*.test.mjs | grep -v bragg) tests/js/{kit,choices,advanced,sound,style,gallery,xr}.test.mjs
step "Documentation: pages and links";  site="$(mktemp -d)"; tools/build_site.sh "$site"; rm -r "$site"; node tests/docs/pages.test.mjs
step "Documentation: what others copy"; node tests/docs/embed.test.mjs
fi

if part settings; then
step "Every setting of every demo, at both ends"
# Some take half a minute and most a second or two, so each demo is a process of its own, as many at a time as there are processors.
node tests/js/sliders.test.mjs --list | xargs -P "$(getconf _NPROCESSORS_ONLN)" -I{} node tests/js/sliders.test.mjs {}
fi

if part pulses; then
step "Bragg pulses"; node --test tests/js/demos/*bragg.test.mjs
fi

if part julia; then
step "Julia package"
if command -v julia > /dev/null; then
  julia --project=julia --startup-file=no -e 'using Pkg; Pkg.test()'
  "$py" tools/bench.py run --tracks julia --rounds 1 --repeats 1 --warmups 0 --min-ms 0
else skip Julia "there is no julia on this machine"; fi
fi

if part wolfram; then
step "Wolfram paclet"
if [[ "$(wolframscript -code 1+1 2> /dev/null)" == 2 ]]; then wolframscript -file wolfram/Tests/run.wls; wolframscript -file tests/symbolic/fluid.wls; wolframscript -file tests/symbolic/hofstadter.wls; wolframscript -file tests/symbolic/laser-amplifier.wls; wolframscript -file tests/symbolic/laser.wls; wolframscript -file tests/symbolic/standard-model.wls; wolframscript -file tests/symbolic/gauge.wls; wolframscript -file tests/symbolic/pool.wls; wolframscript -file tests/symbolic/teleport.wls; wolframscript -file tests/symbolic/galaxy.wls; wolframscript -file tests/symbolic/fermi-sea.wls; wolframscript -file tests/symbolic/polarisers.wls; wolframscript -file tests/symbolic/quantum-field.wls; wolframscript -file tests/symbolic/spdc.wls; wolframscript -file tests/symbolic/perturb.wls; "$py" tools/bench.py run --tracks wolfram --rounds 1 --repeats 1 --warmups 0 --min-ms 0
else skip Wolfram "there is no wolframscript with a licence on this machine"; fi
fi

printf '\n%s passed%s\n' "$([[ $named == no ]] && echo "all checks" || echo "$*:")" "${skipped:+, but these were skipped:$skipped}"
