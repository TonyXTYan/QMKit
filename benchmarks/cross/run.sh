#!/usr/bin/env bash
# Run every available QMKit implementation through the same cases.
#     benchmarks/cross/run.sh [repeats] [warmups]
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
repeats="${1:-5}"
warmups="${2:-2}"
out="$root/benchmarks/cross/results"
mkdir -p "$out"
cd "$root"

# Drop last run's optional outputs so a skipped track cannot reuse them.
rm -f "$out/wasm.json" "$out/rust.json" "$out/rust-python.json" "$out/julia.json" "$out/wolfram.json" "$out/gpu.json" "$out/scars.json"

python3 benchmarks/cross/python.py --track qmkit --repeats "$repeats" --warmups "$warmups" > "$out/python.json"
node benchmarks/cross/node.mjs qmkit.js "$repeats" "$warmups" > "$out/js.json"

if command -v cargo >/dev/null; then
  (cd rust && cargo build --release --locked --target wasm32-unknown-unknown -p qmkit-wasm)
  node benchmarks/cross/node.mjs wasm "$repeats" "$warmups" > "$out/wasm.json"
  (cd benchmarks/cross/native && cargo build --release --locked)
  ./benchmarks/cross/native/target/release/qmkit-cross-bench "$repeats" "$warmups" > "$out/rust.json"
fi

if [[ -x "${QMKIT_RS_PYTHON:-}" ]]; then
  "$QMKIT_RS_PYTHON" benchmarks/cross/python.py --track qmkit_rs --repeats "$repeats" --warmups "$warmups" > "$out/rust-python.json"
elif python3 -c "import qmkit_rs" >/dev/null 2>&1; then
  python3 benchmarks/cross/python.py --track qmkit_rs --repeats "$repeats" --warmups "$warmups" > "$out/rust-python.json"
else
  echo "qmkit_rs is not installed; skip the Rust-backed Python track" >&2
fi

if command -v julia >/dev/null; then
  julia --project=julia benchmarks/cross/julia.jl "$repeats" "$warmups" > "$out/julia.json"
else
  echo "julia is not installed; skip the Julia track" >&2
fi

if [[ "$(wolframscript -code 1+1 2>/dev/null)" == 2 ]]; then
  VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 wolframscript -file benchmarks/cross/wolfram.wls "$repeats" "$warmups" > "$out/wolfram.json"
else
  echo "there is no wolframscript with a licence; skip the Wolfram track" >&2
fi

node benchmarks/cross/scars.mjs "$repeats" "$warmups" > "$out/scars.json"
if ! WEBGPU_MODULE="${WEBGPU_MODULE:-webgpu}" node benchmarks/cross/gpu.mjs "$repeats" "$warmups" > "$out/gpu.json"; then
  rm -f "$out/gpu.json"
  echo "GPU benchmark did not run" >&2
fi

files=("$out/python.json" "$out/js.json")
[[ -f "$out/wasm.json" ]] && files+=("$out/wasm.json")
[[ -f "$out/rust.json" ]] && files+=("$out/rust.json")
[[ -f "$out/rust-python.json" ]] && files+=("$out/rust-python.json")
[[ -f "$out/julia.json" ]] && files+=("$out/julia.json")
[[ -f "$out/wolfram.json" ]] && files+=("$out/wolfram.json")
[[ -f "$out/gpu.json" ]] && files+=("$out/gpu.json")
[[ -f "$out/scars.json" ]] && files+=("$out/scars.json")
python3 benchmarks/cross/report.py "${files[@]}" > "$out/RESULTS.md"
echo "Wrote $out/RESULTS.md"
