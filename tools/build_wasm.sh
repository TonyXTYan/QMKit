#!/usr/bin/env bash
# Builds the WebAssembly that the benchmark page, demo/gpu/, times: the library's own module, and the stepper that keeps its wave, plain
# and with SIMD. Needs the pinned Rust toolchain (rust/rust-toolchain.toml); rustup fetches it.
#     tools/build_wasm.sh OUT     OUT/qmkit.wasm, OUT/stepper.wasm and OUT/stepper-simd.wasm
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
mkdir -p "${1:?usage: tools/build_wasm.sh OUT}"
out="$(cd "$1" && pwd)"
cd "$root/rust"
wasm=wasm32-unknown-unknown
cargo build -q --release --locked --target $wasm -p qmkit-wasm -p qmkit-stepper
cp target/$wasm/release/qmkit_wasm.wasm "$out/qmkit.wasm"
cp target/$wasm/release/qmkit_stepper.wasm "$out/stepper.wasm"
# A folder of its own, or the two builds would undo each other.
RUSTFLAGS="-C target-feature=+simd128" cargo build -q --release --locked --target $wasm --target-dir target/simd -p qmkit-stepper --features simd
cp target/simd/$wasm/release/qmkit_stepper.wasm "$out/stepper-simd.wasm"
printf 'WebAssembly written to %s\n' "$out"
