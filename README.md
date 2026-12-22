# QMKit
Shared quantum mechanics core library.

The design is in [`docs/design.md`](docs/design.md) and the API every track implements is in [`spec/api.md`](spec/api.md).
Units, the 1D grid, the 1D teaching toolkit and 2D wavepacket evolution are built twice, so the two tracks can be
compared:

| Path | What |
|---|---|
| `spec/` | the API and conventions, shared by every implementation |
| `oracle/` | high-precision reference values (`generate.py`, mpmath) in `oracle.csv` |
| `python/qmkit/` | Python track, NumPy |
| `js/qmkit.js` | JavaScript track, one dependency-free ES module |
| `rust/qmkit-core/` | Rust track core |
| `rust/qmkit-wasm/` | the core compiled to WebAssembly, with its loader `js/qmkit_wasm.js` |
| `rust/qmkit-py/` | the core as the Python module `qmkit_rs`, built with maturin |
| `tests/` | one Python suite and one JS suite, each run against both of its implementations |

## Checks

```
tools/check_all.sh
```

runs formatting, lints, the Rust tests, the wasm and `qmkit_rs` builds, and both suites. `QMKIT_STRICT=1` (set by the
script) makes a suite fail rather than skip when one of its implementations can't be loaded. There is no CI while the
repository is private, so run this before pushing.
