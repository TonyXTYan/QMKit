# QMKit
Shared quantum mechanics core library.

The design is in [`docs/design.md`](docs/design.md) and the API every track implements is in [`spec/api.md`](spec/api.md).
Units, the 1D grid, the 1D teaching toolkit, 2D wavepacket evolution with a vector potential, phase space, hydrogen, a
driven qubit, a Bell test, a quantum eraser, ghost imaging, paths, two-photon interference, quantum reference frames, a lattice
under a force and the quantum Zeno effect are built twice, so the two tracks can be compared:

| Path | What |
|---|---|
| `spec/` | the API and conventions, shared by every implementation |
| `oracle/` | high-precision reference values (`generate.py`, mpmath) in `oracle.csv` |
| `python/qmkit/` | Python track, NumPy |
| `js/qmkit.js` | JavaScript track, one dependency-free ES module |
| `rust/qmkit-core/` | Rust track core |
| `rust/qmkit-wasm/` | the core compiled to WebAssembly, with its loader `js/qmkit_wasm.js` |
| `rust/qmkit-py/` | the core as the Python module `qmkit_rs`, built with maturin |
| `demos/` | a gallery that runs on `js/qmkit.js`: tunnelling, a double slit, Aharonov–Bohm, a quantum carpet, a cat state, hydrogen, the Bloch sphere, a Bell test, a quantum eraser, ghost imaging, the path integral, Hong–Ou–Mandel, quantum reference frames, Bloch oscillations and the quantum Zeno effect |
| `tests/` | one Python suite and one JS suite, each run against both of its implementations |

## Demos

`python3 -m http.server` from the root of the repository, then open `/demos/`. There is no build step;
`tools/build_gallery.sh OUT` copies the page and `qmkit.js` into one folder for a static host. The page loads one font
from Google Fonts and works without it. `demos/sim.js` holds the physics and nothing else, and
`tests/js/demos.test.mjs` checks it against closed forms. The later five demos hold their simulations themselves, and
`tests/js/more-demos.test.mjs` checks those. The pictures use WebGL 2 where there is one (`demos/kit/surface.js`)
and a flat 2D canvas where there is not (`demos/kit/plain.js`); `tests/js/gallery.test.mjs` runs the page itself the second way.
Hydrogen's cloud is in `demos/kit/volume.js`. The Bloch sphere, the Bell test, the eraser and ghost imaging are drawn on a 2D canvas everywhere. Each demo
has a tab with its own address, `#hydrogen` for one. It is built when first opened, runs only while it shows, and keeps its
settings and its place while another tab is open.

## Checks

```
tools/check_all.sh
```

runs formatting, lints, the Rust tests, the wasm and `qmkit_rs` builds, and both suites. `QMKIT_STRICT=1` (set by the
script) makes a suite fail rather than skip when one of its implementations can't be loaded. There is no CI while the
repository is private, so run this before pushing.
