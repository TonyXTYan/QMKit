# QMKit
Shared quantum mechanics core library.

The design is in [`docs/design.md`](docs/design.md) and the API every track implements is in [`spec/api.md`](spec/api.md).
Units, the 1D grid, the 1D teaching toolkit, 2D wavepacket evolution with a vector potential, phase space, hydrogen, a
driven qubit, a Bell test, a quantum eraser, ghost imaging, paths, two-photon interference, quantum reference frames, a lattice
under a force, Grover's search, Shor's algorithm, a trapped-ion gate and the quantum Zeno effect are built twice, so the two tracks can be compared:

| Path | What |
|---|---|
| `spec/` | the API and conventions, shared by every implementation |
| `oracle/` | high-precision reference values (`generate.py`, mpmath) in `oracle.csv` |
| `python/qmkit/` | Python track, NumPy |
| `js/qmkit.js` | JavaScript track, one dependency-free ES module |
| `rust/qmkit-core/` | Rust track core |
| `rust/qmkit-wasm/` | the core compiled to WebAssembly, with its loader `js/qmkit_wasm.js` |
| `rust/qmkit-py/` | the core as the Python module `qmkit_rs`, built with maturin |
| `demos/` | a gallery that runs on `js/qmkit.js`: tunnelling, a double slit, Aharonov–Bohm, a quantum carpet, a cat state, hydrogen, the Bloch sphere, a Bell test, a quantum eraser, ghost imaging, the path integral, Hong–Ou–Mandel, quantum reference frames, Bloch oscillations, the quantum Zeno effect, Grover's search, Shor's algorithm and a trapped-ion gate |
| `demos/kit/` | what runs and draws them, in the gallery or in another project |
| `dist/` | the same as plain scripts for other projects: `qmkit-demos.js` and `qmkit.js`, written by `tools/bundle.mjs` |
| `examples/texcast/` | three demos on TeXCast slides |
| `tests/` | one Python suite and one JS suite, each run against both of its implementations |

## Demos

`python3 -m http.server` from the root of the repository, then open `/demos/`. There is no build step;
`tools/build_gallery.sh OUT` copies the page and `qmkit.js` into one folder for a static host. The page loads one font
from Google Fonts and works without it. Each demo has a tab with its own address, `#hydrogen` for one. It is built when first
opened, runs only while it shows, and keeps its settings and its place while another tab is open.

The gallery is only the first user of the demos. Each one can also run in any page, as SVG without a page, or on a
[TeXCast](https://github.com/TonyXTYan/TeXCast) slide, with its settings in the slide's `.tex`:

```js
mount(element, "bell", { params: { quality: 90 }, theme: "light" });   // live
still("bell", { time: 5000, width: 480, height: 280 });                // SVG text
```
```latex
\Component[script=qmkit-demos.js,width=88,height=56,params={time=30},at={2}{time=5000}]{qmkit-bell}
```

[`docs/demos.md`](docs/demos.md) is the guide, also to writing a new one, and `examples/texcast/` is a deck that works.

A demo is one file in `demos/`, its simulation there or in `demos/sim.js` with no drawing in it, and `demos/kit/` is what they
share. The surfaces and hydrogen's cloud use WebGL 2 where there is one and a flat 2D canvas where there is not. The rest are 2D.

## Checks

```
tools/check_all.sh
```

runs formatting, lints, the Rust tests, the wasm and `qmkit_rs` builds, both suites, the demos' physics, what every demo
promises to a project that uses it (`tests/js/kit.test.mjs`), and the gallery page. `QMKIT_STRICT=1` (set by the
script) makes a suite fail rather than skip when one of its implementations can't be loaded. There is no CI while the
repository is private, so run this before pushing.
