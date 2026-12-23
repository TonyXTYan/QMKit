# QMKit
Shared quantum mechanics core library.

The design is in [`docs/design.md`](docs/design.md) and the API every track implements is in [`spec/api.md`](spec/api.md).
Units, the 1D grid, the 1D teaching toolkit, 2D wavepacket evolution with a vector potential, phase space, hydrogen, a
driven qubit, a Bell test, a quantum eraser, ghost imaging, paths, two-photon interference, quantum reference frames, a lattice
under a force, Grover's search, Shor's algorithm, a trapped-ion gate, the quantum Zeno effect, atoms that bunch, large spins, a condensate and teleportation are built twice, so the two tracks can be compared:

| Path | What |
|---|---|
| `spec/` | the API and conventions, shared by every implementation |
| `oracle/` | high-precision reference values (`generate.py`, mpmath) in `oracle.csv` |
| `python/qmkit/` | Python track, NumPy |
| `js/qmkit.js` | JavaScript track, one dependency-free ES module |
| `rust/qmkit-core/` | Rust track core |
| `rust/qmkit-wasm/` | the core compiled to WebAssembly, with its loader `js/qmkit_wasm.js` |
| `rust/qmkit-py/` | the core as the Python module `qmkit_rs`, built with maturin |
| `demos/` | a gallery that runs on `js/qmkit.js`: tunnelling, a double slit, Aharonov–Bohm, a quantum carpet, a cat state, hydrogen, the Bloch sphere, a Bell test, a quantum eraser, ghost imaging, the path integral, Hong–Ou–Mandel, quantum reference frames, Bloch oscillations, the quantum Zeno effect, Grover's search, Shor's algorithm, a trapped-ion gate, Hanbury Brown–Twiss, Bose–Einstein condensation, Stern–Gerlach, spin squeezing and teleportation; and six to play with: a wavefunction sandbox, bowling, mini golf, a Galton board, an orbital sculptor and catch the electron |
| `demos/kit/` | what runs and draws them, on the site or in another project |
| `dist/` | the same as plain scripts for other projects: `qmkit-demos.js` and `qmkit.js`, written by `tools/bundle.mjs` |
| `examples/texcast/` | three demos on TeXCast slides |
| `tests/` | one Python suite and one JS suite, each run against both of its implementations |

## Demos

The site is a grid with a moving thumbnail for every demo, and a page of its own for each, such as `hydrogen/`. The grid has a part for
each `kind` of demo: educational, games and sandboxes, and utilities. To build it and look at it:

```
tools/build_gallery.sh /tmp/site/demo /tmp/site/demos && python3 -m http.server -d /tmp/site
```

The first folder is the site, which any static host can serve. The second, which can be left out, holds one page that sends the old
addresses, where the demos were tabs (`#hydrogen`), on to the new ones. All pages are written from `demos/all.js` by `tools/pages.mjs`, so a
new demo needs no other change. The grid runs no simulation: its thumbnails in `demos/thumbs/` are recorded ahead by
`tools/thumbs.mjs`, load as they are scrolled to, and stand still for readers who ask for less motion. A demo runs only while it is on
screen, and keeps its settings while another is looked at. The pages load one font from Google Fonts and work without it.

The site is only the first user of the demos. Each one can also run in any page, as SVG without a page, or on a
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
promises to a project that uses it (`tests/js/kit.test.mjs`), and the site's pages. `QMKIT_STRICT=1` (set by the
script) makes a suite fail rather than skip when one of its implementations can't be loaded. There is no CI while the
repository is private, so run this before pushing.
