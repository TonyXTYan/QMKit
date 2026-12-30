# QMKit

QMKit solves the Schrödinger equation in one and two dimensions, and follows atoms, spins, light and qubits as they evolve, lose energy
and are measured. It goes from tunnelling and the hydrogen atom to entanglement, quantum algorithms and cold atoms.

It is for teaching and for simulation: a library in Python, JavaScript and Rust, with the textbook systems in closed form, and a gallery of
labs that run on it in the browser.

**[See the labs](https://tonyxtyan.github.io/QMKit/)**: 72 of them, from tunnelling and the hydrogen atom to Bell tests,
Shor's algorithm and quantum mini golf, and [two on questions from research](https://tonyxtyan.github.io/QMKit/#research).

**[Read the documentation](https://tonyxtyan.github.io/QMKit/docs/)**: how to install and use it, how the methods work, the physics each module computes,
and the whole API. AI agents and other programs find it as Markdown in [`llms.txt`](https://tonyxtyan.github.io/QMKit/llms.txt).

**Status: version 0.1.0, early.** What is here is tested, but names may still change. Nothing is on PyPI, npm or crates.io yet. MIT licence.

## What it covers

| Area | Modules |
|---|---|
| Foundations | `units`, `Grid`, `Grid2D`, `fourier` |
| Around a formula | `units.convert`, `uncertainty` (errors through any calculation) and `conventions` (what a textbook writes differently) |
| One dimension | `wells`, `scatter`, `packets`, `superpose`, `solve1d`, `evolve1d`, `lattice` |
| Two dimensions | `solve2d`, eigenstates between walls of any shape; `evolve2d`, with absorbing edges, a vector potential and atoms that push on each other; `fluid`, a flat quantum fluid with its vortices, its energies by scale and a loop that calms it |
| Atoms and spins | `hydrogen`, `qubit`, `spin`, `hbt`, `condensate`, `fermi`, `bragg`, `cooling` |
| Foundations of quantum theory | `phase_space`, `bell`, `eraser`, `ghost`, `paths`, `hom`, `frames`, `zeno` |
| Quantum fields | `field`, a free field on a line whose particles have a mass or none: its waves, one particle, a ripple of many, and empty space |
| Small systems, up to about 60 states | `matrix`, `density`, `lindblad`, `fock`, `cavity`, with loss, single runs and continuous measurement; `feedback`, an oscillator that is watched and steered; `levels` that change in time; `perturb`, perturbation theory to any order; `hubbard`, bosons on a few sites |
| Quantum information | `grover`, `shor`, `ions`, `teleport` |

Everything is built twice, so that the two can be compared: a Python track (NumPy, with a JavaScript module beside it) and a Rust track
(WebAssembly for the browser, `qmkit_rs` for Python). Beside them stand a Julia package and a Wolfram Language paclet, with formulas where
there are any. One [API](spec/api.md) describes them all, and every one has to reproduce the same
high-precision reference values. [`docs/notes/design.md`](docs/notes/design.md) says why, and what is planned.

## Use it

**Python** (3.10 or later, needs NumPy):

```sh
pip install "qmkit @ git+https://github.com/TonyXTYan/QMKit#subdirectory=python"
```

```python
import qmkit as qm

qm.wells.infinite(L=1).energy(1)              # 4.9348, in units where ħ = m = 1
qm.scatter.barrier(V0=6, a=0.5).T(4.5)        # 0.4393

# the same barrier, met by a wavepacket
grid = qm.Grid.periodic(512, 80)
packet = qm.packets.free_gaussian(sigma0=1, x0=-15, k0=3)
step = qm.evolve1d.split_step(grid, V=6 * grid.coverage(0, 0.5), dt=0.005)
psi = step.step(packet.psi(grid.x), 2000)
grid.integrate(abs(psi) ** 2 * (grid.x > 0.5))   # 0.4409 gets through
```

**JavaScript:** [`js/qmkit.js`](js/qmkit.js) is one ES module with no dependencies. Copy it, or use the plain script `dist/qmkit.js`, which
sets `window.QMKit`.

```js
import * as qm from "./qmkit.js";

qm.wells.infinite({ L: 1 }).energy(1);            // 4.9348
qm.scatter.barrier({ V0: 6, a: 0.5 }).T(4.5);     // 0.4393
```

**Rust:** the crate `qmkit-core` in [`rust/`](rust), which needs only `rustfft`.

**Julia:** the package in [`julia/`](julia), as in `qm.energy(qm.Wells.infinite(L = 1), 1)`. Its [README](julia/README.md) says how names carry over.

**Wolfram Language:** the paclet in [`wolfram/`](wolfram), as in `WellsInfinite[L]["energy", n]`, which gives the formula. Its
[README](wolfram/README.md) says how names carry over.

## Labs

The front page of the site is a grid with a moving thumbnail for every lab, and each has a page of its own. The grid has a part for each `kind`: educational,
games and sandboxes, research, and utilities. Labs were called demos at first, and the code, the files and the addresses still say `demo`. To build it and look at it (Node 20.19 or later):

```sh
tools/build_site.sh /tmp/site && python3 -m http.server -d /tmp/site
```

The short film beside the name is a stand-in, the recorded thumbnail of the hydrogen lab, until QMKit has a film of its own. `FILM` in
[`tools/pages.mjs`](tools/pages.mjs) says which lab it is, and is the one place to change.

[`pages.yml`](.github/workflows/pages.yml) publishes it from `main`, and a branch `claude/dev`, if there is one, as a preview at
[`claude-dev/`](https://tonyxtyan.github.io/QMKit/claude-dev/) that leaves the site itself alone.

Under "WebXR Experience" the site also has scenes to stand inside, in a headset such as Apple Vision Pro. They live in [`xr/`](xr), and
[`docs/demos.md`](docs/demos.md#in-a-headset) says how they are made.

The site is only the first user of the labs. Each one can also run in any page, as SVG without a page, or on a
[TeXCast](https://github.com/TonyXTYan/TeXCast) slide, with its settings in the slide's `.tex`:

```html
<iframe src="https://tonyxtyan.github.io/QMKit/embed/bell/?quality=90&theme=light" title="A Bell test" style="width: 100%; height: 480px; border: 0"></iframe>
```
```js
mount(element, "bell", { params: { quality: 90 }, theme: "light" });   // live
still("bell", { time: 5000, width: 480, height: 280 });                // SVG text
```
```latex
\Component[script=qmkit-demos.js,width=88,height=56,params={time=30},at={2}{time=5000}]{qmkit-bell}
```

**[In your own page or slides](docs/embed.md)** has each of these ready to copy, and every lab's settings are [listed](https://tonyxtyan.github.io/QMKit/docs/settings/). [`docs/demos.md`](docs/demos.md) is for those who write code with the labs, or a new one, and [`examples/texcast/`](examples/texcast) is a deck that works.

Each lab's page says what is computed, what is only drawn, and where the model stops. The surfaces and clouds use WebGL 2 where there is
one and a flat picture where there is not. The pages load one font from Google Fonts and work without it.

## What is where

| Path | What |
|---|---|
| `spec/` | the API and conventions, shared by every implementation |
| `oracle/` | high-precision reference values (`generate.py`, mpmath) in `oracle.csv` |
| `python/qmkit/` | Python track, NumPy |
| `js/qmkit.js` | JavaScript track, one dependency-free ES module |
| `js/stirap.js` | stimulated Raman adiabatic passage, for one lab. In JavaScript only, so not a part of the library |
| `js/free-flight.js` | free flight into the far field, for one lab. In JavaScript only, so not a part of the library |
| `js/fluid.js` | a two-dimensional quantum fluid with vortices, beams and a loop, and its spectra, for one lab. `js/fluid-rust.js` has its passes from `rust/qmkit-rows`. What is of use beyond that lab is in the library, as `fluid` |
| `js/rice-mele.js` | a Thouless pump, for one lab. In JavaScript only, so not a part of the library |
| `js/gauge.js` | gauge theories by the list: anomalies, and couplings that run. In JavaScript only, behind the lab in which you build your own universe |
| `js/crystals.js` | nonlinear crystals: refractive indices from papers, phase matching, photon pairs and frequency doubling. In JavaScript only, behind the lab about photon pairs |
| `rust/qmkit-core/` | Rust track core |
| `rust/qmkit-wasm/` | the core compiled to WebAssembly, with its loader `js/qmkit_wasm.js` |
| `rust/qmkit-stepper/` | one 2D stepper in WebAssembly that keeps its wave, for the labs and the benchmark page |
| `rust/qmkit-rows/` | the passes of `js/fluid.js` in WebAssembly, for the quantum fluid, the camera's picture of the photon pairs, and the sums of the quantum field lab |
| `rust/qmkit-py/` | the core as the Python module `qmkit_rs`, built with maturin |
| `julia/` | the Julia package, with its own tests |
| `wolfram/` | the Wolfram Language paclet, with its own tests |
| `demos/` | one file for each lab, called by its name, and what puts them on a page: `all.js` lists them, `index.js` is what another project imports |
| `demos/parts/` | what several labs share, such as `sim.js`, `table.js` and Wigner functions of mixed states in `phase-space.js`, and the second file of a long one |
| `demos/kit/` | what runs and draws them, on the site or in another project |
| `demos/gpu/`, `demos/thumbs/` | the CPU and GPU benchmark, a page of its own, and the recorded thumbnails, which are on the branch [`assets-only`](https://github.com/TonyXTYan/QMKit/tree/assets-only) and come from there by `tools/media.mjs`, like the live version of the front page's film, `films/` |
| [`assets-only`](https://github.com/TonyXTYan/QMKit/tree/assets-only) | a branch and not a folder: the thumbnails, the front page's film to play with, and the results of long runs, so far flux tubes in lattice QCD |
| `xr/` | the WebXR scenes, with what they share in `xr/kit/` |
| `dist/` | the library and the labs as plain scripts for other projects, written by `tools/bundle.mjs` |
| `examples/texcast/` | three labs on TeXCast slides, and [the film of the front page](examples/texcast/revolutions/README.md) |
| `docs/` | the documentation, which `tools/build_docs.sh` turns into pages together with `spec/`, and into Markdown for programs. `docs/notes/` has the design and plans, which are not pages |
| `tests/` | one Python suite and one JavaScript suite (`library.test.mjs`), each run against both of its implementations. `tests/js/demos/` has a file for each lab, the rest of `tests/js/` what all labs share and the site |
| `lean/` | Lean proofs about the algorithms, with [a list of what is proved about each function](lean/coverage.md), and a check that the code computes what they prove |
| `benchmarks/solver/` | how long four of the implementations take over the same 29 cases, and how close they come |
| `benchmarks/cross/` | the same work timed in every implementation, by `tools/bench.py`, which also compares two runs |
| `tools/` | the builds, `bench.py` and `check_all.sh` |

To change something, read [`AGENTS.md`](AGENTS.md) first. It is short, and meant for people too.

## Checks

```sh
pip install numpy pytest hypothesis maturin sympy
tools/check_all.sh
```

It also needs [rustup](https://rustup.rs), which fetches the pinned toolchain by itself, and Node 20.19 or later. It runs formatting, lints,
the Rust tests, the WebAssembly and `qmkit_rs` builds, both suites, the labs' physics, what every lab promises to a project that uses it,
and the site's pages. Where there is a `julia` (1.10 or later), or a `wolframscript` with a licence, it tests those packages too, and otherwise it says that it did not. `--oracle` also works the reference values out again (needs `mpmath`, a few minutes). Name one or more parts, as in `tools/check_all.sh demos`, to run only those.

[`tests.yml`](.github/workflows/tests.yml) runs the same script on every pull request and on `main`, its parts side by side, with Julia 1.10 and the newest, and with the WebGPU
tests on a software graphics card. It leaves out the Wolfram paclet's own tests, which need a licence, so run those by hand when you change `wolfram/`.
[`lean.yml`](.github/workflows/lean.yml) checks the proofs when something in `lean/` changes. Neither holds back the site, which `pages.yml` publishes from `main` by itself.

## Licence

The code, tests, tools, text and thumbnails are under the MIT licence ([`LICENSE`](LICENSE)). Nothing from elsewhere is copied in but one
photograph in the public domain, of Erwin Schrödinger, which `demos/parts/fourier-portrait.js` holds in a small form
([its source](docs/fourier-flight.md#portrait-preset)). What a
build fetches has its own licence: `rustfft` with the small crates it needs and PyO3 (MIT or Apache-2.0) for the Rust track,
whose notices [`rust/THIRD-PARTY.txt`](rust/THIRD-PARTY.txt) has and the site carries beside its WebAssembly, NumPy (BSD) for Python, and
for Julia the packages `FFTW.jl`, `AbstractFFTs.jl` and `SpecialFunctions.jl` (MIT), of which the first brings the FFTW library (GPL).

## Credits

QMKit was written with [Claude Code](https://claude.com/claude-code), Anthropic's coding agent, directed by Tony Yan: the library, the
labs, the tests and the documents. ChatGPT Dot, also directed by him, wrote the solver benchmark,
the topological conveyor, Fourier flight and Quantum Courier.
