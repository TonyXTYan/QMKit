# QMKit demo/backend and release execution plan

**Review by ChatGPT Dot — 24 December 2026.** Source basis: main `7c5070fc1f480a1c33f05ec71ee1103b2c364722`. This is an execution plan for an early library, not a course, an implementation mandate, or a publication authorization. No solver or release artifacts changed in this branch. Coordinate with the existing Claude embed-guide PR #42; do not duplicate that work.

**Status, 24 December 2026, on merging.** This is a proposal and nothing in it is scheduled. It describes `7c5070f`, and these parts have moved on since:

- Pull request #42 is merged: [docs/embed.md](embed.md) is the guide, and a test keeps the names of demos and settings that are public.
- The cat state and spin squeezing now also use models of their own, `demos/phase-space.js` and `demos/decay.js`, and so do two demos added since, qubit decoherence and Jaynes–Cummings. By the measure of the map below all four are "Mixed".
- The library has gained `matrix`, `density`, `lindblad`, `fock` and `cavity` ([small systems](small-systems.md)). They are in every implementation, and the benchmark does not cover them.
- There are 43 demos. Nearly all can run on JavaScript or Rust and three on WebGPU, by the `backends` that each declares: [what works a demo out](demos.md#what-works-a-demo-out).
  The benchmark page has six backends. `levels`, `hubbard`, `solve1d.condensate` and `evolve1d.coupled` are new in the library.
- [`pages.yml`](../.github/workflows/pages.yml) already publishes the site when the preview does not build. The site still does not wait for the tests.

## 1. Demo-to-backend map

Source audit of all 36 entries registered in [demos/all.js](../demos/all.js), including indirect calls through simulation helpers. The GPU timing page is extra. “Core” means the browser demo calls the shared JavaScript API; it does not mean the demo independently proves the physics, uses Rust/WASM, or validates all language tracks. “Mixed” means reusable core calculations plus substantial local model logic. “Local” means no shared physics API in this path.

| Demo | Category | Shared physics / local scope |
| --- | --- | --- |
| Tunnelling | Core | `sim.js`: Grid2D, packets, evolve2d, scatter.piecewise; detector sampling local |
| Double slit | Core | `sim.js`: Grid2D, packets, evolve1d masks, evolve2d |
| Path integral | Core | paths |
| Aharonov–Bohm | Core | `sim.js`: evolve2d.fluxTube and splitStep; idealized geometry and detector local |
| Quantum carpet | Core | wells.infinite, Grid, packets, superpose |
| Bloch oscillations | Core | Grid, lattice, evolve1d |
| Schrödinger cat | Core | phaseSpace.cat |
| Hydrogen | Core | hydrogen via `sim.js` |
| Bloch sphere | Core | qubit.rotate, p1, rabi, ramsey via `sim.js` |
| Quantum Zeno | Core | zeno |
| Bell | Core | bell.correlation, localCorrelation, chsh, probabilities, estimate via `sim.js` |
| Quantum eraser | Core | eraser.slits, visibility, distinguishability via `sim.js` |
| Ghost imaging | Core | ghost via `sim.js` |
| Hong–Ou–Mandel | Core | hom |
| Quantum reference frames | Core | Grid, Grid2D, packets, frames |
| Grover | Core | grover |
| Shor | Core | shor |
| Ion gate | Core | ions |
| Hanbury Brown–Twiss | Core | hbt, units |
| Condensate | Core | condensate, units |
| Stern–Gerlach | Core | spin |
| Spin squeezing | Core | spin |
| Teleportation | Core | teleport |
| Wave sandbox | Core | table.js: Grid2D, packets, evolve2d |
| Eigenstate sandbox | Mixed | shapes.js: Grid2D, solve2d.eigen; custom shape meshing, nodal/Weyl diagnostics and sonification local |
| Quantum bowling | Mixed | Grid2D, packets, evolve1d masks, evolve2d; pin collision/scoring visualization is game logic |
| Quantum golf | Mixed | table.js: Grid2D, packets, evolve2d; scoring/interaction local |
| Quantum Galton board | Local | galton.js: complex two-channel discrete quantum walk, binomial and spread; candidate backend module |
| Orbital sculptor | Core | hydrogen |
| Catch electron | Mixed | table.js: Grid2D, packets, evolve2d; moving trap and game rules local |
| Atom interferometer | Mixed | ladder.js/bragg.js: bragg, FFT; pulse sequencing, velocity averaging and phase bookkeeping local |
| Quantum noughts and crosses | Local | noughts-rules.js: constrained game state, postselection and search; explicitly not general quantum dynamics |
| Starlight | Mixed | spectra.js: hydrogen; local spectral tables, ionization/thermal population and optical depth model |
| Periodic table | Mixed | atoms.js/elements.js/spectra.js: shell rules/data, simplified energy light mapping (hydrogen helpers available via spectra); not an ab initio many-electron solver |
| Bragg | Core | bragg |
| Superposed Bragg | Core | bragg |
| GPU check (additional page) | Core benchmark | qmkit.js and qmkit-webgpu.js, splitStep and two demo runs; compare parity separately from timing |

### Priorities, not a rewrite

- **P0:** keep a machine-readable demo → API → backend → test mapping. Per-demo short description: what is computed, what is only drawn, what is omitted. Avoid textbook prose; no duplicating the existing embed guide.
- **P1:** extract the standalone Galton quantum walk into a shared, testable API; retain UI, sampling animation, and board drawing in the demo. Baseline probability normalization, exact one/two-step amplitudes, symmetry and measurement/dephasing cases; compare across language tracks before claiming parity.
- **P1:** survey `ladder.js` for reusable multi-pulse Bragg sequence and velocity averaging; expose a verified library API only if useful to actual experiments. Keep sequence controls and drawing local.
- **P2:** separate measured atomic/spectral data with provenance from hydrogen formulas and simplified shell/thermal approximations. Promote well-defined functions only after units, validity bounds and references are documented. No full many-electron solver implied.
- **Keep local:** game scoring, turn search, rendering, music, interactions, presentation. Noughts-and-crosses rules are not a quantum simulator just because the game uses quantum terminology.

## 2. Task checklist

These are unassigned tasks, not proposed agent roles or branch names. Whoever takes the handoff decides whether to split, combine, or sequence work after checking active work (including PR #42). Keep changes isolated until reviewed.

- [ ] **Demo/API documentation:** Map the live registry, direct and indirect API calls, data/model boundaries, and tests; keep descriptions short. Acceptance: every demo and GPU utility accounted for, links valid, no misleading parity claims.
- [ ] **Reusable physics:** Start with the Galton walk; then assess Bragg sequences and spectral helpers separately. Acceptance: shared API spec, independent reference results, normalization and limiting-case tests, explicit language coverage; demo behavior unchanged.
- [ ] **Release artifacts:** Check versions and package names; prepare draft GitHub release assets for Python, Rust/WASM, Julia and JS. Acceptance: clean-install smoke tests, checksums, pinned source, no registry uploads.
- [ ] **Wolfram paclet:** Build a .paclet, test PacletInstall and Needs in a fresh licensed kernel, run examples and full test suite. Record actual kernel version and any gaps.
- [ ] **CI and deployment:** Separate rolling Pages and previews from immutable tagged releases. Acceptance: tests on exact candidate, staging artifacts, scoped permissions, approval before publishing.
- [ ] **Numerical accuracy and performance:** [Initial measured benchmark](../benchmarks/solver/README.md) and [results](../benchmarks/solver/RESULTS.md) cover 29 matched cases per track (NumPy, native Rust through PyO3, JS and WASM). Extend to unmeasured solvers, Julia/Wolfram, actual browser/hardware GPU and persistent stepper reuse; record convergence, independent references, raw timings, hardware and accuracy limits.
- [ ] **Independent QA / release readiness:** Review physics, API compatibility, exact-head tests, artifact installs, checksums, provenance and documentation; report blockers before merging or releasing.

The documentation, physics extraction, artifact build and paclet work have largely independent scopes; release workflow depends on agreed artifact contracts, and final verification depends on the exact integrated candidate. Avoid overlapping edits; the handoff recipient chooses ownership and branch structure.

## 3. Release and deployment checklist

Current evidence: 0.1.0 metadata in Python, Rust workspace, Julia and Wolfram. No GitHub releases returned; Pages deploys main and claude/dev preview separately, not gated by Tests. Python manifests deliberately include `Private :: Do Not Upload`, Rust workspace sets `publish = false`, and no npm manifest exists for library. Keep these guards until explicitly authorizing registry publication.

| Target | First GitHub release deliverable | Test |
| --- | --- | --- |
| Python (NumPy) | wheel + sdist | pip install artifact, examples and oracle |
| Rust-backed Python | maturin wheels for agreed Python/OS/arch matrix (macOS arm64, Linux x86_64, Windows x64 to start; other targets as verified) | install each wheel on matching runner, compare original suite |
| Rust library | source tag/crate artifact if packagable without altering publish guard | cargo test --locked; consumer smoke build |
| JavaScript + WASM | pinned source module, dist JS, exact WASM + loader, licenses | clean browser/node imports, parity, no reliance on dev checkout |
| Julia | tagged subdirectory source and documented install | Julia 1.10 and supported current version; fresh environment |
| Wolfram | `QMKit-<version>.paclet` and source | licensed kernel, PacletInstall, Needs, tests; do not claim verified from packaging alone |
| Site + demos | Pages rolling main, preview branch, versioned documentation snapshot linked from release | build site; check links, imports, examples, render smoke tests, embed contract |

- Release label: start with an explicitly approved prerelease of the next consistent version; do not create tags here or infer version from site updates.
- Before tagging, settle exact version in every manifest, package names and supported platforms. Full library/reference/demo/pulses, Julia and Lean checks on exact release commit; Wolfram separate licensed gate. Record untested platform/track explicitly.
- Build artifacts from exact tagged SHA, not moving main; include SHA256 manifest, source revision, toolchain versions, notes, test matrix and MIT/dependency notices. Maintain release draft until owner approves publication. Avoid unnecessary regenerated binary assets in main.
- Do not let a failed preview stop production Pages. Consider requiring a successful exact-head Tests gate for production site deployment (current workflow deploys independently); preview can publish with visible candidate status. Make release-doc links versioned, not references to mutable main.
- Registries (PyPI, npm, crates.io, Julia General, Wolfram Paclet Repository) are later opt-in work; settle names, ownership, policies, credentials, compatibility and CI before removing publish guards.

## 4. Wolfram access

A paclet source tree and test suite already exist in `wolfram/`. README reports tests on Wolfram 15.0.1, but normal GitHub CI explicitly excludes licensed tests. `wolframscript` is a client: local computation requires an activated Wolfram Engine or Mathematica, and cloud execution needs Wolfram authentication/appropriate quota and terms. Free developer Engine permits development/testing, not general end-user or production deployment; Cloud Basic is introductory with limits. See [Wolfram Engine FAQ](https://www.wolfram.com/engine/faq/), [WolframScript documentation](https://reference.wolfram.com/language/ref/program/wolframscript.html), [Cloud Basic limits](https://support.wolfram.com/53990). Prefer an existing authorized licensed kernel (or approved university license) for repeatable CI; never bundle the kernel or credentials with release artifacts.

**Done in this branch:** source inventory and unassigned task checklist only. Neither implementation dispatch, native tests, release nor site publication is part of this commit.
