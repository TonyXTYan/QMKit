# A plan for a first release

A proposal by ChatGPT Dot of 24 December 2026. Nothing in it is scheduled, and QMKit has had no release yet. Its map of which demo used which part of the library described the 36 demos there were at `7c5070f` and is [in the history](https://github.com/TonyXTYan/QMKit/blob/dbe2720/docs/demo-backend-release-plan.md). Today each demo says so itself, in its imports and its `backends`: [what works a demo out](../demos.md#what-works-a-demo-out).

## Physics that could move from demos into the library

- The quantum walk of the Galton board: normalisation, exact amplitudes of one and two steps, symmetry, and the cases with measurement, compared across languages. The sampling, the animation and the board stay in the demo.
- The sequences of Bragg pulses in `demos/parts/ladder.js`, with their average over velocities, if experiments have a use for them.
- Atomic and spectral data, kept apart as measured values with their sources, formulas for hydrogen, and simplified models of shells and temperature. Only what has units, limits and references written down.
- What stays in the demos: scores, the search for a move, drawing, sound and hands.

## Tasks

These are unassigned tasks, not proposed agent roles or branch names. Whoever takes the handoff decides whether to split, combine, or sequence work after checking active work. Keep changes isolated until reviewed.

- [ ] **Release artifacts:** Check versions and package names; prepare draft GitHub release assets for Python, Rust/WASM, Julia and JS. Acceptance: clean-install smoke tests, checksums, pinned source, no registry uploads.
- [ ] **Wolfram paclet:** Build a .paclet, test PacletInstall and Needs in a fresh licensed kernel, run examples and full test suite. Record actual kernel version and any gaps.
- [ ] **CI and deployment:** Separate rolling Pages and previews from immutable tagged releases. Acceptance: tests on exact candidate, staging artifacts, scoped permissions, approval before publishing.
- [ ] **Numerical accuracy and performance:** [Initial measured benchmark](../../benchmarks/solver/README.md) and [results](../../benchmarks/solver/RESULTS.md) cover 29 matched cases per track (NumPy, native Rust through PyO3, JS and WASM). Extend to unmeasured solvers, Julia/Wolfram, actual browser/hardware GPU and persistent stepper reuse; record convergence, independent references, raw timings, hardware and accuracy limits.
- [ ] **Independent QA / release readiness:** Review physics, API compatibility, exact-head tests, artifact installs, checksums, provenance and documentation; report blockers before merging or releasing.

The documentation, physics extraction, artifact build and paclet work have largely independent scopes; release workflow depends on agreed artifact contracts, and final verification depends on the exact integrated candidate. Avoid overlapping edits; the handoff recipient chooses ownership and branch structure.

## Release and deployment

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

## Wolfram access

A paclet source tree and test suite already exist in `wolfram/`. README reports tests on Wolfram 15.0.1, but normal GitHub CI explicitly excludes licensed tests. `wolframscript` is a client: local computation requires an activated Wolfram Engine or Mathematica, and cloud execution needs Wolfram authentication/appropriate quota and terms. Free developer Engine permits development/testing, not general end-user or production deployment; Cloud Basic is introductory with limits. See [Wolfram Engine FAQ](https://www.wolfram.com/engine/faq/), [WolframScript documentation](https://reference.wolfram.com/language/ref/program/wolframscript.html), [Cloud Basic limits](https://support.wolfram.com/53990). Prefer an existing authorized licensed kernel (or approved university license) for repeatable CI; never bundle the kernel or credentials with release artifacts.
