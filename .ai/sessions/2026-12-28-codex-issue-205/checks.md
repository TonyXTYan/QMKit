# Quantum measurement theory, issue 205

Draft work for PR 206, starting from d33cdd5. The lab uses the existing spin kernel,
phase-space maps, density matrices and seeded clock. The pulse model and commuting filter
are local to the lab. The conventions, approximations and worked examples are in
[the guide](../../../docs/measurement.md).

- `node tests/js/demos/quantum-measurement.test.mjs` passed nine tests, including the optical marginal,
  spin normalisation, coherent overlap, weighted conditional ensemble, weak limit and seeded replay.
- `node tests/js/sliders.test.mjs quantum-measurement` passed all three control tests.
- `node tests/docs/pages.test.mjs` passed all 14 documentation tests.
- `node tools/bundle.mjs --check` passed. The site built with JavaScript, without optional Rust WebAssembly.
- The numerical comparisons test the stated models. There is no experimental validation or formal proof here.

## Review of 38b4a75

The comparison amplitude used to clear the continuous record. After the fix,
the seeded panel test matches an untouched run both immediately and sixteen
steps later. Changing the pulse preparation still starts a fresh run.

All twelve measurement tests and three control tests passed. For twelve atoms,
α = 1.5 and κ = 0.90, a 48-level optical sum gave a compensated NOON corner entry
of 0.139677414 − 0.065362740i against 0.136812052 in the unread diffusive model.
The distance is 0.065425516 while the pole mean error is 4.73135%.

Chromium checks covered both themes, remeasurement after rewind, changing stage
and light, pulse trains, pause and reset, and adjusting α during monitoring.
At 1024 × 720 the first layout hid part of the atom controls inside a scrolling tab.
The revised tab fits its contents and the readings also fit on screen. PR 206
records the final tested revision and the full regression result.
