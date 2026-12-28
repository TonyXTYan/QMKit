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
