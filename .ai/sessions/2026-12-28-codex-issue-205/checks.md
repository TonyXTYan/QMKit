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

## Unified layout compatibility

The lab stays on its native route. The integration trial used a disposable copy
of QMKit #207 at `dbc62abe72d58b56ec2176a10a1861b44e7f81b3` with shared files
at `9d7ae57dbe66eebc378b047d45fde490d8616c27`. All 19 shared files matched
and both adapter tests passed. The only trial registration in
`tools/shared-ui/registry.json` was the following entry. Registration belongs
to the integration work and is absent from this branch.

```json
{
  "quantum-measurement": {
    "workbench": true,
    "rendering": { "view": "plot", "zoom": "camera" },
    "note": "Settings do not reproduce manual measurements.",
    "example": {
      "text": "const meter = discrete ? instrument(pulse, count, phase) : null;",
      "path": "demos/quantum-measurement.js",
      "start": 46,
      "end": 46,
      "revision": "08abd77621ff0a8de6179fd9b581e8e9936f5880"
    }
  }
}
```

The standard Numbers action samples a new run. To check the observed CSV,
press Measure y with Enter and compare its last field with the displayed y.
Then run Continuous, pause and export again. Check the time against 0.02
times the step index and recompute each mean from the last ten currents
(or all readings so far if fewer). Rewind clears the record.

Chromium 156 with reduced motion passed both layouts at 320 × 640,
390 × 844, 1024 × 720 and 1440 × 900. At 390 px the stage including
actions ended at 597 px in Modern and 605 px in Academic. At 320 px
it ended at 622 and 630 px. At 160% text the narrow pages scroll
vertically. No horizontal overflow appeared. Across 36 axe-core 4.14.1
scans of initial, expanded, monitoring, View and Export states there
were no reported violations for the WCAG 2.0–2.2 A/AA tags available.
Keyboard rotation, manual readings, docking, stage changes, settings
restoration and export worked. Both layouts produced SVG, PNG, Numbers,
observed CSV, 15-frame archives and decodable 15-frame H.264 films.
All 30 Modern and 33 Academic current rows passed the checks above.

Native checks passed for measurement (20), controls (3), selected gallery
tests (4), documentation (14), embedding (11), bundle and site build.
The native page also passed manual export and rewind in Chromium.
This was a targeted run with JavaScript, emulated phones and external
requests blocked in browser tests. No WebAssembly, physical device,
other browser engine or screen reader was tested.
