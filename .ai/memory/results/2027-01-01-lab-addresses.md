---
date: 2027-01-01
status: settled
---

# Labs live at `lab/<name>/`, and `demo/<name>/` goes on to them

Each lab has the address `lab/<name>/`, as in the other kits. The old `demo/<name>/` forwards for now.

**Why.** Visitors read "labs" everywhere, and SRKit, GRKit, EMKit, ThermoKit, CMKit and MathKit already have `/lab/`. Links to `/demo/` are on slides and other pages, and hold a lab's settings, so none may break.

**How.** `tools/pages.mjs` writes a small page at each old address, which goes on with what follows `?` and `#`. `embed/<name>/` did not move. A lab kept for use without a network moves by itself: `tools/moved.js`
adds that to the site's worker. `tests/js/moved.test.mjs` holds all of it. Names in code (`demos/`, `define(demo)`, `qmkit-demos.js`) stay.

**Open.** When the old addresses can go. Until Tony says so they stay.
