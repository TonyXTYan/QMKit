---
date: 2026-12-26
status: open
---
What the checks do not see, and whether the site should wait for those that there are.

**Not tried yet,** going by what the pull requests up to #122 say:

- most labs in Safari, in Firefox, on a real phone, or by touch
- the 3D pictures in a real browser with WebGL 2. The tests run in Node, and the browser at hand had no WebGL 2
- the labs that offer the graphics card, in a page on a real one. On a Mac, the WebGPU stepper by itself has run in Chrome and Safari (#16), and the benchmark page in Chromium (#93)
- the WebXR scenes in a headset
- how the sounds sound

A pull request that changes one of these should say what was looked at and in what. Take a line out here once it has been tried, and say where.

**Undecided:** whether publishing should wait for the tests on `main`. Today a merge goes live even if they fail. [The release plan](../../docs/notes/release-plan.md) suggests such a gate, and the choice is Tony's.
