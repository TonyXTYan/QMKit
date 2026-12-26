# MEMORY.md

Index of active memory files. One line per file.

The design of the library and its reasons are in [`docs/notes/design.md`](../../docs/notes/design.md) and not repeated here. Look there for the Python and Rust tracks side by side, with how to choose between them later (section 3); why the teaching part came first and the N-D simulations are still to come (sections 1 and 10); units, errors and conventions, which stand around the formulas and change none (section 10); and what is still open in the design (section 11).

## Results (`results/`)

- [Reusable labs](results/2026-12-22-reusable-labs.md): physics, simulation and view can be used apart, in other pages and on TeXCast slides (22 Dec 2026, settled).
- [Wolfram is optional](results/2026-12-23-wolfram-optional.md): nothing needs it, and none of its results stands without a second route or a label (23 Dec 2026, settled).
- [Advanced settings and backends](results/2026-12-24-advanced-and-backends.md): in every lab, with a switch between JavaScript, Rust and the graphics card that chooses by timing (24 Dec 2026, settled).
- [One shared style](results/2026-12-24-shared-style.md): `demos/kit/style.js` alone sets colours and fonts, and dark is the default (24 Dec 2026, settled).
- [Sound](results/2026-12-24-sound.md): off at the start, but for the labs that need it (24 Dec 2026, settled).
- [Documentation for two readers](results/2026-12-25-docs-two-readers.md): one Markdown source for people and agents, with LaTeX that GitHub shows too (25 Dec 2026, settled).
- [Labs and research](results/2026-12-25-labs-and-research.md): "lab" in what people read, `demo` in addresses and code, research in a section of its own, and a documentation link for each lab (25 Dec 2026, settled).
- [Merging](results/2026-12-25-merging.md): a merge publishes the site, so it waits for Tony, with one exception for Lean proofs (25 Dec 2026, settled).
- [Settings beside the picture](results/2026-12-25-settings-beside-picture.md): and in a window of their own, with every setting tested at both ends (25 Dec 2026, settled).
- [Lean coverage](results/2026-12-26-lean-coverage.md): every algorithm is to be covered, and `lean/coverage.md` keeps the list (26 Dec 2026, settled).
- [AI workspace](results/2026-12-26-ai-workspace.md): where agents keep decisions and notes, and why the rules stand in `AGENTS.md` (26 Dec 2026, settled).

## Open

- [Untried devices](project_untried-devices.md): what has not been looked at in Safari, on a phone, on a graphics card or in a headset, and whether the site should wait for the tests.

## Session notes (`../sessions/`)

- [Where faults had hidden](../sessions/2026-12-24-claude-audit/notes.md): the kinds of fault that an audit found and the tests had missed (24 Dec 2026).
