---
date: 2026-12-26
status: settled
---
The Lean proofs are to cover every algorithm of the library, and what the labs work out for themselves.

- Tony asked for proofs that verify the algorithms in use (23 December), and then for all of them to be covered.
- [`lean/coverage.md`](../../../lean/coverage.md) has a row for every public function, with what is proved and what is open. The checks fail for a function without a row. A row may say that nothing is proved yet.
- Proofs about QMKit's own algorithms are in `lean/`. General results in physics belong in the physlib libraries, and [`docs/proofs.md`](../../../docs/proofs.md) links to them at a fixed commit.
- A proof is about the formula. That the code computes it is checked by `lean/bridge/compare.py`, so a new theorem needs its cases there.
- The largest gap is the filter of `feedback`: to derive it from the master equation takes Itô's calculus, which Mathlib does not have. SymPy derives it.
