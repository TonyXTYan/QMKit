---
date: 2026-12-23
status: settled
---
Wolfram is an extra, and no result rests on it alone.

- Tony wants Wolfram there for symbolic work, with a SymPy version beside it where possible, and agreed to two rules:
  1. QMKit builds, tests and runs without Wolfram and without its licence.
  2. A result from Wolfram needs a second route: SymPy, a numerical check or a Lean proof. Otherwise it carries a label that only Wolfram gives it.
- The label is the list `onlyWolfram`, and the paclet's tests fail for a result that is missing there. It is empty today: [`wolfram/README.md`](../../../wolfram/README.md#no-result-rests-on-wolfram-alone).
- The paclet's own tests need a licence, so GitHub does not run them. Say so in a pull request that changes `wolfram/`.
