---
date: 2026-12-30
status: settled
---
Thumbnails, clips and the results of long runs are kept on the branch `assets-only`, not on `main`.

- **Why:** the thumbnails were 41 MB of the 63 MB of files on `main`, and each new recording added its whole size to the history again.
- **How:** `assets-only.lock` names one commit of the branch, and `tools/media.mjs` takes the thumbnails of that commit, so an old version of the site can still be built.
- **Results too:** the lattice QCD run was the first, with its report, figures and tables on `assets-only` and its raw measurements on a branch of their own, `assets-lattice-qcd-24x48`.
- **What stays on `main`:** code, `dist/`, and the reference values that tests read, whatever their size.
- The history of `main` was not rewritten, so the old copies are still in it and a full clone is no smaller.

The rules are in [`AGENTS.md`](../../../AGENTS.md), and the steps in [`docs/demos.md`](../../../docs/demos.md#writing-a-lab).
