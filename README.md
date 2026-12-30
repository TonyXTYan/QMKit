# QMKit numerical results

This branch has its own Git history, separate from the QMKit library and website. It holds reports, figures, tables and small reproduction archives. Large measurement files live on a branch for each run.

## U and L flux tubes · 24³ × 48

[Read the report](lattice-qcd/24x48/results.md) · [Compare 300 points from Figure 8](lattice-qcd/24x48/results/figure8.csv) · [Download the field table](lattice-qcd/24x48/results/fields.csv) · [Reproduce the calculation](lattice-qcd/24x48/README.md)

The independent SU(3) run used β = 6.2, 450 thermalisation sweeps and 266 configurations. The maps show the Lagrangian density for the across-first U and straight L paths at loop duration T = 2. The [staircase U calculation](lattice-qcd/24x48/results/flux-tubes.png) uses the same configurations. The observed U splitting depends on the path at this duration.

![Lagrangian-density maps for the four U and four nondegenerate L geometries](lattice-qcd/24x48/results/across-first.png)

The [full measurement branch](https://github.com/TonyXTYan/QMKit/tree/assets-lattice-qcd-24x48/lattice-qcd/24x48/data) adds 19 lossless blocks of per-configuration moments and checksums. Each block contains 14 consecutive measurements. The archive excludes gauge checkpoints and compiled binaries.

To fetch only the compact collection, use a single-branch clone.

```sh
git clone --single-branch --branch assets-only https://github.com/TonyXTYan/QMKit.git qmkit-assets
```

Reference paper · [Cardoso, Cardoso and Bicudo, Phys. Rev. D 81, 034504 (2010)](https://doi.org/10.1103/PhysRevD.81.034504).

## Thumbnails of the labs

`demos/thumbs/` has a clip and a still of each lab on [the site](https://tonyxtyan.github.io/QMKit/), made by `tools/thumbs.mjs` on `main`, and `xr/thumbs/` those of the headset scenes, made by `tools/xr_film.mjs`. They are kept here so that `main` stays small. `main` names one commit of this branch in its `assets-only.lock`, and `tools/media.mjs` there takes the thumbnails of exactly that commit. "Writing a lab" in `docs/demos.md` on `main` says how to add one.

`demos/thumbs/quantum-revolutions` is not a lab: it is the film of the front page, made from [`examples/texcast/revolutions/`](https://github.com/TonyXTYan/QMKit/tree/main/examples/texcast/revolutions) on `main`.

Only ever add commits to this branch. Older versions of the site still need the ones that they name.
