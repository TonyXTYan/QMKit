# Standard Model validation and next steps

Tracks #169, #165 and #170. This is a work plan and a record of validation scope, not an extension of the Lean proof or a new external numerical result.

## #169: reproducible external comparisons

From the repository root, with the external programs already installed:

```sh
node tests/symbolic/standard-model-madgraph.mjs /path/to/madgraph
node tests/symbolic/standard-model-feyncalc.mjs
node tests/symbolic/standard-model-feyncalc.mjs --export-only
```

MadGraph requires Python and gfortran. It compares fixed-momentum, colour-summed matrix elements for every helicity (not integrated cross-sections) in 47 reactions. The documented earlier run used MadGraph 3.6.3. Pass an optional second argument for the parent of a fresh work directory; a new directory is used each time rather than accepting stale generated Fortran. Retain tool version, commit and logs with the result.

FeynCalc requires an existing licensed Mathematica kernel, FeynCalc and FeynArts, accessible through `wolframscript` (or set `WOLFRAMSCRIPT` to its executable). Pass an optional parent folder for a fresh directory containing the exact exported desktop `.wl` files, the headless `.wls` variants (without Paint), the manifest (including each momentum, the lab's spin/colour averaged |M|², and hash of the desktop file) and per-case logs. The fixed thirteen-case suite covers Bhabha, Møller, lepton pairs, Compton, annihilation into photons, pair creation, lepton scattering, Drell–Yan, quark and gluon scattering, W pairs, top and muon decay. It is a new reproducibility fixture, not a claim to recover the complete historical cloud-run list. The headless comparison fails on non-numeric/duplicate/missing results, imaginary contamination or relative error greater than 10⁻¹⁰. It compares fixed-momentum squares only; no integrated rate is established. Export-only does not check external physics.

For desktop acceptance, open at least Bhabha, the W pair and muon decay's exact exported `.wl` files in Mathematica with both add-ons, evaluate all cells including Paint, and compare the final result with the manifest. Record versions, observed values and any differences between desktop and headless runs. If available, run the complete MadGraph and FeynCalc suites before proposing merge of changes to feynman.js, collisions.js or handoff.js. Do not replace the optional comparisons with paid or hosted CI, and do not report a numerical pass where the external tool is missing.

## #165: remaining formal claims

Keep the theorem boundary in [lean/standard-model.md](../../lean/standard-model.md) accurate; numerical agreement does not establish a theorem.

- Two-loop QED: formalise the seven renormalised coefficient expressions as algebraic identities over well-defined finite parameters, then a finite combinatorial completeness statement for the diagram enumeration (compare the existing exact count and independent literature counts). The already-proved gauge-independent sum does not by itself prove each loop integral. Deriving those integrals from regularisation, counterterms and integration by parts requires mathematical foundations that are not available merely from a symbolic equality; retain this as an explicit assumption until proven.
- Internal widths: separate inversion of a free propagator away from its mass shell from the phenomenological finite-width replacement. A theorem can state the algebraic effect of a specified complex denominator under nonzero conditions, not derive a physical width or gauge invariance of the replacement. Compare off-resonance, near-resonance and zero-width limits; do not assert an on-shell inverse.
- Higgs strong factors in rates.js: identify the source, coupling and mass renormalisation conventions, perturbative order and applicability of each coefficient. Prove only identities obtained from the stated coefficients first; deriving QCD corrections requires separate perturbation theory and renormalisation. Reproduce the published benchmarks independently before claiming numerical validation.
- Cobalt and muon mirror laws: write down explicit spin/polarisation, parity transformation, coordinate and normalisation assumptions. Verify the limits against the current SymPy derivations; prove the identities from those assumptions and bridge each to the corresponding JS implementation. Include degenerate angles and zero polarisation. Run Lean with no sorry and inspect axioms, then run the Lean–JS bridge before upgrading coverage rows.

## #170: collision rates into three particles

Start with a finite, above-threshold process such as e⁺e⁻ → W⁺W⁻Z. Compare collider-frame rates, not just squared amplitudes at one point. Use on-shell stable external particles, the same model parameters and width prescriptions, and state the tree-level approximation. The normalised invariant three-body measure factorises as dΦ₃ = ds₁₂/(2π) dΦ₂(P; Q₁₂,p₃) dΦ₂(Q₁₂; p₁,p₂). Integrate the invariant mass and production/decay angles with their correct Jacobians; rotational symmetry may remove only the overall azimuth about the incoming beam, not the correlation between the production and pair-decay planes. Divide by the invariant incoming flux 4√((p₁·p₂)² − m₁²m₂²), with the existing incoming spin/colour average and outgoing identical-particle factorials, then convert GeV⁻² to pb once. Do not reuse the decay's rest-frame angular reduction for collisions.

Acceptance checks before a public rate: exact momentum conservation and mass shell at each sample; analytic constant-matrix-element phase-space volume for massless and massive fixtures; threshold closure; identical-particle/permutation checks; convergence across increasing independent samples or quadrature orders, with numerical errors; comparison with MadGraph for matching parameters, beams and cuts. Reuse the existing amplitude solver rather than introducing a second one.

For e⁺e⁻ → μ⁺μ⁻γ, require and display explicit positive photon energy (or pT) in the collision centre-of-momentum frame and angular/isolation cuts with clearly named frame and definitions; apply exactly the same cuts in external checks. Massless quarks or gluons may require further pairwise and beam-collinear resolution. A soft/collinear divergent exclusive tree-level rate is not a total inclusive infrared-safe observable: no uncut numerical value, no hidden default that is represented as uncut, and no claim of cancellation without the virtual corrections and an infrared-safe observable. Compare against MadGraph with matched run card cuts after implementing the rate. Add explicit UI cut controls and export those same cuts only after the integrator passes its independent checks. Keep unsupported multiplicities as amplitude-only until their own phase-space validation is complete.
