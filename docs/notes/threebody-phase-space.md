# Three-body collision validation contract (#170)

An independently checked phase-space reference, **not** new rates in the Standard Model lab. The existing placed() provides a representative set of momenta, crossSection() integrates a two-body final state, and width() uses rotational symmetry to integrate two- or three-body decays. Neither is a three-body collision integrator. No production solver, rate, UI or export changes in this milestone.

Run the reference suite or request the labelled volume for specific masses:

```sh
python3 tests/symbolic/standard-model-threebody.py
python3 tests/symbolic/standard-model-threebody.py --reference 600 80.3692 80.3692 91.1876
```

It requires NumPy and mpmath, already present in the library test environment. The independently implemented high-precision factorisation and numerical Dalitz interval integral give labelled phase-space volume in GeV² for energy and masses in GeV.

## Normalisation and acceptance

Writing s=E² and u=(p₁+p₂)², the measure is dΦ₃=du/(2π) dΦ₂(P;Q₁₂,p₃) dΦ₂(Q₁₂;p₁,p₂). The integrated two-body measure is √λ(s,m₁²,m₂²)/(8πs). Independently the Dalitz density is dΦ₃=du dv/(128π³s), where v=(p₂+p₃)² ranges between parallel and antiparallel momenta in the 1–2 rest frame. The massless volume is s/(256π³); the volume vanishes at/below threshold. For three strictly massive particles it scales as the square of the excess energy near threshold.

- The invariant incoming flux is 4√[(p₁·p₂)²−m₁²m₂²]=2√λ(s,m₁²,m₂²). Use the existing incoming spin/colour average only once. Divide the labelled volume by identical-particle factorials when integrating the physical squared amplitude, then convert GeV⁻² to pb once. A decay instead divides by 2E. The constant squared factor one gives massless reference factors 1/(512π³) for collision and E/(512π³) for decay; these are normalisation checks, not physical rates.
- Verify momentum conservation, on-shell four-vectors, boost invariance and permutation invariance. Check the analytic massless reference, massive fixtures and threshold. Compare convergence/error to both reference methods; the current deterministic massive volume fixtures agree to relative 2×10⁻⁸ or better at 64 points. Preserve the beam-relative production angle and relative decay-plane azimuth; the toy integrand demonstrates that the relative azimuth matters. Overall azimuth may be removed only for axially symmetric unpolarised beams and cuts.
- Start with finite e⁺e⁻→W⁺W⁻Z (stable on-shell external particles). Match the masses, coupling/width prescriptions and incoming beams, report integration uncertainties, and compare the integrated tree-level rate to an actual independent MadGraph run. The phase-space reference alone does not validate this cross-section.
- For e⁺e⁻→μ⁺μ⁻γ require declared positive photon energy or pT resolution and angular/isolation cuts in a specified centre-of-momentum frame; massless QCD final states also need beam and pair-collinear resolution. A constant squared factor gives a resolved massless labelled particle acceptance 1−x_min² for x=2E₃/E≥x_min. The synthetic 1/x² factor in the test demonstrates logarithmic soft divergence as x_min decreases; it is not the QED amplitude or a physical cut-dependent prediction.
- Display the actual cut values, units, frame, resolved rate and estimated numerical error; export exactly those cuts to MadGraph. Do not label a resolved real-emission rate an uncut inclusive rate. Virtual corrections and an infrared-safe observable would be required. Preserve amplitude-only output for unresolved and unsupported reactions.

No external MadGraph rate has been calculated in this milestone. Production integration, cut controls and matching rate exports remain open.
