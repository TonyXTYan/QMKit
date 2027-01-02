# Scope of the disc-as-shell approximation (issue #168)

Run `python3 tests/symbolic/optional/disc-shell-reference.py` (NumPy, SciPy and Node). This is a numerical audit of the existing model, not a change to the solver, a new theory, or a universal error bound.

## Geometry and independent reference

The galaxy lab infers a spherical effective enclosed mass from the measured or calculated Newtonian midplane orbital speed: M_eff(R) = R v_N²(R)/G. For Yukawa gravity, it then integrates that proxy over spherical shells using [`faded`](https://github.com/TonyXTYan/QMKit/blob/main/demos/parts/galaxy.js#L252-L266). This matches the Newtonian midplane circular speed at each radius by construction; it does not match the true mass distribution.

For comparison, independently integrate the Fourier–Bessel solution to the modified Poisson equation (∇²−μ²)φ=4πGρ, μ=1/λ. The midplane circular speed of an axisymmetric separable density, with vertical exponential scale height h and a normalised surface-density Hankel transform T(k), obeys

```math
v^2(R)=GMR\int_0^\infty \frac{k^2 J_1(kR)T(k)}{\sqrt{k^2+\mu^2}\,[1+h\sqrt{k^2+\mu^2}]}\,dk.
```

The mass M and radial scale are set to one. T(k) is respectively (1+k²)^(-3/2), exp(−k), and exp(−k²/2) for the thin exponential, thin Kuzmin and Gaussian disc. The Gaussian has exponential vertical thickness h=0.25. This independent integral has no spherical-shell approximation. The corresponding Newtonian mass proxy is obtained from closed forms for the two thin discs (also cross-checked by quadrature at μ=0), and refined numerical quadrature for the thick Gaussian. Test the actual JavaScript function `faded` at its own shell quadrature nodes. No fitted observational parameters are used.

## Results

33 logarithmically spaced radii, 0.2–12 radial scales. The entries are the maximum absolute **speed** differences divided by the maximum Newtonian speed on the same sampled radius grid (percent); for this comparison only, a negative proxy squared speed is clipped to zero before taking its square root; the lab now shows a gap at invalid points.

| Profile | λ/Rscale = 1 | 3 | 10 | 30 |
|---|---:|---:|---:|---:|
| Thin exponential | 11.714% | 3.836% | 0.583% | 0.076% |
| Thin Kuzmin | 9.741% | 3.550% | 0.723% | 0.105% |
| Thick Gaussian | 5.504% | 1.406% | 0.180% | 0.022% |

Doubling the quadrature range and refining panel width changed the reference squared speeds by at most 3.03×10⁻⁷ in GM/Rscale units. The thick-disc Newtonian interpolation was independently refined. Increasing the JavaScript outer integration cut-off from 60 to 120 scales, with its fixed shell count, changed speeds by at most 0.0041% of the sampled peak (combined cut-off and shell-grid sensitivity). These finite tests do not imply any bound between the sample points, for the real SPARC mass models, or for other gravity laws.

The earlier 4% and 0.6% examples are consistent with the exponential profile at λ/Rscale = 3 and 10. They are **not general geometry bounds**: the Kuzmin example at ten scales already exceeds 0.6%.

At λ/Rscale=1, the thin exponential has four sampled radii and the thick Gaussian has five where the proxy squared speed is nonpositive; the corresponding reference speeds are all positive. This is a failure of the approximation in the tested geometry, not evidence that the Yukawa field physically prevents circular motion there.

## Enclosed mass does not follow from a disc speed

For a razor-thin disc the true spherical enclosed mass equals its mass within a cylinder of that radius. For the exponential and Kuzmin models these are M[1−(1+R)exp(−R)] and M[1−1/sqrt(1+R²)]. For the thick Gaussian, integrate the vertical exponential density only to the height within the sphere; this gives a separate numerical quadrature.

On the same 33 radii the ranges of M_eff/M_true are:

- thin exponential: 0.443–1.345;
- thin Kuzmin: 0.388–1.299;
- thick Gaussian: 0.449–1.264.

The effective mass can overestimate or underestimate the physical enclosed mass substantially. This is relevant to spherical SIDM and scalar-screening models, but does not quantify their dynamical errors: their correct nonspherical equations and screening prescription are separate questions. A flattened hydrostatic halo and a solved scalar-field model are required for such a validation, not this Yukawa test.

## Current selectable UI case

The three analytic density profiles above are **controlled reference fixtures**, not selectable galaxies. The [real UI controls](https://github.com/TonyXTYan/QMKit/blob/main/demos/universe.js#L407-L416) offer five SPARC galaxies, a 10–5000 kpc reach and stellar weight 0.1–1, with a tied bulge weight. Separately sample all five, six reaches (10, 20, 50, 100, 640, 5000 kpc), three stellar weights (0.1, 0.5, 1), with dark matter absent or a weak triplet NFW halo of 10⁸, 10¹¹ or 10¹³ suns. The 121 plotted radii per case give 43,560 samples.

In the representative scan of `main` at `5f6850f` (30 December 2026), two configurations had six negative proxy squared speeds each: choose **NGC 2841 → massive graviton → reach 10 kpc → stellar weight 0.1**, once with no dark matter and once with a 10⁸ solar-mass NFW halo (the minimum explicit halo weight). For no dark matter, at 51.4423 kpc `faded` gives −20.1093 (km/s)²; the minimum on the grid is −58.4347 (km/s)². The independently controlled disc test does not establish the true flattened gravitational result for NGC 2841.

The public [`speeds`](https://github.com/TonyXTYan/QMKit/blob/main/demos/parts/galaxy.js#L302-L320) function retains numeric zero placeholders for invalid squared speeds for compatibility, alongside the signed `v2` values and the `valid` mask. Following [issue #191](https://github.com/TonyXTYan/QMKit/issues/191), [`curves`](https://github.com/TonyXTYan/QMKit/blob/main/demos/parts/galaxy-run.js#L19-L40) turns invalid points into `null` in `theory` and reports `invalidRadii`. Thus both configurations above have six gaps in the plotted theory curve, not six zero-speed points. The fit and outer-speed readout also account for invalid points. A genuine zero squared speed remains valid. The audit checks each of the 360 configurations point-by-point against its independently evaluated finite signed squared speeds, including configurations with no gaps. A separate no-gravity/no-dark-matter check verifies all 121 genuine zeros are plotted as zeros, not gaps. The printed sampled-domain JSON uses `negative` for the list of configurations with strictly negative squared speeds (previously `nonpositive`), and each listed configuration uses `negative` for its count (previously `bad`); `tested` counts only the representative sweep, with `configurations` and `zeroSamples` reported separately. Non-finite reference values fail the audit rather than being counted as negative. The controlled analytic-profile diagnostics still report nonpositive squared speeds.

This is selectable without unusual URL parameters. The negative values indicate no inward circular orbit in this approximation; they do not establish the absence of such an orbit in the real flattened galaxy. The scan is representative, not exhaustive; it does not validate all allowed halo types and weights, fitted halos, or intermediate settings. The audit leaves the physical approximation and production model unchanged.
