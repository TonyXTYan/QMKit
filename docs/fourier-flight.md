# Fourier flight: a playable time-of-flight instrument

[Fourier flight](https://tonyxtyan.github.io/QMKit/demo/fourier-flight/) is a demo, and `js/free-flight.js` the module under it. Both deliberately describe the continuous spatial Fourier transform, not the finite-register quantum-circuit QFT. A normalized complex matter-wave preparation can be painted in either plane. Momentum probabilities remain invariant during free flight; a remote position measurement approaches that momentum distribution once the source's finite extent becomes negligible in the scaled detector coordinates.

## The module

```js
import {Grid2D} from "./js/qmkit.js";
import {freeFlight} from "./js/free-flight.js";
const grid = Grid2D.periodic({n:128, length:32});
const psi = grid.normalize(Float64Array.from({length:grid.size}, (_,q) => {
  const x=grid.x[Math.floor(q/grid.ny)], y=grid.y[q%grid.ny];
  return Math.exp(-(x*x+y*y)/4);
}));
const f = freeFlight.twoD({grid, psi, m:1, hbar:1});
const phi = f.spectrum();      // centered kx,ky axes (grid.gx.k, grid.gy.k)
const near = f.at(0.5);        // exact sampled periodic spectral solution
const far = f.detector(25);    // sampled open-space Fresnel integral on expanding physical axes
```

- `freeFlight.toK2d(grid,psi)`, `freeFlight.fromK2d(grid,phi)`: separable calls to the existing QMKit Grid transforms using the symmetric Fourier convention in 2D, preserving input arrays. Samples are x-major, y-minor; momentum is $\mathbf p = \hbar\mathbf k$, and the returned density is with respect to $d^2k$ (divide by $\hbar^2$ for density with respect to $d^2p$).
- `f.at(t)` accepts finite positive/negative time and returns a complex wave on the original periodic grid. Each mode is multiplied by $\exp(-i\hbar|\mathbf k|^2t/(2m))$. There is no integration time-step error; finite box and sampled modes are not an unbounded continuum.
- `f.detector(t)` accepts positive finite time. Put $s = \hbar t/m$ and define $`\phi_t(\mathbf k) = \mathcal F\{\exp(i|\mathbf r'|^2/(2s))\,\psi_0(\mathbf r')\}`$. The continuum identity is $`\psi(\mathbf r, t) = \exp(i|\mathbf r|^2/(2s) - i\pi/2)\,\phi_t(\mathbf r/s)/s`$; the implementation samples it via the same underlying transform. It returns complex `wave`, `phi` $= \phi_t$, `densityK` $= |\phi_t|^2$, physical `x,y,dx,dy`, and `scale` $= s$. The final factor is $1/s$ (amplitude in 2D) and $1/s^2$ (density); integrating on the physical detector or its scaled $k$ axes agrees. No detector resampling by drawing, no artificial wave-to-image interpolation.
- As $t \to \infty$ the source chirp tends to one for localized $\psi_0$, so $s^2|\psi(s\mathbf k, t)|^2 \to |\phi(\mathbf k)|^2$. The displayed agreement is 1 − total variation distance on matched $k$ bins, not a fidelity between complex states.
- The demo changes representation when $`s\,\Delta k`$ reaches the original sample spacing $\Delta x$ (about 1.273 in its units), avoiding severely undersampled source chirps at short $t$. Near-field periodic-grid artifacts and far-detector quadrature/truncation still matter, especially for painting near boundaries or exciting content near Nyquist. The edge mass and high-frequency-band mass diagnostics are not rigorous error estimators. Independent exposure, display exponent and magnification only change appearance, not the normalized complex field.
- The phase colours of the expanded detector are those of $\phi_t$, without the factor $\exp(i|\mathbf r|^2/(2s))$. That factor turns by more than half a turn between neighbouring samples over most of the plane, so drawing it would show a pattern of the sampling and not of the wave.
- The module is in JavaScript only and stands beside the library: Python, Rust, WebAssembly, Julia and Wolfram do not have it. Browser canvas is a display layer only.

## Portrait preset

Unknown photographer, **Erwin Schrödinger, 1933**, Polish National Digital Archive, identifier **1-E-939**. Wikimedia Commons lists it as in the public domain in Poland, because it was published there without a copyright notice before 1994, and in the United States. [Source and public domain statement](https://commons.wikimedia.org/wiki/File:Erwin_Schr%C3%B6dinger_-_Narodowe_Archiwum_Cyfrowe_(1-E-939).jpg); [archival catalogue](https://audiovis.nac.gov.pl//obraz/231021/). Source obtained as a 724 × 1000 preview of the photograph, SHA-256 f9b33a878ce5e6e7dc8c4f949af516340c84f4283369b2c300bd99fdfd598603. Grayscale, 1% autocontrast, reduction to 78 × 108, slight 0.35-pixel Gaussian smoothing and eight-pixel cosine border taper are encoded as grayscale bytes in `demos/fourier-portrait.js`. There is no external image request at runtime. The transformed target uses the square root of these grayscale values as its spectral amplitude, with constant spectral phase. An inverse Fourier transform, followed by normalization, produces a central localized-looking lobe and structured tails. An ordinary Gaussian cannot encode an arbitrary portrait under free propagation; this prepared state is **not** Gaussian.

## Validation

`node --test tests/js/demos/fourier-flight.test.mjs`: independent direct quadrature, round trip and Parseval on a rectangular offset grid; plane-wave phase including non-unit $m$, $\hbar$ and negative-time reversal; analytical free Gaussian density in both propagation representations; displacement/phase-ramp invariants; actual inverse portrait preparation, late convergence, brush and undo, SVG embed smoke.
