# A finite complex series, for teaching

A pure example for [#159](https://github.com/TonyXTYan/QMKit/issues/159), Milestone B. This is a mathematical representation of prescribed complex numbers, not an optical simulation or a material, pulse-generation or frequency-conversion model. It has no device settings or measured input. All labels, amplitudes and time in the example are dimensionless.

## Representation

`js/finite-series.js` stands alone: it is not yet imported into a lab or the multi-language library. A finite series has unit bin spacing, an offset in [0, 1), and integer-indexed teeth with complex coefficients. It stores each as [index, real, imaginary], rejecting repeated indices rather than silently combining them. Negative indices and empty supports are allowed; the caller chooses the amplitudes. No normalisation is imposed.

The convention is a positive complex exponential. If A's offset is a and its complex coefficients are A_n, its field at dimensionless time t is the sum of A_n exp(2πi(n+a)t). The mean squared modulus in one unit interval is the sum of squared coefficient magnitudes (Parseval's identity). It is not a measured optical power.

The cross product of two such fields, A times conjugate(B), has coefficient C_m = sum over n of A_(n+m) conjugate(B_n) at the label m+a−b. The function `beat(A,B,m)` returns this **complex coefficient** and its dimensionless label. Its squared modulus describes the magnitude-squared of that cross term, not a complete detector signal. In particular, cancellation at one label is not cancellation of every cross term or of the sum of both fields' squared moduli. This is direct finite linear algebra; it does not generate a converted field.

## Synthetic demonstrations

```js
import { finiteSeries, beat, meanSquare } from "./js/finite-series.js";
const A = finiteSeries([[0, 1, 0], [1, 1, 0]], 0.25);
const B = finiteSeries([[0, 1, 0], [1, 1, 0]], 0.125);
const C = finiteSeries([[0, 1, 0], [1, -1, 0]], 0.125);

meanSquare(B);                 // 2
meanSquare(C);                 // 2
beat(A, B, 0).amplitude;       // [2, 0]
beat(A, C, 0).amplitude;       // [0, 0]
beat(A, C, 1).amplitude;       // [1, 0]
```

The second pair has the same coefficient magnitudes, but a relative sign: the contributions cancel. One can also have no contribution when there are no matching shifted indices. Multiplying both series by the same complex phase leaves the cross coefficient unchanged. A change of time origin rotates its phase, with magnitude unchanged.

## Verification and limits

Run `node --test tests/js/finite-series.test.mjs` (also in the library checks). The tests cover input validation, immutability, finite-support overlap, known simple coefficients, Parseval, common phase invariance, time-origin invariance and comparison against a direct sampled integral of the product over one dimensionless period after removing its offset. The latter is independent of the shared-index summation and exact for the small, finite integer harmonics used (up to floating-point rounding).

The examples use small integer labels and ordinary JavaScript floating-point arithmetic; they make no accuracy guarantee for extreme scales. This module has no conversion dynamics, no material data, no absolute frequency or wavelength, no calibration and no claim about nonlinear physical performance. The ideal finite-comb mathematical result cited in #159 motivates the example but does not validate any physical propagation. Future UI can show synthetic inputs and their cross terms as a teaching example; a physical model or shared optical backend is not implied by this representation.
