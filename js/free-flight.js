// Free flight of a wave in two dimensions in one stroke, and the far field that shows its momentum. In JavaScript only: it stands beside
// qmkit.js, which it needs a Grid2D of, and is no part of the library that every implementation has. docs/fourier-flight.md says more.
//
//     import { Grid2D } from "./qmkit.js";
//     import { freeFlight } from "./free-flight.js";

const { PI } = Math;
const asComplex = (psi) => (psi?.re !== undefined && psi.im !== undefined ? psi : { re: psi, im: new Float64Array(psi.length) });

/** Separable continuous-transform convention, sampled on a periodic Grid2D. Copies input. */
function flightTransform2D(grid, wave, inverse = false) {
  const { gx, gy, nx, ny, size } = grid;
  const p = asComplex(wave);
  if (p.re.length !== size || p.im.length !== size) throw new RangeError("free flight needs one complex sample per grid point");
  const re = new Float64Array(size), im = new Float64Array(size);
  const go = inverse ? "fromK" : "toK";
  for (let i = 0; i < nx; i++) {
    const row = gy[go]({ re: Float64Array.from(p.re.slice(i * ny, (i + 1) * ny)), im: Float64Array.from(p.im.slice(i * ny, (i + 1) * ny)) });
    re.set(row.re, i * ny); im.set(row.im, i * ny);
  }
  for (let j = 0; j < ny; j++) {
    const col = gx[go]({ re: Float64Array.from({ length: nx }, (_, i) => re[i * ny + j]), im: Float64Array.from({ length: nx }, (_, i) => im[i * ny + j]) });
    for (let i = 0; i < nx; i++) { re[i * ny + j] = col.re[i]; im[i * ny + j] = col.im[i]; }
  }
  return { re, im };
}
const flightCopy = ({ re, im }) => ({ re: Float64Array.from(re), im: Float64Array.from(im) });

/**
 * Free Schrödinger propagation in two dimensions (H=p²/(2m), p=ħk).
 * The periodic-grid spectral solution has no time-stepping error.
 * detector(t) instead evaluates the sampled open-space Fresnel integral, on x=ħtk/m.
 * It is accurate for localized, adequately sampled sources; no periodic wrap at the output.
 * |detector.wave|² × (ħt/m)² is density with respect to d²k, not d²x. `phi` is the same wave without its factor exp(i m|x|²/(2ħt)) m/(iħt),
 * which turns faster than the detector's samples can follow; at late times it becomes the momentum wave.
 */
class FreeFlight2D {
  constructor({ grid, psi, m = 1, hbar = 1 }) {
    for (const [k, v] of Object.entries({ m, hbar })) if (!(v > 0)) throw new RangeError(`${k} must be positive, got ${v}`);
    if (grid.kind !== "periodic" || !grid.gx || !grid.gy) throw new RangeError("free flight needs a periodic Grid2D");
    if (!Number.isFinite(m) || !Number.isFinite(hbar)) throw new RangeError("finite mass and hbar required");
    this.grid = grid; this.m = m; this.hbar = hbar;
    const wave = asComplex(psi);
    this.initial = flightCopy(wave);
    this.phi = flightTransform2D(grid, this.initial);
  }
  spectrum() { return flightCopy(this.phi); }
  at(t) {
    if (!Number.isFinite(t)) throw new RangeError("finite time required");
    if (t === 0) return flightCopy(this.initial);
    const { grid, hbar, m } = this;
    const f = this.spectrum();
    for (let i = 0, q = 0; i < grid.nx; i++) for (let j = 0; j < grid.ny; j++, q++) {
      const angle = -(hbar * t / (2 * m)) * (grid.gx.k[i] ** 2 + grid.gy.k[j] ** 2);
      const c = Math.cos(angle), s = Math.sin(angle), r = f.re[q];
      f.re[q] = r * c - f.im[q] * s; f.im[q] = r * s + f.im[q] * c;
    }
    return flightTransform2D(grid, f, true);
  }
  detector(t) {
    if (!(Number.isFinite(t) && t > 0)) throw new RangeError("detector needs positive finite flight time");
    const { grid, hbar, m } = this, scale = hbar * t / m;
    const chirped = flightCopy(this.initial);
    for (let i = 0, q = 0; i < grid.nx; i++) for (let j = 0; j < grid.ny; j++, q++) {
      const angle = (grid.x[i] ** 2 + grid.y[j] ** 2) / (2 * scale);
      const c = Math.cos(angle), s = Math.sin(angle), r = chirped.re[q];
      chirped.re[q] = r * c - chirped.im[q] * s; chirped.im[q] = r * s + chirped.im[q] * c;
    }
    const f = flightTransform2D(grid, chirped);
    const phi = flightCopy(f), densityK = new Float64Array(grid.size);
    for (let i = 0, q = 0; i < grid.nx; i++) for (let j = 0; j < grid.ny; j++, q++) {
      densityK[q] = f.re[q] ** 2 + f.im[q] ** 2;
      const angle = scale * (grid.gx.k[i] ** 2 + grid.gy.k[j] ** 2) / 2 - PI / 2;
      const c = Math.cos(angle) / scale, s = Math.sin(angle) / scale, r = f.re[q];
      f.re[q] = r * c - f.im[q] * s; f.im[q] = r * s + f.im[q] * c;
    }
    return { wave: f, phi, densityK, x: grid.gx.k.map(k => scale * k), y: grid.gy.k.map(k => scale * k), dx: scale * grid.gx.dk, dy: scale * grid.gy.dk, scale };
  }
}
/** Analytic free-flight API. The two Fourier transforms never modify the input. */
export const freeFlight = Object.freeze({
  toK2d: (grid, psi) => flightTransform2D(grid, psi),
  fromK2d: (grid, phi) => flightTransform2D(grid, phi, true),
  twoD: (options) => new FreeFlight2D(options),
});
