// A fresh light pulse for each observation of a fixed number of atoms.
// Atomic index i counts atoms on the right. All preparations here have real amplitudes.
import { qm } from "../kit/qm.js";
import { levelsAt, oscillator, spinState, superpose } from "./phase-space.js";

export const DT = 0.02;
export const DY = 0.05;
export const EDGE = 16;
export const WINDOW = 12;
// Four samples per shortest angular period, including NOON's cos(Nφ).
export const resolution = (n) => ({ rows: Math.max(65, 2 * n + 1), columns: Math.max(128, 4 * n) });
const list = (n, f) => Array.from({ length: n }, (_, i) => f(i));
const norm = (v) => v.re.reduce((s, x, i) => s + x * x + v.im[i] ** 2, 0);
const unit = (v) => superpose([[1, 0, v]]);
const sum = (a, b) =>
  superpose([
    [1, 0, a],
    [1, 0, b],
  ]);
export const pure = (v) => ({ n: v.re.length, ...qm.density.pure(v) });
export function atoms({ count: n, preparation, left, tilt }) {
  const pole = (k) => spinState.dicke(n, k);
  const spin = (angle) => spinState.coherent(n, (angle * Math.PI) / 180);
  if (preparation === "number") return pole(n - left);
  if (preparation === "noon") return sum(pole(0), pole(n));
  if (preparation === "cat") return sum(spin(tilt), spin(180 - tilt));
  return spin(tilt);
}

export function light({ levels: n, probe, amplitude: a, photons, squeeze }) {
  let v;
  if (probe === "fock") v = oscillator.fock(n, photons);
  else if (probe === "squeezed") {
    // D(α) S(r)|0⟩. bright() gives relative amplitudes. Restore the
    // vacuum prefactor before estimating the probability beyond the cutoff.
    v = oscillator.bright(n, a ?? 0, squeeze);
    const scale = 1 / Math.sqrt(Math.cosh(squeeze));
    v.re = v.re.map((x) => x * scale);
  } else {
    v = oscillator.coherent(n, a);
    if (probe === "cat") for (let i = 0; i < n; i++) v.re[i] *= i % 2 ? 0 : Math.sqrt(2 / (1 + Math.exp(-2 * a * a)));
  }
  const pulse = unit(v);
  const photonsMean = pulse.re.reduce((sum, x, k) => sum + k * (x * x + pulse.im[k] ** 2), 0);
  return { pulse, photonsMean, tail: Math.max(0, 1 - norm(v)) };
}

// Apply exp(−i angle Jz) to the atoms. For indices i,j the difference
// of the Jz eigenvalues is j−i. Diagonal observations commute with this turn.
export function undoShift(rho, angle) {
  if (!angle) return rho;
  const { n, re, im } = rho;
  const out = { n, re: new Float64Array(n * n), im: new Float64Array(n * n) };
  for (let k = 0; k < n * n; k++) {
    const phase = (Math.floor(k / n) - (k % n)) * angle;
    const c = Math.cos(phase), s = Math.sin(phase);
    out.re[k] = c * re[k] - s * im[k];
    out.im[k] = s * re[k] + c * im[k];
  }
  return out;
}

// Given m, U rotates the optical amplitude through +mφ. The two partial
// traces need only overlaps between these rows and mixtures of their projectors.
export function instrument(pulse, count, phase) {
  const rows = list(count + 1, (i) => {
    const angle = (count / 2 - i) * phase;
    return { re: pulse.re.map((x, k) => x * Math.cos(k * angle)), im: pulse.re.map((x, k) => x * Math.sin(k * angle)) };
  });
  const projectors = rows.map(pure);
  const overlaps = list(rows.length, (i) =>
    list(rows.length, (j) => {
      let x = 0,
        y = 0;
      const a = rows[i],
        b = rows[j];
      for (let k = 0; k < a.re.length; k++) {
        x += a.re[k] * b.re[k] + a.im[k] * b.im[k];
        y += a.im[k] * b.re[k] - a.re[k] * b.im[k];
      }
      return [x, y];
    }),
  );
  function reduce(state) {
    const atom = pure(state),
      optical = pure(pulse);
    for (const part of ["re", "im"]) {
      optical[part].fill(0);
      projectors.forEach((rho, i) => {
        const weight = state.re[i] ** 2 + state.im[i] ** 2;
        rho[part].forEach((x, k) => (optical[part][k] += weight * x));
      });
    }
    overlaps.forEach((row, i) =>
      row.forEach(([x, y], j) => {
        const k = i * atom.n + j,
          a = atom.re[k],
          b = atom.im[k];
        atom.re[k] = a * x - b * y;
        atom.im[k] = a * y + b * x;
      }),
    );
    return { atom, optical };
  }
  // <y|k> = (-i)^k h_k(y). Cache the diagonal Kraus amplitudes for every grid point.
  function kraus(y) {
    const h = levelsAt(y, pulse.re.length);
    const re = new Float64Array(rows.length),
      im = new Float64Array(rows.length);
    rows.forEach((v, i) => {
      for (let k = 0; k < h.length; k++) {
        const t = k & 2 ? -h[k] : h[k];
        re[i] += t * (k & 1 ? v.im[k] : v.re[k]);
        im[i] += t * (k & 1 ? -v.re[k] : v.im[k]);
      }
    });
    return { re, im };
  }
  const grid = list((2 * EDGE) / DY + 1, (i) => kraus((i - EDGE / DY) * DY));
  function distribution(state) {
    const weights = state.re.map((x, i) => x * x + state.im[i] ** 2);
    return grid.map((v) => weights.reduce((s, w, i) => s + w * (v.re[i] ** 2 + v.im[i] ** 2), 0));
  }
  return { reduce, distribution, kraus, grid };
}

export function condition(state, k) {
  return unit({
    re: state.re.map((x, i) => x * k.re[i] - state.im[i] * k.im[i]),
    im: state.im.map((y, i) => y * k.re[i] + state.re[i] * k.im[i]),
  });
}
export function pick(weights, random) {
  let u = random() * weights.reduce((s, x) => s + x, 0);
  for (let i = 0; i < weights.length; i++) if ((u -= weights[i]) < 0) return i;
  return weights.length - 1;
}
export function mean(rho) {
  let s = 0;
  for (let i = 0; i < rho.n; i++) s += rho.re[i * (rho.n + 1)] * ((rho.n - 1) / 2 - i);
  return s;
}

// Exact finite interval solution of the commuting diffusive SME. Draw the
// increment from its predictive Gaussian mixture, then apply a positive
// diagonal filter and the dephasing from unread light.
export function filter(rho, kappa, eta, dy, dt = DT) {
  const n = rho.n;
  const f = list(n, (i) => {
    const m = (n - 1) / 2 - i;
    return Math.exp(Math.sqrt(eta * kappa) * m * dy - eta * kappa * m * m * dt);
  });
  const trace = f.reduce((s, x, i) => s + x * x * rho.re[i * (n + 1)], 0);
  const update = (a) =>
    a.map((x, q) => {
      const i = Math.floor(q / n),
        j = q % n;
      return (x * f[i] * f[j] * Math.exp(-0.5 * (1 - eta) * kappa * dt * (i - j) ** 2)) / trace;
    });
  return { n, re: update(rho.re), im: update(rho.im) };
}
export function increment(rho, kappa, eta, random) {
  const i = pick(
    list(rho.n, (i) => rho.re[i * (rho.n + 1)]),
    random,
  );
  const z = Math.sqrt(-2 * Math.log(1 - random())) * Math.cos(2 * Math.PI * random());
  return Math.sqrt(eta * kappa) * (rho.n - 1 - 2 * i) * DT + Math.sqrt(DT) * z;
}

// One coherent reference interval, ignoring the result. For a NOON input
// only the corner coherence changes. Its initial value is 1/2, so the
// eigenvalues of the difference are ± half the distance between multipliers.
export function noonDistance({ count, amplitude, kappa }) {
  const photons = amplitude ** 2;
  const angle = (count * Math.sqrt(kappa * DT)) / amplitude;
  const radius = Math.exp(photons * (Math.cos(angle) - 1));
  const residual = photons * (Math.sin(angle) - angle);
  const weak = Math.exp((-kappa * DT * count ** 2) / 2);
  return Math.hypot(radius * Math.cos(residual) - weak, radius * Math.sin(residual)) / 2;
}

// Best equal-prior decision between the two poles using only this detector.
// Normalise each grid as for sampling, including ties and non-Gaussian pulses.
export function poleSuccess(meter, count) {
  const laws = [0, count].map((i) => {
    const density = meter.distribution(spinState.dicke(count, i));
    const mass = density.reduce((s, x) => s + x, 0);
    return density.map((x) => x / mass);
  });
  return laws[0].reduce((sum, x, i) => sum + Math.max(x, laws[1][i]), 0) / 2;
}

// Push the Born weights through y → E[Jz | y]. Keep the full physical
// range even for a Fock state, whose estimates all land in one bin.
export function pulseEstimates(state, meter, density, selected) {
  const n = state.re.length - 1;
  const bins = 41, width = n / bins;
  const mass = Array(bins).fill(0);
  const total = density.reduce((a, b) => a + b, 0);
  const moments = state.re.map((x, i) => (n / 2 - i) * (x * x + state.im[i] ** 2));
  let marker = null;
  density.forEach((weight, k) => {
    if (!weight) return;
    const { re, im } = meter.grid[k];
    let first = 0;
    for (let i = 0; i <= n; i++) first += moments[i] * (re[i] ** 2 + im[i] ** 2);
    const estimate = first / weight;
    if (k === selected) marker = estimate;
    const bin = Math.floor((estimate + n / 2) / width);
    mass[Math.max(0, Math.min(bins - 1, bin))] += weight / total;
  });
  return { mass, marker, width };
}

// The integrated QND record is a mixture fixed by the initial populations.
// At time t, Y/(2√(ηκ)t) given m is normal with mean m and variance 1/(4ηκt).
export function currentEstimates(prior, rate, time, marker) {
  if (!(rate * time > 0)) return null;
  const sigma = 1 / (2 * Math.sqrt(rate * time));
  const poles = [];
  let lo = marker, hi = marker;
  prior.re.forEach((x, i) => {
    const m = (prior.re.length - 1) / 2 - i;
    const weight = x * x + prior.im[i] ** 2;
    if (!weight) return;
    poles.push([m, weight]);
    if (weight > 1e-10) {
      lo = Math.min(lo, m - 4 * sigma);
      hi = Math.max(hi, m + 4 * sigma);
    }
  });
  const steps = Math.max(180, Math.ceil(5 * (hi - lo) / sigma));
  const points = list(steps + 1, (i) => {
    const v = lo + (hi - lo) * i / steps;
    let sum = 0;
    for (const [m, weight] of poles) sum += weight * Math.exp(-0.5 * ((v - m) / sigma) ** 2);
    return [v, sum / (sigma * Math.sqrt(2 * Math.PI))];
  });
  return { points, marker, sigma };
}
