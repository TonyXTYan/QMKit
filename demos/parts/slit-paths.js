// Two slits with soft edges, the wave behind them, and the paths that the pilot wave theory gives a particle in it. No drawing here.
//
// Natural units, ħ = m = 1. Along the way to the screen the wave is a plane wave, so every particle goes at the same speed v = k and is a
// distance vt behind the slits at the time t. Along the screen it is one Gaussian for each open slit, free from t = 0 on, whose form is
// exact. These are the slits of Philippidis, Dewdney and Hiley, Il Nuovo Cimento B 52, 15 (1979).

import { qm } from "../kit/qm.js";

const POINTS = 6001; // of the tables of chance

/** From the chance of being below y, to y and back: `density` at evenly spaced points from `from`, `step` apart. */
class Chances {
  constructor(density, from, step) {
    const n = density.length;
    const sums = new Float64Array(n);
    const at = (i) => density[Math.min(Math.max(i, 0), n - 1)];
    // The integral of the cubic through four neighbours, over the middle one of its three stretches.
    for (let i = 1; i < n; i++) sums[i] = sums[i - 1] + (step / 24) * (13 * (at(i - 1) + at(i)) - at(i - 2) - at(i + 1));
    Object.assign(this, { density, sums, from, step, total: sums[n - 1] });
  }
  below(y) {
    const { density, sums, from, step, total } = this;
    const at = Math.min(Math.max((y - from) / step, 0), sums.length - 1.000001);
    const [i, s] = [Math.floor(at), at % 1];
    const [a, b] = [density[i] * step, density[i + 1] * step];
    const rise = sums[i + 1] - sums[i];
    // Hermite: right in value and slope at both ends of the stretch.
    return (sums[i] + a * s + (3 * rise - 2 * a - b) * s * s + (a + b - 2 * rise) * s ** 3) / total;
  }
  /** The y that a share u of the chance is below. */
  place(u) {
    const { sums, from, step, total } = this;
    let [lo, hi] = [0, sums.length - 1];
    while (hi - lo > 1) {
      const mid = (lo + hi) >> 1;
      if (sums[mid] <= u * total) lo = mid;
      else hi = mid;
    }
    let [a, b] = [from + lo * step, from + hi * step];
    for (let i = 0; i < 40; i++) {
      const mid = (a + b) / 2;
      if (this.below(mid) < u) a = mid;
      else b = mid;
    }
    return (a + b) / 2;
  }
}

export class SlitWave {
  /** `width` holds 95% of what one slit lets through, four of its standard deviations. `distance` is from the slits to the screen. */
  constructor({ open = "both", separation = 7, width = 1.4, wave = 1.1, distance = 22 } = {}) {
    this.k = (2 * Math.PI) / wave;
    this.distance = distance;
    this.sigma = width / 4;
    this.end = distance / this.k; // when a particle is at the screen
    this.centres = { both: [-separation / 2, separation / 2], upper: [separation / 2], lower: [-separation / 2] }[open];
    this.slits = this.centres.map((c) => [c - width / 2, c + width / 2]);
    this.packets = this.centres.map((x0) => qm.packets.freeGaussian({ sigma0: this.sigma, x0 }));
    this.fringe = (wave * distance) / separation;
    // Two slits that overlap do not add up to 1 by themselves.
    this.size = 1;
    this.starts = this.#chances(0);
    this.size = 1 / Math.sqrt(this.starts.total);
    this.lands = this.#chances(this.end);
  }
  #chances(t) {
    const reach = Math.max(...this.centres.map(Math.abs)) + 9 * this.packets[0].sigma(t);
    const step = (2 * reach) / (POINTS - 1);
    return new Chances(this.density(Float64Array.from({ length: POINTS }, (_, i) => i * step - reach), t), -reach, step);
  }
  /** ψ along the screen at the places `y` at the time t. */
  psi(y, t) {
    const re = new Float64Array(y.length);
    const im = new Float64Array(y.length);
    for (const packet of this.packets) {
      const one = packet.psi(y, t);
      for (let i = 0; i < y.length; i++) {
        re[i] += one.re[i] * this.size;
        im[i] += one.im[i] * this.size;
      }
    }
    return { re, im };
  }
  density(y, t) {
    const { re, im } = this.psi(y, t);
    return re.map((v, i) => v * v + im[i] * im[i]);
  }
  /**
   * The velocity along the screen that the wave gives a particle at y: the guiding equation v = Im(ψ′/ψ). Each packet is a constant times
   * exp(−a(y − c)²), with a = 1/(4σ² + 2it), so the slope needs no difference between neighbours.
   */
  velocity(y, t) {
    const s = 4 * this.sigma ** 2;
    const size = s * s + 4 * t * t;
    const [a, b] = [s / size, (-2 * t) / size]; // the real and imaginary parts of a
    const { centres } = this;
    const near = Math.min(...centres.map((c) => (y - c) ** 2)); // taken out of every packet, so that none is 0 far away
    let [re, im, dre, dim] = [0, 0, 0, 0];
    for (const c of centres) {
      const u = y - c;
      const [r, turn] = [Math.exp(-a * (u * u - near)), -b * u * u];
      const [p, q] = [r * Math.cos(turn), r * Math.sin(turn)];
      re += p;
      im += q;
      dre -= 2 * u * (a * p - b * q);
      dim -= 2 * u * (a * q + b * p);
    }
    return (dim * re - dre * im) / (re * re + im * im);
  }
  /**
   * The path of a particle that starts at y: `[t, y]` pairs up to the screen, by Dormand and Prince's rule, which picks its own steps. They get short
   * where a dark fringe is crossed.
   */
  path(y, { tolerance = 1e-8, longest = this.end / 90 } = {}) {
    const f = (at, time) => this.velocity(at, time);
    const out = [[0, y]];
    let [t, h, k1] = [0, this.end / 400, f(y, 0)];
    while (t < this.end) {
      h = Math.min(h, longest, this.end - t);
      const k2 = f(y + (h * k1) / 5, t + h / 5);
      const k3 = f(y + h * ((3 * k1) / 40 + (9 * k2) / 40), t + (3 * h) / 10);
      const k4 = f(y + h * ((44 * k1) / 45 - (56 * k2) / 15 + (32 * k3) / 9), t + (4 * h) / 5);
      const k5 = f(y + h * ((19372 * k1) / 6561 - (25360 * k2) / 2187 + (64448 * k3) / 6561 - (212 * k4) / 729), t + (8 * h) / 9);
      const k6 = f(y + h * ((9017 * k1) / 3168 - (355 * k2) / 33 + (46732 * k3) / 5247 + (49 * k4) / 176 - (5103 * k5) / 18656), t + h);
      const next = y + h * ((35 * k1) / 384 + (500 * k3) / 1113 + (125 * k4) / 192 - (2187 * k5) / 6784 + (11 * k6) / 84);
      const k7 = f(next, t + h);
      const off = Math.abs(h * ((71 * k1) / 57600 - (71 * k3) / 16695 + (71 * k4) / 1920 - (17253 * k5) / 339200 + (22 * k6) / 525 - k7 / 40));
      if (off <= tolerance || h < 1e-9 * this.end) {
        t = this.end - t - h < 1e-12 * this.end ? this.end : t + h;
        y = next;
        k1 = k7;
        out.push([t, y]);
      }
      h *= Math.min(Math.max(0.9 * (tolerance / Math.max(off, 1e-30)) ** 0.2, 0.2), 4);
    }
    return out;
  }
}
