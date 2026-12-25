// One particle on a table whose ground can change while it moves: what the sandbox and the games on a table run on. No drawing here.
//
// Natural units, ħ = m = 1. The grid is periodic, so a strip along its edges absorbs what reaches it, as if the table went on for
// ever. What is absorbed has left: `lost` is the chance of that, and it stays in the books through every measurement.

import { qm } from "../kit/qm.js";

/** A step from 1 inside to 0 outside, over about a cell. `d` is the distance out from the edge. */
export const soft = (d, over) => 1 / (1 + Math.exp(Math.min(Math.max(d / over, -40), 40)));

/** How far a point is from the stretch between two others. */
export function toSegment(x, y, [ax, ay], [bx, by]) {
  const [ux, uy] = [bx - ax, by - ay];
  const s = Math.min(Math.max(((x - ax) * ux + (y - ay) * uy) / (ux * ux + uy * uy || 1), 0), 1);
  return Math.hypot(x - ax - s * ux, y - ay - s * uy);
}

/** A standard normal number out of two uniform ones. */
export const normal = (random) => Math.sqrt(-2 * Math.log(1 - random())) * Math.cos(2 * Math.PI * random());

export class Table {
  #stepper = null;
  #version = null;
  /** `slope` is a force along x, everywhere the same. It is no part of V, which is what somebody painted. */
  constructor({ n, length, edge = 3.5, dt, slope = 0 }) {
    this.slope = slope;
    this.grid = qm.Grid2D.periodic({ n, length });
    this.dt = dt;
    this.mask = edge ? qm.evolve2d.absorbingMask({ grid: this.grid, width: edge }) : null;
    this.V = new Float64Array(this.grid.size);
    this.changed();
    this.empty();
    const { nx, ny, dx, dy } = this.grid;
    const [a, b] = [Math.ceil(edge / dx), Math.ceil(edge / dy)];
    this.crop = { i0: a, i1: Math.min(nx - a + 1, nx), j0: b, j1: Math.min(ny - b + 1, ny) }; // what is not in the strip
  }
  /** The part of the table that shows, from the first cell's point to the last one's. */
  get extent() {
    const { grid: { x, y }, crop: { i0, i1, j0, j1 } } = this;
    return { x0: x[i0], x1: x[i1 - 1], y0: y[j0], y1: y[j1 - 1] };
  }
  /** A number that goes with what is in V: another table with the same ground has the same one, and any other ground another. */
  get version() {
    if (this.#version === null) {
      let h = 2166136261;
      for (const v of new Uint32Array(Float32Array.from(this.V).buffer)) h = Math.imul(h ^ v ^ (v >>> 15), 16777619);
      this.#version = h >>> 0;
    }
    return this.#version;
  }
  /** Say so after writing to V. */
  changed() {
    this.#version = null;
    this.#stepper = null;
  }
  empty() {
    this.psi = { re: new Float64Array(this.grid.size), im: new Float64Array(this.grid.size) };
    this.lost = 0;
    this.waves = 0; // how many have been thrown into the one there is
  }
  /** Sets V to f(x, y) everywhere. */
  shape(f) {
    const { grid: { x, y, nx, ny }, V } = this;
    for (let i = 0, q = 0; i < nx; i++) for (let j = 0; j < ny; j++, q++) V[q] = f(x[i], y[j]);
    this.changed();
  }
  /** A Gaussian wave of width `sigma` (that of |ψ|²) round (x, y), moving with momentum (kx, ky). */
  wave({ x, y, kx = 0, ky = 0, sigma = 1.5 }) {
    const { grid } = this;
    const [sx, sy] = [sigma].flat().length === 2 ? sigma : [sigma, sigma];
    const px = qm.packets.freeGaussian({ sigma0: sx, x0: x, k0: kx }).psi(grid.x);
    const py = qm.packets.freeGaussian({ sigma0: sy, x0: y, k0: ky }).psi(grid.y);
    return grid.normalize(grid.product(px, py));
  }
  /**
   * Throws a wave in. With `add` it joins what is there already: still one particle, now with one more way to be, each as likely
   * as the others were when they were thrown. Either way all chances add up to 1 again.
   */
  throwIn(packet, { add = false } = {}) {
    const wave = this.wave(packet);
    const { psi } = this;
    if (!add || !this.waves || this.norm() < 1e-6) {
      this.psi = wave;
      this.waves = 1;
    } else {
      const old = Math.sqrt(this.waves / this.norm());
      for (let q = 0; q < wave.re.length; q++) {
        wave.re[q] += old * psi.re[q];
        wave.im[q] += old * psi.im[q];
      }
      this.psi = this.grid.normalize(wave);
      this.waves++;
    }
    this.lost = 0;
  }
  advance(steps) {
    if (steps < 1) return;
    if (!this.waves) return;
    const { grid: { x, ny }, slope } = this;
    this.#stepper ??= qm.evolve2d.splitStep({ grid: this.grid, V: slope ? this.V.map((v, q) => v - slope * x[Math.floor(q / ny)]) : this.V, dt: this.dt, mask: this.mask });
    this.psi = this.#stepper.step(this.psi, steps);
    this.lost = Math.max(1 - this.norm(), 0);
  }
  /** The chance that the particle is on the table. */
  norm() {
    return this.grid.norm(this.psi) ** 2;
  }
  /** Changes the ground along a stroke from `from` to `to`: up to at least `height`, or down to it if that is negative, or back to 0. */
  stroke({ from, to, radius, height }) {
    const { grid: { x, y, nx, ny, dx }, V } = this;
    for (let i = 0, q = 0; i < nx; i++) {
      for (let j = 0; j < ny; j++, q++) {
        const d = toSegment(x[i], y[j], from, to) - radius;
        if (d > 5 * dx) continue;
        const s = soft(d, 0.35 * dx);
        if (height > 0) V[q] = Math.max(V[q], height * s);
        else if (height < 0) V[q] = Math.min(V[q], height * s);
        else V[q] *= 1 - s;
      }
    }
    this.changed();
  }
  /** Multiplies ψ by f(q) and makes all chances add up to 1 again, with what has left in the same proportion. */
  #weigh(f, lost) {
    const { psi: { re, im }, grid } = this;
    let s = 0;
    for (let q = 0; q < re.length; q++) {
      const w = f(q);
      re[q] *= w;
      im[q] *= w;
      s += re[q] * re[q] + im[q] * im[q];
    }
    const all = s * grid.dA + lost;
    const k = 1 / Math.sqrt(all);
    for (let q = 0; q < re.length; q++) {
      re[q] *= k;
      im[q] *= k;
    }
    this.lost = lost / all;
  }
  /** The chance that a look at (x, y) finds the particle there: a soft spot whose sensitivity falls to 0.61 at `radius`. */
  chanceAt(x, y, radius) {
    const { grid, psi: { re, im } } = this;
    let s = 0;
    for (let i = 0, q = 0; i < grid.nx; i++) {
      for (let j = 0; j < grid.ny; j++, q++) {
        const d = (grid.x[i] - x) ** 2 + (grid.y[j] - y) ** 2;
        s += Math.exp(-d / (2 * radius * radius)) * (re[q] * re[q] + im[q] * im[q]);
      }
    }
    return s * grid.dA;
  }
  /**
   * Looks at one spot: is it there? Yes leaves the part of ψ inside the spot, and no leaves the rest, with a hole in it. The spot
   * is soft, E = e^{−r²/2w²}, and the two answers multiply ψ by √E and √(1 − E).
   */
  lookAt(x, y, radius, random) {
    const { grid } = this;
    const chance = this.chanceAt(x, y, radius);
    const yes = random() < chance;
    const at = (q) => Math.exp(-((grid.x[Math.floor(q / grid.ny)] - x) ** 2 + (grid.y[q % grid.ny] - y) ** 2) / (2 * radius * radius));
    this.#weigh(yes ? (q) => Math.sqrt(at(q)) : (q) => Math.sqrt(1 - at(q)), yes ? 0 : this.lost);
    if (yes) this.waves = 1;
    return { yes, chance };
  }
  /**
   * Asks where it is, to within `blur`: a place drawn from |ψ|² blurred by that much, and ψ narrowed to round it, which is the
   * measurement with operators ∝ e^{−(r−r₀)²/4w²}. Null if the particle turns out to have left.
   */
  find(blur, random) {
    const { grid, psi: { re, im } } = this;
    let u = random();
    let q = 0;
    let s = 0;
    for (; q < re.length; q++) {
      s += (re[q] * re[q] + im[q] * im[q]) * grid.dA;
      if (s > u) break;
    }
    if (q === re.length) {
      this.empty();
      this.lost = 1;
      return null;
    }
    const x = grid.x[Math.floor(q / grid.ny)] + (random() - 0.5) * grid.dx + blur * normal(random);
    const y = grid.y[q % grid.ny] + (random() - 0.5) * grid.dy + blur * normal(random);
    this.#weigh((p) => Math.exp(-((grid.x[Math.floor(p / grid.ny)] - x) ** 2 + (grid.y[p % grid.ny] - y) ** 2) / (4 * blur * blur)), 0);
    this.waves = 1;
    return { x, y };
  }
  /** ψ as re, im pairs, with `unit` as 1. */
  texture(unit = 1) {
    const { psi: { re, im } } = this;
    const out = new Float32Array(2 * re.length);
    for (let q = 0; q < re.length; q++) {
      out[2 * q] = re[q] / unit;
      out[2 * q + 1] = im[q] / unit;
    }
    return out;
  }
  /** The mean energy of what is on the table, and its two parts, by the grid's own derivatives. */
  energy() {
    const { grid: { nx, ny, dx, dy, dA }, psi: { re, im }, V } = this;
    const p = this.norm();
    if (p < 1e-9) return null;
    let [kinetic, potential] = [0, 0];
    // −ψ*∇²ψ/2 with fourth-order differences.
    for (let i = 0, q = 0; i < nx; i++) {
      for (let j = 0; j < ny; j++, q++) {
        const at = (a, k, l) => a[((i + k + nx) % nx) * ny + ((j + l + ny) % ny)];
        const second = (a) => (16 * (at(a, 1, 0) + at(a, -1, 0)) - at(a, 2, 0) - at(a, -2, 0) - 30 * a[q]) / (12 * dx * dx)
          + (16 * (at(a, 0, 1) + at(a, 0, -1)) - at(a, 0, 2) - at(a, 0, -2) - 30 * a[q]) / (12 * dy * dy);
        if (re[q] || im[q]) kinetic -= 0.5 * (re[q] * second(re) + im[q] * second(im));
        potential += V[q] * (re[q] * re[q] + im[q] * im[q]);
      }
    }
    return { kinetic: (kinetic * dA) / p, potential: (potential * dA) / p };
  }
}

/** A clock of whole steps: `count(t)` is how many steps of `dt` fit in t, the same however the time was cut into frames. */
export const count = (t, dt) => Math.floor(t / dt + 1e-6);
