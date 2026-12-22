// The physics behind the gallery, on QMKit alone: no drawing and no DOM, so tests/js/demos.test.mjs runs it in Node.
//
// Natural units throughout, ħ = m = 1: a packet of wavenumber k moves at speed k with energy k²/2.

import * as qm from "../js/qmkit.js";

const sum = (a, from, to) => {
  let s = 0;
  for (let i = from; i < to; i++) s += a[i];
  return s;
};

/** One particle on a 2D grid, evolved with an absorbing edge that remembers what it took. */
class Scene {
  constructor({ grid, V, mask, psi, dt, tEnd }) {
    Object.assign(this, { grid, V, psi, dt, tEnd, t: 0 });
    this.stepper = qm.evolve2d.splitStep({ grid, V, dt, mask });
    this.absorbed = new Float64Array(grid.size);
    let peak = 0;
    for (let q = 0; q < grid.size; q++) peak = Math.max(peak, psi.re[q] ** 2 + psi.im[q] ** 2);
    this.peak = Math.sqrt(peak); // |ψ| at the start, the unit of height and brightness
  }
  advance(steps) {
    this.psi = this.stepper.step(this.psi, steps, this.absorbed);
    this.t += steps * this.dt;
  }
  /** ψ in units of its starting peak, interleaved for a two-channel texture. */
  texture(out = new Float32Array(2 * this.grid.size)) {
    const { re, im } = this.psi;
    for (let q = 0; q < re.length; q++) {
      out[2 * q] = re[q] / this.peak;
      out[2 * q + 1] = im[q] / this.peak;
    }
    return out;
  }
  /** Probability in each column of cells, on the grid and already absorbed, so the total stays 1. */
  columns() {
    const { nx, ny, dx, dA } = this.grid;
    const p = this.grid.marginals(this.psi).x;
    for (let i = 0; i < nx; i++) p[i] = p[i] * dx + sum(this.absorbed, i * ny, (i + 1) * ny) * dA;
    return p;
  }
}

/** ∫|φ(k)|² T(k²/2) dk: what a wall that is straight along y lets through of a packet with a spread of k_x. */
export function averageT(packet, barrier) {
  const s = packet.sigmaK;
  const lo = Math.max(packet.k0 - 7 * s, 1e-3);
  const n = 1200;
  const dk = (packet.k0 + 7 * s - lo) / n;
  const k = Float64Array.from({ length: n }, (_, i) => lo + (i + 0.5) * dk);
  const phi = packet.phi(k);
  let total = 0;
  for (let i = 0; i < n; i++) total += (phi.re[i] ** 2 + phi.im[i] ** 2) * barrier.solve(k[i] ** 2 / 2).T;
  return total * dk;
}

// --- tunnelling ----------------------------------------------------------------------------------------------------------
// dt stays below 4π/k_max² (k_max = π/dx): above that, split-step couples the packet to grid waves with 2π/dt more energy,
// which show up as faint fast streaks.
export const TUNNEL = { length: [56, 40], n: [512, 128], start: -13, sigma: 2.2, gap: 1.5, edge: 5, dt: 0.014 };

export class Tunnelling extends Scene {
  constructor({ shape = "wall", energy = 4.5, height = 6, size = 0.5, angle = 0 } = {}) {
    const { n, length, start, sigma, gap, edge, dt } = TUNNEL;
    const grid = qm.Grid2D.periodic({ n, length });
    const k = Math.sqrt(2 * energy);
    const th = (angle * Math.PI) / 180;
    const px = qm.packets.freeGaussian({ sigma0: sigma, x0: start, k0: k * Math.cos(th) });
    const py = qm.packets.freeGaussian({ sigma0: sigma, x0: start * Math.tan(th), k0: k * Math.sin(th) });

    // The edges of the walls along x, or a round pillar with an edge softened over about one cell.
    const edges = shape === "double" ? [0, size, size + gap, 2 * size + gap] : [0, size];
    let V = new Float64Array(grid.size);
    if (height > 0 && shape === "pillar") {
      for (let i = 0; i < grid.nx; i++) {
        for (let j = 0; j < grid.ny; j++) {
          const r = Math.hypot(grid.x[i], grid.y[j]);
          V[i * grid.ny + j] = height / (1 + Math.exp((r - size) / (0.3 * grid.dx)));
        }
      }
    } else if (height > 0) {
      const wall = new Float64Array(grid.nx);
      for (let e = 0; e < edges.length; e += 2) {
        grid.gx.coverage(edges[e], edges[e + 1]).forEach((c, i) => (wall[i] += height * c));
      }
      V = grid.product(wall, new Float64Array(grid.ny).fill(1));
    }
    super({
      grid, V, dt,
      mask: qm.evolve2d.absorbingMask({ grid, width: edge }),
      psi: grid.normalize(grid.product(px.psi(grid.x), py.psi(grid.y))),
      tEnd: (3.2 * -start) / px.k0,
    });
    this.edges = shape === "pillar" ? [-size, size] : edges;
    this.expected = null;
    if (shape !== "pillar") {
      const levels = edges.map((_, i) => (i % 2 === 0 ? height : 0));
      this.expected = averageT(px, qm.scatter.piecewise({ edges, V: [0, ...levels] }));
    }
  }
  /** Probability before, inside and beyond the obstacle. For a pillar, beyond means past it in x, either side. */
  shares() {
    const p = this.columns();
    const { x, nx, dx } = this.grid;
    const [a, b] = [this.edges[0], this.edges[this.edges.length - 1]];
    const out = { before: 0, inside: 0, beyond: 0 };
    for (let i = 0; i < nx; i++) {
      // The cell's share left of each face, so that a wall edge inside a cell splits it.
      const left = (e) => Math.min(Math.max((e - x[i]) / dx + 0.5, 0), 1);
      out.before += p[i] * left(a);
      out.inside += p[i] * (left(b) - left(a));
      out.beyond += p[i] * (1 - left(b));
    }
    return out;
  }
}

// --- double slit ------------------------------------------------------------------------------------------------------------
export const SLITS = {
  length: [52, 60], center: [-2, 0], n: [256, 256], start: -16, sigma: [2.2, 3.4],
  wall: [-5, -4.2], height: 80, screen: 18, edge: 5, dt: 0.01,
};

export class DoubleSlit extends Scene {
  constructor({ k = 5, separation = 6, width = 1.2, open = "both" } = {}) {
    const { n, length, center, start, sigma, wall, height, screen, edge, dt } = SLITS;
    const grid = qm.Grid2D.periodic({ n, length, center });
    const px = qm.packets.freeGaussian({ sigma0: sigma[0], x0: start, k0: k });
    const py = qm.packets.freeGaussian({ sigma0: sigma[1] });
    const slits = [];
    if (open !== "lower") slits.push([separation / 2 - width / 2, separation / 2 + width / 2]);
    if (open !== "upper") slits.push([-separation / 2 - width / 2, -separation / 2 + width / 2]);
    const solid = new Float64Array(grid.ny).fill(height);
    for (const [a, b] of slits) grid.gy.coverage(a, b).forEach((c, j) => (solid[j] -= height * c));
    // A thin absorbing edge on three sides; on the fourth, an absorbing layer that starts at the screen and is the detector.
    const right = center[0] + length[0] / 2;
    const thin = qm.evolve1d.absorbingMask({ grid: grid.gx, width: edge });
    const deep = qm.evolve1d.absorbingMask({ grid: grid.gx, width: right - screen });
    const mx = grid.x.map((x, i) => (x < center[0] ? thin[i] : deep[i]));
    const my = qm.evolve1d.absorbingMask({ grid: grid.gy, width: edge });
    super({
      grid, dt,
      V: grid.product(grid.gx.coverage(...wall), solid),
      mask: grid.product(mx, my),
      psi: grid.normalize(grid.product(px.psi(grid.x), py.psi(grid.y))),
      tEnd: (screen - start + 12) / k,
    });
    this.slits = slits;
    this.first = grid.x.findIndex((x) => x > screen);
    this.fringe = (((2 * Math.PI) / k) * (screen - wall[1])) / separation; // λD/d
  }
  /** Probability absorbed behind the screen so far, in each row of cells along y. */
  clicks() {
    const { nx, ny, dA } = this.grid;
    const p = new Float64Array(ny);
    for (let i = this.first; i < nx; i++) for (let j = 0; j < ny; j++) p[j] += this.absorbed[i * ny + j] * dA;
    return p;
  }
}

/** Draws one row from non-negative weights, then a point inside its cell, uniformly. `total` is the sum of the weights. */
export function sampleRow(weights, total, y, dy, random = Math.random) {
  let u = random() * total;
  let j = 0;
  while (j < weights.length - 1 && (u -= weights[j]) >= 0) j++;
  return y[j] + (random() - 0.5) * dy;
}

export const scenes = { tunnelling: Tunnelling, slits: DoubleSlit };

// --- quantum carpet -----------------------------------------------------------------------------------------------------------
/** A packet in a box of width 1, as a sum of its energy eigenstates. `period` is the full revival time 2πħ/E₁. */
export function carpetState({ start = "packet", x0 = 0.3, sigma = 0.05, momentum = 0, count = 100 } = {}) {
  const well = qm.wells.infinite({ L: 1 });
  const grid = qm.Grid.dirichlet({ n: 1023, xMin: 0, xMax: 1 });
  const psi = start === "flat"
    ? new Float64Array(grid.n).fill(1)
    : qm.packets.freeGaussian({ sigma0: sigma, x0, k0: momentum * Math.PI }).psi(grid.x);
  const coeffs = [];
  let kept = 0;
  const all = grid.norm(psi) ** 2;
  for (let n = 1; n <= count && kept < 0.99999 * all; n++) {
    const c = grid.overlap(well.psi(n, grid.x), psi);
    coeffs.push(c);
    kept += c.re ** 2 + c.im ** 2;
  }
  const state = qm.superpose({ basis: well, coeffs });
  return { state, period: (2 * Math.PI) / well.energy(1), kept: kept / all };
}

/** |⟨Ψ(0)|Ψ(t)⟩|², 1 at a full revival. */
export function returned(state, t) {
  let re = 0;
  let im = 0;
  state.probabilities.forEach((p, i) => {
    re += p * Math.cos(state.energies[i] * t);
    im -= p * Math.sin(state.energies[i] * t);
  });
  return re * re + im * im;
}

/** Ψ on nt × nx points, times e^{i⟨E⟩t}, a phase common to all of Ψ that nothing can measure; interleaved, one row per time. */
export function carpetTexture(state, t0, t1, nt, nx) {
  const x = Float64Array.from({ length: nx }, (_, i) => (i + 0.5) / nx);
  const t = Float64Array.from({ length: nt }, (_, r) => t0 + ((t1 - t0) * (r + 0.5)) / nt);
  const { re, im } = state.psiMap(x, t);
  const out = new Float32Array(2 * nt * nx);
  for (let r = 0, q = 0; r < nt; r++) {
    const c = Math.cos(state.meanEnergy * t[r]);
    const s = Math.sin(state.meanEnergy * t[r]);
    for (let i = 0; i < nx; i++, q++) {
      out[2 * q] = re[q] * c - im[q] * s;
      out[2 * q + 1] = re[q] * s + im[q] * c;
    }
  }
  return out;
}

/** An electron in the same setting, for a sense of scale: lengths in nm, so time and energy come out in fs and eV. */
export function electron(nm = 1) {
  const u = qm.units.EV_NM_FS;
  return { time: (u.mE * nm * nm) / u.hbar, energy: (u.hbar * u.hbar) / (u.mE * nm * nm) };
}
