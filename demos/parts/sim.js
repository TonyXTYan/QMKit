// The physics behind the gallery, on QMKit alone: no drawing and no DOM, so tests/js/demos/sim.test.mjs runs it in Node.
//
// Natural units, ħ = m = 1, unless a demo says otherwise: a packet of wavenumber k moves at speed k with energy k²/2.

import { qm } from "../kit/qm.js";
import { CardWave } from "../kit/card.js";
import { FINENESS } from "../kit/define.js";

// Each demo's simulation keeps to one form, which kit/run.js drives: `t` is its clock, `advance(by)` moves that on, and `frame()` is
// what there is to see and to read. Some also have `end`, `set`, `seek` or something that can be asked of them by name.

const sum = (a, from, to) => {
  let s = 0;
  for (let i = from; i < to; i++) s += a[i];
  return s;
};

/** f(value) now, or once a promise for the value is kept. */
const after = (value, f) => (value?.then ? value.then(f) : f(value));

/** A mask takes its share once in a step. This is one for steps `by` times as long that takes the same in the same time, so that how fine the steps are does not change the edge, or the screen. */
const inTime = (mask, by) => (by === 1 ? mask : mask.map((v) => v ** by));

/**
 * One particle on a 2D grid, evolved with an absorbing edge that remembers what it took. With `gpu`, a GPUDevice, the wave stays on the
 * graphics card: `ready` is then a promise of the start, and `fetch()` brings back what a picture needs. `watch` is what a card notes down.
 */
class Scene {
  constructor({ grid, V, A = null, mask, psi, dt, tEnd, gpu = null, watch }) {
    Object.assign(this, { grid, V, mask, psi, dt, tEnd, t: 0 });
    this.absorbed = new Float64Array(grid.size);
    let peak = 0;
    for (let q = 0; q < grid.size; q++) peak = Math.max(peak, psi.re[q] ** 2 + psi.im[q] ** 2);
    this.peak = Math.sqrt(peak); // |ψ| at the start, the unit of height and brightness
    this.start = { re: psi.re.slice(), im: psi.im.slice() };
    if (gpu) {
      this.card = new CardWave(gpu, { grid, V, dt, mask, A }, watch);
      this.rewind();
      this.ready = this.card.ready;
    } else this.stepper = qm.evolve2d.splitStep({ grid, V, dt, mask, A });
  }
  /** Back to the start, without working out the potential again. */
  rewind() {
    this.psi = { re: this.start.re.slice(), im: this.start.im.slice() };
    this.absorbed.fill(0);
    this.t = 0;
    this.card?.load(this.psi);
    this.wave = null;
  }
  advance(steps) {
    this.t += steps * this.dt;
    if (this.card) this.card.run(steps);
    else this.psi = this.stepper.step(this.psi, steps, this.absorbed);
  }
  /** Brings the wave from the card, if it is there, and with `taken` what the edges have absorbed. */
  fetch({ taken = false } = {}) {
    return this.card?.read({ taken }).then(([wave, absorbed]) => {
      this.wave = wave;
      if (absorbed) this.absorbed = absorbed;
    });
  }
  destroy() {
    this.card?.destroy();
  }
  /** ψ in units of its starting peak, interleaved for a two-channel texture. */
  texture(out = new Float32Array(2 * this.grid.size)) {
    const { wave, peak, psi: { re, im } } = this;
    if (wave) {
      for (let q = 0; q < out.length; q++) out[q] = wave[q] / peak;
      return out;
    }
    for (let q = 0; q < re.length; q++) {
      out[2 * q] = re[q] / peak;
      out[2 * q + 1] = im[q] / peak;
    }
    return out;
  }
  /** What the page shows of a frame, besides the wave. */
  report() {
    return {};
  }
  /** Probability in each column of cells, on the grid and already absorbed, so the total stays 1. */
  columns() {
    const { wave, grid: { nx, ny, dx, dy, dA } } = this;
    const p = wave ? new Float64Array(nx) : this.grid.marginals(this.psi).x;
    if (wave) for (let i = 0, q = 0; i < nx; i++) for (let j = 0; j < 2 * ny; j++, q++) p[i] += wave[q] * wave[q] * dy;
    for (let i = 0; i < nx; i++) p[i] = p[i] * dx + sum(this.absorbed, i * ny, (i + 1) * ny) * dA;
    return p;
  }
}

/** A scene from its start to its end, on a clock that runs from 0 to 1. */
export class Pass {
  t = 0;
  end = 1;
  constructor(scene) {
    this.scene = scene;
    this.ready = scene.ready;
    this.steps = Math.ceil(scene.tEnd / scene.dt);
    this.done = 0;
  }
  advance(by) {
    this.t = Math.min(this.t + by, this.end);
    const to = Math.floor(this.t * this.steps + 1e-6);
    if (to === this.done) return;
    this.scene.advance(to - this.done);
    this.done = to;
    return this.scene.fetch({ taken: true });
  }
  destroy() {
    this.scene.destroy();
  }
  frame() {
    const { grid: { x, y, nx, ny, dx, dy }, edges, expected } = this.scene;
    const data = this.scene.texture();
    return { grid: { x, y, nx, ny, dx, dy }, data, edges, expected, ...this.scene.report(), spare: [data] };
  }
}

/** ∫|φ(k)|² T(k²/2) dk: what a wall that is straight along y lets through of a packet with a spread of k_x. */
function averageT(packet, barrier) {
  const s = packet.sigmaK;
  const lo = Math.max(packet.k0 - 7 * s, 1e-3);
  const n = 1200;
  const dk = (packet.k0 + 7 * s - lo) / n;
  const at = (k) => {
    const { T, t } = barrier.solve(k ** 2 / 2);
    const phi = packet.phi(k);
    return { k, t, share: (phi.re ** 2 + phi.im ** 2) * T };
  };
  // Between two walls a resonance can be far narrower than dk. Its share would be missed, but not the half turn that t makes across it.
  const between = (a, b) => {
    const turn = Math.abs(Math.atan2(b.t.im * a.t.re - b.t.re * a.t.im, b.t.re * a.t.re + b.t.im * a.t.im));
    if (turn < TURN || b.k - a.k < 1e-13 * b.k) return ((a.share + b.share) / 2) * (b.k - a.k);
    const middle = at((a.k + b.k) / 2);
    return between(a, middle) + between(middle, b);
  };
  let total = 0;
  for (let i = 1, last = at(lo); i <= n; i++) {
    const next = at(lo + i * dk);
    total += between(last, next);
    last = next;
  }
  return total;
}
const TURN = 0.03; // how far t may turn between two wave numbers, in radians

// --- tunnelling ----------------------------------------------------------------------------------------------------------
// dt stays below 4π/k_max² (k_max = π/dx): above that, split-step couples the packet to grid waves with 2π/dt more energy,
// which show up as faint fast streaks.
export const TUNNEL = { length: [56, 40], n: [512, 128], start: -13, sigma: 2.2, gap: 1.5, edge: 5, dt: 0.014 };

export class Tunnelling extends Scene {
  constructor({ shape = "wall", energy = 4.5, height = 6, size = 0.5, angle = 0, sigma = TUNNEL.sigma, gap = TUNNEL.gap, edge = TUNNEL.edge, grid: made = "usual", steps = 1, gpu = null } = {}) {
    const { n, length, start } = TUNNEL;
    const fine = FINENESS[made];
    const dt = (TUNNEL.dt * steps) / fine ** 2;
    const grid = qm.Grid2D.periodic({ n: n.map((v) => v * fine), length });
    const k = Math.sqrt(2 * energy);
    const th = (angle * Math.PI) / 180;
    const px = qm.packets.freeGaussian({ sigma0: sigma, x0: start, k0: k * Math.cos(th) });
    const py = qm.packets.freeGaussian({ sigma0: sigma, x0: start * Math.tan(th), k0: k * Math.sin(th) });

    // The edges of the walls along x, or a round pillar with an edge softened over about one cell.
    const edges = shape === "double" ? [0, size, size + gap, 2 * size + gap] : [0, size];
    const level = shape === "well" ? -height : height;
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
        grid.gx.coverage(edges[e], edges[e + 1]).forEach((c, i) => (wall[i] += level * c));
      }
      V = grid.product(wall, new Float64Array(grid.ny).fill(1));
    }
    super({
      grid, V, dt, gpu,
      mask: edge ? inTime(qm.evolve2d.absorbingMask({ grid, width: edge }), dt / TUNNEL.dt) : null,
      psi: grid.normalize(grid.product(px.psi(grid.x), py.psi(grid.y))),
      tEnd: (3.2 * -start) / px.k0,
    });
    this.edges = shape === "pillar" ? [-size, size] : edges;
    this.expected = null;
    if (shape !== "pillar") {
      const levels = edges.map((_, i) => (i % 2 === 0 ? level : 0));
      this.expected = averageT(px, qm.scatter.piecewise({ edges, V: [0, ...levels] }));
    }
  }
  report() {
    return { shares: this.shares() };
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
  tube: { at: [-4.6, 0], radius: 0.5, shield: 1.1 }, // the solenoid of the Aharonov-Bohm demo, and the solid sleeve round it
};

export class DoubleSlit extends Scene {
  /**
   * `flux`, unless null, puts a long solenoid inside the wall between the slits, in a sleeve the electron cannot enter: a flux
   * in units of h/e, pointing up. `count` slits stand side by side when all are open, `separation` from each to the next. The charge is −e, so in the units of h/q that QMKit takes it counts negative.
   */
  constructor({ k = 5, separation = 6, width = 1.2, open = "both", count = 2, flux = null, beam = SLITS.sigma[1], grid: made = "usual", steps = 1, gpu = null } = {}) {
    const { n, length, center, start, sigma, wall, height, screen, edge, tube } = SLITS;
    const fine = FINENESS[made];
    const dt = (SLITS.dt * steps) / fine;
    const grid = qm.Grid2D.periodic({ n: n.map((v) => v * fine), length, center });
    const px = qm.packets.freeGaussian({ sigma0: sigma[0], x0: start, k0: k });
    const py = qm.packets.freeGaussian({ sigma0: beam });
    const slits = [];
    if (open === "both") for (let i = count - 1; i >= 0; i--) slits.push((i - (count - 1) / 2) * separation);
    else slits.push(open === "upper" ? separation / 2 : -separation / 2);
    slits.splice(0, slits.length, ...slits.map((y) => [y - width / 2, y + width / 2]));
    const solid = new Float64Array(grid.ny).fill(height);
    for (const [a, b] of slits) grid.gy.coverage(a, b).forEach((c, j) => (solid[j] -= height * c));
    // A thin absorbing edge on three sides; on the fourth, an absorbing layer that starts at the screen and is the detector.
    const right = center[0] + length[0] / 2;
    const thin = qm.evolve1d.absorbingMask({ grid: grid.gx, width: edge });
    const deep = qm.evolve1d.absorbingMask({ grid: grid.gx, width: right - screen });
    const mx = grid.x.map((x, i) => (x < center[0] ? thin[i] : deep[i]));
    const my = qm.evolve1d.absorbingMask({ grid: grid.gy, width: edge });
    const V = grid.product(grid.gx.coverage(...wall), solid);
    const psi = grid.normalize(grid.product(px.psi(grid.x), py.psi(grid.y)));
    let A = null;
    const core = [];
    if (flux !== null) {
      if (flux) A = qm.evolve2d.fluxTube({ grid, flux: -flux, radius: tube.radius, center: tube.at }); // without it a step takes half as long
      for (let i = 0, q = 0; i < grid.nx; i++) {
        for (let j = 0; j < grid.ny; j++, q++) {
          const [x, y] = [grid.x[i] - tube.at[0], grid.y[j] - tube.at[1]];
          const r = Math.hypot(x, y);
          V[q] = Math.max(V[q], height / (1 + Math.exp((r - tube.shield) / (0.4 * grid.dx))));
          if (r < tube.radius) core.push(q);
          // Off the tube A is a gradient, so the packet that starts there is the free one times e^{iθ·flux}.
          const turn = -flux * (((Math.atan2(y, x) + 2 * Math.PI) % (2 * Math.PI)) - Math.PI);
          const [c, s, re] = [Math.cos(turn), Math.sin(turn), psi.re[q]];
          psi.re[q] = re * c - psi.im[q] * s;
          psi.im[q] = re * s + psi.im[q] * c;
        }
      }
    }
    const first = grid.x.findIndex((x) => x > screen);
    super({ grid, dt, V, A, psi, mask: inTime(grid.product(mx, my), dt / SLITS.dt), tEnd: (screen - start + 12) / k, gpu, watch: { first, spot: core } });
    this.core = core;
    this.first = first;
    this.rows = null; // the clicks, if the card counts them
    this.inTube = 0; // the largest probability of finding the electron where the field is, at any moment so far
    if (flux) this.reference = noFlux({ k, separation, width, open, beam, grid: made, steps }, gpu);
    this.slits = slits;
    this.fringe = (((2 * Math.PI) / k) * (screen - wall[1])) / separation; // λD/d
  }
  rewind() {
    super.rewind();
    this.rows = this.card && new Float64Array(this.grid.ny);
  }
  destroy() {
    super.destroy();
    const { reference } = this;
    this.reference = null;
    if (!reference) return;
    reference.users--;
    free(reference);
  }
  advance(steps) {
    super.advance(steps);
    if (this.core.length && !this.card) {
      const { re, im } = this.psi;
      this.inTube = Math.max(this.inTube, this.core.reduce((sum, q) => sum + re[q] ** 2 + im[q] ** 2, 0) * this.grid.dA);
    }
    // The same setting with no flux, run once alongside and then remembered. On a card, arrive() sees to it.
    const { reference: r, card } = this;
    if (r && !card && r.t < r.tEnd) r.advance(steps);
  }
  /** Goes on `count` times by `steps`. Gives the clicks so far after each, or a promise of them if the wave is on the card. */
  arrive(count, steps) {
    if (!this.card) {
      return Array.from({ length: count }, () => {
        this.advance(steps);
        return this.clicks();
      });
    }
    const { reference: r } = this;
    // Another picture may have taken the reference part of the way already, so it goes no further than its own end.
    if (r && r.t < r.tEnd) r.landing = r.arrive(Math.min(count, Math.ceil((r.tEnd - r.t) / (steps * this.dt) - 1e-6)), steps);
    const beside = r?.landing;
    this.t += count * steps * this.dt;
    return Promise.all([this.card.watch(count, steps), beside]).then(([{ rows, most }]) => {
      this.inTube = Math.max(this.inTube, most);
      this.rows = rows.at(-1);
      return rows;
    });
  }
  report() {
    const { reference: r } = this;
    return { clicks: this.clicks(), inTube: this.inTube, without: r && r.t >= r.tEnd ? r.clicks() : null };
  }
  /** Probability absorbed behind the screen so far, in each row of cells along y. */
  clicks() {
    if (this.rows) return this.rows;
    const { nx, ny, dA } = this.grid;
    const p = new Float64Array(ny);
    for (let i = this.first; i < nx; i++) for (let j = 0; j < ny; j++) p[j] += this.absorbed[i * ny + j] * dA;
    return p;
  }
}

const plainRuns = new Map();
function noFlux(params, gpu) {
  const key = JSON.stringify(params);
  const by = qm.evolve2d;
  const known = plainRuns.get(key);
  if (!known || known.gpu !== gpu || known.by !== by) { // another device or library cannot take it over
    const old = [...plainRuns.values()];
    plainRuns.clear();
    old.forEach(free);
    plainRuns.set(key, Object.assign(new DoubleSlit({ ...params, flux: 0, gpu }), { gpu, by, users: 0 }));
  }
  const run = plainRuns.get(key);
  run.users++;
  return run;
}
/** Gives back what one of them holds on a graphics card, once nobody goes by it and it is not the one that is remembered. */
function free(run) {
  if (run.users === 0 && ![...plainRuns.values()].includes(run)) run.destroy();
}

/** How far the fringes of `curve` have moved against those of `reference`, as a phase in degrees from 0 to 360. */
export function fringePhase(curve, reference, y, spacing) {
  const q = (2 * Math.PI) / spacing;
  const at = (p) => p.reduce(([re, im], v, j) => [re + v * Math.cos(q * y[j]), im + v * Math.sin(q * y[j])], [0, 0]);
  const [a, b] = [at(curve), at(reference)];
  return (((Math.atan2(a[1], a[0]) - Math.atan2(b[1], b[0])) * 180) / Math.PI + 720) % 360;
}

/** Draws one row from non-negative weights, then a point inside its cell, uniformly. `total` is the sum of the weights. */
export function sampleRow(weights, total, y, dy, random = Math.random) {
  let u = random() * total;
  let j = 0;
  while (j < weights.length - 1 && (u -= weights[j]) >= 0) j++;
  return y[j] + (random() - 0.5) * dy;
}

/** The detector screen: half its width, the height of the picture of it, bars along it, and dots kept one by one. */
export const SCREEN = { reach: 24, tall: 9, bins: 72, room: 60000 };
const PAUSE = 0.0974; // between two passes, as a share of one

/**
 * Particles fired at a double slit in passes, `rate` of them in each, and the dots they leave. The clock counts passes. The wave does
 * the same in every pass, so from the second one on the dots need no more of it than what was noted down in the first.
 */
export class SlitRun {
  end = Infinity;
  constructor(params, { rate = 1000, random = Math.random } = {}) {
    Object.assign(this, { rate, random });
    this.scene = new DoubleSlit(params);
    this.ready = this.scene.ready;
    // A card takes the short steps of a fine grid several at a time, about as long together as one of the usual grid.
    this.stride = this.scene.card ? Math.max(1, Math.round(SLITS.dt / this.scene.dt)) : 1;
    this.beat = this.scene.dt * this.stride;
    this.beats = Math.ceil(this.scene.tEnd / this.beat);
    this.period = Math.round(this.beats * (1 + PAUSE));
    this.sofar = []; // what the rows of the screen have had after each beat of a pass
    this.waved = 0; // beats the wave itself has made in the pass it is in
    this.clear();
  }
  /** All that a pass brings to the screen, once one has been through. */
  get whole() {
    return this.sofar.length === this.beats ? this.sofar.at(-1) : null;
  }
  /** Wipes the screen and starts a new pass. */
  clear() {
    this.t = 0;
    this.done = 0;
    this.hits = 0;
    this.fired = 0;
    this.dots = new Float32Array(3 * SCREEN.room);
    this.bins = new Float64Array(SCREEN.bins);
    this.#begin();
    this.#wave(0);
  }
  #begin() {
    // Each particle fired gets a number, and leaves its dot when the total chance of arrival passes it.
    this.left = Array.from({ length: Math.round(this.rate) }, () => this.random()).sort((p, q) => q - p);
    this.fired += this.left.length;
    this.sum = 0;
    this.landed = false;
    this.arrived = this.nothing ??= new Float64Array(this.scene.grid.ny);
  }
  /** Brings the wave to this beat of a pass. */
  #wave(beat) {
    if (beat < this.waved) {
      this.scene.rewind();
      this.waved = 0;
    }
    if (beat > this.waved) this.scene.advance((beat - this.waved) * this.stride);
    this.waved = beat;
  }
  advance(passes) {
    this.t += passes;
    const to = Math.floor(this.t * this.period + 1e-6);
    const fresh = Math.min(to, this.beats) - this.sofar.length;
    let rows = [];
    if (fresh > 0) {
      this.#wave(this.sofar.length);
      rows = this.scene.arrive(fresh, this.stride);
      this.waved += fresh;
    }
    return after(rows, (rows) => {
      this.sofar.push(...rows);
      for (; this.done < to; this.done++) {
        const beat = this.done % this.period;
        if (beat === 0 && this.done > 0) this.#begin();
        if (beat >= this.beats) continue;
        const before = this.arrived;
        this.arrived = this.sofar[beat];
        this.#land(this.arrived.map((v, j) => Math.max(v - before[j], 0)));
      }
      this.#wave(Math.min(this.done % this.period, this.beats));
      return this.scene.fetch();
    });
  }
  destroy() {
    this.scene.destroy();
  }
  #land(fresh) {
    const { reach, tall, bins, room } = SCREEN;
    const { y, dy } = this.scene.grid;
    const total = sum(fresh, 0, fresh.length);
    this.sum += total;
    while (this.left.length && this.left[this.left.length - 1] < this.sum) {
      this.left.pop();
      this.landed = true;
      const at = sampleRow(fresh, total, y, dy, this.random);
      const up = 0.35 + (tall - 0.7) * this.random(); // means nothing, and only keeps dots apart
      if (Math.abs(at) > reach) continue; // beyond the ends of the screen: a miss
      if (this.hits < room) this.dots.set([SLITS.screen, at, up], 3 * this.hits);
      this.bins[Math.min(bins - 1, Math.floor(((at + reach) / (2 * reach)) * bins))]++;
      this.hits++;
    }
  }
  frame() {
    const { scene, whole, hits, fired } = this;
    const { grid: { x, y, nx, ny, dx, dy }, slits, fringe } = scene;
    const { inTube, without } = scene.report();
    const data = scene.texture();
    const dots = this.dots.slice(0, 3 * Math.min(hits, SCREEN.room));
    return {
      grid: { x, y, nx, ny, dx, dy }, data, slits, fringe, hits, fired, dots, bins: this.bins.slice(), inTube, without,
      flying: !this.landed && this.done % this.period < this.beats, // fired, and none of this pass has arrived yet
      curve: whole ?? this.arrived, finished: whole !== null, // the chance of a dot in each row, complete after one pass
      shift: whole && without ? fringePhase(whole, without, y, fringe) : null,
      spare: [data, dots],
    };
  }
}

// --- quantum carpet -----------------------------------------------------------------------------------------------------------
/**
 * A packet in a box of width 1, as a sum of its energy eigenstates. `period` is the full revival time 2πħ/E₁. With `bend` the energies
 * go as n²(1 − bend·n²) and no longer as n²: the kinetic energy of a fast particle grows less than p², as in a crystal's band.
 */
export function carpetState({ start = "packet", x0 = 0.3, sigma = 0.05, momentum = 0, count = 100, bend = 0 } = {}) {
  const box = qm.wells.infinite({ L: 1 });
  const well = bend ? { hbar: box.hbar, nMin: 1, psi: (n, x) => box.psi(n, x), energy: (n) => box.energy(n) * (1 - bend * n * n) } : box;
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
  return { state, period: (2 * Math.PI) / box.energy(1), kept: kept / all };
}

/** A carpet as something to look at: the clock counts revival periods, up to the `window` that shows. */
export const CARPET = { columns: 256, rows: 1400, now: 240 };
export class CarpetRun {
  t = 0;
  constructor(params) {
    this.set(params, ["start"]);
  }
  set({ start, place, width, push, window, terms, bend = 0 }, changed) {
    if (window !== this.end) {
      this.t *= window / (this.end ?? window); // the same place on the picture
      this.end = window;
    }
    if (!this.made || changed.some((k) => k !== "window")) this.made = carpetState({ start, x0: place, sigma: width, momentum: push, count: terms, bend: 1e-6 * bend });
    const { state, period } = this.made;
    this.map = carpetTexture(state, 0, window * period, CARPET.rows, CARPET.columns);
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  frame() {
    const { map, end: window, made: { state, period } } = this;
    const t = this.t * period;
    return { map, window, now: carpetTexture(state, t, t, 1, CARPET.now), back: returned(state, t), levels: state.coeffs.length };
  }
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

// --- a cat state in phase space ----------------------------------------------------------------------------------------------
/** An oscillator in two places at once, losing energy: lengths in x₀ = √(ħ/mω), momenta in ħ/x₀, time in turns of 2π/ω. */
export const CAT = { reach: 7.2, n: 160, turns: 8 };

export class CatState {
  /** `loss` is the share of its energy above the ground state that the oscillator loses in each turn. */
  constructor({ alpha = 2.5, phase = 0, loss = 0.05, points: n = CAT.n } = {}) {
    Object.assign(this, { alpha, phase, kappa: -Math.log(1 - loss) / (2 * Math.PI) });
    const { reach } = CAT;
    const step = (2 * reach) / (n - 1);
    this.x = Float64Array.from({ length: n }, (_, i) => i * step - reach);
    this.grid = { x: this.x, y: this.x, dx: step, dy: step, nx: n, ny: n };
  }
  /** `riding` turns with the oscillator, so that what is left to see is the loss alone. */
  at(turns, riding = false) {
    const t = 2 * Math.PI * turns;
    const alpha = riding ? { re: this.alpha * Math.cos(t), im: this.alpha * Math.sin(t) } : this.alpha;
    const cat = qm.phaseSpace.cat({ alpha, phase: this.phase, kappa: this.kappa });
    const W = cat.wigner(this.x, this.x, t);
    const data = new Float32Array(2 * W.length); // πħW, which runs from −1 to 1; it is real, so its phase is 0 or π
    let lowest = 0;
    W.forEach((w, q) => {
      data[2 * q] = Math.PI * w;
      lowest = Math.min(lowest, Math.PI * w);
    });
    return { data, lowest, density: cat.density(this.x, t), coherence: cat.coherence(t), energy: Math.exp(-this.kappa * t), purity: cat.purity(t) };
  }
  /** Turns until half the interference is gone, and until half the energy is. */
  halves() {
    if (this.kappa === 0) return null;
    const left = 1 - Math.LN2 / (2 * this.alpha ** 2);
    return { interference: left > 0 ? -Math.log(left) / this.kappa / (2 * Math.PI) : Infinity, energy: Math.LN2 / this.kappa / (2 * Math.PI) };
  }
}

// --- hydrogen -----------------------------------------------------------------------------------------------------------------
/** Atomic units in the everyday ones: a₀ in nm, a hartree in eV, and ħ over a hartree in fs. */
export function atomicUnits() {
  const u = qm.units.EV_NM_FS;
  const fineStructure = 7.2973525643e-3; // CODATA 2022
  const { a } = qm.hydrogen({ m: u.mE, hbar: u.hbar, k: fineStructure * u.hbar * u.c });
  const energy = (u.hbar * u.hbar) / (u.mE * a * a);
  return { length: a, energy, time: u.hbar / energy, hc: u.h * u.c };
}

/** One state of hydrogen, or two of them superposed, as the tables a picture is made from. States are [n, l, m]. */
export class Atom {
  constructor({ first = [2, 1, 0], second = null, share = 0.5, larmor = 0 } = {}) {
    const h = qm.hydrogen();
    const states = second ? [first, second] : [first];
    const size = second ? [Math.sqrt(1 - share), Math.sqrt(share)] : [1];
    // The sphere that holds all but one part in 300 of every state in use.
    const reach = (n, l) => {
      const dr = 0.05 * n;
      let sum = 0;
      let r = dr / 2;
      while (sum < 1 - 1 / 300) {
        sum += (h.radial(n, l, r) * r) ** 2 * dr;
        r += dr;
      }
      return r;
    };
    this.states = states;
    this.size = size;
    this.radius = Math.max(...states.map(([n, l]) => reach(n, l)));
    this.energies = states.map(([n, , m]) => h.energy(n) + m * larmor); // in a magnetic field along z, which turns everything about z
    const gap = second ? Math.abs(this.energies[1] - this.energies[0]) : 0;
    this.period = gap ? (2 * Math.PI) / gap : null;
    this.turn = second ? this.energies[1] - this.energies[0] : 0;
    // ⟨r⟩(t) = 2 Re(c₁c₂⟨1|r|2⟩ e^{−i(E₂−E₁)t}): no state of definite l has a mean position of its own.
    this.swing = second ? h.positionMatrix(first, second).map((v) => ({ re: 2 * size[0] * size[1] * v.re, im: 2 * size[0] * size[1] * v.im })) : null;

    // ψ_i = radial[i](r) · polar[i](cos θ) · e^{imφ}, tabulated for r from 0 to `radius` and cos θ from −1 to 1.
    const pairs = (n, f) => {
      const out = new Float32Array(2 * n);
      states.forEach((s, i) => f(s).forEach((v, j) => (out[2 * j + i] = v * size[i])));
      return out;
    };
    const r = Float64Array.from({ length: 1024 }, (_, j) => (this.radius * j) / 1023);
    const u = Float64Array.from({ length: 512 }, (_, j) => (2 * j) / 511 - 1);
    this.radial = pairs(r.length, ([n, l]) => h.radial(n, l, r));
    this.polar = new Float32Array(2 * u.length);
    states.forEach(([, l, m], i) => h.polar(l, m, u).forEach((v, j) => (this.polar[2 * j + i] = v)));
    // Brightness is counted from the density where the electron is likeliest to be, not at the nucleus, where it is highest.
    let best = 0;
    r.forEach((v, j) => (best = Math.max(best, Math.hypot(this.radial[2 * j], this.radial[2 * j + 1]) * v)));
    this.scale = best / (0.42 * this.radius);
  }
  mean(t) {
    if (!this.swing) return [0, 0, 0];
    const [c, s] = [Math.cos(this.turn * t), Math.sin(this.turn * t)];
    return this.swing.map((v) => v.re * c + v.im * s);
  }
  /** ψ on the plane through the nucleus that holds the x and z axes, over the first state's own phase, in units of `scale`. */
  slice(t, n = 180) {
    const [c, s] = [Math.cos(this.turn * t), -Math.sin(this.turn * t)];
    const out = new Float32Array(2 * n * n);
    this.plane ??= this.#plane(n);
    for (let q = 0; q < n * n; q++) {
      const [a, b] = [this.plane[2 * q], this.plane[2 * q + 1]];
      out[2 * q] = a + b * c;
      out[2 * q + 1] = b * s;
    }
    return out;
  }
  /** Row by row from the bottom: z is the first axis and x the second. */
  #plane(n) {
    const h = qm.hydrogen();
    const at = Float64Array.from({ length: n }, (_, i) => this.radius * ((2 * i + 1) / n - 1));
    const x = Float64Array.from({ length: n * n }, (_, q) => at[q % n]);
    const z = Float64Array.from({ length: n * n }, (_, q) => at[Math.floor(q / n)]);
    const out = new Float32Array(2 * n * n);
    this.states.forEach((s, i) => h.psi(s, x, new Float64Array(n * n), z).re.forEach((v, q) => (out[2 * q + i] = (v * this.size[i]) / this.scale)));
    return out;
  }
}

/** The energy that a magnetic field of 1 T gives the electron's orbit for each unit of m, μ_B × 1 T, in units of the atom. */
export const TESLA = 5.7883818060e-5 / 27.211386245988;
/** The states a picture can be asked for, as [n, l, m]. */
export const STATES = {
  "1s": [1, 0, 0], "2s": [2, 0, 0], "2p0": [2, 1, 0], "2p1": [2, 1, 1], "3p0": [3, 1, 0], "3d0": [3, 2, 0], "3d1": [3, 2, 1], "3d2": [3, 2, 2],
  "4f0": [4, 3, 0], "4f2": [4, 3, 2],
};
/** One or two states of hydrogen, with a clock that counts beats between them. */
export class AtomRun {
  t = 0;
  constructor(params) {
    this.set(params);
  }
  set({ first, second, share, field = 0 }) {
    this.alone = second === "none" || second === first;
    this.atom = new Atom({ first: STATES[first], second: this.alone ? null : STATES[second], share: share / 100, larmor: field * TESLA });
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  frame() {
    const { atom, alone, t } = this;
    const at = t * (atom.period ?? 0);
    return { atom, alone, at, beat: -atom.turn * at, mean: atom.mean(at) };
  }
}

// --- a driven qubit ------------------------------------------------------------------------------------------------------------
/** Frequencies in MHz, not angular, and times in µs. The drive's axis lies in the equator, at `phase` from x. */
export class Qubit {
  constructor() {
    this.reset();
  }
  reset() {
    this.v = [0, 0, 1];
    this.t = 0;
  }
  advance(dt, { rabi = 0, detuning = 0, phase = 0 }) {
    this.v = qm.qubit.rotate(this.v, { omega: 2 * Math.PI * rabi, delta: 2 * Math.PI * detuning, phase, t: dt });
    this.t += dt;
  }
  /** What it loses in a time dt to a bath that takes it to state 0 in about t1 and to random kicks that blur its phase in about tphi. */
  fade(dt, { t1 = Infinity, tphi = Infinity }) {
    const [down, blur] = [Math.exp(-dt / t1), Math.exp(-dt / (2 * t1) - dt / tphi)];
    this.v = [this.v[0] * blur, this.v[1] * blur, 1 - (1 - this.v[2]) * down];
  }
  get p1() {
    return qm.qubit.p1(this.v);
  }
}
/** The longest lifetimes that can be set, in µs, stand for a qubit that never fades. */
export const LASTS = 100;
const lives = ({ t1 = LASTS, tphi = LASTS }) => ({ t1: t1 < LASTS ? t1 : Infinity, tphi: tphi < LASTS ? tphi : Infinity });
export const fades = (p) => Object.values(lives(p)).some(Number.isFinite);
/** The drive through a sequence: `[length, on]` pieces. `along(t)` is the piece running at t and what is left of it. */
export function sequence(mode, { rabi, wait, window }) {
  const quarter = 1 / (4 * rabi);
  const pieces = mode === "ramsey" ? [[quarter, true], [wait, false], [quarter, true]] : [[window, true]];
  const total = pieces.reduce((s, [length]) => s + length, 0);
  return {
    pieces, total,
    along(t) {
      let from = 0;
      for (const [length, on] of pieces) {
        if (t < from + length - 1e-12) return { on, left: from + length - t };
        from += length;
      }
      return null;
    },
  };
}
export const rabiCurve = ({ rabi, detuning }, t) => qm.qubit.rabi({ omega: 2 * Math.PI * rabi, delta: 2 * Math.PI * detuning, t });
export const ramseyCurve = ({ rabi, wait }, detuning) => qm.qubit.ramsey({ omega: 2 * Math.PI * rabi, delta: 2 * Math.PI * detuning, wait });
/**
 * The same two for a qubit that fades, which have no short formula: turned and faded in turns, half a fade before and after, in steps so
 * short that what is left out is below a thousandth. `rabiFading` gives [t, P₁] over the window, `ramseyFading` P₁ at the end of a run.
 */
function along(p, pieces, note = () => {}) {
  const life = lives(p);
  const qubit = new Qubit();
  for (const [length, on] of pieces) {
    const steps = Math.ceil(length / 0.02);
    const dt = length / steps;
    for (let i = 0; i < steps; i++) {
      qubit.fade(dt / 2, life);
      qubit.advance(dt, { rabi: on ? p.rabi : 0, detuning: p.detuning });
      qubit.fade(dt / 2, life);
      note(qubit);
    }
  }
  return qubit.p1;
}
export function rabiFading(p) {
  const out = [[0, 0]];
  along(p, sequence("rabi", p).pieces, ({ t, p1 }) => out.push([t, p1]));
  return out;
}
export const ramseyFading = (p, detuning) => along({ ...p, detuning }, sequence("ramsey", p).pieces);
/** The share of `shots` measurements that find state 1. */
export function measure(p, shots, random = Math.random) {
  let ones = 0;
  for (let i = 0; i < shots; i++) if (random() < p) ones++;
  return ones / shots;
}

/** `shots` measurements to a dot, `window` µs of Rabi drive before it starts again, and the pause before that. */
export const BLOCH = { shots: 100, window: 4, pause: 0.63, tick: 0.008, trail: 900, history: 1400 };
/**
 * A qubit in one of three modes: "rabi" and "ramsey" run their sequence over and over, and in "hand" it is driven while `drive` says so.
 * The clock counts µs, and starts again when a setting does.
 */
export class BlochRun {
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.qubit = new Qubit();
    this.dots = []; // Ramsey runs measured: [detuning, share found in 1]
    this.held = null; // the phase of the drive a hand is on
    this.set(params, ["mode"]);
  }
  set({ mode, rabi, detuning, wait, shots = BLOCH.shots, window = BLOCH.window, t1, tphi }, changed) {
    const fresh = changed.includes("mode");
    Object.assign(this, { mode, rabi, detuning, shots, window, life: fades({ t1, tphi }) ? lives({ t1, tphi }) : null });
    this.plan = mode === "hand" ? null : sequence(mode, { rabi, wait, window });
    if (mode === "ramsey") {
      if (fresh || changed.some((k) => k !== "detuning")) this.dots = [];
      else this.#take(this.life ? ramseyFading({ rabi, wait, t1, tphi }, detuning) : ramseyCurve({ rabi, wait }, detuning));
    }
    if (mode !== "hand" || fresh) this.#restart();
    return true;
  }
  #restart() {
    this.t = 0;
    this.ticks = 0;
    this.#again();
  }
  #again() {
    this.qubit.reset();
    this.trail = [[...this.qubit.v, false]];
    this.history = [[0, 0]]; // [t, P₁]
  }
  #take(p) {
    this.dots = [...this.dots.slice(-399), [this.detuning, measure(p, this.shots, this.random)]];
  }
  /** Starts the runs and the dots over. */
  again() {
    this.dots = [];
    this.#restart();
  }
  drive(phase) {
    this.held = phase;
  }
  #turn(time, on, phase = 0) {
    if (this.life) this.qubit.fade(time / 2, this.life);
    this.qubit.advance(time, { rabi: on ? this.rabi : 0, detuning: this.detuning, phase });
    if (this.life) this.qubit.fade(time / 2, this.life);
    this.trail.push([...this.qubit.v, on]);
    this.history.push([this.qubit.t, this.qubit.p1]);
  }
  advance(by) {
    this.t += by;
    const { tick, pause } = BLOCH;
    const { plan, qubit } = this;
    const last = Math.floor(this.t / tick + 1e-6);
    const round = plan && Math.ceil((plan.total + pause) / tick);
    for (; this.ticks < last; this.ticks++) {
      if (!plan) {
        this.#turn(tick, this.held !== null, this.held ?? 0);
        continue;
      }
      if (this.ticks && this.ticks % round === 0) this.#again();
      let left = tick;
      for (let piece = plan.along(qubit.t); piece && left > 1e-12; piece = plan.along(qubit.t)) {
        const step = Math.min(left, piece.left);
        this.#turn(step, piece.on);
        left -= step;
        if (this.mode === "ramsey" && !plan.along(qubit.t)) this.#take(qubit.p1);
      }
    }
    this.trail = this.trail.slice(-BLOCH.trail);
    this.history = this.history.slice(-Math.max(BLOCH.history, this.window / tick + 10));
  }
  frame() {
    const { qubit, trail, history, dots, mode, plan, held } = this;
    const on = mode === "hand" ? held !== null : Boolean(plan.along(qubit.t)?.on);
    return { v: qubit.v, p1: qubit.p1, time: qubit.t, trail, history, dots, on, held };
  }
}

// --- a Bell test ---------------------------------------------------------------------------------------------------------------
export const BELL = { local: 2, quantum: 2 * Math.SQRT2, best: [0, 90, 45, 135] };

/**
 * Spin pairs measured one at a time, each side choosing one of its two settings at random. Angles are a, a′, b, b′ in degrees. `wrong` is
 * the chance that a detector gives the other answer than it found, and `missed` the one that it sees nothing, each by itself. What the
 * left one misses goes down as + and what the right one does as −, so that every pair counts, and none of it takes S down that need not.
 */
export class BellRun {
  constructor({ angles = BELL.best, visibility = 1, source = "quantum", wrong = 0, missed = 0 } = {}, { random = Math.random } = {}) {
    this.random = random;
    this.wrong = wrong;
    this.missed = missed;
    this.due = 0;
    this.every = 1; // each pair whose number this divides is remembered in `latest`, for a picture to show it one by one
    this.latest = []; // { n, setting, outcome }, oldest first
    const [a, a2, b, b2] = angles.map((d) => (d * Math.PI) / 180);
    this.source = source;
    this.pairs = [[a, b], [a, b2], [a2, b], [a2, b2]];
    // Two wrong answers make a right agreement again, so of each agreement (1 − 2·wrong)² is left, just as if the pairs were that much worse.
    const kept = (1 - 2 * wrong) ** 2;
    this.expected = this.pairs.map(([p, q]) => (source === "quantum" ? qm.bell.correlation(p, q, visibility * kept) : kept * qm.bell.localCorrelation(p, q)));
    // Each side alone is + half of the time, so a pair of which one half is missed agrees on average not at all, and one missed on both sides is always opposite.
    this.expected = this.expected.map((E) => (1 - missed) ** 2 * E - missed ** 2);
    this.limit = qm.bell.chsh(this.expected);
    this.chances = this.pairs.map(([p, q]) => {
      const [pp, pm, mp, mm] = Object.values(qm.bell.probabilities(p, q, visibility * kept));
      const seen = 1 - missed;
      return [seen * (pp + missed * mp), pm + missed * (pp + mm) + missed ** 2 * mp, seen ** 2 * mp, seen * (mm + missed * mp)];
    });
    this.counts = this.pairs.map(() => [0, 0, 0, 0]); // ++, +−, −+, −−
    this.n = 0;
    this.history = [];
    this.mark = 10;
  }
  /** Its clock counts pairs. */
  get t() {
    return this.due;
  }
  advance(pairs) {
    this.due += pairs;
    this.fire(Math.floor(this.due + 1e-6) - this.n);
  }
  frame() {
    return {
      n: this.n, counts: this.counts, expected: this.expected, limit: this.limit, history: this.history, ...this.estimate(),
      latest: this.latest,
    };
  }
  /** One pair: which settings were chosen, and what each side found. `hidden` is the direction that it carries, if its source gives it one. */
  pair(random = this.random, hidden = null) {
    const setting = Math.floor(4 * random());
    let outcome = 0;
    if (this.source === "quantum") {
      let u = random();
      while (outcome < 3 && (u -= this.chances[setting][outcome]) >= 0) outcome++;
    } else {
      // Both carry one hidden direction, drawn at the source, and each side answers from it and its own setting alone.
      const way = hidden ?? 2 * Math.PI * random();
      const [a, b] = this.pairs[setting].map((angle) => (Math.cos(angle - way) > 0 !== (this.wrong > 0 && random() < this.wrong)) || (this.missed > 0 && random() < this.missed));
      outcome = (a ? 0 : 2) + (b ? 1 : 0);
    }
    return { setting, outcome };
  }
  count(last) {
    this.counts[last.setting][last.outcome]++;
    this.n++;
    if (this.n % this.every === 0) this.latest = [...this.latest.slice(-7), { n: this.n, ...last }];
    if (this.n >= this.mark) {
      const { S, sigmaS } = this.estimate();
      this.history.push([this.n, S, sigmaS]);
      this.mark = Math.max(this.n + 1, Math.ceil(this.n * 1.02));
    }
    return last;
  }
  fire(count, random = this.random) {
    let last = null;
    for (let i = 0; i < count; i++) last = this.count(this.pair(random));
    return last;
  }
  estimate() {
    return qm.bell.estimate(this.counts);
  }
}

// --- a quantum eraser ----------------------------------------------------------------------------------------------------------
/** Millimetres: light of 810 nm, slits 0.1 mm wide, and a screen 1 m away that is 16 mm across. `room` pairs are kept one by one. */
export const ERASER = { reach: 8, width: 0.1, wavelength: 8.1e-4, distance: 1000, bins: 96, room: 60000 };
export const WAITING = 2;

/**
 * Pairs of photons, one at a time. Each signal's place is drawn first, from the pattern that holds whatever its partner is asked, so
 * nothing about the question can reach it. The partner's answer, 0 for + or 1 for −, is drawn afterwards, given that place.
 */
export class EraserRun {
  /** `turn` is the angle of the partner's polariser in degrees: 0 or 90 reads the path, 45 erases it. `phase` is in degrees. */
  constructor({ separation = 0.4, coherence = 1, turn = 45, phase = 0, later = false, slit: width = ERASER.width, light = 1e6 * ERASER.wavelength, distance = ERASER.distance } = {}, { random = Math.random } = {}) {
    const { room, reach } = ERASER;
    const wavelength = 1e-6 * light;
    Object.assign(this, { later, random });
    this.asked = 0; // how often dots already there have been sorted anew
    this.every = 1; // each pair whose number this divides is remembered in `latest`, for a picture to show it one by one
    this.points = Float64Array.from({ length: 401 }, (_, i) => (i / 200 - 1) * reach); // where the curves are worked out
    this.slits = qm.eraser.slits({ separation, width, wavelength, distance });
    this.coherence = coherence;
    this.x = new Float32Array(room);
    this.answer = new Uint8Array(room);
    this.kept = 0; // pairs held one by one; the counts below go on past `room`
    this.peak = this.slits.total(0);
    // The shape of light on this screen, for the estimates: a midpoint rule fine enough for the narrowest fringes.
    const n = 4000;
    this.at = Float64Array.from({ length: n }, (_, i) => reach * ((2 * i + 1) / n - 1));
    this.light = this.slits.total(this.at);
    this.#ask(turn, phase);
    this.#clear();
  }
  #ask(turn, phase) {
    this.theta = (turn * Math.PI) / 90; // half as far round for a polariser as for the state it picks out
    this.phase = (phase * Math.PI) / 180;
    this.visibility = qm.eraser.visibility(this.theta, this.coherence);
    this.distinguishability = qm.eraser.distinguishability(this.theta);
    const wave = (x) => Math.cos((2 * Math.PI * x) / this.slits.fringe - this.phase);
    const mean = (f) => this.light.reduce((s, w, i) => s + w * f(this.at[i]), 0) / this.light.reduce((s, w) => s + w, 0);
    this.wave = wave;
    this.moments = [mean(wave), mean((x) => wave(x) ** 2)];
  }
  #clear() {
    this.all = new Float64Array(ERASER.bins);
    this.sorted = [new Float64Array(ERASER.bins), new Float64Array(ERASER.bins)];
    this.n = 0;
    this.t = 0;
    this.latest = []; // { n, x, answer }, oldest first
    this.answered = [0, 0];
    this.sums = { all: 0, sorted: 0 }; // of cos(2πx/Λ − φ), and of the same times ±1 for the answer
  }
  get waiting() {
    return this.n - this.answered[0] - this.answered[1];
  }
  #bin(x) {
    return Math.min(ERASER.bins - 1, Math.floor(((x + ERASER.reach) / (2 * ERASER.reach)) * ERASER.bins));
  }
  #land(x) {
    this.all[this.#bin(x)]++;
    this.sums.all += this.wave(x);
    this.n++;
  }
  /** The partner of a signal that landed at `x` is measured. */
  #answer(x, random) {
    const { plus, minus } = this.slits.joint(x, { theta: this.theta, phase: this.phase, coherence: this.coherence });
    const answer = random() * (plus + minus) < plus ? 0 : 1;
    this.sorted[answer][this.#bin(x)]++;
    this.answered[answer]++;
    this.sums.sorted += answer ? -this.wave(x) : this.wave(x);
    return answer;
  }
  /** Fires pairs. With `later`, their partners are kept waiting, and no more fit once `room` of them are. */
  fire(count, { later = this.later, random = this.random } = {}) {
    for (let i = 0; i < count && !(later && this.kept === ERASER.room); i++) {
      let x;
      do x = ERASER.reach * (2 * random() - 1); while (random() * this.peak > this.slits.total(x));
      this.#land(x);
      const answer = later ? WAITING : this.#answer(x, random);
      if (this.n % this.every === 0) this.latest = [...this.latest.slice(-1), { n: this.n, x, answer }];
      if (this.kept === ERASER.room) continue;
      this.x[this.kept] = x;
      this.answer[this.kept++] = answer;
    }
  }
  /** Measures every partner still waiting. */
  measure(random = this.random) {
    this.asked++;
    this.latest = [];
    for (let i = 0; i < this.kept; i++) if (this.answer[i] === WAITING) this.answer[i] = this.#answer(this.x[i], random);
  }
  /** Asks something else from now on. Pairs already answered are spent, so they go; those still waiting stay where they landed. */
  ask(turn, phase) {
    this.#ask(turn, phase);
    this.#clear();
    let kept = 0;
    for (let i = 0; i < this.kept; i++) {
      if (this.answer[i] !== WAITING) continue;
      this.x[kept] = this.x[i];
      this.answer[kept++] = WAITING;
      this.#land(this.x[i]);
    }
    this.kept = kept;
    this.asked++;
    this.t = this.n;
  }
  /** Its clock counts pairs. */
  advance(pairs) {
    const from = Math.floor(this.t + 1e-6);
    this.t += pairs;
    this.fire(Math.floor(this.t + 1e-6) - from);
  }
  frame() {
    const { x, answer, kept, asked, n, waiting, answered, all, sorted, latest, visibility, distinguishability, phase } = this;
    const curves = this.curves(this.points, n - waiting);
    return {
      x, answer, kept, asked, n, waiting, answered, counts: [all, ...sorted], latest, visibility, distinguishability, phase,
      full: waiting === ERASER.room, points: this.points, curves: [this.curves(this.points, n).all, curves.plus, curves.minus], contrast: this.contrast(),
    };
  }
  /** The contrast of the fringes, measured from the dots: among the sorted ones, and in all of them together. Each with its error. */
  contrast() {
    const [mean, square] = this.moments;
    const estimate = (sum, n, offset) => {
      if (n < 2) return { value: 0, error: Infinity };
      return { value: (sum / n - offset) / square, error: Math.sqrt(Math.max(square - (sum / n) ** 2, 0) / n) / square };
    };
    return { sorted: estimate(this.sums.sorted, this.n - this.waiting, 0), all: estimate(this.sums.all, this.n, mean) };
  }
  /** What the bars tend to for `n` pairs in all: the curves for all, + and −, at each of `at`. */
  curves(at, n) {
    const scale = (n * this.light.length) / ERASER.bins / this.light.reduce((s, w) => s + w, 0);
    const { plus, minus } = this.slits.joint(at, { theta: this.theta, phase: this.phase, coherence: this.coherence });
    return { all: this.slits.total(at).map((v) => v * scale), plus: plus.map((v) => v * scale), minus: minus.map((v) => v * scale) };
  }
}

// --- ghost imaging ---------------------------------------------------------------------------------------------------------------
/** Millimetres. `spread` is that of a pair's middle; the camera is square, `reach` from its centre to each edge, `pixels` a side. */
export const GHOST = { spread: 1, reach: 2.4, pixels: 64 };
/** What stands in the first beam, as openings [x0, x1, y0, y1] in mm. */
export const OBJECTS = {
  slits: [[-0.75, -0.35, -1, 1], [0.35, 0.75, -1, 1]],
  F: [[-0.75, -0.35, -1.2, 1.2], [-0.35, 0.85, 0.8, 1.2], [-0.35, 0.45, -0.1, 0.3]],
  psi: [[-0.2, 0.2, -1.3, 1.3], [-1, -0.65, -0.2, 0.9], [0.65, 1, -0.2, 0.9], [-1, -0.2, -0.55, -0.2], [0.2, 1, -0.55, -0.2]],
};

/** Pairs sent one at a time: one of each to the object and the detector behind it, the other to a camera. */
export class GhostRun {
  /** `source` is entangled, classical or thermal, `plane` position or momentum, and `delta` how close a pair's two places are.
   *  `dark` is the chance, for each pair, that the detector behind the object clicks though nothing came through. */
  constructor({ source = "entangled", plane = "position", object = "F", delta = 0.12, spread = GHOST.spread, pixels = GHOST.pixels, dark = 0 } = {}, { random = Math.random } = {}) {
    const { reach } = GHOST;
    this.dark = dark;
    this.random = random;
    this.pixels = pixels = Math.round(pixels);
    this.t = 0;
    this.shown = 1; // each pair whose number this divides is remembered in `latest`, for a picture to show it one by one
    this.latest = null; // { n, first, second, click }
    this.clicked = -Infinity; // the number of the last pair that clicked
    this.pairs = qm.ghost[source]({ delta, spread });
    this.plane = plane;
    // In the far field a lens turns wavenumber into place, 2·delta·spread mm for each rad/mm: with that, entangled pairs make a beam
    // there as wide as at the source, and with their places as sharply opposite as they were alike.
    this.lens = plane === "momentum" ? 2 * delta * spread : 1;
    this.object = OBJECTS[object];
    this.rects = this.object.map((r) => r.map((v) => v / this.lens));
    this.parts = this.pairs.parts(plane).map(({ weight, var: v, cov }) => ({
      weight, v, cov, size: this.lens * Math.sqrt(v), slope: cov / v, blur: this.lens * Math.sqrt(v - (cov * cov) / v),
    }));
    this.centres = Float64Array.from({ length: pixels }, (_, i) => reach * ((2 * i + 1) / pixels - 1));
    this.every = new Float64Array(pixels * pixels); // the camera on its own, and with a click from the other side
    this.kept = new Float64Array(pixels * pixels);
    this.sent = 0;
    this.clicks = 0;
    const through = this.pairs.click(plane, this.rects);
    this.chance = through + (1 - through) * dark;
    // What the camera's kept photons tend to, per pair sent and pixel.
    const at = this.centres.map((v) => v / this.lens);
    const pixel = ((2 * reach) / pixels / this.lens) ** 2;
    this.expected = this.pairs.image(plane, this.rects, at, at).map((v) => v * pixel);
    if (dark) this.pairs.beam(plane, at, at).forEach((v, i) => (this.expected[i] += dark * (v * pixel - this.expected[i])));
    // What each column would keep, per pair sent, if the clicks had nothing to do with the camera.
    const beam = this.pairs.beam(plane, at, at);
    this.byChance = at.map((_, i) => sum(beam, i * pixels, (i + 1) * pixels) * pixel * this.chance);
    // The share of kept photons whose partner had anything to do with them: the rest are there by chance.
    const share = (p) => p.weight * this.#passes(p.size);
    this.genuine = this.parts.reduce((s, p) => s + (p.cov === 0 ? 0 : share(p)), 0) / this.parts.reduce((s, p) => s + share(p), 0);
    this.genuine *= through / this.chance;
    const real = this.parts.find((p) => p.cov !== 0);
    this.blur = real ? real.blur / Math.abs(real.slope) : null; // in the object's own scale
    this.upsideDown = Boolean(real && real.slope < 0);
  }
  /** The chance that a round Gaussian beam of this size passes the object. */
  #passes(size) {
    const beam = qm.ghost.classical({ delta: size, spread: size * Math.sqrt(3 / 4) }); // of variance size² on each side
    return beam.click("position", this.object);
  }
  /** One pair: where each of the two arrives, and whether the first got through. */
  #pair(random) {
    let u = random();
    let i = 0;
    while (i < this.parts.length - 1 && (u -= this.parts[i].weight) >= 0) i++;
    const { size, slope, blur } = this.parts[i];
    const normal = () => {
      const r = Math.sqrt(-2 * Math.log(1 - random()));
      const a = 2 * Math.PI * random();
      return [r * Math.cos(a), r * Math.sin(a)];
    };
    const [a, b] = [normal(), normal()];
    const first = [size * a[0], size * a[1]];
    return {
      first, second: [slope * first[0] + blur * b[0], slope * first[1] + blur * b[1]],
      click: this.object.some(([x0, x1, y0, y1]) => first[0] > x0 && first[0] < x1 && first[1] > y0 && first[1] < y1) || (this.dark > 0 && random() < this.dark),
    };
  }
  /** Its clock counts pairs. */
  advance(pairs) {
    this.t += pairs;
    this.fire(Math.floor(this.t + 1e-6) - this.sent);
  }
  frame() {
    const { sent, clicks, every, kept, object, latest, clicked, blur, genuine, byChance, pairs: { product } } = this;
    const { counted, expected } = this.columns();
    return { sent, clicks, every, kept, object, latest, clicked, blur, genuine, product, byChance, counted, expected, all: this.columns(every).counted };
  }
  fire(count, random = this.random) {
    const { reach } = GHOST;
    const { pixels } = this;
    let last = null;
    for (let i = 0; i < count; i++) {
      last = this.#pair(random);
      this.sent++;
      this.clicks += last.click;
      if (last.click) this.clicked = this.sent;
      if (this.sent % this.shown === 0) this.latest = { n: this.sent, ...last };
      const [x, y] = last.second.map((v) => Math.floor(((v + reach) / (2 * reach)) * pixels));
      if (x < 0 || y < 0 || x >= pixels || y >= pixels) continue; // it misses the camera
      this.every[x * pixels + y]++;
      if (last.click) this.kept[x * pixels + y]++;
    }
    return last;
  }
  /**
   * The kept photons, or with `lessChance` how many more were kept in each pixel than if clicks and camera had nothing to do with each
   * other: the camera's own count times the share of pairs that click is what chance alone would give.
   */
  picture(lessChance = false) {
    if (!lessChance) return this.kept;
    const share = this.clicks / Math.max(this.sent, 1);
    return this.kept.map((v, i) => v - share * this.every[i]);
  }
  /** Kept photons, or another picture, in each column of pixels, and what the kept ones tend to. */
  columns(picture = this.kept) {
    const { pixels } = this;
    const add = (a, scale) => Float64Array.from({ length: pixels }, (_, i) => scale * sum(a, i * pixels, (i + 1) * pixels));
    return { counted: add(picture, 1), expected: add(this.expected, this.sent) };
  }
}

/** An electron in the same setting, for a sense of scale: lengths in nm, so time and energy come out in fs and eV. */
export function electron(nm = 1) {
  const u = qm.units.EV_NM_FS;
  return { time: (u.mE * nm * nm) / u.hbar, energy: (u.hbar * u.hbar) / (u.mE * nm * nm) };
}
