// What the film of the quantum revolutions shows, worked out by QMKit. No drawing and no DOM, so tests/js/demos/revolutions.test.mjs runs it in Node.
//
// Each scene is an object that gives its numbers at any time, forwards or backwards, because a deck is also stepped back. Natural units, ħ = m = 1, and all chance
// comes from seeded numbers, so that the film is the same each time it is made.

import * as qm from "../../../js/qmkit.js";
import { representation } from "../../../js/gauge.js";
import { randomFrom } from "../../../demos/kit/run.js";
export { randomFrom };
import { BELL, BellRun, DoubleSlit, SCREEN, SLITS, sampleRow } from "../../../demos/parts/sim.js";
import { cat } from "../../../demos/parts/cat-picture.js";
import { alone, blurred } from "../../../demos/parts/teleport-cat.js";
import { FastSteps } from "./fast-steps.js";
import { N as POINTS, Phases, SIZE as BOWL, at as pointAt } from "../../../demos/parts/phase-field.js";

const { PI, abs, cos, exp, floor, hypot, log, max, min, round, sin, sqrt } = Math;

// --- 1. a wave meets two slits, and lands as dots -----------------------------------------------------------------------------------------
/** The double-slit lab's own wave, for one flight, and dots drawn from what its screen absorbs. */
export class Slits {
  /** `rows` are the passes in Rust, from rowsFrom() of js/fluid-rust.js, and `known` is what `pack` gave for another one like it, in another thread. */
  constructor({ dots = 3600, seed = 3, wavelength = 1.9, separation = 8, rows = null, known = null } = {}) {
    this.scene = new DoubleSlit({ k: (2 * PI) / wavelength, separation, width: 1.4, steps: 2 });
    if (rows) {
      const { grid, V, dt, mask } = this.scene;
      this.scene.stepper = new FastSteps({ grid, V, dt, mask }, rows);
    }
    this.beats = 150;
    this.stride = Math.ceil(this.scene.tEnd / this.scene.dt / this.beats);
    this.count = dots;
    this.seed = seed;
    this.shots = [];
    const { grid } = this.scene;
    // Only what stands before the screen is drawn.
    const inside = (list, a, b) => [list.findIndex((v) => v >= a), list.findLastIndex((v) => v <= b) + 1];
    this.cut = [...inside(grid.x, -24, SLITS.screen), ...inside(grid.y, -SCREEN.reach, SCREEN.reach)];
    if (known) Object.assign(this, known);
  }
  /** What the flight gave, to be handed to another thread. */
  pack() {
    const { shots, dots, curve, early } = this.fly();
    return { shots, dots, curve, early };
  }
  #keep() {
    const { scene: { grid, psi, peak }, cut: [a, b, c, d] } = this;
    const out = new Float32Array(2 * (b - a) * (d - c));
    for (let i = a, q = 0; i < b; i++) for (let j = c; j < d; j++) {
      out[q++] = psi.re[i * grid.ny + j] / peak;
      out[q++] = psi.im[i * grid.ny + j] / peak;
    }
    this.shots.push(out);
  }
  /** Flies it once and remembers the wave at each beat, and what the screen had taken by then. */
  fly() {
    if (this.shots.length) return this;
    const { scene, beats, stride, count } = this;
    this.taken = [];
    for (let i = 0; i <= beats; i++) {
      if (i) scene.advance(stride);
      this.#keep();
      this.taken.push(scene.clicks());
    }
    const all = this.taken.at(-1);
    const total = all.reduce((s, v) => s + v, 0);
    const random = randomFrom(this.seed);
    const { y, dy } = scene.grid;
    // The first ones land while the wave arrives, each when the chance that has gathered by then passes its number. The later ones are of later flights.
    const early = 60;
    const luck = Array.from({ length: early }, () => random()).sort((p, q) => p - q);
    const sums = this.taken.map((row) => row.reduce((s, v) => s + v, 0) / total);
    this.dots = [];
    for (let i = 0; i < count; i++) {
      let when = beats;
      let row = all;
      if (i < early) {
        when = sums.findIndex((v) => v >= luck[i]);
        row = this.taken[when].map((v, j) => max(v - this.taken[when - 1][j], 0));
      }
      const sum = row.reduce((s, v) => s + v, 0);
      let at = Infinity;
      while (abs(at) > SCREEN.reach) at = sampleRow(row, sum, y, dy, random); // what goes past the ends of the screen leaves no dot
      this.dots.push({ y: at, up: random(), when: when / beats, own: i < early });
    }
    this.curve = all;
    this.early = early;
    return this;
  }
  /** ψ in units of its starting height at a share of the flight, between two beats that were kept. */
  wave(share) {
    const { cut: [a, b, c, d], scene: { grid } } = this.fly();
    const at = min(max(share, 0), 1) * this.beats;
    return { nx: b - a, ny: d - c, data: this.shots[round(at)], x: grid.x[a], y: grid.y[c], dx: grid.dx, dy: grid.dy };
  }
}

// --- 2. a cat made of the states of hydrogen, and 3. where its electron is found ----------------------------------------------------------------------
export { BOX, HydrogenCat } from "./hydrogen-cat.js";
export const LOOKS = 30000;

// --- 4. a Bell test ----------------------------------------------------------------------------------------------------------------------------------
/** The Bell lab's own run of 10,000 pairs at the best angles: its S as they are counted, and the first few pairs one by one. */
export function bellTest({ pairs = 10000, seed = 5, shown = 24, quality = 1, turn = 0 } = {}) {
  const angles = BELL.best.map((v, i) => (i < 2 ? v : v + turn)); // `turn` is by how much the second side's two directions are out
  const run = new BellRun({ angles, visibility: quality }, { random: randomFrom(seed) });
  const first = Array.from({ length: shown }, () => run.fire(1));
  run.fire(pairs - shown);
  const { S, sigmaS, history } = run.frame();
  return { history: [...history, [pairs, S, sigmaS]], first, S, sigmaS, angles, local: BELL.local, quantum: BELL.quantum };
}

// --- 5. a field, and two ripples in it ----------------------------------------------------------------------------------------------------------------
/** Along both axes of a list of complex numbers, `n[0]` rows of `n[1]`. The inverse has no 1/N. */
function transform({ re, im }, [nx, ny], back) {
  const turn = back ? -1 : 1;
  const row = [new Float64Array(ny), new Float64Array(ny)];
  for (let i = 0; i < nx; i++) {
    for (let j = 0; j < ny; j++) [row[0][j], row[1][j]] = [re[i * ny + j], turn * im[i * ny + j]];
    qm.fft(...row);
    for (let j = 0; j < ny; j++) [re[i * ny + j], im[i * ny + j]] = [row[0][j], turn * row[1][j]];
  }
  const line = [new Float64Array(nx), new Float64Array(nx)];
  for (let j = 0; j < ny; j++) {
    for (let i = 0; i < nx; i++) [line[0][i], line[1][i]] = [re[i * ny + j], turn * im[i * ny + j]];
    qm.fft(...line);
    for (let i = 0; i < nx; i++) [re[i * ny + j], im[i * ny + j]] = [line[0][i], turn * line[1][i]];
  }
}
/**
 * A free field on a sheet, ħ = c = 1. Empty space is one draw from the vacuum's Wigner function, which is Gaussian and never negative, with ⟨|φ_k|²⟩ = 1/2ω. The equation
 * of a free field carries that function along as it stands, so every wave turns at its own ω and each moment is again a fair draw from the vacuum. The two ripples are
 * coherent states with `quanta` particles each on average, which add 2 Re u to it.
 */
export class Field {
  constructor({ n = [128, 64], size = [40, 20], mass = 0.7, finest = 2.8, momentum = 2.3, spread = 1.6, quanta = 45, seed = 11 } = {}) {
    Object.assign(this, { n, size, mass, momentum, quanta });
    const [nx, ny] = n;
    const it = qm.field.scalar({ mass });
    const k = n.map((m, d) => Float64Array.from({ length: m }, (_, i) => ((i < m / 2 ? i : i - m) * 2 * PI) / size[d]));
    const area = size[0] * size[1];
    this.w = new Float64Array(nx * ny);
    this.empty = { re: new Float64Array(nx * ny), im: new Float64Array(nx * ny) };
    this.ripples = [1, -1].map(() => ({ re: new Float64Array(nx * ny), im: new Float64Array(nx * ny) }));
    const random = randomFrom(seed);
    const all = [0, 0];
    for (let i = 0, q = 0; i < nx; i++) for (let j = 0; j < ny; j++, q++) {
      const [a, b] = [k[0][i], k[1][j]];
      const [r, angle] = [sqrt(-2 * log(1 - random())), 2 * PI * random()];
      const w = (this.w[q] = it.frequency(hypot(a, b)));
      // φ = Σ_k √(1/2ωA) (α_k e^{ikx − iωt} + c.c.) with ⟨|α|²⟩ = ½. Waves shorter than 2π/finest are left out, or their jitter would hide all else.
      const root = sqrt(1 / (2 * w * area));
      const size = hypot(a, b) <= finest ? (r / 2) * root : 0;
      [this.empty.re[q], this.empty.im[q]] = [size * cos(angle), size * sin(angle)];
      [1, -1].forEach((way, d) => {
        const g = exp(-((a - way * momentum) ** 2 + b * b) * spread * spread);
        all[d] += g * g;
        this.ripples[d].re[q] = g * root;
      });
    }
    // α of a ripple has Σ|α_k|² = quanta. The points count from a corner of the sheet, and the ripples start from its middle.
    this.ripples.forEach(({ re, im }, d) => {
      for (let i = 0, q = 0; i < nx; i++) for (let j = 0; j < ny; j++, q++) {
        const v = re[q] * sqrt(quanta / all[d]);
        const turn = -(k[0][i] * size[0] + k[1][j] * size[1]) / 2;
        [re[q], im[q]] = [v * cos(turn), v * sin(turn)];
      }
    });
    this.speed = it.velocity(momentum);
  }
  #at({ re, im }, t) {
    const out = { re: new Float64Array(re.length), im: new Float64Array(re.length) };
    for (let q = 0; q < re.length; q++) {
      const [c, s] = [cos(this.w[q] * t), sin(this.w[q] * t)];
      [out.re[q], out.im[q]] = [re[q] * c + im[q] * s, im[q] * c - re[q] * s];
    }
    transform(out, this.n, true);
    return out;
  }
  /** At time t: `empty`, the vacuum's own φ, and `u`, whose 2 Re u is what the ripples add. */
  at(t) {
    const { re } = this.#at(this.empty, t);
    const [a, b] = this.ripples.map((it) => this.#at(it, t));
    return { empty: re.map((v) => 2 * v), re: a.re.map((v, q) => v + b.re[q]), im: a.im.map((v, q) => v + b.im[q]) };
  }
}

// --- 6. a phase of its own at each place, and the field that makes up for it ---------------------------------------------------------------------------------------
/** The Symmetry lab's electron in a bowl, and the angles χ by which a copy's phases are turned. */
export class Electron {
  /** `known` is what `pack` gave for another one like it, in another thread. */
  constructor({ seconds = 9, twist = 1.9, known = null } = {}) {
    if (known) {
      Object.assign(this, known);
      return;
    }
    const run = new Phases({ chapter: "local", photon: "on", swirl: 0, twist, throw: 1 });
    this.every = 1 / 30;
    this.shots = [];
    const peak = max(...run.mine.re.map((v, q) => hypot(v, run.mine.im[q])));
    for (let i = 0; i <= seconds / this.every; i++) {
      if (i) run.advance(this.every);
      this.shots.push([run.mine.re, run.mine.im].map((v) => Float32Array.from(v, (a) => a / peak)));
    }
    this.angle = Float64Array.from(run.angle);
    this.apart = run.measure().apart; // how much of |ψ|² the copy has elsewhere, after all that time
    this.n = POINTS;
    this.half = BOWL;
  }
  pack() {
    return { ...this };
  }
  /** ψ with its phases turned by `share` of χ. Rows are x, as elsewhere here, and the lab's are y. */
  at(t, share) {
    const { n, angle, shots } = this;
    const [re, im] = shots[min(max(round(t / this.every), 0), shots.length - 1)];
    const out = new Float32Array(2 * n * n);
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
      const q = j * n + i;
      const [c, s] = [cos(share * angle[q]), sin(share * angle[q])];
      out[2 * (i * n + j)] = re[q] * c - im[q] * s;
      out[2 * (i * n + j) + 1] = re[q] * s + im[q] * c;
    }
    return out;
  }
  /** What A has to be: ∇χ, on every `step`-th point, as [x, y, A_x, A_y]. */
  arrows(step = 4) {
    const { n, angle } = this;
    const out = [];
    const d = pointAt(1) - pointAt(0);
    for (let j = step >> 1; j < n; j += step) for (let i = step >> 1; i < n; i += step) {
      const q = j * n + i;
      out.push([pointAt(i), pointAt(j), (angle[q + 1] - angle[q - 1]) / (2 * d), (angle[q + n] - angle[q - n]) / (2 * d)]);
    }
    return out;
  }
}
/** How many fields a symmetry calls for: as many as its group has directions. */
export const FIELDS = [["U(1)", 1], ...["SU(2)", "SU(3)"].map((name) => [name, Number(representation(name, "adj").dim)])];

// --- 7. a cat of 12 qubits, teleported back and forth ----------------------------------------------------------------------------------------------------------------
/**
 * The cat of the Teleportation lab, a state of 12 qubits with an amplitude for each of 64 by 64 pixels, goes from one side to the other and back, trip after trip. Each
 * trip uses up 12 fresh pairs and sends 24 ordinary bits. The sender measures her qubits one after another, each with her half of a pair, so the cat is gone from her side
 * before the other side has it. The receiver's qubits hold it scrambled until the bits for each have come. `trip` gives the state of each side's qubits by themselves,
 * for the answers that this run got.
 */
export class Trips {
  constructor({ side = 64, seed = 9 } = {}) {
    const half = Math.log2(side);
    this.side = side;
    this.qubits = 2 * half;
    this.cat = cat(side);
    this.order = Array.from({ length: 2 * half }, (_, k) => (k % 2 ? 2 : 1) * half - 1 - (k >> 1)); // the finest stripes first, as in the lab
    this.random = randomFrom(seed);
    this.answers = [];
    this.made = new Map();
  }
  /** What the sender's measurements gave on a trip, two bits for each qubit. Each of the four is equally likely, whatever is sent. */
  bits(trip) {
    while (this.answers.length <= trip) this.answers.push(Array.from({ length: this.qubits }, () => floor(4 * this.random())));
    return this.answers[trip];
  }
  #mask(count) {
    return this.order.slice(0, count).reduce((all, q) => all | (1 << (this.qubits - 1 - q)), 0);
  }
  /**
   * The two sides once `measured` qubits are gone from the sender and the bits of `told` have come. `quality` is that of each pair, as in the lab, and with `cut` no bits ever
   * arrive, so that what is sent on is as scrambled as it came. Each side is { p, re, im }: the chance of each pixel, and the wave that is part of it.
   */
  trip(trip, measured, told, { quality = 1, cut = false } = {}) {
    const { qubits, order } = this;
    const answers = this.bits(trip);
    // Two scrambles in a row are one, since half a turn about x and one about z make one about y
    const before = Array(qubits).fill(0);
    if (cut) for (let i = 0; i < trip; i++) this.bits(i).forEach((a, q) => (before[q] ^= a));
    const now = Array(qubits).fill(0);
    order.slice(0, measured).forEach((q, k) => (now[q] = before[q] ^ (cut || k >= told ? answers[q] : 0)));
    return {
      from: this.#holds(((1 << qubits) - 1) & ~this.#mask(measured), before, quality ** trip),
      to: this.#holds(this.#mask(measured), now, quality ** (trip + 1)),
    };
  }
  #holds(held, answers, quality) {
    const mine = answers.map((a, q) => (held & (1 << (this.qubits - 1 - q)) ? a : 0));
    const key = [held, mine.join(""), quality].join();
    if (this.made.has(key)) return this.made.get(key);
    const one = alone(this.cat, held);
    const count = held.toString(2).replaceAll("0", "").length;
    const by = held ? sqrt(qm.teleport.intact(quality, count)) : 0;
    const wave = qm.teleport.register({ re: one.re.map((v) => by * v), im: one.im.map((v) => by * v) }, mine);
    // A phase of the whole is no part of the state, and is taken off so that a colour is as it was or the opposite
    for (let y = mine.filter((a) => a === 3).length % 4; y > 0; y--) [wave.re, wave.im] = [wave.im.map((v) => -v), wave.re];
    const root = qm.teleport.register({ re: blurred(one.p, held, quality).map(sqrt), im: new Float64Array(one.p.length) }, mine);
    const out = { re: wave.re, im: wave.im, p: root.re.map((v, i) => v * v + root.im[i] ** 2) };
    if (this.made.size > 200) this.made.clear();
    this.made.set(key, out);
    return out;
  }
}
