// What the film of the quantum revolutions shows, worked out by QMKit. No drawing and no DOM, so tests/js/demos/revolutions.test.mjs runs it in Node.
//
// Each scene is an object that gives its numbers at any time, forwards or backwards, because a deck is also stepped back. Natural units, ħ = m = 1, and all chance
// comes from seeded numbers, so that the film is the same each time it is made.

import * as qm from "../../../js/qmkit.js";
import { representation } from "../../../js/gauge.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { BELL, BellRun, DoubleSlit, SCREEN, SLITS, sampleRow } from "../../../demos/parts/sim.js";
import { cat } from "../../../demos/parts/cat-picture.js";
import { N as POINTS, Phases, SIZE as BOWL, at as pointAt } from "../../../demos/parts/phase-field.js";

const { PI, abs, cos, exp, floor, hypot, log, max, min, round, sin, sqrt } = Math;

// --- 1. a wave meets two slits, and lands as dots -----------------------------------------------------------------------------------------
/** The double-slit lab's own wave, for one flight, and dots drawn from what its screen absorbs. */
export class Slits {
  constructor({ dots = 3600, seed = 3 } = {}) {
    this.scene = new DoubleSlit({ k: (2 * PI) / 1.9, separation: 8, width: 1.4, steps: 2 });
    this.beats = 150;
    this.stride = Math.ceil(this.scene.tEnd / this.scene.dt / this.beats);
    this.count = dots;
    this.seed = seed;
    this.shots = [];
    const { grid } = this.scene;
    // Only what stands before the screen is drawn.
    const inside = (list, a, b) => [list.findIndex((v) => v >= a), list.findLastIndex((v) => v <= b) + 1];
    this.cut = [...inside(grid.x, -24, SLITS.screen), ...inside(grid.y, -SCREEN.reach, SCREEN.reach)];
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

// --- 2. two still rings, and what they make together ---------------------------------------------------------------------------------------------
const ATOM = qm.hydrogen();
/** The two states of hydrogen, both of the kind whose cloud is a ring that lies flat: |3,2,2⟩ and |4,3,3⟩. */
export const RINGS = [[3, 2, 2], [4, 3, 3]];
export const ENERGIES = RINGS.map(([n]) => ATOM.energy(n));
/** How often a second of atomic time the sum goes round: its two parts beat, and their m differ by one. */
export const BEAT = (ENERGIES[1] - ENERGIES[0]) / (RINGS[1][2] - RINGS[0][2]);
export const REACH = 34; // Bohr radii from the middle, half a side of what is drawn
/** ψ of each on the plane z = 0, `n` by `n` points, with the largest value of either as 1. */
export function rings(n) {
  const x = Float64Array.from({ length: n * n }, (_, q) => ((floor(q / n) + 0.5) / n - 0.5) * 2 * REACH);
  const y = Float64Array.from({ length: n * n }, (_, q) => (((q % n) + 0.5) / n - 0.5) * 2 * REACH);
  const all = RINGS.map((state) => ATOM.psi(state, x, y, new Float64Array(n * n)));
  const most = max(...all.map(({ re, im }) => re.reduce((m, v, q) => max(m, hypot(v, im[q])), 0)));
  return all.map(({ re, im }) => ({ re: re.map((v) => v / most), im: im.map((v) => v / most) }));
}

// --- 3. the same state 45 times over, each measured once -----------------------------------------------------------------------------------------
/** What each copy is found to be, 0 or 1, by Born's rule for (|3⟩ + |4⟩)/√2. */
export function outcomes(count, seed = 1) {
  const random = randomFrom(seed);
  const share = 1 / 2; // |⟨3|ψ⟩|²
  return Array.from({ length: count }, () => (random() < share ? 0 : 1));
}

// --- 4. a Bell test ----------------------------------------------------------------------------------------------------------------------------------
/** The Bell lab's own run of 10,000 pairs at the best angles: its S as they are counted, and the first few pairs one by one. */
export function bellTest({ pairs = 10000, seed = 5, shown = 24 } = {}) {
  const run = new BellRun({}, { random: randomFrom(seed) });
  const first = Array.from({ length: shown }, () => run.fire(1));
  run.fire(pairs - shown);
  const { S, sigmaS, history } = run.frame();
  return { history: [...history, [pairs, S, sigmaS]], first, S, sigmaS, angles: BELL.best, local: BELL.local, quantum: BELL.quantum };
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
  constructor({ seconds = 9, twist = 1.9 } = {}) {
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

// --- 7. a Fourier transform on 12 qubits, which finds a cat ----------------------------------------------------------------------------------------------------------------
/**
 * The cat of the Teleportation lab, a state of 12 qubits with an amplitude for each of 64 by 64 pixels, comes out of a quantum Fourier transform. So what goes in is the
 * cat with the transform undone. Six qubits hold a pixel's row and six its column, and each half has a transform of its own: 6 Hadamard gates, 15 turns of a phase that two
 * qubits control, and 3 swaps. Every gate runs as a steady turn, so there is a state at every moment and not only between gates.
 */
export class Hidden {
  constructor(side = 64) {
    const half = Math.log2(side);
    this.side = side;
    this.qubits = 2 * half;
    /** The gates of one half, one after the other, as [kind, qubit, other qubit, angle]. The other half has the same at the same time. */
    this.gates = [];
    for (let q = 0; q < half; q++) {
      this.gates.push(["H", q]);
      for (let p = q + 1; p < half; p++) this.gates.push(["phase", q, p, PI / 2 ** (p - q)]);
    }
    this.turns = this.gates.length;
    for (let q = 0; q < half >> 1; q++) this.gates.push(["swap", q, half - 1 - q]);
    this.cat = cat(side);
    // Back from the cat to what went in, and then forwards, with the state before every gate
    let state = copy(this.cat);
    for (const gate of this.gates.toReversed()) this.#turn(state, gate, -1);
    this.before = [];
    for (const gate of this.gates) {
      this.before.push(copy(state));
      this.#turn(state, gate, 1);
    }
    this.before.push(state);
  }
  /** Does the share `s` of a gate to both halves. H and swap have the eigenvalues 1 and −1, so their share is e^{iπs/2} (cos(πs/2) − i sin(πs/2) G). */
  #turn({ re, im }, [kind, q, p, angle], s) {
    const half = this.qubits / 2;
    const [c, d] = [cos((PI * s) / 2), sin((PI * s) / 2)];
    const [pr, pi] = [c * c, c * d]; // e^{iπs/2} cos(πs/2)
    const [mr, mi] = [d * d, -c * d]; // −i e^{iπs/2} sin(πs/2)
    const mixed = (i, j, h) => {
      const [a, b, e, f] = [re[i], im[i], re[j], im[j]];
      // G is H, or the X that swaps two amplitudes
      const [ga, gb, ge, gf] = h ? [(a + e) * Math.SQRT1_2, (b + f) * Math.SQRT1_2, (a - e) * Math.SQRT1_2, (b - f) * Math.SQRT1_2] : [e, f, a, b];
      re[i] = pr * a - pi * b + mr * ga - mi * gb;
      im[i] = pr * b + pi * a + mr * gb + mi * ga;
      re[j] = pr * e - pi * f + mr * ge - mi * gf;
      im[j] = pr * f + pi * e + mr * gf + mi * ge;
    };
    for (const start of [0, half]) {
      const one = 1 << (this.qubits - 1 - start - q);
      const two = p === undefined ? 0 : 1 << (this.qubits - 1 - start - p);
      for (let i = 0; i < re.length; i++) {
        if (kind === "H") {
          if (!(i & one)) mixed(i, i | one, true);
        } else if (kind === "swap") {
          if (i & one && !(i & two)) mixed(i, i ^ one ^ two, false);
        } else if (i & one && i & two) {
          const [x, y] = [cos(s * angle), sin(s * angle)];
          [re[i], im[i]] = [re[i] * x - im[i] * y, re[i] * y + im[i] * x];
        }
      }
    }
  }
  /** The state once `done` gates of each half are through. A share of a gate is a share of its turn. */
  at(done) {
    const k = min(max(floor(done), 0), this.gates.length);
    if (k === this.gates.length || done <= k) return this.before[k];
    const state = copy(this.before[k]);
    this.#turn(state, this.gates[k], done - k);
    return state;
  }
}
const copy = ({ re, im }) => ({ re: Float64Array.from(re), im: Float64Array.from(im) });
