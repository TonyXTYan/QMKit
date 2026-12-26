// A free real scalar field as demos/quantum-field.js shows it, in fm and fm/c: a packet that races light along a line, a poke on a sheet, one wave as an
// oscillator with its ladder, and the vacuum on a sheet of points. docs/quantum-field.md derives what is here. No drawing.

import { qm } from "../kit/qm.js";

const { PI, abs, cos, exp, floor, hypot, log, max, min, round, sin, sqrt } = Math;

export const HBARC = 197.3269804; // MeV fm
export const NEUTRAL_PION = 134.9768; // MeV/c², Particle Data Group
export const ETA = 547.862;
/** ω of a wave in 1/fm, where c is 1: `mass` in MeV/c² and `k` in 1/fm. */
export const turning = (mass, k) => hypot(k, mass / HBARC);
/** How fast a particle travels, as a share of c, from its mass and its momentum in MeV/c. */
export const speedOf = (mass, momentum) => (momentum === 0 ? 0 : momentum / hypot(momentum, mass));

// --- a packet and a flash of light -----------------------------------------------------------------------------------------------------------
const TRACK = { n: 512, length: 128, center: 26 }; // fm. Nothing gets round to the other end during a race
export const RACE = { from: -9, to: 63, end: 54, rows: 90, step: 3 }; // what shows of the track, how long a race lasts, and the points of the grid from one ball to the next

/**
 * A packet of particles that all have one wavefunction, and light with the same one, let go together. The library turns every wave of the grid at its own ω, so
 * any time is exact, and light is the same field without a mass.
 */
export class Race {
  constructor({ mass, momentum, size }) {
    this.grid = qm.Grid.periodic(TRACK);
    const { x, k, dk } = this.grid;
    const k0 = momentum / HBARC;
    // All waves go to the right: those that would not, a share below 10⁻⁵, are left out.
    const wave = { re: k.map((q) => (q > 0 ? exp(-((q - k0) ** 2) * size * size) : 0)), im: new Float64Array(k.length) };
    const all = sqrt(wave.re.reduce((s, v) => s + v * v, 0) * dk);
    wave.re = wave.re.map((v) => v / all);
    this.weight = wave.re.map((v) => v * v * dk);
    this.psi = this.grid.fromK(wave);
    this.inside = [x.findIndex((v) => v >= RACE.from), x.findIndex((v) => v > RACE.to)];
    this.light = this.#field(0);
    this.set(mass);
  }
  #field(mass) {
    const it = qm.field.scalar({ mass: mass / HBARC });
    const speeds = it.velocity(this.grid.k);
    const energies = it.frequency(this.grid.k);
    const mean = (list) => list.reduce((s, v, i) => s + v * this.weight[i], 0);
    return { it, speed: mean(speeds), energy: HBARC * mean(energies) };
  }
  set(mass) {
    this.mass = mass;
    this.own = this.#field(mass);
    this.trail = this.#trail(this.own.it);
    this.peak = this.own.it.ripple(this.psi, this.grid).phi.reduce((m, v) => max(m, abs(v)), 0);
  }
  /** ψ over the track at every row of the map, times after times, as re, im pairs. Few waves count, so they are added up one by one. */
  #trail(field) {
    const [a, b] = this.inside;
    const wide = b - a;
    const { grid } = this;
    this.waves ??= (() => {
      const kept = [...this.weight.keys()].filter((m) => this.weight[m] > 1e-9);
      const start = grid.toK(this.psi);
      const by = grid.dk / sqrt(2 * PI);
      return kept.map((m) => {
        const table = new Float64Array(2 * wide);
        for (let j = 0; j < wide; j++) {
          const [c, s] = [cos(grid.k[m] * grid.x[a + j]) * by, sin(grid.k[m] * grid.x[a + j]) * by];
          [table[2 * j], table[2 * j + 1]] = [start.re[m] * c - start.im[m] * s, start.re[m] * s + start.im[m] * c];
        }
        return { k: grid.k[m], table };
      });
    })();
    const data = new Float32Array(2 * wide * RACE.rows);
    const line = new Float64Array(2 * wide);
    for (let row = 0; row < RACE.rows; row++) {
      const t = (RACE.end * row) / (RACE.rows - 1);
      line.fill(0);
      for (const { k, table } of this.waves) {
        const w = field.frequency(k) * t;
        const [c, s] = [cos(w), sin(w)];
        for (let j = 0; j < line.length; j += 2) {
          line[j] += table[j] * c + table[j + 1] * s;
          line[j + 1] += table[j + 1] * c - table[j] * s;
        }
      }
      data.set(line, 2 * row * wide);
    }
    return { data, wide, high: RACE.rows };
  }
  at(t) {
    const [a, b] = this.inside;
    const cut = (list) => Float32Array.from(list.subarray(a, b));
    const one = this.own.it.particle(this.psi, this.grid, t);
    const flash = this.light.it.particle(this.psi, this.grid, t).psi;
    const { phi } = this.own.it.ripple(this.psi, this.grid, t);
    return {
      x: cut(this.grid.x), phi: cut(phi), energy: cut(one.energy.map((v) => HBARC * v)), density: cut(one.psi.re.map((v, j) => v * v + one.psi.im[j] ** 2)),
      flash: cut(flash.re.map((v, j) => v * v + flash.im[j] ** 2)), re: cut(one.psi.re), im: cut(one.psi.im),
      peak: this.peak, place: this.own.speed * t, light: this.light.speed * t,
    };
  }
}

// --- a poke on a sheet ----------------------------------------------------------------------------------------------------------------------
/** Bessel's J₀, to 10⁻¹⁰ or better: its integral by a sum that is exact for small x, and Hankel's series for large x. */
export function besselJ0(x) {
  if (x < 28) {
    let sum = 0;
    for (let i = 0; i < 48; i++) sum += cos(x * sin((PI * (i + 0.5)) / 48));
    return sum / 48;
  }
  const y = 1 / (64 * x * x);
  const p = 1 - 4.5 * y * (1 - (25 * 49 * y) / 12 * (1 - (81 * 121 * y) / 30));
  const q = -(1 - (9 * 25 * y) / 6 * (1 - (49 * 81 * y) / 20 * (1 - (121 * 169 * y) / 42))) / (8 * x);
  return sqrt(2 / (PI * x)) * (p * cos(x - PI / 4) - q * sin(x - PI / 4));
}
const P = 3; // the poke is (1 − r²/a²)³, so it ends at r = a and is smooth there
/** ∫₀^a (1 − r²/a²)³ J₀(kr) r dr for z = ka, over a²: 2³·3!·J₄(z)/z⁴. By its own series for small z and by recurrence from J₀ and J₁ for large. */
export function pokeWave(z) {
  if (z < 6) {
    let [term, sum] = [1 / (2 * (P + 1)), 0];
    for (let m = 0; m < 30; m++) {
      sum += term;
      term *= -(z * z) / (4 * (m + 1) * (m + P + 2));
    }
    return sum;
  }
  let j0 = 0;
  let j1 = 0;
  for (let i = 0; i < 160; i++) { // Bessel's integrals, for z up to 60
    const a = (PI * (i + 0.5)) / 160;
    j0 += cos(z * sin(a)) / 160;
    j1 += cos(a - z * sin(a)) / 160;
  }
  const j2 = (2 * j1) / z - j0;
  const j3 = (4 * j2) / z - j1;
  return (48 * ((6 * j3) / z - j2)) / z ** 4;
}
const RADII = { step: 0.2, count: 130 }; // out to 25.8 fm
const WAVES = { step: 0.09, end: 46 }; // in 1/fm times 1/a. The sum over waves comes round again only 70 fm away
let table = null;
function tables(a) {
  if (table?.a === a) return table;
  const count = round(WAVES.end / a / WAVES.step);
  const ks = Float64Array.from({ length: count }, (_, i) => (i + 0.5) * WAVES.step);
  const { step, count: rows } = RADII;
  const weights = ks.map((k) => k * WAVES.step * a * a * pokeWave(k * a));
  const kernel = new Float64Array(rows * count);
  for (let i = 0; i < rows; i++) for (let m = 0; m < count; m++) kernel[i * count + m] = weights[m] * besselJ0(ks[m] * i * step);
  return (table = { a, ks, kernel, count });
}
/** φ at each radius a time `t` after a poke of radius `a`: every circular wave swings at its own ω. Nothing is further out than a + ct, whatever the mass. */
export function ringsOf(mass, a, t) {
  const { ks, kernel, count } = tables(a);
  const swing = ks.map((k) => cos(turning(mass, k) * t));
  const out = new Float64Array(RADII.count);
  for (let i = 0, q = 0; i < RADII.count; i++) {
    let sum = 0;
    for (let m = 0; m < count; m++, q++) sum += kernel[q] * swing[m];
    out[i] = i * RADII.step < a + t ? sum : 0;
  }
  return out;
}
/** A list of radii read between its values, by Catmull and Rom's cubic, and nothing from `end` on, where the cubic would still feel what is inside. */
export function readAt(list, r, end = Infinity) {
  if (r >= end) return 0;
  const u = r / RADII.step;
  const i = floor(u);
  if (i > RADII.count - 3) return 0;
  const f = u - i;
  const [p, q, s, v] = [list[abs(i - 1)], list[i], list[i + 1], list[i + 2]];
  return q + 0.5 * f * (s - p + f * (2 * p - 5 * q + 4 * s - v + f * (3 * (q - s) + v - p)));
}
export const SHEET = { size: 18, lines: 37 }; // fm a side, and balls a side
const REST = 34; // fm/c after which a poke has left next to nothing
/** All the pokes there have been, each where and when. The field is linear, so what each one makes simply adds up. */
export class Pokes {
  list = [];
  constructor(radius) {
    this.radius = radius;
  }
  add(x, y, t) {
    this.list.push({ x, y, t });
    if (this.list.length > 12) this.list.shift();
  }
  at(mass, now) {
    const { size, lines } = SHEET;
    const heights = new Float32Array(lines * lines);
    const alive = this.list.filter(({ t }) => t <= now && now - t < REST);
    const rings = alive.map(({ t }) => ringsOf(mass, this.radius, now - t));
    const place = (i) => (i / (lines - 1) - 0.5) * size;
    alive.forEach(({ x, y, t }, n) => {
      const fade = min(1, (REST - (now - t)) / 4); // the last of it goes gently
      for (let j = 0, q = 0; j < lines; j++) for (let i = 0; i < lines; i++, q++) heights[q] += fade * readAt(rings[n], hypot(place(i) - x, place(j) - y), this.radius + now - t);
    });
    return { heights, fronts: alive.map(({ x, y, t }) => ({ x, y, r: this.radius + now - t })), cut: alive.length ? { radii: rings.at(-1), age: now - alive.at(-1).t } : null };
  }
}

// --- one wave ---------------------------------------------------------------------------------------------------------------------------------
export const RING = 24; // fm round the line of balls whose waves are picked one by one
export const MOST = 6; // quanta
/** The chances of the oscillator's place q, in units where its lowest state is e^{−q²/2}, for a number of quanta or for a swing of that many on average. */
export function chanceOf(kind, quanta, angle, q) {
  if (kind === "ripple") return exp(-((q - sqrt(2 * quanta) * cos(angle)) ** 2)) / sqrt(PI);
  let [before, now] = [0, exp(-q * q / 2) / PI ** 0.25];
  for (let n = 0; n < quanta; n++) [before, now] = [now, sqrt(2 / (n + 1)) * q * now - sqrt(n / (n + 1)) * before];
  return now * now;
}
export function waveOf(mass, n) {
  const k = (2 * PI * n) / RING;
  const omega = turning(mass, k);
  return { n, k, omega, momentum: HBARC * k, energy: HBARC * omega, speed: speedOf(mass, HBARC * k) };
}

// --- the vacuum -------------------------------------------------------------------------------------------------------------------------------
export const PATCH = 12; // fm a side
export const FINEST = 47; // points a side at most. An odd number has a partner for every wave
const HALF = (FINEST - 1) / 2;
/** One of each pair ±k of the finest grid's waves, the long ones first, so that a finer grid only adds shorter ones. */
const PAIRS = (() => {
  const out = [];
  for (let kx = 0; kx <= HALF; kx++) for (let ky = -HALF; ky <= HALF; ky++) if (kx > 0 || ky > 0) out.push([kx, ky]);
  const far = ([a, b]) => max(a, abs(b));
  return out.sort((a, b) => far(a) - far(b) || a[0] - b[0] || a[1] - b[1]);
})();
/** Two standard normal numbers for each pair of waves, from numbers between 0 and 1. */
export function throwVacuum(random) {
  const out = new Float64Array(2 * PAIRS.length);
  for (let i = 0; i < out.length; i += 2) {
    const [r, a] = [sqrt(-2 * log(1 - random())), 2 * PI * random()];
    [out[i], out[i + 1]] = [r * cos(a), r * sin(a)];
  }
  return out;
}
/**
 * The field at n by n points of the sheet as one measurement of the vacuum might find it: every wave is an oscillator in its lowest state, whose place
 * has a Gaussian spread of ħ/2ω. The wave without any crest, by which the whole sheet stands higher or lower, is left out.
 */
export function vacuumOf(mass, n, luck) {
  const half = (n - 1) / 2;
  const dk = (2 * PI) / PATCH;
  const turn = Float64Array.from({ length: n * n }, (_, i) => cos((2 * PI * (floor(i / n) - half) * (i % n)) / n)); // [wave + half][point]
  const twist = Float64Array.from({ length: n * n }, (_, i) => sin((2 * PI * (floor(i / n) - half) * (i % n)) / n));
  // The sum over waves goes one axis at a time. `rows` holds Σ over ky for each kx from 0 and each point along y.
  const rows = new Float64Array(2 * (half + 1) * n);
  PAIRS.forEach(([kx, ky], i) => {
    if (max(kx, abs(ky)) > half) return;
    const size = sqrt(1 / turning(mass, dk * hypot(kx, ky))) / PATCH; // so that a·cos + b·sin has the variance ħ/ω over the area, both waves of the pair
    const [a, b] = [luck[2 * i] * size, -luck[2 * i + 1] * size];
    const from = (ky + half) * n;
    for (let y = 0; y < n; y++) {
      const [c, s] = [turn[from + y], twist[from + y]];
      rows[2 * (kx * n + y)] += a * c - b * s;
      rows[2 * (kx * n + y) + 1] += a * s + b * c;
    }
  });
  const heights = new Float32Array(n * n);
  for (let kx = 0; kx <= half; kx++) {
    const from = (kx + half) * n;
    for (let y = 0; y < n; y++) {
      const [a, b] = [rows[2 * (kx * n + y)], rows[2 * (kx * n + y) + 1]];
      for (let x = 0; x < n; x++) heights[y * n + x] += a * turn[from + x] - b * twist[from + x];
    }
  }
  return heights;
}
/** ⟨φφ⟩ for two points of the sheet, 0, 1, 2 … apart along an edge, and the energy at rest in a square fm, in MeV: sums over the same waves. */
export function expected(mass, n) {
  const half = (n - 1) / 2;
  const dk = (2 * PI) / PATCH;
  const along = new Float64Array(half + 1);
  let energy = 0;
  for (let kx = 0; kx <= half; kx++) {
    for (let ky = -half; ky <= half; ky++) {
      const omega = turning(mass, dk * hypot(kx, ky));
      energy += (kx ? 2 : 1) * 0.5 * omega;
      if (kx || ky) along[kx] += (kx ? 2 : 1) / (2 * omega * PATCH * PATCH);
    }
  }
  const correlation = Float64Array.from({ length: half + 1 }, (_, j) => along.reduce((s, v, kx) => s + v * cos((2 * PI * kx * j) / n), 0));
  return { correlation, energy: (HBARC * energy) / PATCH ** 2 };
}
/** The same as seen in one sheet: the mean of φφ over all pairs of points as far apart, along either edge. */
export function seenIn(heights, n) {
  const half = (n - 1) / 2;
  return Float64Array.from({ length: half + 1 }, (_, j) => {
    let sum = 0;
    for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) sum += heights[y * n + x] * (heights[y * n + ((x + j) % n)] + heights[((y + j) % n) * n + x]);
    return sum / (2 * n * n);
  });
}
