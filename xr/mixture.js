// Eight states of hydrogen added up, each with a size and a phase of its own, and a clock. It is the physics of the orbital sculptor in
// demos/sculptor.js, with any phase in place of a sign and no block of values: here the graphics card works out the cloud. Draws nothing.

import * as qm from "../js/qmkit.js";
import { CLAY } from "../demos/sculptor.js";
import { atomicUnits } from "../demos/parts/sim.js";
import { ease } from "./kit/math.js";

export const units = atomicUnits();
const atom = qm.hydrogen();
export const KEYS = Object.keys(CLAY);
export const STATES = KEYS.map((k) => CLAY[k]);
const { PI, cos, hypot, max, sin, sqrt } = Math;
/** How much of the atom is worth showing, in Bohr radii, by level. */
export const REACH = { 2: 14, 3: 26, 4: 41 };
const LEVELS = [2, 3, 4];
export const BEAT = 7; // seconds that the slowest beat takes to watch, unless `takes` says otherwise
const LEAST = 0.02; // smaller than this, a state counts as not there

// Places to look for where the electron is likeliest to be: shells round the nucleus, with directions spread evenly.
const SHELLS = 48;
const WAYS = 90;
const PLACES = Array.from({ length: SHELLS * WAYS }, (_, q) => {
  const r = (REACH[4] * ((q % SHELLS) + 0.5)) / SHELLS;
  const i = Math.floor(q / SHELLS);
  const z = 1 - (2 * i + 1) / WAYS;
  const a = i * PI * (3 - sqrt(5));
  return [r * sqrt(1 - z * z) * cos(a), r * sqrt(1 - z * z) * sin(a), r * z];
});
const [X, Y, Z] = [0, 1, 2].map((i) => Float64Array.from(PLACES, (p) => p[i]));
const AT = STATES.map((s) => atom.psi(s, X, Y, Z));
const PAIRS = STATES.flatMap((a, i) => STATES.slice(i + 1).map((b, j) => ({ i, j: i + 1 + j, r: atom.positionMatrix(a, b) }))).filter(({ r }) => r.some((v) => v.re || v.im));

export class Mixture {
  /** `sizes` are from 0 to 1 by the names in CLAY, and `quarters` how many quarter turns of phase each has been given. */
  takes = BEAT;
  constructor(sizes = {}, quarters = {}) {
    this.sizes = KEYS.map(() => 0);
    this.phases = KEYS.map(() => 0);
    this.set(sizes, quarters);
    this.sizes = [...this.goal.sizes];
    this.phases = this.goal.quarters.map((v) => (v * PI) / 2);
    this.turned = LEVELS.map(() => 0); // what time has done to each level's phase
    this.t = 0; // femtoseconds
    this.bound = this.span;
    this.#look();
  }
  /** Where the sizes and phases are to go. They take a moment to get there. */
  set(sizes, quarters = {}) {
    this.goal = { sizes: KEYS.map((k) => sizes[k] ?? 0), quarters: KEYS.map((k) => quarters[k] ?? 0) };
  }
  /** One state's size, at once: a hand is on it. */
  size(i, value) {
    this.sizes[i] = this.goal.sizes[i] = value;
  }
  turn(i) {
    this.goal.quarters[i]++;
  }
  /** `by` seconds of watching, and `real` seconds of changes that go on while the clock stands still. */
  advance(by, real = by) {
    this.sizes = this.sizes.map((v, i) => {
      const next = ease(v, this.goal.sizes[i], real, 0.35);
      return Math.abs(next - this.goal.sizes[i]) < 1e-3 ? this.goal.sizes[i] : next;
    });
    this.phases = this.phases.map((v, i) => ease(v, (this.goal.quarters[i] * PI) / 2, real, 0.16));
    const beat = this.beat;
    if (beat) {
      const fs = (by * beat) / this.takes;
      this.t += fs;
      // The lowest level's own phase is taken out. Which one that is can change while a hand is at work, so what turns is added up.
      const low = atom.energy(this.used[0]);
      this.turned = this.turned.map((v, i) => (v - ((atom.energy(LEVELS[i]) - low) * fs) / units.time) % (2 * PI));
    }
    this.bound = ease(this.bound, this.span, real, 0.3);
    this.#look();
  }
  /** The levels in use, lowest first. */
  get used() {
    return LEVELS.filter((n) => STATES.some(([m], i) => m === n && this.sizes[i] > LEAST));
  }
  /** The slowest beat between neighbouring levels in use, in femtoseconds. */
  get beat() {
    const { used } = this;
    const gaps = used.slice(1).map((n, i) => (atom.energy(n) - atom.energy(used[i])) / units.time);
    return gaps.length ? (2 * PI) / Math.min(...gaps) : null;
  }
  get span() {
    return REACH[this.used.at(-1) ?? 2];
  }
  get total() {
    return hypot(...this.sizes);
  }
  /** Each state's phase now, in radians. */
  phase(i) {
    return this.phases[i] + this.turned[LEVELS.indexOf(STATES[i][0])];
  }
  /** Each state's amplitude, all together worth 1, or all 0 if there is nothing. */
  get amplitudes() {
    const whole = this.total;
    return this.sizes.map((v, i) => (whole > LEAST ? [(v / whole) * cos(this.phase(i)), (v / whole) * sin(this.phase(i))] : [0, 0]));
  }
  /** Finds what brightness counts from: the density where the electron is likeliest to be, whatever the time. As in the demo. */
  #look() {
    const mark = this.sizes.join() + this.phases.join();
    if (mark === this.mark) return;
    this.mark = mark;
    const whole = this.total;
    const some = STATES.map((s, i) => ({ n: s[0], i, a: this.sizes[i] / (whole || 1), p: this.phases[i] })).filter(({ a }) => a > 1e-3);
    this.natural = whole > LEAST ? some.reduce((s, { n, a }) => s + a * a * REACH[n], 0) : REACH[2];
    let best = 0;
    for (let q = 0; q < PLACES.length; q++) {
      let sum = 0;
      for (const n of LEVELS) {
        let [re, im] = [0, 0];
        for (const s of some) {
          if (s.n !== n) continue;
          const [c, d] = [s.a * cos(s.p), s.a * sin(s.p)];
          re += c * AT[s.i].re[q] - d * AT[s.i].im[q];
          im += c * AT[s.i].im[q] + d * AT[s.i].re[q];
        }
        sum += re * re + im * im;
      }
      best = max(best, sum * (X[q] ** 2 + Y[q] ** 2 + Z[q] ** 2));
    }
    this.scale = (sqrt(best) * 1.9) / (0.42 * this.natural) || 1;
  }
  /** Where the electron is on average, in Bohr radii, z along the atom's axis: 2 Re Σ c₁* c₂ ⟨1|r|2⟩ over pairs. */
  get mean() {
    const c = this.amplitudes;
    return [0, 1, 2].map((axis) => PAIRS.reduce((s, { i, j, r }) => {
      const [re, im] = [c[i][0] * c[j][0] + c[i][1] * c[j][1], c[i][0] * c[j][1] - c[i][1] * c[j][0]];
      return s + 2 * (re * r[axis].re - im * r[axis].im);
    }, 0));
  }
  /** The same facts, by the same names, as a frame of the demo has, so that the demo's own words fit. */
  frame() {
    const { used, total, sizes, bound, beat } = this;
    const share = (i) => (total > LEAST ? (sizes[i] / total) ** 2 : 0);
    const levels = used.map((n) => ({ n, energy: atom.energy(n) * units.energy, share: STATES.reduce((s, [m], i) => s + (m === n ? share(i) : 0), 0) }));
    return {
      levels, beat, mean: this.mean, reach: bound, used: sizes.filter((v) => v > LEAST).length, shares: KEYS.map((_, i) => share(i)),
      turn: STATES.reduce((s, [, , m], i) => s + share(i) * m, 0),
    };
  }
}
