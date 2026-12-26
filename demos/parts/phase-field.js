// An electron as a wave on a table, and a copy of it whose phases somebody has turned, all alike or at each place by an angle of its own. ħ = m = q = 1.
//
// The wave lives on the points of a square lattice and the field A on the links between them, as in lattice gauge theory: a hop along a link brings the phase e^(−iqA dx). Each hop is an
// exact turn of two points, so nothing is lost, and the two waves are worked out apart from each other. What a symmetry makes of each term of the Lagrangian is in phase-law.js.

import { Steps } from "./glide.js";
import { TERMS, changeOf } from "./phase-law.js";

const { PI, abs, cos, cosh, exp, max, min, sin, sinh, sqrt } = Math;

export const N = 60;
export const SIZE = 6; // half the table's side, in metres
const D = (2 * SIZE) / N;
export const at = (i) => (i - (N - 1) / 2) * D;
const HOP = 1 / (2 * D * D);
export const TRAP = 0.8; // radians a second
const STEP = 1 / 120;
const RAMP = 0.8;
const [KEEP, EVERY] = [16, 6];
const smooth = (v) => (v <= 0 ? 0 : v >= 1 ? 1 : v * v * (3 - 2 * v));
const FLOOR = Float64Array.from({ length: N * N }, (_, q) => 0.5 * TRAP ** 2 * (at(q % N) ** 2 + at((q / N) | 0) ** 2)); // rows of constant y
/** The largest slope of an angle that a lattice this fine follows well, in radians a metre. */
const STEEP = 5;

/** The bonds of one of the four sets that share no point: along x or y, from even points or from odd ones. */
const SETS = [0, 1, 2, 3].map((k) => {
  const [along, odd] = [k >> 1, k & 1];
  const out = [];
  for (let j = 0; j < N; j++) for (let i = 0; i < N; i++) if ((along ? j : i) % 2 === odd && (along ? j : i) < N - 1) out.push(j * N + i);
  return { from: Int32Array.from(out), by: along ? N : 1, along };
});

let kept = { h: 0, pairs: -1 };
/** What a stretch of time does at each point by itself. The same for both waves and, most of the time, for every step. */
function still(h, pairs) {
  if (kept.h === h && kept.pairs === pairs) return kept;
  const [c, s, d] = [0, 1, 2].map(() => new Float64Array(N * N));
  for (let q = 0; q < N * N; q++) {
    const v = FLOOR[q];
    const w2 = v * v - pairs * pairs;
    const w = sqrt(abs(w2));
    const slow = w ? (w2 > 0 ? sin(w * h) : sinh(w * h)) / w : h;
    [c[q], s[q], d[q]] = [w2 > 0 ? cos(w * h) : cosh(w * h), (v - pairs) * slow, (v + pairs) * slow];
  }
  return (kept = { h, pairs, c, s, d });
}

class Wave {
  constructor() {
    this.re = new Float64Array(N * N);
    this.im = new Float64Array(N * N);
    this.links = null;
  }
  /** The field on the links: `angle(q, p, along)` is q ∫A dl from point q to its neighbour p. */
  field(angle) {
    this.links = angle && SETS.map(({ from, by, along }) => {
      const out = new Float64Array(2 * from.length);
      from.forEach((q, k) => {
        const a = angle(q, q + by, along);
        [out[2 * k], out[2 * k + 1]] = [cos(a), -sin(a)];
      });
      return out;
    });
  }
  #hop(k, h) {
    const { re, im, links } = this;
    const { from, by } = SETS[k];
    // With the ½ψ of the second difference in it, two points that agree stay as they are: (1 ± e^(−2iφ)) / 2
    const [e, f] = [cos(2 * HOP * h), -sin(2 * HOP * h)];
    const [c, d, s, r] = [(1 + e) / 2, f / 2, (1 - e) / 2, -f / 2];
    const u = links?.[k];
    for (let b = 0; b < from.length; b++) { // no lists in here: this runs some ten million times a second
      const q = from[b];
      const p = q + by;
      const x = u ? u[2 * b] : 1;
      const y = u ? u[2 * b + 1] : 0;
      const a0 = re[q], a1 = im[q], b0 = re[p], b1 = im[p];
      const v0 = x * b0 - y * b1, v1 = x * b1 + y * b0; // the neighbour, brought here along the link
      const w0 = x * a0 + y * a1, w1 = x * a1 - y * a0;
      re[q] = c * a0 - d * a1 + s * v0 - r * v1;
      im[q] = c * a1 + d * a0 + s * v1 + r * v0;
      re[p] = c * b0 - d * b1 + s * w0 - r * w1;
      im[p] = c * b1 + d * b0 + s * w1 + r * w0;
    }
  }
  /** dψ/dt = −i(Vψ + Δψ*) at each point, exactly. */
  #stay(h, pairs) {
    const { re, im } = this;
    const { c, s, d } = still(h, pairs);
    for (let q = 0; q < N * N; q++) {
      const a = re[q], b = im[q];
      re[q] = c[q] * a + s[q] * b;
      im[q] = c[q] * b - d[q] * a;
    }
  }
  step(h, pairs) {
    this.#stay(h / 2, pairs);
    for (const k of [0, 1, 2]) this.#hop(k, h / 2);
    this.#hop(3, h);
    for (const k of [2, 1, 0]) this.#hop(k, h / 2);
    this.#stay(h / 2, pairs);
  }
}

const HILL = 1.1; // metres: how wide a finger turns the phases
/** The hills of the angle that a copy starts with. */
const FIRST = [{ x: -1.3, y: 1.1, a: 2.4 }, { x: 1.4, y: -0.6, a: -2.4 }];

export class Phases {
  t = 0;
  #n = 0;
  #steps = new Steps(STEP);
  constructor(params) {
    this.params = params;
    this.from = this.to = this.#pairs(params);
    this.changed = -Infinity;
    this.hills = FIRST.map((it) => ({ ...it }));
    this.mine = new Wave();
    const s2 = 1 / (4 * (1 / (2 * TRAP)));
    let all = 0;
    for (let q = 0; q < N * N; q++) { // it keeps its shape and goes round in the bowl
      const [x, y] = [at(q % N), at((q / N) | 0)];
      const g = exp(-s2 * ((x + 2.1 * params.throw) ** 2 + y * y));
      const k = 1.25 * params.throw * y;
      [this.mine.re[q], this.mine.im[q]] = [g * cos(k), g * sin(k)];
      all += g * g;
    }
    for (const v of [this.mine.re, this.mine.im]) for (let q = 0; q < N * N; q++) v[q] /= sqrt(all);
    this.seen = this.#look(-Infinity);
    this.#copy();
    this.past = [];
    this.#note();
  }
  get #local() {
    return this.params.chapter === "local";
  }
  #pairs({ chapter, pairs }) {
    return chapter === "phase" ? pairs : 0;
  }
  get field() {
    return this.#local && this.params.photon === "on";
  }
  get #swirl() {
    return this.field ? this.params.swirl : 0;
  }
  #angles() {
    const { turn, twist } = this.params;
    const out = new Float64Array(N * N);
    if (!this.#local) return out.fill((turn * PI) / 180);
    for (const { x, y, a } of this.hills) {
      const [gx, gy] = [0, 1].map((k) => Float64Array.from({ length: N }, (_, i) => exp(-((at(i) - (k ? y : x)) ** 2) / (HILL * HILL))));
      for (let q = 0; q < N * N; q++) out[q] += twist * a * gx[q % N] * gy[(q / N) | 0];
    }
    return out;
  }
  /** The field on the links of both waves: a swirl of its own is there for both, and what goes along with the turned phases only for the copy. */
  #fields() {
    const b = this.#swirl;
    const own = (q, p, along) => 0.5 * b * D * (along ? at(q % N) : -at((q / N) | 0));
    this.mine.field(b ? own : null);
    this.other.field(this.field ? (q, p, along) => own(q, p, along) + this.angle[p] - this.angle[q] : null);
  }
  /** The copy anew: the wave as it is now, with its phases turned. */
  #copy() {
    this.other = new Wave();
    this.angle = this.#angles();
    this.#turn(this.mine, this.angle);
    this.copied = this.t;
    this.#fields();
  }
  #turn({ re, im }, by) {
    for (let q = 0; q < N * N; q++) {
      const [c, s] = [cos(by[q]), sin(by[q])];
      [this.other.re[q], this.other.im[q]] = [re[q] * c - im[q] * s, re[q] * s + im[q] * c];
    }
  }
  again() {
    this.hills = FIRST.map((it) => ({ ...it }));
    this.#copy();
  }
  /** Turns the copy's phases by `a` radians more round a place, or all of them, while it runs. If there is a field, it goes along. */
  twist(x, y, a) {
    const was = this.angle;
    const near = this.hills.find((it) => (it.x - x) ** 2 + (it.y - y) ** 2 < 0.3);
    if (near) near.a = min(max(near.a + a, -STEEP), STEEP);
    else this.hills = [...this.hills.slice(-7), { x, y, a }];
    this.angle = this.#angles();
    this.#turn(this.other, this.angle.map((v, q) => v - was[q]));
    this.#fields();
  }
  #now(t = this.t) {
    return this.from + (this.to - this.from) * smooth((t - this.changed) / RAMP);
  }
  advance(by) {
    const to = this.#n + this.#steps.due(by);
    while (this.#n < to) {
      const pairs = this.#now(this.t + STEP / 2);
      this.mine.step(STEP, pairs);
      this.other.step(STEP, pairs);
      this.t = ++this.#n * STEP;
      if (this.#n % EVERY === 0) this.#note();
    }
  }
  measure() {
    const pairs = this.#now();
    const [a, b] = [this.mine, this.other];
    let [n, m, off, rate, lean] = [0, 0, 0, 0, 0];
    for (let q = 0; q < N * N; q++) {
      const [p, r] = [a.re[q] ** 2 + a.im[q] ** 2, b.re[q] ** 2 + b.im[q] ** 2];
      n += p;
      m += r;
      off += abs(p - r);
      rate -= 4 * pairs * a.re[q] * a.im[q];
    }
    if (this.#local) for (const { from, by } of SETS) for (const q of from) lean += (this.angle[q + by] - this.angle[q]) * 2 * HOP * (a.re[q] * a.im[q + by] - a.im[q] * a.re[q + by]);
    return { number: n, copy: m, apart: off / (n + m), rate: this.#local ? lean : rate };
  }
  #note() {
    const { number, copy, apart } = this.measure();
    this.past.push([this.t, this.#local ? apart : number, copy]);
    if (this.past.length > KEEP / STEP / EVERY + 1) this.past.shift();
  }
  #look(when) {
    const { params: { chapter }, to, seen, field } = this;
    const which = chapter === "local" ? "each" : "all";
    const there = { time: true, motion: true, floor: true, pairs: to > 0 };
    const since = (was, is) => (was?.is === is ? was : { is, at: when });
    const out = { terms: {}, parts: {}, field: since(seen?.field, field) };
    let kept = true;
    for (const id of TERMS) {
      const { parts, sum } = changeOf(which, id, field);
      out.terms[id] = since(seen?.terms[id], there[id]);
      out.parts[id] = since(seen?.parts[id], !there[id] ? "none" : sum.length ? "breaks" : parts.length ? "cancels" : "still");
      if (there[id] && sum.length) kept = false;
    }
    out.kept = since(seen?.kept, kept);
    return out;
  }
  set(params, changed) {
    if (params.chapter !== this.params.chapter || params.throw !== this.params.throw) return false;
    this.params = params;
    const fresh = this.t === 0;
    const next = this.#pairs(params);
    if (next !== this.to) {
      this.from = fresh ? next : this.#now();
      this.to = next;
      this.changed = fresh ? -Infinity : this.t;
    }
    this.seen = this.#look(fresh ? -Infinity : this.t);
    const own = changed.filter((name) => ["pairs", "photon", "swirl", "turn", "twist"].includes(name));
    if (own.length) this.#copy();
    if (fresh) {
      this.past = [];
      this.#note();
    }
    return true;
  }
  frame() {
    const { mine, other, t, seen, changed, params: { chapter } } = this;
    const waves = [mine.re, mine.im, other.re, other.im].map((v) => Float32Array.from(v));
    const history = Float64Array.from(this.past.flat());
    return {
      chapter, t, seen, changed, ramp: RAMP, copied: this.copied, ...this.measure(), waves, angle: Float32Array.from(this.angle), field: this.field, swirl: this.#swirl, history, spare: [history, ...waves],
    };
  }
}
