// A particle that comes in two or three kinds, and a copy in which somebody has turned the kinds into each other, by another turn at each place. ħ = m = g = 1.
//
// Two kinds: the electron and its neutrino, as the weak force sees them. Three: the colours of a quark. At each place of a table the particle is a list of two or three numbers ψ, and a
// turn is a matrix U of SU(2) or SU(3). The field that can make up for the turns lives on the links between the places, a matrix each, as in lattice gauge theory. Each hop is an exact
// turn of two points. The copy is worked out by itself, with its own field, and `apart` says how much of it is no longer the turned particle.

import { pixels, polyline } from "../kit/draw.js";
import { level } from "../kit/plain.js";
import { linear } from "../kit/style.js";
import { Steps, chart, linesOf, since, words } from "./glide.js";
import { drawSheet, say } from "./law-sheet.js";
import { lay } from "./pair-view.js";
import { within } from "./steps.js";

const { cos, exp, hypot, min, max, round, sin, sqrt } = Math;
export const N = 40;
export const SIZE = 6;
const D = (2 * SIZE) / N;
export const at = (i) => (i - (N - 1) / 2) * D;
const HOP = 1 / (2 * D * D);
const TRAP = 0.8;
const STEP = 1 / 60;
const RAMP = 0.8;
const [KEEP, EVERY] = [16, 3];
const FLOOR = Float64Array.from({ length: N * N }, (_, q) => 0.5 * TRAP ** 2 * (at(q % N) ** 2 + at((q / N) | 0) ** 2));
const SETS = [0, 1, 2, 3].map((k) => {
  const [along, odd] = [k >> 1, k & 1];
  const from = [];
  for (let j = 0; j < N; j++) for (let i = 0; i < N; i++) if ((along ? j : i) % 2 === odd && (along ? j : i) < N - 1) from.push(j * N + i);
  return { from: Int32Array.from(from), by: along ? N : 1 };
});
export const KINDS = { weak: 2, colour: 3 };

// --- matrices, as n × n pairs of numbers, one after the other ---------------------------------------------------------------------
/** out = a b, or a b† with `dagger`. */
function times(n, a, i, b, j, out, k, dagger = false) {
  for (let r = 0; r < n; r++) for (let s = 0; s < n; s++) {
    let [x, y] = [0, 0];
    for (let m = 0; m < n; m++) {
      const p = i + 2 * (r * n + m);
      const q = j + 2 * (dagger ? s * n + m : m * n + s);
      const [u, v] = [b[q], dagger ? -b[q + 1] : b[q + 1]];
      x += a[p] * u - a[p + 1] * v;
      y += a[p] * v + a[p + 1] * u;
    }
    out[k + 2 * (r * n + s)] = x;
    out[k + 2 * (r * n + s) + 1] = y;
  }
}
/** exp(iH) for a Hermitian H: a few squarings of a short series. */
function turnOf(n, h, out, k) {
  const len = 2 * n * n;
  let big = 0;
  for (let i = 0; i < len; i++) big += h[i] * h[i];
  const halves = max(0, Math.ceil(Math.log2(sqrt(big) * 4 + 1e-12)));
  const s = 2 ** -halves;
  let sum = new Float64Array(len);
  let term = new Float64Array(len);
  const step = new Float64Array(len);
  for (let i = 0; i < len; i += 2) [step[i], step[i + 1]] = [-h[i + 1] * s, h[i] * s];
  for (let i = 0; i < n; i++) sum[2 * (i * n + i)] = term[2 * (i * n + i)] = 1;
  for (let m = 1; m < 10; m++) {
    const next = new Float64Array(len);
    times(n, term, 0, step, 0, next, 0);
    for (let i = 0; i < len; i++) sum[i] += next[i] /= m;
    term = next;
  }
  for (let m = 0; m < halves; m++) {
    const next = new Float64Array(len);
    times(n, sum, 0, sum, 0, next, 0);
    sum = next;
  }
  out.set(sum, k);
}
/** The ways to turn: for each pair of kinds two, and phases against each other. A name gives the numbers of the two kinds that it mixes. */
const MIXES = { colour: { rg: [0, 1], gb: [1, 2], br: [2, 0], phases: null }, weak: { swap: [0, 1], phases: null } };
/** Adds `a` times the turn called `mix` to H. `lean` picks one of the two ways to swap a pair. */
function addTurn(n, h, mix, a, lean) {
  if (!mix) {
    h[0] += a / 2;
    h[2 * (n * n - 1)] -= a / 2;
    return;
  }
  const [r, s] = mix;
  const [c, d] = [(a / 2) * cos(lean), (a / 2) * sin(lean)];
  h[2 * (r * n + s)] += c;
  h[2 * (r * n + s) + 1] -= d;
  h[2 * (s * n + r)] += c;
  h[2 * (s * n + r) + 1] += d;
}

class Wave {
  constructor(n) {
    this.n = n;
    this.v = new Float64Array(2 * n * N * N); // the kinds of one place side by side
    this.links = null; // for each set of bonds a matrix each: what it takes to bring the neighbour here
    this.turns = null; // the frame in which the masses are plain numbers, if it is not the usual one
  }
  #hop(k, h) {
    const { n, v, links } = this;
    const { from, by } = SETS[k];
    const [e, f] = [cos(2 * HOP * h), -sin(2 * HOP * h)];
    const [c, d, s, r] = [(1 + e) / 2, f / 2, (1 - e) / 2, -f / 2];
    const u = links?.[k];
    const w = 2 * n;
    const [a, b] = [HERE, THERE];
    for (let g = 0; g < from.length; g++) {
      const p = from[g] * w;
      const q = p + by * w;
      if (u) for (let i = 0; i < n; i++) {
        let a0 = 0, a1 = 0, b0 = 0, b1 = 0;
        for (let j = 0; j < n; j++) {
          const m = 2 * n * n * g;
          const x = u[m + 2 * (i * n + j)], y = u[m + 2 * (i * n + j) + 1];
          const x2 = u[m + 2 * (j * n + i)], y2 = -u[m + 2 * (j * n + i) + 1];
          const s0 = v[q + 2 * j], s1 = v[q + 2 * j + 1], t0 = v[p + 2 * j], t1 = v[p + 2 * j + 1];
          a0 += x * s0 - y * s1;
          a1 += x * s1 + y * s0;
          b0 += x2 * t0 - y2 * t1;
          b1 += x2 * t1 + y2 * t0;
        }
        a[2 * i] = a0;
        a[2 * i + 1] = a1;
        b[2 * i] = b0;
        b[2 * i + 1] = b1;
      } else for (let i = 0; i < w; i++) {
        a[i] = v[q + i];
        b[i] = v[p + i];
      }
      for (let i = 0; i < w; i += 2) {
        const p0 = v[p + i], p1 = v[p + i + 1], q0 = v[q + i], q1 = v[q + i + 1];
        v[p + i] = c * p0 - d * p1 + s * a[i] - r * a[i + 1];
        v[p + i + 1] = c * p1 + d * p0 + s * a[i + 1] + r * a[i];
        v[q + i] = c * q0 - d * q1 + s * b[i] - r * b[i + 1];
        v[q + i + 1] = c * q1 + d * q0 + s * b[i + 1] + r * b[i];
      }
    }
  }
  /** The floor, and what the kinds weigh: `split` is by how much the first is heavier than the last. */
  #stay(h, split) {
    const { n, v, turns } = this;
    for (let q = 0; q < N * N; q++) {
      const own = split && turns;
      if (own) act(n, turns, 2 * n * n * q, v, 2 * n * q, true);
      for (let i = 0; i < n; i++) {
        const angle = -(FLOOR[q] + (split ? split * (0.5 - i / (n - 1)) : 0)) * h;
        const c = cos(angle), s = sin(angle);
        const k = 2 * (n * q + i);
        const a = v[k], b = v[k + 1];
        v[k] = c * a - s * b;
        v[k + 1] = c * b + s * a;
      }
      if (own) act(n, turns, 2 * n * n * q, v, 2 * n * q, false);
    }
  }
  step(h, split) {
    this.#stay(h / 2, split);
    for (const k of [0, 1, 2]) this.#hop(k, h / 2);
    this.#hop(3, h);
    for (const k of [2, 1, 0]) this.#hop(k, h / 2);
    this.#stay(h / 2, split);
  }
}
const HERE = new Float64Array(6);
const THERE = new Float64Array(6);
/** v = U v at one place, or U† v. */
function act(n, u, i, v, j, dagger) {
  for (let r = 0; r < n; r++) {
    let [x, y] = [0, 0];
    for (let s = 0; s < n; s++) {
      const p = i + 2 * (dagger ? s * n + r : r * n + s);
      const [a, b] = [u[p], dagger ? -u[p + 1] : u[p + 1]];
      x += a * v[j + 2 * s] - b * v[j + 2 * s + 1];
      y += a * v[j + 2 * s + 1] + b * v[j + 2 * s];
    }
    HERE[2 * r] = x;
    HERE[2 * r + 1] = y;
  }
  for (let r = 0; r < 2 * n; r++) v[j + r] = HERE[r];
}

const HILL = 1.45;
const FIRST = {
  weak: [{ x: -1.4, y: 1.2, a: 2.6, mix: "swap", lean: 0 }, { x: 1.5, y: -0.5, a: -2.6, mix: "swap", lean: 1.2 }],
  colour: [{ x: -1.6, y: 1, a: 3.4, mix: "rg", lean: 0 }, { x: 1.5, y: 0.8, a: 3.2, mix: "br", lean: 0.7 }, { x: 0.4, y: -1.5, a: -3, mix: "gb", lean: 0.4 }],
};

/** The hills that a copy starts with: with one pair of colours picked, all of them mix that one. */
const first = ({ chapter, mix }) => FIRST[chapter].map((it) => ({ ...it, mix: chapter === "colour" && mix !== "all" ? mix : it.mix }));

export class Turned {
  t = 0;
  #n = 0;
  #steps = new Steps(STEP);
  constructor(params) {
    this.params = params;
    this.kind = params.chapter;
    this.n = KINDS[this.kind];
    this.changed = -Infinity;
    this.from = this.to = this.#split(params);
    this.hills = first(this.params);
    const { n } = this;
    this.mine = new Wave(n);
    let all = 0;
    for (let q = 0; q < N * N; q++) {
      const [x, y] = [at(q % N), at((q / N) | 0)];
      const g = exp(-0.5 * TRAP * ((x + 1.9) ** 2 + y * y));
      [this.mine.v[2 * n * q], this.mine.v[2 * n * q + 1]] = [g * cos(1.15 * y), g * sin(1.15 * y)];
      all += g * g;
    }
    for (let i = 0; i < this.mine.v.length; i++) this.mine.v[i] /= sqrt(all);
    this.seen = this.#look(-Infinity);
    this.#copy();
    this.past = [];
    this.#note();
  }
  #split({ chapter, masses }) {
    return chapter === "weak" ? masses : 0;
  }
  get field() {
    return this.params.carriers === "on";
  }
  get higgs() {
    return this.kind === "weak" && this.params.higgs === "on";
  }
  #matrices() {
    const { n, hills, params: { twist } } = this;
    const out = new Float64Array(2 * n * n * N * N);
    const h = new Float64Array(2 * n * n);
    for (let q = 0; q < N * N; q++) {
      h.fill(0);
      const [x, y] = [at(q % N), at((q / N) | 0)];
      for (const hill of hills) addTurn(n, h, MIXES[this.kind][hill.mix], twist * hill.a * exp(-((x - hill.x) ** 2 + (y - hill.y) ** 2) / (HILL * HILL)), hill.lean);
      turnOf(n, h, out, 2 * n * n * q);
    }
    return out;
  }
  #fields() {
    const { n, turns, other } = this;
    const m = 2 * n * n;
    other.links = this.field ? SETS.map(({ from, by }) => {
      const out = new Float64Array(m * from.length);
      from.forEach((q, k) => times(n, turns, m * q, turns, m * (q + by), out, m * k, true));
      return out;
    }) : null;
    other.turns = this.higgs ? turns : null;
  }
  #copy() {
    const { n } = this;
    this.other = new Wave(n);
    this.turns = this.#matrices();
    this.other.v.set(this.mine.v);
    for (let q = 0; q < N * N; q++) act(n, this.turns, 2 * n * n * q, this.other.v, 2 * n * q, false);
    this.copied = this.t;
    this.#fields();
  }
  again() {
    this.hills = first(this.params);
    this.#copy();
  }
  /** A finger turns the copy's kinds at a place, while it runs. If there is a field, it goes along. */
  twist(x, y, a) {
    const mix = this.kind === "weak" ? "swap" : this.params.mix === "all" ? "rg" : this.params.mix;
    const near = this.hills.find((it) => it.mix === mix && hypot(it.x - x, it.y - y) < 0.6);
    if (near) near.a = min(max(near.a + a, -4.5), 4.5);
    else this.hills = [...this.hills.slice(-7), { x, y, a, mix, lean: 0.5 }];
    const { n, turns: was, other } = this;
    this.turns = this.#matrices();
    for (let q = 0; q < N * N; q++) {
      act(n, was, 2 * n * n * q, other.v, 2 * n * q, true);
      act(n, this.turns, 2 * n * n * q, other.v, 2 * n * q, false);
    }
    this.#fields();
  }
  #now(t = this.t) {
    const u = min(max((t - this.changed) / RAMP, 0), 1);
    return this.from + (this.to - this.from) * u * u * (3 - 2 * u);
  }
  advance(by) {
    const to = this.#n + this.#steps.due(by);
    while (this.#n < to) {
      const split = this.#now(this.t + STEP / 2);
      this.mine.step(STEP, split);
      this.other.step(STEP, split);
      this.t = ++this.#n * STEP;
      if (this.#n % EVERY === 0) this.#note();
    }
  }
  measure() {
    const { n, mine, other, turns } = this;
    const [here, theirs, inside] = [new Float64Array(n), new Float64Array(n), new Float64Array(2 * n)];
    let [re, im, one, two] = [0, 0, 0, 0];
    for (let q = 0; q < N * N; q++) {
      for (let i = 0; i < 2 * n; i++) inside[i] = mine.v[2 * n * q + i];
      act(n, turns, 2 * n * n * q, inside, 0, false);
      for (let i = 0; i < n; i++) {
        const k = 2 * (n * q + i);
        const [a, b, c, d] = [inside[2 * i], inside[2 * i + 1], other.v[k], other.v[k + 1]];
        re += a * c + b * d;
        im += a * d - b * c;
        const [p, r] = [mine.v[k] ** 2 + mine.v[k + 1] ** 2, c * c + d * d];
        here[i] += p;
        theirs[i] += r;
        one += p;
        two += r;
      }
    }
    return { number: one, copy: two, apart: max(0, 1 - (re * re + im * im) / (one * two)), here: [...here], theirs: [...theirs] };
  }
  #note() {
    const { apart, theirs } = this.measure();
    this.past.push([this.t, apart, theirs[0], theirs[1], theirs[2] ?? 0]);
    if (this.past.length > KEEP / STEP / EVERY + 1) this.past.shift();
  }
  #look(when) {
    const { seen, field, higgs, to } = this;
    const split = to > 0;
    return {
      field: since(seen?.field, field, when), masses: since(seen?.masses, split, when), higgs: since(seen?.higgs, higgs, when), kept: since(seen?.kept, field && (!split || higgs), when),
    };
  }
  set(params, changed) {
    if (params.chapter !== this.params.chapter) return false;
    this.params = params;
    const fresh = this.t === 0;
    const next = this.#split(params);
    if (next !== this.to) {
      this.from = fresh ? next : this.#now();
      this.to = next;
      this.changed = fresh ? -Infinity : this.t;
    }
    this.seen = this.#look(fresh ? -Infinity : this.t);
    if (changed.includes("mix")) this.hills = first(params);
    if (changed.some((name) => ["mix", "masses", "carriers", "higgs", "twist"].includes(name))) this.#copy();
    if (fresh) {
      this.past = [];
      this.#note();
    }
    return true;
  }
  /** What the field on the links is made of, here and there: for each place its two parts along x and y, and the two kinds that it changes into each other most. */
  #carriers() {
    const { n, other: { links } } = this;
    if (!links) return new Float32Array(0);
    const out = [];
    const index = (this.index ??= SETS.map(({ from }) => new Map([...from].map((q, k) => [q, k]))));
    const m = 2 * n * n;
    for (let j = 3; j < N - 2; j += 4) for (let i = 3; i < N - 2; i += 4) {
      const q = j * N + i;
      const find = (along) => {
        const k = 2 * along + ((along ? j : i) % 2);
        const g = index[k].get(q);
        return (r, s) => { // A = (W − W†) / 2iD
          const [a, b] = [m * g + 2 * (r * n + s), m * g + 2 * (s * n + r)];
          return [(links[k][a + 1] + links[k][b + 1]) / (2 * D), -(links[k][a] - links[k][b]) / (2 * D)];
        };
      };
      const [ax, ay] = [find(0), find(1)];
      let [best, sum] = [[0, 0, 0], 0];
      for (let r = 0; r < n; r++) for (let s = r; s < n; s++) {
        const size = (r === s ? 0.5 : 1) * (hypot(...ax(r, s)) ** 2 + hypot(...ay(r, s)) ** 2);
        sum += size;
        if (size > best[0]) best = [size, r, s];
      }
      const [u, v] = [ax(best[1], best[2]), ay(best[1], best[2])];
      const back = u[0] * v[0] + u[1] * v[1] < 0 ? -1 : 1;
      if (sum > 0.01) out.push(at(i), at(j), hypot(...u), back * hypot(...v), best[1], best[2]);
    }
    return Float32Array.from(out);
  }
  frame() {
    const { t, seen, changed, kind, n, copied } = this;
    const waves = [this.mine.v, this.other.v].map((v) => Float32Array.from(v));
    const history = Float64Array.from(this.past.flat());
    const carriers = this.#carriers();
    return { chapter: kind, n, t, seen, changed, copied, ...this.measure(), waves, carriers, field: this.field, higgs: this.higgs, history, spare: [history, ...waves, carriers] };
  }
}

// --- the picture -----------------------------------------------------------------------------------------------------------------
const SHOWN = 4.4; // metres from the middle to each edge
/** The colours of the kinds. For quarks they are the names of the charges, and mix as light does: as much of each makes white. */
export const huesOf = (theme, kind) => (kind === "colour" ? theme.colours : [theme.carriers[0], theme.carriers[2]]);
export const NAMES = { weak: ["electron", "neutrino"], colour: ["red", "green", "blue"] };

/** The particle on its table: how bright says how much of it is there, and the colour which kind. */
export function particle(c, [x, y, s], theme, { chapter, n }, v, { keep, carriers = null }) {
  const light = huesOf(theme, chapter).map(linear);
  const strength = theme.light ? 0.88 : 1;
  const [from, to] = [(N * (1 - SHOWN / SIZE)) / 2, (N * (1 + SHOWN / SIZE)) / 2];
  const M = 88;
  const p = new Float64Array(n * N * N);
  for (let q = 0; q < n * N * N; q++) p[q] = v[2 * q] ** 2 + v[2 * q + 1] ** 2;
  pixels(c, {
    width: M, height: M, at: [x, y, s, s], keep,
    fill: (out) => {
      for (let j = 0, o = 0; j < M; j++) for (let i = 0; i < M; i++, o += 4) {
        const [u, w] = [from + ((i + 0.5) / M) * (to - from) - 0.5, to - ((j + 0.5) / M) * (to - from) - 0.5];
        const [a, b] = [Math.floor(u), Math.floor(w)];
        const [f, g] = [u - a, w - b];
        const k = n * (b * N + a);
        let all = 0;
        for (let m = 0; m < n; m++) {
          const it = (p[k + m] * (1 - f) + p[k + n + m] * f) * (1 - g) + (p[k + n * N + m] * (1 - f) + p[k + n * N + n + m] * f) * g;
          HERE[m] = it;
          all += it;
        }
        const shown = 1 - exp(-(theme.light ? 7 : 4.6) * sqrt(all));
        for (let e = 0; e < 3; e++) {
          let sum = 0;
          for (let m = 0; m < n; m++) sum += HERE[m] * light[m][e];
          out[o + e] = level((1 - shown) * theme.ground[e] + (all ? sum / all : 0) * strength * shown);
        }
        out[o + 3] = 255;
      }
    },
  });
  polyline(c, [[x, y], [x + s, y], [x + s, y + s], [x, y + s], [x, y]], theme.rule, 1);
  if (!carriers) return;
  // The carriers: two strokes side by side, one in the colour that goes and one in the colour that comes
  const hues = huesOf(theme, chapter);
  for (let k = 0; k < carriers.length; k += 6) {
    const [u, w, ax, ay, r, q] = carriers.subarray(k, k + 6);
    const size = hypot(ax, ay);
    if (Math.abs(u) > SHOWN - 0.2 || Math.abs(w) > SHOWN - 0.2 || size < 0.05) continue;
    const long = ((0.95 * s) / (2 * SHOWN)) * (1 - exp(-size / 0.8));
    const [dx, dy] = [(ax / size) * long, (-ay / size) * long];
    const [px, py] = [x + s * (0.5 + u / (2 * SHOWN)), y + s * (0.5 - w / (2 * SHOWN))];
    const wide = max(1.3, s / 170);
    const [nx, ny] = [(-dy / long) * wide * 0.62, (dx / long) * wide * 0.62];
    [[1, r], [-1, q]].forEach(([side, hue]) => polyline(c, [[px - dx / 2 + side * nx, py - dy / 2 + side * ny], [px + dx / 2 + side * nx, py + dy / 2 + side * ny]], hues[hue], wide));
  }
}

export function sheet(c, box, theme, frame) {
  const { seen, t, chapter } = frame;
  const ages = (it) => t - it.at;
  const field = seen.field.is;
  const come = min(max(ages(seen.field) / 0.9, 0), 1);
  const inside = field ? come * come * (3 - 2 * come) : 1 - min(1, 1.6 * come);
  const name = chapter === "weak" ? "W" : "G";
  const lean = { minus: false, words: say("∇θ·J"), lands: say("∫∇θ·J d²x") };
  const row = (id, i, it) => ({ id, i, called: id, minus: i > 0, pair: false, guilty: false, pieces: [], change: null, left: null, there: true, age: Infinity, since: Infinity, ...it });
  const columns = [
    row("time", 0, { words: say("iψ†ψ\u0307") }),
    row("motion", 1, {
      words: say(`|∇ψ{ − ig${name}ψ}|²/2m`, inside), guilty: !field, pair: field, change: lean, left: field ? lean : null, pieces: [lean, { ...lean, minus: true }], since: ages(seen.field),
    }),
    row("bowl", 2, { words: say("V|ψ|²") }),
  ];
  const { masses, higgs } = seen;
  if (chapter === "weak" && (masses.is || ages(masses) < 0.8)) {
    const change = { minus: true, words: say("½δ iψ†[σ_3, θ]ψ".replaceAll("[", "\u27e6").replaceAll("]", "\u27e7")), lands: say("½δ ∫iψ†\u27e6σ_3, θ\u27e7ψ d²x") };
    columns.push(row("masses", 3, {
      called: higgs.is ? "masses, by the Higgs" : "masses", words: higgs.is ? say("½ψ†Φψ") : say("½δ ψ†σ_3ψ"), guilty: !higgs.is, pair: higgs.is, change, left: higgs.is ? change : null, pieces: higgs.is ? [{ minus: false, words: say("w") }, { minus: true, words: say("w") }] : [],
      there: masses.is, age: ages(masses), since: Math.min(ages(masses), ages(higgs)),
    }));
  }
  const kept = seen.kept.is;
  drawSheet(c, box, theme, {
    columns, lit: [name, "Φ"], tint: theme.apart[2], rate: false, quantity: say("δℒ"), kept, age: ages(seen.kept),
    ask: chapter === "weak" ? "Turn electron into neutrino, at each place as far as you like: each term changes by" : "Turn the colours into each other, at each place in its own way: each term changes by",
    adds: "Added up, that is how much the Lagrangian notices",
    says: kept ? (masses.is ? "it notices nothing: W and Higgs go along" : `it notices nothing, because ${name} goes along`) : `${(100 * frame.apart).toFixed(0)}% of the copy has gone astray`,
    made: field ? say(`${name} → U${name}U† − i(∇U)U†/g,   [${chapter === "weak" ? "3 ways to turn: W⁺, W⁻, W³" : "8 ways to turn: 8 gluons"}]`) : say("ψ → Uψ,   U = [exp] iθ(x, y)"),
  });
}
export function draw(c, state) {
  const { frame, theme, keep } = state;
  const its = lay(state);
  sheet(c, its.law, theme, frame);
  const s = its.one[2];
  const size = its.line < 16 ? 10 : s < 210 ? 11 : 13;
  const [keeps, broke] = theme.apart;
  const weak = frame.chapter === "weak";
  words(c, weak ? "The electron" : "The quark", its.one[0], its.one[1] - 6, theme.ink, size);
  words(c, s < 210 ? "Its copy, turned" : weak ? "Its copy, partly a neutrino" : "Its copy, colours turned", its.two[0], its.two[1] - 6, theme.ink, size);
  const alike = frame.apart < 0.01;
  if (s > 170) words(c, alike ? "goes along" : `${round(100 * frame.apart)}% astray`, its.two[0] + s, its.two[1] - 6, alike ? keeps : broke, size, "right");
  particle(c, its.one, theme, frame, frame.waves[0], { keep: (keep.one ??= {}) });
  particle(c, its.two, theme, frame, frame.waves[1], { keep: (keep.two ??= {}), carriers: frame.field ? frame.carriers : null });
  if (state.hands && !keep.known && s > 170) {
    c.fillStyle = theme.sheer(0.6);
    c.fillRect(its.two[0] + 6, its.two[1] + s - 26, 150, 20);
    words(c, weak ? "Drag to turn the kinds" : "Drag to turn colours", its.two[0] + 12, its.two[1] + s - 12, theme.ink, 12);
  }
  course(c, its.chart, theme, frame);
}
/** What the copy is made of, over the last seconds, and how much of it has gone astray. */
export function course(c, box, theme, frame) {
  const { chapter, history, t, n, changed } = frame;
  const get = (i) => linesOf(history, 5, i, max(t - 14, frame.copied));
  const [keep, broke] = theme.apart;
  chart(c, box, theme, {
    title: ["What the copy is made of", "Made of", "Of it"], t, changed, least: 0.85, floor: 0,
    lines: [...NAMES[chapter].map((name, i) => ({ parts: get(2 + i), colour: huesOf(theme, chapter)[i], width: 2, name })), { parts: linesOf(history, 5, 1, t - 14), colour: frame.apart > 0.01 ? broke : keep, width: 1.8, dash: [4, 3], name: n > 2 && box[2] < 260 ? "astray" : "gone astray" }],
  });
}
export const hand = {
  down(p, state) {
    const { two } = lay(state);
    if (!within(two, p)) return false;
    state.keep.known = true;
    state.keep.turning = p;
    return true;
  },
  move(p, state, own) {
    const { keep } = state;
    if (!keep.turning) return false;
    const [x, y, s] = lay(state).two;
    own.act("twist", ((p.x - x) / s - 0.5) * 2 * SHOWN, (0.5 - (p.y - y) / s) * 2 * SHOWN, ((p.x - keep.turning.x - (p.y - keep.turning.y)) / s) * 6);
    keep.turning = p;
    own.play();
    return true;
  },
  up(p, { keep }) {
    keep.turning = null;
    return true;
  },
  cancel(p, { keep }) {
    keep.turning = null;
    return true;
  },
  key(name, { keep }, own) {
    const way = { ArrowRight: 1, ArrowUp: 1, ArrowLeft: -1, ArrowDown: -1 }[name];
    if (!way) return false;
    own.act("twist", 0, 0, 0.3 * way);
    keep.known = true;
    own.play();
    return true;
  },
};
