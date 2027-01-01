// What the perturbation theory lab works out, with no drawing: a system whose states are known, a change that is turned up, the levels and states of the two
// together, and what each order of the series in the strength makes of them. All of it is done in a table of the known states: H0 is a diagonal matrix of their
// energies and V one of integrals between them, so that the exact answer and every order start from the same numbers. docs/perturbation.md derives the series.

import { qm } from "../kit/qm.js";

const { PI, abs, exp, floor, max, min, round, sign, sin, sqrt } = Math;

/** Which systems there are, and which of them have a well to draw. */
export const WELLS = ["box", "oscillator"];
const REACH = 5; // the oscillator is drawn from −5 to 5, in √(ħ/mω)
const POINTS = 161; // places on a picture of a well
const FINE = 400; // and those that an integral is summed over
export const HANDLES = 41; // places that a change drawn by hand is given at, with straight lines between them
export const MOST = 30; // the highest order that is shown
const FAR = 40; // the orders from which it is told how far the series reaches
const LINES = 33; // strengths at which the exact lines of the chart are worked out
const DOTS = 129; // and those of the series
const SHOWN = 12; // states whose shares are shown
const BLOCK = 5; // rows of the matrix that is written out

/** How strong the change can get, in the unit of the system: enough to see the series fail, where it does. */
export function strongest({ system, change, change2, coupling, lean, far }) {
  const usual = {
    box: { tilt: 8, bump: 16, dip: 16, quartic: 60, drawn: 16 }[change],
    oscillator: { tilt: 1.5, bump: 5, dip: 5, quartic: 0.4, drawn: 5 }[change],
    square: { bump: 12, dip: 12, tilt: 12, saddle: 12 }[change2],
    two: min(1.8 / sqrt(coupling * coupling * 4 + lean * lean), 8),
    matrix: 2,
  }[system];
  return usual * far;
}

/** A change drawn by hand, to begin with. */
export const sketch = () => Float64Array.from({ length: HANDLES }, (_, i) => 0.8 * sin((3 * PI * i) / (HANDLES - 1)) * (1 - (0.6 * i) / (HANDLES - 1)));
const between = (shape, u) => { // u from 0 to 1 along it, and its ends go on beyond
  const at = min(max(u, 0), 1) * (HANDLES - 1);
  const i = min(floor(at), HANDLES - 2);
  return shape[i] + (at - i) * (shape[i + 1] - shape[i]);
};

/** ∫ φ_a f φ_b over each pair of waves, sampled at places `dx` apart. */
function integrals(waves, f, dx) {
  const n = waves.length;
  const out = new Float64Array(n * n);
  for (let a = 0; a < n; a++) {
    const pushed = waves[a].map((v, i) => v * f[i] * dx);
    for (let b = a; b < n; b++) {
      let s = 0;
      for (let i = 0; i < pushed.length; i++) s += pushed[i] * waves[b][i];
      out[a * n + b] = out[b * n + a] = s;
    }
  }
  return out;
}
/** The middles of `count` pieces from a to b. */
const middles = (a, b, count) => Float64Array.from({ length: count }, (_, i) => a + ((i + 0.5) * (b - a)) / count);

const MASS = (PI * PI) / 2; // with ħ = 1 and a box of width 1 its levels are then n²
const hill = (x, at, width) => exp(-((x - at) ** 2) / (2 * width * width));
/** The change as a function of the place, in the box from 0 to 1 or beside the middle of the oscillator. Its size is 1, but for the powers of x of the oscillator. */
function changeOf({ system, change, place, width }, drawn) {
  const box = system === "box";
  const [at, wide] = box ? [(1 + place) / 2, width / 2] : [3 * place, 3 * width];
  return {
    tilt: box ? (x) => 2 * x - 1 : (x) => x,
    bump: (x) => hill(x, at, wide),
    dip: (x) => -hill(x, at, wide),
    quartic: box ? (x) => (2 * x - 1) ** 4 : (x) => x ** 4,
    drawn: (x) => between(drawn, box ? x : (x + REACH) / (2 * REACH)),
  }[change];
}

/** A well in one dimension: the lowest `n` states, their energies, and the change between them. */
function well(params, drawn, n) {
  const box = params.system === "box";
  const basis = box ? qm.wells.infinite({ L: 1, m: MASS }) : qm.wells.harmonic({ omega: 1 });
  const first = box ? 1 : 0;
  const f = changeOf(params, drawn);
  let V;
  if (!box && params.change === "quartic") { // from the ladder of the oscillator, without a grid
    const size = n + 4;
    const lower = qm.fock.lower(size).re;
    const x = Float64Array.from(lower, (v, q) => (v + lower[(q % size) * size + floor(q / size)]) / sqrt(2));
    const square = qm.matrix.multiply(x, x);
    V = qm.matrix.multiply(square, square).re.filter((_, q) => q % size < n && q < n * size);
  } else {
    const [a, b] = box ? [0, 1] : [-13, 13];
    const xs = middles(a, b, FINE);
    V = integrals(Array.from({ length: n }, (_, k) => basis.psi(k + first, xs)), xs.map(f), (b - a) / FINE);
  }
  const [low, high] = box ? [0, 1] : [-REACH, REACH];
  const x = Float64Array.from({ length: POINTS }, (_, i) => low + (i * (high - low)) / (POINTS - 1));
  return {
    e: Float64Array.from({ length: n }, (_, k) => basis.energy(k + first)), V, first, x,
    ground: x.map((u) => (box ? 0 : (u * u) / 2)), shape: x.map(f),
    waves: Array.from({ length: n }, (_, k) => Float32Array.from(basis.psi(k + first, x))),
    /** The same levels without the table of states: on two grids, by the three-point rule, whose error in the square of the distance between points cancels between them. */
    grid: (strength, count) => {
      const [rough, half] = [499, 999].map((points) => {
        const on = qm.Grid.dirichlet({ n: points, xMin: box ? 0 : -11, xMax: box ? 1 : 11 });
        return qm.solve1d.eigen({ V: on.x.map((u) => (box ? 0 : (u * u) / 2) + strength * f(u)), grid: on, count, m: box ? MASS : 1 }).energies;
      });
      return half.map((v, i) => (4 * v - rough[i]) / 3);
    },
  };
}

/** A square box, or one a little longer along y: products of two boxes' states, the `n` lowest of them. */
const PAIRS = 36; // states of a square in the table: more take too long to follow
const SIDE = 48; // places each way on its pictures
function square({ change2, place, placeY, width, stretch }, n) {
  const most = 12;
  const pairs = [];
  for (let a = 1; a <= most; a++) for (let b = 1; b <= most; b++) pairs.push({ a, b, energy: a * a + (b * b) / (stretch * stretch) });
  pairs.sort((p, q) => p.energy - q.energy || p.a - q.a);
  const used = pairs.slice(0, n);
  const xs = middles(0, 1, 200);
  const one = qm.wells.infinite({ L: 1 });
  const waves = Array.from({ length: most }, (_, k) => one.psi(k + 1, xs));
  const along = (f) => integrals(waves, xs.map(f), 1 / xs.length);
  const [f, g] = {
    bump: [(x) => hill(x, (1 + place) / 2, width / 2), (y) => hill(y, (1 + placeY) / 2, width / 2)],
    dip: [(x) => -hill(x, (1 + place) / 2, width / 2), (y) => hill(y, (1 + placeY) / 2, width / 2)],
    tilt: [(x) => 2 * x - 1, () => 1],
    saddle: [(x) => 2 * x - 1, (y) => 2 * y - 1],
  }[change2];
  const [F, G] = [along(f), along(g)];
  const V = new Float64Array(n * n);
  used.forEach((p, i) => used.forEach((q, j) => (V[i * n + j] = F[(p.a - 1) * most + q.a - 1] * G[(p.b - 1) * most + q.b - 1])));
  const seen = middles(0, 1, SIDE);
  const picture = Array.from({ length: most }, (_, k) => one.psi(k + 1, seen));
  return { e: Float64Array.from(used, ({ energy }) => energy), V, first: 1, pairs: used.map(({ a, b }) => [a, b]), picture };
}

/** The matrix that is typed in, as its levels and what is between them. */
export const cells = (size) => Array.from({ length: size }, (_, i) => Array.from({ length: size - i }, (_, k) => [i + 1, i + k + 1])).flat();
function typed(params) {
  const n = params.system === "two" ? 2 : params.size;
  const e = Float64Array.from({ length: n }, (_, i) => (params.system === "two" ? i : params[`e${i + 1}`]));
  const V = new Float64Array(n * n);
  if (params.system === "two") V.set([0, params.coupling, params.coupling, params.lean]);
  else for (const [i, j] of cells(n)) V[(i - 1) * n + j - 1] = V[(j - 1) * n + i - 1] = params[`v${i}${j}`];
  // In the order of their energies, so that a level's number is its place there too.
  const order = Array.from(e, (_, i) => i).sort((a, b) => e[a] - e[b] || a - b);
  return { e: Float64Array.from(order, (i) => e[i]), V: Float64Array.from(V, (_, q) => V[order[floor(q / n)] * n + order[q % n]]), first: 1, order };
}

/** How many levels there are to choose from. */
export const levelsOf = ({ system, size }) => (system === "two" ? 2 : system === "matrix" ? size : 8);

export class Perturbed {
  t = 0;
  drawn = sketch();
  past = []; // the drawings before each stroke
  own = false; // whether a hand has drawn
  #back = false; // the strength is on its way down
  constructor(params) {
    this.set(params);
  }
  set(params, changed = null) {
    const was = this.params;
    this.params = params;
    const only = (...names) => changed && was && changed.every((name) => names.includes(name));
    if (only("order")) this.#sum();
    else if (only("level", "within", "order")) this.#expand();
    else this.#build();
    this.seek(this.t);
    return true;
  }
  get most() {
    return strongest(this.params);
  }
  /** H0 + strength·V as a flat matrix. */
  #matrix(strength) {
    const { e, V, n } = this;
    const out = V.map((v) => strength * v);
    for (let i = 0; i < n; i++) out[i * (n + 1)] += e[i];
    return out;
  }
  #build() {
    const { params } = this;
    const { system, change, states } = params;
    const made = system === "square" ? square(params, PAIRS) : WELLS.includes(system) ? well(params, this.drawn, change === "quartic" && system === "oscillator" ? max(states, 72) : states) : typed(params);
    Object.assign(this, { it: made, e: made.e, V: made.V, n: made.e.length });
    // The exact lines. In a well no two levels ever meet, so they stay in order; elsewhere they can cross, and are followed through.
    const strengths = Float64Array.from({ length: LINES }, (_, i) => (i * this.most) / (LINES - 1));
    const H = (s) => this.#matrix(s);
    const values = WELLS.includes(system) ? Array.from(strengths, (s) => qm.matrix.eigh(H(s)).values) : qm.levels.follow({ H, values: strengths }).values;
    Object.assign(this, { strengths, exact: values });
    // The levels of a grid, or of a larger table of states, where the change is strongest.
    this.other = made.grid ? made.grid(this.most, levelsOf(params)) : system === "square" ? this.#larger() : null;
    this.#expand();
  }
  #larger() {
    const { e, V } = square(this.params, 90);
    return qm.matrix.eigh(V.map((v, q) => this.most * v + (q % 91 === 0 ? e[q / 91] : 0))).values;
  }
  #expand() {
    const { params, e, V, n } = this;
    const at = min(params.level, levelsOf(params)) - 1;
    const H0 = this.#matrix(0);
    this.at = at;
    const within = params.within;
    this.series = qm.perturb.expand(H0, V, { level: at, order: MOST, within });
    const group = this.series.levels;
    this.group = group;
    const last = this.exact.at(-1);
    this.checked = this.other && max(...group.map((g) => {
      const place = last.reduce((k, v) => k + (v < last[g]), 0);
      return place < this.other.length ? abs(this.other[place] - last[g]) : 0;
    }));
    this.reach = this.#reaches(params.system === "oscillator" && params.change === "quartic" ? this.series : qm.perturb.expand(H0, V, { level: at, order: FAR, within }));
    // How far the nearest level outside the group is or, with none outside, how far apart those inside are.
    const others = e.filter((_, i) => !group.includes(i));
    this.next = others.length ? min(...Array.from(others, (v) => min(...group.map((g) => abs(v - e[g]))))) : max(...e) - min(...e) || 1;
    this.mixing = group.length === 1 ? qm.perturb.mixing(H0, V, { level: at }) : null;
    this.near = n > 1 && group.length === 1 ? this.next : 0;
    this.#sum();
  }
  /** Where the series stops working: `kind`, the radius, and the angles of the strengths that stop it. For one level it meets another there. */
  #reaches(series) {
    const { system, change } = this.params;
    const size = series.levels.length;
    if (system === "oscillator" && change === "quartic") return { kind: "never", radius: 0, angles: [], error: 0 };
    if (size === this.n) return { kind: "always", radius: null, angles: [], error: 0 }; // nothing is left out: the first order is exact
    if (system === "oscillator" && change === "tilt" && size === 1) return { kind: "always", radius: null, angles: [], error: 0 };
    if (system === "two") { // where its levels meet, exactly
      const { coupling: v, lean: b } = this.params;
      if (!v) return { kind: "always", radius: null, angles: [], error: 0 };
      const angle = Math.atan2(2 * abs(v), -b);
      return { kind: "exact", radius: 1 / sqrt(b * b + 4 * v * v), angles: [angle, -angle], error: 0 };
    }
    // Levels taken together: in the sum of their energies what stops one can cancel what stops another, so go by each entry of their matrix.
    const entries = Array.from({ length: size * size }, (_, q) => q).filter((q) => q % size >= floor(q / size)).map((q) => series.h.map(({ re }) => re[q]));
    const top = entries[0].map((_, k) => max(...entries.map((c) => abs(c[k]))));
    const scale = max(...top.map((v, k) => v * this.most ** k).slice(1, 9), 1e-300);
    if (top.slice(9).every((v, k) => v * this.most ** (k + 9) < 1e-10 * scale)) return { kind: "always", radius: null, angles: [], error: 0 };
    // An entry that is nothing beside the others in the highest orders is rounding, or reaches further.
    const reaches = entries.filter((c) => c.slice(-9).some((v, k) => abs(v) > 1e-6 * top[top.length - 9 + k])).map((c) => {
      const small = (odd) => c.every((v, k) => k % 2 === odd || abs(v) <= 1e-9 * top[k]);
      const [even, odd] = [small(0), small(1)];
      const list = even || odd ? c.map((v, k) => (k % 2 === (even ? 0 : 1) ? v : 0)) : c;
      const { radius, angle, error } = qm.perturb.radius(odd ? list.slice(1) : list); // a series of odd powers alone is the strength times one of even powers
      return { radius, error, angles: [angle, -angle, ...(even || odd ? [PI - angle, angle - PI] : [])] };
    });
    const { radius, angles, error } = reaches.reduce((least, one) => (one.radius < least.radius ? one : least));
    return { kind: "found", radius, angles: [...new Set(angles.map((a) => +a.toFixed(9)))], error };
  }
  /** The rows of the table around the group, as many as are written out: H0, V and the sum of the two at a strength. */
  #block(strength) {
    const { e, V, n, group } = this;
    const size = min(max(BLOCK, group.length), n);
    const from = max(0, min(group[0] - 1, n - size));
    const rows = Array.from({ length: size }, (_, i) => from + i);
    const part = (of) => Float64Array.from(rows.flatMap((i) => rows.map((j) => of(i, j))));
    return { rows, h0: part((i, j) => (i === j ? e[i] : 0)), V: part((i, j) => V[i * n + j]), h: part((i, j) => (i === j ? e[i] : 0) + strength * V[i * n + j]) };
  }
  /** The matrix whose eigenvalues are the energies of levels taken together, summed up to an order. */
  #effective(order, strength) {
    const { h } = this.series;
    const values = new Float64Array(this.group.length ** 2);
    for (let k = order; k >= 0; k--) values.forEach((v, q) => (values[q] = v * strength + h[k].re[q]));
    return { size: this.group.length, values };
  }
  /** The level's energies in the sums up to an order. */
  #upTo(order, strength) {
    const { series, group } = this;
    if (group.length > 1) return series.at(strength, { order }).values;
    let s = 0;
    for (let k = order; k >= 0; k--) s = s * strength + series.energies[k];
    return [s];
  }
  /** The curves of the orders 1, 2 and the highest shown. */
  #sum() {
    this.orders = [...new Set([1, 2, this.params.order])].filter((k) => k <= this.params.order);
    const dots = this.group.length > 1 ? LINES * 2 - 1 : DOTS;
    this.curves = this.orders.map((k) => Array.from({ length: dots }, (_, i) => Float64Array.from(this.#upTo(k, (this.most * i) / (dots - 1)))));
  }
  /** Whether there is a drawing by hand to lose, on the picture or in the undo. */
  get #held() {
    return this.own || this.past.length > 0;
  }
  /** A change that somebody drew is turned up and then down again. Starting anew at the end, as the show does, would lose the drawing. */
  advance(by) {
    if (!this.#held) return void this.seek(this.t + by);
    this.seek(max(this.t + (this.#back ? -by : by), 0));
    if (this.t > 0.999) this.#back = true;
    else if (this.t <= 0) this.#back = false;
  }
  seek(t) {
    this.t = this.#held ? min(t, 1 - 1e-9) : t; // right at the end the show starts anew
    this.strength = t * this.most;
  }
  /** The places in order, at one strength, of the lines that began as the group's. */
  #ranks() {
    const j = min(round((this.strength / (this.most || 1)) * (LINES - 1)), LINES - 1);
    const values = this.exact[j];
    const ranks = Array.from(values, (_, i) => i).sort((a, b) => values[a] - values[b]);
    // From the nearest strength on the chart to this one a pair can still cross, so go by the lines themselves.
    const { system } = this.params;
    if (WELLS.includes(system) || this.strength === this.strengths[j]) return this.group.map((g) => ranks.indexOf(g));
    const { values: [, here] } = qm.levels.follow({ H: (s) => this.#matrix(s), values: [this.strengths[j], this.strength] });
    const now = Array.from(here, (_, i) => i).sort((a, b) => here[a] - here[b]);
    return this.group.map((g) => now.indexOf(ranks.indexOf(g)));
  }
  // --- by hand ---
  /** The change becomes the one that is drawn, which starts as what it is now. */
  take() {
    const { system } = this.params;
    if (!WELLS.includes(system) || this.params.change === "drawn") return;
    const f = changeOf(this.params, this.drawn);
    this.own = true;
    this.drawn = Float64Array.from({ length: HANDLES }, (_, i) => {
      const u = i / (HANDLES - 1);
      return min(max(f(system === "box" ? u : REACH * (2 * u - 1)), -1), 1);
    });
  }
  draw(u0, v0, u1 = u0, v1 = v0) {
    if (!this.sketching) this.#keep();
    const [a, b] = [u0, u1].map((u) => round(min(max(u, 0), 1) * (HANDLES - 1)));
    for (let i = min(a, b); i <= max(a, b); i++) this.drawn[i] = min(max(a === b ? v1 : v0 + ((i - a) / (b - a)) * (v1 - v0), -1), 1);
    this.sketching = true;
  }
  #keep() {
    this.own = true;
    this.past.push(this.drawn.slice());
    if (this.past.length > 50) this.past.shift();
  }
  /** Takes the last stroke back. */
  undo() {
    if (!this.past.length) return;
    this.drawn = this.past.pop();
    this.own = true;
    this.settle();
  }
  /** Nothing drawn at all, to begin again from. */
  clear() {
    this.#keep();
    this.drawn = new Float64Array(HANDLES);
    this.settle();
  }
  /** From the start, with the drawing that shows first. One by hand goes into the undo. */
  afresh() {
    if (this.own) this.#keep();
    this.own = this.#back = false;
    this.drawn = sketch();
    this.settle();
    this.seek(0);
  }
  settle() {
    this.sketching = false;
    if (this.params.change === "drawn") this.set(this.params);
  }

  frame() {
    const { params, it, e, n, group, at, strength, series, orders } = this;
    const { values, vectors } = qm.matrix.eigh(this.#matrix(strength));
    const ranks = this.#ranks().sort((a, b) => a - b);
    const mine = group.indexOf(at);
    const energies = ranks.map((r) => values[r]);
    const column = (r) => Float64Array.from({ length: n }, (_, i) => vectors.re[i * n + r]);
    // A state with nothing in it is told by the order, up to its sign, which is that of the exact one.
    const exact = column(ranks[mine]);
    const lead = exact.reduce((best, v, i) => (abs(v) > abs(exact[best]) ? i : best), 0);
    const turned = (v) => {
      const s = sign(v.reduce((sum, c, i) => sum + c * exact[i], 0)) || 1;
      return v.map((c) => c * s);
    };
    const summed = (k, s = strength) => {
      const out = series.at(s, { order: k });
      return turned(Float64Array.from({ length: n }, (_, i) => out.vectors.re[i * group.length + mine]));
    };
    const best = params.order;
    const waves = { before: summed(1, 1e-7 * (this.most || 1)), first: summed(1), last: summed(best), exact };
    const errors = Float64Array.from({ length: MOST + 1 }, (_, k) => abs(this.#upTo(k, strength)[mine] - energies[mine]));
    const levels = levelsOf(params);
    const near = Array.from({ length: n }, (_, i) => i).filter((i) => i < max(levels, group.at(-1) + 2) && i >= group[0] - 2 && i <= group.at(-1) + 2);
    const share = (v) => waves[v].slice(0, SHOWN);
    const out = {
      t: this.t, strength, most: this.most, system: params.system, group, mine, at, first: it.first, e: e.slice(0, max(levels, SHOWN)), energy: energies[mine], energies, errors, orders,
      now: orders.map((k) => this.#upTo(k, strength)[mine]), 
      lines: near.map((i) => ({ level: i, own: group.includes(i), values: Float64Array.from(this.exact, (row) => row[i]) })), curves: this.curves,
      reach: this.reach, next: this.next, checked: this.checked, count: n, sketching: Boolean(this.sketching), strokes: this.past.length, blank: !this.drawn.some(Boolean), strong: lead !== at,
      shares: { before: share("before"), first: share("first"), last: share("last"), exact: share("exact") },
      mixing: this.mixing && {
        amplitudes: this.mixing.amplitudes.re.slice(0, SHOWN), parts: this.mixing.parts.slice(0, SHOWN), all: this.mixing.parts.reduce((s, v) => s + v, 0),
      },
      block: this.#block(strength),
      // What each order adds here. For levels taken together no single one has such a list: their matrix does.
      terms: group.length > 1 ? null : Float64Array.from(series.energies, (v, k) => v * strength ** k), effective: group.length > 1 ? this.#effective(best, strength) : null,
      coefficients: Float64Array.from(series.energies), pairs: it.pairs?.slice(0, max(levels, SHOWN)) ?? null, order: it.order ?? null,
      overlap: abs(waves.last.reduce((s, v, i) => s + v * exact[i], 0)) ** 2,
    };
    if (it.waves) {
      const add = (c) => Float32Array.from(it.x, (_, i) => c.reduce((s, v, k) => s + v * it.waves[k][i], 0));
      Object.assign(out, { x: it.x, ground: it.ground, shape: this.sketching ? it.x.map((_, i) => between(this.drawn, i / (POINTS - 1))) : it.shape });
      out.psi = Object.fromEntries(Object.entries(waves).map(([name, c]) => [name, add(c)]));
    } else if (it.picture) {
      out.side = SIDE;
      const map = (c) => {
        const psi = new Float32Array(SIDE * SIDE);
        it.pairs.forEach(([a, b], k) => {
          if (abs(c[k]) < 1e-4) return;
          for (let i = 0; i < SIDE; i++) for (let j = 0; j < SIDE; j++) psi[i * SIDE + j] += c[k] * it.picture[a - 1][i] * it.picture[b - 1][j];
        });
        return psi;
      };
      out.psi = Object.fromEntries(["before", "exact", "last"].map((name) => [name, map(waves[name])]));
    } else out.matrix = this.#matrix(strength);
    out.spare = [out.errors, ...Object.values(out.psi ?? {})];
    return out;
  }
}
