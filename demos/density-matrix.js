// A density matrix to pull at. Every entry off the diagonal is an arrow, and a density matrix is not just any table of numbers: pull one
// arrow and the others have to give way, or, if they are to stay as they are, it only goes so far. Bars on the diagonal, colour for phase.

import { qm } from "./kit/qm.js";
import { css, phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, SERIF, disc, percent, polyline } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";

const { PI, abs, cos, hypot, max, min, sin, sqrt } = Math;
const MOST = 0.4995; // how long an arrow can be pulled; at ½ exactly only one matrix is left
const WATCHED = 10; // turns before it starts over, if nobody touches it
/** How fast the last state of three levels turns, and that of a pair, whose first qubit turns once in a turn. */
const LAST = 1.62;
/** Of each system, the names of its states, how fast each turns, in turns of the clock, and the parts it is made of. */
export const SYSTEMS = {
  qubit: { names: ["0", "1"], turns: [0, 1] },
  three: { names: ["0", "1", "2"], turns: [0, 1, LAST] },
  pair: { names: ["00", "01", "10", "11"], turns: [0, 0.62, 1, LAST], dims: [2, 2] },
};

// --- what can be done to a density matrix { n, re, im } ----------------------------------------------------------------------------------
const empty = (n) => ({ n, re: new Float64Array(n * n), im: new Float64Array(n * n) });
const copy = ({ n, re, im }) => ({ n, re: Float64Array.from(re), im: Float64Array.from(im) });
export const trace = ({ n, re }) => re.reduce((sum, v, q) => (q % (n + 1) ? sum : sum + v), 0);

/** Σ weight |vector⟩⟨vector| over the eigenvectors of `eigh`, with weights of one's own. */
function rebuild(n, vectors, weights) {
  const out = empty(n);
  for (let k = 0; k < n; k++) {
    if (!weights[k]) continue;
    for (let i = 0; i < n; i++) {
      const [a, b] = [vectors.re[i * n + k], vectors.im[i * n + k]];
      for (let j = 0; j < n; j++) {
        const [c, d] = [vectors.re[j * n + k], vectors.im[j * n + k]];
        out.re[i * n + j] += weights[k] * (a * c + b * d);
        out.im[i * n + j] += weights[k] * (b * c - a * d);
      }
    }
  }
  return out;
}

/**
 * Where the entry (i, j) may be while all the others stay: a disc in the complex plane, `at` its middle with radius `r`. The rest R of the
 * matrix, without the rows i and j, takes a share of both (Schur's complement): ρᵢⱼ lies within √(sᵢsⱼ) of bᵢR⁻¹bⱼ†, with sᵢ = ρᵢᵢ − bᵢR⁻¹bᵢ†.
 */
export function room(rho, i, j) {
  const { n, re, im } = rho;
  const rest = Array.from({ length: n }, (_, k) => k).filter((k) => k !== i && k !== j);
  const m = rest.length;
  const s = [re[i * n + i], re[j * n + j]];
  const at = [0, 0];
  if (m) {
    const part = empty(m);
    rest.forEach((a, p) => rest.forEach((b, q) => {
      part.re[p * m + q] = re[a * n + b];
      part.im[p * m + q] = im[a * n + b];
    }));
    const { values, vectors: v } = qm.matrix.eigh(part);
    for (let k = 0; k < m; k++) {
      if (values[k] < 1e-10) continue; // the state is not there at all, so nothing leans on it
      const [x, y] = [i, j].map((row) => rest.reduce(([a, b], col, p) => {
        const [c, d, e, f] = [re[row * n + col], im[row * n + col], v.re[p * m + k], v.im[p * m + k]];
        return [a + c * e - d * f, b + c * f + d * e];
      }, [0, 0]));
      s[0] -= (x[0] ** 2 + x[1] ** 2) / values[k];
      s[1] -= (y[0] ** 2 + y[1] ** 2) / values[k];
      at[0] += (x[0] * y[0] + x[1] * y[1]) / values[k];
      at[1] += (x[1] * y[0] - x[0] * y[1]) / values[k];
    }
  }
  return { at, r: sqrt(max(s[0], 0) * max(s[1], 0)) };
}

/** The entry (i, j) put at `z`, or as near to it as it may go while all the others stay. */
export function pullAlone(rho, i, j, z) {
  const { at, r } = room(rho, i, j);
  const far = hypot(z[0] - at[0], z[1] - at[1]);
  const k = far > r ? r / far : 1;
  return withEntry(rho, i, j, [at[0] + k * (z[0] - at[0]), at[1] + k * (z[1] - at[1])]);
}
function withEntry(rho, i, j, [x, y]) {
  const out = copy(rho);
  const { n, re, im } = out;
  [re[i * n + j], re[j * n + i], im[i * n + j], im[j * n + i]] = [x, x, y, -y];
  return out;
}

/**
 * The density matrix nearest to `rho`, by the sum of all squared changes, among those whose entry (i, j) is `z`. Dykstra's way: back and
 * forth between the matrices with that entry and trace 1, and those without negative eigenvalues, remembering what the latter took away.
 */
export function pullAll(rho, i, j, z, { rounds = 600, tol = 1e-9 } = {}) {
  const long = hypot(...z);
  const to = long > MOST ? z.map((v) => (v * MOST) / long) : z;
  const { n } = rho;
  let x = rho;
  let taken = empty(n);
  for (let k = 0; k < rounds; k++) {
    const y = withEntry(x, i, j, to);
    const lift = (1 - trace(y)) / n;
    for (let q = 0; q < n * n; q += n + 1) y.re[q] += lift;
    const with_ = { n, re: y.re.map((v, q) => v + taken.re[q]), im: y.im.map((v, q) => v + taken.im[q]) };
    const { values, vectors } = qm.matrix.eigh(with_);
    x = rebuild(n, vectors, values.map((v) => max(v, 0)));
    taken = { n, re: with_.re.map((v, q) => v - x.re[q]), im: with_.im.map((v, q) => v - x.im[q]) };
    let off = 0;
    for (let q = 0; q < n * n; q++) off = max(off, abs(x.re[q] - y.re[q]), abs(x.im[q] - y.im[q]));
    if (off < tol) break;
  }
  const sum = trace(x);
  return { n, re: x.re.map((v) => v / sum), im: x.im.map((v) => v / sum) };
}

/** The chance of state i made `p`: rows and columns are weighed anew, as a filter does it, so a pure state stays pure. */
export function weigh(rho, i, p) {
  const { n } = rho;
  const was = rho.re[i * n + i];
  const out = copy(rho);
  if (was < 1e-9 || was > 1 - 1e-9) { // nothing to weigh there, or nothing anywhere else, so it is mixed in
    for (let q = 0; q < n * n; q++) {
      const k = was < 0.5 ? 1 - p : p;
      out.re[q] *= k;
      out.im[q] *= k;
    }
    if (was < 0.5) out.re[i * n + i] += p;
    else for (let k = 0; k < n; k++) if (k !== i) out.re[k * n + k] += (1 - p) / (n - 1);
    return out;
  }
  const by = Array.from({ length: n }, (_, k) => sqrt(k === i ? p / was : (1 - p) / (1 - was)));
  for (let q = 0; q < n * n; q++) {
    const k = by[Math.floor(q / n)] * by[q % n];
    out.re[q] *= k;
    out.im[q] *= k;
  }
  return out;
}

/** Only the entries between states for which `same(a, b)`: what is left once somebody has measured and has not said what was found. */
export function unread(rho, same) {
  const out = copy(rho);
  for (let a = 0; a < rho.n; a++) for (let b = 0; b < rho.n; b++) if (!same(a, b)) out.re[a * rho.n + b] = out.im[a * rho.n + b] = 0;
  return out;
}

/** The entanglement of two qubits in any state, from 0 to 1 (Wootters 1998): from the singular values of √ρᵀ (σy⊗σy) √ρ. */
export function concurrence(rho) {
  const { values, vectors } = qm.matrix.eigh(rho);
  const { re, im } = rebuild(4, vectors, values.map((v) => sqrt(max(v, 0))));
  const m = empty(4); // Σ over the two qubits turned over, which changes the sign of the middle two
  for (let a = 0; a < 4; a++) {
    for (let b = 0; b < 4; b++) {
      for (const [p, sign] of [[0, -1], [1, 1], [2, 1], [3, -1]]) {
        const [u, v] = [4 * p + a, 4 * (3 - p) + b];
        m.re[4 * a + b] += sign * (re[u] * re[v] - im[u] * im[v]);
        m.im[4 * a + b] += sign * (re[u] * im[v] + im[u] * re[v]);
      }
    }
  }
  const squares = qm.matrix.eigh(qm.matrix.multiply(qm.matrix.dagger(m), m)).values;
  const [d, c, b, a] = Array.from(squares, (v) => sqrt(max(v, 0)));
  return max(0, a - b - c - d);
}

/** The matrix that a run starts from. */
export function startOf({ system, start }) {
  const n = SYSTEMS[system].names.length;
  if (start === "mixed") return rebuild(n, { re: Float64Array.from({ length: n * n }, (_, q) => (q % (n + 1) ? 0 : 1)), im: new Float64Array(n * n) }, Array(n).fill(1 / n));
  const psi = Array.from({ length: n }, (_, k) => (start !== "ends" || k === 0 || k === n - 1 ? 1 : 0));
  const rho = { n, ...qm.density.pure(psi.map((v) => v / hypot(...psi))) };
  if (start !== "against") return rho;
  return { n, re: rho.re.map((v, q) => ((q % (n + 1) ? 0 : 1) - v) / (n - 1)), im: rho.im }; // all that is not the superposition
}

// --- the run ----------------------------------------------------------------------------------------------------------------------------
export class Pulled {
  t = 0;
  told = 0; // goes up with everything that is done to it
  touched = false;
  held = null;
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.params = params;
    this.system = SYSTEMS[params.system];
    this.#from(startOf(params));
    this.event = { kind: "start" };
  }
  /** Time runs on from this matrix and this moment. */
  #from(rho) {
    this.base = rho;
    this.since = this.t;
  }
  #changed(rho, event) {
    this.#from(rho);
    this.touched = true;
    this.told++;
    this.event = { ...event, at: this.t };
  }
  set(params, changed) {
    if (changed.includes("system") || changed.includes("start")) return false;
    this.#from(this.now());
    this.params = params;
    return true;
  }
  get end() {
    return this.touched ? Infinity : WATCHED;
  }
  advance(by) {
    this.t += by;
  }
  /** The jumps that take the phases and the energy away, each part by itself. */
  #jumps() {
    const { dephase, relax } = this.params;
    const { names: { length: n }, dims } = this.system;
    const jump = (rate, entries) => {
      const L = new Float64Array(n * n);
      for (const [to, from] of entries) L[to * n + from] = sqrt(rate);
      return L;
    };
    const lose = dims ? [[[0, 1], [2, 3]], [[0, 2], [1, 3]]] : Array.from({ length: n - 1 }, (_, k) => [[k, k + 1]]);
    const know = dims ? [[0, 1], [2, 3], [0, 2], [1, 3]] : Array.from({ length: n }, (_, k) => [k]);
    return [
      ...(dephase > 0 ? know.map((states) => jump(dephase, states.map((k) => [k, k]))) : []),
      ...(relax > 0 ? lose.map((entries) => jump(relax, entries)) : []),
    ];
  }
  /** The matrix at this moment: the turning is known at any time, and the library fades what is left. */
  now() {
    const { base, params: { dephase, relax, energies, system, last = LAST } } = this;
    const turns = last === LAST ? this.system.turns : { qubit: [0, 1], three: [0, 1, last], pair: [0, last - 1, 1, last] }[system];
    const { n } = base;
    const by = this.t - this.since;
    let rho = copy(base);
    if (by > 0 && dephase + relax > 0) {
      const slowest = min(...[dephase, relax].filter((v) => v > 0));
      rho = { n, ...qm.lindblad.evolve({ H: new Float64Array(n * n), jumps: this.#jumps(), rho: base, times: [min(by, 80 / slowest)] })[0] };
    }
    if (by > 0 && energies === "apart") {
      for (let a = 0; a < n; a++) {
        for (let b = 0; b < n; b++) {
          const q = a * n + b;
          const angle = -2 * PI * (((turns[a] - turns[b]) * by) % 1);
          const [c, s] = [cos(angle), sin(angle)];
          [rho.re[q], rho.im[q]] = [rho.re[q] * c - rho.im[q] * s, rho.re[q] * s + rho.im[q] * c];
        }
      }
    }
    return rho;
  }
  // --- what a hand can do ---
  grab(i, j) {
    this.held = { i, j, rho: this.now() };
  }
  /** Pulls the entry that is held to a place, from where everything was when it was taken hold of. */
  pull(x, y, way) {
    if (!this.held) return;
    const { i, j, rho } = this.held;
    if (i === j) {
      const chance = min(max(x, 0), 1);
      return this.#changed(weigh(rho, i, chance), { kind: "bar", i, chance });
    }
    const { r } = room(rho, i, j);
    this.#changed((way === "stay" ? pullAlone : pullAll)(rho, i, j, [x, y]), { kind: way, i, j, stuck: r < 2e-3, empty: rho.re[i * (rho.n + 1)] * rho.re[j * (rho.n + 1)] < 4e-6 });
  }
  letGo() {
    this.held = null;
  }
  /** Finds out which state the system, or the first of its two parts, is in. `read` says whether anybody is told. */
  measure(read) {
    const { system: { names: { length: n }, dims } } = this;
    const rho = this.now();
    const result = (k) => (dims ? Math.floor(k / dims[1]) : k);
    if (!read) return this.#changed(unread(rho, (a, b) => result(a) === result(b)), { kind: "unread" });
    const chances = Array(dims ? dims[0] : n).fill(0);
    for (let k = 0; k < n; k++) chances[result(k)] += max(rho.re[k * (n + 1)], 0);
    let u = this.random() * chances.reduce((a, b) => a + b);
    let found = chances.findIndex((p) => (u -= p) < 0);
    if (found < 0) found = chances.findLastIndex((p) => p > 0);
    const left = unread(rho, (a, b) => result(a) === found && result(b) === found);
    this.#changed({ n, re: left.re.map((v) => v / chances[found]), im: left.im.map((v) => v / chances[found]) }, { kind: "read", found, chance: chances[found] });
  }
  frame() {
    const rho = this.now();
    const { n, re, im } = rho;
    const { dims } = this.system;
    const { values, vectors } = qm.matrix.eigh(rho);
    const rooms = [];
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) rooms.push({ i, j, ...room(rho, i, j) });
    return {
      n, re, im, rooms, values: Array.from(values, (v) => max(v, 0)), vectors: { re: vectors.re, im: vectors.im },
      purity: qm.density.purity(rho), entropy: qm.density.entropy(rho),
      parts: dims ? [0, 1].map((keep) => ({ n: 2, ...qm.density.partialTrace(rho, { dims, keep }) })) : null,
      entangled: dims ? concurrence(rho) : null,
      event: this.event, told: this.told, held: this.held && [this.held.i, this.held.j],
    };
  }
}

// --- the page -----------------------------------------------------------------------------------------------------------------------------
const ket = (name) => `|${name}⟩`;
/** Where the matrix lies, and those of its two parts. */
export function layout({ n, parts }, { w, h, room: under = 0, head = 0 }) {
  const [top, bottom] = [head + 30, h - under - (under && w < 600 ? 52 : 0) - 12]; // on a phone the buttons take two rows
  const [high, wide] = [bottom - top, w - 24];
  const lead = n === 4 ? 36 : 30; // for the names of the rows
  if (!parts) {
    const side = min(high, wide - 2 * lead, 560);
    return { side, cell: side / n, x: (w - side) / 2, y: top + (high - side) / 2, lead, small: [] };
  }
  const beside = wide > 1.25 * high;
  const side = beside ? min(high, (wide - lead - 40) / 1.55) : min(wide - lead, (high - 40) / 1.42);
  const part = beside ? min(0.42 * side, (side - 52) / 2) : min(0.38 * side, high - side - 40);
  const all = beside ? lead + side + 40 + part : lead + side;
  const x = (w - all) / 2 + lead;
  const y = beside ? top + (high - side) / 2 : top;
  const small = beside
    ? [0, 1].map((k) => ({ x: x + side + 40, y: y + 22 + k * (part + 30), side: part, cell: part / 2 }))
    : [0, 1].map((k) => ({ x: x + k * (side - part), y: y + side + 32, side: part, cell: part / 2 }));
  return { side, cell: side / n, x, y, lead, small };
}
const cellAt = ({ x, y, side, cell }, p) => (p.x >= x && p.y >= y && p.x < x + side && p.y < y + side ? [Math.floor((p.y - y) / cell), Math.floor((p.x - x) / cell)] : null);
const LONG = 0.9; // of half a cell, for an entry of ½
/** The entry that a point in the cell (i, j) stands for: a chance on the diagonal, and otherwise a complex number. */
function valueAt(on, [i, j], p) {
  if (i === j) return [min(max((on.y + (i + 1) * on.cell - p.y) / on.cell, 0), 1), 0];
  const k = on.cell * LONG;
  return [(p.x - on.x - (j + 0.5) * on.cell) / k, -(p.y - on.y - (i + 0.5) * on.cell) / k];
}
const pointOf = (on, [i, j], [x, y]) => (i === j
  ? { x: on.x + (j + 0.5) * on.cell, y: on.y + (i + 1 - x) * on.cell }
  : { x: on.x + (j + 0.5 + x * LONG) * on.cell, y: on.y + (i + 0.5 - y * LONG) * on.cell });

const hand = {
  cursor: "default",
  down(p, state, view) {
    const { frame, keep } = state;
    const on = layout(frame, state);
    const cell = cellAt(on, p);
    keep.lit = cell ? null : lit(on, p);
    if (!cell) return keep.lit ? "loose" : false;
    // Shaping goes on while time stands still. Play lets it run from there.
    view.pause();
    keep.at = cell;
    view.act("grab", ...cell);
    keep.held = true;
    hand.move(p, state, view);
    return true;
  },
  move(p, state, view) {
    const { frame, keep, params } = state;
    if (!keep.held) return;
    keep.finger = [p.x, p.y];
    view.act("pull", ...valueAt(layout(frame, state), keep.at, p), params.way);
  },
  up: (_, { keep }, view) => release(keep, view),
  cancel: (_, { keep }, view) => release(keep, view),
  over(p, state) {
    const { frame, keep } = state;
    const on = layout(frame, state);
    const now = JSON.stringify([keep.lit, keep.near]);
    keep.near = cellAt(on, p);
    keep.lit = keep.near ? null : lit(on, p);
    return JSON.stringify([keep.lit, keep.near]) !== now;
  },
  leave(_, { keep }, view) {
    keep.near = keep.lit = null;
    release(keep, view);
  },
  keys: { " ": "Take hold of the chosen entry, or let go" },
  /** The arrow keys go from entry to entry. Enter takes hold of one, the arrow keys then pull it, and Enter lets go. */
  key(key, state, view) {
    const { frame, keep, params } = state;
    const { n } = frame;
    const step = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1] }[key];
    if (!step && key !== "Enter" && key !== " " && key !== "Escape") return false;
    if (!step && keep.held) return release(keep, view), true;
    if (key === "Escape") return false;
    keep.at = chosen(keep, n) ?? [0, 1];
    const [i, j] = keep.at;
    if (!step) {
      view.pause();
      view.act("grab", i, j);
      Object.assign(keep, { held: true, finger: null, aim: [frame.re[i * n + j], frame.im[i * n + j]] });
      return true;
    }
    if (!keep.held) {
      keep.at = [min(max(i - step[1], 0), n - 1), min(max(j + step[0], 0), n - 1)];
      return true;
    }
    keep.aim ??= [frame.re[i * n + j], frame.im[i * n + j]];
    const to = [keep.aim[0] + 0.02 * (i === j ? step[0] + step[1] : step[0]), keep.aim[1] + 0.02 * step[1]];
    const k = min(1, MOST / max(hypot(...to), 1e-9));
    keep.aim = i === j ? [min(max(to[0], 0), 1), 0] : to.map((v) => v * k);
    view.act("pull", ...keep.aim, params.way);
    return true;
  },
};
/** The entry that keys were at, if this matrix still has it: the one before may have been larger. */
const chosen = ({ at }, n) => at && at.map((k) => min(k, n - 1));
function release(keep, view) {
  if (!keep.held) return;
  Object.assign(keep, { held: false, finger: null, aim: null });
  view.act("letGo");
}
/** The entries of the whole that add up to the entry of a part under a point. */
function lit(on, p) {
  for (const [k, part] of on.small.entries()) {
    const cell = cellAt(part, p);
    if (cell) return { part: k, cell, from: summed(k, cell) };
  }
  return null;
}
/** Entry (a, b) of qubit k alone is the sum over what the other one is. */
export const summed = (k, [a, b]) => [0, 1].map((other) => (k === 0 ? [2 * a + other, 2 * b + other] : [2 * other + a, 2 * other + b]));

function draw(c, state) {
  const { frame, params, theme, keep, hands } = state;
  const { n, re, im, rooms, parts, held } = frame;
  const on = layout(frame, state);
  const { names } = SYSTEMS[params.system];
  c.textBaseline = "middle";
  c.fillStyle = theme.soft;
  c.font = `${n === 4 ? 14 : 17}px ${SERIF}`;
  names.forEach((name, k) => {
    c.textAlign = "right";
    c.fillText(ket(name), on.x - 8, on.y + (k + 0.5) * on.cell);
    c.textAlign = "center";
    c.fillText(`⟨${name}|`, on.x + (k + 0.5) * on.cell, on.y - 13);
  });
  const bright = keep.lit?.from ?? [];
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      const q = i * n + j;
      const space = i === j ? null : rooms.find((it) => it.i === min(i, j) && it.j === max(i, j));
      const flip = i > j ? -1 : 1;
      entry(c, on, [i, j], [re[q], im[q]], {
        theme, light: bright.some(([a, b]) => a === i && b === j), strong: Boolean(hands && keep.near && keep.near[0] === i && keep.near[1] === j),
        // The room it has: by itself, or with all the others giving way to it, which only the two chances then limit.
        ring: !space ? null : params.way === "stay" ? { at: [space.at[0], flip * space.at[1]], r: space.r, full: true } : { at: [0, 0], r: sqrt(max(re[i * n + i] * re[j * n + j], 0)) },
        words: true,
      });
    }
  }
  if (keep.at && (keep.held || !keep.near) && hands) {
    const [i, j] = chosen(keep, n);
    c.strokeStyle = theme.strong;
    c.lineWidth = keep.held ? 2 : 1;
    c.strokeRect(on.x + j * on.cell + 2, on.y + i * on.cell + 2, on.cell - 4, on.cell - 4);
  }
  if (held && keep.finger && held[0] !== held[1]) {
    const q = held[0] * n + held[1];
    const tip = pointOf(on, held, [re[q], im[q]]);
    if (hypot(tip.x - keep.finger[0], tip.y - keep.finger[1]) > 4) polyline(c, [[tip.x, tip.y], keep.finger], theme.soft, 1.5, [3, 4]);
    disc(c, tip.x, tip.y, 11, null, theme.strong, 2);
  }
  on.small.forEach((part, k) => {
    c.font = `13px ${SANS}`;
    c.textAlign = "left";
    c.fillStyle = theme.ink;
    c.fillText(`${["First", "Second"][k]} qubit alone`, part.x, part.y - 13);
    for (let q = 0; q < 4; q++) {
      const cell = [q >> 1, q & 1];
      const light = keep.lit?.part === k && keep.lit.cell[0] === cell[0] && keep.lit.cell[1] === cell[1];
      entry(c, part, cell, [parts[k].re[q], parts[k].im[q]], { theme, light, words: part.cell > 46 });
    }
  });
}
/** One entry: a bar for a chance, and an arrow in the colour of its phase for what is between two states. */
function entry(c, on, [i, j], z, { theme, ring, light, strong, words }) {
  const [x, y, a] = [on.x + j * on.cell + 1.5, on.y + i * on.cell + 1.5, on.cell - 3];
  c.fillStyle = light ? theme.veil(0.22) : theme.well;
  c.fillRect(x, y, a, a);
  c.strokeStyle = strong ? theme.soft : theme.line;
  c.lineWidth = 1;
  c.strokeRect(x, y, a, a);
  if (i === j) {
    const p = min(max(z[0], 0), 1);
    c.fillStyle = theme.bar;
    c.fillRect(x, y + a * (1 - p), a, a * p);
    polyline(c, [[x, y + a * (1 - p)], [x + a, y + a * (1 - p)]], theme.strong, 2);
    if (!words) return;
    c.font = `600 ${on.cell > 70 ? 15 : 12}px ${SANS}`;
    c.textAlign = "center";
    c.textBaseline = "middle";
    c.fillStyle = theme.ink;
    c.fillText(`${Math.round(100 * p)}%`, x + a / 2, p > 0.8 ? y + a * (1 - p) + 14 : y + a * (1 - p) - 12);
    return;
  }
  const middle = [x + a / 2, y + a / 2];
  const k = LONG * on.cell;
  if (ring) {
    const at = [middle[0] + ring.at[0] * k, middle[1] - ring.at[1] * k];
    if (ring.full) disc(c, ...at, max(ring.r * k, 1.5), theme.veil(0.16), theme.soft, 1.25);
    else if (ring.r * k > 1.5) {
      c.setLineDash([3, 4]);
      disc(c, ...at, ring.r * k, null, theme.rule, 1);
      c.setLineDash([]);
    }
  }
  const long = hypot(...z) * k;
  disc(c, ...middle, 1.5, theme.soft);
  if (long < 1) return;
  const colour = css(phaseColour(...z));
  c.globalAlpha = 0.28;
  disc(c, ...middle, long, colour);
  c.globalAlpha = 1;
  const tip = [middle[0] + z[0] * k, middle[1] - z[1] * k];
  polyline(c, [middle, tip], colour, min(3, 1 + on.cell / 50));
  disc(c, ...tip, min(6, 2 + on.cell / 25), colour);
}

/** The states that it is a mixture of, with the share of each: its eigenvectors, as an arrow for each amplitude. */
function recipe(c, { frame: { n, values, vectors }, params, theme, w, h }) {
  const { names } = SYSTEMS[params.system];
  const high = (h - 16) / n;
  const r = min(high / 2 - 1, 13);
  const left = 46;
  const right = w - n * (2 * r + 14);
  c.textBaseline = "middle";
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "center";
  names.forEach((name, k) => c.fillText(ket(name), right + (k + 0.5) * (2 * r + 14) + 4, h - 7));
  for (let row = 0; row < n; row++) {
    const k = n - 1 - row; // the largest first
    const y = (row + 0.5) * high;
    c.textAlign = "right";
    c.fillStyle = theme.ink;
    c.fillText(`${(100 * values[k]).toFixed(0)}%`, left - 8, y);
    c.fillStyle = theme.line;
    c.fillRect(left, y - 1, right - left - 10, 2);
    c.fillStyle = theme.bar;
    c.fillRect(left, y - min(high * 0.32, 8), (right - left - 10) * min(values[k], 1), 2 * min(high * 0.32, 8));
    if (values[k] < 5e-4) continue;
    for (let i = 0; i < n; i++) {
      const z = [vectors.re[i * n + k], vectors.im[i * n + k]];
      const x = right + (i + 0.5) * (2 * r + 14) + 4;
      disc(c, x, y, r, null, theme.line, 1);
      if (hypot(...z) < 0.02) continue;
      const colour = css(phaseColour(...z));
      disc(c, x, y, r * hypot(...z), colour);
      polyline(c, [[x, y], [x + r * z[0], y - r * z[1]]], theme.paper, 1.5);
    }
  }
}

const pair = (p) => p.system === "pair";
const single = (p) => !pair(p);
const between = ({ i, j }, { names }) => `${ket(names[min(i, j)])} and ${ket(names[max(i, j)])}`;
const STARTS = {
  superposition: (n, p) => (pair(p) ? "Two qubits, each in 0 and 1 at once and neither knowing of the other. One state for certain, so the matrix is as full as it can be, and so is that of each qubit alone."
    : `One particle in ${n === 2 ? "two" : "three"} states at once. The bars are the chances to find it in each, and the arrows between them say that it is a superposition and not a mere either-or.`),
  ends: (n, p) => (pair(p) ? "A Bell pair: both 0 and both 1 at once. The whole is one state for certain, yet each qubit alone is a coin toss, with no arrow left. The two entries that would add up to one are empty."
    : `One particle in the ${n === 2 ? "two states" : "first and the last state"} at once${n === 2 ? "" : ", and never in the middle one"}.`),
  against: (n) => (n === 2 ? "One particle in two states at once, with opposite signs. The arrow points to the left." : `All arrows point to the left. Two states can be exactly opposite, but ${n} cannot all be opposite to each other, so none of these arrows gets any longer.`),
  mixed: () => "Nothing at all is known about it. All chances are alike and there are no arrows, so this matrix looks the same whichever way it is measured. Pull at it.",
};
const FADING = ({ dephase, relax, energies }) => (dephase + relax === 0 ? (energies === "apart" ? " Each arrow turns at the difference of its two energies." : "")
  : ` As time goes on ${relax > 0 ? "it falls to the lowest state, and the arrows go with it" : "the arrows shrink while the bars stay, and it ends as an either-or"}.`);

export default define({
  name: "density-matrix",
  title: "Pull at a density matrix",
  tab: "Density matrix",
  kind: "games",
  shape: "tall",
  line: "Pull any entry of a density matrix, and see what the others have to do.",
  thumb: { from: 0, to: 10, seconds: 8, width: 430, params: { dephase: 0.3 } },
  modes: "way",
  params: {
    way: choice("When you pull an arrow, the rest", [["give", "Gives way"], ["stay", "Stays put"]], "give", { look: true }),
    system: choice("What it describes", [["qubit", "One qubit"], ["three", "Three levels"], ["pair", "Two qubits"]], "three"),
    start: choice("Start from", [["superposition", "All states at once"], ["ends", "First and last at once"], ["against", "All against each other"], ["mixed", "Nothing known"]], "superposition"),
    dephase: range("Phases get lost", [0, 1, 0.01], 0.12, { text: (v) => `${v.toFixed(2)} a turn` }),
    relax: range("Energy leaks out", [0, 1, 0.01], 0, { text: (v) => `${v.toFixed(2)} a turn` }),
    energies: choice("The states have", [["apart", "Different energies"], ["alike", "The same energy"]], "apart"),
    last: range("Turns of the last state in one of the clock", [1, 3, 0.01], LAST, {
      advanced: true, exact: true, text: (v) => v.toFixed(2), when: ({ system }) => system !== "qubit", off: ({ energies }) => energies === "alike", note: "That is its energy, where the first state has 0 and another has 1. At a whole number the whole matrix comes back after every turn.",
    }),
  },
  presets: {
    "Bell pair": { system: "pair", start: "ends", dephase: 0.12, relax: 0 },
    "Three that cannot agree": { system: "three", start: "against", dephase: 0, energies: "alike" },
  },
  clock: { unit: "turns", rest: 1.5, step: 0.125, pace: () => 0.22 },
  still: 1.1,
  simulate: (params, { random }) => new Pulled(params, { random }),
  readings: ({ purity, entropy, entangled, values, parts }) => ({
    purity, entropy, entanglement: entangled, largest: values.at(-1), firstPurity: parts && qm.density.purity(parts[0]), secondPurity: parts && qm.density.purity(parts[1]),
  }),
  buttons: [
    { label: "Measure it", act: ["measure", true], when: single },
    { label: "Measure, don't look", act: ["measure", false], when: single },
    { label: "Measure the first", act: ["measure", true], when: pair },
    { label: "Measure it, don't look", act: ["measure", false], when: pair },
  ],
  pictures: {
    stage: canvas(draw, {
      hand,
      hint: "Drag an arrow to change the state.",
      label: "A density matrix as a square of cells. On its diagonal a bar shows the chance of each state. In every other cell an arrow shows the entry between two states, long for a strong one and in the colour of its phase. Drag any of them. With the keyboard, the arrow keys go from cell to cell, Enter takes hold, the arrow keys pull, and Enter lets go.",
    }),
    chart: canvas(recipe, { label: "The states that it is a mixture of, with the share of each" }),
  },
  words: [
    "A density matrix says all there is to say about a quantum system that you may not know everything about. Drag an arrow or a bar and feel what holds it together.",
    STORY,
  ],
  tell: ({ n, purity, entropy, values, parts, entangled, event }, params) => {
    const system = SYSTEMS[params.system];
    const first = pair(params);
    const pure = purity > 0.9995;
    const alone = parts && parts.map((rho) => qm.density.purity(rho));
    return {
      story: {
        start: () => `${STARTS[params.start](n, params)}${params.start === "mixed" ? "" : FADING(params)}`,
        give: () => `You set the entry between ${between(event, system)}. The others moved as little as they could, so that no chance of anything comes out below zero.${pure ? " It is one pure state now." : ""} Press Play to let time run on.`,
        stay: () => (event.stuck
          ? event.empty ? "It does not move. One of its two states has no chance of being found, and an arrow is never longer than its two bars allow. Pull that bar up first."
          : "It does not move. This state is known for certain, or nearly, and then every arrow follows from the others, so none has any room. Let the rest give way, or press Play: as phases get lost, room opens up."
          : `With the others held still, the arrow between ${between(event, system)} can go anywhere in its disc. Beyond the edge, some measurement would have a chance below zero.`),
        bar: () => `You set the chance of ${ket(system.names[event.i])} to ${percent(event.chance)}. The other bars make room, and each arrow changes with the two bars it stands between, so a pure state stays pure.`,
        read: () => (first
          ? `The first qubit was found in ${event.found}, which had a chance of ${percent(event.chance)}. Whoever knows this now has another matrix for the second qubit too, if the two had anything to do with each other.`
          : `Found in ${ket(system.names[event.found])}, which had a chance of ${percent(event.chance)}. Now that is certain, and all the arrows are gone.`),
        unread: () => (first
          ? "Somebody measured the first qubit and has not told you. Its arrow is gone. The matrix of the second one has not changed at all, so nobody there can tell that it happened."
          : "Somebody measured it and has not told you what came out. The bars stay as they were and every arrow is gone: now it really is in one of these states, and you do not know which."),
      }[event.kind](),
      figure: [percent(purity), "pure, as $\\mathrm{Tr} \\rho^2$"],
      bar: { value: (purity - 1 / n) / (1 - 1 / n), mark: null },
      key: "The same matrix as a mixture: how much there is of each state, and the amplitudes of that state.",
      rows: [
        ["What is not known, as entropy", `${entropy.toFixed(2)} of ${Math.log2(n).toFixed(2)} bits`],
        ["States in the mixture", String(values.filter((v) => v > 5e-4).length)],
        ["Entangled, as concurrence", entangled === null ? null : entangled < 5e-4 ? "no" : percent(entangled)],
        ["The first qubit alone", alone && `${percent(alone[0])} pure`],
        ["The second qubit alone", alone && `${percent(alone[1])} pure`],
      ],
    };
  },
  leavesOut: "Where a state comes from: a pull is a rule for playing, and no laboratory can move one entry like that. The surroundings forget at once, so fading and leaking go at steady rates.",
  notes: [
    ["Try this", "Hold the rest still and try to move anything in a pure state. Then let it fade for a while and try again. With three levels, pull all three arrows to the left: the third undoes the other two. With two qubits, take the Bell pair, and see each qubit alone while you pull the long arrow in the corner."],
    ["What an entry means", "On the diagonal, $\\rho_{nn}$ is the chance to find the state $n$. The entry $\\rho_{mn}$ between two states is $\\psi_m\\psi_n^*$ for one pure state, and its mean over all the states there may be. The matrix is its own mirror image with every arrow turned upside down, so a pull below the diagonal moves its partner above it. An arrow of $\\tfrac12$ would touch the edge of its cell."],
    ["What a density matrix must be", "Its chances add up to 1, and none of its eigenvalues is negative, since these are chances too: of the states listed under the matrix. The dashed ring in a cell is $\\sqrt{\\rho_{mm}\\rho_{nn}}$, the longest that arrow could be with these two bars."],
    ["When the rest gives way", "You get the density matrix nearest to the one you took hold of, by the sum of the squares of all changes, among those with your entry in that place. It is found by Dykstra's method of projections. This is a rule for playing, not something that a laboratory does. A bar is different: it is changed as a filter would do it, which lets one state through more easily than the others."],
    ["When the rest stays put", "The disc is exact. With $R$ the matrix of the other states and $b$ their entries with $m$ and $n$, $\\rho_{mn}$ lies within $\\sqrt{s_ms_n}$ of $b_mR^{-1}b_n^{\\dagger}$, where $s_m = \\rho_{mm} - b_mR^{-1}b_m^{\\dagger}$, which is a Schur complement. For a pure state $s$ is 0."],
    ["Time", "Different energies turn each arrow at the difference of the two. Phases get lost at the rate γ: for one particle every arrow shrinks as $\\exp(-\\gamma t)$, and for two qubits as $\\exp(-\\gamma t)$ for each qubit that differs between its two states, so the corner of a Bell pair goes twice as fast. Energy leaks from each state to the next one down, or from each qubit by itself. All of it is the Lindblad equation."],
    ["One qubit alone", "What there is to know about one of two qubits: the entries of the whole in which the other one is the same on both sides, added up. Point at an entry of a small matrix to see which two make it. Entanglement is the concurrence, which works for mixtures too."],
  ],
});
