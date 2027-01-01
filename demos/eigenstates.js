// An eigenstate sandbox: draw a box of any shape, put hills and dips in it, and go through the states of the particle inside, by eye and by ear.

import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, polyline, signed } from "./kit/draw.js";
import { lay, table as drawTable } from "./kit/field.js";
import { canvas } from "./kit/pictures.js";
import { ring, strike, wake } from "./kit/sound.js";
import { LEVELS, MEV, hold, nodes, squeeze, thin, weyl, within } from "./parts/shapes.js";

const { PI, abs, cos, sin, exp, min, max, hypot, sqrt, floor, round, ceil, log2 } = Math;
const SHEET = { x0: -8, x1: 8, y0: -5, y1: 5 }; // what can be drawn on, in nm
const GROUND = 0.1; // between the points at which painted ground is kept
const DRAW = 1.5; // seconds that the show takes to draw its box
const EACH = 1.3; // and stays on each level
const SLOW = 6; // seconds that the spread in energy of a spot takes for a turn of its phase
const WHEEL = { most: 0.2, takes: 0.12 }; // how far it squeezes the box, as a logarithm, and the seconds that it takes for most of the way
const FINDS = { rate: 250, most: 4000 }; // where the particle turns up: how many a second, and how many stay
const PLANCK = 4135.667696; // meV·fs
const TUNE = 350; // Hz for a wavenumber of 1/nm on the drum
const HERTZ = 16; // for each meV, when the pitch goes with the energy
const WAVES = ["sine", "triangle", "square"]; // for states that share an energy
const HIGHEST = 6000; // Hz: where a small box would go above it, all its notes come down by whole octaves

// --- boxes to start from ----------------------------------------------------------------------------------------------------------------
const turn = (n, f) => Array.from({ length: n }, (_, i) => f((2 * PI * i) / n));
const round_ = (r, [x, y] = [0, 0], n = 96) => turn(n, (a) => [x + r * cos(a), y + r * sin(a)]);
const block = (x0, x1, y0, y1) => [[x0, y0], [x1, y0], [x1, y1], [x0, y1]];
const add = (points) => ({ how: "add", points });
// Gordon, Webb and Wolpert's pair: the same seven triangles put together in two ways.
const twin = (points) => [add(points.map(([x, y]) => [2.9 * (x - 1.5), 2.9 * (y - 1.5)]))];
export const BOXES = {
  pebble: ["Drawn by hand", [add(turn(120, (a) => {
    const r = 3.9 + 0.75 * cos(2 * a + 0.5) + 0.55 * sin(3 * a) + 0.2 * cos(5 * a + 1);
    return [1.18 * r * cos(a), 0.98 * r * sin(a)];
  }))]],
  square: ["Square", [add(block(-3.8, 3.8, -3.8, 3.8))]],
  circle: ["Circle", [add(round_(4.2))]],
  triangle: ["Half a square", [add([[-3.8, -3.8], [3.8, -3.8], [-3.8, 3.8]])]],
  stadium: ["Stadium", [add([...round_(3.4).slice(24, 73).map(([x, y]) => [x - 3, y]), ...[...round_(3.4).slice(72), ...round_(3.4).slice(0, 25)].map(([x, y]) => [x + 3, y])])]],
  rooms: ["Two rooms and a door", [add(round_(3, [-3.6, 0])), add(round_(3, [3.6, 0])), add(block(-1.6, 1.6, -0.55, 0.55))]],
  ring: ["Ring", [add(round_(4.4)), { how: "cut", points: round_(2.1, [0.35, 0]) }]],
  twinA: ["Twin A", twin([[0, 0], [0, 1], [2, 3], [2, 2], [3, 2], [2, 1], [1, 1], [1, 0]])],
  twinB: ["Twin B", twin([[1, 0], [0, 1], [0, 2], [2, 2], [2, 3], [3, 2], [2, 1], [1, 1]])],
};
const ready = new Map(); // the states of those that have been asked for: they never change
const holdBox = (name) => {
  if (!ready.has(name)) ready.set(name, hold(BOXES[name][1]));
  return ready.get(name);
};

// --- painted ground -----------------------------------------------------------------------------------------------------------------------
const wide = round((SHEET.x1 - SHEET.x0) / GROUND) + 1;
const tall = round((SHEET.y1 - SHEET.y0) / GROUND) + 1;
/** The height at a place, between the points at which it is kept. */
export function height(V, x, y) {
  const u = min(max((x - SHEET.x0) / GROUND, 0), wide - 1.001);
  const v = min(max((y - SHEET.y0) / GROUND, 0), tall - 1.001);
  const [i, j] = [floor(u), floor(v)];
  const q = i * tall + j;
  return (1 - u + i) * ((1 - v + j) * V[q] + (v - j) * V[q + 1]) + (u - i) * ((1 - v + j) * V[q + tall] + (v - j) * V[q + tall + 1]);
}
/** A stroke of the brush raises the ground to a height, or lowers it. Going over it again changes nothing. */
function brush(V, from, to, radius, level) {
  const [ex, ey] = [to[0] - from[0], to[1] - from[1]];
  const [i0, i1] = [min(from[0], to[0]) - 1.5 * radius, max(from[0], to[0]) + 1.5 * radius].map((x) => round((x - SHEET.x0) / GROUND));
  const [j0, j1] = [min(from[1], to[1]) - 1.5 * radius, max(from[1], to[1]) + 1.5 * radius].map((y) => round((y - SHEET.y0) / GROUND));
  for (let i = max(i0, 0); i <= min(i1, wide - 1); i++) {
    for (let j = max(j0, 0); j <= min(j1, tall - 1); j++) {
      const [px, py] = [SHEET.x0 + i * GROUND - from[0], SHEET.y0 + j * GROUND - from[1]];
      const along = min(max((px * ex + py * ey) / (ex * ex + ey * ey || 1), 0), 1);
      const s = min(max(2 - (1.5 * hypot(px - along * ex, py - along * ey)) / radius, 0), 1); // flat in the middle, sloping at the edge
      if (!s) continue; // out of reach: hills and dips there stay
      const h = level * s * s * (3 - 2 * s);
      V[i * tall + j] = level > 0 ? max(V[i * tall + j], h) : min(V[i * tall + j], h);
    }
  }
}

// --- the box, its states and which of them there are now ----------------------------------------------------------------------------------------
export class Box {
  t = 0;
  since = 0; // seconds since the phases were last set to zero
  version = 0; // goes up with every new box
  struck = 0; // and with every state that is picked
  wheel = 0; // how far the box is squeezed from its sides, from -1, stretched, to 1
  goal = 0; // and where that is going
  bent = null; // the box as it is then
  constructor(params, { random }) {
    Object.assign(this, { params, random, past: [], event: "show" });
    this.layers = BOXES[params.start][1];
    this.V = new Float32Array(wide * tall);
    this.states = holdBox(params.start);
    this.show = { from: 0, tour: 12 };
    this.#choose([0]);
  }
  set(params, changed) {
    const was = this.mev;
    this.params = params;
    if (changed.includes("start")) return false;
    // The box keeps its states, and only what their energies are worth changes. Painted ground keeps its height in meV, so there they are worked out anew.
    if (changed.includes("mass") && [this, ...this.past].some(({ V }) => V.some((v) => v !== 0))) {
      this.V = this.V.map((v) => (v * was) / this.mev);
      this.past = []; // they were for another particle
      this.#solve("ground");
    }
    if (changed.includes("mix") && params.mix === "one" && this.chosen.length > 1) this.#choose([this.#latest()]);
    if (changed.includes("view")) this.finds = [];
    return true;
  }
  /** The level that counts when there can be only one: the last to be picked, or the strongest in a spot. */
  #latest() {
    return this.parts ? this.chosen[0] : this.chosen.at(-1);
  }
  /** The box as it is now, squeezed or not: grid, energies, walls and so on, and `state(n)`. */
  get here() {
    return this.bent ?? { ...this.states, state: (n) => this.states.states[n], back: (x) => x };
  }
  /** The wheel is held at `goal`, or let go with 0, when the box springs back at once. */
  bend(goal) {
    this.goal = max(-1, min(goal, 1));
    if (goal) this.show = null;
    else this.#squeeze(0);
  }
  #squeeze(wheel) {
    if (wheel === this.wheel) return;
    this.wheel = wheel;
    this.bent = wheel ? squeeze(this.states, exp(-WHEEL.most * wheel), this.bent) : null;
    this.finds = [];
    this.#follow();
  }
  /** From now on it is in these levels, in equal parts or with the amplitudes given, the strongest first. */
  #choose(levels, parts = null) {
    this.chosen = levels;
    this.parts = parts;
    this.held = false;
    this.since = 0;
    this.turns = levels.map(() => 0);
    this.finds = [];
    this.owed = 0;
    this.struck++;
    this.#follow();
  }
  /** What goes with the levels that it is in, in the box as it is now: the lines, and how fast each phase turns. The phases go on from where they are. */
  #follow() {
    const { chosen: levels, parts, here } = this;
    const { energies, area } = here;
    this.lines = levels.length === 1 ? nodes(here.state(levels[0]), { grid: here.grid, region: this.states.region }) : new Float32Array(0);
    const E = levels.map((n) => energies[n]);
    if (parts) {
      // Of a spot that was let go, time is slowed until it falls apart in about a second.
      const mean = E.reduce((s, e, k) => s + parts[k] ** 2 * e, 0);
      this.spread = sqrt(E.reduce((s, e, k) => s + parts[k] ** 2 * (e - mean) ** 2, 0));
      this.rates = E.map((e) => (this.spread > 1e-9 * abs(mean) ? (e - mean) / (SLOW * this.spread) : 0));
      return;
    }
    // Turns a second. Alone, a state's phase turns in proportion to its energy. Together, only the differences can be seen, so the turning that they
    // share is left out, and time is slowed until the fastest beat takes four seconds.
    const [low, high] = [min(...E), max(...E)];
    this.rates = E.length === 1 ? E.map((e) => max(min((e * area) / (24 * PI), 1.8), -1.8)) : E.map((e) => (high - low > 1e-9 * abs(high) ? (e - (low + high) / 2) / (4 * (high - low)) : 0));
  }
  #rest() {
    this.wheel = 0;
    this.bent = null;
  }
  /** ħ²/(m·nm²) in meV: what one unit of energy here is worth. */
  get mev() {
    return MEV / (this.params.mass ?? 1);
  }
  #solve(event) {
    const flat = this.V.every((v) => v === 0);
    const states = hold(this.layers, flat ? null : (x, y) => height(this.V, x, y));
    this.version++;
    if (!states) { // the box before stays, in the state it was in
      const { layers, V } = this.past.pop();
      Object.assign(this, { layers, V, event: "small" });
      return;
    }
    this.states = states;
    this.event = event;
    this.#rest();
    states.bottom = states.ground.reduce((low, v, q) => (states.region[q] > 0 ? min(low, v) : low), 0);
    this.#choose([event === "draw" ? 0 : min(this.chosen[0], states.energies.length - 1)]);
  }
  // --- what a hand can do ---
  /** Before a change: from here on is one thing to undo. */
  mark() {
    const { layers, states, chosen, parts } = this;
    this.past.push({ layers, states, chosen, parts, V: Float32Array.from(this.V) });
    if (this.past.length > 20) this.past.shift();
    this.show = null;
  }
  outline(points, how) {
    this.mark();
    if (how === "draw") this.V = new Float32Array(wide * tall);
    this.layers = how === "draw" ? [add(points)] : [...this.layers, { how, points }];
    this.#solve(how);
  }
  paint(tool, from, to) {
    const { strength, size } = this.params;
    brush(this.V, from, to, size / 2, (tool === "hill" ? strength : -strength) / this.mev);
    this.version++;
  }
  /** After a stroke of the brush. */
  settle() {
    this.#solve("ground");
  }
  undo() {
    if (!this.past.length) return;
    Object.assign(this, this.past.pop(), { event: "undone", show: null });
    this.version++;
    this.#rest();
    this.#choose(this.chosen, this.parts);
  }
  /**
   * Puts the particle at a place, at rest: a Gaussian as wide as the brush, less what the walls cut off. What it holds of each state is its overlap with
   * that state. Until `release` it stays, and can be put elsewhere.
   */
  pluck(x, y) {
    this.show = null;
    const { region } = this.states;
    const { grid, energies, state, back } = this.here;
    const wide = this.params.size / 3;
    const spot = new Float64Array(grid.size);
    let all = 0;
    for (let i = 0, q = 0; i < grid.nx; i++) {
      for (let j = 0; j < grid.ny; j++, q++) {
        if (region[q] <= 0) continue;
        spot[q] = exp(-((grid.x[i] - x) ** 2 + (grid.y[j] - y) ** 2) / (4 * wide * wide));
        all += spot[q] ** 2;
      }
    }
    const overlaps = Array.from(energies, (_, n) => state(n).reduce((s, v, q) => s + v * spot[q], 0));
    const kept = overlaps.reduce((s, c) => s + c * c, 0);
    const near = within(this.layers, back(x), y) > 0;
    if (!near || !(kept > 0)) {
      this.event = "outside";
      return;
    }
    const levels = overlaps.map((_, n) => n).filter((n) => overlaps[n] ** 2 > 1e-4 * kept).sort((a, b) => overlaps[b] ** 2 - overlaps[a] ** 2);
    const size = sqrt(levels.reduce((s, n) => s + overlaps[n] ** 2, 0));
    this.event = "spot";
    this.caught = (kept * grid.dA) / all; // the states have a norm of 1 with dA in the sum
    this.#choose(levels, levels.map((n) => overlaps[n] / size));
    this.held = true;
  }
  /** Lets the particle go. */
  release() {
    this.held = false;
  }
  pick(n) {
    this.show = null;
    this.event = "picked";
    if (!(n >= 0 && n < this.states.energies.length)) return;
    if (this.params.mix === "one" || this.parts) return this.#choose([n]);
    const rest = this.chosen.filter((k) => k !== n);
    this.#choose(rest.length === this.chosen.length ? [...rest, n].slice(-6) : rest.length ? rest : [n]);
  }
  step(by) {
    const n = this.states.energies.length;
    this.show = null;
    this.event = "picked";
    this.#choose([(this.#latest() + by + n) % n]);
  }
  climb() {
    this.show = { from: this.t - DRAW, tour: this.states.energies.length };
    this.event = "climb";
    this.#choose([0]);
  }
  advance(by) {
    // In short steps, so that what happens does not depend on how the time was cut.
    for (let left = by; left > 1e-9;) {
      const go = min(left, 0.05 - (this.t % 0.05) + 1e-9);
      this.t += go;
      if (this.wheel !== this.goal) {
        const next = this.goal + (this.wheel - this.goal) * exp(-go / WHEEL.takes);
        this.#squeeze(abs(next - this.goal) < 0.003 ? this.goal : next);
      }
      if (!this.held) {
        this.since += go;
        this.turns = this.turns.map((turn, k) => turn + this.rates[k] * go);
      }
      left -= go;
      if (this.show) this.#tour();
      if (this.params.view === "finds") this.#find(go);
    }
  }
  #tour() {
    const { from, tour } = this.show;
    const shown = this.t - from - DRAW;
    if (shown < 0) return;
    const place = floor(shown / EACH) % (tour + 5);
    // At the end of the climb the lowest three together, which move.
    const levels = place < tour ? [min(place, this.states.energies.length - 1)] : [0, 1, 2];
    if (String(levels) !== String(this.chosen)) this.#choose(levels);
  }
  /** Looks for the particle again and again, each time in a box made ready anew. */
  #find(seconds) {
    this.owed += seconds * FINDS.rate;
    if (this.owed < 1) return;
    const { grid: { x, y, nx, ny, dx, dy } } = this.here;
    const { re, im } = this.#wave();
    let sum = 0;
    const upTo = re.map((v, q) => (sum += v * v + im[q] * im[q]));
    for (; this.owed >= 1; this.owed--) {
      const want = this.random() * sum;
      let [lo, hi] = [0, nx * ny - 1];
      while (lo < hi) {
        const mid = (lo + hi) >> 1;
        if (upTo[mid] > want) hi = mid;
        else lo = mid + 1;
      }
      this.finds.push(x[floor(lo / ny)] + (this.random() - 0.5) * dx, y[lo % ny] + (this.random() - 0.5) * dy);
    }
    if (this.finds.length > 2 * FINDS.most) this.finds.splice(0, this.finds.length - 2 * FINDS.most);
  }
  #wave() {
    // Of the states of the box at rest, since those of a squeezed one are made of them.
    const { grid: { size }, all: { states } } = this.states;
    const { mix, by } = this.bent ?? { by: 1 };
    const [C, S] = [new Float64Array(states.length), new Float64Array(states.length)];
    this.chosen.forEach((n, k) => {
      const a = -2 * PI * this.turns[k];
      const [c, s] = [cos(a), sin(a)].map((v) => (v * (this.parts?.[k] ?? 1 / sqrt(this.chosen.length))) / sqrt(by));
      if (!mix) [C[n], S[n]] = [c, s];
      else mix[n].forEach((u, m) => ((C[m] += c * u), (S[m] += s * u)));
    });
    const [re, im] = [new Float32Array(size), new Float32Array(size)];
    states.forEach((psi, m) => {
      const [c, s] = [C[m], S[m]];
      if (abs(c) + abs(s) < 1e-7) return;
      for (let q = 0; q < size; q++) {
        re[q] += c * psi[q];
        im[q] += s * psi[q];
      }
    });
    return { re, im };
  }
  frame() {
    const { chosen, show, params, states } = this;
    const { grid, energies, walls, area, edge } = this.here;
    const { x, y, nx, ny, dx, dy } = grid;
    const { re, im } = this.#wave();
    const data = new Float32Array(2 * grid.size);
    for (let q = 0; q < grid.size; q++) {
      data[2 * q] = re[q];
      data[2 * q + 1] = im[q];
    }
    const drawn = show ? min((this.t - show.from) / DRAW, 1) : 1;
    // While the brush is down, the ground is what is painted, and the wave is still that of the ground before.
    return {
      grid: { x, y, nx, ny, dx, dy }, data, version: this.version, mev: this.mev, sheet: Float32Array.from(this.V), painted: this.V.some((v) => v !== 0),
      V: Float32Array.from(states.ground), walls, area, edge, energies, chosen, parts: this.parts, spread: this.parts && this.spread, caught: this.caught, bottom: states.bottom ?? 0, wheel: this.wheel,
      rest: { high: states.energies[states.energies.length - 1], low: states.energies[0], area: states.area, voices: voices(states.energies) },
      lines: this.lines, struck: this.struck, event: this.event, show: Boolean(show),
      drawn, outline: drawn < 1 ? this.layers : null, finds: params.view === "finds" ? Float32Array.from(this.finds) : null, undo: this.past.length, spare: [data],
    };
  }
}

// --- what is heard ------------------------------------------------------------------------------------------------------------------------
/** States of one energy have one pitch, so the second of them sounds as another waveform, and the third as one more: 0, 1 or 2 for each level. */
export function voices(energies) {
  const out = [];
  let first = 0;
  energies.forEach((E, n) => {
    if (E - energies[first] > 0.002 * abs(E)) first = n;
    out.push(min(n - first, WAVES.length - 1));
  });
  return out;
}
/** Octaves to bring the light of a box down by, so that a step of twice the mean distance between its levels sounds like a voice. */
const octaves = ({ rest: { area }, mev = MEV }) => round(log2(((4 * PI) / area) * mev / PLANCK * 1e15 / 260));
/** Hertz for each meV: the same for all boxes, but for whole octaves less where a small box would go too high. A box that is squeezed keeps its own. */
export const hertz = ({ rest, bottom, mev = MEV }) => HERTZ / 2 ** max(0, ceil(log2(((rest.high - bottom) * mev * HERTZ) / HIGHEST)));
/**
 * The pitch of level `n` in hertz, or null for none. By energy: in proportion to it, counted from the deepest ground. As a drum: a skin of this shape has
 * the same patterns, and its pitch goes with the wavenumber, √(2E). As light: what the particle gives off when it falls from there to the lowest level
 * has the frequency (Eₙ − E₁)/h.
 */
export function pitch(frame, how, n) {
  const { energies, painted, bottom, mev = MEV } = frame;
  if (how === "energy") return (energies[n] - bottom) * mev * hertz(frame);
  if (how === "drum") return painted || energies[n] <= 0 ? null : TUNE * sqrt(2 * energies[n]);
  return n ? (((energies[n] - energies[0]) * mev) / PLANCK) * 1e15 / 2 ** octaves(frame) : null;
}
/** A drum has no hills, so with painted ground its notes go with the energy too. */
const heardAs = (frame, { note }) => (frame.painted && note === "drum" ? "energy" : note);

// --- hands -----------------------------------------------------------------------------------------------------------------------------------
/** The sheet, and beside it the ladder of levels. On a narrow picture the buttons below take a second row. */
export function places({ w, h, room = 0, head = 0 }) {
  const side = min(max(0.16 * w, 72), 170);
  const low = room && w < 480 ? room + 52 : room;
  const high = head && w < 404 && h > 400 ? head + 52 : head; // and so do those above, where that leaves room to draw
  const on = lay(SHEET, { w: w - side, h, room: low, head: high }, 10);
  const top = high ? high + 14 : 10;
  const bottom = h - (low ? low + 14 : 10);
  const arrow = room && bottom - top > 240 ? 40 : 0; // buttons for a step up and down, where there is room
  return { on, ladder: { x: w - side, w: side - 12, y: top + arrow + 20, h: max(bottom - top - 2 * arrow - 28, 30) }, arrow, top, bottom, side };
}
/** Where each level goes on the ladder. Those too close to tell apart stand side by side. */
export function rungs({ energies, rest }, { x, y, w, h }) {
  const n = energies.length;
  // While the box is squeezed the scale stays, so that the levels can be seen to move. Those that leave it wait at its ends.
  const low = min(rest?.low ?? energies[0], 0);
  const top = rest?.high ?? energies[n - 1];
  const high = top + 0.02 * (top - low);
  const at = Array.from(energies, (E) => y + h - min(max((E - low) / (high - low || 1), 0), 1) * h);
  const out = [];
  for (let i = 0; i < n;) {
    let k = i + 1;
    while (k < n && at[i] - at[k] < 2.5 && k - i < 4) k++;
    for (let m = i; m < k; m++) out.push({ x0: x + ((m - i) * w) / (k - i) + (m > i ? 2 : 0), x1: x + ((m - i + 1) * w) / (k - i) - (m < k - 1 ? 2 : 0), y: at[m] });
    i = k;
  }
  return { rungs: out, zero: y + h + (low / (high - low || 1)) * h };
}
/** What of the ladder is under a point: a level, a step up or down, or nothing. */
function reach(p, frame, { ladder, arrow, top, bottom, side }) {
  if (p.x < ladder.x - 4) return null;
  if (arrow && p.y < ladder.y - 14 && p.y > top - 10) return { step: 1 };
  if (arrow && p.y > ladder.y + ladder.h + 6 && p.y < bottom + 10) return { step: -1 };
  let best = null;
  rungs(frame, ladder).rungs.forEach(({ x0, x1, y }, level) => {
    const far = abs(p.y - y) + (p.x < x0 ? x0 - p.x : max(p.x - x1, 0)) * 0.2;
    if (far < min(24, side) && !(best?.far <= far)) best = { level, far };
  });
  return best && { level: best.level };
}
const inSheet = ([x, y]) => [min(max(x, SHEET.x0), SHEET.x1), min(max(y, SHEET.y0), SHEET.y1)];
const paints = (tool) => tool === "hill" || tool === "dip";
/** A hand that goes along the ladder sounds each level that it crosses, as a finger does on the strings of a harp. */
function strum(p, { frame, params, keep }, { ladder }) {
  const last = keep.strum;
  keep.strum = p.x >= ladder.x - 4 && p.y > ladder.y - 14 && p.y < ladder.y + ladder.h + 6 ? p : null;
  if (!last || !keep.strum) return null;
  const crossed = rungs(frame, ladder).rungs.map((rung, level) => ({ ...rung, level }))
    .filter(({ y }) => (y - last.y) * (y - p.y) < 0 || (y === p.y && y !== last.y)).sort((a, b) => (a.y - b.y) * (p.y - last.y));
  crossed.forEach(({ level }, i) => {
    keep.rang = { ...keep.rang, [level]: performance.now() };
    if (params.sound === "on") strike([pitch(frame, heardAs(frame, params), level)].filter(Boolean), { seconds: 1.1, loud: 0.14, after: 0.025 * i, wave: WAVES[frame.rest.voices[level]] });
  });
  return crossed.at(-1)?.level ?? null;
}

const hand = {
  down(p, state, view) {
    const { frame, params, keep } = state;
    if (params.sound === "on") wake();
    const at = places(state);
    const it = reach(p, frame, at);
    keep.strum = keep.quiet = null;
    strum(p, state, at);
    if (it) {
      if (it.step) view.act("step", it.step);
      else view.act("pick", it.level);
      return true;
    }
    if (keep.strum) return true;
    if (!at.on.inside(p.x, p.y)) return false;
    const spot = at.on.find(p.x, p.y);
    if (params.tool === "pluck") {
      keep.draft = null;
      keep.pluck = true;
      view.act("pluck", ...spot);
      return true;
    }
    keep.draft = { tool: params.tool, points: [spot], version: null };
    if (paints(params.tool)) {
      view.act("mark");
      view.act("paint", params.tool, spot, spot);
    }
    return true;
  },
  move(p, state, view) {
    const { draft, pluck, strum: along } = state.keep;
    if (pluck) {
      state.keep.cursor = inSheet(places(state).on.find(p.x, p.y));
      view.act("pluck", ...state.keep.cursor);
      return true;
    }
    if (along) {
      // Held down it takes the picture along, unless a press would add to a mix. The note has sounded by the time that the new state is there.
      const level = strum(p, state, places(state));
      state.keep.over = level ?? state.keep.over;
      if (level !== null && state.params.mix === "one") {
        state.keep.quiet = level;
        view.act("pick", level);
      }
      return true;
    }
    if (!draft || draft.version !== null) return true;
    const spot = inSheet(places(state).on.find(p.x, p.y));
    if (paints(draft.tool)) {
      view.act("paint", draft.tool, draft.points[0], spot);
      draft.points[0] = spot;
      state.keep.cursor = spot;
    } else draft.points.push(spot);
    return true;
  },
  up(p, { frame, params, keep }, view) {
    const { draft } = keep;
    if (params.sound === "on") wake();
    if (p.touch) keep.cursor = keep.over = keep.strum = null;
    if (keep.pluck) {
      keep.pluck = false;
      view.act("release");
      return true;
    }
    if (!draft || draft.version !== null) return true;
    draft.version = frame.version; // it stays until the new box is there
    if (paints(draft.tool)) view.act("settle");
    else {
      draft.points = thin(draft.points);
      if (draft.points.length < 3) {
        // A press without a stroke is no outline: it puts the particle there.
        keep.draft = null;
        view.act("pluck", ...draft.points[0]);
        view.act("release");
      } else view.act("outline", draft.points, draft.tool);
    }
    return true;
  },
  cancel(p, { keep }, view) {
    if (keep.draft?.version === null && paints(keep.draft.tool)) view.act("settle");
    if (keep.pluck) view.act("release");
    keep.draft = keep.cursor = keep.over = keep.strum = keep.pluck = null;
    return true;
  },
  over(p, state) {
    const { frame, params, keep } = state;
    const at = places(state);
    keep.over = reach(p, frame, at)?.level ?? null;
    strum(p, state, at);
    keep.cursor = (paints(params.tool) || params.tool === "pluck") && at.on.inside(p.x, p.y) ? at.on.find(p.x, p.y) : null;
    return true;
  },
  leave(p, { keep }) {
    keep.over = keep.cursor = keep.strum = null;
    return true;
  },
  /** Up and down go from level to level, Home to the lowest. Left and right are the pitch wheel, for as long as they are held. */
  key(key, { params, keep }, view) {
    keep.quiet = null;
    if (key === "ArrowRight" || key === "ArrowLeft") {
      if (params.sound === "on") wake();
      view.act("bend", key === "ArrowRight" ? 1 : -1);
      view.press(true);
      keep.wheel = key;
      return true;
    }
    if (params.sound === "on") wake();
    if (key === "ArrowUp" || key === "ArrowDown") view.act("step", key === "ArrowUp" ? 1 : -1);
    else if (key === "Home") view.act("pick", 0);
    else return false;
    return true;
  },
  /** The wheel springs back when its key comes up, or when the page has lost sight of the key. */
  lift(key, { keep }, view) {
    if (!keep.wheel || (key && key !== keep.wheel)) return false;
    keep.wheel = null;
    view.act("bend", 0);
    view.press(false);
    return true;
  },
};

// --- the picture -----------------------------------------------------------------------------------------------------------------------------
const lines = (c, on, all, style, width, dash = []) => {
  c.beginPath();
  for (let k = 0; k < all.length; k += 4) {
    c.moveTo(...on.put(all[k], all[k + 1]));
    c.lineTo(...on.put(all[k + 2], all[k + 3]));
  }
  c.setLineDash(dash);
  c.strokeStyle = style;
  c.lineWidth = width;
  c.stroke();
  c.setLineDash([]);
};
const meV = (E, mev) => {
  const v = E * mev;
  return `${signed(v, abs(v) < 9.95 ? 1 : 0)} meV`;
};

function draw(c, state) {
  const { frame, params, theme, keep, ratio } = state;
  const { grid, chosen, energies, walls, drawn, outline, finds, area } = frame;
  const at = places(state);
  const { on } = at;
  const { k, turned } = on;
  const thick = max(1.6, min(0.055 * k, 3));
  if (keep.draft?.version !== null && keep.draft?.version !== frame.version) keep.draft = null;
  const draft = keep.draft ?? null;

  // The wave, with the ground under it.
  const corner = [on.put(grid.x[0] - grid.dx / 4, grid.y[0] - grid.dy / 4), on.put(grid.x[grid.nx - 1] + grid.dx / 4, grid.y[grid.ny - 1] + grid.dy / 4)];
  const [left, right] = [min(corner[0][0], corner[1][0]), max(corner[0][0], corner[1][0])];
  const [up, down] = [min(corner[0][1], corner[1][1]), max(corner[0][1], corner[1][1])];
  const painting = draft && paints(draft.tool);
  const ground = painting ? repaint(frame, keep) : frame.V;
  if (drawn === 1) {
    drawTable(c, {
      grid, data: frame.data, V: ground, version: `${frame.version} ${frame.struck > 0} ${ground.length}`, crop: { i0: 0, i1: grid.nx, j0: 0, j1: grid.ny },
      on: { turned, at: [left, up, right - left, down - up] }, theme, keep, gain: finds ? 0.14 * sqrt(area) : min(1.15 * sqrt(area), frame.parts ? 2.4 / highest(frame.data) : Infinity), tallest: 200 / frame.mev,
    });
    // Next to a wall the smoothed wave can run over it by a hair.
    if (finds) {
      c.fillStyle = theme.strong;
      const r = max(0.9, 1.1 * min(1.4, k / 40)) * (ratio > 1.5 ? 0.9 : 1);
      for (let q = 0; q < finds.length; q += 2) {
        const [x, y] = on.put(finds[q], finds[q + 1]);
        c.fillRect(x - r, y - r, 2 * r, 2 * r);
      }
    } else if (!painting) lines(c, on, frame.lines, theme.veil(0.6), max(0.6 * thick, 1), [3, 4]);
    lines(c, on, walls, draft && !painting && draft.tool === "draw" ? theme.rule : theme.strong, thick);
  } else {
    // A hand that nobody sees draws the first box.
    c.font = `15px ${SANS}`;
    c.fillStyle = theme.ink;
    c.textAlign = "left";
    c.fillText("Draw a box of any shape", on.at[0] + 6, on.at[1] + 16);
    for (const { points } of outline) {
      const n = max(2, round(drawn * points.length));
      polyline(c, [...points.slice(0, n), ...(drawn > 0.98 ? [points[0]] : [])].map((p) => on.put(...p)), theme.strong, thick);
    }
  }
  if (draft && !painting) {
    const way = draft.points.map((p) => on.put(...p));
    polyline(c, way, theme.strong, thick, draft.tool === "cut" ? [7, 5] : []);
    if (way.length > 2) polyline(c, [way.at(-1), way[0]], theme.soft, 1.2, [3, 5]);
  }
  if (keep.cursor) disc(c, ...on.put(...keep.cursor), (params.size / 2) * k, null, theme.veil(0.75), 1.25);

  // How long two nanometres are.
  const [bx, by] = [on.at[0] + 6, on.at[1] + on.at[3] - 8];
  polyline(c, [[bx, by - 4], [bx, by], [bx + 2 * k, by], [bx + 2 * k, by - 4]], theme.soft, 1);
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  c.fillText("2 nm", bx + 2 * k + 7, by + 1);
  if (drawn === 1) {
    c.font = `15px ${SANS}`;
    c.fillStyle = theme.ink;
    if (frame.parts) c.fillText(`${chosen.length} levels at once`, on.at[0] + 6, on.at[1] + 16);
    else c.fillText(chosen.length > 1 ? `Levels ${[...chosen].sort((a, b) => a - b).map((n) => n + 1).join(" + ")}` : `Level ${chosen[0] + 1}`, on.at[0] + 6, on.at[1] + 16);
    c.fillStyle = theme.soft;
    c.font = `13px ${SANS}`;
    c.fillText(frame.parts ? `${meV(middle(frame), frame.mev)} on average` : chosen.length > 1 ? "added together" : meV(energies[chosen[0]], frame.mev), on.at[0] + 6, on.at[1] + 34);
  }
  ladder(c, state, at);
}
/** The largest size of a wave: a spot rises far above the rest, and must not blind the picture. */
const highest = (data) => {
  let most = 1e-9;
  for (let q = 0; q < data.length; q += 2) most = max(most, data[q] ** 2 + data[q + 1] ** 2);
  return sqrt(most);
};
/** The mean energy of what is there. */
const middle = ({ chosen, energies, parts }) => chosen.reduce((s, n, k) => s + energies[n] * (parts ? parts[k] ** 2 : 1 / chosen.length), 0);
/** The painted ground on the grid of the box that is there, while the brush is still down. */
function repaint({ grid, sheet, version }, keep) {
  if (keep.brushed?.version !== version) {
    const V = new Float32Array(grid.nx * grid.ny);
    for (let i = 0, q = 0; i < grid.nx; i++) for (let j = 0; j < grid.ny; j++, q++) V[q] = height(sheet, grid.x[i], grid.y[j]);
    keep.brushed = { version, V };
  }
  return keep.brushed.V;
}

function ladder(c, { frame, theme, keep }, at) {
  const { x, w, y, h } = at.ladder;
  const { rungs: all, zero } = rungs(frame, at.ladder);
  const { chosen, drawn, parts } = frame;
  if (at.arrow) {
    for (const way of [1, -1]) {
      const [mx, my] = [x + w / 2, way > 0 ? y - 20 - at.arrow / 2 : y + h + 8 + at.arrow / 2];
      c.strokeStyle = theme.line;
      c.lineWidth = 1;
      c.strokeRect(x, my - at.arrow / 2 + 3, w, at.arrow - 6);
      polyline(c, [[mx - 8, my + 4 * way], [mx, my - 4 * way], [mx + 8, my + 4 * way]], theme.ink, 2);
    }
  }
  if (drawn < 1) return;
  c.font = `12px ${SANS}`;
  c.textAlign = "left";
  c.fillStyle = theme.soft;
  c.fillText("energy", x, y - 8);
  if (zero < y + h - 1) polyline(c, [[x, zero], [x + w, zero]], theme.rule, 1, [2, 4]);
  all.forEach(({ x0, x1, y: v }, n) => {
    const ringing = max(0, 1 - (performance.now() - (keep.rang?.[n] ?? -1e9)) / 500); // a level just sounded by a hand going past
    if (parts || !chosen.includes(n)) polyline(c, [[x0, v], [x1, v]], n === keep.over || ringing ? theme.ink : theme.bar, max(n === keep.over ? 2.5 : 1.25, 5 * ringing));
  });
  // Of a spot, each level is as long as its share, against the largest.
  if (parts) chosen.forEach((n, k) => polyline(c, [[all[n].x0, all[n].y], [all[n].x0 + (all[n].x1 - all[n].x0) * (parts[k] / parts[0]) ** 2, all[n].y]], theme.strong, 4.5));
  c.textAlign = "right";
  c.fillStyle = theme.ink;
  let last = null; // the numbers of levels too close for a line each share one
  for (const n of [...new Set([...(parts ? chosen.slice(0, 3) : chosen), ...(all[keep.over] ? [keep.over] : [])])].sort((a, b) => a - b)) {
    const { x0, x1, y: v } = all[n];
    if (!parts && chosen.includes(n)) {
      polyline(c, [[x0, v], [x1, v]], theme.strong, 4.5);
      disc(c, x0, v, 4.5, theme.strong);
    }
    if (last && last.y - v < 13) last.text += `, ${n + 1}`;
    else {
      if (last) c.fillText(last.text, x - 9, last.y + 4);
      last = { text: String(n + 1), y: v };
    }
  }
  if (last) c.fillText(last.text, x - 9, last.y + 4);
}
/** The picture, and beside it the notes: one for each state that is newly picked, while sound is on. A spot sounds all its states, each as loud as its share. */
const heard = (picture) => ({
  ...picture,
  live(element, again) {
    const it = picture.live(element, again);
    let last = null;
    let wheel = 0;
    return {
      ...it,
      draw(state) {
        const { frame, params, keep } = state;
        const how = heardAs(frame, params);
        const now = `${frame.struck} ${params.sound} ${how}`;
        const slid = frame.chosen[0] === keep.quiet; // the level that a slide along the ladder ended on, which has sounded
        const fresh = now !== last && last !== null && (keep.quiet ?? null) === null;
        if ((fresh || frame.wheel !== wheel) && params.sound === "on" && frame.drawn === 1) {
          // Each tone is known by its box, for which its highest level at rest stands, by its level and by the way of hearing it, so that
          // the wheel carries it along and a new state does not.
          const alone = 0.6 / sqrt(frame.chosen.length);
          ring(frame.chosen.map((n, k) => [`${frame.rest.high} ${n} ${how}`, pitch(frame, how, n), frame.parts ? frame.parts[k] ** 2 : alone, WAVES[frame.rest.voices[n]]]).filter(([, f]) => f));
        }
        wheel = frame.wheel;
        if (slid) keep.quiet = null;
        if (frame.drawn === 1) last = now;
        return it.draw(state);
      },
    };
  },
});

/** How many states lie below each energy, and what the area and the length of the walls alone say about that. */
function chart(c, { frame, theme, w, h }) {
  const { energies, chosen, painted } = frame;
  const n = energies.length;
  const [left, right, top, base] = [30, w - 6, 8, h - 22];
  const most = energies[n - 1] * 1.04;
  const low = min(energies[0], 0);
  const X = (E) => left + ((E - low) / (most - low)) * (right - left);
  const Y = (count) => base - (count / (n + 1)) * (base - top);
  polyline(c, [[left, top], [left, base], [right, base]], theme.rule, 1);
  const steps = [[X(low), Y(0)]];
  energies.forEach((E, i) => steps.push([X(E), Y(i)], [X(E), Y(i + 1)]));
  steps.push([right, Y(n)]);
  polyline(c, steps, theme.strong, 1.75);
  if (!painted) polyline(c, Array.from({ length: 80 }, (_, i) => (most * i) / 79).map((E) => [X(E), max(Y(weyl(E, frame)), top)]), theme.soft, 1.5, [5, 4]);
  for (const k of chosen) disc(c, X(energies[k]), Y(k + 1), 4, theme.strong);
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  c.fillText(String(n), left - 6, Y(n) + 4);
  c.fillText("0", left - 6, base + 4);
  c.fillText("energy", right, h - 6);
}

// --- words ---------------------------------------------------------------------------------------------------------------------------------------
const times = (r) => (r < 9.995 ? r.toFixed(2) : r.toFixed(1));
const nth = (n) => (n === 1 ? "lowest" : `${n}${n % 100 > 10 && n % 100 < 14 ? "th" : ["th", "st", "nd", "rd"][n % 10] ?? "th"} lowest`);
/** How many levels share an energy with this one, near enough that nobody could tell. */
const alike = ({ energies }, n) => Array.from(energies).filter((E, k) => k !== n && abs(E - energies[n]) < 0.002 * abs(energies[n])).length;

function story(frame, params) {
  const { event, chosen, energies, painted, drawn, show, mev } = frame;
  const n = chosen[0];
  if (frame.wheel) return `The box is ${frame.wheel > 0 ? "squeezed" : "stretched"} one way, so ${frame.wheel > 0 ? "every level goes up" : "every level goes down"}: most for the states with the most movement that way. That is what pulls two states of one energy apart. Let go, and it springs back.`;
  if (drawn < 1) return "Someone draws a box. Press on the sheet and draw one of your own.";
  if (event === "small") return "That has too little room in it for a box, so the one before is still here. Draw a loop as wide as a finger or more.";
  if (event === "outside") return "That is outside the walls. Press inside them to put the particle there.";
  if (frame.parts && chosen.length > 1) {
    return `You put the particle down in a small spot. No single state looks like that: it takes ${chosen.length} of them, and the bars on the ladder show how much of each. Let go, and their phases run apart, so the spot spreads and bounces off the walls.`;
  }
  if (chosen.length > 1) {
    return `${chosen.length} states at once. Each stands still by itself, but together they move, because their phases turn at different speeds and what adds up here cancels there a moment later.`;
  }
  const what = `This is the ${nth(n + 1)} of the energies that fit in this box. `;
  const same = alike(frame, n);
  if (same) return `${what}${same === 1 ? "Another state has" : `${same} others have`} the same energy, so the same pitch, and only their waveforms tell them apart here. Squeeze the box, with the right arrow key or the button, and they part.`;
  if (n === 0) return `${what}Even here the particle is not at rest: it has ${meV(energies[0], mev)} left that nothing can take away, because it is shut in.`;
  if (painted && event === "ground") return `${what}The ground you painted has moved the levels. Those that keep clear of it hardly notice.`;
  if (params.view === "finds") return `${what}Each dot is where the particle turned up in one box made ready anew. The empty lines between them are where the wave is zero.`;
  return `${what}The dashed lines are where the particle is never found. ${show ? "Press on the sheet to draw a box of your own." : "The higher the energy, the closer they lie."}`;
}
const words = (frame, params, n) => {
  const how = heardAs(frame, params);
  const f = pitch(frame, how, n);
  const wave = frame.rest.voices[n] ? `, as a ${WAVES[frame.rest.voices[n]]} wave` : "";
  if (f === null) return how === "drum" ? "none" : "none: it has nowhere to fall";
  if (how === "energy") return `${round(f)} Hz, ${times(hertz(frame)).replace(/\.?0+$/, "")} for each meV${f < 30 ? ", too low to hear" : wave}`;
  return `${round(f)} Hz${f < 30 ? ", too low to hear" : f > 12000 ? ", too high to hear" : wave}${how === "light" ? `, ${octaves(frame)} octaves down` : ""}`;
};

export default define({
  name: "eigenstates",
  title: "Eigenstate sandbox",
  tab: "Eigenstates",
  shape: "full",
  kind: "games",
  line: "Draw a box of any shape, and see and hear the quantum states that fit inside.",
  thumb: { from: 0.3, to: 13.8, seconds: 8, width: 520 },
  modes: "tool",
  params: {
    tool: choice("What your finger does", [["draw", "Draw"], ["add", "Add"], ["cut", "Cut"], ["hill", "Hill"], ["dip", "Dip"], ["pluck", "Pluck"]], "draw", { look: true }),
    start: choice("Start from", Object.entries(BOXES).map(([name, [text]]) => [name, text]), "pebble"),
    mix: choice("A press on a level", [["one", "Shows that state"], ["many", "Adds it to the others, or takes it out"]], "one"),
    view: choice("Show", [["wave", "The wave"], ["finds", "Where the particle turns up"]], "wave"),
    strength: range("Height of a hill, depth of a dip", [5, 400, 5], 60, { text: (v) => `${v} meV` }),
    mass: range("Mass of the particle, against a free electron", [0.02, 2, 0.001], 1, {
      advanced: true, exact: true, log: true, text: (v) => String(+v.toFixed(3)), note: "In a crystal an electron moves as if it were lighter: 0.067 in gallium arsenide, of which many real boxes of this kind are made. All energies go as one over it.",
    }),
    size: range("Brush, or spot to pluck", [0.6, 5, 0.2], 2, { text: (v) => `${v.toFixed(1)} nm` }),
    note: choice("What you hear", [["energy", "Energy: twice as much is an octave up"], ["drum", "A drum of this shape"], ["light", "The light it gives off, brought down to where ears are"]], "energy"),
    sound: choice("Sound", [["off", "Off"], ["on", "On"]], "on", { look: true, when: () => false }), // a button on the picture. Nothing sounds before a first press
  },
  clock: { unit: "s", step: 0.25, most: 0.12, pace: () => 1 },
  still: DRAW + 9 * EACH + 0.4,
  heavy: true, // a new box takes a few tenths of a second
  backends: ["rust", "js"], // Rust finds the states of a new shape in about half the time, or a quarter in Safari
  simulate: (params, { random }) => new Box(params, { random }),
  readings: ({ energies, chosen, area, edge, mev }) => ({ level: chosen[0] + 1, energy: energies[chosen[0]] * mev, lowest: energies[0] * mev, area, edge }),
  again: { label: "Climb", act: "climb", play: true },
  sound: { needed: true, setting: "sound" },
  buttons: [
    { label: "Mix", set: () => ({ mix: "many" }), when: ({ mix }) => mix === "one" },
    { label: "Unmix", set: () => ({ mix: "one" }), when: ({ mix }) => mix === "many" },
    { label: "Sound", set: () => (wake(), { sound: "on" }), when: ({ sound }) => sound === "off" },
    { label: "Mute", set: () => ({ sound: "off" }), when: ({ sound }) => sound === "on" },
    { label: "Squeeze", set: () => (wake(), {}), hold: ["bend", 1], release: ["bend", 0] },
    { label: "Undo", act: "undo", off: ({ undo }) => undo === 0 },
  ],
  pictures: {
    stage: heard(canvas(draw, {
      hand,
      hint: "Drag to draw another box, or press in this one to put the particle there.",
      label: "A box seen from above with a quantum state in it, and beside it a ladder of the energies that fit. Drag on the sheet to draw another box, or press inside the box to put the particle there. Press a rung for its state, or go along the ladder to hear them all. With the keyboard, the up and down arrows go from level to level, the right arrow squeezes the box while it is held and the left one stretches it, and ready boxes are among the settings below.",
    })),
    chart: canvas(chart, { label: "How many states lie below each energy: a staircase, and through it a dashed curve worked out from the area and the length of the walls alone." }),
  },
  words: [
    "Draw a closed shape with a finger or the mouse. It becomes a box a few nanometres across with one electron in it, and the ladder beside it shows every energy the electron can have in there. Add and Cut change the box, and Hill and Dip the ground in it.",
    "Go along the ladder to play it: each level sounds, higher for more energy. Press inside the box to put the electron in that spot, and you hear every state it takes to make it. With Pluck you can drag the spot about. After a press on the picture, the left and right arrow keys are a pitch wheel.",
    STORY,
  ],
  tell: (frame, params) => {
    const { chosen, energies, area, edge, painted, mev } = frame;
    const n = chosen[0];
    const E = chosen.map((k) => energies[k]);
    const gap = (max(...E) - min(...E)) * mev;
    return {
      story: story(frame, params),
      figure: frame.parts ? [meV(middle(frame), mev), "mean energy of the spot"] : chosen.length > 1 ? [meV(E.reduce((s, e) => s + e, 0) / E.length, mev), "mean energy of the mix"] : [meV(E[0], mev), `energy of level ${n + 1}`],
      key: painted ? "How many states lie below each energy." : "How many states lie below each energy. Dashed: what the area and the length of the walls alone say.",
      rows: [
        frame.parts ? ["Most of all", `level ${n + 1}, ${round(100 * frame.parts[0] ** 2)}%`] : chosen.length > 1 ? ["Its fastest beat takes", gap > 1e-6 ? `${(PLANCK / gap).toFixed(0)} fs, slowed down to 4 s` : "for ever: one energy"]
          : ["Against the lowest level", energies[0] > 0 ? `${times(E[0] / energies[0])} times` : "–"],
        ...(frame.parts && frame.spread > 0 ? [["One second here", `${(PLANCK / (frame.spread * mev * SLOW)).toFixed(1)} fs in the box`], [`Of the spot, in ${LEVELS} levels`, `${round(100 * frame.caught)}%`]] : []),
        ["Area", `${area.toFixed(1)} nm²`],
        ["Length of the walls", `${edge.toFixed(1)} nm`],
        [{ energy: "As a note", drum: "On a drum of this shape", light: "As light" }[heardAs(frame, params)], chosen.length > 1 ? `${chosen.length} notes together` : words(frame, params, n)],
      ],
    };
  },
  leavesOut: "The electron's spin, and any other electrons. The walls are infinitely high, and behind real ones each level lies a little lower. Levels above the 24th are not shown.",
  notes: [
    ["What is computed", `The lowest ${LEVELS} solutions of the Schrödinger equation for one electron between hard walls, on a grid that fits itself to your box with some 4,200 points inside. Against the exact answers for a square, a circle and half a square, the lowest level is right to 0.1% and all of them to 0.8%. A box with sharp inward corners, or a door only a few points wide, comes out less exact.`],
    ["What you hear", `The phase of a state turns $E/h$ times a second, so its pitch goes with its energy. Real turns are far too fast to hear. Here 1 meV is ${HERTZ} Hz, some 15 billion times slower, and for a very small box whole octaves less. Energy is counted from the floor, or from the bottom of the deepest dip. Browsers let nothing sound before you have pressed something.`],
    ["Putting it in one spot", `Pressing inside the box makes a Gaussian, whose chance has fallen to a third at the rim of the circle that shows with Pluck, and works out its overlap with each of the ${LEVELS} states. The square of an overlap is that state's share, and that is how loud its note is and how long its bar on the ladder. Higher states than these are left out, and the figures say how much of the spot is in the ones there are. Let go, it moves by the Schrödinger equation, slowed down.`],
    ["Two states, one pitch", "A box that looks the same turned or flipped often has pairs of states with one energy. Any one state is a pure tone, so by ear they are the same. To tell them apart, the second of a pair sounds here as a triangle wave, and a third as a square one. That is a label and not physics."],
    ["The pitch wheel", `Hold the right arrow key and the box is squeezed one way, by up to ${round(100 * (1 - exp(-WHEEL.most)))}%, and with the left one it is stretched. A shorter way to go is a higher energy, so all levels move, and those that move most along that way move most. Pairs come apart, and close to one another they beat. The states follow the box as if it moved slowly. Their energies come from a mixture of the ${LEVELS + 12} lowest, and are within about 2% of a fresh solution.`],
    ["A drum, but not its pitch", "An ideal drum skin of the same shape has exactly these patterns, since both solve one equation. Their numbers differ: a quantum energy goes with the square of the wavenumber, and a drum's pitch with the wavenumber itself. So a level four times as high in energy is two octaves up here, and one octave up on the drum. Pick the drum under What you hear to compare."],
    ["The light it gives off", "An electron that falls from a level to the lowest one can give off light, whose frequency is the difference in energy over Planck's constant. For a box this size that is infrared. Pick it under What you hear, and it is brought down by some thirty octaves, all levels alike, so that the intervals stay true. With hills or dips in the box there is no drum to compare, so its notes go with the energy too."],
    ["Colour and lines", "Colour is the phase of the wave, brightness its size, dimmed while a spot is much brighter than a state. A single state only turns through the colours, all at once, and faster the higher its energy: nothing about where the particle is changes. Along the dashed lines the wave is zero, and its two sides are half a turn apart."],
    ["Two boxes that sound the same", "Twin A and Twin B have different shapes and the same energies, level by level. They answered a famous question, whether one can hear the shape of a drum: no. What you can hear is the area and the length of the walls, as the dashed curve in the chart shows. C. Gordon, D. Webb and S. Wolpert, Bull. Am. Math. Soc. 27, 134 (1992). The grid gives the two the same ladder to about 0.2%."],
    ["Real boxes like this", "Fences of single atoms on a metal surface hold electrons in just this way, and a microscope can see the rings inside. So do quantum dots, whose colour is set by their size. Real walls are not infinitely high, so real levels lie a little lower than these."],
  ],
});
