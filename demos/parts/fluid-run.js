// The simulation behind demos/quantum-fluid.js: the settings turned into what acts on the fluid of js/fluid.js, and what is measured on it while it runs.

import { Directions, Fluid, likeness, rubidium, soundAt } from "../../js/fluid.js";
import { chosen } from "../kit/define.js";
import { qm } from "../kit/qm.js";
import { webgpu } from "../kit/where.js";

const { PI } = Math;
/** In steps of the fluid: between two looks for vortices, two sums of the energies, two spectra, two with the phase in them, which take longer, and two sums of what goes between the scales. */
export const EVERY = { vortices: 4, energies: 8, spectra: 48, phased: 144, flux: 288 };
export const NANOKELVIN = 47.992430; // for each kHz·h
const EDGE = 20; // cells of the grid that the walls and the dark outside them take, at least
const SCALES = 8; // where the flow of energy is told
const TRAIL = 26;
const KEEP = 5; // in the average of what goes between the scales, how many sums count
const POINTS = 110; // of a spectrum
const LEAST = 0.4; // the inner radius of a ring against the outer one
export const PARTS = ["vortical", "sound", "pressure", "squeezed"];
/** What stands in a row of the history: a time, the energies, how many vortices, and their running average. */
export const ROW = 7;
const ROWS = 2000;
export const ANY = 150; // µm: at this length the band of the loop has no upper end

/** The grid for a box of `side` healing lengths. */
export function gridFor(side) {
  const n = [64, 128, 256].find((n) => side / (n - EDGE) <= 1.12) ?? 512;
  // No finer than need be, since the longest step in time goes with the square of it: a small box has more of the dark around it.
  const cells = Math.min(2 * Math.round(side / 1.9), 2 * Math.floor((n - EDGE) / 2));
  const dx = side / cells;
  return { n, dx, dt: Math.min(0.25 * dx * dx, 0.3) };
}
/** How dense a gas squeezed by so many kHz is whose healing length is this many µm. */
export const densityFor = ({ healing, squeeze }) => 1 / (rubidium({ density: 1, squeeze }).push * healing * healing);

/** Where vortices start: [{ x, y, sign }], in shares of the box. `side` is how many healing lengths that has. */
export function startOf({ start, vortices, groups }, random, side = 200) {
  const half = Math.round(vortices / 2);
  const out = [];
  const apart = (x, y, least) => out.every((v) => Math.hypot(v.x - x, v.y - y) > least);
  if (start === "random" || start === "same") {
    const least = 0.45 / Math.sqrt(2 * half);
    for (let tries = 0; out.length < 2 * half && tries < 20000; tries++) {
      const [x, y] = [0.9 * random() - 0.45, 0.9 * random() - 0.45];
      if (apart(x, y, tries < 10000 ? least : least / 2)) out.push({ x, y, sign: start === "random" && out.length % 2 === 0 ? -1 : 1 });
    }
    return out;
  }
  if (start === "pairs") {
    // Of opposite signs, about six healing lengths apart, turned any way.
    const [wide, least] = [6 / side, Math.min(0.55 / Math.sqrt(half), 14 / side)];
    for (let tries = 0; out.length < 2 * half && tries < 20000; tries++) {
      const [x, y, a] = [0.88 * random() - 0.44, 0.88 * random() - 0.44, 2 * PI * random()];
      if (!apart(x, y, tries < 10000 ? least : least / 2)) continue;
      const [u, v] = [(wide / 2) * Math.cos(a), (wide / 2) * Math.sin(a)];
      out.push({ x: x + u, y: y + v, sign: 1 }, { x: x - u, y: y - v, sign: -1 });
    }
    return out;
  }
  if (start === "clusters") {
    const least = 0.3 / Math.sqrt(half);
    for (const sign of [1, -1]) {
      for (let made = 0, tries = 0; made < half && tries < 20000; tries++) {
        const [r, a] = [0.19 * Math.sqrt(random()), 2 * PI * random()];
        const [x, y] = [0.23 * sign + r * Math.cos(a), 1.3 * r * Math.sin(a)];
        if (!apart(x, y, least * 0.99 ** (tries / 5))) continue;
        out.push({ x, y, sign });
        made++;
      }
    }
    return out;
  }
  if (start !== "groups") return [];
  // A chessboard of groups that turn opposite ways, none of them quite in its place or quite round, or the board would keep still for long.
  // `half` of each sign, shared out over the groups of that sign as evenly as they go.
  const share = half / (groups ** 2 / 2);
  const least = 0.5 / groups / Math.sqrt(Math.ceil(share));
  const nth = [0, 0];
  for (let i = 0; i < groups; i++) {
    for (let j = 0; j < groups; j++) {
      const q = nth[(i + j) % 2]++;
      const each = Math.round((q + 1) * share) - Math.round(q * share);
      const [X, Y] = [i, j].map((v) => (v + 0.5 + 0.16 * (random() - 0.5)) / groups - 0.5);
      for (let made = 0, tries = 0; made < each; tries++) {
        const [r, a] = [(0.38 / groups) * Math.sqrt(random()), 2 * PI * random()];
        const [x, y] = [X + r * Math.cos(a), Y + r * Math.sin(a)];
        if (Math.max(Math.abs(x), Math.abs(y)) > 0.47 || !apart(x, y, least * 0.99 ** (tries / 5))) continue;
        out.push({ x, y, sign: (i + j) % 2 ? 1 : -1 });
        made++;
      }
    }
  }
  return out;
}
/** A place in a square with sides from −½ to ½ as one in a disc or a ring of the same width. */
function rounded({ x, y, sign }, trap) {
  const [u, v] = [2 * x, 2 * y];
  const [a, b] = [u * Math.sqrt(1 - (v * v) / 2), v * Math.sqrt(1 - (u * u) / 2)];
  const r = Math.hypot(a, b) || 1e-9;
  const to = trap === "ring" ? 0.5 * (LEAST + 0.06 + (0.94 - LEAST) * r) : r / 2;
  return { x: (a / r) * to, y: (b / r) * to, sign };
}
/** To and fro between −1 and 1 at an even pace. */
const swing = (t) => 4 * Math.abs((((t / 4 + 0.25) % 1) + 1) % 1 - 0.5) - 1;
const cools = (p) => p.loop === "all" || p.loop === "camera";

export class Stirred {
  t = 0;
  count = 0;
  /** `rows` are js/fluid.js's passes in Rust, and `gpu` a graphics card, whose steps come back as promises. `by` is what is asked to do the work. */
  constructor(params, { random, rows = null, gpu = null, by = "js" }) {
    if (by === "rust" && !rows) throw new Error("this browser's WebAssembly has no SIMD, which the fluid needs");
    this.random = random;
    const { box, squeeze } = params;
    this.density = densityFor(params);
    this.unit = rubidium({ density: this.density, squeeze });
    const side = (this.side = box / this.unit.length);
    const { n, dx, dt } = gridFor(side);
    const work = rows?.(n);
    const fluid = (this.fluid = new Fluid({ n, dx, dt, box: side, rows: work }));
    this.step = dt * this.unit.time; // ms
    this.kelvin = (this.unit.energy * NANOKELVIN) / side ** 2; // nK for each atom, for the energy that js/fluid.js counts as 1, in the square box
    this.scales = Array.from({ length: SCALES }, (_, i) => ((2 * PI) / side) * (0.62 * side * 0.075) ** (i / (SCALES - 1)));
    this.phases = Array.from({ length: 64 }, () => 2 * PI * random());
    this.held = { x: 0, y: 0, height: 0, speed: 0, path: [] };
    this.hand = null;
    if (params.trap !== "box") this.#round(params.trap);
    this.#stand(params);
    if (params.trap !== "box") this.kelvin *= side ** 2 / fluid.atoms();
    const [low, high] = [PI / side, Math.min(2.7, (0.96 * PI) / dx)];
    this.ways = new Directions(n, dx, Array.from({ length: POINTS }, (_, i) => low * (high / low) ** (i / (POINTS - 1))), work);
    this.rest = fluid.energies(); // what is left of the edges of the box, which are always there
    this.#begin(params);
    fluid.t = 0;
    this.#act(params);
    this.tracks = [];
    this.changes = { made: 0, lost: 0 };
    this.history = new Float32Array(ROW * ROWS);
    this.rows = 0;
    this.most = { spectrum: 0, squeezed: 0, vortical: 0, sound: 0, pressure: 0, number: 0 }; // the most there has been, so that no axis of a chart goes to and fro
    this.flows = this.scales.map((K) => ({ K, held: 0, up: 0, pressure: 0, beams: 0, loop: 0 }));
    this.sums = 0;
    this.mean = null;
    this.number = null;
    this.#find();
    this.#sort();
    this.#weigh();
    this.#tally();
    this.rust = Boolean(rows);
    if (gpu) this.ready = this.#borrow(gpu);
  }
  /** Has a graphics card take the steps from here on. */
  async #borrow(device) {
    const { fluid } = this;
    const { splitStep } = await webgpu();
    const grid = qm.Grid2D.periodic({ n: fluid.n, length: fluid.grid.side });
    const card = await splitStep({ grid, V: fluid.walls.map((v) => v - 1), dt: fluid.dt, g: 1 }, { device });
    if (card.on !== "gpu") throw new Error(card.why);
    if (this.gone) return card.destroy();
    fluid.lend(this.card = card);
  }
  destroy() {
    this.gone = true;
    this.card?.destroy();
  }
  /** What does the work instead of the card, where it cannot, and why. */
  get instead() {
    return this.card && this.fluid.near ? { backend: this.rust ? "rust" : "js", why: this.fluid.near } : null;
  }
  set(params, changed) {
    if (["box", "healing", "squeeze", "trap", "flow", "start", "vortices", "groups", "shake"].some((k) => changed.includes(k))) return false;
    if (changed.includes("barrier")) this.#stand(params);
    if (changed.includes("spectrum")) this.mean = null;
    this.#act(params, changed);
    if (changed.includes("spectrum")) this.#sort();
    return true;
  }
  /** Round walls in the square box, with a hole in the middle for a ring. */
  #round(trap) {
    const { fluid, side } = this;
    const { grid: { x }, n } = fluid;
    const R = side / 2 - 1;
    const V = new Float64Array(n * n);
    for (let i = 0, q = 0; i < n; i++) {
      for (let j = 0; j < n; j++, q++) {
        const r = Math.hypot(x[i], x[j]);
        V[q] = 2.5 * (1 + Math.tanh(r - R) + (trap === "ring" ? 1 - Math.tanh(r - LEAST * R) : 0));
      }
    }
    fluid.enclose(V);
    this.radius = R;
  }
  #begin(params) {
    const { fluid, side, random } = this;
    const { start, trap, vortices, shake, flow } = params;
    if (start === "quench") fluid.quench(Math.max(side * Math.sqrt(0.9 / (4 * PI * vortices)), 2), random);
    if (start === "storm") fluid.shake({ strong: 5, k: (2 * PI * 4) / side, random });
    if (trap === "ring" && flow > 0) fluid.wind(flow);
    const at = startOf(params, random, side).map((v) => (trap === "box" ? v : rounded(v, trap))).map(({ x, y, sign }) => ({ x: x * side, y: y * side, sign }));
    if (at.length) {
      if (trap === "box") fluid.imprint(at);
      else fluid.imprintRound(at, this.radius);
    }
    if (shake > 0) fluid.shake({ strong: shake, k: 0.22, wide: 0.09, random });
  }
  /** What stands still in the box. */
  #stand({ barrier }) {
    const { fluid, side } = this;
    const { grid: { x }, n } = fluid;
    if (barrier === "none") return fluid.block(null);
    const V = new Float64Array(n * n);
    if (barrier === "wall") {
      // Across the middle, with two gates in it.
      for (let i = 0, q = 0; i < n; i++) {
        for (let j = 0; j < n; j++, q++) {
          const gate = Math.min(Math.abs(x[j] - side / 4), Math.abs(x[j] + side / 4)) / side;
          V[q] = 3 * Math.exp(-2 * (x[i] / 5) ** 2) / (1 + Math.exp((0.05 - gate) * side));
        }
      }
    } else {
      const many = 5;
      for (let a = 0; a < many * many; a++) {
        const [X, Y] = [a % many, Math.floor(a / many)].map((v) => ((v + 0.5) / many - 0.5) * side);
        for (let i = 0, q = 0; i < n; i++) for (let j = 0; j < n; j++, q++) V[q] += 3 * Math.exp((-2 * ((x[i] - X) ** 2 + (x[j] - Y) ** 2)) / 36);
      }
    }
    fluid.block(V);
    if (this.count === 0) fluid.settle(6);
  }
  #rate(perSecond) {
    return (perSecond * this.unit.time) / 1000; // in units of c/ξ
  }
  #wave(length) {
    return (2 * PI * this.unit.length) / length;
  }
  /** How fast the loop makes sound of each wave number fade, against its rate: the band and how the potential goes with k, and for a lattice its one length. */
  #shape({ form, finest, coarsest, grating }) {
    const high = this.#wave(finest);
    const low = coarsest < ANY ? this.#wave(coarsest) : 0;
    if (form === "lattice") {
      const { dk } = this.fluid.grid;
      const K = Math.max(Math.round(this.#wave(grating) / dk), 1) * dk;
      const at = (a, b) => Math.abs(Math.abs(a) - K) < dk / 2 && Math.abs(b) < dk / 2;
      return { fastest: K, of: (k, kx, ky) => (kx === undefined ? Math.abs(k - K) < dk : at(kx, ky) || at(ky, kx) ? 1 : 0) };
    }
    const power = { scatter: 1, local: 2 }[form] ?? 0;
    return { fastest: high, of: (k) => (Math.min(k, high) / high) ** power * Math.exp(-((k / high) ** 6)) * (low ? 1 - Math.exp(-((k / low) ** 6)) : 1) };
  }
  /** The loop and the light, as the settings have them now. */
  #act(params, changed = null) {
    this.params = params;
    const { fluid, random } = this;
    const { loop: picked, rate, form, feed: fed, feedAt, depth, delay, light, efficiency, blur, kick, trust, memory, still } = params;
    this.on = this.count * this.step >= params.wait;
    const [loop, feed] = this.on ? [picked, fed] : ["off", 0];
    const mine = ["loop", "rate", "form", "finest", "coarsest", "grating", "feed", "feedAt", "depth", "delay", "light", "efficiency", "blur", "kick", "trust", "memory", "still", "wait"];
    if (!changed || mine.some((k) => changed.includes(k))) {
      const top = this.#rate(rate);
      fluid.warm(loop === "warm" ? top : 0);
      const at = this.#wave(feedAt);
      const cooled = loop === "all" || loop === "camera";
      const shape = this.#shape(params);
      const feeds = this.#rate(feed);
      const grow = (k) => (feed > 0 ? Math.exp(-(((k - at) / (0.15 * at)) ** 2) / 2) : 0);
      // How it goes with k, from 0 to 1, for the charts: below zero it feeds.
      const planned = cools(params) || params.feed > 0;
      const highest = Math.max(cools(params) ? rate : 0, params.feed);
      this.response = planned ? Array.from(this.ways.k, (k) => ((cools(params) ? rate * shape.of(k) : 0) - params.feed * Math.exp(-(((k - at) / (0.15 * at)) ** 2) / 2)) / highest) : null;
      // It has to look several times while the fastest wave that it acts on swings once.
      const fastest = soundAt(Math.max(cooled ? shape.fastest : 0, feed > 0 ? 1.3 * at : 0));
      const every = Math.max(Math.min(Math.round(0.5 / fluid.dt), Math.floor(1 / (fastest * fluid.dt))), 1) * (loop === "camera" ? 2 : 1);
      fluid.cool(cooled || feed > 0 ? {
        rate: (k, kx, ky) => (cooled ? top * shape.of(k, kx, ky) : 0) - feeds * grow(k),
        every, most: depth, random, switched: form === "switch",
        delay: Math.round(delay / (every * this.step)),
        camera: loop === "camera" ? this.#camera({ light, efficiency, blur, kick, trust, memory, still }) : null,
      } : null);
    }
    fluid.stir((t) => this.#beams(t));
    fluid.sway(this.#light(params));
  }
  /** `light` heats each atom by so many nK a second, or `kick` times as much. */
  #camera({ light, efficiency, blur, kick, trust, memory, still }) {
    const { unit } = this;
    const fine = blur / unit.length;
    const heat = this.#rate(light) / (unit.energy * NANOKELVIN);
    return { light: heat * 8 * PI * fine ** 4, efficiency: efficiency / 100, blur: fine, atoms: unit.atoms, kick, trust, memory: memory / unit.time, still: still / unit.time };
  }
  /** Light all over the box: a lattice whose depth swings, waves that run every way, or a slope that leans to and fro. */
  #light({ stir, swing: high, long, beat }) {
    const { side, phases } = this;
    const rise = (t) => Math.min(t / 30, 1);
    if (stir === "tilt") {
      const w = beat * soundAt(PI / side);
      return (t) => [{ tilt: [(rise(t) * high * Math.sin(w * t)) / (side / 2), 0] }];
    }
    const K = this.#wave(long);
    const w = beat * soundAt(K);
    if (stir === "lattice") return (t) => [{ kx: K, height: (rise(t) * high * Math.sin(w * t)) / 2 }, { ky: K, height: (rise(t) * high * Math.sin(w * t)) / 2 }];
    if (stir !== "random") return null;
    const many = 12;
    return (t) => Array.from({ length: many }, (_, i) => ({ kx: K * Math.cos(phases[i]), ky: K * Math.sin(phases[i]), height: (rise(t) * high) / Math.sqrt(2 * many), phase: phases[i + many] - w * t }));
  }
  #beams(t) {
    const { side, held, params: { stir, speed, beam, height, paddles }, phases } = this;
    const waist = Math.max(beam / this.unit.length, 1.5 * this.fluid.dx);
    const rise = Math.min(t / 30, 1); // so that switching on makes no bang
    const out = [];
    const put = (x, y) => out.push({ x, y, height: height * rise, waist });
    if (stir === "spoon") {
      const r = 0.29 * side;
      put(r * Math.cos((speed * t) / r), r * Math.sin((speed * t) / r));
    } else if (stir === "comb") {
      const reach = 0.42 * side;
      for (let i = 0; i < 5; i++) put((i % 2 ? 1 : -1) * reach * swing((speed * t) / reach + 1), ((i + 0.5) / 5 - 0.5) * 0.92 * side);
    } else if (stir === "paddles") {
      const r = (0.24 * side) / paddles;
      for (let a = 0; a < paddles * paddles; a++) {
        const [i, j] = [a % paddles, Math.floor(a / paddles)];
        const turn = phases[a] + (((i + j) % 2 ? 1 : -1) * speed * t) / r;
        put(((i + 0.5) / paddles - 0.5) * side + r * Math.cos(turn), ((j + 0.5) / paddles - 0.5) * side + r * Math.sin(turn));
      }
    }
    if (held.height > 0) out.push({ x: held.x, y: held.y, height: height * held.height, waist });
    return out;
  }
  /** A beam in somebody's hand, at a place in shares of the box, or null when it is let go. */
  hold(at) {
    if (at && !this.hand && this.held.height === 0) Object.assign(this.held, { x: at[0] * this.side, y: at[1] * this.side, path: [] });
    this.hand = at && at.map((v) => Math.min(Math.max(v, -0.48), 0.48) * this.side);
  }
  /** The beam follows the hand, but no faster than it may. */
  #follow(time) {
    const { hand, held, params: { follow } } = this;
    held.height = Math.min(Math.max(held.height + ((hand ? 1 : -1) * time) / 6, 0), 1);
    if (!hand) return;
    const [dx, dy] = [hand[0] - held.x, hand[1] - held.y];
    const far = Math.hypot(dx, dy);
    const by = far > 0 ? Math.min((follow * time) / far, 1) : 0;
    held.x += dx * by;
    held.y += dy * by;
    held.speed += 0.1 * ((far * by) / time - held.speed); // over about ten steps
    if (this.count % 8 === 0) {
      held.path.push(held.x, held.y);
      if (held.path.length > 160) held.path.splice(0, 2);
    }
  }
  /** Looks for vortices, and says which of them it has seen before. */
  #find() {
    const { tracks, fluid } = this;
    const now = fluid.vortices();
    const reach = 1.2 * EVERY.vortices * fluid.dt + 2 * fluid.dx;
    const free = new Set(now);
    for (const it of tracks) {
      let [best, near] = [null, reach * (1 + it.missed)];
      for (const v of free) {
        const d = v.sign === it.sign ? Math.hypot(v.x - it.x, v.y - it.y) : Infinity;
        if (d < near) [best, near] = [v, d];
      }
      if (best) {
        free.delete(best);
        [it.x, it.y, it.missed] = [best.x, best.y, 0];
        it.age++;
        if (it.age % 3 === 0) it.trail.push(best.x, best.y);
        if (it.trail.length > 2 * TRAIL) it.trail.splice(0, 2);
      } else it.missed++;
    }
    const first = tracks.length === 0 && this.count === 0;
    // One that is seen for a moment only, at a beam or a wall, counts neither as made nor as lost.
    this.changes.made += first ? 0 : tracks.filter((it) => it.age === 4 && it.missed === 0 && !it.told && (it.told = true)).length;
    this.changes.lost += tracks.filter((it) => it.missed > 3 && it.told).length;
    this.tracks = tracks.filter((it) => it.missed <= 3).concat([...free].map((v) => ({ ...v, age: 0, missed: 0, told: first, trail: [v.x, v.y] })));
    const many = this.seen.length;
    this.number = this.number === null ? many : this.number + this.#weight(EVERY.vortices, this.params.evenly) * (many - this.number);
    this.most.number = Math.max(this.most.number, many);
  }
  /** What the newest of values that come every `steps` counts for in a running average over `long` ms. */
  #weight(steps, long) {
    return long > 0 ? 1 - Math.exp((-steps * this.step) / long) : 1;
  }
  /** The energy at each scale. */
  #sort() {
    const { kelvin, params: { spectrum, average }, unit, ways } = this;
    const phase = spectrum === "phase";
    const now = this.fluid.spectraAt(ways, { phase, edges: false });
    const per = kelvin * unit.length; // in nK for each atom in a wave number of 1/µm
    const w = this.mean ? this.#weight(phase ? EVERY.phased : EVERY.spectra, average) : 1;
    this.mean = Object.fromEntries(["vortical", "sound", "pressure", ...(phase ? ["kinetic"] : [])].map((part) => {
      const was = this.mean?.[part];
      return [part, now[part].map((v, i) => (w === 1 ? per * v : was[i] + w * (per * v - was[i])))];
    }));
    for (const list of phase ? [this.mean.kinetic] : [this.mean.vortical, this.mean.sound, this.mean.pressure]) this.most.spectrum = Math.max(this.most.spectrum, ...list);
  }
  /** The energies of the parts, for the chart over time. */
  #weigh() {
    const { rest, kelvin } = this;
    const now = this.fluid.energies();
    this.energies = Object.fromEntries(PARTS.map((part) => [part, kelvin * (part === "pressure" || part === "squeezed" ? Math.max(now[part] - rest[part], 0) : now[part])]));
    for (const part of PARTS) this.most[part] = Math.max(this.most[part], this.energies[part]);
    if (this.rows === ROWS) this.history.copyWithin(0, ROW);
    else this.rows++;
    this.history.set([this.count * this.step, ...PARTS.map((part) => this.energies[part]), this.seen.length, this.number], ROW * (this.rows - 1));
  }
  /** Who gives energy to the large scales. */
  #tally() {
    const share = Math.max(1 / ++this.sums, 1 / KEEP);
    this.fluid.flux(this.scales).forEach((it, i) => {
      const to = this.flows[i];
      for (const name of ["held", "up", "pressure", "beams", "loop"]) to[name] += share * (it[name] - to[name]);
    });
  }
  get seen() {
    return this.tracks.filter((it) => it.missed === 0);
  }
  advance(by) {
    this.t += by;
    const to = Math.floor(this.t / this.step + 1e-6);
    if (this.ready) return (this.ready = this.ready.then(() => this.#far(to)));
    while (this.count < to) {
      this.#follow(this.fluid.dt);
      this.fluid.run(1);
      this.count++;
      this.#measure();
    }
  }
  /** The same on a graphics card, as many steps at a time as go by between two looks. */
  async #far(to) {
    const { fluid } = this;
    while (this.count < to) {
      const { params: { wait, stir }, held } = this;
      const starts = this.on ? Infinity : Math.max(Math.ceil(wait / this.step), this.count + 1);
      const next = Math.min(to, starts, EVERY.vortices * (Math.floor(this.count / EVERY.vortices) + 1));
      const moves = stir !== "none" || this.hand || held.height > 0;
      await fluid.runOn(next - this.count, moves ? () => {
        this.#follow(fluid.dt);
        this.count++;
      } : null);
      this.count = next;
      this.#measure();
    }
  }
  #measure() {
    const { count, params } = this;
    if (!this.on && count * this.step >= params.wait) this.#act(params);
    if (count % EVERY.vortices === 0) this.#find();
    if (count % EVERY.energies === 0) this.#weigh();
    if (count % (params.spectrum === "phase" ? EVERY.phased : EVERY.spectra) === 0) this.#sort();
    if (count % EVERY.flux === 0) this.#tally();
  }
  /** A field over the waves of the grid, with none in the middle: the logarithm to base ten of |f|², against the largest, on at most 128 × 128 points. */
  #waves(put) {
    const { fluid: { grid } } = this;
    const { n, size, dk, plan: { rev } } = grid;
    const z = (this.room ??= grid.room());
    put(z);
    grid.forward(z);
    const by = Math.max(n / 128, 1);
    const wide = n / by;
    const data = new Float32Array(wide * wide);
    const to = rev.map((f) => Math.floor(((f + n / 2) % n) / by));
    for (let j = 0, q = 0; j < n; j++) for (let i = 0; i < n; i++, q++) data[to[i] * wide + to[j]] += z.re[q] ** 2 + z.im[q] ** 2;
    // The still part is no wave, and so large that nothing else would show.
    let most = 0;
    const middle = (wide / 2) * wide + wide / 2;
    for (let p = 0; p < data.length; p++) if (p !== middle) most = Math.max(most, data[p]);
    for (let p = 0; p < data.length; p++) data[p] = Math.log10(Math.min(data[p] / (most || 1), 1) + 1e-12);
    return { data, size: wide, reach: (n / 2) * dk, there: most > 1e-20 * size };
  }
  frame() {
    const { fluid, unit, side, kelvin, seen, params, held, mean, history, rows } = this;
    const { n, cells, psi: { re, im }, control } = fluid;
    const from = (n - cells) / 2 - 3;
    const size = n - 2 * from;
    const data = new Float32Array(2 * size * size);
    for (let i = 0, p = 0; i < size; i++) {
      for (let j = 0, q = (i + from) * n + from; j < size; j++, q++, p += 2) [data[p], data[p + 1]] = [re[q], im[q]];
    }
    const spare = [data];
    const views = [...chosen(params.views), params.large];
    let push = null;
    if (views.includes("push")) {
      push = new Float32Array(size * size);
      for (let i = 0, p = 0; i < size; i++) for (let j = 0, q = (i + from) * n + from; j < size; j++) push[p++] = control[q++];
      spare.push(push);
    }
    const pushed = views.includes("pushk") ? this.#waves((z) => (z.re.set(control), z.im.fill(0))) : null;
    const waves = views.includes("waves") ? this.#waves((z) => (z.re.set(re), z.im.set(im))) : null;
    for (const it of [pushed, waves]) if (it) spare.push(it.data);
    let deep = 0;
    for (const v of control) deep = Math.max(deep, Math.abs(v));
    const plus = seen.filter((v) => v.sign > 0).length;
    const rate = (kelvin / unit.time) * 1000; // nK a second for each atom
    const kept = history.slice(0, ROW * rows);
    spare.push(kept);
    return {
      data, size, edge: 3 / size, spare, push, pushed, waves,
      vortices: seen.map(({ x, y, sign, trail }) => ({ x: x / side, y: y / side, sign, trail: trail.map((v) => v / side) })),
      beams: fluid.beams.map(({ x, y, height, waist }) => ({ x: x / side, y: y / side, r: height > 0 ? waist / side : 0 })),
      hand: held.height > 0 ? { x: held.x / side, y: held.y / side, speed: held.speed, path: held.path.map((v) => v / side) } : null,
      plus, minus: seen.length - plus, alike: likeness(seen), number: this.number, changes: { ...this.changes }, energies: this.energies,
      k: this.ways.k, lines: mean, most: { ...this.most }, response: this.response,
      acts: this.on, waits: !this.on && (params.loop !== "off" || params.feed > 0),
      history: kept, flows: this.flows.map((f) => Object.fromEntries(Object.entries(f).map(([k, v]) => [k, k === "K" ? v : k === "held" ? v * kelvin : v * rate]))),
      unit, side, density: this.density, deep, late: this.t, points: n,
    };
  }
}
