// A flat box of rubidium that can be stirred, cooled and fed at chosen length scales, with its vortices followed and its energy sorted by scale while
// it runs. js/fluid.js does the physics, and docs/quantum-fluid.md says how and what came of it.

import { Fluid, likeness, rubidium, soundAt } from "../js/fluid.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, count, disc, pixels, polyline } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { HUES, hues, level } from "./kit/plain.js";

const { PI } = Math;
/** In steps of the fluid: between two looks for vortices, two spectra, and two sums of what goes between the scales. */
export const EVERY = { vortices: 4, spectra: 24, flux: 120 };
const NANOKELVIN = 47.992430; // for each kHz·h
const EDGE = 20; // cells of the grid that the walls and the dark outside them take, at least
const SCALES = 8; // where the flow of energy is told
const TRAIL = 26;
const KEEP = 5; // in the average of what goes between the scales, how many sums count

/** The grid for a box of `side` healing lengths. */
export function gridFor(side) {
  const n = [64, 128, 256].find((n) => side / (n - EDGE) <= 1.12) ?? 512;
  // No finer than need be, since the longest step in time goes with the square of it: a small box has more of the dark around it.
  const cells = Math.min(2 * Math.round(side / 1.9), 2 * Math.floor((n - EDGE) / 2));
  const dx = side / cells;
  return { n, dx, dt: Math.min(0.25 * dx * dx, 0.3) };
}
/** Where vortices start: [{ x, y, sign }], in shares of the box. */
export function startOf({ start, vortices, groups }, random) {
  if (start === "calm") return [];
  const half = Math.round(vortices / 2);
  const out = [];
  const apart = (x, y, least) => out.every((v) => Math.hypot(v.x - x, v.y - y) > least);
  if (start === "random") {
    const least = 0.45 / Math.sqrt(2 * half);
    for (let tries = 0; out.length < 2 * half && tries < 20000; tries++) {
      const [x, y] = [0.9 * random() - 0.45, 0.9 * random() - 0.45];
      if (apart(x, y, tries < 10000 ? least : least / 2)) out.push({ x, y, sign: out.length % 2 ? 1 : -1 });
    }
    return out;
  }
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
/** To and fro between −1 and 1 at an even pace. */
const swing = (t) => 4 * Math.abs((((t / 4 + 0.25) % 1) + 1) % 1 - 0.5) - 1;

export class Stirred {
  t = 0;
  count = 0;
  constructor(params, { random }) {
    this.random = random;
    const { box, density, squeeze } = params;
    this.unit = rubidium({ density, squeeze });
    const side = (this.side = box / this.unit.length);
    const { n, dx, dt } = gridFor(side);
    this.fluid = new Fluid({ n, dx, dt, box: side });
    this.step = dt * this.unit.time; // ms
    this.kelvin = (this.unit.energy * NANOKELVIN) / side ** 2; // nK for each atom, for the energy that js/fluid.js counts as 1
    this.scales = Array.from({ length: SCALES }, (_, i) => ((2 * PI) / side) * (0.62 * side * 0.075) ** (i / (SCALES - 1)));
    this.phases = Array.from({ length: 64 }, () => 2 * PI * random());
    this.hand = null;
    this.held = { x: 0, y: 0, height: 0 };
    this.#stand(params);
    const at = startOf(params, random).map(({ x, y, sign }) => ({ x: x * side, y: y * side, sign }));
    this.rest = this.fluid.spectra(); // the edges of the box, which are always there
    if (at.length) this.fluid.imprint(at);
    if (params.shake > 0) this.fluid.shake({ strong: params.shake, k: 0.22, wide: 0.09, random });
    this.fluid.t = 0;
    this.#act(params);
    this.tracks = [];
    this.changes = { made: 0, lost: 0 };
    this.history = [];
    this.each = 1; // spectra to a point of the history
    this.flows = this.scales.map((K) => ({ K, held: 0, up: 0, pressure: 0, beams: 0, loop: 0 }));
    this.sums = 0;
    this.#find();
    this.#sort();
    this.#tally();
  }
  set(params, changed) {
    if (["box", "density", "squeeze", "start", "vortices", "groups", "shake"].some((k) => changed.includes(k))) return false;
    if (changed.some((k) => ["barrier"].includes(k))) this.#stand(params);
    this.#act(params, changed);
    return true;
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
  /** The loop and the beams, as the settings have them now. */
  #act(params, changed = null) {
    this.params = params;
    const { fluid, unit, random } = this;
    const { loop: picked, rate, finest, feed: fed, feedAt, depth, delay, light, efficiency, blur } = params;
    this.on = this.count * this.step >= params.wait;
    const [loop, feed] = this.on ? [picked, fed] : ["off", 0];
    const of = (seconds) => (seconds * unit.time) / 1000; // a rate in units of c/ξ
    const wave = (length) => (2 * PI * unit.length) / length;
    if (!changed || ["loop", "rate", "finest", "feed", "feedAt", "depth", "delay", "light", "efficiency", "blur", "wait"].some((k) => changed.includes(k))) {
      fluid.warm(loop === "warm" ? of(rate) : 0);
      const [last, at] = [wave(finest), wave(feedAt)];
      this.band = { last, at: feed > 0 ? at : null };
      const cooled = loop === "all" || loop === "camera";
      // It has to look several times while the fastest wave that it acts on swings once.
      const fastest = soundAt(Math.max(cooled ? last : 0, feed > 0 ? 1.3 * at : 0));
      const every = Math.max(Math.min(Math.round(0.5 / fluid.dt), Math.floor(1 / (fastest * fluid.dt))), 1);
      fluid.cool(cooled || feed > 0 ? {
        rate: (k) => (cooled ? of(rate) * Math.exp(-((k / last) ** 6)) : 0) - of(feed) * Math.exp(-(((k - at) / (0.15 * at)) ** 2) / 2),
        every: loop === "camera" ? 2 * every : every, most: depth, random,
        delay: Math.round(delay / (every * this.step * (loop === "camera" ? 2 : 1))),
        camera: loop === "camera" ? this.#camera({ light, efficiency, blur }) : null,
      } : null);
    }
    fluid.stir((t) => this.#beams(t));
  }
  /** `light` heats each atom by so many nK a second. */
  #camera({ light, efficiency, blur }) {
    const { unit } = this;
    const fine = blur / unit.length;
    const heat = (light * unit.time) / 1000 / (unit.energy * NANOKELVIN);
    return { light: heat * 8 * PI * fine ** 4, efficiency: efficiency / 100, blur: fine, atoms: unit.atoms };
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
    if (held.height > 0) out.push({ ...held, height: height * held.height, waist });
    return out;
  }
  /** A beam in somebody's hand, at a place in shares of the box, or null when it is let go. */
  hold(at) {
    if (at && !this.hand && this.held.height === 0) Object.assign(this.held, { x: at[0] * this.side, y: at[1] * this.side });
    this.hand = at && at.map((v) => Math.min(Math.max(v, -0.48), 0.48) * this.side);
  }
  /** The beam follows the hand, but no faster than sound by much. */
  #follow(time) {
    const { hand, held } = this;
    held.height = Math.min(Math.max(held.height + ((hand ? 1 : -1) * time) / 6, 0), 1);
    if (!hand) return;
    const [dx, dy] = [hand[0] - held.x, hand[1] - held.y];
    const far = Math.hypot(dx, dy);
    const by = far > 0 ? Math.min((1.3 * time) / far, 1) : 0;
    held.x += dx * by;
    held.y += dy * by;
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
  }
  /** The energy by parts and scales. */
  #sort() {
    const now = this.fluid.spectra();
    const { rest, kelvin } = this;
    const sum = (part, less) => part.reduce((s, v, i) => s + v - (less ? rest[less][i] : 0), 0) * now.dk * kelvin;
    this.now = {
      k: now.k, dk: now.dk, vortical: now.vortical, sound: now.sound, pressure: now.pressure.map((v, i) => Math.max(v - rest.pressure[i], 0)),
      energies: { vortical: sum(now.vortical), sound: sum(now.sound), pressure: sum(now.pressure, "pressure"), squeezed: sum(now.squeezed, "squeezed") },
    };
    if (Math.round(this.count / EVERY.spectra) % this.each) return;
    const { vortical, sound, pressure } = this.now.energies;
    this.history.push([this.count * this.step, vortical, sound, pressure, this.seen.length]);
    if (this.history.length > 700) {
      this.history = this.history.filter((_, i) => i % 2 === 0);
      this.each *= 2;
    }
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
    while (this.count < to) {
      const { fluid } = this;
      this.#follow(fluid.dt);
      fluid.run(1);
      this.count++;
      if (!this.on && this.count * this.step >= this.params.wait) this.#act(this.params);
      if (this.count % EVERY.vortices === 0) this.#find();
      if (this.count % EVERY.spectra === 0) this.#sort();
      if (this.count % EVERY.flux === 0) this.#tally();
    }
  }
  frame() {
    const { fluid, now, unit, side, kelvin, seen, params } = this;
    const { n, cells, psi: { re, im }, control } = fluid;
    const from = (n - cells) / 2 - 3;
    const size = n - 2 * from;
    const data = new Float32Array(2 * size * size);
    for (let i = 0, p = 0; i < size; i++) {
      for (let j = 0, q = (i + from) * n + from; j < size; j++, q++, p += 2) [data[p], data[p + 1]] = [re[q], im[q]];
    }
    let deep = 0;
    for (const v of control) deep = Math.max(deep, Math.abs(v));
    const plus = seen.filter((v) => v.sign > 0).length;
    // From rings of wave numbers to about twelve points for each factor of ten, as a line through the first few would only jump about.
    const lines = { k: [], vortical: [], sound: [], pressure: [] };
    for (let i = 1; i < now.k.length; ) {
      const last = Math.max(Math.floor(i * 1.16), i);
      for (const name of ["k", "vortical", "sound", "pressure"]) {
        let s = 0;
        for (let j = i; j <= last && j < now.k.length; j++) s += now[name][j];
        lines[name].push((s / (Math.min(last, now.k.length - 1) - i + 1)) * (name === "k" ? 1 : kelvin));
      }
      i = last + 1;
    }
    const rate = (kelvin / unit.time) * 1000; // nK a second for each atom
    return {
      data, size, edge: 3 / size, spare: [data],
      vortices: seen.map(({ x, y, sign, trail }) => ({ x: x / side, y: y / side, sign, trail: trail.map((v) => v / side) })),
      beams: fluid.beams.map(({ x, y, height, waist }) => ({ x: x / side, y: y / side, r: height > 0 ? waist / side : 0 })),
      plus, minus: seen.length - plus, alike: likeness(seen), changes: { ...this.changes }, energies: now.energies, lines, band: { ...this.band, on: this.on && params.loop !== "off" }, waits: !this.on && (params.loop !== "off" || params.feed > 0),
      history: this.history, flows: this.flows.map((f) => Object.fromEntries(Object.entries(f).map(([k, v]) => [k, k === "K" ? v : k === "held" ? v * kelvin : v * rate]))),
      unit, side, deep: params.loop === "off" || params.loop === "warm" ? (params.feed > 0 ? deep : 0) : deep, late: this.t, points: n,
    };
  }
}

const micro = (v) => `${v < 9.95 ? v.toFixed(1) : Math.round(v)} µm`;
const cold = (v) => `${Math.abs(v) < 0.0005 ? "0" : Math.abs(v) < 0.0995 ? v.toFixed(3) : v.toFixed(2)} nK`.replace("-", "−");
const LOOPS = [["off", "Nothing"], ["all", "A loop that sees all"], ["camera", "A loop with a camera"], ["warm", "A warm cloud"]];
const cooling = (p) => p.loop === "all" || p.loop === "camera";

/** What every preset starts from, so that none keeps what the one before it had set. */
const PLAIN = { loop: "all", rate: 120, finest: 2.8, delay: 0, stir: "none", feed: 0, barrier: "none", start: "random", vortices: 48, shake: 0 };

export default define({
  name: "quantum-fluid",
  title: "A quantum fluid under control",
  tab: "Quantum fluid",
  line: "Stir a flat box of rubidium, take its sound out and keep the vortices.",
  shape: "tall",
  thumb: { from: 0, to: 24, seconds: 6, width: 680 },
  params: {
    loop: choice("Take the sound out by", LOOPS, "all"),
    rate: range("How fast sound fades", [10, 600, 10], 120, { log: true, text: (v) => `to a third in ${(1000 / v).toFixed(v > 200 ? 1 : 0)} ms`, off: (p) => p.loop === "off" }),
    finest: range("It acts on waves longer than", [1.5, 30, 0.1], 2.8, { log: true, text: micro, off: (p) => !cooling(p) }),
    stir: choice("Stir with", [["none", "Nothing"], ["spoon", "One beam in a circle"], ["comb", "A comb of beams"], ["paddles", "Many small paddles"]], "none"),
    speed: range("Speed of the beams, against sound", [0.1, 1.4, 0.05], 0.55, { text: (v) => v.toFixed(2), off: (p) => p.stir === "none" }),
    barrier: choice("In the way", [["none", "Nothing"], ["wall", "A wall with two gates"], ["pins", "Pins"]], "none"),
    feed: range("Feed waves at", [0, 800, 10], 0, { text: (v) => (v ? `${v} a second` : "no rate") }),
    feedAt: range("Length of the waves it feeds", [1.5, 30, 0.1], 8, { log: true, text: micro, off: (p) => !p.feed }),
    start: choice("Start with", [["random", "Vortices anywhere"], ["groups", "Vortices in groups"], ["calm", "No vortices"]], "random"),
    show: choice("Show", [["phase", "Phase and density"], ["density", "Density alone"], ["bare", "No marks"]], "phase", { look: true }),
    vortices: range("Vortices at the start", [2, 200, 2], 48, { advanced: true, whole: true, text: count, off: (p) => p.start === "calm" }),
    groups: range("Groups along each side", [2, 8, 2], 6, { advanced: true, whole: true, when: (p) => p.start === "groups", text: String }),
    shake: range("Sound at the start", [0, 0.8, 0.05], 0.35, { advanced: true, text: (v) => (v ? v.toFixed(2) : "none"), note: "How far the phase is shaken, in radians, by waves around 9 µm long." }),
    paddles: range("Paddles along each side", [2, 8, 2], 4, { advanced: true, whole: true, when: (p) => p.stir === "paddles", text: String }),
    beam: range("Width of a beam", [0.8, 5, 0.1], 1.6, { advanced: true, text: micro, note: "Its radius, where the light is down to 1/e²." }),
    height: range("How hard a beam pushes", [0.3, 10, 0.1], 4, { advanced: true, log: true, text: (v) => `${v.toFixed(1)} μ`, note: "Against the chemical potential μ. Above 1 it makes a hole in the fluid." }),
    depth: range("The strongest potential the loop can make", [0.05, 2, 0.05], 0.5, { advanced: true, text: (v) => `${v.toFixed(2)} μ`, off: (p) => !cooling(p) && !p.feed }),
    wait: range("Before the loop starts", [0, 20, 0.5], 3, { advanced: true, text: (v) => (v ? `${v.toFixed(1)} ms` : "no wait"), off: (p) => p.loop === "off" && !p.feed }),
    delay: range("Delay of the loop", [0, 2, 0.05], 0, { advanced: true, text: (v) => (v ? `${v.toFixed(2)} ms` : "none"), off: (p) => !cooling(p) && !p.feed, note: "Waves that turn by a quarter to three quarters in this time are fed and not cooled. About a whole turn late, the push is of use again." }),
    light: range("Light from the camera", [0.1, 100, 0.1], 3, { advanced: true, log: true, when: (p) => p.loop === "camera", text: (v) => `heats by ${v < 1 ? v.toFixed(1) : Math.round(v)} nK a second` }),
    efficiency: range("Light that reaches the camera", [2, 100, 1], 60, { advanced: true, when: (p) => p.loop === "camera", text: (v) => `${Math.round(v)}%` }),
    blur: range("The finest detail in the light", [0.5, 3, 0.1], 1, { advanced: true, when: (p) => p.loop === "camera", text: micro, note: "Finer pictures show shorter waves and kick each atom harder." }),
    box: range("Side of the box", [30, 150, 1], 74, { advanced: true, text: (v) => `${Math.round(v)} µm`, note: "More than about 90 µm at the usual density takes four times as many points and runs slowly.", limits: ({ density, squeeze }) => [30, Math.max(Math.min(150, 540 * rubidium({ density, squeeze }).length), 30)] }),
    density: range("Atoms in a square micrometre", [10, 100, 1], 60, { advanced: true, whole: true, text: count }),
    squeeze: range("Squeezed flat by a trap of", [1, 8, 0.1], 4, { advanced: true, text: (v) => `${v.toFixed(1)} kHz` }),
  },
  presets: {
    "Clean up the sound": { ...PLAIN, shake: 0.35 },
    "Left alone": { ...PLAIN, loop: "off", shake: 0.35 },
    "Small whirls make large ones": { ...PLAIN, start: "groups", vortices: 144, groups: 6 },
    "Stirred for ever": { ...PLAIN, start: "calm", finest: 1.8, stir: "paddles", paddles: 4, speed: 0.5 },
    "Fed at one length": { ...PLAIN, start: "calm", finest: 4, feed: 500, feedAt: 9, shake: 0.1 },
    "A loop that is too slow": { ...PLAIN, start: "calm", delay: 0.8, shake: 0.2 },
  },
  clock: { unit: "ms", step: 0.5, most: 0.5, pace: (p, run) => (run?.fluid.n > 256 ? 0.9 : 3.4) },
  still: 12,
  heavy: true,
  backends: ["js"],
  simulate: (params, more) => new Stirred(params, more),
  readings: ({ energies, plus, minus, alike, changes, flows, deep }) => ({
    vortices: plus + minus, plus, minus, alike, made: changes.made, lost: changes.lost, vortical: energies.vortical, sound: energies.sound, pressure: energies.pressure, squeezed: energies.squeezed,
    up: Math.max(...flows.map((f) => f.up)), depth: deep,
  }),
  pictures: {
    stage: canvas(draw, {
      hand: {
        down: (at, state, view) => grab(at, state, view),
        move: (at, state, view) => state.keep.held && grab(at, state, view),
        up: (at, state, view) => drop(state, view),
        cancel: (at, state, view) => drop(state, view),
        leave: (at, state, view) => drop(state, view),
        key: (name, state, view) => {
          const way = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1] }[name];
          if (!way) return name === "Escape" && state.keep.held ? drop(state, view) : false;
          const [x, y] = state.keep.held ?? [0, 0];
          state.keep.held = [x + 0.05 * way[0], y + 0.05 * way[1]].map((v) => Math.min(Math.max(v, -0.47), 0.47));
          view.act("hold", state.keep.held);
        },
      },
      scroll: "free",
      label: "A square box of fluid from above. Colour is its phase and brightness its density. Vortices are marked: a full disc turns anticlockwise, a ring clockwise. Beside it, the energy at each length scale and over time. Drag on the fluid to push a beam through it, or use the arrow keys, and Escape to let go.",
    }),
    chart: canvas(chart, { label: "What gives energy to the motion at large scales, for each scale: smaller whirls as a line, and beams, walls and loop as a dashed one" }),
  },
  words: [
    STORY,
    "Drag through the fluid to push a beam of light through it yourself. Slowly, it lets the beam pass without a trace. Faster than about half the speed of sound, vortices come off behind it, always in pairs that turn opposite ways.",
  ],
  tell: (frame, params) => {
    const { energies, plus, minus, alike, changes, unit, side, flows, deep } = frame;
    const n = plus + minus;
    const best = flows.reduce((a, b) => (b.up > a.up ? b : a));
    return {
      story: story(frame, params),
      figure: [count(n), n === 1 ? "vortex" : "vortices"],
      key: "What feeds the motion at each length and above, against the energy it has. Line: handed up by smaller whirls. Dashed: beams, walls and loop together. Below the middle it is a loss.",
      rows: [
        ["Turning left and right", `${plus} and ${minus}`],
        ["Vortices made and lost", `${changes.made} and ${changes.lost}`],
        ["Nearest neighbour turns the same way", n > 1 ? `${Math.round(100 * alike)}%, by lot 50%` : "–"],
        ["Energy in the flow round vortices", `${cold(energies.vortical)} an atom`],
        ["In the flow of sound", `${cold(energies.sound)} an atom`],
        ["Most that is handed up", best.up > 0.002 ? `${best.up.toFixed(2)} nK a second, at ${micro((2 * PI * unit.length) / best.K)}` : "none"],
        ["The loop's potential, at its deepest", deep ? `${(100 * deep).toFixed(deep < 0.1 ? 1 : 0)}% of μ` : "off"],
        ["The box", `${Math.round(side)} healing lengths of ${unit.length.toFixed(2)} µm`],
        ["Speed of sound", `${unit.speed.toFixed(1)} mm/s`],
      ],
    };
  },
  notes: [
    ["The model", "Rubidium-87 squeezed so flat that it moves in a plane only, in a box with steep walls, by the Gross–Pitaevskii equation: one wave ψ for all atoms. Its interaction strength is g̃ = √(8π)a/ℓ, with the scattering length a = 5.3 nm and the thickness ℓ of the squeeze. The healing length ξ = 1/√(g̃n) is the size of a vortex's core. Every number here follows from the density, the squeeze and the size of the box, in the advanced settings."],
    ["The loop", "It watches how fast the density changes and answers with a potential, wave by wave: V = 2Γ/k² times the rate of change, in units of the fluid. That takes energy out at the rate Σ(2Γ/k²)|∂n/∂t|², so a sound wave fades as e^{−Γt} at any length that you choose, and is fed where Γ is below zero. Potentials act on the density. A vortex's flow does not change the density, so the loop cannot touch it, apart from the small hole at its core that moves along. While a sound wave fades to a third, a pair of vortices 12ξ apart comes closer by about a hundredth of that, and a wider pair by still less."],
    ["With a camera", "The loop then knows only blurred, noisy pictures. It takes each wave for an oscillator and follows it with a Kalman filter, as in Calming a condensate. The light shakes the phase of the atoms at random, as it must. At this density a long wave comes down to about one quantum of sound, while the light heats the shorter ones, which the camera cannot see. This is one wave with noise put in by hand and no full quantum treatment."],
    ["The spectrum", "The flow is weighed by the square root of the density and split into a part without divergence, which is that of vortices, and one without curl, which is that of sound. Each is sorted by wave number. The guide lines are slopes to compare with: k^{−5/3} for a cascade and k^{−3} for the cores of vortices, which are there in any fluid with vortices. A slope alone proves no cascade."],
    ["Does energy climb to larger scales?", "The chart under the picture measures it. The flow is smoothed over each length, and the stresses that the smoothing hides show how much energy the smaller whirls hand up. Vortices that start in groups of one sign do hand energy up, for tens of milliseconds, as the groups merge. Vortices strewn at random pass it up at one moment and down at another. Under steady stirring a little climbs past the distance between the paddles, about a hundredth of what the beams put in, and the beams feed the large scales directly about as strongly. In a box twice as wide, worked out ahead, it shows clearly at 40 to 60 µm. That is too narrow a range, and still growing, for a steady inverse cascade. The guide in the documentation has the numbers."],
    ["A warm cloud instead", "A gas of warm atoms around the fluid also damps sound, at all lengths alike, in the usual simple model of a damped Gross–Pitaevskii equation. It rubs on vortices too: for the same damping of sound, a pair closes in at least six times as fast as with the loop."],
    ["How it is worked out", "Split steps on 256 × 256 points about a healing length apart, or fewer for a small box and 512 × 512 for a large one. Vortices are places that the phase winds around once. One is followed from look to look, and counts as made or lost only if it lasts. Without colour the picture is what a camera would see, with its contrast raised."],
  ],
});

function story({ energies, plus, minus, alike, changes, late, flows, waits }, { loop, stir, start, feed, delay, finest }) {
  const n = plus + minus;
  if (waits && stir === "none") return n ? "Sound and vortices share the box. The brighter and darker patches that run through it are sound. The marked points that hardly move are vortices. The loop is about to start." : "Sound runs through the box. The loop is about to start.";
  const hot = energies.sound > 0.6 * energies.vortical;
  if (cooling({ loop }) && delay > 0.25 && stir === "none" && feed === 0) return "The loop answers too late. By the time its push arrives, the short waves have swung on by more than a quarter of a turn, so the push drives them where it was to stop them. Waves slow enough for the delay are still cooled.";
  if (feed > 0) return "The loop pushes in step with waves of one length and makes them grow, until its potential can go no higher. Tall waves steepen, and dark lines in the density can break up into vortices.";
  if (stir === "paddles") return "Small paddles turn in opposite ways. Each leaves vortices behind, and the loop takes away the sound that they and the vortices make. After a while nearly as many vortices are lost as made.";
  if (stir !== "none") return changes.made > 4 ? "Vortices come off behind the beams, in pairs or small groups. When two that turn opposite ways meet, both are gone, and what is left of them is a burst of sound." : "The beams push the fluid aside. Below a critical speed it closes behind them without a trace. Above it, vortices come off.";
  if (n === 0) return loop === "off" ? "No vortices, only sound. It runs from wall to wall and does not fade, since nothing in a superfluid stops it." : energies.sound < 0.01 ? "It is calm. Drag through it to stir it up." : "No vortices, only sound, and that is fading. Drag through it to stir it up.";
  if (start === "groups") {
    const up = Math.max(...flows.map((f) => f.up));
    return up > 0.5 && late > 10 ? "Neighbouring groups that turn the same way run into each other and merge, and their energy moves to larger whirls. Nothing drives this: it is what vortices of one sign do in two dimensions." : "Groups of vortices that turn the same way lie like a chessboard. Each group is one larger whirl.";
  }
  if (loop === "off") return hot || late < 8 ? "Sound and vortices share the box. Left alone, the sound stays, and each pair of vortices that meets and vanishes adds to it." : "The sound stays. Where a pair of vortices meets and vanishes, it goes off as a ring of more.";
  if (loop === "warm") return "A warm cloud rubs on everything. The sound fades, and the vortices are pulled together too, so more of them vanish.";
  if (loop === "camera") return "The loop sees only noisy, blurred pictures. It calms the long waves, but the camera's own light keeps shaking the atoms, and waves shorter than it can see stay or grow.";
  if (energies.sound > 0.12 * energies.vortical) return `The loop pushes against every ripple longer than ${micro(finest)} as it comes by. The ripples fade, and the vortices hardly notice.`;
  return alike < 0.35 ? `The sound longer than ${micro(finest)} is gone, and what is left is mostly vortices. Most have paired up with one that turns the other way.` : `The sound longer than ${micro(finest)} is gone, and what is left is mostly vortices, carried around by each other's flow.`;
}

// --- the picture ----------------------------------------------------------------------------------------------------------------------------
/** Where the fluid and the two charts go: side by side in a wide picture, and one above the other in a tall one. */
function lay({ w, h, room = 0, head = 0 }) {
  const m = 12;
  const top = head ? head + 6 : m;
  const free = h - top - (room ? room + 6 : m) - 8;
  if (w > 1.25 * free) {
    const side = Math.min(free, 0.6 * (w - 3 * m));
    const left = Math.max((w - side - 3 * m - 460) / 2, m);
    const wide = Math.min(w - left - side - 2.6 * m, 440);
    const each = (side - 40) / 2;
    return { fluid: [left, top + (free - side) / 2, side], charts: [0, 1].map((i) => [left + side + 1.9 * m, top + (free - side) / 2 + i * (each + 28), wide, each]) };
  }
  const low = Math.min(Math.max(0.28 * free, 84), 170);
  const side = Math.min(w - 2 * m, free - low - 30);
  const y = top + side + 18;
  const wide = (w - 3 * m) / 2;
  return { fluid: [(w - side) / 2, top, side], charts: [0, 1].map((i) => [m + i * (wide + m), y, wide, free - side - 40]) };
}
const placeOf = (at, state) => {
  const [x, y, side] = lay(state).fluid;
  const { edge } = state.frame;
  const own = side * (1 - 2 * edge);
  return [(at.x - x - side * edge) / own - 0.5, 0.5 - (at.y - y - side * edge) / own];
};
function grab(at, state, view) {
  const place = placeOf(at, state);
  if (!state.keep.held && place.some((v) => Math.abs(v) > 0.5)) return false;
  state.keep.held = place;
  view.act("hold", place);
}
function drop(state, view) {
  if (!state.keep.held) return;
  state.keep.held = null;
  view.act("hold", null);
}

function draw(c, state) {
  const { frame, params, theme, keep, ratio = 1 } = state;
  const { fluid: [x, y, side], charts } = lay(state);
  field(c, frame, { at: [x, y, side, side], theme, keep, colour: params.show !== "density", fine: frame.size < 0.8 * side * ratio });
  const own = side * (1 - 2 * frame.edge);
  const put = (a, b) => [x + side * frame.edge + (a + 0.5) * own, y + side * frame.edge + (0.5 - b) * own];
  if (params.show !== "bare") {
    const r = Math.min(Math.max(side / 150, 2), 4);
    for (const { trail, x: a, y: b } of frame.vortices) {
      const points = [];
      for (let i = 0; i < trail.length; i += 2) points.push(put(trail[i], trail[i + 1]));
      polyline(c, [...points, put(a, b)], theme.veil(0.45), 1);
    }
    for (const { x: a, y: b, sign } of frame.vortices) disc(c, ...put(a, b), r, sign > 0 ? theme.strong : theme.paper, sign > 0 ? theme.paper : theme.strong, 1.4);
    for (const { x: a, y: b, r: wide } of frame.beams) if (wide) disc(c, ...put(a, b), wide * own, null, theme.veil(0.8), 1.2);
  }
  c.font = `12px ${SANS}`;
  spectrum(c, state, charts[0]);
  course(c, state, charts[1]);
}
/** How bright a density is: ripples of a few percent have to show beside holes. */
const shade = (n) => 0.62 * Math.min(n, 1.6) ** 3;
function field(c, { data, size }, { at, theme, keep, colour, fine }) {
  const by = fine ? 2 : 1;
  const wide = by * size - (by - 1);
  const { ground, light } = theme;
  const turn = HUES / (2 * PI);
  pixels(c, { width: wide, height: wide, at, keep: (keep.sheet ??= {}), fill: (out) => {
    for (let i = 0; i < wide; i++) {
      const [i0, i1] = [i >> (by - 1), Math.min((i + by - 1) >> (by - 1), size - 1)];
      for (let j = 0; j < wide; j++) {
        const [j0, j1] = [j >> (by - 1), Math.min((j + by - 1) >> (by - 1), size - 1)];
        const [p, q, r, s] = [2 * (i0 * size + j0), 2 * (i1 * size + j0), 2 * (i0 * size + j1), 2 * (i1 * size + j1)];
        const [a, b] = [(data[p] + data[q] + data[r] + data[s]) / 4, (data[p + 1] + data[q + 1] + data[r + 1] + data[s + 1]) / 4];
        const shown = Math.min(shade(a * a + b * b), 1);
        const o = 4 * ((wide - 1 - j) * wide + i);
        const hue = 3 * ((Math.round(Math.atan2(b, a) * turn) + HUES) % HUES);
        for (let k = 0; k < 3; k++) {
          const own = colour ? 1.25 * hues[hue + k] : light ? 0.05 : 0.95;
          out[o + k] = level(Math.min(Math.max(ground[k] + (own - ground[k]) * (light ? Math.min(1.25 * shown, 1) : shown), 0), 1));
        }
        out[o + 3] = 255;
      }
    }
  } });
}

const LENGTHS = [100, 50, 20, 10, 5, 2, 1];
/** A row of words along the top of a chart, each in the colour of what it names. As many as fit. */
function names(c, list, [x, y, w]) {
  c.textAlign = "left";
  let at = x + 6;
  for (const [words, colour] of list) {
    const wide = c.measureText(words).width;
    if (at + wide > x + w - 2) break;
    c.fillStyle = colour;
    c.fillText(words, at, y + 13);
    at += wide + 13;
  }
}
/** Energy at each length scale, both by ratios. */
function spectrum(c, { frame: { lines, band, unit, side }, theme }, [x, y, w, h]) {
  const [low, high] = [Math.log(1.6 * PI / side), Math.log(2.6)];
  const X = (k) => x + ((Math.log(k) - low) / (high - low)) * w;
  const parts = [["pressure", theme.apart[2]], ["sound", theme.apart[1]], ["vortical", theme.apart[0]]];
  // The scale moves by whole factors of ten only, so that a change of the height is a change of the energy.
  const top = Math.ceil(Math.log10(Math.max(...lines.vortical, ...lines.sound, 1e-6)) + 0.4);
  const head = 18; // room for the names
  const Y = (v) => y + head + (h - head) * Math.min(Math.max((top - Math.log10(Math.max(v, 1e-12))) / 4.9, 0), 1);
  if (band.on) {
    const end = Math.min(X(band.last), x + w);
    c.fillStyle = theme.veil(0.07);
    c.fillRect(x, y, Math.max(end - x, 0), h);
  }
  if (band.at) polyline(c, [[X(band.at), y], [X(band.at), y + h]], theme.soft, 1, [3, 3]);
  c.strokeStyle = theme.rule;
  c.lineWidth = 1;
  c.strokeRect(x, y, w, h);
  c.textAlign = "center";
  c.fillStyle = theme.soft;
  let last = -Infinity;
  for (const length of LENGTHS) {
    const at = X((2 * PI * unit.length) / length);
    if (at < x + 14 || at > x + w - 14 || at - last < 44) continue;
    polyline(c, [[at, y + h], [at, y + h - 4]], theme.rule, 1);
    c.fillText(`${length} µm`, at, y + h + 14);
    last = at;
  }
  // Slopes to compare with, set above the curve and not laid over it.
  const guide = (from, to, power, words) => {
    const near = lines.k.map((k, i) => (k > 0.8 * from && k < 1.25 * to ? lines.vortical[i] / k ** power : 0));
    const base = 2.2 * Math.max(...near);
    if (!(base * from ** power > 1e-6)) return;
    const [a, b] = [[X(from), Y(base * from ** power)], [X(to), Y(base * to ** power)]];
    polyline(c, [a, b], theme.soft, 1, [5, 4]);
    c.fillStyle = theme.soft;
    c.textAlign = "left";
    c.fillText(words, Math.min((a[0] + b[0]) / 2 + 5, x + w - c.measureText(words).width - 4), (a[1] + b[1]) / 2 - 3);
  };
  if (w > 260) {
    guide(0.09, 0.32, -5 / 3, "slope −5/3");
    guide(0.6, 1.7, -3, "slope −3");
  }
  for (const [name, colour] of parts) {
    const points = [];
    lines.k.forEach((k, i) => k < 2.6 && lines[name][i] > 1e-11 && points.push([X(k), Y(lines[name][i])]));
    if (points.length > 1) polyline(c, points, colour, name === "vortical" ? 2.2 : 1.6);
  }
  names(c, [["Vortices", theme.apart[0]], ["Sound", theme.apart[1]], ["Quantum pressure", theme.apart[2]]], [x, y, w]);
}
/** The energies over time, and how many vortices there were. */
function course(c, { frame: { history, late }, theme }, [x, y, w, h]) {
  const long = Math.max(late, 10);
  const most = 1.22 * Math.max(...history.map(([, a, b, d]) => Math.max(a, b, d)), 0.01);
  const many = 1.22 * Math.max(...history.map((p) => p[4]), 4);
  const X = (t) => x + (t / long) * w;
  const line = (of, top) => history.map((p) => [X(p[0]), y + h - (Math.max(of(p), 0) / top) * h]);
  c.strokeStyle = theme.rule;
  c.lineWidth = 1;
  c.strokeRect(x, y, w, h);
  if (history.length > 1) {
    polyline(c, line((p) => p[4], many), theme.soft, 1.2, [2, 3]);
    polyline(c, line((p) => p[3], most), theme.apart[2], 1.6);
    polyline(c, line((p) => p[2], most), theme.apart[1], 1.6);
    polyline(c, line((p) => p[1], most), theme.apart[0], 2.2);
  }
  names(c, [["Energy", theme.ink], ["Number of vortices, dotted", theme.soft]], [x, y, w]);
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  c.fillText(`${late.toFixed(0)} ms`, x + w, y + h + 14);
  c.textAlign = "left";
  c.fillText("0", x, y + h + 14);
}
/** What gives energy to the motion at large scales, for each scale. */
function chart(c, { frame: { flows, unit }, theme, w, h }) {
  const parts = [["rest", theme.soft, 1.5, [6, 4]], ["up", theme.strong, 2.2, []]];
  // As shares of the energy that the motion at that scale holds, or the fine scales, which hold most, would hide the others.
  const all = flows.map((f) => ({ K: f.K, up: f.up / (f.held + 1e-3), rest: (f.beams + f.pressure + f.loop) / (f.held + 1e-3) }));
  const top = 1.15 * Math.max(...all.flatMap((f) => [Math.abs(f.up), Math.abs(f.rest)]), 0.5);
  const [low, high] = [Math.log(flows[0].K), Math.log(flows.at(-1).K)];
  const base = h - 16;
  const X = (K) => 8 + ((Math.log(K) - low) / (high - low)) * (w - 16);
  const Y = (v) => base / 2 - (v / top) * (base / 2 - 4);
  polyline(c, [[0, Y(0)], [w, Y(0)]], theme.rule, 1);
  for (const [name, colour, wide, dash] of parts) polyline(c, all.map((f) => [X(f.K), Y(f[name])]), colour, wide, dash);
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "center";
  let last = -Infinity;
  for (const length of LENGTHS) {
    const at = X((2 * PI * unit.length) / length);
    if (at < 16 || at > w - 18 || at - last < 40) continue;
    c.fillText(`${length} µm`, at, h - 3);
    last = at;
  }
}
