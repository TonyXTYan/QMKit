// A condensate that sloshes and breathes in its trap, watched by a camera through weak light. A loop takes the slosh and the breathing out of the noisy
// pictures, and tilts and squeezes the trap against them. The light that makes the pictures also shakes every atom, so it can be too much.

import { STORY, choice, define, range } from "./kit/define.js";
import { count, polyline } from "./kit/draw.js";
import { canvas, surface } from "./kit/pictures.js";
import { qm } from "./kit/qm.js";
import { CLOUD } from "./parts/units.js";

/** Pictures to a turn of the trap, and steps of the wave to a picture. Everything here has ħ = m = ω = 1. */
export const STEPS = 48;
const FINER = 10;
const DT = (2 * Math.PI) / STEPS;
const N = 128;
const HALF = 12; // of the grid, in x₀
const PIXELS = 64;
const ROWS = 2; // of the river to each picture
const LONG = 4.5; // turns of it
const ACROSS = 8.5; // half of what shows
const TURN = 4.4; // the length of one turn on the floor
const RELIEF = 4.2;
const STRIPES = 2; // to a turn, in the colour of a condensate at rest
const MOST = { tilt: 1.6, squeeze: 0.7 }; // that the trap can be tilted, in ħω/x₀, and squeezed, as a share of itself

const add = (a) => a.reduce((s, v) => s + v, 0);

/** The condensate at rest, and what the loop knows of its shape: the camera's picture of it, and how that changes if it moves or swells. */
export class Rest {
  constructor({ push, blur }) {
    this.grid = qm.Grid.periodic({ n: N, length: 2 * HALF });
    const { x, dx } = this.grid;
    this.V = Float64Array.from(x, (v) => (v * v) / 2);
    this.found = qm.solve1d.condensate({ V: this.V, grid: this.grid, g: push });
    this.psi = Float64Array.from(this.found.psi.re ?? this.found.psi);
    this.energy = energyOf({ re: this.psi, im: new Float64Array(N) }, this.grid, push);
    const { kinetic, trap, meeting } = this.energy;
    this.square = 2 * trap; // ⟨x²⟩
    // The shape keeps while it swells by 1 + b, to first order, which gives the frequency: 2 for a gas that ignores itself, √3 for a hard-pushing one.
    this.breath = Math.sqrt((6 * kinetic + 2 * meeting + 2 * trap) / (2 * trap));
    this.blur = blur;
    const wide = Math.ceil((4 * blur) / dx);
    const kernel = Array.from({ length: 2 * wide + 1 }, (_, i) => Math.exp(-(((i - wide) * dx) ** 2) / (2 * blur * blur)) / (blur * Math.sqrt(2 * Math.PI)));
    this.kernel = kernel;
    this.blurred = (v) => Float64Array.from({ length: N }, (_, i) => {
      let s = 0;
      for (let k = -wide; k <= wide; k++) s += kernel[k + wide] * v[(i + k + N) % N];
      return s * dx;
    });
    this.seen = this.blurred(this.psi.map((v) => v * v));
    this.slope = this.seen.map((_, i) => (this.seen[(i + 1) % N] - this.seen[(i + N - 1) % N]) / (2 * dx));
    this.pixels = Float64Array.from({ length: PIXELS }, (_, i) => -HALF + ((i + 0.5) * 2 * HALF) / PIXELS);
    // How sharply light of strength κ = 1 tells a shift of one atom's worth from none, and a swelling.
    const steep = (f) => add(Array.from(x, (v, i) => f(v, i) ** 2)) * dx;
    this.shift = steep((_, i) => this.slope[i]);
    this.swell = steep((v, i) => this.seen[i] + v * this.slope[i]);
    /** The energy that light of strength κ gives each atom in a unit of time is κ times this. */
    this.kick = 1 / (8 * Math.sqrt(Math.PI) * blur ** 3);
  }
  /** Picture, slope and swelling at a place, for a cloud at X that has swollen by 1 + b. */
  at(place, X, b) {
    const u = (place - X) / (1 + b);
    const s = (u + HALF) / this.grid.dx;
    if (s < 0 || s >= N - 1) return [0, 0, 0];
    const i = Math.floor(s);
    const f = s - i;
    const n = this.seen[i] * (1 - f) + this.seen[i + 1] * f;
    const d = this.slope[i] * (1 - f) + this.slope[i + 1] * f;
    return [n / (1 + b), -d / (1 + b) ** 2, -(n + u * d) / (1 + b) ** 2];
  }
}
/** The parts of the energy per atom, and of those that are motion of the whole: ⟨x⟩, ⟨p⟩ and how it swells. */
export function energyOf({ re, im }, { x, dx }, g) {
  let [sum, X, P, trap, meeting] = [0, 0, 0, 0, 0];
  for (let i = 0; i < N; i++) {
    const n = (re[i] ** 2 + im[i] ** 2) * dx;
    sum += n;
    X += n * x[i];
    trap += (n * x[i] ** 2) / 2;
    meeting += (n * n * g) / (2 * dx);
  }
  let [kinetic, stretch] = [0, 0];
  const [ur, ui] = slopeOf(re, im, dx);
  for (let i = 0; i < N; i++) {
    kinetic += ((ur[i] ** 2 + ui[i] ** 2) * dx) / 2;
    const j = (re[i] * ui[i] - im[i] * ur[i]) * dx;
    P += j;
    stretch += j * x[i];
  }
  X /= sum;
  return { X, P: P / sum, kinetic, trap, meeting, all: kinetic + trap + meeting, square: (2 * trap) / sum - X * X, stretch: stretch / sum - X * (P / sum) };
}
/** dψ/dx by differences to the eighth order. */
function slopeOf(re, im, dx) {
  const c = [4 / 5, -1 / 5, 4 / 105, -1 / 280].map((v) => v / dx);
  const one = (f) => Float64Array.from({ length: N }, (_, i) => c.reduce((s, v, k) => s + v * (f[(i + k + 1) % N] - f[(i - k - 1 + N) % N]), 0));
  return [one(re), one(im)];
}

/** κ of the light, from the quanta that it gives each atom in a turn. */
export const lightOf = (quanta, rest) => quanta / (2 * Math.PI * rest.kick);

export class Calming {
  t = 0;
  count = 0;
  crossings = [];
  constructor(params, { random }) {
    this.random = random;
    this.rest = new Rest(params);
    const { grid, V, psi } = this.rest;
    this.wave = qm.evolve1d.splitStep({ grid, V, dt: DT / FINER, g: params.push });
    this.#take(params);
    // It starts off the middle, and squeezed or stretched.
    const { slosh, breath } = params;
    const X = (random() < 0.5 ? -1 : 1) * slosh;
    const b = 1 + breath / 100;
    const shape = Float64Array.from(grid.x, (x) => {
      const s = ((x - X) / b + HALF) / grid.dx;
      const i = Math.floor(s);
      return s < 0 || s >= N - 1 ? 0 : (psi[i] * (1 - s + i) + psi[i + 1] * (s - i)) / Math.sqrt(b);
    });
    const size = 1 / Math.sqrt(add(shape.map((v) => v * v)) * grid.dx);
    this.psi = { re: shape.map((v) => v * size), im: new Float64Array(N) };
    // The loop knows no more than that it may be anywhere near.
    const mass = params.atoms;
    this.slosh = { x: 0, p: 0, xx: 6, pp: 6 * mass * mass, xp: 0 };
    this.breath = { x: 0, p: 0, xx: 0.05, pp: 0.05 * (mass * this.rest.square * this.rest.breath) ** 2, xp: 0 };
    this.force = { tilt: 0, squeeze: 0 };
    const rows = Math.round(LONG * STEPS * ROWS);
    this.river = { re: new Float32Array(rows * N), im: new Float32Array(rows * N), rows, at: 0, filled: 0 };
    this.trail = [];
    this.history = [];
    this.image = null;
    this.#pour(0);
    this.#look();
  }
  #take(params) {
    const { rest } = this;
    this.params = params;
    const { atoms, light, efficiency, shake, gain } = params;
    this.light = lightOf(light, rest);
    const eta = efficiency / 100;
    this.shaking = shake / Math.PI; // ⟨p²⟩ of each atom from the shaking, in a unit of time
    const seen = this.light * atoms * atoms;
    this.sloshing = qm.feedback.oscillator({ strength: seen * rest.shift, efficiency: eta, heating: this.shaking * atoms * atoms, m: atoms });
    this.breathing = qm.feedback.oscillator({ strength: seen * rest.swell, efficiency: eta, omega: rest.breath, m: atoms * rest.square });
    this.steppers = [this.sloshing, this.breathing].map((it) => it.stepper({ dt: DT }));
    this.controls = [this.sloshing.control({ gain }), this.breathing.control({ gain })];
    this.grain = 1 / Math.sqrt(4 * eta * this.light * DT * ((2 * HALF) / PIXELS)); // the camera's noise in one pixel of one picture, in atoms to x₀
  }
  set(params, changed) {
    if (["atoms", "push", "blur", "slosh", "breath"].some((k) => changed.includes(k))) return false;
    this.#take(params);
    return true;
  }
  #normal() {
    return Math.sqrt(-2 * Math.log(1 - this.random())) * Math.cos(2 * Math.PI * this.random());
  }
  get steering() {
    return this.params.steer !== "off" && this.count >= this.params.wait * STEPS;
  }
  /** One picture's worth of time. */
  #step() {
    const { rest, params, steppers: [slosh, breath], controls } = this;
    const { grid } = rest;
    const { atoms } = params;
    const { tilt, squeeze } = this.force;
    // What the light does to the atoms: a random phase that differs from place to place, as far apart as the camera can tell. And the trap shakes.
    const noise = Float64Array.from({ length: N }, () => this.#normal());
    const rough = rest.blurred(noise).map((v) => v * Math.sqrt((this.light * DT) / grid.dx));
    const shake = this.#normal() * Math.sqrt(this.shaking * DT);
    const seen = new Float64Array(N);
    let psi = this.psi;
    for (let k = 0; k < FINER; k++) {
      psi = this.wave.step(psi);
      const { re, im } = psi;
      const kicked = k + 1 === FINER / 2; // all at once, so that each kick adds its energy in full
      for (let i = 0; i < N; i++) {
        const x = grid.x[i];
        const turn = ((tilt * x - (squeeze * x * x) / 2) * DT) / FINER + (kicked ? shake * x + rough[i] : 0);
        const [c, s] = [Math.cos(turn), Math.sin(turn)];
        [re[i], im[i]] = [re[i] * c - im[i] * s, re[i] * s + im[i] * c];
        seen[i] += (re[i] ** 2 + im[i] ** 2) / FINER;
      }
      this.psi = psi;
      if ((k + 1) % (FINER / ROWS) === 0) this.#pour(this.count + (k + 1) / FINER);
    }
    // The picture, and what it says of the two motions that the loop looks for, against where it expects them.
    const smooth = rest.blurred(seen);
    const half = DT / 2;
    const ahead = ({ x, p }, { omega, m }) => x * Math.cos(omega * half) + (p / (m * omega)) * Math.sin(omega * half);
    const X = ahead(this.slosh, this.sloshing);
    const b = Math.min(Math.max(ahead(this.breath, this.breathing), -0.5), 1);
    const [here, shift] = [new Float64Array(PIXELS), [0, 0]];
    const size = [0, 0];
    for (let j = 0; j < PIXELS; j++) {
      const s = (rest.pixels[j] + HALF) / grid.dx;
      const i = Math.floor(s);
      here[j] = atoms * (smooth[i] * (1 - s + i) + smooth[(i + 1) % N] * (s - i)) + this.grain * this.#normal();
      const [n, ...ways] = rest.at(rest.pixels[j], X, b);
      ways.forEach((way, k) => {
        shift[k] += way * atoms * (here[j] - atoms * n);
        size[k] += (way * atoms) ** 2;
      });
    }
    this.image = here;
    this.slosh = slosh.follow(this.slosh, { record: X + shift[0] / size[0], force: tilt * atoms });
    this.breath = breath.follow(this.breath, { record: b + shift[1] / size[1], force: -squeeze * atoms * rest.square * (1 + b) });
    this.count++;
    const within = (v, most) => Math.min(Math.max(v, -most), most);
    this.force = this.steering ? {
      tilt: within(controls[0].force(this.slosh) / atoms, MOST.tilt),
      squeeze: params.steer === "both" ? within(-controls[1].force(this.breath) / (atoms * rest.square), MOST.squeeze) : 0,
    } : { tilt: 0, squeeze: 0 };
    const before = this.now.X;
    this.#look();
    this.said = X + shift[0] / size[0];
    if (before * this.now.X < 0) this.crossings = [...this.crossings.slice(-7), { at: this.count, swing: Math.hypot(this.now.X, this.now.P), way: Math.sign(this.now.X) }];
    this.trail.push([this.slosh.x, this.count]);
    if (this.trail.length > LONG * STEPS) this.trail.shift();
  }
  /** The energy above that of the condensate at rest, in what sloshes, what breathes and all the rest. */
  #look() {
    const { rest } = this;
    const it = energyOf(this.psi, rest.grid, this.params.push);
    const slosh = (it.X ** 2 + it.P ** 2) / 2;
    const b = Math.sqrt(it.square / rest.square) - 1;
    const breath = (rest.square * ((rest.breath * b) ** 2 + (it.stretch / it.square) ** 2)) / 2;
    const over = Math.max(it.all - rest.energy.all, 0);
    this.now = { X: it.X, P: it.P, b, over, slosh, breath: Math.min(breath, Math.max(over - slosh, 0)) };
    this.now.ripples = Math.max(over - slosh - this.now.breath, 0);
    if (this.count % 6 === 0) this.history.push([this.count / STEPS, slosh, this.now.breath, this.now.ripples]);
  }
  /** Writes ψ into the river, with most of the phase that all of it goes through together taken out. */
  #pour(at) {
    const { river, rest: { found }, psi: { re, im } } = this;
    const turn = (found.mu - STRIPES) * at * DT;
    const [c, s] = [Math.cos(turn), Math.sin(turn)];
    const to = river.at * N;
    for (let i = 0; i < N; i++) {
      river.re[to + i] = re[i] * c - im[i] * s;
      river.im[to + i] = re[i] * s + im[i] * c;
    }
    river.at = (river.at + 1) % river.rows;
    river.filled = Math.min(river.filled + 1, river.rows);
  }
  advance(by) {
    this.t += by;
    const to = Math.floor(this.t * STEPS + 1e-6);
    while (this.count < to) this.#step();
  }
  frame() {
    const { river, rest, count: done, params } = this;
    const { grid } = rest;
    const from = Math.ceil((HALF - ACROSS) / grid.dx);
    const nx = N - 2 * from;
    const { rows } = river;
    const data = new Float32Array(2 * nx * rows);
    const top = 1 / Math.max(...rest.psi) ** 2;
    for (let j = 0; j < river.filled; j++) {
      const row = ((river.at - 1 - j + rows) % rows) * N;
      // The far end sinks into the floor.
      const fade = top * Math.min(1, (rows - j) / (0.12 * rows)) * Math.min(1, (river.filled - j) / 6);
      for (let i = 0; i < nx; i++) {
        const [a, b] = [river.re[row + from + i], river.im[row + from + i]];
        const high = Math.hypot(a, b) * fade;
        data[2 * (i * rows + j)] = a * high;
        data[2 * (i * rows + j) + 1] = b * high;
      }
    }
    const step = TURN / (STEPS * ROWS);
    const late = Math.max(this.t * STEPS - done, 0) * ROWS * step;
    const dots = [];
    const show = params.show !== "wave";
    if (show) {
      if (this.image) this.image.forEach((v, j) => {
        const x = rest.pixels[j];
        if (Math.abs(x) < ACROSS) for (let k = 0; k < 3; k++) dots.push(x + (k - 1) * 0.07, -1.1, (RELIEF * top * v) / params.atoms);
      });
      for (const [x, at] of this.trail) if (Math.abs(x) < ACROSS && done - at < 0.88 * LONG * STEPS) dots.push(x, (done - at) * ROWS * step + late, 1.04 * RELIEF);
    }
    return {
      grid: { nx, ny: rows, dx: grid.dx, dy: step, x: grid.x.slice(from, from + nx), y: Float64Array.from({ length: rows }, (_, j) => late + j * step) }, data,
      dots: Float32Array.from(dots), count: done, ...this.now, guess: { X: this.slosh.x, b: this.breath.x }, known: Math.sqrt(this.slosh.xx), steering: this.steering, tilt: this.force.tilt, squeeze: this.force.squeeze,
      history: this.history, crossings: this.crossings, grain: this.grain / (params.atoms * Math.max(...rest.seen)), breathes: rest.breath, late: this.t,
    };
  }
}

const quanta = (v) => (v < 5e-5 ? "0" : v < 0.00995 ? v.toFixed(4) : v < 0.0995 ? v.toFixed(3) : v.toFixed(2));

export default define({
  name: "calm-condensate",
  title: "Calming a condensate",
  tab: "Calming",
  line: "A sloshing condensate is steered to rest by a camera that shakes it too.",
  thumb: { from: 1, to: 8, seconds: 6 },
  params: {
    steer: choice("Steer by", [["off", "Nothing"], ["tilt", "Tilting the trap"], ["both", "Tilting and squeezing"]], "both"),
    light: range("Light from the camera", [0.0003, 1, 0.0001], 0.01, { log: true, text: (v) => `heats by ${quanta(v)} quanta a turn` }),
    efficiency: range("Light that reaches the camera", [2, 100, 1], 60, { text: (v) => `${Math.round(v)}%` }),
    gain: range("How hard it is steered", [0.05, 1.5, 0.05], 0.35, { text: (v) => `$${v.toFixed(2)}\\,\\omega$`, off: (p) => p.steer === "off" }),
    show: choice("Show", [["all", "Wave, camera and estimate"], ["wave", "The wave alone"]], "all"),
    slosh: range("How far off the middle it starts", [0, 4, 0.1], 2.8, { of: "length", advanced: true, text: (v) => `${v.toFixed(1)} x₀` }),
    breath: range("How swollen it starts", [-40, 40, 5], -25, { advanced: true, text: (v) => `${v > 0 ? "+" : v < 0 ? "−" : ""}${Math.abs(v)}%` }),
    atoms: range("Atoms", [200, 100000, 100], 2000, { advanced: true, whole: true, log: true, text: count, note: "More atoms make a clearer picture for the same light on each." }),
    push: range("How hard the atoms push each other, $gN$", [0, 80, 2], 40, { advanced: true, text: (v) => `$${v}\\,\\hbar\\omega\\cdot x_0$` }),
    blur: range("The finest detail in the light", [0.25, 0.8, 0.05], 0.35, { of: "length", advanced: true, text: (v) => `${v.toFixed(2)} x₀`, note: "Finer pictures kick each atom harder." }),
    shake: range("The trap shakes", [0, 0.3, 0.01], 0.05, { advanced: true, text: (v) => (v ? `${v.toFixed(2)} quanta a turn` : "no") }),
    wait: range("Turns before the steering starts", [0, 10, 1], 3, { advanced: true, whole: true, when: (p) => p.steer !== "off" }),
  },
  presets: {
    "Too little light": { steer: "both", light: 0.0003 },
    "Too much light": { steer: "both", light: 1 },
    "Tilting only": { steer: "tilt", light: 0.01 },
  },
  units: { ...CLOUD, also: ["energy", "force"] },
  clock: { unit: "turns of the trap", real: { unit: "turns of the trap", of: "turn", per: () => 1 }, end: 20, rest: 2, step: 0.25, pace: () => 1 / 3.4 },
  still: 4.6,
  simulate: (params, more) => new Calming(params, more),
  readings: ({ over, slosh, breath, ripples, X, guess, count: n, tilt, squeeze }) => ({ energy: over, slosh, breath, ripples, X, guess: guess.X, tilt, squeeze, pictures: n }),
  sound: {
    says: "A note each time the condensate passes the middle of its trap, on the side it is heading for. The wider it sloshes, the higher and louder the note.",
    hear: ({ frame }, { frame: was }) => frame.crossings.filter(({ at }) => at > was.count).map(({ at, swing, way }) => ({
      pitch: 110 * 2 ** (Math.min(swing, 6) / 2.4), seconds: 0.9, loud: Math.min(0.04 + 0.07 * swing, 0.3), side: 0.7 * way, t: at / STEPS,
    })),
  },
  pictures: {
    stage: surface(({ frame }) => ({
      field: { grid: frame.grid, data: frame.data },
      relief: RELIEF,
      gain: 3.2,
      dots: frame.dots,
      corners: (up) => [[-0.9, -1.4], [0.9, -1.4], [0.9, LONG * TURN], [-0.9, LONG * TURN]].map(([x, y]) => [x * ACROSS, y, 0]).concat([[-5, 0, RELIEF * up], [5, 0, RELIEF * up], [-3, 0.9 * LONG * TURN, RELIEF * up], [3, 0.9 * LONG * TURN, RELIEF * up]]),
      pins: [{ text: "x", at: [0.96 * ACROSS, -1, 0] }, { text: "earlier", at: [-1.02 * ACROSS, 0.55 * LONG * TURN, 0] }],
    }), {
      lines: 2,
      above: true,
      home: (aspect) => ({ yaw: 0.42, pitch: aspect > 1.2 ? 0.62 : 0.72, above: 0 }),
      label: "A condensate's wave along its trap, with earlier times farther away: a ridge that winds from side to side and swells and shrinks, until steering straightens it. Its colour is its phase. In front, as dots, is the camera's noisy picture. Arrow keys turn the view.",
      flatLabel: "A condensate's wave along its trap, with earlier times farther away, seen from above: a band that winds from side to side until steering straightens it.",
      flatNotice: "No WebGL 2 in this browser, so this is the view from above.",
    }),
    chart: canvas(chart, { label: "The energy above that of a condensate at rest over time, in three layers: sloshing, breathing and ripples" }),
  },
  words: [
    STORY,
    "The river is the condensate's wave: its place in the trap goes across, and earlier times lie farther back. Colour is phase. Where the condensate moves, the stripes slant, and once it is calm they lie straight across.",
  ],
  tell: (frame, params, say) => {
    const energyOf = (v) => say(v, "energy", `$${quanta(v)}\\,\\hbar\\omega$`);
    const placeOf = (v) => say(v, "length", `${v < 0 ? "−" : ""}${Math.abs(v).toFixed(2)} x₀`);
    const { over, slosh, breath, ripples, guess, X, steering, grain, known } = frame;
    return {
      story: story(frame, params),
      figure: [energyOf(over), "above rest, for each atom"],
      key: "Energy above rest over time, in layers. Strongest: the slosh. Middle: the breathing. Faintest: ripples, which this loop does not steer.",
      rows: [
        ["In the slosh", energyOf(slosh)],
        ["In the breathing", energyOf(breath)],
        ["In ripples", energyOf(ripples)],
        ["Where the middle of it is", placeOf(X)],
        ["Where the loop thinks it is", `${placeOf(guess.X)}, give or take ${placeOf(known)}`],
        ["The camera's noise in one pixel", `${Math.round(100 * grain)}% of the peak`],
        ["The trap now", steering ? `tilted by ${say(Math.abs(frame.tilt), "force", `$${Math.abs(frame.tilt).toFixed(2)}\\,\\hbar\\omega/x_0$`)}, ${frame.squeeze < 0 ? "loosened" : "squeezed"} by ${Math.round(100 * Math.abs(frame.squeeze))}%` : "left alone"],
      ],
    };
  },
  notes: [
    ["The model", "A condensate along a narrow trap, by the Gross–Pitaevskii equation: $i\\hbar\\partial\\psi/\\partial t = (-\\hbar^2\\partial^2/2m + m\\omega^2x^2/2 + gN|\\psi|^2)\\psi$, with the tilt and the squeeze of the trap added. The camera sees the density, blurred, with white noise of density $1/(4\\eta\\kappa)$ in space and time. Light of that strength must also give the atoms a random phase that changes from place to place, with the density κ of its own, or the pair would beat the uncertainty principle. Heating is what one atom takes from those kicks."],
    ["What is not in it", "This is one wave with noise put in by hand, so it cannot show atoms leaving the condensate, nor correlations between them. Szigeti, Hush, Carvalho and Hope found that such simple pictures get the heating by the measurement wrong in detail, and that a full many-mode treatment is needed (Physical Review A 80, 013614, 2009, and Hush and others, New Journal of Physics 15, 113060, 2013). Take it as a picture of the idea and not of an experiment."],
    ["The loop", "It never sees ψ. From each picture it takes two numbers: how far the cloud lies from where it was expected, and how much it has swollen. Each goes to the estimator for a watched oscillator that Feedback cooling uses, with the mass of all the atoms, and at ω for the slosh and close to $\\sqrt{3}$ ω for the breathing. The tilt and the squeeze follow from those estimates. It has no delay."],
    ["The best light", "With little light the pictures are nearly all noise and the loop acts late and clumsily. With much light it knows everything about the slosh, and the kicks fill the cloud with ripples that it does not look for. More atoms move the best light down, since each picture then has more signal for the same kick to each atom."],
    ["How it is worked out", `${STEPS} pictures to a turn of the trap, ${FINER} steps of the wave to a picture, ${N} points over ${2 * HALF} x₀ with $x_0 = \\sqrt{\\hbar/m\\omega}$, and ${PIXELS} pixels. The dots in front are the last picture alone. Height is the density. Dots along the river are where the loop thought the middle was. The colour leaves out most of the phase that the whole condensate goes through together, so that a calm one has ${STRIPES} stripes to a turn.`],
  ],
});

function story({ steering, slosh, breath, over, grain, late: t }, { steer, light, wait }) {
  if (!steering) {
    return steer === "off"
      ? "Nobody steers. The condensate swings from side to side and swells and shrinks, and nothing in the trap stops it. The light only adds ripples."
      : `The condensate was let go off its middle, and squeezed. The camera's pictures are noisy, and the loop first finds the motion in them. It starts to steer after ${wait === 1 ? "1 turn" : `${wait} turns`}.`;
  }
  if (over > 0.4 && light * t > 0.45 * over && slosh < 0.3 * over) return "The slosh is under control, but the light itself has heated the cloud: it is full of ripples and has swollen. The loop knows only two motions, and these are not among them.";
  if (light < 0.001 && grain > 1 && slosh > 0.3) return "In this little light the pictures are nearly all noise. The loop is slow to be sure of anything, and each push is partly a guess.";
  if (slosh > 0.3) return steer === "both" ? "The trap tilts against the swing and tightens against the swelling, both by what the noisy pictures say." : "The trap tilts against the swing that the noisy pictures show.";
  if (breath > 0.05 && steer === "tilt") return "The swing is gone, but it still swells and shrinks. Tilting cannot reach that: only squeezing the trap can.";
  return over < 0.25 ? "Calm. The stripes lie straight, so all of the condensate goes through its phase together. What energy is left is mostly what the light and the shaking put in." : "The big motions are gone. What is left is in finer ripples, from the light.";
}

function chart(c, { frame: { history, late }, theme, w, h }) {
  if (history.length < 2) return;
  const all = history.map(([, a, b, d]) => a + b + d);
  const top = 1.08 * Math.max(...all, 0.2);
  const long = Math.max(6, late);
  const [X, Y] = [(t) => (t / long) * w, (v) => h - 2 - (v / top) * (h - 6)];
  const layers = [[() => 0, ([, , , d]) => d, 0.14], [([, , , d]) => d, ([, , b, d]) => b + d, 0.38], [([, , b, d]) => b + d, ([, a, b, d]) => a + b + d, 0.85]];
  for (const [low, high, shade] of layers) {
    c.beginPath();
    history.forEach((it, i) => c[i ? "lineTo" : "moveTo"](X(it[0]), Y(high(it))));
    for (const it of [...history].reverse()) c.lineTo(X(it[0]), Y(low(it)));
    c.closePath();
    c.fillStyle = theme.veil(shade);
    c.fill();
  }
  polyline(c, [[0, Y(0)], [w, Y(0)]], theme.rule, 1);
}
