// An atom in a trap that is watched and steered. Watching pins down where it is, and a push that depends on what was seen brings it to rest. The
// picture is the state of whoever has the record: its Wigner function. A state that starts as one round hill keeps the shape of a hill,
// for which the library has formulas. A cat or an exact number of quanta goes by its density matrix, until it is such a hill too.

import { STORY, choice, define, range } from "./kit/define.js";
import { disc, polyline, signed } from "./kit/draw.js";
import { canvas, surface } from "./kit/pictures.js";
import { qm } from "./kit/qm.js";
import { PlaneMap, oscillator, superpose } from "./parts/phase-space.js";
import { TRAP } from "./parts/units.js";
import { ring } from "./tunnelling.js";

/** Steps to a turn, in each of which the detector gives one number and the push stays as it is. */
export const STEPS = 48;
const DT = (2 * Math.PI) / STEPS; // with ħ = m = ω = 1
const LEVELS = 52;
const REACH = 6.4; // of the map of a state in number states, and of any other until it needs more
const RELIEF = 4.6;
const TRAIL = 1.5 * STEPS;
const SHOWN = 6 * STEPS; // of the record, in the chart
const PUSH = 0.9; // the force of a push by hand, in ħω/x₀
const CROWDED = 60; // quanta: a run that nobody steers starts again from there

/** Quanta a turn, from kicks of the momentum, to what the library calls strength and heating: ⟨p²⟩/2 grows by strength/2 a unit of time. */
const kicks = (quanta) => quanta / Math.PI;
export const watched = ({ strength, efficiency, heat }) => qm.feedback.oscillator({ strength: kicks(strength), efficiency: efficiency / 100, heating: kicks(heat) });
/** The energy that steering settles at for any strength, in ħω. */
export const settled = (params, strength = params.strength) => watched({ ...params, strength }).control({ gain: params.gain }).energy;
export const RANGE = [0.01, 10]; // quanta a turn
/** The strength with the least of it, by thirds of what is left on a log scale. */
export function bestStrength(params) {
  let [a, b] = RANGE.map(Math.log);
  for (let i = 0; i < 40; i++) {
    const [u, v] = [a + (b - a) / 3, b - (b - a) / 3];
    if (settled(params, Math.exp(u)) < settled(params, Math.exp(v))) b = v;
    else a = u;
  }
  return Math.exp((a + b) / 2);
}

/** x, p and their squares in number states, for moments and for the push. */
function ladder(n) {
  const zero = () => ({ n, re: new Float64Array(n * n), im: new Float64Array(n * n) });
  const [x, p, H] = [zero(), zero(), zero()];
  for (let i = 0; i < n; i++) {
    H.re[i * n + i] = i + 0.5;
    if (!i) continue;
    const v = Math.sqrt(i / 2);
    x.re[(i - 1) * n + i] = x.re[i * n + i - 1] = v;
    p.im[(i - 1) * n + i] = -v;
    p.im[i * n + i - 1] = v;
  }
  return { x, p, H };
}
const scaled = (A, s) => ({ n: A.n, re: A.re.map((v) => v * s), im: A.im.map((v) => v * s) });

/** Means, variances and what tells a hill from anything else: how pure it is against a hill as wide, and how its tails go. */
export function momentsOf({ n, re, im }) {
  // ⟨a^s⟩ weighted by levels gives every moment up to the fourth.
  const root = (i, s) => {
    let v = 1;
    for (let k = 1; k <= s; k++) v *= i + k;
    return Math.sqrt(v);
  };
  const of = (s, weight) => { // tr(ρ a^s f(n)), with f by the level that is left
    let [u, v] = [0, 0];
    for (let i = 0; i + s < n; i++) {
      const w = root(i, s) * weight(i);
      u += w * re[(i + s) * n + i];
      v += w * im[(i + s) * n + i];
    }
    return [u, v];
  };
  const [a, b] = of(1, () => 1);
  const [c, d] = of(2, () => 1);
  const [N] = of(0, (i) => i);
  const [x, p] = [Math.SQRT2 * a, Math.SQRT2 * b];
  const [xx, pp, xp] = [N + 0.5 + c - x * x, N + 0.5 - c - p * p, d - x * p];
  let pure = 0;
  for (let q = 0; q < re.length; q++) pure += re[q] * re[q] + im[q] * im[q];
  return { x, p, xx, pp, xp, pure, like: 1 / (2 * Math.sqrt(xx * pp - xp * xp)) };
}

const maps = {}; // by their points: the tables are costly to make

export class Watching {
  t = 0;
  count = 0;
  hand = 0;
  crossings = [];
  constructor(params, { random }) {
    this.random = random;
    this.#take(params);
    this.#begin();
  }
  #take(params) {
    this.params = params;
    this.atom = watched(params);
    this.stepper = this.atom.stepper({ dt: DT });
    this.control = this.atom.control({ gain: params.gain });
    this.best = bestStrength(params);
    this.curve = Array.from({ length: 49 }, (_, i) => {
      const s = RANGE[0] * (RANGE[1] / RANGE[0]) ** (i / 48);
      return [s, settled(params, s), watched({ ...params, strength: s }).floor];
    });
    this.monitor = null;
  }
  set(params, changed) {
    if (["start", "warmth", "alpha", "quanta", "phase"].some((k) => changed.includes(k))) return false;
    this.#take(params);
    if (changed.includes("steer")) this.hand = 0;
    return true;
  }
  /** What is known at the start. `rho` holds a state that is not one round hill. */
  #begin() {
    const { start, warmth, alpha, quanta } = this.params;
    const { coherent, fock } = oscillator;
    this.rho = null;
    this.now = this.atom.thermal(warmth);
    this.edge = this.least = start === "warm" ? Math.min(2.6 * Math.sqrt(warmth + 0.5) + 1, 12) : 5.2;
    if (start !== "warm") {
      this.rho = matrixOf(start === "cat" ? superpose([[1, 0, coherent(LEVELS, alpha)], [1, 0, coherent(LEVELS, alpha, Math.PI)]]) : fock(LEVELS, quanta));
      this.now = momentsOf(this.rho);
    }
    this.trail = [];
    this.record = [];
  }
  /** One of a normal distribution. */
  #normal() {
    return Math.sqrt(-2 * Math.log(1 - this.random())) * Math.cos(2 * Math.PI * this.random());
  }
  get steering() {
    return this.params.steer === "loop" && this.count >= this.params.wait * STEPS - 1e-9;
  }
  get force() {
    if (this.params.steer === "hand") return this.hand * PUSH;
    return this.steering ? this.control.force(this.now) : 0;
  }
  push(way) {
    this.hand = Math.sign(way);
  }
  #step() {
    const { force, now } = this;
    const noise = this.#normal();
    let record;
    if (this.rho) {
      if (!this.monitor) {
        const { x, H } = (this.ladder ??= ladder(LEVELS));
        const { strength, heating, efficiency } = this.atom;
        this.monitor = qm.lindblad.monitor({
          H, jumps: [scaled(x, Math.sqrt(strength)), ...(heating > 0 ? [scaled(x, Math.sqrt(heating))] : [])], dt: DT,
          efficiency: heating > 0 ? [efficiency, 0] : [efficiency], drives: [scaled(x, -1)],
        });
      }
      const heard = this.atom.heating > 0 ? 2 : 1;
      const { state, record: said } = this.monitor.step(this.rho, { noise: heard === 2 ? [noise, 0] : [noise], drive: [force] });
      this.rho = state.re.length === LEVELS ? matrixOf(state) : { n: LEVELS, re: state.re, im: state.im };
      this.now = momentsOf(this.rho);
      record = said[0] / (2 * Math.sqrt(this.atom.efficiency * this.atom.strength)); // the library's is √η⟨L + L†⟩
      // One hill by now, so go on with that. It is the same state to within a part in a few hundred.
      if (Math.abs(this.now.pure / this.now.like - 1) < 3e-3 || this.now.x ** 2 + this.now.p ** 2 > 40) this.rho = null;
    } else {
      ({ state: this.now, record } = this.stepper.step(now, { noise, force }));
    }
    this.count++;
    const { x, p, xx } = this.now;
    if (now.x * x < 0) this.crossings = [...this.crossings.slice(-7), { at: this.count, swing: Math.hypot(x, p), way: Math.sign(x - now.x), known: this.now.pure ?? 1 }];
    this.trail.push([x, p, this.count]);
    this.record.push([this.count, record, x, Math.sqrt(xx), force]);
    if (this.trail.length > TRAIL) this.trail.shift();
    if (this.record.length > SHOWN) this.record.shift();
    // The picture makes room at once and closes in slowly.
    const wants = Math.max(4.2, Math.hypot(x, p) + 2.2 * Math.sqrt(Math.max(xx, this.now.pp)) + 0.8);
    this.edge += (wants - this.edge) * (wants > this.edge ? 0.12 : 0.006);
    if (this.atom.energy(this.now) > CROWDED) this.#begin();
  }
  advance(by) {
    this.t += by;
    const to = Math.floor(this.t * STEPS + 1e-6);
    while (this.count < to) this.#step();
  }
  frame() {
    const { params, atom, edge, count } = this;
    const riding = params.view === "riding";
    const since = 2 * Math.PI * Math.max(this.t - count / STEPS, 0); // between two numbers from the detector it only turns
    const turned = riding ? -(2 * Math.PI * count) / STEPS : since;
    const now = turnedBy(this.now, turned);
    const points = params.detail;
    let field;
    let [lowest, height] = [0, 0];
    if (this.rho) {
      const map = (maps[points] ??= new PlaneMap({ reach: REACH, points }));
      const W = map.wigner(this.rho, turned);
      const data = new Float32Array(2 * W.length);
      W.forEach((w, q) => {
        data[2 * q] = w;
        lowest = Math.min(lowest, w);
        height = Math.max(height, w);
      });
      field = { grid: map.grid, data };
    } else {
      field = hill(now, Math.max(edge, REACH), points);
      height = 1 / (2 * Math.sqrt(now.xx * now.pp - now.xp ** 2));
    }
    const energy = (now.x ** 2 + now.p ** 2 + now.xx + now.pp) / 2;
    const dots = new Float32Array(9 * this.trail.length);
    this.trail.forEach(([x, p, at], i) => {
      for (let k = 0; k < 3; k++) { // on the way to the next number it turns
        const by = at === count ? since : (k * DT) / 3;
        const it = turnedBy({ x, p }, riding ? -(2 * Math.PI * at) / STEPS : (at === count ? (k * by) / 2 : by));
        dots.set([it.x, it.p, 0.03], 9 * i + 3 * k);
      }
    });
    return {
      ...field, dots, edge, lowest, height, energy, steering: this.steering, whole: !this.rho, count, crossings: this.crossings, best: this.best,
      where: Math.sqrt(this.now.xx), pure: this.rho ? this.now.pure : height, swing: Math.hypot(now.x, now.p), force: this.force,
      settles: this.control.energy, floor: atom.floor, known: Math.sqrt(atom.variances.xx), record: this.record, noise: Math.sqrt(1 / (4 * atom.efficiency * atom.strength * DT)),
      curve: this.curve,
    };
  }
}
/** |ψ⟩⟨ψ| */
function matrixOf({ re, im }) {
  const n = re.length;
  const out = { n, re: new Float64Array(n * n), im: new Float64Array(n * n) };
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      out.re[i * n + j] = re[i] * re[j] + im[i] * im[j];
      out.im[i * n + j] = im[i] * re[j] - re[i] * im[j];
    }
  }
  return out;
}
/** A state after the trap alone has turned it by this angle. */
function turnedBy({ x, p, xx = 0, pp = 0, xp = 0 }, angle) {
  const [c, s] = [Math.cos(angle), Math.sin(angle)];
  return { x: c * x + s * p, p: c * p - s * x, xx: c * c * xx + 2 * c * s * xp + s * s * pp, pp: s * s * xx - 2 * c * s * xp + c * c * pp, xp: c * s * (pp - xx) + (c * c - s * s) * xp };
}
/** πħW of a round or oval hill, by rows of x and then p. */
function hill({ x, p, xx, pp, xp }, half, points) {
  const step = (2 * half) / (points - 1);
  const at = Float64Array.from({ length: points }, (_, i) => i * step - half);
  const det = xx * pp - xp * xp;
  const data = new Float32Array(2 * points * points);
  const top = 1 / (2 * Math.sqrt(det));
  for (let i = 0; i < points; i++) {
    const u = at[i] - x;
    for (let j = 0; j < points; j++) {
      const v = at[j] - p;
      data[2 * (i * points + j)] = top * Math.exp(-(pp * u * u - 2 * xp * u * v + xx * v * v) / (2 * det));
    }
  }
  return { grid: { x: at, y: at, dx: step, dy: step, nx: points, ny: points }, data };
}

/** The distance between two coherent states at ±α, in x₀. */
const apart = (v) => 2 * Math.SQRT2 * v;
const quanta = (v) => (v < 0.0995 ? v.toFixed(3) : v < 9.95 ? v.toFixed(2) : v.toFixed(1));
const beginning = {
  warm: "At first all that is known is how warm it was, so the state is one low, wide hill.",
  cat: "It starts in two places at once, with ripples between them.",
  fock: "It starts with an exact number of quanta: rings, and no telling where on them.",
};
function story({ steering, whole, pure, swing, energy, settles }, { start, steer, wait }, early) {
  if (early) return `${beginning[start]} Each number from the detector says a little about where it is, and the hill draws together.`;
  if (!whole) return "The record is deciding between the places it could be in. Ripples need both of them, so they go as it finds out.";
  if (steer === "hand") return "Now you hold the trap. Push against the way it is moving, a quarter of a turn before it is farthest out. The figures say whether that took energy away.";
  if (!steering) {
    return steer === "loop"
      ? `Whoever has the record knows where it is by now, yet it swings as widely as before. The steering starts after ${wait === 1 ? "1 turn" : `${wait} turns`}.`
      : "Whoever has the record knows where it is, and it swings on all the same. Looking also kicks it, so by itself it only gets hotter.";
  }
  if (swing > 2.2 && energy > 1.6 * settles) return "Each push goes against the motion that the record shows, so the hill spirals in towards the middle.";
  return pure > 0.6
    ? "It is held near the middle. What is left is mostly the uncertainty principle and the kicks of the looking itself."
    : "It is held near the middle, but the record leaves much open, so the hill stays low and wide. More light reaching the detector would help.";
}

export default define({
  name: "feedback-cooling",
  title: "Feedback cooling",
  line: "Watch an atom, push back at what you see, and it comes to rest.",
  thumb: { from: 0, to: 13, seconds: 8 },
  params: {
    start: choice("Start as", [["warm", "Warm"], ["cat", "Cat state"], ["fock", "Exact number"]], "warm"),
    steer: choice("Steering", [["off", "Off"], ["loop", "By the record"], ["hand", "By hand"]], "loop"),
    strength: range("How hard it is watched", RANGE.concat(0.01), 0.3, { log: true, text: (v) => `heats by ${quanta(v)} quanta a turn` }),
    efficiency: range("Light that reaches the detector", [2, 100, 1], 60, { text: (v) => `${Math.round(v)}%` }),
    heat: range("Heating from elsewhere", [0, 3, 0.01], 0.3, { text: (v) => (v ? `${v.toFixed(2)} quanta a turn` : "none") }),
    gain: range("How hard it is steered", [0.05, 2, 0.05], 0.3, { text: (v) => `$${v.toFixed(2)}\\,\\omega$`, off: (p) => p.steer !== "loop" }),
    below: choice("Under the picture", [["record", "The record"], ["best", "The best strength"]], "record", { look: true, advanced: true, note: "The record is what the detector gave. The best strength is a curve of how cold the atom gets, against how hard it is watched." }),
    view: choice("Watch", [["still", "Standing still"], ["riding", "Riding along"]], "still", { advanced: true, note: "Riding along, the map turns with the trap, so an atom left alone stays in its place and only the pushes show." }),
    warmth: range("Quanta at the start", [1, 20, 1], 7, { advanced: true, whole: true, when: (p) => p.start === "warm" }),
    alpha: range("Distance between the two places", [1, 2.4, 0.1], 2.2, { advanced: true, of: "length", is: apart, text: (v) => `${apart(v).toFixed(1)} x₀`, when: (p) => p.start === "cat" }),
    quanta: range("Quanta, $n$", [1, 10, 1], 5, { advanced: true, whole: true, when: (p) => p.start === "fock" }),
    wait: range("Turns before the steering starts", [0, 12, 1], 4, { advanced: true, whole: true, when: (p) => p.steer === "loop", note: "It has to be found before it can be steered." }),
    detail: choice("Points across the map", [80, 160, 240].map((n) => [n, String(n)]), 160, { advanced: true, whole: true, note: "Only the picture depends on it." }),
  },
  presets: {
    "Watch only": { steer: "off" },
    "Nearly perfect": { steer: "loop", strength: 0.3, efficiency: 100, heat: 0, gain: 1 },
    "Too much light": { steer: "loop", strength: 10, efficiency: 60, heat: 0.3 },
  },
  buttons: [
    { label: "Hold: push left", hold: ["push", -1], release: ["push", 0], when: (p) => p.steer === "hand" },
    { label: "Hold: push right", hold: ["push", 1], release: ["push", 0], when: (p) => p.steer === "hand" },
  ],
  units: { ...TRAP, also: ["energy"] },
  clock: { unit: "turns", real: { unit: "turns", of: "turn", per: () => 1 }, step: 0.125, pace: () => 1 / 3.2, most: 0.25, hold: true },
  still: 5.4,
  simulate: (params, more) => new Watching(params, more),
  readings: ({ energy, settles, floor, best, where, pure, lowest, force, count }) => ({ energy, settles, floor, best, where, purity: pure, lowest, force, count }),
  sound: {
    says: "A note each time the atom passes the middle of the trap, on the side it is heading for. The wider it swings, the higher and louder the note, so you hear it calm down.",
    hear: ({ frame }, { frame: was }) => frame.crossings.filter(({ at }) => at > was.count).map(({ at, swing, way }) => ({
      pitch: 165 * 2 ** (Math.min(swing, 9) / 3), seconds: 0.7, loud: Math.min(0.04 + 0.045 * swing, 0.3), side: 0.7 * way, t: at / STEPS,
    })),
  },
  pictures: {
    stage: surface(({ frame }) => {
      const { edge } = frame;
      return {
        field: { grid: frame.grid, data: frame.data },
        relief: RELIEF * (edge / 5),
        gain: 5,
        dots: frame.dots,
        corners: (up) => [...ring([0, 0], edge, 24).map((p) => [...p, 0]), [0, 0, Math.max(0.8, frame.height) * RELIEF * (edge / 5) * up]],
        pins: [{ text: "x", at: [edge, 0, 0] }, { text: "p", at: [0, edge, 0] }],
      };
    }, {
      lines: 2,
      signed: true,
      above: true,
      home: () => ({ yaw: -0.5, pitch: 0.66, above: 0 }),
      label: "What is known of an atom in a trap, as its Wigner function over position and momentum: a hill that draws together as the atom is watched, goes round the middle, and spirals in once it is steered. Arrow keys turn the view.",
      flatLabel: "What is known of an atom in a trap, over position and momentum, seen from above: a bright patch that goes round the middle, and spirals in once it is steered.",
      flatNotice: "No WebGL 2 in this browser, so this is the view from above.",
    }),
    chart: canvas((c, state) => (state.params.below === "best" ? best : record)(c, state), { label: "The noisy record of the detector with the place worked out from it, or the energy that steering settles at against how hard the atom is watched" }),
  },
  words: [
    STORY,
    "Nobody can look for free. More light says more about where the atom is, and kicks it more. Too little loses it, too much heats it, so there is a best strength. Turn the first slider to find it.",
  ],
  tell: (frame, params, say) => {
    const energyOf = (v, digits = 2) => say(v, "energy", `$${v.toFixed(digits)}\\,\\hbar\\omega$`);
    const { energy, settles, best: at, floor, where, pure, lowest, count, noise } = frame;
    const near = Math.abs(Math.log(params.strength / at)) < 0.2;
    return {
      story: story(frame, params, count < 0.6 * STEPS),
      figure: [energyOf(energy, energy < 9.95 ? 2 : 1), `of energy. The least there is is ${say(0.5, "energy", "$\\tfrac12\\,\\hbar\\omega$")}`],
      key: params.below === "best"
        ? "Energy that steering settles at, against how hard the atom is watched, both on log scales. The dot is where you are. Dashed: if the push were as hard as it takes."
        : `Dots: what the detector said, one number each 1/${STEPS} of a turn, off by ${say(noise, "length", `${noise.toFixed(1)} x₀`)}. Line: where the atom is by all of them so far, with the band it is known to.`,
      rows: [
        ["Steered, it settles on average at", energyOf(settles)],
        ["The best strength for that", near ? "about this one" : `${quanta(at)} quanta a turn, for ${energyOf(settled(params, at))}`],
        ["The least a harder push could reach", energyOf(floor)],
        ["Its place is known to", `±${say(where, "length", `${where.toFixed(2)} x₀`)}`],
        ["Purity, $\\mathrm{Tr} \\rho^2$", pure.toFixed(2)],
        ["Lowest point of the map", lowest < -5e-3 ? signed(lowest, 2) : "nowhere negative"],
      ],
    };
  },
  leavesOut: "The delay between looking and pushing, which every laboratory has, and noise in the push itself. The trap is a perfect spring in one dimension.",
  notes: [
    ["The model", "A harmonic oscillator whose position is watched all the time, as light scattered by a trapped atom, ion or glass bead does. The state follows $d\\rho = -(i/\\hbar)[H, \\rho]\\,dt + \\mathcal{D}[L]\\rho\\,dt + \\sqrt{\\eta} (L\\rho + \\rho L^{\\dagger} - \\langle L + L^{\\dagger}\\rangle\\rho)\\,dW$, with $L = \\sqrt{k}\\,x$ and efficiency $\\eta$, and the record is $x$ with white noise of density $1/(4\\eta k)$. The looking kicks the momentum by $\\hbar^2k$ a unit of time, or $\\pi k$ quanta a turn with $k$ in $\\omega/x_0^2$. Heating from elsewhere kicks it in the same way, and leaves no record."],
    ["Whose state it is", "The hill is what the record lets one say about the atom, and not a cloud of atoms. Someone without the record would have to go on with a wide hill. Averaged over many runs the hills add up to that one, as the tests of the library check."],
    ["The steering", "The push is $-g p - s x$ at the estimated place, with $s = g^2/(\\sqrt{4\\omega^2 + g^2} + 2\\omega)$ for damping $g$. For a push that costs as its square this is the best there is. It acts at once. In a laboratory it comes late, which is not in here."],
    ["The best strength", "The energy that it settles at is a closed form. With all the light caught and no other heating, the weakest look is the best and leads to $\\tfrac12\\hbar\\omega$, though slowly. Heating from elsewhere has to be outrun, and that is what makes a best strength. Experiments with a levitated glass bead have come down to about half a quantum above the ground state this way (Magrini and others, Nature 595, 373, 2021)."],
    ["How it is worked out", `Each turn has ${STEPS} steps with one number from the detector in each. A round hill stays one, and its middle and widths follow exactly by a Kalman filter. A cat or an exact number goes by its density matrix in ${LEVELS} number states until it is a round hill to within 0.3% in its purity, usually after a turn or two.`],
    ["The picture", "Height is $\\pi\\hbar W$, so 1 is a pure round hill. The dots on the floor are the last turn and a half of its middle. The picture closes in as the swing gets smaller: floor lines stay 2 x₀ apart, with $x_0 = \\sqrt{\\hbar/m\\omega}$."],
  ],
});

function record(c, { frame: { record: list, count, noise }, theme, w, h }) {
  if (!list.length) return;
  const tall = Math.max(4.5, ...list.map(([, , x, wide]) => Math.abs(x) + 1.4 * wide), Math.min(1.1 * noise, 7));
  const [X, Y] = [(at) => w - 6 - ((count - at) / SHOWN) * (w - 6), (v) => h / 2 - (v / tall) * (h / 2 - 3)];
  polyline(c, [[0, Y(0)], [w, Y(0)]], theme.line, 1);
  c.beginPath();
  list.forEach(([at, , x, wide], i) => c[i ? "lineTo" : "moveTo"](X(at), Y(x + wide)));
  for (const [at, , x, wide] of [...list].reverse()) c.lineTo(X(at), Y(x - wide));
  c.closePath();
  c.fillStyle = theme.veil(0.16);
  c.fill();
  for (const [at, said] of list) if (Math.abs(said) < tall) disc(c, X(at), Y(said), 1.2, theme.bar);
  polyline(c, list.map(([at, , x]) => [X(at), Y(x)]), theme.strong, 2);
  const [, , x] = list.at(-1);
  disc(c, X(count), Y(x), 3.5, theme.strong);
}
function best(c, { frame: { curve, settles, best: at }, params, theme, w, h }) {
  const top = Math.log(Math.min(Math.max(...curve.map(([, e]) => e), 1), 60));
  const low = Math.log(0.45);
  const X = (s) => 6 + (Math.log(s / RANGE[0]) / Math.log(RANGE[1] / RANGE[0])) * (w - 12);
  const Y = (e) => h - 4 - ((Math.log(e) - low) / (top - low)) * (h - 12);
  polyline(c, [[0, Y(0.5)], [w, Y(0.5)]], theme.rule, 1);
  polyline(c, curve.map(([s, , floor]) => [X(s), Y(floor)]), theme.soft, 1.5, [5, 5]);
  polyline(c, curve.map(([s, e]) => [X(s), Y(e)]), theme.strong, 2);
  polyline(c, [[X(at), Y(settled(params, at)) + 5], [X(at), h]], theme.rule, 1, [2, 4]);
  disc(c, X(params.strength), Y(settles), 5, theme.strong);
}
