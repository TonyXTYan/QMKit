// A two-level atom and one mode of light that pass a quantum back and forth, after Jaynes and Cummings. Each is drawn by itself: the atom as a
// Wigner function on the ball, the light as one over the plane, and under them how likely the atom is to be found excited.
//
// With nothing lost, the pair is worked out at any time at once: an excited atom with n photons only ever trades places with an atom at rest
// and n + 1. With loss it is one density matrix of both, which the library takes on in steps.

import { qm } from "./kit/qm.js";
import { average, pure, purity } from "./parts/decay.js";
import { HUES, hues, level } from "./kit/plain.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, SERIF, disc, lowestOf, percent, pixels, polyline } from "./kit/draw.js";
import { finer } from "./kit/field.js";
import { gentle } from "./kit/gentle.js";
import { Globe } from "./kit/globe.js";
import { canvas } from "./kit/pictures.js";
import { MOST, PlaneMap, SpinMap, oscillator, paint, spinState, superpose } from "./parts/phase-space.js";
import { COUPLING } from "./parts/units.js";
import { arrowOf } from "./qubit-decoherence.js";

const POINTS = 145; // across the light's map
const SAMPLES = 900; // along the curve
const STEP = 1 / 16; // between two states that are kept on the way, with loss
const TICK = 2 ** -40; // what the library's stepper counts in, so that it can go to any time
const BRIGHT = ["coherent", "bright", "cat"]; // made of coherent states, so with a mean number of photons to choose
const lossy = ({ leak, decay }) => leak > 0 || decay > 0;
const root = (db) => (db * Math.LN10) / 20;

/** The light at the start, as a density matrix over as many number states as it needs. */
export function lightOf({ light, quanta, photons, warmth, squeeze, phase }) {
  const { coherent, fock, squeezed, bright } = oscillator;
  const size = Math.sqrt(photons);
  if (light === "thermal") {
    const ratio = warmth / (1 + warmth);
    const n = Math.min(Math.max(Math.ceil(Math.log(1e-6) / Math.log(ratio)), 1) || 1, MOST - 1);
    const out = { n, re: new Float64Array(n * n), im: new Float64Array(n * n) };
    for (let i = 0; i < n; i++) out.re[i * (n + 1)] = (ratio ** i * (1 - ratio)) / (1 - ratio ** n);
    return out;
  }
  const made = superpose({
    fock: (n) => [[1, 0, fock(n, quanta)]],
    coherent: (n) => [[1, 0, coherent(n, size)]],
    squeezed: (n) => [[1, 0, squeezed(n, root(squeeze))]],
    bright: (n) => [[1, 0, bright(n, size, root(squeeze))]],
    // An odd cat of no size is one photon, which the difference of two equal states cannot say.
    cat: (n) => (phase === 180 && photons === 0 ? [[1, 0, fock(n, 1)]] : [[1, 0, coherent(n, size)], [Math.round(Math.cos((phase * Math.PI) / 180)), Math.round(Math.sin((phase * Math.PI) / 180)), coherent(n, size, Math.PI)]]),
  }[light](MOST - 1));
  // Up to where what lies above adds up to less than one part in a million.
  let [n, above] = [MOST - 1, 0];
  while (n > 1 && (above += made.re[n - 1] ** 2 + made.im[n - 1] ** 2) < 1e-6) n--;
  return pure(superpose([[1, 0, { re: made.re.slice(0, n), im: made.im.slice(0, n) }]]));
}

/** The atom at the start, as amplitudes of its state at rest, which is at the top of the ball, and its excited one. */
const atomOf = ({ atom, turn }) => (atom === "both" ? spinState.coherent(1, Math.PI / 2, (turn * Math.PI) / 180) : spinState.dicke(1, atom === "excited" ? 1 : 0));

/** How fast an excited atom and n photons swing, over g. For an atom at rest that is n − 1. */
const rabiOf = (detuning) => {
  const it = qm.cavity.jaynesCummings({ g: 1, delta: detuning });
  return (n) => it.rabi(n);
};

/**
 * When the swings of all the numbers of photons are first back in step, in 1/g: neighbours have then come one whole turn apart. Null where
 * there are too few photons, or too many numbers of them, for that to show.
 */
export function revival({ light, photons, phase, detuning }) {
  if (!BRIGHT.includes(light) || photons < 3) return null;
  const whole = Math.PI * Math.sqrt(4 * (photons + 1) + detuning * detuning);
  return light === "cat" && phase !== 90 ? whole / 2 : whole; // only every other number is there
}
/**
 * Whether so many photons are gone by the revival that next to nothing is left of it. Each that goes changes the rate of the swings at a
 * moment that nobody knows, so what comes back is e^{−(n̄κ + γ/2)T} of what a closed box would give.
 */
export function drowned(params) {
  const { photons, leak = 0, decay = 0 } = params;
  return revival(params) * (photons * leak + decay / 2) > 1.5;
}

/** How far out the light's map can reach, in x₀, once the atom has added its quantum. */
function reachOf({ light, quanta, photons, warmth, squeeze }) {
  const [out, wide] = [Math.sqrt(2 * photons), 1.7 * Math.exp(root(squeeze))];
  return Math.min(Math.max({
    fock: Math.sqrt(2 * quanta + 3) + 1.4, coherent: out + 2.3, cat: out + 2.3, thermal: 2.1 * Math.sqrt(2 * warmth + 1) + 0.6, squeezed: wide + 1, bright: Math.max(out + 2.3, Math.hypot(out, wide) + 0.9),
  }[light], 3), 9);
}
const planes = new Map(); // by how far they reach and how fine they are: their tables are costly to make, and the same for every run
const planeFor = (reach, points) => {
  const edge = Math.ceil(2 * reach) / 2;
  const name = `${edge} ${points}`;
  if (!planes.has(name)) {
    if (planes.size > 3) planes.clear();
    planes.set(name, new PlaneMap({ reach: edge, points }));
  }
  return planes.get(name);
};
let ball = null;

/** Two rows, or two columns, of a square matrix made into sums of the two: a ← A a + B b and b ← B a + A* b, with B = i·β. For columns, with the conjugates. */
function mix({ re, im }, size, p, q, [c, s, beta], columns) {
  const [from, step] = columns ? [[p, q], size] : [[p * size, q * size], 1];
  const sign = columns ? -1 : 1;
  const [y, b] = [sign * s, sign * beta];
  for (let k = 0, i = from[0], j = from[1]; k < size; k++, i += step, j += step) {
    const [ar, ai, br, bi] = [re[i], im[i], re[j], im[j]];
    re[i] = c * ar - y * ai - b * bi;
    im[i] = c * ai + y * ar + b * br;
    re[j] = c * br + y * bi - b * ai;
    im[j] = c * bi - y * br + b * ar;
  }
}

/** The atom and the light together, with a clock that counts in 1/g. */
export class AtomAndLight {
  t = 0;
  constructor(params) {
    this.set(params);
  }
  set(params) {
    this.params = params;
    const light = lightOf(params);
    const atom = pure(atomOf(params));
    const n = (this.n = light.n + 1); // with room for the atom's quantum
    const size = (this.size = 2 * n);
    // ρ of the pair: the atom's number counts first, 0 at rest and 1 excited, and the light's runs fastest.
    this.start = { n: size, re: new Float64Array(size * size), im: new Float64Array(size * size) };
    for (let q = 0; q < 4; q++) {
      const at = (q >> 1) * n * size + (q & 1) * n;
      for (let i = 0; i < light.n; i++) {
        for (let j = 0; j < light.n; j++) {
          const k = i * light.n + j;
          this.start.re[at + i * size + j] = atom.re[q] * light.re[k] - atom.im[q] * light.im[k];
          this.start.im[at + i * size + j] = atom.re[q] * light.im[k] + atom.im[q] * light.re[k];
        }
      }
    }
    this.known = params.light !== "thermal" && !lossy(params); // nobody but the two holds any part of the state
    const rabi = rabiOf(params.detuning);
    this.rates = Float64Array.from({ length: n }, (_, k) => rabi(k));
    this.back = revival(params);
    this.end = this.back ? Math.max(1.25 * this.back * (params.light === "cat" && params.phase !== 90 ? 2 : 1), 12) : 20;
    this.end *= params.span;
    this.plane = planeFor(reachOf(params), params.detail);
    this.first = Float64Array.from({ length: n }, (_, k) => light.re[k * (light.n + 1)] ?? 0).fill(0, light.n);
    this.#draw();
    if (lossy(params)) {
      this.#prepare();
      this.t = 0; // the way there has to be walked again
    }
    this.t = Math.min(this.t, this.end);
    return true;
  }
  /** The chance that the atom is excited all along the clock, if nothing were lost. */
  #draw() {
    const { n, size, start: { re, im }, rates, end, params: { detuning } } = this;
    const parts = [];
    for (let k = 0; k + 1 < n; k++) {
      const [e, g] = [n + k, k + 1];
      const [up, down, x, y] = [re[e * (size + 1)], re[g * (size + 1)], re[e * size + g], im[e * size + g]];
      if (up + down < 1e-9) continue;
      const [d, b] = [detuning / rates[k], (2 * Math.sqrt(k + 1)) / rates[k]];
      parts.push([rates[k] / 2, up, up * d * d + down * b * b - 2 * d * b * x, -2 * b * y]);
    }
    this.curve = Float64Array.from({ length: SAMPLES + 1 }, (_, i) => {
      let sum = 0;
      for (const [half, still, turned, both] of parts) {
        const [c, s] = [Math.cos((half * i * end) / SAMPLES), Math.sin((half * i * end) / SAMPLES)];
        sum += still * c * c + turned * s * s + both * s * c;
      }
      return sum;
    });
  }
  /** What takes the pair on where some of it is lost. */
  #prepare() {
    const { n, size, params: { detuning, leak, decay } } = this;
    const [fall, lose] = qm.fock.modes([2, n]);
    const pass = qm.matrix.multiply(qm.matrix.dagger(fall), lose);
    const excited = qm.matrix.multiply(qm.matrix.dagger(fall), fall);
    this.stepper = qm.lindblad.stepper({
      H: qm.matrix.sum([[1, pass], [1, qm.matrix.dagger(pass)], [-detuning, excited]]),
      jumps: [[decay, fall], [leak, lose]].filter(([rate]) => rate > 0).map(([rate, L]) => qm.matrix.sum([[Math.sqrt(rate), L]])),
      dt: TICK,
    });
    this.kept = [this.start]; // one for each whole 1/g, so that going back is quick
    this.last = [0, this.start];
    this.past = [this.#excited(this.start, size)];
  }
  #excited({ re }, size) {
    let sum = 0;
    for (let k = this.n; k < size; k++) sum += re[k * (size + 1)];
    return sum;
  }
  /** The pair at a time. The way there goes over the same steps however the time was cut into frames. */
  at(t) {
    return lossy(this.params) ? this.#walk(t) : this.#turn(t);
  }
  #walk(t) {
    const { size, stepper, past, kept } = this;
    const each = Math.round(1 / STEP);
    const goal = Math.floor(t / STEP + 1e-9);
    if (goal < this.last[0]) this.last = [Math.floor(goal / each) * each, kept[Math.floor(goal / each)]];
    while (this.last[0] < goal) {
      const rho = stepper.step(this.last[1], STEP / TICK);
      const k = this.last[0] + 1;
      this.last = [k, rho];
      past[k] = this.#excited(rho, size);
      if (k % each === 0) kept[k / each] = rho;
    }
    return { n: size, ...stepper.step(this.last[1], Math.max(Math.round((t - goal * STEP) / TICK), 0)) };
  }
  #turn(t) {
    const { n, size, start, rates, params: { detuning } } = this;
    const rho = { n: size, re: start.re.slice(), im: start.im.slice() };
    // In the frame of the light, and with the middle of each pair at zero, an atom at rest has the energy Δ/2 and an excited one −Δ/2.
    for (const columns of [false, true]) {
      for (let k = 0; k + 1 < n; k++) {
        const [c, s] = [Math.cos((rates[k] * t) / 2), Math.sin((rates[k] * t) / 2)];
        mix(rho, size, n + k, k + 1, [c, (s * detuning) / rates[k], (-2 * s * Math.sqrt(k + 1)) / rates[k]], columns);
      }
      // Nothing to trade with: an atom at rest in the dark, and the highest level, which is empty.
      mix(rho, size, 2 * n - 1, 0, [Math.cos((detuning * t) / 2), Math.sin((detuning * t) / 2), 0], columns);
    }
    return rho;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  frame() {
    const { n, t, plane, params } = this;
    const rho = this.at(t);
    const part = (keep) => qm.density.partialTrace(rho, { dims: [2, n], keep });
    const [atom, light] = [{ ...part(0), n: 2 }, { ...part(1), n }];
    const map = plane.wigner(light);
    let [lowest, below] = [0, 0];
    for (const w of map) {
      lowest = Math.min(lowest, w);
      below -= Math.min(w, 0);
    }
    return {
      t, end: this.end, back: this.back, curve: this.curve, first: this.first,
      // Where some is lost, this run has a line of its own.
      past: lossy(params) ? [...this.past.slice(0, this.last[0] + 1).map((p, k) => [k * STEP, p]), [t, atom.re[3]]] : null,
      excited: atom.re[3], arrow: arrowOf(atom), ball: (ball ??= new SpinMap(1)).wigner(atom),
      map, grid: plane.grid, lowest, below: (below * plane.grid.dx * plane.grid.dy) / Math.PI,
      numbers: Float64Array.from({ length: n }, (_, k) => Math.max(light.re[k * (n + 1)], 0)), photons: average(light, (k) => k),
      atomPurity: purity(atom), lightPurity: purity(light), shared: this.known ? qm.density.entropy(atom) : null,
    };
  }
}

const dark = ({ atom }) => (atom === "ground" ? "An atom at rest in a dark box has nothing to give and nothing to take, so nothing ever happens."
  : "The box is dark, and still an excited atom gives up its quantum and takes it back, again and again. These are vacuum Rabi oscillations.");
const LIGHTS = {
  fock: ({ quanta, atom, leak = 0, decay = 0 }) => (quanta === 0 ? dark({ atom })
    : `Exactly ${quanta} ${quanta === 1 ? "photon" : "photons"}, ${atom === "both"
      ? "but this atom is in both its states at once, and each of them swings at a rate of its own. So the swings beat. The light begins without a phase, its map a set of rings, and gets one from the atom."
      : `so there is one rate of swinging${leak > 0 || decay > 0 ? "" : " and it never tires"}. The light has no phase, so its map is a set of rings.`}`),
  coherent(params) {
    const { photons, detuning } = params;
    if (photons === 0) return dark(params);
    if (photons < 3) return "Weak laser light holds only a few numbers of photons at once, and their swings, each at a rate of its own, never settle into a pattern.";
    if (along(params)) return "Laser light turns an atom about one axis, and this atom starts along it. So it hardly swings, although it is halfway between its two states, and the light goes round slowly in one piece.";
    return `Laser light holds many numbers of photons at once, and each swings the atom at a rate of its own. The swings get out of step and die${drowned(params) ? ". In a closed box they would fall back into step later, but here too many photons are lost before that"
      : ", and since photons come in whole numbers they fall back into step later"}.${detuning === 0 && !drowned(params)
      ? " Meanwhile the light parts into two that go round opposite ways. Half way to the revival the atom is nearly on its own again, and the light is in two places at once." : ""}`;
  },
  thermal: ({ warmth, atom }) => (warmth === 0 ? dark({ atom }) : "Light from something warm has a wide spread of numbers of photons, with none at all the likeliest. The swings are uneven almost at once and never find their step again. Such light has no phase, so it only moves an excited atom up and down the axis of the ball."),
  squeezed: ({ squeeze, atom }) => (squeeze === 0 ? dark({ atom }) : "Squeezed vacuum only holds even numbers of photons. The more it is squeezed, the wider they are spread and the more uneven the swings, which never quite repeat."),
  bright: (params) => (params.photons === 0 ? LIGHTS.squeezed(params) : "Laser light with a quieter strength and a noisier phase. A little squeezing narrows the spread of photon numbers, so the swings last longer. A lot of it gives the spread a long tail with bumps in it."),
  cat: ({ phase, photons, detuning, atom, leak, decay }) => (photons === 0 ? LIGHTS.fock({ quanta: phase === 180 ? 1 : 0, atom })
    : phase === 90 ? "This cat state has the same photon numbers as laser light, one by one. So an atom that starts excited, or at rest, swings the same in both, however different their maps are."
      : `Two coherent states at once, whose photon numbers are all ${phase === 0 ? "even" : "odd"}.${revival({ light: "cat", phase, photons, detuning }) && !drowned({ light: "cat", phase, photons, detuning, leak, decay }) ? " The numbers lie two apart, so the swings are back in step after half the time that laser light needs." : ""}`),
};
/** Whether the atom starts along the axis that the light turns it about. */
const along = ({ light, atom, turn, detuning, photons }) => light === "coherent" && photons >= 3 && atom === "both" && turn % 180 === 0 && detuning === 0;
const atomTells = (params) => (params.atom !== "both" || along(params) || (params.light === "fock" && params.quanta > 0) ? ""
  : ["fock", "thermal"].includes(params.light) ? " The atom starts in both its states at once, but the light has no phase to compare that with." : " The atom starts in both its states at once, so the phase between them counts too.");
const lossTells = ({ leak, decay }) => (leak > 0 || decay > 0 ? ` ${leak > 0 && decay > 0 ? "Photons leak out of the box, and the atom sends some elsewhere" : leak > 0 ? "Photons leak out of the box" : "The atom sends some of its light out sideways"}. That takes the ripples of the light's map first, and in the end the atom is at rest and the box is dark.` : "");
const rate = { of: "loss", text: (v) => `${v.toFixed(3)} $g$` };

export default define({
  name: "jaynes-cummings",
  title: "An atom and light trading a quantum",
  tab: "Jaynes–Cummings",
  line: "Rabi oscillations of an atom in a box of light: they collapse, and come back.",
  thumb: { from: 0, to: 12, seconds: 8, width: 440 },
  shape: "tall",
  params: {
    light: choice("The light starts as", [["fock", "Fock state"], ["coherent", "Coherent"], ["thermal", "Thermal"], ["squeezed", "Squeezed vacuum"], ["bright", "Squeezed and bright"], ["cat", "Cat state"]], "coherent"),
    quanta: range("Photons, $n$", [0, 20, 1], 0, { when: (p) => p.light === "fock" }),
    photons: range((p) => (p.light === "cat" ? "Photons in each of its two states, |α|²" : p.light === "bright" ? "Photons before the squeezing, |α|²" : "Photons on average, $|\\alpha|^2$"), [0, 16, 0.5], 9, { text: (v) => v.toFixed(1), when: (p) => BRIGHT.includes(p.light) }),
    warmth: range("Photons on average, $\\bar n$", [0, 4, 0.1], 2, { text: (v) => v.toFixed(1), when: (p) => p.light === "thermal" }),
    squeeze: range("Squeezed by", [0, 10, 0.5], 6, { text: (v) => `${v.toFixed(1)} dB`, when: (p) => ["squeezed", "bright"].includes(p.light) }),
    phase: choice("Phase between them", [[0, "0°, even"], [90, "90°"], [180, "180°, odd"]], 0, { when: (p) => p.light === "cat" }),
    atom: choice("The atom starts", [["excited", "Excited"], ["ground", "At rest (ground)"], ["both", "In both at once"]], "excited"),
    turn: range("Phase of the atom against the light", [0, 360, 15], 0, { text: (v) => `${v}°`, when: (p) => p.atom === "both" }),
    detuning: range("Detuning of the light, Δ", [-10, 10, 0.5], 0, { of: "rate", text: (v) => `${v < 0 ? "−" : ""}${Math.abs(v).toFixed(1)} $g$` }),
    leak: range("Light leaks out, κ", [0, 0.5, 0.005], 0, rate),
    decay: range("The atom loses light sideways, γ", [0, 0.5, 0.005], 0, rate),
    span: range("Length of the run, against the usual one", [0.5, 2, 0.25], 1, { advanced: true, text: (v) => `${v}×`, note: "Usually it ends a little after the first revival, or at $20/g$ where there is none." }),
    detail: choice("Points across the light's map", [73, 145, 289].map((n) => [n, String(n)]), POINTS, { advanced: true, whole: true, note: "Fine stripes, as in a cat with many photons, need the most." }),
  },
  presets: {
    "Vacuum Rabi oscillations": { light: "fock", quanta: 0, atom: "excited", detuning: 0, leak: 0, decay: 0 },
    "Collapse and revival": { light: "coherent", photons: 9, atom: "excited", detuning: 0, leak: 0, decay: 0 },
    "An atom that hardly swings": { light: "coherent", photons: 16, atom: "both", turn: 0, detuning: 0, leak: 0, decay: 0 },
  },
  units: COUPLING,
  clock: { unit: "$1/g$", real: { unit: "$1/g$", of: "time", per: () => 1 }, rest: 1.5, step: 0.1, pace: () => 1, most: 2 },
  still: (p) => { // half way to a revival, or a quarter of a swing in
    const back = revival(p);
    return back ? back / 2 : Math.PI / 2 / rabiOf(p.detuning)(p.light === "fock" ? p.quanta : 1);
  },
  scrub: { step: 0.01, text: (t, _, say) => say(t, "time", `$gt = ${t.toFixed(2)}$`) },
  simulate: (params) => new AtomAndLight(params),
  readings: ({ excited, photons, atomPurity, lightPurity, shared, lowest, below, arrow, back }) => ({
    excited, photons, atomPurity, lightPurity, entanglement: shared, lowest, below, x: arrow[0], y: arrow[1], z: arrow[2], revival: back,
  }),
  pictures: {
    stage: canvas(draw, {
      home: () => ({ yaw: Math.PI / 2 - 0.45, pitch: 0.3 }),
      low: -1.2,
      high: 1.2,
      hand: gentle({
        down(p, state, view) {
          const t = timeAt(p, state);
          if (t === null) return false;
          view.hold(true);
          view.seek(t);
          return true;
        },
        move: (p, state, view) => void view.seek(timeAt(p, state, true)),
        up: (_, state, view) => view.hold(false),
        cancel: (_, state, view) => view.hold(false),
      }, { takes: (p, state) => timeAt(p, state) !== null, near: (p, state) => Math.abs(p.x - markOf(state)) < 20 }),
      hint: "Press the curve for another time, or drag the ball to turn it.",
      label: "On the left a ball with the Wigner function of the atom, on the right the Wigner function of the light over position and momentum, and below them the chance that the atom is excited, which swings. Press the curve to go to that time. Arrow keys turn the ball.",
    }),
    chart: canvas(chart, { label: "How likely each number of photons is now, with that at the start behind it" }),
  },
  words: [
    "A box of mirrors holds one atom and one colour of light. The two can only pass a quantum back and forth, and the more photons there are, the faster they do it.",
    STORY,
  ],
  tell: ({ excited, photons, atomPurity, lightPurity, shared, lowest, below, back }, params, say) => ({
    story: LIGHTS[params.light](params) + atomTells(params) + lossTells(params),
    figure: [percent(excited), "chance that the atom is excited"],
    key: "How likely each number of photons is, from none up. Outlined: at the start.",
    rows: [
      ["One swing takes", params.light !== "fock" ? null : [params.atom !== "ground" && 0, params.atom !== "excited" && params.quanta > 0 && 1].filter((fewer) => fewer !== false)
        .map((fewer) => (2 * Math.PI) / rabiOf(params.detuning)(params.quanta - fewer)).map((it) => say(it, "time", `$${it.toFixed(2)} / g$`)).join(" and ") || null],
      ["Back in step after about", back ? say(back, "time", `$${back.toFixed(1)} / g$`) : null],
      ["Photons on average", photons.toFixed(2)],
      ["Entanglement of the two", shared === null ? null : `${Math.max(shared, 0).toFixed(3)} of 1 bit`],
      ["Purity of the atom alone, $\\mathrm{Tr} \\rho^2$", percent(atomPurity)],
      ["Purity of the light alone", percent(lightPurity)],
      ["Lowest point of the light’s map", lowestOf(lowest)],
      ["Volume below zero", below < 5e-4 ? "none" : below.toFixed(3)],
    ],
  }),
  leavesOut: "The atom stays put and has two levels, and the box holds one colour of light. The surroundings are cold: light leaks out and none comes in. The part of the coupling that turns the opposite way is dropped, as above.",
  notes: [
    ["The model", "$H = \\hbar g(a^{\\dagger}\\sigma_- + a\\sigma_+) - \\hbar\\Delta\\sigma_+\\sigma_-$, seen in the frame that turns with the light, with Δ the light's frequency less the atom's. It leaves out what turns the opposite way, so $g$ has to be small against both frequencies. An excited atom with $n$ photons then swings with one at rest and $n + 1$ photons at the rate $\\sqrt{4g^2(n+1) + \\Delta^2}$. Time is counted in $1/g$."],
    ["Each by itself", "Each map belongs to one of the two alone, with the other summed over: ρ of the atom is $\\mathrm{Tr} \\rho$ over the light, and the other way round. Neither map shows what the two share. With nothing lost and a pure start, that is what makes both of them blur by the same amount, and the entropy of either one counts it."],
    ["Collapse and revival", "Coherent light has numbers of photons spread by about $\\sqrt{\\bar n}$ round $\\bar n$, so the swings die after about $\\sqrt{2}/g$, however bright it is. Neighbouring numbers are a whole turn apart, and all in step again, after about $2\\pi\\sqrt{\\bar n}/g$."],
    ["Loss", "With light leaking out at the rate κ and the atom losing its own at γ, $d\\rho/dt = -(i/\\hbar)[H, \\rho] + \\sum (L\\rho L^{\\dagger} - \\tfrac12\\{L^{\\dagger}L, \\rho\\})$ with $L = \\sqrt{\\kappa}\\,a$ and $\\sqrt{\\gamma}\\,\\sigma_-$, for the pair as a whole. The faint curve is the same start with nothing lost."],
    ["The pictures", "The ball has the atom at rest at the top and excited at the bottom, and the white arrow is its Bloch vector. The light's map is $\\pi\\hbar W$, with $x$ to the right and $p$ up, so coherent light starts at the right. In both, one hue is above zero and the opposite one below."],
    ["How it is worked out", "With nothing lost, from the formula for each pair of states, at any time at once. With loss, by the library's Lindblad solver on up to 96 number states. What is left out of the light at the start is less than one part in a million."],
  ],
});

// --- the picture -----------------------------------------------------------------------------------------------------------------
/** Where things go: two circles side by side, or one over the other where that makes them larger, and a strip for the curve. */
function layout({ w, h, room: buttons = 0 }) {
  const room = buttons ? buttons + 12 : 0;
  const tall = Math.min(Math.max(0.25 * h, 70), 160);
  const strip = { x0: 40, x1: w - 18, y0: h - room - tall + 20, y1: h - room - 24 };
  const free = h - room - tall;
  const [beside, over] = [Math.min(0.21 * w, 0.355 * free), Math.min(0.34 * w, 0.17 * free)];
  const radius = Math.max(beside, over);
  const middle = (k, of) => (of * (2 * k + 1)) / 4;
  const down = 0.1 * radius + 6; // room for a title over each
  return { strip, radius, atom: beside >= over ? [middle(0, w), free / 2 + down] : [w / 2, middle(0, free) + down], light: beside >= over ? [middle(1, w), free / 2 + down] : [w / 2, middle(1, free) + down] };
}
/** The time that a point of the strip stands for, or null outside it. */
function timeAt({ x, y }, state, always = false) {
  const { strip: { x0, x1, y0, y1 } } = layout(state);
  if (!always && (x < x0 - 8 || x > x1 + 8 || y < y0 - 8 || y > y1 + 20)) return null;
  return Math.min(Math.max((x - x0) / (x1 - x0), 0), 1) * state.frame.end;
}

/** How far across the strip the time that shows is. */
const markOf = (state) => {
  const { x0, x1 } = layout(state).strip;
  return x0 + ((x1 - x0) * state.t) / state.frame.end;
};

function draw(c, state) {
  const { frame, params, t, angle, theme, keep } = state;
  const { atom, light, radius, strip } = layout(state);
  const small = radius < 70;
  c.font = `${small ? 13 : 15}px ${SANS}`;
  c.textAlign = "center";
  c.fillStyle = theme.soft;
  for (const [text, [x, y]] of [["The atom", atom], ["The light", light]]) c.fillText(text, x, y - 1.13 * radius - (small ? 14 : 18));

  const globe = new Globe(angle, atom, radius);
  paint(globe, c, { map: frame.ball, theme, keep: (keep.ball ??= {}), key: JSON.stringify([params, t]), gain: 0.7 });
  globe.circles(c, theme);
  const letters = small ? 14 : 17;
  globe.letters(c, theme, [["x", [1, 0, 0]], ["y", [0, 1, 0]], ["|g⟩", [0, 0, 1], 1.13], ["|e⟩", [0, 0, -1], 1.13]], letters);
  if (Math.hypot(...frame.arrow) > 0.01) globe.arrow(c, theme, frame.arrow, { tip: small ? 6 : 9 });

  plane(c, frame, { at: light, radius, theme, keep: (keep.light ??= {}), letters });
  curve(c, frame, { strip, theme, shows: frame.back && !drowned(params) });
}

/** The light's map in a circle, which holds all of the state. */
function plane(c, { map, grid }, { at: [x, y], radius, theme, keep, letters }) {
  const { nx } = grid;
  keep.fine = finer(map, 1, 0, grid, { i0: 0, i1: nx, j0: 0, j1: nx }, keep.fine);
  const size = 2 * nx - 1;
  const { light, ground } = theme;
  const gain = light ? 5 : 3.5;
  const [plus, minus] = [0, 3 * (HUES / 2)].map((h) => [0, 1, 2].map((k) => hues[h + k] * (light ? 0.85 : 1)));
  pixels(c, {
    width: size, height: size, at: [x - radius, y - radius, 2 * radius, 2 * radius], keep: (keep.sheet ??= {}),
    fill: (out) => {
      for (let i = 0; i < size; i++) {
        for (let j = 0; j < size; j++) {
          const p = 4 * ((size - 1 - j) * size + i); // x to the right and p up
          const [a, b] = [(2 * i) / (size - 1) - 1, (2 * j) / (size - 1) - 1];
          const v = a * a + b * b < 1 ? keep.fine[i * size + j] : 0;
          const glow = 1 - Math.exp(-gain * Math.abs(v));
          const hue = v > 0 ? plus : minus;
          for (let k = 0; k < 3; k++) out[p + k] = level(ground[k] * (1 - glow) + hue[k] * glow);
          out[p + 3] = 255;
        }
      }
    },
  });
  polyline(c, [[x - radius, y], [x + radius, y]], theme.veil(0.14), 1);
  polyline(c, [[x, y - radius], [x, y + radius]], theme.veil(0.14), 1);
  disc(c, x, y, radius, null, theme.veil(0.32), 1);
  c.font = `italic ${letters}px ${SERIF}`;
  c.textAlign = "center";
  c.textBaseline = "middle";
  c.fillStyle = theme.ink;
  c.fillText("x", x + 1.1 * radius, y);
  c.fillText("p", x, y - 1.1 * radius);
  c.textBaseline = "alphabetic";
}

/** The chance that the atom is excited: the whole way with nothing lost, and this run up to now. */
function curve(c, { curve: whole, past, t, end, back, excited }, { strip: { x0, x1, y0, y1 }, theme, shows }) {
  const at = (s) => x0 + (s / end) * (x1 - x0);
  const up = (p) => y1 - p * (y1 - y0);
  for (const p of [0, 1]) polyline(c, [[x0, up(p)], [x1, up(p)]], theme.line, 1);
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  c.textBaseline = "middle";
  c.fillText("1", x0 - 7, up(1));
  c.fillText("0", x0 - 7, up(0));
  c.textBaseline = "top";
  c.textAlign = "center";
  const gap = [1, 2, 5, 10, 20].find((s) => at(s) - at(0) > 44) ?? 50;
  for (let s = 0; s <= end + 1e-9; s += gap) if (at(s) < x1 - 26) c.fillText(String(s), at(s), y1 + 6);
  c.textAlign = "right";
  c.fillText("gt", x1, y1 + 6);
  c.textBaseline = "alphabetic";
  c.textAlign = "left";
  const name = "chance that the atom is excited";
  c.fillText(name, x0, y0 - 6);
  c.textAlign = "center";
  for (const s of shows ? [back, 2 * back] : []) {
    if (s > end) continue;
    polyline(c, [[at(s), y0], [at(s), y1]], theme.veil(0.35), 1, [3, 4]);
    if (at(s) - 24 > x0 + c.measureText(name).width + 8) c.fillText("revival", at(s), y0 - 6);
  }
  const line = Array.from(whole, (p, i) => [at((i * end) / SAMPLES), up(p)]);
  polyline(c, line, theme.rule, 1.25);
  const here = [at(t), up(excited)];
  polyline(c, past ? past.map(([s, p]) => [at(s), up(p)]) : [...line.filter(([x]) => x < here[0]), here], theme.strong, 2);
  disc(c, ...here, 4.5, theme.strong);
}

function chart(c, { frame: { numbers, first }, theme, w, h }) {
  let last = numbers.length;
  while (last > 6 && Math.max(numbers[last - 1], first[last - 1]) < 1e-3) last--;
  const cell = w / last;
  const top = Math.max(0.2, ...numbers, ...first) * 1.05;
  const inset = Math.min(0.12 * cell, 3);
  const y = (v) => h - 1 - (v / top) * (h - 4);
  for (let k = 0; k < last; k++) {
    c.fillStyle = theme.bar;
    c.fillRect(k * cell + inset, y(numbers[k]), cell - 2 * inset, h - 1 - y(numbers[k]));
    if (first[k] > 1e-3) polyline(c, [[k * cell + inset, h - 1], [k * cell + inset, y(first[k])], [(k + 1) * cell - inset, y(first[k])], [(k + 1) * cell - inset, h - 1]], theme.soft, 1);
  }
  polyline(c, [[0, h - 1], [w, h - 1]], theme.rule, 1);
}
