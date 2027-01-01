// Qubits that lose their phase, their energy or their direction, as a Wigner function over the ball: what the cat state demo shows in the
// plane, for a spin. The qubits all feel the same, so together they are one spin j = n/2, and one qubit is the ordinary Bloch ball.

import { qm } from "./kit/qm.js";
import { Decay, pure, purity, qubitJumps } from "./parts/decay.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { lowestOf, percent, polyline } from "./kit/draw.js";
import { Globe } from "./kit/globe.js";
import { canvas } from "./kit/pictures.js";
import { SpinMap, meanOver, paint, spinState, superpose } from "./parts/phase-space.js";
import { bestTwist } from "./squeezing.js";

const TURNS = 8;
const ACTIVE = { phase: ["dephase"], relax: ["relax", "warmth"], turns: ["shake"], mix: ["dephase", "relax", "warmth", "shake"] };
const acts = (name) => (p) => ACTIVE[p.decay].includes(name);
const turns = (v) => (v === Infinity ? "never" : `${v < 10 ? v.toFixed(2) : Math.round(v)} turns`);

/** The state at the start as amplitudes, from every qubit in 0 down to every qubit in 1. */
export function startOf({ state, qubits: n, axis, polar, ones }) {
  const point = (theta, phi = 0) => spinState.coherent(n, theta, phi);
  if (state === "cat") return axis === "poles" ? superpose([[1, 0, point(0)], [1, 0, point(Math.PI)]]) : superpose([[1, 0, point(Math.PI / 2)], [1, 0, point(Math.PI / 2, Math.PI)]]);
  if (state === "dicke") return spinState.dicke(n, Math.min(ones, n));
  if (state === "squeezed" && n > 2) {
    // Twisted until it is best, and then turned about x until the quiet direction lies along the equator, where a phase is read.
    const angle = bestTwist(n);
    return spinState.aboutX(qm.spin.twisted({ n, angle }), Math.PI / 2 - qm.spin.twist({ n, angle }).tilt);
  }
  return point(state === "squeezed" ? Math.PI / 2 : (polar * Math.PI) / 180);
}

const maps = new Map(); // by the number of qubits: they are costly to make, and the same for every run
const mapFor = (n) => {
  if (!maps.has(n)) {
    if (maps.size > 7) maps.clear();
    maps.set(n, new SpinMap(n));
  }
  return maps.get(n);
};

/** Qubits that fade, with a clock that counts turns about the axis. */
class QubitsFading {
  t = 0;
  constructor(params) {
    this.set(params);
  }
  set(params) {
    this.params = params;
    const { qubits: n, state, axis, decay, watch, span } = params;
    this.riding = watch === "riding";
    const on = (name) => (ACTIVE[decay].includes(name) ? params[name] : 0);
    const rates = (this.rates = { phase: on("dephase"), relax: on("relax"), warmth: on("warmth"), turns: on("shake") });
    this.start = pure(startOf(params));
    this.decay = new Decay(n + 1, qubitJumps(n, rates));
    // The two places of a cat, to ask how much of the superposition of just those two remains.
    this.ends = state !== "cat" ? null : axis === "poles" ? [spinState.dicke(n, 0), spinState.dicke(n, n)] : [0, Math.PI].map((phi) => spinState.coherent(n, Math.PI / 2, phi));
    this.whole = this.ends && between(this.start, ...this.ends); // 0 for one qubit that points both ways along x: that is the state 0
    this.along = qm.spin.rotation({ j: n / 2, angle: Math.PI / 2 }); // its columns are the results along x
    const both = rates.relax * (1 + 2 * rates.warmth);
    this.times = n > 1 ? null : { t1: 1 / (both + rates.turns), t2: 1 / (rates.phase / 2 + both / 2 + rates.turns) };
    this.map = null;
    this.end = span;
    this.t = Math.min(this.t, span);
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  frame() {
    const { qubits: n } = this.params;
    const rho = this.decay.after(this.start, this.t);
    const turn = this.riding ? 0 : -2 * Math.PI * (this.t % 1); // the way it goes round when 0 is the lower level
    const map = mapFor(n).wigner(rho);
    return {
      n, turn, map, purity: purity(rho), arrow: arrowOf(rho, turn), chances: this.#along(rho, turn), times: this.times,
      coherence: this.whole > 1e-9 ? Math.max(between(rho, ...this.ends) / this.whole, 0) : null, lowest: Math.min(0, ...map), below: (n + 1) * meanOver(map, (v) => Math.max(-v, 0)),
    };
  }
  /** The chance to find k qubits in the state 1 when each is measured along x: 0 is then the one that points along +x. */
  #along({ n: size, re, im }, turn) {
    const { along } = this;
    const [c, s] = [Array.from({ length: size }, (_, k) => Math.cos(k * turn)), Array.from({ length: size }, (_, k) => Math.sin(k * turn))];
    return Array.from({ length: size }, (_, k) => {
      let sum = 0;
      for (let a = 0; a < size; a++) {
        sum += re[a * size + a] * along[a * size + k] ** 2;
        for (let b = 0; b < a; b++) sum += 2 * (re[a * size + b] * c[a - b] - im[a * size + b] * s[a - b]) * along[a * size + k] * along[b * size + k];
      }
      return Math.max(sum, 0);
    });
  }
}
/**
 * The real part of ⟨a|ρ|b⟩ for amplitudes a and b, without the diagonal of ρ. That holds how likely each number of ones is, and no superposition of them,
 * but the two places of a cat across the equator overlap in it: with it, two qubits that are simply 00 would still count for a half.
 */
function between({ n, re, im }, a, b) {
  let x = 0;
  for (let i = 0; i < n; i++) {
    let [u, v] = [0, 0];
    for (let j = 0; j < n; j++) {
      if (i === j) continue;
      u += re[i * n + j] * b.re[j] - im[i * n + j] * b.im[j];
      v += re[i * n + j] * b.im[j] + im[i * n + j] * b.re[j];
    }
    x += a.re[i] * u + a.im[i] * v;
  }
  return x;
}
/** ⟨J⟩/j: which way the qubits point on average, 1 long if they all point the same way for certain. */
export function arrowOf({ n: size, re, im }, turn = 0) {
  const n = size - 1;
  let [x, y, z] = [0, 0, 0];
  for (let k = 0; k <= n; k++) {
    z += (1 - (2 * k) / n) * re[k * (size + 1)];
    if (k === n) continue;
    const rise = (2 * Math.sqrt((k + 1) * (n - k))) / n;
    x += rise * re[(k + 1) * size + k];
    y += rise * im[(k + 1) * size + k];
  }
  const [c, s] = [Math.cos(turn), Math.sin(turn)];
  return [x * c - y * s, x * s + y * c, z];
}

const STATES = {
  cat: ({ qubits: n, axis }) => (n === 1
    ? axis === "poles" ? "One qubit, in 0 and 1 at once. That is a point on the equator, and the phase between the two is where on the equator it is." : "One qubit pointing both ways along x at once, which is one way up: the state 0."
    : `${n} qubits, ${axis === "poles" ? "all 0 and all 1" : "all one way and all the opposite way along x"}, both at once. The stripes between the two spots tell it from a mere either-or.`),
  coherent: ({ qubits: n }) => (n === 1 ? "One qubit pointing one way. The map is above zero on that side and below on the other." : `${n} qubits all pointing the same way make one round spot, as sharp as independent qubits allow.`),
  dicke: ({ qubits: n, ones }) => `Exactly ${Math.min(ones, n)} of ${n} ${n === 1 ? "qubit is" : "qubits are"} 1, and nothing says which. It has no phase, so the map is the same all the way round, as for a Fock state.`,
  squeezed: ({ qubits: n }) => (n > 2 ? `${n} qubits twisted until their noise along the equator is as small as twisting makes it, which is where a clock reads its phase.` : n === 1 ? "One qubit has nothing to be squeezed against, so this one points one way." : "Two qubits have no best twist: the more they are squeezed, the less of an arrow is left. So these two point one way."),
};
const FADES = {
  phase: ({ state, qubits: n }) => (state === "dicke"
    ? "Noise in the phase cannot touch it."
    : `Phase noise turns ${n === 1 ? "the qubit" : "all of them together"} about the axis by a random angle, so the map smears along its circles of latitude and nothing moves up or down.${state === "cat" && n > 1 ? " The more qubits, the finer the stripes and the sooner they are gone." : ""}`),
  relax: ({ warmth, qubits: n }) => `Each 1 falls to 0 as energy leaks out${n > 1 ? ", and since nobody can tell whose energy it was, they fall together" : ""}. ${warmth > 0 ? "Warm surroundings put some back in 1, so it ends as a mixture." : "It ends at the top with every qubit in 0, and that state is pure again."}`,
  turns: () => "Small random turns about every axis blur the map alike in all directions, finest detail first, until every direction is as likely as any other.",
  mix: () => "Each disturbance has its own rate, and they act together.",
};

export default define({
  name: "qubit-decoherence",
  title: "Qubits decohering",
  tab: "Qubit decoherence",
  line: "The cat state on the Bloch ball: dephasing, relaxation and random turns.",
  thumb: { from: 0, to: 4, seconds: 7, width: 440 },
  params: {
    qubits: range("Qubits", [1, 40, 1], 8, { whole: true }),
    state: choice("Start as", [["cat", "Cat state (GHZ)"], ["coherent", "All one way"], ["dicke", "Dicke state"], ["squeezed", "Spin-squeezed"]], "cat"),
    axis: choice("The cat lies", [["poles", "Pole to pole"], ["equator", "Across the equator"]], "poles", { when: (p) => p.state === "cat" }),
    polar: range("Angle from the state 0", [0, 180, 5], 90, { text: (v) => `${v}°`, when: (p) => p.state === "coherent" }),
    ones: range("Qubits in the state 1", [0, 40, 1], 4, { limits: (p) => [0, p.qubits], text: (v, p) => (p ? `${v} of ${p.qubits}` : String(v)), when: (p) => p.state === "dicke" }),
    decay: choice("What disturbs them", [["phase", "Dephasing"], ["relax", "Relaxation"], ["turns", "Depolarising"], ["mix", "Several at once"]], "phase"),
    dephase: range("Rate of dephasing, γ", [0, 1, 0.005], 0.02, { text: (v) => `${v.toFixed(3)} a turn`, when: acts("dephase") }),
    relax: range("Rate of relaxation, Γ", [0, 1, 0.005], 0.05, { text: (v) => `${v.toFixed(3)} a turn`, when: acts("relax") }),
    warmth: range("Quanta in the surroundings, $\\bar n$", [0, 2, 0.1], 0, { text: (v) => v.toFixed(1), when: acts("warmth") }),
    shake: range("Rate of random turns, $\\Gamma_r$", [0, 1, 0.005], 0.05, { text: (v) => `${v.toFixed(3)} a turn`, when: acts("shake") }),
    watch: choice("Watch", [["still", "Standing still"], ["riding", "Turning along"]], "still"),
    span: range("Length of the run", [1, 60, 1], TURNS, { advanced: true, text: (v) => `${v} turns`, note: "One turn is how long a qubit takes to go round once." }),
  },
  presets: {
    "One qubit dephasing": { qubits: 1, state: "cat", axis: "poles", decay: "phase", dephase: 0.5 },
    "One qubit, T₁ and T₂": { qubits: 1, state: "coherent", polar: 120, decay: "mix", dephase: 0.4, relax: 0.2, warmth: 0, shake: 0 },
  },
  clock: { unit: "turns", rest: 1.5, step: 0.125, pace: () => 1 / 6.5 },
  still: 0.12,
  scrub: { step: 0.005, text: (t) => `${t.toFixed(2)} turns` },
  simulate: (params) => new QubitsFading(params),
  readings: ({ purity: pureness, coherence, lowest, below, arrow, times }) => ({
    purity: pureness, coherence, lowest, below, x: arrow[0], y: arrow[1], z: arrow[2],
    t1: Number.isFinite(times?.t1) ? times.t1 : null, t2: Number.isFinite(times?.t2) ? times.t2 : null,
  }),
  pictures: {
    stage: canvas(draw, {
      home: () => ({ yaw: Math.PI / 2 - 0.45, pitch: 0.3 }),
      low: -1.2,
      high: 1.2,
      label: "A ball with the Wigner function of the qubits' state on it. A cat state has a spot at each pole and stripes round the equator between them, which fade. Arrow keys turn the view.",
    }),
    chart: canvas(chart, { label: "How likely each number of qubits is to be found in the state 1 when every one is measured along x" }),
  },
  words: [
    "This is the cat state's picture for qubits instead of an oscillator. The Wigner function of a spin lives on the ball that its directions make, and like the one in the plane it can dip below zero.",
    STORY,
  ],
  tell: (frame, params) => {
    const { n, purity: pureness, coherence, lowest, below, arrow, times } = frame;
    const { decay, dephase } = params;
    const own = coherence !== null && coherence !== undefined && n > 1;
    const half = decay !== "phase" || !own || params.axis !== "poles" ? null : dephase > 0 ? (2 * Math.LN2) / (n * n * dephase) : Infinity;
    return {
      story: `${STATES[params.state](params)} ${FADES[decay](params)}`,
      figure: own ? [percent(coherence), "of the superposition remaining"] : [percent(pureness), "pure, as $\\mathrm{Tr} \\rho^2$"],
      key: `How many qubits would be found ${n === 1 ? "in 1, none or one," : `in 1, from 0 to ${n},`} if each were measured along $x$. 0 is then the state that points along +x.`,
      rows: [
        ["Relaxation time, T₁", times && turns(times.t1)],
        ["Coherence time, T₂", times && turns(times.t2)],
        ["Half the superposition is gone in", half === null ? null : turns(half)],
        ["Purity, $\\mathrm{Tr} \\rho^2$", own ? percent(pureness) : null],
        ["Length of the average arrow", percent(Math.hypot(...arrow))],
        ["Lowest point", lowestOf(lowest)],
        ["Volume below zero", below < 5e-4 ? "none" : below.toFixed(3)],
      ],
    };
  },
  leavesOut: "Noise that hits each qubit by itself, which would take the state out of the one spin that a ball can show. The qubits do nothing to each other, and the surroundings forget at once, so every rate is steady.",
  notes: [
    ["The model", "Qubits with $H = -\\hbar\\omega J_z$, so that the state 0, at the top, is the ground state, and the Lindblad equation $d\\rho/dt = i\\omega[J_z, \\rho] + \\sum (L\\rho L^{\\dagger} - \\tfrac12\\{L^{\\dagger}L, \\rho\\})$. A turn is one period of ω. Dephasing has $L = \\sqrt{\\gamma}\\,J_z$, so ρ between kets with $k$ and $k'$ ones falls as $\\exp(-\\gamma(k-k')^2t/2)$. Relaxation takes 1 to 0 with $\\sqrt{\\Gamma(\\bar n+1)} J_+$, and warm surroundings add $\\sqrt{\\Gamma\\bar n} J_-$. Depolarising has $\\sqrt{\\Gamma_r}$ times each of J_x, J_y and J_z, and makes the part of $W$ with angular momentum $l$ fall as $e^{-l(l+1)\\Gamma_rt/2}$."],
    ["One qubit", "Then these are the usual times: $1/T_1 = \\Gamma(2\\bar n+1) + \\Gamma_r$ and $1/T_2 = \\gamma/2 + \\Gamma(2\\bar n+1)/2 + \\Gamma_r$, so T₂ is at most $2T_1$. For one qubit the average arrow is its Bloch vector."],
    ["Many qubits", "They all feel the same disturbance, as atoms in one trap feel one noisy magnetic field, and so they stay one spin $n/2$, which is what one ball can show. A cat from pole to pole then loses its stripes $n^2$ times as fast as one qubit loses its phase. If each qubit had noise of its own it would be $n$ times, but the state would leave this one spin, so that is not here."],
    ["The superposition remaining", "How large the coherence between the cat's two places is, $\\langle a|\\rho|b\\rangle$, against the start. The diagonal of ρ is left out, because it only says how likely each number of ones is. So it begins at 100% and goes to 0 when the qubits all end in 0, or when nothing but those chances is left."],
    ["The ball", "The Wigner function of a spin, as Stratonovich and Agarwal defined it, scaled so that its mean over the ball is $1/(n+1)$. One hue is above zero and the opposite one below. The white arrow is the average direction."],
    ["How it is worked out", "Each of these disturbances keeps the diagonals of ρ apart, so each is a small problem of its own, solved for any time at once and not in steps, as for the cat state."],
  ],
});

function draw(c, state) {
  const { frame: { n, map, turn, arrow }, params, t, angle, theme, w, h, keep, room } = state;
  const bottom = h - room;
  const ball = new Globe(angle, [w / 2, bottom / 2], Math.min(w * 0.36, bottom * 0.4));
  const key = JSON.stringify([params, t]);
  paint(ball, c, { map, theme, keep, key, turn, gain: n > 1 ? 1.1 : 0.7 });
  ball.circles(c, theme);
  ball.letters(c, theme, [["x", [1, 0, 0]], ["y", [0, 1, 0]], [n > 1 ? "all 0" : "|0⟩", [0, 0, 1], 1.13], [n > 1 ? "all 1" : "|1⟩", [0, 0, -1], 1.13]]);
  if (Math.hypot(...arrow) > 0.01) ball.arrow(c, theme, arrow);
}

function chart(c, { frame: { n, chances }, theme, w, h }) {
  const cell = w / (n + 1);
  const top = Math.max(0.3, ...chances) * 1.05;
  c.fillStyle = theme.bar;
  chances.forEach((v, k) => {
    const tall = (v / top) * (h - 4);
    c.fillRect(k * cell + Math.min(0.1 * cell, 3), h - 1 - tall, cell - Math.min(0.2 * cell, 6), tall);
  });
  polyline(c, [[0, h - 1], [w, h - 1]], theme.rule, 1);
}
