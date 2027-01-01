// Three kinds of noise on one qubit, side by side, and what each does to all states at once: the Bloch ball is squeezed to a needle, shrinks to
// its middle, or is drawn up to a pole. Or many single qubits that each stay pure, and whose average is the arrow that gets shorter.

import { css, phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, percent, polyline } from "./kit/draw.js";
import { gentle } from "./kit/gentle.js";
import { Globe } from "./kit/globe.js";
import { canvas } from "./kit/pictures.js";
import { ballCloud, ballImage, circlesRound } from "./parts/ball-image.js";
import { SIX, ket, vector } from "./parts/spin-ball.js";
import { LUCK, Single, imageOf, meanOf, moved, pathOf, pointAt, throwLuck, volumeOf } from "./parts/qubit-noise.js";
import { startHand, startRing } from "./parts/start-ring.js";

const { PI, hypot, max, min, round } = Math;
const PATH = 120; // steps in which the way of the arrow is drawn
const FRESH = 0.12; // microseconds for which a jump leaves a streak
const RATES = ["dephase", "depolarise", "damp"];
const NAMES = { dephase: "Dephasing", depolarise: "Depolarising", damp: "Amplitude damping", together: "All at once" };
/** Which kinds of noise a picture shows, one ball for each. */
export const shownBy = (kind) => (kind === "three" ? RATES : [kind]);
/** The settings of one ball: its own rate and no other, or all three. */
export const noiseOf = (id, p) => ({
  ...Object.fromEntries(RATES.map((name) => [name, id === name || id === "together" ? p[name] : 0])), axis: p.axis, warm: p.warm, turning: p.turning,
});
const radians = (degrees) => (degrees * PI) / 180;
const at = (name) => (p) => p.kind === "three" || p.kind === "together" || p.kind === name;
// A finite-time almost-pure ensemble is not an exactly pure trajectory.
export function purityText(purity) {
  const p = min(1, max(0, purity));
  const rounded = percent(p);
  if (p === 0 || p === 1 || !["0.0%", "100.0%"].includes(rounded)) return rounded;
  const precise = (100 * p).toFixed(3);
  return precise === "100.000" ? "<100%" : precise === "0.000" ? ">0%" : `≈${precise}%`;
}
const PURITY_EXPERIMENT = { show: "qubits", kind: "damp", polar: 180, azimuth: 0, damp: 0.8, warm: 0, turning: 0, span: 12 };
const isExperiment = (p) => p.show === "qubits" && p.kind === "damp" && p.polar === 180 && p.warm === 0 && p.damp > 0;
const halfway = (p) => Math.LN2 / p.damp;
const atZero = (qubits) => qubits.reduce((n, v, q) => n + (q % 3 === 2 && v > 1 - 1e-6), 0);

/** One qubit under each kind of noise, with a clock in microseconds. */
export class Noisy {
  t = 0;
  #random;
  #luck = null;
  constructor(params, { random = Math.random } = {}) {
    this.#random = random;
    this.set(params);
  }
  set(params) {
    this.params = params;
    this.end = params.span;
    this.t = min(this.t, this.end);
    this.start = pointAt(radians(params.polar), radians(params.azimuth));
    this.balls = shownBy(params.kind).map((id) => {
      const noise = noiseOf(id, params);
      const path = pathOf(noise, this.start, this.end, PATH);
      return { id, noise, path, lengths: path.map((v) => hypot(...v)) };
    });
    // The three kinds have the same luck, but each uses numbers of its own.
    if (params.show === "qubits") {
      this.#luck ??= throwLuck(this.#random);
      for (const ball of this.balls) ball.single = new Single(this.#luck, ball.noise, this.start, this.end, params.qubits);
    }
    return true;
  }
  seek(t) {
    this.t = min(max(t, 0), this.end);
  }
  advance(by) {
    this.seek(this.t + by);
  }
  frame() {
    const { t, end, start } = this;
    return {
      t, end, start,
      balls: this.balls.map(({ id, noise, path, lengths, single }) => {
        const image = imageOf(noise, t);
        const arrow = moved(image, start);
        const length = hypot(...arrow);
        const [qubits, before] = single ? [single.at(t), single.at(max(t - FRESH, 0))] : [null, null];
        return { id, noise, image, arrow, length, purity: (1 + length * length) / 2, volume: volumeOf(image), path, lengths, qubits, before, mean: qubits && meanOf(qubits) };
      }),
    };
  }
}

/** Where each kind of noise leaves every state in the end. */
function rest({ id, noise }) {
  if (id === "dephase") return noise.dephase === 0 ? "nothing happens" : noise.axis === "z" || noise.turning === 0 ? `ends on the ${noise.axis} axis` : "ends at the centre";
  if (id === "depolarise") return noise.depolarise === 0 ? "nothing happens" : "ends at the centre";
  if (id === "damp") return noise.damp === 0 ? "nothing happens" : noise.warm === 0 ? "approaches pure |0⟩" : noise.warm > 0.495 ? "ends at the centre" : "ends below |0⟩, mixed";
  return "";
}

/** What becomes of the whole ball, or of single qubits, with the settings as they are. */
const WHOLE = {
  dephase: ({ axis, turning }) => (axis === "z" || turning === 0
    ? `Dephasing squeezes the ball to a needle along ${axis}. ${axis === "z" ? "Only the phase between 0 and 1 is lost, so no state moves up or down, and 0 and 1 themselves are left alone." : `States along ${axis} are left alone, and the phase between them is lost.`}`
    : `The noise is about ${axis}, but the qubit turns about z, so no axis is safe any more and the ball shrinks to its middle.`),
  depolarise: () => "Depolarising noise comes from all sides alike. The ball stays round and shrinks to its centre, where nothing is known of the qubit.",
  damp: ({ warm }) => (warm === 0
    ? "Amplitude damping lets the energy leak away. The whole ball approaches the pure state 0, although nearly all states are mixed on the way."
    : `With warm surroundings the qubit also takes energy in, so the ball settles at a point ${warm > 0.495 ? "in the middle" : "below the pole"}, which is a mixture.`),
};
const ONES = {
  dephase: ({ axis, turning }) => (axis === "z" || turning === 0
    ? "Each qubit wanders round the axis by itself, always on the surface. Once they point every way round, their average has no phase left."
    : `Each qubit wanders round ${axis} by itself while all of them turn about z. That spreads them over the whole surface, and the average of all directions is the centre.`),
  depolarise: () => "Each qubit takes small random turns about every axis. They spread over the whole surface, and the average of all directions is the centre.",
  damp: ({ warm }) => `As long as a qubit gives off nothing, it creeps up, because that makes 1 less likely. Once it gives off its quantum it jumps to 0.${warm > 0 ? " Warm surroundings make some jump back to 1." : " Some never jump and only creep, but their average approaches pure ground state 0."}`,
};
/** The same for one of three, in a few words. */
const EACH = {
  dephase: ({ axis, turning }) => (axis === "z" || turning === 0 ? `dephasing squeezes it to a needle along ${axis}` : "dephasing shrinks it to its centre, because the qubit turns"),
  depolarise: () => "depolarising shrinks it to its centre",
  damp: ({ warm }) => (warm === 0 ? "amplitude damping draws it up to the state 0" : `amplitude damping takes it to ${warm > 0.495 ? "the centre" : "a point below the state 0"}, because the surroundings are warm`),
};
const listed = (all) => (all.length < 2 ? all.join("") : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);
const capital = (words) => words[0].toUpperCase() + words.slice(1);

/** The story under the picture, from the rates and settings that it is drawn with. */
export function storyOf(balls, { show, edge, rest: levels }) {
  const ones = show === "qubits";
  const [{ id, noise }] = balls;
  const still = ones ? ["the qubits only turn, and stay as pure as they were", "nothing happens to them"] : ["the ball only turns, and stays as large as it was", "nothing happens to it"];
  const quiet = `Without noise ${still[noise.turning > 0 ? 0 : 1]}.`;
  let story;
  if (id === "together") {
    const on = RATES.filter((name) => noise[name] > 0);
    if (!on.length) story = quiet;
    else if (on.length === 1) story = (ones ? ONES : WHOLE)[on[0]](noise);
    else story = `${capital(listed(on.map((name) => NAMES[name].toLowerCase())))} act on the same qubit, each at its own rate.${noise.damp > 0 ? " Real qubits are like that: energy leaks out, and the phase is blurred besides." : ""}`;
  } else if (balls.length === 1) story = noise[id] > 0 ? (ones ? ONES : WHOLE)[id](noise) : quiet;
  else if (ones) story = "Every dot is one qubit, and it stays pure: it never leaves the surface. The arrow is their average, and only that can get shorter. Each kind of noise sends the dots its own way.";
  else {
    const on = balls.filter((it) => it.noise[it.id] > 0);
    const off = balls.filter((it) => !(it.noise[it.id] > 0));
    story = `Every ball began full, with all states in it. ${on.length ? `${capital(listed(on.map((it) => EACH[it.id](it.noise))))}.` : ""}${off.length ? `${on.length ? " " : ""}${capital(listed(off.map((it) => NAMES[it.id].toLowerCase())))} ${off.length > 1 ? "are" : "is"} switched off.` : ""}`;
  }
  if (ones || edge !== "soft") return story;
  return `${story} The cloud shows how many states lie where. ${levels === 2 ? "With 2 levels in the rest they began spread evenly through the ball, and the cloud pales to its rim because there is less of the ball to look through." : "It has no edge, because few of them began nearly pure."}`;
}

const START = { polar: 115, azimuth: 75 };
export default define({
  name: "decoherence",
  title: "Three ways to decohere",
  tab: "Decoherence",
  line: "Dephasing, depolarising and damping: what each does to the whole Bloch ball.",
  modes: "show",
  measureButtons: true,
  thumb: { from: 0, to: 4, seconds: 7, hold: 0.6, width: 560 },
  params: {
    show: choice("Show", [["states", "Every state"], ["qubits", "Single qubits"]], "states"),
    edge: choice("Draw them", [["sharp", "With a sharp edge"], ["soft", "As a soft cloud"]], "sharp", { look: true, advanced: true, when: (p) => p.show === "states", note: "The sharp edge holds every state there is. The soft cloud also shows how many lie where." }),
    kind: choice("Kind of noise", [["three", "All three, side by side"], ["dephase", "Dephasing"], ["depolarise", "Depolarising"], ["damp", "Amplitude damping"], ["together", "All at once, on one qubit"]], "three"),
    polar: range("Start: angle from the state 0", [0, 180, 1], START.polar, { text: (v) => `${v}°` }),
    azimuth: range("Start: phase", [0, 359, 1], START.azimuth, { text: (v) => `${v}°` }),
    dephase: range("Rate of dephasing", [0, 2, 0.05], 0.8, { text: (v) => `${v.toFixed(2)} per µs`, when: at("dephase") }),
    depolarise: range("Rate of depolarising", [0, 2, 0.05], 0.8, { text: (v) => `${v.toFixed(2)} per µs`, when: at("depolarise") }),
    damp: range("Rate of damping, $1/T_1$", [0, 2, 0.05], 0.8, { text: (v) => `${v.toFixed(2)} per µs`, when: at("damp") }),
    turning: range("The qubit turns", [0, 2, 0.05], 0, { text: (v) => (v ? `${v.toFixed(2)} times a µs` : "not at all") }),
    rest: range("Levels of the rest, for the soft cloud", [2, 20, 1], 6, { advanced: true, whole: true, look: true, when: (p) => p.show === "states" && p.edge === "soft", note: "The cloud has the states of a qubit that is part of a larger system in a random pure state. With 2 levels in the rest, all of the ball is equally likely. With more, the qubit is more entangled and the cloud gathers in the middle." }),
    names: choice("Names on the balls", [["poles", "0 and 1"], ["all", "Every direction"]], "poles", { look: true, advanced: true, note: "$|\\uparrow z\\rangle$ is up along $z$, the state 0, and $|\\downarrow z\\rangle$ down. So for $x$ and $y$, where the arrow lies level." }),
    warm: range("Share in 1 once damping is over", [0, 0.5, 0.01], 0, { advanced: true, text: (v) => percent(v), when: at("damp"), note: "Zero for cold surroundings. At one half they are so hot that 0 and 1 are equally likely." }),
    axis: choice("Dephasing is about the axis", [["z", "z"], ["x", "x"], ["y", "y"]], "z", { advanced: true, when: at("dephase"), note: "About $z$ it blurs the phase between 0 and 1. About $x$ it flips one into the other at random times." }),
    qubits: range("Single qubits in each ball", [10, LUCK.qubits, 10], 160, { advanced: true, whole: true, when: (p) => p.show === "qubits", note: "Four times as many bring their average twice as close to the arrow." }),
    span: range("Length of the run", [2, 12, 0.5], 5, { advanced: true, text: (v) => `${v.toFixed(1)} µs` }),
  },
  presets: {
    "Pure, mixed, pure again": PURITY_EXPERIMENT,
    "Spiralling in": { kind: "three", polar: 90, azimuth: 0, dephase: 0.6, depolarise: 0.6, damp: 0.6, turning: 0.6, axis: "z", warm: 0 },
    "Nothing for dephasing to do": { kind: "three", polar: 0, azimuth: 0, axis: "z" },
    "Random flips": { kind: "dephase", axis: "x", polar: 60, azimuth: 60, turning: 0 },
    "A real qubit": { kind: "together", polar: 90, azimuth: 0, dephase: 0.4, depolarise: 0, damp: 0.3, warm: 0.05, turning: 0.5, axis: "z" },
  },
  buttons: [
    { label: "Purity experiment", main: true, set: () => PURITY_EXPERIMENT, seek: () => 0 },
    { label: "Start |1⟩", when: isExperiment, seek: () => 0 },
    { label: "Equal populations", when: (p) => isExperiment(p) && halfway(p) <= p.span, seek: halfway },
    { label: "Near ground |0⟩", when: (p) => isExperiment(p) && p.span * p.damp >= 7, seek: (p) => p.span },
  ],
  clock: { unit: "µs", rest: 1.6, step: 0.1, pace: () => 0.55 },
  still: 1.1,
  scrub: { label: "Time", step: 0.01, text: (t) => `${t.toFixed(2)} µs` },
  simulate: (params, more) => new Noisy(params, more),
  readings: ({ balls }) => Object.fromEntries(balls.flatMap(({ id, arrow, length, purity, volume }) => [
    [`${id}X`, arrow[0]], [`${id}Y`, arrow[1]], [`${id}Z`, arrow[2]], [`${id}Length`, length], [`${id}Purity`, purity], [`${id}Volume`, volume],
  ])),
  pictures: {
    stage: canvas(draw, {
      home: () => ({ yaw: 2.04, pitch: 0.3 }), // x comes towards you and y goes to the right, as on the board of gate-noughts.js,
      low: -1.2,
      high: 1.2,
      // The guidance is drawn above the balls, not over their labels on a phone.
      hint: null,
      label: "Bloch balls, one for each kind of noise, each with an arrow for the state it started from. What the noise has done to each is told in the words beside it. Drag to turn; two fingers tilt; arrow keys turn the view. The ring at the start can be dragged.",
      hand: startHand((start) => start),
    }),
    chart: canvas(chart, {
      label: "Arrow length against time, or ensemble purity against time in the single-qubit view. Drag on the curve or use the left and right arrows to choose a time.",
      hand: gentle({
        cursor: "ew-resize",
        down(p, state, view) { view.pause(); view.seek(chartTime(p.x, state)); return true; },
        move(p, state, view) { view.seek(chartTime(p.x, state)); },
        key(key, { frame }, view) {
          const { t, end } = frame;
          const to = { ArrowLeft: t - 0.01, ArrowRight: t + 0.01, Home: 0, End: end };
          if (!Object.hasOwn(to, key)) return false;
          view.pause();
          view.seek(max(0, min(end, to[key])));
          return true;
        },
      }, { takes: () => true }),
    }),
  },
  words: [
    "Every state of a qubit is a point of this ball, the pure ones on its surface and the mixtures inside. Decoherence is not always a way to the centre. Where a state ends depends on what disturbs it.",
    STORY,
    "Try Purity experiment: predict how the ensemble's purity changes while each individual qubit stays pure, then visit Start, Equal populations and Near ground. Drag the ring to start from another state.",
  ],
  tell: ({ balls, t }, params) => {
    const alone = balls.length === 1 ? balls[0] : null;
    const ones = params.show === "qubits";
    return {
      story: isExperiment(params) ? (t === 0
        ? "Every qubit starts excited in |1⟩. Predict what happens to ensemble purity when some have decayed." + (halfway(params) <= params.span ? " Choose Equal populations to find out." : " Increase the run length or damping rate to reach equal populations.")
        : Math.abs(t - halfway(params)) < 0.005
          ? `The analytic ensemble has ${Math.abs(t * params.damp - Math.LN2) <= 1e-12 ? "equal |0⟩ and |1⟩ probabilities: its purity is 50%" : "approximately equal |0⟩ and |1⟩ probabilities: its purity is close to 50%"} while every sampled qubit is still pure. The finite sample need not split exactly in half.`
          : t * params.damp >= 7
            ? "The ensemble is almost pure again, but now near the ground state |0⟩, not its original excited state. Exact purity is approached only in the infinite-time limit."
            : storyOf(balls, params)) : storyOf(balls, params),
      figure: ones ? [balls.map(({ purity }) => purityText(purity)).join(" · "), balls.length === 1 ? "ensemble purity, $\\mathrm{Tr} \\rho^2$" : "ensemble purity in each ball"] : alone ? [alone.length.toFixed(2), "length of the arrow, 1 for a pure state"] : [balls.map(({ length }) => length.toFixed(2)).join(" · "), "length of the arrow in each ball"],
      key: ones ? (alone ? "The solid curve shows the ensemble purity. The dotted line stays at 100% for each qubit. Drag on the chart to choose a time."
        : "Ensemble purity under dephasing (solid), depolarising (long dashes) and damping (short dashes). Each qubit stays pure. Drag on the chart to choose a time.") : `Length of the arrow against time. 1 is a pure state.${balls.some(({ id, noise, lengths }) => id === "damp" && noise.warm === 0 && noise.damp > 0 && min(...lengths) < 0.995) ? " Under amplitude damping it comes back." : ""}`,
      rows: [
        ...balls.map(({ id, purity }) => [ones ? `Ensemble purity: ${NAMES[id].toLowerCase()}` : balls.length > 1 ? `Purity: ${NAMES[id].toLowerCase()}` : "Purity, $\\mathrm{Tr} \\rho^2$", purityText(purity)]),
        ...(ones ? [["Purity of each qubit", "100% (pure)"]] : []),
        ...(isExperiment(params) ? [["Expected |0⟩ probability", purityText((1 + alone.arrow[2]) / 2)]] : []),
        ...(ones ? balls.map(({ id, mean, arrow }) => [balls.length > 1 ? `Average of the dots is off by: ${NAMES[id].toLowerCase()}` : "Average of the dots is off by", hypot(...mean.map((v, k) => v - arrow[k])).toFixed(3)])
          : balls.map(({ id, volume }) => [balls.length > 1 ? `Ball left: ${NAMES[id].toLowerCase()}` : "Of the ball's volume is left", percent(volume)])),
        ...(ones ? balls.filter(({ id, noise }) => id === "damp" && noise.warm === 0).map(({ qubits }) => ["Sample trajectories near |0⟩", `${atZero(qubits)} of ${qubits.length / 3}`]) : []),
      ],
    };
  },
  notes: [
    ["The model", "One qubit with the state 0, at the top, as its ground state, and the master equation $d\\rho/dt = -(i/\\hbar)[H, \\rho] + \\sum (L\\rho L^{\\dagger} - \\tfrac12\\{L^{\\dagger}L, \\rho\\})$. Dephasing at the rate Γ has $L = \\sqrt{\\Gamma/2} \\sigma_z$, depolarising $\\sqrt{\\Gamma/4}$ times each of $\\sigma_x$, $\\sigma_y$ and $\\sigma_z$, and damping $L = \\sqrt{\\Gamma} |0\\rangle\\langle1|$. With these factors, a share $1 - e^{-\\Gamma t}$ of what each kind takes is gone after a time $t$."],
    ["Sharp edge or soft cloud", "The sharp shape is exact: every state of the ball has come to some point of it, and no state lies outside. It doesn't say how likely each is, because that depends on how the states were made. The soft cloud takes one answer that is natural. Let the qubit be a part of a larger system, whose other part has $K$ levels, and let that system be in a pure state picked at random. The states of the qubit then have the density $(1 - r^2)^{K-2}$ in the ball. For $K = 2$ that fills the ball evenly. For more it is 0 at the surface, and from $K = 6$ or so it is close to a bell curve. Noise carries it along like the ball itself. The thickest place is always drawn equally bright."],
    ["What happens to the arrow", "Write $p = 1 - e^{-\\Gamma t}$. Dephasing: $(x, y, z) \\to ((1-p)x, (1-p)y, z)$. Depolarising: $(1-p)(x, y, z)$. Damping: $(\\sqrt{1-p}\\,x, \\sqrt{1-p}\\,y, 1 - (1-p)(1-z))$. Each is linear, so the ball turns into an ellipsoid, and damping also moves its middle."],
    ["Mixed on the way, pure in the limit", "Cold damping starts with the pure state 1 in this experiment and approaches the pure ground state 0 only asymptotically. From the state 1 the arrow goes straight up through the centre: there it is as likely to have decayed as not, and nobody knows which. A finite sample has statistical fluctuations; a sample dot is counted as near 0 if its Bloch coordinate satisfies $z > 1 - 10^{-6}$, not by counting jump events. So the length of the arrow, or the purity $\\tfrac12(1 + r^2)$, says how much is known of the state, and not how far decoherence has come."],
    ["T₁ and T₂", "Damping alone has $T_1 = 1/\\Gamma$ and $T_2 = 2T_1$, since the phase fades half as fast as the energy. Dephasing shortens T₂ and leaves T₁ alone: $1/T_2 = 1/2T_1 + 1/T_{\\varphi}$. So T₂ can't be longer than $2T_1$. In the ball: damping can't draw it up without squeezing it at least that much, or some states would come out of the ball."],
    ["The single qubits", "Each dot is one qubit with its own luck, and stays pure all along. The average over all of them, ρ, is what the arrow shows, and it is all that a measurement can tell of a qubit whose luck nobody knows. Other stories have the same average. Dephasing could also be a rare sudden flip of the phase, and damping looks different if the light that comes out is measured in another way. So the dots are one way to tell it, and the arrow is what they have in common."],
    ["Why this isn't always random", "The dots make decoherence look like ignorance. It can also come from entanglement: the surroundings take a record of the qubit, and nothing random happens to the two together. The qubit by itself then has the same ρ, and the same arrow."],
    ["Colours and names", "The colour is the phase between 0 and 1: pink along +x, gold along +y, green along −x and blue along −y, or light, orange, dark and blue on the wheel for the colour-blind. It pales towards the axis, where there is no phase left. $x$ comes towards you and $y$ goes to the right at first. $|0\\rangle$ is $|\\uparrow z\\rangle$ and $|1\\rangle$ is $|\\downarrow z\\rangle$."],
    ["Next to the other labs", "Qubits decohering follows one state of up to 40 qubits, as a Wigner function on the ball. Bloch sphere has a single qubit driven by pulses. Here all states of one qubit are in the picture at once."],
    ["How it is worked out", "The library solves the master equation for four matrices, $\\sigma_x$, $\\sigma_y$, $\\sigma_z$ and 1. As noise is linear, they fix what becomes of every state. The dots take 240 steps in a run. For each kind of noise by itself their average is right at every time, but for the luck of so few. Where kinds act together that disturb each other, the steps add an error of less than 0.01."],
  ],
});

/** What the shapes are, in one line over them. */
const SAYS = {
  sharp: "Each shape holds every state that a qubit can be in by now",
  soft: "Thickest where most states lie, for a qubit in a larger random system",
  qubits: "Dots show single qubits. The arrow is the ensemble mean.",
};

/**
 * Where the balls go: one row, one column, or two and one, whichever leaves them largest. A picture too low for words as well is `bare`: it has balls and nothing
 * else, between the rows of buttons, or behind them if they leave no room at all.
 */
export function layoutOf(count, { w, h, room = 0, head = 0, guide = false }) {
  const line = head + (head ? 22 : 15); // the buttons at the top end a little under `head`
  const lay = (top, high, words) => {
    const [radius, rows] = (count === 1 ? [[1]] : [[3], [2, 1], [1, 1, 1]]).map((rows) => {
      const cell = [w / max(...rows), high / rows.length];
      return [min(cell[0] / 2 / 1.16, (cell[1] - words) / 2 / 1.24, 210), rows];
    }).reduce((a, b) => (b[0] > a[0] * 1.02 ? b : a));
    const cell = high / rows.length;
    return {
      radius, line, bare: words === 0,
      balls: rows.flatMap((n, j) => Array.from({ length: n }, (_, i) => {
        // Not all the way to the edges of a wide picture.
        const wide = min(w / n, radius * 2.9);
        const middle = top + j * cell + cell / 2;
        return { x: w / 2 + (i - (n - 1) / 2) * wide, y: middle - words / 2, words: middle - words / 2 + radius * 1.24 };
      })),
    };
  };
  // Under a line of words, and with some under each ball.
  if (guide) {
    const guided = lay(line + 25, h - room - line - 29, w < 520 ? 36 : 42);
    if (guided.radius >= 12) return { ...guided, guide: true };
  }
  const full = lay(line + 7, h - room - line - 11, w < 520 ? 36 : 42);
  if (full.radius >= 12) return full;
  const between = lay(head, h - room - head, 0);
  if (between.radius >= 6) return between;
  const all = lay(0, max(h, 1), 0);
  return { ...all, radius: max(all.radius, 0.2) };
}

function draw(c, state) {
  const { frame: { balls, start: from, t, end }, params, angle, theme, w, h, keep, hands, room = 0, head = 0 } = state;
  // The comparison stays beside the ball while the time slider and plot scroll in the settings.
  const compare = balls.length === 1 && params.show === "qubits";
  const meter = compare && w >= 290 && h - room - head >= 270 ? 48 : 0;
  const { radius, balls: places, line, bare, guide } = layoutOf(balls.length, { w, h, room: room + meter, head, guide: !!hands });
  const small = radius < 80;
  keep.skins ??= {};
  const starts = [];
  balls.forEach((it, i) => {
    const { id, image, arrow, path, qubits } = it;
    const place = places[i];
    const ball = new Globe(angle, [place.x, place.y], radius);
    if (qubits) {
      ball.circles(c, theme);
      dots(c, ball, theme, it, false);
    } else {
      const soft = params.edge === "soft";
      (soft ? ballCloud : ballImage)(c, ball, theme, image, { rest: params.rest, keep: (keep.skins[i] ??= {}), key: [...image.m, ...image.b].map((v) => v.toFixed(5)).join() });
      circlesRound(c, ball, theme, image, !soft);
    }
    disc(c, ball.x, ball.y, radius, null, theme.veil(0.32), 1);
    if (!bare) ends(c, ball, theme, params.names === "all", small ? 13 : 16);

    // The way of the arrow's tip: what it has done, and what is still to come.
    const done = (t / end) * (path.length - 1);
    const [past, next] = [path.slice(0, Math.floor(done) + 1), path.slice(Math.ceil(done))];
    polyline(c, [arrow, ...next].map((v) => ball.put(v)), theme.veil(0.55), 1.3, [2, 4]);
    [...past, arrow].forEach((v, k, all) => {
      if (k) polyline(c, [ball.put(all[k - 1]), ball.put(v)], css(phaseColour(v[0], v[1])), small ? 2 : 2.6);
    });
    if (qubits) dots(c, ball, theme, it, true);
    ball.arrow(c, theme, arrow, { tip: small ? 6 : 8, width: small ? 2.4 : 3 });
    starts.push(startRing(c, ball, from, state, small ? 7 : 9));
    if (bare) return;

    c.textAlign = "center";
    c.textBaseline = "alphabetic";
    c.font = `${small ? (w < 350 && balls.length > 1 ? 11 : 13) : 15}px ${SANS}`;
    c.fillStyle = theme.ink;
    const most = min(w, radius * 2.6, 2 * min(place.x, w - place.x) - 4);
    // The two poles are an analytic probability distribution, not a forced split of the sampled dots.
    const title = meter && isExperiment(params)
      ? `Expected |0⟩ ${purityText((1 + arrow[2]) / 2)} · |1⟩ ${purityText((1 - arrow[2]) / 2)}`
      : NAMES[id];
    c.fillText(title, place.x, place.words + (small ? 12 : 14), compare ? w - 14 : most);
    c.font = `${small ? 11 : 12.5}px ${SANS}`;
    c.fillStyle = theme.soft;
    let caption = rest(it);
    if (compare && !meter) caption = `Purity: ensemble ${purityText(it.purity)}, each qubit 100%`;
    else if (meter && id === "damp" && params.polar === 180 && params.warm === 0) {
      // Starting in |1⟩ with cold surroundings, every trajectory is on one of the two poles.
      const n = atZero(qubits);
      caption = `Sample: ${n} in |0⟩ · ${qubits.length / 3 - n} in |1⟩`;
    }
    c.fillText(caption, place.x, place.words + (small ? 27 : 32), compare ? w - 14 : most);
  });
  keep.starts = starts;
  if (bare) return;
  c.textAlign = "center";
  c.font = `${w < 520 ? 11.5 : 13}px ${SANS}`;
  c.fillStyle = theme.soft;
  c.fillText(SAYS[params.show === "qubits" ? "qubits" : params.edge], w / 2, line, w - 16);
  if (guide) {
    c.fillStyle = theme.ink;
    c.fillText("Drag to turn · two fingers tilt · arrow keys turn", w / 2, line + 18, w - 16);
  }
  if (meter) {
    const length = min(185, (w - 48) / 2), y = h - room - meter + 18;
    c.font = `${w < 420 ? 12 : 14}px ${SANS}`;
    const bar = (x, label, value, dotted) => {
      c.fillStyle = theme.ink;
      c.fillText(label, x + length / 2, y, length + 6);
      polyline(c, [[x, y + 12], [x + length, y + 12]], theme.line, 4);
      polyline(c, [[x, y + 12], [x + value * length, y + 12]], dotted ? theme.soft : theme.strong, 4, dotted ? [3, 3] : []);
    };
    bar(w / 2 - length - 10, `${w < 360 ? "Ensemble" : "Ensemble purity"} ${purityText(balls[0].purity)}`, balls[0].purity, false);
    bar(w / 2 + 10, "Each qubit 100%", 1, true);
  }
}

/** The ends of the axes. Those of the level ones have the colour that an arrow there has, so that +x, −x, +y and −y can be told apart from any side. */
function ends(c, ball, theme, all, size) {
  for (const it of SIX) {
    const v = vector(it);
    const [axis, sign] = it;
    const at = ball.put(v);
    const near = ball.near(v);
    if (axis < 3) {
      const was = c.globalAlpha;
      c.globalAlpha = was * (near ? 1 : 0.45);
      disc(c, ...at, max(2, ball.radius / 42), css(phaseColour(v[0], v[1])));
      c.globalAlpha = was;
    }
    if (!all && (axis === 3 || sign > 0)) ball.letters(c, theme, [[axis === 3 ? (sign > 0 ? "|0⟩" : "|1⟩") : "xy"[axis - 1], v, axis === 3 ? 1.14 : 1 + (0.8 * size) / ball.radius]], size);
    if (!all) continue;
    // Beside its end, away from the middle of the ball as it is seen, and under it where the end is right in front.
    const [dx, dy] = [at[0] - ball.x, at[1] - ball.y];
    const far = hypot(dx, dy);
    const [ux, uy] = far > 0.2 * ball.radius ? [dx / far, dy / far] : [0, 1];
    ket(c, at[0] + ux * size * 0.95, at[1] + uy * size * (axis === 3 ? 1.25 : 0.9), it, 0.9 * size, near ? theme.ink : theme.soft);
  }
}

/** The single qubits on the far half of a ball, or on the near one. Those at one place are one larger dot, and a fresh jump leaves a streak. */
function dots(c, ball, theme, { qubits, before }, near) {
  const size = max(1.5, ball.radius / 52);
  const colourOf = (v) => (hypot(v[0], v[1]) < 0.02 ? theme.grain : css(phaseColour(v[0], v[1])));
  const spots = new Map();
  const jumps = new Map();
  for (let i = 0; i < qubits.length; i += 3) {
    const v = [qubits[i], qubits[i + 1], qubits[i + 2]];
    if (ball.near(v) !== near) continue;
    const key = v.map((q) => round(200 * q)).join();
    if (spots.has(key)) spots.get(key).count++;
    else spots.set(key, { v, count: 1 });
    const u = [before[i], before[i + 1], before[i + 2]];
    if (Math.abs(v[2]) > 1 - 1e-6 && hypot(v[0] - u[0], v[1] - u[1], v[2] - u[2]) > 0.25) jumps.set(`${key} ${u.map((q) => round(40 * q)).join()}`, [u, v]);
  }
  const was = c.globalAlpha;
  c.globalAlpha = was * (near ? 0.5 : 0.25);
  for (const [u, v] of jumps.values()) polyline(c, [ball.put(u), ball.put(v)], colourOf(u), 1.2);
  c.globalAlpha = was * (near ? 0.92 : 0.35);
  for (const { v, count } of spots.values()) disc(c, ...ball.put(v), size * count ** 0.27, colourOf(v));
  c.globalAlpha = was;
}

// The purity chart makes room for numerical labels at both ends. Its inverse map uses the same margins.
const LEFT = 34, RIGHT = 5;
function chartTime(x, { params, frame, w }) {
  const part = params.show === "qubits" ? (x - LEFT) / max(1, w - LEFT - RIGHT) : x / max(1, w);
  return max(0, min(1, part)) * frame.end;
}

const DASHES = { dephase: [], depolarise: [7, 4], damp: [4, 3], together: [] };
function chart(c, { frame: { balls, t, end }, params, theme, w, h }) {
  if (params.show === "qubits") return purityChart(c, { balls, t, end, params, theme, w, h });
  const [x, y] = [(s) => (s / end) * w, (v) => h - 2 - v * (h - 16)];
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  polyline(c, [[0, y(1)], [w, y(1)]], theme.line, 1);
  polyline(c, [[x(t), y(0)], [x(t), y(1)]], theme.veil(0.4), 1);
  c.font = `11px ${SANS}`;
  c.textBaseline = "alphabetic";
  balls.forEach(({ id, lengths, length }) => {
    polyline(c, lengths.map((v, k) => [(k / (lengths.length - 1)) * w, y(v)]), theme.strong, 1.8, DASHES[id]);
    disc(c, x(t), y(length), 3.5, theme.strong);
  });
  if (balls.length === 1) return;
  // A legend along the top, with the dashes themselves.
  const full = balls.reduce((n, { id }) => n + 27 + c.measureText(NAMES[id]).width + 14, 0) <= w;
  const short = { dephase: "Dephase", depolarise: "Depolarise", damp: "Damp" };
  const cell = w / balls.length;
  let at = 0;
  for (const { id } of balls) {
    const line = full ? 22 : min(15, cell * 0.2);
    const name = full ? NAMES[id] : short[id];
    polyline(c, [[at, 5], [at + line, 5]], theme.strong, 1.8, DASHES[id]);
    c.fillStyle = theme.soft;
    c.textAlign = "left";
    c.fillText(name, at + line + 4, 9, full ? c.measureText(name).width : max(1, cell - line - 7));
    at += full ? 27 + c.measureText(name).width + 14 : cell;
  }
}

/** The purity of the ensemble beside the unchanging purity of each single qubit. */
function purityChart(c, { balls, t, end, params, theme, w, h }) {
  const left = LEFT, right = RIGHT;
  const top = 22;
  const bottom = h - 19;
  const high = max(bottom - top, 12);
  const x = (time) => left + (time / end) * (w - left - right);
  const y = (purity) => bottom - ((purity - 0.5) / 0.5) * high;
  c.font = `10px ${SANS}`;
  c.textBaseline = "alphabetic";
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  c.fillText("Purity", 0, 11, max(1, left - 2));
  // Reserve a cell for every curve; no legend disappears on a narrow chart.
  const legend = [...(balls.length === 1
    ? [["ensemble", [], theme.strong]]
    : balls.map(({ id }) => [{ dephase: "Dephase", depolarise: "Depolarise", damp: "Damp" }[id], DASHES[id], theme.strong])),
    ["each qubit", [2, 2], theme.soft]];
  const cell = min(105, (w - left - right) / legend.length);
  legend.forEach(([name, dash, colour], i) => {
    const at = left + i * cell, line = min(13, max(1, cell * 0.2));
    polyline(c, [[at, 7], [at + line, 7]], colour, 1.5, dash);
    c.fillStyle = theme.ink;
    c.fillText(name, at + line + 3, 11, max(1, cell - line - 5));
  });
  for (const tick of [0.5, 0.75, 1]) {
    const yy = y(tick);
    polyline(c, [[left, yy], [w - right, yy]], theme.line, 1);
    c.textAlign = "right";
    c.fillStyle = theme.soft;
    c.fillText(`${Math.round(tick * 100)}%`, left - 5, yy + 3.5);
  }
  polyline(c, [[x(0), bottom], [x(end), bottom]], theme.rule, 1);
  c.textAlign = "left";
  c.fillStyle = theme.soft;
  c.fillText("0", x(0), h - 3);
  c.textAlign = "right";
  c.fillText(`${end} µs`, x(end), h - 3);
  polyline(c, [[x(0), y(1)], [x(end), y(1)]], theme.soft, 1.5, [2, 2]);
  polyline(c, [[x(t), top], [x(t), bottom]], theme.strong, 1, [2, 3]);
  balls.forEach(({ id, lengths, purity }) => {
    const colour = theme.strong;
    const dash = balls.length === 1 ? [] : DASHES[id];
    polyline(c, lengths.map((length, k) => [x((k / (lengths.length - 1)) * end), y((1 + length * length) / 2)]), colour, 2, dash);
    disc(c, x(t), y(purity), 3.5, theme.paper, colour, 2);
  });
  if (isExperiment(params) && halfway(params) <= end) {
    const mid = x(halfway(params));
    polyline(c, [[mid, y(0.5)], [mid, top]], theme.soft, 1, [4, 3]);
    disc(c, mid, y(0.5), 3, theme.paper, theme.soft, 1.5);
  }
  // Each sample remains on the surface of the Bloch ball, even when its ensemble is mixed.
  disc(c, x(t), y(1), 3, theme.paper, theme.soft, 1.5);
}
