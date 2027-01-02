// A qubit on the Bloch sphere, driven by hand or through the two textbook pulse sequences.

import { css, phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { count, disc, percent, polyline, signed } from "./kit/draw.js";
import { Globe } from "./kit/globe.js";
import { canvas } from "./kit/pictures.js";
import { sizeOf } from "./kit/words.js";
import { BLOCH, BlochRun, LASTS, fades, rabiCurve, rabiFading, ramseyCurve, ramseyFading, sequence } from "./parts/sim.js";

const SPAN = 1.5; // MHz of detuning either side in the Ramsey chart
const POLE = 0.02; // nearer the axis than this, there is no phase to speak of
const flat = (v) => Math.hypot(v[0], v[1]);

const STORIES = {
  hand: "Hold a button to shine the drive on the qubit, and let go to leave it alone. With some detuning it keeps turning about the poles while it waits. Try to land it on state 1.",
  rabi: "A steady drive walks the state from 0 to 1 and back. Detune the drive and the circle tilts, so it turns faster and no longer reaches 1.",
  ramsey: "A quarter turn, a wait, and another quarter turn. The wait turns any detuning into an angle, and the second pulse turns that angle into a probability. This is how atomic clocks are read.",
};
const KEYS = {
  hand: "How likely state 1 has been over the last few microseconds.",
  rabi: "Line: closed form. Bold: this run.",
  ramsey: `Line: closed form against detuning. Dots: runs measured many times each. Drag the detuning to take more.`,
};
const byHand = (p) => p.mode === "hand";
const lasting = (v) => (v < LASTS ? `${v < 10 ? v.toFixed(1) : Math.round(v)} µs` : "for ever");
const drive = (axis, phase) => ({ label: `Hold: drive about ${axis}`, hold: ["drive", phase], release: ["drive", null], when: byHand });

export default define({
  name: "bloch",
  title: "Bloch sphere",
  line: "The state of one qubit is a point on a ball, and pulses drive it round.",
  thumb: { from: 0, to: (p) => sequence(p.mode, p).total, width: 440 },
  params: {
    mode: choice("Pulses", [["rabi", "Rabi"], ["ramsey", "Ramsey"], ["hand", "By hand"]], "rabi"),
    rabi: range("Rabi frequency $\\Omega/2\\pi$", [0.25, 2, 0.05], 1, { as: "rabi", text: (v) => `${v.toFixed(2)} MHz` }),
    detuning: range("Detuning", [-1.5, 1.5, 0.05], 0.4, { text: (v) => `${signed(v, 2)} MHz` }),
    wait: range("Wait between the pulses", [0.5, 4, 0.1], 2, { text: (v) => `${v.toFixed(1)} µs`, off: (p) => p.mode !== "ramsey" }),
    window: range("Length of the steady drive, and of the chart", [1, 20, 0.5], BLOCH.window, { advanced: true, text: (v) => `${v.toFixed(1)} µs`, off: (p) => p.mode === "ramsey" }),
    shots: range("Measurements for each dot", [10, 2000, 10], BLOCH.shots, { advanced: true, whole: true, log: true, text: count, off: (p) => p.mode !== "ramsey", note: "Four times as many halve the scatter of the dots." }),
    t1: range("State 1 lasts about, T₁", [0.5, LASTS, 0.1], LASTS, { advanced: true, log: true, text: lasting, note: "It then drops to state 0 and gives its energy away. That also blurs the phase, half as fast." }),
    tphi: range("The phase lasts about, $T_{\\varphi}$", [0.5, LASTS, 0.1], LASTS, { advanced: true, log: true, text: lasting, note: "Small random changes of its frequency blur the phase and leave the energy alone. T₂ follows from both: $1/T_2 = 1/2T_1 + 1/T_{\\varphi}$." }),
  },
  clock: { unit: "µs", step: 0.1, most: 200, pace: () => 0.45 },
  still: (p) => (byHand(p) ? 0 : 0.6 * sequence(p.mode, p).total),
  simulate: (params, more) => new BlochRun(params, more),
  readings: ({ v, p1, time }) => ({ x: v[0], y: v[1], z: v[2], p1, time }),
  again: { act: "again" },
  buttons: [drive("x", 0), drive("y", Math.PI / 2)],
  pictures: {
    stage: canvas(draw, {
      home: () => ({ yaw: 2.6, pitch: 0.32 }),
      low: -1.2,
      high: 1.2,
      label: "The Bloch sphere of a qubit, with its state as an arrow and the path it has taken. Arrow keys turn the view.",
    }),
    chart: canvas(chart, { label: "The chance of finding state 1, against time or against detuning" }),
  },
  words: ["Every pure state of a qubit is a point on this ball. State 0 is at the top, state 1 at the bottom, and equal superpositions of the two run round the middle, where the colour is the phase between them.", STORY],
  tell: ({ v, p1, time }, { mode, t1, tphi }) => ({
    story: STORIES[mode],
    key: fades({ t1, tphi }) ? KEYS[mode].replace("closed form", "worked out in small steps") : KEYS[mode],
    figure: [percent(p1), "chance of finding state 1"],
    rows: [
      ["Phase between the two states", flat(v) < POLE ? "none at a pole" : `${Math.round(((Math.atan2(v[1], v[0]) * 180) / Math.PI + 360) % 360)}°`],
      ["Time in the pulse sequence", `${time.toFixed(2)} µs`],
      ["Length of the arrow", fades({ t1, tphi }) ? Math.hypot(...v).toFixed(2) : null],
    ],
  }),
  leavesOut: "The atom's other levels, its motion, and noise in the drive itself. The part of the drive that turns the opposite way is dropped, which holds while the Rabi frequency is small against the qubit's own.",
  notes: [
    ["The model", "An ideal qubit in the frame that turns with the drive, and nothing decoheres unless the advanced settings say so. Every step is an exact rotation."],
    ["A qubit that fades", "With T₁ or $T_{\\varphi}$ set, the arrow also shrinks: the state is then a mixture, and lies inside the ball. Turning and fading take turns every 8 ns, and the lines in the chart are worked out in the same way."],
    ["Units", "Frequencies are ordinary ones, not angular, and a microsecond takes about 2.2 seconds."],
    ["The dots", "Dots in the Ramsey chart are simulated measurements: 100 random outcomes each unless the advanced settings say otherwise, drawn from the computed probability."],
  ],
  slide: {
    words: { zero: "$|0\\rangle$", one: "$|1\\rangle$", x: "$x$", y: "$y$" },
    at: { rabi: 1, detuning: 0 },
    steps: [
      { time: 0, say: "The state of one qubit is a point on a ball, and $|0\\rangle$ is at the top." },
      { time: 0.5, seconds: 2, say: "A $\\pi$ pulse takes it to $|1\\rangle$: half a turn about $x$." },
      { time: 3, detuning: 0.6, seconds: 5, say: "Off resonance the axis tilts, and the state never gets all the way down." },
    ],
    controls: { detuning: { caption: "Detuning in MHz" } },
    notes: "Drag the ball to turn it. The slider tilts the axis of the drive.",
  },
});

function draw(c, state) {
  const { frame: { v, trail, on, held }, params, angle, theme, w, h, keep, room } = state;
  // Buttons run under the ball, on a narrow screen in more than one row.
  const [share, middle] = state.slide ? [0.37, 0.5] : !room ? [0.42, 0.5] : w >= 620 ? [0.37, 0.475] : byHand(params) ? [0.26, 0.33] : [0.33, 0.43];
  const ball = new Globe(angle, [w / 2, h * middle], Math.min(w * 0.36, h * share));
  ball.skin(c, { theme, keep });
  ball.circles(c, theme);
  const out = state.slide ? 1 + (13 + 0.5 * sizeOf("zero", 17)) / ball.radius : 1.13; // clear of the arrow's tip, which a step may leave there
  ball.letters(c, theme, [["|0⟩", [0, 0, 1], out, "zero"], ["|1⟩", [0, 0, -1], out, "one"], ["x", [1, 0, 0], state.slide ? out : 1.16], ["y", [0, 1, 0], state.slide ? out : 1.16]]);

  // The axis the state turns about, which tilts while the drive is on.
  const omega = on ? params.rabi : 0;
  const speed = Math.hypot(omega, params.detuning);
  if (speed > 0) {
    const phase = held ?? 0;
    const axis = [omega * Math.cos(phase), omega * Math.sin(phase), params.detuning].map((q) => q / speed);
    polyline(c, [ball.put(axis.map((q) => -q)), ball.put(axis)], theme.veil(0.5), 1.5, [6, 6]);
  }
  for (let i = 1; i < trail.length; i++) {
    const [a, b] = [trail[i - 1], trail[i]];
    c.globalAlpha = (ball.near(b) ? 1 : 0.35) * (1 - (trail.length - i) / BLOCH.trail) ** 1.5;
    polyline(c, [ball.put(a), ball.put(b)], css(phaseColour(b[0], b[1])), b[3] ? 3 : 2);
  }
  c.globalAlpha = 1;
  ball.arrow(c, theme, v);
}

/** The line for a qubit that fades takes many steps, so it is worked out once for as long as its settings stay. Null for one that does not. */
const kept = { key: "", line: null };
function faded(p, work) {
  if (!fades(p)) return null;
  const key = [p.mode, p.rabi, p.mode === "ramsey" ? "" : p.detuning, p.wait, p.window, p.t1, p.tphi].join();
  if (kept.key !== key) Object.assign(kept, { key, line: work() });
  return kept.line;
}

function chart(c, { frame: { time, history, dots }, params, theme, w, h }) {
  const y = (p) => h - 3 - p * (h - 8);
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  const curve = (f) => Array.from({ length: 401 }, (_, i) => [(i / 400) * w, y(f(i / 400))]);
  if (params.mode === "ramsey") {
    const x = (d) => ((d + SPAN) / (2 * SPAN)) * w;
    for (const [d, p] of dots) disc(c, x(d), y(p), 3, theme.bar);
    polyline(c, faded(params, () => Array.from({ length: 201 }, (_, i) => [i / 200, ramseyFading(params, (i / 100 - 1) * SPAN)]))?.map(([s, p]) => [s * w, y(p)])
      ?? curve((s) => ramseyCurve(params, (2 * s - 1) * SPAN)), theme.strong, 2);
    polyline(c, [[x(params.detuning), 0], [x(params.detuning), h]], theme.veil(0.45), 1);
    return;
  }
  const from = byHand(params) ? Math.max(0, time - params.window) : 0;
  if (!byHand(params)) polyline(c, faded(params, () => rabiFading(params))?.map(([t, p]) => [(t / params.window) * w, y(p)]) ?? curve((s) => rabiCurve(params, s * params.window)), theme.soft, 1.5);
  polyline(c, history.filter(([t]) => t >= from).map(([t, p]) => [((t - from) / params.window) * w, y(p)]), theme.strong, byHand(params) ? 2 : 3.5);
}
