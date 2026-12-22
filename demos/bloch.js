// A qubit on the Bloch sphere, driven by hand or through the two textbook pulse sequences.

import { css, phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SERIF, disc, percent, pixels, polyline, signed } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { BLOCH, BlochRun, rabiCurve, ramseyCurve, sequence } from "./sim.js";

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
  ramsey: `Line: closed form against detuning. Dots: runs measured ${BLOCH.shots} times each. Drag the detuning to take more.`,
};
const byHand = (p) => p.mode === "hand";
const drive = (axis, phase) => ({ label: `Hold: drive about ${axis}`, hold: ["drive", phase], release: ["drive", null], when: byHand });

export default define({
  name: "bloch",
  title: "Bloch sphere",
  line: "The state of one qubit is a point on a ball, and pulses drive it round.",
  thumb: { from: 0, to: (p) => sequence(p.mode, { ...p, window: BLOCH.window }).total, width: 440 },
  params: {
    mode: choice("Pulses", [["rabi", "Rabi"], ["ramsey", "Ramsey"], ["hand", "By hand"]], "rabi"),
    rabi: range("Strength of the drive", [0.25, 2, 0.05], 1, { text: (v) => `${v.toFixed(2)} MHz` }),
    detuning: range("Detuning", [-1.5, 1.5, 0.05], 0.4, { text: (v) => `${signed(v, 2)} MHz` }),
    wait: range("Wait between the pulses", [0.5, 4, 0.1], 2, { text: (v) => `${v.toFixed(1)} µs`, off: (p) => p.mode !== "ramsey" }),
  },
  clock: { unit: "µs", step: 0.1, pace: () => 0.45 },
  still: (p) => (byHand(p) ? 0 : 0.6 * sequence(p.mode, { ...p, window: BLOCH.window }).total),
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
  tell: ({ v, p1, time }, { mode }) => ({
    story: STORIES[mode],
    key: KEYS[mode],
    figure: [percent(p1), "chance of finding state 1"],
    rows: [
      ["Phase between the two states", flat(v) < POLE ? "none at a pole" : `${Math.round(((Math.atan2(v[1], v[0]) * 180) / Math.PI + 360) % 360)}°`],
      ["Time in the pulse sequence", `${time.toFixed(2)} µs`],
    ],
  }),
  notes: [
    ["The model", "An ideal qubit in the frame that turns with the drive, so nothing here decoheres. Every step is an exact rotation."],
    ["Units", "Frequencies are ordinary ones, not angular, and a microsecond takes about 2.2 seconds."],
    ["The dots", "Dots in the Ramsey chart are simulated measurements: 100 random outcomes each, drawn from the computed probability."],
  ],
});

/** The ball itself, shaded for one view: hue is the angle round the equator, which is the phase between the two states. */
function ball(size, { right, up, back }, theme) {
  const light = [-0.4, 0.62, 0.67];
  const dark = theme.name === "dark";
  const encode = (v) => 255 * (v <= 0.0031308 ? 12.92 * v : 1.055 * Math.min(v, 1) ** (1 / 2.4) - 0.055);
  const paper = dark ? 0 : 255;
  return (out) => {
    for (let j = 0, q = 0; j < size; j++) {
      for (let i = 0; i < size; i++, q += 4) {
        out[q] = out[q + 1] = out[q + 2] = paper;
        out[q + 3] = 255;
        const a = (2 * i + 1) / size - 1;
        const b = 1 - (2 * j + 1) / size;
        const r2 = a * a + b * b;
        if (r2 >= 1) continue;
        const d = Math.sqrt(1 - r2);
        const n = [0, 1, 2].map((k) => a * right[k] + b * up[k] + d * back[k]);
        const round = n[0] * n[0] + n[1] * n[1]; // sin²θ: a pole has no phase, so it has no colour
        const lit = Math.max(a * light[0] + b * light[1] + d * light[2], 0);
        const edge = Math.min(1, (1 - Math.sqrt(r2)) * size * 0.5);
        phaseColour(n[0], n[1]).forEach((v, k) => {
          const colour = v * round + 0.5 * (1 - round);
          const shade = dark ? (0.05 + 0.16 * lit + 0.34 * (1 - d) ** 2) * colour : 1 - (0.16 + 0.3 * (1 - lit) + 0.3 * (1 - d) ** 2) * (1 - 0.8 * colour);
          out[q + k] = paper + (encode(shade) - paper) * edge;
        });
      }
    }
  };
}

function draw(c, state) {
  const { frame: { v, trail, on, held }, params, angle: { yaw, pitch }, theme, w, h, keep, room } = state;
  c.textBaseline = "middle";
  const [cy, sy, cp, sp] = [Math.cos(yaw), Math.sin(yaw), Math.cos(pitch), Math.sin(pitch)];
  const frame = { right: [cy, sy, 0], up: [-sy * sp, cy * sp, cp], back: [sy * cp, -cy * cp, sp] };
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  // Buttons run under the ball, on a narrow screen in more than one row.
  const [share, middle] = !room ? [0.42, 0.5] : w >= 620 ? [0.37, 0.475] : byHand(params) ? [0.26, 0.33] : [0.33, 0.43];
  const radius = Math.min(w * 0.36, h * share);
  const [x0, y0] = [w / 2, h * middle];
  const put = (p) => [x0 + radius * dot(p, frame.right), y0 - radius * dot(p, frame.up)];
  const near = (p) => dot(p, frame.back) >= 0;

  const size = Math.round(Math.min(2 * radius, 300));
  pixels(c, { width: size, height: size, at: [x0 - radius, y0 - radius, 2 * radius, 2 * radius], keep, key: [yaw, pitch, size, theme.name].join(), fill: ball(size, frame, theme) });

  // Circles: the far half faint, the near half clear.
  const circle = (f) => {
    let side = near(f(0));
    let points = [put(f(0))];
    for (let i = 1; i <= 96; i++) {
      const p = f((i * Math.PI) / 48);
      points.push(put(p));
      if (near(p) !== side || i === 96) {
        polyline(c, points, theme.veil(side ? 0.32 : 0.1), 1);
        points = [put(p)];
        side = near(p);
      }
    }
  };
  circle((a) => [Math.cos(a), Math.sin(a), 0]);
  circle((a) => [Math.cos(a), 0, Math.sin(a)]);
  circle((a) => [0, Math.cos(a), Math.sin(a)]);
  c.textAlign = "center";
  c.font = `17px ${SERIF}`;
  for (const [text, p, gap] of [["|0⟩", [0, 0, 1], 1.13], ["|1⟩", [0, 0, -1], 1.13], ["x", [1, 0, 0], 1.16], ["y", [0, 1, 0], 1.16]]) {
    c.fillStyle = near(p) ? theme.ink : theme.bar;
    c.fillText(text, ...put(p.map((q) => q * gap)));
  }

  // The axis the state turns about, which tilts while the drive is on.
  const omega = on ? params.rabi : 0;
  const speed = Math.hypot(omega, params.detuning);
  if (speed > 0) {
    const phase = held ?? 0;
    const axis = [omega * Math.cos(phase), omega * Math.sin(phase), params.detuning].map((q) => q / speed);
    polyline(c, [put(axis.map((q) => -q)), put(axis)], theme.veil(0.5), 1.5, [6, 6]);
  }
  for (let i = 1; i < trail.length; i++) {
    const [a, b] = [trail[i - 1], trail[i]];
    c.globalAlpha = (near(b) ? 1 : 0.35) * (1 - (trail.length - i) / BLOCH.trail) ** 1.5;
    polyline(c, [put(a), put(b)], css(phaseColour(b[0], b[1])), b[3] ? 3 : 2);
  }
  c.globalAlpha = 1;
  const tip = put(v);
  polyline(c, [[x0, y0], tip], theme.strong, 3);
  disc(c, ...tip, 9, flat(v) < POLE ? theme.strong : css(phaseColour(v[0], v[1])), theme.strong, 2);
}

function chart(c, { frame: { time, history, dots }, params, theme, w, h }) {
  const y = (p) => h - 3 - p * (h - 8);
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  const curve = (f) => Array.from({ length: 401 }, (_, i) => [(i / 400) * w, y(f(i / 400))]);
  if (params.mode === "ramsey") {
    const x = (d) => ((d + SPAN) / (2 * SPAN)) * w;
    for (const [d, p] of dots) disc(c, x(d), y(p), 3, theme.bar);
    polyline(c, curve((s) => ramseyCurve(params, (2 * s - 1) * SPAN)), theme.strong, 2);
    polyline(c, [[x(params.detuning), 0], [x(params.detuning), h]], theme.veil(0.45), 1);
    return;
  }
  const from = byHand(params) ? Math.max(0, time - BLOCH.window) : 0;
  if (!byHand(params)) polyline(c, curve((s) => rabiCurve(params, s * BLOCH.window)), theme.soft, 1.5);
  polyline(c, history.filter(([t]) => t >= from).map(([t, p]) => [((t - from) / BLOCH.window) * w, y(p)]), theme.strong, byHand(params) ? 2 : 3.5);
}
