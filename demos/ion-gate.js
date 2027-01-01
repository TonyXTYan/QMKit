// Two trapped ions become entangled through the motion they share. Light pushes the parts of their state round loops in phase space; when
// the loops close, the motion is as it was, and only the phase that the area gave is left. That phase is the colour.

import { qm } from "./kit/qm.js";
import { css, phaseColour } from "./kit/colour.js";
import { STORY, define, range } from "./kit/define.js";
import { SANS, SERIF, disc, percent, polyline, signed } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";

const COUPLING = 5; // kHz, so that a gate of one loop takes 100 µs
const TREMBLE = 9; // swings of the drawn ions in a gate; real ones make a hundred and more
const SPAN = 4; // kHz either way
const EDGE = 2.3; // spreads from the middle of a patch to where it has faded out

const LEAST = 1e-6; // kHz: without any detuning the loop would be a straight line that never comes back, and this is as good as one

/** The gate with these settings, and the time that its light is on: always the one that would be right without the error. */
export function gateFor({ loops, off: set, warm, heating, strength = COUPLING }, error = set) {
  const coupling = 2 * Math.PI * 1e-3 * strength; // radians a microsecond
  const { detuning, time } = qm.ions.design({ coupling, loops: Math.max(1, Math.round(loops)) });
  const off = detuning + 2 * Math.PI * error * 1e-3;
  const least = 2 * Math.PI * LEAST * 1e-3;
  return { gate: qm.ions.gate({ coupling, detuning: Math.abs(off) < least ? least : off, nbar: warm, heating: heating * 1e-6 }), time };
}

export class IonGate {
  t = 0;
  constructor(params) {
    this.set(params);
  }
  set(params) {
    const { gate, time } = gateFor(params);
    Object.assign(this, { gate, end: time, spread: Math.sqrt(params.warm + 0.5) / Math.SQRT2 });
    const n = 160;
    this.curves = Array.from({ length: n + 1 }, (_, i) => {
      const { both0, odd, both1 } = gate.populations((i * time) / n);
      return [i / n, both0, both1, odd];
    });
    this.t = Math.min(this.t, time);
    return true;
  }
  advance(by) {
    this.t = Math.min(this.t + by, this.end);
  }
  seek(t) {
    this.t = Math.min(t, this.end);
  }
  frame() {
    const { gate, t, end, curves, spread } = this;
    const a = gate.displacement(t);
    const points = Math.max(2, Math.ceil((t / gate.loopTime) * 72));
    const path = Array.from({ length: points + 1 }, (_, i) => gate.displacement((i * t) / points)).map((z) => [z.re, z.im]);
    return {
      s: t / end, end, alpha: [a.re, a.im], path, phase: gate.phase(t), radius: gate.radius, spread, curves,
      ...gate.populations(t), fidelity: gate.fidelity(t), last: gate.fidelity(end), apart: Math.hypot(a.re, a.im),
    };
  }
}

export default define({
  name: "ion-gate",
  title: "Trapped-ion gate",
  line: "Two ions share a wobble, trace a loop with it and come out entangled.",
  thumb: { from: 0, to: (p, end) => end, seconds: 6, hold: 1, width: 560 },
  params: {
    loops: range("Loops", [1, 5, 1], 1, { note: "How often the motion goes round before the light goes off. More loops are smaller and take longer in all: one takes 100 µs, and four take 200 µs and are half as wide." }),
    off: range("Error in the detuning", [-SPAN, SPAN, 0.1], 0, { text: (v) => `${signed(v, 1)} kHz`, note: "How far the light is from the frequency at which the loop closes just in time. With 1 kHz too much one loop stays a little open, and the match at the end falls from 100% to 95%." }),
    warm: range("Motion at the start", [0, 10, 0.5], 0, { text: (v) => (v ? `${v.toFixed(1)} quanta` : "none") }),
    heating: range("Heating by stray fields", [0, 3000, 100], 0, { text: (v) => (v ? `${v} quanta/s` : "none") }),
    strength: range("Strength of the light's push", [1, 20, 0.5], COUPLING, { advanced: true, text: (v) => `${v.toFixed(1)} kHz`, note: "A stronger push makes a faster gate, which minds an error in the detuning less." }),
  },
  presets: {
    "Just right": { loops: 1, off: 0, warm: 0, heating: 0 },
    "Warm, but closed": { loops: 1, off: 0, warm: 6, heating: 0 },
    "Warm and not closed": { loops: 1, off: 1.5, warm: 6, heating: 0 },
    "Three loops": { loops: 3, off: 0, warm: 0, heating: 0 },
  },
  clock: { unit: "µs", rest: 2.5, step: 5, pace: (p, run) => (run?.end ?? 100) / 8 },
  still: (p) => 0.62 * gateFor(p).time,
  scrub: { step: 0.5, text: (t) => `${t.toFixed(0)} µs` },
  simulate: (params) => new IonGate(params),
  readings: ({ both0, both1, odd, fidelity, last, phase }) => ({ both0, both1, odd, fidelity, last, phase }),
  pictures: {
    stage: canvas(draw, {
      label: "Two ions side by side, and under them phase space. Two patches leave the middle in opposite directions, run round a loop each and come back, while their colour changes. To the right, the chances to find both ions in 0 or both in 1, which meet at a half.",
    }),
    chart: canvas(chart, { label: "How good the gate is at its end, against the error in the detuning" }),
  },
  words: [
    "Two ions repel each other, so they move as one. Light that depends on their spins pushes them: one way if both point along +x, the other way if both point along −x, and not at all if they differ. Both ions start in 0, and that is all three at once, in superposition.",
    STORY,
  ],
  tell: ({ s, both0, both1, odd, phase, fidelity, last, apart }, p) => {
    const ended = s > 0.999;
    const closed = apart < 0.03;
    return {
      story: !ended
        ? s < 0.02
          ? "Both ions start in 0. No spin has a partner yet."
          : "The pushed parts run round their loops, and their colour shows the phase that they pick up on the way. As long as they are apart, the motion knows which way the spins point, and that spoils the entanglement."
        : last > 0.999
          ? `The loop${p.loops > 1 ? "s are" : " is"} closed. The motion has forgotten everything, and only the phase is left: a quarter turn. The ions are now either both 0 or both 1, and neither is until someone looks.`
          : !closed && p.warm > 2
            ? "The loop did not close, and the ions were warm. The warmer they start, the finer the detail that the motion keeps about the spins, so a small gap costs a lot."
            : !closed
              ? "The loop did not close. The motion still holds a little of what the spins did, and the phase is off as well."
              : p.heating
                ? "The loop closed, but stray fields kicked the ions while they were out on it, so the phase is no longer sure. Smaller loops, and more of them, suffer less from each kick."
                : "The loops closed, but not with the right phase.",
      figure: [percent(fidelity), "match with the fully entangled pair"],
      key: "That match at the end of the gate, against the error in the detuning. Dashed: the same gate with cold ions and no stray fields.",
      rows: [
        ["Both in 0", percent(both0)],
        ["Both in 1", percent(both1)],
        ["One in each", percent(odd)],
        ["Phase from the loops", `${((phase * 180) / Math.PI).toFixed(0)}°, and 90° is wanted`],
        ["Match at the end of the gate", percent(last)],
        ["Surely entangled now", fidelity > 0.5 + 1e-6 ? "yes, being above 50%" : "not shown, being 50% or less"],
      ],
    };
  },
  leavesOut: "Only one shared motion is here. A real string of ions has several, and the light touches them all. Light that the ions scatter is left out, and so is the small change of the push with the motion itself.",
  notes: [
    ["The model", "The gate of Sørensen and Mølmer (Physical Review Letters 82, 1971, 1999; Physical Review A 62, 022311, 2000), for one shared mode and ions that stay small compared with the light's wavelength, solved in closed form. With the usual coupling of 5 kHz one loop takes 100 µs, and more loops take longer. The light goes off at the time that would be right without the error."],
    ["Warm ions", "The loop is the same wherever the motion starts, so a warm start does no harm to a loop that closes. In a real trap it does some, because the push itself depends a little on the motion. That is left out here. Heating is another matter: kicks during the gate cost about the rate times the time over twice the number of loops."],
    ["The picture", "A patch is where the shared motion may be found, in position across and momentum up, seen from a frame that turns with the trap. The filled loop has the colour of its phase, which starts at the colour of the patch that stays put. The ions above are drawn out of scale and slowed down, with a ghost for each of the three parts."],
  ],
});

// --- the pictures ----------------------------------------------------------------------------------------------------------------------------------
const thin = (colour, a) => colour.replace(")", ` / ${a.toFixed(3)})`);

function draw(c, state) {
  const { w, h, room, frame } = state;
  const small = w < 620;
  const stacked = w < 1.15 * (h - room);
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - room;
  const hue = css(phaseColour(Math.cos(frame.phase), Math.sin(frame.phase)));
  const still = css(phaseColour(1, 0));
  const parts = [[0, still, 0.5], [1, hue, 0.25], [-1, hue, 0.25]];
  if (stacked) {
    pair(c, state, { x: 0, y: 0, w, h: 0.17 * bottom }, parts);
    loop(c, state, { x: gutter, y: 0.17 * bottom, w: w - 2 * gutter, h: 0.46 * bottom }, parts);
    curves(c, state, { x: gutter + 34, y: 0.68 * bottom, w: w - 2 * gutter - 34 - 34, h: 0.32 * bottom - 28 });
    return;
  }
  const wide = 0.54 * w;
  pair(c, state, { x: 0, y: 0, w: wide, h: 0.24 * bottom }, parts);
  loop(c, state, { x: gutter, y: 0.22 * bottom, w: wide - gutter, h: 0.78 * bottom - 8 }, parts);
  curves(c, state, { x: wide + 70, y: 44, w: w - wide - 70 - gutter - 40, h: bottom - 44 - 36 });
}

/** The ions themselves: one glow for each part of the state. */
function pair(c, { frame, theme }, box, parts) {
  const { alpha, s } = frame;
  const middle = box.y + 0.56 * box.h;
  const r = Math.min(0.2 * box.h, 17);
  const gap = Math.min(0.17 * box.w, 88);
  const swing = Math.min(0.28 * gap, 26);
  const turn = 2 * Math.PI * TREMBLE * s;
  const by = swing * (alpha[0] * Math.cos(turn) + alpha[1] * Math.sin(turn));
  const x0 = box.x + box.w / 2;
  polyline(c, [[x0 - 2.4 * gap, middle], [x0 + 2.4 * gap, middle]], theme.line, 1);
  for (const side of [-1, 1]) {
    for (const [m, colour, weight] of parts) {
      const x = x0 + side * gap + m * by;
      const g = c.createRadialGradient(x, middle, 0, x, middle, 2.3 * r);
      g.addColorStop(0, thin(colour, 0.35 + weight));
      g.addColorStop(0.3, thin(colour, 0.2 + 0.7 * weight));
      g.addColorStop(1, thin(colour, 0));
      c.fillStyle = g;
      c.fillRect(x - 2.3 * r, middle - 2.3 * r, 4.6 * r, 4.6 * r);
    }
    for (const [m, , weight] of parts) disc(c, x0 + side * gap + m * by, middle, 0.36 * r, theme.veil(0.2 + weight));
  }
}

function loop(c, { frame, theme }, box, parts) {
  const { alpha, path, radius, spread, phase } = frame;
  const reach = 2 * radius + EDGE * spread;
  const [x0, y0] = [box.x + box.w / 2, box.y + box.h / 2];
  const scale = Math.min(box.w / 2 / reach, box.h / 2 / (radius + EDGE * spread));
  const put = (m, [a, b]) => [x0 + m * a * scale, y0 - m * b * scale];
  polyline(c, [[box.x, y0], [box.x + box.w, y0]], theme.line, 1);
  polyline(c, [[x0, box.y + 4], [x0, box.y + box.h - 4]], theme.line, 1);
  const colour = parts[1][1];
  // The area so far. Every loop lies on the last one, so more of them are more solid.
  for (const m of [1, -1]) {
    c.beginPath();
    path.forEach((p, i) => c[i ? "lineTo" : "moveTo"](...put(m, p)));
    c.closePath();
    c.fillStyle = thin(colour, Math.min(0.24 + 0.05 * Math.abs(phase), 0.45));
    c.fill();
  }
  for (const [m, tint, weight] of parts) {
    const [x, y] = put(m, alpha);
    const r = EDGE * spread * scale;
    const g = c.createRadialGradient(x, y, 0, x, y, r);
    const fade = (v) => (Math.exp(-((EDGE * v) ** 2) / 2) - Math.exp(-(EDGE ** 2) / 2)) / (1 - Math.exp(-(EDGE ** 2) / 2));
    for (const v of [0, 0.12, 0.25, 0.37, 0.5, 0.65, 0.8, 1]) g.addColorStop(v, thin(tint, (0.35 + weight) * fade(v)));
    c.fillStyle = g;
    c.fillRect(x - r, y - r, 2 * r, 2 * r);
  }
  for (const [m, tint] of parts) disc(c, ...put(m, alpha), spread * scale, null, thin(tint, 0.6), 1);
  for (const m of [1, -1]) polyline(c, path.map((p) => put(m, p)), colour, 2.5);
  for (const [m] of parts) disc(c, ...put(m, alpha), 4, theme.strong);
  c.font = `17px ${SERIF}`;
  c.fillStyle = theme.ink;
  c.textBaseline = "middle";
  c.textAlign = "center";
  const apart = Math.hypot(...alpha) * scale;
  if (apart > 34) {
    for (const [m, text] of [[1, "|++⟩"], [-1, "|−−⟩"]]) {
      const [x, y] = put(m, alpha);
      c.fillText(text, Math.min(Math.max(x + (m * alpha[0] >= 0 ? 28 : -28), box.x + 20), box.x + box.w - 20), y - 14);
    }
    c.fillStyle = theme.soft;
    c.fillText("|+−⟩, |−+⟩", x0, y0 + 20);
  }
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  c.fillText("position", box.x + box.w, y0 + 14);
  c.textAlign = "left";
  c.fillText("momentum", x0 + 8, box.y + 12);
}

function curves(c, { frame, theme }, box) {
  const { s, curves, end, both0, both1, odd } = frame;
  const [x, y] = [(v) => box.x + v * box.w, (v) => box.y + (1 - v) * box.h];
  c.font = `13px ${SANS}`;
  c.textBaseline = "middle";
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  for (const v of [0, 0.5, 1]) {
    c.fillText(`${100 * v}%`, box.x - 8, y(v));
    polyline(c, [[x(0), y(v)], [x(1), y(v)]], theme.line, 1);
  }
  c.textAlign = "left";
  c.fillText("Found in", box.x, box.y - 16);
  c.textAlign = "center";
  c.fillText(`${Math.round(s * end)} µs`, Math.min(Math.max(x(s), box.x + 20), x(1) - 10), box.y + box.h + 16);
  const now = [both0, both1, odd];
  [[1, theme.strong, 3, []], [2, theme.strong, 1.5, []], [3, theme.soft, 1.5, [5, 4]]].forEach(([k, style, width, dash], i) => {
    polyline(c, curves.map((p) => [x(p[0]), y(p[k])]), theme.line, 1);
    polyline(c, [...curves.filter((p) => p[0] < s).map((p) => [x(p[0]), y(p[k])]), [x(s), y(now[i])]], style, width, dash);
    disc(c, x(s), y(now[i]), i === 2 ? 3 : 4.5, i === 2 ? theme.soft : theme.strong);
  });
  // Names at the ends of the lines, kept from lying on each other.
  const names = [["00", 1, theme.ink], ["11", 2, theme.ink], ["01, 10", 3, theme.soft]].map(([text, k, style]) => ({ text, style, y: y(curves.at(-1)[k]) - (k === 1 ? 1 : 0) }));
  names.sort((a, b) => a.y - b.y);
  for (let i = 1; i < 3; i++) names[i].y = Math.max(names[i].y, names[i - 1].y + 16);
  c.textAlign = "left";
  for (const it of names) {
    c.fillStyle = it.style;
    c.fillText(it.text, x(1) + 8, it.y);
  }
}

function chart(c, { frame, params, w, h, theme }) {
  const [x, y] = [(v) => 5 + ((v + SPAN) / (2 * SPAN)) * (w - 10), (v) => h - 4 - v * (h - 10)];
  const curve = (p) => Array.from({ length: 121 }, (_, i) => -SPAN + (i * SPAN) / 60).map((v) => {
    const { gate, time } = gateFor(p, v);
    return [x(v), y(gate.fidelity(time))];
  });
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  polyline(c, [[0, y(0.5)], [w, y(0.5)]], theme.line, 1);
  if (params.warm || params.heating) polyline(c, curve({ ...params, warm: 0, heating: 0 }), theme.soft, 1.5, [5, 5]);
  polyline(c, curve(params), theme.strong, 2);
  disc(c, x(params.off), y(frame.last), 4.5, theme.strong);
}
