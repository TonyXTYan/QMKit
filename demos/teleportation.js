// A qubit's state is sent from Alice to Bob with half a pair each and two bits, run after run. What Bob holds at every moment is worked out
// from the state of all three qubits; only Alice's answers and the check at the end are chance.

import * as qm from "../js/qmkit.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, count, disc, glow, percent, polyline } from "./kit/draw.js";
import { Globe } from "./kit/globe.js";
import { canvas } from "./kit/pictures.js";

export const SHOWN = 6; // seconds that a drawn run takes
/** The steps of a drawn run, as shares of it. */
export const STEPS = { ask: 0.2, send: 0.34, turn: 0.64, there: 0.8 };
const AXES = [null, [0, 0, 1], [1, 0, 0], [0, 1, 0]]; // what Bob turns about after each answer
export const BITS = ["00", "01", "10", "11"];
const CLASSICAL = 2 / 3;

export const arrowOf = ({ tilt, turn }) => {
  const [a, b] = [(tilt * Math.PI) / 180, (turn * Math.PI) / 180];
  return [Math.sin(a) * Math.cos(b), Math.sin(a) * Math.sin(b), Math.cos(a)];
};
/** `v` turned by `angle` about the unit vector `k`. */
const turned = (v, k, angle) => {
  const [c, s] = [Math.cos(angle), Math.sin(angle)];
  const along = (1 - c) * (k[0] * v[0] + k[1] * v[1] + k[2] * v[2]);
  return [v[0] * c + (k[1] * v[2] - k[2] * v[1]) * s + k[0] * along, v[1] * c + (k[2] * v[0] - k[0] * v[2]) * s + k[1] * along, v[2] * c + (k[0] * v[1] - k[1] * v[0]) * s + k[2] * along];
};

/** How well a state arrives. Half turns that are out by `slip` matter in three runs of four, and come to the same for every state. */
export const arrives = (quality, slip = 0) => (slip ? (1 + (quality * (1 + Math.cos(slip))) / 2) / 2 : qm.teleport.fidelity(quality));

export class Teleporting {
  t = 0;
  n = 0; // runs drawn, one ahead of those that are over
  passed = 0;
  answers = [0, 0, 0, 0];
  results = {}; // quality and what Bob does → runs, and how many arrived
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.#take(params);
    this.#run();
  }
  #take(params) {
    this.params = params;
    this.v = arrowOf(params);
    this.arrows = qm.teleport.arrows(this.v, { quality: params.quality / 100 });
    this.slip = (params.slip * Math.PI) / 180;
    this.every = Math.max(1, Math.round(params.rate * SHOWN));
  }
  /** Another state, pair or pace: the count starts afresh, and the chart keeps what other pairs gave. */
  set(params, changed) {
    const count = changed.some((k) => k !== "rate");
    this.#take(params);
    if (count) {
      this.passed = 0;
      this.answers = [0, 0, 0, 0];
      this.from = this.n - 1;
      const { answer } = this.now;
      this.now = this.#check(answer);
    }
    return true;
  }
  /** Bob's qubit is measured along the arrow that was sent. Does it come out as that state would? */
  #check(answer) {
    const { arrows, params, v, slip } = this;
    const held = params.bits !== "use" ? arrows[answer]
      : slip && AXES[answer] ? turned(arrows[answer], AXES[answer], Math.PI + slip) : qm.teleport.fix(arrows[answer], answer);
    const chance = (1 + held[0] * v[0] + held[1] * v[1] + held[2] * v[2]) / 2;
    return { answer, passed: this.random() < chance };
  }
  #run() {
    this.now = this.#check(Math.floor(this.random() * 4));
    this.n++;
    if (this.shown === undefined || (this.n - 1) % this.every === 0) this.shown = this.now.answer;
  }
  advance(by) {
    this.t += by;
    while (this.n <= Math.floor(this.t + 1e-9)) {
      const { answer, passed } = this.now;
      this.answers[answer]++;
      this.passed += passed;
      const { quality, bits, slip } = this.params;
      const it = (this.results[`${quality} ${bits} ${slip}`] ??= { quality: quality / 100, bits, slip, runs: 0, passed: 0 });
      it.runs++;
      it.passed += passed;
      this.#run();
    }
  }
  frame() {
    const { t, n, from = 0, every, shown, v, arrows, answers, passed, params, results } = this;
    const runs = n - 1 - from;
    const s = (t / every) % 1;
    const told = params.bits === "use";
    const axis = AXES[shown];
    const spun = s <= STEPS.turn ? 0 : Math.min(1, (s - STEPS.turn) / (STEPS.there - STEPS.turn));
    const quality = params.quality / 100;
    const mean = (passed + 1) / (runs + 2);
    return {
      s, answer: s >= STEPS.ask ? shown : null, v, arrows, runs, answers: answers.slice(), share: runs > 0 ? passed / runs : null, error: Math.sqrt((mean * (1 - mean)) / (runs + 3)),
      held: told && s >= STEPS.turn ? (axis ? turned(arrows[shown], axis, (Math.PI + this.slip) * spun * spun * (3 - 2 * spun)) : arrows[shown]) : null,
      expected: told ? arrives(quality, this.slip) : 0.5, quality,
      results: Object.values(results).filter((r) => r.bits === params.bits && (params.bits === "ignore" || r.slip === params.slip) && r.runs >= 20).map(({ quality, runs, passed }) => {
        const p = (passed + 1) / (runs + 2);
        return { quality, value: passed / runs, error: Math.sqrt((p * (1 - p)) / (runs + 3)) };
      }),
    };
  }
}

/** One run, step by step. What Bob ends up with is only as good as the pair: his arrow has the direction of Alice's and `quality` of its length. */
function slowly(s, answer, quality, slip) {
  const whole = quality > 0.995;
  if (s < STEPS.ask) {
    // White noise leaves a pair entangled only while more than a third of its correlation is left.
    const pair = whole ? "an entangled pair" : quality > 1 / 3 ? "a worn pair, which is still entangled" : quality ? "a pair too worn to be entangled" : "a pair that is nothing but noise";
    return `Alice has a qubit in a state that she does not know. She and Bob each hold half of ${pair}, and neither half has an arrow of its own.`;
  }
  if (s < STEPS.send) {
    return `Alice measures her qubit together with her half of the pair. Her arrow is gone: a quantum state can be moved, but never copied. ${
      whole ? "Bob's qubit is now one of four arrows." : quality ? "Bob's qubit is now one of four arrows, all of them shorter than hers was." : "Nothing of it has reached Bob's qubit, which still has no arrow."}`;
  }
  if (s < STEPS.turn) {
    return `Her answer is one of four, so two bits hold it: ${BITS[answer]}. They travel to Bob like any message, no faster than light. ${
      quality ? "Until then he cannot tell his four arrows apart." : "This time there is nothing for them to put right."}`;
  }
  const does = answer === 0 ? "so Bob does nothing" : `so Bob gives his qubit half a turn about ${"zxy"[answer - 1]}`;
  if (slip && answer && quality) return `The bits say ${BITS[answer]}, ${does}. But it is out by ${Math.abs(slip)}°, so ${whole ? "" : "besides being shorter "}his arrow ends up beside the one that Alice had.`;
  const has = whole ? (answer === 0 ? "His arrow is already the one that Alice had." : "Now it is the state that Alice had.")
    : quality ? `His arrow ${answer === 0 ? "already points" : "now points"} as Alice's did, but it has only ${Math.round(100 * quality)}% of the length. The noise of the pair stays in it.`
      : "It makes no difference. His qubit has no arrow, and the check is a coin toss.";
  return `The bits say ${BITS[answer]}, ${does}. ${has}`;
}

export default define({
  name: "teleportation",
  title: "Teleportation",
  thumb: { from: 0, to: 1, seconds: 7, hold: 0.6, width: 640 },
  line: "Send an unknown quantum state across with one shared pair and two bits.",
  params: {
    tilt: range("Tilt of Alice's arrow", [0, 180, 5], 60, { text: (v) => `${Math.round(v)}°` }),
    turn: range("Its phase", [0, 355, 5], 130, { text: (v) => `${Math.round(v)}°` }),
    quality: range("Quality of the shared pair", [0, 100, 1], 100, { text: (v) => `${Math.round(v)}%` }),
    bits: choice("When the two bits arrive", [["use", "Bob does what they say"], ["ignore", "Bob never hears them"]], "use"),
    rate: choice("Runs each second", [[1 / SHOWN, "One at a time"], [50, "50"], [2000, "2,000"]], 1 / SHOWN),
    slip: range("Bob's half turns are out by", [-90, 90, 1], 0, {
      advanced: true, exact: true, unit: "°", text: (v) => `${+v.toFixed(1)}°`.replace("-", "−"), off: ({ bits }) => bits === "ignore", note: "He turns his qubit by half a turn and this much more, for three of Alice's four answers.",
    }),
  },
  presets: { "A worn-out pair": { quality: 33, rate: 2000 }, "Cut the line": { bits: "ignore", rate: 2000 } },
  clock: { unit: "runs", step: 0.1, pace: (p) => p.rate },
  still: 60.72,
  simulate: (p, more) => new Teleporting(p, more),
  readings: ({ runs, share, error, expected, quality }) => ({ runs, share, error, expected, quality }),

  pictures: {
    stage: canvas(draw, {
      home: () => ({ yaw: 2.6, pitch: 0.3 }),
      low: -1.2,
      high: 1.2,
      label: "Two balls. On the left Alice's qubit as an arrow, on the right Bob's. A shared pair links them, and two bits travel along a wire. At the end Bob's arrow points as Alice's did. Arrow keys turn both.",
    }),
    chart: canvas(chart, { label: "How well the state arrives, against the quality of the pair, with the best that works without a pair" }),
  },

  words: [STORY, "Nothing travels but the two bits, and they say nothing about the state: all four answers are equally likely whatever Alice sends. Until they arrive Bob's qubit is pure chance to him, so this is never faster than light."],
  tell: ({ s, answer, runs, share, error, expected, answers, quality }, p) => {
    const slow = p.rate < 1;
    return {
      story: p.bits === "ignore"
        ? `${quality ? "Without the two bits Bob has one of four arrows and no way to know which. Over many runs they cancel out." : "Nothing is left of the link between the pair, and the two bits never arrive."} Whatever he measures, he gets a coin toss, and Alice's state has not reached him.`
        : !slow
          ? quality < 1 / 3 + 0.005
            ? "This pair is so worn that Alice might as well measure her qubit and phone Bob the result. A pair has to be better than this to be of any use."
            : quality < 0.995
              ? "A worn pair makes Bob's arrow shorter than Alice's was. Some runs then fail the check, and more often the worse the pair is."
              : p.slip ? "The pair is perfect, but Bob's half turns are not, so his arrow often ends up beside the one that Alice had. Some runs then fail the check."
              : "With a perfect pair the state arrives every time. Each run is checked by measuring Bob's qubit along the arrow that Alice sent."
          : slowly(s, answer, quality, p.slip),
      figure: [share === null ? "–" : percent(share), share === null ? "of runs pass the check, once the first ends" : `of runs pass the check, ± ${(100 * error).toFixed(1)}%`],
      key: "Line: expected. Dots: runs so far, for each pair that was tried. Dashed: two thirds, the best on average with no pair at all.",
      rows: [
        ["Expected", percent(expected)],
        ["Alice's answers 00, 01, 10, 11", runs ? answers.map((a) => `${Math.round((100 * a) / runs)}%`).join(", ") : "–"],
        ["Length of Bob's arrow before the bits", "0"],
        ["and after", p.bits === "use" ? quality.toFixed(2) : "0"],
        ["Runs", count(runs)],
      ],
    };
  },
  notes: [
    ["The steps", "The pair starts as (|00⟩ + |11⟩)/√2. Alice's measurement asks which of the four entangled states of this kind her two qubits are in. Each answer leaves Bob's qubit turned by nothing, or by half a turn about z, x or y. Bennett and others proposed it in 1993 (Physical Review Letters 70, 1895)."],
    ["The pair", "Its quality is the share of its correlation that is left after white noise. Bob's arrow then has that share of its length, and the state arrives with a fidelity of (1 + quality)/2. Measuring the qubit and telling Bob the result reaches 2/3 on average over all states, so a pair helps only above a quality of 1/3."],
    ["The check", "Each run ends with Bob's qubit measured along the arrow that was sent, and each outcome is drawn from the quantum probability. Alice's answers are drawn with equal chance, as the state of the three qubits has it. The gates and the measurement are perfect, unless you put Bob's half turns out in the advanced settings: by an angle δ, his arrow keeps on average (1 + cos δ)/2 of what it had along Alice's."],
  ],
});

function draw(c, { frame, params, angle, theme, w, h, keep, room }) {
  const { s, answer, v, arrows, held } = frame;
  const fast = params.rate > 1;
  const small = w < 620;
  const stacked = w < 0.95 * h;
  const bottom = h - room;
  const radius = stacked ? Math.min(w * 0.27, bottom * 0.16) : Math.min(w * 0.17, bottom * 0.34, 210);
  const [ax, ay] = stacked ? [w * 0.5, bottom * 0.07 + 24 + radius] : [Math.max(w * 0.2, radius * 1.25), bottom * 0.52];
  const [bx, by] = stacked ? [w * 0.5, bottom - 24 - radius * 1.12] : [w - ax, ay];
  const size = small ? 15 : 17;
  c.textBaseline = "middle";
  for (const [name, x, y, part] of [["Alice", ax, ay, "alice"], ["Bob", bx, by, "bob"]]) {
    const ball = new Globe(angle, [x, y], radius);
    ball.skin(c, { theme, keep: (keep[part] ??= {}) });
    ball.circles(c, theme);
    ball.letters(c, theme, [["|0⟩", [0, 0, 1], 1.14], ["|1⟩", [0, 0, -1], 1.14]], size);
    c.font = `${small ? 13 : 15}px ${SANS}`;
    c.fillStyle = theme.soft;
    c.textAlign = "left";
    if (stacked) c.fillText(name, 14, y);
    else {
      c.textAlign = "center";
      c.fillText(name, x, y - radius * 1.14 - 26);
    }
    if (part === "alice") {
      if (answer === null) ball.arrow(c, theme, v, { tip: small ? 7 : 9 });
      else { // where it was
        const fade = Math.max(0, 1 - (s - STEPS.ask) / 0.06);
        if (fade > 0) ball.arrow(c, theme, v, { strength: fade, tip: small ? 7 : 9 });
        disc(c, x, y, 4, theme.soft);
      }
    } else if (held) ball.arrow(c, theme, held, { tip: small ? 7 : 9 });
    else if (answer !== null) {
      const come = Math.min(1, (s - STEPS.ask) / 0.05);
      for (const a of arrows) ball.arrow(c, theme, a, { strength: 0.5 * come, tip: small ? 5 : 6, width: 2 });
      disc(c, x, y, 4, theme.strong);
    } else disc(c, x, y, small ? 5 : 6, theme.strong);
  }

  // The pair that they share, while it lasts, and the wire for the bits.
  const gap = radius * 1.32;
  const ends = stacked ? [[ax, ay + gap], [bx, by - gap]] : [[ax + gap, ay], [bx - gap, by]];
  const at = (u, off) => [ends[0][0] + u * (ends[1][0] - ends[0][0]) + (stacked ? off : 0), ends[0][1] + u * (ends[1][1] - ends[0][1]) + (stacked ? 0 : off)];
  const pair = (stacked ? -0.16 * w : -0.16 * bottom);
  const wire = -pair * 0.8;
  c.font = `13px ${SANS}`;
  const linked = Math.max(0, 1 - Math.max(0, s - STEPS.ask) / 0.05) * (0.25 + 0.75 * frame.quality);
  const wave = Array.from({ length: 81 }, (_, i) => at(i / 80, pair + (small ? 5 : 8) * Math.sin((i / 80) * 10 * Math.PI) * Math.sin((Math.PI * i) / 80)));
  if (linked > 0) {
    polyline(c, wave, theme.veil(0.85 * linked), 2);
    for (const u of [0, 1]) glow(c, ...at(u, pair), small ? 10 : 16, theme);
  }
  const word = (text, off, side) => {
    c.fillStyle = theme.soft;
    c.textAlign = stacked ? (side < 0 ? "right" : "left") : "center";
    c.fillText(text, ...(stacked ? [ends[0][0] + off + side * 24, (ends[0][1] + ends[1][1]) / 2] : [w / 2, ay + off + side * 24]));
  };
  if (linked > 0.05) word(small ? "pair" : "one shared pair", pair, -1);
  const cut = params.bits === "ignore";
  polyline(c, [at(0, wire), at(cut ? 0.55 : 1, wire)], theme.rule, 1.5);
  if (cut) polyline(c, [at(0.7, wire), at(1, wire)], theme.rule, 1.5);
  word(cut ? "wire cut" : small ? "two bits" : "two ordinary bits", wire, 1);
  if (answer !== null && !fast && s < STEPS.turn + 0.02) {
    const u = Math.min(Math.max((s - STEPS.send) / (STEPS.turn - STEPS.send), 0), cut ? 0.5 : 1);
    const [x, y] = at(u, wire);
    const half = small ? 13 : 17;
    c.fillStyle = theme.paper;
    c.fillRect(x - half, y - half * 0.75, 2 * half, 1.5 * half);
    c.strokeStyle = theme.strong;
    c.lineWidth = 1.5;
    c.strokeRect(x - half, y - half * 0.75, 2 * half, 1.5 * half);
    c.fillStyle = theme.ink;
    c.textAlign = "center";
    c.fillText(BITS[answer], x, y + 0.5);
  }
}

function chart(c, { frame: { results, quality }, params, w, h, theme }) {
  const [x, y] = [(q) => 6 + q * (w - 12), (f) => h - 6 - ((f - 0.4) / 0.62) * (h - 12)];
  polyline(c, [[0, y(0.4) + 5], [w, y(0.4) + 5]], theme.rule, 1);
  polyline(c, [[0, y(CLASSICAL)], [w, y(CLASSICAL)]], theme.soft, 1.5, [5, 5]);
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.fillText("no pair needed", 4, y(CLASSICAL) - 6);
  c.textAlign = "right";
  c.fillText("a perfect pair", w - 4, h - 10);
  const line = (q) => (params.bits === "use" ? arrives(q, (params.slip * Math.PI) / 180) : 0.5);
  polyline(c, [[x(0), y(line(0))], [x(1), y(line(1))]], theme.strong, 1.5);
  polyline(c, [[x(quality), 0], [x(quality), h]], theme.line, 1);
  for (const r of results) {
    polyline(c, [[x(r.quality), y(Math.min(r.value + r.error, 1.02))], [x(r.quality), y(Math.max(r.value - r.error, 0.4))]], theme.strong, 1.5);
    disc(c, x(r.quality), y(Math.max(r.value, 0.4)), 4, theme.strong);
  }
}
