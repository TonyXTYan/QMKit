// A Bell test to stand in. A source sends pairs of spins to two analysers, one on each side, and each analyser has two settings that a hand
// can turn. The picture in the middle counts how the two ends agree, against what any story with answers carried along could reach.

import * as qm from "../js/qmkit.js";
import { range } from "../demos/kit/define.js";
import { SANS, SERIF, count } from "../demos/kit/draw.js";
import { ROOM } from "../demos/kit/style.js";
import { BELL, BellRun } from "../demos/parts/sim.js";
import { sign } from "./kit/board.js";
import { add, after, back, clamp, mixed, place, times, turnAbout, turned } from "./kit/math.js";
import { allowed, usual } from "./settings.js";

const SIDE = 0.76; // metres from the source to each analyser
const DIAL = 0.21;
const LOW = -0.13; // the line of flight hangs a little under the eyes, and the picture over it
export const HANDS = [["a", 0, 0.25], ["a′", 0, 0.155], ["b", 1, 0.25], ["b′", 1, 0.155]]; // name, side, and how long
const FLIGHT = 0.8; // seconds to fly from the source to an analyser
const REST = 0.7; // and to show what came of it
const PACE = { one: 1.3, many: 0.45 }; // seconds between two pairs that are drawn
const FEW = 20; // pairs before S is worth showing
const MANY = 400; // pairs a second that are counted without being drawn
const SETTINGS = {
  quality: range("Quality of the entanglement", [0, 100, 1], 100, { advanced: true, text: (v) => `${Math.round(v)}%`, note: "White noise in the pairs. Pairs with arrows do not have any." }),
  wrong: range("Answers read wrongly", [0, 20, 0.5], 0, { advanced: true, text: (v) => `${v}%`, note: "How often either analyser says + for −, or − for +." }),
  many: range("Pairs a second, many at once", [50, 5000, 50], MANY, { advanced: true, log: true, text: (v) => count(v) }),
};
const PICTURE = { at: [0, 0.37, -0.12], size: [0.96, 0.5] };
const { ink: INK, soft: SOFT, dim: DIM } = ROOM;
const WHITE = [0.95, 0.94, 0.97];
const GREY = [0.66, 0.65, 0.71];
const middle = (side) => [side ? SIDE : -SIDE, LOW, 0];
/** Up is 0°, and it grows clockwise as the viewer sees it, at both ends alike. */
const way = (degrees) => [Math.sin((degrees * Math.PI) / 180), Math.cos((degrees * Math.PI) / 180), 0];
const between = (p, q) => {
  const d = (((p - q) % 360) + 360) % 360;
  return Math.min(d, 360 - d);
};

export class Bell {
  size = [1.08, 0.66];
  lift = -0.02;
  board = [0, -0.62, 0.34];
  steady = true; // so that it is not turned by itself on a page: the angles are there to be read
  scale = 1;
  touched = false;
  #turn = [0, 0];
  constructor({ random = Math.random } = {}) {
    Object.assign(this, { random, angles: [...BELL.best], source: "quantum", many: false, t: 0, wait: 0.2, flying: [], landed: null, owed: 0, raw: {}, given: usual(SETTINGS) });
    this.again();
  }
  /** What was counted belongs to the settings it was counted at, so another setting starts from nothing. */
  again() {
    const { angles, source, random, given: { quality, wrong } } = this;
    this.run = new BellRun({ angles, source, visibility: quality / 100, wrong: wrong / 100 }, { random });
    this.seen = null;
    this.landed = null;
  }
  tune(values) {
    const was = this.given;
    this.given = allowed(SETTINGS, was, values);
    if (this.given.quality !== was.quality || this.given.wrong !== was.wrong) this.again();
  }
  /** What is left of the agreement of quantum pairs and of pairs with arrows. */
  get left() {
    const kept = (1 - this.given.wrong / 50) ** 2;
    return { quantum: (kept * this.given.quality) / 100, local: kept };
  }
  set(angles) {
    this.angles = angles;
    this.again();
  }
  load() {}
  bake() {}
  step(by, { head }) {
    this.head = head;
    if (!by) return;
    this.t += by;
    this.wait -= by;
    if (this.wait <= 0) {
      this.wait += this.many ? PACE.many : PACE.one;
      // A local story settles things here, at the source. A quantum pair leaves with nothing settled.
      this.flying.push({ age: 0, hidden: this.source === "local" ? 2 * Math.PI * this.random() : null });
    }
    for (const pair of this.flying) pair.age += by;
    if (this.landed) this.landed.age += by;
    while (this.flying.length && this.flying[0].age >= FLIGHT) {
      const { age, hidden } = this.flying.shift();
      this.landed = { age: age - FLIGHT, hidden, ...this.run.count(this.run.pair(this.random, hidden)) };
    }
    if (this.many) {
      this.owed += this.given.many * by;
      const whole = Math.floor(this.owed);
      this.owed -= whole;
      this.run.fire(whole);
    }
  }
  spin(yaw, pitch) {
    this.#turn = [clamp(this.#turn[0] + yaw, -0.7, 0.7), clamp(this.#turn[1] + pitch, -0.35, 0.35)];
  }
  zoom(by) {
    this.scale = clamp(this.scale * by, 0.6, 2);
  }
  get #quat() {
    const [yaw, pitch] = this.#turn;
    return after(turnAbout([1, 0, 0], pitch), turnAbout([0, 1, 0], yaw));
  }
  #out(p) {
    return times(turned(this.#quat, p), this.scale);
  }
  #into(v) {
    return times(turned(back(this.#quat), v), 1 / this.scale);
  }
  #tip(i, far = HANDS[i][2]) {
    return add(middle(HANDS[i][1]), times(way(this.angles[i]), far));
  }
  grips() {
    return HANDS.map(([name, side], i) => ({
      id: name, at: this.#out(this.#tip(i)), radius: 0.034 * this.scale, first: 1,
      take: () => (this.raw[name] = this.#tip(i)),
      move: ({ by, ray }) => {
        this.touched = true;
        let at = add(this.raw[name], this.#into(by));
        if (ray) {
          const [from, to] = [ray.from, ray.to].map((v) => this.#into(v));
          const far = -from[2] / to[2];
          if (!(far > 0 && far < 20)) return; // it points past the dial, or away from it
          at = add(from, times(to, far));
        }
        this.raw[name] = at;
        const [x, y] = [at[0] - middle(side)[0], at[1] - LOW];
        if (Math.hypot(x, y) < 0.02) return;
        const angle = (5 * Math.round((Math.atan2(x, y) * 180) / Math.PI / 5) + 360) % 360;
        if (angle !== this.angles[i]) this.set(this.angles.map((v, k) => (k === i ? angle : v)));
      },
    }));
  }
  /** What the picture shows: it changes five times a second at most, because words that flicker cannot be read. */
  get #news() {
    if (!this.seen || this.t - this.seen.t > 0.2 || this.t < this.seen.t) {
      const now = this.run.frame();
      this.seen = { t: this.t, ...now, counts: now.counts.map((row) => [...row]) }; // the run goes on with its own
    }
    return this.seen;
  }
  things({ head, hot }) {
    const out = (p) => this.#out(p);
    const { scale, landed, angles } = this;
    const lines = [];
    const balls = [{ at: out([0, LOW, 0]), radius: 0.022 * scale, tint: [...WHITE, 1], glow: 1 }];
    const boards = [];
    const line = (a, b, width, tint) => lines.push({ a: out(a), b: out(b), width: width * scale, tint });
    const fresh = landed && landed.age < REST ? landed : null;
    for (const side of [0, 1]) {
      const c = middle(side);
      const s = side ? 1 : -1;
      line([s * 0.04, LOW, 0], [s * (SIDE - DIAL), LOW, 0], 0.0015, [...GREY, 0.3]);
      for (let i = 0; i < 48; i++) line(add(c, times(way(7.5 * i), DIAL)), add(c, times(way(7.5 * (i + 1)), DIAL)), 0.002, [...GREY, 0.55]);
      for (let i = 0; i < 24; i++) line(add(c, times(way(15 * i), DIAL)), add(c, times(way(15 * i), DIAL - (i % 6 ? 0.008 : 0.018))), 0.0015, [...GREY, 0.5]);
      const mine = fresh && (side ? 2 + (fresh.setting & 1) : fresh.setting >> 1);
      HANDS.forEach(([name, where, long], i) => {
        if (where !== side) return;
        const used = mine === i;
        const bright = used ? 1 : hot.has(name) ? 0.95 : 0.5;
        line(add(c, times(way(angles[i]), -0.6 * long)), this.#tip(i, long - 0.012), used ? 0.007 : 0.0035, [...WHITE, bright]);
        balls.push({ at: out(this.#tip(i)), radius: (hot.has(name) ? 0.017 : 0.014) * scale, tint: [...WHITE, used || !fresh ? 1 : 0.75] });
        boards.push(sign({ id: `name ${name}`, at: out(this.#tip(i, long + 0.042)), head, wide: 0.09, lines: [{ text: name, size: 0.034, serif: true, colour: used ? INK : SOFT }] }));
      });
      boards.push(sign({
        id: `angles ${side}`, at: out(add(c, [0, -DIAL - 0.105, 0])), head, wide: 0.42,
        lines: [{ text: HANDS.flatMap(([name, where], i) => (where === side ? [`${name} ${angles[i]}°`] : [])).join("   "), size: 0.021, colour: SOFT }],
      }));
      if (fresh) {
        // The answer: the spin leaves along the setting that was picked for it, or the other way.
        const plus = side ? fresh.outcome % 2 === 0 : fresh.outcome < 2;
        const far = Math.min(1, fresh.age / 0.18) * 0.125 * (plus ? 1 : -1);
        balls.push({ at: out(add(c, times(way(angles[mine]), far))), radius: 0.013 * scale, tint: [...WHITE, 1], glow: 1 });
        boards.push(sign({ id: `answer ${side}`, at: out(add(c, [0, DIAL + 0.12, 0])), head, wide: 0.12, lines: [{ text: plus ? "+" : "−", size: 0.07 }] }));
      }
      for (const { age, hidden } of this.flying) {
        const at = mixed([s * 0.03, LOW, 0], c, age / FLIGHT);
        balls.push({ at: out(at), radius: 0.011 * scale, tint: [...WHITE, 1], glow: 1 });
        // Only a local story has an arrow to draw. The two of a pair carry opposite ones.
        if (hidden !== null) this.#arrow(line, at, ((hidden * 180) / Math.PI) + 180 * side);
      }
    }
    boards.push(this.#picture());
    if (!this.touched) boards.push(sign({ id: "turn", at: out(add(middle(0), [0, -DIAL - 0.15, 0])), head, wide: 0.3, lines: [{ text: "turn the four hands", size: 0.022, serif: true, colour: SOFT }] }));
    return { fogs: [], lines, balls, boards };
  }
  #arrow(line, at, angle) {
    const [head, tail] = [0.05, -0.04].map((r) => add(at, times(way(angle), r)));
    line(tail, head, 0.004, [...WHITE, 0.9]);
    for (const turn of [150, -150]) line(head, add(head, times(way(angle + turn), 0.02)), 0.004, [...WHITE, 0.9]);
  }
  #picture() {
    const { E, sigmaE, S, sigmaS, n, limit, counts } = this.#news;
    const marks = this.pairs.map(([p, q], i) => [between(p, q), E[i], counts[i].some(Boolean) ? sigmaE[i] : null]);
    const { size: [w, h], at } = PICTURE;
    const look = [marks.map((m) => m.map((v) => v === null ? null : Number(v.toFixed(2)))), n >= FEW ? S.toFixed(2) : null, n >= FEW ? sigmaS.toFixed(2) : null, this.source, limit.toFixed(2), this.left];
    return {
      id: "count", board: place(this.#out(at), this.#quat), size: [w * this.scale, h * this.scale], pixels: [1536, 800],
      key: JSON.stringify([look, globalThis.document?.fonts?.status]),
      draw: (c, wide) => {
        c.scale(wide / w / 1e3, wide / w / 1e3); // in millimetres
        paint(c, 1e3 * w, 1e3 * h, { marks: look[0], S: look[1] && Number(look[1]), sigmaS: Number(look[2]), source: this.source, left: this.left });
      },
    };
  }
  /** The four pairs of settings, in the order in which the run counts them. */
  get pairs() {
    const [a, a2, b, b2] = this.angles;
    return [[a, b], [a, b2], [a2, b], [a2, b2]];
  }
  buttons() {
    const local = this.source === "local";
    return [
      { label: "Many at once", on: this.many, act: () => (this.many = !this.many) },
      { label: "Give them arrows", on: local, act: () => (Object.assign(this, { source: local ? "quantum" : "local", flying: [], landed: null }), this.again()) },
      { label: "Best angles", act: () => this.set([...BELL.best]) },
      { label: "All alike", act: () => this.set([0, 0, 0, 0]) },
      { label: "Count again", act: () => this.again() },
    ];
  }
  tell({ vr } = {}) {
    const { n, S, sigmaS, limit, E, expected, counts } = this.#news;
    const local = this.source === "local";
    const enough = n >= FEW;
    const above = (S - BELL.local) / sigmaS;
    const story = local
      ? "Now each pair leaves with an arrow, opposite at the two ends, and each end answers + if its arrow is within 90° of its own setting. Turn the hands as you like: a story like this stays at 2 or below, but for luck."
      : limit < BELL.local + 0.005
        ? `At these angles quantum pairs do not pass 2 either${this.left.quantum === 1 && this.angles.every((v) => v === this.angles[0]) ? ". With all four alike, the two ends give opposite answers every time" : ""}. Turn the hands to look for angles where they do.`
        : enough && above > 3
          ? `This is ${above.toFixed(0)} standard errors above 2. If each pair carried its answers along, and neither end knew how the other was set, that could not be.`
          : "Nothing is settled when a pair leaves the source. Each end picks one of its two settings by chance, and answers + or −. Send many at once to see where S goes.";
    const signed = (v) => `${v < 0 ? "−" : "+"}${Math.abs(v).toFixed(2)}`;
    return {
      story, hint: vr && !this.touched ? "Look at the end of a hand on either dial, pinch, and turn it." : "",
      figure: [enough ? `S = ${S.toFixed(2)}` : "S = –", `${enough ? `± ${sigmaS.toFixed(2)}, ` : ""}from ${count(n)} pairs`],
      rows: [
        ["Most that answers carried along can reach", "2"],
        ["Quantum pairs at these angles tend to", qm.bell.chsh(this.pairs.map(([p, q]) => qm.bell.correlation((p * Math.PI) / 180, (q * Math.PI) / 180, this.left.quantum))).toFixed(2)],
        ["And at the best angles", this.left.quantum === 1 ? "2√2 = 2.83" : (this.left.quantum * BELL.quantum).toFixed(2)],
        ...["a, b", "a, b′", "a′, b", "a′, b′"].map((pair, i) => [`Agreement at ${pair}`, counts[i].some(Boolean) ? `${signed(E[i])}, expected ${signed(expected[i])}` : "–"]),
      ],
    };
  }
}

/** On the left, how the ends agree against the angle between their settings. On the right, S. All in millimetres, as numbers. */
function paint(c, w, h, { marks, S, sigmaS, source, left: kept }) {
  c.beginPath();
  c.roundRect(1, 1, w - 2, h - 2, 24);
  c.fillStyle = ROOM.board;
  c.fill();
  c.lineWidth = 1.5;
  c.strokeStyle = ROOM.line;
  c.stroke();
  const text = (words, x, y, { size = 23, colour = SOFT, font = SANS, align = "center" } = {}) => {
    c.font = `400 ${size}px ${font}`;
    c.fillStyle = colour;
    c.textAlign = align;
    c.textBaseline = "middle";
    c.fillText(words, x, y);
  };
  const trace = (points, colour, width, dash = []) => {
    c.beginPath();
    points.forEach((p, i) => c[i ? "lineTo" : "moveTo"](...p));
    c.strokeStyle = colour;
    c.lineWidth = width;
    c.setLineDash(dash);
    c.stroke();
    c.setLineDash([]);
  };
  const [left, right, top, bottom] = [150, 560, 88, h - 92];
  const x = (degrees) => left + ((right - left) * degrees) / 180;
  const y = (e) => bottom - ((bottom - top) * (e + 1)) / 2;
  text("How the two ends agree", (left + right) / 2, 42, { size: 29, colour: INK, font: SERIF });
  for (const [e, words] of [[-1, "opposite"], [0, "unrelated"], [1, "alike"]]) {
    trace([[left, y(e)], [right, y(e)]], ROOM.line, 1.5);
    text(words, left - 14, y(e), { align: "right" });
  }
  for (const d of [0, 90, 180]) text(`${d}°`, x(d), bottom + 26);
  text("angle between the settings", x(90), bottom + 58);
  const each = Array.from({ length: 61 }, (_, i) => 3 * i);
  const kinds = [
    ["with arrows", (a, b) => kept.local * qm.bell.localCorrelation(a, b), source === "local", [10, 7]],
    ["quantum", (a, b) => kept.quantum * qm.bell.correlation(a, b), source === "quantum", []],
  ];
  kinds.forEach(([words, f, on, dash], i) => {
    trace(each.map((d) => [x(d), y(f(0, (d * Math.PI) / 180))]), on ? INK : DIM, on ? 4 : 2.5, dash);
    const line = top + 58 - 30 * i;
    trace([[left + 12, line], [left + 50, line]], on ? INK : DIM, on ? 4 : 2.5, dash);
    text(words, left + 60, line, { colour: on ? INK : SOFT, align: "left" });
  });
  for (const [d, e, sigma] of marks) {
    if (sigma === null) continue;
    trace([[x(d), y(clamp(e - sigma, -1, 1))], [x(d), y(clamp(e + sigma, -1, 1))]], INK, 3);
    c.beginPath();
    c.arc(x(d), y(e), 9, 0, 2 * Math.PI);
    c.fillStyle = ROOM.solid;
    c.fill();
    c.lineWidth = 3.5;
    c.strokeStyle = INK;
    c.stroke();
  }
  // S, from 0 to 3.2.
  const [low, high] = [640, 692];
  const up = (s) => bottom - ((bottom - top) * Math.min(s, 3.2)) / 3.2;
  text(S === null ? "S" : `S = ${S.toFixed(2)}`, (low + high) / 2, 42, { size: 29, colour: INK, font: SERIF });
  c.fillStyle = ROOM.key;
  c.fillRect(low, up(3.2), high - low, bottom - up(3.2));
  if (S !== null) {
    c.fillStyle = ROOM.mark;
    c.fillRect(low, up(S), high - low, bottom - up(S));
    c.fillStyle = ROOM.faint;
    const [a, b] = [Math.min(S + sigmaS, 3.2), Math.max(S - sigmaS, 0)];
    c.fillRect(low, up(a), high - low, up(b) - up(a));
    trace([[low, up(S)], [high, up(S)]], INK, 4);
  }
  for (const [s, name, words, colour, dash] of [[BELL.quantum, "2√2", "most for quantum", SOFT, [7, 6]], [BELL.local, "2", "most for fixed answers", INK, []]]) {
    trace([[low - 10, up(s)], [high + 10, up(s)]], colour, 3, dash);
    text(name, high + 20, up(s), { size: 27, colour, font: SERIF, align: "left" });
    text(words, high + 20, up(s) + 27, { size: 21, colour, align: "left" });
  }
  text("0", low - 18, bottom, { align: "right" });
}

const film = {
  seconds: 9,
  still: 0.75,
  start(scene) {
    scene.touched = true;
    scene.many = true;
    scene.scale = 1.02;
  },
};

export default {
  name: "bell",
  title: "Bell test",
  line: "Turn an analyser at each end, and count what no answers fixed in advance could give.",
  make: (options) => new Bell(options),
  settings: SETTINGS,
  film,
  words: [
    "A source sends out pairs of spins, one to each side. Each end has two settings, picks one of them by chance for every spin, and answers + or −. S adds up how well the two ends agree over the four pairs of settings: E(a, b) − E(a, b′) + E(a′, b) + E(a′, b′), without its sign.",
    "If each pair carried its answers along from the source, S could not pass 2 except by luck, whatever the story. Quantum pairs reach 2√2, about 2.83. Give the pairs arrows to see one such story try.",
  ],
  headset: "Look at the end of a hand on one of the dials, pinch, and turn it. The two dials are far apart on purpose: walk over to one, and you cannot watch the other. That is the point of the test.",
  flat: "Drag the end of a hand to turn it. Drag anywhere else to look from the side.",
  notes: [
    ["What is computed", "Every pair is drawn by chance from the quantum probabilities for two spins in the singlet state, or from the arrows if you gave them some. S and its error come from the pairs counted so far, and start again when you turn a hand. These are simulated pairs, so they show what quantum mechanics predicts and prove nothing about nature. Laboratories have done that, with the ends too far apart to tell each other anything in time."],
    ["Why 2", "Suppose that every pair carries four answers of +1 or −1: one for a, a′, b and b′. Then a(b − b′) + a′(b + b′) is always +2 or −2, because one bracket is 0 and the other is ±2. No average of such numbers is beyond 2. The arrows are only one story of this kind, but none does better."],
    ["What is only drawn", "The spins are drawn as points of light that fly for 0.8 seconds, and nobody could watch one without disturbing it. When many are sent at once, 400 a second are counted and about 2 are drawn. Both dials face you so that their angles are easy to compare. The ball in a dial moves towards the tip of the chosen hand for +, and away from it for −."],
  ],
};
