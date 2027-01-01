// Many atoms at once, each asked at every look whether it is still where it started. In greys: only counts here.

import { qm } from "./kit/qm.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, count, disc, percent, polyline } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";

export const ATOMS = 400;
const LASTS = 2; // how long a decaying atom is followed, in lifetimes of the golden rule at zero detuning
const MOST = 200; // looks in a round at most

/** The chance that an atom found in place is found there again after a share s of the round. */
export const staying = (p) => {
  if (p.kind === "driven") return (s) => Math.cos((Math.PI * s) / 2) ** 2;
  const decay = qm.zeno.decay({ rate: 1, width: p.width, detuning: p.detuning });
  return (s) => decay.survival(LASTS * s);
};

/**
 * The same for looks that each see nothing with a chance `miss`, all but the last in a round, which never fails. After a look that failed
 * the atom goes on along its curve. The chance g(n) that the n-th look works, and found the atom in place like all that worked before
 * it, is a sum over which one worked last before it. `at(i, x)` is the chance to have been in place at all of them so far, a share x of
 * the time between two looks after the i-th.
 */
export function patchy(chance, looks, miss) {
  const g = [1];
  const since = (n, f) => {
    let sum = 0;
    for (let j = n - 1, failed = 1; j >= 0 && failed > 0; j--, failed *= miss) sum += g[j] * failed * f(n - j);
    return sum;
  };
  const after = Float64Array.from({ length: looks + 1 }, (_, k) => chance(k / looks));
  for (let n = 1; n < looks; n++) g.push((1 - miss) * since(n, (k) => after[k]));
  return { end: since(looks, (k) => after[k]), at: (i, x) => since(i + 1, (k) => chance((k - 1 + x) / looks)) };
}

export class Watched {
  t = 0; // in rounds
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.atoms = Math.round(params.atoms ?? ATOMS);
    this.results = {}; // looks in a round → how many atoms were followed, and how many never left
    this.#take(params);
    this.#round();
  }
  #take(params) {
    this.params = params;
    this.miss = (params.miss ?? 0) / 100;
    this.stay = staying(params);
    // The curve in the chart is for every number of looks, so looks that fail count in it also where this round has only one.
    this.ends = shares((n) => (this.miss > 0 ? patchy(this.stay, n, this.miss).end : this.stay(1 / n) ** n));
  }
  #round() {
    const { looks, kind } = this.params;
    this.once = this.stay(1 / looks);
    this.patchy = null;
    if (this.miss > 0 && looks > 1) {
      const it = patchy(this.stay, looks, this.miss);
      const turned = kind === "driven" ? patchy((s) => Math.cos(Math.PI * s), looks, this.miss).end : null; // in place less elsewhere
      this.patchy = {
        expected: it.end, back: turned === null ? null : (1 + turned) / 2,
        mean: Array.from({ length: looks }, (_, i) => Array.from({ length: 5 }, (_, j) => [(i + j / 4) / looks, it.at(i, j / 4)])).flat(),
      };
      this.stays = Float64Array.from({ length: looks + 1 }, (_, k) => this.stay(k / looks));
      this.since = new Uint8Array(this.atoms).fill(1); // how many looks ago each was last seen, the next one counted
    }
    this.done = 0;
    this.here = new Uint8Array(this.atoms).fill(1); // found in place at the last look
    this.never = new Uint8Array(this.atoms).fill(1); // found in place at every look
    this.marks = [[0, 1, 1]];
  }
  /** Another number of looks starts a new round, and keeps what earlier rounds found. */
  set(params, changed) {
    // Results of other atoms, or of a detector that misses more or less, would not be of the same experiment.
    if (changed.includes("atoms") || changed.includes("miss") || !changed.every((k) => k === "looks" || (params.kind === "driven" && k !== "kind"))) return false;
    this.#take(params);
    this.t = Math.ceil(this.t - 1e-9);
    this.#round();
    return true;
  }
  advance(by) {
    const to = this.t + by;
    const { looks } = this.params;
    for (;;) {
      const round = Math.floor(this.t + 1e-9);
      const next = round + (this.done + 1) / looks;
      if (next > to + 1e-9) break;
      this.#look();
      this.t = next;
      if (this.done < looks) continue;
      const it = (this.results[looks] ??= { atoms: 0, never: 0, here: 0 });
      it.atoms += this.atoms;
      it.never += this.never.reduce((s, v) => s + v, 0);
      it.here += this.here.reduce((s, v) => s + v, 0);
      this.last = { here: this.here, never: this.never, marks: this.marks };
      this.#round();
    }
    this.t = Math.max(to, this.t);
  }
  #look() {
    const { kind, looks } = this.params;
    this.done++;
    for (let i = 0; i < this.atoms; i++) {
      // A driven atom found in the other state may be driven back. A decayed one has lost its energy for good.
      let { once } = this;
      if (this.patchy) {
        if (this.done < looks && this.random() < this.miss) {
          this.since[i]++;
          continue;
        }
        once = this.stays[this.since[i]];
        this.since[i] = 1;
      }
      const chance = this.here[i] ? once : kind === "driven" ? 1 - once : 0;
      this.here[i] = this.random() < chance ? 1 : 0;
      this.never[i] &= this.here[i];
    }
    const share = (a) => a.reduce((s, v) => s + v, 0) / this.atoms;
    this.marks.push([this.done / looks, share(this.never), share(this.here)]);
  }
  frame() {
    const { params, t, stay, results } = this;
    const { looks } = params;
    const s = t - Math.floor(t + 1e-9);
    // Just after the end of a round there is nothing to see yet, so the end stays in view for a moment.
    const old = this.last && s < 0.06 ? this.last : null;
    const { here, never, marks } = old ?? this;
    const tally = Object.entries(results).map(([n, { atoms, never, here }]) => {
      const mean = (never + 1) / (atoms + 2);
      return { looks: +n, atoms, value: never / atoms, back: here / atoms, error: Math.sqrt((mean * (1 - mean)) / (atoms + 3)) };
    });
    return {
      s: old ? 1 : Math.max(s, 0), here: Array.from(here), never: Array.from(never), marks, looks, tally, alone: stay(1), expected: this.patchy?.expected ?? this.once ** looks,
      ends: this.ends,
      mean: this.patchy?.mean ?? null,
      free: Array.from({ length: 81 }, (_, i) => [i / 80, stay(i / 80)]),
      between: Array.from({ length: 13 }, (_, i) => stay(i / 12 / looks)),
      golden: params.kind === "driven" ? null : Math.exp(-LASTS * qm.zeno.decay({ rate: 1, width: params.width, detuning: params.detuning }).golden),
      back: params.kind === "driven" ? this.patchy?.back ?? qm.zeno.population({ n: looks }) : null,
    };
  }
}

const decays = (p) => p.kind === "decay";
/** What is left at the end of a round, for some numbers of looks from 1 to MOST. */
function shares(left) {
  return Array.from({ length: 61 }, (_, i) => Math.round(MOST ** (i / 60))).filter((v, i, a) => v !== a[i - 1]).map((n) => [n, left(n)]);
}

export default define({
  name: "zeno",
  title: "Quantum Zeno",
  line: "Look at an atom often enough and it hardly ever leaves.",
  thumb: { from: 0, to: 1, hold: 1 },
  params: {
    kind: choice("The atoms", [["driven", "Driven from one state to another"], ["decay", "Left to decay"]], "driven"),
    looks: range("Looks in each round", [1, MOST, 1], 8, { whole: true }),
    width: range("Width of the band it decays into", [0.2, 20, 0.2], 2, { text: (v) => `$${v.toFixed(1)}\\,\\Gamma$`, off: (p) => !decays(p) }),
    detuning: range("How far off its centre", [0, 10, 0.2], 0, { text: (v) => `$${v.toFixed(1)}\\,\\Gamma$`, off: (p) => !decays(p) }),
    atoms: choice("Atoms in each round", [100, 400, 1600, 6400].map((n) => [n, count(n)]), ATOMS, { advanced: true, whole: true, note: "Four times as many halve the scatter of each round's result." }),
    miss: range("Looks that see nothing", [0, 100, 1], 0, {
      advanced: true, text: (v) => `${Math.round(v)}%`, note: "A detector that sees nothing at a look leaves the atom alone, so what holds it is only the looks that work. The last look in a round always does.",
    }),
  },
  presets: {
    "Freeze it": { kind: "driven", looks: 100 },
    "Short memory": { kind: "decay", looks: 3, width: 20, detuning: 0 },
    "Speed it up": { kind: "decay", looks: 6, width: 1, detuning: 6 },
  },
  clock: { unit: "rounds", step: 1, most: 100, pace: () => 0.28 },
  still: 0.8,
  print: 1,
  simulate: (p, { random }) => new Watched(p, { random }),
  readings: ({ looks, expected, alone, tally, golden }) => ({ looks, expected, alone, golden, measured: tally.find((r) => r.looks === looks)?.value ?? null }),

  pictures: {
    stage: canvas(draw, { label: "Four hundred atoms, bright while they have been found in place at every look, and beside them the share that never left, against time." }),
    chart: canvas(chart, { label: "Share that never left by the end of a round, against how often it was looked at" }),
  },

  sound: {
    says: "A tick for each look, or for some of them where there are many. Its pitch is the share of atoms that have been in place at every look so far, over two octaves. Look seldom and it falls away. Look often and it hardly moves.",
    hear: ({ frame: { marks, looks }, t }, was) => {
      const round = Math.floor(t + 1e-9) - (marks.length > looks && t - Math.floor(t + 1e-9) < 0.06 ? 1 : 0); // the one that `marks` is of
      const each = Math.ceil(looks / 40);
      return marks.flatMap(([s, never], k) => (k && k % each === 0 && round + s > was.t + 1e-9 && round + s <= t + 1e-9 ? [{ body: "tick", pitch: 330 * 4 ** never, seconds: 0.09, loud: 0.42, t: round + s }] : []));
    },
  },
  words: [STORY, "Each look asks only one thing: are you still there? A yes puts the atom back at the start of its curve, where the curve is flat. That is the whole trick, and it needs a curve that starts flat."],
  tell: ({ looks, expected, alone, tally, golden, back }, p) => {
    const it = tally.find((r) => r.looks === looks);
    const faster = expected < alone - 0.02;
    return {
      story: !decays(p)
        ? looks === 1
          ? "Left alone for the whole round, every atom goes over to the other state. Look once at the end, and none is left."
          : looks < 20
            ? `Between looks each atom starts to turn over, but only a little. Being asked ${looks} times, more of them never make it.`
            : "Asked this often, hardly any atom ever leaves, though the drive is on all the time."
        : faster
          ? "Here looking speeds the decay up. The band lies off to one side, and looks at this pace blur the atom's energy enough to reach it. This is the anti-Zeno effect."
          : looks === 1
            ? "One look, at the end, finds the decay as it runs by itself. Add looks along the way to see what they do."
            : expected < alone + 0.04
              ? alone > 0.9 ? "There is next to nothing to slow down. The band has so little to offer at the atom's energy that hardly any atom leaves by itself."
                : LASTS / looks < 1 / p.width ? "At this pace the looks change next to nothing. They come while the band still remembers the atom, so with more of them it would stay longer."
                  : "These looks change next to nothing. The curve is flat only for as long as the band remembers the atom, and they come later than that. A decay that has settled into its steady rate cannot be slowed by looking."
            : "The band remembers the atom for a while, and for that long the decay has not settled into its steady rate. Looks inside that time keep sending it back to the slow start.",
      figure: [it ? percent(it.value) : "–", it ? `never left, ± ${(100 * it.error).toFixed(1)}%, from ${count(it.atoms)} atoms` : "never left, once the first round ends"],
      key: `Share that never left, against looks in a round, from 1 to ${MOST}. Dots: rounds so far. Line: ${p.miss ? "what to expect, summed over which looks fail" : "closed form"}.${decays(p) ? " Dashed: a decay with no memory, which no looking can change." : ""}`,
      rows: [
        [p.miss ? "To expect for this many looks" : "Closed form for this many looks", percent(expected)],
        ["With one look, at the end", percent(alone)],
        ["In place at the last look, returns included", back === null ? null : `${it ? percent(it.back) : "–"}, expected ${percent(back)}`],
        ["Steady decay without memory", golden === null ? null : percent(golden)],
      ],
    };
  },
  leavesOut: "A look takes no time here and costs the atom nothing. Real ones last a while, scatter light and can push the atom out of its place. The band that it decays into has one simple shape, and real surroundings have others.",
  notes: [
    ["Driven atoms", "A steady resonant drive turns the atom over once in a round, so the chance to be in place falls as $\\cos^2$ of the elapsed angle. With $N$ equal looks, it is found in place every time with probability $\\cos^{2N}(\\pi/2N)$. Itano and others measured the populations at the end, which also count atoms that left and came back (Physical Review A 41, 2295, 1990)."],
    ["Decaying atoms", "The atom is coupled to a band with a Lorentz profile, for which the decay is known exactly. Γ is the rate for a wide band at its centre, and a round lasts $2/\\Gamma$. The width of the band is one over its memory. An atom found decayed stays so."],
    ["What a look is", "An ideal, instant yes or no. Each answer is drawn at random with the quantum probability. Nothing disturbs the atom beyond the answer itself, and the answers need not be read by anyone. In the advanced settings some looks can fail. The lines are then the mean over which ones do. Whether looking slows a decay or speeds it up is worked out by Kofman and Kurizki, Nature 405, 546 (2000)."],
  ],
});

function draw(c, { frame, w, h, theme, room }) {
  const { here, never, marks, looks, s, free, between, mean } = frame;
  const small = w < 620;
  const stacked = w < 1.2 * h;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - 30 - room;
  const top = 28;
  const side = stacked ? Math.min((bottom - top) * 0.5, w - 2 * gutter) : Math.min(bottom - top, (w - 2 * gutter) * 0.4);
  const box = { x: stacked ? (w - side) / 2 : gutter, y: stacked ? top : top + (bottom - top - side) / 2, size: side };
  const across = Math.ceil(Math.sqrt(here.length));
  const cell = side / across;
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  c.fillText(`${count(here.length)} atoms`, box.x, box.y - 10);
  for (let i = 0; i < here.length; i++) {
    const [x, y] = [box.x + ((i % across) + 0.5) * cell, box.y + (Math.floor(i / across) + 0.5) * cell];
    if (never[i]) disc(c, x, y, cell * 0.34, theme.strong);
    else if (here[i]) disc(c, x, y, cell * 0.28, theme.rule);
    else disc(c, x, y, cell * 0.26, null, theme.rule, 1);
  }

  const left = stacked ? gutter + 36 : box.x + side + (small ? 52 : 100);
  const right = w - gutter - 6;
  const roof = stacked ? box.y + side + 40 : top;
  const [x, y] = [(v) => left + v * (right - left), (v) => bottom - v * (bottom - roof)];
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  c.textBaseline = "middle";
  for (const v of [0, 0.5, 1]) {
    c.fillText(`${100 * v}%`, left - 8, y(v));
    polyline(c, [[left, y(v)], [right, y(v)]], theme.line, 1);
  }
  c.textAlign = "left";
  c.textBaseline = "alphabetic";
  c.fillText("Never left, during a round", left, roof - 10);
  // Left alone, the chance runs down this curve to the end.
  polyline(c, free.map(([a, b]) => [x(a), y(b)]), theme.soft, 1.5, [5, 5]);
  // Looked at, it starts afresh on the same curve at every look.
  let kept = 1;
  const steps = mean ? mean.map(([a, b]) => [x(a), y(b)]) : [];
  for (let i = 0; i < looks && !mean; i++) {
    between.forEach((v, j) => steps.push([x((i + j / 12) / looks), y(kept * v)]));
    kept *= between[12];
  }
  polyline(c, steps, theme.soft, 1.5);
  if (looks <= 40) for (let i = 1; i <= looks; i++) polyline(c, [[x(i / looks), bottom], [x(i / looks), bottom + 6]], i / looks <= s + 1e-9 ? theme.strong : theme.rule, 2);
  polyline(c, [[left, bottom], [right, bottom]], theme.rule, 1);
  if (s > 0) polyline(c, [[x(s), roof], [x(s), bottom]], theme.rule, 1);
  const line = marks.flatMap(([a, v], i) => (i ? [[x(a), y(marks[i - 1][1])], [x(a), y(v)]] : [[x(a), y(v)]]));
  polyline(c, [...line, [x(Math.max(s, marks.at(-1)[0])), y(marks.at(-1)[1])]], theme.strong, 2.5);
  c.fillStyle = theme.soft;
  c.textAlign = "center";
  c.textBaseline = "middle";
  c.fillText(looks === 1 ? "one look, at the end" : `${looks} looks`, (left + right) / 2, bottom + 18);
}

function chart(c, { frame, params, w, h, theme }) {
  const { ends, tally, golden } = frame;
  const base = h - 6;
  const [x, y] = [(n) => 6 + (Math.log(n) / Math.log(MOST)) * (w - 12), (v) => base - v * (h - 14)];
  polyline(c, [[0, base], [w, base]], theme.rule, 1);
  if (golden !== null) polyline(c, [[0, y(golden)], [w, y(golden)]], theme.soft, 1.5, [5, 5]);
  polyline(c, ends.map(([n, v]) => [x(n), y(v)]), theme.soft, 1.5);
  for (const { looks, value, error } of tally) {
    polyline(c, [[x(looks), y(Math.min(value + error, 1))], [x(looks), y(Math.max(value - error, 0))]], theme.strong, 1.5);
    disc(c, x(looks), y(value), looks === params.looks ? 4.5 : 3, theme.strong);
  }
}
