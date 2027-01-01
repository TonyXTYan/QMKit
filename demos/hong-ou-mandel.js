// Two particles meet at a beam splitter, pair by pair, while the delay between them is swept or set by hand. In greys: only counts here.

import { qm } from "./kit/qm.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, count, disc, percent, polyline, signed } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";

const SIGMA = 0.01; // the packets' spread in frequency, in radians per femtosecond
const LIGHT = 0.299792458; // micrometres per femtosecond
const REACH = 300; // femtoseconds either way
export const BINS = 41;
const SWEEP = 12; // seconds from one end to the other
const FLIGHT = 0.9; // seconds a drawn pair takes
const TICKS = 25; // a second, if every pair split up
const DRAWN = 1.6; // pairs drawn each second at most

const degrees = (v) => (v * Math.PI) / 180;
export const delayOf = (bin) => -REACH + (2 * REACH * bin) / (BINS - 1);
const FWHM = 2 * Math.sqrt(2 * Math.log(2)); // the full width of a Gaussian at half its height, in standard deviations
/** How much of a pure packet is left in one that comes a time x later, x in 1/sigma, for lines of light that are equally wide at half height. */
const LINES = {
  square: (x) => (x ? (Math.sin((FWHM * x) / 2) / ((FWHM * x) / 2)) ** 2 : 1),
  decay: (x) => Math.exp(-FWHM * Math.abs(x)),
};
/** The mean of that over a random difference in arrival with standard deviation `wide`. */
function jittered(line, x, wide) {
  const n = 240;
  let [sum, all] = [0, 0];
  for (let i = -n; i <= n; i++) {
    const v = (6 * i) / n;
    const w = Math.exp((-v * v) / 2);
    sum += w * line(x + wide * v);
    all += w;
  }
  return sum / all;
}
const JITTER = new Map(); // `line purity` → how much jitter leaves a packet with that purity
function jitterFor(name, purity) {
  const key = `${name} ${purity}`;
  if (!JITTER.has(key)) {
    let [low, high] = [0, 40];
    for (let i = 0; i < 40; i++) {
      const middle = (low + high) / 2;
      if (jittered(LINES[name], 0, middle) > purity) low = middle;
      else high = middle;
    }
    JITTER.set(key, high);
  }
  return JITTER.get(key);
}
const alike = (p) => {
  const [sigma, purity] = [p.sigma ?? SIGMA, p.purity / 100];
  const line = LINES[p.line];
  if (!line) return (delay) => qm.hom.overlap(delay, { sigma, angle: degrees(p.angle), purity });
  const same = Math.cos(degrees(p.angle)) ** 2;
  if (purity >= 1) return (delay) => same * line(sigma * delay);
  const wide = jitterFor(p.line, purity);
  return (delay) => same * jittered(line, sigma * delay, wide);
};

/** Chances for one pair: a click on each side, both in the first output, both in the second. */
export function chances(p, delay) {
  const reflectivity = p.reflectivity / 100;
  const overlap = alike(p)(delay);
  if (p.kind !== "laser") return Object.values(qm.hom.probabilities(overlap, { reflectivity, statistics: p.kind }));
  const apart = qm.hom.classical(overlap, { reflectivity }) / 2; // of the clicks that come in twos, half when nothing interferes
  return [apart, (1 - apart) / 2, (1 - apart) / 2];
}

export class PairCount {
  due = 0;
  n = 0;
  split = 0; // pairs with a click on each side
  place = 0; // how far along the sweep, from 0 to 2: there and back
  latest = [];
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.each = Array.from({ length: BINS }, () => [0, 0, 0]);
    this.#take(params);
  }
  #take(params) {
    this.params = params;
    this.every = Math.max(1, Math.ceil(params.rate / DRAWN));
    this.table = Array.from({ length: BINS }, (_, i) => chances(params, delayOf(i)));
    this.far = chances({ ...params, angle: 90 }, 0)[0];
  }
  /** The delay and how it moves are the experimenter's to change while the counting goes on. */
  set(params, changed) {
    if (!changed.every((k) => ["delay", "scan", "rate"].includes(k))) return false;
    this.#take(params);
    return true;
  }
  get t() {
    return this.due;
  }
  get bin() {
    const s = this.params.scan === "sweep" ? (this.place < 1 ? this.place : 2 - this.place) : (this.params.delay + REACH) / (2 * REACH);
    return Math.min(Math.max(Math.round(s * (BINS - 1)), 0), BINS - 1);
  }
  advance(by) {
    this.due += by;
    while (this.n < Math.floor(this.due + 1e-6)) {
      this.n++;
      const bin = this.bin;
      const [apart, first] = this.table[bin];
      const u = this.random();
      const outcome = u < apart ? 0 : u < apart + first ? 1 : 2;
      this.each[bin][outcome]++;
      if (outcome === 0) this.split++;
      if (this.n % this.every === 0) this.latest = [...this.latest.slice(-3), { n: this.n, outcome, bin, crossed: this.random() < 0.5 }];
      if (this.params.scan === "sweep") this.place = (this.place + 1 / (SWEEP * this.params.rate)) % 2;
    }
  }
  frame() {
    const { n, bin, each, latest, table, far, split } = this;
    const share = ([a, b, c]) => {
      const total = a + b + c;
      const mean = (a + 1) / (total + 2);
      return { total, value: total ? a / total : 0, error: Math.sqrt((mean * (1 - mean)) / (total + 3)) };
    };
    return { n, split, bin, delay: delayOf(bin), latest, far, measured: each.map(share), here: each[bin], expected: table.map((p) => p[0]) };
  }
}

export default define({
  name: "hong-ou-mandel",
  title: "Hong–Ou–Mandel",
  line: "Two identical photons that meet at a half mirror leave it together.",
  thumb: { from: 200, to: 60000, log: true, hold: 1 },
  params: {
    kind: choice("What meets", [["bosons", "Two photons"], ["fermions", "Two fermions"], ["laser", "Two laser pulses"]], "bosons"),
    scan: choice("Delay", [["sweep", "Sweeps"], ["hold", "By hand"]], "sweep"),
    rate: choice("Pairs each second", [[2, "2"], [400, "400"], [20000, "20,000"]], 400),
    delay: range("Delay of the second one", [-REACH, REACH, 15], 0, {
      brings: () => ({ scan: "hold" }), text: (v, p) => (p?.scan === "sweep" ? "sweeps by itself, move it to hold it" : `${signed(v, 0)} fs, ${signed(LIGHT * v, 0)} µm`),
    }),
    angle: range("Angle between their polarisations", [0, 90, 1], 0, { text: (v) => `${Math.round(v)}°` }),
    purity: range("Purity of each packet", [20, 100, 1], 100, { text: (v) => `${Math.round(v)}%` }),
    reflectivity: range("Share the mirror reflects", [10, 90, 1], 50, { text: (v) => `${Math.round(v)}%` }),
    sigma: range("Spread of the packets in frequency", [0.004, 0.03, 0.001], SIGMA, { advanced: true, text: (v) => `${v.toFixed(3)} rad/fs`, note: "Packets with a wider spread are shorter, so the dip is narrower." }),
    line: choice("Shape of their spectrum", [["gauss", "Gaussian"], ["square", "Square, from a filter"], ["decay", "Lorentzian, from atoms that decay"]], "gauss", {
      advanced: true, note: "All three are equally wide at half their height. A filter with sharp edges gives the dip ripples, and packets that start with a jump and fade away give it a sharp point.",
    }),
  },
  clock: { unit: "pairs", step: 1, pace: (p) => p.rate },
  still: 60000,
  simulate: (p, { random }) => new PairCount(p, { random }),
  readings: ({ n, delay, measured, bin, expected }) => ({ n, delay, coincidence: measured[bin].value, error: measured[bin].error, expected: expected[bin] }),

  pictures: { stage: canvas(draw, { label: "Two particles meet at a half mirror with a detector on each side. Below, how often both detectors click, against the delay between the two." }) },

  sound: {
    says: `A tick when both detectors click at once, as the coincidence counter in a laboratory would give. Near zero delay the ticks thin out and stop, because the two photons always leave together. Above ${TICKS} pairs a second one tick stands for several.`,
    hear: ({ frame, params, t }, was) => {
      if (params.rate !== was.params.rate) return [];
      const each = Math.max(1, Math.round(params.rate / TICKS));
      const [from, to] = [was.frame, frame].map(({ split }) => Math.floor(split / each));
      return Array.from({ length: Math.max(to - from, 0) }, (_, i) => ({ body: "tick", pitch: 1400, loud: 0.45, t: was.t + ((t - was.t) * (i + 0.5)) / (to - from) }));
    },
  },
  words: [STORY, "One click on each side can happen in two ways: both went straight on, or both were reflected. If nothing could ever tell which, the two amplitudes add before they are squared. For photons at an even mirror they are equal and opposite."],
  tell: ({ n, bin, delay, measured, here, expected, far }, p) => {
    const overlap = alike(p)(delay);
    const m = measured[bin];
    const best = expected[(BINS - 1) / 2];
    const same = alike(p)(0);
    const even = Math.abs(p.reflectivity - 50) < 1;
    return {
      story: p.kind === "fermions"
        ? `Fermions change the sign between the two ways, so the ways reinforce each other instead. Two alike fermions never leave by the same side, and the dip turns into a peak.${same > 0.98 ? "" : p.angle > 80 ? " But turned across each other these two can be told apart, and the peak is gone." : " These two are only partly alike, so the peak is lower."}`
        : p.kind === "laser"
          ? p.angle > 80 ? "Two light pulses turned across each other do not interfere at all, so there is no dip."
            : "Two ordinary light pulses with a random phase between them also make a dip, because a wave that gets brighter on one side gets dimmer on the other. But it never goes below half the level far away. A deeper dip needs single photons."
          : p.angle > 80
            ? "Turned across each other, the photons could be told apart by their polarisation, whether or not anyone looks. The dip is gone."
            : p.purity < 70
              ? "Each photon's arrival jitters at random, more than its colour makes necessary. Then two photons are rarely in the same state even at zero delay, and the dip is only as deep as their purity."
              : `Far from zero delay each photon picks a side for itself, and ${even ? "half" : percent(far)} ${even ? "the" : "of the"} pairs split up. As the two become alike, they start to leave together, and at zero delay ${best < 0.005 ? "they always do"
                : `only ${percent(best)} still split up. ${even ? "The two are never quite alike, so the two ways cancel only in part" : same > 0.98 ? "The mirror does not share evenly, so one way is stronger than the other and they cannot quite cancel" : "Neither the mirror nor the two photons are even enough for the two ways to cancel"}`}.`,
      figure: [m.total >= 20 ? percent(m.value) : "–", `of pairs split up at ${signed(delay, 0)} fs${m.total >= 20 ? `, ± ${(100 * m.error).toFixed(1)}%` : ""}`],
      rows: [
        ["Expected at this delay", percent(expected[bin])],
        ["How alike the two are here", percent(overlap)],
        [p.kind === "fermions" ? "Height of the peak" : "Depth of the dip", percent(Math.abs(1 - best / far))],
        ["Pairs counted at this delay", count(here[0] + here[1] + here[2])],
        ["Pairs in all", count(n)],
      ],
    };
  },
  leavesOut: "The mirror loses nothing and the detectors miss nothing. A real source of pairs now and then gives two at once, which fills the dip a little.",
  notes: [
    ["The model", "Two packets of one colour, Gaussian unless the advanced settings say otherwise and each lasting some 100 fs, meet at a mirror without losses. The detectors are perfect and much slower than the packets, as in every experiment of this kind. Each pair's outcome is drawn from the quantum probabilities. Hong, Ou and Mandel did this in 1987 (Physical Review Letters 59, 2044)."],
    ["Alike", "How alike two photons are is the overlap of their states, $\\mathrm{Tr} \\rho_1\\rho_2$. It sets the depth of the dip, times $2RT/(R^2 + T^2)$ for a mirror that reflects a share $R$ and passes $T$. Delay, colour, polarisation and purity all count, and it does not matter whether anyone checks."],
    ["The laser pulses", "Only events with two clicks are counted, in the limit of faint pulses with equal mean energy. Far from zero delay half of them fall on opposite sides. The dashed line is half of that level."],
  ],
});

function draw(c, { frame, params, t, w, h, theme, still, room }) {
  const { latest, measured, bin, delay, far } = frame;
  const small = w < 620;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - 40 - room;
  const top = 14;
  const split = top + (bottom - top) * (small ? 0.4 : 0.46);

  // The mirror lies flat in the middle; one packet comes from above and one from below, and each side has a detector.
  const [mx, my] = [w / 2, (top + split) / 2 - 4];
  const [ax, ay] = [Math.min(w * 0.5 - gutter - 26, 230), (split - top) / 2 - 18];
  const legs = [[-1, -1], [-1, 1], [1, -1], [1, 1]];
  for (const [sx, sy] of legs) polyline(c, [[mx, my], [mx + sx * ax, my + sy * ay]], theme.line, 1);
  const wide = Math.min(46, ax * 0.3);
  polyline(c, [[mx - wide, my], [mx + wide, my]], theme.soft, 4);
  c.textBaseline = "middle";
  const pace = params.rate;
  const age = (pair) => (still ? 0.36 : (t - pair.n) / pace / FLIGHT);
  const shown = still ? latest.slice(-1) : latest;
  const landed = still ? null : latest.findLast((pair) => age(pair) >= 1 && age(pair) < 1.6);
  for (const [side, sy] of [[0, -1], [1, 1]]) {
    const [x, y] = [mx + ax, my + sy * ay];
    const clicks = landed ? (landed.outcome === 0 ? 1 : landed.outcome === side + 1 ? 2 : 0) : 0;
    c.beginPath();
    c.arc(x, y, 13, -Math.PI / 2, Math.PI / 2);
    c.closePath();
    c.fillStyle = clicks ? theme.strong : theme.well;
    c.fill();
    c.strokeStyle = theme.soft;
    c.lineWidth = 1.5;
    c.stroke();
    c.font = `600 15px ${SANS}`;
    c.textAlign = "left";
    c.fillStyle = theme.ink;
    if (clicks) c.fillText(clicks === 2 ? "2" : "1", x + 20, y);
  }
  // Where a packet is after a share s of the flight: the mirror is met at the half, by the first one.
  const lag = (delay / REACH) * 0.16;
  const blob = (x, y, angle, strength = 1) => {
    // A packet is longer, not wider, when its arrival is less certain.
    const long = 9 + 5 / Math.sqrt(params.purity / 100);
    for (const [k, a] of [[1.7, 0.16], [1.2, 0.3], [0.7, 0.85]]) {
      c.beginPath();
      c.ellipse(x, y, long * k, 6 * k, angle, 0, 2 * Math.PI);
      c.fillStyle = theme.veil(a * strength);
      c.fill();
    }
  };
  for (const pair of shown) {
    const s = age(pair);
    if (s < 0 || s >= 1.08) continue;
    const slope = Math.atan2(ay, ax);
    [[-1, 0], [1, 1]].forEach(([sy, i]) => {
      const u = 2 * (s - (i ? lag / 2 : -lag / 2)) - 1; // from −1 at the source through 0 at the mirror to 1 at the detector
      if (u < -1 || u > 1) return;
      if (u < 0) return blob(mx + u * ax, my - u * sy * ay, -sy * slope);
      // Behind the mirror a packet is in both arms until a detector finds it.
      for (const out of [-1, 1]) blob(mx + u * ax, my + u * out * ay, out * slope, 0.5);
    });
  }
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  if (!small || w > 360) c.fillText("half mirror", mx + wide + 12, my);

  // How often both sides click, against the delay.
  const left = gutter + 40;
  const right = w - gutter;
  const roof = split + 22;
  const x = (d) => left + ((d + REACH) / (2 * REACH)) * (right - left);
  const y = (v) => bottom - v * (bottom - roof);
  c.textAlign = "right";
  for (const v of [0, 0.5, 1]) {
    c.fillStyle = theme.soft;
    c.fillText(`${100 * v}%`, left - 10, y(v));
    polyline(c, [[left, y(v)], [right, y(v)]], theme.line, 1);
  }
  c.textAlign = "left";
  c.fillText("Pairs that split up", left, roof - 14);
  if (params.kind !== "fermions") polyline(c, [[left, y(far / 2)], [right, y(far / 2)]], theme.soft, 1.5, [5, 5]);
  if (params.kind !== "fermions" && !small) {
    c.textAlign = "right";
    c.fillText("the lowest that light pulses reach", right, y(far / 2) - 10);
  }
  polyline(c, [[x(delay), y(0)], [x(delay), roof - 4]], theme.rule, 1);
  const smooth = alike(params);
  polyline(c, Array.from({ length: 201 }, (_, i) => {
    const d = -REACH + (i * REACH) / 100;
    return [x(d), y(chanceApart(params, smooth(d)))];
  }), theme.soft, 1.5);
  measured.forEach((m, i) => {
    if (!m.total) return;
    const at = x(delayOf(i));
    const mean = m.value;
    polyline(c, [[at, y(Math.min(mean + m.error, 1))], [at, y(Math.max(mean - m.error, 0))]], theme.strong, 1.5);
    disc(c, at, y(mean), i === bin ? 5 : small ? 2.5 : 3.2, theme.strong);
  });
  c.textAlign = "center";
  c.fillStyle = theme.soft;
  for (const d of [-300, -150, 0, 150, 300]) c.fillText(`${signed(d, 0)}${d === 0 ? " fs" : ""}`, Math.min(Math.max(x(d), left + 12), right - 14), bottom + 16);
}
function chanceApart({ kind, reflectivity }, overlap) {
  const R = { reflectivity: reflectivity / 100 };
  return kind === "laser" ? qm.hom.classical(overlap, R) / 2 : qm.hom.probabilities(overlap, { ...R, statistics: kind }).coincidence;
}
