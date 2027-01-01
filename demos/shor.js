// Shor's algorithm on small numbers, one run after another. The powers of a number repeat, and the comb of places where one value turns
// up is a grating: tooth by tooth its interference sharpens into peaks, and where the reading falls gives the period and the factors.

import { qm } from "./kit/qm.js";
import { phaseColour, wheel } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, SERIF, count, disc, percent, pixels, polyline } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";

const NUMBERS = [15, 21, 35, 55, 91];
const PACE = 0.105; // runs a second
/** The parts of a run, as shares of it: powers appear, one value is found, the peaks form, the reading falls, and what follows from it. */
export const PARTS = { powers: 0.13, value: 0.2, peaks: 0.66, read: 0.72, period: 0.79, factors: 0.86 };
const ROWS = 150;
const KEPT = 300; // readings remembered for one base

const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const numberOf = (p) => NUMBERS.reduce((a, b) => (Math.abs(b - p.modulus) < Math.abs(a - p.modulus) ? b : a));
/** The bases that a run may draw: from 2 to N − 2, without those that share a factor with N and so give it away at once. */
export const bases = (N) => Array.from({ length: N - 3 }, (_, i) => i + 2).filter((a) => gcd(a, N) === 1);
/** The base for a place of the slider: the first one from there on that shares no factor with N. None if each run draws its own. */
const nearest = (v, p) => {
  const all = bases(numberOf(p));
  return all.find((a) => a >= v) ?? all.at(-1);
};
export const baseFor = (p) => (p.draw === "one" ? nearest(p.a, p) : null);

const known = new Map();
/** The chance that one run splits N, for each base. It depends on the period, and on whether that one splits N at all. */
export function chances(N, qubits = qm.shor.qubits({ modulus: N })) {
  const key = `${N} ${qubits}`;
  if (known.has(key)) return known.get(key);
  const same = new Map();
  const out = bases(N).map((base) => {
    const period = qm.shor.order({ base, modulus: N });
    const good = qm.shor.factors({ base, period, modulus: N }).length > 0;
    if (good && !same.has(period)) same.set(period, qm.shor.chance({ base, modulus: N, qubits }));
    return { base, period, chance: good ? same.get(period) : 0 };
  });
  known.set(key, out);
  return out;
}

export class Runs {
  t = 0;
  done = 0; // runs whose end has been seen
  hits = 0;
  earlier = {}; // base → readings
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.modulus = numberOf(params);
    this.fixed = baseFor(params);
    this.qubits = Math.max(1, qm.shor.qubits(this) + Math.round(params.extra ?? 0));
    this.#next();
  }
  /** Draws everything about a run when it begins. */
  #next() {
    const { modulus, qubits, random } = this;
    const all = bases(modulus);
    const base = this.fixed ?? all[Math.floor(random() * all.length)];
    const period = qm.shor.order({ base, modulus });
    const register = qm.shor.register({ period, qubits });
    // Finding a value of aˣ picks the places x that have it, each x being as likely as any other.
    const offset = Math.floor(random() * register.size) % period;
    let u = random();
    let reading = -1;
    while (u >= 0 && reading < register.size - 1) {
      const { re, im } = register.amplitude(++reading, { offset });
      u -= re * re + im * im;
    }
    const read = qm.shor.period({ reading, qubits, base, modulus });
    const fraction = qm.shor.convergents({ reading, qubits, modulus }).find(([, q]) => q === read) ?? qm.shor.convergents({ reading, qubits, modulus }).at(-1);
    this.run = { base, period, offset, reading, read, fraction, factors: qm.shor.factors({ base, period: read, modulus }), size: register.size, teeth: register.teeth(offset) };
  }
  #finish() {
    const { base, reading, factors } = this.run;
    this.done++;
    this.hits += factors.length ? 1 : 0;
    const list = (this.earlier[base] ??= []);
    list.push(reading);
    if (list.length > KEPT) list.shift();
  }
  advance(by) {
    const to = this.t + by;
    while (Math.floor(this.t + 1e-9) < Math.floor(to + 1e-9)) {
      this.#finish();
      this.#next();
      this.t = Math.floor(this.t + 1e-9) + 1;
    }
    this.t = to;
  }
  frame() {
    const { modulus, qubits, run, done, hits, earlier } = this;
    const at = Math.max(this.t - Math.floor(this.t + 1e-9), 0);
    const over = at >= PARTS.factors ? 1 : 0;
    return { modulus, qubits, ...run, at, n: done + 1, tried: done + over, hits: hits + (over && run.factors.length ? 1 : 0), earlier: [...(earlier[run.base] ?? [])], fixed: this.fixed !== null };
  }
}

/** Why a run gave nothing, or that it did. */
export function verdict({ base, modulus, period, read, reading, factors }) {
  if (factors.length) return "factors";
  if (reading === 0) return "zero";
  if (read !== period) return "missed"; // none, or a multiple
  if (read % 2) return "odd";
  return qm.shor.power({ base, exponent: period / 2, modulus }) === modulus - 1 ? "minus" : "missed";
}
const raised = (n) => String(n).replace(/\d/g, (d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[d]);

export default define({
  name: "shor",
  title: "Shor's algorithm",
  line: "A hidden period turns into sharp lines of interference, and they split a number.",
  thumb: { params: { draw: "one", a: 2 }, from: 1.02, to: 1.99, seconds: 8, hold: 1, width: 600 },
  shape: "tall",
  params: {
    modulus: choice("Number to split", NUMBERS.map((n) => [n, String(n)]), 21),
    draw: choice("Base a", [["each", "Drawn for each run"], ["one", "Always the same"]], "each"),
    a: range("The base to take", [2, Math.max(...NUMBERS) - 2, 1], 2, { limits: (p) => [2, numberOf(p) - 2], when: (p) => p.draw === "one", text: (v, p) => String(p ? nearest(v, p) : v) }),
    extra: range("Qubits in the register, against the usual number", [-4, 1, 1], 0, { advanced: true, whole: true, text: (v) => (v ? `${Math.abs(v)} ${v < 0 ? "fewer" : "more"}` : "as usual"), note: "Fewer qubits make broader peaks, and more readings that give no period." }),
  },
  // One slider had both once, and 1 stood for a base drawn for each run.
  former: { base: (v) => (Math.round(v) <= 1 ? { draw: "each" } : { draw: "one", a: v }) },
  presets: { "Sharpest peaks": { modulus: 15, draw: "one", a: 7 }, "A base that never works": { modulus: 21, draw: "one", a: 4 }, "The largest": { modulus: 91, draw: "one", a: 2 } },
  clock: { unit: "runs", step: 1, most: 100, pace: () => PACE },
  still: 1.98,
  simulate: (p, more) => new Runs(p, more),
  readings: ({ modulus, base, period, reading, read, factors, tried, hits }) => ({ modulus, base, period, reading, read, factors, tried, hits }),
  pictures: {
    stage: canvas(draw, {
      label: "At the top, dots for the powers of a number modulo another, which repeat. Below, the interference of the places where one value turns up: a glow that sharpens downwards into narrow lines. Under them, the reading and the factors that follow from it.",
    }),
    chart: canvas(chart, { label: "A bar for each base: the chance that one run with it splits the number" }),
  },
  words: [
    "Raise a to the power $x$ and keep only the remainder after dividing by $N$. The remainders repeat, and whoever knows their period can split $N$. The register holds every $x$ at once. Finding one remainder leaves only the places that have it: a comb, whose teeth stand one period apart.",
    STORY,
  ],
  tell: (f) => {
    const { modulus: N, at, base, period, reading, size, read, fraction, factors, tried, hits, teeth } = f;
    const all = chances(N, f.qubits);
    const mean = all.reduce((s, v) => s + v.chance, 0) / all.length;
    const [p, q] = factors;
    const why = {
      factors: `The period is ${read}, so ${base}${raised(read / 2)} is one short of or one past a multiple of a factor of ${N}. An ordinary computer finds that factor at once: ${N} = ${p} × ${q}.`,
      zero: "The reading was 0, the one peak that says nothing about the period. Run it again.",
      odd: `The period came out as ${read}, which is odd, so there is no half of it to use. Run it again with another base.`,
      minus: `The period is ${read}, but ${base}${raised(period / 2)} leaves the remainder −1, which only gives back ${N} itself. Run it again with another base.`,
      missed: `The fraction nearest to this reading has the denominator ${fraction[1]}, which hides the period or misses it. Run it again.`,
    };
    return {
      story: at < PARTS.value
        ? `The powers of ${base} modulo ${N}. One remainder is found at random, and every $x$ without it is gone.`
        : at < PARTS.read
          ? `Now the quantum Fourier transform. The comb acts like a grating with ${count(teeth)} slits: the more teeth add their waves, the narrower the lines where all of them agree.`
          : why[verdict(f)],
      figure: [at < PARTS.factors ? "…" : factors.length ? `${N} = ${p} × ${q}` : "No luck", at < PARTS.factors ? "still at work" : "from this run"],
      key: `The chance that one run splits ${N}, for each base. Dashed: the mean.`,
      rows: [
        ["Base, and the period to be found", `${base}, ${period}`],
        ["Reading", at < PARTS.read ? "–" : `${count(reading)} of ${count(size)}`],
        ["As a fraction", at < PARTS.period ? "–" : `${reading * fraction[1] === size * fraction[0] ? "" : "near "}${fraction.join("/")}`],
        ["Runs that split it", tried ? `${count(hits)} of ${count(tried)}` : "none yet"],
        ["Chance for this base", percent(all.find((v) => v.base === base).chance)],
        ["Chance for a base at random", percent(mean)],
      ],
    };
  },
  leavesOut: "Errors: every gate and every reading is perfect. A real machine would need many physical qubits for each one here to correct its mistakes. The gates that work out the powers of the base, which are most of the work, are taken for granted.",
  notes: [
    ["What this is", "An ordinary computer worked this out, which is only possible because the numbers are small. The largest here, 91, takes a register of 14 qubits and another of 7. The numbers that keep messages secret have hundreds of digits. The reading of each run is drawn with the exact quantum probabilities."],
    ["The picture", "Colour is the phase of the amplitude and brightness its size, on a scale that is set anew for each row. The teeth of the comb are added one after another from the top down, so that you can watch the peaks form. The quantum computer has them all there at once, and takes the transform gate by gate."],
    ["From reading to factors", "The reading over the size of the register is close to a whole number of periods over the period. Its continued fraction gives the period, if the two have no factor in common. Each run gets one try, with the smallest denominator that proves to be a period, and no repairs. Cleverer reading makes more runs work. Bases that share a factor with the number are left out, because they give it away without any quantum computer."],
  ],
});

// --- the pictures ----------------------------------------------------------------------------------------------------------------------------
/** The amplitudes of the readings, across, for the comb's first few teeth, downwards on a logarithmic scale up to all of them. */
function fringes({ period, qubits, offset, teeth, size }, wide, theme) {
  const register = qm.shor.register({ period, qubits });
  const { light, ground } = theme;
  const encode = (v) => 255 * (v <= 0.0031308 ? 12.92 * v : 1.055 * Math.min(v, 1) ** (1 / 2.4) - 0.055);
  // A column that covers many readings shows the one nearest to a peak, if it has one, so that no line is lost.
  const shown = Array.from({ length: wide }, (_, i) => {
    const [from, to] = [(i * size) / wide, ((i + 1) * size) / wide];
    const peak = Math.round((Math.round((((from + to) / 2) * period) / size) * size) / period);
    const has = peak >= from && peak < to;
    return { from, peak: has, reading: Math.min(has ? peak : Math.floor((from + to) / 2), size - 1) };
  });
  const each = size / wide; // readings to a column
  /** Writes one row into the RGBA bytes of the whole picture. */
  return (j, out) => {
    const n = Math.max(1, Math.round(teeth ** (j / (ROWS - 1))));
    const scale = Math.sqrt(size / n);
    for (let i = 0, q = 4 * j * wide; i < wide; i++, q += 4) {
      const { from, peak, reading } = shown[i];
      const { re, im } = register.amplitude(reading, { offset, teeth: n });
      let much = re * re + im * im;
      if (!peak && each > 2 && n * period > 0.35 * wide) {
        // Ripples finer than a column: their mean, because single ones would make patterns that are not there.
        much = 0;
        for (const s of [0.07, 0.26, 0.45, 0.66, 0.87]) {
          const v = register.amplitude(Math.min(Math.floor(from + s * each), size - 1), { offset, teeth: n });
          much += (v.re * v.re + v.im * v.im) / 5;
        }
      }
      const bright = Math.min(Math.sqrt(much) * scale, 1) ** 1.3;
      phaseColour(re, im).forEach((v, k) => (out[q + k] = encode(ground[k] - bright * (ground[k] - (light ? 0.85 : 1) * v))));
      out[q + 3] = 255;
    }
  };
}

function draw(c, state) {
  const { frame, w, h, theme, keep, room } = state;
  const { modulus: N, base, period, offset, reading, size, teeth, at, earlier, read, fraction, factors, n } = frame;
  const small = w < 620;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const [left, right] = [gutter + (small ? 0 : 74), w - gutter];
  const part = (from, to) => Math.min(Math.max((at - from) / (to - from), 0), 1);
  const bottom = h - room;
  c.textBaseline = "middle";
  c.font = `13px ${SANS}`;

  // The powers: every place x with its remainder, as many as can be told apart.
  const strip = { top: small ? 48 : 38, h: 0.17 * bottom };
  const wide = right - left;
  const across = Math.min(size, Math.max(Math.round(wide / 11), Math.min(3 * period, Math.round(wide / 5))));
  const x = (v) => left + ((v + 0.5) / across) * wide;
  const y = (v) => strip.top + strip.h * (1 - v / N);
  polyline(c, [[left, y(0)], [right, y(0)]], theme.line, 1);
  const swept = part(0, PARTS.powers) * across;
  const chosen = part(PARTS.powers, PARTS.value);
  const value = qm.shor.power({ base, exponent: offset, modulus: N });
  const dot = Math.min(4, Math.max(1.6, (0.32 * wide) / across));
  if (chosen > 0) polyline(c, [[left, y(value)], [right, y(value)]], theme.rule, 1, [4, 5]);
  for (let i = 0, v = 1; i < swept; i++, v = (v * base) % N) {
    const mine = v === value && chosen > 0;
    if (mine) polyline(c, [[x(i), y(v)], [x(i), strip.top + strip.h + 12 * chosen]], theme.veil(0.45 * chosen), 1);
    disc(c, x(i), y(v), mine ? dot + 1 : dot, mine ? theme.strong : theme.veil(0.7 - 0.5 * chosen));
  }
  c.fillStyle = theme.ink;
  c.textAlign = "left";
  c.font = `600 ${small ? 15 : 17}px ${SANS}`;
  c.fillText(`${base}ˣ mod ${N}`, gutter, small ? 16 : 18);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  if (chosen > 0.5) c.fillText(small ? `found ${value}` : `remainder found: ${value}`, right, small ? 16 : 18);
  if (small) c.textAlign = "left";
  c.fillText(small ? `x from 0 to ${across - 1}` : `x to ${across - 1}`, small ? gutter : left - 12, small ? 34 : y(0) - 6);

  // The waves of the teeth, added up.
  const foot = small ? 96 : 84;
  const map = { top: strip.top + strip.h + 14, bottom: bottom - foot };
  const tall = map.bottom - map.top;
  const cells = Math.max(16, Math.min(Math.round(wide), 720, size));
  const shown = part(PARTS.value, PARTS.peaks);
  if (shown > 0) {
    // Row by row as they come into view, so that no single frame has to work out all of them.
    const key = [N, base, offset, cells, theme.name, wheel()].join();
    if (keep.waves?.key !== key) keep.waves = { key, rows: 0, row: fringes(frame, cells, theme), data: new Uint8ClampedArray(4 * cells * ROWS) };
    const { waves } = keep;
    for (const need = Math.min(Math.ceil(shown * ROWS) + 1, ROWS); waves.rows < need; waves.rows++) waves.row(waves.rows, waves.data);
    pixels(c, { width: cells, height: ROWS, at: [left, map.top, wide, tall], keep, key: `${key},${waves.rows}`, fill: (out) => out.set(waves.data) });
    if (shown < 1) {
      c.fillStyle = theme.paper;
      c.fillRect(left - 1, map.top + shown * tall, wide + 2, (1 - shown) * tall + 1);
      polyline(c, [[left, map.top + shown * tall], [right, map.top + shown * tall]], theme.veil(0.5), 1);
    }
  }
  c.fillStyle = theme.soft;
  if (!small) {
    c.textAlign = "right";
    const marks = [1, ...[10, 100, 1000].filter((v) => v < teeth / 2.5), teeth];
    for (const v of marks) {
      const s = Math.log(v) / Math.log(teeth);
      if (s <= shown && shown > 0) c.fillText(v === 1 ? "1 tooth" : count(v), left - 12, map.top + Math.min(Math.max(s * tall, 7), tall - 7));
    }
  }

  // What the readings can be, and the ones there were.
  const px = (v) => left + ((v + 0.5) / size) * wide;
  polyline(c, [[left, map.bottom], [right, map.bottom]], theme.rule, 1);
  const stack = {};
  for (const v of earlier) {
    const bin = Math.round((px(v) - left) / 5);
    stack[bin] = (stack[bin] ?? 0) + 1;
    if (stack[bin] <= 5) disc(c, px(v), map.bottom + 1 + 4.5 * stack[bin], 1.8, theme.bar);
  }
  const fall = part(PARTS.peaks, PARTS.read);
  const line = map.bottom + (small ? 46 : 50);
  if (fall > 0) {
    const to = map.top + (map.bottom - map.top) * fall ** 2;
    polyline(c, [[px(reading), map.top], [px(reading), to]], theme.veil(0.5), 1);
    disc(c, px(reading), to, 6, theme.strong, theme.paper, 2);
  }
  // The arithmetic, a piece at a time.
  const pieces = [];
  if (at >= PARTS.read) pieces.push(`${count(reading)}/${count(size)}`);
  if (at >= PARTS.period) pieces.push(` ${reading * fraction[1] === size * fraction[0] ? "=" : "≈"} ${fraction[0]}/${fraction[1]}`);
  const kind = verdict(frame);
  const end = kind === "factors" ? `${N} = ${factors[0]} × ${factors[1]}`
    : { zero: "a reading of 0 says nothing", odd: `period ${read} is odd`, minus: `period ${read}, but only ${N} comes out`, missed: "not the period" }[kind];
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  c.font = `${small ? 16 : 19}px ${SERIF}`;
  const middle = small ? line : line + 6;
  const words = pieces.join("");
  if (words) c.fillText(words, small ? gutter : left, middle);
  if (at >= PARTS.period && kind !== "missed" && read) {
    c.fillStyle = theme.soft;
    c.font = `${small ? 14 : 16}px ${SANS}`;
    c.textAlign = small ? "right" : "center";
    c.fillText(`period ${read}`, small ? right : (left + right) / 2, middle);
  }
  if (at >= PARTS.factors) {
    c.font = `600 ${factors.length ? (small ? 21 : 26) : small ? 15 : 17}px ${SANS}`;
    c.fillStyle = factors.length ? theme.strong : theme.soft;
    c.textAlign = small ? "left" : "right";
    c.fillText(end, small ? gutter : right, small ? line + 28 : middle);
  }
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  if (at < PARTS.read) {
    c.textAlign = "left";
    c.fillText(`run ${count(n)}`, small ? gutter : left, middle);
  }
}

function chart(c, { frame, w, h, theme }) {
  const all = chances(frame.modulus, frame.qubits);
  const [base, top] = [h - 2, 6];
  const y = (v) => base - v * (base - top);
  const each = w / all.length;
  const mean = all.reduce((s, v) => s + v.chance, 0) / all.length;
  all.forEach((v, i) => {
    c.fillStyle = v.base === frame.base ? theme.strong : theme.bar;
    const tall = Math.max(base - y(v.chance), v.base === frame.base ? 3 : 1);
    c.fillRect(i * each + 0.12 * each, base - tall, 0.76 * each, tall);
  });
  polyline(c, [[0, base], [w, base]], theme.rule, 1);
  polyline(c, [[0, y(mean)], [w, y(mean)]], theme.soft, 1.5, [5, 5]);
}
