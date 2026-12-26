// A cat of 4,096 pixels sent as the state of 12 qubits: `Shipping` is the run and draws nothing, `drawCat` its picture. demos/teleportation.js is made of
// it. All that Alice's and Bob's qubits hold at every moment is worked out from the whole state; chance are Alice's answers and where a look finds Bob's.

import { phaseColour } from "../kit/colour.js";
import { SANS, disc, pixels, polyline } from "../kit/draw.js";
import { qm } from "../kit/qm.js";
import { cat } from "./cat-picture.js";
import { bound, step } from "./teleport-steps.js";

export const LASTS = 15; // seconds that a drawn run takes
/** The steps of a drawn run, as shares of it: the first qubit measured and the last, the bits on their way, and the first qubit put right and the last. */
export const STEPS = { ask: 0.14, done: 0.34, send: 0.37, turn: 0.54, there: 0.84 };
const GUESSES = 2.5; // a second, of what Bob's qubits might hold

const squares = ({ re, im }) => re.map((v, i) => v * v + im[i] * im[i]);
/** A chain of random numbers from one, for what is only drawn. */
const mix = (a) => {
  let t = (a + 0x6d2b79f5) >>> 0;
  t = Math.imul(t ^ (t >>> 15), t | 1);
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return (t ^ (t >>> 14)) >>> 0;
};

/**
 * What the qubits in `held`, a mask over the digits of a pixel's number, are in by themselves, laid out over all pixels as if the digits that are gone were
 * even odds: `p`, the chance of each pixel, and `re`, `im`, a wave that is part of the mixture, so |ψ|² is nowhere more than `p`. It is the part in which the
 * qubits that are gone would be found in |+⟩. With none held there is no phase, and so no wave.
 */
export function alone({ re, im }, held) {
  const n = re.length;
  const gone = n / 2 ** ones(held);
  const [p, a, b] = [new Float64Array(n), new Float64Array(n), new Float64Array(n)];
  for (let i = 0; i < n; i++) {
    const k = i & held;
    p[k] += re[i] * re[i] + im[i] * im[i];
    a[k] += re[i];
    b[k] += im[i];
  }
  const all = { p: new Float64Array(n), re: new Float64Array(n), im: new Float64Array(n) };
  for (let i = 0; i < n; i++) {
    const k = i & held;
    all.p[i] = p[k] / gone;
    if (held) [all.re[i], all.im[i]] = [a[k] / gone, b[k] / gone];
  }
  return all;
}
const ones = (v) => {
  let c = 0;
  for (; v; v &= v - 1) c++;
  return c;
};
/** The chances once each digit in `held` has been flipped with the chance (1 − quality)/2, which is what a worn pair does to them. */
export function blurred(p, held, quality) {
  const f = (1 - quality) / 2;
  let now = p;
  for (let bit = 1; f > 0 && bit < p.length; bit <<= 1) if (held & bit) now = now.map((v, i) => (1 - f) * v + f * now[i ^ bit]);
  return now;
}

export class Shipping {
  t = 0;
  n = 0; // runs drawn, one ahead of those that are over
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.side = params.pixels;
    this.psi = cat(this.side);
    this.qubits = Math.round(2 * Math.log2(this.side));
    this.p = squares(this.psi);
    this.peak = this.p.reduce((a, b) => Math.max(a, b), 0);
    const half = this.qubits / 2; // the finest stripes go first, those of rows and columns by turns
    this.order = Array.from({ length: this.qubits }, (_, k) => (k % 2 ? 2 : 1) * half - 1 - Math.floor(k / 2));
    this.#take(params);
    this.#empty();
    this.#run();
  }
  #take(params) {
    this.params = params;
    this.quality = params.quality / 100;
    this.every = params.rate > 1 ? Math.round(params.rate * LASTS) : 1;
    this.intact = qm.teleport.intact(this.quality, this.qubits);
    // Where a look finds Bob's qubits once they are put right, added up from the first pixel on.
    const chances = params.bits === "use" ? blurred(this.p, this.p.length - 1, this.quality) : this.p.map(() => 1 / this.p.length);
    let sum = 0;
    this.up = chances.map((v) => (sum += v));
    this.made = {};
  }
  #empty() {
    this.dots = new Uint32Array(this.p.length);
    this.from = Math.max(0, this.n - 1);
  }
  set(params, changed) {
    if (changed.some((k) => k === "send" || k === "pixels")) return false;
    this.#take(params);
    if (changed.some((k) => k === "quality" || k === "bits")) this.#empty();
    return true;
  }
  #run() {
    this.luck = this.random();
    if (this.n % this.every === 0) {
      this.seed = Math.floor(this.random() * 2 ** 32);
      this.answers = Array.from({ length: this.qubits }, () => Math.floor(this.random() * 4));
    }
    this.n++;
  }
  advance(by) {
    this.t += by;
    while (this.n <= Math.floor(this.t + 1e-9)) {
      let [a, b] = [0, this.up.length - 1];
      const at = this.luck * this.up[b];
      while (a < b) {
        const m = (a + b) >> 1;
        if (this.up[m] > at) b = m;
        else a = m + 1;
      }
      this.dots[a]++;
      this.#run();
    }
  }
  /** The digits of a pixel's number that the first `count` qubits on their way stand for. */
  #digits(count) {
    return this.order.slice(0, count).reduce((all, q) => all | (1 << (this.qubits - 1 - q)), 0);
  }
  /** What one side's qubits hold: those in `held`, once `answers` has scrambled them. */
  #holds(part, held, answers, quality) {
    const key = [part, held, answers.join(""), quality].join(); // the picture is kept under it too
    if (this.made[part]?.key === key) return this.made[part];
    const one = alone(this.psi, held);
    if (held) {
      const by = Math.sqrt(qm.teleport.intact(quality, ones(held)));
      for (let i = 0; i < one.re.length; i++) [one.re[i], one.im[i]] = [one.re[i] * by, one.im[i] * by];
    }
    const wave = qm.teleport.register(one, answers);
    for (let y = answers.filter((a) => a === 3).length % 4; y > 0; y--) [wave.re, wave.im] = [wave.im.map((v) => -v), wave.re]; // a phase of the whole, taken off so that a colour is as it was or the opposite
    const p = squares(qm.teleport.register(blurred(one.p, held, quality).map(Math.sqrt), answers));
    return (this.made[part] = { key, re: wave.re, im: wave.im, p });
  }
  frame() {
    const { t, every, params, qubits, quality, answers, order, seed } = this;
    const s = (t / every) % 1;
    const along = (from, to) => Math.min(Math.max(Math.floor(((s - from) / (to - from)) * qubits + 1e-9), 0), qubits);
    const gone = s < STEPS.ask ? 0 : Math.min(qubits, along(STEPS.ask, STEPS.done) + 1);
    const told = params.bits === "use" && s >= STEPS.turn;
    const right = told ? Math.min(qubits, along(STEPS.turn, STEPS.there) + 1) : 0;
    const fast = params.rate > 1;
    const guess = Math.floor(s * LASTS * GUESSES);
    const now = Array(qubits).fill(0);
    order.slice(right, gone).forEach((q) => { now[q] = told ? answers[q] : mix(mix(seed + guess) + q) % 4; });
    const all = this.p.length - 1;
    const runs = this.n - 1 - this.from;
    return {
      s, fast, side: this.side, qubits, gone, right, told, runs, peak: this.peak, quality, intact: this.intact, pixels: this.p.length,
      alice: this.#holds("alice", fast ? all : all & ~this.#digits(gone), Array(qubits).fill(0), 1),
      bob: fast ? { key: `dots ${runs}`, dots: this.dots.slice() } : this.#holds("bob", this.#digits(gone), now, quality),
    };
  }
}

// --- words ------------------------------------------------------------------------------------------------------------------------
const whole = (v) => v.toLocaleString("en-AU");
export function tellCat({ s, fast, qubits, pixels: n, runs, quality, intact }, { bits }) {
  const worn = quality < 0.995;
  const scrambles = whole(4 ** qubits);
  let story;
  if (fast) {
    story = bits === "ignore" ? "Without the bits every pixel is equally likely, whatever Alice sends. Bob gets noise, and no number of runs brings out the cat. That is why nothing here is faster than light."
      : worn ? "Worn pairs flip digits in a pixel's address, so a dot can land half the picture away, or a quarter, or one pixel. The cat gets ghosts, and then fades into noise."
        : "Each run starts with the cat made anew and ends with one look at Bob's qubits. A look finds one pixel, so it gives one dot and no more. The cat shows only after thousands of runs, and its colours, the phases, never do.";
  } else if (s < STEPS.ask) {
    story = `This cat is one quantum state of ${qubits} qubits, which has an amplitude for each of its ${whole(n)} pixels. Brightness is the chance to find the qubits at that pixel, and colour is the phase. Alice and Bob also share ${qubits} ${bound(quality) ? "entangled pairs" : "pairs, too worn to be entangled"}.`;
  } else if (s < STEPS.send) {
    story = `Alice measures the cat to pieces: each of its qubits together with her half of a pair. That destroys the original, so nothing gets copied. Her ${2 * qubits} bits come out like coin tosses and tell her nothing about the cat.`;
  } else if (s < STEPS.turn || bits === "ignore") {
    story = `Bob's qubits now hold the cat, scrambled in one of ${scrambles} ways. He has no way to tell which, so to him it is noise. ${
      bits === "ignore" ? "The bits that would tell him never arrive, so the cat never does either." : `The ${2 * qubits} bits that say which travel like any message, no faster than light.`}`;
  } else if (s < STEPS.there) {
    story = "Two bits for each qubit tell Bob what to undo: swap neighbouring stripes of the picture, turn over the colours of every other stripe, both, or nothing. Qubit by qubit the cat comes together.";
  } else {
    story = worn ? `The cat has arrived, but every worn pair left some noise in it. In colour is the share in which all ${qubits} pairs did their part, ${(100 * intact).toFixed(0)}%. The rest is grey.`
      : "Bob's qubits are now in the state that Alice's were in. No matter came across, only the state, onto qubits that Bob had all along. If he looked now, he would find a single pixel.";
  }
  return {
    story,
    figure: [bits === "use" ? `${(100 * intact).toFixed(1)}%` : "0%", bits === "use" ? `chance that all ${qubits} pairs did their part, which puts the whole cat right` : "of the cat arrives without the bits"],
    key: `The chance that every pair does its part, for 1 qubit and for the ${qubits} of the cat. The more qubits, the better each pair has to be.`,
    rows: [
      ["Pixels, and qubits that hold them", `${whole(n)}, ${qubits}`],
      ["Used up: shared pairs", String(qubits)],
      ["Sent: ordinary bits", String(2 * qubits)],
      ["Ways the cat can be scrambled", scrambles],
      [fast ? "Looks at Bob's qubits, a dot each" : "Runs", whole(runs)],
    ],
  };
}

// --- pictures ---------------------------------------------------------------------------------------------------------------------
const encode = (v) => 255 * (v <= 0.0031308 ? 12.92 * v : 1.055 * Math.min(v, 1) ** (1 / 2.4) - 0.055);
/** A square of pixels: hue for the part of a chance that has a phase, grey for the rest, or dots by how many there are. */
function show(c, { key, re, im, p, dots }, { side, peak, runs }, at, theme, keep) {
  const { ground, light } = theme;
  const strong = light ? 0 : 1;
  const fill = (out) => {
    const by = 1 / peak;
    for (let i = 0, q = 0; i < side * side; i++, q += 4) {
      out[q + 3] = 255;
      if (dots) {
        const v = Math.min(1, dots[i] / Math.max(1, runs * peak));
        for (let k = 0; k < 3; k++) out[q + k] = encode(ground[k] + (strong - ground[k]) * 0.75 * v);
        continue;
      }
      const all = Math.min(1, p[i] * by);
      const wave = Math.min(all, (re[i] * re[i] + im[i] * im[i]) * by);
      const hue = phaseColour(re[i], im[i]);
      for (let k = 0; k < 3; k++) {
        const v = light ? ground[k] - wave * (ground[k] - 0.8 * hue[k]) - (all - wave) * 0.6 * ground[k] : ground[k] + wave * hue[k] + (all - wave) * 0.6;
        out[q + k] = encode(Math.max(v, 0));
      }
    }
  };
  pixels(c, { width: side, height: side, at, smooth: false, keep, key: [key, side, theme.name].join(), fill });
  c.strokeStyle = theme.rule;
  c.lineWidth = 1;
  c.strokeRect(...at);
}

/** Where the two squares go: side by side, or one above the other if they are larger so. [[x, y, side], …] */
function place(w, h, { head, room, small }) {
  const top = (head ? head + 33 : 32) + 22;
  const bottom = h - Math.max(room, 6) - 22;
  const beside = Math.min((w - 2 * 12 - (small ? 64 : 150)) / 2, bottom - top);
  const above = Math.min(w - 2 * 40, (bottom - top - 22 - 22 - 46) / 2);
  if (above > beside * 1.1) return { stacked: true, side: above, at: [[(w - above) / 2, top], [(w - above) / 2, bottom - above]] };
  const y = top + (bottom - top - beside) / 2;
  const gap = Math.min(w - 24 - 2 * beside, Math.max(150, 0.24 * w));
  return { stacked: false, side: beside, at: [[(w - gap) / 2 - beside, y], [(w + gap) / 2, y]] };
}

export function drawCat(c, { frame, params, theme, w, h, keep, room, head = 0 }) {
  const { s, fast, qubits, gone, right, told, quality } = frame;
  const small = w < 620;
  const { stacked, side, at } = place(w, h, { head, room, small });
  const cut = params.bits === "ignore";
  c.textBaseline = "middle";
  if (fast) step(c, { w, y: (head ? head + 20 : 19), theme, list: [["", small ? "One look, one dot, a new cat each time" : "One run, one look, one dot. Then a new cat"]], now: 0 });
  else step(c, { w, y: (head ? head + 20 : 19), theme, now: s < STEPS.ask ? 0 : s < STEPS.send ? 1 : s < STEPS.turn || cut ? 2 : 3, list: [["1", "The cat is a state"], ["2", "Alice measures it"], ["3", cut ? "The bits are lost" : "The bits travel"], ["4", "Bob puts it right"]] });

  const said = fast ? ["the state that is sent", cut ? "his looks, without the bits" : "his looks, a dot each"] : [
    !gone ? "the original" : gone < qubits ? `${gone} of ${qubits} qubits measured` : "nothing left of the cat",
    !gone ? "says nothing yet" : !told ? "scrambled, but which way?" : right < qubits ? `${right} of ${qubits} qubits put right` : quality < 0.995 ? "the cat, and noise" : "the cat"];
  [["Alice", "alice"], ["Bob", "bob"]].forEach(([name, part], i) => {
    const [x, y] = at[i];
    show(c, frame[part], frame, [x, y, side, side], theme, (keep[part] ??= {}));
    c.textAlign = "center";
    c.font = `${small ? 13 : 15}px ${SANS}`;
    c.fillStyle = theme.ink;
    c.fillText(`${name}'s ${qubits} qubits`, x + side / 2, y - 12);
    c.font = `${small ? 12 : 13}px ${SANS}`;
    c.fillStyle = theme.soft;
    c.fillText(said[i], x + side / 2, y + side + 13);
  });

  // The pairs, one for each qubit and gone once used, and the wire for the bits.
  const ends = stacked ? [at[0][1] + side + 24, at[1][1] - 24] : [at[0][0] + side + 8, at[1][0] - 8];
  const middle = stacked ? w / 2 : at[0][1] + side / 2;
  const put = (u, off) => (stacked ? [middle + off, ends[0] + u * (ends[1] - ends[0])] : [ends[0] + u * (ends[1] - ends[0]), middle + off]);
  const spread = Math.min(side * 0.62, 190);
  const wavy = bound(quality); // a pair that is too worn to be entangled is a dashed line, and one of nothing but noise is none
  for (let k = 0; k < qubits; k++) {
    if ((!fast && k < gone) || !quality) continue;
    const off = -spread * 0.56 + (k * spread * 0.86) / (qubits - 1);
    polyline(c, Array.from({ length: 41 }, (_, i) => put(i / 40, off + (wavy ? 2.6 : 0) * Math.sin((i / 40) * 8 * Math.PI) * Math.sin((Math.PI * i) / 40))), theme.veil(0.3 + 0.55 * quality), 1.3, wavy ? [] : [3, 6]);
  }
  const wire = spread * 0.5;
  polyline(c, [put(0, wire), put(cut ? 0.55 : 1, wire)], theme.rule, 1.5);
  if (cut) polyline(c, [put(0.7, wire), put(1, wire)], theme.rule, 1.5);
  c.font = `${small ? 11 : 13}px ${SANS}`;
  c.fillStyle = theme.soft;
  if (!stacked) {
    if (!gone || fast) c.fillText(`${qubits} pairs`, ...put(0.5, -spread * 0.56 - 16));
    c.fillText(cut ? "wire cut" : small ? "bits" : `${2 * qubits} ordinary bits`, ...put(0.5, wire + 22));
  }
  if (!fast && gone === qubits && s < STEPS.turn + 0.015) {
    const [x, y] = put(Math.min(Math.max((s - STEPS.send) / (STEPS.turn - STEPS.send), 0), cut ? 0.5 : 1), wire);
    const half = small ? 19 : 25;
    c.fillStyle = theme.paper;
    c.fillRect(x - half, y - 11, 2 * half, 22);
    c.strokeStyle = theme.strong;
    c.lineWidth = 1.5;
    c.strokeRect(x - half, y - 11, 2 * half, 22);
    c.fillStyle = theme.ink;
    c.fillText(`${2 * qubits} bits`, x, y + 0.5);
  }
}

/** The chance that every pair does its part against the quality of each pair, for one qubit and for all of the cat's. */
export function chartCat(c, { frame: { qubits, quality, intact }, params, w, h, theme }) {
  const [x, y] = [(q) => 6 + q * (w - 12), (f) => h - 8 - f * (h - 16)];
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  const line = (n) => Array.from({ length: 61 }, (_, i) => [x(i / 60), y(qm.teleport.intact(i / 60, n))]);
  polyline(c, line(1), theme.soft, 1.5, [5, 5]);
  polyline(c, line(qubits), theme.strong, 1.5);
  polyline(c, [[x(quality), 0], [x(quality), h]], theme.line, 1);
  disc(c, x(quality), y(params.bits === "use" ? intact : 0), 4, theme.strong);
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  c.fillText("1 qubit", x(0.12), y(qm.teleport.intact(0.3, 1)) - 8);
  c.textAlign = "right";
  c.fillText(`${qubits} qubits`, x(0.8), y(0.3));
}
