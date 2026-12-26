// A cat of 4,096 pixels sent as the state of 12 qubits: `Shipping` is the run and draws nothing, `drawCat` its picture. demos/teleportation.js is made of
// it. All that Alice's and Bob's qubits hold at every moment is worked out from the whole state; chance are Alice's answers and where a look finds Bob's.

import { phaseColour } from "../kit/colour.js";
import { SANS, disc, pixels, polyline } from "../kit/draw.js";
import { qm } from "../kit/qm.js";
import { cat } from "./cat-picture.js";
import { BITS, STEPS, digit, drawCircuit, drawLog, linesFor, rowsAt } from "./teleport-circuit.js";
import { bound, step } from "./teleport-steps.js";

export { STEPS };
export const LASTS = 24; // seconds that a drawn run takes, and with one qubit after another
export const LONGER = 30;
export const lastsOf = ({ way }) => (way === "single" ? LONGER : LASTS);
const GUESSES = 2.5; // a second, of what Bob's qubits might hold

const squares = ({ re, im }) => re.map((v, i) => v * v + im[i] * im[i]);
/** A chain of random numbers from one, for what is only drawn. */
const mix = (a) => {
  let t = (a + 0x6d2b79f5) >>> 0;
  t = Math.imul(t ^ (t >>> 15), t | 1);
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return (t ^ (t >>> 14)) >>> 0;
};

/** Even numbers from 0 to 1, the k-th of those that belong to a seed. */
const even = (seed, k) => mix((seed + Math.imul(k, 0x9e3779b9)) >>> 0) / 2 ** 32;
/** How many runs the log keeps. */
const KEPT = 12;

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
  log = []; // the latest runs that were written down, the last one first
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.side = params.pixels;
    this.psi = cat(this.side);
    this.qubits = Math.round(2 * Math.log2(this.side));
    this.p = squares(this.psi);
    this.peak = this.p.reduce((a, b) => Math.max(a, b), 0);
    let sum = 0;
    this.up = this.p.map((v) => (sum += v)); // added up from the first pixel on
    const half = this.qubits / 2; // the finest stripes go first, those of rows and columns by turns
    this.order = Array.from({ length: this.qubits }, (_, k) => (k % 2 ? 2 : 1) * half - 1 - Math.floor(k / 2));
    this.#take(params);
    this.#empty();
    this.#run();
  }
  #take(params) {
    this.params = params;
    this.quality = params.quality / 100;
    this.loss = params.loss / 100;
    this.every = params.rate > 1 ? Math.round(params.rate * LASTS) : 1;
    this.noted = params.rate > 1 ? Math.round(params.rate / 2) : 1; // so that a new line of the log can be read
    this.whole = params.lost === "again" ? 1 : (1 - this.loss) ** this.qubits; // the chance that no pair is missing
    this.intact = this.whole * qm.teleport.intact(this.quality, this.qubits);
    this.made = {};
  }
  #empty() {
    this.dots = new Uint32Array(this.p.length);
    this.from = Math.max(0, this.n - 1);
    this.log = [];
  }
  set(params, changed) {
    if (changed.some((k) => k === "send" || k === "pixels")) return false;
    this.#take(params);
    if (changed.some((k) => k !== "rate" && k !== "way")) this.#empty();
    else if (changed.includes("rate")) this.log = [];
    return true;
  }
  #run() {
    this.now = Math.floor(this.random() * 2 ** 32);
    if (this.n % this.every === 0) this.seed = this.now;
    this.n++;
  }
  /** What chance does in the run with this seed: Alice's answers, the pairs that get lost, and how many of each were sent. Qubit by qubit. */
  #chance(seed) {
    const { qubits, loss, params } = this;
    const each = (from, of) => Array.from({ length: qubits }, (_, q) => of(even(seed, from + q)));
    const again = params.lost === "again";
    return {
      answers: each(1, (u) => Math.floor(4 * u)),
      lost: each(101, (u) => !again && u < loss),
      tries: each(101, (u) => (again && loss > 0 ? 1 + Math.floor(Math.log(1 - u) / Math.log(loss)) : 1)),
    };
  }
  /** The pixel that a look finds at the end of a run. A lost pair leaves a coin for a digit of its number, and a worn one flips it now and then. */
  #look(seed) {
    const { qubits, quality, params, loss, up } = this;
    if (params.bits !== "use") return Math.floor(even(seed, 0) * up.length);
    let [a, b] = [0, up.length - 1];
    const at = even(seed, 0) * up[b];
    while (a < b) {
      const m = (a + b) >> 1;
      if (up[m] > at) b = m;
      else a = m + 1;
    }
    const gone = params.lost === "again" ? 0 : loss;
    const flip = (1 - quality) / 2;
    if (gone || flip) {
      for (let q = 0; q < qubits; q++) {
        const missing = gone > 0 && even(seed, 101 + q) < gone;
        if (even(seed, 201 + q) < (missing ? 0.5 : flip)) a ^= 1 << (qubits - 1 - q);
      }
    }
    return a;
  }
  advance(by) {
    this.t += by;
    while (this.n <= Math.floor(this.t + 1e-9)) {
      const at = this.#look(this.now);
      this.dots[at]++;
      const run = this.n - this.from;
      if (run % this.noted === 0) this.log = [{ run, at, seed: this.now }, ...this.log.slice(0, KEPT - 1)];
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
    const { t, every, params, qubits, quality, order, seed } = this;
    const s = (t / every) % 1;
    const single = params.way === "single";
    const rows = rowsAt(s, qubits, { single, cut: params.bits === "ignore" });
    const gone = rows.filter((it) => it.asked).length;
    const right = rows.filter((it) => it.mended).length;
    const fast = params.rate > 1;
    const { answers, lost, tries } = this.#chance(seed);
    const guess = Math.floor(s * lastsOf(params) * GUESSES);
    const now = Array(qubits).fill(0);
    order.slice(right, gone).forEach((q, k) => { now[q] = rows[right + k].told ? answers[q] : mix(mix(seed + guess) + q) % 4; });
    const all = this.p.length - 1;
    const missing = lost.reduce((mask, it, q) => (it ? mask | (1 << (qubits - 1 - q)) : mask), 0);
    const runs = this.n - 1 - this.from;
    const place = (at) => [Math.floor(at / this.side) + 1, (at % this.side) + 1];
    return {
      s, fast, single, rows, side: this.side, qubits, gone, right, runs, peak: this.peak, quality, loss: this.loss, whole: this.whole, intact: this.intact, pixels: this.p.length,
      order, answers, lost, tries, noted: this.noted, log: this.log.map(({ run, at, seed: of }) => ({ run, at: place(at), ...this.#chance(of) })),
      alice: this.#holds("alice", fast ? all : all & ~this.#digits(gone), Array(qubits).fill(0), 1),
      bob: fast ? { key: `dots ${this.from} ${runs}`, dots: this.dots.slice() } : this.#holds("bob", this.#digits(gone) & ~missing, now, quality),
    };
  }
}

// --- words ------------------------------------------------------------------------------------------------------------------------
const whole = (v) => v.toLocaleString("en-AU");
const names = (lost, order, qubits) => {
  const all = order.filter((q) => lost[q]).map((q) => digit(q, qubits));
  return all.length < 2 ? all.join("") : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`;
};
/** The words for the one qubit that is on its way, where they go one after another. */
function tellOne({ rows, gone, qubits, order, answers, lost }, cut) {
  const q = order[gone - 1];
  const { sent, told } = rows[gone - 1];
  const which = `Qubit ${gone} of ${qubits}, the one for ${digit(q, qubits)}: `;
  const bits = BITS[answers[q]];
  if (sent <= 0) return `${which}Alice measures it with her half of a pair, and finds ${bits}. Now it is gone from her picture.${lost[q] ? " Bob's half was lost, so it is gone for good." : ""}`;
  if (cut) return `${which}its bits, ${bits}, never arrive. Bob holds it in one of four ways and cannot tell which.`;
  if (!told) return `${which}its two bits, ${bits}, travel to Bob, no faster than light. Until they come, he has this one in one of four ways and cannot tell which.`;
  if (lost[q]) return `${which}the bits say ${bits}, but the pair was lost and Bob has nothing to turn. He puts a coin in its place.`;
  return `${which}the bits say ${bits}, so Bob ${answers[q] ? `gives it half a turn about ${"zxy"[answers[q] - 1]}` : "leaves it as it is"}. ${gone < qubits ? `Now ${gone} of the cat's qubits ${gone > 1 ? "are" : "is"} at his end and ${qubits - gone} at hers, and neither side has the picture.` : "That was the last one."}`;
}
export function tellCat(frame, { bits, lost: when }) {
  const { s, fast, single, rows, gone, qubits, pixels: n, runs, quality, intact, loss, whole: complete, lost, tries, order } = frame;
  const worn = quality < 0.995;
  const scrambles = whole(4 ** qubits);
  const missing = lost.filter(Boolean).length;
  const again = when === "again";
  const some = missing === 1 ? "One pair was" : `${missing} pairs were`;
  let story;
  if (fast) {
    story = bits === "ignore" ? "Without the bits every pixel is equally likely, whatever Alice sends. Bob gets noise, and no number of runs brings out the cat. That is why nothing here is faster than light."
      : loss > 0 && !again ? `Each run loses some other pairs, ${(loss * qubits).toFixed(1)} of ${qubits} on average. Each one lost leaves a coin in place of a digit of the pixel's address. In the heap of all dots, that looks just like pairs of ${Math.round(100 * (1 - loss))}% ${worn ? "of their quality" : "quality"}.`
        : worn ? "Worn pairs flip digits in a pixel's address, so a dot can land half the picture away, or a quarter, or one pixel. The cat gets ghosts, and then fades into noise."
          : loss > 0 ? "Alice measures the cat only once every pair has arrived. The losses then cost more pairs and more time, but nothing of the cat."
            : "Each run starts with the cat made anew and ends with one look at Bob's qubits. A look finds one pixel, so it gives one dot and no more. The cat shows only after thousands of runs, and its colours, the phases, never do.";
  } else if (s < STEPS.ask) {
    const sent = tries.reduce((a, b) => a + b, 0);
    story = `This cat is one quantum state of ${qubits} qubits, which has an amplitude for each of its ${whole(n)} pixels. Brightness is the chance to find the qubits at that pixel, and colour is the phase. ${
      missing ? `Of the ${qubits} pairs that Alice and Bob were to share, ${missing === 1 ? "one" : missing} got lost on the way.` : `Alice and Bob also share ${qubits} ${bound(quality) ? "entangled pairs" : "pairs, too worn to be entangled"}.${loss > 0 ? again ? ` To get them, ${sent} were sent.` : " This time none got lost." : ""}`}`;
  } else if (single && rows.some((it) => it.busy)) {
    story = tellOne(frame, bits === "ignore");
  } else if (!single && s < STEPS.send) {
    story = `Alice measures the cat to pieces: each of its qubits together with her half of a pair. That destroys the original, so nothing gets copied. Her ${2 * qubits} bits come out like coin tosses and tell her nothing about the cat.${missing ? " Where the other half was lost, that qubit of the cat is gone for good." : ""}`;
  } else if ((!single && s < STEPS.turn) || bits === "ignore") {
    story = `Bob's qubits now hold ${missing ? "what came through of the cat" : "the cat"}, scrambled in one of ${scrambles} ways. He has no way to tell which, so to him it is noise. ${
      bits === "ignore" ? "The bits that would tell him never arrive, so the cat never does either." : `The ${2 * qubits} bits that say which travel like any message, no faster than light.`}`;
  } else if (!single && s < STEPS.there) {
    story = "Two bits for each qubit tell Bob what to undo: swap neighbouring stripes of the picture, turn over the colours of every other stripe, both, or nothing. Qubit by qubit the cat comes together.";
  } else {
    story = missing ? `${some} lost, and the ${missing === 1 ? "digit" : "digits"} ${names(lost, order, qubits)} of each pixel's address with ${missing === 1 ? "it" : "them"}. Bob has a coin there instead, so the cat lies on top of itself, shifted by that much.${worn ? " The other pairs were worn, which adds noise." : ""}`
      : worn ? `The cat has arrived, but every worn pair left some noise in it. In colour is the share in which all ${qubits} pairs did their part, ${(100 * intact / complete).toFixed(0)}%. The rest is grey.`
        : "Bob's qubits are now in the state that Alice's were in. No matter came across, only the state, onto qubits that Bob had all along. If he looked now, he would find a single pixel.";
  }
  return {
    story,
    figure: [bits === "use" ? `${(100 * intact).toFixed(1)}%` : "0%", bits === "use" ? `chance that all ${qubits} pairs ${loss > 0 && !again ? "arrived and " : ""}did their part, which puts the whole cat right` : "of the cat arrives without the bits"],
    key: `The chance that every pair does its part, for 1 qubit and for the ${qubits} of the cat. The more qubits, the better each pair has to be.`,
    rows: [
      ["Pixels, and qubits that hold them", `${whole(n)}, ${qubits}`],
      ["Used up: shared pairs", again && loss > 0 ? `${(qubits / (1 - loss)).toFixed(1)} on average` : String(qubits)],
      ...(loss > 0 && !again ? [["Runs that lose no pair", `${(100 * complete).toFixed(1)}%`]] : []),
      ["Sent: ordinary bits", String(2 * qubits)],
      ["Times that Bob waits for bits", bits === "ignore" ? "they never come" : single ? `${qubits}, one after another` : "1, all at once"],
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

/**
 * Where all goes: `at`, the two squares as [x, y], of the side `side`; `circuit`, its box, between them or under them where the picture is narrow; and
 * `log`, its box and how many lines it has. Where there is no room, the circuit is null, and the squares keep only a few lines between them.
 */
function place(w, h, { head, room, small, qubits, fast }) {
  const top = (head ? head + 33 : 32) + 22;
  const bottom = h - Math.max(room, 6) - 22;
  const high = bottom - top;
  if (small) {
    const most = (w - 24 - 14) / 2;
    const least = qubits * 11.5;
    const under = Math.min(Math.max(high - 28 - most, fast ? 20 + 17 * 3 : least), fast ? 20 + 17 * 8 : qubits * 24);
    const side = Math.min(most, high - 28 - under);
    if (side >= 76) {
      const y = top + (high - side - 28 - under) / 2;
      const box = [12, y + side + 28, w - 24, under];
      return { side, at: [[w / 2 - 7 - side, y], [w / 2 + 7, y]], circuit: fast ? null : box, log: fast ? { box, lines: linesFor(under) } : null, bare: false };
    }
    const alone = Math.min((w - 24 - 64) / 2, high);
    const y = top + (high - alone) / 2;
    return { side: alone, at: [[12, y], [w - 12 - alone, y]], circuit: null, log: null, bare: true };
  }
  const between = Math.min(Math.max(0.34 * w, 230), 400);
  const side = Math.min((w - 24 - 12 - between) / 2, high);
  const lines = linesFor(high - side - 12);
  const under = lines ? 12 + 20 + 17 * lines : 0;
  const y = top + (high - side - under) / 2;
  const gap = Math.min(w - 24 - 2 * side, 520);
  const [a, b] = [(w - gap) / 2 - side, (w + gap) / 2];
  return { side, at: [[a, y], [b, y]], circuit: [a + side + 6, y, gap - 12, side], log: lines ? { box: [12, y + side + 34, w - 24], lines } : null, bare: false };
}

export function drawCat(c, { frame, params, theme, w, h, keep, room, head = 0 }) {
  const { s, fast, single, rows, qubits, gone, right, quality } = frame;
  const small = w < 620;
  const { side, at, circuit, log, bare } = place(w, h, { head, room, small, qubits, fast });
  const cut = params.bits === "ignore";
  c.textBaseline = "middle";
  if (fast) step(c, { w, y: (head ? head + 20 : 19), theme, list: [["", small ? "One look, one dot, a new cat each time" : "One run, one look, one dot. Then a new cat"]], now: 0 });
  else if (single) {
    const on = rows.find((it) => it.busy);
    step(c, { w, y: (head ? head + 20 : 19), theme, now: !gone ? 0 : !on ? (cut ? 2 : 3) : on.sent <= 0 ? 1 : on.told ? 3 : 2, list: [["1", "The cat is a state"], ["2", "Alice measures one"], ["3", cut ? "Its bits are lost" : "Its bits travel"], ["4", "Bob puts it right"]] });
  } else step(c, { w, y: (head ? head + 20 : 19), theme, now: s < STEPS.ask ? 0 : s < STEPS.send ? 1 : s < STEPS.turn || cut ? 2 : 3, list: [["1", "The cat is a state"], ["2", "Alice measures it"], ["3", cut ? "The bits are lost" : "The bits travel"], ["4", "Bob puts it right"]] });

  const said = fast ? ["the state that is sent", cut ? "his looks, without the bits" : "his looks, a dot each"] : [
    !gone ? "the original" : gone < qubits ? `${gone} of ${qubits} ${side < 140 ? "" : "qubits "}measured` : "nothing left of the cat",
    !gone ? "says nothing yet" : !right ? side < 140 ? "scrambled" : "scrambled, but which way?" : right < qubits ? `${right} of ${qubits} ${side < 140 ? "" : "qubits "}put right` : frame.lost.some(Boolean) ? "the cat, on top of itself" : quality < 0.995 ? "the cat, and noise" : "the cat"];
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

  if (circuit) {
    drawCircuit(c, theme, frame, circuit, { cut, seconds: lastsOf(params) });
    if (!small) {
      c.textAlign = "center";
      c.font = `13px ${SANS}`;
      c.fillStyle = theme.soft;
      const middle = circuit[0] + circuit[2] / 2;
      c.fillText(single && !fast ? "one by one: measure, tell, turn" : `${qubits} times: measure, tell, turn`, middle, circuit[1] - 12);
      c.fillText(cut ? "the bits never arrive" : `${2 * qubits} ordinary bits in all`, middle, circuit[1] + circuit[3] + 13);
    }
  }
  if (log) drawLog(c, theme, frame, log.box, { lines: log.lines, small });
  if (!bare) return;

  // Where there is no room for the circuit: the pairs, one for each qubit and gone once used, and the wire for the bits.
  const ends = [at[0][0] + side + 8, at[1][0] - 8];
  const middle = at[0][1] + side / 2;
  const put = (u, off) => [ends[0] + u * (ends[1] - ends[0]), middle + off];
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
  if (!gone || fast) c.fillText(`${qubits} pairs`, ...put(0.5, -spread * 0.56 - 16));
  c.fillText(cut ? "wire cut" : "bits", ...put(0.5, wire + 22));
  if (!fast && !single && gone === qubits && s < STEPS.turn + 0.015) {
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
export function chartCat(c, { frame: { qubits, quality, intact, whole: complete }, params, w, h, theme }) {
  const [x, y] = [(q) => 6 + q * (w - 12), (f) => h - 8 - f * (h - 16)];
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  const line = (n) => Array.from({ length: 61 }, (_, i) => [x(i / 60), y(complete ** (n / qubits) * qm.teleport.intact(i / 60, n))]);
  polyline(c, line(1), theme.soft, 1.5, [5, 5]);
  polyline(c, line(qubits), theme.strong, 1.5);
  polyline(c, [[x(quality), 0], [x(quality), h]], theme.line, 1);
  disc(c, x(quality), y(params.bits === "use" ? intact : 0), 4, theme.strong);
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  c.fillText("1 qubit", x(0.12), y(complete ** (1 / qubits) * qm.teleport.intact(0.3, 1)) - 8);
  c.textAlign = "right";
  c.fillText(`${qubits} qubits`, x(0.8), y(0.3));
}
