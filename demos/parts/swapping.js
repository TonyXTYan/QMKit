// Half of an entangled pair sent across, and entanglement swapped: one and the same act, told once from the end that receives and once from the middle.
// `Swapping` is the run and draws nothing, `drawSwap` its picture. demos/teleportation.js is made of it. Only results are drawn by chance.

import { SANS, count, disc, glow, polyline } from "../kit/draw.js";
import { qm } from "../kit/qm.js";
import { bound, bounce, ease, flash, step } from "./teleport-steps.js";

export const LASTS = 9; // seconds that a drawn run takes
const HALF = { ask: 0.2, send: 0.36, turn: 0.6, there: 0.72, look: 0.8 };
const FIRST = { ask: 0.24, look: 0.52, sort: 0.76 };
const LAST = { look: 0.24, ask: 0.52, sort: 0.76 };
export const stepsOf = ({ send, order }) => (send === "half" ? HALF : order === "last" ? LAST : FIRST);
export const AXES = ["x", "y", "z"];
const BITS = ["00", "01", "10", "11"];
const GATES = ["–", "Z", "X", "Y"]; // what Bob does after each answer

/** How the outer two qubits come out along x, y and z after each answer of the middle, a row each, with nothing done to them. */
export function expected({ send, quality, middle }) {
  const q = quality / 100;
  if (send === "half") return qm.teleport.swap(1, q); // the pair at home is perfect
  if (middle === "together") return qm.teleport.swap(q, q);
  return APART.map((s) => [0, 0, s * q * q]); // each looked at along z by itself: that says how the outer two are along z, and no more
}
/** How they come out where Bob has put his right, or with nobody told: one row for all runs. */
const settled = (rows, told) => AXES.map((_, k) => rows.reduce((sum, row, answer) => sum + row[k] * (told ? turnOf(answer)[k] : 1), 0) / 4);
const turnOf = (answer) => [0, 1, 2].map((k) => qm.teleport.fix([0, 1, 2].map((i) => +(i === k)), answer)[k]);
const APART = [1, -1, -1, 1]; // whether the middle's two bits are the same, looked at one by one
/** The signs that the runs of each heap are counted with: those of the entangled state that the answer names. Any fixed signs make a fair test. */
const signsOf = ({ send, middle }) => (send === "half" || middle === "together" ? qm.teleport.swap(1, 1) : APART.map((s) => [1, 1, s]));

export class Swapping {
  t = 0;
  n = 0; // runs drawn, one ahead of those that are over
  results = {}; // quality and what the middle does → what came out
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.#take(params);
    this.#empty();
    this.#run();
  }
  #take(params) {
    this.params = params;
    this.rows = expected(params);
    this.signs = signsOf(params);
    this.told = params.send === "half" && params.bits === "use";
    this.turns = [0, 1, 2, 3].map(turnOf);
    this.every = params.rate > 1 ? Math.round(params.rate * LASTS) : 1;
  }
  #empty() {
    this.sums = Array.from({ length: 4 }, () => [0, 0, 0]);
    this.runs = Array.from({ length: 4 }, () => [0, 0, 0]);
    this.from = Math.max(0, this.n - 1);
  }
  set(params, changed) {
    if (changed.some((k) => k === "send" || k === "pixels")) return false;
    this.#take(params);
    if (changed.some((k) => k !== "rate")) {
      this.#empty();
      this.now = this.#draw(this.now);
      if (this.shown.n === this.n - 1) Object.assign(this.shown, this.now);
    }
    return true;
  }
  /** One run: the middle's answer, one axis for both ends, and what each finds, + or −. */
  #draw({ answer, axis, luck }) {
    const right = this.rows[answer][axis] * (this.told ? this.turns[answer][axis] : 1);
    const same = luck[0] < (1 + right) / 2 ? 1 : -1;
    const left = luck[1] < 0.5 ? 1 : -1;
    return { answer, axis, luck, left, right: left * same, same };
  }
  #run() {
    this.now = this.#draw({ answer: Math.floor(this.random() * 4), axis: Math.floor(this.random() * 3), luck: [this.random(), this.random()] });
    if (this.n % this.every === 0) this.shown = { ...this.now, n: this.n };
    this.n++;
  }
  advance(by) {
    this.t += by;
    while (this.n <= Math.floor(this.t + 1e-9)) {
      const { answer, axis, same } = this.now;
      this.sums[answer][axis] += same;
      this.runs[answer][axis]++;
      const it = this.#kept();
      it.sums[answer][axis] += same;
      it.runs[answer][axis]++;
      this.#run();
    }
  }
  #kept() {
    const { quality, bits, middle } = this.params;
    const by = this.params.send === "half" ? bits : middle;
    return (this.results[`${quality} ${by}`] ??= { quality: quality / 100, by, sums: Array.from({ length: 4 }, () => [0, 0, 0]), runs: Array.from({ length: 4 }, () => [0, 0, 0]) });
  }
  frame() {
    const { t, n, from, every, params, rows, signs, told, sums, runs, shown } = this;
    const half = params.send === "half";
    const s = (t / every) % 1;
    const quality = params.quality / 100;
    const all = n - 1 - from;
    // One heap for whoever has only his own end, and four once the middle's answer sorts the runs.
    const heaps = half ? [{ expected: settled(rows, told), ...added(sums, runs) }] : [...rows.map((row, i) => ({ expected: row, sums: sums[i], runs: runs[i] })), { expected: settled(rows, false), ...added(sums, runs) }];
    const measured = strength(half, signs, sums, runs);
    return {
      s, half, quality, all, told, answer: shown.answer, axis: shown.axis, left: shown.left, right: shown.right,
      heaps: heaps.map(({ expected: e, sums: a, runs: b }) => ({ expected: e.slice(), found: a.map((v, k) => (b[k] ? v / b[k] : null)), error: b.map(errorOf(a)), runs: b.reduce((x, y) => x + y, 0) })),
      strength: measured?.value ?? null, error: measured?.error ?? null, expected: whole(half, told, rows, signs),
      results: Object.values(this.results).filter((r) => r.by === (half ? params.bits : params.middle)).flatMap((r) => {
        const it = strength(half, signs, r.sums, r.runs, 20);
        return it ? [{ quality: r.quality, ...it }] : [];
      }),
    };
  }
}
const added = (sums, runs) => ({ sums: AXES.map((_, k) => sums.reduce((a, row) => a + row[k], 0)), runs: AXES.map((_, k) => runs.reduce((a, row) => a + row[k], 0)) });
/** The standard error of a mean of ±1, with one of each added so that a few alike do not pass for certain. */
const errorOf = (sums) => (n, k) => {
  const mean = sums[k] / (n + 2);
  return Math.sqrt((1 - mean * mean) / (n + 3));
};
/** What the three correlations come to, each counted with the sign that the entangled state has: 3 at most, and never above 1 without entanglement. */
const whole = (half, told, rows, signs) => {
  if (half) return settled(rows, told).reduce((a, v, k) => a + v * signs[0][k], 0);
  return rows.reduce((a, row, i) => a + row.reduce((b, v, k) => b + v * signs[i][k], 0), 0) / 4;
};
function strength(half, signs, sums, runs, least = 1) {
  const heaps = half ? [added(sums, runs)] : sums.map((row, i) => ({ sums: row, runs: runs[i] }));
  if (heaps.some((heap) => heap.runs.some((n) => n < least))) return null;
  let [value, variance] = [0, 0];
  heaps.forEach((heap, i) => heap.runs.forEach((n, k) => {
    value += (signs[i][k] * heap.sums[k]) / n / heaps.length;
    variance += (errorOf(heap.sums)(n, k) / heaps.length) ** 2;
  }));
  return { value, error: Math.sqrt(variance) };
}

// --- words ------------------------------------------------------------------------------------------------------------------------
const pair = (q) => (q > 0.995 ? "an entangled pair" : bound(q) ? "a worn pair" : "a pair too worn to be entangled");
function halfStory({ s, answer, axis, left, right, quality }, { bits, rate }) {
  if (rate > 1) {
    return bits === "ignore" ? "Bob never hears the bits. His results and Charlie's then agree as often as not, whatever they measure. So Alice's measurement by itself cannot be noticed at Bob's end, and nothing outruns light."
      : bound(quality) ? "Charlie and Bob each measure along x, y or z, and compare. Their results agree far more, or less, than any two separate qubits allow. The entanglement that Charlie shared with Alice is now shared with Bob."
        : "This pair is so worn that no entanglement comes through. Bob's results still lean towards Charlie's, but two separate qubits could do as well.";
  }
  if (s < HALF.ask) return `Charlie's qubit is entangled with one of Alice's: neither has a state of its own, only the two together have. Alice also shares ${pair(quality)} with Bob. She wants him to have her half of the first.`;
  if (s < HALF.send) return "Alice measures her two qubits together. That ends both links at her end, and leaves " + (bound(quality) ? "Charlie's qubit entangled with Bob's" : quality ? "Charlie's qubit linked to Bob's, but too weakly to be entangled" : "no link between Charlie's qubit and Bob's") + ". She learns two bits, and nothing about Charlie's qubit.";
  if (s < HALF.turn || bits === "ignore") return `${bound(quality) ? "Charlie and Bob now share one of four entangled states" : quality ? "Charlie's and Bob's qubits are now linked in one of four ways, none of them entangled" : "Nothing links Charlie's and Bob's qubits, though the measurement still had one of four answers"}, and only the bits say which: ${BITS[answer]}. ${bits === "ignore" ? (bound(quality) ? "Without them nobody can find any entanglement, because the four mixed together have none." : "Without them, Bob's qubit is pure chance to everybody.") : "Until they arrive, Bob's results match Charlie's no better than chance."}`;
  if (s < HALF.look) return `The bits say ${BITS[answer]}, so Bob ${answer ? `gives his qubit half a turn about ${"zxy"[answer - 1]}` : "does nothing"}. ${quality > 0.995 ? "Now it is linked to Charlie's as Alice's was. The entanglement has moved, and Alice has none left." : bound(quality) ? `Now it is entangled with Charlie's, with ${Math.round(100 * quality)}% of the correlation that Alice's had. Alice has none left.`
    : quality ? `Only ${Math.round(100 * quality)}% of the correlation that Alice's had has come through. That is not entanglement: two separate qubits could do as well.` : "It makes no difference. Nothing of the link to Charlie's has come through."}`;
  return `A test: both measure along ${AXES[axis]}. Charlie finds ${left > 0 ? "+" : "−"} and Bob ${right > 0 ? "+" : "−"}. One run proves nothing, so the bars collect many.`;
}
function swapStory({ s, answer, axis, left, right, quality }, { order, middle, rate }) {
  const together = middle === "together";
  if (rate > 1) {
    return !together ? "The middle now looks at each of its qubits by itself. The runs can still be sorted, but only z comes out alike or opposite. That is no more than two coins can do that were laid down alike, so nothing is entangled."
      : quality * quality > 1 / 3 ? `The heap of all runs shows nothing. Sorted by the middle's answer it falls into four heaps, and in each the two are entangled, though they never met.${order === "last" ? " It makes no difference that the middle measured last." : ""}`
        : "Two worn pairs wear twice. Here so little is left that the two at the ends are no longer entangled.";
  }
  const link = `Two ${quality > 0.995 ? "entangled pairs" : bound(quality) ? "worn pairs" : "pairs too worn to be entangled"}, made apart. Alice has half of one and Bob half of the other, and the two other halves meet in the middle. Alice's and Bob's qubits have never been near each other.`;
  const ends = `Alice and Bob both measure along ${AXES[axis]}. She finds ${left > 0 ? "+" : "−"} and he ${right > 0 ? "+" : "−"}.`;
  const asks = together ? `The middle measures its two qubits together and finds ${BITS[answer]}, one of four entangled states.` : `The middle measures each of its qubits along z, by itself, and finds ${BITS[answer][0]} and ${BITS[answer][1]}.`;
  if (s < Math.min(FIRST.ask, LAST.look)) return link;
  if (s >= FIRST.sort) return `The run goes on heap ${BITS[answer]}. The heaps can only be told apart with the middle's answers, which travel no faster than light. All runs together show nothing at all.`;
  if (order === "last") {
    return s < LAST.ask ? `${ends} Both write it down, and their qubits are used up. By itself, each result is a coin toss.`
      : `Only now does the middle measure, and it finds ${together ? BITS[answer] : `${BITS[answer][0]} and ${BITS[answer][1]}`}. That changes nothing on Alice's and Bob's lists. It says which heap this run belongs to.`;
  }
  return s < FIRST.look ? `${asks} ${together ? bound(quality ** 2) ? `That leaves Alice's and Bob's in the same one${quality > 0.995 ? "" : ", with the wear of both pairs"}. They are entangled, and never met.` : "But the pairs were too worn for that to leave Alice's and Bob's entangled." : "That tells how Alice's and Bob's are along z, but it does not entangle them."}` : ends;
}
export function tellSwap(frame, params) {
  const { half, heaps, all, strength: found, error, expected: want, quality } = frame;
  const of = (v) => v.toFixed(2).replace("-", "−");
  return {
    story: (half ? halfStory : swapStory)(frame, params),
    figure: [found === null ? "–" : of(found), found === null ? "the three correlations added up, once there are enough runs. Above 1 means entangled" : `± ${error.toFixed(2)}, the three correlations added up. Above 1 means entangled, and 3 is the most`],
    key: `Line: expected. Dots: runs so far, for each quality that was tried. Dashed: 1, the most without entanglement.`,
    rows: [
      ["Expected", of(want)],
      [half ? "Along x, y, z, expected" : "Along $x$, $y$, $z$, all runs in one heap", heaps.at(-1).expected.map((v) => of(v + 0)).join(", ")],
      ["Entangled at the end", want > 1 + 1e-9 ? "yes" : half && params.bits === "ignore" && bound(quality) ? "not without the bits" : half || params.middle === "together" ? "no" : "no, whatever the pairs"],
      [half ? "What is left of a perfect pair" : "What is left after two worn pairs", `${Math.round(100 * (half ? quality : quality ** 2))}%`],
      ["Runs", count(all)],
    ],
  };
}

// --- pictures ---------------------------------------------------------------------------------------------------------------------
/** A wavy line for entanglement, straight or as an arc of the height `lift`. A plain dashed one is a link that is less than that. */
function link(c, theme, [x, y], [u, v], { lift = 0, strength: clear = 1, size = 5, share = 1 }) {
  if (!share) return;
  const wavy = bound(share);
  const long = Math.hypot(u - x, v - y) + 1.3 * Math.abs(lift);
  const waves = Math.max(3, Math.round(long / 34));
  const n = 14 * waves;
  polyline(c, Array.from({ length: n + 1 }, (_, i) => {
    const a = i / n;
    return [x + a * (u - x), y + a * (v - y) - 4 * lift * a * (1 - a) + (wavy ? size : 0) * Math.sin(2 * Math.PI * waves * a) * Math.min(1, 12 * a, 12 * (1 - a))];
  }), theme.veil(0.85 * clear), wavy ? 2 : 1.5, wavy ? [] : [3, 6]);
}
/** One heap of runs: a bar for each axis from −1, always opposite, to 1, always alike. */
function heap(c, theme, { expected: want, found, error, runs }, [x, y, w, h], { name, on, small }) {
  const zero = y + h / 2;
  if (on) {
    c.fillStyle = theme.well;
    c.fillRect(x, y - 4, w, h + 8);
    c.strokeStyle = theme.soft;
    c.lineWidth = 1;
    c.strokeRect(x, y - 4, w, h + 8);
  }
  polyline(c, [[x + 3, zero], [x + w - 3, zero]], theme.rule, 1);
  const wide = (w - 6) / 3;
  c.textAlign = "center";
  want.forEach((v, k) => {
    const mid = x + 3 + (k + 0.5) * wide;
    const thick = Math.min(wide * 0.56, 26);
    if (found[k] !== null && runs) {
      c.fillStyle = theme.bar;
      const top = zero - (found[k] * h) / 2;
      c.fillRect(mid - thick / 2, Math.min(zero, top), thick, Math.max(1, Math.abs(top - zero)));
      const [a, b] = [found[k] + error[k], found[k] - error[k]].map((e) => zero - (Math.min(Math.max(e, -1), 1) * h) / 2);
      polyline(c, [[mid, a], [mid, b]], theme.ink, 1.5);
    }
    const line = zero - (v * h) / 2;
    polyline(c, [[mid - thick * 0.75, line], [mid + thick * 0.75, line]], theme.strong, 1.5, [3, 3]);
    c.font = `${small ? 12 : 13}px ${SANS}`;
    c.fillStyle = theme.soft;
    c.fillText(AXES[k], mid, y + h + 13);
  });
  c.fillStyle = on ? theme.ink : theme.soft;
  c.font = `${small ? 12 : 13}px ${SANS}`;
  c.fillText(name, x + w / 2, y - 14);
}

export function drawSwap(c, { frame, params, theme, w, h, room, head = 0 }) {
  const { s, half, answer, axis, left, right, heaps, quality, told } = frame;
  const at = stepsOf(params);
  const fast = params.rate > 1;
  const small = w < 620;
  const together = params.middle === "together" || half;
  const cut = half && params.bits === "ignore";
  const top = (head ? head + 20 : 19);
  c.textBaseline = "middle";
  const first = params.order !== "last";
  if (fast) step(c, { w, y: top, theme, list: [["", half ? "Charlie and Bob compare many runs" : "Many runs, sorted by the middle's answer"]], now: 0 });
  else if (half) step(c, { w, y: top, theme, now: s < at.ask ? 0 : s < at.send ? 1 : s < at.turn || cut ? 2 : s < at.look ? 3 : 4, list: [["1", "Two pairs"], ["2", "Alice measures"], ["3", cut ? "The bits are lost" : "The bits travel"], ["4", "Bob puts it right"], ["5", "The test"]] });
  else step(c, { w, y: top, theme, now: s < Math.min(at.ask, at.look) ? 0 : s >= at.sort ? 3 : s < Math.max(at.ask, at.look) ? 1 : 2, list: [["1", "Two pairs"], ["2", first ? "The middle measures" : "The ends measure"], ["3", first ? "The ends measure" : "The middle measures"], ["4", "Sort the runs"]] });

  // The qubits in a row, and what joins them.
  const low = h - (room ? room + 9 : 6);
  const tall = low - top;
  const bars = Math.min(tall * 0.34, 170);
  const y = top + (tall - bars - 40) * (half ? 0.55 : 0.6);
  const edge = Math.max(34, 0.09 * w);
  const near = small ? 20 : 34; // half of what is between the middle two
  const middle = half ? 0.42 * w : 0.5 * w;
  const share = fast ? 1 : ease(s * LASTS, 1); // each pair is made in one place, and its halves go to the two ends
  const since = (from) => (fast ? Infinity : (s - from) * LASTS);
  const ends = [edge, middle - near, middle + near, w - edge];
  const xs = ends.map((x, i) => {
    const source = (ends[i < 2 ? 0 : 2] + ends[i < 2 ? 1 : 3]) / 2;
    return source + share * (x - source);
  });
  const r = small ? 9 : 12;
  const asked = !fast && s >= at.ask;
  const looked = !fast && s >= at.look;
  const lift = Math.min(y - top - 34, 0.24 * w, 90);
  const fade = (from) => Math.min(1, Math.max(0, (s - from) / 0.05));
  const worn = 0.3 + 0.7 * quality;
  const size = small ? 4 : 5;
  const gap = r + 4;
  const wave = (a, b, more) => xs[b] - xs[a] > 2 * gap + 20 && link(c, theme, [xs[a] + gap, y], [xs[b] - gap, y], { size, ...more });
  const [endsUsed, middleUsed] = [looked ? fade(at.look) : 0, asked ? fade(at.ask) : 0];
  const linked = 1 - Math.max(middleUsed, endsUsed);
  if (linked > 0) {
    wave(0, 1, { strength: linked * (half ? 1 : worn), share: half ? 1 : quality });
    wave(2, 3, { strength: linked * worn, share: quality });
  }
  c.font = `${small ? 12 : 13}px ${SANS}`;
  c.textAlign = "center";
  if (asked && together && (first || half)) {
    const clear = middleUsed * (1 - 0.65 * endsUsed);
    const left = half ? quality : quality * quality;
    link(c, theme, [xs[0], y - gap], [xs[3], y - gap], { lift: lift * 0.8, size, strength: clear * (half ? worn : worn * worn), share: left });
    c.fillStyle = theme.soft;
    if (!endsUsed && lift > 44) c.fillText(!left ? "no link" : !bound(left) ? (small ? "not entangled" : "linked, but not entangled") : half ? (told && s >= at.turn ? "entangled as Alice's was" : small ? "one of four links" : "entangled in one of four ways") : small ? "linked, and never met" : "entangled, though they never met", (xs[0] + xs[3]) / 2, y - gap - 0.8 * lift + (lift > 60 ? 22 : -14));
  }
  if (asked) {
    c.strokeStyle = theme.strong;
    c.lineWidth = 1.5;
    const grown = bounce(since(at.ask));
    const square = (x, wide, high) => c.strokeRect(x - (wide * grown) / 2, y - (high * grown) / 2, wide * grown, high * grown);
    if (together) square(middle, xs[2] - xs[1] + 2 * r + 16, 2 * r + 16);
    else for (const x of [xs[1], xs[2]]) square(x, 2 * r + 10, 2 * r + 10);
  }
  const sign = (v) => (v > 0 ? "+" : "−");
  xs.forEach((x, i) => {
    const end = i === 0 || i === 3;
    const done = end ? looked : asked;
    if (!done) glow(c, x, y, r * 2.1, theme);
    const turned = i === 3 && half && !cut && answer ? bounce(since(at.turn)) : 1;
    disc(c, x, y, r * turned, done ? theme.paper : theme.strong, theme.strong, 1.5);
    if (!done) return;
    c.fillStyle = theme.ink;
    c.font = `${small ? 13 : 16}px ${SANS}`;
    if (end) c.fillText(sign(i ? right : left), x, y + 0.5);
    else if (!together) c.fillText(BITS[answer][i - 1], x, y + 0.5);
    else disc(c, x, y, 2.5, theme.soft);
  });
  c.font = `${small ? 13 : 15}px ${SANS}`;
  c.fillStyle = theme.ink;
  const names = half ? ["Charlie", "Alice", "Bob"] : ["Alice", small ? "the middle" : "a station in the middle", "Bob"];
  if (asked) for (const x of together ? [middle] : [xs[1], xs[2]]) flash(c, x, y, together ? near + 3.5 * r : 3.5 * r, theme, since(at.ask));
  if (looked) for (const x of [xs[0], xs[3]]) flash(c, x, y, 3.5 * r, theme, since(at.look));
  [ends[0], middle, ends[3]].forEach((x, i) => c.fillText(names[i], i === 0 ? Math.max(x, 30) : x, y + r + 24));
  c.font = `${small ? 12 : 13}px ${SANS}`;
  c.fillStyle = theme.soft;
  if (looked) for (const x of [xs[0], xs[3]]) c.fillText(`along ${AXES[axis]}`, x, y + r + 42);
  if (asked && together) {
    const reach = half ? Math.min(1, Math.max(0, (s - at.send) / (at.turn - at.send))) : 0;
    const turn = half && !cut && s >= at.turn; // the bits have become the gate that they ask for
    if (!turn || s < at.look) {
      const x = middle + (half ? (cut ? Math.min(reach, 0.5) : reach) * (xs[3] - middle) : 0);
      const v = half ? y + r + 48 : y - r - 24;
      const [a, b] = [17, 11].map((size) => size * (turn && answer ? bounce(since(at.turn)) : 1));
      c.fillStyle = theme.paper;
      c.fillRect(x - a, v - b, 2 * a, 2 * b);
      c.strokeStyle = theme.strong;
      c.strokeRect(x - a, v - b, 2 * a, 2 * b);
      c.fillStyle = theme.ink;
      c.fillText((turn ? GATES : BITS)[answer], x, v + 0.5);
    }
  }

  // The runs so far.
  const n = heaps.length;
  const across = Math.min(w - 24, n === 1 ? 250 : 760);
  const each = across / n;
  const under = low - bars - 18;
  heaps.forEach((it, i) => heap(c, theme, it, [(w - across) / 2 + i * each + (n > 1 ? 4 : 0), under, each - (n > 1 ? 8 : 0), bars], {
    small, on: !fast && !half && s >= at.sort && i === answer,
    name: n === 1 ? (small ? "Charlie's and Bob's results" : "How alike Charlie's and Bob's results are") : i < 4 ? (i || small ? BITS[i] : `answer ${BITS[i]}`) : small ? "all" : "all in one heap",
  }));
  if (!small) {
    c.textAlign = "left";
    c.fillStyle = theme.soft;
    const x = (w - across) / 2 + across + 8;
    if (w - x > 50) {
      c.fillText("alike", x, under + 6);
      c.fillText("opposite", x, under + bars - 6);
    }
  }
}

/** What is left of the entanglement against the quality of the pairs. */
export function chartSwap(c, { frame: { half, results, quality }, params, w, h, theme }) {
  const [x, y] = [(q) => 6 + q * (w - 12), (v) => h - 8 - ((v + 0.15) / 3.25) * (h - 14)];
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  polyline(c, [[0, y(1)], [w, y(1)]], theme.soft, 1.5, [5, 5]);
  const most = half ? (params.bits === "use" ? 3 : 0) : params.middle === "together" ? 3 : 1;
  polyline(c, Array.from({ length: 61 }, (_, i) => [x(i / 60), y(most * (i / 60) ** (half ? 1 : 2))]), theme.strong, 1.5);
  polyline(c, [[x(quality), 0], [x(quality), h]], theme.line, 1);
  for (const r of results) {
    polyline(c, [[x(r.quality), y(Math.min(r.value + r.error, 3.1))], [x(r.quality), y(Math.max(r.value - r.error, -0.15))]], theme.strong, 1.5);
    disc(c, x(r.quality), y(Math.min(Math.max(r.value, -0.15), 3)), 4, theme.strong);
  }
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  c.fillText("entangled above this", 4, y(1) - 7);
}
