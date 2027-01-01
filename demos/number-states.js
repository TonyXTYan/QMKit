// A box of light and the question how many photons are in it. Atoms fly through one by one, and each can be asked one thing: is the number
// one of these? Every answer takes numbers away until one is left. Photons can also be put in and taken out. In greys: only counts here.

import { qm } from "./kit/qm.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, percent, polyline } from "./kit/draw.js";
import { gentle } from "./kit/gentle.js";
import { inTurn } from "./kit/effects.js";
import { canvas } from "./kit/pictures.js";

const { PI, abs, cos, exp, floor, log, log2, max, min, round } = Math;
export const SIZE = 128; // numbers of photons that are kept account of
const SHOWN = 24; // and those that have a bar
const UNHURRIED = 8; // beats between two of the best questions
const PACE = 6; // beats a second
const EASE = 3; // beats in which the bars go to their new heights
const FLIGHT = 5; // beats that an atom flies on either side of the box
const PAST = 400; // beats that the chart goes back
const SURE = 0.99;
const COMBS = [2, 4, 8, 16, 32];
const ALL = [...COMBS, 64, SIZE]; // with the widest, no two numbers look the same

// --- chances of each number of photons --------------------------------------------------------------------------------------------------
const scaled = (p) => {
  const sum = p.reduce((a, b) => a + b, 0);
  return p.map((v) => v / sum);
};
export const meanOf = (p) => p.reduce((sum, v, n) => sum + n * v, 0);
export const varianceOf = (p) => p.reduce((sum, v, n) => sum + n * n * v, 0) - meanOf(p) ** 2;
export const bitsOf = (p) => p.reduce((sum, v) => sum - (v > 0 ? v * log2(v) : 0), 0);

export function startOf({ light, bright, warm, exact }) {
  const at = (f) => scaled(Float64Array.from({ length: SIZE }, (_, n) => f(n)));
  if (light === "laser") return scaled(Float64Array.from(qm.fock.poisson(bright, Array.from({ length: SIZE }, (_, n) => n))));
  if (light === "lamp") return at((n) => (warm / (1 + warm)) ** n);
  if (light === "even") return at((n) => (n < 16 ? 1 : 0));
  return at((n) => (n === exact ? 1 : 0));
}
/** One photon more: a† on the light. The more there are, the more readily another joins them. Null if there is no room for it. */
export const added = (p) => (p[SIZE - 1] > 1e-3 ? null : scaled(p.map((_, n) => (n ? n * p[n - 1] : 0))));
/** One photon fewer: a on the light. Null if it is dark, and there is none to take. */
export const taken = (p) => (p[0] > 1 - 1e-9 ? null : scaled(p.map((_, n) => (n + 1 < SIZE ? (n + 1) * p[n + 1] : 0))));
/** How likely an atom says yes to n photons. The comb has a tooth at `shift` and at every `period` from there. `wrong` of the answers are read wrongly. */
export const yes = (n, { period, shift, wrong = 0 }) => wrong + (1 - 2 * wrong) * cos((PI * (n - shift)) / period) ** 2;
/** Where the combs of a stream stand, one atom after the other. */
const inStream = (period) => [0, 1, 2, 3].map((k) => (k * period) / 8);
/** What an answer leaves. */
export const after = (p, comb, answer) => scaled(p.map((v, n) => v * (answer ? yes(n, comb) : 1 - yes(n, comb))));

const LOGS = [0];
for (let n = 1; n < SIZE; n++) LOGS[n] = LOGS[n - 1] + log(n);
/** What leaks out while nobody looks: every photon by itself is still there with the chance `stay`. */
export function leaked(p, stay) {
  if (stay >= 1) return p;
  const out = new Float64Array(SIZE);
  const [a, b] = [log(stay), log(1 - stay)];
  for (let n = 0; n < SIZE; n++) {
    if (p[n] < 1e-15) continue;
    for (let m = n; m >= 0; m--) {
      const add = p[n] * exp(LOGS[n] - LOGS[m] - LOGS[n - m] + m * a + (n - m) * b);
      out[m] += add;
      if (add < 1e-18 && m < n * stay) break;
    }
  }
  return out;
}

const bits = (q) => (q <= 0 || q >= 1 ? 0 : -q * log2(q) - (1 - q) * log2(1 - q));
/** How much one atom tells on average, in bits: at most 1. */
export function worth(p, comb) {
  let [all, noise] = [0, 0];
  for (let n = 0; n < SIZE; n++) {
    if (p[n] < 1e-9) continue;
    const q = yes(n, comb);
    all += p[n] * q;
    noise += p[n] * bits(q);
  }
  return bits(all) - noise;
}
/** The comb that tells the most, where `wrong` of the answers are read wrongly. */
export function best(p, wrong = 0) {
  let [most, found] = [-1, null];
  for (const period of ALL) {
    for (let shift = 0; shift < period / 2; shift += 0.5) { // half a period on, yes and no only change places
      const w = worth(p, { period, shift, wrong });
      if (w > most + 1e-9) [most, found] = [w, { period, shift }];
    }
  }
  return found;
}

// --- the run ----------------------------------------------------------------------------------------------------------------------------
export class LightBox {
  t = 0;
  beat = 0;
  atoms = 0;
  settled = null; // atoms it took to come down to one number
  told = 0;
  answers = []; // the latest, as { at, yes }
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.params = params;
    this.p = startOf(params);
    this.unknown = bitsOf(this.p);
    this.event = { kind: "start" };
    this.was = null;
    this.past = [meanOf(this.p)];
  }
  /** The questions, the light's way out and who asks may change while the light stays. Whoever starts to ask gets a new box. */
  set(params, changed) {
    if (changed.some((k) => !["period", "shift", "leak", "ask", "wrong", "every"].includes(k)) || (changed.includes("ask") && params.ask === "you")) return false;
    this.params = params;
    this.next = null;
    return true;
  }
  /** The question for the next atom. */
  get comb() {
    const { ask, period, shift, wrong = 0 } = this.params;
    const of = wrong ? { wrong: wrong / 100 } : {};
    if (ask === "best") return (this.next ??= { ...best(this.p, wrong / 100), ...of });
    return { period, shift: ask === "you" ? shift % period : inStream(period)[this.atoms % 4], ...of };
  }
  advance(by) {
    this.t += by;
    const { ask, leak, every = UNHURRIED } = this.params;
    while (this.beat < floor(this.t + 1e-6)) {
      this.beat++;
      if (leak > 0) {
        this.p = leaked(this.p, exp(-leak));
        this.next = null;
      }
      if (ask === "steady" || (ask === "best" && this.beat % every === 0)) this.#ask(this.beat);
      this.past.push(meanOf(this.p));
      if (this.past.length > PAST) this.past.shift();
    }
  }
  /** Sends one atom through the box and looks what it says. */
  send() {
    this.#ask(this.t);
  }
  #ask(at) {
    const { comb, p } = this;
    const chance = p.reduce((sum, v, n) => sum + v * yes(n, comb), 0);
    const answer = this.random() < chance;
    this.atoms++;
    this.told++;
    this.#to(after(p, comb, answer), { kind: "asked", at, comb, yes: answer, chance: answer ? chance : 1 - chance, gained: bitsOf(p) - bitsOf(after(p, comb, answer)) });
    this.before = null;
    this.answers = [...this.answers.slice(-47), { at, yes: answer }];
    if (this.settled === null && max(...this.p) >= SURE) this.settled = this.atoms;
  }
  #to(p, event) {
    this.was = this.p;
    this.p = p;
    this.next = null;
    this.event = event;
  }
  /** One photon in, or one out. */
  change(what) {
    const next = what === "add" ? added(this.p) : taken(this.p);
    this.told++;
    if (!next) {
      this.event = { kind: what === "add" ? "full" : "dark", at: this.t };
      return;
    }
    const { p, event } = this;
    const twice = ["add", "take"].includes(event.kind) && event.kind !== what && !event.twice;
    this.#to(next, { kind: what, at: this.t, twice, from: meanOf(p), to: meanOf(next), wide: varianceOf(p) / max(meanOf(p), 1e-9), first: twice ? event.from : null });
    this.before = p;
  }
  frame() {
    const { t, p, was, event, answers, atoms, settled, comb, told, before, params: { ask, every = UNHURRIED }, unknown } = this;
    const shown = (list) => list && Float64Array.from(list.slice(0, SHOWN));
    const likely = p.reduce((at, v, n) => (v > p[at] ? n : at), 0);
    return {
      p: shown(p), was: event.at !== undefined && ask !== "steady" && t - event.at < EASE ? shown(was) : null, before: shown(before),
      beyond: p.slice(SHOWN).reduce((a, b) => a + b, 0),
      comb, event, answers, atoms, settled, told, likely, sure: p[likely], mean: meanOf(p), variance: max(varianceOf(p), 0), bits: max(bitsOf(p), 0), unknown,
      worth: worth(p, comb), past: Float64Array.from(this.past), beat: this.beat,
      due: ask === "steady" ? [1, 2, 3, 4, 5].map((k) => this.beat + k) : ask === "best" ? [(floor(this.beat / every) + 1) * every] : [],
    };
  }
}

// --- the page -----------------------------------------------------------------------------------------------------------------------------
const mine = (p) => p.ask === "you";
/** Where the atoms fly, where the bars stand and where the comb is. */
export function layout({ w, h, room = 0, head = 0 }, params, hands) {
  const [left, right] = [w < 620 ? 12 : max(30, (w - 900) / 2), w - (w < 620 ? 12 : max(30, (w - 900) / 2))];
  const chips = hands && mine(params) ? 38 : 0;
  const bottom = h - room - (room && w < 680 ? 52 : 0) - 10; // on a phone the buttons take two rows
  const top = head + 8;
  const lane = min(64, 0.17 * (bottom - top));
  const comb = min(54, 0.16 * (bottom - top));
  const teeth = { y: bottom - chips - comb, h: comb };
  const cell = (right - left) / SHOWN;
  return { left, right, cell, lane: { y: top, h: lane }, bars: { y: top + lane + 26, base: teeth.y - 26 }, teeth, chips: chips && { y: bottom - 30, h: 30 }, x: (n) => left + (n + 0.5) * cell };
}
const wrapped = (shift, period) => ((shift % period) + period) % period;
function combsAt(on) {
  const wide = min((on.right - on.left - 8 * (COMBS.length - 1)) / COMBS.length, 110);
  const from = (on.left + on.right - COMBS.length * wide - 8 * (COMBS.length - 1)) / 2;
  return COMBS.map((period, k) => ({ period, x: from + k * (wide + 8), y: on.chips.y, w: wide, h: on.chips.h }));
}
const onComb = (p, state) => {
  const { left, right, teeth } = layout(state, state.params, true);
  return p.x >= left && p.x <= right && p.y >= teeth.y - 10 && p.y <= teeth.y + teeth.h + 6;
};
const aim = (p, on, { period }, view) => view.set({ shift: wrapped(round(2 * ((p.x - on.left) / on.cell - 0.5)) / 2, period) });
const hand = gentle({
  cursor: "default",
  down(p, state, view) {
    const { params } = state;
    if (!mine(params)) {
      if (!onComb(p, state)) return false;
      view.set({ ask: "you" }); // whoever takes hold of the comb asks from now on
      state.keep.aiming = true;
      aim(p, layout(state, params, true), params, view);
      return true;
    }
    const on = layout(state, params, true);
    const chip = combsAt(on).find((it) => p.x >= it.x && p.x <= it.x + it.w && p.y >= it.y - 6 && p.y <= it.y + it.h + 6);
    if (chip) {
      view.set({ period: chip.period, shift: wrapped(params.shift, chip.period) });
      return "loose";
    }
    if (p.y < on.bars.y || p.y > on.teeth.y + on.teeth.h + 6 || p.x < on.left || p.x > on.right) return false;
    state.keep.aiming = true;
    aim(p, on, params, view);
    return true;
  },
  move: (p, state, view) => state.keep.aiming && void aim(p, layout(state, state.params, true), state.params, view),
  up: (_, { keep }) => void (keep.aiming = false),
  cancel: (_, { keep }) => void (keep.aiming = false),
  /** Left and right move the comb, up and down make it wider or narrower, and Enter sends an atom. */
  key(key, { params }, view) {
    if (!mine(params)) return false;
    const { period, shift } = params;
    const by = { ArrowLeft: -0.5, ArrowRight: 0.5 }[key];
    const wider = { ArrowUp: 1, ArrowDown: -1 }[key];
    if (by) view.set({ shift: wrapped(shift + by, period) });
    else if (wider) {
      const next = COMBS[min(max(COMBS.indexOf(period) + wider, 0), COMBS.length - 1)];
      view.set({ period: next, shift: wrapped(shift, next) });
    } else if (key === "Enter" || key === " ") {
      view.act("send");
      view.play();
    } else return false;
    return true;
  },
}, { takes: (p, state) => mine(state.params) || onComb(p, state) });

function draw(c, state) {
  const { frame, params, theme, t, still, hands } = state;
  const { p, was, before, beyond, comb, event, sure, likely, due, answers } = frame;
  const on = layout(state, params, hands);
  const { left, right, cell, bars, teeth, x } = on;
  const stream = params.ask === "steady"; // its questions change too fast to look at one by one
  c.textBaseline = "middle";
  flight(c, on, { theme, t, due, answers, still, box: (left + right) / 2 });

  // The bars, each parted by what the next atom would say: bright for yes, dim for no.
  const s = was && !still ? min(max((t - event.at) / EASE, 0), 1) : 1;
  const eased = s * s * (3 - 2 * s);
  const tall = (n) => (was ? was[n] + (p[n] - was[n]) * eased : p[n]);
  let top = 0.2;
  for (let n = 0; n < SHOWN; n++) top = max(top, tall(n), before?.[n] ?? 0);
  const k = (bars.base - bars.y) / (1.12 * top);
  const gap = min(0.12 * cell, 4);
  for (let n = 0; n < SHOWN; n++) {
    const high = tall(n) * k;
    const share = stream ? 1 : yes(n, comb);
    const [at, wide] = [left + n * cell + gap, cell - 2 * gap];
    c.fillStyle = theme.line;
    c.fillRect(at, bars.base - high, wide, high);
    c.fillStyle = theme.bar;
    c.fillRect(at, bars.base - high * share, wide, high * share);
    if (high > 1) polyline(c, [[at, bars.base - high], [at + wide, bars.base - high]], theme.strong, 1.5);
    if (before && before[n] * k > 1) {
      const y = bars.base - before[n] * k;
      polyline(c, [[at, bars.base], [at, y], [at + wide, y], [at + wide, bars.base]], theme.soft, 1, [3, 3]);
    }
  }
  polyline(c, [[left, bars.base], [right, bars.base]], theme.rule, 1);
  c.textAlign = "center";
  const every = cell > 19 ? 1 : 4;
  for (let n = 0; n < SHOWN; n++) {
    const only = n === likely && sure >= SURE;
    if (n % every && !only) continue;
    if (every > 1 && sure >= SURE && !only && abs(n - likely) < 2) continue;
    c.font = only ? `700 17px ${SANS}` : `12px ${SANS}`;
    c.fillStyle = only ? theme.ink : theme.soft;
    c.fillText(String(n), x(n), bars.base + 13);
  }
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  c.fillText("Photons in the box, and how likely", left, bars.y - 13);
  if (beyond > 0.005) {
    c.textAlign = "right";
    c.fillText(`${percent(beyond)} for ${SHOWN} or more`, right, bars.y + 6);
  }

  // The comb: how likely an atom says yes, for each number. A stream takes four of them in turn.
  const y = (v) => teeth.y + teeth.h * (1 - 0.92 * v);
  const curve = (it) => Array.from({ length: 8 * SHOWN + 1 }, (_, i) => [left + (i * cell) / 8, y(yes(i / 8 - 0.5, it))]);
  if (stream) {
    for (const shift of inStream(comb.period)) polyline(c, curve({ period: comb.period, shift }), theme.rule, 1.25);
    return;
  }
  const line = curve(comb);
  c.beginPath();
  c.moveTo(left, teeth.y + teeth.h);
  for (const at of line) c.lineTo(...at);
  c.lineTo(right, teeth.y + teeth.h);
  c.closePath();
  c.fillStyle = theme.well;
  c.fill();
  polyline(c, line, theme.soft, 1.5);
  for (let n = 0; n < SHOWN; n++) disc(c, x(n), y(yes(n, comb)), min(3, cell / 5), p[n] > 0.002 ? theme.strong : theme.rule);
  if (!on.chips) return;
  for (const it of combsAt(on)) {
    const now = it.period === comb.period;
    if (now) {
      c.fillStyle = theme.ink;
      c.fillRect(it.x, it.y, it.w, it.h);
    }
    c.strokeStyle = theme.rule;
    c.lineWidth = 1;
    c.strokeRect(it.x, it.y, it.w, it.h);
    c.fillStyle = now ? theme.paper : theme.ink;
    c.textAlign = "center";
    c.fillText(it.w < 84 ? ordinal(it.period) : `Every ${ordinal(it.period)}`, it.x + it.w / 2, it.y + it.h / 2);
  }
}
const ordinal = (n) => `${n}${{ 2: "nd", 32: "nd" }[n] ?? "th"}`;

/** The atoms on their way through the box, which each leaves for one of two detectors. */
function flight(c, { left, right, lane }, { theme, t, due, answers, still, box }) {
  const y = lane.y + lane.h / 2;
  const up = lane.h / 2 - 8;
  const wide = min(30, 0.07 * (right - left));
  const [from, to] = [left + 4, right - 44];
  const fork = box + wide + 0.35 * (to - box - wide);
  polyline(c, [[from, y], [fork, y]], theme.line, 1);
  for (const s of [-1, 1]) {
    polyline(c, [[fork, y], [to, y + s * up]], theme.line, 1);
    const last = answers.at(-1);
    const lit = last && last.yes === (s < 0) && (still || (t - last.at > FLIGHT * 0.9 && t - last.at < FLIGHT * 2) || answers.some((a) => a.yes === (s < 0) && abs(t - a.at - FLIGHT) < 0.7));
    disc(c, to + 7, y + s * up, 6, lit ? theme.strong : theme.well, theme.soft, 1.5);
    c.font = `${lit ? "600 " : ""}13px ${SANS}`;
    c.textAlign = "left";
    c.fillStyle = lit ? theme.ink : theme.soft;
    c.fillText(s < 0 ? "yes" : "no", to + 19, y + s * up);
  }
  // Two mirrors with the light between them.
  c.fillStyle = theme.veil(0.12);
  c.fillRect(box - wide, y - up, 2 * wide, 2 * up);
  for (const s of [-1, 1]) polyline(c, [[box - wide, y + s * (up + 2)], [box + wide, y + s * (up + 2)]], theme.ink, 3);
  const dot = (s, answer) => {
    if (s < 0) return disc(c, box + s * (box - from), y, 3.5, theme.strong);
    const at = box + s * (to - box);
    disc(c, at, at < fork ? y : y + ((answer ? -1 : 1) * up * (at - fork)) / (to - fork), 3.5, theme.strong);
  };
  for (const at of due) if (at - t < FLIGHT && at > t) dot((t - at) / FLIGHT);
  for (const { at, yes: answer } of answers) if (t - at >= 0 && t - at < FLIGHT) dot((t - at) / FLIGHT, answer);
}

/** The number of photons on average, as it went. Where the light has come down to one number, it is a staircase. */
function history(c, { frame: { past }, theme, w, h }) {
  const top = max(4, Math.ceil(max(...past) + 0.4));
  const y = (v) => h - 8 - (v / top) * (h - 16);
  const step = top > 24 ? 8 : top > 10 ? 4 : top > 5 ? 2 : 1;
  c.font = `12px ${SANS}`;
  c.textAlign = "right";
  c.textBaseline = "middle";
  for (let n = 0; n <= top; n += step) {
    polyline(c, [[26, y(n)], [w, y(n)]], theme.line, 1);
    c.fillStyle = theme.soft;
    c.fillText(String(n), 18, y(n));
  }
  polyline(c, Array.from(past, (v, i) => [26 + (i * (w - 28)) / (PAST - 1), y(v)]), theme.strong, 1.75);
}

const NOTHING = { body: "knock", pitch: 165, seconds: 0.3, loud: 0.32 };
const LIGHTS = {
  laser: ({ bright }) => `Laser light with ${bright.toFixed(1)} photons on average. It has no number of photons of its own: every bar is the chance to count that many.`,
  lamp: ({ warm }) => `Light from something warm, ${warm.toFixed(1)} photons on average. No photon at all is always the likeliest, with a long tail of many at once.`,
  even: () => "Anything from 0 to 15 photons, all alike. Four yes-or-no questions would do, if each of them parted what is left in half.",
  exact: ({ exact, leak }, asked) => (asked && leak > 0 ? `It began with exactly ${exact}. Photons leak out and nobody sees one go, so the number has to be found again and again.` : `Exactly ${exact} ${exact === 1 ? "photon" : "photons"}: a number state, or Fock state. Every atom agrees, and asking changes nothing.`),
};
const ASKS = {
  steady: " A stream of atoms flies through, each asked about another set of numbers, and together they close in on one.",
  best: " Each atom is asked the question that tells the most, given all the answers so far.",
  you: " Pick how far apart the teeth of the comb are, drag it over the numbers to ask about, and send an atom. A question is good if it parts the bars into bright ones and dim ones.",
};
const counted = (n) => `${n} ${n === 1 ? "atom" : "atoms"}`;
const one = (v) => v.toFixed(1);
const twice = {
  add: "First one out, then one in: now there is no chance at all of an empty box, for the photon that you put in is there for certain. Start again and try it the other way round.",
  take: "First one in, then one out, and yet the light is not what it was, except for laser light with very many photons or an exact number. The other way round gives another light again: these two steps do not commute.",
};

export default define({
  name: "number-states",
  title: "Count the photons",
  tab: "Number states",
  kind: "games",
  shape: "tall",
  line: "Ask atoms how many photons are in a box, until only one number is left.",
  thumb: { from: 0, to: 64, seconds: 8, width: 440 },
  modes: "ask",
  params: {
    ask: choice("Who asks the atoms", [["steady", "Steady stream"], ["best", "Best questions"], ["you", "You ask"]], "steady"),
    light: choice("The light in the box", [["laser", "Laser light"], ["lamp", "Lamp light"], ["even", "0 to 15, all alike"], ["exact", "An exact number"]], "laser"),
    bright: range("Photons on average", [0.5, 12, 0.5], 5, { text: one, when: (p) => p.light === "laser" }),
    warm: range("Photons on average, $\\bar n$", [0.5, 5, 0.5], 3, { text: one, when: (p) => p.light === "lamp" }),
    exact: range("Photons", [0, 15, 1], 4, { whole: true, when: (p) => p.light === "exact" }),
    period: choice("An atom says yes to every", COMBS.map((n) => [n, `${ordinal(n)} number`]), 16, { when: (p) => p.ask !== "best" }),
    shift: range("The first number it says yes to", [0, 31.5, 0.5], 0, { text: (v, p) => String(p ? wrapped(v, p.period) : v), when: mine }),
    leak: range("Photons leak out", [0, 0.02, 0.0005], 0.0015, { text: (v) => (v ? `each after ${round(1 / (v * PACE))} s or so` : "never") }),
    wrong: range("Answers read wrongly", [0, 40, 1], 0, {
      advanced: true, text: (v) => `${round(v)}%`, note: "How often yes is heard as no, or no as yes. The reckoning knows how often, so it takes more answers to be sure.",
    }),
    every: range("Beats between the best questions", [1, 24, 1], UNHURRIED, { advanced: true, whole: true, text: (v) => String(round(v)), off: ({ ask }) => ask !== "best", note: `There are ${PACE} beats in a second.` }),
  },
  presets: {
    "Guess the number": { ask: "you", light: "even", period: 2, shift: 0, leak: 0 },
    "Take one from lamp light": { ask: "you", light: "lamp", warm: 3, leak: 0 },
  },
  clock: { unit: "beats", rest: null, step: 1, most: 300, pace: () => PACE },
  still: 24,
  simulate: (params, { random }) => new LightBox(params, { random }),
  again: { label: "New box" },
  buttons: [
    { label: "Send an atom", act: "send", set: (p) => (mine(p) ? {} : { ask: "you" }), play: true, main: true },
    { label: "Add a photon", act: ["change", "add"], play: true },
    { label: "Take one", act: ["change", "take"], play: true },
  ],
  readings: ({ mean, variance, likely, sure, atoms, settled, bits: left }) => ({ mean, variance, likely, sure, atoms, settled, bits: left }),
  pictures: {
    stage: canvas(draw, {
      hand,
      hint: ({ ask }) => (ask === "you" ? "Drag the comb under the bars to ask something else." : null),
      label: "Atoms fly through a box of light into one of two detectors, yes or no. Below, a bar for each number of photons, and under the bars a comb that shows which numbers the next atom says yes to. When you ask, drag the comb, or use the arrow keys, and press Enter to send an atom.",
    }),
    chart: canvas(history, { label: "The mean number of photons as time went on" }),
  },
  sound: {
    says: "A tick for each atom, high for yes and low for no. A photon that is put in rings upwards, one that is taken out rings downwards, and a knock says that there was none to take, or no room.",
    hear: ({ frame: { answers, told, event } }, was) => {
      if (told === was.frame.told) return [];
      const last = was.frame.answers.at(-1)?.at ?? -1;
      const ticks = answers.filter(({ at }) => at > last).map(({ at, yes: answer }) => ({ body: "tick", pitch: answer ? 1500 : 850, loud: 0.3, side: answer ? 0.3 : -0.3, t: at }));
      return [...ticks, ...({
        add: inTurn([523, 784], { loud: 0.2, seconds: 0.5 }), take: inTurn([784, 523], { loud: 0.2, seconds: 0.5 }), dark: [NOTHING], full: [NOTHING],
      }[event.kind] ?? [])];
    },
  },
  words: [
    "Light in a box of mirrors need not hold any particular number of photons until something counts them. Each atom that flies through takes nothing away and says yes or no to one question about the number.",
    STORY,
  ],
  tell: ({ event, sure, likely, atoms, settled, mean, variance, bits: left, unknown, worth: tells, beyond }, params) => {
    const found = sure >= SURE;
    return {
      story: {
        start: () => `${LIGHTS[params.light](params)}${ASKS[params.ask]}`,
        asked: () => (found && settled !== null
          ? `${likely} ${likely === 1 ? "photon" : "photons"}. ${{ exact: "", laser: "Laser light had no number for the atoms to find out. Their answers brought it to this one, and another box would end on another. " }[params.light] ?? "Another box would end on another number. "}${params.leak > 0 ? "It stays until a photon leaks out, and then the atoms notice." : "Ask as often as you like, it stays."}`
          : params.ask === "you"
            ? `The atom said ${event.yes ? "yes" : "no"}, which had a chance of ${percent(event.chance)}. ${event.gained > 0.02 ? "What does not agree with it has shrunk." : "That told you next to nothing: move the comb so that it parts the bars that are left."}`
            : `${LIGHTS[params.light](params, true)}${ASKS[params.ask]}`),
        add: () => (event.twice ? twice.add : `One photon more, and now ${one(event.to)} on average after ${one(event.from)}. ${event.to - event.from > 1.05 ? "That is more than one, because light takes on another photon the more readily, the more are there already." : "The dashed bars are what it was."}`),
        take: () => (event.twice ? twice.take
          : event.to > event.from + 0.05 ? `You took a photon out, and now there are more: ${one(event.to)} on average after ${one(event.from)}. Light like this comes in bunches. That there was one to take says that the box was probably full.`
            : abs(event.to - event.from) < 0.05 ? `You took a photon out and nothing changed: still ${one(event.to)} on average. In laser light each photon comes by itself, so one of them says nothing about the others.`
              : `You took one photon out, and now there are ${one(event.to)} on average after ${one(event.from)}.`),
        dark: () => "The box is dark. There is no photon to take out.",
        full: () => `The box is full. Only numbers up to ${SIZE - 1} are kept account of here.`,
      }[event.kind](),
      figure: found ? [String(likely), `${likely === 1 ? "photon" : "photons"} in the box, ${percent(min(sure, 0.9999))} sure`] : [one(2 ** left), "numbers still in play, or as good as"],
      key: "How many photons there are on average, as time went on. Once it is down to one number, each photon that is lost makes a step.",
      rows: [
        ["Atoms sent", String(atoms)],
        ["Down to one number after", settled === null ? null : counted(settled)],
        ["Fewest that would do, on average", unknown < 0.05 ? null : `${one(unknown)}`],
        ["The next atom tells", found || params.ask === "steady" ? null : `${tells.toFixed(2)} bits`],
        ["Photons on average", mean.toFixed(2)],
        ["Spread, variance over mean", mean < 0.01 ? null : (variance / mean).toFixed(2)],
        [`${SHOWN} photons or more`, beyond > 0.005 ? percent(beyond) : null],
      ],
    };
  },
  leavesOut: "Warm surroundings, which would put photons in as well as let them out. Every atom takes the same time through the box, and only two of its levels count.",
  notes: [
    ["Try this", "Take Guess the number and see how few atoms you need: with sixteen numbers all alike, four are enough if you choose well. First ask for every 2nd number, which tells even from odd. Then take a photon out of lamp light, out of laser light and out of an exact number, and compare what is left."],
    ["How an atom asks", "The atom is in two states at once while it crosses the box, and each photon in there shifts the phase between the two by $\\varphi = 2\\pi/k$, without being absorbed. What comes out is yes with the chance $\\cos^2(\\varphi(n - n_0)/2)$: the comb, with a tooth at every $k$-th number from n₀. Laboratories choose $k$ by the time that an atom takes, and n₀ by the phase of a microwave pulse. Two numbers that lie $k$ apart look the same to such an atom, so 16 is enough for up to 15 photons, and lamp light with its long tail takes 32 or, among the best questions, more."],
    ["What an answer does", "The chance of each number is multiplied by the chance of that answer for this number, and all are scaled to add up to 1 again. While you ask, the bright part of each bar is what a yes leaves, and the dim part what a no leaves. Christine Guerlin and others in the group of Serge Haroche counted photons this way in 2007 (Nature 448, 889)."],
    ["One photon in, one photon out", "Adding one is the operator $a^{\\dagger}$, which makes the chance of $n + 1$ out of $n + 1$ times that of $n$, and taking one is a, which makes the chance of $n$ out of $n + 1$ times that of $n + 1$. Both are scaled again. In a laboratory each works only now and then and a detector tells when, and it is that case which is shown. Valentina Parigi and others did both, in either order, in 2007 (Science 317, 1890)."],
    ["Spread", "The variance of the number over its mean: 1 for laser light, 0 for an exact number, and $1 + \\bar n$ for lamp light."],
    ["Leaks", "Every photon by itself leaves after a while, at any moment as likely as at any other. Nobody sees it go. So a single bar slowly shares its height with its neighbour below, and the next atoms decide between the two. In all of this the phase of the light plays no part, so the chances of the numbers are the whole story."],
    ["Fewest that would do", "What is not known at the start, in bits. A yes or a no tells at most one bit, so no way of asking gets by with fewer atoms on average."],
  ],
});
