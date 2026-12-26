// A planet and its star, and what is kept: the angular momentum, the energy and, only for a pull that falls off as 1/r², the way that the orbit points. With m = 1, and k = 1 in m³/s²:
//
//   ℒ = ½ṙ² + k/r + β/r² + s cos 2φ / r³
//
// β is a small extra pull close by, s a star that is not round, and k can swell and shrink with time.

import { disc, polyline, signed } from "../kit/draw.js";
import { Glide, Steps, arrow, chart, linesOf, since, words } from "./glide.js";
import { drawSheet, say } from "./law-sheet.js";

const { PI, atan2, cos, hypot, max, min, round, sin, sqrt } = Math;
const STEP = 1 / 400;
const EVERY = 20;
const KEEP = 16;
const COLS = 7;
const BEAT = 0.55;
const FAR = 1.85; // half the height that shows, in metres
const dials = ({ extra, lopsided, fades }) => ({ extra, lopsided, fades });
export const WAYS = ["turn", "wait", "hidden"];
export const breaks = { turn: ["lopsided"], wait: ["fades"], hidden: ["extra", "lopsided", "fades"] };
export const holds = (p, way = p.orbit) => breaks[way].every((name) => !p[name]);

export class Orbit {
  t = 0;
  #n = 0;
  #steps = new Steps(STEP);
  constructor(params) {
    this.params = params;
    this.glide = new Glide(dials(params));
    this.past = [];
    this.seen = this.#look(-Infinity);
    this.#throw();
  }
  #throw() {
    const e = this.params.long;
    const near = 1.1 * (1 - e);
    const [c, s] = [cos(0.5), sin(0.5)]; // the way it points
    const v = sqrt((1 + e) / near);
    this.s = [near * c, near * s, -v * s, v * c];
    this.turns = 0;
    this.was = null;
    this.trail = [];
    this.#note();
  }
  #pull([x, y], { extra, lopsided, fades }, t) {
    const r2 = x * x + y * y;
    const r = sqrt(r2);
    const k = 1 + fades * sin(BEAT * t);
    const [c2, s2] = [(x * x - y * y) / r2, (2 * x * y) / r2];
    const inward = -k / r2 - (2 * extra) / (r2 * r) - (3 * lopsided * c2) / (r2 * r2);
    const round_ = (-2 * lopsided * s2) / (r2 * r2);
    return [(inward * x - round_ * y) / r, (inward * y + round_ * x) / r];
  }
  advance(by) {
    const to = this.#n + this.#steps.due(by);
    const w1 = 1 / (2 - 2 ** (1 / 3));
    const parts = [w1, 1 - 2 * w1, w1];
    while (this.#n < to) {
      const { s } = this;
      let t = this.t;
      for (const w of parts) {
        const h = w * STEP;
        s[0] += 0.5 * h * s[2];
        s[1] += 0.5 * h * s[3];
        const a = this.#pull(s, this.glide.at(t + h / 2), t + h / 2);
        s[2] += h * a[0];
        s[3] += h * a[1];
        s[0] += 0.5 * h * s[2];
        s[1] += 0.5 * h * s[3];
        t += h;
      }
      this.t = ++this.#n * STEP;
      if (this.#n % EVERY === 0) this.#note();
      const r = hypot(s[0], s[1]);
      if (r < 0.12 || r > 4.5) {
        this.past.push(Array(COLS).fill(NaN));
        this.#throw();
      }
    }
  }
  measure() {
    const { s: [x, y, u, v], t } = this;
    const now = this.glide.at(t);
    const speed = this.glide.rate(t);
    const r = hypot(x, y);
    const k = 1 + now.fades * sin(BEAT * t);
    const kd = now.fades * BEAT * cos(BEAT * t) + speed.fades * sin(BEAT * t);
    const [c2, s2] = [(x * x - y * y) / (r * r), (2 * x * y) / (r * r)];
    const L = x * v - y * u;
    const [move, store] = [0.5 * (u * u + v * v), -k / r - now.extra / (r * r) - (now.lopsided * c2) / r ** 3];
    const e = [(v * L) / k - x / r, (-u * L) / k - y / r];
    const a = this.#pull([x, y], now, t);
    const Ld = (-2 * now.lopsided * s2) / r ** 3;
    const [xr, yr] = [u / r - (x * (x * u + y * v)) / r ** 3, v / r - (y * (x * u + y * v)) / r ** 3];
    return {
      L, e, move, store, k,
      quantity: { turn: L, wait: move + store, hidden: e },
      rate: {
        turn: Ld, wait: -kd / r - speed.extra / (r * r) - (speed.lopsided * c2) / r ** 3,
        hidden: [(a[1] * L + v * Ld) / k - (v * L * kd) / (k * k) - xr, (-a[0] * L - u * Ld) / k + (u * L * kd) / (k * k) - yr],
      },
    };
  }
  #note() {
    const { t, s } = this;
    const { L, e, move, store } = this.measure();
    let way = atan2(e[1], e[0]); // which way it points, counted on past a whole turn
    if (this.was !== null) way += 2 * PI * round((this.was - way) / (2 * PI));
    this.was = way;
    this.past.push([t, L, move, store, move + store, (way * 180) / PI, hypot(...e)]);
    if (this.past.length > KEEP / STEP / EVERY + 1) this.past.shift();
    this.trail.push([...s]);
    if (this.trail.length > 700) this.trail.shift();
  }
  #look(when) {
    const { params, seen } = this;
    const terms = { motion: true, pull: true, extra: params.extra > 0, lopsided: params.lopsided > 0 };
    return {
      way: params.orbit, terms: Object.fromEntries(Object.entries(terms).map(([id, is]) => [id, since(seen?.terms[id], is, when)])),
      kept: Object.fromEntries(WAYS.map((it) => [it, since(seen?.kept[it], holds(params, it), when)])), fades: since(seen?.fades, params.fades > 0, when),
    };
  }
  set(params) {
    if (params.chapter !== this.params.chapter || params.long !== this.params.long) return false;
    const fresh = this.t === 0;
    this.params = params;
    this.glide.set(dials(params), this.t, fresh);
    this.seen = this.#look(fresh ? -Infinity : this.t);
    return true;
  }
  again() {
    this.past.push(Array(COLS).fill(NaN));
    this.#throw();
  }
  frame() {
    const history = Float64Array.from(this.past.flat());
    const trail = Float64Array.from(this.trail.flat());
    return { chapter: "orbit", t: this.t, at: [...this.s], seen: this.seen, changed: this.glide.changed, now: this.glide.at(this.t), ...this.measure(), every: EVERY * STEP, history, trail, spare: [history, trail] };
  }
}

// --- what stands on the sheet ----------------------------------------------------------------------------------------------------
const HOLD = {
  turn: { ask: "Turn the orbit by a small angle: each term changes by", quantity: "L_z", made: "L_z = r × r\u0307,   [equal areas in equal times]", adds: "Added up, that is how fast the angular momentum changes" },
  wait: { ask: "Let all of it happen a little earlier: each term changes by", quantity: "E", made: "E = ½r\u0307² − k/r − …", adds: "Added up, that is how fast the energy changes" },
  hidden: { ask: "The hidden one mixes places with speeds: beside a mere rate, each term changes by", quantity: "e", made: "e = r\u0307 × L/k − r/|r|,   [towards the nearest point]", adds: "Added up, that is how fast the orbit's arrow turns" },
};
const change = (minus, text, lands) => ({ minus, words: say(text), ...(lands ? { lands: say(lands) } : {}) });
const GIVES = {
  turn: { lopsided: change(true, "2s [sin] 2φ/r³") },
  wait: { pull: change(true, "k\u0307/r") },
  hidden: { pull: change(true, "(k\u0307/k)(e + r/|r|)"), extra: change(false, "2βL/kr³"), lopsided: change(false, "s(…)/r³") },
};
export function sheet(c, box, theme, frame) {
  const { seen, t } = frame;
  const { way } = seen;
  const age = (it) => t - it.at;
  const fades = seen.fades.is;
  const TERM = { motion: ["motion", false, "½r\u0307²"], pull: ["the star's pull", false, fades ? "k(t)/r" : "k/r"], extra: ["a bit more, close by", false, "β/r²"], lopsided: ["not round", false, "s [cos] 2φ/r³"] };
  const columns = Object.keys(TERM).filter((id) => seen.terms[id].is || age(seen.terms[id]) < 0.8).map((id, i) => {
    const [called, minus, text] = TERM[id];
    const gives = GIVES[way][id] ?? null;
    return {
      id, i, called, minus, words: say(text), pair: false, pieces: [], guilty: Boolean(gives) && (id !== "pull" || fades), change: gives, left: gives,
      there: seen.terms[id].is, age: age(seen.terms[id]), since: id === "pull" ? age(seen.fades) : age(seen.terms[id]),
    };
  });
  const kept = seen.kept[way].is;
  const rate = way === "hidden" ? hypot(...frame.rate.hidden) : frame.rate[way];
  drawSheet(c, box, theme, {
    columns, lit: ["φ", "t", "β"], ask: HOLD[way].ask, adds: HOLD[way].adds, quantity: say(HOLD[way].quantity), made: say(HOLD[way].made), kept, age: age(seen.kept[way]),
    says: kept ? { turn: "slow far out, fast close by", wait: "faster only by falling", hidden: "so the orbit closes, and points one way for ever" }[way] : way === "hidden" ? `now by ${rate.toFixed(2)} a second` : `now ${signed(rate, 2)}`,
  });
}

// --- the picture -----------------------------------------------------------------------------------------------------------------
export function sky(c, [x, y, w, h], theme, frame) {
  const { at, e, seen, trail, now, k: strength, every } = frame;
  const { way } = seen;
  const mine = theme.apart[seen.kept[way].is ? 0 : 1];
  const k = h / (2 * FAR);
  const [cx, cy] = [x + w / 2, y + h / 2];
  const px = (u) => cx + u * k;
  const py = (v) => cy - v * k;
  c.save();
  c.beginPath();
  c.rect(x, y, w, h);
  c.clip();
  const n = trail.length / 4;
  const points = Array.from({ length: n }, (_, i) => [px(trail[4 * i]), py(trail[4 * i + 1])]);
  if (way === "turn") { // the same stretch of time each, so the same area while L is kept
    const each = round(0.6 / every);
    const first = Math.ceil(max(0, n - 11 * each) / each) * each;
    for (let i = first; i + each < n; i += each) {
      if ((i / each) % 2) continue;
      c.beginPath();
      c.moveTo(px(0), py(0));
      for (let j = i; j <= i + each; j++) c.lineTo(...points[j]);
      c.closePath();
      c.fillStyle = theme.veil(0.16);
      c.fill();
    }
  }
  for (let i = 0; i < 6; i++) { // fainter the longer ago
    const [a, b] = [round((i * n) / 6), round(((i + 1) * n) / 6) + 1];
    c.globalAlpha = 0.25 + 0.15 * i;
    if (b - a > 1) polyline(c, points.slice(a, b), i > 3 ? theme.soft : theme.rule, 1.5);
  }
  c.globalAlpha = 1;
  if (way === "hidden") {
    arrow(c, px(0), py(0), e[0] * 1.5 * k, -e[1] * 1.5 * k, mine, 3);
    if (hypot(...e) > 0.05) words(c, "e", px(e[0] * 1.62), py(e[1] * 1.62) + 4, mine, 14, "center");
  }
  // The star, as lopsided as it is
  c.save();
  c.translate(px(0), py(0));
  c.scale(1 + 2.2 * now.lopsided, 1 - 1.6 * now.lopsided);
  disc(c, 0, 0, 0.13 * k * (0.6 + 0.4 * strength), theme.strong);
  c.restore();
  disc(c, px(at[0]), py(at[1]), max(4, 0.05 * k), theme.strong, theme.paper, 1.5);
  if (way !== "turn") arrow(c, px(at[0]), py(at[1]), at[2] * 0.3 * k, -at[3] * 0.3 * k, theme.soft, 2);
  // The tip of the speed's arrow, if all of them start at one point: a circle, as long as the pull is 1/r²
  if (way === "hidden" && w > 300) {
    const s = min(0.4 * h, 0.27 * w);
    const [u, v] = [x + w - 0.55 * s, y + h - 0.62 * s];
    const far = (0.42 * s) / max(1.2, ...Array.from({ length: n }, (_, i) => hypot(trail[4 * i + 2], trail[4 * i + 3])));
    polyline(c, Array.from({ length: n }, (_, i) => [u + trail[4 * i + 2] * far, v - trail[4 * i + 3] * far]), theme.soft, 1.3);
    arrow(c, u, v, at[2] * far, -at[3] * far, theme.ink, 1.6);
    disc(c, u, v, 2, theme.ink);
    words(c, "the speed", u, y + h - 5, theme.soft, 11, "center");
  }
  c.restore();
}
export function course(c, box, theme, frame) {
  const { seen: { way, kept }, history, t, quantity, changed } = frame;
  const from = t - 14;
  const mine = theme.apart[kept[way].is ? 0 : 1];
  const get = (i) => linesOf(history, COLS, i, from);
  const last = history.at(-2);
  const turned = ((last % 360) + 360) % 360;
  const own = {
    turn: { title: [`Angular momentum: ${signed(quantity.turn, 3)} J s`, `L: ${signed(quantity.turn, 3)}`], least: 0.5, lines: [{ parts: get(1), colour: mine }] },
    wait: { title: `Energy: ${signed(quantity.wait, 3)} J`, least: 1, lines: [{ parts: get(2), colour: theme.soft, width: 1.4, name: "motion" }, { parts: get(3), colour: theme.soft, width: 1.4, dash: [3, 3], name: "stored" }, { parts: get(4), colour: mine, name: "both" }] },
    hidden: { title: [`The orbit points to ${round(turned)}°`, `Points to ${round(turned)}°`], least: 40, lines: [{ parts: get(5), colour: mine, name: box[2] < 190 ? "in degrees" : "which way, in degrees" }] },
  };
  chart(c, box, theme, { t, changed, ...own[way] });
}
