// Two bodies on a table that pull on each other through a spring, and what is kept if both are moved alike. Metres, kilograms, seconds.
//
//   ℒ = ½m₁ṙ₁² + ½m₂ṙ₂² − ½k(d − d₀)² − ½κr₁² − g(m₁y₁ + m₂y₂),   d = |r₁ − r₂|
//
// κ is a hook to the middle of the table, g a tilt of it, and k can swell and shrink with time.

import { disc, polyline, signed } from "../kit/draw.js";
import { Glide, Steps, arrow, chart, linesOf, since } from "./glide.js";
import { drawSheet, plain, say } from "./law-sheet.js";

const { PI, cos, hypot, sin, sqrt } = Math;
const STEP = 1 / 240;
const EVERY = 8;
const KEEP = 16;
const [M1, K, LONG, BEAT] = [1, 3, 1.4, 2.6];
const ROOM = 2.7; // half the table's height that shows, in metres
const dials = ({ hook, lean, swell }) => ({ hook, lean, swell });
export const WAYS = ["shift", "turn", "push", "wait"];
/** Which changes break which law. */
export const breaks = { shift: ["hook", "lean"], turn: ["lean"], push: ["hook", "lean"], wait: ["swell"] };
export const holds = (p, way = p.together) => breaks[way].every((name) => !p[name]);

export class Pair {
  t = 0;
  #n = 0;
  #steps = new Steps(STEP);
  constructor(params) {
    this.params = params;
    this.glide = new Glide(dials(params));
    this.past = [];
    this.trail = [];
    this.seen = this.#look(-Infinity);
    this.#throw();
    this.#note();
  }
  #throw() {
    const m2 = this.params.second;
    // The middle goes slowly to the right and a little up. The two go round each other.
    const [V, v] = [[0.32, 0.1], 1.5 * this.params.start];
    const [a, b] = [m2 / (M1 + m2), -M1 / (M1 + m2)];
    this.s = [-1.6 + 1.8 * a * 0.8, -0.5 + 1.8 * a * 0.6, -1.6 + 1.8 * b * 0.8, -0.5 + 1.8 * b * 0.6, V[0] - v * a * 0.6, V[1] + v * a * 0.8, V[0] - v * b * 0.6, V[1] + v * b * 0.8];
    this.from = this.t;
    this.trail = [];
  }
  #force([x1, y1, x2, y2], now, t) {
    const m2 = this.params.second;
    const [dx, dy] = [x1 - x2, y1 - y2];
    const d = hypot(dx, dy) || 1e-9;
    const pull = (-K * (1 + now.swell * sin(BEAT * t)) * (d - LONG)) / d;
    return [pull * dx - now.hook * x1, pull * dy - now.hook * y1 - now.lean * M1, -pull * dx, -pull * dy - now.lean * m2];
  }
  advance(by) {
    const to = this.#n + this.#steps.due(by);
    const m2 = this.params.second;
    // Yoshida's fourth order: three steps of position, force, position
    const w1 = 1 / (2 - 2 ** (1 / 3));
    const parts = [w1, 1 - 2 * w1, w1];
    while (this.#n < to) {
      const { s } = this;
      let t = this.t;
      for (const w of parts) {
        const h = w * STEP;
        for (let i = 0; i < 4; i++) s[i] += 0.5 * h * s[4 + i];
        const f = this.#force(s, this.glide.at(t + h / 2), t + h / 2);
        for (let i = 0; i < 4; i++) s[4 + i] += (h * f[i]) / (i < 2 ? M1 : m2);
        for (let i = 0; i < 4; i++) s[i] += 0.5 * h * s[4 + i];
        t += h;
      }
      this.t = ++this.#n * STEP;
      if (this.#n % EVERY === 0) this.#note();
      this.#home();
    }
  }
  /** Off the table: back along the way that the middle goes, since an even table looks the same there, or thrown again if it is not even. */
  #home() {
    const { s } = this;
    const m2 = this.params.second;
    const M = M1 + m2;
    const [X, Y] = [0, 1].map((k) => (M1 * s[k] + m2 * s[2 + k]) / M);
    const { hook, lean } = this.glide.at(this.t);
    if (hypot(X, Y) < (hook || lean ? 5 : 2.9)) return;
    if (hook || lean) this.#throw();
    else {
      const [P, Q] = [0, 1].map((k) => M1 * s[4 + k] + m2 * s[6 + k]);
      if (X * P + Y * Q <= 0) return;
      const time = (2 * M * (X * P + Y * Q)) / (P * P + Q * Q); // to the other side of the point nearest to the middle of the table
      for (let i = 0; i < 4; i++) s[i] -= (time * (i % 2 ? Q : P)) / M;
      this.from += time; // so that Pt − MR stays what it was
      this.trail = [];
    }
    this.past.push(Array(13).fill(NaN));
  }
  measure() {
    const { s: [x1, y1, x2, y2, u1, v1, u2, v2], t, from } = this;
    const m2 = this.params.second;
    const now = this.glide.at(t);
    const speed = this.glide.rate(t);
    const d = hypot(x1 - x2, y1 - y2);
    const swell = 1 + now.swell * sin(BEAT * t);
    const p = [[M1 * u1, M1 * v1], [m2 * u2, m2 * v2]];
    const P = [p[0][0] + p[1][0], p[0][1] + p[1][1]];
    const [l1, l2] = [M1 * (x1 * v1 - y1 * u1), m2 * (x2 * v2 - y2 * u2)];
    const move = 0.5 * M1 * (u1 * u1 + v1 * v1) + 0.5 * m2 * (u2 * u2 + v2 * v2);
    const lies = M1 * y1 + m2 * y2;
    const store = 0.5 * K * swell * (d - LONG) ** 2 + 0.5 * now.hook * (x1 * x1 + y1 * y1) + now.lean * lies;
    const M = M1 + m2;
    const R = [(M1 * x1 + m2 * x2) / M, (M1 * y1 + m2 * y2) / M];
    const went = t - from;
    const force = [-now.hook * x1, -now.hook * y1 - now.lean * M];
    return {
      p, P, R, M, parts: { turn: [l1, l2], wait: [move, store] },
      quantity: { shift: P, turn: l1 + l2, push: [P[0] * went - M * R[0], P[1] * went - M * R[1]], wait: move + store },
      rate: {
        shift: force, turn: -now.lean * M * R[0], push: force.map((f) => f * went),
        wait: 0.5 * K * (now.swell * BEAT * cos(BEAT * t) + speed.swell * sin(BEAT * t)) * (d - LONG) ** 2 + 0.5 * speed.hook * (x1 * x1 + y1 * y1) + speed.lean * lies,
      },
    };
  }
  #note() {
    const { t, s } = this;
    const { p, P, R, parts, quantity } = this.measure();
    this.past.push([t, p[0][1], p[1][1], P[1], ...parts.turn, quantity.turn, s[0], s[2], R[0], ...parts.wait, quantity.wait]);
    if (this.past.length > KEEP / STEP / EVERY + 1) this.past.shift();
    this.trail.push([s[0], s[1], s[2], s[3], ...R]);
    if (this.trail.length > 150) this.trail.shift();
  }
  #look(when) {
    const { params, seen } = this;
    const terms = { motion: true, spring: true, hook: params.hook > 0, lean: params.lean > 0 };
    const way = params.together;
    return {
      way, terms: Object.fromEntries(Object.entries(terms).map(([id, is]) => [id, since(seen?.terms[id], is, when)])),
      kept: Object.fromEntries(WAYS.map((it) => [it, since(seen?.kept[it], holds(params, it), when)])), swell: since(seen?.swell, params.swell > 0, when),
    };
  }
  set(params) {
    if (params.chapter !== this.params.chapter || params.second !== this.params.second || params.start !== this.params.start) return false;
    const fresh = this.t === 0;
    this.params = params;
    this.glide.set(dials(params), this.t, fresh);
    this.seen = this.#look(fresh ? -Infinity : this.t);
    return true;
  }
  again() {
    this.#throw();
    this.past.push(Array(13).fill(NaN));
  }
  frame() {
    const history = Float64Array.from(this.past.flat());
    const trail = Float64Array.from(this.trail.flat());
    return {
      chapter: "pair", t: this.t, at: this.s.slice(0, 4), sizes: [M1, this.params.second], seen: this.seen, changed: this.glide.changed, now: this.glide.at(this.t), long: LONG,
      ...this.measure(), history, trail, spare: [history, trail],
    };
  }
}

// --- what stands on the sheet ----------------------------------------------------------------------------------------------------
const HOLD = {
  shift: { ask: "Shift both by the same small step: each term changes by", quantity: "P", made: "P = m_1r\u0307_1 + m_2r\u0307_2", adds: "Added up, that is how fast the total momentum changes" },
  turn: { ask: "Turn both by the same small angle: each term changes by", quantity: "L_z", made: "L_z = m_1(r_1 × r\u0307_1) + m_2(r_2 × r\u0307_2)", adds: "Added up, that is how fast the angular momentum changes" },
  push: { ask: "Give both the same small extra speed: beside d(MR)/dt, each term changes by", quantity: "Pt − MR", made: "R = [the middle of the two]", adds: "Added up, that is how the way of the middle leaves a straight line" },
  wait: { ask: "Let all of it happen a little earlier: each term changes by", quantity: "E", made: "E = [motion] + [what the spring stores]", adds: "Added up, that is how fast the energy changes" },
};
const change = (minus, text) => ({ minus, words: say(text) });
const GIVES = {
  shift: { spring: ["F", "F"], hook: change(true, "κr_1"), lean: change(true, "gM") },
  turn: { spring: ["r_1×F", "r_2×F"], lean: change(true, "gM[X]") },
  push: { spring: ["tF", "tF"], hook: change(true, "κtr_1"), lean: change(true, "gMt") },
  wait: { spring: change(false, "∂V/∂t") },
};
const TERM = {
  motion: ["motion", false, "½m_1r\u0307_1² + ½m_2r\u0307_2²"], spring: ["spring", true, "V(|r_1 − r_2|)"], hook: ["hook", true, "½κr_1²"], lean: ["tilt", true, "g(m_1y_1 + m_2y_2)"],
};
export function sheet(c, box, theme, frame) {
  const { seen, t } = frame;
  const { way } = seen;
  const age = (it) => t - it.at;
  const columns = Object.keys(TERM).filter((id) => seen.terms[id].is || age(seen.terms[id]) < 0.8).map((id, i) => {
    const [called, minus, text] = TERM[id];
    const gives = GIVES[way][id];
    const pair = Array.isArray(gives);
    const guilty = Boolean(gives) && !pair && (id !== "spring" || seen.swell.is);
    return {
      id, i, called, minus, words: id === "spring" && seen.swell.is ? say("V(|r_1 − r_2|, t)") : say(text), pair, guilty, change: guilty ? gives : null,
      pieces: pair ? gives.map((it, k) => ({ minus: k > 0, words: say(it) })) : [], left: !pair && gives?.words ? gives : null,
      there: seen.terms[id].is, age: age(seen.terms[id]), since: id === "spring" ? (way === "wait" ? age(seen.swell) : Infinity) : age(seen.terms[id]),
    };
  });
  const kept = seen.kept[way].is;
  const rate = [frame.rate[way]].flat();
  drawSheet(c, box, theme, {
    columns, lit: ["r", "y", "t"], ask: HOLD[way].ask, adds: HOLD[way].adds, quantity: way === "push" ? [plain("("), ...say("Pt − MR"), plain(")")] : say(HOLD[way].quantity),
    made: way === "shift" ? [...say(HOLD.shift.made)] : say(HOLD[way].made), kept, age: age(seen.kept[way]),
    says: kept ? { shift: "each pulls as hard as it is pulled", turn: "the spring pulls straight along the line between them", push: "so the middle goes straight on, evenly", wait: "so it only goes to and fro" }[way] : rate.length > 1 ? `now (${rate.map((v) => signed(v, 2)).join(", ")})` : `now ${signed(rate[0], 2)}`,
  });
}

// --- the picture -----------------------------------------------------------------------------------------------------------------
export function table(c, [x, y, w, h], theme, frame) {
  const { at, sizes, P, p, R, seen, trail, now, long } = frame;
  const { way } = seen;
  const kept = seen.kept[way].is;
  const mine = theme.apart[kept ? 0 : 1];
  const k = h / (2 * ROOM);
  const [cx, cy] = [x + w / 2, y + h / 2];
  const px = (u) => cx + u * k;
  const py = (v) => cy - v * k;
  c.save();
  c.beginPath();
  c.rect(x, y, w, h);
  c.clip();
  const wide = Math.ceil(w / 2 / k);
  for (let u = -wide; u <= wide; u++) for (let v = -ROOM; v <= ROOM; v++) disc(c, px(u), py(v), 1.3, theme.rule);
  if (now.lean > 0.005) for (let u = -wide + 0.5; u <= wide; u += 1.5) arrow(c, px(u), py(1.6), 0, 14 + 120 * now.lean, theme.rule, 1.5);
  const path = (i) => Array.from({ length: trail.length / 6 }, (_, q) => [px(trail[6 * q + i]), py(trail[6 * q + i + 1])]);
  polyline(c, path(0), theme.rule, 1.5);
  polyline(c, path(2), theme.rule, 1.5);
  if (way === "turn") {
    for (const i of [0, 2]) polyline(c, [[px(0), py(0)], [px(at[i]), py(at[i + 1])]], theme.rule, 1, [3, 4]);
    disc(c, px(0), py(0), 3, null, theme.soft, 1.5);
  }
  if (way === "push" || way === "shift") polyline(c, path(4), mine, 2.5);
  if (now.hook > 0.005) {
    coil(c, [px(0), py(0)], [px(at[0]), py(at[1])], theme.apart[1], 9, 4);
    disc(c, px(0), py(0), 4, theme.apart[1]);
  }
  coil(c, [px(at[0]), py(at[1])], [px(at[2]), py(at[3])], theme.soft, 11, 5 * (hypot(at[0] - at[2], at[1] - at[3]) < long ? 1.3 : 1));
  const by = 0.42 * k;
  [0, 1].forEach((i) => {
    disc(c, px(at[2 * i]), py(at[2 * i + 1]), 0.17 * sqrt(sizes[i]) * k, theme.strong, theme.paper, 1.5);
    arrow(c, px(at[2 * i]), py(at[2 * i + 1]), p[i][0] * by, -p[i][1] * by, theme.soft, 2);
  });
  if (way === "shift" || way === "push") {
    arrow(c, px(R[0]), py(R[1]), P[0] * by, -P[1] * by, mine, 3);
    disc(c, px(R[0]), py(R[1]), 4, mine);
  }
  c.restore();
}
function coil(c, [x0, y0], [x1, y1], colour, turns, wide) {
  const n = 8 * turns;
  const long = hypot(x1 - x0, y1 - y0) || 1;
  const [u, v] = [(x1 - x0) / long, (y1 - y0) / long];
  const line = Array.from({ length: n + 1 }, (_, i) => {
    const s = i / n;
    const off = s < 0.12 || s > 0.88 ? 0 : wide * sin(2 * PI * turns * (s - 0.12) / 0.76);
    return [x0 + s * long * u - off * v, y0 + s * long * v + off * u];
  });
  polyline(c, line, colour, 1.5);
}
export function course(c, box, theme, frame) {
  const { seen: { way, kept }, history, t, quantity, changed } = frame;
  const from = t - 14;
  const col = { shift: 1, turn: 4, push: 7, wait: 10 }[way];
  const mine = theme.apart[kept[way].is ? 0 : 1];
  const get = (i) => linesOf(history, 13, col + i, from);
  const [title, one, two, all] = {
    shift: [`Total momentum: (${quantity.shift.map((v) => signed(v, 2)).join(", ")}) kg m/s`, box[2] < 190 ? "one" : "one, upwards", "the other", "both"],
    turn: [`Angular momentum: ${signed(quantity.turn, 2)} J s`, "one", "the other", "both"],
    push: ["How far to the right they are", "one", "the other", "their middle"],
    wait: [`Energy: ${quantity.wait.toFixed(2)} J`, "motion", "stored", "both"],
  }[way];
  chart(c, box, theme, {
    title: [title, title.replace("Total momentum", "P").replace("Angular momentum", "L").replace(" kg m/s", ""), title.split(" they")[0]], t, changed, least: 1,
    lines: [{ parts: get(0), colour: theme.soft, width: 1.4, name: one }, { parts: get(1), colour: theme.soft, width: 1.4, dash: [3, 3], name: two }, { parts: get(2), colour: mine, name: all }],
  });
}
