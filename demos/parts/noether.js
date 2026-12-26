// Noether's theorem for a ball on a floor. The Lagrangian is a list of terms, each a small exact polynomial in symbols, and all the rest is worked out from it by the rules of
// calculus: how each term changes when everything is moved or made to happen later, the quantity that belongs to that, the forces on the ball and the height of the floor.
// So the equation on the screen, the picture and the motion cannot disagree. Nothing here draws.
//
// Each floor has one coordinate along which it can be moved: the angle φ of the bowl, and x in the valley. A symmetry moves that by ξ and the time by τ, both constant. Then
//     Q = ξ ∂ℒ/∂u̇ − τ (Σ v ∂ℒ/∂v − ℒ)     and     dQ/dt = ξ ∂ℒ/∂u + τ ∂ℒ/∂t .

import { Steps } from "./glide.js";

const { abs, atan2, cos, hypot, max, min, sin } = Math;

// --- a little algebra ------------------------------------------------------------------------------------------------------------
// A polynomial is a list of pieces { c, p, w }: a number, the power of each symbol, and one sine or cosine or null, { f, of }, whose argument `of` is a list of
// { c, p, v }: a number and symbols that stay constant, times a variable. Pieces that are alike are always one, so zero is the empty list and nothing else.

const nameOf = ({ p, w }) => JSON.stringify([Object.entries(p).sort(([a], [b]) => (a < b ? -1 : 1)), w && [w.f, w.of.map(({ c, p: its, v }) => [c, Object.entries(its).sort(), v])]]);
/** The sum of some polynomials, with what is alike put together. */
export function sum(...all) {
  const found = new Map();
  for (const it of all.flat()) {
    const name = nameOf(it);
    found.set(name, { ...it, c: (found.get(name)?.c ?? 0) + it.c });
  }
  return [...found.values()].filter(({ c }) => c !== 0);
}
const powers = (p, q) => Object.fromEntries([...new Set([...Object.keys(p), ...Object.keys(q)])].map((s) => [s, (p[s] ?? 0) + (q[s] ?? 0)]).filter(([, n]) => n));
/** A polynomial times a number and some powers of symbols. */
export const times = (poly, c, p = {}) => (c ? poly.map((it) => ({ c: it.c * c, p: powers(it.p, p), w: it.w })) : []);
/** The derivative by a symbol. */
export const by = (poly, s) => sum(...poly.map((it) => {
  const out = [];
  if (it.p[s]) out.push({ c: it.c * it.p[s], p: powers(it.p, { [s]: -1 }), w: it.w });
  for (const { c, p, v } of it.w?.of ?? []) {
    if (v === s) out.push({ c: it.c * c * (it.w.f === "cos" ? -1 : 1), p: powers(it.p, p), w: { f: it.w.f === "cos" ? "sin" : "cos", of: it.w.of } });
  }
  return out;
}));
const one = (c, p, w = null) => [{ c, p, w }];

/** How far a pattern has come that moves at a rate, for each symbol that is one: the time integral of the rate, which is rate × time as long as nobody changes the rate. */
const RATES = ["Ω", "u", "ω"];
function angle(of, at) {
  let a = 0;
  for (const { c, p, v } of of) {
    let add = c;
    const rate = v === "t" ? RATES.find((s) => p[s]) : null;
    for (const s in p) if (s !== rate) add *= at[s] ** p[s];
    a += add * (rate ? at.gone[rate] : at[v]);
  }
  return a;
}
/** What a polynomial comes to. `at` has a number for each symbol, and `at.gone` how far each moving pattern has come. */
export function value(poly, at) {
  let all = 0;
  for (const { c, p, w } of poly) {
    let it = c;
    for (const s in p) it *= p[s] === 1 ? at[s] : at[s] ** p[s];
    if (w) it *= w.f === "cos" ? cos(angle(w.of, at)) : sin(angle(w.of, at));
    all += it;
  }
  return all;
}

// --- the two floors --------------------------------------------------------------------------------------------------------------
/** The dotted symbols are velocities. */
export const FLOORS = {
  bowl: { u: "φ", du: "φ̇", all: [["r", "ṙ"], ["φ", "φ̇"]], rate: "Ω" },
  valley: { u: "x", du: "ẋ", all: [["x", "ẋ"], ["y", "ẏ"]], rate: "u" },
};
/** Which floor the settings mean. Turning goes with the bowl and shifting with the valley. */
export const floorOf = ({ symmetry, floor }) => ({ turn: "bowl", shift: "valley" }[symmetry] ?? floor);
/** Which of the three laws of a floor a symmetry is about. */
export const lawIn = (symmetry) => ({ turn: "move", shift: "move" }[symmetry] ?? symmetry);
export const LAWS = ["move", "wait", "both"];

/** The numbers behind the symbols, by the settings. */
export const numbers = (p) => ({
  m: 1, k: p.steep, s: floorOf(p) === "bowl" ? p.squash : 0, A: floorOf(p) === "valley" ? p.bumps : 0, F: p.tilt, a: p.pulse, q: (2 * Math.PI) / p.wave,
  Ω: p.spin, u: p.travel, ω: p.rate,
});
/** What each term of the Lagrangian needs to be there. */
const NEEDS = { motion: [], floor: ["k"], pattern: [], pulse: ["k", "a"], tilt: ["F"] };
export const TERMS = Object.keys(NEEDS);
export const termsOf = (floor, at) => TERMS.filter((id) => (id === "pattern" ? at[floor === "bowl" ? "s" : "A"] : NEEDS[id].every((s) => at[s])));

/** One term of the Lagrangian. `moving` is whether the pattern moves; if it does not, no time stands in it. */
export function term(floor, id, moving = true) {
  const bowl = floor === "bowl";
  const wide = bowl ? { r: 2 } : { y: 2 };
  if (id === "motion") return bowl ? [...one(0.5, { m: 1, "ṙ": 2 }), ...one(0.5, { m: 1, r: 2, "φ̇": 2 })] : [...one(0.5, { m: 1, "ẋ": 2 }), ...one(0.5, { m: 1, "ẏ": 2 })];
  if (id === "floor") return one(-0.5, { k: 1, ...wide });
  if (id === "pulse") return one(-0.5, { k: 1, a: 1, ...wide }, { f: "cos", of: [{ c: 1, p: { ω: 1 }, v: "t" }] });
  if (id === "tilt") return bowl ? one(-1, { F: 1, r: 1 }, { f: "cos", of: [{ c: 1, p: {}, v: "φ" }] }) : one(-1, { F: 1, x: 1 });
  const go = (c, p) => (moving ? [{ c: -c, p: { ...p, [FLOORS[floor].rate]: 1 }, v: "t" }] : []);
  return bowl
    ? one(-0.5, { s: 1, r: 2 }, { f: "cos", of: [{ c: 2, p: {}, v: "φ" }, ...go(2, {})] })
    : one(-1, { A: 1 }, { f: "cos", of: [{ c: 1, p: { q: 1 }, v: "x" }, ...go(1, { q: 1 })] });
}

/**
 * A law, worked out from the terms that are there: for each its text, what moving and waiting make of it, `sum`, and its share of the quantity. The law holds if all of `rate`
 * cancels. The signs are those of the quantity as people know it: E, not −E. So waiting has τ = −1, and both at once ξ = −Ω and τ = −1, for E − Ω L.
 */
export function lawOf(floor, which, terms, moving) {
  const { u, du, all, rate } = FLOORS[floor];
  const ways = [];
  if (which === "move") ways.push({ way: "move", c: 1, p: {} });
  else {
    ways.push({ way: "wait", c: -1, p: {} });
    if (which === "both" && moving) ways.push({ way: "move", c: -1, p: { [rate]: 1 } });
  }
  const its = terms.map((id) => {
    const l = term(floor, id, moving);
    const parts = ways.map(({ way, c, p }) => ({ way, poly: times(by(l, way === "move" ? u : "t"), c, p) })).filter(({ poly }) => poly.length);
    const energy = sum(...all.map(([, v]) => times(by(l, v), 1, { [v]: 1 })), times(l, -1));
    const charge = ways.map(({ way, c, p }) => ({ way, poly: way === "move" ? times(by(l, du), c, p) : times(energy, -c) })).filter(({ poly }) => poly.length);
    return { id, l, parts, sum: sum(...parts.map(({ poly }) => poly)), charge };
  });
  const whole = sum(...its.map((it) => it.sum));
  return { which, terms: its, rate: whole, kept: !whole.length, charge: sum(...its.flatMap((it) => it.charge.map(({ poly }) => poly))) };
}
/** Whether a law holds with these settings. */
export const holds = (params, which) => {
  const [floor, at] = [floorOf(params), numbers(params)];
  return lawOf(floor, which, termsOf(floor, at), Boolean(at[FLOORS[floor].rate])).kept;
};

// --- the motion ------------------------------------------------------------------------------------------------------------------
export const EDGE = { bowl: 2.45, valley: 1.7 }; // of what is drawn, in metres
const START = { bowl: { x: 1.35, y: 0, vx: 0, vy: 0.75 }, valley: { x: 0, y: 0.95, vx: 1.05, vy: 0 } };
const STEP = 1 / 120;
const RAMP = 0.8; // seconds that the floor takes to its new shape
const [KEEP, EVERY] = [24, 6]; // seconds of the past that are kept, and steps from one to the next
// Yoshida's fourth-order steps: three leapfrogs, the middle one backwards.
const ONE = 1 / (2 - 2 ** (1 / 3));
const CUTS = [ONE, 1 - 2 * ONE, ONE];
const smooth = (v) => (v <= 0 ? 0 : v >= 1 ? 1 : v * v * v * (10 - 15 * v + 6 * v * v));

export class Rolling {
  t = 0;
  #n = 0;
  #steps = new Steps(STEP); // steps so far
  constructor(params) {
    this.params = params;
    this.floor = floorOf(params);
    this.from = this.to = numbers(params);
    this.turned = -Infinity; // when a hand last changed the floor
    this.gone = Object.fromEntries(RATES.map((s) => [s, 0]));
    this.push = this.#pushes();
    this.seen = this.#look(-Infinity);
    this.past = [];
    this.thrown = [];
    this.#throw();
    this.#note();
  }
  #throw() {
    this.at = { ...START[this.floor] };
    this.at.vx *= this.params.throw;
    this.at.vy *= this.params.throw;
  }
  /** The derivatives of all terms but the motion's by the two coordinates: the pushes on the ball. */
  #pushes() {
    const v = sum(...TERMS.slice(1).map((id) => term(this.floor, id)));
    return FLOORS[this.floor].all.map(([s]) => by(v, s));
  }
  /** The numbers at a time, on their way from the old ones to the new. */
  #now(t = this.t) {
    const s = smooth((t - this.turned) / RAMP);
    if (s === 1) return this.to;
    return Object.fromEntries(Object.entries(this.to).map(([name, v]) => [name, this.from[name] + (v - this.from[name]) * s]));
  }
  #env(now, { x, y, vx, vy }) {
    if (this.floor === "valley") return { ...now, gone: this.gone, x, y, "ẋ": vx, "ẏ": vy };
    const r = max(hypot(x, y), 1e-12);
    return { ...now, gone: this.gone, r, φ: atan2(y, x), "ṙ": (x * vx + y * vy) / r, "φ̇": (x * vy - y * vx) / (r * r) };
  }
  #step() {
    const { at, gone, push } = this;
    for (const cut of CUTS) {
      const h = cut * STEP;
      this.#drift(h / 2);
      const now = this.#now();
      const env = this.#env(now, at);
      const [f, g] = push.map((poly) => value(poly, env) / now.m);
      if (this.floor === "valley") {
        at.vx += f * h;
        at.vy += g * h;
      } else {
        const [c, s] = [cos(env.φ), sin(env.φ)];
        at.vx += (f * c - (g / env.r) * s) * h;
        at.vy += (f * s + (g / env.r) * c) * h;
      }
      this.#drift(h / 2);
    }
    this.t = ++this.#n * STEP;
    if (gone.Ω > 1e4) gone.Ω %= 2 * Math.PI;
  }
  #drift(h) {
    const now = this.#now(this.t + h / 2);
    for (const s of RATES) this.gone[s] += now[s] * h;
    this.at.x += this.at.vx * h;
    this.at.y += this.at.vy * h;
    this.t += h;
  }
  /** The three quantities, and the rates that the terms give them. */
  get quantities() {
    const env = this.#env(this.#now(), this.at);
    return LAWS.map((which) => {
      const { charge, rate } = lawOf(this.floor, which, TERMS, true);
      return [value(charge, env), value(rate, env)];
    });
  }
  #note() {
    const { t, at, past } = this;
    const all = (this.laws ??= LAWS.map((which) => lawOf(this.floor, which, TERMS, true)));
    const env = this.#env(this.#now(), at);
    past.push([t, ...all.map(({ charge }) => value(charge, env)), at.x, at.y]);
    if (past.length > (KEEP / STEP / EVERY) + 1) past.shift();
  }
  advance(by) {
    const to = this.#n + this.#steps.due(by);
    while (this.#n < to) {
      this.#step();
      const { at, floor } = this;
      if (floor === "bowl" ? hypot(at.x, at.y) > EDGE.bowl + 0.25 : abs(at.y) > EDGE.valley + 0.2 || abs(at.vx) > 4.5) {
        // It has left the floor, or is too fast to follow, so it is thrown anew. The past has a gap there.
        this.past.push([NaN, NaN, NaN, NaN, NaN, NaN]);
        this.thrown = [...this.thrown.filter((t) => t > this.t - KEEP), this.t];
        this.#throw();
        this.#note();
      } else if (this.#n % EVERY === 0) this.#note();
    }
  }
  /** What is in each law now, and since when: whether a term is there, and whether it changes under the symmetry, not at all, or in two ways that cancel. */
  #look(when) {
    const { floor, to, seen } = this;
    const terms = termsOf(floor, to);
    const moving = Boolean(to[FLOORS[floor].rate]);
    const since = (was, is) => (was?.is === is ? was : { is, at: when });
    const out = { terms: {}, laws: {}, moving };
    for (const id of TERMS) out.terms[id] = since(seen?.terms[id], terms.includes(id));
    for (const which of LAWS) {
      const law = lawOf(floor, which, terms, moving);
      const its = {};
      for (const id of TERMS) {
        const it = law.terms.find((q) => q.id === id);
        its[id] = since(seen?.laws[which].terms[id], !it ? "none" : it.sum.length ? "breaks" : it.parts.length ? "cancels" : "still");
      }
      out.laws[which] = { kept: since(seen?.laws[which].kept, law.kept), terms: its };
    }
    return out;
  }
  set(params) {
    if (params.chapter !== this.params.chapter || floorOf(params) !== this.floor || params.throw !== this.params.throw) return false;
    this.params = params;
    const next = numbers(params);
    if (Object.keys(next).every((name) => next[name] === this.to[name])) return true;
    const fresh = this.t === 0; // nothing has happened yet, so the floor is simply another
    this.from = fresh ? next : this.#now();
    this.to = next;
    this.turned = fresh ? -Infinity : this.t;
    this.seen = this.#look(fresh ? -Infinity : this.t);
    if (fresh) {
      this.past = [];
      this.#note();
    }
    return true;
  }
  frame() {
    const { t, at, floor, gone, seen, turned, thrown, past } = this;
    const now = this.#now();
    const quantities = this.quantities;
    const history = Float64Array.from(past.flat());
    return {
      chapter: "ball", t, floor, ball: { ...at }, now, to: this.to, gone: { ...gone }, seen, turned, settling: t - turned < RAMP, ramp: RAMP, thrown,
      quantity: Object.fromEntries(LAWS.map((which, i) => [which, quantities[i][0]])),
      rate: Object.fromEntries(LAWS.map((which, i) => [which, quantities[i][1]])),
      history, keep: KEEP, spare: [history],
    };
  }
}
/** Six numbers to a moment in `frame.history`: time, the three quantities in the order of LAWS, and the ball. */
export const WIDTH = 6;

/**
 * The height of the floor, in joules for the ball: a function of the two coordinates. `moved` turns or shifts the floor by so much, and `later` is how many seconds on it is seen.
 */
export function floorAt({ floor, now, gone }, { moved = 0, later = 0 } = {}) {
  const v = times(sum(...TERMS.slice(1).map((id) => term(floor, id))), -1).filter(({ p }) => Object.keys(p).every((s) => now[s] !== 0));
  const at = { ...now, gone: Object.fromEntries(RATES.map((s) => [s, gone[s] + now[s] * later])) };
  return floor === "bowl"
    ? (r, φ) => ((at.r = r), (at.φ = φ - moved), value(v, at))
    : (x, y) => ((at.x = x - moved), (at.y = y), value(v, at));
}
export const between = (v, a, b) => min(max(v, a), b);
