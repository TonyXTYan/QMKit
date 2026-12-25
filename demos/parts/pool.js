// A pool table on which every ball is a wave from the moment the cue ball is struck. No drawing here.
//
// Nobody can put seven balls in two dimensions on a grid, so this takes a short cut. The state is a sum of branches, and in each branch every ball has a
// state of its own: a Gaussian wave, which moves by formula, for as long as it has met nothing, and after that a thin beam. Where two balls may meet, their
// waves are cut into thin beams, each pair of which hits or misses as balls do, and both recoil. So their places are linked, as those of entangled balls are: which branch it is says
// where every one of them is. Branches are added as chances and not as waves. docs/quantum-pool.md says what that leaves out, with sizes.
//
// All balls weigh 1 and have the same radius. The middle of one meets another at two radii, and a cushion at one. Speeds are those of a table without
// friction. That a shot slows down and stops is only the film slowing: with friction in proportion to speed, on every ball alike, nothing changes but the clock.

import { normal } from "./table.js";

const { PI, abs, cos, exp, hypot, log, max, min, round, sin, sqrt } = Math;

export const POOL = {
  half: [16.8, 7.8], // where the middle of a ball can be. The cushions are a radius further out
  ball: 1.2, run: 8, fastest: 6,
  pockets: [[-16.8, -7.8, 2.4], [0, -8.4, 2.1], [16.8, -7.8, 2.4], [-16.8, 7.8, 2.4], [0, 8.4, 2.1], [16.8, 7.8, 2.4]], // place, and how near a middle drops in
  reach: 3, // spreads: a wave whose middle is further off than that from a touch does not count as a meeting
  first: 400, later: 10, // beams that a meeting cuts a pair of waves into, and one wave that a beam meets
  most: 1200, // branches at once
  tick: 0.05, // between two looks of the collapse
};
export const TOUCH = 2 * POOL.ball; // from middle to middle when two balls touch
const [HX, HY] = POOL.half;
const SLOW = 0.4;

// --- classical balls ---------------------------------------------------------------------------------------------------------------------
/** When a point at (x, y) with velocity (vx, vy) first comes within `r` of the origin, or Infinity. One that is inside already and goes further in does so now. */
export function meets(x, y, vx, vy, r) {
  const b = x * vx + y * vy;
  if (b >= 0) return Infinity;
  const c = x * x + y * y - r * r;
  if (c <= 0) return 0;
  const d = b * b - (vx * vx + vy * vy) * c;
  return d < 0 ? Infinity : c / (-b + sqrt(d));
}
/** Two equal balls that touch exchange what they have of their speeds along the line between their middles. */
export function knock(a, b) {
  const [dx, dy] = [b.x - a.x, b.y - a.y];
  const d = hypot(dx, dy) || 1;
  const w = ((a.vx - b.vx) * dx + (a.vy - b.vy) * dy) / d;
  a.vx -= (w * dx) / d;
  a.vy -= (w * dy) / d;
  b.vx += (w * dx) / d;
  b.vy += (w * dy) / d;
}
const toRail = (x, v, h) => (v > 0 ? max((h - x) / v, 0) : v < 0 ? max((-h - x) / v, 0) : Infinity);
/**
 * An ordinary table: moves balls `{ x, y, vx, vy }` on by `time`, from one meeting to the next, with nothing lost. A ball whose `in` is a number has
 * dropped into that pocket. `tell(kind, ball, other, left)` hears of each "ball", "rail" and "pocket".
 */
export function roll(balls, time, tell = () => {}) {
  const { pockets } = POOL;
  for (let left = time, guard = 0; left > 0 && guard < 5000; guard++) {
    let [first, act] = [left, null];
    const live = balls.filter((b) => b.in === undefined);
    for (let i = 0; i < live.length; i++) {
      const a = live[i];
      if (a.vx || a.vy) {
        const [tx, ty] = [toRail(a.x, a.vx, HX), toRail(a.y, a.vy, HY)];
        if (tx < first) [first, act] = [tx, ["rail", a, 0]];
        if (ty < first) [first, act] = [ty, ["rail", a, 1]];
        for (let p = 0; p < pockets.length; p++) {
          const t = meets(a.x - pockets[p][0], a.y - pockets[p][1], a.vx, a.vy, pockets[p][2]);
          if (t < first) [first, act] = [t, ["pocket", a, p]];
        }
      }
      for (let j = i + 1; j < live.length; j++) {
        const b = live[j];
        const t = meets(a.x - b.x, a.y - b.y, a.vx - b.vx, a.vy - b.vy, TOUCH);
        if (t < first) [first, act] = [t, ["ball", a, b]];
      }
    }
    for (const b of live) {
      b.x += b.vx * first;
      b.y += b.vy * first;
    }
    left -= first;
    if (!act) return;
    const [kind, a, other] = act;
    if (kind === "rail") a[other ? "vy" : "vx"] *= -1;
    else if (kind === "pocket") Object.assign(a, { in: other, vx: 0, vy: 0 });
    else knock(a, other);
    tell(kind, a, other, left);
  }
}

// --- waves and beams -----------------------------------------------------------------------------------------------------------------------
// A ball in a branch is { x, y, vx, vy, c }, with c the 4 × 4 table of ⟨δa δb⟩ for a, b in x, y, vx, vy, row by row, while it is a wave, and without c once
// it is a beam. It is never changed, only replaced, so branches share the balls that are the same in both. One in a pocket is { in, x, y }.
/** The spreads after a free flight of `t`: exact for a wave, too. */
export function spreads(c, t) {
  const o = c.slice();
  for (let i = 0; i < 2; i++) for (let j = 0; j < 4; j++) o[4 * i + j] += t * c[4 * (i + 2) + j];
  for (let i = 0; i < 4; i++) for (let j = 0; j < 2; j++) o[4 * i + j] += t * o[4 * i + j + 2];
  return o;
}
/** A ball `t` later, if it meets nothing. */
export const later = (b, t) => (b.in !== undefined || !t ? b : { x: b.x + b.vx * t, y: b.y + b.vy * t, vx: b.vx, vy: b.vy, c: b.c && spreads(b.c, t) });
/** The smallest Gaussian that Heisenberg allows: `sigma` wide, or [along, across] the way it goes, with ħ/2σ of velocity each way. */
export function wave({ x, y, vx = 0, vy = 0 }, sigma, hbar) {
  const [a, b] = [sigma].flat().length === 2 ? sigma : [sigma, sigma];
  const v = hypot(vx, vy);
  const [e, f] = v ? [vx / v, vy / v] : [1, 0];
  const c = new Float64Array(16);
  const put = (at, along, across) => {
    c[at] = along * e * e + across * f * f;
    c[at + 5] = along * f * f + across * e * e;
    c[at + 1] = c[at + 4] = (along - across) * e * f;
  };
  put(0, a * a, b * b);
  put(10, (hbar / (2 * a)) ** 2, (hbar / (2 * b)) ** 2);
  return { x, y, vx, vy, c };
}
/** What a resting ball is made: of all waves, the one that is narrowest when the shot is over, because it widens by no more than √2 meanwhile. */
export const resting = (hbar, time = POOL.run) => sqrt((hbar * time) / 2);

/** The rows of a triangle T with T Tᵀ = c, to make offsets with the spreads of `c` out of four standard normal numbers. */
function roots(c) {
  const T = new Float64Array(16);
  for (let i = 0; i < 4; i++) {
    for (let j = 0; j <= i; j++) {
      let s = c[4 * i + j];
      for (let k = 0; k < j; k++) s -= T[4 * i + k] * T[4 * j + k];
      T[4 * i + j] = i === j ? sqrt(max(s, 0)) : T[5 * j] > 1e-9 ? s / T[5 * j] : 0;
    }
  }
  return T;
}
/** The beam of a wave that four standard normal numbers stand for. For a Gaussian wave places and velocities have a joint chance, its Wigner function. */
function beam(b, T, z) {
  const d = [0, 0, 0, 0];
  for (let i = 0; i < 4; i++) for (let j = 0; j <= i; j++) d[i] += T[4 * i + j] * z[j];
  return { x: b.x + d[0], y: b.y + d[1], vx: b.vx + d[2], vy: b.vy + d[3] };
}
/** `n` points of a cube of `dim` dimensions, more even than by chance, as standard normal numbers. */
function evenly(n, dim, random) {
  let g = 1.5;
  for (let i = 0; i < 40; i++) g = (1 + g) ** (1 / (dim + 1));
  const start = Array.from({ length: dim }, random);
  return Array.from({ length: n }, (_, k) => {
    const u = start.map((s, d) => (s + (k + 1) * g ** -(d + 1)) % 1);
    const z = [];
    for (let d = 0; d < dim; d += 2) {
      const r = sqrt(-2 * log(1 - u[d]));
      z.push(r * cos(2 * PI * u[d + 1]), r * sin(2 * PI * u[d + 1]));
    }
    return z;
  });
}

// --- a shot --------------------------------------------------------------------------------------------------------------------------------
let ids = 0;
/** One shot in all its branches. `balls` are where they lie, the first of them the cue ball; `v` is how it is struck, and `sigma` how sharp its place is. */
export class Branches {
  t = 0;
  hits = 0;
  constructor({ balls, v, sigma, hbar, rate = 0, random, most = POOL.most, rest = resting(hbar), run = POOL.run }) {
    Object.assign(this, { hbar, rate, random, most, run, n: balls.length, lot: 0 });
    const start = balls.map((b, i) => (b.in !== undefined ? { in: b.in, x: b.x, y: b.y } : i === 0 ? wave({ ...b, vx: v[0], vy: v[1] }, sigma, hbar) : wave({ x: b.x, y: b.y }, rest, hbar)));
    // `w` is its chance, and `many` how many branches it stands for once some have been drawn out of many.
    this.list = [{ w: 1, many: 1, t: 0, balls: start, next: null, last: -1 }];
    this.events = [];
    this.ticks = 0;
  }
  get count() {
    return this.list.length;
  }
  /** How many branches there would be if none had been dropped: an estimate that is right on average. */
  get full() {
    return this.list.reduce((s, b) => s + b.many, 0);
  }
  /** Goes on to the time `t`, in whole ticks, so that the same shot comes out however the time is cut into frames. */
  to(t) {
    const goal = Math.floor(min(t, this.run) / POOL.tick + 1e-6);
    while (this.ticks < goal) {
      this.t = ++this.ticks * POOL.tick;
      this.#roll(this.t);
      if (this.rate) this.collapse(POOL.tick);
    }
  }
  /** What happens next in a branch, if nothing else does: [time, kind, ball, other]. "cut" is a meeting of waves that have to be made beams first. */
  #next({ balls, t }) {
    let first = [Infinity];
    const { pockets } = POOL;
    const n = balls.length;
    for (let i = 0; i < n; i++) {
      const a = balls[i];
      if (a.in !== undefined) continue;
      // A wave as good as at rest is left alone: the collapse nudges it, and its cushion is no more than a turning point.
      const moves = a.c ? hypot(a.vx, a.vy) > SLOW : a.vx || a.vy;
      if (!moves && a.c) {
        const at = t + min(toRail(a.x, a.vx, HX), toRail(a.y, a.vy, HY));
        if (at < first[0]) first = [at, "rail", i, toRail(a.x, a.vx, HX) < toRail(a.y, a.vy, HY) ? 0 : 1];
      }
      if (moves) {
        const [tx, ty] = [toRail(a.x, a.vx, HX), toRail(a.y, a.vy, HY)];
        // A wave is cut before any of it can reach the cushion.
        const spare = a.c ? 0.5 : 0;
        const at = t + max(min(tx, ty) - spare, 0);
        if (at < first[0]) first = a.c ? [at, "cut", i, null] : [at, "rail", i, tx < ty ? 0 : 1];
        for (let p = 0; p < pockets.length; p++) {
          const [x, y, r] = pockets[p];
          const at = t + (a.c ? near(a, POCKETS[p], r) : meets(a.x - x, a.y - y, a.vx, a.vy, r));
          if (at < first[0]) first = [at, a.c ? "cut" : "pocket", i, a.c ? null : p];
        }
      }
      for (let j = i + 1; j < n; j++) {
        const b = balls[j];
        if (b.in !== undefined || (a.c && b.c && !moves && hypot(b.vx, b.vy) <= SLOW)) continue; // two that rest do not meet
        const at = t + (a.c || b.c ? near(a, b, TOUCH) : meets(a.x - b.x, a.y - b.y, a.vx - b.vx, a.vy - b.vy, TOUCH));
        if (at < first[0]) first = [at, a.c || b.c ? "cut" : "ball", i, j];
      }
    }
    return first;
  }
  #roll(goal) {
    const out = [];
    // All branches take their next step before any takes another, so that those drawn from are at about the same depth.
    for (let todo = this.list; todo.length;) {
      const made = [];
      for (const it of todo) {
        it.next ??= this.#next(it);
        if (it.next[0] >= goal) out.push(it);
        else made.push(...this.#do(it));
      }
      todo = made;
      if (todo.length + out.length <= this.most) continue;
      const all = this.#thin([...out.map((b) => [b, true]), ...made.map((b) => [b, false])]);
      out.length = 0;
      todo = [];
      for (const [b, ready] of all) (ready ? out : todo).push(b);
    }
    this.list = out;
  }
  /** Keeps `most` branches or fewer: the likely ones, and of the others some by lot, which then stand for the rest. All chances stay right on average. */
  #thin(list) {
    const goal = round(0.9 * this.most);
    if (list.length <= goal) return list;
    const w = list.map(([b]) => b.w).sort((a, b) => b - a);
    let rest = w.reduce((a, b) => a + b, 0);
    let k = 0;
    while (k < goal - 1 && w[k] * (goal - k) >= rest) rest -= w[k++];
    const least = rest / (goal - k);
    let u = this.random() * least;
    const out = [];
    for (const it of list) {
      const [b] = it;
      if (b.w >= least) {
        out.push(it);
        continue;
      }
      u -= b.w;
      if (u >= 0) {
        this.lot += b.w;
        continue;
      }
      u += least;
      b.many *= least / b.w;
      b.w = least;
      out.push(it);
    }
    return out;
  }
  #at(it, t) {
    if (t <= it.t) return;
    const dt = t - it.t;
    it.balls = it.balls.map((b) => this.#later(b, it.t, dt));
    it.t = t;
  }
  #cache = new WeakMap();
  /** `later`, once for all the branches that share a ball. */
  #later(b, t, dt) {
    if (b.in !== undefined) return b;
    const was = this.#cache.get(b);
    if (was && was[0] === dt) return was[1];
    const now = later(b, dt);
    this.#cache.set(b, [dt, now]);
    return now;
  }
  #with(it, w, changes) {
    const balls = it.balls.slice();
    for (const [i, b] of changes) balls[i] = b;
    return { w, many: it.many, t: it.t, balls, next: null, last: -1 };
  }
  #do(it) {
    const [t, kind, i, j] = it.next;
    this.#at(it, t);
    it.next = null;
    const { balls } = it;
    const a = { ...balls[i] };
    if (kind === "cut") {
      const both = [i, j].filter((k) => k !== null && balls[k].c);
      const many = both.length === 2 || j === null ? POOL.first : POOL.later;
      const T = both.map((k) => roots(balls[k].c));
      return evenly(many, 4 * both.length, this.random).map((z) => {
        const one = this.#with(it, it.w / many, both.map((k, m) => [k, settled(beam(balls[k], T[m], z.slice(4 * m)))]));
        clear(one.balls, both);
        return one;
      });
    }
    if (kind === "rail") {
      a[j ? "vy" : "vx"] *= -1;
      if (a.c) a.c = a.c.map((v, q) => ((q >> 2) % 2 === j) !== (q % 2 === j) ? -v : v);
      it.balls[i] = a;
    } else if (kind === "pocket") it.balls[i] = this.#drop(j);
    else {
      const b = { ...balls[j] };
      // Three balls that are jammed into each other would go on for ever, so after many hits at one moment a pair is let through.
      it.jam = t - it.last < 1e-7 ? (it.jam ?? 0) + 1 : 0;
      it.last = t;
      if (it.jam > 40) {
        const d = hypot(b.x - a.x, b.y - a.y) || 1;
        const by = (TOUCH + 0.02 - d) / 2 / d;
        const [dx, dy] = [(b.x - a.x) * by, (b.y - a.y) * by];
        Object.assign(a, { x: a.x - dx, y: a.y - dy });
        Object.assign(b, { x: b.x + dx, y: b.y + dy });
      }
      knock(a, b);
      this.hits += it.w;
      this.events.push({ kind: "hit", t, w: it.w, x: (a.x + b.x) / 2, speed: hypot(b.vx - balls[j].vx, b.vy - balls[j].vy) });
      it.balls[i] = a;
      it.balls[j] = b;
    }
    return [it];
  }
  #in = POOL.pockets.map(([x, y], p) => ({ in: p, x, y }));
  #drop(p) {
    return this.#in[p];
  }
  /** Brings every branch to the time now, so that all can be compared. */
  now() {
    for (const it of this.list) this.#at(it, this.t);
    return this.list;
  }
  /**
   * The collapse, over a short time: a noise reads every ball's place, weakly. What it reads makes branches that agree with it likelier, pulls each wave a
   * little towards it and narrows it, and kicks its velocity as ħ demands. Two places a ball apart lose their coherence at `rate`.
   */
  collapse(dt, rate = this.rate) {
    const { random, hbar, n } = this;
    const list = this.now();
    const V = (TOUCH * TOUCH) / (8 * rate * dt); // the variance of what is read
    const root = sqrt(V);
    for (let i = 0; i < n; i++) {
      if (list.every((it) => it.balls[i].in !== undefined && it.balls[i] === list[0].balls[i])) continue;
      let u = random();
      const { balls } = list.find((it) => (u -= it.w) < 0) ?? list[0];
      const real = balls[i];
      let [x, y] = [real.x, real.y];
      if (real.c) {
        const [p, q] = drawn(real.c, random);
        x += p;
        y += q;
      }
      x += root * normal(random);
      y += root * normal(random);
      const done = new Map();
      let all = 0;
      for (const it of list) {
        const b = it.balls[i];
        if (!done.has(b)) done.set(b, read(b, x, y, V, hbar, random));
        const [like, now] = done.get(b);
        it.w *= like;
        if (now !== b) {
          it.balls[i] = now;
          it.next = null;
        }
        all += it.w;
      }
      for (const it of list) it.w /= all;
    }
    const kept = list.filter((it) => it.w > 1e-6);
    const all = kept.reduce((s, it) => s + it.w, 0);
    for (const it of kept) it.w /= all;
    this.list = kept;
  }
  /** Somebody looks: one branch, with its chance, and in it a place and a velocity for every ball, drawn together. All of them are settled by the one look. */
  look() {
    const { random } = this;
    const list = this.now();
    let u = random();
    const it = list.find((b) => (u -= b.w) < 0) ?? list.at(-1);
    return { chance: it.w, balls: apart(this.#places(it)) };
  }
  /** A place for every ball of a branch, and the velocity that goes with it. */
  #places({ balls }) {
    return balls.map((b) => (b.in !== undefined ? { ...b } : settled(b.c ? beam(b, roots(b.c), normals(this.random)) : b)));
  }
  /**
   * Not a look but a cheat: of all that a look at this ball could find, somebody picks one, so this is post-selection and no measurement. `at` is a place
   * [x, y], or a pocket's number. The ball is then there, and a branch is drawn by its chance given that, so the others lie as they would have. `chance` is
   * what a look had of finding the ball there: its middle within a ball's radius, before balls that lie in each other are moved apart. Gives null if that is hardly ever.
   */
  choose(ball, at, least = 0.004) {
    const { random } = this;
    const list = this.now();
    const place = typeof at === "number" ? null : at;
    const fits = new Map(); // for each of the ball's states, its share within a radius, and its weight
    const fit = (b) => (place ? fitting(b, ...place) : b.in === at ? [1, 1] : [0, 0]);
    let [chance, all] = [0, 0];
    for (const it of list) {
      const b = it.balls[ball];
      if (!fits.has(b)) fits.set(b, fit(b));
      const [share, like] = fits.get(b);
      chance += it.w * share;
      all += it.w * like;
    }
    if (chance < least || !(all > 0)) return null;
    let u = random() * all;
    const it = list.find((it) => (u -= it.w * fits.get(it.balls[ball])[1]) < 0) ?? list.find((it) => fits.get(it.balls[ball])[1] > 0);
    const balls = this.#places(it);
    if (place) balls[ball] = given(it.balls[ball], place, random);
    return { chance, balls: apart(balls, ball) };
  }
  /** The chance that a ball is in a pocket: for each ball, one number for each pocket. */
  potted() {
    const out = Array.from({ length: this.n }, () => new Float64Array(POOL.pockets.length));
    for (const { w, balls } of this.list) balls.forEach((b, i) => b.in !== undefined && (out[i][b.in] += w));
    return out;
  }
  /** Bytes that the branches take: a ball that several share counts once. */
  bytes() {
    const seen = new Set();
    for (const { balls } of this.list) for (const b of balls) seen.add(b);
    return { shared: [...seen].reduce((s, b) => s + 32 + (b.c ? 128 : 0), 0) + this.list.length * (24 + 8 * this.n), balls: seen.size };
  }
  /** The mean momentum and energy of everything on the table, widths included, with what went into the pockets left out. */
  totals() {
    const sum = [0, 0, 0, 0];
    for (const { w, balls } of this.now()) for (const b of balls) {
      if (b.in !== undefined) continue;
      sum[0] += w * b.vx;
      sum[1] += w * b.vy;
      sum[2] += (w * (b.vx * b.vx + b.vy * b.vy)) / 2;
      if (b.c) sum[3] += (w * (b.c[10] + b.c[15])) / 2;
    }
    return { px: sum[0], py: sum[1], moving: sum[2], width: sum[3] };
  }
}
const POCKETS = POOL.pockets.map(([x, y]) => ({ x, y, vx: 0, vy: 0 }));
/** The spread of a ball's place along (ex, ey) after a time. */
const wide = ({ c }, ex, ey, t) => {
  if (!c) return 0;
  const f = [ex, ey, ex * t, ey * t];
  let s = 0;
  for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) s += f[i] * f[j] * c[4 * i + j];
  return s;
};
/** When two of which one at least is a wave have to be cut: a little before any of it can touch, or Infinity if it stays out of reach. */
function near(a, b, r) {
  const [rx, ry, wx, wy] = [a.x - b.x, a.y - b.y, a.vx - b.vx, a.vy - b.vy];
  const w2 = wx * wx + wy * wy;
  const rw = rx * wx + ry * wy;
  if (w2 < 1e-6 || rw >= 0) return Infinity;
  const w = sqrt(w2);
  const level = -rw / w2;
  const off = abs(rx * wy - ry * wx) / w;
  if (level < 100 && off > r + 6) return Infinity;
  const across = sqrt(wide(a, -wy / w, wx / w, level) + wide(b, -wy / w, wx / w, level));
  if (off > r + POOL.reach * across) return Infinity;
  const long = sqrt(wide(a, wx / w, wy / w, level) + wide(b, wx / w, wy / w, level));
  return max(level - (r + 2.5 * long) / w, 0);
}
/** Beams `fresh` out of waves that reached into another ball: no ball is inside another, so they are moved out, as little as it takes. */
function clear(balls, fresh) {
  for (let turn = 0; turn < 12; turn++) {
    let clean = true;
    for (const i of fresh) {
      const p = balls[i];
      for (let j = 0; j < balls.length; j++) {
        const q = balls[j];
        if (j === i || q.in !== undefined || q.c) continue;
        const [dx, dy] = [p.x - q.x, p.y - q.y];
        const d = hypot(dx, dy) || 1e-9;
        if (d >= TOUCH) continue;
        clean = false;
        const by = (TOUCH + 0.005 - d) / d / (fresh.includes(j) ? 2 : 1);
        p.x += dx * by;
        p.y += dy * by;
        if (fresh.includes(j)) {
          q.x -= dx * by;
          q.y -= dy * by;
        }
      }
    }
    if (clean) return;
  }
}
/** A place back on the table, for one beyond a cushion. */
export const fold = (x, h) => (x > h ? max(2 * h - x, -h) : x < -h ? min(-2 * h - x, h) : x);
/** Two numbers with the spreads of a place. */
function drawn(c, random) {
  const a = sqrt(max(c[0], 0));
  const b = a ? c[1] / a : 0;
  const [p, q] = [normal(random), normal(random)];
  return [a * p, b * p + sqrt(max(c[5] - b * b, 0)) * q];
}
const normals = (random) => [0, 0, 0, 0].map(() => normal(random));
/** A beam on the table: what is beyond a cushion has been reflected there. */
function settled({ x, y, vx, vy }) {
  const [p, q] = [fold(x, HX), fold(y, HY)];
  return { x: p, y: q, vx: p === x ? vx : -vx, vy: q === y ? vy : -vy };
}
/**
 * How well a ball goes with a place: the share of its chance that a look finds within a ball's radius of it, and the weight of that share, in which what is
 * nearer counts more, by a Gaussian a third of the radius wide. All or nothing for a beam, and for a wave a sum over the places a look can find.
 */
export function fitting(b, x, y) {
  if (b.in !== undefined) return [0, 0];
  const r2 = POOL.ball ** 2;
  if (!b.c) {
    const d2 = (fold(b.x, HX) - x) ** 2 + (fold(b.y, HY) - y) ** 2;
    return d2 < r2 ? [1, exp((-4.5 * d2) / r2)] : [0, 0];
  }
  const a = sqrt(b.c[0]);
  const k = b.c[1] / a;
  const d = sqrt(max(b.c[5] - k * k, 0));
  let [some, weight, all] = [0, 0, 0];
  for (let p = -4; p < 4.1; p += 0.2) for (let q = -4; q < 4.1; q += 0.2) {
    const v = exp(-(p * p + q * q) / 2);
    all += v;
    const d2 = (fold(b.x + a * p, HX) - x) ** 2 + (fold(b.y + k * p + d * q, HY) - y) ** 2;
    if (d2 >= r2) continue;
    some += v;
    weight += v * exp((-4.5 * d2) / r2);
  }
  return [some / all, weight / all];
}
/** The ball at a place where somebody wants it, with a velocity that goes with it there. */
function given(b, [x, y], random) {
  if (!b.c) return { ...settled(b), x, y };
  const { c } = b;
  const det = c[0] * c[5] - c[1] ** 2;
  // It may have got there by way of a cushion, so each of its images has a chance.
  const images = [x, 2 * HX - x, -2 * HX - x].flatMap((p) => [y, 2 * HY - y, -2 * HY - y].map((q) => {
    const [dx, dy] = [p - b.x, q - b.y];
    return [p, q, (c[5] * dx * dx - 2 * c[1] * dx * dy + c[0] * dy * dy) / (2 * det)];
  }));
  const least = min(...images.map(([, , e]) => e));
  let u = random() * images.reduce((s, [, , e]) => s + exp(least - e), 0);
  const [p, q] = images.find(([, , e]) => (u -= exp(least - e)) < 0) ?? images.find(([, , e]) => e === least);
  // Any beam of the wave, moved there, with the change of velocity that its spreads link to such a move.
  const z = beam(b, roots(c), normals(random));
  const [dx, dy] = [p - z.x, q - z.y];
  const [g, h] = [(c[5] * dx - c[1] * dy) / det, (c[0] * dy - c[1] * dx) / det];
  const [vx, vy] = [z.vx + c[8] * g + c[9] * h, z.vy + c[12] * g + c[13] * h];
  return { x, y, vx: p === x ? vx : -vx, vy: q === y ? vy : -vy };
}
/** How likely a wave makes a reading (x, y) of variance V, and the wave after it. */
function read(b, x, y, V, hbar, random) {
  if (b.in !== undefined) return [exp(-((b.x - x) ** 2 + (b.y - y) ** 2) / (2 * V)) / V, b];
  const { c } = b;
  if (!c) {
    const kick = hbar / (2 * sqrt(V));
    return [exp(-((b.x - x) ** 2 + (b.y - y) ** 2) / (2 * V)) / V, { x: b.x, y: b.y, vx: b.vx + kick * normal(random), vy: b.vy + kick * normal(random) }];
  }
  const [p, q, s] = [c[0] + V, c[5] + V, c[1]];
  const det = p * q - s * s;
  const [dx, dy] = [x - b.x, y - b.y];
  const like = exp(-(q * dx * dx - 2 * s * dx * dy + p * dy * dy) / (2 * det)) / sqrt(det);
  const gain = [0, 1, 2, 3].map((i) => [(c[4 * i] * q - c[4 * i + 1] * s) / det, (c[4 * i + 1] * p - c[4 * i] * s) / det]);
  const after = new Float64Array(16);
  for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) after[4 * i + j] = c[4 * i + j] - gain[i][0] * c[j] - gain[i][1] * c[4 + j];
  after[10] += (hbar * hbar) / (4 * V);
  after[15] += (hbar * hbar) / (4 * V);
  const add = gain.map(([g, h]) => g * dx + h * dy);
  return [like, { x: min(max(b.x + add[0], -HX), HX), y: min(max(b.y + add[1], -HY), HY), vx: b.vx + add[2], vy: b.vy + add[3], c: after }];
}
/** Moves balls that lie in each other apart, as little as it takes. The one numbered `fixed` stays where it is. */
export function apart(balls, fixed = -1) {
  for (let turn = 0; turn < 60; turn++) {
    let clean = true;
    for (let i = 0; i < balls.length; i++) for (let j = i + 1; j < balls.length; j++) {
      const [a, b] = [balls[i], balls[j]];
      if (a.in !== undefined || b.in !== undefined) continue;
      const [dx, dy] = [b.x - a.x, b.y - a.y];
      const d = hypot(dx, dy);
      if (d >= TOUCH + 0.01) continue;
      clean = false;
      const [ux, uy] = d > 1e-6 ? [dx / d, dy / d] : [1, 0];
      const by = TOUCH + 0.02 - d;
      const [p, q] = i === fixed ? [0, by] : j === fixed ? [by, 0] : [by / 2, by / 2];
      a.x = min(max(a.x - p * ux, -HX), HX);
      a.y = min(max(a.y - p * uy, -HY), HY);
      b.x = min(max(b.x + q * ux, -HX), HX);
      b.y = min(max(b.y + q * uy, -HY), HY);
    }
    if (clean) break;
  }
  return balls;
}
/** The same shot on an ordinary table, from exactly where the balls lie or, with `random`, from a place and velocity drawn from their waves. */
export function classical({ balls, v, sigma, hbar, rest = resting(hbar), random = null }) {
  return balls.map((b, i) => {
    if (b.in !== undefined) return { ...b };
    const it = i ? wave(b, rest, hbar) : wave({ ...b, vx: v[0], vy: v[1] }, sigma, hbar);
    if (!random) return { x: it.x, y: it.y, vx: it.vx, vy: it.vy };
    const [p, q] = drawn(it.c, random);
    const [r, s] = drawn(Float64Array.from([it.c[10], it.c[11], 0, 0, 0, it.c[15]]), random);
    return { x: it.x + p, y: it.y + q, vx: it.vx + r, vy: it.vy + s };
  });
}
