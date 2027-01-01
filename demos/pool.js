// Quantum pool: strike the cue ball, and every ball on the table is a wave until somebody looks, or until the collapse has seen to it. The physics is in
// parts/pool.js. Here are the game, the hands and the picture.

import { STORY, choice, define, range } from "./kit/define.js";
import { disc, pixels, polyline } from "./kit/draw.js";
import { inTurn } from "./kit/effects.js";
import { lay } from "./kit/field.js";
import { canvas } from "./kit/pictures.js";
import { level } from "./kit/plain.js";
import { css, phaseColour, tabled } from "./kit/colour.js";
import { Branches, POOL, TOUCH, apart, fold, knock, later, meets, roll, fitting } from "./parts/pool.js";

const { PI, atan2, cos, exp, floor, hypot, max, min, sin, sqrt } = Math;
const [HX, HY] = POOL.half;
const SPOT = [-9, 0];
const GAP = 2.55; // between middles in a rack: they do not quite touch, as waves need a little room
const ROW = (GAP * sqrt(3)) / 2;
const triangle = (x, rows) => Array.from({ length: rows }, (_, r) => Array.from({ length: r + 1 }, (_, k) => [x + r * ROW, (r / 2 - k) * GAP])).flat();
/** What lies on the table to begin with, and how many shots a careful computer needed on average at the usual setting. */
export const RACKS = {
  one: { words: "One ball", balls: [[7, 2.5]], par: 1.3, show: [5.6, 0.25] },
  three: { words: "Three balls", balls: triangle(5, 2), par: 3, show: [6, 0.3] },
  six: { words: "Six balls", balls: triangle(4, 3), par: 5, show: [6, 0.25] },
};
const FILM = { pace: 2.6, wait: 1.4, long: (2 * POOL.run) / 2.6 }; // units of time a second at the strike, seconds a result stands or a pause lasts, seconds a shot lasts
/** Where the film of a shot is after `s` seconds: it slows down evenly and stops. */
export const film = (s) => (s >= FILM.long ? POOL.run : FILM.pace * (s - (s * s) / (2 * FILM.long)));

/** How wide the cue ball's wave is at the strike. */
export const sharpness = ({ hbar, grip }) => grip * sqrt(hbar);

/** The collapse rate, 0 unless the clouds are to collapse all the time. */
const rateOf = ({ settle, rate }) => (settle === "rate" ? rate : 0);

/** The table with its clock, in seconds, the shot that is on it, and the count. Until somebody plays, it shows a shot of its own, over and over. */
export class Pool {
  t = 0;
  constructor(params, { random }) {
    Object.assign(this, { random, params, show: true, told: 0, knocks: 0 });
    this.#rack();
    this.#strike(RACKS[params.rack].show);
  }
  #rack() {
    this.balls = [SPOT, ...RACKS[this.params.rack].balls].map(([x, y]) => ({ x, y }));
    Object.assign(this, { shots: 0, cheats: 0, refused: -9, phase: "aim", since: 0, event: null, last: null, kept: null, wave: null, real: null, point: null, asked: -1, held: false, peak: 0 });
  }
  get left() {
    return this.balls.filter((b, i) => i && b.in === undefined).length;
  }
  /** A shot from the hand. The first one racks the balls again and starts the count. */
  strike(vx, vy) {
    if (this.show) {
      this.#rack();
      this.show = false;
    }
    if (this.phase === "done") this.#settle();
    if (this.phase !== "aim" || !this.left) return;
    this.shots++;
    this.last = { balls: this.balls.map((b) => ({ ...b })), v: [vx, vy] };
    this.#strike([vx, vy]);
  }
  /** The last shot once more, as the settings are now. It changes nothing in the game. */
  replay() {
    if (this.show || !this.last || this.phase === "run" || this.phase === "wait") return;
    if (this.phase === "done") this.#settle();
    this.kept ??= this.balls;
    this.balls = this.last.balls.map((b) => ({ ...b }));
    this.#strike(this.last.v);
  }
  #strike(v) {
    const { balls, params, random } = this;
    Object.assign(this, { phase: "run", since: 0, event: null, v, point: null, asked: -1, held: false, peak: 0, hits: 0 });
    this.told++;
    this.wave = this.real = null;
    if (params.mode === "classical") {
      this.real = balls.map((b, i) => ({ ...b, vx: i ? 0 : v[0], vy: i ? 0 : v[1] }));
      this.ticks = 0;
    } else this.wave = new Branches({ balls, v, sigma: sharpness(params), hbar: params.hbar, rate: rateOf(params), random, most: params.beams });
  }
  /** Somebody looks. If the balls still roll, they go on from there as on an ordinary table. */
  look() {
    if (!this.wave || (this.phase !== "run" && this.phase !== "wait")) return;
    const { chance, balls } = this.wave.look();
    this.#settled({ kind: "looked", chance, from: this.wave.count }, balls);
  }
  /**
   * The cheat, where it is switched on: the ball meant at a place is there, whatever its chance was. In the mouth of a pocket it is the likeliest ball in
   * that pocket, and of those rather a coloured one. Where there is hardly any chance nothing happens, and the table says so.
   */
  cheat(x, y) {
    if (this.params.cheat !== "on" || !this.wave || (this.phase !== "run" && this.phase !== "wait")) return;
    const { wave } = this;
    const from = wave.count;
    let [ball, at] = [-1, [min(max(x, -HX), HX), min(max(y, -HY), HY)]];
    const hole = POOL.pockets.findIndex(([a, b, r]) => hypot(x - a, y - b) < 0.86 * r);
    if (hole >= 0) {
      const in_ = wave.potted().map((all, i) => (this.balls[i].in === undefined ? all[hole] : 0));
      const best = in_.indexOf(max(...in_.slice(1)), 1);
      [ball, at] = [in_[best] > 0.004 ? best : 0, hole];
    } else ball = pick(wave.now(), wave.n, at, this.asked)?.ball ?? -1;
    const made = ball >= 0 && wave.choose(ball, at);
    this.point = null;
    this.held = false;
    if (!made) {
      this.refused = this.t;
      return;
    }
    if (!this.show && !this.kept) this.cheats++;
    this.#settled({ kind: "cheat", chance: made.chance, from, ball, hole }, made.balls);
  }
  #settled(event, balls) {
    this.event = { ...event, at: this.t };
    this.told++;
    this.real = balls.map((b) => (b.in !== undefined ? { ...b, vx: 0, vy: 0 } : b));
    this.ticks = this.wave.ticks;
    this.wave = null;
    this.point = null;
    if (this.phase === "wait") this.#done();
  }
  #done() {
    this.phase = "done";
    this.since = 0;
    this.told++;
    const was = this.balls;
    this.balls = apart(this.real.map((b) => (b.in !== undefined ? { in: b.in, x: b.x, y: b.y } : { x: b.x, y: b.y })));
    this.real = null;
    const fell = this.balls.map((b, i) => i).filter((i) => this.balls[i].in !== undefined && was[i].in === undefined);
    this.result = { fell: fell.filter(Boolean), scratch: fell.includes(0) };
    if (this.result.scratch && !this.kept && !this.show) this.shots++;
  }
  /** Ready for the next shot: the cue ball back on its spot if it had dropped, and after a replay everything as it was. */
  #settle() {
    if (this.phase !== "done") return;
    this.phase = "aim";
    if (this.kept) {
      this.balls = this.kept;
      this.kept = null;
      this.event = null;
    } else if (this.balls[0].in !== undefined) {
      this.balls[0] = { x: SPOT[0], y: SPOT[1] };
      apart(this.balls);
    }
  }
  /**
   * What if this ball were there? The others then show where they would be. Nobody looks, so it changes nothing, but it puts off the collapse at the end
   * of a shot for as long as a finger is down, `held`, and for a pause after that.
   */
  ask(x, y, held = false) {
    this.point = x === undefined ? null : [x, y];
    if (!this.point) this.asked = -1;
    this.held = held && this.point !== null;
    if (this.phase === "wait" && this.point && pick(this.wave.now(), this.wave.n, this.point, this.asked)) this.rest = FILM.wait;
  }
  advance(by) {
    this.t += by;
    for (let left = by; left > 1e-9;) {
      if (this.phase === "aim") return;
      if (this.phase === "wait") {
        const alone = !this.wave.rate && (this.show || this.params.settle !== "look") && !this.held; // whether the clouds collapse after a pause
        const go = alone ? min(left, this.rest) : left;
        this.since += go;
        left -= go;
        if (this.wave.rate) this.#finish();
        else if (alone && (this.rest -= go) < 1e-9) this.look();
        continue;
      }
      const whole = this.phase === "run" ? FILM.long : FILM.wait;
      const go = min(left, whole - this.since);
      this.since += go;
      left -= go;
      if (this.phase === "run") this.#film();
      if (this.since < whole - 1e-9) continue;
      if (this.phase === "run") {
        if (this.real) this.#done();
        else {
          this.phase = "wait";
          this.since = 0;
          this.rest = FILM.wait;
          this.finished = 0;
        }
      } else if (this.show) {
        this.#rack();
        this.#strike(RACKS[this.params.rack].show);
      } else this.#settle();
    }
  }
  #film() {
    const t = film(this.since);
    if (this.wave) {
      const before = this.wave.hits;
      this.wave.to(t);
      this.knocks += this.wave.hits - before;
      this.peak = max(this.peak, this.wave.count);
      return;
    }
    const goal = floor(t / POOL.tick + 1e-6);
    for (; this.ticks < goal; this.ticks++) roll(this.real, POOL.tick, (kind) => (this.knocks += kind === "ball" ? 1 : 0));
  }
  /** The film has stopped, and the collapse goes on, faster and faster, until one branch is all but alone. */
  #finish() {
    const { wave } = this;
    const goal = floor(this.since / 0.05 + 1e-6);
    for (; this.finished < goal && this.phase === "wait"; this.finished++) {
      wave.collapse(POOL.tick, wave.rate * 1.12 ** this.finished);
      if (wave.list.reduce((m, b) => max(m, b.w), 0) > 0.98 || this.finished > 90) this.look();
    }
  }
  set(params, changed) {
    const was = this.params;
    this.params = params;
    if (changed.includes("rack")) {
      this.#rack();
      if (this.show) this.#strike(RACKS[params.rack].show);
    } else if (this.show) {
      if (changed.length) {
        this.#rack();
        this.#strike(RACKS[params.rack].show);
      }
    } else if (params.mode !== was.mode && this.last) {
      // The same shot the other way.
      if (this.phase === "run" || this.phase === "wait") {
        this.balls = this.last.balls.map((b) => ({ ...b }));
        this.#strike(this.last.v);
      } else this.replay();
    } else if (this.wave && rateOf(params) !== rateOf(was)) this.wave.rate = rateOf(params);
    return true;
  }
  again() {
    this.show = false;
    this.#rack();
  }
  frame() {
    const { phase, params, event, shots, show, since, wave, real, told, knocks, kept, result, left, hits, cheats } = this;
    const out = { phase, event, shots, show, since, told, knocks, left, hits, replay: Boolean(kept), result: phase === "done" ? result : null, again: Boolean(this.last), n: this.balls.length, hbar: params.hbar, cheats, cheat: params.cheat === "on", refused: this.t - this.refused < 1.8 };
    out.extent = { x0: -POOL.half[0] - POOL.ball, x1: POOL.half[0] + POOL.ball, y0: -POOL.half[1] - POOL.ball, y1: POOL.half[1] + POOL.ball };
    // The physics goes in ticks, and slower and slower as the film does. So that the picture moves in every frame, it is drawn between two ticks.
    const on = phase === "run" ? max(film(since) - (wave ?? this).ticks * POOL.tick, 0) : 0;
    if (!wave) {
      let balls = real ?? this.balls;
      if (real && on) roll((balls = real.map((b) => ({ ...b }))), on);
      out.balls = balls.map(({ x, y, in: p }) => ({ x, y, p }));
      return out;
    }
    // While nothing moves the same clouds serve again.
    const key = `${wave.ticks} ${on} ${this.finished ?? 0} ${phase} ${this.point}`;
    if (this.seen?.wave !== wave || this.seen.key !== key) this.seen = { wave, key, ...clouds(wave, on, this.point, this.asked) };
    const { sure, potted, peaks, asked } = this.seen;
    this.asked = asked?.ball ?? -1;
    if (this.sized?.list !== wave.list) this.sized = { list: wave.list, bytes: wave.bytes().shared, full: wave.full };
    const { bytes, full } = this.sized;
    const [map, ghost] = [this.seen.map, this.seen.ghost].map((all) => all?.map((m) => m?.slice() ?? null) ?? null);
    return {
      ...out, balls: sure, map, ghost, spare: [...map, ...(ghost ?? [])].filter(Boolean), potted, peaks, asked, branches: wave.count, full, bytes,
      rate: wave.rate, point: this.point, alone: params.settle === "stop",
    };
  }
}

// --- clouds ----------------------------------------------------------------------------------------------------------------------------------
/** Points of a round Gaussian of width 1, each with its share. */
const ROUND = (() => {
  const all = [];
  for (let p = -7; p <= 7; p++) for (let q = -7; q <= 7; q++) if (p * p + q * q < 52) all.push([p / 2.4, q / 2.4, exp(-(p * p + q * q) / 11.52)]);
  const sum = all.reduce((s, [, , v]) => s + v, 0);
  return all.map(([p, q, v]) => [p, q, v / sum]);
})();
const MAP = { w: 240, h: 120, cell: 0.15 }; // the whole table, from cushion to cushion
/** Which ball somebody means who points at a place, and its chance to be there: the likeliest, but the one of a moment ago unless another is clearly likelier. */
function pick(list, n, [x, y], was) {
  const chance = new Float64Array(n);
  const waves = new Map(); // a wave is spread out itself, and many branches share it
  for (const { w, balls } of list) for (let i = 0; i < n; i++) {
    const b = balls[i];
    if (b.c) {
      if (!waves.has(b)) waves.set(b, fitting(b, x, y)[0]);
      chance[i] += w * waves.get(b);
    } else if (b.in === undefined && (b.x - x) ** 2 + (b.y - y) ** 2 < POOL.ball ** 2) chance[i] += w;
  }
  let ball = chance.indexOf(max(...chance));
  if (was >= 0 && chance[was] > 0.6 * chance[ball]) ball = was;
  return chance[ball] > 0.004 ? { ball, chance: chance[ball] } : null;
}
/** The balls of a branch a little later, less than a tick. Of what happens meanwhile only its next hit counts, and a cushion by `fold`. */
function soon({ balls, next }, now, on) {
  if (!on || next?.[1] !== "ball" || next[0] >= now + on) return balls;
  const [t, , i, j] = next;
  const out = balls.slice();
  const [a, b] = [i, j].map((k) => ({ ...balls[k] }));
  // To the hit, and then as far back from it with the new velocities: from there both go on by the same step as the others.
  for (const one of [a, b]) {
    one.x += one.vx * (t - now);
    one.y += one.vy * (t - now);
  }
  knock(a, b);
  for (const one of [a, b]) {
    one.x -= one.vx * (t - now);
    one.y -= one.vy * (t - now);
  }
  out[i] = a;
  out[j] = b;
  return out;
}
/**
 * How likely each spot is covered by each ball, a time `on` after the last tick: its places in all branches, each as large as a ball. A ball that is in
 * one place in all of them comes back in `sure`. With a `point`, only the branches count in which the ball meant is there; `ghost` is then how likely it
 * was with all of them. `potted` is how each stands with the pockets, and `peaks` where each is likeliest.
 */
function clouds(wave, on, point, was) {
  const list = wave.now();
  const { n } = wave;
  const all = list.map((it) => soon(it, wave.t, on));
  const near = (x, y) => (fold(x, HX) - point[0]) ** 2 + (fold(y, HY) - point[1]) ** 2 < POOL.ball ** 2;
  const waves = new Map();
  const there = (b) => {
    if (b.in !== undefined) return 0;
    if (!b.c) return near(b.x + b.vx * on, b.y + b.vy * on) ? 1 : 0;
    if (!waves.has(b)) waves.set(b, fitting(later(b, on), ...point)[0]);
    return waves.get(b);
  };
  const asked = point && pick(list, n, point, was);
  let weight = null;
  if (asked) {
    weight = list.map((it, m) => it.w * there(all[m][asked.ball]));
    asked.chance = weight.reduce((a, b) => a + b, 0);
    if (asked.chance > 0.002) weight = weight.map((w) => w / asked.chance);
    else weight = null;
  }
  const [whole, part] = [new Float64Array(list.length), new Float64Array(list.length)];
  const map = [];
  const sure = [];
  const peaks = [];
  const ghost = weight ? [] : null;
  const potted = Array.from({ length: n }, () => POOL.pockets.map(() => 0));
  for (let i = 0; i < n; i++) {
    // Many branches share a ball, so each is drawn once, with the chances of all of them.
    const seen = new Map();
    for (let m = 0; m < list.length; m++) {
      const b = all[m][i];
      let k = seen.get(b);
      if (k === undefined) {
        seen.set(b, (k = seen.size));
        whole[k] = part[k] = 0;
      }
      whole[k] += list[m].w;
      if (weight) part[k] += weight[m];
    }
    if (seen.size === 1) {
      const [only] = seen.keys();
      if (only.in !== undefined) potted[i][only.in] = 1;
      if (!only.c) {
        sure.push({ x: fold(only.x + only.vx * on, HX), y: fold(only.y + only.vy * on, HY), p: only.in });
        for (const list of [map, peaks, ghost]) list?.push(null);
        continue;
      }
    }
    sure.push(null);
    EDGES.fill(0);
    if (weight) PART.fill(0);
    for (const [b, m] of seen) {
      const [v, u] = [whole[m], part[m]];
      if (b.in !== undefined) {
        potted[i][b.in] += weight ? u : v;
        continue;
      }
      if (!b.c) {
        stamp(fold(b.x + b.vx * on, HX), fold(b.y + b.vy * on, HY), v, EDGES, u, PART);
        continue;
      }
      // A wave, as points on its own axes.
      const { x, y, c } = later(b, on);
      const a = sqrt(c[0]);
      const k = c[1] / a;
      const d = sqrt(max(c[5] - k * k, 0));
      const spots = ROUND.map(([p, q, part]) => [x + a * p, y + k * p + d * q, part]);
      // Of the wave of the ball meant, only the part that is there.
      const meant = u && i === asked.ball ? spots.map(([x, y, part]) => (near(x, y) ? part : 0)) : null;
      const all = meant?.reduce((s, v) => s + v, 0) || 0;
      spots.forEach(([x, y, part], m) => stamp(fold(x, HX), fold(y, HY), v * part, EDGES, all ? (u * meant[m]) / all : u * part, PART));
    }
    const [one, peak] = added(weight ? PART : EDGES);
    map.push(one);
    peaks.push(peak);
    ghost?.push(added(EDGES)[0]);
  }
  return { map, ghost, sure, potted, peaks, asked: weight ? asked : null };
}
const EDGES = new Float64Array((MAP.w + 1) * MAP.h);
const PART = new Float64Array((MAP.w + 1) * MAP.h);
/** A ball at (x, y) with the chance `v`: in each row only where it begins and where it ends, each shared between two cells. The same into `other` with `u`. */
function stamp(x, y, v, edges, u, other) {
  const { h, cell } = MAP;
  const wide = MAP.w + 1;
  const p = (x + 18) / cell;
  const q = (y + 9) / cell - 0.5;
  const r = POOL.ball / cell;
  const last = min(floor(q + r), h - 1);
  for (let j = max(Math.ceil(q - r), 0), row = j * wide; j <= last; j++, row += wide) {
    const half = sqrt(r * r - (j - q) * (j - q));
    const a = p - half;
    const b = p + half;
    const k = a | 0;
    const l = b | 0;
    const f = a - k;
    const g = b - l;
    if (v) {
      edges[row + k] += v - v * f;
      edges[row + k + 1] += v * f;
      edges[row + l] -= v - v * g;
      edges[row + l + 1] -= v * g;
    }
    if (u) {
      other[row + k] += u - u * f;
      other[row + k + 1] += u * f;
      other[row + l] -= u - u * g;
      other[row + l + 1] -= u * g;
    }
  }
}
/** The chances from their edges, and the largest of them with its place. */
function added(edges) {
  const { w, h, cell } = MAP;
  const out = new Float32Array(w * h);
  let [best, at] = [0, 0];
  for (let j = 0, q = 0, e = 0; j < h; j++, e++) {
    let sum = 0;
    for (let i = 0; i < w; i++, q++, e++) {
      sum += edges[e];
      if (sum < 1e-9) continue;
      out[q] = sum;
      if (sum > best) [best, at] = [sum, q];
    }
  }
  return [out, best ? [best, ((at % w) + 0.5) * cell - 18, (floor(at / w) + 0.5) * cell - 9] : null];
}

// --- hands -------------------------------------------------------------------------------------------------------------------------------------
const PULL = 0.5;
/** The strike for a line from the cue ball to a place: the longer, the harder. */
export const struck = ([x, y], [a, b]) => {
  const long = hypot(a - x, b - y);
  const v = long < 1.4 ? 0 : min(PULL * long, POOL.fastest);
  return [(v * (a - x)) / (long || 1), (v * (b - y)) / (long || 1)];
};
const cueOf = ({ show, balls }) => (show ? SPOT : balls[0]?.p === undefined && balls[0] ? [balls[0].x, balls[0].y] : SPOT);
const ready = ({ show, phase, left }) => show || (left > 0 && (phase === "aim" || phase === "done"));
const spread = ({ frame: { phase, show } }) => !show && (phase === "wait" || phase === "run");
const hand = {
  down(p, state, view) {
    const { frame, keep } = state;
    const on = lay(frame.extent, state);
    if (!on.inside(p.x, p.y)) return false;
    if (spread(state)) {
      if (frame.map) view.act("ask", ...on.find(p.x, p.y), Boolean(p.touch || frame.cheat));
      keep.asks = true;
      return true;
    }
    if (!ready(frame) || frame.replay) return frame.replay;
    keep.draft = on.find(p.x, p.y);
    return true;
  },
  move(p, state, view) {
    const { frame, keep } = state;
    const on = lay(frame.extent, state);
    if (keep.asks && frame.map) view.act("ask", ...on.find(p.x, p.y), Boolean(p.touch || frame.cheat));
    else if (keep.draft) keep.draft = on.find(p.x, p.y);
    return true;
  },
  up(p, state, view) {
    const { frame, keep } = state;
    const { draft } = keep;
    keep.draft = null;
    if (keep.asks) {
      keep.asks = false;
      const on = p && lay(frame.extent, state);
      if (frame.cheat && frame.map && on?.inside(p.x, p.y)) view.act("cheat", ...on.find(p.x, p.y));
      else if (p?.touch) view.act("ask");
      return true;
    }
    if (!draft) return true;
    const v = struck(cueOf(frame), draft);
    if (v[0] || v[1]) {
      view.act("strike", ...v);
      // The mouse is still over the table, so from now on it asks.
      const on = p && !p.touch && lay(frame.extent, state);
      if (on && on.inside(p.x, p.y)) view.act("ask", ...on.find(p.x, p.y));
      view.play();
    }
    return true;
  },
  cancel(p, { keep }, view) {
    if (keep.asks) view?.act("ask");
    keep.draft = null;
    keep.asks = false;
    return true;
  },
  over(p, state, view) {
    if (!spread(state) || !state.frame.map) return true;
    const on = lay(state.frame.extent, state);
    if (on.inside(p.x, p.y)) view.act("ask", ...on.find(p.x, p.y));
    return true;
  },
  leave(p, { frame, keep }, view) {
    if (frame.point) view.act("ask");
    keep.draft = null;
    return true;
  },
  keys: { " ": "Strike, and then look" },
  /** Arrow keys turn and lengthen the line, Enter strikes, and with the balls spread out Enter looks. */
  key(key, state, view) {
    const { frame, keep } = state;
    if (spread(state)) {
      if (key !== "Enter" && key !== " ") return false;
      view.act("look");
      return true;
    }
    if (!ready(frame) || frame.replay) return false;
    const at = cueOf(frame);
    const line = keep.draft ?? [at[0] + 8, at[1]];
    let [long, way] = [hypot(line[0] - at[0], line[1] - at[1]), atan2(line[1] - at[1], line[0] - at[0])];
    if (key === "ArrowLeft") way += 0.02;
    else if (key === "ArrowRight") way -= 0.02;
    else if (key === "ArrowUp") long = min(long + 0.5, POOL.fastest / PULL);
    else if (key === "ArrowDown") long = max(long - 0.5, 1.5);
    else if (key === "Escape") return this.cancel(null, { keep }, null);
    else if ((key === "Enter" || key === " ") && keep.draft) return this.up(null, state, view);
    else return false;
    keep.draft = [at[0] + long * cos(way), at[1] + long * sin(way)];
    return true;
  },
};

// --- the picture -------------------------------------------------------------------------------------------------------------------------------
/** The balls' colours tell them apart and are no phases, which the notes say. The cue ball has none. */
const TURNS = [0, 0.62, 0.3, 0.12, 0.8, 0.45, 0];
const tint = [];
tabled(() => TURNS.forEach((u, i) => (tint[i] = phaseColour(cos(2 * PI * u), sin(2 * PI * u)))));
const colour = (i, theme) => (i ? css(tint[i]) : theme.strong);

function ball(c, on, theme, i, x, y, veil = 1) {
  const [u, v] = on.put(x, y);
  const r = POOL.ball * on.k;
  c.globalAlpha = veil;
  disc(c, u, v, r - 0.75, i ? colour(i, theme) : theme.light ? theme.paper : theme.strong, i ? null : theme.ink, 1.5);
  if (i) {
    disc(c, u, v, 0.52 * r, theme.paper);
    number(c, theme, i, u, v, r);
  }
  c.globalAlpha = 1;
}
function number(c, theme, i, u, v, r) {
  const font = c.font;
  c.font = font.replace(/[\d.]+px/, `${max(0.72 * r, 7).toFixed(1)}px`);
  c.fillStyle = theme.ink;
  c.textAlign = "center";
  c.fillText(String(i), u, v + 0.26 * r);
  c.font = font;
}

const FINE = 65535;
/** What is drawn for a chance of k/FINE. Small chances are drawn stronger than they are, or nobody would see them. */
const strong = [0.52, 0.42].map((power) => Float32Array.from({ length: FINE + 1 }, (_, k) => (k / FINE) ** power));
const GHOST = 0.3; // how strong the clouds of all branches stay while somebody points
/** The clouds, over the cloth. */
function haze(c, { frame: { map, ghost }, theme, keep }, on) {
  const { w, h } = MAP;
  const { turned } = on;
  const [width, height] = turned ? [h, w] : [w, h];
  const white = theme.light ? [0.02, 0.02, 0.025] : [1, 1, 1];
  const [r0, g0, b0] = theme.ground.map((v) => (theme.light ? v * 0.93 : v + 0.008));
  const table = strong[theme.light ? 1 : 0];
  const none = [r0, g0, b0].map((v) => level(min(v, 1)));
  const light = (keep.light ??= new Float32Array(4 * w * h)).fill(0);
  map.forEach((m, k) => {
    if (!m) return;
    const [tr, tg, tb] = k ? tint[k] : white;
    const back = ghost?.[k];
    for (let q = 0, p = 0; q < m.length; q++, p += 4) {
      let a = m[q] ? table[min(m[q] * FINE + 0.5, FINE) | 0] : 0;
      if (back?.[q]) a = max(a, GHOST * table[min(back[q] * FINE + 0.5, FINE) | 0]);
      if (!a) continue;
      light[p] += a * tr;
      light[p + 1] += a * tg;
      light[p + 2] += a * tb;
      light[p + 3] += a;
    }
  });
  pixels(c, {
    width, height, at: on.at, keep: (keep.sheet ??= {}),
    fill: (out) => {
      for (let j = 0, q = 0; j < h; j++) {
        for (let i = 0; i < w; i++, q += 4) {
          const p = 4 * (turned ? (w - 1 - i) * width + (h - 1 - j) : (h - 1 - j) * width + i);
          const all = light[q + 3];
          if (!all) {
            out[p] = none[0];
            out[p + 1] = none[1];
            out[p + 2] = none[2];
            out[p + 3] = 255;
            continue;
          }
          const s = all > 1 ? 1 / all : 1;
          const rest = all > 1 ? 0 : 1 - all;
          out[p] = level(min(light[q] * s + rest * r0, 1));
          out[p + 1] = level(min(light[q + 1] * s + rest * g0, 1));
          out[p + 2] = level(min(light[q + 2] * s + rest * b0, 1));
          out[p + 3] = 255;
        }
      }
    },
  });
}

function draw(c, state) {
  const { frame, params, theme, keep } = state;
  const { balls, map, phase, since, potted, result } = frame;
  const on = lay(frame.extent, state);
  const k = on.k;
  if (map) haze(c, state, on);
  else {
    c.fillStyle = theme.well;
    c.fillRect(...on.at);
  }
  c.strokeStyle = theme.rule;
  c.lineWidth = 2;
  c.strokeRect(...on.at);
  c.save();
  c.beginPath();
  c.rect(...on.at);
  c.clip();
  POOL.pockets.forEach(([x, y, r]) => {
    // A ball drops when its middle gets within r, so the hole is drawn so large that a ball there would hang over its edge.
    const [u, v] = on.put(x * 1.045, y * 1.06);
    disc(c, u, v, 0.86 * r * k, theme.light ? theme.ink : theme.paper, theme.rule, 1.5);
  });
  c.restore();
  balls.forEach((b, i) => {
    if (b && b.p === undefined) ball(c, on, theme, i, b.x, b.y);
  });
  if (map) labels(c, state, on);
  if (potted) tags(c, on, theme, potted);
  if (phase === "done" && since < 0.7 && frame.event) balls.forEach((b) => {
    if (!b) return;
    const [u, v] = on.put(b.x, b.y);
    disc(c, u, v, k * (POOL.ball + 2.4 * since), null, theme.veil(max(0.8 - 1.2 * since, 0)), 2);
  });
  if (map && frame.asked) links(c, on, theme, frame);
  if (!state.still) status(c, on, theme, frame);
  if (ready(frame) && !frame.show && !frame.replay && !keep.draft) {
    // Whose turn it is: the cue ball wears a ring.
    const [u, v] = on.put(...cueOf(frame));
    disc(c, u, v, (POOL.ball + 0.45) * k, null, theme.strong, 2);
  }
  if (result?.scratch) say(c, on, theme, "The cue ball dropped: one shot more");
  else if (phase === "done" && !frame.left && !frame.show && !frame.replay) say(c, on, theme, `Cleared in ${frame.shots}${frame.cheats ? `, with ${frame.cheats} ${frame.cheats === 1 ? "cheat" : "cheats"}` : ""}`);
  if (keep.draft && ready(frame)) guide(c, on, theme, frame, params, keep.draft);
}
function say(c, on, theme, words) {
  const [left, top, wide, tall] = on.at;
  const long = c.measureText(words).width + 24;
  c.fillStyle = theme.sheer(0.75);
  c.fillRect(left + wide / 2 - long / 2, top + tall / 2 - 16, long, 28);
  c.fillStyle = theme.ink;
  c.textAlign = "center";
  c.fillText(words, left + wide / 2, top + tall / 2 + 4);
}
/** Its number on every cloud that is mostly in one place. */
function labels(c, { frame: { peaks }, theme }, on) {
  peaks.forEach((peak, i) => {
    if (!peak || !i || peak[0] < 0.4) return;
    const [u, v] = on.put(peak[1], peak[2]);
    c.globalAlpha = min(peak[0], 1);
    disc(c, u, v, 0.52 * POOL.ball * on.k, theme.paper);
    number(c, theme, i, u, v, POOL.ball * on.k);
    c.globalAlpha = 1;
  });
}
/** From the place somebody points at, a line to where each of the others would most likely be, the stronger the surer that is. */
function links(c, on, theme, { point, asked, peaks, balls, n }) {
  const from = on.put(...point);
  for (let i = 0; i < n; i++) {
    if (i === asked.ball) continue;
    const [sure, x, y] = peaks[i] ?? (balls[i]?.p === undefined && balls[i] ? [1, balls[i].x, balls[i].y] : [0]);
    if (sure < 0.12) continue;
    c.globalAlpha = min(0.25 + 0.75 * sure, 1);
    polyline(c, [from, on.put(x, y)], i ? colour(i, theme) : theme.strong, 1.5, [5, 4]);
  }
  c.globalAlpha = 1;
  disc(c, ...from, POOL.ball * on.k, null, asked.ball ? colour(asked.ball, theme) : theme.strong, 2.5);
}
/** What the cheat has done, with the odds against it. */
const beat = ({ chance, ball, hole }) => {
  const who = ball ? `Ball ${ball}` : "The cue ball";
  const odds = chance > 0.95 ? "almost sure anyway" : `a ${(100 * chance).toFixed(chance < 0.095 ? 1 : 0)}% chance, 1 in ${(1 / chance).toFixed(chance > 0.1 ? 1 : 0)}`;
  return `Post-selected: ${who.toLowerCase()} ${hole >= 0 ? "in that pocket" : "there"} was ${odds}`;
};
/** One line on the table, mostly at the lower cushion: what it waits for. */
function status(c, on, theme, frame) {
  const { show, replay, phase, map, asked, alone, rate, left, event, refused, cheat } = frame;
  let words = "";
  if (refused && map) words = "Hardly any chance of a ball there: pick a brighter spot";
  else if (event?.kind === "cheat" && (phase === "run" || phase === "done")) words = beat(event);
  else if (show) words = "Press and pull to strike";
  else if (map && asked) words = `If ${asked.ball ? `ball ${asked.ball}` : "the cue ball"} is here (${(100 * asked.chance).toFixed(asked.chance < 0.095 ? 1 : 0)}%), this is how the others lie`;
  else if (map && phase === "wait") words = rate ? "Collapsing…" : alone ? "Stopped, about to collapse…" : "Press Look, then strike again";
  else if (map) words = cheat ? "Cheat: press where a ball shall be" : "Point anywhere to see how the balls are linked";
  else if (!replay && left && ready(frame)) words = "Your shot: press and pull";
  if (!words) return;
  const [a, top, wide, tall] = on.at;
  const long = c.measureText(words).width + 16;
  // Not over a ball that lies still.
  const r = POOL.ball * on.k;
  const free = (share) => !frame.balls.some((b) => {
    if (!b || b.p !== undefined || phase === "run") return false;
    const [u, v] = on.put(b.x, b.y);
    return Math.abs(v - top - share * tall) < r + 12 && Math.abs(u - a - wide / 2) < r + long / 2;
  });
  const y = top + ([0.82, 0.18, 0.66, 0.34].find(free) ?? 0.82) * tall;
  c.fillStyle = theme.sheer(0.7);
  c.fillRect(a + wide / 2 - long / 2, y - 14, long, 21);
  c.fillStyle = theme.ink;
  c.textAlign = "center";
  c.fillText(words, a + wide / 2, y + 1);
}
/** At each pocket the balls that may be in it, the likeliest first, each with its chance. */
function tags(c, on, theme, potted) {
  const [left, top, wide, tall] = on.at;
  const r = min(max(0.42 * on.k, 6.5), 11);
  const step = 2 * r + 5;
  POOL.pockets.forEach(([x, y], p) => {
    const some = potted.map((chance, i) => [chance[p], i]).filter(([v]) => v > 0.015).sort((a, b) => b[0] - a[0]).slice(0, 3);
    if (!some.length) return;
    const [u, v] = on.put(x, y);
    // Next to the pocket, inside the table.
    const box = [2 * r + 38, some.length * step];
    const a = min(max(u - box[0] / 2, left + 5), left + wide - box[0] - 5);
    const b = min(max(v - box[1] / 2, top + 5), top + tall - box[1] - 3);
    c.fillStyle = theme.sheer(0.72);
    c.fillRect(a - 2, b - 2, box[0] + 4, box[1] + 1);
    some.forEach(([chance, i], m) => {
      const y = b + m * step + r + 1;
      disc(c, a + r + 1, y, r, i ? colour(i, theme) : theme.light ? theme.paper : theme.strong, i ? null : theme.ink, 1);
      if (i) number(c, theme.light ? { ink: theme.strong } : { ink: theme.paper }, i, a + r + 1, y, 1.25 * r);
      c.fillStyle = theme.ink;
      c.textAlign = "left";
      c.fillText(`${(100 * chance).toFixed(0)}%`, a + 2 * r + 5, y + 4);
    });
  });
}
/** The line of a shot up to the first ball it would meet on an ordinary table, that ball's way, and how uncertain the cue ball's own way is. */
function guide(c, on, theme, frame, params, to) {
  const at = cueOf(frame);
  const v = struck(at, to);
  const speed = hypot(...v);
  const [x, y] = on.put(...at);
  disc(c, x, y, POOL.ball * on.k, theme.veil(0.12), theme.veil(0.9), 1.5);
  if (!speed) return;
  const u = [v[0] / speed, v[1] / speed];
  const others = frame.show ? RACKS[params.rack].balls.map(([x, y]) => ({ x, y })) : frame.balls.slice(1).filter((b) => b.p === undefined);
  let [first, target] = [Infinity, null];
  for (const b of others) {
    const t = meets(at[0] - b.x, at[1] - b.y, ...u, TOUCH);
    if (t < first) [first, target] = [t, b];
  }
  const rail = min(...[0, 1].map((i) => (u[i] ? ((u[i] > 0 ? POOL.half[i] : -POOL.half[i]) - at[i]) / u[i] : Infinity)));
  const long = max(min(first, rail), 0);
  const end = [at[0] + u[0] * long, at[1] + u[1] * long];
  if (params.mode === "quantum") {
    // Two spreads each way, of where the cue ball's middle will be.
    const s = sharpness(params);
    const drift = params.hbar / (2 * s * speed);
    const sides = [1, -1].map((side) => Array.from({ length: 9 }, (_, m) => {
      const l = (long * m) / 8;
      const w = 2 * side * hypot(s, drift * l);
      return on.put(at[0] + u[0] * l - u[1] * w, at[1] + u[1] * l + u[0] * w);
    }));
    c.beginPath();
    [...sides[0], ...sides[1].reverse()].forEach(([a, b], m) => (m ? c.lineTo(a, b) : c.moveTo(a, b)));
    c.closePath();
    c.fillStyle = theme.veil(0.16);
    c.fill();
  }
  polyline(c, [[x, y], on.put(...end)], theme.strong, 1.5);
  if (target && first <= rail) {
    disc(c, ...on.put(...end), POOL.ball * on.k, null, theme.veil(0.8), 1.25);
    const [nx, ny] = [(target.x - end[0]) / TOUCH, (target.y - end[1]) / TOUCH];
    const part = (nx * u[0] + ny * u[1]) * speed;
    polyline(c, [on.put(target.x, target.y), on.put(target.x + nx * part * 1.1, target.y + ny * part * 1.1)], theme.veil(0.8), 1.5, [5, 4]);
  }
  c.fillStyle = theme.ink;
  c.textAlign = "center";
  const [a, b] = on.put(at[0], at[1]);
  c.fillText(`${((100 * speed) / POOL.fastest).toFixed(0)}% power`, a, b - POOL.ball * on.k - 8);
}

/** For each ball, the chance that it is in a pocket. */
function bars(c, { frame, theme, w, h }) {
  const { potted, balls, n } = frame;
  const row = min((h - 6) / n, 26);
  c.textAlign = "left";
  for (let i = 0; i < n; i++) {
    const y = 3 + i * row;
    const p = potted ? potted[i].reduce((a, b) => a + b, 0) : balls[i]?.p !== undefined ? 1 : 0;
    c.fillStyle = theme.soft;
    c.fillText(i ? `Ball ${i}` : "Cue", 0, y + 0.68 * row);
    c.fillStyle = theme.trough;
    c.fillRect(48, y + 0.2 * row, w - 100, 0.6 * row);
    c.fillStyle = i ? colour(i, theme) : theme.strong;
    c.fillRect(48, y + 0.2 * row, (w - 100) * p, 0.6 * row);
    c.fillStyle = theme.ink;
    c.fillText(`${(100 * p).toFixed(0)}%`, w - 44, y + 0.68 * row);
  }
}

const many = (v) => (v < 1e4 ? String(Math.round(v)) : `${(v / 10 ** floor(Math.log10(v))).toFixed(0)}×10${String(floor(Math.log10(v))).replace(/\d/g, (d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[d])}`);
const angle = ({ hbar, grip }, speed = POOL.fastest) => ((hbar / (2 * sharpness({ hbar, grip }) * speed)) * 180) / PI;
const names = (list) => (list.length === 1 ? `Ball ${list[0]}` : `Balls ${list.slice(0, -1).join(", ")} and ${list.at(-1)}`);
export default define({
  name: "pool",
  title: "Quantum pool",
  tab: "Pool",
  shape: "full",
  kind: "games",
  line: "Strike the cue ball, and every ball is in many places until you look.",
  thumb: { from: 0, to: 9, seconds: 6, width: 520, params: { rack: "six" } },
  modes: "mode",
  params: {
    mode: choice("The table", [["quantum", "Quantum"], ["classical", "Classical"]], "quantum"),
    rack: choice("Balls", Object.entries(RACKS).map(([name, { words }]) => [name, words]), "three"),
    hbar: range("How quantum", [0.003, 0.1, 0.001], 0.015, { log: true, text: (v) => `$\\hbar = ${v.toFixed(3)}$`, off: ({ mode }) => mode === "classical" }),
    grip: range("The strike: sharp in angle, or in place", [0.4, 2.5, 0.1], 1, {
      off: ({ mode }) => mode === "classical",
      text: (v, p) => `place ±${((100 * sharpness({ ...p, grip: v })) / TOUCH).toFixed(0)}% of a ball, angle ±${angle({ ...p, grip: v }).toFixed(1)}°`,
    }),
    settle: choice("The clouds collapse", [["stop", "When the balls stop"], ["look", "When you press Look"], ["rate", "All the time"]], "stop", { off: ({ mode }) => mode === "classical" }),
    rate: range("Collapse rate", [0.1, 5, 0.1], 1, { text: (v) => v.toFixed(1), off: ({ mode, settle }) => mode === "classical" || settle !== "rate" }),
    cheat: choice("Cheat mode", [["off", "Off"], ["on", "Press to choose"]], "off", { off: ({ mode }) => mode === "classical" }),
    beams: choice("Branches at most", [[300, "300"], [1200, "1,200"], [4000, "4,000"]], 1200, { advanced: true, whole: true, note: "With more of them than this, some are drawn by lot and stand for the rest." }),
  },
  clock: { unit: "s", step: 0.25, most: 0.1, pace: () => 1 },
  still: 4.4,
  heavy: true,
  backends: ["js"],
  simulate: (params, { random }) => new Pool(params, { random }),
  readings: ({ shots, left, branches = 1, bytes = 0 }) => ({ shots, left, branches, bytes }),
  again: { label: "Rack again", act: "again", play: false },
  buttons: [
    { label: "Look", act: "look", main: true, off: ({ map, show }) => !map || show },
    { label: "Same shot again", act: "replay", play: true, off: ({ again, phase, show }) => !again || show || phase === "run" || phase === "wait" },
  ],
  pictures: {
    stage: canvas(draw, {
      hand,
      hint: "Press and pull towards where the cue ball should go.",
      label: "A pool table from above. Press and pull: the cue ball is struck towards your pointer. With the keyboard, left and right arrow keys turn the line, up and down change the power, Enter strikes, and Enter again looks. While the balls roll, pointing at the table shows how the balls are linked.",
    }),
    chart: canvas(bars, { label: "For each ball, the chance that it is in a pocket" }),
  },
  sound: {
    says: "A knock for each hit, softer the less likely it is. Rising notes for every ball that turns out to have dropped, and one low note if the cue ball did.",
    hear: ({ frame }, { frame: was }) => {
      const notes = [];
      const more = frame.knocks - was.knocks;
      if (more > 0.02) notes.push({ body: "knock", pitch: 560, seconds: 0.09, loud: 0.34 * min(sqrt(more), 1) });
      if (frame.phase === "done" && was.phase !== "done" && frame.result) {
        if (frame.result.fell.length) notes.push(...inTurn([523, 659, 784, 1047, 1319, 1568].slice(0, frame.result.fell.length + 1), { loud: 0.18, seconds: 0.5 }));
        if (frame.result.scratch) notes.push({ body: "knock", pitch: 130, seconds: 0.5, loud: 0.34 });
      }
      return notes;
    },
  },
  words: [
    "Press on the table and pull: the cue ball is struck towards your pointer, and the longer the line, the harder. Pot every ball in as few shots as you can.",
    STORY,
    "While the balls are spread out, point at the table, or press on it with a finger. A ball that may be there is ringed, and the others, and the chances at the pockets, show how it would stand if it were. This link between their places is what entanglement leaves in them. All else stays as a faint cloud.",
  ],
  tell: ({ cheats, show, phase, shots, left, branches, full, bytes, event, result, replay, map, rate, alone, again }, { mode, rack }) => {
    const { par } = RACKS[rack];
    const start = show ? "This is a show shot. Pull on the table to play. " : replay ? "The last shot once more. It does not count. " : "";
    let story;
    if (phase === "aim") story = shots ? `${left} left after ${shots} ${shots === 1 ? "shot" : "shots"}.${left ? " Your shot." : ""}` : "The balls lie where they lie, as on any table, until you strike.";
    else if (phase === "done") {
      const got = result.fell.length ? `${names(result.fell)} dropped.` : "Nothing dropped.";
      story = `${got}${result.scratch ? " So did the cue ball, which costs a shot." : ""}${event?.kind === "cheat" ? ` ${beat(event)}.` : event ? ` That was one of ${event.from.toLocaleString("en-AU")} branches.` : ""}${!left && !show && !replay ? ` Cleared in ${shots}${cheats ? `, with ${cheats} ${cheats === 1 ? "cheat" : "cheats"}` : ""}. A careful computer needs ${par} on average.` : ""}`;
    } else if (!map) story = event?.kind === "cheat" ? `${beat(event)}. From there on it is an ordinary table.` : event ? "Somebody has looked, so from there on it is an ordinary table." : "An ordinary table: every ball is in one place.";
    else if (phase === "run") story = rate ? "Every ball is a wave, and the collapse is picking one branch out of many." : "Every ball is a wave. Each hit has gone every way it can.";
    else story = rate ? "The balls have stopped, and the collapse settles which branch it was." : alone ? "The balls have stopped, in all these places at once. In a moment they collapse to one. Point at a cloud to put that off." : "The balls have stopped, in all these places at once. Press Look, and they are in one. Then you can strike again.";
    return {
      story: start + story,
      figure: map ? [many(full), "ways the shot has gone"] : [String(shots), shots === 1 ? "shot" : "shots"],
      key: "Bars: the chance that each ball is in a pocket.",
      rows: [
        ["Shots", show ? "–" : `${shots}, with ${left} left`],
        ...(cheats ? [["Cheats", String(cheats)]] : []),
        ["Branches kept", map ? `${branches.toLocaleString("en-AU")}, in ${(bytes / 1024).toFixed(0)} kB` : "1"],
        ["Table", mode === "classical" ? "classical" : rate ? `quantum, collapse rate ${rate}` : "quantum"],
        ...(again && !show ? [["To compare", "switch the table, and the last shot plays the other way"]] : []),
      ],
    };
  },
  notes: [
    ["What is computed", "At the strike every ball becomes a Gaussian wave. The cue ball's has the width you chose, and Heisenberg then sets how sure its angle and speed can be. Such a wave moves and widens by an exact formula. Before a hit the two waves are cut into 400 pairs of thin beams, and later ones into 10 for each beam. Each pair hits or misses as balls do, and both recoil, so in every branch momentum and energy are kept exactly. A branch says where all the balls are, so to find one of them tells of the others."],
    ["Balls at rest", "A ball with no speed at all would be spread over the whole table. A sharp place would make it fly apart. So each resting ball gets the width $\\sqrt{\\hbar T/2}$, $T$ being the length of a shot: of all waves it is the narrowest at the end. At $\\hbar = 0.015$ that is a tenth of a ball, and it grows by less than half during the shot. So a resting ball has a small speed spread and still looks like a ball."],
    ["Limit: branches do not interfere", "They are added as chances, not as waves. After a hit that is nearly right, since the other ball's recoil tells the branches apart. What is lost is the fringes and the bending of waves round a ball. So with no fringes the odds here are the same as for ordinary pool with an unsure strike: 60,000 such shots gave the same odds to within 3 or 4 points. What is quantum here is the limit on how sure a strike can be."],
    ["Limit: what is left of entanglement", "Two waves that hit each other end up entangled, as each recoils from the other. The branches keep the link between the balls' places, which is what you see when you point. They do not keep the phases between branches, and without those a mixture of ordinary balls has the same links. So the table shows what entanglement does to places, but nothing on it could prove that the balls are entangled, as a Bell test does."],
    ["Limit: how good a hit is", "Two balls that meet were also worked out with the Schrödinger equation on a grid, at $\\hbar = 0.1$ and 0.3. The angles agree to 94–97% for square and half-ball hits, and to 84% for a graze, where the real wave bends round the edge by up to 30°. In the exact answer half of all scattering is the shadow, a narrow cone straight ahead. The beams have a sharp shadow without that cone."],
    ["Limit: how many branches", "A break of six balls has about 40 million branches. At most 1,200 are kept. The rest are not dropped but drawn by lot, and those drawn carry the weight of the others. So no chance is lost, but rare outcomes are rough: a chance shown is usually off by up to 2 points, and by 4 at worst."],
    ["Limit: racks, cushions and pockets", "Waves of balls that lie close together would overlap. Beams that start inside another ball are moved out. Cushions reflect each beam, with no fringes in front of them. A pocket holds a ball without telling anybody, so a ball can be both in it and on the table until the look."],
    ["How a shot ends", "Friction is put in by hand: the film slows down evenly and stops after 6 seconds, for the waves and for ordinary balls alike. Nothing in quantum mechanics brings a wave to rest like that. If you look while they roll, they go on from there as ordinary balls."],
    ["The collapse at the end is a rule of the game", "As it is set at first, the clouds collapse by themselves shortly after the balls have stopped, so that you can strike again. That is not physics: friction that stops a ball does not measure it here. It is the same as pressing Look, with the same odds. A look also gives each ball a velocity, drawn together with its place, but leaves out the kick that so sharp a look would really give. You can also leave it to the button, and then the balls stay spread out for as long as you like."],
    ["Cheat mode is not a measurement", "Nobody can choose what a measurement finds. Here you can: press a spot in a cloud, or a pocket, and the ball meant there is there. The others then fall into place as they would have, had a look found that ball there, for they are drawn from the branches that go with it. In a laboratory the same thing takes many tries, of which all but the wanted ones are thrown away, and it is called post-selection. The odds shown are the chance that a look would have found the middle of that ball within a ball's radius of the spot, or found it in that pocket. Below 0.4% nothing happens."],
    ["The collapse all the time", "A random noise then reads every ball's place, weakly and all the time, as in the theory of continuous spontaneous localisation. It favours the branches that agree with what it read, so the odds stay the same, and one branch wins. Two places a ball apart lose their coherence at the rate shown. Left out is the theory's length r_C, beyond which its rate stops growing. The noise also warms the balls: at rate 5 a resting one drifts by a quarter of a ball in a shot. After the film has stopped, the collapse speeds up so that you need not wait."],
    ["A strong collapse is not the classical table", "It makes the balls be in one place, but it does not make your strike surer. You get one ordinary shot out of many. In 30 tries with three balls it was the shot that the classical switch gives only once, at any rate. So both are here."],
    ["Colours", "Here a colour tells a ball, and not a phase as in the other labs. Small chances are drawn brighter than they are."],
    ["Real balls", "A real pool ball is about $10^{29}$ times too heavy for any of this. Here ħ is turned up by that much."],
  ],
});
