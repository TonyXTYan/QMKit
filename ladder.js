// A cloud of helium flown through one Bragg pulse after another, along the lattice: how much of it ends up in each momentum state, how
// that depends on the phase of the light, and where the cloud is on the way. Nothing in here draws.
//
// Seen from halfway between the first two momentum states, an atom has the momentum (2r − 1 + q)ħk. The whole number r is its rung, which
// only pulses change. The rest, q, comes from the spread of velocities in the cloud and never changes. So a pulse is one matrix between
// rungs for each q, worked out by qm.bragg with every order kept, and between two pulses a rung only turns its phase at a rate of its own.
// Times are in µs and places in µm.

import * as qm from "./qmkit.js?v=a605257e84";
import { pulseOf, scales, solve } from "./bragg.js?v=a605257e84";

const { PI, abs, cos, sin, sqrt, max, min, ceil, exp, atan2 } = Math;
const G = 9.80665e-6; // µm/µs²
export const RUNGS = { low: -3, high: 4 };
const R = RUNGS.high - RUNGS.low + 1;
const WIDE = 4; // the cloud is followed this many widths of its velocity spread to either side
const NODES = 41; // velocities at which a pulse is worked out. Between them its matrix is a polynomial
/** Rung r as a place in a list, and the momentum that goes with it, in ħk. */
const place = (r) => r - RUNGS.low;
export const momentum = (r) => 2 * r - 1;
const fresh = (n) => ({ re: Array.from({ length: R }, () => new Float64Array(n)), im: Array.from({ length: R }, () => new Float64Array(n)) });

/**
 * `window` is how much of space the picture of the cloud can hold, in µm, on `points` points. Clouds a whole window apart would seem to
 * meet, in the picture and in the fringe alike, because the velocities are that far apart. `fine` puts more of them in between, for loops
 * that many times as wide.
 */
export class Ladder {
  #matrices = new Map();
  #pulses = {};
  constructor({ atom = "he4", angle = 90, duration = 10, spread = 2, window = 460, points = 512, fine = 1 } = {}) {
    this.p = { atom, angle, duration, spread, order: 1, shape: "gaussian", drive: "rabi", rabi: 1, detuning: 0 };
    const s = scales(this.p);
    Object.assign(this, { duration, points, fine, window, sigma: s.spread, rate: s.perMicrosecond, k: 1e-6 * s.k, recoil: 1e6 * s.recoil * 1e-6 }); // recoil in µm/µs
    this.dq = (2 * PI) / (this.k * window * fine);
    this.dx = window / points;
    this.half = max(ceil((WIDE * this.sigma) / this.dq), 1);
    if (2 * this.half + 1 > points * fine) throw new RangeError(`${points} points are too few for a spread of ${spread} mm/s in a window of ${window} µm`);
    this.n = 2 * this.half + 1;
    this.q = Float64Array.from({ length: this.n }, (_, j) => (j - this.half) * this.dq);
    const raw = this.q.map((q) => exp((-q * q) / (2 * this.sigma * this.sigma)));
    const all = raw.reduce((a, b) => a + b, 0);
    this.weight = raw.map((w) => w / all);
    // Chebyshev points over those velocities, and what each one counts for at each velocity.
    const reach = this.half * this.dq;
    this.nodes = Float64Array.from({ length: NODES }, (_, i) => reach * cos((PI * (i + 0.5)) / NODES));
    const bary = this.nodes.map((_, i) => (i % 2 ? -1 : 1) * sin((PI * (i + 0.5)) / NODES));
    this.mix = Array.from(this.q, (q) => {
      const hit = this.nodes.findIndex((x) => abs(x - q) < 1e-14);
      if (hit >= 0) return Float64Array.from(this.nodes, (_, i) => +(i === hit));
      const parts = bary.map((b, i) => b / (q - this.nodes[i]));
      const sum = parts.reduce((a, b) => a + b, 0);
      return parts.map((v) => v / sum);
    });
  }
  /** The width in µm that the cloud starts with: the least that its spread of velocities allows. */
  get size() {
    return 1 / (2 * this.sigma * this.k);
  }
  /** The pulse that turns an atom at rest in the lattice over, or half of the way. */
  pulse(kind) {
    return (this.#pulses[kind] ??= pulseOf(this.p, { rabi: solve({ ...this.p, spread: 0 }, kind).rabi, step: 0.12 }));
  }
  rabi(kind) {
    return (this.pulse(kind).rabi * this.rate * 1e3) / (2 * PI); // kHz
  }
  /**
   * What a pulse makes of an atom that is `s` rungs above the lower one of its pair: for each rung above that one again, a list of numbers
   * over q. The phase that each rung turns by itself is taken out, before the middle of the pulse and after it.
   */
  #column(kind, s) {
    const key = `${kind} ${s}`;
    const had = this.#matrices.get(key);
    if (had) return had;
    const out = new Map();
    if (s <= 0) {
      // Mirrored in space, the lower rung of the pair is the upper one, and q is −q.
      for (const [to, { re, im }] of this.#column(kind, 1 - s)) out.set(1 - to, { re: re.toReversed(), im: im.toReversed() });
    } else {
      const pulse = this.pulse(kind);
      const found = Array.from(this.nodes, (q) => {
        const { orders, re, im } = pulse.amplitudes(q + 2 * s);
        const turn = (to) => (2 * to - 1 + q) ** 2 * pulse.end;
        return new Map(Array.from(orders, (m, i) => {
          const to = (m + 1) / 2 + s;
          const a = turn(to) + turn(s);
          return [to, [re[i] * cos(a) - im[i] * sin(a), re[i] * sin(a) + im[i] * cos(a)]];
        }));
      });
      for (let to = s - R; to <= s + R; to++) {
        const v = found.map((it) => it.get(to) ?? [0, 0]);
        if (v.every(([a, b]) => a * a + b * b < 1e-12)) continue;
        const [re, im] = [new Float64Array(this.n), new Float64Array(this.n)];
        this.mix.forEach((row, j) => row.forEach((c, i) => {
          re[j] += c * v[i][0];
          im[j] += c * v[i][1];
        }));
        out.set(to, { re, im });
      }
    }
    this.#matrices.set(key, out);
    return out;
  }
  /** The share of atoms with q = 0 that a pulse takes from rung `r` to `to`, as an amplitude [re, im] without the phases of the way. */
  amplitude({ kind, pair }, r, to) {
    const it = this.#column(kind, r - pair).get(to - pair);
    return it ? [it.re[this.half], it.im[this.half]] : [0, 0];
  }
  /** A cloud on one rung that is at x = 0 at the time `at`, and smallest at `smallest`. */
  start(r, { at = 0, smallest = 0 } = {}) {
    const cloud = fresh(this.n);
    this.q.forEach((q, j) => {
      const a = this.rate * (2 * momentum(r) * q * at + q * q * smallest);
      cloud.re[place(r)][j] = cos(a);
      cloud.im[place(r)][j] = sin(a);
    });
    return cloud;
  }
  /** What a pulse { kind, pair, t } makes of a cloud. It joins the rungs `pair` and `pair + 1`, and `phase` is that of its light. */
  hit(cloud, { kind, pair, t }, phase = 0, only = null) {
    const { n, q, rate } = this;
    const out = fresh(n);
    for (let i = 0; i < R; i++) {
      if (only !== null && only !== i) continue;
      const [a, b] = [cloud.re[i], cloud.im[i]];
      if (!a.some((v, j) => v * v + b[j] * b[j] > 1e-14)) continue;
      const from = i + RUNGS.low - pair;
      for (const [to, { re, im }] of this.#column(kind, from)) {
        const f = place(to + pair);
        if (f < 0 || f >= R) continue;
        const [c, d] = [out.re[f], out.im[f]];
        // (2·to − 1 + q)² − (2·from − 1 + q)² is a constant and a multiple of q.
        const gap = 4 * (to - from);
        const still = (to + from - 1) * gap * t * rate + phase * (to - from);
        for (let j = 0; j < n; j++) {
          const w = still + gap * q[j] * t * rate;
          const [x, y] = [cos(w), sin(w)];
          const u = re[j] * x - im[j] * y;
          const v = re[j] * y + im[j] * x;
          c[j] += u * a[j] - v * b[j];
          d[j] += u * b[j] + v * a[j];
        }
      }
    }
    return out;
  }
  /** The cloud before the first pulse and after each one. The light's phase is that of the last. */
  fly(cloud, pulses, phase = 0) {
    const all = [cloud];
    pulses.forEach((it, i) => all.push(this.hit(all[i], it, i === pulses.length - 1 ? phase : 0)));
    return all;
  }
  /** The share of the cloud on each rung, in order from RUNGS.low. */
  shares({ re, im }) {
    return re.map((a, i) => a.reduce((sum, v, j) => sum + this.weight[j] * (v * v + im[i][j] ** 2), 0));
  }
  /** Σ over velocities of a·b*, for one rung of one cloud with one of another. */
  overlap(a, i, b, k) {
    let [x, y] = [0, 0];
    for (let j = 0; j < this.n; j++) {
      x += this.weight[j] * (a.re[i][j] * b.re[k][j] + a.im[i][j] * b.im[k][j]);
      y += this.weight[j] * (a.im[i][j] * b.re[k][j] - a.re[i][j] * b.im[k][j]);
    }
    return [x, y];
  }
  /**
   * How the shares after a pulse depend on the phase of its light, for a cloud as it is before that pulse. Gives a function of the phase.
   * Each output is a sum over pairs of rungs that lead there, and the phase turns a pair by how many rungs it is apart.
   */
  fringe(before, pulse) {
    const parts = Array.from({ length: R }, (_, i) => this.hit(before, pulse, 0, i));
    const used = parts.map((_, i) => i).filter((i) => before.re[i].some((v, j) => v * v + before.im[i][j] ** 2 > 1e-10));
    const terms = Array.from({ length: R }, (_, f) => {
      const apart = Array.from({ length: R }, () => [0, 0]);
      for (const a of used) {
        for (const b of used) {
          if (b > a) continue;
          const [x, y] = this.overlap(parts[a], f, parts[b], f);
          const twice = a === b ? 1 : 2;
          apart[a - b][0] += twice * x;
          apart[a - b][1] += twice * y;
        }
      }
      return apart;
    });
    return (phase) => terms.map((apart) => apart.reduce((sum, [x, y], d) => sum + x * cos(d * phase) + y * sin(d * phase), 0));
  }
  /**
   * |ψ|² of a cloud at the time `t`, and at `count` times in all that are `by` apart, on `points` places `dx` apart, from −window/2 up. It is
   * added to `out` from the row `at` on, three numbers a place: how much there is, and that times e^{iφ}, with φ the phase of its envelope.
   * Different rungs do not interfere in it, because their fringes are half a micrometre apart. With `all` it holds `fine` windows of space,
   * and as many times more places.
   */
  look({ re, im }, t, out, at = 0, scale = 1, { by = 0, count = 1, all = false } = {}) {
    const { n, q, rate, weight } = this;
    const N = this.points * (all ? this.fine : 1);
    const skip = all ? 1 : this.fine; // every so many of the velocities
    const first = this.half % skip;
    const [a, b] = [new Float64Array(N), new Float64Array(N)];
    const [x, y, c, s] = Array.from({ length: 4 }, () => new Float64Array(n));
    for (let i = 0; i < R; i++) {
      const p = 2 * momentum(i + RUNGS.low);
      let some = 0;
      for (let j = first; j < n; j += skip) {
        const turn = -(p + q[j]) * q[j] * rate;
        const u = scale * sqrt((weight[j] * skip) / N); // so that all places add up to 1
        const [k, l] = [u * cos(turn * t), u * sin(turn * t)];
        x[j] = re[i][j] * k - im[i][j] * l;
        y[j] = re[i][j] * l + im[i][j] * k;
        c[j] = cos(turn * by);
        s[j] = sin(turn * by);
        some += x[j] * x[j] + y[j] * y[j];
      }
      if (some * N < 1e-4) continue;
      for (let row = 0; row < count; row++) {
        a.fill(0);
        b.fill(0);
        for (let j = first; j < n; j += skip) {
          const back = (this.half - j) / skip;
          const k = back < 0 ? back + N : back; // the transform has e^{−iqx}, so q goes in backwards
          const v = x[j];
          a[k] = v;
          b[k] = y[j];
          x[j] = v * c[j] - y[j] * s[j];
          y[j] = v * s[j] + y[j] * c[j];
        }
        qm.fft(a, b);
        for (let l = 0, o = 3 * N * (at + row); l < N; l++, o += 3) {
          const m = l < N / 2 ? l + N / 2 : l - N / 2;
          const d = a[m] * a[m] + b[m] * b[m];
          if (d < 1e-12) continue;
          const r = sqrt(d);
          out[o] += d;
          out[o + 1] += r * a[m];
          out[o + 2] += r * b[m];
        }
      }
    }
  }
  /**
   * The ways that atoms with q = 0 can take, as [{ rungs, weight }], with `rungs` the one before the first pulse and after each. Ways that
   * fewer than one atom in 500 takes are left out.
   */
  ways(starts, pulses, least = 0.002) {
    let list = starts.map((r) => ({ rungs: [r], weight: 1 / starts.length }));
    for (const it of pulses) {
      list = list.flatMap(({ rungs, weight }) => Array.from({ length: R }, (_, i) => i + RUNGS.low).map((to) => {
        const [x, y] = this.amplitude(it, rungs.at(-1), to);
        return { rungs: [...rungs, to], weight: weight * (x * x + y * y) };
      })).filter(({ weight }) => weight > least);
    }
    return list;
  }
  /** Where such a way has got to at the time `t`, in µm, if it was at x = 0 at the time `at`. */
  where({ rungs }, pulses, at, t) {
    let [x, from, i] = [0, min(at, t), 0];
    if (t < at) return momentum(rungs[0]) * this.recoil * (t - at);
    for (; i < pulses.length && pulses[i].t < t; i++) {
      const to = max(pulses[i].t, from);
      x += momentum(rungs[i]) * this.recoil * (to - from);
      from = to;
    }
    return x + momentum(rungs[i]) * this.recoil * (t - from);
  }
  /** How far apart two ways get before the last pulse, in µm. They part and turn only at pulses. */
  widest(a, b, pulses, at) {
    return pulses.reduce((most, { t }) => max(most, abs(this.where(a, pulses, at, t) - this.where(b, pulses, at, t))), 0);
  }
  /** The phase in rad that falling under gravity writes between two ways, for a lattice that points up and does not move. */
  fall(a, b, pulses) {
    return pulses.reduce((sum, { t }, i) => {
      const steps = (w) => w.rungs[i + 1] - w.rungs[i];
      return sum + (steps(a) - steps(b)) * this.k * G * t * t;
    }, 0);
  }
}

/** The two states, and what each is worth, that a mixture [[a, c], [c*, d]] of two others can be thought of as made of. */
export function halves(a, d, [x, y]) {
  const mean = (a + d) / 2;
  const off = Math.hypot((a - d) / 2, x, y);
  if (off < 1e-15) return [[mean, [1, 0], [0, 0]], [mean, [0, 0], [1, 0]]];
  return [mean + off, mean - off].map((value) => {
    // (c, value − a) or (value − d, c*), whichever is longer.
    const [u, v] = abs(value - a) > abs(value - d) ? [[x, y], [value - a, 0]] : [[value - d, 0], [x, -y]];
    const size = Math.hypot(...u, ...v) || 1;
    return [max(value, 0), u.map((it) => it / size), v.map((it) => it / size)];
  });
}
/** z·cloud + w·other, for complex numbers z and w. */
export function add(z, a, w, b) {
  const out = fresh(a.re[0].length);
  for (let i = 0; i < R; i++) {
    for (let j = 0; j < out.re[i].length; j++) {
      out.re[i][j] = z[0] * a.re[i][j] - z[1] * a.im[i][j] + w[0] * b.re[i][j] - w[1] * b.im[i][j];
      out.im[i][j] = z[0] * a.im[i][j] + z[1] * a.re[i][j] + w[0] * b.im[i][j] + w[1] * b.re[i][j];
    }
  }
  return out;
}
export const angle = ([x, y]) => atan2(y, x);
