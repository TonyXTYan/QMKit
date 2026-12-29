// What goes on in demos/quantum-measurement.js: pulses that are sent through the atoms one at a time, or so many weak ones that they make a current.
//
// All chance comes from one tape of random numbers. A change of a setting goes over the same pulses with the same luck, so what differs is what the setting did.

import { Meter, atoms, chances, fromX, lightOf, matrixFromX, matrixOf, meeting, momentsOf, pointing, purity, spun, strongest, toX, weakly } from "./meter.js";
import { ballOf } from "./spin-wigner.js";

const { PI, abs, exp, hypot, log, max, min, round, sqrt } = Math;
export const TRAIN = 40; // pulses in a row at most
const POINTS = 141; // across the map of the light

function tapeOf(random) {
  const tape = [];
  return (i) => {
    while (tape.length <= i) tape.push(random());
    return tape[i];
  };
}

// --- one pulse after the other ------------------------------------------------------------------------------------------------------------
/** The clock counts pulses. In the first half of each count the pulse is on its way through, and in the second it has been read. */
export class Pulses {
  constructor(p, { random }) {
    this.luck = tapeOf(random);
    this.t = 0;
    this.until = 0;
    this.take(p);
  }
  get end() {
    return this.p.sending === "train" ? TRAIN : this.until;
  }
  send() {
    this.t = this.until; // a press while one is on its way lets that arrive at once
    this.until = min(this.until + 1, TRAIN);
  }
  take(p) {
    const same = this.meter && ["coupling", "count", "phase", "probe", "amplitude", "photons", "sign", "squeeze", "detector", "angle", "shift"].every((k) => p[k] === this.p[k]);
    this.p = p;
    if (!same) this.meter = new Meter(p);
    this.states = [atoms(p)];
    this.record = [];
    this.pulse = null;
    this.kept = null;
    this.window = null;
  }
  set(p) {
    const single = p.sending !== "train";
    if (single && this.p.sending === "train") this.until = Math.ceil(this.t - 1e-9);
    this.take(p);
    return true;
  }
  seek(t) {
    this.t = t;
    if (t > this.until) this.until = Math.ceil(t - 1e-9);
  }
  advance(by) {
    this.t += by;
  }
  /** Pulse k, sent into what the ones before it have left. */
  at(k) {
    if (this.pulse?.k === k) return this.pulse;
    const { meter, states, record } = this;
    for (let i = record.length; i <= k; i++) {
      const pulse = meter.send(states[i]);
      const o = pulse.draw(this.luck(i));
      const after = pulse.after(o);
      states[i + 1] = after;
      this.pulse = { k: i, of: pulse, outcome: o };
      const [was, is] = [states[i], after].map((v) => momentsOf(chances(meter.axis === "x" ? toX(v) : v)));
      record.push({ reading: meter.outcomes[o], mean: is.mean, spread: is.spread, before: was, z: momentsOf(chances(after)).mean });
    }
    if (this.pulse?.k !== k) this.pulse = { k, of: meter.send(states[k]), outcome: meter.outcomes.indexOf(record[k].reading) };
    return this.pulse;
  }
  frame() {
    const { p, t, meter } = this;
    const k = t < 1e-9 ? 0 : Math.ceil(t - 1e-9) - 1;
    const share = t < 1e-9 ? 0 : t - k;
    const { of: pulse, outcome } = this.at(k);
    const read = share >= 0.5 - 1e-9;
    if (this.kept?.k !== k) {
      const ball = ballOf(p.count);
      const [before, coupled, after] = [matrixOf(this.states[k]), pulse.atoms(), matrixOf(this.states[k + 1])];
      const reach = reachOf(p, meter);
      this.kept = {
        k, reach, points: POINTS, rows: ball.rows, columns: ball.columns,
        balls: [before, coupled, after].map((rho) => ball.of(rho)),
        spins: [before, coupled, after].map(pointing),
        purity: purity(coupled),
        maps: [plain(meter.light, reach), pulse.lightMap(reach, POINTS)],
      };
    }
    const { weak } = meter;
    this.window ??= windowOf(p, meter, this.states[0], pulse);
    const line = weak && !meter.counts && abs(weak.slope) > 1e-9 ? weak : null; // the straight line that a weak pulse goes by
    const shown = this.record.slice(0, read ? k + 1 : k);
    let sum = 0;
    const fits = line ? shown.map((r, i) => ((sum += r.reading), (sum / (i + 1) - line.mean) / line.slope)) : null;
    return {
      ...this.kept, mode: "pulses", pulse: k, share, read, sent: t > 1e-9, axis: meter.axis,
      record: shown, fits, line, last: read ? this.record[k] : null,
      before: this.record[k].before, coupled: momentsOf(this.chancesAfter(pulse)),
      outcomes: meter.outcomes, step: meter.step, both: pulse.both, density: pulse.density,
      chances: [chances(pulse.state), read ? this.chancesAt(k + 1) : null], outcome: read ? outcome : null,
      window: this.window, trail: [this.states[0], ...this.states.slice(1, shown.length + 1)].map((v) => pointing(matrixOf(v))),
      resolves: line ? sqrt(line.variance) / abs(line.slope) : Infinity, turn: meter.turn,
    };
  }
  chancesAt(k) {
    return chances(this.meter.axis === "x" ? toX(this.states[k]) : this.states[k]);
  }
  chancesAfter(pulse) { // Σ_q P(m, q)
    const long = pulse.density.length;
    return Float64Array.from({ length: this.meter.size }, (_, m) => {
      let sum = 0;
      for (let i = 0; i < long; i++) sum += pulse.both[m * long + i];
      return sum;
    });
  }
}
/** How far the picture of the light goes: as far as it can come from here. */
const reachOf = (p, { light, calm, exchange }) => {
  const far = calm ? light.radius + (p.coupling === "push" ? (p.phase * p.count) / 2 : 0) + 3.1 * light.soft : min(exchange.reach - 2, light.radius + 3 * light.soft + sqrt(p.count) * min(1, p.phase * sqrt(p.count)) * 1.2);
  return Math.ceil(max(far, 3));
};
function plain(light, reach) {
  const out = new Float32Array(POINTS * POINTS);
  const step = (2 * reach) / (POINTS - 1);
  for (let i = 0, k = 0; i < POINTS; i++) for (let j = 0; j < POINTS; j++, k++) out[k] = light.map(-reach + j * step, -reach + i * step);
  return out;
}
/** The stretch of m and of the readings that the first state fills. It stays while the settings do. */
function windowOf(p, meter, first, pulse) {
  const j = p.count / 2;
  let [low, high] = [-j, j];
  if (meter.calm) {
    const { mean, spread } = momentsOf(chances(meter.axis === "x" ? toX(first) : first));
    const half = max(4.6 * spread, 2.5);
    [low, high] = [max(-j, Math.floor(mean - half)), min(j, Math.ceil(mean + half))];
    if (2 * j % 2) [low, high] = [max(-j, low - 0.5), min(j, high + 0.5)];
  }
  const { outcomes } = meter;
  const top = max(...pulse.density);
  let [a, b] = [outcomes.length - 1, 0];
  const long = outcomes.length;
  for (let m = 0; m < meter.size; m++) {
    if (j - m < low - 1e-9 || j - m > high + 1e-9) continue;
    // Each m on its own, where it is there at all
    let own = 0;
    for (let i = 0; i < long; i++) own += pulse.both[m * long + i];
    if (own * meter.step < 1e-3) continue;
    for (let i = 0; i < long; i++) if (pulse.both[m * long + i] * long * meter.step > 0.02 * own * meter.step) [a, b] = [min(a, i), max(b, i)];
  }
  for (let i = 0; i < long; i++) if (pulse.density[i] > 0.002 * top) [a, b] = [min(a, i), max(b, i)];
  const [from, to] = meter.counts ? [-0.5, max(outcomes[b], 3) + 0.5] : [Math.floor(outcomes[a]), Math.ceil(outcomes[b])];
  return { low: low - 0.5, high: high + 0.5, from, to, near: near(meter, first, j) };
}

/** A closer stretch of m for a course over time: what the atoms start with, with little to spare. An exchange can bring them anywhere. */
function near(meter, first, j) {
  if (!meter.calm) return [-j - 0.5, j + 0.5];
  const { mean, spread } = momentsOf(chances(meter.axis === "x" ? toX(first) : first));
  const half = max(3 * spread, 1);
  return [max(-j - 0.5, mean - half), min(j + 0.5, mean + half)];
}

// --- a current ----------------------------------------------------------------------------------------------------------------------------
/** The settings of one of the many pulses: their strength is what the whole run's comes to, shared out. */
export function shared(p) {
  const own = { ...p, coupling: p.interaction, detector: "quadrature" };
  const light = lightOf(own);
  const unit = weakly({ ...own, phase: 1, count: 0 }, light, (p.angle * PI) / 180);
  const each = p.rate / p.pulses;
  return { ...own, phase: sqrt(each / (unit.back > 1e-9 ? unit.back : max(p.photons, 1))) };
}
/** One pulse of many, in numbers: how far it resolves m, and how the reading and the light's phase go with m. */
export function scales(p) {
  const own = shared(p);
  const weak = weakly(own, lightOf(own), (p.angle * PI) / 180);
  const eta = p.efficiency;
  const variance = eta * weak.variance + (1 - eta) / 2;
  const u = weak.gain.map((g) => (sqrt(eta) * g) / sqrt(variance));
  return { own, weak, variance, u, back: weak.back, share: weak.back > 1e-12 ? u[0] ** 2 / weak.back : 0, resolves: u[0] ? 1 / (2 * abs(u[0])) : Infinity };
}

/**
 * The same photocurrent read in two ways: pulse by pulse without any approximation, and by the stochastic master equation, which is what is left when each pulse is weak.
 * The clock goes from 0 to 1, over all of the pulses.
 */
export class Current {
  constructor(p, { random }) {
    this.luck = tapeOf(random);
    this.t = 0;
    this.take(p);
  }
  get end() {
    return 1;
  }
  take(p) {
    this.p = p;
    Object.assign(this, scales(p));
    this.meter = new Meter({ ...this.own, shift: "keep" });
    const { meter } = this;
    const first = atoms(p);
    this.first = meter.axis === "x" ? toX(first) : first;
    this.start = momentsOf(chances(this.first));
    this.#lots();
    this.#begin();
  }
  set(p) {
    const t = this.t;
    this.take(p);
    this.t = t;
    return true;
  }
  seek(t) {
    if (round(t * this.p.pulses) < this.k) this.#begin();
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  /** For each m, the chances of a reading below each value, once a part of the light has been lost on the way: the light is mixed with as much vacuum. */
  #lots() {
    const { meter, p } = this;
    const { size, outcomes, step, table } = meter;
    const long = outcomes.length;
    const eta = p.efficiency;
    const raw = Float64Array.from(table.re, (v, i) => v * v + table.im[i] ** 2);
    let law = raw;
    if (eta < 1) {
      law = new Float64Array(raw.length);
      const width = sqrt((1 - eta) / 2);
      const reach = Math.ceil((7.5 * width) / step);
      const [near, by] = [(long - 1) / 2, sqrt(eta)];
      const weight = step / (width * sqrt(2 * PI));
      for (let a = 0; a < long; a++) {
        const to = near + (a - near) * by; // where this much light would read, but for the vacuum
        let noise = null;
        const from = max(0, Math.ceil(to - reach));
        for (let m = 0; m < size; m++) {
          const there = raw[m * long + a];
          if (there < 1e-18) continue;
          noise ??= Float64Array.from({ length: min(long - 1, Math.floor(to + reach)) - from + 1 }, (_, i) => weight * exp(-((((from + i - to) * step) / width) ** 2) / 2));
          for (let i = 0, at = m * long + from; i < noise.length; i++, at++) law[at] += there * noise[i];
        }
      }
    }
    this.law = law;
    this.below = new Float64Array(law.length);
    for (let m = 0; m < size; m++) {
      let sum = 0;
      for (let i = m * long; i < (m + 1) * long; i++) this.below[i] = sum += law[i];
    }
  }
  #begin() {
    const { first, p, start } = this;
    this.k = 0;
    this.pure = p.efficiency === 1;
    this.psi = first;
    this.rho = this.pure ? null : matrixOf(first);
    this.now = chances(first);
    this.prior = Float64Array.from(first.re, (x, s) => 2 * log(hypot(x, first.im[s]))); // −∞ where there are no atoms to start with, and nothing brings any there
    this.sum = 0; // of the readings, each in units of its own noise
    this.kalman = { mean: start.mean, variance: start.spread ** 2 };
    const n = p.pulses;
    this.lines = Object.fromEntries(["current", "smooth", "exact", "limit", "limitSpread", "fit", "kalman", "kalmanSpread"].map((name) => [name, new Float64Array(n)]));
    this.window = max(1, round(n / 25));
    this.shown = null;
  }
  #step() {
    const { meter, p, k, lines, kalman } = this;
    const { size, outcomes, table } = meter;
    const long = outcomes.length;
    // Which m, by what is known by now, and which reading that gives
    let left = this.luck(2 * k) * this.now.reduce((a, b) => a + b, 0);
    let m = 0;
    while (m < size - 1 && (left -= this.now[m]) >= 0) m++;
    const goal = this.luck(2 * k + 1) * this.below[(m + 1) * long - 1];
    let [a, b] = [m * long, (m + 1) * long - 1];
    while (a < b) {
      const mid = (a + b) >> 1;
      if (this.below[mid] > goal) b = mid;
      else a = mid + 1;
    }
    const i = a - m * long;
    const q = outcomes[i];
    // Without an approximation
    if (this.pure) {
      const { re, im } = this.psi;
      const out = { re: new Float64Array(size), im: new Float64Array(size) };
      let sum = 0;
      for (let s = 0; s < size; s++) {
        const [x, y] = [table.re[s * long + i], table.im[s * long + i]];
        out.re[s] = re[s] * x - im[s] * y;
        out.im[s] = re[s] * y + im[s] * x;
        sum += out.re[s] ** 2 + out.im[s] ** 2;
      }
      const by = 1 / sqrt(sum);
      for (let s = 0; s < size; s++) {
        out.re[s] *= by;
        out.im[s] *= by;
        this.now[s] = out.re[s] ** 2 + out.im[s] ** 2;
      }
      this.psi = out;
    } else {
      this.#mixed(q);
    }
    // As the limit has it
    const z = (q - sqrt(p.efficiency) * this.weak.mean) / sqrt(this.variance);
    this.sum += z;
    const n = (this.k = k + 1);
    const g = 2 * this.u[0];
    const j = (size - 1) / 2;
    let [top, total, first, second] = [-Infinity, 0, 0, 0];
    for (let s = 0; s < size; s++) top = max(top, this.#log(s, n));
    for (let s = 0; s < size; s++) {
      const w = exp(this.#log(s, n) - top);
      total += w;
      first += w * (j - s);
      second += w * (j - s) ** 2;
    }
    lines.limit[k] = first / total;
    lines.limitSpread[k] = sqrt(max(second / total - (first / total) ** 2, 0));
    lines.exact[k] = momentsOf(this.now).mean;
    lines.fit[k] = g ? this.sum / (g * n) : NaN;
    // Kalman's filter for a number that stays: a Gaussian guess, made sharper by each reading z = g·m + noise of variance 1
    if (kalman.variance > 0) {
      const v = 1 / (1 / kalman.variance + g * g);
      kalman.mean = v * (kalman.mean / kalman.variance + g * z);
      kalman.variance = v;
    }
    lines.kalman[k] = kalman.mean;
    lines.kalmanSpread[k] = sqrt(kalman.variance);
    lines.current[k] = z * sqrt(p.pulses); // dY/dt with dY = z√dt and dt = 1/pulses
    const from = max(0, n - this.window);
    let sum = 0;
    for (let i = from; i < n; i++) sum += lines.current[i];
    lines.smooth[k] = sum / (n - from);
  }
  /** log P(m) in the limit, after n pulses. */
  #log(s, n) {
    const m = (this.meter.size - 1) / 2 - s;
    return this.prior[s] + 2 * this.u[0] * m * this.sum - 2 * this.u[0] ** 2 * m * m * n;
  }
  /** One pulse of which a part is lost: the detector sees √η q + √(1 − η) v with v from the vacuum, and nobody sees the other mixture of the two. */
  #mixed(q) {
    const { meter, p, rho } = this;
    const { size, waves } = meter;
    const eta = p.efficiency;
    const [t, r] = [sqrt(eta), sqrt(1 - eta)];
    // The product of two waves turns as fast as the pushes on them differ, and by as much as the light itself holds. What turns faster than `fast` adds up to nothing,
    // and the step is short enough for the rest not to pass for something slower.
    const fast = 17 * meter.light.soft + 2 * meter.light.radius * r;
    const step = min(0.16, PI / fast);
    const push = p.interaction === "push" ? r * meter.p.phase * abs(Math.cos(meter.angle)) : 0;
    const middle = (-r * q) / t; // where the vacuum's own wave is, and it is gone 7.5 from there
    const n = Math.ceil(7.5 / t / step);
    const on = [];
    for (let s = 0; s < size; s++) if (rho.re[s * size + s] > 1e-12) on.push(s);
    const long = 2 * n + 1;
    const rows = on.map((s) => {
      const line = new Float64Array(2 * long);
      const v = [0, 0];
      for (let i = 0; i < long; i++) {
        const w = middle + (i - n) * step;
        const vacuum = r * q + t * w; // the other way through the beam splitter
        const g = exp((-vacuum * vacuum) / 2);
        if (g < 1e-12) continue;
        waves[s](t * q - r * w, v);
        line[2 * i] = v[0] * g;
        line[2 * i + 1] = v[1] * g;
      }
      return line;
    });
    const out = { n: size, re: new Float64Array(size * size), im: new Float64Array(size * size) };
    let sum = 0;
    on.forEach((a, i) => {
      for (let k = 0; k <= i; k++) {
        const b = on[k];
        if (push * (a - b) > fast) continue;
        let [x, y] = [0, 0];
        const [f, g] = [rows[i], rows[k]];
        for (let s = 0; s < f.length; s += 2) {
          x += f[s] * g[s] + f[s + 1] * g[s + 1];
          y += f[s + 1] * g[s] - f[s] * g[s + 1];
        }
        const [u, v] = [rho.re[a * size + b], rho.im[a * size + b]];
        const [re, im] = [u * x - v * y, u * y + v * x];
        out.re[a * size + b] = out.re[b * size + a] = re;
        out.im[a * size + b] = im;
        out.im[b * size + a] = a === b ? 0 : -im;
        if (a === b) sum += re;
      }
    });
    for (let i = 0; i < out.re.length; i++) {
      out.re[i] /= sum;
      out.im[i] /= sum;
    }
    this.rho = out;
    this.now = Float64Array.from({ length: size }, (_, s) => out.re[s * size + s]);
  }
  /** The state in the limit after n pulses, by m: the amplitudes times exp(u m Y − (|u|² + u²)m²n/2), and what nobody read fades the coherences on top. */
  limitAt(n) {
    const { first, u, sum, back, meter: { size } } = this;
    const [a, b] = u;
    const j = (size - 1) / 2;
    let top = -Infinity;
    for (let s = 0; s < size; s++) top = max(top, this.#log(s, n));
    const v = { re: new Float64Array(size), im: new Float64Array(size) };
    let norm = 0;
    for (let s = 0; s < size; s++) {
      const m = j - s;
      if (this.prior[s] === -Infinity) continue;
      const r = exp((this.#log(s, n) - top) / 2) / hypot(first.re[s], first.im[s]);
      const w = b * m * sum - a * b * m * m * n;
      const [c, d] = [r * Math.cos(w), r * Math.sin(w)];
      v.re[s] = first.re[s] * c - first.im[s] * d;
      v.im[s] = first.re[s] * d + first.im[s] * c;
      norm += v.re[s] ** 2 + v.im[s] ** 2;
    }
    const by = 1 / sqrt(norm);
    const out = matrixOf({ re: v.re.map((x) => x * by), im: v.im.map((x) => x * by) });
    const fade = max(back - a * a - b * b, 0) * n;
    if (fade > 1e-15) for (let s = 0; s < size; s++) for (let t = 0; t < size; t++) {
      const f = exp((-fade * (s - t) ** 2) / 2);
      out.re[s * size + t] *= f;
      out.im[s * size + t] *= f;
    }
    return out;
  }
  frame() {
    const { p, meter, lines } = this;
    const goal = min(round(this.t * p.pulses + 1e-9), p.pulses);
    while (this.k < goal) this.#step();
    // The balls take the longest, and an eye needs no more than some twenty of them a second.
    const every = max(1, round(p.pulses / 240));
    const at = this.k === p.pulses || this.k < 4 ? this.k : Math.floor(this.k / every);
    if (!this.shown || this.shown.at !== at) {
      const turn = this.weak.turn * this.k; // the pulses turn the atoms and the limit leaves that out
      const exact = this.pure ? matrixOf(spun(this.psi, turn)) : faded(this.rho, turn);
      const limit = this.limitAt(this.k);
      let both = 0;
      for (let i = 0; i < exact.re.length; i++) both += exact.re[i] * limit.re[i] + exact.im[i] * limit.im[i];
      const like = both / sqrt(purity(exact) * purity(limit));
      const seen = [exact, limit].map((rho) => (p.shift === "keep" ? faded(rho, -turn) : rho)).map((rho) => (meter.axis === "x" ? matrixFromX(rho) : rho));
      const ball = ballOf(p.count);
      this.shown = {
        at, like, balls: seen.map((rho) => ball.of(rho)), spins: seen.map(pointing), rows: ball.rows, columns: ball.columns, purity: purity(exact),
        chances: [this.now.slice(), Float64Array.from({ length: meter.size }, (_, s) => limit.re[s * (meter.size + 1)])],
      };
    }
    const j = p.count / 2;
    const edge = max(...[-1, 1].map((s) => abs(min(max(this.start.mean + s * 2.5 * this.start.spread, -j), j))));
    return {
      ...this.shown, mode: "continuous", k: this.k, pulses: p.pulses, axis: meter.axis, lines, start: this.start, phase: this.own.phase, resolves: this.resolves,
      law: this.law, outcomes: meter.outcomes, weak: this.weak, variance: this.variance, share: this.share, u: this.u, edge, window: this.#window(),
      prior: chances(this.first),
    };
  }
  #window() {
    const j = this.p.count / 2;
    const { mean, spread } = this.start;
    const half = max(4 * spread, 2);
    let [low, high] = [max(-j, Math.floor(mean - half)), min(j, Math.ceil(mean + half))];
    if ((2 * j) % 2) [low, high] = [max(-j, low - 0.5), min(j, high + 0.5)];
    return { low: low - 0.5, high: high + 0.5 };
  }
}
/** ρ turned about its own axis: each coherence between m and m′ by e^{−i·turn·(m − m′)}. */
function faded(rho, turn) {
  const { n: size, re, im } = rho;
  const out = { n: size, re: new Float64Array(re.length), im: new Float64Array(re.length) };
  for (let a = 0; a < size; a++) {
    for (let b = 0; b < size; b++) {
      const k = a * size + b;
      const [c, s] = [Math.cos(turn * (b - a)), -Math.sin(turn * (b - a))];
      out.re[k] = re[k] * c - im[k] * s;
      out.im[k] = re[k] * s + im[k] * c;
    }
  }
  return out;
}
export { strongest, meeting, fromX };
