// What goes on in demos/quantum-measurement.js: pulses that are sent through the atoms one at a time, or so many weak ones that they make a current.
//
// All chance comes from one tape of random numbers. A change of a setting goes over the same pulses with the same luck, so what differs is what the setting did. Or it
// counts from the next pulse on, and what is there stays. Either way a run is a plan: which settings hold from which pulse on.

import { Meter, chances, fromX, lightOf, matrixFromX, matrixOf, matrixToX, meeting, momentsOf, pointing, prepared, purity, spun, strongest, toX, weakly } from "./meter.js";
import { SpinFilter, carry, carryBoth, moved } from "./two-mode.js";
import { ballOf } from "./spin-wigner.js";
import { Telling, told as toldBy } from "./telling.js";

const { PI, abs, exp, hypot, log, max, min, round, sqrt } = Math;
const POINTS = 141; // across the map of the light
const BETWEEN = 12; // points of a path from one pulse to the next
const STAGES = 50; // of an even change over a run, each with settings of its own

const ATOMS = ["count", "preparation", "left", "tilt", "azimuth", "relative", "mixed"];
const MOTION = ["motion", "tunnel", "repulsion", "course", "tunnelEnd", "repulsionEnd"];
const LIGHT = ["phase", "probe", "amplitude", "photons", "sign", "squeeze", "angle", "shift"];
const differ = (a, b, names) => names.some((name) => a[name] !== b[name]);
/** The settings that hold for a stretch of the run. */
const usedIn = (p) => Object.fromEntries([...LIGHT, ...MOTION, "coupling", "detector", "interaction", "rate", "efficiency"].map((name) => [name, p[name]]));
/** Whether the lab picks strength and angle of each pulse. It needs light that is turned or pushed, and a quadrature that is read. */
export const tuned = (p) => p.tune === "best" && pickable(p);
const pickable = (p) => p.coupling !== "swap" && p.detector === "quadrature";
/** The pulse that is picked for atoms with the chances P, of light that a `Telling` knows: one place, so that the lab, its chart and its button agree. */
export const pickFor = (telling, P, p) => telling.best(P, { top: strongest(p), push: p.coupling === "push" });
/** Why there is nothing to pick for the next pulse, in words, or null where there is. */
export function unpicked({ finds }, p) {
  if (p.coupling === "swap") return "An exchange changes the split that it reads, so there is no best strength and angle to pick here.";
  if (p.detector !== "quadrature") return "Optimise picks the angle of a quadrature. Set Read to A quadrature first.";
  if (tuned(p)) return "The lab already picks both before every pulse. Set Strength and angle of each pulse to As set first.";
  if (!finds) return "This run has had all of its pulses. Start again, or allow more under Detector.";
  return max(...finds) > 1 - 1e-9 ? "The atoms are at one split already, so no pulse can tell anything new." : null;
}
/** The settings that give the next pulse the strength and the angle that tell the most, or null where no pulse of this light tells anything. What has been sent stays as it is. */
export function optimised({ finds, sent, record }, p) {
  const best = pickFor(new Telling(lightOf(p)), finds, p);
  return best && { settings: { phase: best.phase, angle: best.angle, ...((sent || record.length) && { applies: "next" }) }, bits: best.bits };
}
/** One state as it is, a mixture as a list. */
const startOf = (p) => {
  const all = prepared(p);
  return all.length === 1 ? all[0] : all;
};
const each = (v, f) => (Array.isArray(v) ? v.map(f) : f(v));
/** Whether what is read changes by itself: Jz where atoms tunnel, and Jx where they repel each other. */
const moves = (p, axis) => p.motion === "on" && [p[axis === "x" ? "repulsion" : "tunnel"], p.course === "ramp" ? p[axis === "x" ? "repulsionEnd" : "tunnelEnd"] : 0].some(Boolean);
/** How the atoms move at a share s of the run: Ω and χ times the time of a run, or of the gap between two pulses. Null where they stay as they are. */
export function motionAt(p, s = 0) {
  if (p.motion !== "on") return null;
  const at = (from, to) => (p.course === "ramp" ? from + (to - from) * s : from);
  const [omega, all] = [at(p.tunnel, p.tunnelEnd), at(p.repulsion, p.repulsionEnd)];
  return omega || all ? { omega, chi: all / p.count } : null;
}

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
    return this.p.sending === "train" ? this.p.train : this.until;
  }
  send() {
    this.t = this.until; // a press while one is on its way lets that arrive at once
    this.until = min(this.until + 1, this.p.train);
    this.ahead = null;
    if (this.p.flight === "instant") this.t = this.until;
  }
  /** All pulses by these settings. */
  take(p) {
    this.p = p;
    this.plan = [{ from: 0, p }];
    this.first = startOf(p);
    this.ahead = null; // [the pulse to be shown before it is sent, from when on]
    this.#over(0);
  }
  /** Forgets every pulse from number k on. */
  #over(k) {
    this.meters = this.meters?.slice(0, k) ?? [];
    this.before = this.before?.slice(0, k) ?? []; // the atoms as each pulse finds them, and as it leaves them
    this.after = this.after?.slice(0, k) ?? [];
    this.record = this.record?.slice(0, k) ?? [];
    this.paths = this.paths?.slice(0, k) ?? [];
    this.picked = this.picked?.slice(0, k) ?? []; // the settings of each pulse that the lab has picked
    this.pulses = new Map(); // the last two that were looked at
    this.kept = null;
  }
  set(p) {
    const was = this.p;
    const single = p.sending !== "train";
    if (single && was.sending === "train") this.until = Math.ceil(this.t - 1e-9);
    const instant = p.flight === "instant";
    const next = instant ? Math.floor(this.t + 1e-9) : Math.ceil(this.t - 1e-9); // the first pulse that has not left yet, or has not been read where all show at once
    if (p.applies !== "next" || !next || differ(p, was, ATOMS)) this.take(p);
    else {
      this.p = p;
      if (differ(p, was, [...LIGHT, ...MOTION, "coupling", "detector", "tune"])) {
        const before = this.plan.filter(({ from }) => from < next);
        const back = !differ(p, before.at(-1).p, [...LIGHT, ...MOTION, "coupling", "detector", "tune"]); // to what the last pulse had
        this.plan = [...before, { from: next, p }];
        this.#over(next);
        this.ahead = !back && next < p.train ? [next, !instant && this.t - next + 1 >= 0.5 ? this.t : next] : null;
      }
    }
    return true;
  }
  seek(t) {
    this.t = t;
    if (t > this.until) this.until = Math.ceil(t - 1e-9);
  }
  advance(by) {
    this.t += by;
  }
  #ruling(k) {
    return this.picked[k] ?? this.plan.findLast(({ from }) => from <= k).p;
  }
  /** The strength and the angle of pulse k, where the lab picks them: those that tell the most about atoms that are known as well as these are. */
  #pick(k) {
    const p = this.#ruling(k);
    if (!tuned(p) || this.picked[k]) return;
    const name = LIGHT.filter((one) => !["phase", "angle", "shift"].includes(one)).map((one) => p[one]).join();
    if (this.telling?.name !== name) this.telling = { name, of: new Telling(lightOf(p)) };
    const v = this.before[k];
    const best = pickFor(this.telling.of, chances(p.coupling === "across" ? toX(v) : v), p);
    const { phase, angle } = best ?? this.picked[k - 1] ?? p; // once everything is known no pulse is better than another, and they go on as the last one
    this.picked[k] = { ...p, phase, angle };
  }
  #meter(k) {
    const p = this.#ruling(k);
    const last = this.meters[k - 1] ?? this.spare;
    return (this.spare = this.meters[k] ??= last && !differ(last.p, p, ["coupling", "count", "detector", ...LIGHT]) ? last : new Meter(p));
  }
  /** What the atoms do between pulse k − 1 and pulse k, and ⟨J⟩ on the way. */
  #gap(k) {
    const v = this.after[k - 1];
    const by = motionAt(this.#ruling(k), (k - 1) / max(this.p.train - 2, 1));
    if (!by) {
      this.paths[k] = null;
      return v;
    }
    const key = `${this.p.count} ${by.omega} ${by.chi}`;
    if (this.way?.key !== key) this.way = { key, step: moved(this.p.count, by.omega / BETWEEN, by.chi / BETWEEN), all: moved(this.p.count, by.omega, by.chi) };
    let on = v;
    const path = [pointing(matrixOf(v))];
    for (let i = 1; i < BETWEEN; i++) {
      on = each(on, (one) => carry(this.way.step, one));
      path.push(pointing(matrixOf(on)));
    }
    on = each(v, (one) => carry(this.way.all, one));
    this.paths[k] = [...path, pointing(matrixOf(on))];
    return on;
  }
  /** Pulse k, sent into what the ones before it have left. */
  at(k) {
    const { before, after, record, pulses } = this;
    if (pulses.has(k)) return pulses.get(k);
    const keep = (i, one) => {
      if (pulses.size > 1) pulses.delete(pulses.keys().next().value);
      pulses.set(i, one);
      return one;
    };
    for (let i = record.length; i <= k; i++) {
      before[i] ??= i ? this.#gap(i) : this.first;
      this.#pick(i);
      const pulse = this.#meter(i).send(before[i]);
      const o = pulse.draw(this.luck(i));
      after[i] = pulse.after(o);
      keep(i, { of: pulse, outcome: o });
      record.push(this.#told(i, pulse, o));
    }
    if (pulses.has(k)) return pulses.get(k);
    const pulse = this.#meter(k).send(before[k]);
    return keep(k, { of: pulse, outcome: pulse.meter.outcomes.indexOf(record[k].reading) });
  }
  /** What there is to say of a pulse: the reading, Jz and Jx before and after it, and how much the reading and what it reads have to do with each other. */
  #told(i, pulse, o) {
    const { meter } = pulse;
    const [was, is] = [this.before[i], this.after[i]].map((v) => {
      const [z, x] = [momentsOf(chances(v)), momentsOf(chances(toX(v)))];
      return { z, x, purity: purity(matrixOf(v)) };
    });
    const { axis, weak, counts } = meter;
    let line = weak && !counts && abs(weak.slope) > 1e-9 ? weak : null; // the straight line that a weak pulse goes by
    let about = 0; // where it touches the curve of the mean reading: at m = 0, or where the atoms are
    if (weak && !counts && meter.calm) {
      const { mean } = was[axis];
      const there = weakly(meter.p, meter.light, meter.angle, mean);
      const [steep, flat] = [abs(there.slope), abs(weak.slope)];
      const branch = (m) => (meter.p.coupling === "push" ? 0 : Math.floor((meter.p.phase * m - meter.angle) / PI)); // between two turning points of the curve
      // A picked pulse is for where the atoms are. So is one whose detector has been turned so that the curve is steeper there, or that has gone so far round that they are on another branch of it.
      if (steep > 1e-9 && (this.picked[i] || steep > flat * (1 + 1e-6) || (branch(mean) !== branch(0) && steep > flat / 2))) {
        about = mean;
        line = { ...there, mean: there.mean - there.slope * about };
      } else if (this.picked[i]) line = null;
    }
    let [sum, q, qq, mq, m] = [0, 0, 0, 0, 0];
    pulse.density.forEach((w, s) => {
      const v = meter.outcomes[s];
      sum += w;
      q += w * v;
      qq += w * v * v;
      mq += v * pulse.first[s];
      m += pulse.first[s];
    });
    [q, qq, mq, m] = [q / sum, qq / sum, mq / sum, m / sum];
    const width = sqrt(max(qq - q * q, 0)); // of all readings that there could have been
    const calm = meter.calm ? was[axis].spread : momentsOf(this.chancesAfter(pulse)).spread;
    const covariance = mq - m * q;
    const error = line ? sqrt(max((width / line.slope) ** 2 + calm ** 2 - (2 * covariance) / line.slope, 0)) : NaN; // of m from its estimate
    return {
      reading: meter.outcomes[o], phase: meter.p.phase, error, about, mean: is[axis].mean, spread: is[axis].spread, before: was[axis], z: is.z.mean, was, is, axis, line, angle: meter.angle, counts,
      width: line ? width / abs(line.slope) : NaN, noise: line ? sqrt(line.variance) / abs(line.slope) : NaN,
      correlation: calm > 1e-9 && width > 1e-9 ? covariance / (calm * width) : 0,
      guess: line ? (meter.outcomes[o] - line.mean) / line.slope : NaN,
    };
  }
  /** What the straight lines of the readings say of the spin that `here` reads, after each pulse. Each counts by how sharp it is. While the atoms move, each stands alone. */
  #fits(here, shown) {
    if (!here.line) return null;
    let [top, all] = [0, 0];
    return shown.map((r, i) => {
      if (this.paths[i] && moves(this.#ruling(i), here.axis)) [top, all] = [0, 0];
      if (r.line && r.axis === here.axis) {
        const w = r.noise ** -2;
        top += w * r.guess;
        all += w;
      }
      return all ? top / all : NaN;
    });
  }
  frame() {
    const { p } = this;
    const t = p.flight === "instant" ? Math.floor(this.t + 1e-9) : this.t;
    const [next, from] = this.ahead ?? [];
    const ahead = next === Math.ceil(t - 1e-9) && t >= from - 1e-9; // a changed setting shows on the pulse that it will hold for
    const k = ahead ? next : t < 1e-9 ? 0 : Math.ceil(t - 1e-9) - 1;
    const share = ahead || t < 1e-9 ? 0 : t - k;
    const { of: pulse, outcome } = this.at(k);
    const { meter } = pulse;
    const own = meter.p;
    const read = share >= 0.5 - 1e-9;
    if (this.kept?.k !== k) {
      const ball = ballOf(p.count);
      const [before, coupled, after] = [matrixOf(this.before[k]), pulse.atoms(), matrixOf(this.after[k])];
      const reach = reachOf(own, meter);
      this.kept = {
        k, reach, points: POINTS, rows: ball.rows, columns: ball.columns,
        balls: [before, coupled, after].map((rho) => ball.of(rho)),
        spins: [before, coupled, after].map(pointing),
        purity: purity(coupled), used: usedIn(this.#ruling(k)),
        maps: [plain(meter.light, reach), pulse.lightMap(reach, POINTS)],
        window: windowOf(own, meter, this.first, this.before[k], pulse),
        curve: meter.calm && !meter.counts ? curveOf(meter, p.count / 2) : null,
        bits: meter.calm ? toldBy(pulse.both, pulse.density.length) : NaN,
        dicke: [before, coupled, after], law: chances(pulse.state),
      };
    }
    const sent = t > 1e-9 && !ahead;
    if (sent && !this.kept.next && k + 1 < p.train) {
      const { of } = this.at(k + 1);
      this.kept.next = { ...this.record[k + 1], bits: of.meter.calm ? toldBy(of.both, of.density.length) : NaN, law: chances(of.state) }; // as that pulse finds the atoms, after they have moved
    }
    const here = this.record[k];
    const { line, axis } = here;
    const nearest = read ? this.kept.next ?? null : { ...here, bits: this.kept.bits, law: this.kept.law };
    const shown = this.record.slice(0, read ? k + 1 : k).map((r) => (r.axis === axis ? r : { ...r, mean: r.is[axis].mean, spread: r.is[axis].spread, before: r.was[axis] }));
    const paths = this.paths.slice(0, k + 1).map((path) => path && path.map((v) => (v[axis === "x" ? 0 : 2] * p.count) / 2));
    const fits = this.#fits(here, shown);
    return {
      ...this.kept, window: { ...this.kept.window, near: near(meter, this.first, p.count / 2, shown, fits, paths) }, mode: "pulses", pulse: k, share, read, sent, ahead, next: nearest && expected_(nearest, axis), finds: (sent ? this.kept.next?.law : this.kept.law) ?? null, axis, train: p.train, tuned: Boolean(this.picked[k]),
      record: shown, fits, line, last: read ? shown[k] : null, here,
      paths,
      moves: moves(own, axis) || this.paths.slice(0, k + 1).some((path, i) => path && moves(this.#ruling(i), axis)), changes: this.plan.slice(1).map(({ from }) => from).filter((i) => i <= shown.length),
      before: here.before, coupled: momentsOf(this.chancesAfter(pulse)),
      outcomes: meter.outcomes, step: meter.step, both: pulse.both, density: pulse.density,
      chances: [this.kept.law, read ? this.chancesAt(k + 1) : null], outcome: read ? outcome : null,
      trail: [this.first, ...this.after.slice(0, shown.length)].map((v) => pointing(matrixOf(v))), start: purity(matrixOf(this.first)),
      resolves: line ? sqrt(line.variance) / abs(line.slope) : Infinity, turn: meter.turn, waiting: p.applies === "next" && !ahead && this.plan.at(-1).from > k,
    };
  }
  /** By the values of what the pulse before reads. */
  chancesAt(k) {
    const v = k ? this.after[k - 1] : this.first;
    return chances(this.#meter(max(k - 1, 0)).axis === "x" ? toX(v) : v);
  }
  chancesAfter(pulse) { // Σ_q P(m, q)
    const long = pulse.density.length;
    return Float64Array.from({ length: pulse.meter.size }, (_, m) => {
      let sum = 0;
      for (let i = 0; i < long; i++) sum += pulse.both[m * long + i];
      return sum;
    });
  }
}
/** The splits whose mean reading is the one that came out, and at which of them there are atoms: the mean alone fits more than one where the light has gone too far round. */
export function fitting({ curve, last, chances: [, after] }) {
  const j = (after.length - 1) / 2;
  return curve.solve(last.reading).map((m) => ({ m, held: after.reduce((sum, v, i) => (abs(j - i - m) <= 1 ? sum + v : sum), 0) > 0.01 }));
}
/** Where the atoms are, as separate crowds of splits with none in between: the mean of each, and its share. */
export function crowds(P) {
  const j = (P.length - 1) / 2;
  const all = [];
  let last = -Infinity;
  P.forEach((v, i) => {
    if (v < 0.004) return;
    if (i > last + 2) all.push({ mean: 0, share: 0 });
    last = i;
    all.at(-1).mean += v * (j - i);
    all.at(-1).share += v;
  });
  return all.map(({ mean, share }) => ({ mean: mean / share, share })).filter(({ share }) => share > 0.01);
}
/** What is known of a pulse that has not been read: all but its reading. */
const expected_ = ({ line, width, noise, error, correlation, bits, phase, angle, before, axis, law }, now) => ({ line: Boolean(line), width, noise, error, correlation, bits, phase, angle, before, law, same: axis === now });
/** The middle of the light and the mean reading for all m, those between the atoms' own too, and which m have a given one: more than one where the light has gone too far round. */
function curveOf(meter, j) {
  const n = max(200, Math.ceil(60 * abs(meter.p.phase) * j)); // steps that no turn slips through
  const at = (i) => -j + (2 * j * i) / n;
  const middles = Array.from({ length: 2 * j + 1 }, (_, i) => meter.middle(j - i));
  const line = Array.from({ length: n + 1 }, (_, i) => [at(i), meter.bend(at(i))]);
  const solve = (q) => line.slice(1).flatMap(([m, v], i) => {
    const [from, was] = line[i];
    return (was - q) * (v - q) < 0 || (v === q && was !== q) ? [from + ((m - from) * (q - was)) / (v - was)] : [];
  });
  return { middles, line, solve };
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
/** The stretch of m and of the readings that the first state fills, and more where the atoms or a new setting have gone beyond it. */
function windowOf(p, meter, first, before, pulse) {
  const all = [stretch(p, meter, before, pulse), ...(before === first ? [] : [stretch(p, meter, first, meter.calm ? meter.send(first) : pulse)])];
  const [low, from] = ["low", "from"].map((name) => min(...all.map((one) => one[name])));
  const [high, to] = ["high", "to"].map((name) => max(...all.map((one) => one[name])));
  return { low, high, from, to };
}
function stretch(p, meter, first, pulse) {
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
  const edge = 2 * j > 60 ? 2.5 : 0.5; // so that a split at the very end is not hidden by the frame
  return { low: low - (low === -j ? edge : 0.5), high: high + (high === j ? edge : 0.5), from, to };
}

/** A closer stretch of m for a course over time: what the atoms start with, and all that has been drawn since. An estimate that is mostly noise does not count. */
function near(meter, first, j, shown, fits, paths) {
  const { mean, spread } = momentsOf(chances(meter.axis === "x" ? toX(first) : first));
  const half = max(3 * spread, 1);
  const [low, high] = [max(-j, mean - half), min(j, mean + half)];
  const all = [low, high, ...shown.flatMap((r) => [r.mean - r.spread, r.mean + r.spread]), ...paths.flatMap((path) => path ?? [])];
  let sharp = 0;
  fits?.forEach((v, i) => {
    sharp += shown[i].line ? shown[i].noise ** -2 : 0;
    if (Number.isFinite(v) && sharp > (high - low) ** -2) all.push(v);
  });
  return roomy(min(...all), max(...all));
}
/** The same stretch or a little more, to round numbers, so that an axis does not follow each step. */
export function roomy(low, high) {
  const rough = max(high - low, 1e-9) / 12;
  const p = 10 ** Math.floor(Math.log10(rough));
  const step = [1, 2, 5, 10].map((m) => m * p).find((v) => v >= rough);
  return [(Math.floor(low / step + 1e-9) - 0.5) * step, (Math.ceil(high / step - 1e-9) + 0.5) * step];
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
 * The clock goes from 0 to 1, over all of the pulses. Atoms that move do so for half of a pulse's share of the time before it and for half after it. For the stochastic
 * master equation the current is even in between, and it is taken in steps short enough for both. Where nothing moves it is solved in one.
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
    this.plan = [{ from: 0, p }];
    this.#begin();
  }
  set(p) {
    const was = this.p;
    const at = min(round(this.t * p.pulses + 1e-9), p.pulses);
    if (p.applies !== "next" || was.applies !== "next" || !at || differ(p, was, [...ATOMS, "pulses"])) this.take(p);
    else {
      this.p = p;
      if (differ(p, was, [...LIGHT, ...MOTION, "interaction", "rate", "efficiency"])) {
        this.plan = [...this.plan.filter(({ from }) => from < at), { from: at, p }];
        if (this.k > at || this.from === at) this.#begin();
      }
    }
    return true;
  }
  seek(t) {
    if (round(t * this.p.pulses) < this.k) this.#begin();
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  /** Whatever hangs on the settings of the light and not on the atoms: kept for the next stretch if that has the same. */
  #tools(p) {
    if (this.tools && !differ(this.tools.p, p, [...LIGHT.filter((name) => name !== "phase"), "count", "interaction", "rate", "pulses", "efficiency"])) return this.tools.all;
    const all = scales(p);
    all.meter = new Meter({ ...all.own, shift: "keep" });
    Object.assign(all, this.#lots(all.meter, p));
    this.tools = { p, all };
    return all;
  }
  /** For each m, the chances of a reading below each value, once a part of the light has been lost on the way: the light is mixed with as much vacuum. */
  #lots(meter, p) {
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
    const below = new Float64Array(law.length);
    for (let m = 0; m < size; m++) {
      let sum = 0;
      for (let i = m * long; i < (m + 1) * long; i++) below[i] = sum += law[i];
    }
    return { law, below };
  }
  #begin() {
    const [{ p }] = this.plan;
    const n = p.pulses;
    this.k = 0;
    this.from = null;
    this.axis = "z"; // in whose values the states below are
    const first = startOf(p); // a mixture is a density matrix from the start
    [this.psi, this.rho] = Array.isArray(first) ? [null, matrixOf(first)] : [first, null];
    this.limit = this.psi ? { v: first } : { rho: this.rho };
    this.kalman = null;
    this.moved = false;
    this.lines = Object.fromEntries(["current", "smooth", "exact", "limit", "limitSpread", "fit", "kalman", "kalmanSpread", "purity"].map((name) => [name, new Float64Array(n)]));
    this.window = max(1, round(n / 25));
    this.shown = null;
    this.#enter(p);
  }
  /** From pulse k on by the settings p: what is known so far is where they start. */
  #enter(p) {
    const { k } = this;
    if (this.from !== null) { // the two states as they are now, each turned as it shows
      const { exact, limit } = this.#states();
      [this.psi, this.rho] = [exact.v ?? null, exact.rho ?? null];
      this.limit = limit;
    }
    this.now_ = p;
    this.from = k;
    Object.assign(this, this.#tools(p));
    const { axis } = this.meter;
    if (axis !== this.axis) {
      const [state, matrix] = axis === "x" ? [toX, matrixToX] : [fromX, matrixFromX];
      if (this.psi) this.psi = state(this.psi);
      if (this.rho) this.rho = matrix(this.rho);
      this.limit = this.limit.v ? { v: state(this.limit.v) } : { rho: matrix(this.limit.rho) };
      this.axis = axis;
    }
    if (p.efficiency < 1 && !this.rho) [this.rho, this.psi] = [matrixOf(this.psi), null];
    const begun = startOf(p);
    const first = axis === "x" ? toX(begun) : begun; // how the run began, in what is read now
    if (!k) this.first = first;
    this.prior0 = chances(first);
    this.start = momentsOf(this.prior0);
    this.kalman ??= new SpinFilter(matrixOf(begun), axis);
    this.kalman.e = axis === "x" ? 0 : 2;
    if (this.reads !== axis || !k) { // another spin than before
      this.reads = axis;
      [this.top, this.all] = [0, 0];
      const j = p.count / 2;
      const half = max(4 * this.start.spread, 2);
      this.seen = [max(-j, this.start.mean - half), min(j, this.start.mean + half)];
      this.course = [this.start.mean - this.start.spread, this.start.mean + this.start.spread];
      this.most = 0;
    }
    this.fade = max(this.back - this.u[0] ** 2 - this.u[1] ** 2, 0);
    // Where nothing moves, everything goes by the sum of the readings, each in units of its own noise
    this.sum = 0;
    this.moving = Boolean(motionAt(p, 0) ?? motionAt(p, 1));
    this.moved ||= moves(p, axis);
    if (this.moving) {
      if (this.limit.v && this.fade > 1e-6 * this.back) this.limit = { rho: matrixOf(this.limit.v) };
      this.late = false; // whether half a step of the atoms' own is still to come
      this.stage = null;
    } else {
      const { v } = this.limit;
      this.base = v ?? this.limit.rho;
      // −∞ where there are no atoms to start with, and nothing brings any there
      this.prior = v ? Float64Array.from(v.re, (x, s) => 2 * log(hypot(x, v.im[s]))) : diagonal(this.limit.rho).map(log);
    }
    this.now = this.psi ? chances(this.psi) : diagonal(this.rho);
  }
  /** How the atoms move by themselves in pulse k's share of the time. */
  #way(k) {
    const { now_: p, stage } = this;
    const n = p.pulses;
    const at = p.course === "ramp" ? min(Math.floor((k * STAGES) / n), STAGES - 1) : 0;
    if (stage?.at === at) return stage;
    const by = motionAt(p, p.course === "ramp" ? (at + 0.5) / STAGES : 0) ?? { omega: 0, chi: 0 };
    const [omega, chi] = [by.omega / n, by.chi / n];
    const parts_ = Math.ceil(max(abs(omega), abs(chi) * p.count) / 0.1 + 1e-9);
    const over = (share) => moved(p.count, omega * share, chi * share, this.axis);
    const half = over(1 / 2);
    return (this.stage = { at, omega, chi, half, full: over(1), later: watched(half), parts: parts_, first: over(1 / (2 * parts_)), between: over(1 / parts_) });
  }
  #carried(U, state) {
    return state.v ? { v: carry(U, state.v) } : { rho: carryBoth(U, state.rho) };
  }
  /** The two states now, each turned by the mean of the light if that is left in. */
  #states() {
    const { now_: p, late, stage } = this;
    const exact = this.psi ? { v: this.psi } : { rho: this.rho };
    if (this.moving) return late ? { exact: this.#carried(stage.half, exact), limit: this.#carried(stage.half, this.limit) } : { exact, limit: this.limit };
    const turn = this.weak.turn * (this.k - this.from);
    const limit = this.limitAt(this.k - this.from);
    if (p.shift === "keep") return { exact, limit: { rho: faded(limit, -turn) } };
    return { exact: exact.v ? { v: spun(exact.v, turn) } : { rho: faded(exact.rho, turn) }, limit: { rho: limit } };
  }
  #step() {
    const { p } = this;
    const { k, lines } = this;
    const { now_: own, meter, moving, kalman } = this;
    const { size, outcomes, table } = meter;
    const long = outcomes.length;
    const turn = own.shift === "keep" ? 0 : this.weak.turn; // what is to be undone
    const way = moving ? this.#way(k) : null;
    if (moving) {
      let state = this.psi ? { v: this.psi } : { rho: this.rho };
      if (this.late && this.last === way) state = this.#carried(way.full, state);
      else {
        if (this.late) state = this.#carried(this.last.half, state);
        state = this.#carried(way.half, state);
      }
      [this.psi, this.rho] = [state.v ?? null, state.rho ?? null];
      this.now = state.v ? chances(state.v) : diagonal(state.rho);
    }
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
    const made = (part) => Float64Array.from({ length: size }, (_, s) => part[s * long + i]);
    if (this.psi) {
      this.psi = weighed(this.psi, { re: made(table.re), im: made(table.im) });
      this.now = chances(this.psi);
      if (moving && turn) this.psi = spun(this.psi, turn);
    } else {
      if (own.efficiency < 1) this.#mixed(q);
      else this.rho = weighedBoth(this.rho, { re: made(table.re), im: made(table.im) }, 0);
      this.now = diagonal(this.rho);
      if (moving && turn) this.rho = faded(this.rho, turn);
    }
    // As the limit has it
    const z = (q - sqrt(own.efficiency) * this.weak.mean) / sqrt(this.variance);
    this.sum += z;
    const n = (this.k = k + 1);
    const g = 2 * this.u[0];
    const j = (size - 1) / 2;
    if (moving) {
      this.#along(way, z);
      this.late = true;
      this.last = way;
      const exact = this.psi ? { v: this.psi } : { rho: this.rho };
      lines.exact[k] = expected(exact, way.later[0]);
      const [first, second] = way.later.map((what) => expected(this.limit, what));
      lines.limit[k] = first;
      lines.limitSpread[k] = sqrt(max(second - first ** 2, 0));
      this.wide = sqrt(max(expected(exact, way.later[1]) - lines.exact[k] ** 2, 0));
    } else {
      const now = n - this.from;
      let [top, total, first, second] = [-Infinity, 0, 0, 0];
      for (let s = 0; s < size; s++) top = max(top, this.#log(s, now));
      for (let s = 0; s < size; s++) {
        const w = exp(this.#log(s, now) - top);
        total += w;
        first += w * (j - s);
        second += w * (j - s) ** 2;
      }
      lines.limit[k] = first / total;
      lines.limitSpread[k] = sqrt(max(second / total - (first / total) ** 2, 0));
      const exact = momentsOf(this.now);
      lines.exact[k] = exact.mean;
      this.wide = exact.spread;
    }
    const often = max(1, round(p.pulses / 240));
    lines.purity[k] = this.psi ? 1 : k % often && k > this.from ? lines.purity[k - 1] : purity(this.rho);
    this.top += g * z;
    this.all += g * g;
    lines.fit[k] = g ? this.top / this.all : NaN;
    if (moving) kalman.move(way.omega / 2, way.chi / 2);
    kalman.read(z, this.u, this.back, turn ? 0 : this.weak.turn);
    if (moving) kalman.move(way.omega / 2, way.chi / 2);
    const guess = kalman.reading;
    lines.kalman[k] = guess.mean;
    lines.kalmanSpread[k] = sqrt(guess.variance);
    lines.current[k] = z * sqrt(p.pulses); // dY/dt with dY = z√dt and dt = 1/pulses
    const from = max(0, n - this.window);
    let sum = 0;
    for (let i = from; i < n; i++) sum += lines.current[i];
    lines.smooth[k] = sum / (n - from);
    // How far everything has gone, for the axes
    const grow = (what, ...all) => {
      what[0] = min(what[0], ...all);
      what[1] = max(what[1], ...all);
    };
    const [mean, spread] = [lines.exact[k], lines.kalmanSpread[k]];
    grow(this.seen, max(-j, mean - 3 * this.wide), min(j, mean + 3 * this.wide));
    grow(this.course, mean, lines.limit[k], guess.mean - spread, guess.mean + spread);
    if (this.all > 1 / max(this.start.spread, 0.5) ** 2) grow(this.course, lines.fit[k]); // before that it is noise
    this.most = max(this.most, abs(lines.current[k]));
  }
  /** The limit over one pulse's share of the time, for atoms that move: Strang's splitting. */
  #along({ omega, chi, half, full, parts: n, first, between }, z) {
    const { size } = this.meter;
    const [a, b] = this.u;
    const j = (size - 1) / 2;
    const turn = this.now_.shift === "keep" ? this.weak.turn / n : 0;
    const f = { re: new Float64Array(size), im: new Float64Array(size) };
    let top = -Infinity;
    for (let s = 0; s < size; s++) top = max(top, (a * (j - s) * z - a * a * (j - s) ** 2) / n);
    for (let s = 0; s < size; s++) {
      const m = j - s;
      const r = exp((a * m * z - a * a * m * m) / n - top);
      const w = (b * m * z - a * b * m * m) / n + turn * m;
      f.re[s] = r * Math.cos(w);
      f.im[s] = r * Math.sin(w);
    }
    let state = this.limit;
    if (this.late && this.last === this.stage && n === 1) state = this.#carried(full, state);
    else {
      if (this.late) state = this.#carried(this.last.half, state);
      state = this.#carried(first, state);
    }
    for (let k = 0; k < n; k++) {
      if (k) state = this.#carried(between, state);
      state = state.v ? { v: weighed(state.v, f) } : { rho: weighedBoth(state.rho, f, this.fade / n) };
    }
    if (n > 1) { // on to the end, and back by the half that the next step makes up for
      state = this.#carried(first, state);
      state = this.#carried(this.#back(omega, chi), state);
    }
    this.limit = state;
  }
  #back(omega, chi) {
    return (this.stage.back ??= moved(this.now_.count, -omega / 2, -chi / 2, this.axis));
  }
  /** log P(m) in the limit, after n pulses. */
  #log(s, n) {
    const m = (this.meter.size - 1) / 2 - s;
    return this.prior[s] + 2 * this.u[0] * m * this.sum - 2 * this.u[0] ** 2 * m * m * n;
  }
  /** One pulse of which a part is lost: the detector sees √η q + √(1 − η) v with v from the vacuum, and nobody sees the other mixture of the two. */
  #mixed(q) {
    const { meter, now_: p, rho } = this;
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
  }
  /**
   * The state in the limit after n pulses of this stretch, by m, for atoms that stay as they are: the amplitudes times exp(u m Y − (|u|² + u²)m²n/2), and what nobody read
   * fades the coherences on top.
   */
  limitAt(n) {
    const { base, u, sum, fade, meter: { size } } = this;
    const [a, b] = u;
    const j = (size - 1) / 2;
    let top = -Infinity;
    for (let s = 0; s < size; s++) top = max(top, this.#log(s, n));
    const f = { re: new Float64Array(size), im: new Float64Array(size) };
    let norm = 0;
    for (let s = 0; s < size; s++) {
      const m = j - s;
      if (this.prior[s] === -Infinity) continue;
      const r = exp((this.#log(s, n) - top) / 2 - this.prior[s] / 2);
      const w = b * m * sum - a * b * m * m * n;
      f.re[s] = r * Math.cos(w);
      f.im[s] = r * Math.sin(w);
      norm += exp(this.#log(s, n) - top);
    }
    const by = 1 / sqrt(norm);
    f.re = f.re.map((x) => x * by);
    f.im = f.im.map((x) => x * by);
    if (base.n) return weighedBoth(base, f, fade * n > 1e-15 ? fade * n : 0, false);
    const out = matrixOf(weighed(base, f, false));
    return fade * n > 1e-15 ? weighedBoth(out, { re: new Float64Array(size).fill(1), im: new Float64Array(size) }, fade * n, false) : out;
  }
  frame() {
    const { p } = this;
    const goal = min(round(this.t * p.pulses + 1e-9), p.pulses);
    const rule = () => {
      const due = this.plan.find(({ from }) => from === this.k && from !== this.from);
      if (due) this.#enter(due.p);
    };
    while (this.k < goal) {
      rule();
      this.#step();
    }
    rule();
    const { meter, lines, now_: own } = this;
    // The balls take the longest, and an eye needs no more than some twenty of them a second.
    const every = max(1, round(p.pulses / 240));
    const at = this.k === p.pulses || this.k < 4 || this.k === this.from ? `${this.k}` : `about ${Math.floor(this.k / every)}`;
    if (!this.shown || this.shown.at !== at || this.shown.from !== this.from) {
      const [exact, limit] = Object.values(this.#states()).map(({ v, rho }) => rho ?? matrixOf(v));
      let both = 0;
      for (let i = 0; i < exact.re.length; i++) both += exact.re[i] * limit.re[i] + exact.im[i] * limit.im[i];
      const like = both / sqrt(purity(exact) * purity(limit));
      const seen = [exact, limit].map((rho) => (meter.axis === "x" ? matrixFromX(rho) : rho));
      const ball = ballOf(p.count);
      this.shown = {
        at, from: this.from, like, balls: seen.map((rho) => ball.of(rho)), spins: seen.map(pointing), rows: ball.rows, columns: ball.columns, purity: purity(exact),
        chances: [exact, limit].map(diagonal), dicke: seen,
      };
    }
    const j = p.count / 2;
    const edge = max(...[-1, 1].map((s) => abs(min(max(this.start.mean + s * 2.5 * this.start.spread, -j), j))));
    return {
      ...this.shown, mode: "continuous", k: this.k, pulses: p.pulses, axis: meter.axis, lines, start: this.start, phase: this.own.phase, resolves: this.resolves,
      law: this.law, outcomes: meter.outcomes, weak: this.weak, variance: this.variance, share: this.share, u: this.u, edge, window: this.#window(),
      prior: this.prior0, used: usedIn(own), moves: moves(own, meter.axis), moved: this.moved, course: roomy(...this.course), most: this.most,
      motion: this.moving ? motionAt(own, min(this.k / p.pulses, 1)) : null, waiting: this.plan.length > 1 && this.plan.at(-1).from === p.pulses && differ(p, this.plan.at(-2).p, [...LIGHT, ...MOTION, "interaction", "rate", "efficiency"]),
      pure: this.plan.every((one) => one.p.efficiency === 1) && p.preparation !== "mixed", changes: this.plan.slice(1).map(({ from }) => from).filter((k) => k <= this.k),
    };
  }
  #window() {
    const j = this.p.count / 2;
    let [low, high] = [max(-j, Math.floor(this.seen[0])), min(j, Math.ceil(this.seen[1]))];
    if ((2 * j) % 2) [low, high] = [max(-j, low - 0.5), min(j, high + 0.5)];
    return { low: low - 0.5, high: high + 0.5 };
  }
}
const diagonal = ({ n, re }) => Float64Array.from({ length: n }, (_, s) => re[s * (n + 1)]);
/** Each amplitude times a factor of its own, and the whole made a state again. */
function weighed({ re, im }, f, whole = true) {
  const out = { re: re.map((x, s) => x * f.re[s] - im[s] * f.im[s]), im: re.map((x, s) => x * f.im[s] + im[s] * f.re[s]) };
  if (!whole) return out;
  const by = 1 / sqrt(out.re.reduce((sum, x, s) => sum + x * x + out.im[s] ** 2, 0));
  return { re: out.re.map((x) => x * by), im: out.im.map((x) => x * by) };
}
/** The same for a density matrix, whose coherences between m and m′ also fade by exp(−fade (m − m′)²/2). */
function weighedBoth({ n, re, im }, f, fade, whole = true) {
  const out = { n, re: new Float64Array(n * n), im: new Float64Array(n * n) };
  const less = Float64Array.from({ length: n }, (_, d) => exp((-fade * d * d) / 2));
  let sum = 0;
  for (let a = 0; a < n; a++) {
    for (let b = 0; b < n; b++) {
      const w = less[abs(a - b)];
      const [c, s] = [(f.re[a] * f.re[b] + f.im[a] * f.im[b]) * w, (f.im[a] * f.re[b] - f.re[a] * f.im[b]) * w];
      const i = a * n + b;
      out.re[i] = re[i] * c - im[i] * s;
      out.im[i] = re[i] * s + im[i] * c;
    }
    sum += out.re[a * (n + 1)];
  }
  if (whole) for (let i = 0; i < n * n; i++) {
    out.re[i] /= sum;
    out.im[i] /= sum;
  }
  return out;
}
/** U†JU and U†J²U: what J and J² will be once U has carried the atoms on. */
function watched({ n, re, im, band }) {
  const j = (n - 1) / 2;
  return [1, 2].map((power) => {
    const out = { re: new Float64Array(n * n), im: new Float64Array(n * n) };
    for (let k = 0; k < n; k++) {
      const w = (j - k) ** power;
      for (let a = max(0, k - band); a <= min(n - 1, k + band); a++) {
        for (let b = max(0, k - band); b <= min(n - 1, k + band); b++) {
          out.re[a * n + b] += w * (re[k * n + a] * re[k * n + b] + im[k * n + a] * im[k * n + b]);
          out.im[a * n + b] += w * (re[k * n + a] * im[k * n + b] - im[k * n + a] * re[k * n + b]);
        }
      }
    }
    return { ...out, band: 2 * band };
  });
}
/** Tr ρO for a hermitian O. */
function expected({ v, rho }, { re, im, band }) {
  let sum = 0;
  if (v) {
    const n = v.re.length;
    for (let a = 0; a < n; a++) {
      let [x, y] = [re[a * (n + 1)] * v.re[a], re[a * (n + 1)] * v.im[a]];
      for (let b = max(0, a - band); b < a; b++) { // the other half is this one's conjugate
        x += 2 * (re[a * n + b] * v.re[b] - im[a * n + b] * v.im[b]);
        y += 2 * (re[a * n + b] * v.im[b] + im[a * n + b] * v.re[b]);
      }
      sum += x * v.re[a] + y * v.im[a];
    }
    return sum;
  }
  const { n } = rho;
  for (let a = 0; a < n; a++) for (let b = max(0, a - band); b <= min(n - 1, a + band); b++) sum += rho.re[a * n + b] * re[a * n + b] + rho.im[a * n + b] * im[a * n + b];
  return sum;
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
