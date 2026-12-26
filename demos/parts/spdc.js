// The lab of photon pairs from a crystal, without its pictures: which crystals it has, where their pairs go, and pairs drawn by chance. The physics is in js/crystals.js.

import { LIGHT, colours, cut, exchange, joint, matchAngle, matchPeriod, matching, matchingArea, meanMatching, pairOf, purity, rate, ring, schmidt, turn } from "../../js/crystals.js";

const { PI, abs, cos, exp, floor, hypot, log, max, min, sin, sqrt } = Math;
export const DEGREE = PI / 180;
const NANO = 1e-3; // nanometres in micrometres
const MILLI = 1e3; // and millimetres

/**
 * The crystals to choose from. `knob` is what tunes them: the angle of the optic axis in degrees, or for a poled one its temperature. `limits` has what the settings can be, and
 * `start` what they are to begin with: the pump in nm, the period in µm, the length in mm, and the filter in nm, 1000 for none.
 */
export const SOURCES = {
  bbo1: { words: "BBO, type I", crystal: "bbo", type: "I", limits: { angle: [24, 40], pump: [340, 450] }, start: { pump: 405, angle: 29.3, length: 2, filter: 1000, bandwidth: 2 } },
  bbo2: { words: "BBO, type II", crystal: "bbo", type: "II", limits: { angle: [36, 56], pump: [340, 450] }, start: { pump: 351, angle: 49.7, length: 2, filter: 8, bandwidth: 1 } },
  ktp2: { words: "Poled KTP, type II", crystal: "ktp", type: "II", limits: { period: [8, 12.5], pump: [395, 430] }, start: { pump: 405, period: 10, temperature: 60, length: 10, filter: 10, bandwidth: 0.1 } },
  ktp0: { words: "Poled KTP, type 0", crystal: "ktp", type: "0", limits: { period: [3, 4.6], pump: [395, 430] }, start: { pump: 405, period: 3.5, temperature: 33, length: 10, filter: 1000, bandwidth: 0.1 } },
  tele: { words: "Poled KTP, type II, for fibres", crystal: "ktp", type: "II", limits: { period: [42, 48], pump: [740, 840] }, start: { pump: 791, period: 44.95, temperature: 25, length: 20, filter: 40, bandwidth: 0.5 } },
  ln0: { words: "Poled lithium niobate, type 0", crystal: "mgln", type: "0", limits: { period: [17, 22], pump: [740, 830] }, start: { pump: 782, period: 19.5, temperature: 100, length: 10, filter: 1000, bandwidth: 0.5 } },
  kdp2: { words: "KDP, type II", crystal: "kdp", type: "II", limits: { angle: [60, 76], pump: [390, 440] }, start: { pump: 415, angle: 67.76, length: 5, filter: 1000, bandwidth: 4 } },
};
export const NONE = 1000; // a filter that lets everything through
export const poled = (p) => Boolean(SOURCES[p.source].limits.period);
export const typeOf = (p) => SOURCES[p.source].type;
export const pulsed = (p) => p.pulse === "pulses";
/** Which range a setting has for this crystal. */
export const limitsOf = (name) => (p) => SOURCES[p.source].limits[name] ?? { angle: [20, 80], period: [3, 50] }[name];

const made = (p, more = {}) => {
  const { crystal, type } = SOURCES[p.source];
  return { crystal, type, angle: poled(p) ? PI / 2 : p.angle * DEGREE, temperature: p.temperature, period: poled(p) ? p.period : Infinity, ...more };
};
export const cutOf = (p, more) => cut(made(p, more));
/** The settings that make pairs of equal colours straight ahead, or null. */
export function matched(p) {
  const pump = p.pump * NANO;
  if (poled(p)) return { period: matchPeriod(made(p), { pump }) };
  const angle = matchAngle(made(p), { pump });
  return angle === null ? null : { angle: angle / DEGREE };
}

const BAND = [0.3, 0.7]; // what share of the pump's energy a photon can have and still be shown
/** The shares of the pump's energy that get to the camera. */
export function bandOf(p) {
  if (p.filter >= NONE) return BAND;
  const half = min((0.85 * p.filter) / (4 * p.pump), 0.2);
  return [0.5 - half, 0.5 + half];
}
const FWHM = 2 * sqrt(2 * log(2));
const through = (p) => {
  if (p.filter >= NONE) return () => 1;
  const wide = p.filter / (4 * p.pump) / FWHM; // of the share
  return (share) => exp(-(((share - 0.5) / wide) ** 2) / 2);
};

/**
 * Which pair the two detectors are set for. Where the light of twice the pump's wavelength comes out in rings, they stand on opposite sides of the pump, above and below the plane of
 * the optic axis: there the two rings of type II cross. Otherwise both look along the pump, at the two colours that come out there. Null if the crystal does not match at all.
 */
export function aimOf(it, p) {
  const pump = p.pump * NANO;
  const angle = ring(it, { pump, side: PI / 2 })[0];
  if (angle) {
    const q = (turn(2 * pump) * sin(angle)) / LIGHT;
    return { signal: 2 * pump, q: [0, q], angle };
  }
  const list = colours(it, { pump, from: pump / 0.75, to: pump / 0.25 });
  if (!list.length) {
    // A little beside perfect matching still counts
    const lag = (it.mismatch(turn(pump), turn(2 * pump)) * p.length * MILLI) / 2;
    return abs(lag) < 1.6 ? { signal: 2 * pump, q: [0, 0], angle: 0 } : null;
  }
  return { signal: list.reduce((a, b) => (abs(pump / b - 0.5) < abs(pump / a - 0.5) - 1e-12 ? b : a)), q: [0, 0], angle: 0 };
}

// --- the camera ---------------------------------------------------------------------------------------------------------------------
/** Points along each side of the camera's picture, and steps of colour in it. */
export const DETAIL = { coarse: [90, 30], usual: [170, 60], fine: [260, 100] };
const WINDOWS = [0.5, 1, 1.5, 2, 3, 4, 6, 8, 12];
/** How far the camera sees to each side, in degrees: enough for most of the rings. */
export function windowOf(it, p) {
  const pump = p.pump * NANO;
  const [low, high] = p.filter >= NONE && it.signal !== it.idler ? [0.47, 0.53] : bandOf(p); // rings of type II soon leave any picture
  const most = 12 * DEGREE;
  const all = [];
  for (let i = 0; i <= 8; i++) {
    const signal = pump / (low + ((high - low) * (i + 0.5)) / 9);
    for (const side of [0, PI / 2, PI]) all.push(...ring(it, { pump, signal, side, most }));
  }
  all.sort((a, b) => a - b);
  // Without rings: how far a spot reaches whose Δk·L/2 grows as q²L/(2k)
  const spot = sqrt((4 * it.index(it.signal, 2 * pump) * pump) / (PI * p.length * MILLI)) * 1.5;
  const need = max(all.length ? 1.25 * all[floor(0.7 * (all.length - 1))] : 0, spot) / DEGREE;
  return WINDOWS.find((v) => v >= need) ?? 12;
}

/**
 * Δk·L/2 for light of one colour in all directions: `(share, half) => (x, y) => …`, where x and y are sines of angles outside. `which` is the photon that is seen, "signal" or "idler", and
 * its partner goes the other way.
 */
function lags(it, p, which) {
  const omega = turn(p.pump * NANO);
  const other = which === "signal" ? "idler" : "signal";
  const half = (p.length * MILLI) / 2;
  const straight = it.k(it.pump, omega) - it.order(p.pump * NANO) * it.grating;
  return (share) => {
    const w = share * omega;
    const [here, there] = [it.wave(it[which], w), it.wave(it[other], omega - w)];
    const q = w / LIGHT;
    return (x, y) => (straight - here(q * x, q * y) - there(-q * x, -q * y)) * half;
  };
}
/** How much light of a colour each bit of the screen gets, but for the matching: ω₁ω₂ for the pair and (ω/c)² for the bit's share of directions. */
const weight = (share) => share ** 3 * (1 - share);

/** What a camera far behind the crystal sees: for each kind of photon the light at each point, and in `rgb` its colours, `hue(u)` for u from −1 to 1 across the band. */
export function camera(it, p, hue, wide) {
  const [n, CELLS] = DETAIL[p.detail];
  const [low, high] = bandOf(p);
  const pass = through(p);
  const kinds = it.signal === it.idler ? ["signal"] : ["signal", "idler"];
  const edge = (j) => low + ((high - low) * j) / CELLS;
  const cells = Array.from({ length: CELLS }, (_, j) => {
    const share = edge(j + 0.5);
    return { size: weight(share) * pass(share) * pass(1 - share), rgb: hue((2 * (j + 0.5)) / CELLS - 1) };
  });
  const rgb = new Float32Array(3 * n * n);
  const out = {};
  const reach = sin(wide * DEGREE);
  const at = (i) => ((2 * (i + 0.5)) / n - 1) * reach;
  for (const kind of kinds) {
    const of = lags(it, p, kind);
    const maps = Array.from({ length: CELLS + 1 }, (_, j) => of(edge(j)));
    const light = (out[kind] = new Float64Array(n * n));
    // The picture is the same above and below the plane of the optic axis
    let above = null;
    for (let b = 0; b < n / 2; b++) {
      const row = [];
      let left = null;
      for (let a = 0; a < n; a++) {
        const here = new Float64Array(CELLS + 1);
        for (let j = 0; j <= CELLS; j++) here[j] = maps[j](at(a), at(b));
        row.push(here);
        const [x, y] = [left ?? here, above?.[a] ?? here];
        // As coarse as the picture is: blurred over the directions of the point, and summed over the colours of each cell
        const blur = (j) => 0.5 * (abs(here[j] - x[j]) + abs(here[j] - y[j]));
        let [sum, near, last] = [0, blur(0), 0];
        last = matchingArea(here[0], near);
        const [m, m2] = [3 * (b * n + a), 3 * ((n - 1 - b) * n + a)];
        for (let j = 0; j < CELLS; j++) {
          near = blur(j + 1);
          const next = matchingArea(here[j + 1], near);
          const over = here[j + 1] - here[j];
          const middle = (here[j] + here[j + 1]) / 2;
          const v = cells[j].size * (abs(over) > 0.05 ? max((next - last) / over, 0) : meanMatching(middle - near, middle + near));
          last = next;
          sum += v;
          if (v < 1e-7) continue;
          for (let k = 0; k < 3; k++) {
            rgb[m + k] += v * cells[j].rgb[k];
            rgb[m2 + k] += v * cells[j].rgb[k];
          }
        }
        light[b * n + a] = light[(n - 1 - b) * n + a] = sum;
        left = here;
      }
      above = row;
    }
  }
  let top = 0;
  for (const kind of kinds) for (const v of out[kind]) top = max(top, v);
  return { n, wide, kinds, rgb, top, ...out };
}

/** Draws pairs for the camera: where the signal goes and with which colour, from the light it gets, and the idler from what the pump has left over. */
export function throwerOf(it, p, seen, random) {
  const { n, wide, signal: light } = seen;
  const CELLS = DETAIL[p.detail][1];
  const sums = new Float64Array(n * n);
  let all = 0;
  for (let i = 0; i < light.length; i++) sums[i] = all += light[i];
  if (!(all > 0)) return null;
  const [low, high] = bandOf(p);
  const pass = through(p);
  const of = lags(it, p, "signal");
  const maps = Array.from({ length: CELLS + 1 }, (_, j) => of(low + ((high - low) * j) / CELLS));
  const reach = sin(wide * DEGREE);
  const [omega, spot] = [turn(p.pump * NANO), p.waist];
  const normal = () => sqrt(-2 * log(1 - random())) * cos(2 * PI * random());
  return () => {
    const u = random() * all;
    let [a, b] = [0, sums.length - 1];
    while (a < b) {
      const m = (a + b) >> 1;
      if (sums[m] <= u) a = m + 1;
      else b = m;
    }
    const x = ((2 * ((a % n) + random())) / n - 1) * reach;
    const y = ((2 * (floor(a / n) + random())) / n - 1) * reach;
    const parts = [];
    let sum = 0;
    let last = maps[0](x, y);
    for (let j = 0; j < CELLS; j++) {
      const next = maps[j + 1](x, y);
      const share = low + ((high - low) * (j + 0.5)) / CELLS;
      sum += weight(share) * pass(share) * pass(1 - share) * meanMatching(last, next);
      parts.push(sum);
      last = next;
    }
    const v = random() * sum;
    const j = max(0, parts.findIndex((s) => s >= v));
    const share = low + ((high - low) * (j + random())) / CELLS;
    // The pump is a beam as wide as its waist, so it is not all one direction, and the idler has that too
    const [q, r] = [(share * omega) / LIGHT, ((1 - share) * omega) / LIGHT];
    return { share, x: x / reach, y: y / reach, X: (-q * x + normal() / spot) / r / reach, Y: (-q * y + normal() / spot) / r / reach };
  };
}

// --- tuning ---------------------------------------------------------------------------------------------------------------------------
export const knobOf = (p) => (poled(p) ? p.tune : "angle");
/** From where to where the picture of the tuning goes. */
export function tuningRange(p) {
  const knob = knobOf(p);
  const [low, high] = knob === "temperature" ? [20, SOURCES[p.source].crystal === "mgln" ? 200 : 150] : limitsOf(knob)(p);
  if (knob === "temperature") return [low, high];
  // A window that stays put while the knob moves through it: a sixth of the whole range to each side, in steps of a sixth
  const wide = (high - low) / 3;
  const from = low + (wide / 2) * min(4, max(0, Math.round((p[knob] - low - wide / 2) / (wide / 2))));
  return [from, from + wide];
}
/** How much of each colour comes out straight ahead at each place of the knob, and at the present one how much at each angle and straight ahead. Rows go from blue to red. */
export function tuningOf(it, p, [columns, rows] = [260, 240]) {
  const pump = p.pump * NANO;
  const omega = turn(pump);
  const knob = knobOf(p);
  const [from, to] = tuningRange(p);
  const half = (p.length * MILLI) / 2;
  const at = (v) => cutOf({ ...p, [knob]: v });
  // As tall as the curves need, in steps so that it stays put
  let need = 0;
  for (let i = 0; i <= 12; i++) {
    for (const l of colours(at(from + ((to - from) * i) / 12), { pump, from: pump / 0.72, to: pump / 0.28 })) need = max(need, abs(pump / l - 0.5));
  }
  const reach = [0.004, 0.01, 0.02, 0.05, 0.1, 0.2].find((v) => v >= 1.05 * need) ?? 0.2;
  const share = (j) => 0.5 + reach * (1 - (2 * j) / rows);
  const straight = (cutting, order) => {
    const kp = cutting.k(cutting.pump, omega) - order * cutting.grating;
    const lag = new Float64Array(rows + 1);
    for (let j = 0; j <= rows; j++) lag[j] = (kp - cutting.k(cutting.signal, share(j) * omega) - cutting.k(cutting.idler, (1 - share(j)) * omega)) * half;
    return lag;
  };
  const same = it.signal === it.idler;
  const map = new Float64Array(columns * rows);
  const lagAt = Array.from({ length: columns + 1 }, (_, i) => {
    const cutting = at(from + ((to - from) * i) / columns);
    return straight(cutting, cutting.order(pump));
  });
  const flip = (a, j) => a[rows - j];
  for (let i = 0; i < columns; i++) for (let j = 0; j < rows; j++) {
    const four = [lagAt[i][j], lagAt[i][j + 1], lagAt[i + 1][j], lagAt[i + 1][j + 1]];
    let v = meanMatching(min(...four), max(...four));
    if (!same) {
      const back = [flip(lagAt[i], j), flip(lagAt[i], j + 1), flip(lagAt[i + 1], j), flip(lagAt[i + 1], j + 1)];
      v += meanMatching(min(...back), max(...back));
    }
    map[j * columns + i] = v;
  }
  // Now by angle, in the plane of the optic axis
  const most = WINDOWS.find((v) => v >= 1.2 * windowOf(it, { ...p, filter: NONE })) ?? 12;
  const fan = new Float64Array(columns * rows);
  for (const kind of same ? ["signal"] : ["signal", "idler"]) {
    const of = lags(it, p, kind);
    const maps = Array.from({ length: rows + 1 }, (_, j) => of(share(j)));
    const x = (i) => sin(((2 * i) / columns - 1) * most * DEGREE);
    const grid = maps.map((f) => Float64Array.from({ length: columns + 1 }, (_, i) => f(x(i), 0)));
    for (let i = 0; i < columns; i++) for (let j = 0; j < rows; j++) {
      const four = [grid[j][i], grid[j][i + 1], grid[j + 1][i], grid[j + 1][i + 1]];
      fan[j * columns + i] += meanMatching(min(...four), max(...four));
    }
  }
  const lag = straight(it, it.order(pump));
  const line = Float64Array.from({ length: rows }, (_, j) => meanMatching(lag[j], lag[j + 1]) + (same ? 0 : meanMatching(flip(lag, j), flip(lag, j + 1))));
  return { columns, rows, knob, from, to, reach, map, fan, most, line };
}

// --- the joint spectrum, and polarisations ----------------------------------------------------------------------------------------------
export const JOINT = 96;
export const optionsOf = (p, aim) => ({
  pump: p.pump * NANO, width: pulsed(p) ? p.bandwidth * NANO : 1e-9, length: p.length * MILLI, signal: aim.signal, q: aim.q,
  filter: p.filter >= NONE ? Infinity : p.filter * NANO, profile: poled(p) ? p.profile : "even",
});
export function jointOf(it, p, aim) {
  const options = optionsOf(p, aim);
  const pair = pairOf(it, options);
  let f = joint(it, { n: JOINT, ...options });
  // A pump of one colour makes a line without width, and a long crystal under a broad pump nearly one. It is drawn as wide as a point of the picture, and what is worked out isn't
  const [line, edge] = [(0.75 * f.step) / pair.wide, (f.step * pair.steep(f.reach)) / 1.6];
  const thin = line > 1 || edge > 1;
  if (thin) f = joint(it, { n: JOINT, ...options, reach: f.reach, width: options.width * max(line, 1), length: options.length / max(edge, 1) });
  const pure = pulsed(p) ? purity(it, options) : null;
  const weights = pure !== null && pure > 0.09 && !thin ? schmidt(f).weights.slice(0, 12) : null;
  const sums = new Float64Array(f.f.length);
  let all = 0;
  f.f.forEach((v, i) => (sums[i] = all += v * v));
  return { ...f, thin, pure, weights, sums };
}
const DELAYS = 121;
/** The dip that the two photons of a pair make at a half mirror, against how much longer the signal's way is, in fs. */
export function dipOf(it, p, aim) {
  const same = exchange(it, optionsOf(p, aim), pulsed(p) ? {} : { sums: 1 });
  // How long the overlap lasts: where it has gone for good
  const span = max(4 * abs(same.apart), 4 / max(jointWidth(it, p, aim), 1e-6));
  const reach = [1, 1.5, 2, 3, 5, 7].map((v) => v * 10 ** floor(Math.log10(span))).find((v) => v >= span) ?? 10 ** (floor(Math.log10(span)) + 1);
  const curve = Float64Array.from({ length: DELAYS }, (_, i) => (1 - same(((2 * i) / (DELAYS - 1) - 1) * reach).re) / 2);
  return { reach, curve, apart: same.apart, same };
}
function jointWidth(it, p, aim) {
  const pair = pairOf(it, optionsOf(p, aim));
  // The half width at half height, by steps that grow
  const top = matching(pair.lag(pair.s0, pair.i0)) ** 2 || 1;
  let v = 1e-6;
  while (v < 0.5 && matching(pair.lag(pair.s0 + v, pair.i0 - v)) ** 2 * exp(-((v / pair.fs) ** 2)) > top / 2) v *= 1.08;
  return v;
}

/** The crystal's own delay between the two photons, in fs, and what a compensator after it that is a share of its length leaves: the overlap that makes the polarisations entangled. */
export function twinsOf(it, p, aim) {
  const same = exchange(it, optionsOf(p, aim), pulsed(p) ? {} : { sums: 1 });
  const delay = 2 * same.apart * (p.compensate / 100) - same.apart; // from the middle of the crystal, 0 is half its length made good
  const { re, im } = same(same.apart + delay);
  const alike = min(hypot(re, im), 1);
  return { apart: same.apart, delay, alike, arrivals: arrivalsOf(it, p, aim, same.apart, delay) };
}
const TIMES = 160;
/** How the difference between the two arrivals is spread, with the signal in one arm, and with the signal in the other: `[ps, one, other]`, each with 1 for its highest. */
function arrivalsOf(it, p, aim, apart, delay) {
  const options = optionsOf(p, aim);
  const pair = pairOf(it, options);
  const width = jointWidth(it, p, aim);
  const reach = max(3.2 * abs(apart), 5 / width);
  const n = 320;
  const far = min(30 * width, 0.5 * min(pair.s0, pair.i0));
  const sums = pulsed(p) ? [-1.5, 0, 1.5] : [0];
  const list = sums.map((o) => Array.from({ length: n }, (_, m) => {
    const v = ((2 * (m + 0.5)) / n - 1) * far;
    return [v, pair.amplitude(pair.s0 + (o * pair.wide) / 2 + v, pair.i0 + (o * pair.wide) / 2 - v)];
  }));
  const one = new Float64Array(TIMES);
  const times = Float64Array.from({ length: TIMES }, (_, i) => ((2 * i) / (TIMES - 1) - 1) * reach);
  const at = (t) => list.reduce((sum, part, j) => {
    let [a, b] = [0, 0];
    for (const [v, f] of part) {
      a += f * cos(v * t);
      b += f * sin(v * t);
    }
    return sum + (j === 1 || sums.length === 1 ? 1 : 0.32) * (a * a + b * b);
  }, 0);
  // Signal minus idler: the middle of the crystal's pairs come `apart` apart, less what the compensator takes off
  const shift = delay;
  times.forEach((t, i) => (one[i] = at(t - shift)));
  const top = max(...one, 1e-30);
  return { reach, one: one.map((v) => v / top), other: Float64Array.from({ length: TIMES }, (_, i) => one[TIMES - 1 - i] / top) };
}
/** The chance that both photons pass their polarisers, set to angles a and b, for a pair that is one H and one V either way round with this much of the amplitude in common. */
export const bothPass = (a, b, alike) => ((cos(a) * sin(b)) ** 2 + (sin(a) * cos(b)) ** 2 + 2 * alike * cos(a) * sin(b) * sin(a) * cos(b)) / 2;
/** The most that such a state gives in a Bell test, by Horodecki's rule. */
export const bellOf = (alike) => 2 * sqrt(1 + alike * alike);
export const ANGLES = 37;

// --- a run ----------------------------------------------------------------------------------------------------------------------------
const SWEEP = 14; // seconds for the second polariser to turn by half a circle
const LOOK = ["exposure", "paint", "rate"];

export class Spdc {
  due = 0;
  n = 0;
  constructor(params, { random = Math.random, hue }) {
    Object.assign(this, { params, random, hue });
    this.it = cutOf(params);
    this.aim = aimOf(this.it, params);
    this.told = this.#told();
    this.latest = [];
    const { show } = params;
    if (show === "rings") {
      this.seen = camera(this.it, params, hue, params.zoom === "auto" ? windowOf(this.it, params) : Number(params.zoom));
      this.throw = throwerOf(this.it, params, this.seen, random);
      const points = this.seen.n ** 2;
      this.shots = new Float32Array(3 * points);
      this.kinds = [new Float32Array(points), new Float32Array(points)];
      this.landed = 0;
    } else if (show === "tuning") this.tuning = tuningOf(this.it, params);
    else if (this.aim && show === "joint") {
      this.joint = jointOf(this.it, params, this.aim);
      const { reach, curve, apart } = dipOf(this.it, params, this.aim);
      this.dip = { reach, curve, apart };
      this.dots = [];
    } else if (this.aim && show === "twins" && typeOf(params) === "II") {
      this.twins = twinsOf(this.it, params, this.aim);
      this.each = Array.from({ length: ANGLES }, () => [0, 0]);
    }
  }
  /** Numbers for any picture. */
  #told() {
    const { it, aim, params: p } = this;
    const pump = p.pump * NANO;
    const lag = (it.mismatch(turn(pump), turn(2 * pump)) * p.length * MILLI) / 2;
    const out = { lag, share: matching(lag, poled(p) ? p.profile : "even") ** 2, matched: Boolean(aim), walkOff: it.walkOff(it.pump, pump) / DEGREE };
    const { from, to } = it.of;
    out.beyond = pump < from || Boolean(aim && 1 / (1 / pump - 1 / aim.signal) > to);
    if (!aim) return out;
    const idler = 1 / (1 / pump - 1 / aim.signal);
    Object.assign(out, { signal: aim.signal / NANO, idler: idler / NANO, angle: aim.angle / DEGREE });
    out.width = (jointWidth(it, p, aim) * 2 * aim.signal ** 2) / (2 * PI * LIGHT) / NANO;
    const delay = (it.groupIndex(it.signal, aim.signal) - it.groupIndex(it.idler, idler)) / LIGHT;
    out.delay = delay * p.length * MILLI;
    if (it.of.d && !aim.angle) {
      const power = p.power * 1e-3;
      out.rate = rate(it, { pump, length: p.length * MILLI, power, waist: p.waist, signal: aim.signal, filter: p.filter >= NONE ? Infinity : p.filter * NANO });
      out.each = pulsed(p) ? out.rate / (p.repetition * 1e6) : out.rate * 1e-9; // pairs in a pulse, or in a nanosecond
      out.stays = p.length * MILLI < 2 * PI * p.waist ** 2 * it.index(it.pump, pump) / pump; // twice Rayleigh's length
    }
    return out;
  }
  set(params, changed) {
    if (!changed.every((k) => LOOK.includes(k) || (k === "polariser" && this.params.show !== "twins"))) return false;
    this.params = params;
    return true;
  }
  get t() {
    return this.due;
  }
  get bin() {
    const s = ((this.n / this.params.rate) % SWEEP) / SWEEP;
    return Math.round((s < 0.5 ? 2 * s : 2 - 2 * s) * (ANGLES - 1));
  }
  advance(by) {
    this.due += by;
    while (this.n < floor(this.due + 1e-6)) {
      this.n++;
      if (this.throw) this.#land();
      else if (this.joint) this.#find();
      else if (this.twins) this.#ask();
    }
  }
  #land() {
    const pair = this.throw();
    const every = max(1, Math.ceil(this.params.rate / 2));
    if (this.n % every === 0) this.latest = [...this.latest.slice(-2), { n: this.n, ...pair }];
    const [low, high] = bandOf(this.params);
    const PIXELS = this.seen.n;
    [[pair.x, pair.y, pair.share], [pair.X, pair.Y, 1 - pair.share]].forEach(([x, y, share], k) => {
      const [a, b] = [floor(((x + 1) / 2) * PIXELS), floor(((y + 1) / 2) * PIXELS)];
      if (a < 0 || b < 0 || a >= PIXELS || b >= PIXELS) return;
      const i = b * PIXELS + a;
      const c = this.hue(((share - low) / (high - low)) * 2 - 1);
      for (let j = 0; j < 3; j++) this.shots[3 * i + j] += c[j];
      this.kinds[k][i]++;
      this.landed++;
    });
  }
  #find() {
    const { sums, n } = this.joint;
    const u = this.random() * sums[sums.length - 1];
    let [a, b] = [0, sums.length - 1];
    while (a < b) {
      const m = (a + b) >> 1;
      if (sums[m] <= u) a = m + 1;
      else b = m;
    }
    this.dots.push([(floor(a / n) + this.random()) / n, ((a % n) + this.random()) / n]);
    if (this.dots.length > 1200) this.dots.shift();
  }
  #ask() {
    const { bin, params: p, twins } = this;
    const chance = bothPass(p.polariser * DEGREE, (bin * PI) / (ANGLES - 1), twins.alike);
    this.each[bin][0]++;
    if (this.random() < chance) this.each[bin][1]++;
  }
  frame() {
    const { n, told, latest, seen, shots, kinds, landed, tuning, joint: f, dip, dots, twins, each } = this;
    return { n, told, latest, seen, shots, kinds, landed, tuning, joint: f, dip, dots, twins, each, bin: twins ? this.bin : 0, alive: Boolean(this.throw) };
  }
}
