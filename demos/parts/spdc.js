// The lab of photon pairs from a crystal, without its pictures: which crystals it has, where their pairs go, and pairs drawn by chance. The physics is in js/crystals.js.

import { LIGHT, colours, cut, exchange, fallBy, joint, matchAngle, matchPeriod, matching, meanMatching, pairOf, purity, rate, ring, scaled, schmidt, turn } from "../../js/crystals.js";
import { expose, exposeInRust, exposeOnCard } from "./spdc-camera.js";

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
  ktp2: { words: "Poled KTP, type II", crystal: "ktp", type: "II", limits: { period: [8, 15.5], pump: [395, 430] }, start: { pump: 405, period: 10, temperature: 60, length: 10, filter: 10, bandwidth: 0.1 } },
  ktp0: { words: "Poled KTP, type 0", crystal: "ktp", type: "0", limits: { period: [3, 4.6], pump: [395, 430] }, start: { pump: 405, period: 3.5, temperature: 33, length: 10, filter: 1000, bandwidth: 0.1 } },
  tele: { words: "Poled KTP, type II, for fibres", crystal: "ktp", type: "II", limits: { period: [42, 48], pump: [740, 840] }, start: { pump: 791, period: 44.95, temperature: 25, length: 20, filter: 40, bandwidth: 0.5 } },
  ln0: { words: "Poled lithium niobate, type 0", crystal: "mgln", type: "0", limits: { period: [17, 23], pump: [740, 830] }, start: { pump: 782, period: 19.5, temperature: 100, length: 10, filter: 1000, bandwidth: 0.5 } },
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

const profileOf = (p) => (poled(p) ? p.profile : "even");
const BAND = [0.3, 0.7]; // what share of the pump's energy a photon can have and still be shown
const FWHM = 2 * sqrt(2 * log(2));
/**
 * What the filter lets through: `windows` of shares of the pump's energy, and `pass(share)`, the odds that a photon with that share and its partner both get through. It is one filter
 * in every picture, centred on the two colours of the pair that the detectors are set for, `signal` being the one in nm. For equal colours that is twice the laser's wavelength.
 */
export function filterOf(p, signal = 2 * p.pump) {
  if (p.filter >= NONE) return { windows: [BAND], pass: () => 1 };
  const centres = [p.pump / signal, 1 - p.pump / signal];
  const wide = centres.map((share) => (p.filter * share * share) / p.pump / FWHM); // a width in wavelength as one in share
  const one = (share) => max(...centres.map((c, k) => exp(-(((share - c) / wide[k]) ** 2) / 2)));
  const half = min(2 * max(...wide), 0.2);
  const [a, b] = [min(...centres), max(...centres)];
  return { windows: b - a < 2 * half ? [[a - half, b + half]] : [[a - half, a + half], [b - half, b + half]], pass: (share) => one(share) * one(1 - share) };
}
/** From the reddest to the bluest share that gets to the camera. */
export function bandOf(p, signal) {
  const { windows } = filterOf(p, signal);
  return [windows[0][0], windows[windows.length - 1][1]];
}
/** Those windows in some `n` steps of colour: for each its edges, and in the `cells` between them their middles and widths, against the mean width. */
function stepsOf(p, signal, n) {
  const { windows, pass } = filterOf(p, signal);
  const each = Math.ceil(n / windows.length);
  const mean = windows.reduce((sum, [a, b]) => sum + b - a, 0) / (each * windows.length);
  return windows.map(([a, b]) => {
    const edges = Array.from({ length: each + 1 }, (_, j) => a + ((b - a) * j) / each);
    return {
      edges,
      cells: Array.from({ length: each }, (_, j) => {
        const share = (edges[j] + edges[j + 1]) / 2;
        return { share, wide: edges[j + 1] - edges[j], size: (weight(share) * pass(share) * (edges[j + 1] - edges[j])) / mean };
      }),
    };
  });
}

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
export function windowOf(it, p, signal) {
  const pump = p.pump * NANO;
  const windows = p.filter >= NONE && it.signal !== it.idler ? [[0.47, 0.53]] : filterOf(p, signal).windows; // rings of type II soon leave any picture
  const most = 12 * DEGREE;
  const all = [];
  for (const [low, high] of windows) for (let i = 0; i <= 8; i++) {
    const wavelength = pump / (low + ((high - low) * (i + 0.5)) / 9);
    for (const side of [0, PI / 2, PI]) all.push(...ring(it, { pump, signal: wavelength, side, most }));
  }
  all.sort((a, b) => a - b);
  // Without rings: how far a spot reaches whose Δk·L/2 grows as q²L/(2k)
  const spot = sqrt((4 * it.index(it.signal, 2 * pump) * pump) / (PI * p.length * MILLI)) * 1.5;
  const need = max(all.length ? 1.25 * all[floor(0.7 * (all.length - 1))] : 0, spot) / DEGREE;
  return WINDOWS.find((v) => v >= need) ?? 12;
}

/**
 * Δk·L/2 for light of one colour in all directions, for a photon with this share of the pump's energy: `numbers` are Δk straight ahead, and how kz of the photon and of its partner, which goes the
 * other way, fall for the sines of the photon's angles outside. `which` is the photon that is seen, "signal" or "idler".
 */
function lags(it, p, which) {
  const omega = turn(p.pump * NANO);
  const other = which === "signal" ? "idler" : "signal";
  const half = (p.length * MILLI) / 2;
  const straight = it.k(it.pump, omega) - it.order(p.pump * NANO) * it.grating;
  return (share) => {
    const [w, rest] = [share * omega, (1 - share) * omega];
    const base = straight - it.k(it[which], w) - it.k(it[other], rest);
    const [here, there] = [scaled(it.fall(it[which], w), w / LIGHT), scaled(it.fall(it[other], rest), -w / LIGHT)];
    return Object.assign((x, y) => (base + fallBy(here, x, y) + fallBy(there, x, y)) * half, { numbers: [base, ...here, ...there] });
  };
}
/** How much light of a colour each bit of the screen gets, but for the matching: ω₁ω₂ for the pair and (ω/c)² for the bit's share of directions. */
const weight = (share) => share ** 3 * (1 - share);

/** What there is to work out for the camera, as parts/spdc-camera.js takes it. `hue(u)` is the colour for u from −1 to 1 across the band, and `signal` what the filter is centred on, in nm. */
export function cameraJob(it, p, hue, wide, signal) {
  const [n, CELLS] = DETAIL[p.detail];
  const [low, high] = bandOf(p, signal);
  const kinds = it.signal === it.idler ? ["signal"] : ["signal", "idler"];
  const steps = stepsOf(p, signal, CELLS);
  const all = steps.flatMap(({ edges }) => edges);
  const waves = kinds.map((kind) => Float64Array.from(all.map(lags(it, p, kind)).flatMap((f) => f.numbers)));
  const cells = Float64Array.from(steps.flatMap((step) => [[-1, 0, 0, 0], ...step.cells.map(({ size, share }) => [size, ...hue((2 * (share - low)) / (high - low) - 1)])]).flat());
  // The picture is the same above and below the plane of the optic axis
  return { n, rows: n / 2, reach: sin(wide * DEGREE), half: (p.length * MILLI) / 2, profile: profileOf(p), edges: all.length, waves, cells, kinds, wide };
}
/** What a camera far behind the crystal sees, out of a job and what came of it: for each kind of photon the light at each point, and in `rgb` its colours. */
export function developed({ n, rows, kinds, wide }, points) {
  const rgb = new Float32Array(3 * n * n);
  const out = {};
  let top = 0;
  kinds.forEach((kind, k) => {
    const light = (out[kind] = new Float64Array(n * n));
    for (let b = 0; b < rows; b++) for (let a = 0; a < n; a++) {
      const from = 4 * ((k * rows + b) * n + a);
      for (const to of [b * n + a, (n - 1 - b) * n + a]) {
        light[to] = points[from];
        for (let i = 0; i < 3; i++) rgb[3 * to + i] += points[from + 1 + i];
      }
      top = max(top, points[from]);
    }
  });
  return { n, wide, kinds, rgb, top, ...out };
}
export function camera(...given) {
  const job = cameraJob(...given);
  return developed(job, expose(job));
}

/**
 * Draws pairs for the camera, all of which at least one photon lands in the picture: a photon from the light that the picture gets, with a colour, and its partner from what the pump has left
 * over. A pair that lands with both photons could be drawn from either, so half of those are drawn again.
 */
export function throwerOf(it, p, seen, random, signal) {
  const { n, wide, kinds } = seen;
  const profile = profileOf(p);
  const sums = new Float64Array(kinds.length * n * n);
  let all = 0;
  kinds.forEach((kind, k) => seen[kind].forEach((v, i) => (sums[k * n * n + i] = all += v)));
  if (!(all > 0)) return null;
  const steps = stepsOf(p, signal, DETAIL[p.detail][1]);
  const maps = kinds.map((kind) => steps.map(({ edges }) => edges.map(lags(it, p, kind))));
  const reach = sin(wide * DEGREE);
  const [omega, spot] = [turn(p.pump * NANO), p.waist];
  const normal = () => sqrt(-2 * log(1 - random())) * cos(2 * PI * random());
  const draw = () => {
    const u = random() * all;
    let [a, b] = [0, sums.length - 1];
    while (a < b) {
      const m = (a + b) >> 1;
      if (sums[m] <= u) a = m + 1;
      else b = m;
    }
    const kind = floor(a / (n * n));
    a -= kind * n * n;
    const x = ((2 * ((a % n) + random())) / n - 1) * reach;
    const y = ((2 * (floor(a / n) + random())) / n - 1) * reach;
    const parts = [];
    let sum = 0;
    steps.forEach(({ cells }, k) => {
      let last = maps[kind][k][0](x, y);
      cells.forEach((cell, j) => {
        const next = maps[kind][k][j + 1](x, y);
        parts.push([(sum += cell.size * meanMatching(last, next, profile)), cell]);
        last = next;
      });
    });
    const v = random() * sum;
    const cell = (parts.find(([s]) => s >= v) ?? parts[parts.length - 1])[1];
    const share = cell.share + (random() - 0.5) * cell.wide;
    // The pump is a beam as wide as its waist, so it is not all one direction, and the partner has that too
    const [q, r] = [(share * omega) / LIGHT, ((1 - share) * omega) / LIGHT];
    const [X, Y] = [x, y].map((v) => (-q * v + normal() / spot) / r / reach);
    return kind ? { share: 1 - share, x: X, y: Y, X: x / reach, Y: y / reach } : { share, x: x / reach, y: y / reach, X, Y };
  };
  const inside = (x, y) => abs(x) < 1 && abs(y) < 1;
  return () => {
    let pair = draw();
    while (inside(pair.x, pair.y) && inside(pair.X, pair.Y) && random() < 0.5) pair = draw();
    return pair;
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
  const profile = profileOf(p);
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
    let v = meanMatching(min(...four), max(...four), profile);
    if (!same) {
      const back = [flip(lagAt[i], j), flip(lagAt[i], j + 1), flip(lagAt[i + 1], j), flip(lagAt[i + 1], j + 1)];
      v += meanMatching(min(...back), max(...back), profile);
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
      fan[j * columns + i] += meanMatching(min(...four), max(...four), profile);
    }
  }
  const lag = straight(it, it.order(pump));
  const line = Float64Array.from({ length: rows }, (_, j) => meanMatching(lag[j], lag[j + 1], profile) + (same ? 0 : meanMatching(flip(lag, j), flip(lag, j + 1), profile)));
  return { columns, rows, knob, from, to, reach, map, fan, most, line };
}

// --- the joint spectrum, and polarisations ----------------------------------------------------------------------------------------------
export const JOINT = 96;
export const optionsOf = (p, aim) => ({
  pump: p.pump * NANO, width: pulsed(p) ? p.bandwidth * NANO : 1e-9, length: p.length * MILLI, signal: aim.signal, q: aim.q,
  filter: p.filter >= NONE ? Infinity : p.filter * NANO, profile: profileOf(p),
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
  const top = matching(pair.lag(pair.s0, pair.i0), pair.profile) ** 2 || 1;
  let v = 1e-6;
  while (v < 0.5 && matching(pair.lag(pair.s0 + v, pair.i0 - v), pair.profile) ** 2 * exp(-((v / pair.fs) ** 2)) > top / 2) v *= 1.08;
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
  constructor(params, { random = Math.random, hue, gpu = null, rows = null, by = "js" }) {
    if (by === "rust" && !rows) throw new Error("this browser's WebAssembly has no SIMD, which the camera needs");
    Object.assign(this, { params, random, hue });
    // Only the camera's picture is slow enough to be worth another way
    this.instead = by === "js" || params.show === "rings" ? null : { backend: "js", why: "only the camera's picture is worked out by it" };
    // Another one for every crystal and laser, by which a picture knows that it has to be drawn again. A number would not do: runs in a worker would count anew
    this.id = JSON.stringify(Object.entries(params).filter(([k]) => !LOOK.includes(k) && k !== "polariser"));
    this.it = cutOf(params);
    this.aim = aimOf(this.it, params);
    this.told = this.#told();
    this.latest = [];
    const { show } = params;
    if (show === "rings") {
      const { signal } = this.told;
      const job = cameraJob(this.it, params, hue, params.zoom === "auto" ? windowOf(this.it, params, signal) : Number(params.zoom), signal);
      const points = job.n ** 2;
      this.shots = new Float32Array(3 * points);
      this.kinds = [new Float32Array(points), new Float32Array(points)];
      this.landed = 0;
      const see = (light) => {
        this.seen = developed(job, light);
        this.throw = throwerOf(this.it, params, this.seen, random, signal);
      };
      if (gpu) this.ready = exposeOnCard(gpu, job).then(see).then(() => this.advance(0)); // with the pairs that were asked for meanwhile
      else see(rows ? exposeInRust(rows, job) : expose(job));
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
    const out = { lag, share: matching(lag, profileOf(p)) ** 2, matched: Boolean(aim), walkOff: it.walkOff(it.pump, pump) / DEGREE };
    const { from, to } = it.of;
    out.beyond = pump < from || Boolean(aim && 1 / (1 / pump - 1 / aim.signal) > to);
    if (!aim) return out;
    const idler = 1 / (1 / pump - 1 / aim.signal);
    Object.assign(out, { signal: aim.signal / NANO, idler: idler / NANO, angle: aim.angle / DEGREE });
    out.width = (jointWidth(it, p, aim) * 2 * aim.signal ** 2) / (2 * PI * LIGHT) / NANO;
    const delay = (it.groupIndex(it.signal, aim.signal) - it.groupIndex(it.idler, idler)) / LIGHT;
    out.delay = delay * p.length * MILLI;
    if (it.of.d && !aim.angle && profileOf(p) === "even") {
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
    if (this.shots && !this.seen) return;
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
    const [low, high] = bandOf(this.params, this.told.signal);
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
    const { id, n, told, latest, seen, shots, kinds, landed, tuning, joint: f, dip, dots, twins, each } = this;
    return { id, n, told, latest, seen, shots, kinds, landed, tuning, joint: f, dip, dots, twins, each, bin: twins ? this.bin : 0, alive: Boolean(this.throw) };
  }
}
