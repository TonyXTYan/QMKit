// A Bragg pulse on a cloud of metastable helium, to work with rather than to watch: what a pulse does, and which pulse does the job.
// Every order of diffraction is kept, so short pulses that leak are right too. All of it is worked out when a setting changes; the
// clock only moves a line along the pulse.

import { qm } from "./kit/qm.js";
import { atoms, lattice, light } from "./parts/helium.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, percent, pixels, polyline, signed } from "./kit/draw.js";
import { gentle, touching } from "./kit/gentle.js";
import { canvas } from "./kit/pictures.js";

const TAU = 2 * Math.PI;
const FWHM = { gaussian: 2 * Math.sqrt(2 * Math.LN2), sine: 0.5, square: 1 }; // of Ω(t), in units of the pulse's width
const TIMES = 120; // moments kept of the pulse
const VIEW = 0.7; // of a Gaussian pulse, the share that is worth showing. It is followed further than that
export const MAP = { columns: 30, rows: 24, step: 0.2, finer: 4 };
const STRONGEST = 1000; // kHz, the most that Ω/2π can be here
const VELOCITIES = 101; // points of the curve against velocity, and more around a narrow resonance

/** Settings in the lab's units turned into the library's: ω_r for rates, 1/ω_r for times, ħk for momenta. */
export function scales(p) {
  const { k, recoil, rate } = lattice(p.atom, { angle: p.angle, laser: p.drive === "laser" ? p.laser : 0 });
  const lit = p.drive === "laser" ? light(p.atom, p) : null;
  const asked = lit ? lit.rabi : TAU * 1e3 * p.rabi; // rad/s
  const most = TAU * 1e3 * STRONGEST;
  return {
    k, recoil, rate, lit, rabi: Math.min(Math.max(asked, -most), most), over: Math.abs(asked) > most,
    perKHz: (TAU * 1e3) / rate,
    perMicrosecond: 1e-6 * rate,
    // The beams' difference frequency moves the lattice. Seen from it, an atom on resonance is off by this much, in ħk.
    miss: (-TAU * 1e3 * p.detuning) / (4 * rate),
    spread: (1e-3 * p.spread) / recoil,
  };
}
/** The pulse with these settings, or with another duration in µs or Rabi frequency in kHz. */
export function pulseOf(p, { duration = p.duration, rabi = null, step = 0.08 } = {}) {
  const s = scales(p);
  return qm.bragg.pulse({
    order: p.order, shape: p.shape, step,
    rabi: rabi === null ? Math.abs(s.rabi) / s.rate : rabi * s.perKHz, // a lattice of the other sign is the same one, half a period along
    width: (duration * s.perMicrosecond) / FWHM[p.shape],
  });
}
/** Velocities along the lattice in a cloud and their weights, close enough together for what a pulse of this length can tell apart. */
export function classes(p, { fine = 3, wide = 4.5, fewest = 8 } = {}) {
  const { spread, miss, perMicrosecond } = scales(p);
  if (spread === 0) return [[miss, 1]];
  const apart = TAU / (4 * p.order * p.duration * perMicrosecond * fine); // a fraction of the width of the resonance, in ħk
  const half = Math.max(Math.ceil((wide * spread) / apart), fewest);
  const list = Array.from({ length: 2 * half + 1 }, (_, i) => {
    const u = (wide * (i - half)) / half;
    return [miss + u * spread, Math.exp((-u * u) / 2)];
  });
  const all = list.reduce((sum, [, w]) => sum + w, 0);
  return list.map(([q, w]) => [q, w / all]);
}
/**
 * With no detuning, half of the work is enough for the share transferred: mirrored in space and in time, q turns into −q and the way
 * from −n to n into itself. That holds for no other pair of orders.
 */
const half = (list) => (Math.abs(list[0][0] + list.at(-1)[0]) > 1e-12 || list.length === 1 ? list
  : list.slice(0, (list.length + 1) / 2).map(([q, w], i) => [q, 2 * i + 1 === list.length ? w : 2 * w]));
const mean = (pulse, list) => list.reduce((sum, [q, w]) => sum + w * pulse.transfer(q), 0);
/**
 * Goes through the velocities from the resonance outwards. `visit(q, weight)` says whether the pulse does next to nothing there. After
 * four of those in a row, every third is enough until something happens again, and none where the light cannot supply the energy, which
 * is no more than 2Ω: past |q| = Ω/2n for the wanted order, and for `all` of them further than that from every whole q. Gives back the
 * weight left out.
 */
function outwards({ rabi, order }, list, visit, all = false) {
  const near = list.reduce((m, [q], i) => (Math.abs(q) < Math.abs(list[m][0]) ? i : m), 0);
  const beside = list.length > 1 ? 9 * (list[1][0] - list[0][0]) : 0;
  const far = all ? (q) => Math.abs(q - Math.round(q)) > Math.max(beside, rabi / 2) : (q) => Math.abs(q) > rabi / (2 * order);
  let left = list.reduce((sum, [, w]) => sum + w, 0);
  const idle = (i) => {
    left -= list[i][1];
    return visit(...list[i]);
  };
  for (const [from, by] of [[near, -1], [near + 1, 1]]) {
    for (let i = from, quiet = 0; list[i]; i += by) {
      if (quiet >= 4) {
        if (far(list[i][0])) continue;
        if (quiet++ % 3 !== 0) continue;
        if (idle(i)) continue;
        for (const k of [i - by, i - 2 * by]) if (!far(list[k][0])) idle(k); // the two passed over
        quiet = 0;
      } else quiet = idle(i) ? quiet + 1 : 0;
    }
  }
  return left;
}
/** The share transferred for less work, to about 0.002. */
export function quick(pulse, list) {
  let sum = 0;
  outwards(pulse, list, (q, w) => {
    const go = pulse.transfer(q);
    sum += w * go;
    return go < 0.002;
  });
  return sum;
}
/** The share of the cloud that a pulse transfers. */
export const transferred = (p, change) => mean(pulseOf(p, change), half(classes({ ...p, ...(change?.duration && { duration: change.duration }) })));

/** Rounds up to a scale's end that reads well. */
const nice = (v) => {
  const ten = 10 ** Math.floor(Math.log10(v));
  return [1, 1.5, 2, 3, 5, 7.5, 10].find((n) => n * ten >= v * (1 - 1e-9)) * ten;
};
const least = (v, places = 4) => +v.toPrecision(places);

// --- finding a pulse ---------------------------------------------------------------------------------------------------------------
/** The shares of the cloud transferred and left where they were. */
export function outcome(pulse, list) {
  let [go, stay] = [0, 0];
  const left = outwards(pulse, list, (q, w) => {
    const { orders, re, im } = pulse.amplitudes(q);
    const [a, b] = [pulse.order, -pulse.order].map((m) => re[orders.indexOf(m)] ** 2 + im[orders.indexOf(m)] ** 2);
    go += w * a;
    stay += w * b;
    return a < 0.002 && b > 0.998;
  }, true);
  stay += left;
  return { go, stay };
}
/**
 * The Rabi frequency in kHz that would turn every atom over in a long pulse of this duration, by the lowest-order formula, and how many
 * times that it takes to swamp the detuning.
 */
function guess(p, duration = p.duration) {
  const { perKHz, perMicrosecond, miss } = scales(p);
  const n = p.order;
  const width = (duration * perMicrosecond) / FWHM[p.shape];
  let area = p.shape === "gaussian" ? width * Math.sqrt(TAU / n) : width; // ∫ (Ω(t)/Ω)ⁿ dt
  let up = 1;
  for (let j = 1; j < n; j++) up *= 8 * j * j;
  if (p.shape === "sine") for (let j = 1; j <= n; j++) area *= (2 * j - 1) / (2 * j);
  const rabi = ((Math.PI / area) * up) ** (1 / n);
  return [rabi / perKHz, (4 * n * Math.abs(miss) * up) ** (1 / n) / rabi];
}
const enough = { wide: 3.5, fewest: 5 }; // velocities for looking around
const sparse = { fine: 2.5, wide: 3.5, fewest: 3 }; // and for the map
/**
 * The Rabi frequency in kHz that makes a pulse of this duration a mirror, the first one that transfers the most, or a beam splitter,
 * the first one that transfers as many as it leaves.
 */
export function solve(p, goal = "mirror", { duration = p.duration, looks = 30, rounds = 12, most = STRONGEST } = {}) {
  const all = classes({ ...p, duration }, enough);
  const list = goal === "mirror" ? half(all) : all;
  const f = (rabi) => {
    const pulse = pulseOf(p, { duration, rabi, step: 0.15 });
    if (goal === "mirror") return quick(pulse, list);
    const { go, stay } = outcome(pulse, list);
    return go - stay;
  };
  const [first, times] = guess(p, duration);
  const end = Math.min(Math.max(1.8, 3 * times) * first, most);
  looks = Math.min(Math.ceil((looks * Math.max(end, first)) / (1.8 * first)), 4 * looks); // off resonance there is further to look, as closely
  const at = Array.from({ length: looks + 1 }, (_, i) => (end * i) / looks);
  const v = at.map(f);
  const best = Math.max(...v);
  if (goal !== "mirror") {
    const i = v.findIndex((y) => y >= 0);
    if (i > 0) {
      let [a, b] = [at[i - 1], at[i]];
      for (let j = 0; j < 14; j++) f((a + b) / 2) >= 0 ? (b = (a + b) / 2) : (a = (a + b) / 2);
      return { rabi: (a + b) / 2, reached: true };
    }
  }
  const peak = v.findIndex((y, i) => i > 0 && y >= (v[i - 1] ?? 0) && y >= (v[i + 1] ?? -1) && (goal !== "mirror" || y > 0.9 * best));
  const i = peak < 0 ? v.indexOf(best) : peak;
  let [a, b] = [at[Math.max(i - 1, 0)], at[Math.min(i + 1, looks)]];
  const g = (Math.sqrt(5) - 1) / 2; // golden section
  let [x, y] = [b - g * (b - a), a + g * (b - a)];
  let [fx, fy] = [f(x), f(y)];
  for (let j = 0; j < rounds; j++) {
    if (fx > fy) {
      [b, y, fy] = [y, x, fx];
      fx = f((x = b - g * (b - a)));
    } else {
      [a, x, fx] = [x, y, fy];
      fy = f((y = a + g * (b - a)));
    }
  }
  return { rabi: (a + b) / 2, value: Math.max(fx, fy), reached: goal === "mirror" };
}
/** The best mirror for this cloud over every duration and Rabi frequency, and the shortest pulse that comes within `give` of it. */
export function bestMirror(p, { give = 0.005, from = 1, to = 100 } = {}) {
  const value = (duration) => solve(p, "mirror", { duration, looks: 12, rounds: 4 });
  const n = 8;
  const at = Array.from({ length: n }, (_, i) => from * (to / from) ** (i / (n - 1)));
  const v = at.map(value);
  let i = v.reduce((m, it, j) => (it.value > v[m].value ? j : m), 0);
  let [a, b] = [at[Math.max(i - 1, 0)], at[Math.min(i + 1, n - 1)]];
  let best = { duration: at[i], ...v[i] };
  for (let j = 0; j < 5; j++) {
    const [x, y] = [a * (b / a) ** 0.38, a * (b / a) ** 0.62];
    const [fx, fy] = [value(x), value(y)];
    for (const [d, f] of [[x, fx], [y, fy]]) if (f.value > best.value) best = { duration: d, ...f };
    if (fx.value > fy.value) b = y;
    else a = x;
  }
  const done = ({ duration }) => ({ duration, ...solve(p, "mirror", { duration }) });
  if (!give) return done(best);
  let short = best;
  for (let low = from, j = 0; j < 6; j++) {
    const duration = Math.sqrt(low * short.duration);
    const it = value(duration);
    if (it.value >= best.value - give) short = { duration, ...it };
    else low = duration;
  }
  return done(short);
}
/** Settings with this Rabi frequency, by way of the laser's power where that is what drives the lattice. */
function set(p, rabi) {
  if (p.drive !== "laser") return { rabi: least(rabi) };
  const now = Math.abs(scales(p).lit.rabi) / (TAU * 1e3);
  return now > 0 ? { power: least((p.power * rabi) / now) } : {};
}

// --- the simulation ----------------------------------------------------------------------------------------------------------------
/** A cubic curve through every point of the map, both ways, so that it can be drawn smoothly from few of them. */
function finer(data, columns, rows) {
  const n = (MAP.finer * MAP.columns) / columns;
  const at = (r, c) => data[Math.min(Math.max(r, 0), rows - 1) * columns + Math.min(Math.max(c, 0), columns - 1)];
  const cubic = (a, b, c, d, s) => b + 0.5 * s * (c - a + s * (2 * a - 5 * b + 4 * c - d + s * (3 * (b - c) + d - a)));
  const [width, height] = [columns * n, rows * n];
  const out = new Uint8Array(width * height);
  for (let y = 0; y < height; y++) {
    const v = (y + 0.5) / n - 0.5;
    const r = Math.floor(v);
    for (let x = 0; x < width; x++) {
      const u = (x + 0.5) / n - 0.5;
      const c = Math.floor(u);
      const line = [-1, 0, 1, 2].map((i) => cubic(at(r + i, c - 1), at(r + i, c), at(r + i, c + 1), at(r + i, c + 2), u - c));
      out[y * width + x] = 255 * Math.min(Math.max(cubic(...line, v - r), 0), 1);
    }
  }
  return { width, height, data: out };
}

class Bragged {
  t = 0; // µs since the start of the pulse
  constructor(params) {
    this.set(params);
  }
  set(p) {
    const share = this.end ? this.t / this.end : 0;
    const s = scales(p);
    const pulse = pulseOf(p);
    Object.assign(this, { p, s, pulse });
    this.span = (p.shape === "gaussian" ? VIEW : 1) * pulse.end;
    this.end = (2 * this.span) / s.perMicrosecond;
    this.t = share * this.end;
    this.kHz = Math.abs(s.rabi) / (TAU * 1e3);
    this.#follow();
    this.#profile();
    this.#map();
    this.#extras();
    return true;
  }
  /** Every order's share of the cloud, through the pulse. */
  #follow() {
    const { p, pulse, span } = this;
    const times = Array.from({ length: TIMES + 1 }, (_, i) => span * ((2 * i) / TIMES - 1));
    times.push(pulse.end); // what comes out, a little after the last moment shown
    const sums = new Map();
    const left = outwards(pulse, classes(p), (q, w) => {
      const { orders, rows } = pulse.trace(times, q);
      rows.forEach((row, i) => row.forEach((v, j) => {
        if (!sums.has(orders[j])) sums.set(orders[j], new Float64Array(times.length));
        sums.get(orders[j])[i] += w * v;
      }));
      const start = orders.indexOf(-p.order);
      return rows.every((row) => row[start] > 0.998);
    }, true);
    sums.get(-p.order).forEach((_, i, line) => { line[i] += left; });
    const list = [...sums].sort((a, b) => a[0] - b[0]);
    this.lines = list.filter(([m, v]) => Math.abs(m) === p.order || Math.max(...v) > 0.01).map(([m, v]) => [m + p.order, Array.from(v)]);
    this.lost = [...sums].reduce((sum, [m, v]) => sum + (Math.abs(m) === p.order ? 0 : v.at(-1)), 0);
    this.go = sums.get(p.order).at(-1);
    this.stay = sums.get(-p.order).at(-1);
    this.shape = times.slice(0, -1).map((t) => pulse.envelope(t) / pulse.rabi);
  }
  /** The share transferred against the atom's velocity along the lattice, and the cloud's own spread. */
  #profile() {
    const { p, s, pulse } = this;
    const wide = TAU / (4 * p.order * p.duration * s.perMicrosecond); // about the full width of the resonance, in ħk
    const reach = 1e3 * s.recoil * (Math.abs(s.miss) + Math.min(Math.max(0.9 * wide, 3 * s.spread), 4 * wide));
    this.reach = nice(reach);
    const even = Array.from({ length: VELOCITIES }, (_, i) => this.reach * ((2 * i) / (VELOCITIES - 1) - 1));
    // Where those are too far apart for the resonance, more of them around it.
    const [middle, fine] = [-1e3 * s.recoil * s.miss, (1e3 * s.recoil * wide) / 25];
    const close = even[1] - even[0] > fine ? Array.from({ length: 81 }, (_, i) => middle + fine * (i - 40)) : [];
    this.profile = [...even, ...close.filter((v) => Math.abs(v) < this.reach)].sort((a, b) => a - b).map((v) => [v, pulse.transfer(s.miss + (1e-3 * v) / s.recoil)]);
    const peak = this.profile.reduce((m, it, i, a) => (it[1] > a[m][1] ? i : m), 0);
    const cross = (by) => {
      for (let i = peak; this.profile[i + by]; i += by) {
        const [[u, a], [v, b]] = [this.profile[i], this.profile[i + by]];
        if (b <= this.profile[peak][1] / 2) return u + ((v - u) * (a - this.profile[peak][1] / 2)) / (a - b);
      }
      return null;
    };
    const [low, high] = [cross(-1), cross(1)];
    this.accepts = low === null || high === null ? null : high - low;
  }
  /** The share transferred for other durations and Rabi frequencies. It is worked out again only where it would change. */
  #map() {
    const { p, s } = this;
    const keep = (old, v) => (old && v <= old && v > 0.15 * old ? old : nice(1.7 * v)); // the scales stay while the point is well inside
    const [long, strong] = [keep(this.map?.long, p.duration), keep(this.map?.strong, Math.max(this.kHz, 0.05))];
    const key = JSON.stringify([p.atom, p.order, p.shape, p.detuning, p.spread, p.detail, s.rate, long, strong]);
    if (this.map?.key === key) return;
    // Far along both scales the atoms swing faster than any such map can show, and every point is a lot of work: fewer do.
    const all = { ...p, duration: long };
    const last = pulseOf(all, { rabi: strong });
    const reach = Math.sqrt(last.rabi + p.order ** 2) + Math.abs(s.miss);
    const work = classes(all, sparse).length * (last.end - last.start) * (reach + 1) * (reach + 5); // about, for the corner that takes most
    const fewer = long * strong > 1e5 || work > 6e5 ? 3 : long * strong > 3e4 || work > 8e4 ? 2 : 1;
    const [columns, rows] = [MAP.columns, MAP.rows].map((n) => (n * (p.detail === "fine" ? 2 : 1)) / fewer);
    const data = new Float32Array(columns * rows);
    for (let c = 0; c < columns; c++) {
      const duration = (long * (c + 0.5)) / columns;
      const list = half(classes({ ...p, duration }, sparse)); // longer pulses tell more velocities apart
      for (let r = 0; r < rows; r++) data[r * columns + c] = quick(pulseOf(p, { duration, rabi: (strong * (r + 0.5)) / rows, step: MAP.step }), list);
    }
    this.map = { key, long, strong, ...finer(data, columns, rows) };
  }
  #extras() {
    const { p, s, pulse } = this;
    const list = half(classes(p, enough));
    // The same with a little less and a little more light.
    this.weaker = quick(pulseOf(p, { rabi: (1 - (p.varies ?? VARIES) / 100) * this.kHz }), list);
    this.stronger = quick(pulseOf(p, { rabi: (1 + (p.varies ?? VARIES) / 100) * this.kHz }), list);
    // On resonance the two ports of an ideal pulse are a quarter turn apart. What leaks adds to that.
    const { orders, re, im } = pulse.amplitudes(0);
    const [i, j] = [orders.indexOf(p.order), orders.indexOf(-p.order)];
    const angle = Math.atan2(im[i], re[i]) - Math.atan2(im[j], re[j]);
    const both = Math.min(Math.hypot(re[i], im[i]), Math.hypot(re[j], im[j])) > 0.05;
    this.skew = both ? Math.abs(90 - Math.abs((((angle * 180) / Math.PI + 540) % 360) - 180)) : null;
    this.other = null;
    if (!s.lit) return;
    const lasts = 1e-6 * p.duration * ({ gaussian: Math.sqrt(TAU) / FWHM.gaussian, sine: 1, square: 1 })[p.shape]; // ∫Ω dt over its peak, s
    this.photons = s.lit.scatter * lasts;
    const it = { ...p, atom: p.atom === "he4" ? "he3" : "he4" };
    this.other = { name: atoms[it.atom].name, kHz: Math.abs(light(it.atom, it).rabi) / (TAU * 1e3), go: scales(it).over ? null : pulseOf(it).transfer(scales(it).miss) };
  }
  rewind() {
    this.t = 0;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  frame() {
    const { p, s, t, end, kHz, lines, go, stay, lost, shape, profile, reach, accepts, map, weaker, stronger, skew, photons, other } = this;
    const data = map.data.slice();
    return {
      t, end, kHz, lines, go, stay, lost, shape, profile, reach, accepts, weaker, stronger, skew, other,
      map: { ...map, data }, spare: [data],
      kick: 2e3 * p.order * s.recoil, recoil: 1e3 * s.recoil, unit: s.rate / (TAU * 1e3),
      strength: (TAU * 1e3 * kHz) / s.rate, sigma: p.shape === "gaussian" ? p.duration / FWHM.gaussian : null,
      photons: s.lit ? photons : null, near: s.lit ? s.lit.near : null, red: s.rabi < 0, over: s.over,
    };
  }
}

// --- on the page ---------------------------------------------------------------------------------------------------------------------
const byLaser = (p) => p.drive === "laser";
const near3 = (v) => String(least(v, 3));
const typed = { exact: true };
const long = { exact: true, log: true };
const VARIES = 5; // per cent
/** Shared by the two tools with a map. */
export const detail = choice("Points of the map", [["usual", "Usual"], ["fine", "Twice as many each way"]], "usual", { advanced: true, note: "The fine one takes about four times as long to work out." });

export default define({
  name: "bragg",
  title: "Bragg pulses",
  kind: "utilities",
  line: "Design a mirror or a beam splitter for helium atoms made of light.",
  thumb: { from: 0, to: (_, end) => end, params: { order: 3, duration: 8, rabi: 262, spread: 3 }, hold: 1.2, width: 520 },
  params: {
    atom: choice("Atom", [["he4", "Helium-4"], ["he3", "Helium-3"]], "he4"),
    order: choice("Order of diffraction", [[1, "1st"], [2, "2nd"], [3, "3rd"], [4, "4th"]], 1),
    shape: choice("Shape of the pulse", [["gaussian", "Gaussian"], ["sine", "Sine squared"], ["square", "Square"]], "gaussian"),
    angle: range("Angle between the beams", [10, 180, 1], 90, { text: (v) => `${near3(v)}°`, unit: "°", ...typed }),
    duration: range("Duration, full width at half maximum of Ω", [1, 100, 0.1], 7, { text: (v) => `${near3(v)} µs`, unit: "µs", ...long }),
    drive: choice("Strength of the lattice, from", [["rabi", "Rabi frequency"], ["laser", "Laser power"]], "rabi"),
    rabi: range("Peak two-photon Rabi frequency $\\Omega/2\\pi$", [0.5, STRONGEST, 0.1], 68.8, { text: (v) => `${near3(v)} kHz`, unit: "kHz", when: (p) => !byLaser(p), ...long }),
    power: range("Power in each beam", [0.01, 1000, 0.01], 10, { text: (v) => `${near3(v)} mW`, unit: "mW", when: byLaser, ...long }),
    waist: range("Beam radius at $1/e^2$", [0.05, 20, 0.01], 2, { text: (v) => `${near3(v)} mm`, unit: "mm", when: byLaser, ...long }),
    laser: range("Laser above the $2^3S_1 \\to 2^3P_0$ line of helium-4", [-100, 60, 0.1], 2.3, { text: (v) => `${signed(v, 1)} GHz`, unit: "GHz", when: byLaser, ...typed }),
    spin: choice("Spin state and linear polarisation", [
      ["mean", "Mean of all"], ["zeroAlong", "$m = 0$, along $B$"], ["zeroAcross", "$m = 0$, across $B$"], ["oneAlong", "$m = 1$, along $B$"], ["oneAcross", "$m = 1$, across $B$"],
    ], "mean", { when: (p) => byLaser(p) && p.atom === "he4" }),
    detuning: range("Beams' difference frequency, off resonance", [-200, 200, 0.5], 0, { text: (v) => `${signed(v, 1)} kHz`, unit: "kHz", ...typed }),
    spread: range("Velocity spread of the cloud, rms", [0, 40, 0.1], 2, { text: (v) => `${near3(v)} mm/s`, unit: "mm/s", ...typed }),
    varies: range("Light that is not quite right, more or less by", [0.5, 30, 0.5], VARIES, { advanced: true, text: (v) => `${near3(v)}%`, unit: "%", ...typed, note: "For the row that says what a little less or more light would do." }),
    detail,
  },
  presets: {
    "Too short": { order: 2, shape: "gaussian", duration: 4, drive: "rabi", rabi: 230, detuning: 0, spread: 2 },
    "Too long for the cloud": { order: 1, shape: "gaussian", duration: 50, drive: "rabi", rabi: 9.4, detuning: 0, spread: 5 },
    "Both isotopes in one beam": { atom: "he4", order: 1, shape: "gaussian", duration: 7, drive: "laser", power: 14.6, waist: 2, laser: 2.3, spin: "mean", detuning: 0, spread: 2 },
  },
  clock: { unit: "µs", pace: (_, run) => run.end / 4, rest: null },
  still: (p) => (p.shape === "gaussian" ? (2 * VIEW * 5 * p.duration) / FWHM.gaussian : p.duration / FWHM[p.shape]),
  heavy: true,
  shape: "tall",
  again: { act: "rewind", play: true },
  buttons: [
    { label: "Mirror", set: (p) => set(p, solve(p, "mirror").rabi) },
    { label: "Beam splitter", set: (p) => set(p, solve(p, "splitter").rabi) },
    { label: "Best mirror", set: (p) => { const it = bestMirror(p); return { duration: least(it.duration, 3), ...set({ ...p, duration: it.duration }, it.rabi) }; } },
  ],
  simulate: (p) => new Bragged(p),
  readings: ({ go, stay, lost, kHz, kick, recoil, unit, accepts, weaker, stronger, skew, photons, other }) => ({
    transferred: go, stayed: stay, lost, rabi: kHz, kick, recoil, recoilRate: unit, accepts, weaker, stronger, skew, photons, other: other?.go ?? null,
  }),

  pictures: {
    stage: canvas(draw, {
      hint: "Press the map for another pulse.",
      label: "On the left, the share of the cloud in each momentum state through the pulse. On the right, the share transferred for every duration and Rabi frequency, with a cross at the pulse in use.",
      hand: gentle({
        down: (at, state, view) => pick(at, state, view),
        move: (at, state, view) => pick(at, state, view, true),
        key: (name, { params: p }, view) => {
          const by = { ArrowLeft: [0.98, 1], ArrowRight: [1.02, 1], ArrowDown: [1, 0.98], ArrowUp: [1, 1.02] }[name];
          if (!by) return false;
          view.set({ duration: least(p.duration * by[0]), ...(byLaser(p) ? { power: least(p.power * by[1]) } : { rabi: least(p.rabi * by[1]) }) });
        },
      }, { takes: onMap, near: (at, state) => touching(at, crossOf(state)) }),
    }),
    chart: canvas(chart, { label: "Share transferred against an atom's velocity along the lattice, over the spread of velocities in the cloud" }),
  },

  words: [
    STORY,
    "Two beams make a moving lattice of light. An atom takes $n$ photons from one and gives $n$ to the other, so its momentum changes by $2n\\hbar k$, where $k$ is the lattice's share of the light's wavenumber. Energy has to balance too, and a short pulse is loose about energy: it lets in more of the cloud, and more of the wrong orders.",
    "Mirror and Beam splitter keep the duration and find the strength. Best mirror finds both for this cloud. Or press on the map.",
  ],
  tell: (f, p) => {
    const { go, stay, lost, accepts, other, near } = f;
    const wide = accepts !== null && 2.355 * p.spread > 0.6 * accepts;
    return {
      story: f.over
        ? `So much light would make a stronger lattice than this page follows. Everything here is for ${STRONGEST} kHz, the most it can do.`
        : near && Math.abs(near[1]) < 0.5
        ? `The laser is only ${near3(Math.abs(near[1]))} GHz from the ${near[0]} line. This close, atoms scatter single photons, and a calculation that leaves the excited state empty cannot be trusted.`
        : p.shape !== "gaussian" && lost > 0.03
          ? `The edges of this pulse are sharp enough to reach other orders, which take ${percent(lost)} of the atoms. A Gaussian pulse of the same duration does better.`
        : lost > 0.03
          ? `This pulse is short enough, and strong enough, to reach orders that do not conserve energy. They take ${percent(lost)} of the atoms. A longer, weaker pulse would leave them empty.`
        : wide && go < 0.9
          ? "The cloud holds more velocities than this pulse can turn over. A shorter, stronger pulse accepts a wider range."
        : go > 0.9
          ? `A mirror: almost every atom has changed its momentum by $${2 * p.order}\\hbar k$.`
        : Math.abs(go - stay) < 0.06
          ? "A beam splitter: each atom is left in both states at once, in equal parts."
        : "Neither a mirror nor a beam splitter yet. The atoms swing between the two states as the pulse goes on, and this one stops part of the way.",
      figure: [percent(go), `transferred by $${2 * p.order}\\hbar k$`],
      bar: { value: go, mark: null },
      key: "Share transferred against velocity along the lattice. Shaded: the velocities in the cloud.",
      rows: [
        ["Left where they were", percent(stay)],
        ["In other orders", percent(lost)],
        [`With ${p.varies}% less or more light`, `${percent(f.weaker)}, ${percent(f.stronger)}`],
        ["Range of velocities it turns over", accepts === null ? "wider than shown" : `${near3(accepts)} mm/s`],
        ["Phase between the ports, off 90° by", f.skew === null ? null : `${f.skew.toFixed(1)}°`],
        ["Rabi frequency $\\Omega/2\\pi$", byLaser(p) ? `${f.over ? "over " : ""}${near3(f.kHz)} kHz${f.red ? ", red" : ""}` : null],
        ["Photons scattered by an atom", f.photons === null ? null : f.photons < 1e-4 ? "under 0.0001" : near3(f.photons)],
        [`The same light on ${other?.name ?? "the other isotope"}`, !other ? null : other.go === null ? `over ${STRONGEST} kHz, too strong for this page` : `${percent(other.go)}, at ${near3(other.kHz)} kHz`],
        ["Change of velocity", `${f.kick.toFixed(1)} mm/s`],
        ["Beams' difference, for atoms at rest", `${(4 * p.order * f.unit).toFixed(1)} kHz`],
        ["Recoil frequency $\\omega_r/2\\pi$", `${f.unit.toFixed(2)} kHz`],
        ["Ω in units of $\\omega_r$", near3(f.strength)],
        ["Gaussian σ of Ω", f.sigma === null ? null : `${near3(f.sigma)} µs`],
      ],
    };
  },
  notes: [
    ["The model", "One atom in a lattice, in one dimension. In units of $\\hbar\\omega_r$, with $\\omega_r = \\hbar k^2/2M$, a state of momentum $(m + q)\\hbar k$ has energy $(m + q)^2$, and the light couples $m$ to $m \\pm 2$ with strength $\\Omega/2$. The atom starts at $m = -n$ and is wanted at $m = +n$. All orders that could matter are kept, and the equations are integrated through the pulse for every velocity in the cloud. For a mirror on $\\pm n\\hbar k$ the two beams have the same frequency; to kick an atom that starts at rest they differ by $4n\\omega_r$."],
    ["Conventions", "Ω is the two-photon Rabi frequency $\\Omega_1\\Omega_2/2\\Delta$, so the lattice is $\\hbar\\Omega \\cos 2kz$ deep to either side, as in Müller, Chiow and Chu, Physical Review A 77, 023609 (2008). For the first order a long pulse is a mirror when $\\int\\Omega\\,dt = \\pi$. The duration is the full width at half maximum of Ω, which is also that of the light's intensity when both beams are switched together. $k$ is the light's wavenumber times the sine of half the angle between the beams."],
    ["From laser to lattice", "The beams have equal power and are Gaussian, and the atom sits at their centre. Ω adds up over the $2^3S_1 \\to 2^3P$ lines of the isotope, each with its own strength and detuning; the frequencies are measured ones (arXiv:1201.1362). Helium-4 can be taken in one spin state, with light polarised along the magnetic field or across it. Helium-3 is in $F = 3/2$, averaged over its spin states (strengths from arXiv:physics/0203040)."],
    ["Where it stops being right", "Interactions between atoms, gravity during the pulse, uneven or badly overlapped beams and laser noise are left out. So a real mirror does worse than this number. Close to a line, or for light strong enough to fill the excited state, use something else. Helium-3 in a single spin state will differ from its average."],
    ["Checks", "The integration agrees with a separate calculation to ten digits. The best mirror for a cloud of given width matches the curves for orders 1 to 4 in Szigeti and others, New Journal of Physics 14, 023009 (2012), within what can be read off their figure."],
  ],
});

/** Where things go on the stage. */
function plan(w, h, buttons) {
  const small = w < 620;
  const room = buttons && w < 600 ? buttons + 52 : buttons; // on a phone they take two rows
  const stacked = w < 1.25 * h;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const [top, bottom] = [30, h - 34 - room];
  const mid = stacked ? top + (bottom - top) * 0.47 : bottom;
  const across = w - 2 * gutter;
  const left = { x0: gutter + 40, x1: stacked ? w - gutter - 74 : gutter + across * 0.54 - 84, y0: top, y1: mid };
  const right = { x0: stacked ? gutter + 40 : gutter + across * 0.54 + 48, x1: w - gutter - 8, y0: stacked ? mid + 62 : top, y1: bottom };
  return { left, right };
}
function onMap({ x, y }, { w, h, room }) {
  const { right: m } = plan(w, h, room);
  return x >= m.x0 && x <= m.x1 && y >= m.y0 && y <= m.y1;
}
/** Where the pulse in use is on the map. */
function crossOf({ frame, params: p, w, h, room }) {
  const { right: m } = plan(w, h, room);
  return { x: m.x0 + (p.duration / frame.map.long) * (m.x1 - m.x0), y: m.y1 - (frame.kHz / frame.map.strong) * (m.y1 - m.y0) };
}
/** A press on the map: the pulse of that duration and strength. */
function pick({ x, y }, { frame, params: p, w, h, room }, view, held = false) {
  const { right: m } = plan(w, h, room);
  const [u, v] = [(x - m.x0) / (m.x1 - m.x0), (m.y1 - y) / (m.y1 - m.y0)];
  if (!held && !(u >= 0 && u <= 1 && v >= 0 && v <= 1)) return false;
  const inside = (s) => Math.min(Math.max(s, 0.02), 1);
  view.set({ duration: least(inside(u) * frame.map.long, 3), ...set(p, inside(v) * frame.map.strong) });
}

const momentum = (m) => `${signed(m, 0)}ħk:`;
function ticks(top) {
  const step = [0.1, 0.2, 0.25, 0.5, 1, 2, 2.5, 5, 10, 20, 25, 50, 100, 200, 250, 500].find((s) => top / s <= 5.01);
  return Array.from({ length: Math.floor(top / step + 1e-9) + 1 }, (_, i) => +(i * step).toFixed(4));
}

function draw(c, { frame: f, params: p, t, w, h, theme, keep, room }) {
  const { left: a, right: b } = plan(w, h, room);
  c.font = `13px ${SANS}`;

  // Every order's share through the pulse, over the pulse itself.
  const x = (s) => a.x0 + s * (a.x1 - a.x0);
  const y = (v) => a.y1 - v * (a.y1 - a.y0);
  c.beginPath();
  c.moveTo(x(0), a.y1);
  f.shape.forEach((v, i) => c.lineTo(x(i / TIMES), y(0.96 * v)));
  c.lineTo(x(1), a.y1);
  c.closePath();
  c.fillStyle = theme.line;
  c.globalAlpha = 0.6;
  c.fill();
  c.globalAlpha = 1;
  c.textBaseline = "middle";
  c.textAlign = "right";
  for (const v of [0, 0.5, 1]) {
    polyline(c, [[x(0), y(v)], [x(1), y(v)]], v === 0 ? theme.rule : theme.line, 1);
    c.fillStyle = theme.soft;
    c.fillText(`${100 * v}%`, a.x0 - 8, y(v));
  }
  c.textAlign = "center";
  const half = f.end / 2;
  for (const v of ticks(half * 0.98)) for (const s of v ? [-1, 1] : [1]) if (a.x1 - a.x0 > 260 || v === 0 || v === ticks(half * 0.98).at(-1)) c.fillText(signed(s * v, v % 1 ? 1 : 0), x(0.5 + (s * v) / f.end), a.y1 + 14);
  c.textBaseline = "alphabetic";
  c.textAlign = "left";
  c.fillText(a.x1 - a.x0 > 240 ? "Share in each momentum state, against time in µs" : "Share of atoms, against µs", a.x0, a.y0 - 12);
  const names = [];
  for (const [m, line] of [...f.lines].sort((p, q) => q[1].at(-1) - p[1].at(-1))) {
    const goal = m === 2 * p.order;
    const style = goal ? theme.strong : m === 0 ? theme.soft : theme.bar;
    polyline(c, line.slice(0, TIMES + 1).map((v, i) => [x(i / TIMES), y(v)]), style, goal ? 2.5 : 1.75, goal || m === 0 ? [] : [2 + 3 * (Math.abs(m / 2) % 3), 4]);
    if (goal || m === 0 || line.at(-1) > 0.005) names.push({ text: `${momentum(m)} ${percent(line.at(-1))}`, y: y(line.at(-1)), style: goal ? theme.ink : theme.soft });
  }
  // Names at the ends of the lines, pushed apart, and only as many as there is room for.
  names.sort((p, q) => p.y - q.y).forEach((it, i) => { if (i) it.y = Math.max(it.y, names[i - 1].y + 16); });
  for (let i = names.length - 1, low = a.y1 + 2; i >= 0; i--, low -= 16) names[i].y = Math.min(names[i].y, low);
  c.textBaseline = "middle";
  for (const it of names) {
    c.fillStyle = it.style;
    if (it.y > a.y0 - 8) c.fillText(it.text, a.x1 + 8, it.y);
  }
  const now = Math.min(t / f.end, 1);
  polyline(c, [[x(now), a.y0], [x(now), a.y1]], theme.rule, 1);
  for (const [m, line] of f.lines) {
    const i = Math.min(Math.floor(now * TIMES), TIMES - 1);
    disc(c, x(now), y(line[i] + (now * TIMES - i) * (line[i + 1] - line[i])), m === 2 * p.order ? 4 : 3, m === 2 * p.order ? theme.strong : theme.soft);
  }

  // The map.
  const { map } = f;
  pixels(c, {
    width: map.width, height: map.height, at: [b.x0, b.y0, b.x1 - b.x0, b.y1 - b.y0], keep, key: `${map.key}${theme.name}`,
    fill: (out) => {
      for (let r = 0, q = 0; r < map.height; r++) {
        for (let i = (map.height - 1 - r) * map.width, k = 0; k < map.width; k++, i++, q += 4) {
          const v = map.data[i];
          for (let j = 0; j < 3; j++) out[q + j] = theme.tone(j, (theme.light ? 0.8 * v : 12 + 0.95 * v) / 255);
          out[q + 3] = 255;
        }
      }
    },
  });
  polyline(c, [[b.x0, b.y0], [b.x0, b.y1], [b.x1, b.y1]], theme.rule, 1);
  c.fillStyle = theme.soft;
  c.textAlign = "center";
  const [u, v] = [(s) => b.x0 + (s / map.long) * (b.x1 - b.x0), (s) => b.y1 - (s / map.strong) * (b.y1 - b.y0)];
  for (const s of ticks(map.long)) c.fillText(String(s), u(s), b.y1 + 14);
  c.textAlign = "right";
  for (const s of ticks(map.strong)) c.fillText(String(s), b.x0 - 8, v(s));
  c.textBaseline = "alphabetic";
  c.textAlign = "left";
  c.fillText(b.x1 - b.x0 > 330 ? "Share transferred. Across: duration, µs. Up: Ω/2π, kHz" : "Up: Ω/2π in kHz. Across: µs", b.x0, b.y0 - 12);
  const [cx, cy] = [u(p.duration), v(f.kHz)];
  for (const [style, width] of [[theme.paper, 6], [theme.strong, 2]]) {
    polyline(c, [[cx - 11, cy], [cx + 11, cy]], style, width);
    polyline(c, [[cx, cy - 11], [cx, cy + 11]], style, width);
  }
}

function chart(c, { frame: { profile, reach }, params: { spread }, w, h, theme }) {
  const base = h - 18;
  const [x, y] = [(v) => 6 + ((v / reach + 1) / 2) * (w - 12), (v) => base - v * (base - 6)];
  if (spread > 0) {
    c.beginPath();
    const wide = Math.min(4 * spread, reach);
    c.moveTo(x(-wide), base);
    for (let i = 0; i <= 60; i++) {
      const v = wide * (i / 30 - 1);
      c.lineTo(x(v), y(0.96 * Math.exp((-v * v) / (2 * spread * spread))));
    }
    c.lineTo(x(wide), base);
    c.closePath();
    c.fillStyle = theme.line;
    c.fill();
  } else polyline(c, [[x(0), base], [x(0), y(0.96)]], theme.line, 3);
  polyline(c, [[0, base], [w, base]], theme.rule, 1);
  polyline(c, profile.map(([v, p]) => [x(v), y(p)]), theme.strong, 2);
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textBaseline = "alphabetic";
  c.textAlign = "left";
  c.fillText(`−${reach}`, 4, h - 4);
  c.textAlign = "center";
  c.fillText("0", x(0), h - 4);
  c.textAlign = "right";
  c.fillText(`${reach} mm/s`, w - 4, h - 4);
}
