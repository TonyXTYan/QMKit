// Two Bragg resonances from one pulse of light, each with a phase of its own: what each does to a cloud of metastable helium, how much one
// disturbs the other, and what is left for a Bell test. After arXiv:2411.09284 and arXiv:2609.02009.

import { qm } from "./kit/qm.js";
import { detail } from "./bragg.js";
import { lattice } from "./parts/helium.js";
import { css, phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, percent, pixels, polyline, signed } from "./kit/draw.js";
import { gentle } from "./kit/gentle.js";
import { canvas } from "./kit/pictures.js";

const { PI } = Math;
const TAU = 2 * PI;
const STRONGEST = 500; // kHz, the most that Ω/2π can be here
export const MAP = { columns: 90, rows: 30 };
/**
 * For each shape: the pulse's width in the library's sense for a duration of 1; and, in Hz for a duration of 1 s, about how wide a resonance
 * is, how fine its detail and how close the ripples that strong light puts around it. The duration of a Gaussian and of a sine squared is the full width at half maximum of Ω, that of the others
 * their whole length.
 */
const SHAPES = {
  gaussian: { width: 1 / (2 * Math.sqrt(2 * Math.LN2)), wide: () => 0.6, fine: 0.05, ripple: 0.4 },
  sinc: { width: 1, wide: (zeros) => 1.6 * zeros, fine: 0.15, ripple: 1, brief: 0.5 },
  reburp: { width: 1, wide: () => 5.9, fine: 0.15, ripple: 1, brief: 0.2 },
  sine: { width: 2, wide: () => 0.65, fine: 0.05, ripple: 0.5 },
  square: { width: 1, wide: () => 0.8, fine: 0.06, ripple: 1 },
};
const whole = (shape) => shape !== "gaussian" && shape !== "sine";

/** Settings in the lab's units turned into the library's: ω_r for rates, 1/ω_r for times, ħk for momenta. */
export function scales(p) {
  const { k, recoil, rate } = lattice(p.atom, { angle: p.angle });
  const perKHz = (TAU * 1e3) / rate;
  // About the full width of a resonance, in ħk. A pulse too short to have one inside the next order's is no Bragg pulse: it is still followed,
  // but only over these velocities.
  const wide = Math.min(((1e3 / p.duration) * SHAPES[p.shape].wide(p.zeros) * perKHz) / 4, 1.5);
  return {
    recoil, rate, perKHz, k,
    perMicrosecond: 1e-6 * rate,
    speed: 1e3 * recoil, // mm/s in ħk
    shift: (p.separation * perKHz) / 4, // where the two resonances are, in ħk to either side
    lobes: p.shape === "square" || p.shape === "sinc", // whether much is left far from a resonance
    wide, fine: Math.min(((1e3 / p.duration) * SHAPES[p.shape].fine * perKHz) / 4, wide / 10),
    ripple: ((1e3 / p.duration) * SHAPES[p.shape].ripple * perKHz) / 4,
    // How far from a resonance light this strong still moves atoms, 3 in a hundred of them at the end of it. It counts for less in shapes whose
    // peak is brief.
    broad: p.rabi * perKHz * Math.max(p.balance, 1 - p.balance) * (SHAPES[p.shape].brief ?? 1),
    half: p.window / 2 / (1e3 * recoil),
  };
}
/** The light: A at ω₀ + ω_m with the phase φ₀ + φ_m, and B at ω₀ − ω_m with φ₀ − φ_m. Together, for equal shares, a cosine. */
function tonesOf(p) {
  const rate = p.separation * scales(p).perKHz;
  return [[p.balance, rate, PI * (p.phase + p.modulation)], [1 - p.balance, -rate, PI * (p.phase - p.modulation)]];
}
/**
 * The step, in 1/ω_r, for a pulse this strong and long, with tones this fast. The error of
 * the splitting grows as the length, the strength and the fourth power of step times energy. It is seldom more than 8e-8 of that, or 6e-7 for a
 * square pulse, whose sides are steep. A step may not take the phase between neighbours far round either, or it finds resonances of its own.
 */
function stepFor(strong, long, rate, good) {
  const reach = Math.sqrt(strong + 1) + 1;
  const phase = Math.min((good / (long * Math.max(strong, 0.1))) ** 0.25, 3);
  const step = phase / (4 * reach + 2 * rate);
  // The library shortens the step further for strong light, by a rule of its own, which `given` undoes.
  return { step, given: step * Math.max(1, strong / 40, (reach + rate / 2 + 1) / 10) };
}
/** The size and length of a pulse for the library, and the step for it. */
function sizes(p, rabi, good) {
  const s = scales(p);
  const [strong, width] = [rabi * s.perKHz, p.duration * s.perMicrosecond * SHAPES[p.shape].width];
  const long = width * (p.shape === "gaussian" ? 10 : 1);
  return { strong, width, long, ...stepFor(strong, long, 4 * s.shift, good / (p.shape === "square" ? 6e-7 : 8e-8)) };
}
/** The pulse with these settings. `flip` is the same light as atoms that start in the upper state see it, mirrored in space. */
export function pulseOf(p, { rabi = p.rabi, tones = tonesOf(p), flip = false, good = 1e-3 } = {}) {
  const { strong, width, given } = sizes(p, rabi, good);
  return qm.bragg.pulse({
    order: 1, shape: p.shape, zeros: p.zeros, step: given, rabi: strong, width,
    tones: flip ? tones.map(([share, rate, phase]) => [share, -rate, -phase]) : tones,
  });
}
const at = ({ orders, re, im }, m) => [re[orders.indexOf(m)], im[orders.indexOf(m)]];
const share = ([re, im]) => re * re + im * im;
/** a·b* */
const times = ([a, b], [c, d]) => [a * c + b * d, b * c - a * d];

/** What a pulse does at one velocity: its four amplitudes between the lower state and the upper, [to, from], and what goes to neither. */
export function matrix(p, q, change = {}) {
  const [up, down] = [pulseOf(p, change).amplitudes(q), pulseOf(p, { ...change, flip: true }).amplitudes(-q)];
  return { ll: at(up, -1), ul: at(up, 1), uu: at(down, -1), lu: at(down, 1) };
}
/** The phase that a pulse gives, the φ of a lattice cos(2kz − ωt − φ), as the one closest to `near`: half of it is all that atoms can tell. */
export function imprint({ ul, lu }, near) {
  const [re, im] = times(lu, ul);
  const phi = Math.atan2(im, re) / 2;
  return phi + PI * Math.round((near - phi) / PI);
}
/**
 * Velocities from `least` to `most`, in ħk, and their weights in an integral by Simpson's rule: close together at each of the `resonances`
 * inside, and further apart the further from one. `every` is the step there, in the finest details of a resonance. Around that, as far as the
 * light is strong enough to matter, they are evenly spaced with more than one in every `ripple`, so that the ripples cancel, or in every
 * `pixel` of a picture that shows them.
 */
function graded(resonances, least, most, { wide, fine, broad, ripple }, every, tail, pixel = Infinity) {
  const near = resonances.map((q) => [Math.max(q - 1.3 * wide, least), Math.min(q + 1.3 * wide, most)]).filter(([from, to]) => to > from).sort((u, v) => u[0] - v[0]);
  const [list, weights] = [[least], [0]];
  const piece = (from, to, parts) => {
    const h = (to - from) / parts;
    if (!(h > 1e-12)) return;
    weights[weights.length - 1] += h / 3;
    for (let i = 1; i <= parts; i++) {
      list.push(from + i * h);
      weights.push((h / 3) * (i === parts ? 1 : i % 2 ? 4 : 2));
    }
  };
  const even = (from, to) => {
    if (to - from < 10 * ripple) return piece(from, to, 2 * Math.ceil((to - from) / (0.4 * ripple))); // few enough to follow each
    const parts = Math.ceil((to - from) / Math.min(0.6 * ripple, Math.max(pixel / 1.5, 0.15 * ripple)));
    const h = (to - from) / parts;
    weights[weights.length - 1] += h / 2;
    for (let i = 1; i <= parts; i++) {
      list.push(from + i * h);
      weights.push(i === parts ? h / 2 : h);
    }
  };
  // From the edge of a resonance to some other place: the ripples, and then pieces that double in length.
  const away = (edge, to) => {
    const rippled = Math.min(broad - 1.3 * wide, Math.abs(edge - to));
    if (!(rippled > 1e-9)) return beyond(edge, to);
    const stop = edge + Math.sign(to - edge) * rippled;
    if (to > edge) even(edge, stop);
    beyond(stop, to);
    if (to < edge) even(stop, edge);
  };
  const beyond = (from, to) => {
    const ends = [from];
    for (let long = 1.3 * wide, u = Math.abs(from - to) - long; u > long / 2; u -= long *= 2) ends.push(to + Math.sign(from - to) * u);
    ends.push(to);
    if (from > to) ends.reverse();
    ends.slice(1).forEach((end, i) => piece(ends[i], end, tail));
  };
  let from = least;
  near.forEach(([start, to], i) => {
    const middle = i ? (from + start) / 2 : from;
    if (start > from) {
      if (i) away(from, middle);
      away(start, middle);
    }
    start = Math.max(start, from);
    piece(start, to, 2 * Math.max(Math.ceil((to - start) / 2 / Math.min(fine * every, broad > 10 * wide ? ripple / 5 : Infinity)), Math.max(tail / 2 - 1, 2)));
    from = Math.max(from, to);
  });
  away(from, most);
  return { list, weights };
}
/**
 * Where atoms in either of the two states are resonant with either tone: those that are meant, and those that take atoms on to the next
 * momentum, unless all are so wide that these need no more care than what is between.
 */
const resonances = (shift, wide) => [shift, -shift].flatMap((q) => (wide < 0.5 ? [q, q + 2, q - 2] : [q]));
/** The velocities counted around a resonance, in ħk: `a` for A, `b` for B, the n-th of both being of a pair, and their weights in a mean. */
export function windows(p, rough = false) {
  const s = scales(p);
  const { shift, half } = s;
  if (half === 0) return { a: [shift], b: [-shift], weights: [1] };
  const { list, weights } = graded(resonances(shift, s.wide), shift - half, shift + half, s, rough ? 6 : 3, rough || !s.lobes ? 6 : 12);
  return { a: list, b: list.map((q) => -q), weights: weights.map((w) => w / (2 * half)) };
}
const weigh = (weights, list) => weights.reduce((sum, w, i) => sum + w * list[i], 0);

/**
 * How far this pulse as a beam splitter lets E(φ_A, φ_B) of a Bell test swing: half of the way from its least to its most as φ₀ goes round.
 * It is for pairs of atoms in |p, p′⟩ + |q, q′⟩ with p′ as far on one side of the middle as p is on the other, and all else is taken to be
 * perfect. `a` and `b` are matrices at the velocities of the pairs, which have these weights.
 */
export function fringes(a, b, weights = a.map(() => 1 / a.length)) {
  const product = ([a1, b1], [a2, b2]) => [a1 * a2 - b1 * b2, a1 * b2 + b1 * a2];
  const sum = [0, 0, 0, 0, 0, 0];
  a.forEach((m, i) => {
    const n = b[i];
    // With the ports' signs, and then without them: the pairs that are found at all depend on the phase too, once light sends some elsewhere.
    [-1, 1].forEach((sign, j) => {
      const [[x, y], both] = [m, n].map((v) => {
        const [[a1, b1], [a2, b2]] = [times(v.ll, v.lu), times(v.ul, v.uu)];
        return [a1 + sign * a2, b1 + sign * b2];
      });
      const even = ((share(m.ll) + sign * share(m.ul)) * (share(n.ll) + sign * share(n.ul)) + (share(m.lu) + sign * share(m.uu)) * (share(n.lu) + sign * share(n.uu))) / 2;
      [...product([x, y], both), even].forEach((v, k) => { sum[3 * j + k] += weights[i] * v; });
    });
  });
  const [x, y, even, u, v, all] = sum;
  let [low, high] = [Infinity, -Infinity];
  for (let i = 0; i < 180; i++) {
    const [c, s] = [Math.cos((TAU * i) / 180), Math.sin((TAU * i) / 180)];
    const found = all + u * c - v * s;
    const E = found > 1e-12 ? (even + x * c - y * s) / found : 0;
    [low, high] = [Math.min(low, E), Math.max(high, E)];
  }
  return (high - low) / 2;
}

// --- finding a pulse ---------------------------------------------------------------------------------------------------------------
/**
 * The Rabi frequency in kHz of the weakest pulse that turns over the most atoms in the windows, or as many as it leaves. The resonance with more
 * light counts. Atoms too fast for a pulse as long as this could be moved only by light so strong that it takes those on resonance to and fro
 * many times, which is no mirror. So with windows much wider than the resonance a mirror is one for the atoms near its middle, and a splitter
 * that cannot be found for all is found for those.
 */
export function solve(p, goal = "mirror") {
  const { weights, [p.balance >= 0.5 ? "a" : "b"]: list } = windows({ ...p, rabi: 0 }, true); // the light sought is weak
  const f = (rabi) => {
    const pulse = pulseOf(p, { rabi });
    const all = list.map((q) => pulse.amplitudes(q));
    const go = weigh(weights, all.map((it) => share(at(it, 1))));
    return goal === "mirror" ? go : go - weigh(weights, all.map((it) => share(at(it, -1))));
  };
  const unit = pulseOf(p, { rabi: 1 });
  const first = PI / (unit.area * Math.max(p.balance, 1 - p.balance)); // alone, and on resonance
  // Up to nearly twice that, and on for as long as there is more to come: two tones on one velocity can work against each other.
  const [places, v] = [[0], [f(0)]];
  for (let i = 0, by = (1.8 * first) / 30; places[i] < STRONGEST; i++) {
    if (i >= 30) {
      if (v[i] < Math.max(...v) || (goal !== "mirror" && v[i] >= 0)) break;
      by *= 1.1;
    }
    places.push(Math.min(places[i] + by, STRONGEST));
    v.push(f(places[i + 1]));
  }
  const looks = places.length - 1;
  if (goal !== "mirror") {
    const i = v.findIndex((y) => y >= 0);
    if (i > 0) {
      let [a, b] = [places[i - 1], places[i]];
      for (let j = 0; j < 14; j++) f((a + b) / 2) >= 0 ? (b = (a + b) / 2) : (a = (a + b) / 2);
      return (a + b) / 2;
    }
    const { wide, half, speed } = scales(p);
    return wide < 2 * half ? solve({ ...p, window: 0.99 * wide * speed }, goal) : solve(p);
  }
  const best = Math.max(...v);
  const i = v.findIndex((y, j) => j > 0 && y >= v[j - 1] && y >= (v[j + 1] ?? -1) && y > 0.5 * best);
  let [a, b] = [places[Math.max((i < 0 ? looks : i) - 1, 0)], places[Math.min((i < 0 ? looks : i) + 1, looks)]];
  const g = (Math.sqrt(5) - 1) / 2; // golden section
  let [x, y] = [b - g * (b - a), a + g * (b - a)];
  let [fx, fy] = [f(x), f(y)];
  for (let j = 0; j < 10; j++) {
    if (fx > fy) {
      [b, y, fy] = [y, x, fx];
      fx = f((x = b - g * (b - a)));
    } else {
      [a, x, fx] = [x, y, fy];
      fy = f((y = a + g * (b - a)));
    }
  }
  return (a + b) / 2;
}
const least = (v, places = 4) => +v.toPrecision(places);

// --- the simulation ----------------------------------------------------------------------------------------------------------------
/** Rounds up to a scale's end that reads well. */
const nice = (v) => {
  const ten = 10 ** Math.floor(Math.log10(v));
  return [1, 1.5, 2, 3, 4, 5, 6, 8, 10].find((n) => n * ten >= v * (1 - 1e-9)) * ten;
};
/** Velocities worth a look: some everywhere, and more around each resonance. */
function places(reach, middles, { wide, fine }) {
  const apart = reach / 60 > fine; // then most velocities see nothing
  const even = 60;
  const list = Array.from({ length: even + 1 }, (_, i) => reach * ((2 * i) / even - 1));
  const step = 2 * fine;
  const close = Math.ceil((0.9 * wide) / step);
  if (apart) for (const m of middles) for (let i = -close; i <= close; i++) list.push(m + i * step);
  return [...new Set(list.filter((q) => Math.abs(q) <= reach))].sort((a, b) => a - b);
}

/**
 * The share of the time followed that is worth showing: of a Gaussian's 5 widths to either side 3, or more where the light is so strong that it
 * still turns atoms out there.
 */
function shown(p) {
  if (p.shape !== "gaussian") return 1;
  const { strong, width } = sizes(p, p.rabi, 1);
  let far = 3;
  while (far < 5 && (strong * width * Math.exp((-far * far) / 2)) / far > 0.02) far += 0.1;
  return Math.min(far / 5, 1);
}

export class Superposed {
  t = 0; // µs since the start of the pulse
  constructor(params) {
    this.set(params);
  }
  set(p) {
    const done = this.end ? this.t / this.end : 0;
    const s = scales(p);
    const pulse = pulseOf(p);
    Object.assign(this, { p, s, pulse });
    this.span = shown(p) * pulse.end;
    this.end = (2 * this.span) / s.perMicrosecond;
    this.t = done * this.end;
    this.#light();
    this.#map();
    this.#profile();
    this.#ports();
    this.#dial();
    return true;
  }
  /** Ω(t) as a share of its envelope's peak, along φ₀, which is all of it when the shares are equal, and its size. */
  #light() {
    const { p, pulse, span, end } = this;
    // So many turns of the cosine that no line can show them are drawn as the band that they fill.
    const turns = 1e-3 * p.separation * end;
    this.band = turns > 60;
    const n = this.band ? 480 : Math.max(480, 24 * Math.ceil(turns));
    const t = Array.from({ length: n + 1 }, (_, i) => span * ((2 * i) / n - 1));
    const { re, im } = pulse.drive(t);
    const [c, s] = [Math.cos(PI * p.phase), -Math.sin(PI * p.phase)];
    this.wave = Array.from(re, (x, i) => (x * c + im[i] * s) / pulse.rabi);
    this.size = Array.from(re, (x, i) => Math.hypot(x, im[i]) / pulse.rabi);
    this.envelope = Array.from(pulse.envelope(t), (v) => v / pulse.rabi);
  }
  /** The share transferred at every velocity, through the pulse. */
  #profile() {
    const { s, pulse, span } = this;
    const q = places(this.map.reach / s.speed, resonances(s.shift, s.wide), s);
    // Moments kept of the pulse: 16 for each time that the light takes atoms to and fro, or that the two tones come round to each other. Where
    // that is too many, what is between two of them is not known, and only the moments themselves are shown.
    const want = Math.max(60, Math.ceil((16 * (pulse.rabi + 8 * s.shift) * span) / PI));
    const n = Math.min(want, 360);
    this.smooth = n === want;
    const when = Array.from({ length: n + 1 }, (_, i) => span * ((2 * i) / n - 1));
    when.push(pulse.end); // what comes out, a little after the last moment shown
    const at = (v) => {
      const { orders, rows } = pulse.trace(when, v);
      const into = orders.indexOf(1);
      return { v, row: Float32Array.from(rows, (row) => row[into]) };
    };
    // Between two velocities the curve is a line. One is put between them wherever the line would miss it, until they are closer than a picture
    // can show, or too many for a pulse that takes long to follow. Not halfway, or a regular ripple could hide.
    const close = this.map.reach / s.speed / 300;
    const most = this.map.work > 1000 ? 300 : 900;
    const all = q.map(at);
    let next = all.slice(1).map((b, i) => [all[i], b]);
    let later = []; // where the line misses only the curve at some moment within the pulse
    while (all.length < most && (next.length || later.length)) {
      const last = next.length > 0;
      const now = last ? next : later;
      if (last) next = [];
      else later = [];
      for (const [a, b] of now) {
        if (b.v - a.v < 1.6 * close) continue;
        if (all.length >= most) {
          (last ? next : later).push([a, b]);
          break;
        }
        const c = at(a.v + 0.42 * (b.v - a.v));
        all.push(c);
        const miss = (i) => Math.abs(c.row[i] - a.row[i] - 0.42 * (b.row[i] - a.row[i]));
        if (miss(n + 1) > 0.015) next.push([a, c], [c, b]);
        else if (c.row.some((_, i) => miss(i) > 0.03)) later.push([a, c], [c, b]);
      }
    }
    const done = (list) => !list.some(([a, b]) => b.v - a.v >= 1.6 * close);
    this.fine = done(next); // of what comes out
    this.within = this.fine && done(later); // and of every moment before
    all.sort((a, b) => a.v - b.v);
    this.speeds = all.map(({ v }) => v * s.speed);
    this.grown = all.map(({ row }) => row);
    this.profile = this.grown.map((row) => row[n + 1]);
    // Each resonance's highest point, by a parabola through the three around it, and its width at half of that.
    this.peaks = [1, -1].map((side) => {
      const mine = this.profile.map((v, i) => [this.speeds[i], v]).filter(([v]) => side * v >= 0);
      const top = mine.reduce((m, it, i) => (it[1] > mine[m][1] ? i : m), 0);
      const cross = (by) => {
        if (!(mine[top][1] > 0)) return null;
        for (let i = top; mine[i + by]; i += by) {
          const [[u, a], [v, b]] = [mine[i], mine[i + by]];
          if (b <= mine[top][1] / 2) return u + ((v - u) * (a - mine[top][1] / 2)) / (a - b);
        }
        return null;
      };
      const [low, high] = [cross(-1), cross(1)];
      let [place, value] = mine[top];
      if (mine[top - 1] && mine[top + 1]) {
        const [[x0, y0], [x1, y1], [x2, y2]] = [mine[top - 1], mine[top], mine[top + 1]];
        const [d0, d1] = [(y1 - y0) / (x1 - x0), (y2 - y1) / (x2 - x1)];
        if (d0 > d1) {
          place = (x0 + x1) / 2 + (d0 * (x2 - x0)) / 2 / (d0 - d1);
          value = y1 + ((d0 - d1) * (place - x1) ** 2) / (x2 - x0); // the top of the parabola through the three
        }
      }
      return { place, value, width: low === null || high === null ? null : high - low };
    });
  }
  /** What each window gets, by both resonances together and by the wrong one alone. */
  #ports() {
    const { p } = this;
    const { a, b, weights } = windows(p);
    const both = [a, b];
    const tones = tonesOf(p);
    const all = both.map((list) => list.map((q) => matrix(p, q)));
    this.sides = all.map((list, i) => {
      const asked = PI * (p.phase + (i ? -1 : 1) * p.modulation);
      const moved = list.map((m) => share(m.ul));
      // Phases that differ by π are one to atoms. So the mean is found on the circle first, and each phase taken as the one closest to it.
      const turn = list.reduce(([x, y], m, j) => { const [re, im] = times(m.lu, m.ul); return [x + weights[j] * re, y + weights[j] * im]; }, [0, 0]);
      const centre = imprint({ ul: [1, 0], lu: turn }, asked);
      const phases = list.map((m) => imprint(m, centre) - asked);
      const go = weigh(weights, moved);
      const stay = weigh(weights, list.map((m) => share(m.ll)));
      // A phase counts as much as the atoms that it is given to.
      const over = (v) => (go > 1e-9 ? weigh(weights, v.map((x, j) => x * moved[j])) / go : 0);
      const middle = over(phases);
      const other = pulseOf(p, { tones: [tones[1 - i]] });
      return {
        go, stay, lost: 1 - go - stay, asked, off: middle, spread: Math.sqrt(over(phases.map((v) => (v - middle) ** 2))),
        wrong: weigh(weights, both[i].map((q) => other.transfer(q))),
        phases: phases.map((v, j) => [both[i][j] * this.s.speed, asked + v]).filter((_, j) => moved[j] > 0.01),
      };
    });
    this.visibility = fringes(...all, weights);
  }
  /** The phases that A and B get as φ_m goes round, at the middle of each resonance. */
  #dial() {
    const { p, s } = this;
    this.dial = Array.from({ length: 13 }, (_, i) => {
      const modulation = i / 6 - 1;
      return [modulation, ...[1, -1].map((side) => {
        const it = { ...p, phase: 0, modulation };
        return imprint(matrix(it, side * s.shift), side * PI * modulation) / PI;
      })];
    });
  }
  /** The share transferred at every velocity, for every ω_m. It is worked out again only where it would change. */
  #map() {
    const { p, s } = this;
    const wide = (4 * s.wide) / s.perKHz; // of a resonance, in kHz
    const [old, want] = [this.map?.most, Math.max(p.separation, 1.5 * wide)];
    const most = old && want <= 0.95 * old && want > 0.3 * old ? old : nice(1.6 * want);
    const reach = Math.max((most * s.perKHz) / 4 + 1.2 * s.wide, s.shift + 1.2 * s.half);
    const key = JSON.stringify([p.atom, p.angle, p.shape, p.shape === "sinc" ? p.zeros : 0, p.duration, p.rabi, p.balance, p.modulation, p.detail, most, reach]);
    if (this.map?.key === key) return;
    const good = 0.03; // for a picture
    const { long, step } = sizes(p, p.rabi, good);
    // What a velocity costs. The dearer, the fewer of them, and of rows.
    const work = (long / step) * (p.shape === "sinc" || p.shape === "reburp" ? 1.5 : 1);
    const finer = p.detail === "fine" ? 2 : 1;
    const columns = finer * MAP.columns;
    const rows = (finer * MAP.rows) / (work > 5000 ? 5 : work > 1000 ? 3 : work > 400 ? 2 : 1);
    const [every, tail] = work > 500 ? [3, s.lobes ? 4 : 2] : [2, s.lobes ? 8 : 4];
    const clear = Math.max(1.5 * wide, 1.8e3 / p.duration); // kHz
    const size = p.rabi * s.perKHz * Math.max(p.balance, 1 - p.balance);
    // Far apart, each resonance is what it would be alone. Then it is worked out once and moved. That takes light too weak to matter at the
    // other's velocity, which is 2·rate away, and at the next momentum up or down, where the other is resonant when the rate comes to 4.
    const beyond = reach + (most * s.perKHz) / 4;
    const { list: around } = graded(resonances(0, s.wide), -beyond, beyond, s, every, tail, reach / 45);
    const alone = [p.balance, 1 - p.balance].map((size, i) => {
      if (i && size === p.balance) return null;
      const one = pulseOf(p, { tones: [[size, 0, 0]], good });
      return around.map((q) => one.transfer(q));
    });
    alone[1] ??= alone[0];
    const data = new Float32Array(columns * rows);
    for (let r = 0; r < rows; r++) {
      const separation = (most * (r + 0.5)) / rows;
      const shift = (separation * s.perKHz) / 4;
      const [other, next] = [8 * shift, Math.abs(8 * shift - 8)];
      const row = data.subarray(r * columns, (r + 1) * columns);
      if (separation > clear && size < 0.2 * Math.min(other, next) && next > 12 * s.wide) [shift, -shift].forEach((q, i) => smear(around.map((u, j) => [q + u, alone[i][j]]), row, reach));
      else {
        const both = pulseOf({ ...p, separation }, { good });
        smear(graded(resonances(shift, s.wide), -reach, reach, s, every, tail, reach / 45).list.map((q) => [q, both.transfer(q)]), row, reach);
      }
    }
    this.map = { key, work, most, reach: reach * s.speed, columns, rows, data };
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
    const { p, s, t, end, pulse, band, wave, size, envelope, speeds, grown, profile, peaks, sides, visibility, dial, map } = this;
    const last = grown[0].length - 2;
    const now = (Math.min(Math.max(t / end, 0), 1)) * last;
    const by = this.smooth ? now % 1 : 0;
    const i = Math.min(this.smooth ? Math.floor(now) : Math.round(now), last);
    const data = map.data.slice();
    return {
      t, end, band, wave, size, envelope, speeds, profile, peaks, sides, visibility, dial,
      live: grown.map((row) => (by ? row[i] + by * (row[i + 1] - row[i]) : row[i])),
      seen: ((i + by) / last) * end, // the moment that `live` is of
      fine: i === last ? this.fine : this.within,
      map: { ...map, data }, spare: [data],
      shift: s.shift * s.speed, half: p.window / 2, wide: s.wide * s.speed, apart: s.shift / s.wide,
      area: [p.balance, 1 - p.balance].map((v) => (v * pulse.area) / PI), unit: s.rate / (TAU * 1e3), recoil: s.speed,
      // Where the cosine stands when a pulse with a beginning begins.
      first: whole(p.shape) ? p.modulation - 2e-3 * p.separation * (p.duration / 2) : null,
    };
  }
}
/** Adds the mean of a line through some points over each of the pixels from −reach to reach. */
function smear(line, out, reach) {
  const wide = (2 * reach) / out.length;
  for (let i = 1; i < line.length; i++) {
    const [[a, u], [b, v]] = [line[i - 1], line[i]];
    const [from, to] = [Math.max((a + reach) / wide, 0), Math.min((b + reach) / wide, out.length)];
    const height = (x) => u + ((v - u) * (x * wide - reach - a)) / (b - a);
    for (let x = Math.floor(from); x < to; x++) {
      const [c, d] = [Math.max(x, from), Math.min(x + 1, to)];
      if (d > c) out[x] += ((height(c) + height(d)) / 2) * (d - c);
    }
  }
}

/** The waveform for a generator, as text: µs from the start, |Ω|/2π in kHz, its phase in radians, and the part along φ₀ in kHz. */
export function waveform(p, { samples = 0 } = {}) {
  const [s, pulse] = [scales(p), pulseOf(p)];
  const span = pulse.end; // all that is followed, which for a Gaussian is more than is drawn
  samples ||= 1 + Math.max(2000, 20 * Math.ceil((1e-3 * p.separation * 2 * span) / s.perMicrosecond)); // 20 in every cycle at least
  const t = Array.from({ length: samples }, (_, i) => span * ((2 * i) / (samples - 1) - 1));
  const { re, im } = pulse.drive(t);
  const [c, d] = [Math.cos(PI * p.phase), -Math.sin(PI * p.phase)];
  const rows = t.map((v, i) => [(v + span) / s.perMicrosecond, Math.hypot(re[i], im[i]) / s.perKHz, Math.atan2(-im[i], re[i]), (re[i] * c + im[i] * d) / s.perKHz]);
  return `time_us,rabi_kHz,phase_rad,along_phi0_kHz\n${rows.map((row) => row.map((v) => +v.toPrecision(7)).join(",")).join("\n")}\n`;
}

// --- on the page ---------------------------------------------------------------------------------------------------------------------
const near3 = (v) => String(least(v, 3));
const turns = (v) => `$${signed(v, 2)}\\pi$`; // a phase given in π
const typed = { exact: true };
const long = { exact: true, log: true };

export default define({
  name: "superposed-bragg",
  title: "Superposed Bragg pulses",
  tab: "Superposed Bragg pulses",
  kind: "utilities",
  line: "Address two velocities with one pulse of light, and give each its own phase.",
  thumb: { from: 0, to: (_, end) => end, params: { separation: 21, modulation: 0.25 }, hold: 1.2, width: 520 },
  params: {
    atom: choice("Atom", [["he4", "Helium-4"], ["he3", "Helium-3"]], "he4"),
    shape: choice("Shape of the pulse", [["gaussian", "Gaussian"], ["sinc", "Sinc"], ["reburp", "Reburp"], ["sine", "Sine squared"], ["square", "Square"]], "gaussian"),
    angle: range("Angle between the beams", [10, 180, 1], 90, { text: (v) => `${near3(v)}°`, unit: "°", ...typed }),
    duration: range((p) => (whole(p.shape) ? "Duration, from start to end" : "Duration, full width at half maximum of the envelope"), [5, 2000, 0.1], 44.3, { text: (v) => `${near3(v)} µs`, unit: "µs", ...long }),
    zeros: range("Zeros of the sinc on each side", [1, 8, 0.01], 3, { text: near3, when: (p) => p.shape === "sinc", ...typed }),
    rabi: range("Peak of $\\Omega/2\\pi$, both resonances together", [0.05, STRONGEST, 0.01], 21.1, { text: (v) => `${near3(v)} kHz`, unit: "kHz", ...long }),
    separation: range("Modulation frequency $\\omega_m/2\\pi$", [0, 100, 0.1], 21, { text: (v) => `${near3(v)} kHz`, unit: "kHz", ...typed }),
    modulation: range("Modulation phase $\\varphi_m$", [-1, 1, 0.01], 0.25, { text: turns, unit: "π", ...typed }),
    phase: range("Laser phase φ₀", [-1, 1, 0.01], 0, { text: turns, unit: "π", ...typed }),
    balance: range("Share of the light for A", [0, 1, 0.01], 0.5, { text: (v) => `${Math.round(100 * v)}%` }),
    window: range("Velocities counted around each resonance, full width", [0, 20, 0.1], 10, { text: (v) => `${near3(v)} mm/s`, unit: "mm/s", ...typed }),
    detail,
  },
  presets: {
    "Bell test in a halo": { atom: "he4", shape: "gaussian", angle: 90, duration: 44.3, rabi: 21.1, separation: 21, modulation: 0.25, phase: 0, balance: 0.5, window: 10 },
    "Sinc splitter": { atom: "he4", shape: "sinc", angle: 31, duration: 1000, zeros: 3.76, rabi: 3.8, separation: 5, modulation: 0.25, phase: 0, balance: 0.5, window: 8 },
    "Reburp mirror": { atom: "he4", shape: "reburp", angle: 31, duration: 1827, rabi: 6.9, separation: 5, modulation: 0, phase: 0, balance: 0.5, window: 2 },
    "Too close": { atom: "he4", shape: "gaussian", angle: 90, duration: 44.3, rabi: 21, separation: 9, modulation: 0.25, phase: 0, balance: 0.5, window: 5 },
  },
  clock: { unit: "µs", pace: (_, run) => run.end / 4, rest: null },
  still: (p) => (p.shape === "gaussian" ? 10 * shown(p) * SHAPES.gaussian.width : SHAPES[p.shape].width) * p.duration,
  heavy: true,
  shape: "tall",
  again: { act: "rewind", play: true },
  buttons: [
    { label: "Mirror", set: (p) => ({ rabi: least(solve(p, "mirror")) }) },
    { label: "Beam splitter", set: (p) => ({ rabi: least(solve(p, "splitter")) }) },
  ],
  tools: (view, parent) => {
    const save = Object.assign(document.createElement("button"), { type: "button", textContent: "Save the waveform (CSV)" });
    save.addEventListener("click", () => {
      const link = Object.assign(document.createElement("a"), { href: URL.createObjectURL(new Blob([waveform(view.params)], { type: "text/csv" })), download: "bragg-waveform.csv" });
      link.click();
      setTimeout(() => URL.revokeObjectURL(link.href), 1000);
    });
    parent.append(save);
  },
  simulate: (p) => new Superposed(p),
  readings: ({ sides: [a, b], visibility, peaks, shift, recoil, unit }) => ({
    transferredA: a.go, transferredB: b.go, lostA: a.lost, lostB: b.lost, phaseA: a.asked + a.off, phaseB: b.asked + b.off, spreadA: a.spread, spreadB: b.spread,
    wrongA: a.wrong, wrongB: b.wrong, visibility, peakA: peaks[0].place, peakB: peaks[1].place, widthA: peaks[0].width, widthB: peaks[1].width, shift, recoil, recoilRate: unit,
  }),

  pictures: {
    stage: canvas(draw, {
      hint: "Press the map for another modulation.",
      label: "On the left, the light through the pulse, and the phases of A and B for every modulation phase. On the right, the share transferred against velocity, over the same for every modulation frequency.",
      hand: gentle({
        down: (point, state, view) => pick(point, state, view),
        move: (point, state, view) => pick(point, state, view, true),
        key: (name, { params: p }, view) => {
          const by = { ArrowLeft: { modulation: p.modulation - 0.02 }, ArrowRight: { modulation: p.modulation + 0.02 }, ArrowDown: { separation: p.separation - 0.5 }, ArrowUp: { separation: p.separation + 0.5 } }[name];
          if (!by) return false;
          view.set(Object.fromEntries(Object.entries(by).map(([k, v]) => [k, +v.toFixed(3)])));
        },
      }, { takes: (at, state) => partAt(at, state) !== null, near: nearMark }),
    }),
    chart: canvas(chart, { label: "Phase given to A and to B across the velocities counted, less the phase asked for" }),
  },

  words: [
    "One pulse, made of two that differ in frequency by $2\\omega_m$. Atoms move, so each frequency finds its own velocity along the lattice: A on one side of the middle and B as far on the other. For equal shares that is one pulse whose strength follows $\\cos(\\omega_m t + \\varphi_m)$.",
    STORY,
    "Moving $\\varphi_m$ turns the phases of A and B in opposite directions, and φ₀ turns both together. So the two can be set apart, as a Bell test needs. Mirror and Beam splitter keep the duration and find the weakest light that does it, for the atoms that a pulse this long can reach. Press on the map for another $\\omega_m$. Where the picture is wide enough for a dial of the phases, a press on that sets $\\varphi_m$.",
  ],
  tell: (f, p) => {
    const [a, b] = f.sides;
    const [go, wrong] = [(a.go + b.go) / 2, Math.max(a.wrong, b.wrong)];
    const off = Math.max(Math.abs(a.off), Math.abs(b.off)) / PI;
    const narrow = f.peaks.some(({ width }) => width !== null && p.window > 1.1 * width);
    const even = Math.abs(a.go - b.go) < 0.08;
    const phase = ({ asked, off: by, spread }) => `${turns(asked / PI)} asked, ${signed((asked + by) / PI, 3)}π given${p.window ? `, ±${(spread / PI).toFixed(3)}π` : ""}`;
    return {
      story: p.separation === 0
        ? "With no modulation there is one resonance, and one phase for everything on it."
        : f.apart < 0.6 || wrong > 0.1
        ? "The two resonances overlap. Atoms feel both, so the phases of A and B can no longer be set apart. A longer pulse or a higher ω_m separates them."
        : Math.max(a.lost, b.lost) > 0.03
        ? `The light is strong enough to reach other momenta, which take ${percent(Math.max(a.lost, b.lost))} of the atoms. A longer, weaker pulse would leave them empty.`
        : off > 0.02
        ? `Each resonance still feels the other's light: the phases come out up to ${off.toFixed(3)}π from the ones asked for.`
        : even && go > 0.7 && f.peaks.every(({ value }) => value > 0.95)
        ? `Two mirrors at once, each with its own phase.${go < 0.93 ? ` The middle of each turns over nearly every atom, and the mean over the velocities counted is ${percent(go)}.` : ""}`
        : narrow
        ? "The resonances are apart, but narrower than the velocities counted. A shorter pulse is wider, and a sinc or a reburp is flatter."
        : !even
        ? "Two pulses of different strength at once: A and B get different shares."
        : Math.abs(go - 0.5) < 0.08
        ? "Two beam splitters at once, each with its own phase: what a Bell test with pairs of atoms is measured with."
        : "Two resonances, clear of each other. This pulse is neither a mirror nor a beam splitter.",
      figure: [`${percent(a.go)}, ${percent(b.go)}`, "transferred in A and in B"],
      bar: { value: go, mark: null },
      key: "Phase given across the velocities counted, less the phase asked for. Solid: A. Dashed: B.",
      rows: [
        ["Phase of A", phase(a)],
        ["Phase of B", phase(b)],
        ["B's light alone, on A", percent(a.wrong)],
        ["A's light alone, on B", percent(b.wrong)],
        ["In other momenta", percent((a.lost + b.lost) / 2)],
        ["Bell fringes this pulse allows as a splitter", percent(f.visibility)],
        ["At the peaks", f.peaks.map(({ value }) => percent(value)).join(", ")],
        ["Resonances meant for", `±${f.shift.toFixed(1)} mm/s`],
        ["Found at", f.peaks.map(({ place }) => signed(place, 1, "+")).join(" and ") + " mm/s"],
        ["Width of each at half height", f.peaks.every(({ width }) => width !== null) ? `${near3((f.peaks[0].width + f.peaks[1].width) / 2)} mm/s` : null],
        ["Area $\\int\\Omega\\,dt$ of A and of B", f.area.map((v) => `$${v.toFixed(2)}\\pi$`).join(", ")],
        ["$\\varphi_m$ if the cosine starts with the pulse", f.first === null || p.separation === 0 ? null : turns(f.first - 2 * Math.round(f.first / 2))],
        ["Change of velocity", `${(2 * f.recoil).toFixed(1)} mm/s`],
        ["Recoil frequency $\\omega_r/2\\pi$", `${f.unit.toFixed(2)} kHz`],
      ],
    };
  },
  notes: [
    ["The model", "One atom in one dimension, with every momentum state that could matter. The light is $\\Omega(t)\\cdot[s\\cdot\\exp(-i(\\omega_m t + \\varphi_0 + \\varphi_m)) + (1 - s)\\cdot\\exp(-i(-\\omega_m t + \\varphi_0 - \\varphi_m))]$: two lattices that move apart, where $s$ is A's share. The equations are integrated through the pulse for every velocity. Nothing assumes that the resonances are separate, so what each does to the other is in the result."],
    ["Conventions", "Ω is the two-photon Rabi frequency $\\Omega_1\\Omega_2/2\\Delta$. As in both papers its peak is that of the whole pulse, so each of two equal resonances gets half, and a mirror needs an area $\\int\\Omega\\,dt$ of $2\\pi$. A is at $\\omega_0 + \\omega_m$, on the side the atoms are kicked to, with the phase $\\varphi_0 + \\varphi_m$ of a lattice $\\cos(2kz - \\omega t - \\varphi)$. Velocities are along the lattice, from the one that ω₀ alone would address. Phases count from the middle of the pulse. The peak of a reburp is 6.24 times the $\\Omega_M$ of its formula."],
    ["The phase given", "Half of the phase between the two ways across, up and down. It does not depend on where the phases of free flight are counted from. A pulse whose light reads the same backwards gives every velocity the same phase; a cosine with $\\varphi_m = 0$ does, and with another $\\varphi_m$ only when the resonances are far enough apart."],
    ["Bell fringes", "For a pair in $|p, p'\\rangle + |q, q'\\rangle$ the correlation is $E = -V \\cos(\\varphi_A + \\varphi_B)$. This is the $V$ that would be left if all else were perfect: each pair is followed through this pulse as the beam splitter, one atom in A and the other as far on the opposite side in B, and averaged over the velocities counted. $V$ is half of the swing of $E$ as φ₀ goes round. Losses to other pairs, the mirror pulse and the paths of the atoms come on top."],
    ["Shapes", "A sinc in time is close to a square in velocity, best for a beam splitter. For a mirror the reburp of nuclear magnetic resonance is flatter. Both change sign, which takes a step of π in the phase of the light besides its strength. The saved waveform has both."],
    ["Where it stops being right", "Interactions between atoms, gravity during the pulse, uneven beams, a servo's limited bandwidth and laser noise are left out. So a real pulse does worse. The page on Bragg pulses turns a laser's power into Ω, and has higher orders."],
    ["Checks", "Against the calculated curves in figures 2 and 3 of Leprince and others, arXiv:2411.09284, for square, sinc and reburp pulses; against the resonances and the phases measured there and in arXiv:2609.02009; and against a separate integration of the same equations."],
  ],
});

/** Where things go on the stage. */
function plan(w, h, buttons) {
  const small = w < 620;
  const room = buttons && w < 600 ? buttons + 52 : buttons; // on a phone they take two rows
  const stacked = w < 1.1 * h;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const [top, bottom] = [30, h - 32 - room];
  const axis = 40;
  if (stacked) {
    const [x0, x1, all] = [gutter + axis, w - gutter - 8, bottom - top - 2 * 46];
    const [a, b] = [top + 0.24 * all, top + 0.24 * all + 46];
    return { light: { x0, x1, y0: top, y1: a }, dial: null, line: { x0, x1, y0: b, y1: b + 0.38 * all }, map: { x0, x1, y0: b + 0.38 * all + 46, y1: bottom } };
  }
  const [x0, x3] = [gutter + axis, w - gutter - 8];
  const middle = x0 + (x3 - x0) * 0.42;
  const [y1, y2] = [top + (bottom - top) * 0.44, top + (bottom - top) * 0.44 + 50];
  const [z1, z2] = [top + (bottom - top) * 0.52, top + (bottom - top) * 0.52 + 50];
  return {
    light: { x0, x1: middle, y0: top, y1 }, dial: { x0, x1: middle, y0: y2, y1: bottom },
    line: { x0: middle + 64, x1: x3, y0: top, y1: z1 }, map: { x0: middle + 64, x1: x3, y0: z2, y1: bottom },
  };
}
/** Which of the two that a press can set is at a point. A narrower window has no dial. */
function partAt({ x, y }, { w, h, room }) {
  const { map, dial } = plan(w, h, room);
  const inside = (r) => r && x >= r.x0 && x <= r.x1 && y >= r.y0 && y <= r.y1;
  return inside(map) ? "map" : inside(dial) ? "dial" : null;
}
/** The level of ω_m is a line across the map, and φ_m a place across the phases. */
function nearMark(at, state) {
  const { frame, params: p, w, h, room } = state, { map, dial } = plan(w, h, room);
  const part = partAt(at, state);
  if (part === "map") return Math.abs(at.y - (map.y1 - (p.separation / frame.map.most) * (map.y1 - map.y0))) < 20;
  return part === "dial" && Math.abs(at.x - (dial.x0 + ((p.modulation + 1) / 2) * (dial.x1 - dial.x0))) < 26;
}
/** A press on the map sets ω_m, and one on the phases φ_m. */
function pick({ x, y }, state, view, held = false) {
  const { frame, w, h, room, keep } = state;
  const { map, dial } = plan(w, h, room);
  const on = held ? keep.held : partAt({ x, y }, state);
  if (!on || (on === "dial" && !dial)) return false;
  keep.held = on;
  const share = (v) => Math.min(Math.max(v, 0), 1);
  if (on === "map") view.set({ separation: least(share((map.y1 - y) / (map.y1 - map.y0)) * frame.map.most, 3) });
  else view.set({ modulation: +(2 * share((x - dial.x0) / (dial.x1 - dial.x0)) - 1).toFixed(2) });
}
function ticks(top, most = 5) {
  const step = [0.1, 0.2, 0.25, 0.5, 1, 2, 2.5, 5, 10, 20, 25, 50, 100, 200, 250, 500, 1000, 2000].find((s) => top / s <= most + 0.01);
  return Array.from({ length: Math.floor(top / step + 1e-9) + 1 }, (_, i) => +(i * step).toFixed(4));
}
const hue = (phi) => css(phaseColour(Math.cos(phi), Math.sin(phi)));

function draw(c, { frame: f, params: p, w, h, theme, keep, room }) {
  const { light: a, dial, line: b, map: m } = plan(w, h, room);
  const [xOf, yOf] = [(r, from, to) => (v) => r.x0 + ((v - from) / (to - from)) * (r.x1 - r.x0), (r, from, to) => (v) => r.y1 - ((v - from) / (to - from)) * (r.y1 - r.y0)];
  const write = (text, x, y, align = "left", base = "alphabetic", style = theme.soft) => {
    c.textAlign = align;
    c.textBaseline = base;
    c.fillStyle = style;
    c.fillText(text, x, y);
  };
  const across = (r, list, x, y, unit = "") => {
    for (const v of list) write(v ? `${signed(v, v % 1 ? 1 : 0)}${unit}` : "0", x(v), y, "center", "middle");
  };
  c.font = `13px ${SANS}`;
  const now = f.seen / f.end;

  // The light: its envelope, and what is under it.
  {
    const [x, y] = [xOf(a, 0, f.end), yOf(a, -1, 1)];
    const place = (i) => a.x0 + (i / (f.wave.length - 1)) * (a.x1 - a.x0);
    c.beginPath();
    f.envelope.forEach((v, i) => (i ? c.lineTo(place(i), y(v)) : c.moveTo(place(i), y(v))));
    for (let i = f.envelope.length - 1; i >= 0; i--) c.lineTo(place(i), y(-f.envelope[i]));
    c.closePath();
    c.fillStyle = theme.line;
    c.globalAlpha = 0.5;
    c.fill();
    c.globalAlpha = 1;
    polyline(c, [[a.x0, y(0)], [a.x1, y(0)]], theme.rule, 1);
    if (p.balance !== 0.5 && p.separation > 0 && !f.band) for (const s of [1, -1]) polyline(c, f.size.map((v, i) => [place(i), y(s * v)]), theme.bar, 1.25, [4, 4]);
    if (f.band) for (const s of [1, -1]) polyline(c, f.envelope.map((v, i) => [place(i), y(s * v)]), theme.strong, 1.5);
    else polyline(c, f.wave.map((v, i) => [place(i), y(v)]), theme.strong, 2);
    polyline(c, [[x(now * f.end), a.y0], [x(now * f.end), a.y1]], theme.rule, 1);
    const half = f.end / 2;
    const list = ticks(half * 0.98, a.x1 - a.x0 > 330 ? 4 : 2);
    across(a, list.flatMap((v) => (v ? [-v, v] : [0])), (v) => x(half + v), a.y1 + 14);
    for (const v of [-1, 0, 1]) write(signed(v, 0), a.x0 - 8, y(v), "right", "middle");
    const roomy = a.x1 - a.x0 > 300;
    write(f.band ? (roomy ? "Ω as a share of its peak: too many cycles to draw" : "Ω, too fast to draw") : roomy ? "Ω as a share of its peak, against time in µs" : "Ω against µs", a.x0, a.y0 - 12);
  }

  // The phases of A and B for every φ_m.
  if (dial) {
    const [x, y] = [xOf(dial, -1, 1), yOf(dial, -1, 1)];
    polyline(c, [[dial.x0, y(0)], [dial.x1, y(0)]], theme.line, 1);
    for (const side of [1, -1]) {
      polyline(c, [[x(-1), y(-side)], [x(1), y(side)]], theme.bar, 1.25, side > 0 ? [] : [5, 4]);
      const points = f.dial.map(([v, one, two]) => [v, side > 0 ? one : two]).filter(([, v]) => Math.abs(v) <= 1.001);
      for (const [v, phi] of points) disc(c, x(v), y(phi), 3.5, hue(PI * phi));
      const { asked, off } = f.sides[side > 0 ? 0 : 1];
      disc(c, x(p.modulation), y(Math.min(Math.max((asked + off) / PI - p.phase, -1), 1)), 6, hue(asked + off - PI * p.phase), theme.strong, 2);
      write(side > 0 ? "A" : "B", x(0.9), y(side * 0.9) + (side > 0 ? 16 : -16), "center", "middle", theme.ink);
    }
    across(dial, [-1, -0.5, 0, 0.5, 1], x, dial.y1 + 14, "π");
    for (const v of [-1, 0, 1]) write(v ? `${signed(v, 0)}π` : "0", dial.x0 - 8, y(v), "right", "middle");
    write(dial.x1 - dial.x0 > 300 ? "Phase given to A and to B, less φ₀, against φ_m" : "Phases against φ_m", dial.x0, dial.y0 - 12);
  }

  // The share transferred against velocity, now and at the end.
  const reach = f.map.reach;
  {
    const [x, y] = [xOf(b, -reach, reach), yOf(b, 0, 1)];
    f.sides.forEach(({ go, asked, off }, i) => {
      const middle = (i ? -1 : 1) * f.shift;
      const [from, to] = [x(Math.max(middle - f.half, -reach)), x(Math.min(middle + f.half, reach))];
      c.fillStyle = theme.line;
      c.globalAlpha = 0.5;
      if (to > from) c.fillRect(from, b.y0, to - from, b.y1 - b.y0);
      c.globalAlpha = 1;
      if (p.separation === 0 && i) return;
      // Beside the resonance, on the outside, or as near to that as there is room.
      const beside = i ? x(middle - Math.max(f.half, 0.55 * f.wide)) - 10 : x(middle + Math.max(f.half, 0.55 * f.wide)) + 10;
      const tight = i ? beside < b.x0 + 58 : beside > b.x1 - 58;
      const place = !tight ? beside : i ? b.x0 + 4 : b.x1;
      const align = Boolean(i) === tight ? "left" : "right";
      if (p.separation > 0) write(i ? "B" : "A", place, b.y0 + 14, align, "middle", theme.ink);
      write(percent(go), place, b.y0 + 32, align, "middle", theme.ink);
      disc(c, place + (align === "left" ? 24 : -24), b.y0 + 14, 6, hue(asked + off), theme.strong, 1.5);
    });
    for (const v of [0, 0.5, 1]) {
      polyline(c, [[b.x0, y(v)], [b.x1, y(v)]], v ? theme.line : theme.rule, 1);
      write(`${100 * v}%`, b.x0 - 8, y(v), "right", "middle");
    }
    polyline(c, f.speeds.map((v, i) => [x(v), y(f.profile[i])]), theme.bar, 1.5);
    polyline(c, f.speeds.map((v, i) => [x(v), y(f.live[i])]), theme.strong, 2.5);
    const list = ticks(reach * 0.98, b.x1 - b.x0 > 330 ? 4 : 2);
    across(b, list.flatMap((v) => (v ? [-v, v] : [0])), x, b.y1 + 14);
    const roomy = b.x1 - b.x0 > 330;
    write(!f.fine ? (roomy ? "Share transferred, against mm/s: more ripples than are drawn" : "More ripples than are drawn") : roomy ? "Share transferred, against velocity along the lattice in mm/s" : "Share transferred, against mm/s", b.x0, b.y0 - 12);
  }

  // The same for every ω_m.
  const { map } = f;
  pixels(c, {
    width: map.columns, height: map.rows, at: [m.x0, m.y0, m.x1 - m.x0, m.y1 - m.y0], keep, key: `${map.key}${theme.name}`,
    fill: (out) => {
      for (let r = 0, q = 0; r < map.rows; r++) {
        for (let i = (map.rows - 1 - r) * map.columns, k = 0; k < map.columns; k++, i++, q += 4) {
          const v = Math.min(Math.max(map.data[i], 0), 1);
          for (let j = 0; j < 3; j++) out[q + j] = theme.tone(j, theme.light ? 0.8 * v : 12 / 255 + 0.95 * v);
          out[q + 3] = 255;
        }
      }
    },
  });
  polyline(c, [[m.x0, m.y0], [m.x0, m.y1], [m.x1, m.y1]], theme.rule, 1);
  {
    const [x, y] = [xOf(m, -reach, reach), yOf(m, 0, map.most)];
    for (const v of ticks(map.most, m.y1 - m.y0 > 130 ? 5 : 3)) write(String(v), m.x0 - 8, y(v), "right", "middle");
    const list = ticks(reach * 0.98, m.x1 - m.x0 > 330 ? 4 : 2);
    across(m, list.flatMap((v) => (v ? [-v, v] : [0])), x, m.y1 + 14);
    const level = y(p.separation);
    for (const [style, width] of [[theme.paper, 5], [theme.strong, 1.5]]) for (const [from, to] of [[m.x0, m.x0 + 16], [m.x1 - 16, m.x1]]) polyline(c, [[from, level], [to, level]], style, width);
    write(m.x1 - m.x0 > 330 ? "The same for every ω_m/2π, in kHz" : "Up: ω_m/2π in kHz", m.x0, m.y0 - 12);
  }
}

function chart(c, { frame: { sides, shift, half }, w, h, theme }) {
  const base = h - 18;
  const all = sides.flatMap(({ phases, asked }) => phases.map(([, v]) => Math.abs(v - asked) / PI));
  const top = [0.01, 0.02, 0.05, 0.1, 0.2, 0.5].find((v) => v >= Math.max(...all)) ?? 0.5;
  const [x, y] = [(v) => 6 + ((v / (half || 1) + 1) / 2) * (w - 12), (v) => 4 + ((1 - v / top) / 2) * (base - 8)];
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  c.font = `12px ${SANS}`;
  sides.forEach(({ phases, asked }, i) => {
    const line = phases.map(([v, phi]) => [x(v - (i ? -1 : 1) * shift), y((phi - asked) / PI)]).sort((a, b) => a[0] - b[0]);
    if (line.length > 1) polyline(c, line, i ? theme.bar : theme.strong, 2, i ? [5, 4] : []);
    else if (line.length) disc(c, ...line[0], 4, i ? theme.bar : theme.strong);
  });
  const write = (text, px, py, align) => {
    c.textAlign = align;
    c.textBaseline = "alphabetic";
    c.fillStyle = theme.soft;
    c.fillText(text, px, py);
  };
  write(`+${top}π`, 4, 14, "left");
  write(`−${top}π`, 4, base - 6, "left");
  if (half) {
    write(`−${half}`, 4, h - 4, "left");
    write(`${half} mm/s from the middle`, w - 4, h - 4, "right");
  }
}
