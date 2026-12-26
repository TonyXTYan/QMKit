// How matter clumps in a universe that grows, with dark matter and without, for demos/universe.js. Particles pull at each other on a mesh, in a flat piece of space that grows as ours did. Both
// universes start from the same faint ripples, those that the afterglow of the Big Bang shows. docs/universe.md says what is worked out and what is left out.
//
// Lengths are in megaparsecs as they would be today, times in 1/H₀, and `a` is the size of the universe, 1 today.

import { qm } from "../kit/qm.js";
import { SANS, pixels, polyline } from "../kit/draw.js";
import { axes } from "../kit/axes.js";

const { PI, cos, exp, floor, log, log10, max, min, sin, sqrt } = Math;

/** Planck, 2018: H₀ in km/s/Mpc over 100, and the shares of matter, of the ordinary kind in it, of light with neutrinos, how strong the first ripples are, their tilt, and σ₈. */
export const COSMOS = Object.freeze({ h: 0.6736, matter: 0.3153, gas: 0.0493, light: 4.184e-5 / 0.6736 ** 2, first: 2.1e-9, tilt: 0.9649, sigma8: 0.8111 });
export const FREE = 1 / 1090.8; // when atoms formed and light let go of the gas
export const EQUAL = COSMOS.light / COSMOS.matter; // when light and matter weighed the same
const HUBBLE = COSMOS.h / 2997.92458; // H₀/c in 1/Mpc

/** What a universe is made of, for the sums below: `dark` and `gas` are shares of today's critical density. Space is flat, so the rest is dark energy. */
export const kind = (withDark) => {
  const { matter, gas, light } = COSMOS;
  const dark = withDark ? matter - gas : 0;
  return { dark, gas, light, empty: 1 - dark - gas - light };
};
/** H/H₀ when the universe has the size a. */
export const rate = ({ dark, gas, light, empty }, a) => sqrt(light / a ** 4 + (dark + gas) / a ** 3 + empty);
/** The age of the universe at the size a, in billions of years. */
export function age(it, a) {
  const n = 400;
  let sum = 0; // ∫ da/(aH), in steps of √a, by Simpson
  for (let i = 0; i <= n; i++) { const s = (sqrt(a) * i) / n; const v = s ? (2 * s) / (s * s * rate(it, s * s)) : 0; sum += v * (i === 0 || i === n ? 1 : i % 2 ? 4 : 2); }
  return ((sum * sqrt(a)) / (3 * n)) * (977.792 / (100 * COSMOS.h));
}

// --- faint ripples ---------------------------------------------------------------------------------------------------------------
/** How ripples of dark matter come through the age of light, by Bardeen, Bond, Kaiser and Szalay with Sugiyama's shape. 1 for the longest. */
export function transfer(k) {
  const { h, matter, gas } = COSMOS;
  const q = k / (matter * h * h * exp(-gas * (1 + sqrt(2 * h) / matter)));
  return (log(1 + 2.34 * q) / (2.34 * q)) * (1 + 3.89 * q + (16.1 * q) ** 2 + (5.46 * q) ** 3 + (6.71 * q) ** 4) ** -0.25;
}
let size8 = null;
/** The strength of today's ripples at the wavenumber k, for each unit of ln k, if they had only ever grown in step: Δ², with σ₈ as measured. */
export function strengthNow(k) {
  const shape = (q) => q ** (3 + COSMOS.tilt) * transfer(q) ** 2;
  if (size8 === null) {
    let sum = 0;
    const r = 8 / COSMOS.h;
    for (let u = log(1e-4), d = 0.02; u < log(20); u += d) { const x = exp(u) * r; sum += shape(exp(u)) * ((3 * (sin(x) - x * cos(x))) / x ** 3) ** 2 * d; }
    size8 = COSMOS.sigma8 ** 2 / sum;
  }
  return size8 * shape(k);
}
/**
 * Without dark matter, the gas at the moment light lets it go: its ripple δ and how fast that grows with ln a, for a first ripple of size 1. Until then light and gas swing together as sound.
 * Sound's reach and the wavelength below which light smooths ripples away are Eisenstein's and Hu's fits of 1998.
 */
export function swinging(k, it = kind(false)) {
  const all = (it.dark + it.gas) * COSMOS.h ** 2;
  const gas = it.gas * COSMOS.h ** 2;
  const smooth = 1.6 * gas ** 0.52 * all ** 0.73 * (1 + (10.4 * all) ** -0.95);
  const heavy = (a) => 31.5e3 * gas * (2.7255 / 2.7) ** -4 * a; // what gas weighs beside light: 3ρ/4ρ
  const n = 200;
  let reach = 0; // ∫ c dt/a, times the speed of sound
  for (let i = 0; i < n; i++) { const a = (FREE * (i + 0.5)) / n; reach += FREE / n / (a * a * rate(it, a) * sqrt(3 * (1 + heavy(a)))); }
  reach /= HUBBLE;
  const speed = 1 / sqrt(3 * (1 + heavy(FREE)));
  const fade = exp(-((k / smooth) ** 1.4)) * (1 + heavy(FREE)) ** -0.25;
  return { ripple: 3 * cos(k * reach) * fade, growth: (-3 * k * speed * sin(k * reach) * fade) / (FREE * rate(it, FREE) * HUBBLE) };
}
/** How faint ripples grow from a size of the universe to another: [dark, gas], each with its growth for a unit of ln a. The gas can't move before FREE. */
export function grown(it, { from, to = 1, dark = [0, 0], gas = [0, 0] }, step = 0.002) {
  let y = [...dark, ...gas];
  const f = (u, [d, dv, g, gv]) => {
    const a = exp(u);
    const H2 = rate(it, a) ** 2;
    const drag = 2 + (-4 * it.light / a ** 4 - (3 * (it.dark + it.gas)) / a ** 3) / (2 * H2);
    const free = a >= FREE * (1 - 1e-9);
    const pull = (1.5 * (it.dark * d + (free ? it.gas * g : 0))) / (a ** 3 * H2);
    return [dv, pull - drag * dv, free ? gv : 0, free ? pull - drag * gv : 0];
  };
  const go = (u0, u1) => {
    const n = max(1, Math.ceil((u1 - u0) / step));
    const h = (u1 - u0) / n;
    for (let i = 0; i < n; i++) {
      const u = u0 + i * h;
      const add = (k, s) => y.map((v, j) => v + s * k[j]);
      const k1 = f(u + 1e-12, y); const k2 = f(u + h / 2, add(k1, h / 2)); const k3 = f(u + h / 2, add(k2, h / 2)); const k4 = f(u + h - 1e-12, add(k3, h));
      y = y.map((v, j) => v + (h / 6) * (k1[j] + 2 * k2[j] + 2 * k3[j] + k4[j]));
    }
  };
  const stops = [log(from), ...(from < FREE && to > FREE ? [log(FREE)] : []), log(to)];
  for (let i = 1; i < stops.length; i++) go(stops[i - 1], stops[i]);
  return { dark: y.slice(0, 2), gas: y.slice(2) };
}

// --- a mesh ----------------------------------------------------------------------------------------------------------------------
/** A square of n × n numbers and its waves, both ways. */
function turn(re, im, n) {
  const [a, b] = [new Float64Array(n), new Float64Array(n)];
  for (let j = 0; j < n; j++) {
    a.set(re.subarray(j * n, j * n + n)); b.set(im.subarray(j * n, j * n + n));
    qm.fft(a, b);
    re.set(a, j * n); im.set(b, j * n);
  }
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) { a[j] = re[j * n + i]; b[j] = im[j * n + i]; }
    qm.fft(a, b);
    for (let j = 0; j < n; j++) { re[j * n + i] = a[j]; im[j * n + i] = b[j]; }
  }
}
/** Back again: the same with im turned over before and after, and divided by the number of points. */
function back(re, im, n) {
  for (let i = 0; i < im.length; i++) im[i] = -im[i];
  turn(re, im, n);
  for (let i = 0; i < im.length; i++) { re[i] /= n * n; im[i] /= -n * n; }
}
const wave = (i, n) => (i > n / 2 ? i - n : i === n / 2 ? 0 : i); // the finest wave has no direction, so it is left alone

/** A cloud of particles of one kind in a box of side 1 that repeats: `x`, `y`, and `u`, `v`, their momentum a² dx/dt. */
class Cloud {
  constructor(n) {
    this.n = n;
    for (const key of ["x", "y", "u", "v"]) this[key] = new Float64Array(n * n);
    for (let j = 0, i = 0; j < n; j++) for (let k = 0; k < n; k++, i++) { this.x[i] = (k + 0.5) / n; this.y[i] = (j + 0.5) / n; }
  }
  /** Moves every particle off its place in the lattice, by the waves whose divergence is −δ, and pushes it on by those of `growth` δ. */
  ripple(white, strength, push) {
    const { n } = this;
    const known = new Map(); // many waves are of the same length
    for (const [axis, place, speed] of [[0, this.x, this.u], [1, this.y, this.v]]) {
      const [ar, ai, br, bi] = Array.from({ length: 4 }, () => new Float64Array(n * n));
      for (let j = 0; j < n; j++) for (let k = 0; k < n; k++) {
        const [kx, ky] = [wave(k, n), wave(j, n)];
        const q2 = kx * kx + ky * ky;
        if (!q2) continue;
        const i = j * n + k;
        if (!known.has(q2)) known.set(q2, strength(2 * PI * sqrt(q2)));
        const s = known.get(q2);
        const along = (axis ? ky : kx) / q2 / (2 * PI); // ψ = i q δ/q²
        ar[i] = -white.im[i] * along * s[0]; ai[i] = white.re[i] * along * s[0];
        br[i] = -white.im[i] * along * s[1]; bi[i] = white.re[i] * along * s[1];
      }
      back(ar, ai, n); back(br, bi, n);
      for (let i = 0; i < n * n; i++) { place[i] += ar[i]; speed[i] = br[i] * push; } // lattice and mesh are the same points
    }
    this.#wrap();
  }
  #wrap() {
    for (const p of [this.x, this.y]) for (let i = 0; i < p.length; i++) p[i] -= floor(p[i]);
  }
  drift(by) {
    const { x, y, u, v } = this;
    for (let i = 0; i < x.length; i++) { x[i] += u[i] * by; y[i] += v[i] * by; }
    this.#wrap();
  }
  /** Adds its density to a mesh, `weight` for each point on average. Each particle is spread over the four nearest. */
  onto(mesh, n, weight) {
    const w = (weight * n * n) / this.x.length;
    for (let i = 0; i < this.x.length; i++) {
      const [px, py] = [this.x[i] * n - 0.5, this.y[i] * n - 0.5];
      const [fx, fy] = [floor(px), floor(py)];
      const [dx, dy] = [px - fx, py - fy];
      const [i0, i1, j0, j1] = [(fx + n) % n, (fx + 1 + n) % n, ((fy + n) % n) * n, ((fy + 1 + n) % n) * n];
      mesh[j0 + i0] += w * (1 - dx) * (1 - dy); mesh[j0 + i1] += w * dx * (1 - dy); mesh[j1 + i0] += w * (1 - dx) * dy; mesh[j1 + i1] += w * dx * dy;
    }
  }
  /** Pushes every particle by the slope of φ, taken from the mesh as it was spread, so that no particle pushes itself. */
  kick(phi, n, by) {
    const s = (by * n) / 2;
    const [gx, gy] = [new Float64Array(n * n), new Float64Array(n * n)];
    for (let j = 0; j < n; j++) for (let k = 0; k < n; k++) {
      const row = j * n;
      gx[row + k] = -s * (phi[row + ((k + 1) % n)] - phi[row + ((k + n - 1) % n)]);
      gy[row + k] = -s * (phi[((j + 1) % n) * n + k] - phi[((j + n - 1) % n) * n + k]);
    }
    for (let i = 0; i < this.x.length; i++) {
      const [px, py] = [this.x[i] * n - 0.5, this.y[i] * n - 0.5];
      const [fx, fy] = [floor(px), floor(py)];
      const [dx, dy] = [px - fx, py - fy];
      const [i0, i1, j0, j1] = [(fx + n) % n, (fx + 1 + n) % n, ((fy + n) % n) * n, ((fy + 1 + n) % n) * n];
      const [a, b, c, d] = [(1 - dx) * (1 - dy), dx * (1 - dy), (1 - dx) * dy, dx * dy];
      this.u[i] += a * gx[j0 + i0] + b * gx[j0 + i1] + c * gx[j1 + i0] + d * gx[j1 + i1];
      this.v[i] += a * gy[j0 + i0] + b * gy[j0 + i1] + c * gy[j1 + i0] + d * gy[j1 + i1];
    }
  }
}

/** One universe in a box: its clouds, and time in steps of ln a. */
export class Growing {
  constructor(it, clouds, a, n) {
    Object.assign(this, { it, clouds, a, n });
  }
  /** φ from ∇²φ = 3/2 Σ Ω δ of all that is free to move. What factors depend on the time come with the kick. */
  #pull() {
    const { n } = this;
    const [re, im] = [new Float64Array(n * n), new Float64Array(n * n)];
    for (const c of this.clouds) if (c.free(this.a)) c.cloud.onto(re, n, 1.5 * c.share);
    turn(re, im, n);
    for (let j = 0; j < n; j++) for (let k = 0; k < n; k++) {
      const i = j * n + k;
      const q2 = (2 * PI) ** 2 * ((k > n / 2 ? k - n : k) ** 2 + (j > n / 2 ? j - n : j) ** 2);
      const s = q2 ? -1 / q2 : 0;
      re[i] *= s; im[i] *= s;
    }
    back(re, im, n);
    return re;
  }
  /** One step of ln a: half a push, a move, half a push. */
  step(du) {
    const { it } = this;
    const over = (u0, u1, f) => ((u1 - u0) / 6) * [u0, (u0 + u1) / 2, u1].reduce((s, u, k) => s + (k === 1 ? 4 : 1) * f(exp(u)), 0);
    const kick = (a) => 1 / (a * rate(it, a)); // ∫ dt/a
    const drift = (a) => 1 / (a * a * rate(it, a)); // ∫ dt/a²
    const u = log(this.a);
    const free = () => this.clouds.filter((c) => c.free(this.a));
    let phi = this.phi ?? this.#pull();
    for (const c of free()) c.cloud.kick(phi, this.n, over(u, u + du / 2, kick));
    for (const c of free()) c.cloud.drift(over(u, u + du, drift));
    this.a = exp(u + du);
    phi = this.#pull();
    for (const c of free()) c.cloud.kick(phi, this.n, over(u + du / 2, u + du, kick));
    this.phi = phi;
  }
}

/** The side of the box, in megaparsecs of today. */
export const BOX = 100;
/** How long the film takes, in seconds. */
export const FILM = 15;
const START = EQUAL;
/** The size of the universe at the share s of the film: slower and slower, as most happens late. */
export const sizeAt = (s) => exp(log(START) * (1 - min(max(s, 0), 1)) ** 1.7);
const STEP = 0.04; // of ln a

/** Both universes from the same ripples. */
export class Clumping {
  s = 0;
  past = [];
  constructor(random, { n = 128 } = {}) {
    this.n = n;
    const white = { re: new Float64Array(n * n), im: new Float64Array(n * n) };
    for (let i = 0; i < n * n; i++) white.re[i] = sqrt(-2 * log(1 - random())) * cos(2 * PI * random());
    turn(white.re, white.im, n);
    // Δ² for each unit of ln k becomes the size of a wave in a flat box of n × n points.
    const wavesOf = (q, square) => (n * sqrt(2 * PI * square)) / q; // q in units of 1/side
    const [full, bare] = [kind(true), kind(false)];
    const y = START / EQUAL;
    const first = { from: START, dark: [1 + 1.5 * y, 1.5 * y] };
    const { dark: [d], gas: [g] } = grown(full, first);
    const now = (full.dark * d + full.gas * g) / (full.dark + full.gas);
    const cloud = new Cloud(n);
    cloud.ripple(white, (q) => { const v = wavesOf(q, strengthNow(q / BOX)) / now; return first.dark.map((s) => s * v); }, START * START * rate(full, START));
    const loose = () => true;
    const later = (a) => a >= FREE * (1 - 1e-9);
    this.with = new Growing(full, [{ cloud, share: full.dark, free: loose }, { cloud: new Cloud(n), share: full.gas, free: later }], START, n);
    const gas = new Cloud(n);
    const { first: strength, tilt } = COSMOS;
    gas.ripple(white, (q) => { const k = q / BOX; const { ripple, growth } = swinging(k, bare); const v = wavesOf(q, strength * (k / 0.05) ** (tilt - 1)); return [ripple * v, growth * v]; }, FREE * FREE * rate(bare, FREE));
    this.without = new Growing(bare, [{ cloud: gas, share: bare.gas, free: later }], FREE, n);
    this.#note();
  }
  get a() { return sizeAt(this.s); }
  #note() {
    this.seen = { dark: this.density(this.with.clouds[0].cloud), gas: this.density(this.with.clouds[1].cloud), bare: this.density(this.without.clouds[0].cloud) };
    const rough = Object.fromEntries(Object.entries(this.seen).map(([key, m]) => [key, sqrt(m.reduce((s, v) => s + (v - 1) ** 2, 0) / m.length)]));
    const a = max(this.with.a, START);
    if (!this.past.length || a > this.past.at(-1).a * 1.01) this.past.push({ a, ...rough });
    this.rough = rough;
  }
  density(cloud) {
    const mesh = new Float32Array(this.n ** 2);
    cloud.onto(mesh, this.n, 1);
    return mesh;
  }
  /** To the share s of the film. Always by the same steps, however the time was cut. */
  to(s) {
    this.s = min(max(s, this.s), 1);
    const goal = log(this.a) + 1e-9;
    let moved = false;
    for (const it of [this.with, this.without]) {
      while (it.a < 1 - 1e-9) {
        const u = log(it.a);
        const stop = u < log(FREE) - 1e-9 ? log(FREE) : 0;
        const du = min(it.a > 0.05 ? STEP / 2 : STEP, stop - u);
        if (u + du > goal) break;
        it.step(du < stop - u - 1e-9 && stop - u - du < 1e-6 ? stop - u : du);
        moved = true;
      }
    }
    if (moved) this.#note();
  }
  frame() {
    const { a, n, seen, rough, past } = this;
    return { a, n, seen, rough, past, age: age(kind(true), a), done: this.s >= 1 };
  }
}

// --- the picture -----------------------------------------------------------------------------------------------------------------
/** An age as it is read, from billions of years. */
export const aged = (t) => (t < 1e-3 ? `${Math.round(t * 1e6)} 000 years` : t < 1 ? `${Number((t * 1000).toPrecision(2))} million years` : `${t.toFixed(1)} billion years`);
/** The three squares and the chart. */
export function squares({ w, h, head = 0, room = 0 }) {
  const [top, high] = [head + 8, h - head - room - 16];
  const gap = w < 520 ? 8 : 14;
  const words = 34;
  const pad = w < 520 ? 8 : 16;
  const plot = high > 330 ? min(high * 0.32, 150) : 0;
  if (w > 1.15 * (high - plot)) {
    const side = min((w - 2 * pad - 2 * gap) / 3, high - words - plot - (plot ? 24 : 0));
    const left = (w - 3 * side - 2 * gap) / 2;
    return { at: [0, 1, 2].map((k) => [left + k * (side + gap), top + words, side]), plot: plot ? [left + 44, top + words + side + 24, 3 * side + 2 * gap - 44 - 90, high - words - side - 24 - 34] : null };
  }
  const side = min((w - 2 * pad - gap) / 2, (high - 2 * words - 8) / 2);
  const left = (w - 2 * side - gap) / 2;
  const below = top + 2 * words + side + 8;
  return { at: [[left, top + words, side], [left + side + gap, top + words, side], [left, below, side]], plot: side > 120 ? [left + side + gap + 34, below + 4, side - 40, side - 34] : null, narrow: true };
}
/** Light for a density: the mean is dim, and each factor of ten is a step. */
const glow = (v) => min(max(0.2 + 0.42 * log10(max(v, 0.02)), 0.02), 1);
export function drawClumping(c, state) {
  const { frame: { clumps }, theme, keep, w } = state;
  if (!clumps) return;
  const { at, plot, narrow } = squares(state);
  const small = w < 520;
  const { n } = clumps;
  const all = [["dark", "Dark matter", "with it"], ["gas", "Gas and stars", "with dark matter"], ["bare", "Gas and stars", "without dark matter"]];
  all.forEach(([key, name, more], k) => {
    const [x, y, side] = at[k];
    const mesh = clumps.seen[key];
    pixels(c, {
      width: n, height: n, at: [x, y, side, side], keep: ((keep.squares ??= {})[key] ??= {}),
      fill: (data) => { for (let i = 0; i < n * n; i++) { const s = glow(mesh[i]); for (let q = 0; q < 3; q++) data[4 * i + q] = theme.tone(q, s); data[4 * i + 3] = 255; } },
    });
    c.strokeStyle = theme.line;
    c.lineWidth = 1;
    c.strokeRect(x, y, side, side);
    c.textAlign = "left";
    c.font = `${small ? 12 : 14}px ${SANS}`;
    c.fillStyle = theme.ink;
    c.fillText(name, x, y - 19);
    c.font = `${small ? 11 : 12}px ${SANS}`;
    c.fillStyle = theme.soft;
    c.fillText(k === 0 ? aged(clumps.age) : more, x, y - 5);
  });
  if (!plot) return;
  const [px, py, pw, ph] = plot;
  if (ph < 40) return;
  const ages = clumps.past.map((p) => log10(age(FULL, p.a) * 1e9));
  const [t0, t1] = [log10(age(FULL, START) * 1e9), log10(age(FULL, 1) * 1e9)];
  const X = (t) => px + ((t - t0) / (t1 - t0)) * pw;
  const [low, high] = [-4, 1.4];
  const Y = (v) => py + ph - ((v - low) / (high - low)) * ph;
  c.font = `${small ? 10 : 12}px ${SANS}`;
  axes(c, theme, plot, {
    bottom: { at: X, ticks: (narrow ? [[6, "10⁶"], [8, "10⁸"], [10, "10¹⁰"]] : [[5, "100 000"], [6, "1 million"], [7, "10 million"], [8, "100 million"], [9, "1 billion"], [10, "10 billion years"]]).filter(([v]) => v >= t0) },
    left: { at: Y, ticks: [[-4, "10⁻⁴"], [-2, "10⁻²"], [0, "1"]], name: null },
  });
  polyline(c, [[px, Y(0)], [px + pw, Y(0)]], theme.rule, 1, [3, 4]);
  for (const [key, , , dash, ink] of [["dark", 0, 0, [2, 4], theme.soft], ["gas", 0, 0, [], theme.strong], ["bare", 0, 0, [9, 5], theme.ink]]) {
    const line = clumps.past.map((p, i) => [X(ages[i]), Y(max(log10(max(p[key], 1e-9)), low))]).filter((_, i) => clumps.past[i][key] > 10 ** low);
    if (line.length > 1) polyline(c, line, ink, 2, dash);
    if (line.length > 1 && !narrow) {
      c.textAlign = "left";
      c.fillStyle = theme.soft;
      c.font = `12px ${SANS}`;
      const y = line.at(-1)[1] + 4 + (key === "dark" ? -7 : key === "gas" ? 7 : 0);
      c.fillText({ dark: "dark matter", gas: "gas with it", bare: "gas alone" }[key], line.at(-1)[0] + 7, y);
    }
  }
  c.textAlign = "left";
  c.fillStyle = theme.soft;
  c.font = `${small ? 10 : 12}px ${SANS}`;
  c.fillText(narrow ? "Lumpiness" : "Lumpiness: at 1 clumps close in on themselves", px + 6, py + 11);
}
const FULL = kind(true);
