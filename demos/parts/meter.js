// Two wells of atoms, read by light. ħ = 1.
//
// N atoms share two modes, so together they are a spin j = N/2: Jz = (n_left − n_right)/2, with values m = j … −j from the first index to the last. Light is one mode b with
// x = (b + b†)/√2 and y = (b − b†)/(i√2), so that the vacuum has a variance of 1/2 in both. A pulse meets the atoms, U = exp(−iHt), and then a detector reads it. Everything
// here follows from one table, Ψ(m, q): the amplitude to find the atoms at m and the detector at q.
//
// The light is written down as a wave along q, and not in number states with a cutoff, so a bright pulse loses nothing. Only the exchange of quanta needs number states.
// docs/measurement.md derives what is used here.

import { qm } from "../kit/qm.js";
import { levelsAt, oscillator, spinState } from "./phase-space.js";

const { PI, SQRT2, abs, cos, exp, max, min, sin, sqrt } = Math;
/** How fine the readings of a quadrature are. */
export const PIXEL = 0.05;
const RADIAN = PI / 180;
const zeros = (n) => ({ re: new Float64Array(n), im: new Float64Array(n) });

/** exp(−iJx angle) on each column of a table with a row for each m: what spinState.aboutX does to one state, with the matrix worked out once. */
function aboutX({ re, im }, size, angle) {
  const long = re.length / size;
  const d = qm.spin.rotation({ j: (size - 1) / 2, angle });
  const out = zeros(re.length);
  for (let a = 0; a < size; a++) {
    for (let b = 0; b < size; b++) {
      // d in the middle, and iᵇ⁻ᵃ for the turns that bring x to where y was, and back
      const way = (b - a + 4 * size) % 4;
      const by = d[a * size + b] * (way < 2 ? 1 : -1);
      if (abs(by) < 1e-15) continue;
      const [x, y, sign] = way % 2 ? [im, re, -1] : [re, im, 1];
      for (let k = 0, i = a * long, j = b * long; k < long; k++, i++, j++) {
        out.re[i] += sign * by * x[j];
        out.im[i] += by * y[j];
      }
    }
  }
  return out;
}

// --- the atoms ---------------------------------------------------------------------------------------------------------------------------
/** A mixture is a list of states whose sizes are their shares: ρ = Σ |v⟩⟨v|. A pure state is one of them, or a list of one. */
const list = (v) => (Array.isArray(v) ? v : [v]);
const like = (given, f) => (Array.isArray(given) ? given.map(f) : f(given));
function unit(given) {
  let sum = 0;
  for (const v of list(given)) for (let i = 0; i < v.re.length; i++) sum += v.re[i] ** 2 + v.im[i] ** 2;
  const by = 1 / sqrt(sum);
  return like(given, (v) => ({ re: v.re.map((x) => x * by), im: v.im.map((x) => x * by) }));
}
/** Amplitudes from all atoms on the left to all on the right. `relative` is the phase between the two halves of a superposition, in degrees. */
export function atoms({ count: n, preparation, left, tilt, azimuth = 0, relative = 0 }) {
  const spin = (theta) => spinState.coherent(n, theta * RADIAN, azimuth * RADIAN);
  const both = (a, b) => {
    const [c, s] = [cos(relative * RADIAN), sin(relative * RADIAN)];
    const out = { re: a.re.map((x, i) => x + c * b.re[i] - s * b.im[i]), im: a.im.map((x, i) => x + c * b.im[i] + s * b.re[i]) };
    return out.re.some((x, i) => abs(x) + abs(out.im[i]) > 1e-9) ? unit(out) : a; // two equal states with opposite signs leave nothing
  };
  if (preparation === "number") return spinState.dicke(n, n - left);
  if (preparation === "noon") return n ? both(spinState.dicke(n, 0), spinState.dicke(n, n)) : spin(0);
  if (preparation === "cat") return both(spin(tilt), spin(180 - tilt));
  return spin(tilt);
}
/** The atoms at the start as a list: one state, or for a mixture the coherent state and, for the share `mixed` in percent, every split alike. */
export function prepared(p) {
  if (p.preparation !== "mixed") return [atoms(p)];
  const { count: n, mixed: share } = p;
  const own = share < 100 ? [like(atoms(p), (v) => ({ re: v.re.map((x) => x * sqrt(1 - share / 100)), im: v.im.map((x) => x * sqrt(1 - share / 100)) }))] : [];
  if (!share) return own;
  return own.concat(Array.from({ length: n + 1 }, (_, i) => {
    const v = zeros(n + 1);
    v.re[i] = sqrt(share / 100 / (n + 1));
    return v;
  }));
}
/** The same state by its values of Jx instead of Jz, and back. */
function turned(v, back = false) {
  const size = v.re.length;
  const d = quarter(size - 1);
  const out = zeros(size);
  for (let a = 0; a < size; a++) {
    let [x, y] = [0, 0];
    for (let b = 0; b < size; b++) {
      const w = back ? d[a * size + b] : d[b * size + a];
      x += w * v.re[b];
      y += w * v.im[b];
    }
    out.re[a] = x;
    out.im[a] = y;
  }
  return out;
}
const quarters = new Map();
function quarter(n) {
  if (!quarters.has(n)) {
    if (quarters.size > 3) quarters.clear();
    quarters.set(n, qm.spin.rotation({ j: n / 2, angle: PI / 2 }));
  }
  return quarters.get(n);
}
export const toX = (given) => like(given, (v) => turned(v));
export const fromX = (given) => like(given, (v) => turned(v, true));
/** A density matrix by its values of Jx, given back by its values of Jz, and the other way round. */
export const matrixToX = (rho) => matrixFromX(rho, true);
export function matrixFromX(rho, back = false) {
  const size = sqrt(rho.re.length);
  const d = quarter(size - 1);
  const half = (part) => { // d · A, turned over
    const out = new Float64Array(size * size);
    for (let a = 0; a < size; a++) {
      for (let k = 0; k < size; k++) {
        const w = back ? d[k * size + a] : d[a * size + k];
        if (abs(w) < 1e-14) continue;
        for (let b = 0; b < size; b++) out[b * size + a] += w * part[k * size + b];
      }
    }
    return out;
  };
  return { n: size, re: half(half(rho.re)), im: half(half(rho.im)) };
}
export const chances = (given) => {
  const all = list(given);
  return Float64Array.from(all[0].re, (_, i) => all.reduce((sum, v) => sum + v.re[i] ** 2 + v.im[i] ** 2, 0));
};
export function matrixOf(given) {
  const all = list(given);
  const size = all[0].re.length;
  const out = { n: size, ...zeros(size * size) };
  for (const v of all) {
    for (let a = 0; a < size; a++) {
      if (!v.re[a] && !v.im[a]) continue;
      for (let b = 0; b < size; b++) {
        out.re[a * size + b] += v.re[a] * v.re[b] + v.im[a] * v.im[b];
        out.im[a * size + b] += v.im[a] * v.re[b] - v.re[a] * v.im[b];
      }
    }
  }
  return out;
}
export const purity = ({ re, im }) => {
  let sum = 0;
  for (let i = 0; i < re.length; i++) sum += re[i] * re[i] + im[i] * im[i];
  return sum;
};
/** The mean of m and its spread, from the chance of each value. */
export function momentsOf(p) {
  const j = (p.length - 1) / 2;
  let [sum, first, second] = [0, 0, 0];
  for (let i = 0; i < p.length; i++) {
    sum += p[i];
    first += p[i] * (j - i);
    second += p[i] * (j - i) ** 2;
  }
  first /= sum;
  return { mean: first, spread: sqrt(max(second / sum - first * first, 0)) };
}
/** Where the spin points, ⟨J⟩/j, from a density matrix. */
export function pointing({ n: size, re, im }) {
  const j = (size - 1) / 2;
  let [x, y, z] = [0, 0, 0];
  for (let i = 0; i < size; i++) {
    z += (j - i) * re[i * size + i];
    if (!i) continue;
    const m = j - i; // ⟨m + 1|J₊|m⟩, and tr(ρJ₊) = ⟨Jx⟩ + i⟨Jy⟩
    const step = sqrt(j * (j + 1) - m * (m + 1));
    x += step * re[i * size + i - 1];
    y += step * im[i * size + i - 1];
  }
  return [x / j, y / j, z / j];
}

// --- the light ----------------------------------------------------------------------------------------------------------------------------
/**
 * What a pulse starts as. `wave(turn)` gives the wave of e^{i·turn·n}|light⟩ along x, as a function that puts the amplitude at x into `out`. All of its phase counts,
 * because the phase that differs from one m to the next is what the atoms feel. `map(x, y)` is its Wigner function, `radius` how far out it goes, and `numbers(n)` its
 * amplitudes in number states.
 */
export function lightOf({ probe, amplitude: a = 0, photons = 0, squeeze = 0, sign = "even" }) {
  const quarterRoot = PI ** -0.25;
  if (probe === "fock") {
    const n = photons;
    return {
      radius: sqrt(2 * n + 1),
      soft: 0.75,
      wave(turn) {
        const [c, s] = [cos(n * turn), sin(n * turn)];
        return (x, out) => {
          const v = levelsAt(x, n + 1)[n];
          out[0] = c * v;
          out[1] = s * v;
        };
      },
      map: (x, y) => {
        const u = 2 * (x * x + y * y);
        let [before, now] = [0, 1];
        for (let k = 0; k < n; k++) [before, now] = [now, ((2 * k + 1 - u) * now - k * before) / (k + 1)];
        return ((n % 2 ? -1 : 1) / PI) * now * exp(-u / 2);
      },
      numbers: (size) => oscillator.fock(size, n),
    };
  }
  const z0 = probe === "squeezed" ? Math.tanh(squeeze) : 0;
  // <x|D(β)S|0⟩ with S|0⟩ ∝ exp(−z a†²/2)|0⟩. Turning the state turns β by the angle and z by twice that.
  const gauss = (size, turn) => {
    const [zr, zi] = [z0 * cos(2 * turn), z0 * sin(2 * turn)];
    const [dr, di] = [1 - zr, -zi];
    const d2 = dr * dr + di * di;
    const [ar, ai] = [((1 + zr) * dr + zi * di) / d2, (zi * dr - (1 + zr) * di) / d2]; // A = (1 + z)/(1 − z)
    const by = quarterRoot * (1 - z0 * z0) ** 0.25 / d2 ** 0.25;
    const own = -Math.atan2(di, dr) / 2; // of 1/√(1 − z), whose real part is never below zero
    const [x0, p0] = [SQRT2 * size * cos(turn), SQRT2 * size * sin(turn)];
    return (x, out) => {
      const u = x - x0;
      const r = by * exp((-ar * u * u) / 2);
      const phase = own - (ai * u * u) / 2 + p0 * x - (x0 * p0) / 2;
      out[0] = r * cos(phase);
      out[1] = r * sin(phase);
    };
  };
  if (probe === "cat") {
    const [wr, wi] = { even: [1, 0], odd: [-1, 0], split: [0, 1] }[sign]; // |α⟩ + w|−α⟩
    const by = 1 / sqrt(2 + 2 * wr * exp(-2 * a * a));
    return {
      radius: SQRT2 * a,
      soft: 0.75,
      wave(turn) {
        const [one, two] = [gauss(a, turn), gauss(-a, turn)];
        const other = [0, 0];
        return (x, out) => {
          one(x, out);
          two(x, other);
          const [r, i] = out;
          out[0] = by * (r + wr * other[0] - wi * other[1]);
          out[1] = by * (i + wr * other[1] + wi * other[0]);
        };
      },
      map: (x, y) => {
        const s = SQRT2 * a;
        const g = exp(-y * y);
        return ((by * by) / PI) * g * (exp(-((x - s) ** 2)) + exp(-((x + s) ** 2)) + 2 * exp(-x * x) * (wr * cos(2 * s * y) - wi * sin(2 * s * y)));
      },
      numbers(size) {
        const v = oscillator.coherent(size, a);
        const out = zeros(size);
        for (let k = 0; k < size; k++) {
          const flip = k % 2 ? -1 : 1;
          out.re[k] = by * v.re[k] * (1 + wr * flip);
          out.im[k] = by * v.re[k] * wi * flip;
        }
        return out;
      },
    };
  }
  const r = probe === "squeezed" ? squeeze : 0;
  return {
    radius: SQRT2 * a,
    soft: max(0.75, exp(abs(r)) / SQRT2),
    wave: (turn) => gauss(a, turn),
    map: (x, y) => exp(-((x - SQRT2 * a) ** 2) * exp(2 * r) - y * y * exp(-2 * r)) / PI,
    numbers(size) {
      const v = oscillator.bright(size, a, r);
      const by = 1 / sqrt(Math.cosh(r));
      return { re: v.re.map((x) => x * by), im: v.im };
    },
  };
}

// --- how they meet ------------------------------------------------------------------------------------------------------------------------
/** Whether the light leaves the value that it reads alone. */
export const nondemolition = ({ coupling }) => coupling !== "swap";
/** The spin that the light reads: Jx or Jz. */
export const axisOf = ({ coupling }) => (coupling === "across" ? "x" : "z");
/** The strongest coupling that is offered. A push goes at most ten units each way, and an exchange ends before a few tens of quanta have gone over. */
export const strongest = ({ coupling, count }) => (coupling === "push" ? min(1.6, 20 / count) : coupling === "swap" ? min(1.6, 3.2 / sqrt(count)) : 1.6);

/**
 * The amplitude of the detector at q for atoms at m, as a function of m: ⟨q|e^{iφmG}|light⟩ with G = n for a phase shift and G = x for a push. The detector reads
 * q = x cos ϑ + y sin ϑ, which is x once the light is turned back by ϑ. m need not be a value that the atoms can have.
 */
export function meeting({ coupling, phase }, light, angle) {
  if (coupling !== "push") return (m) => light.wave(phase * m - angle);
  const still = light.wave(-angle);
  return (m) => { // a step by φm along y, which the turn has brought to (sin ϑ, cos ϑ)
    const [dx, dp] = [phase * m * sin(angle), phase * m * cos(angle)];
    return (x, out) => {
      still(x - dx, out);
      const w = dp * x - (dx * dp) / 2;
      const [c, s] = [cos(w), sin(w)];
      const [r, i] = out;
      out[0] = r * c - i * s;
      out[1] = r * s + i * c;
    };
  };
}
/** Half the length of the stretch of q that holds every wave, to parts in 10⁹. */
const extent = ({ coupling, phase, count }, light) => light.radius + (coupling === "push" ? (phase * count) / 2 : 0) + 6.6 * light.soft;

/**
 * What a weak pulse does, from how the wave changes with m at m = 0, or at `about`: `slope` of the mean reading, `mean` and `variance` of the reading, `gain` = [real, imaginary] with
 * log ψ(q) ≈ m · gain · (q − mean)/variance, `back` the variance of φG, which is how fast coherence fades, and `turn` its mean, which only turns the atoms.
 */
export function weakly(p, light, angle, about = 0) {
  const e = 1e-4;
  const at = meeting(p, light, angle);
  const [mid, up, down] = [at(about), at(about + e), at(about - e)];
  const long = extent(p, light);
  const [a, b, c] = [[0, 0], [0, 0], [0, 0]];
  const s = { mean: 0, square: 0, dr: 0, di: 0, qr: 0, qi: 0, dd: 0 };
  const n = Math.ceil(long / PIXEL);
  for (let i = -n; i <= n; i++) {
    const q = i * PIXEL;
    mid(q, a);
    up(q, b);
    down(q, c);
    const [ur, ui] = [(b[0] - c[0]) / (2 * e), (b[1] - c[1]) / (2 * e)];
    const [r, y] = [a[0] * ur + a[1] * ui, a[0] * ui - a[1] * ur]; // ψ* dψ/dm
    const weight = a[0] ** 2 + a[1] ** 2;
    s.mean += PIXEL * q * weight;
    s.square += PIXEL * q * q * weight;
    s.dr += PIXEL * r;
    s.di += PIXEL * y;
    s.qr += PIXEL * q * r;
    s.qi += PIXEL * q * y;
    s.dd += PIXEL * (ur * ur + ui * ui);
  }
  const gain = [s.qr - s.mean * s.dr, s.qi - s.mean * s.di].map((g) => (abs(g) < 1e-7 * phaseOf(p) ? 0 : g)); // a rounding error is no signal
  return { mean: s.mean, variance: s.square - s.mean ** 2, slope: 2 * gain[0], gain, turn: s.di, back: max(s.dd - s.di ** 2, 0) };
}

const phaseOf = ({ phase }) => abs(phase);

/** What the detector can say, with the amplitudes for every m that the light leaves alone. */
export class Meter {
  constructor(p) {
    this.p = p;
    const { count: n, detector = "quadrature" } = p;
    this.size = n + 1;
    this.light = lightOf(p);
    this.angle = (p.angle ?? 90) * RADIAN;
    this.counts = detector === "count";
    this.calm = nondemolition(p);
    this.axis = axisOf(p);
    const long = extent(p, this.light);
    if (this.calm) {
      const at = meeting(p, this.light, this.angle);
      this.waves = Array.from({ length: n + 1 }, (_, i) => at(n / 2 - i));
      this.weak = weakly(p, this.light, this.angle);
      this.turn = this.weak.turn;
    } else {
      this.exchange = new Exchange(p, this.light);
      this.levels = this.exchange.levels;
      this.turn = 2 * p.phase * this.light.numbers(this.exchange.levels).re.reduce((sum, _, k, v) => sum + (k ? v[k] * v[k - 1] * sqrt(k) : 0), 0); // 2φ⟨b⟩, about x
    }
    const half = Math.ceil((this.calm ? long : this.exchange.reach) / PIXEL);
    this.outcomes = this.counts ? null : Float64Array.from({ length: 2 * half + 1 }, (_, i) => (i - half) * PIXEL);
    this.step = this.counts ? 1 : PIXEL;
    if (this.calm) this.table = this.#table(half);
    if (this.counts) this.outcomes = Float64Array.from({ length: this.levels }, (_, i) => i);
  }
  /** ⟨q|u_m⟩ for each m and each outcome. */
  #table(half) {
    const { size, waves } = this;
    const long = 2 * half + 1;
    const out = zeros(size * long);
    const v = [0, 0];
    waves.forEach((wave, m) => {
      for (let i = 0; i < long; i++) {
        wave((i - half) * PIXEL, v);
        out.re[m * long + i] = v[0];
        out.im[m * long + i] = v[1];
      }
    });
    if (!this.counts) return out;
    // Photons are counted by laying number states over the wave. Their mean over all m says how many levels there can be.
    const reach = max(this.light.radius + (this.p.coupling === "push" ? (this.p.phase * this.p.count) / 2 : 0) + 5 * this.light.soft, 3);
    this.levels = Math.ceil(reach * reach / 2) + 2;
    const levels = Array.from({ length: long }, (_, i) => levelsAt((i - half) * PIXEL, this.levels));
    const by = zeros(size * this.levels);
    for (let m = 0; m < size; m++) {
      for (let k = 0; k < this.levels; k++) {
        let [x, y] = [0, 0];
        for (let i = 0; i < long; i++) {
          x += levels[i][k] * out.re[m * long + i];
          y += levels[i][k] * out.im[m * long + i];
        }
        // the wave stands along q, turned back by ϑ
        const [c, s] = [cos(k * this.angle), sin(k * this.angle)];
        by.re[m * this.levels + k] = PIXEL * (x * c - y * s);
        by.im[m * this.levels + k] = PIXEL * (y * c + x * s);
      }
    }
    return by;
  }
  /** Where the middle of the light is once atoms at m have turned or pushed it, [⟨x⟩, ⟨y⟩]. m need not be a value that the atoms can have. */
  middle(m) {
    const { p, light } = this;
    if (!this.still) {
      const n = Math.ceil((light.radius + 6.6 * light.soft) / PIXEL);
      this.still = [0, PI / 2].map((angle) => {
        const wave = light.wave(-angle);
        const v = [0, 0];
        let sum = 0;
        for (let i = -n; i <= n; i++) {
          wave(i * PIXEL, v);
          sum += PIXEL * i * PIXEL * (v[0] ** 2 + v[1] ** 2);
        }
        return sum;
      });
    }
    const [x, y] = this.still;
    if (p.coupling === "push") return [x, y + p.phase * m];
    const [c, s] = [cos(p.phase * m), sin(p.phase * m)];
    return [x * c - y * s, x * s + y * c];
  }
  /** The mean reading of a quadrature for atoms at m. */
  bend(m) {
    const [x, y] = this.middle(m);
    return x * cos(this.angle) + y * sin(this.angle);
  }
  /** One pulse through atoms in the state `v`, amplitudes by Jz, or a list of them for a mixture. */
  send(v) {
    return new Pulse(this, v);
  }
}

/** A pulse that has met the atoms, one state or a mixture. An exchange has `rows` with Ψ(m, q), one block after the other for a mixture, and m is Jz after it. */
class Pulse {
  constructor(meter, v) {
    this.meter = meter;
    const { size, calm, outcomes, table } = meter;
    this.state = meter.axis === "x" ? toX(v) : v;
    this.first_ = chances(this.state); // before it
    const long = outcomes.length;
    if (!calm) {
      this.joint = joined(list(v).map((one) => meter.exchange.of(one)));
      this.rows = meter.counts ? this.joint : meter.exchange.along(this.joint, meter.outcomes, meter.angle);
    }
    // P(m, q), and the chance of each outcome
    this.both = new Float32Array(size * long);
    this.density = new Float64Array(long);
    this.first = new Float64Array(long); // Σ m P(m, q)
    for (let m = 0; m < size; m++) {
      for (let i = 0, k = m * long; i < long; i++, k++) {
        let w = 0;
        if (calm) w = this.first_[m] * (table.re[k] ** 2 + table.im[k] ** 2);
        else for (let at = k; at < this.rows.re.length; at += size * long) w += this.rows.re[at] ** 2 + this.rows.im[at] ** 2;
        this.both[k] = w;
        this.density[i] += w;
        this.first[i] += w * ((size - 1) / 2 - m);
      }
    }
  }
  /** The outcome that a number from 0 to 1 draws. */
  draw(u) {
    let left = u * this.density.reduce((a, b) => a + b, 0);
    const n = this.density.length;
    for (let i = 0; i < n; i++) if ((left -= this.density[i]) < 0) return i;
    return n - 1;
  }
  /** The atoms once the detector has read outcome i. */
  after(i) {
    const { size, axis, calm, table } = this.meter;
    const long = this.density.length;
    let block = 0;
    const v = unit(like(this.state, (was) => {
      const out = zeros(size);
      for (let m = 0; m < size; m++) {
        if (calm) {
          const [x, y] = [table.re[m * long + i], table.im[m * long + i]];
          out.re[m] = was.re[m] * x - was.im[m] * y;
          out.im[m] = was.re[m] * y + was.im[m] * x;
        } else {
          out.re[m] = this.rows.re[(block * size + m) * long + i];
          out.im[m] = this.rows.im[(block * size + m) * long + i];
        }
      }
      block++;
      return out;
    }));
    return like(axis === "x" ? fromX(v) : v, (one) => this.#undone(one));
  }
  /** Without the turn that the mean of the light gives the atoms, if that is asked for. */
  #undone(v) {
    const { p, turn, axis, calm } = this.meter;
    if (p.shift !== "cancel" || !turn) return v;
    if (!calm) return spinState.aboutX(v, -turn);
    if (axis === "x") return fromX(spun(toX(v), turn));
    return spun(v, turn);
  }
  /** The atoms with the light left out: a density matrix by Jz. */
  atoms() {
    const { size, axis, p, turn, calm } = this.meter;
    const rho = { n: size, ...zeros(size * size) };
    if (calm) {
      const { re, im } = this.meter.overlaps;
      const was = matrixOf(this.state);
      for (let a = 0; a < size; a++) {
        for (let b = 0; b < size; b++) {
          const [x, y] = [was.re[a * size + b], was.im[a * size + b]];
          const d = abs(a - b);
          let [c, s] = [re[d], a <= b ? im[d] : -im[d]]; // m(a) − m(b) = b − a
          if (p.shift === "cancel") {
            const w = -turn * (b - a);
            [c, s] = [c * cos(w) - s * sin(w), s * cos(w) + c * sin(w)];
          }
          rho.re[a * size + b] = x * c - y * s;
          rho.im[a * size + b] = x * s + y * c;
        }
      }
      return axis === "x" ? matrixFromX(rho) : rho;
    }
    const long = this.meter.levels;
    for (let from = 0; from < this.joint.re.length; from += size * long) {
      let rows = { re: this.joint.re.subarray(from, from + size * long), im: this.joint.im.subarray(from, from + size * long) };
      if (p.shift === "cancel" && turn) rows = aboutX(rows, size, -turn); // each amount of light has its own state of the atoms, and all are turned alike
      for (let a = 0; a < size; a++) {
        for (let b = 0; b <= a; b++) {
          let [x, y] = [0, 0];
          for (let k = 0; k < long; k++) {
            const [i, j] = [a * long + k, b * long + k];
            x += rows.re[i] * rows.re[j] + rows.im[i] * rows.im[j];
            y += rows.im[i] * rows.re[j] - rows.re[i] * rows.im[j];
          }
          rho.re[a * size + b] += x;
          rho.im[a * size + b] += y;
          if (a === b) continue;
          rho.re[b * size + a] += x;
          rho.im[b * size + a] -= y;
        }
      }
    }
    return rho;
  }
  /** The Wigner function of the light with the atoms left out, on `points` × `points` from −reach to reach: x along, y up from the first row. */
  lightMap(reach, points) {
    const { size, calm, light, p } = this.meter;
    if (!calm) return this.meter.exchange.map(this.joint, reach, points);
    const out = new Float32Array(points * points);
    const step = (2 * reach) / (points - 1);
    const weights = this.first_;
    for (let m = 0; m < size; m++) {
      const w = weights[m];
      if (w < 1e-7) continue;
      const by = p.phase * ((size - 1) / 2 - m);
      const [c, s, d] = p.coupling === "push" ? [1, 0, by] : [cos(by), sin(by), 0];
      for (let i = 0, k = 0; i < points; i++) {
        const y = -reach + i * step - d;
        for (let j = 0; j < points; j++, k++) {
          const x = -reach + j * step;
          out[k] += w * light.map(x * c + y * s, y * c - x * s);
        }
      }
    }
    return out;
  }
}
const joined = (all) => (all.length === 1 ? all[0] : Object.fromEntries(["re", "im"].map((part) => {
  const out = new Float64Array(all.length * all[0].re.length);
  all.forEach((v, i) => out.set(v[part], i * v[part].length));
  return [part, out];
})));
/** e^{−i·turn·m} on each amplitude: a turn about the axis that m belongs to. */
export function spun(v, turn) {
  const j = (v.re.length - 1) / 2;
  const out = zeros(v.re.length);
  for (let i = 0; i < v.re.length; i++) {
    const [c, s] = [cos(turn * (j - i)), -sin(turn * (j - i))];
    out.re[i] = v.re[i] * c - v.im[i] * s;
    out.im[i] = v.re[i] * s + v.im[i] * c;
  }
  return out;
}
/** ⟨u_n|u_m⟩, which depends on m − n = 0, 1, … N only: what is left of the coherence between two values once the light is gone. */
Object.defineProperty(Meter.prototype, "overlaps", {
  get() {
    if (this.kept_) return this.kept_;
    const { p, size, light } = this;
    const out = zeros(size);
    const at = meeting(p, light, 0);
    const n = Math.ceil(extent(p, light) / PIXEL);
    const [a, b] = [[0, 0], [0, 0]];
    for (let d = 0; d < size; d++) {
      const [up, down] = [at(d / 2), at(-d / 2)];
      for (let i = -n; i <= n; i++) {
        up(i * PIXEL, a);
        down(i * PIXEL, b);
        out.re[d] += PIXEL * (a[0] * b[0] + a[1] * b[1]);
        out.im[d] += PIXEL * (a[1] * b[0] - a[0] * b[1]);
      }
    }
    return (this.kept_ = out);
  },
});

// --- an exchange of quanta ----------------------------------------------------------------------------------------------------------------
/** e^{−iφ(J₊b + J₋b†)} on atoms and light together, in number states of the light: a quantum less in the light is an atom more on the left. */
class Exchange {
  constructor({ count, phase }, light) {
    this.size = count + 1;
    this.phase = phase;
    // As many levels as the light has, and as many more as the atoms can add in this time.
    let levels = 16;
    const lost = (n) => 1 - chances(light.numbers(n)).reduce((a, b) => a + b, 0);
    while (lost(levels) > 1e-12 && levels < 200) levels += 8;
    const own = levels;
    const brightest = sqrt(own) * phase; // atoms go over like sin²(φ√n), and out of an empty mode by the exponential of a burst
    this.levels = own + Math.ceil(min(count, count * min(1, brightest ** 2 + (phase ** 2 * count) / 2) + 12));
    this.start = light.numbers(this.levels);
    this.reach = sqrt(2 * this.levels) + 2.5;
  }
  /** The amplitudes C(m, k) with k photons, by Chebyshev's polynomials of H. */
  of(v) {
    const { size, levels, phase, start } = this;
    const j = (size - 1) / 2;
    const long = size * levels;
    let now = zeros(long);
    for (let m = 0; m < size; m++) {
      for (let k = 0; k < levels; k++) {
        now.re[m * levels + k] = v.re[m] * start.re[k] - v.im[m] * start.im[k];
        now.im[m * levels + k] = v.re[m] * start.im[k] + v.im[m] * start.re[k];
      }
    }
    const roots = Float64Array.from({ length: levels }, (_, k) => sqrt(k));
    const up = Float64Array.from({ length: size }, (_, i) => (i ? sqrt(j * (j + 1) - (j - i) * (j - i + 1)) : 0)); // ⟨i − 1|J₊|i⟩
    const bound = 2 * max(...up) * sqrt(levels) + 1e-9;
    const act = (f, before, by, out) => { // out = by · H f − before
      for (const part of ["re", "im"]) {
        const [x, y, o] = [f[part], before?.[part], out[part]];
        for (let i = 0; i < size; i++) {
          const [a, b] = [by * up[i], i + 1 < size ? by * up[i + 1] : 0];
          for (let k = 0, at = i * levels; k < levels; k++, at++) {
            let sum = 0;
            if (i && k) sum += a * roots[k] * x[at - levels - 1]; // an atom went right and gave a photon
            if (b && k + 1 < levels) sum += b * roots[k + 1] * x[at + levels + 1]; // one went left and took one
            o[at] = y ? sum - y[at] : sum;
          }
        }
      }
    };
    const z = phase * bound;
    const J = bessel(z);
    const out = { re: now.re.map((x) => J[0] * x), im: now.im.map((x) => J[0] * x) };
    let last = now;
    now = zeros(long);
    act(last, null, 1 / bound, now);
    let spare = zeros(long);
    for (let k = 1; k < J.length; k++) {
      const w = 2 * J[k];
      const [c, s] = [[1, 0], [0, -1], [-1, 0], [0, 1]][k % 4]; // (−i)^k
      for (let i = 0; i < long; i++) {
        out.re[i] += w * (c * now.re[i] - s * now.im[i]);
        out.im[i] += w * (c * now.im[i] + s * now.re[i]);
      }
      act(now, last, 2 / bound, spare);
      [last, now, spare] = [now, spare, last];
    }
    return out;
  }
  /** Σ_k C(m, k) ⟨q|k⟩, with ⟨q|k⟩ = e^{−ikϑ} h_k(q). */
  along(joint, outcomes, angle) {
    const { levels } = this;
    const size = joint.re.length / levels;
    const long = outcomes.length;
    const out = zeros(size * long);
    const turned = zeros(size * levels);
    for (let m = 0; m < size; m++) {
      for (let k = 0; k < levels; k++) {
        const at = m * levels + k;
        const [c, s] = [cos(k * angle), -sin(k * angle)];
        turned.re[at] = joint.re[at] * c - joint.im[at] * s;
        turned.im[at] = joint.re[at] * s + joint.im[at] * c;
      }
    }
    for (let i = 0; i < long; i++) {
      const h = levelsAt(outcomes[i], levels);
      for (let m = 0; m < size; m++) {
        let [x, y] = [0, 0];
        for (let k = 0, at = m * levels; k < levels; k++, at++) {
          x += h[k] * turned.re[at];
          y += h[k] * turned.im[at];
        }
        out.re[m * long + i] = x;
        out.im[m * long + i] = y;
      }
    }
    return out;
  }
  /** W(x, y) = (1/π) ∫ ds e^{−2ixs} Σ_m ψ_m*(y + s) ψ_m(y − s), with ψ_m the wave along y. */
  map(joint, reach, points) {
    const h = min(0.1, PI / (4 * reach));
    const each = max(1, Math.round((2 * reach) / (points - 1) / h));
    const step = (2 * reach) / (points - 1) / each;
    const out = Math.ceil(this.reach / step);
    const middle = ((points - 1) / 2) * each;
    const half = max(out, middle);
    const ys = Float64Array.from({ length: 2 * half + 1 }, (_, i) => (i - half) * step);
    const { re, im } = this.along(joint, ys, PI / 2);
    const long = ys.length;
    const map = new Float32Array(points * points);
    for (let i = 0; i < points; i++) {
      const at = half - middle + i * each;
      const most = min(at, long - 1 - at);
      const [a, b] = [new Float64Array(most + 1), new Float64Array(most + 1)];
      for (let m = 0; m < re.length / long; m++) {
        const row = m * long + at;
        for (let k = 0; k <= most; k++) {
          const [p, q] = [row + k, row - k];
          a[k] += re[p] * re[q] + im[p] * im[q];
          b[k] += re[p] * im[q] - im[p] * re[q];
        }
      }
      for (let j = 0; j < points; j++) {
        const w = 2 * (-reach + (2 * reach * j) / (points - 1)) * step;
        // cos and sin of kw by their own recursion
        const [cw, sw] = [cos(w), sin(w)];
        let [c, s, sum] = [cw, sw, a[0]];
        for (let k = 1; k <= most; k++) {
          sum += 2 * (a[k] * c + b[k] * s);
          [c, s] = [c * cw - s * sw, s * cw + c * sw];
        }
        map[i * points + j] = (sum * step) / PI;
      }
    }
    return map;
  }
}
/** Bessel's J_0 … J_k at z, as far as they matter, by the recursion downwards. */
export function bessel(z) {
  const top = 2 * Math.ceil((z + 12 * Math.cbrt(max(z, 1)) + 16) / 2);
  const J = new Float64Array(top + 2);
  J[top] = 1e-280;
  for (let k = top; k > 0; k--) {
    J[k - 1] = ((2 * k) / max(z, 1e-12)) * J[k] - J[k + 1];
    if (abs(J[k - 1]) > 1e200) for (let i = k - 1; i <= top; i++) J[i] *= 1e-200;
  }
  let sum = J[0];
  for (let k = 2; k <= top; k += 2) sum += 2 * J[k];
  const out = Array.from(J, (v) => v / sum);
  let last = out.length - 1;
  while (last > 0 && abs(out[last]) < 1e-13) last--;
  return out.slice(0, last + 1);
}
