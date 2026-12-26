// Nonlinear crystals: refractive indices, phase matching, photon pairs and frequency doubling.
// Which colours a crystal makes of a laser's, in which directions, how the two photons of a pair hang together, and how many there are.
// In JavaScript only: it stands beside qmkit.js and is no part of the library that every implementation has. docs/spdc.md says more.
//
//     import { cut, matchAngle, colours } from "./crystals.js";
//     const angle = matchAngle({ crystal: "bbo", type: "I" }, { pump: 0.405 });            // 0.504 rad, 28.9°
//     const it = cut({ crystal: "ktp", type: "0", period: 3.5, temperature: 40 });
//     colours(it, { pump: 0.405 });                                                          // [0.795…, 0.825…]
//
// Lengths are in micrometres, times in femtoseconds, angular frequencies in rad/fs, angles in radians and temperatures in °C.
// In the laboratory frame light runs along z. An optic axis lies in the plane of x and z, and `angle` is between it and z.

/** The speed of light, in micrometres per femtosecond. */
export const LIGHT = 0.299792458;
const TWO_PI = 2 * Math.PI;
/** Between a wavelength in vacuum and its angular frequency, either way. */
export const turn = (v) => (TWO_PI * LIGHT) / v;

const { cos, exp, sin, sqrt } = Math;
const square = (v) => v * v;

// --- what is measured of each crystal ---------------------------------------------------------------------------------------------
/** n² = a + b/(λ² − c) + … for each `[b, c]`. */
const poles = (a, ...list) => (s) => list.reduce((sum, [b, c]) => sum + b / (s - c), a);
/** The same from terms printed as b λ²/(λ² − c). */
const sellmeier = (a, ...list) => poles(list.reduce((sum, [b]) => sum + b, a), ...list.map(([b, c]) => [b * c, c]));
/** Gayer's: every coefficient but the last two moves with the temperature. */
const gayer = ([a1, a2, a3, a4, a5, a6], [b1, b2, b3, b4]) => (s, T) => {
  const f = (T - 24.5) * (T + 570.82);
  return a1 + b1 * f + (a2 + b2 * f) / (s - square(a3 + b3 * f)) + (a4 + b4 * f) / (s - a5 * a5) - a6 * s;
};
/** How far an index moves with temperature, Emanueli and Arie's: two polynomials in 1/λ. */
const warm = (first, second) => (l, T) => {
  const [t, x] = [T - 25, 1 / l];
  const at = (a) => a[0] + x * (a[1] + x * (a[2] + x * a[3]));
  return 1e-6 * t * at(first) + 1e-8 * t * t * at(second);
};
const freeze = (o) => {
  for (const v of Object.values(o)) if (v && typeof v === "object") freeze(v);
  return Object.freeze(o);
};
/**
 * The crystals. `square` has n² of each polarisation against λ² (and T), `shift` what warmth adds to n. `from` and `to` bound the wavelengths that were
 * measured. `types` names the polarisations of pump, signal and idler, and `d`, in pm/V, the coefficient that joins them where the light runs along a
 * principal axis. `grows` is the thermal expansion along the light, for the poling.
 */
export const crystals = freeze({
  bbo: {
    name: "BBO", formula: "β-BaB₂O₄", from: 0.188, to: 5.2,
    square: {
      o: sellmeier(1, [0.90291, 0.003926], [0.83155, 0.018786], [0.76536, 60.01]),
      e: sellmeier(1, [1.151075, 0.007142], [0.21803, 0.02259], [0.656, 263]),
    },
    types: { I: ["e", "o", "o"], II: ["e", "e", "o"] },
    source: "Tamošauskas et al., Opt. Mater. Express 8, 1410 (2018)",
  },
  kdp: {
    name: "KDP", formula: "KH₂PO₄", from: 0.214, to: 1.53,
    square: {
      o: (s) => sellmeier(2.259276, [13.00522, 400])(s) + 0.01008956 / (s - 0.0129426),
      e: (s) => sellmeier(2.132668, [3.2279924, 400])(s) + 0.008637494 / (s - 0.012281),
    },
    types: { I: ["e", "o", "o"], II: ["e", "e", "o"] },
    source: "Zernike, J. Opt. Soc. Am. 54, 1215 (1964)",
  },
  ktp: {
    name: "KTP", formula: "KTiOPO₄", from: 0.43, to: 3.54, poled: true, coldest: 20, hottest: 150,
    square: {
      x: poles(3.291, [0.0414, 0.03978], [9.35522, 31.45571]),
      y: poles(3.45018, [0.04341, 0.04597], [16.98825, 39.43799]),
      z: poles(4.59423, [0.06206, 0.04763], [110.80672, 86.12171]),
    },
    shift: {
      y: warm([6.2897, 6.3061, -6.0629, 2.6486], [-0.14445, 2.2244, -3.577, 1.347]),
      z: warm([9.9587, 9.9228, -8.9603, 4.101], [-1.1882, 10.459, -9.8136, 3.1481]),
    },
    grows: [6.7e-6, 1.1e-8],
    types: { 0: ["z", "z", "z"], II: ["y", "y", "z"] },
    d: { 0: 14.6, II: 3.7 },
    source: "Kato and Takaoka, Appl. Opt. 41, 5040 (2002); warmth: Emanueli and Arie, Appl. Opt. 42, 6661 (2003)",
  },
  mgln: {
    name: "MgO:LiNbO₃", formula: "LiNbO₃ with 5% MgO", from: 0.5, to: 4, poled: true, coldest: 20, hottest: 200,
    square: {
      o: gayer([5.653, 0.1185, 0.2091, 89.61, 10.85, 0.0197], [7.941e-7, 3.134e-8, -4.641e-9, -2.188e-6]),
      e: gayer([5.756, 0.0983, 0.202, 189.32, 12.52, 0.0132], [2.86e-6, 4.7e-8, 6.113e-8, 1.516e-4]),
    },
    grows: [1.54e-5, 5.3e-9],
    types: { 0: ["e", "e", "e"] },
    d: { 0: 25 },
    source: "Gayer et al., Appl. Phys. B 91, 343 (2008), with its erratum 94, 367 (2009)",
  },
});
const known = (name) => {
  if (!Object.hasOwn(crystals, name)) throw new RangeError(`crystals: "${name}" is not one of ${Object.keys(crystals).join(", ")}`);
  return crystals[name];
};

/** Recorded index-model provenance and domain for nominal wavelengths (µm) and temperature (°C).
 * Metadata only: no index evaluation, spectrum validation, uncertainty estimation or numerical change.
 * Temperature bounds in the records are the lab's limits, not certified temperature fit domains.
 */
export function modelDomain(crystal, { wavelengths = [], temperature = null } = {}) {
  const { from, to, coldest, hottest, source } = known(crystal);
  const valid = wavelengths.every((v) => Number.isFinite(v) && v > 0);
  return {
    source, wavelengthRange: [from, to],
    wavelength: !valid ? "unavailable" : !wavelengths.length ? "unknown" : wavelengths.some((v) => v < from || v > to) ? "outside" : "within",
    temperatureRange: coldest === undefined ? null : [coldest, hottest],
    temperature: temperature === null ? "unknown" : !Number.isFinite(temperature) ? "unavailable" : coldest === undefined ? "unknown" : temperature < coldest || temperature > hottest ? "outside-lab" : "within-lab",
    temperatureFit: "unknown", uncertainty: null,
  };
}

/** The refractive index for light of one polarisation, `"o"` and `"e"` or `"x"`, `"y"` and `"z"`, at a wavelength in vacuum. */
export function index(crystal, polarisation, wavelength, temperature = 25) {
  const it = known(crystal);
  const of = it.square[polarisation];
  if (!of) throw new RangeError(`crystals: ${it.name} has the polarisations ${Object.keys(it.square).join(", ")}, not "${polarisation}"`);
  return sqrt(of(wavelength * wavelength, temperature)) + (it.shift?.[polarisation]?.(wavelength, temperature) ?? 0);
}

// --- a crystal as it is cut -------------------------------------------------------------------------------------------------------
/**
 * kz of a wave in a crystal with one optic axis, at an angle to z, for given kx and ky. For the ordinary wave it is √(k² − q²). For the other the root of
 * (k·a)²/n_o² + (k² − (k·a)²)/n_e² = (ω/c)², with `a` along the axis.
 */
function uniaxial(polarisation, no, ne, k0, angle) {
  if (polarisation === "o") {
    const all = square(no * k0);
    return (x, y) => sqrt(all - x * x - y * y);
  }
  const [s, c, flat] = [sin(angle), cos(angle), 1 / (ne * ne)];
  const by = 1 / (no * no) - flat;
  const A = c * c * by + flat;
  const [Bx, Cx] = [s * c * by, s * s * by + flat];
  return (x, y) => {
    const b = Bx * x;
    return (sqrt(b * b - A * (Cx * x * x + flat * y * y - k0 * k0)) - b) / A;
  };
}
/** The same in a crystal with three indices, for light close to its x axis: the lab's z is its x, the lab's x its z, and y is y. Fresnel's equation, solved for kz². */
function biaxial(polarisation, [nx, ny, nz], k0) {
  const [a, b, c, k2] = [nx * nx, ny * ny, nz * nz, k0 * k0];
  const way = polarisation === "z" ? 1 : -1; // the slower wave has the larger k
  const middle = k2 * a * (b + c);
  const last = k2 * k2 * a * b * c;
  return (x, y) => {
    const [z2, y2] = [x * x, y * y];
    const P = y2 + z2;
    const Q = b * y2 + c * z2;
    const B = Q + a * P - middle;
    const D = P * Q - k2 * (b * (a + c) * y2 + c * (a + b) * z2) + last;
    return sqrt((way * sqrt(Math.max(B * B - 4 * a * D, 0)) - B) / (2 * a));
  };
}

/** What `fallBy` needs for a wave with one optic axis. */
function uniaxialFall(polarisation, no, ne, k0, angle) {
  if (polarisation === "o") return [0, 1, 1, 0, no * k0, 1, 0, 0];
  const [s, c, flat] = [sin(angle), cos(angle), 1 / (ne * ne)];
  const by = 1 / (no * no) - flat;
  const A = c * c * by + flat;
  return [0, flat / (no * no), A * flat, s * c * by, sqrt(A) * k0, 1 / A, 0, 0];
}
/** And with three indices. */
function biaxialFall(polarisation, [nx, ny, nz], k0) {
  const [a, b, c] = [nx * nx, ny * ny, nz * nz];
  const way = polarisation === "z" ? 1 : -1;
  return [1, k0 * k0 * a * (c - b), a - b, a - c, (a + b) / (2 * a), (a + c) / (2 * a), way / (2 * a), k0 * sqrt(polarisation === "z" ? c : b)];
}
/**
 * kz(0, 0) − kz(x, y) from the eight numbers that `Cut.fall` gives, in a form that never takes one large number from another nearly as large. So it is good even in single precision, as on a
 * graphics card, where the plain difference would be lost: in a crystal of 20 mm Δk·L is the rest of numbers above 10⁵. The numbers go with x and y as `scaled` says.
 */
export function fallBy(v, x, y) {
  const [xx, yy] = [x * x, y * y];
  if (v[0] === 0) {
    const t = v[1] * xx + v[2] * yy;
    return (t / (v[4] + sqrt(v[4] * v[4] - t)) + v[3] * x) * v[5];
  }
  const [F, G] = [v[2] * yy, v[3] * xx];
  const more = 2 * v[1] * (F - G) - (F + G) * (F + G);
  const w = (v[6] * more) / (Math.abs(v[1]) + sqrt(Math.max(v[1] * v[1] - more, 0))) + v[4] * yy + v[5] * xx;
  return w / (v[7] + sqrt(v[7] * v[7] - w));
}
/** Those numbers for x and y in another unit, `by` of the old ones to one of it, which may be negative. */
export const scaled = ([kind, a, b, c, d, e, f, g], by) => (kind ? [kind, a, b * by * by, c * by * by, d * by * by, e * by * by, f, g] : [kind, a * by * by, b * by * by, c * by, d, e, f, g]);

/** A crystal that has been cut, poled and brought to a temperature. `cut()` makes one. */
export class Cut {
  constructor({ crystal, type, angle = Math.PI / 2, period = Infinity, temperature = 25 }) {
    const it = known(crystal);
    if (!Object.hasOwn(it.types, type)) throw new RangeError(`crystals: ${it.name} has the types ${Object.keys(it.types).join(", ")} here, not "${type}"`);
    if (!(period > 0)) throw new RangeError("crystals: a poling period is a length above 0, or Infinity for none");
    Object.assign(this, { crystal, type, angle, period, temperature, of: it });
    [this.pump, this.signal, this.idler] = it.types[type];
    const [a, b] = it.grows ?? [0, 0];
    const t = temperature - 25;
    /** 2π over the poling period as it is at this temperature. */
    this.grating = Number.isFinite(period) ? TWO_PI / (period * (1 + a * t + b * t * t)) : 0;
  }
  /** Says what kz is for each kx and ky, for one polarisation and angular frequency. Lengths are in µm, so all are in 1/µm. */
  wave(polarisation, omega) {
    const n = (p) => index(this.crystal, p, turn(omega), this.temperature);
    const k0 = omega / LIGHT;
    return this.of.square.o ? uniaxial(polarisation, n("o"), n("e"), k0, this.angle) : biaxial(polarisation, ["x", "y", "z"].map(n), k0);
  }
  /** Eight numbers from which `fallBy` says how much kz falls short of its value straight ahead. */
  fall(polarisation, omega) {
    const n = (p) => index(this.crystal, p, turn(omega), this.temperature);
    const k0 = omega / LIGHT;
    return this.of.square.o ? uniaxialFall(polarisation, n("o"), n("e"), k0, this.angle) : biaxialFall(polarisation, ["x", "y", "z"].map(n), k0);
  }
  /** k along z, for light that runs straight through. */
  k(polarisation, omega) {
    // Along a principal axis, and for the ordinary wave, that is the index itself
    if (this.of.square.x || polarisation === "o") return (index(this.crystal, polarisation, turn(omega), this.temperature) * omega) / LIGHT;
    return this.wave(polarisation, omega)(0, 0);
  }
  /** The index that such light sees. */
  index(polarisation, wavelength) {
    const omega = turn(wavelength);
    return (this.k(polarisation, omega) * LIGHT) / omega;
  }
  /** c over the speed of a pulse: c dk/dω, by differences of the fourth order. */
  groupIndex(polarisation, wavelength) {
    const omega = turn(wavelength);
    const h = 1e-3 * omega;
    const k = (i) => this.k(polarisation, omega + i * h);
    return (LIGHT * (8 * (k(1) - k(-1)) - (k(2) - k(-2)))) / (12 * h);
  }
  /** d²k/dω² in fs²/µm, by which pulses spread. */
  dispersion(polarisation, wavelength) {
    const omega = turn(wavelength);
    const h = 4e-3 * omega;
    const k = (i) => this.k(polarisation, omega + i * h);
    return (16 * (k(1) + k(-1)) - (k(2) + k(-2)) - 30 * k(0)) / (12 * h * h);
  }
  /** The angle between the way that the energy takes and k, in the plane of the optic axis: −∂kz/∂kx. */
  walkOff(polarisation, wavelength) {
    const at = this.wave(polarisation, turn(wavelength));
    const h = 1e-3 * at(0, 0);
    return Math.atan(-(at(h, 0) - at(-h, 0)) / (2 * h));
  }
  /** Which way round the poling helps, for pairs near `signal`: +1 or −1, or 0 without poling. */
  order(pump, signal = 2 * pump) {
    if (!this.grating) return 0;
    const [p, s] = [turn(pump), turn(signal)];
    return this.k(this.pump, p) - this.k(this.signal, s) - this.k(this.idler, p - s) < 0 ? -1 : 1;
  }
  /**
   * Δk, what is missing along z when a pump photon becomes a pair, in 1/µm: k_pump − k_signal − k_idler − 2π/period. The signal has the frequency `signal` and
   * the sideways wave vector `[x, y]`. The idler has the rest of the pump's frequency, and `other` sideways, which is the opposite unless the pump has some itself.
   */
  mismatch(pump, signal, [x, y] = [0, 0], other = [-x, -y]) {
    const p = this.wave(this.pump, pump)(x + other[0], y + other[1]);
    return p - this.wave(this.signal, signal)(x, y) - this.wave(this.idler, pump - signal)(...other) - this.order(turn(pump)) * this.grating;
  }
}
export const cut = (options) => new Cut(options);

/** The angle outside the crystal of light with this much sideways wave vector, which the flat face keeps. NaN if it cannot leave. */
export const outside = (sideways, omega) => Math.asin((sideways * LIGHT) / omega);
/** And back. */
export const sideways = (angle, omega) => (omega * sin(angle)) / LIGHT;

// --- phase matching ---------------------------------------------------------------------------------------------------------------
/** All roots of f between a and b that a walk of n steps can tell apart. */
function roots(f, a, b, n = 200) {
  const out = [];
  let [x, y] = [a, f(a)];
  for (let i = 1; i <= n; i++) {
    const [u, v] = [a + ((b - a) * i) / n, f(a + ((b - a) * i) / n)];
    if (y === 0) out.push(x);
    else if (y * v < 0) {
      let [low, high] = [x, u];
      for (let j = 0; j < 60; j++) {
        const m = (low + high) / 2;
        if (f(m) * y > 0) low = m;
        else high = m;
      }
      out.push((low + high) / 2);
    }
    [x, y] = [u, v];
  }
  return out;
}
/** The angle of the optic axis at which a pump makes pairs with this signal straight ahead, or null if there is none. Wavelengths are in vacuum. */
export function matchAngle(options, { pump, signal = 2 * pump }) {
  const [p, s] = [turn(pump), turn(signal)];
  return roots((angle) => cut({ ...options, angle }).mismatch(p, s), 0.01, Math.PI / 2, 60)[0] ?? null;
}
/** The poling period, as it is at 25 °C, that does the same. */
export function matchPeriod(options, { pump, signal = 2 * pump }) {
  const bare = cut({ ...options, period: Infinity });
  const missing = Math.abs(bare.mismatch(turn(pump), turn(signal)));
  const unit = cut({ ...options, period: 1 });
  return unit.grating / missing;
}
/** The temperature that does the same, within what the crystal's formulas are for, or null. */
export function matchTemperature(options, { pump, signal = 2 * pump }) {
  const { coldest, hottest } = known(options.crystal);
  if (coldest === undefined) return null;
  const [p, s] = [turn(pump), turn(signal)];
  return roots((temperature) => cut({ ...options, temperature }).mismatch(p, s), coldest, hottest, 40)[0] ?? null;
}
/** The wavelengths of all signal photons that a pump makes straight ahead, between two wavelengths. Those of the idlers are `1/(1/pump − 1/signal)`. */
export function colours(it, { pump, from = 1.15 * pump, to = 8 * pump }) {
  const p = turn(pump);
  return roots((s) => it.mismatch(p, s), turn(to), turn(from), 400).map(turn).reverse();
}
/** The angles outside the crystal, to one side of the pump, at which signal photons of this wavelength come out. The side is an angle about z, from x. */
export function ring(it, { pump, signal = 2 * pump, side = 0, most = 0.35 }) {
  const [p, s] = [turn(pump), turn(signal)];
  const [cx, cy] = [cos(side), sin(side)];
  return roots((angle) => {
    const q = sideways(angle, s);
    return it.mismatch(p, s, [q * cx, q * cy]);
  }, 1e-6, most, 400);
}

// --- how sharply it has to match --------------------------------------------------------------------------------------------------
const sinc = (x) => (Math.abs(x) < 1e-4 ? 1 - (x * x) / 6 : sin(x) / x);
/**
 * What is left of the amplitude at a mismatch Δk over a length: sin(x)/x with x = Δk·length/2 for a crystal that is alike all along, as the sum of what each slice
 * gives. `"gauss"` is for a crystal whose domains let the strength rise and fall as a Gaussian with the same mean square distance from the middle: e^(−x²/6).
 */
export const matching = (x, profile = "even") => (profile === "gauss" ? exp((-x * x) / 6) : sinc(x));

const REACH = 40;
const FINE = 0.02;
const tables = {};
/** The areas under the square of it, from 0 to each multiple of `FINE`, and the areas under those. */
export function tableOf(profile) {
  if (tables[profile]) return tables[profile];
  const n = REACH / FINE;
  const [once, twice] = [new Float64Array(n + 2), new Float64Array(n + 2)];
  for (let i = 0; i <= n; i++) {
    const [a, m, b] = [i * FINE, (i + 0.5) * FINE, (i + 1) * FINE].map((v) => square(matching(v, profile)));
    once[i + 1] = once[i] + ((a + 4 * m + b) * FINE) / 6;
    // Simpson's rule again, with the half step from the parabola through the three
    twice[i + 1] = twice[i] + (FINE * (once[i] + 4 * (once[i] + ((5 * a + 8 * m - b) * FINE) / 24) + once[i + 1])) / 6;
  }
  return (tables[profile] = [once, twice]);
}
const look = (table, v) => {
  const at = v / FINE;
  const i = Math.floor(at);
  return table[i] + (at - i) * (table[i + 1] - table[i]);
};
/**
 * The area under the square of `matching` from 0 to x: for a crystal that is alike all along ∫ sin²u/u² du, which is Si(2x) − sin²x/x. With a `blur`, the mean of that over all places
 * within so much of x. Differences of it say how bright a stretch of colours or directions is, for a picture whose points are coarser than its lines.
 */
export function matchingArea(x, blur = 0, profile = "even") {
  const [once, twice] = tableOf(profile);
  const v = Math.abs(x);
  const [all, tail] = profile === "gauss" ? [sqrt(3 * Math.PI) / 2, 0] : [Math.PI / 2, 1 / 2]; // from 0 to the end, and what is missing at w is tail/w
  if (blur > 0.02) {
    const under = (u) => {
      const w = Math.abs(u);
      return w < REACH ? look(twice, w) : twice[REACH / FINE] + all * (w - REACH) - tail * Math.log(w / REACH);
    };
    return (under(x + blur) - under(x - blur)) / (2 * blur);
  }
  const y = v >= REACH ? all - tail / v : look(once, v);
  return x < 0 ? -y : y;
}
/** The mean of that square between two mismatches. */
export function meanMatching(a, b, profile = "even") {
  return Math.abs(b - a) < 0.05 ? square(matching((a + b) / 2, profile)) : (matchingArea(b, 0, profile) - matchingArea(a, 0, profile)) / (b - a);
}

// --- the two photons of a pair ----------------------------------------------------------------------------------------------------
const FWHM = 2 * sqrt(2 * Math.log(2));
/** The standard deviation in rad/fs of a spectrum whose full width at half its height is `width`, in µm of wavelength. */
export const spreadOf = (wavelength, width) => (TWO_PI * LIGHT * width) / (wavelength * wavelength * FWHM);

/**
 * The amplitude of a pair with the frequencies s and i, apart from a constant. `width` is that of a pulsed pump, the full width at half height in µm of wavelength, and
 * `filter` that of a filter for each photon, centred on `signal` and its partner. `q` is the sideways wave vector of the signal, and the idler has the opposite one.
 * Phases are those of pairs that leave the middle of the crystal at time 0, so the amplitude is real, and turns negative beside the main lobe.
 */
export function pairOf(it, { pump, width, length, signal = 2 * pump, q = [0, 0], filter = Infinity, profile = "even" }) {
  const p = turn(pump);
  const s0 = turn(signal);
  const wide = spreadOf(pump, width);
  const [fs, fi] = [spreadOf(signal, filter), spreadOf(turn(p - s0), filter)];
  const minus = [-q[0], -q[1]];
  const G = it.order(pump, signal) * it.grating;
  const of = (polarisation, side) => {
    const kept = new Map();
    return (w) => {
      let v = kept.get(w);
      if (v === undefined) kept.set(w, (v = it.wave(polarisation, w)(...side)));
      return v;
    };
  };
  const [kp, ks, ki] = [of(it.pump, [0, 0]), of(it.signal, q), of(it.idler, minus)];
  const through = (v, spread) => (Number.isFinite(spread) ? exp(-square(v / spread) / 4) : 1);
  return {
    p, s0, i0: p - s0, wide, fs, fi, length, profile,
    /** The furthest that either photon may be from the middle: 1/4 beyond the longest wavelength measured, or to the pump's half. */
    most: Math.min(s0, p - s0) - Math.min(turn(1.25 * it.of.to), 0.5 * Math.min(s0, p - s0)),
    /** Δk·length/2 */
    lag: (s, i) => ((kp(s + i) - ks(s) - ki(i) - G) * length) / 2,
    /** The most that Δk·length/2 changes per rad/fs, of either photon, on a square that goes `far` to each side: a grid has to be finer than what that turns by about 2. */
    steep(far) {
      const h = 1e-6;
      return Math.max(...[-far, 0, far].flatMap((v) => {
        const [s, i] = [s0 + v, p - s0 - v];
        return [this.lag(s + h, i) - this.lag(s - h, i), this.lag(s, i + h) - this.lag(s, i - h)].map((d) => Math.abs(d) / (2 * h));
      }));
    },
    amplitude(s, i) {
      return exp(-square((s + i - p) / wide) / 4) * matching(this.lag(s, i), profile) * through(s - s0, fs) * through(i - this.i0, fi);
    },
    /** How far apart in time signal and idler leave the crystal if they start in its middle, as a phase: what an exchange of their colours changes. */
    twist: (s, i) => ((ks(s) + ki(i) - ks(i) - ki(s)) * length) / 2,
  };
}
/**
 * How far from the middle the signal's frequency reaches, in rad/fs, for a pump of one colour: to where a stretch as long as the way there has nothing above `least` of the
 * highest. Other colours for which the crystal happens to match as well, further off, are not counted.
 */
export function reachOf(pair, least = 0.02) {
  const { s0, i0, fs, fi, most } = pair;
  const f = (v) => square(matching(pair.lag(s0 + v, i0 - v), pair.profile)) * exp(-square(v / fs) / 2 - square(v / fi) / 2);
  let top = f(0);
  for (let far = most / 2 ** 20; far < most; far *= 2) {
    let last = 0;
    for (let j = 1; j <= 64; j++) {
      const v = far * (0.5 + j / 128);
      const here = Math.max(f(v), f(-v));
      top = Math.max(top, here);
      if (here > least * top) last = v;
    }
    if (!last) return far / 2;
  }
  return most;
}

/**
 * The amplitude on a square of n × n frequencies, signal down and idler across: `{ n, f, step, s, i }`, normalised to Σ|f|² = 1. The square is centred on `signal` and its
 * partner, and `reach` rad/fs to each side, if that is given.
 */
export function joint(it, { n = 96, reach = null, ...options }) {
  const pair = pairOf(it, options);
  const far = reach ?? Math.min(reachOf(pair) + 2.2 * pair.wide, pair.most);
  const step = (2 * far) / n;
  const at = (middle) => Float64Array.from({ length: n }, (_, j) => middle + (j + 0.5) * step - far);
  const [s, i] = [at(pair.s0), at(pair.i0)];
  const f = new Float64Array(n * n);
  let sum = 0;
  for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) sum += square((f[a * n + b] = pair.amplitude(s[a], i[b])));
  const scale = 1 / sqrt(sum || 1);
  for (let j = 0; j < f.length; j++) f[j] *= scale;
  return { n, f, step, s, i, reach: far };
}
/**
 * The weights of a joint amplitude in Schmidt's sum, largest first: how the pair is made up of products of one signal and one idler shape. They are the eigenvalues of f fᵀ, by
 * Jacobi's turns. `purity`, the sum of their squares, is that of one photon when the other is found without asking for its colour, and `modes` is 1/purity.
 */
export function schmidt({ n, f }) {
  const a = Array.from({ length: n }, () => new Float64Array(n));
  for (let r = 0; r < n; r++) for (let c = r; c < n; c++) {
    let sum = 0;
    for (let j = 0; j < n; j++) sum += f[r * n + j] * f[c * n + j];
    a[r][c] = a[c][r] = sum;
  }
  let purity = 0;
  for (const row of a) for (const v of row) purity += v * v;
  for (let sweep = 0; sweep < 12; sweep++) {
    let off = 0;
    for (let r = 0; r < n; r++) for (let c = r + 1; c < n; c++) off += square(a[r][c]);
    if (off < 1e-18) break;
    for (let r = 0; r < n; r++) for (let c = r + 1; c < n; c++) {
      const v = a[r][c];
      if (Math.abs(v) < 1e-13) continue;
      const t0 = (a[c][c] - a[r][r]) / (2 * v);
      const t = Math.sign(t0 || 1) / (Math.abs(t0) + sqrt(t0 * t0 + 1));
      const cs = 1 / sqrt(t * t + 1);
      const sn = t * cs;
      const [R, C] = [a[r], a[c]];
      for (let j = 0; j < n; j++) {
        const [x, y] = [a[j][r], a[j][c]];
        a[j][r] = cs * x - sn * y;
        a[j][c] = sn * x + cs * y;
      }
      for (let j = 0; j < n; j++) {
        const [x, y] = [R[j], C[j]];
        R[j] = cs * x - sn * y;
        C[j] = sn * x + cs * y;
      }
    }
  }
  return { weights: a.map((row, r) => Math.max(row[r], 0)).sort((x, y) => y - x), purity, modes: 1 / purity };
}
/**
 * The purity alone, also for a pump or a crystal so narrow that the joint amplitude is a thin line: Σ|f fᵀ|², on a grid fine enough for both. An even crystal has faint pairs
 * far to the sides, a few in a hundred. Those off the grid are counted by how sin²x/x² goes on, unless `reach` says how far to each side to look, as for `joint`. `null` comes
 * back if the grid would take more than `most` million products of two numbers, which it does only where the purity is a few hundredths or less.
 */
export function purity(it, { reach = null, ...options }, most = 200) {
  const pair = pairOf(it, options);
  const near = reach ?? reachOf(pair, 0.01);
  const far = reach ?? Math.min(near + 2.2 * pair.wide, pair.most);
  const n = Math.ceil(Math.max(120, (2 * far) / (0.45 * pair.wide), far * pair.steep(far)));
  const across = Math.min(n, ((14 * pair.wide) / (2 * far)) * n);
  if (!(n * across * across < 2e6 * most)) return null;
  const step = (2 * far) / n;
  const band = Math.min(Math.ceil((7 * pair.wide) / step), n);
  // Row a holds f for idlers b with |a + b − (n − 1)| ≤ band
  const rows = Array.from({ length: n }, (_, a) => {
    const from = Math.max(0, n - 1 - a - band);
    const to = Math.min(n - 1, n - 1 - a + band);
    const s = pair.s0 + (a + 0.5) * step - far;
    return { from, f: Float64Array.from({ length: Math.max(to - from + 1, 0) }, (_, j) => pair.amplitude(s, pair.i0 + (from + j + 0.5) * step - far)) };
  });
  let [sum, all] = [0, 0];
  for (let a = 0; a < n; a++) for (let c = a; c < Math.min(n, a + 2 * band + 1); c++) {
    const [A, B] = [rows[a], rows[c]];
    const from = Math.max(A.from, B.from);
    const to = Math.min(A.from + A.f.length, B.from + B.f.length);
    let v = 0;
    for (let b = from; b < to; b++) v += A.f[b - A.from] * B.f[b - B.from];
    if (a === c) all += v;
    sum += (a === c ? 1 : 2) * v * v;
  }
  if (reach === null && near < pair.most) all *= 1 + beyond(pair, far);
  return sum / (all * all);
}

/** The pairs further than `far` from the middle for a pump of one colour, against those nearer: sin²x is a half on average, and x goes on as a power of the way there. */
function beyond(pair, far) {
  if (pair.profile !== "even") return 0;
  const x = (v) => Math.abs(pair.lag(pair.s0 + v, pair.i0 - v));
  const through = (v) => exp(-square(v / pair.fs) / 2 - square(v / pair.fi) / 2);
  let [inside, outside] = [0, 0];
  const n = 2000;
  for (let j = 0; j < n; j++) {
    const v = ((j + 0.5) / n) * far;
    inside += ((square(matching(x(v))) + square(matching(x(-v)))) * through(v) * far) / n;
  }
  for (const v of [far, -far]) {
    const power = Math.max(1, Math.log(x(v) / x(0.8 * v)) / Math.log(1.25));
    outside += (through(v) * far) / (2 * square(x(v)) * (2 * power - 1));
  }
  return outside / inside;
}

/**
 * How alike the pair is to itself with the colours of its two photons exchanged, as `delay => { re, im }`: 1 if nothing tells them apart. A delay, in fs, is what the signal is held
 * back by after the crystal. For two photons that meet at a half mirror the real part is the depth of the dip. For a pair that is shared out so that either photon can
 * have come from either polarisation, its size is the entanglement of the two polarisations, as a concurrence.
 *
 * Sums over ν = (s − i)/2 and, for a pulsed pump, over s + i. `exchange.apart` is the mean delay in fs between idler and signal, which the crystal makes in half its length.
 */
export function exchange(it, options, { sums = 15 } = {}) {
  const pair = pairOf(it, options);
  const { p, s0, i0, wide } = pair;
  const centre = (s0 - i0) / 2;
  const far = Math.min(Math.abs(centre) + reachOf(pair, 0.002), p / 2 - turn(1.25 * it.of.to));
  const fine = Math.min(Math.max(700, Math.ceil(1.4 * far * pair.steep(far))), 3000);
  const step = (2 * far) / fine;
  const list = [];
  let all = 0;
  for (let j = 0; j < sums; j++) {
    const P = p + (sums > 1 ? wide * ((6 * j) / (sums - 1) - 3) : 0);
    for (let m = 0; m < fine; m++) {
      const v = (m + 0.5) * step - far;
      const [s, i] = [P / 2 + v, P / 2 - v];
      const here = pair.amplitude(s, i);
      all += here * here;
      const w = here * pair.amplitude(i, s);
      if (w) list.push([2 * v, w, pair.twist(s, i)]);
    }
  }
  const h = 1e-3;
  const twist = (v) => pair.twist(p / 2 + v, p / 2 - v);
  const out = (delay) => {
    let [re, im] = [0, 0];
    for (const [v, w, phase] of list) {
      const a = phase + v * delay;
      re += w * cos(a);
      im += w * sin(a);
    }
    return { re: re / all, im: im / all };
  };
  out.apart = -(twist(h) - twist(-h)) / (4 * h);
  return out;
}

// --- how many ---------------------------------------------------------------------------------------------------------------------
const VACUUM = 8.8541878128e-12;
const C = LIGHT * 1e9;
/**
 * Pairs a second into one pair of Gaussian beams along the pump, for a poled crystal: Schneeloch et al., J. Opt. 21, 043501 (2019), eqs. 39 and 55, with the whole Δk in place of its
 * first terms. `power` is in watts, and `waist` and `mode` are the radii at 1/e² of the pump's and the collected beam's intensity, in µm. Both beams have to stay as narrow as that all through
 * the crystal, and gain has to be low.
 */
export function rate(it, { pump, length, power, waist, mode = Math.SQRT2 * waist, signal = 2 * pump, filter = Infinity }) {
  const d = it.of.d?.[it.type];
  if (!d) return null;
  const pair = pairOf(it, { pump, width: 1e-6, length, signal, filter });
  const { p, s0, i0, fs, fi } = pair;
  const reach = Math.min(1.5 * reachOf(pair, 0.002), pair.most);
  const n = 3000;
  const step = (2 * reach) / n;
  let sum = 0;
  for (let j = 0; j < n; j++) {
    const v = (j + 0.5) * step - reach;
    sum += (s0 + v) * (i0 - v) * square(matching(pair.lag(s0 + v, i0 - v))) * exp(-square(v / fs) / 2 - square(v / fi) / 2) * step;
  }
  const idler = turn(i0);
  const [ns, ni, np] = [it.index(it.signal, signal), it.index(it.idler, idler), it.index(it.pump, pump)];
  const [gs, gi] = [it.groupIndex(it.signal, signal), it.groupIndex(it.idler, idler)];
  const [sp, sm, L] = [(waist * 1e-6) / 2, (mode * 1e-6) / 2, length * 1e-6];
  const poled = it.grating ? 2 / Math.PI : 1;
  const overlap = square((sp * sp) / (sm * sm + 2 * sp * sp));
  return ((2 * square(poled * d * 1e-12 * L) * gs * gi * power) / (Math.PI ** 2 * VACUUM * C ** 3 * square(ns * ni) * np * sp * sp)) * overlap * sum * 1e45;
}

/**
 * The share of a beam's power that a crystal turns into light of twice its frequency. `intensity` is in W/cm², and `d` in pm/V is what the polarisations and the poling leave of the crystal's
 * coefficient, if it isn't that of a poled one here. Plane waves of one colour, without absorption: the textbook's coupled equations, by the method of Runge and Kutta, so that the first
 * beam's loss counts. Both photons of a pair of the first beam have the same polarisation, so this is for types 0 and I.
 */
export function double(it, { fundamental, length, intensity, d = it.of.d?.[it.type] * (it.grating ? 2 / Math.PI : 1) }) {
  if (it.signal !== it.idler) throw new RangeError("crystals: doubling here is for types 0 and I, in which both photons have one polarisation");
  if (!(d >= 0)) throw new RangeError(`crystals: say how strongly ${it.of.name} acts at this angle, as d in pm/V`);
  const half = fundamental / 2;
  const [n1, n2] = [it.index(it.signal, fundamental), it.index(it.pump, half)];
  const missing = it.mismatch(turn(half), turn(fundamental)) * length;
  // The strength with which the two would drive each other if all power stayed in the first: tanh² of it is what comes out with perfect matching
  const strength = sqrt((8 * Math.PI ** 2 * square(d * 1e-12 * length * 1e-6) * intensity * 1e4) / (VACUUM * C * n1 * n1 * n2 * square(fundamental * 1e-6)));
  const steps = Math.ceil(60 + 12 * (strength + Math.abs(missing)));
  const h = 1 / steps;
  // a₁' = i g a₁* a₂ e^{−iΔz}, a₂' = i g a₁² e^{iΔz}, with |a₁|² + |a₂|² = 1
  const slope = (z, [a, b, u, v]) => {
    const [c, s] = [cos(missing * z), sin(missing * z)];
    const [r, i] = [u * c + v * s, v * c - u * s]; // a₂ e^{−iΔz}
    const [x, y] = [a * a - b * b, 2 * a * b]; // a₁²
    return [-strength * (a * i - b * r), strength * (a * r + b * i), -strength * (x * s + y * c), strength * (x * c - y * s)];
  };
  let a = [1, 0, 0, 0];
  for (let j = 0; j < steps; j++) {
    const z = j * h;
    const add = (k, by) => a.map((v, m) => v + by * k[m]);
    const k1 = slope(z, a);
    const k2 = slope(z + h / 2, add(k1, h / 2));
    const k3 = slope(z + h / 2, add(k2, h / 2));
    const k4 = slope(z + h, add(k3, h));
    a = a.map((v, m) => v + (h * (k1[m] + 2 * k2[m] + 2 * k3[m] + k4[m])) / 6);
  }
  return a[2] * a[2] + a[3] * a[3];
}

/**
 * How much a focus helps, after Boyd and Kleinman (J. Appl. Phys. 39, 3597): their h, without absorption or walk-off and with the focus in the middle. `sharp` is the length over twice the
 * Rayleigh length in the crystal, and `miss` the mismatch 2k₁ − k₂ times the Rayleigh length. For a wide beam h goes as `sharp`, times sin²x/x². It is at most 1.068, at 2.84 and 0.573.
 */
export function focusing(sharp, miss = 0) {
  if (sharp < 1e-9) return sharp;
  // The integral of e^{i miss τ}/(1 + iτ) over the crystal is real, since its two halves are each other's conjugates. With τ = sinh v it is smooth near the focus and far from it
  const end = Math.asinh(sharp);
  const steps = 2 * Math.ceil(24 + 12 * end + 4 * Math.abs(miss) * sharp);
  const h = end / steps;
  let sum = 0;
  for (let j = 0; j <= steps; j++) {
    const t = Math.sinh(j * h);
    sum += ((j === 0 || j === steps ? 1 : j % 2 ? 4 : 2) * (cos(miss * t) + t * sin(miss * t))) / Math.cosh(j * h);
  }
  return square((sum * h) / 3) / sharp;
}
/**
 * The share of a round beam that is doubled if its brightest part doesn't lose much: `weak`, which goes with the power, and with each part of the beam giving tanh² of its own strength as the
 * coupled equations have it. ∫₀¹ tanh²(S√u) du = 1 − 2 tanh(S)/S + 2 ln cosh(S)/S² with S² = 2·weak.
 */
export function given(weak) {
  if (weak < 1e-3) return weak - (8 / 9) * weak * weak;
  const s = sqrt(2 * weak);
  return 1 - (2 * Math.tanh(s)) / s + (2 * (s + Math.log1p(exp(-2 * s)) - Math.LN2)) / (s * s);
}
/**
 * Doubling a focused beam of one colour: `{ share, weak, sharp, miss, inside }`. `power` is in W, `waist` the radius at 1/e² of its intensity in the middle of the crystal, in µm. `weak` is Boyd and
 * Kleinman's share, which leaves out that the first beam gets weaker, and `share` has that too, for each part of the beam by itself. That is right for a beam that keeps its width through the
 * crystal, and an estimate for one that is focused hard. `inside` is the brightest there is, in W/cm². For types 0 and I, along a principal axis.
 */
export function doubleBeam(it, { fundamental, length, waist, power, d = it.of.d?.[it.type] * (it.grating ? 2 / Math.PI : 1) }) {
  if (it.signal !== it.idler) throw new RangeError("crystals: doubling here is for types 0 and I, in which both photons have one polarisation");
  if (!(d >= 0)) throw new RangeError(`crystals: say how strongly ${it.of.name} acts at this angle, as d in pm/V`);
  const half = fundamental / 2;
  const [n1, n2] = [it.index(it.signal, fundamental), it.index(it.pump, half)];
  const rayleigh = (Math.PI * n1 * waist * waist) / fundamental; // µm, in the crystal
  const [sharp, miss] = [length / (2 * rayleigh), -it.mismatch(turn(half), turn(fundamental)) * rayleigh];
  const weak = (16 * Math.PI ** 2 * square(d * 1e-12) * length * 1e-6 * power * focusing(sharp, miss)) / (VACUUM * C * n1 * n2 * (fundamental * 1e-6) ** 3);
  return { share: given(weak), weak, sharp, miss, inside: (2 * power) / (Math.PI * square(waist * 1e-4)) };
}
