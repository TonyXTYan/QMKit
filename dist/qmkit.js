// QMKit as one plain script: window.QMKit.
// Made by tools/bundle.mjs from js/qmkit.js. Change that, not this.
//
// MIT License
//
// Copyright (c) 2026 Tony Yan
//
// Permission is hereby granted, free of charge, to any person obtaining a copy
// of this software and associated documentation files (the "Software"), to deal
// in the Software without restriction, including without limitation the rights
// to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in all
// copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
// OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
// SOFTWARE.
(function () {
const BUNDLE = function QMKitBundle() {
const BUNDLE = QMKitBundle;
"use strict";
// js/qmkit.js
const m_js_qmkit_js = (() => {
// QMKit, Python track's browser half: the 1D teaching toolkit, 2D evolution and the demo gallery's
// physics (phase space, hydrogen, a driven qubit, a Bell test, a quantum eraser, ghost imaging, paths, two-photon interference,
// quantum reference frames, a tilted lattice, Grover's search, Shor's algorithm, a trapped-ion gate, the quantum Zeno effect, bunched atoms,
// large spins, a condensate, a Fermi gas, teleportation, Bragg pulses), a flat quantum fluid, a free field, and small systems of any kind (Hermitian matrices, levels that change in time,
// density matrices with loss, continuous measurement and feedback, number states, bosons on a few sites) as one zero-dependency ES module.
//
// The API is specified in spec/api.md and the conventions in spec/conventions.md. Names are the Python names in
// camelCase; module functions and constructors take one options object, methods take positional arguments.
// Complex scalars are {re, im}; complex arrays are {re: Float64Array, im: Float64Array}. Every function that takes
// a wavefunction also accepts a plain real array.

const PI = Math.PI;
const SQRT_2PI = Math.sqrt(2 * PI);

// --- checks and helpers -----------------------------------------------------------------------------------------------
// Short products of finite, non-negative factors. Keep powers of two separate
// until after division and the optional square root, even for subnormal inputs.
function scaledProduct(top, bottom = [], root = false) {
  if (top.includes(0)) return 0;
  let value = 1, power = 0;
  for (const [factors, divide] of [[top, false], [bottom, true]]) {
    for (const x of factors) {
      const e = Math.max(-1022, Math.min(1023, Math.floor(Math.log2(x))));
      const f = x / 2 ** e;
      value = divide ? value / f : value * f;
      power += divide ? -e : e;
    }
  }
  if (root) {
    if (power % 2) { value *= 2; power--; }
    value = Math.sqrt(value);
    power /= 2;
  }
  // Apply the normal part last so rounding to a subnormal happens just once.
  const e = Math.max(-1022, Math.min(1023, power));
  return value * 2 ** (power - e) * 2 ** e;
}
function positive(obj) {
  for (const [k, v] of Object.entries(obj)) {
    if (!(v > 0)) throw new RangeError(`${k} must be positive, got ${v}`);
  }
}
function positiveInt(obj) {
  for (const [k, v] of Object.entries(obj)) {
    if (!Number.isInteger(v) || v < 1) throw new RangeError(`${k} must be a positive integer, got ${v}`);
  }
}
function mapX(x, f) {
  if (typeof x === "number") return f(x);
  const out = new Float64Array(x.length);
  for (let i = 0; i < x.length; i++) out[i] = f(x[i]);
  return out;
}
// Two neighbours of a recurrence stand for prev·e^power and now·e^power: a state can be of ordinary size where its Gaussian or its
// factorials alone are 0 or infinite. These are the same two, with their size moved into the power if it has strayed far from 1.
function tame(prev, now, power) {
  const size = Math.max(Math.abs(prev), Math.abs(now));
  return size > 1e100 || (size < 1e-100 && size > 0) ? [prev / size, now / size, power + Math.log(size)] : [prev, now, power];
}
// now·e^power, in two halves because e^power may underflow where the product does not.
function whole(now, power) {
  const half = Math.exp(power / 2);
  return now * half * half;
}
function mapXc(x, f) {
  if (typeof x === "number") {
    const v = f(x);
    return { re: v[0], im: v[1] };
  }
  const re = new Float64Array(x.length);
  const im = new Float64Array(x.length);
  for (let i = 0; i < x.length; i++) {
    const v = f(x[i]);
    re[i] = v[0];
    im[i] = v[1];
  }
  return { re, im };
}
function asComplex(psi) {
  if (psi && psi.re !== undefined && psi.im !== undefined) {
    return { re: Float64Array.from(psi.re), im: Float64Array.from(psi.im) };
  }
  return { re: Float64Array.from(psi), im: new Float64Array(psi.length) };
}
// Σ f times the measure: a number for real values, {re, im} for complex ones.
function integral(f, n, measure) {
  const one = (part) => {
    if (part.length !== n) throw new RangeError(`expected ${n} values, got ${part.length}`);
    let s = 0;
    for (let i = 0; i < n; i++) s += part[i];
    return s * measure;
  };
  return f.re !== undefined ? { re: one(f.re), im: one(f.im) } : one(f);
}
function cplx(c) {
  if (typeof c === "number") return [c, 0];
  if (Array.isArray(c)) return [c[0], c[1]];
  return [c.re, c.im];
}

// Complex scalar arithmetic on [re, im] pairs.
const C = {
  add: (a, b) => [a[0] + b[0], a[1] + b[1]],
  sub: (a, b) => [a[0] - b[0], a[1] - b[1]],
  mul: (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]],
  scale: (a, s) => [a[0] * s, a[1] * s],
  div(a, b) {
    // Smith's algorithm.
    if (Math.abs(b[0]) >= Math.abs(b[1])) {
      const r = b[1] / b[0];
      const d = b[0] + b[1] * r;
      return [(a[0] + a[1] * r) / d, (a[1] - a[0] * r) / d];
    }
    const r = b[0] / b[1];
    const d = b[0] * r + b[1];
    return [(a[0] * r + a[1]) / d, (a[1] * r - a[0]) / d];
  },
  abs2: (a) => a[0] * a[0] + a[1] * a[1],
  exp(a) {
    const e = Math.exp(a[0]);
    return [e * Math.cos(a[1]), e * Math.sin(a[1])];
  },
  expi: (phi) => [Math.cos(phi), Math.sin(phi)],
  cos: (a) => [Math.cos(a[0]) * Math.cosh(a[1]), -Math.sin(a[0]) * Math.sinh(a[1])],
  sin: (a) => [Math.sin(a[0]) * Math.cosh(a[1]), Math.cos(a[0]) * Math.sinh(a[1])],
  // Principal square root.
  sqrt(a) {
    const r = Math.hypot(a[0], a[1]);
    if (r === 0) return [0, 0];
    if (a[0] >= 0) {
      const s = Math.sqrt(0.5 * (r + a[0]));
      return [s, a[1] / (2 * s)];
    }
    const s = Math.sqrt(0.5 * (r - a[0]));
    return [Math.abs(a[1]) / (2 * s), a[1] < 0 ? -s : s];
  },
  sqrtReal: (x) => (x >= 0 ? [Math.sqrt(x), 0] : [0, Math.sqrt(-x)]),
};

// --- FFT: iterative radix 2, Bluestein for any other length ----------------------------------------------------------
const fftCache = new Map();
function radix2Plan(n) {
  let p = fftCache.get(n);
  if (p) return p;
  const bits = Math.round(Math.log2(n));
  const rev = new Uint32Array(n);
  for (let i = 0; i < n; i++) {
    let r = 0;
    for (let b = 0; b < bits; b++) r |= ((i >> b) & 1) << (bits - 1 - b);
    rev[i] = r;
  }
  const cos = new Float64Array(n / 2);
  const sin = new Float64Array(n / 2);
  for (let k = 0; k < n / 2; k++) {
    cos[k] = Math.cos((2 * PI * k) / n);
    sin[k] = -Math.sin((2 * PI * k) / n);
  }
  p = { rev, cos, sin };
  fftCache.set(n, p);
  return p;
}
function fftRadix2(re, im) {
  const n = re.length;
  const { rev, cos, sin } = radix2Plan(n);
  for (let i = 0; i < n; i++) {
    const j = rev[i];
    if (j > i) {
      let t = re[i]; re[i] = re[j]; re[j] = t;
      t = im[i]; im[i] = im[j]; im[j] = t;
    }
  }
  for (let size = 2; size <= n; size *= 2) {
    const half = size / 2;
    const step = n / size;
    for (let start = 0; start < n; start += size) {
      for (let k = 0; k < half; k++) {
        const wr = cos[k * step];
        const wi = sin[k * step];
        const a = start + k;
        const b = a + half;
        const tr = re[b] * wr - im[b] * wi;
        const ti = re[b] * wi + im[b] * wr;
        re[b] = re[a] - tr; im[b] = im[a] - ti;
        re[a] += tr; im[a] += ti;
      }
    }
  }
}
function bluestein(re, im) {
  const n = re.length;
  let m = 1;
  while (m < 2 * n - 1) m *= 2;
  const key = `b${n}`;
  let plan = fftCache.get(key);
  if (!plan) {
    const wr = new Float64Array(n);
    const wi = new Float64Array(n);
    for (let k = 0; k < n; k++) {
      // e^{−iπk²/n}, with k² reduced mod 2n to keep the argument small.
      const ang = (PI * ((k * k) % (2 * n))) / n;
      wr[k] = Math.cos(ang);
      wi[k] = -Math.sin(ang);
    }
    const br = new Float64Array(m);
    const bi = new Float64Array(m);
    br[0] = wr[0]; bi[0] = -wi[0];
    for (let k = 1; k < n; k++) {
      br[k] = br[m - k] = wr[k];
      bi[k] = bi[m - k] = -wi[k];
    }
    fftRadix2(br, bi);
    plan = { wr, wi, br, bi, m };
    fftCache.set(key, plan);
  }
  const { wr, wi, br, bi } = plan;
  const ar = new Float64Array(m);
  const ai = new Float64Array(m);
  for (let k = 0; k < n; k++) {
    ar[k] = re[k] * wr[k] - im[k] * wi[k];
    ai[k] = re[k] * wi[k] + im[k] * wr[k];
  }
  fftRadix2(ar, ai);
  for (let k = 0; k < m; k++) {
    const r = ar[k] * br[k] - ai[k] * bi[k];
    ai[k] = ar[k] * bi[k] + ai[k] * br[k];
    ar[k] = r;
  }
  // Inverse through conjugation.
  for (let k = 0; k < m; k++) ai[k] = -ai[k];
  fftRadix2(ar, ai);
  for (let k = 0; k < n; k++) {
    const xr = ar[k] / m;
    const xi = -ai[k] / m;
    re[k] = xr * wr[k] - xi * wi[k];
    im[k] = xr * wi[k] + xi * wr[k];
  }
}
/** In-place forward DFT, X_m = Σ_j x_j e^{−2πi jm/n}. */
function fft(re, im) {
  const n = re.length;
  if (n <= 1) return;
  if ((n & (n - 1)) === 0) fftRadix2(re, im);
  else bluestein(re, im);
}

// --- units -------------------------------------------------------------------------------------------------------------
const H = 6.62607015e-34; // J s, exact
const CL = 299792458.0; // m / s, exact
const E_CHARGE = 1.602176634e-19; // C, exact
const KB = 1.380649e-23; // J / K, exact
const ME = 9.1093837139e-31; // kg, CODATA 2022, as are the three below
const MU = 1.66053906892e-27;
const A0 = 5.29177210544e-11; // m
const EH = 4.359744722206e-18; // J
const HBAR = H / (2 * PI);
const C_NMFS = (CL * 1e9) / 1e15;
/** The constants in units of these sizes, in kg, m, s and K. `exact` holds those that are 1 by definition and not by a division that rounds. */
function unitSystem(name, scale, [length, time, energy, mass, temperature], ones = [], exact = {}) {
  const [kg, metre, second, kelvin] = scale;
  const action = ((kg * metre) / second) * metre;
  return Object.freeze({
    name, hbar: HBAR / action, h: exact.hbar === 1 ? 2 * PI : H / action, c: (CL * second) / metre, mE: ME / kg, length, time, energy, mass,
    kB: (KB * kelvin) / (action / second), mU: MU / kg, temperature, ones: Object.freeze(ones), scale: Object.freeze(scale), ...exact,
  });
}
function sizesOf(base) {
  if (!base || typeof base !== "object" || base.scale === undefined) throw new RangeError(`base must be a unit system, got ${base}`);
  if (base.scale === null) throw new RangeError(`the ${base.name} units leave the sizes of mass and length open; units.scaled({ m, length, base }) sets them`);
  return base.scale;
}
// Exponents of mass, length, time and temperature.
const QUANTITIES = {
  mass: [1, 0, 0, 0], length: [0, 1, 0, 0], time: [0, 0, 1, 0], temperature: [0, 0, 0, 1], energy: [1, 2, -2, 0], momentum: [1, 1, -1, 0],
  velocity: [0, 1, -1, 0], acceleration: [0, 1, -2, 0], force: [1, 1, -2, 0], wavenumber: [0, -1, 0, 0], frequency: [0, 0, -1, 0], action: [1, 2, -1, 0],
};
const UNITS = {
  kg: [1, "mass"], g: [1e-3, "mass"], u: [MU, "mass"], m_e: [ME, "mass"], m: [1, "length"], angstrom: [1e-10, "length"], a0: [A0, "length"],
  s: [1, "time"], min: [60, "time"], Hz: [1, "frequency"], N: [1, "force"], J: [1, "energy"], eV: [E_CHARGE, "energy"], Eh: [EH, "energy"],
  K: [1, "temperature"], h: [H, "action"], hbar: [HBAR, "action"], c: [CL, "velocity"], k_B: [KB, null],
};
const PREFIXES = { f: 1e-15, p: 1e-12, n: 1e-9, u: 1e-6, "\u00b5": 1e-6, "\u03bc": 1e-6, m: 1e-3, c: 1e-2, k: 1e3, M: 1e6, G: 1e9, T: 1e12 };
const PREFIXED = ["g", "m", "s", "Hz", "N", "J", "eV", "K"];
/** A unit written like "eV fs^2/nm^2": its size in SI units, and its exponents. */
function readUnit(text) {
  let size = 1;
  const power = [0, 0, 0, 0];
  const halves = text.split("/").map((half) => half.split(/\s+/).filter(Boolean));
  if (halves.length > 2 || halves.some((half) => half.length === 0)) {
    throw new RangeError(`a unit is written like "eV fs^2/nm^2", with one / at most, got ${JSON.stringify(text)}`);
  }
  halves.forEach((half, below) => {
    for (const word of half) {
      if (word === "1") continue;
      let [, name, n = "1"] = /^([^^]+)(?:\^(-?[0-9]+))?$/.exec(word) ?? [null, word];
      let factor = 1;
      if (!Object.hasOwn(UNITS, name) && Object.hasOwn(PREFIXES, name[0]) && PREFIXED.includes(name.slice(1))) {
        factor = PREFIXES[name[0]];
        name = name.slice(1);
      }
      if (!Object.hasOwn(UNITS, name)) throw new RangeError(`unknown unit ${JSON.stringify(word)} in ${JSON.stringify(text)}`);
      const [of, quantity] = UNITS[name];
      const times = below ? -Number(n) : Number(n);
      size *= (factor * of) ** times;
      (quantity ? QUANTITIES[quantity] : [1, 2, -2, -1]).forEach((d, i) => { power[i] += times * d; });
    }
  });
  return { size, power };
}
function sizeOfUnit(of, quantity, power) {
  if (typeof of !== "string") return sizesOf(of).reduce((all, s, i) => all * s ** power[i], 1);
  const has = readUnit(of);
  if (has.power.some((d, i) => d !== power[i])) throw new RangeError(`${JSON.stringify(of)} is not a unit of ${quantity}`);
  return has.size;
}
const units = Object.freeze({
  NATURAL: Object.freeze({
    name: "natural", hbar: 1, h: 2 * PI, c: 1, mE: 1, length: "1", time: "1", energy: "1", mass: "1", kB: 1, mU: null, temperature: "1", ones: Object.freeze(["hbar", "m"]), scale: null,
  }),
  SI: unitSystem("SI", [1, 1, 1, 1], ["m", "s", "J", "kg", "K"]),
  EV_NM_FS: Object.freeze({
    name: "eV-nm-fs",
    hbar: (H / (2 * PI) / E_CHARGE) * 1e15,
    h: (H / E_CHARGE) * 1e15,
    c: C_NMFS,
    mE: (ME * CL * CL) / E_CHARGE / (C_NMFS * C_NMFS),
    length: "nm", time: "fs", energy: "eV", mass: "eV fs^2/nm^2",
    kB: KB / E_CHARGE,
    mU: (MU * CL * CL) / E_CHARGE / (C_NMFS * C_NMFS),
    temperature: "K", ones: Object.freeze([]), scale: Object.freeze([E_CHARGE * 1e-12, 1e-9, 1e-15, 1]),
  }),
  ATOMIC: unitSystem("atomic", [((HBAR / A0) * HBAR) / A0 / EH, A0, HBAR / EH, 1], ["a0", "hbar/Eh", "Eh", "m_e", "K"], ["hbar", "m_e", "e", "4 pi eps0"], { hbar: 1, mE: 1 }),
  LAB_ATOM: unitSystem("lab-atom", [MU, 1e-6, 1e-3, 1e-9], ["um", "ms", "u um^2/ms^2", "u", "nK"], [], { mU: 1 }),

  /** ħ = c = k_B = 1, with energies in eV, keV, MeV, GeV or TeV. */
  relativistic(energy) {
    const powers = { eV: 1, keV: 1e3, MeV: 1e6, GeV: 1e9, TeV: 1e12 };
    if (!Object.hasOwn(powers, energy)) throw new RangeError(`energy must be one of ${Object.keys(powers).join(", ")}, got ${energy}`);
    const joule = powers[energy] * E_CHARGE;
    return unitSystem(`relativistic ${energy}`, [joule / CL / CL, (HBAR * CL) / joule, HBAR / joule, joule / KB],
      [`hbar c/${energy}`, `hbar/${energy}`, energy, `${energy}/c^2`, `${energy}/k_B`], ["hbar", "c", "k_B"], { hbar: 1, c: 1, kB: 1 });
  },
  /** ħ = m = k_B = 1 for a particle of mass `m`, with this `length` as the unit of length. Both are in the units of `base`. */
  scaled({ m, length, base = units.SI }) {
    positive({ m, length });
    const [ofMass, ofLength] = sizesOf(base);
    const kg = m * ofMass;
    const metre = length * ofLength;
    const second = ((kg * metre) / HBAR) * metre;
    return unitSystem("scaled", [kg, metre, second, HBAR / second / KB], ["length", "m length^2/hbar", "hbar^2/(m length^2)", "m", "hbar^2/(m length^2 k_B)"],
      ["hbar", "m", "k_B"], { hbar: 1, kB: 1 });
  },
  /** ħ = k = E_r = k_B = 1, with E_r = ħ²k²/2m, so the mass is ½. */
  recoil({ m, k, base = units.SI }) {
    positive({ m, k });
    const [ofMass, ofLength] = sizesOf(base);
    const kg = 2 * m * ofMass;
    const metre = ofLength / k;
    const second = ((kg * metre) / HBAR) * metre;
    return unitSystem("recoil", [kg, metre, second, HBAR / second / KB], ["1/k", "hbar/E_r", "E_r", "2 m", "E_r/k_B"], ["hbar", "k", "E_r", "k_B"], { hbar: 1, kB: 1 });
  },
  /** `value` of a `quantity`, from the units of `source` into those of `target`: each a unit system or a unit such as "nm" or "u um^2/ms^2". */
  convert(value, quantity, source, target) {
    let power = quantity;
    if (typeof quantity === "string") {
      if (!Object.hasOwn(QUANTITIES, quantity)) throw new RangeError(`quantity must be one of ${Object.keys(QUANTITIES).join(", ")}, or four exponents, got ${quantity}`);
      power = QUANTITIES[quantity];
    } else if (!quantity || quantity.length !== 4 || !Array.from(quantity).every(Number.isFinite)) {
      throw new RangeError("a quantity is a name or the exponents of mass, length, time and temperature");
    }
    const factor = sizeOfUnit(source, quantity, power) / sizeOfUnit(target, quantity, power);
    return mapX(value, (v) => v * factor);
  },
});

// --- Grid ----------------------------------------------------------------------------------------------------------------
class Grid {
  constructor(kind, n, dx, x) {
    this.kind = kind;
    this.n = n;
    this.dx = dx;
    this.x = x;
    if (kind === "periodic") {
      this.length = n * dx;
      this.dk = (2 * PI) / this.length;
      this.k = new Float64Array(n);
      for (let m = 0; m < n; m++) this.k[m] = (m - Math.floor(n / 2)) * this.dk;
    }
  }
  static periodic({ n, length, center = 0 }) {
    positiveInt({ n });
    positive({ length });
    const dx = length / n;
    const x = new Float64Array(n);
    for (let j = 0; j < n; j++) x[j] = center - length / 2 + dx * j;
    return new Grid("periodic", n, dx, x);
  }
  static dirichlet({ n, xMin, xMax }) {
    positiveInt({ n });
    positive({ width: xMax - xMin });
    const dx = (xMax - xMin) / (n + 1);
    const x = new Float64Array(n);
    for (let j = 0; j < n; j++) x[j] = xMin + dx * (j + 1);
    const g = new Grid("dirichlet", n, dx, x);
    g.xMin = xMin;
    g.xMax = xMax;
    return g;
  }
  #periodicOnly() {
    if (this.kind !== "periodic") throw new RangeError("transforms need a periodic grid");
  }
  toK(psi) {
    this.#periodicOnly();
    const { re, im } = asComplex(psi);
    fft(re, im);
    const n = this.n;
    const h = Math.floor(n / 2);
    const s = this.dx / SQRT_2PI;
    const outRe = new Float64Array(n);
    const outIm = new Float64Array(n);
    for (let m = 0; m < n; m++) {
      const src = (((m - h) % n) + n) % n;
      const ph = -this.k[m] * this.x[0];
      const c = Math.cos(ph);
      const si = Math.sin(ph);
      outRe[m] = (re[src] * c - im[src] * si) * s;
      outIm[m] = (re[src] * si + im[src] * c) * s;
    }
    return { re: outRe, im: outIm };
  }
  fromK(phi) {
    this.#periodicOnly();
    const p = asComplex(phi);
    const n = this.n;
    const h = Math.floor(n / 2);
    const gRe = new Float64Array(n);
    const gIm = new Float64Array(n);
    for (let m = 0; m < n; m++) {
      const dst = (((m - h) % n) + n) % n;
      const ph = this.k[m] * this.x[0];
      const c = Math.cos(ph);
      const si = Math.sin(ph);
      gRe[dst] = p.re[m] * c - p.im[m] * si;
      gIm[dst] = -(p.re[m] * si + p.im[m] * c); // conjugated for the inverse
    }
    fft(gRe, gIm);
    const s = this.dk / SQRT_2PI;
    for (let j = 0; j < n; j++) {
      gRe[j] *= s;
      gIm[j] *= -s;
    }
    return { re: gRe, im: gIm };
  }
  coverage(a, b) {
    positive({ width: b - a });
    // Hat-function weights are exact for linear integrands; the second difference removes their next error, in dx².
    const ramp = (u) => (u <= -1 ? 0 : u < 0 ? 0.5 * (1 + u) * (1 + u) : u < 1 ? 1 - 0.5 * (1 - u) * (1 - u) : 1);
    return this.x.map((x) => {
      const ua = (a - x) / this.dx;
      const ub = (b - x) / this.dx;
      const hat = (s) => ramp(ub - s) - ramp(ua - s);
      return (14 * hat(0) - hat(-1) - hat(1)) / 12;
    });
  }
  integrate(f) {
    return integral(f, this.n, this.dx);
  }
  norm(psi) {
    const p = asComplex(psi);
    let s = 0;
    for (let i = 0; i < p.re.length; i++) s += p.re[i] * p.re[i] + p.im[i] * p.im[i];
    return Math.sqrt(s * this.dx);
  }
  normalize(psi) {
    const nrm = this.norm(psi);
    if (nrm === 0) throw new RangeError("cannot normalise a zero wavefunction");
    const p = asComplex(psi);
    for (let i = 0; i < p.re.length; i++) {
      p.re[i] /= nrm;
      p.im[i] /= nrm;
    }
    return p;
  }
  overlap(a, b) {
    const pa = asComplex(a);
    const pb = asComplex(b);
    let re = 0;
    let im = 0;
    for (let i = 0; i < pa.re.length; i++) {
      re += pa.re[i] * pb.re[i] + pa.im[i] * pb.im[i];
      im += pa.re[i] * pb.im[i] - pa.im[i] * pb.re[i];
    }
    return { re: re * this.dx, im: im * this.dx };
  }
  static #moments(axis, p, step) {
    let total = 0;
    let first = 0;
    for (let i = 0; i < axis.length; i++) {
      const d = p.re[i] * p.re[i] + p.im[i] * p.im[i];
      total += d;
      first += axis[i] * d;
    }
    if (total === 0) throw new RangeError("zero density");
    const mean = first / total;
    let second = 0;
    for (let i = 0; i < axis.length; i++) {
      const d = p.re[i] * p.re[i] + p.im[i] * p.im[i];
      second += (axis[i] - mean) * (axis[i] - mean) * d;
    }
    return { norm: Math.sqrt(total * step), mean, sigma: Math.sqrt(Math.max(second / total, 0)) };
  }
  moments(psi) {
    return Grid.#moments(this.x, asComplex(psi), this.dx);
  }
  momentsK(phi) {
    this.#periodicOnly();
    return Grid.#moments(this.k, asComplex(phi), this.dk);
  }
}

// --- Grid2D ----------------------------------------------------------------------------------------------------------------
// Arrays are flat with x as the first axis: the value at (x_i, y_j) sits at i * ny + j.
function pair(v, name) {
  if (typeof v === "number") return [v, v];
  if (!v || v.length !== 2) throw new RangeError(`${name} must be a number or a pair`);
  return [v[0], v[1]];
}

class Grid2D {
  constructor(gx, gy) {
    Object.assign(this, { kind: "periodic", gx, gy, nx: gx.n, ny: gy.n, dx: gx.dx, dy: gy.dx, x: gx.x, y: gy.x });
    this.size = this.nx * this.ny;
    this.dA = this.dx * this.dy;
  }
  static periodic({ n, length, center = 0 }) {
    const [nx, ny] = pair(n, "n");
    const [lx, ly] = pair(length, "length");
    const [cx, cy] = pair(center, "center");
    return new Grid2D(Grid.periodic({ n: nx, length: lx, center: cx }), Grid.periodic({ n: ny, length: ly, center: cy }));
  }
  #complex(psi) {
    const p = asComplex(psi);
    if (p.re.length !== this.size) throw new RangeError(`expected ${this.size} values, got ${p.re.length}`);
    return p;
  }
  product(fx, fy) {
    const { nx, ny } = this;
    const isC = (f) => f.re !== undefined;
    const a = asComplex(fx);
    const b = asComplex(fy);
    if (a.re.length !== nx || b.re.length !== ny) throw new RangeError(`product needs ${nx} and ${ny} values`);
    const re = new Float64Array(this.size);
    const im = new Float64Array(this.size);
    for (let i = 0, q = 0; i < nx; i++) {
      for (let j = 0; j < ny; j++, q++) {
        re[q] = a.re[i] * b.re[j] - a.im[i] * b.im[j];
        im[q] = a.re[i] * b.im[j] + a.im[i] * b.re[j];
      }
    }
    return isC(fx) || isC(fy) ? { re, im } : re;
  }
  integrate(f) {
    return integral(f, this.size, this.dA);
  }
  norm(psi) {
    const p = this.#complex(psi);
    let s = 0;
    for (let q = 0; q < this.size; q++) s += p.re[q] * p.re[q] + p.im[q] * p.im[q];
    return Math.sqrt(s * this.dA);
  }
  normalize(psi) {
    const nrm = this.norm(psi);
    if (nrm === 0) throw new RangeError("cannot normalise a zero wavefunction");
    const p = this.#complex(psi);
    for (let q = 0; q < this.size; q++) {
      p.re[q] /= nrm;
      p.im[q] /= nrm;
    }
    return p;
  }
  overlap(a, b) {
    const p = this.#complex(a);
    const r = this.#complex(b);
    let re = 0;
    let im = 0;
    for (let q = 0; q < this.size; q++) {
      re += p.re[q] * r.re[q] + p.im[q] * r.im[q];
      im += p.re[q] * r.im[q] - p.im[q] * r.re[q];
    }
    return { re: re * this.dA, im: im * this.dA };
  }
  marginals(psi) {
    const p = this.#complex(psi);
    const { nx, ny, dx, dy } = this;
    const x = new Float64Array(nx);
    const y = new Float64Array(ny);
    for (let i = 0, q = 0; i < nx; i++) {
      for (let j = 0; j < ny; j++, q++) {
        const d = p.re[q] * p.re[q] + p.im[q] * p.im[q];
        x[i] += d * dy;
        y[j] += d * dx;
      }
    }
    return { x, y };
  }
  moments(psi) {
    const m = this.marginals(psi);
    const mx = this.gx.moments(m.x.map(Math.sqrt));
    const my = this.gy.moments(m.y.map(Math.sqrt));
    return { norm: mx.norm, meanX: mx.mean, sigmaX: mx.sigma, meanY: my.mean, sigmaY: my.sigma };
  }
}

// --- wells -----------------------------------------------------------------------------------------------------------------
function bisect(f, lo, hi) {
  for (let i = 0; i < 200; i++) {
    const mid = 0.5 * (lo + hi);
    if (mid <= lo || mid >= hi) break;
    if (f(mid) < 0) lo = mid;
    else hi = mid;
  }
  return 0.5 * (lo + hi);
}

class InfiniteWell {
  constructor({ L, m = 1, hbar = 1 }) {
    positive({ L, m, hbar });
    Object.assign(this, { L, m, hbar });
    this.nMin = 1;
  }
  k(n) {
    positiveInt({ n });
    return (n * PI) / this.L;
  }
  energy(n) {
    const hk = this.hbar * this.k(n);
    return (hk * hk) / (2 * this.m);
  }
  psi(n, x) {
    const kn = this.k(n);
    const L = this.L;
    const a = Math.sqrt(2 / L);
    return mapX(x, (v) => (v > 0 && v < L ? a * Math.sin(kn * v) : 0));
  }
  meanX(n) {
    positiveInt({ n });
    return this.L / 2;
  }
  sigmaX(n) {
    positiveInt({ n });
    return this.L * Math.sqrt(1 / 12 - 1 / (2 * (n * PI) ** 2));
  }
  sigmaP(n) {
    return this.hbar * this.k(n);
  }
  xMatrix(i, j) {
    positiveInt({ i, j });
    if (i === j) return this.L / 2;
    if ((i + j) % 2 === 0) return 0;
    return (-8 * this.L * i * j) / (PI * PI * (i * i - j * j) ** 2);
  }
}

class FiniteWell {
  constructor({ V0, a, m = 1, hbar = 1 }) {
    positive({ V0, a, m, hbar });
    Object.assign(this, { V0, a, m, hbar });
    this.nMin = 1;
    this.gamma0 = (a * Math.sqrt(2 * m * V0)) / hbar;
    const g0 = this.gamma0;
    const root = (g) => Math.sqrt(Math.max((g0 * g0) / (g * g) - 1, 0));
    const even = (g) => Math.tan(g) - root(g);
    const odd = (g) => -1 / Math.tan(g) - root(g);
    const gammas = [];
    for (let j = 0; j * PI < g0; j++) {
      gammas.push([bisect(even, j * PI, Math.min(j * PI + PI / 2, g0)), "even"]);
      if (j * PI + PI / 2 < g0) gammas.push([bisect(odd, j * PI + PI / 2, Math.min((j + 1) * PI, g0)), "odd"]);
    }
    gammas.sort((p, q) => p[0] - q[0]);
    this._states = gammas.map(([g, parity], i) => {
      const l = g / a;
      let E = (hbar * l) ** 2 / (2 * m) - V0;
      let kappa = Math.sqrt(Math.max(-2 * m * E, 0)) / hbar;
      if (kappa < l) {
        // Near the top of the well E is what is left of two numbers that nearly cancel. The slope at the wall says it to all digits.
        kappa = Math.abs(parity === "even" ? l * Math.tan(g) : l / Math.tan(g));
        E = -((hbar * kappa) ** 2) / (2 * m);
      }
      return Object.freeze({ n: i + 1, parity, E, gamma: g, l, kappa });
    });
    this.count = this._states.length;
  }
  boundStates() {
    return this._states.map((s) => ({ ...s }));
  }
  #state(n) {
    positiveInt({ n });
    if (n > this.count) throw new RangeError(`the well has ${this.count} bound states, asked for n=${n}`);
    return this._states[n - 1];
  }
  energy(n) {
    return this.#state(n).E;
  }
  psi(n, x) {
    const s = this.#state(n);
    const { a } = this;
    const { l, kappa } = s;
    if (s.parity === "even") {
      const norm = 1 / Math.sqrt(a + Math.sin(2 * l * a) / (2 * l) + Math.cos(l * a) ** 2 / kappa);
      const edge = Math.cos(l * a);
      return mapX(x, (v) => norm * (Math.abs(v) < a ? Math.cos(l * v) : edge * Math.exp(-kappa * (Math.abs(v) - a))));
    }
    const norm = 1 / Math.sqrt(a - Math.sin(2 * l * a) / (2 * l) + Math.sin(l * a) ** 2 / kappa);
    const edge = Math.sin(l * a);
    return mapX(x, (v) => norm * (Math.abs(v) < a ? Math.sin(l * v) : Math.sign(v) * edge * Math.exp(-kappa * (Math.abs(v) - a))));
  }
}

function nonnegInt(obj) {
  for (const [k, v] of Object.entries(obj)) {
    if (!Number.isInteger(v) || v < 0) throw new RangeError(`${k} must be a non-negative integer, got ${v}`);
  }
}

class Harmonic {
  constructor({ omega, m = 1, hbar = 1 }) {
    positive({ omega, m, hbar });
    Object.assign(this, { omega, m, hbar });
    this.nMin = 0;
    this.x0 = Math.sqrt(hbar / (m * omega));
  }
  energy(n) {
    nonnegInt({ n });
    return this.hbar * this.omega * (n + 0.5);
  }
  psi(n, x) {
    nonnegInt({ n });
    const x0 = this.x0;
    const c0 = (PI * x0 * x0) ** -0.25;
    return mapX(x, (v) => {
      const xi = v / x0;
      let prev = 0;
      let cur = 1;
      let power = -0.5 * xi * xi;
      for (let j = 1; j <= n; j++) {
        [prev, cur, power] = tame(cur, Math.sqrt(2 / j) * xi * cur - Math.sqrt((j - 1) / j) * prev, power);
      }
      return c0 * whole(cur, power);
    });
  }
  meanX(n) {
    nonnegInt({ n });
    return 0;
  }
  sigmaX(n) {
    nonnegInt({ n });
    return this.x0 * Math.sqrt(n + 0.5);
  }
  sigmaP(n) {
    nonnegInt({ n });
    return (this.hbar / this.x0) * Math.sqrt(n + 0.5);
  }
  xMatrix(i, j) {
    nonnegInt({ i, j });
    return Math.abs(i - j) === 1 ? this.x0 * Math.sqrt(Math.max(i, j) / 2) : 0;
  }
}

const wells = Object.freeze({
  infinite: (opts) => new InfiniteWell(opts),
  finite: (opts) => new FiniteWell(opts),
  harmonic: (opts) => new Harmonic(opts),
});

// --- scatter ---------------------------------------------------------------------------------------------------------------
function energyCheck(E) {
  if (!(E > 0)) throw new RangeError(`E must be positive, got ${E}`);
}

class Barrier {
  constructor({ V0, a, m = 1, hbar = 1 }) {
    positive({ V0, a, m, hbar });
    Object.assign(this, { V0, a, m, hbar });
  }
  T(E) {
    energyCheck(E);
    const { V0, a, m, hbar } = this;
    if (E < V0) {
      const s = Math.sinh((Math.sqrt(2 * m * (V0 - E)) / hbar) * a);
      return 1 / (1 + (V0 * V0 * s * s) / (4 * E * (V0 - E)));
    }
    if (E > V0) {
      const s = Math.sin((Math.sqrt(2 * m * (E - V0)) / hbar) * a);
      return 1 / (1 + (V0 * V0 * s * s) / (4 * E * (E - V0)));
    }
    return 1 / (1 + (m * V0 * a * a) / (2 * hbar * hbar));
  }
  R(E) {
    return 1 - this.T(E);
  }
  TWide(E) {
    energyCheck(E);
    if (E >= this.V0) throw new RangeError("TWide needs E < V0");
    const beta = Math.sqrt(2 * this.m * (this.V0 - E)) / this.hbar;
    return ((16 * E * (this.V0 - E)) / (this.V0 * this.V0)) * Math.exp(-2 * beta * this.a);
  }
}

class Well {
  constructor({ V0, a, m = 1, hbar = 1 }) {
    positive({ V0, a, m, hbar });
    Object.assign(this, { V0, a, m, hbar });
  }
  T(E) {
    energyCheck(E);
    const s = Math.sin((2 * this.a * Math.sqrt(2 * this.m * (E + this.V0))) / this.hbar);
    return 1 / (1 + (this.V0 * this.V0 * s * s) / (4 * E * (E + this.V0)));
  }
  R(E) {
    return 1 - this.T(E);
  }
}

class Step {
  constructor({ V0, m = 1, hbar = 1 }) {
    positive({ m, hbar });
    Object.assign(this, { V0, m, hbar });
  }
  T(E) {
    energyCheck(E);
    if (E <= this.V0) return 0;
    const k1 = Math.sqrt(E);
    const k2 = Math.sqrt(E - this.V0);
    return (4 * k1 * k2) / ((k1 + k2) * (k1 + k2));
  }
  R(E) {
    return 1 - this.T(E);
  }
}

function sincD(q, d) {
  const z = C.scale(q, d);
  if (Math.hypot(z[0], z[1]) < 1e-4) {
    const z2 = C.mul(z, z);
    const z4 = C.mul(z2, z2);
    return C.scale(C.add(C.sub([1, 0], C.scale(z2, 1 / 6)), C.scale(z4, 1 / 120)), d);
  }
  return C.div(C.sin(z), q);
}
function propagate(q, d, psi, dpsi) {
  const c = C.cos(C.scale(q, d));
  const s = sincD(q, d);
  const q2s = C.mul(C.mul(q, q), s);
  return [C.add(C.mul(c, psi), C.mul(s, dpsi)), C.sub(C.mul(c, dpsi), C.mul(q2s, psi))];
}

class Piecewise {
  constructor({ edges, V, m = 1, hbar = 1 }) {
    positive({ m, hbar });
    this.edges = Array.from(edges, Number);
    this.V = Array.from(V, Number);
    if (this.edges.length < 1 || this.V.length !== this.edges.length + 1) {
      throw new RangeError("need at least one edge and V.length == edges.length + 1");
    }
    for (let i = 1; i < this.edges.length; i++) {
      if (!(this.edges[i] > this.edges[i - 1])) throw new RangeError("edges must be strictly increasing");
    }
    this.m = m;
    this.hbar = hbar;
  }
  solve(E) {
    const { edges: e, V, m, hbar } = this;
    if (!(E > V[0])) throw new RangeError("E must be above the potential on the incident (left) side");
    const qs = V.map((v) => C.scale(C.sqrtReal(2 * m * (E - v)), 1 / hbar));
    const k = qs[0][0];
    const kout = qs[qs.length - 1];
    let M = [[[1, 0], [0, 0]], [[0, 0], [1, 0]]];
    for (let j = 1; j < e.length; j++) {
      const q = qs[j];
      const d = e[j] - e[j - 1];
      const c = C.cos(C.scale(q, d));
      const s = sincD(q, d);
      const A = [[c, s], [C.scale(C.mul(C.mul(q, q), s), -1), c]];
      M = [
        [C.add(C.mul(A[0][0], M[0][0]), C.mul(A[0][1], M[1][0])), C.add(C.mul(A[0][0], M[0][1]), C.mul(A[0][1], M[1][1]))],
        [C.add(C.mul(A[1][0], M[0][0]), C.mul(A[1][1], M[1][0])), C.add(C.mul(A[1][0], M[0][1]), C.mul(A[1][1], M[1][1]))],
      ];
    }
    const ik = [0, k];
    const iq = [-kout[1], kout[0]];
    const kq = C.scale(kout, k);
    const num = C.add(C.sub(C.add(M[1][0], C.mul(ik, M[1][1])), C.mul(iq, M[0][0])), C.mul(kq, M[0][1]));
    const den = C.add(C.sub(C.add(C.mul(iq, M[0][0]), C.mul(kq, M[0][1])), M[1][0]), C.mul(ik, M[1][1]));
    const r = C.div(num, den);
    const starts = [[C.add([1, 0], r), C.mul(ik, C.sub([1, 0], r))]];
    for (let j = 1; j < e.length; j++) starts.push(propagate(qs[j], e[j] - e[j - 1], ...starts[j - 1]));
    // t straight from the matching conditions (det M = 1), not from the propagated state, whose growing and
    // decaying parts cancel under a barrier and would leave t accurate only to absolute round-off.
    const t = C.div(C.scale(ik, 2), den);
    const T = E > V[V.length - 1] ? (kout[0] / k) * C.abs2(t) : 0;
    const psiAt = (x) => {
      if (x < e[0]) {
        const u = x - e[0];
        return C.add(C.expi(k * u), C.mul(r, C.expi(-k * u)));
      }
      if (x >= e[e.length - 1]) return C.mul(t, C.exp(C.mul([0, 1], C.scale(kout, x - e[e.length - 1]))));
      let j = 1;
      while (j < e.length && x >= e[j]) j++;
      return propagate(qs[j], x - e[j - 1], ...starts[j - 1])[0];
    };
    return {
      r: { re: r[0], im: r[1] },
      t: { re: t[0], im: t[1] },
      T,
      R: C.abs2(r),
      psi: (x) => mapXc(x, psiAt),
    };
  }
}

const scatter = Object.freeze({
  barrier: (opts) => new Barrier(opts),
  well: (opts) => new Well(opts),
  step: (opts) => new Step(opts),
  piecewise: (opts) => new Piecewise(opts),
});

// --- packets ---------------------------------------------------------------------------------------------------------------
class FreeGaussian {
  constructor({ sigma0, x0 = 0, k0 = 0, m = 1, hbar = 1 }) {
    positive({ sigma0, m, hbar });
    Object.assign(this, { sigma0, x0, k0, m, hbar });
    this.sigmaK = 1 / (2 * sigma0);
  }
  psi(x, t = 0) {
    const { sigma0: s0, x0, k0, m, hbar } = this;
    const s2 = [s0 * s0, (hbar * t) / (2 * m)];
    const pref = C.scale(C.div([1, 0], C.sqrt(s2)), (2 * PI) ** -0.25 * Math.sqrt(s0));
    const inv4s2 = C.div([1, 0], C.scale(s2, 4));
    const v = (hbar * k0) / m;
    const ph0 = (-hbar * k0 * k0 * t) / (2 * m);
    return mapXc(x, (xv) => {
      const u = xv - x0 - v * t;
      const arg = C.add([0, k0 * (xv - x0) + ph0], C.scale(inv4s2, -u * u));
      return C.mul(pref, C.exp(arg));
    });
  }
  density(x, t = 0) {
    const p = this.psi(x, t);
    if (typeof x === "number") return p.re * p.re + p.im * p.im;
    const out = new Float64Array(x.length);
    for (let i = 0; i < x.length; i++) out[i] = p.re[i] * p.re[i] + p.im[i] * p.im[i];
    return out;
  }
  phi(k, t = 0) {
    const { sigma0: s0, x0, k0, m, hbar } = this;
    const pref = ((2 * s0 * s0) / PI) ** 0.25;
    return mapXc(k, (kv) => {
      const a = pref * Math.exp(-s0 * s0 * (kv - k0) * (kv - k0));
      const ph = -kv * x0 - (hbar * kv * kv * t) / (2 * m);
      return [a * Math.cos(ph), a * Math.sin(ph)];
    });
  }
  sigma(t = 0) {
    const tau = (this.hbar * t) / (2 * this.m * this.sigma0 * this.sigma0);
    return this.sigma0 * Math.sqrt(1 + tau * tau);
  }
  meanX(t = 0) {
    return this.x0 + (this.hbar * this.k0 * t) / this.m;
  }
}

const packets = Object.freeze({ freeGaussian: (opts) => new FreeGaussian(opts) });

// --- fourier ---------------------------------------------------------------------------------------------------------------
class Box {
  constructor({ a }) {
    positive({ a });
    this.a = a;
  }
  psi(x) {
    const h = 1 / Math.sqrt(2 * this.a);
    return mapX(x, (v) => (Math.abs(v) < this.a ? h : 0));
  }
  phi(k) {
    const a = this.a;
    const pref = Math.sqrt(a / PI);
    return mapX(k, (kv) => {
      const z = kv * a;
      return pref * (Math.abs(z) < 1e-6 ? 1 - (z * z) / 6 : Math.sin(z) / z);
    });
  }
  seriesCoeff(n, L) {
    if (L < 2 * this.a) throw new RangeError("the period L must cover the box, L >= 2a");
    if (!Number.isInteger(n)) throw new RangeError("n must be an integer");
    return Math.sqrt((2 * PI) / L) * this.phi((2 * PI * n) / L);
  }
}

const fourier = Object.freeze({ box: (opts) => new Box(opts) });

// --- superpose ---------------------------------------------------------------------------------------------------------------
class Superposition {
  constructor({ basis, coeffs, normalize = true }) {
    const c = Array.from(coeffs, cplx);
    const total = c.reduce((s, v) => s + C.abs2(v), 0);
    if (c.length === 0 || total === 0) throw new RangeError("need at least one non-zero coefficient");
    const scale = normalize ? 1 / Math.sqrt(total) : 1;
    this.basis = basis;
    this._c = c.map((v) => C.scale(v, scale));
    this.coeffs = this._c.map((v) => ({ re: v[0], im: v[1] }));
    this.probabilities = Float64Array.from(this._c, C.abs2);
    this.nMin = basis.nMin ?? 1;
    this.energies = Float64Array.from(this._c, (_, i) => basis.energy(i + this.nMin));
    let mean = 0;
    for (let i = 0; i < c.length; i++) mean += this.probabilities[i] * this.energies[i];
    let v = 0;
    for (let i = 0; i < c.length; i++) v += this.probabilities[i] * (this.energies[i] - mean) ** 2;
    this.meanEnergy = mean;
    this.deltaEnergy = Math.sqrt(Math.max(v, 0));
  }
  psi(x, t = 0) {
    const terms = [];
    this._c.forEach((cn, i) => {
      if (cn[0] !== 0 || cn[1] !== 0) terms.push([i + this.nMin, C.mul(cn, C.expi((-this.energies[i] * t) / this.basis.hbar))]);
    });
    return mapXc(x, (xv) => {
      let re = 0;
      let im = 0;
      for (const [n, w] of terms) {
        const p = this.basis.psi(n, xv);
        re += w[0] * p;
        im += w[1] * p;
      }
      return [re, im];
    });
  }
  density(x, t = 0) {
    const p = this.psi(x, t);
    if (typeof x === "number") return p.re * p.re + p.im * p.im;
    const out = new Float64Array(x.length);
    for (let i = 0; i < x.length; i++) out[i] = p.re[i] * p.re[i] + p.im[i] * p.im[i];
    return out;
  }
  psiMap(x, t) {
    const { hbar } = this.basis;
    const nx = x.length;
    const terms = [];
    this._c.forEach((cn, i) => {
      if (cn[0] !== 0 || cn[1] !== 0) terms.push([cn, this.energies[i], this.basis.psi(i + this.nMin, x)]);
    });
    const re = new Float64Array(t.length * nx);
    const im = new Float64Array(t.length * nx);
    for (let r = 0; r < t.length; r++) {
      const o = r * nx;
      for (const [cn, E, f] of terms) {
        const w = C.mul(cn, C.expi((-E * t[r]) / hbar));
        for (let i = 0; i < nx; i++) {
          re[o + i] += w[0] * f[i];
          im[o + i] += w[1] * f[i];
        }
      }
    }
    return { re, im };
  }
  meanX(t = 0) {
    if (typeof this.basis.xMatrix !== "function") throw new RangeError("meanX needs a basis with xMatrix");
    const c = this._c;
    const hb = this.basis.hbar;
    let total = 0;
    for (let i = 0; i < c.length; i++) {
      for (let j = 0; j < c.length; j++) {
        if (C.abs2(c[i]) === 0 || C.abs2(c[j]) === 0) continue;
        const w = C.mul(C.mul([c[i][0], -c[i][1]], c[j]), C.expi(((this.energies[i] - this.energies[j]) * t) / hb));
        total += w[0] * this.basis.xMatrix(i + this.nMin, j + this.nMin);
      }
    }
    return total;
  }
  beatPeriod(i, j) {
    const dE = Math.abs(this.basis.energy(i) - this.basis.energy(j));
    if (dE === 0) throw new RangeError("equal energies have no beat");
    return (2 * PI * this.basis.hbar) / dE;
  }
}

function superpose(opts) {
  return new Superposition(opts);
}

// --- solve1d ---------------------------------------------------------------------------------------------------------------
function dirichletV(grid, V) {
  if (grid.kind !== "dirichlet") throw new RangeError("solve1d needs a Dirichlet grid");
  if (V.length !== grid.n) throw new RangeError(`V must have one value per grid point (${grid.n})`);
  return Float64Array.from(V);
}

/** Eigenvalues below lam of the tridiagonal matrix with diagonal d and constant off-diagonal −t (Sturm count). */
function sturmCount(d, t, lam) {
  let count = 0;
  let q = d[0] - lam;
  const t2 = t * t;
  const tiny = 1e-300;
  for (let i = 0; ; ) {
    if (q < 0) count++;
    if (++i >= d.length) break;
    q = d[i] - lam - t2 / (q === 0 ? tiny : q);
  }
  return count;
}

/** Solve a tridiagonal system with partial pivoting (LAPACK dgtsv); zero pivots become tiny, which is to be large enough for b / tiny to be squared. */
function solveTridiagonal(dl, d, du, b, tiny) {
  const n = d.length;
  for (let i = 0; i < n - 1; i++) {
    if (Math.abs(d[i]) >= Math.abs(dl[i])) {
      if (d[i] === 0) d[i] = tiny;
      const fact = dl[i] / d[i];
      d[i + 1] -= fact * du[i];
      b[i + 1] -= fact * b[i];
      dl[i] = 0;
    } else {
      const fact = d[i] / dl[i];
      d[i] = dl[i];
      const temp = d[i + 1];
      d[i + 1] = du[i] - fact * temp;
      if (i < n - 2) {
        dl[i] = du[i + 1];
        du[i + 1] = -fact * dl[i];
      }
      du[i] = temp;
      const tb = b[i];
      b[i] = b[i + 1];
      b[i + 1] = tb - fact * b[i + 1];
    }
  }
  if (d[n - 1] === 0) d[n - 1] = tiny;
  b[n - 1] /= d[n - 1];
  if (n > 1) b[n - 2] = (b[n - 2] - du[n - 2] * b[n - 1]) / d[n - 2];
  for (let i = n - 3; i >= 0; i--) b[i] = (b[i] - du[i] * b[i + 1] - dl[i] * b[i + 2]) / d[i];
}

function fixSign(v) {
  let max = 0;
  for (const x of v) max = Math.max(max, Math.abs(x));
  for (let i = 0; i < v.length; i++) {
    if (Math.abs(v[i]) > 1e-6 * max) {
      if (v[i] < 0) for (let j = 0; j < v.length; j++) v[j] = -v[j];
      break;
    }
  }
  return v;
}

/** The lowest `count` eigenpairs of the tridiagonal matrix with diagonal d and constant off-diagonal −t, with Σv²·step = 1. */
function lowest(d, t, count, step = 1) {
  const n = d.length;
  let lo0 = Infinity;
  let hi0 = -Infinity;
  for (const v of d) {
    lo0 = Math.min(lo0, v - 2 * t);
    hi0 = Math.max(hi0, v + 2 * t);
  }
  const energies = new Float64Array(count);
  const states = [];
  const round = Math.max(Number.EPSILON * (hi0 - lo0), 1e-300);
  for (let i = 0; i < count; i++) {
    // The (i+1)-th eigenvalue: the smallest lam with more than i eigenvalues below it.
    let lo = i > 0 ? energies[i - 1] : lo0;
    let hi = hi0;
    for (let it = 0; it < 2000; it++) {
      const mid = 0.5 * (lo + hi);
      if (mid <= lo || mid >= hi) break;
      if (sturmCount(d, t, mid) > i) hi = mid;
      else lo = mid;
    }
    const lam = 0.5 * (lo + hi);
    energies[i] = lam;
    // Inverse iteration from a fixed, non-symmetric start vector. Levels can be as close as rounding, in two wells with a high wall between
    // them for one, and then it leads to any mixture of their states. So each has a start of its own and is kept apart from those just below.
    const v = Float64Array.from({ length: n }, (_, j) => 1 + 0.5 * Math.sin(1.7 * j + 0.3 + i));
    const near = states.filter((_, k) => lam - energies[k] < 1e-3 * (hi0 - lo0));
    for (let it = 0; it < 3; it++) {
      const dl = new Float64Array(n - 1).fill(-t);
      const du = new Float64Array(n - 1).fill(-t);
      const dd = Float64Array.from(d, (x) => x - lam);
      solveTridiagonal(dl, dd, du, v, round);
      for (const u of [...near, ...near]) { // twice, as one pass leaves rounding, which can be most of what is left
        let along = 0;
        for (let j = 0; j < n; j++) along += u[j] * v[j] * step;
        for (let j = 0; j < n; j++) v[j] -= along * u[j];
      }
      let s = 0;
      for (const x of v) s += x * x;
      const inv = 1 / Math.sqrt(s * step);
      for (let j = 0; j < n; j++) v[j] *= inv;
    }
    states.push(fixSign(v));
  }
  return { energies, states };
}

function eigen({ V, grid, m = 1, hbar = 1, count = 5 }) {
  const Vg = dirichletV(grid, V);
  positive({ m, hbar });
  positiveInt({ count });
  const n = grid.n;
  if (count > n) throw new RangeError("count is larger than the number of grid points");
  const t = (hbar * hbar) / (2 * m * grid.dx * grid.dx);
  return lowest(Float64Array.from(Vg, (v) => v + 2 * t), t, count, grid.dx);
}

function shoot({ V, grid, E, m = 1, hbar = 1 }) {
  const Vg = dirichletV(grid, V);
  positive({ m, hbar });
  const n = grid.n;
  const h2 = (grid.dx * grid.dx) / 12;
  const g = (j) => (2 * m * (Vg[Math.min(Math.max(j - 1, 0), n - 1)] - E)) / (hbar * hbar);
  const psi = new Float64Array(n + 2);
  psi[1] = grid.dx;
  for (let j = 1; j <= n; j++) {
    psi[j + 1] = (2 * (1 + 5 * h2 * g(j)) * psi[j] - (1 - h2 * g(j - 1)) * psi[j - 1]) / (1 - h2 * g(j + 1));
  }
  return { psi: psi.slice(1, n + 1), mismatch: psi[n + 1] };
}

/** Solves with the matrix that has `d` on its diagonal and −t beside it and in the two corners. `ok` says whether it is positive. */
class Ring {
  constructor(d, t) {
    const n = d.length;
    const [pivot, side, end] = [new Float64Array(n), new Float64Array(n), new Float64Array(n)];
    let [now, corner, last] = [d[0], -t, d[n - 1]];
    for (let i = 0; i < n - 1; i++) {
      if (i === n - 2) corner -= t;
      if (!(now > 0)) break;
      pivot[i] = now;
      side[i] = i < n - 2 ? -t / now : 0;
      end[i] = corner / now;
      last -= (corner * corner) / now;
      now = d[i + 1] + t * side[i];
      corner = t * end[i];
    }
    pivot[n - 1] = last;
    this.ok = pivot.every((v) => v > 0);
    Object.assign(this, { n, pivot, side, end });
  }
  solve(b) {
    const { n, pivot, side, end } = this;
    const x = Float64Array.from(b);
    for (let i = 0; i < n - 1; i++) {
      x[i + 1] -= side[i] * x[i];
      x[n - 1] -= end[i] * x[i];
    }
    for (let i = 0; i < n; i++) x[i] /= pivot[i];
    for (let i = n - 2; i >= 0; i--) x[i] -= side[i] * x[i + 1] + end[i] * x[n - 1];
    return x;
  }
}

const FLOOR = 1e-26; // the energy still to be gained, as a share of all there is, at which the search ends
/** The state of least energy with g|ψ|² added to V: conjugate gradients on the unit sphere, each step led by the energy's own curvature. */
function groundOfMany({ V, grid, g, m = 1, hbar = 1 }) {
  if (grid.kind !== "periodic") throw new RangeError("condensate needs a periodic grid");
  const { n, dx, length } = grid;
  if (n < 4) throw new RangeError("condensate needs at least 4 points");
  if (V.length !== n || !Array.from(V).every(Number.isFinite)) throw new RangeError(`V must have one finite value per grid point (${n})`);
  positive({ m, hbar });
  if (!Number.isFinite(g)) throw new RangeError(`g must be finite, got ${g}`);
  const dot = (a, b) => {
    let s = 0;
    for (let i = 0; i < n; i++) s += a[i] * b[i];
    return s * dx;
  };
  const plus = (a, by, b) => a.map((v, i) => v + by * b[i]);
  const unit = (f) => {
    const by = 1 / Math.sqrt(dot(f, f));
    return f.map((v) => v * by);
  };
  const low = V.reduce((a, b) => Math.min(a, b), Infinity);
  const W = Float64Array.from(V, (v) => v - low);
  const unitCost = (hbar * hbar) / (2 * m);
  const cost = Float64Array.from({ length: n }, (_, j) => (unitCost * ((j < n - Math.floor(n / 2) ? j : j - n) * grid.dk) ** 2) / n);
  /** The energy without g of two real functions at once, as the two halves of a complex one. */
  const H = (a, b) => {
    const [re, im] = [Float64Array.from(a), Float64Array.from(b)];
    fft(re, im);
    for (let j = 0; j < n; j++) {
      re[j] *= cost[j];
      im[j] *= -cost[j];
    }
    fft(re, im);
    return [re.map((v, i) => v + W[i] * a[i]), im.map((v, i) => W[i] * b[i] - v)];
  };
  // The three-point stencil stands in for the kinetic energy where an equation has to be solved: that is quick, and it need not be exact.
  const t = unitCost / (dx * dx);
  const smallest = unitCost / (length * length);
  // The start is what an even push everywhere makes of the empty system: it is large where a particle likes to be.
  let psi = new Ring(W.map((v) => v + 2 * t + smallest), t).solve(new Float64Array(n).fill(1));
  if (g < 0) { // drawn together at one place, or an even spread would never break up
    let lowest = 0;
    for (let i = 0; i < n; i++) if (W[i] === 0 && (W[lowest] !== 0 || Math.abs(i - Math.floor(n / 2)) < Math.abs(lowest - Math.floor(n / 2)))) lowest = i;
    psi = psi.map((v, i) => {
      const far = Math.abs(grid.x[i] - grid.x[lowest]);
      const near = Math.min(far, length - far);
      return ((1 - near / (4 * length)) * v) / Math.cosh(Math.min((-g / (4 * unitCost)) * near, 300)); // the first factor breaks a tie also where g is tiny
    });
  }
  psi = unit(psi.map(Math.abs));
  let [h] = H(psi, psi);
  let before = null;
  let [least, waited] = [Infinity, 0];
  for (;;) {
    const rho = psi.map((v) => v * v);
    const [a, q0] = [dot(psi, h), dot(rho, rho)];
    const mu = a + g * q0;
    let r = h.map((v, i) => v + (g * rho[i] - mu) * psi[i]);
    r = plus(r, -dot(psi, r), psi);
    const scale = smallest + a + Math.abs(g) * q0;
    let shift = Math.max(Math.sqrt(dot(r, r)), 1e-12 * scale);
    let M;
    for (;;) {
      M = new Ring(rho.map((v, i) => W[i] + 2 * t + (g > 0 ? 3 * g : g) * v - mu + shift), t);
      if (M.ok) break;
      shift *= 4;
    }
    const y = M.solve(psi);
    let z = M.solve(r);
    z = plus(z, -dot(psi, z) / dot(psi, y), y);
    z = plus(z, -dot(psi, z), psi);
    const gain = dot(r, z);
    waited = gain < least / 2 ? 0 : waited + 1;
    least = Math.min(least, gain);
    if (gain <= FLOOR * scale || (waited >= 20 && gain <= 1e-16 * scale)) break;
    if (!(waited < 500)) throw new RangeError("no state of least energy was found");
    const down = z.map((v) => -v);
    let d = down;
    if (before) {
      const more = Math.max(0, (gain - dot(before.r, z)) / before.gain);
      d = d.map((v, i) => v + more * before.d[i]);
      d = plus(d, -dot(psi, d), psi);
      if (dot(d, r) >= 0) d = down;
    }
    before = { r, gain, d };
    const u = unit(d);
    // The energy along the great circle ψ cos θ + u sin θ, and the lowest place on it.
    const [Hu, Hpsi] = H(u, psi);
    const [e, slope0] = [dot(u, Hu), dot(u, r)];
    let [q1, q2, q3, q4] = [0, 0, 0, 0];
    for (let i = 0; i < n; i++) {
      const [p, q] = [psi[i], u[i]];
      q1 += p * p * p * q;
      q2 += p * p * q * q;
      q3 += p * q * q * q;
      q4 += q * q * q * q;
    }
    [q1, q2, q3, q4] = [q1 * dx, q2 * dx, q3 * dx, q4 * dx];
    const slope = (angle) => {
      const [c, s] = [Math.cos(angle), Math.sin(angle)];
      return (e - a) * c * s + slope0 * (c * c - s * s) +
        g * (q1 * s * s * (1 - 4 * c * c) + c * s * (3 * q2 * (c * c - s * s) - q0 * c * c + q4 * s * s) + q3 * s * s * (3 * c * c - s * s));
    };
    const bend = e - a + g * (3 * q2 - q0);
    let [lo, hi] = [0, bend > 0 ? Math.min((-2 * slope0) / bend, 1) : 0.1];
    while (slope(hi) < 0 && hi < PI) [lo, hi] = [hi, 2 * hi];
    for (let mid = (lo + hi) / 2; lo < mid && mid < hi; mid = (lo + hi) / 2) {
      if (slope(mid) < 0) lo = mid;
      else hi = mid;
    }
    const [c, s] = [Math.cos(hi), Math.sin(hi)];
    psi = psi.map((v, i) => c * v + s * u[i]);
    const by = 1 / Math.sqrt(dot(psi, psi));
    psi = psi.map((v) => v * by);
    h = Hpsi.map((v, i) => (c * v + s * Hu[i]) * by);
  }
  if (psi.reduce((sum, v) => sum + v, 0) < 0) psi = psi.map((v) => -v);
  const rho = psi.map((v) => v * v);
  const [kinetic, potential, interaction] = [dot(psi, H(psi, psi)[0].map((v, i) => v - W[i] * psi[i])), dot(V, rho), (g / 2) * dot(rho, rho)];
  return { psi, mu: kinetic + potential + 2 * interaction, energy: kinetic + potential + interaction, kinetic, potential, interaction };
}

const solve1d = Object.freeze({ eigen, shoot, condensate: groundOfMany });

// --- evolve1d ---------------------------------------------------------------------------------------------------------------
// A wave or field on a one-dimensional grid is flat, not a matrix with the same outer length.
function linePart(part, n, name) {
  if (part?.length !== n || !(Array.isArray(part) ? Array.from(part).every((v) => typeof v === "number")
    : ArrayBuffer.isView(part) && typeof part[0] === "number")) {
    throw new RangeError(`${name} must have one value per grid point (${n})`);
  }
}
function lineWave(psi, n) {
  if (psi && psi.re !== undefined && psi.im !== undefined) {
    linePart(psi.re, n, "psi.re");
    linePart(psi.im, n, "psi.im");
  } else linePart(psi, n, "psi");
  return asComplex(psi);
}
class SplitStep {
  constructor({ grid, V, dt, m = 1, hbar = 1, mask = null, g = 0 }) {
    if (grid.kind !== "periodic") throw new RangeError("splitStep needs a periodic grid");
    positive({ m, hbar });
    if (!Number.isFinite(g)) throw new RangeError(`g must be finite, got ${g}`);
    const n = grid.n;
    linePart(V, n, "V");
    if (mask !== null) linePart(mask, n, "mask");
    this.grid = grid;
    this.dt = dt;
    this._vRe = new Float64Array(n);
    this._vIm = new Float64Array(n);
    this._kRe = new Float64Array(n);
    this._kIm = new Float64Array(n);
    for (let j = 0; j < n; j++) {
      const ph = (-0.5 * V[j] * dt) / hbar;
      this._vRe[j] = Math.cos(ph);
      this._vIm[j] = Math.sin(ph);
      // FFT-ordered k: 0, 1, …, then the negatives.
      const s = j < n - Math.floor(n / 2) ? j : j - n;
      const k = s * grid.dk;
      const pk = (-hbar * k * k * dt) / (2 * m);
      this._kRe[j] = Math.cos(pk) / n; // the 1/n of the inverse FFT folded in
      this._kIm[j] = Math.sin(pk) / n;
    }
    this._mask = mask ? Float64Array.from(mask) : null;
    this.g = g;
    this._turn = g ? Float64Array.from(V, (v) => (-v * dt) / hbar) : null; // what a whole step of V turns the phase by
    this._push = (-g * dt) / hbar; // and one of g|ψ|², for each unit of |ψ|²
  }
  /** A step of the kinetic energy, in place. */
  _kinetic(re, im) {
    const { _kRe: kr, _kIm: ki } = this;
    fft(re, im);
    for (let j = 0; j < re.length; j++) {
      const r = re[j] * kr[j] - im[j] * ki[j];
      im[j] = -(re[j] * ki[j] + im[j] * kr[j]); // conjugate for the inverse transform
      re[j] = r;
    }
    fft(re, im);
    for (let j = 0; j < re.length; j++) im[j] = -im[j];
  }
  /** With g: V + g|ψ|² only turns phases, so |ψ|² stays the same through it, and the half steps at the end of one step and the start of the next are one. */
  _meanField(re, im, steps) {
    const { _turn: turn, _push: push, _mask: mask } = this;
    for (let s = 0; s <= steps; s++) {
      if (s) this._kinetic(re, im);
      const w = s && s < steps ? 1 : 0.5;
      for (let j = 0; j < re.length; j++) {
        const keep = s && mask ? mask[j] : 1; // the mask comes between the two halves
        const share = w === 1 ? (1 + keep * keep) / 2 : 0.5;
        const ph = w * turn[j] + push * share * (re[j] * re[j] + im[j] * im[j]);
        const [c, d] = [keep * Math.cos(ph), keep * Math.sin(ph)];
        const r = re[j] * c - im[j] * d;
        im[j] = re[j] * d + im[j] * c;
        re[j] = r;
      }
    }
    return { re, im };
  }
  step(psi, steps = 1) {
    positiveInt({ steps });
    const n = this.grid.n;
    const { re, im } = lineWave(psi, n);
    if (this.g) return this._meanField(re, im, steps);
    const { _vRe: vr, _vIm: vi, _kRe: kr, _kIm: ki, _mask: mask } = this;
    for (let s = 0; s < steps; s++) {
      for (let j = 0; j < n; j++) {
        const r = re[j] * vr[j] - im[j] * vi[j];
        im[j] = re[j] * vi[j] + im[j] * vr[j];
        re[j] = r;
      }
      fft(re, im);
      for (let j = 0; j < n; j++) {
        // Multiply by the kinetic phase, then conjugate for the inverse transform.
        const r = re[j] * kr[j] - im[j] * ki[j];
        im[j] = -(re[j] * ki[j] + im[j] * kr[j]);
        re[j] = r;
      }
      fft(re, im);
      for (let j = 0; j < n; j++) {
        const r = re[j];
        const i = -im[j];
        re[j] = r * vr[j] - i * vi[j];
        im[j] = r * vi[j] + i * vr[j];
        if (mask) {
          re[j] *= mask[j];
          im[j] *= mask[j];
        }
      }
    }
    return { re, im };
  }
}

function absorbingMask({ grid, width }) {
  positive({ width });
  const left = grid.x[0];
  const right = left + grid.n * grid.dx;
  return mapX(grid.x, (x) => {
    const d = Math.min(x - left, right - x);
    const s = Math.min(Math.max(1 - d / width, 0), 1);
    return Math.cos(0.5 * PI * s) ** 0.125;
  });
}

/** One wave for each of a few levels, which V mixes at every place. */
class Coupled {
  constructor({ grid, V, dt, g = 0, m = 1, hbar = 1, mask = null }) {
    this._free = new SplitStep({ grid, V: new Float64Array(grid.n), dt, m, hbar, mask, g });
    const [n, levels] = [grid.n, V.length];
    if (levels === 0 || V.some((row) => row.length !== levels)) throw new RangeError("V must have as many entries in each row as it has rows");
    const entry = (v) => {
      if (typeof v === "number" || typeof v.re === "number") {
        const [x, y] = cplx(v);
        return { re: new Float64Array(n).fill(x), im: new Float64Array(n).fill(y) };
      }
      const all = finite(v, "V");
      if (all.re.length !== n) throw new RangeError(`each entry of V must be a number or one value per grid point (${n})`);
      return all;
    };
    const at = V.flatMap((row) => Array.from(row, entry));
    // e^{−iV dt/ħ} at every place, for half a step and for a whole one, entry by entry.
    const [half, whole] = [0, 1].map(() => at.map(() => zeros(n)));
    for (let j = 0; j < n; j++) {
      const { values, vectors: v } = hermitianEigen(hermitian({ re: at.map((e) => e.re[j]), im: at.map((e) => e.im[j]) }, "V"));
      [half, whole].forEach((out, s) => {
        for (let k = 0; k < levels; k++) {
          const [c, d] = C.expi((-values[k] * dt * (s ? 1 : 0.5)) / hbar);
          for (let a = 0; a < levels; a++) {
            const [x, y] = [v.re[a * levels + k] * c - v.im[a * levels + k] * d, v.re[a * levels + k] * d + v.im[a * levels + k] * c];
            for (let b = 0; b < levels; b++) {
              const [p, q] = [v.re[b * levels + k], v.im[b * levels + k]];
              out[a * levels + b].re[j] += x * p + y * q;
              out[a * levels + b].im[j] += y * p - x * q;
            }
          }
        }
      });
    }
    Object.assign(this, { grid, dt, g, m, hbar, levels, _half: half, _whole: whole });
  }
  step(psi, steps = 1) {
    positiveInt({ steps });
    const { levels, _free: free } = this;
    const { n } = this.grid;
    if (psi.length !== levels) throw new RangeError(`psi must be a list of ${levels} waves`);
    const waves = Array.from(psi, (wave) => lineWave(wave, n));
    const [x, y] = [new Float64Array(levels), new Float64Array(levels)];
    for (let s = 0; s <= steps; s++) {
      if (s) for (const { re, im } of waves) free._kinetic(re, im);
      const between = s && s < steps;
      const by = between ? this._whole : this._half;
      for (let j = 0; j < n; j++) {
        const keep = s && free._mask ? free._mask[j] : 1;
        let [c, d] = [keep, 0];
        if (this.g) {
          let all = 0;
          for (const { re, im } of waves) all += re[j] * re[j] + im[j] * im[j];
          const ph = free._push * all * (between ? (1 + keep * keep) / 2 : 0.5);
          [c, d] = [keep * Math.cos(ph), keep * Math.sin(ph)];
        }
        for (let a = 0; a < levels; a++) {
          let [u, v] = [0, 0];
          for (let b = 0; b < levels; b++) {
            const e = by[a * levels + b];
            const { re, im } = waves[b];
            u += e.re[j] * re[j] - e.im[j] * im[j];
            v += e.re[j] * im[j] + e.im[j] * re[j];
          }
          x[a] = u * c - v * d;
          y[a] = u * d + v * c;
        }
        for (let a = 0; a < levels; a++) {
          waves[a].re[j] = x[a];
          waves[a].im[j] = y[a];
        }
      }
    }
    return waves;
  }
}

const evolve1d = Object.freeze({ splitStep: (opts) => new SplitStep(opts), coupled: (opts) => new Coupled(opts), absorbingMask });

// --- evolve2d ---------------------------------------------------------------------------------------------------------------
// Transforms along the first axis of an n × b array with contiguous rows, for n a power of two. The forward transform is
// decimation in frequency and leaves its output in bit-reversed order; the inverse is decimation in time and takes that
// order back, so neither permutes. Two radix-2 stages at a time; the inner loop runs along a row, which keeps it in cache.
function rowsPlan(n) {
  const key = `r${n}`;
  let p = fftCache.get(key);
  if (!p) {
    p = { cos: new Float64Array(n), sin: new Float64Array(n), rev: new Uint32Array(n), odd: Math.log2(n) % 2 === 1 };
    for (let k = 0; k < n; k++) {
      p.cos[k] = Math.cos((2 * PI * k) / n);
      p.sin[k] = -Math.sin((2 * PI * k) / n);
      p.rev[k] = k & 1 ? (p.rev[k >> 1] >> 1) | (n >> 1) : p.rev[k >> 1] >> 1;
    }
    fftCache.set(key, p);
  }
  return p;
}
function radix2Rows(re, im, n, b) {
  for (let blk = 0; blk < n; blk += 2) {
    let p = blk * b;
    const end = p + b;
    for (let q = end; p < end; p++, q++) {
      const r = re[q];
      const i = im[q];
      re[q] = re[p] - r;
      im[q] = im[p] - i;
      re[p] += r;
      im[p] += i;
    }
  }
}
function forwardRows(re, im, n, b, { cos, sin, odd }) {
  for (let len = n; len >= 4; len >>= 2) {
    const quarter = len >> 2;
    const st = n / len;
    for (let blk = 0; blk < n; blk += len) {
      for (let k = 0; k < quarter; k++) {
        const w1r = cos[k * st], w1i = sin[k * st];
        const w2r = cos[2 * k * st], w2i = sin[2 * k * st];
        const w3r = cos[3 * k * st], w3i = sin[3 * k * st];
        let i0 = (blk + k) * b;
        let i1 = i0 + quarter * b, i2 = i1 + quarter * b, i3 = i2 + quarter * b;
        for (const end = i0 + b; i0 < end; i0++, i1++, i2++, i3++) {
          const s0r = re[i0] + re[i2], s0i = im[i0] + im[i2], d0r = re[i0] - re[i2], d0i = im[i0] - im[i2];
          const s1r = re[i1] + re[i3], s1i = im[i1] + im[i3], d1r = re[i1] - re[i3], d1i = im[i1] - im[i3];
          re[i0] = s0r + s1r;
          im[i0] = s0i + s1i;
          let r = s0r - s1r, i = s0i - s1i;
          re[i1] = r * w2r - i * w2i;
          im[i1] = r * w2i + i * w2r;
          r = d0r + d1i;
          i = d0i - d1r;
          re[i2] = r * w1r - i * w1i;
          im[i2] = r * w1i + i * w1r;
          r = d0r - d1i;
          i = d0i + d1r;
          re[i3] = r * w3r - i * w3i;
          im[i3] = r * w3i + i * w3r;
        }
      }
    }
  }
  if (odd) radix2Rows(re, im, n, b);
}
function inverseRows(re, im, n, b, { cos, sin, odd }) {
  if (odd) radix2Rows(re, im, n, b);
  for (let len = odd ? 8 : 4; len <= n; len *= 4) {
    const quarter = len >> 2;
    const st = n / len;
    for (let blk = 0; blk < n; blk += len) {
      for (let k = 0; k < quarter; k++) {
        const w1r = cos[k * st], w1i = -sin[k * st];
        const w2r = cos[2 * k * st], w2i = -sin[2 * k * st];
        const w3r = cos[3 * k * st], w3i = -sin[3 * k * st];
        let i0 = (blk + k) * b;
        let i1 = i0 + quarter * b, i2 = i1 + quarter * b, i3 = i2 + quarter * b;
        for (const end = i0 + b; i0 < end; i0++, i1++, i2++, i3++) {
          const c1r = re[i1] * w2r - im[i1] * w2i, c1i = re[i1] * w2i + im[i1] * w2r;
          const c2r = re[i2] * w1r - im[i2] * w1i, c2i = re[i2] * w1i + im[i2] * w1r;
          const c3r = re[i3] * w3r - im[i3] * w3i, c3i = re[i3] * w3i + im[i3] * w3r;
          const s0r = re[i0] + c1r, s0i = im[i0] + c1i, s1r = re[i0] - c1r, s1i = im[i0] - c1i;
          const d0r = c2r + c3r, d0i = c2i + c3i, d1r = c2r - c3r, d1i = c2i - c3i;
          re[i0] = s0r + d0r;
          im[i0] = s0i + d0i;
          re[i1] = s1r - d1i;
          im[i1] = s1i + d1r;
          re[i2] = s0r - d0r;
          im[i2] = s0i - d0i;
          re[i3] = s1r + d1i;
          im[i3] = s1i - d1r;
        }
      }
    }
  }
}
/** out[j * n + i] = a[i * b + j], in blocks so that both sides stay in cache. */
function transpose(a, out, n, b) {
  for (let i0 = 0; i0 < n; i0 += 16) {
    const i1 = Math.min(i0 + 16, n);
    for (let j0 = 0; j0 < b; j0 += 16) {
      const j1 = Math.min(j0 + 16, b);
      for (let i = i0; i < i1; i++) for (let j = j0; j < j1; j++) out[j * n + i] = a[i * b + j];
    }
  }
}

/** The kinetic phases e^{−iħk²dt/2m}/n of one axis, in bit-reversed order. */
function kineticPhases(g, dt, m, hbar, rev) {
  const c = new Float64Array(g.n);
  const s = new Float64Array(g.n);
  for (let j = 0; j < g.n; j++) {
    const f = rev[j];
    const k = (f < g.n / 2 ? f : f - g.n) * g.dk;
    const ph = (-hbar * k * k * dt) / (2 * m);
    c[j] = Math.cos(ph) / g.n;
    s[j] = Math.sin(ph) / g.n;
  }
  return { c, s };
}

/**
 * One axis of e^{−i dt (p − A)²/2mħ}. Along a single axis A is a pure gauge: `turn` is e^{iΛ/ħ}, with Λ the running integral of
 * A less its mean so that it is periodic, and `phase` turns each p − mean, with the axis first and in bit-reversed order.
 */
function axisKinetic(g, A, lines, at, dt, m, hbar, rev) {
  const { n, dx } = g;
  const turn = { c: new Float64Array(n * lines), s: new Float64Array(n * lines) };
  const phase = { c: new Float64Array(n * lines), s: new Float64Array(n * lines) };
  const link = new Float64Array(n);
  for (let b = 0; b < lines; b++) {
    let mean = 0;
    for (let i = 0; i < n; i++) {
      const a = (j) => A[at(j & (n - 1), b)];
      link[i] = (dx * (13 * (a(i) + a(i + 1)) - a(i - 1) - a(i + 2))) / 24;
      mean += link[i];
    }
    mean /= g.length;
    let run = 0;
    for (let i = 0; i < n; i++) {
      const lam = (run - mean * dx * i) / hbar;
      run += link[i];
      turn.c[at(i, b)] = Math.cos(lam);
      turn.s[at(i, b)] = Math.sin(lam);
      const f = rev[i];
      const p = hbar * (f < n / 2 ? f : f - n) * g.dk - mean;
      const ph = (-p * p * dt) / (2 * m * hbar);
      phase.c[i * lines + b] = Math.cos(ph) / n;
      phase.s[i * lines + b] = Math.sin(ph) / n;
    }
  }
  return { turn, phase };
}

class SplitStep2D {
  constructor({ grid, V, dt, m = 1, hbar = 1, mask = null, A = null, g = 0 }) {
    if (!(grid instanceof Grid2D)) throw new RangeError("evolve2d needs a Grid2D");
    positive({ m, hbar });
    if (!Number.isFinite(g)) throw new RangeError(`g must be finite, got ${g}`);
    const { nx, ny, size } = grid;
    for (const n of [nx, ny]) {
      if (n < 2 || (n & (n - 1)) !== 0) throw new RangeError(`evolve2d needs a power of two along each axis, got ${n}`);
    }
    if (mask && mask.length !== size) throw new RangeError(`mask must have one value per grid point (${size})`);
    if (A && (A.length !== 2 || A[0].length !== size || A[1].length !== size)) {
      throw new RangeError(`A must be a pair of arrays with one value per grid point (${size})`);
    }
    this.grid = grid;
    this.dt = dt;
    this._px = rowsPlan(nx);
    this._py = rowsPlan(ny);
    this._kx = kineticPhases(grid.gx, dt, m, hbar, this._px.rev);
    this._ky = kineticPhases(grid.gy, dt, m, hbar, this._py.rev);
    this._mask = mask;
    this._loss = mask ? Float64Array.from(mask, (w) => 1 - w * w) : null;
    this._pace = dt / hbar;
    this._push = (g * dt) / hbar;
    this._put(V);
    this._tr = new Float64Array(size);
    this._ti = new Float64Array(size);
    this._gauge = null;
    if (A) {
      const x = axisKinetic(grid.gx, A[0], ny, (i, j) => i * ny + j, dt / 2, m, hbar, this._px.rev);
      const y = axisKinetic(grid.gy, A[1], nx, (j, i) => i * ny + j, dt, m, hbar, this._py.rev);
      // Between the two axes one gauge is undone and the other put on: e^{i(Λx − Λy)/ħ}, and back again.
      const swap = { c: new Float64Array(size), s: new Float64Array(size) };
      for (let q = 0; q < size; q++) {
        swap.c[q] = x.turn.c[q] * y.turn.c[q] + x.turn.s[q] * y.turn.s[q];
        swap.s[q] = x.turn.s[q] * y.turn.c[q] - x.turn.c[q] * y.turn.s[q];
      }
      const back = (f) => ({ c: f.c, s: f.s.map((v) => -v) });
      this._gauge = { on: back(x.turn), off: x.turn, x: x.phase, y: y.phase, toY: swap, toX: back(swap) };
    }
  }
  /** The first half step of the potential, the half step that closes a run (with the mask), and the two merged between steps. */
  _put(V) {
    const { size } = this.grid;
    const { _mask: mask, _pace: pace } = this;
    if (V.length !== size) throw new RangeError(`V must have one value per grid point (${size})`);
    const room = () => ({ c: new Float64Array(size), s: new Float64Array(size) });
    const [half, last, full] = [room(), room(), room()];
    Object.assign(this, { _half: half, _last: last, _full: full });
    for (let q = 0; q < size; q++) {
      const ph = -0.5 * V[q] * pace;
      const w = mask ? mask[q] : 1;
      const c = Math.cos(ph);
      const s = Math.sin(ph);
      half.c[q] = c;
      half.s[q] = s;
      last.c[q] = w * c;
      last.s[q] = w * s;
      full.c[q] = w * (c * c - s * s);
      full.s[q] = w * 2 * c * s;
    }
  }
  /** The same steps in another potential. */
  potential(V) {
    const other = Object.assign(Object.create(SplitStep2D.prototype), this);
    other._put(V);
    return other;
  }
  static #multiply(re, im, { c, s }) {
    for (let q = 0; q < re.length; q++) {
      const r = re[q];
      re[q] = r * c[q] - im[q] * s[q];
      im[q] = r * s[q] + im[q] * c[q];
    }
  }
  /** The phases `f` and those of the push `by`·|ψ|². They leave |ψ|² as it is, so it is the same all along. */
  static #kick(re, im, f, by) {
    if (by === 0) return SplitStep2D.#multiply(re, im, f);
    const { c, s } = f;
    for (let q = 0; q < re.length; q++) {
      const a = re[q];
      const b = im[q];
      const u = -by * (a * a + b * b);
      const w = u * u;
      // A few terms of the series do to the last digit where u is small, as it is with a step in time that is short enough to be right.
      const small = w < 0.09;
      const x = small ? 1 - (w / 2) * (1 - (w / 12) * (1 - (w / 30) * (1 - (w / 56) * (1 - (w / 90) * (1 - w / 132))))) : Math.cos(u);
      const y = small ? u * (1 - (w / 6) * (1 - (w / 20) * (1 - (w / 42) * (1 - (w / 72) * (1 - w / 110))))) : Math.sin(u);
      const r = a * c[q] - b * s[q];
      const i = a * s[q] + b * c[q];
      re[q] = r * x - i * y;
      im[q] = r * y + i * x;
    }
  }
  _kinetic(re, im) {
    const { nx, ny } = this.grid;
    const { _kx: kx, _ky: ky, _tr: tr, _ti: ti } = this;
    forwardRows(re, im, nx, ny, this._px);
    transpose(re, tr, nx, ny);
    transpose(im, ti, nx, ny);
    forwardRows(tr, ti, ny, nx, this._py);
    for (let j = 0, q = 0; j < ny; j++) {
      const cy = ky.c[j];
      const sy = ky.s[j];
      for (let i = 0; i < nx; i++, q++) {
        const c = kx.c[i] * cy - kx.s[i] * sy;
        const s = kx.c[i] * sy + kx.s[i] * cy;
        const r = tr[q];
        tr[q] = r * c - ti[q] * s;
        ti[q] = r * s + ti[q] * c;
      }
    }
    inverseRows(tr, ti, ny, nx, this._py);
    transpose(tr, re, ny, nx);
    transpose(ti, im, ny, nx);
    inverseRows(re, im, nx, ny, this._px);
  }
  /** The same with a vector potential, on ψ in the gauge that takes A_x away: x/2, y, x/2. */
  _kineticA(re, im) {
    const { nx, ny } = this.grid;
    const { _px: px, _py: py, _tr: tr, _ti: ti, _gauge: g } = this;
    const alongX = () => {
      forwardRows(re, im, nx, ny, px);
      SplitStep2D.#multiply(re, im, g.x);
      inverseRows(re, im, nx, ny, px);
    };
    alongX();
    SplitStep2D.#multiply(re, im, g.toY);
    transpose(re, tr, nx, ny);
    transpose(im, ti, nx, ny);
    forwardRows(tr, ti, ny, nx, py);
    SplitStep2D.#multiply(tr, ti, g.y);
    inverseRows(tr, ti, ny, nx, py);
    transpose(tr, re, ny, nx);
    transpose(ti, im, ny, nx);
    SplitStep2D.#multiply(re, im, g.toX);
    alongX();
  }
  step(psi, steps = 1, absorbed = null) {
    positiveInt({ steps });
    const { re, im } = asComplex(psi);
    const { size } = this.grid;
    if (re.length !== size) throw new RangeError(`expected ${size} values, got ${re.length}`);
    if (absorbed && absorbed.length !== size) throw new RangeError(`absorbed must have ${size} values`);
    const { _loss: loss, _gauge: gauge } = this;
    // V commutes with the change of gauge, so it is made once at each end and not at every step.
    if (gauge) SplitStep2D.#multiply(re, im, gauge.on);
    const push = this._push;
    SplitStep2D.#kick(re, im, this._half, push / 2);
    // Two half steps of the push make a whole one, unless the mask comes between them.
    const apart = push !== 0 && loss !== null;
    for (let s = 1; s <= steps; s++) {
      if (gauge) this._kineticA(re, im);
      else this._kinetic(re, im);
      // The potential only turns phases, so |ψ|² here is already |ψ|² at the end of the step, before the mask.
      if (absorbed && loss) for (let q = 0; q < size; q++) absorbed[q] += loss[q] * (re[q] * re[q] + im[q] * im[q]);
      if (s < steps && !apart) SplitStep2D.#kick(re, im, this._full, push);
      else {
        SplitStep2D.#kick(re, im, this._last, push / 2);
        if (s < steps) SplitStep2D.#kick(re, im, this._half, push / 2);
      }
    }
    if (gauge) SplitStep2D.#multiply(re, im, gauge.off);
    return { re, im };
  }
}

function absorbingMask2D({ grid, width }) {
  const [wx, wy] = pair(width, "width");
  return grid.product(absorbingMask({ grid: grid.gx, width: wx }), absorbingMask({ grid: grid.gy, width: wy }));
}

function fluxTube({ grid, flux, radius, center = 0, hbar = 1 }) {
  positive({ radius, hbar });
  const [cx, cy] = pair(center, "center");
  const Ax = new Float64Array(grid.size);
  const Ay = new Float64Array(grid.size);
  for (let i = 0, q = 0; i < grid.nx; i++) {
    const x = grid.x[i] - cx;
    for (let j = 0; j < grid.ny; j++, q++) {
      const y = grid.y[j] - cy;
      const w = (hbar * flux) / Math.max(x * x + y * y, radius * radius);
      Ax[q] = -w * y;
      Ay[q] = w * x;
    }
  }
  return [Ax, Ay];
}

const evolve2d = Object.freeze({ splitStep: (opts) => new SplitStep2D(opts), absorbingMask: absorbingMask2D, fluxTube });

// --- solve2d ---------------------------------------------------------------------------------------------------------------
/** Eigenvalues, ascending, and eigenvectors (columns of `z`, by rows) of a symmetric matrix `a`, by rows: Householder, then QL. */
function symmetricEigen(a, n) {
  const z = Float64Array.from(a);
  const d = new Float64Array(n);
  const e = new Float64Array(n);
  for (let i = n - 1; i > 0; i--) {
    const zi = i * n;
    let scale = 0;
    for (let k = 0; k < i; k++) scale += Math.abs(z[zi + k]);
    let h = 0;
    if (i === 1 || scale === 0) e[i] = z[zi + i - 1];
    else {
      for (let k = 0; k < i; k++) {
        z[zi + k] /= scale;
        h += z[zi + k] ** 2;
      }
      const f = z[zi + i - 1];
      const g = f >= 0 ? -Math.sqrt(h) : Math.sqrt(h);
      e[i] = scale * g;
      h -= f * g;
      z[zi + i - 1] = f - g;
      let ff = 0;
      for (let j = 0; j < i; j++) {
        z[j * n + i] = z[zi + j] / h;
        let s = 0;
        for (let k = 0; k <= j; k++) s += z[j * n + k] * z[zi + k];
        for (let k = j + 1; k < i; k++) s += z[k * n + j] * z[zi + k];
        e[j] = s / h;
        ff += e[j] * z[zi + j];
      }
      const hh = ff / (h + h);
      for (let j = 0; j < i; j++) {
        const u = z[zi + j];
        const v = (e[j] -= hh * u);
        for (let k = 0; k <= j; k++) z[j * n + k] -= u * e[k] + v * z[zi + k];
      }
    }
    d[i] = h;
  }
  for (let i = 0; i < n; i++) {
    if (i && d[i]) {
      for (let j = 0; j < i; j++) {
        let g = 0;
        for (let k = 0; k < i; k++) g += z[i * n + k] * z[k * n + j];
        for (let k = 0; k < i; k++) z[k * n + j] -= g * z[k * n + i];
      }
    }
    d[i] = z[i * n + i];
    z[i * n + i] = 1;
    for (let j = 0; j < i; j++) z[j * n + i] = z[i * n + j] = 0;
  }
  e.copyWithin(0, 1);
  e[n - 1] = 0;
  return tridiagonalEigen(d, e, z);
}
/** The same of a matrix with `d` on its diagonal and `e` beside it, whose vectors `z` turns into those asked for. */
function tridiagonalEigen(d, e, z) {
  const n = d.length;
  for (let l = 0; l < n; l++) {
    for (;;) {
      let m = l;
      for (; m < n - 1; m++) {
        const dd = Math.abs(d[m]) + Math.abs(d[m + 1]);
        if (Math.abs(e[m]) + dd === dd) break;
      }
      if (m === l) break;
      let g = (d[l + 1] - d[l]) / (2 * e[l]);
      let r = Math.hypot(g, 1);
      g = d[m] - d[l] + e[l] / (g + (g >= 0 ? r : -r));
      let [s, c, p] = [1, 1, 0];
      let i = m - 1;
      for (; i >= l; i--) {
        let f = s * e[i];
        const b = c * e[i];
        e[i + 1] = r = Math.hypot(f, g);
        if (r === 0) {
          d[i + 1] -= p;
          e[m] = 0;
          break;
        }
        s = f / r;
        c = g / r;
        g = d[i + 1] - p;
        r = (d[i] - g) * s + 2 * c * b;
        p = s * r;
        d[i + 1] = g + p;
        g = c * r - b;
        for (let k = 0; k < n; k++) {
          const q = k * n + i;
          f = z[q + 1];
          z[q + 1] = s * z[q] + c * f;
          z[q] = c * z[q] - s * f;
        }
      }
      if (r === 0 && i >= l) continue;
      d[l] -= p;
      e[l] = g;
      e[m] = 0;
    }
  }
  const order = Array.from(d.keys()).sort((i, j) => d[i] - d[j]);
  return { values: order.map((i) => d[i]), vector: (k) => Float64Array.from({ length: n }, (_, i) => z[i * n + order[k]]) };
}

const NEAR_WALL = 1e-4; // a point counts as this share of a step away from a wall at least

/**
 * The points inside, piece by piece, and the matrix of −(ħ²/2m)∇² + V on each: `diagonal`, and for each point the places `down` and `left`
 * of the two neighbours that come before it, or −1. The points of a piece go along its short side first, which keeps the matrix narrow.
 */
function pieces({ nx, ny, size }, V, region, tx, ty) {
  const inside = (q) => q >= ny && q % ny !== 0 && (!region || region[q] > 0);
  const piece = new Int32Array(size).fill(-1);
  const place = new Int32Array(size);
  const out = [];
  for (let first = 0; first < size; first++) {
    if (piece[first] >= 0 || !inside(first)) continue;
    const points = [first];
    piece[first] = out.length;
    let [i0, i1, j0, j1] = [nx, 0, ny, 0];
    for (let p = 0; p < points.length; p++) {
      const q = points[p];
      const [i, j] = [Math.floor(q / ny), q % ny];
      [i0, i1, j0, j1] = [Math.min(i0, i), Math.max(i1, i), Math.min(j0, j), Math.max(j1, j)];
      for (const [to, there] of [[q - ny, true], [q - 1, true], [q + ny, i < nx - 1], [q + 1, j < ny - 1]]) {
        if (!there || piece[to] >= 0 || !inside(to)) continue;
        piece[to] = out.length;
        points.push(to);
      }
    }
    const upright = j1 - j0 > i1 - i0;
    points.sort(upright ? (a, b) => (a % ny) - (b % ny) || a - b : (a, b) => a - b);
    points.forEach((q, p) => (place[q] = p));
    const n = points.length;
    const diagonal = new Float64Array(n);
    const [down, left] = [new Int32Array(n).fill(-1), new Int32Array(n).fill(-1)];
    points.forEach((q, p) => {
      const [i, j] = [Math.floor(q / ny), q % ny];
      let sum = V[q];
      // Past its last point the grid closes on its first, which is a wall.
      for (const [to, t] of [[q - ny, tx], [i < nx - 1 ? q + ny : j, tx], [q - 1, ty], [j < ny - 1 ? q + 1 : q + 1 - ny, ty]]) {
        sum += region && !(region[to] > 0) ? t / Math.max(region[q] / (region[q] - region[to]), NEAR_WALL) : t;
      }
      diagonal[p] = sum;
      const [before, beside] = upright ? [[q - 1, ty], [q - ny, tx]] : [[q - ny, tx], [q - 1, ty]];
      if (inside(before[0])) down[p] = place[before[0]];
      if (inside(beside[0])) left[p] = place[beside[0]];
    });
    out.push({ points, diagonal, down, left, far: upright ? ty : tx, near: upright ? tx : ty });
  }
  return out;
}

/** Solves with one piece's matrix less `shift`, which must lie below its lowest eigenvalue: Cholesky, keeping each row from its first entry on. */
function factorise({ diagonal, down, left, far, near }, shift) {
  const n = diagonal.length;
  const from = new Int32Array(n);
  const start = new Float64Array(n + 1); // row p holds columns from[p] to p at start[p]
  for (let p = 0; p < n; p++) {
    from[p] = down[p] >= 0 ? down[p] : left[p] >= 0 ? left[p] : p;
    start[p + 1] = start[p] + p - from[p] + 1;
  }
  const L = new Float64Array(start[n]);
  const at = Int32Array.from(start, (s, p) => s - (from[p] ?? 0)); // L[at[p] + k] is row p, column k
  for (let p = 0; p < n; p++) {
    const row = at[p];
    if (down[p] >= 0) L[row + down[p]] = -far;
    if (left[p] >= 0) L[row + left[p]] = -near;
    let rest = diagonal[p] - shift;
    for (let k = from[p]; k < p; k++) {
      const other = at[k];
      let s = L[row + k];
      for (let c = Math.max(from[p], from[k]); c < k; c++) s -= L[row + c] * L[other + c];
      s *= L[other + k]; // the diagonal is kept as its inverse
      L[row + k] = s;
      rest -= s * s;
    }
    L[row + p] = 1 / Math.sqrt(rest);
  }
  /** Solves for four right-hand sides at once, which lie side by side in `b` and are replaced by the answers. */
  return (b) => {
    for (let p = 0; p < n; p++) {
      const row = at[p];
      const q = 4 * p;
      let [s0, s1, s2, s3] = [b[q], b[q + 1], b[q + 2], b[q + 3]];
      for (let k = from[p], c = 4 * k; k < p; k++, c += 4) {
        const l = L[row + k];
        s0 -= l * b[c];
        s1 -= l * b[c + 1];
        s2 -= l * b[c + 2];
        s3 -= l * b[c + 3];
      }
      const l = L[row + p];
      b[q] = s0 * l;
      b[q + 1] = s1 * l;
      b[q + 2] = s2 * l;
      b[q + 3] = s3 * l;
    }
    for (let p = n - 1; p >= 0; p--) {
      const row = at[p];
      const q = 4 * p;
      const l = L[row + p];
      const [s0, s1, s2, s3] = [(b[q] *= l), (b[q + 1] *= l), (b[q + 2] *= l), (b[q + 3] *= l)];
      for (let k = from[p], c = 4 * k; k < p; k++, c += 4) {
        const l = L[row + k];
        b[c] -= l * s0;
        b[c + 1] -= l * s1;
        b[c + 2] -= l * s2;
        b[c + 3] -= l * s3;
      }
    }
    return b;
  };
}
/** Takes the four vectors that lie side by side in `Q` out of the four in `W`. Returns how much of each there was, by columns of `W`. */
function takeOut(Q, W) {
  const much = new Float64Array(16);
  for (let c = 0; c < 4; c++) {
    let [s0, s1, s2, s3] = [0, 0, 0, 0];
    for (let q = 0; q < W.length; q += 4) {
      const w = W[q + c];
      s0 += Q[q] * w;
      s1 += Q[q + 1] * w;
      s2 += Q[q + 2] * w;
      s3 += Q[q + 3] * w;
    }
    for (let q = 0; q < W.length; q += 4) W[q + c] -= s0 * Q[q] + s1 * Q[q + 1] + s2 * Q[q + 2] + s3 * Q[q + 3];
    much.set([s0, s1, s2, s3], 4 * c);
  }
  return much;
}
/** Makes the four vectors side by side in `W` orthonormal, one after the other, twice for the sake of rounding. Returns the triangle R of W = QR, by columns. */
function straighten(W) {
  const R = new Float64Array(16);
  for (let c = 0; c < 4; c++) {
    for (let twice = 0; twice < 2; twice++) {
      for (let b = 0; b < c; b++) {
        let s = 0;
        for (let q = 0; q < W.length; q += 4) s += W[q + b] * W[q + c];
        for (let q = 0; q < W.length; q += 4) W[q + c] -= s * W[q + b];
        R[4 * c + b] += s;
      }
    }
    let s = 0;
    for (let q = c; q < W.length; q += 4) s += W[q] * W[q];
    R[5 * c] = s = Math.sqrt(s);
    if (s > 0) for (let q = c; q < W.length; q += 4) W[q] /= s;
  }
  return R;
}

/**
 * The lowest `count` eigenpairs of one piece. A small one is solved whole, a large one by Lanczos on
 * the inverse, four vectors at a time, so that states of one energy are not missed.
 */
function lowestOf(piece, count, shift) {
  const { diagonal, down, left, far, near } = piece;
  const n = diagonal.length;
  if (n <= 32 + 3 * count) {
    const a = new Float64Array(n * n);
    for (let p = 0; p < n; p++) {
      a[p * n + p] = diagonal[p];
      if (down[p] >= 0) a[p * n + down[p]] = a[down[p] * n + p] = -far;
      if (left[p] >= 0) a[p * n + left[p]] = a[left[p] * n + p] = -near;
    }
    const { values, vector } = symmetricEigen(a, n);
    return Array.from({ length: count }, (_, k) => ({ energy: values[k], vector: vector(k) }));
  }
  const solve = factorise(piece, shift);
  // Any start will do that has something of every state in it.
  const start = Float64Array.from({ length: 4 * n }, (_, q) => {
    const [p, c] = [Math.floor(q / 4), q % 4];
    return 1 + Math.sin((1.7 + c) * p + (0.3 * (c + 1) * p * p) / n + c);
  });
  straighten(start);
  const basis = [start];
  const links = []; // the inverse on the basis is T, with 4 by 4 blocks on its diagonal and below it: [middle, below]
  for (let b = 0; ; b++) {
    const W = solve(Float64Array.from(basis[b]));
    const middle = takeOut(basis[b], W);
    // Only the last two blocks have a share worth naming in W. The rest is rounding, but it would grow.
    for (const Q of basis) takeOut(Q, W);
    const below = straighten(W);
    links.push([middle, below]);
    const m = 4 * (b + 1);
    const last = m + 8 > n;
    if (last || (m >= 2 * count + 16 && b % 2)) {
      const T = new Float64Array(m * m);
      links.forEach(([mid, low], k) => {
        for (let i = 0; i < 4; i++) {
          for (let j = 0; j < 4; j++) {
            T[(4 * k + i) * m + 4 * k + j] = (mid[4 * i + j] + mid[4 * j + i]) / 2;
            if (k < b) T[(4 * k + 4 + i) * m + 4 * k + j] = T[(4 * k + j) * m + 4 * k + 4 + i] = low[4 * j + i];
          }
        }
      });
      const { values, vector } = symmetricEigen(T, m);
      const found = Array.from({ length: count }, (_, k) => ({ value: values[m - 1 - k], mix: vector(m - 1 - k) }));
      // How far each is from being a state: what the last block hands on to the next.
      const miss = found.map(({ value, mix }) => {
        let s = 0;
        for (let i = 0; i < 4; i++) s += [0, 1, 2, 3].reduce((r, j) => r + below[4 * j + i] * mix[m - 4 + j], 0) ** 2;
        return Math.sqrt(s) / value;
      });
      if (last || miss.every((r) => r < 1e-9)) {
        return found.map(({ value, mix }) => {
          const v = new Float64Array(n);
          basis.forEach((Q, k) => {
            const [a, b, c, d] = mix.subarray(4 * k);
            for (let p = 0, q = 0; p < n; p++, q += 4) v[p] += a * Q[q] + b * Q[q + 1] + c * Q[q + 2] + d * Q[q + 3];
          });
          return { energy: shift + 1 / value, vector: v };
        });
      }
    }
    basis.push(W);
  }
}

function eigen2D({ V, grid, region = null, m = 1, hbar = 1, count = 5 }) {
  if (!(grid instanceof Grid2D)) throw new RangeError("solve2d needs a Grid2D");
  const { size, dx, dy, dA } = grid;
  if (V.length !== size) throw new RangeError(`V must have one value per grid point (${size})`);
  if (region && region.length !== size) throw new RangeError(`region must have one value per grid point (${size})`);
  positive({ m, hbar });
  positiveInt({ count });
  const [tx, ty] = [dx, dy].map((d) => (hbar * hbar) / (2 * m * d * d));
  if (region && Array.prototype.some.call(region, Number.isNaN)) throw new RangeError("region must hold numbers");
  const all = pieces(grid, V, region, tx, ty);
  if (!all.every(({ diagonal }) => diagonal.every(Number.isFinite))) throw new RangeError("V and region must be finite inside the walls");
  if (count > all.reduce((n, { points }) => n + points.length, 0)) throw new RangeError("count is larger than the number of grid points inside");
  const found = all.flatMap((piece) => {
    const floor = piece.points.reduce((least, q) => Math.min(least, V[q]), Infinity);
    return lowestOf(piece, Math.min(count, piece.points.length), floor).map((it) => ({ ...it, points: piece.points }));
  });
  found.sort((a, b) => a.energy - b.energy);
  const best = found.slice(0, count);
  return {
    energies: Float64Array.from(best, (it) => it.energy),
    states: best.map(({ vector, points }) => {
      const psi = new Float64Array(size);
      const scale = 1 / Math.sqrt(vector.reduce((s, v) => s + v * v, 0) * dA);
      points.forEach((q, p) => (psi[q] = scale * vector[p]));
      return fixSign(psi);
    }),
  };
}

/** Eigenstates of one particle on a 2D grid, in any potential and between walls of any shape. */
const solve2d = Object.freeze({ eigen: eigen2D });

// --- phase space ---------------------------------------------------------------------------------------------------------------
function wigner({ psi, grid, p, hbar = 1 }) {
  if (grid.kind !== "periodic") throw new RangeError("wigner needs a periodic grid");
  positive({ hbar });
  const { re, im } = asComplex(psi);
  const { n, dx } = grid;
  if (re.length !== n) throw new RangeError(`expected ${n} values, got ${re.length}`);
  const np = p.length;
  if (Array.from(p).some((v) => !(Math.abs(v) <= ((PI * hbar) / (2 * dx)) * (1 + 1e-12)))) {
    throw new RangeError("|p| must not exceed pi hbar / (2 dx)");
  }
  const out = new Float64Array(n * np);
  const scale = dx / (PI * hbar);
  for (let i = 0; i < n; i++) {
    const reach = Math.min(i, n - 1 - i);
    for (let j = 0; j < np; j++) {
      // The terms at y and −y are conjugates, so the sum is real.
      let sum = re[i] * re[i] + im[i] * im[i];
      for (let s = 1; s <= reach; s++) {
        const [a, b] = [i + s, i - s];
        const ph = (2 * p[j] * s * dx) / hbar;
        sum += 2 * ((re[a] * re[b] + im[a] * im[b]) * Math.cos(ph) - (re[a] * im[b] - im[a] * re[b]) * Math.sin(ph));
      }
      out[i * np + j] = sum * scale;
    }
  }
  return out;
}

class Cat {
  constructor({ alpha, phase = 0, kappa = 0, omega = 1, m = 1, hbar = 1 }) {
    positive({ omega, m, hbar });
    if (!(kappa >= 0)) throw new RangeError(`kappa must not be negative, got ${kappa}`);
    const [re, im] = cplx(alpha);
    Object.assign(this, { alpha: { re, im }, phase, kappa, omega, m, hbar, x0: Math.sqrt(hbar / (m * omega)) });
    this._n = re * re + im * im;
    this._c = Math.exp(-2 * this._n) * Math.cos(phase);
    if (!(1 + this._c > 0)) throw new RangeError("an odd cat needs a non-zero alpha");
  }
  amplitude(t = 0) {
    const [re, im] = C.mul([this.alpha.re, this.alpha.im], C.exp([(-this.kappa * t) / 2, -this.omega * t]));
    return { re, im };
  }
  coherence(t = 0) {
    return Math.exp(2 * this._n * Math.expm1(-this.kappa * t));
  }
  wigner(x, p, t = 0) {
    const b = this.amplitude(t);
    const [b0, b1] = [Math.SQRT2 * b.re, Math.SQRT2 * b.im];
    const f = 2 * this.coherence(t);
    const scale = 1 / (2 * (1 + this._c) * PI * this.hbar);
    const np = p.length;
    // Every term is a product of a function of x and one of p, the cosine after one use of the addition theorem.
    const col = (g) => Float64Array.from(p, (v) => g((v * this.x0) / this.hbar));
    const up = col((e) => Math.exp(-((e - b1) ** 2)));
    const down = col((e) => Math.exp(-((e + b1) ** 2)));
    const cos = col((e) => Math.exp(-e * e) * Math.cos(this.phase + 2 * e * b0));
    const sin = col((e) => Math.exp(-e * e) * Math.sin(this.phase + 2 * e * b0));
    const out = new Float64Array(x.length * np);
    for (let i = 0, q = 0; i < x.length; i++) {
      const xi = x[i] / this.x0;
      const u = scale * Math.exp(-((xi - b0) ** 2));
      const d = scale * Math.exp(-((xi + b0) ** 2));
      const g = scale * f * Math.exp(-xi * xi);
      const c = g * Math.cos(2 * xi * b1);
      const s = g * Math.sin(2 * xi * b1);
      for (let j = 0; j < np; j++, q++) out[q] = u * up[j] + d * down[j] + c * cos[j] + s * sin[j];
    }
    return out;
  }
  density(x, t = 0) {
    const b = this.amplitude(t);
    const [b0, b1] = [Math.SQRT2 * b.re, Math.SQRT2 * b.im];
    const f = 2 * this.coherence(t);
    const scale = 1 / (2 * (1 + this._c) * Math.sqrt(PI) * this.x0);
    return mapX(x, (v) => {
      const xi = v / this.x0;
      return scale * (Math.exp(-((xi - b0) ** 2)) + Math.exp(-((xi + b0) ** 2))
        + f * Math.exp(-xi * xi - b0 * b0) * Math.cos(this.phase - 2 * xi * b1));
    });
  }
  meanN(t = 0) {
    return (Math.exp(-this.kappa * t) * this._n * (1 - this._c)) / (1 + this._c);
  }
  purity(t = 0) {
    const s = Math.exp(-2 * this._n * Math.exp(-this.kappa * t));
    const g = C.scale(C.expi(this.phase), this.coherence(t));
    const one = [1 + g[0] * s, g[1] * s];
    return (2 * C.mul(one, one)[0] + 2 * C.abs2([s + g[0], g[1]])) / (4 * (1 + this._c) ** 2);
  }
}

const phaseSpace = Object.freeze({ wigner, cat: (opts) => new Cat(opts) });

// --- hydrogen ------------------------------------------------------------------------------------------------------------------
function quantumNumbers(n, l, m = 0) {
  if (![n, l, m].every(Number.isInteger) || n < 1 || l < 0 || l >= n || Math.abs(m) > l) {
    throw new RangeError(`need n >= 1, 0 <= l < n and |m| <= l, got ${n}, ${l}, ${m}`);
  }
}

class Hydrogen {
  constructor({ Z = 1, m = 1, k = 1, hbar = 1 } = {}) {
    positive({ Z, m, k, hbar });
    Object.assign(this, { Z, m, k, hbar, a: (hbar * hbar) / (m * k * Z) });
  }
  energy(n) {
    quantumNumbers(n, 0);
    return (-this.k * this.Z) / (2 * this.a * n * n);
  }
  radial(n, l, r) {
    quantumNumbers(n, l);
    const norm = Math.sqrt((2 / (n * this.a)) ** 3 / 2) / n;
    return mapX(r, (v) => {
      const rho = (2 * v) / (n * this.a);
      let prev = 0;
      let now = 1;
      let power = -rho / 2;
      // rho^l √(n(n−l−1)!/(n+l)!), a factor at a time.
      for (let j = 1; j <= l; j++) [prev, now, power] = tame(prev, (now * rho) / Math.sqrt(n * n - j * j), power);
      // Times the associated Laguerre polynomial L_q^{2l+1}, by its recurrence in q.
      for (let q = 0; q < n - l - 1; q++) {
        [prev, now, power] = tame(now, ((2 * q + 2 * l + 2 - rho) * now - (q + 2 * l + 1) * prev) / (q + 1), power);
      }
      return norm * whole(now, power);
    });
  }
  polar(l, m, u) {
    quantumNumbers(l + 1, l, m);
    const q = Math.abs(m);
    const norm = (m < 0 && q % 2 ? -1 : 1) / Math.sqrt(4 * PI);
    return mapX(u, (c) => {
      const s = Math.sqrt(Math.max(1 - c * c, 0));
      let prev = 0;
      let now = 1;
      let power = 0;
      for (let j = 1; j <= q; j++) [prev, now, power] = tame(prev, -now * s * Math.sqrt((2 * j + 1) / (2 * j)), power);
      for (let j = q + 1; j <= l; j++) {
        const back = Math.sqrt(((j - 1) ** 2 - q * q) / (4 * (j - 1) ** 2 - 1));
        [prev, now, power] = tame(now, Math.sqrt((4 * j * j - 1) / (j * j - q * q)) * (c * now - back * prev), power);
      }
      return norm * whole(now, power);
    });
  }
  psi([n, l, m], x, y, z) {
    quantumNumbers(n, l, m);
    const at = (a, b, c) => {
      const r = Math.sqrt(a * a + b * b + c * c);
      const size = this.radial(n, l, r) * this.polar(l, m, r > 0 ? c / r : 1);
      const ph = m * Math.atan2(b, a);
      return [size * Math.cos(ph), size * Math.sin(ph)];
    };
    if (typeof x === "number") {
      const v = at(x, y, z);
      return { re: v[0], im: v[1] };
    }
    if (y.length !== x.length || z.length !== x.length) throw new RangeError("x, y and z must have the same length");
    const out = { re: new Float64Array(x.length), im: new Float64Array(x.length) };
    for (let i = 0; i < x.length; i++) [out.re[i], out.im[i]] = at(x[i], y[i], z[i]);
    return out;
  }
  meanR(n, l) {
    quantumNumbers(n, l);
    return (this.a * (3 * n * n - l * (l + 1))) / 2;
  }
  rMatrix(n1, l1, n2, l2) {
    const n = Math.max(n1, n2);
    // In ln r the product swings with up to n1 + n2, and the points have to be closer than one swing. Here at least three fall into each.
    const per = Math.max(64, n);
    const last = Math.ceil(per * Math.log(n * (4 * n + 80)));
    const r = Float64Array.from({ length: last + 10 * per + 1 }, (_, i) => this.a * Math.exp(i / per - 10));
    const f = this.radial(n1, l1, r);
    const g = this.radial(n2, l2, r);
    let sum = 0;
    for (let i = 0; i < r.length; i++) sum += f[i] * g[i] * r[i] ** 4;
    return sum / per;
  }
  positionMatrix([n1, l1, m1], [n2, l, m]) {
    quantumNumbers(n1, l1, m1);
    quantumNumbers(n2, l, m);
    const vector = (x = [0, 0], y = [0, 0], z = 0) => [{ re: x[0], im: x[1] }, { re: y[0], im: y[1] }, { re: z, im: 0 }];
    if (Math.abs(l1 - l) !== 1 || Math.abs(m1 - m) > 1) return vector();
    const up = l1 === l + 1;
    const den = up ? (2 * l + 1) * (2 * l + 3) : (2 * l - 1) * (2 * l + 1);
    const R = this.rMatrix(n1, l1, n2, l);
    if (m1 === m) return vector(undefined, undefined, R * Math.sqrt((up ? (l + 1) ** 2 - m * m : l * l - m * m) / den));
    // From (x ± iy)/r, which raises or lowers m by one.
    const s = m1 - m;
    const w = up ? -s * Math.sqrt(((l + s * m + 1) * (l + s * m + 2)) / den) : s * Math.sqrt(((l - s * m) * (l - s * m - 1)) / den);
    return vector([(R * w) / 2, 0], [0, (-s * R * w) / 2]);
  }
}

function hydrogen(opts) {
  return new Hydrogen(opts);
}

// --- a driven qubit ------------------------------------------------------------------------------------------------------------
function rotate(v, { omega = 0, delta = 0, phase = 0, t }) {
  const [x, y, z] = v;
  const w = Math.hypot(omega, delta);
  if (w === 0) return [x, y, z];
  const ax = (omega * Math.cos(phase)) / w;
  const ay = (omega * Math.sin(phase)) / w;
  const az = delta / w;
  const c = Math.cos(w * t);
  const s = Math.sin(w * t);
  const d = (ax * x + ay * y + az * z) * (1 - c);
  return [x * c + (ay * z - az * y) * s + ax * d, y * c + (az * x - ax * z) * s + ay * d, z * c + (ax * y - ay * x) * s + az * d];
}
const qubit = Object.freeze({
  bloch(c0, c1) {
    const [a, b] = [cplx(c0), cplx(c1)];
    const total = C.abs2(a) + C.abs2(b);
    if (total === 0) throw new RangeError("the zero state has no Bloch vector");
    const w = C.mul([a[0], -a[1]], b);
    return [(2 * w[0]) / total, (2 * w[1]) / total, (C.abs2(a) - C.abs2(b)) / total];
  },
  rotate,
  p1: (v) => (1 - v[2]) / 2,
  rabi({ omega, delta = 0, t }) {
    const w = Math.hypot(omega, delta);
    return w === 0 ? 0 : ((omega / w) * Math.sin((w * t) / 2)) ** 2;
  },
  ramsey({ omega, delta = 0, wait }) {
    positive({ omega });
    const w = Math.hypot(omega, delta);
    const half = (w * PI) / (4 * omega);
    const turn = (delta * wait) / 2;
    const inner = Math.cos(turn) * Math.cos(half) - (delta / w) * Math.sin(turn) * Math.sin(half);
    return (((2 * omega) / w) * Math.sin(half) * inner) ** 2;
  },
});

// --- a Bell test ---------------------------------------------------------------------------------------------------------------
function correlation(a, b, visibility = 1) {
  if (!(visibility >= 0 && visibility <= 1)) throw new RangeError(`visibility must lie in [0, 1], got ${visibility}`);
  return -visibility * Math.cos(a - b);
}
function chsh(E) {
  if (E.length !== 4) throw new RangeError("chsh needs four correlations");
  return Math.abs(E[0] - E[1] + E[2] + E[3]);
}
const bell = Object.freeze({
  correlation,
  probabilities(a, b, visibility = 1) {
    const e = correlation(a, b, visibility);
    return { pp: (1 + e) / 4, pm: (1 - e) / 4, mp: (1 - e) / 4, mm: (1 + e) / 4 };
  },
  localCorrelation(a, b) {
    const d = Math.abs(a - b) % (2 * PI);
    return -1 + (2 * Math.min(d, 2 * PI - d)) / PI;
  },
  chsh,
  estimate(counts) {
    if (counts.length !== 4 || counts.some((row) => row.length !== 4)) throw new RangeError("estimate needs four rows of four counts");
    const E = [];
    const sigmaE = [];
    for (const [pp, pm, mp, mm] of counts) {
      if (!(Math.min(pp, pm, mp, mm) >= 0)) throw new RangeError("counts must not be negative");
      const n = pp + pm + mp + mm;
      const d = pp + mm - pm - mp;
      E.push(n ? d / n : 0);
      sigmaE.push(Math.sqrt((1 - (d / (n + 2)) ** 2) / (n + 3)));
    }
    return { E, sigmaE, S: chsh(E), sigmaS: Math.hypot(...sigmaE) };
  },
});

// --- a quantum eraser --------------------------------------------------------------------------------------------------------
function visibility(theta, coherence = 1) {
  if (!(coherence >= 0 && coherence <= 1)) throw new RangeError(`coherence must lie in [0, 1], got ${coherence}`);
  return coherence * Math.abs(Math.sin(theta));
}
class Slits {
  constructor({ separation, width, wavelength = 1, distance = 1 }) {
    positive({ separation, width, wavelength, distance });
    if (width > separation) throw new RangeError("the slits overlap: width must not exceed separation");
    Object.assign(this, { separation, width, wavelength, distance, fringe: (wavelength * distance) / separation });
  }
  total(x) {
    const s = this.width / (this.wavelength * this.distance);
    return mapX(x, (v) => {
      const u = PI * s * v;
      return u === 0 ? s : s * (Math.sin(u) / u) ** 2;
    });
  }
  joint(x, { theta, phase = 0, coherence = 1 }) {
    visibility(theta, coherence);
    const contrast = coherence * Math.sin(theta);
    const side = (sign) => mapX(x, (v) => (this.total(v) / 2) * (1 + sign * contrast * Math.cos((2 * PI * v) / this.fringe - phase)));
    return { plus: side(1), minus: side(-1) };
  }
}
const eraser = Object.freeze({
  slits: (opts) => new Slits(opts),
  visibility,
  distinguishability: (theta) => Math.abs(Math.cos(theta)),
});

// --- ghost imaging -----------------------------------------------------------------------------------------------------------
function erf(x) {
  const a = Math.abs(x);
  if (a >= 6) return Math.sign(x);
  let term = a;
  let sum = a;
  for (let n = 1; term > 1e-17 * sum; n++) sum += term *= (2 * a * a) / (2 * n + 1); // every term is positive, so none cancel
  return Math.sign(x) * Math.min((2 / Math.sqrt(PI)) * Math.exp(-a * a) * sum, 1);
}
const gauss = (x, v) => Math.exp((-x * x) / (2 * v)) / Math.sqrt(2 * PI * v);

class PairSource {
  /** `parts` maps each plane to its Gaussian parts: weight, variance on each side and covariance, the same along x and y. */
  constructor(parts) {
    this._parts = parts;
    const sum = (plane, f) => parts[plane].reduce((s, p) => s + p.weight * 2 * f(p), 0);
    this.product = Math.sqrt(sum("position", (p) => p.var - p.cov) * sum("momentum", (p) => p.var + p.cov));
  }
  parts(plane) {
    if (!Object.hasOwn(this._parts, plane)) throw new RangeError(`plane must be "position" or "momentum", got ${plane}`);
    return this._parts[plane].map((p) => ({ ...p }));
  }
  joint(plane, first, second) {
    return this.parts(plane).reduce((total, { weight, var: v, cov }) => {
      const along = (i) => gauss(first[i], v) * gauss(second[i] - (cov / v) * first[i], v - (cov * cov) / v);
      return total + weight * along(0) * along(1);
    }, 0);
  }
  beam(plane, x, y) {
    const out = new Float64Array(x.length * y.length);
    for (const { weight, var: v } of this.parts(plane)) {
      const across = mapX(y, (q) => gauss(q, v));
      for (let i = 0, q = 0; i < x.length; i++) {
        const w = weight * gauss(x[i], v);
        for (let j = 0; j < y.length; j++) out[q++] += w * across[j];
      }
    }
    return out;
  }
  click(plane, rects) {
    checkRects(rects);
    return this.parts(plane).reduce((total, { weight, var: v }) => {
      const share = (a, b) => (erf(b / Math.sqrt(2 * v)) - erf(a / Math.sqrt(2 * v))) / 2;
      return total + weight * rects.reduce((s, [x0, x1, y0, y1]) => s + share(x0, x1) * share(y0, y1), 0);
    }, 0);
  }
  image(plane, rects, x, y) {
    checkRects(rects);
    const out = new Float64Array(x.length * y.length);
    for (const { weight, var: v, cov } of this.parts(plane)) {
      const width = Math.sqrt(2 * (v - (cov * cov) / v));
      // The density at q on the camera's side, along with the partner between a and b.
      const side = (at, a, b) => mapX(at, (q) => (gauss(q, v) * (erf((b - (cov / v) * q) / width) - erf((a - (cov / v) * q) / width))) / 2);
      for (const [x0, x1, y0, y1] of rects) {
        const [along, across] = [side(x, x0, x1), side(y, y0, y1)];
        for (let i = 0, q = 0; i < x.length; i++) for (let j = 0; j < y.length; j++) out[q++] += weight * along[i] * across[j];
      }
    }
    return out;
  }
}
function checkRects(rects) {
  if (!rects.length || rects.some((r) => r.length !== 4 || !(r[0] < r[1] && r[2] < r[3]))) {
    throw new RangeError("an object is a list of rectangles [x0, x1, y0, y1] with x0 < x1 and y0 < y1");
  }
}
const ghost = Object.freeze({
  entangled({ delta, spread }) {
    positive({ delta, spread });
    const [d, s] = [delta ** 2, spread ** 2];
    return new PairSource({
      position: [{ weight: 1, var: s + d / 4, cov: s - d / 4 }],
      momentum: [{ weight: 1, var: 1 / (16 * s) + 1 / (4 * d), cov: 1 / (16 * s) - 1 / (4 * d) }],
    });
  },
  classical({ delta, spread }) {
    positive({ delta, spread });
    const [d, s] = [delta ** 2, spread ** 2];
    if (d > 4 * s) throw new RangeError("classical pairs need delta <= 2 spread");
    return new PairSource({ position: [{ weight: 1, var: s + d / 4, cov: s - d / 4 }], momentum: [{ weight: 1, var: 1 / (2 * d), cov: 0 }] });
  },
  thermal({ delta, spread }) {
    positive({ delta, spread });
    const parts = (v, grain) => {
      const [minus, plus] = [(2 * v * grain) / (2 * v + grain), v / 2]; // of the bunched pairs: x₁ − x₂ and (x₁ + x₂)/2
      const r = minus / (2 * v);
      return [{ weight: 1 / (1 + r), var: v, cov: 0 }, { weight: r / (1 + r), var: plus + minus / 4, cov: plus - minus / 4 }];
    };
    const [d, v] = [delta ** 2, spread ** 2];
    const k = 1 / (4 * v) + 1 / (2 * d);
    return new PairSource({ position: parts(v, d), momentum: parts(k, (d * k) / v) });
  },
});

// --- the path integral of a free particle --------------------------------------------------------------------------------------
/** C(x) + iS(x), the integral of e^{iπu²/2} from 0 to x. */
function fresnel(x) {
  const a = Math.abs(x);
  let out;
  if (a === Infinity) out = [0.5, 0.5];
  else if (a < 1.6) {
    // The Taylor series, whose terms stay of order one here.
    const z = [0, (PI * a * a) / 2];
    let term = [1, 0];
    out = [1, 0];
    for (let n = 1; C.abs2(term) > 1e-36; n++) {
      term = C.scale(C.mul(term, z), 1 / n);
      out = C.add(out, C.scale(term, 1 / (2 * n + 1)));
    }
    out = C.scale(out, a);
  } else {
    // The continued fraction of the complementary error function.
    let b = [1, -PI * a * a];
    let c = [1e300, 0];
    let d = C.div([1, 0], b);
    let h = d;
    for (let i = 0, n = 1; i < 200; i++, n += 2) {
      const step = [-n * (n + 1), 0];
      b = [b[0] + 4, b[1]];
      d = C.div([1, 0], C.add(C.mul(step, d), b));
      c = C.add(b, C.div(step, c));
      const turn = C.mul(c, d);
      h = C.mul(h, turn);
      if (Math.hypot(turn[0] - 1, turn[1]) < 1e-16) break;
    }
    out = C.mul([0.5, 0.5], C.sub([1, 0], C.mul(C.mul(C.expi((PI * a * a) / 2), [a, -a]), h)));
  }
  return x < 0 ? C.scale(out, -1) : out;
}
class Free {
  constructor({ t, m = 1, hbar = 1 }) {
    positive({ t, m, hbar });
    Object.assign(this, { t, m, hbar });
  }
  action(a, b) {
    return mapX(b, (v) => (this.m * (v - a) ** 2) / (2 * this.t));
  }
  kernel(a, b) {
    const size = Math.sqrt(this.m / (2 * PI * this.hbar * this.t));
    return mapXc(b, (v) => C.scale(C.expi(this.action(a, v) / this.hbar - PI / 4), size));
  }
}
/** Straight from a at time 0 to y at t1, then straight to b at t1 + t2. */
class Kinked {
  constructor({ t1, t2, m = 1, hbar = 1 }) {
    positive({ t1, t2, m, hbar });
    const stiff = (m * (t1 + t2)) / (t1 * t2); // S = S_straight + ½ stiff (y − y_straight)²
    Object.assign(this, { t1, t2, m, hbar, zone: Math.sqrt((2 * PI * hbar) / stiff), whole: new Free({ t: t1 + t2, m, hbar }) });
  }
  straight(a, b) {
    return (a * this.t2 + b * this.t1) / (this.t1 + this.t2);
  }
  action(a, y, b) {
    return mapX(y, (v) => (this.m / 2) * ((v - a) ** 2 / this.t1 + (b - v) ** 2 / this.t2));
  }
  arrow(a, y, b) {
    const size = this.m / (2 * PI * this.hbar * Math.sqrt(this.t1 * this.t2));
    return mapXc(y, (v) => C.scale(C.expi(this.action(a, v, b) / this.hbar - PI / 2), size));
  }
  opening(a, b, y0, y1) {
    if (!(y0 < y1)) throw new RangeError("an opening needs y0 < y1");
    const [scale, at] = [Math.SQRT2 / this.zone, this.straight(a, b)];
    const share = C.div(C.sub(fresnel((y1 - at) * scale), fresnel((y0 - at) * scale)), [1, 1]);
    const [re, im] = C.mul(cplx(this.whole.kernel(a, b)), share);
    return { re, im };
  }
}
const paths = Object.freeze({
  free: (opts) => new Free(opts),
  kinked: (opts) => new Kinked(opts),
  action({ x, dt, m = 1, V = null }) {
    positive({ dt, m });
    if (x.length < 2) throw new RangeError("a path needs at least two points");
    if (V && V.length !== x.length) throw new RangeError(`V must have one value per point of the path (${x.length})`);
    let out = 0;
    for (let j = 1; j < x.length; j++) out += (m * (x[j] - x[j - 1]) ** 2) / (2 * dt) - (V ? (dt * (V[j] + V[j - 1])) / 2 : 0);
    return out;
  },
  meanArrow({ kinks, spread }) {
    if (!Number.isInteger(kinks) || kinks < 0) throw new RangeError(`kinks must be a whole number from 0, got ${kinks}`);
    positive({ spread });
    const size = Math.hypot(1, spread) ** (-kinks / 2);
    const turn = (kinks / 2) * Math.atan(spread);
    return { re: size * Math.cos(turn), im: size * Math.sin(turn) };
  },
});

// --- two particles at a beam splitter -------------------------------------------------------------------------------------------
function share(obj) {
  for (const [k, v] of Object.entries(obj)) if (!(v >= 0 && v <= 1)) throw new RangeError(`${k} must lie in [0, 1], got ${v}`);
}
const hom = Object.freeze({
  overlap(delay, { sigma, detuning = 0, angle = 0, purity = 1 }) {
    positive({ sigma, purity });
    share({ purity });
    return mapX(delay, (t) => purity * Math.cos(angle) ** 2 * Math.exp(-((purity * sigma * t) ** 2) - (detuning / sigma) ** 2 / 4));
  },
  probabilities(overlap, { reflectivity = 0.5, statistics = "bosons" } = {}) {
    share({ overlap, reflectivity });
    if (statistics !== "bosons" && statistics !== "fermions") throw new RangeError(`statistics must be "bosons" or "fermions", got ${statistics}`);
    const s = statistics === "bosons" ? overlap : -overlap;
    const [R, T] = [reflectivity, 1 - reflectivity];
    return { coincidence: R * R + T * T - 2 * R * T * s, first: R * T * (1 + s), second: R * T * (1 + s) };
  },
  visibility(overlap, { reflectivity = 0.5 } = {}) {
    share({ overlap, reflectivity });
    const [R, T] = [reflectivity, 1 - reflectivity];
    return (2 * R * T * overlap) / (R * R + T * T);
  },
  classical(overlap, { reflectivity = 0.5 } = {}) {
    share({ overlap, reflectivity });
    return 1 - 2 * reflectivity * (1 - reflectivity) * overlap;
  },
});

// --- quantum reference frames ----------------------------------------------------------------------------------------------------
function squareSide(psi) {
  const n = Math.round(Math.sqrt(psi.re.length));
  if (n * n !== psi.re.length || n < 2 || n % 2) throw new RangeError(`psi must be square with an even side, got ${psi.re.length} values`);
  return n;
}
const frames = Object.freeze({
  change(psi) {
    const p = asComplex(psi);
    const n = squareSide(p);
    const out = { re: new Float64Array(n * n), im: new Float64Array(n * n) };
    for (let b = 0, q = 0; b < n; b++) {
      for (let c = 0; c < n; c++, q++) {
        // ψ(x_a = −c, x_b = b − c), with x_i = (i − n/2) dx.
        const from = ((n - c) % n) * n + ((b - c + n / 2 + n) % n);
        out.re[q] = p.re[from];
        out.im[q] = p.im[from];
      }
    }
    return out;
  },
  purity(psi) {
    const p = asComplex(psi);
    const n = squareSide(p);
    let total = 0;
    let sum = 0;
    for (let i = 0; i < n; i++) {
      for (let k = 0; k <= i; k++) {
        let re = 0;
        let im = 0;
        for (let j = 0, u = i * n, v = k * n; j < n; j++, u++, v++) {
          re += p.re[u] * p.re[v] + p.im[u] * p.im[v];
          im += p.im[u] * p.re[v] - p.re[u] * p.im[v];
        }
        if (i === k) total += re;
        sum += (i === k ? 1 : 2) * (re * re + im * im);
      }
    }
    if (total === 0) throw new RangeError("the zero state has no purity");
    return sum / (total * total);
  },
});

// --- a lattice, and a force along it ------------------------------------------------------------------------------------------------
const WAVES = 12; // plane waves k + 2πj/d with |j| up to this
const ZONE_EDGE = 1e-9; // as a share of the zone: rounding must not put −π/d at the other edge, where its plane waves are numbered one further on

class Optical {
  constructor({ depth, d = 1, m = 1, hbar = 1 }) {
    positive({ d, m, hbar });
    if (!(depth >= 0)) throw new RangeError(`depth must not be negative, got ${depth}`);
    Object.assign(this, { depth, d, m, hbar, recoil: ((PI * hbar) / d) ** 2 / (2 * m) });
    this._solved = new Map();
    const edge = this.energy(PI / d, 0);
    this.width = edge - this.energy(0, 0);
    this.gap = this.energy(PI / d, 1) - edge;
  }
  potential(x) {
    return mapX(x, (v) => this.depth * Math.sin((PI * v) / this.d) ** 2);
  }
  /** The lowest `count` energies and plane-wave amplitudes at one crystal momentum. */
  _solve(k, count) {
    const G = (2 * PI) / this.d;
    const reduced = k - G * Math.floor(k / G + 0.5 + ZONE_EDGE); // into −π/d ≤ k < π/d
    let it = this._solved.get(reduced);
    if (!it || it.energies.length < count) {
      const q = Float64Array.from({ length: 2 * WAVES + 1 }, (_, j) => reduced + G * (j - WAVES));
      it = { q, ...lowest(q.map((v) => (this.hbar * v) ** 2 / (2 * this.m) + this.depth / 2), this.depth / 4, count) };
      if (this._solved.size > 4096) this._solved.clear();
      this._solved.set(reduced, it);
    }
    return it;
  }
  #band(band) {
    if (!Number.isInteger(band) || band < 0 || band > WAVES) throw new RangeError(`band must be a whole number from 0 to ${WAVES}, got ${band}`);
  }
  energy(k, band = 0) {
    this.#band(band);
    return mapX(k, (v) => this._solve(v, band + 1).energies[band]);
  }
  velocity(k, band = 0) {
    this.#band(band);
    return mapX(k, (v) => {
      const { q, states } = this._solve(v, band + 1);
      return (this.hbar / this.m) * q.reduce((s, p, j) => s + p * states[band][j] ** 2, 0);
    });
  }
  blochPeriod(force) {
    positive({ force: Math.abs(force) });
    return (2 * PI * this.hbar) / (Math.abs(force) * this.d);
  }
  swing(force) {
    positive({ force: Math.abs(force) });
    return this.width / Math.abs(force);
  }
  zener(force) {
    positive({ force: Math.abs(force) });
    return Math.exp((-(this.gap ** 2) * this.m * this.d) / (4 * this.hbar ** 2 * Math.abs(force)));
  }
  /** Calls `visit(k, on)` for each crystal momentum r·dk of the grid, `on` listing where its plane waves sit on grid.k. */
  #cells(grid, visit) {
    if (grid.kind !== "periodic") throw new RangeError("lattice states need a periodic grid");
    const M = Math.round(grid.length / this.d);
    if (M < 1 || Math.abs(grid.length / this.d - M) > 1e-9 * M) throw new RangeError("the grid must hold a whole number of lattice periods");
    for (let r = -Math.floor(M / 2); r < M - Math.floor(M / 2); r++) {
      const on = [];
      for (let j = 0; j <= 2 * WAVES; j++) {
        const at = r + Math.floor(grid.n / 2) + M * (j - WAVES);
        if (at >= 0 && at < grid.n) on.push([j, at]);
      }
      visit(r * grid.dk, on);
    }
  }
  packet({ grid, x0 = 0, sigma = 1, k0 = 0, band = 0 }) {
    positive({ sigma });
    this.#band(band);
    const G = (2 * PI) / this.d;
    const phi = { re: new Float64Array(grid.n), im: new Float64Array(grid.n) };
    this.#cells(grid, (k, on) => {
      const u = k - k0 - G * Math.floor((k - k0) / G + 0.5);
      const c = this._solve(k, band + 1).states[band];
      const [re, im] = C.scale(C.expi(-k * x0), Math.exp(-((sigma * u) ** 2)));
      for (const [j, at] of on) [phi.re[at], phi.im[at]] = [re * c[j], im * c[j]];
    });
    return grid.normalize(grid.fromK(phi));
  }
  populations(psi, grid, count = 3) {
    if (!Number.isInteger(count) || count < 1 || count > WAVES + 1) throw new RangeError(`count must be a whole number from 1 to ${WAVES + 1}, got ${count}`);
    const phi = grid.toK(psi);
    const out = new Float64Array(count);
    this.#cells(grid, (k, on) => {
      const { states } = this._solve(k, count);
      for (let b = 0; b < count; b++) {
        let re = 0;
        let im = 0;
        for (const [j, at] of on) {
          re += states[b][j] * phi.re[at];
          im += states[b][j] * phi.im[at];
        }
        out[b] += (re * re + im * im) * grid.dk;
      }
    });
    return out;
  }
}
const lattice = Object.freeze({ optical: (opts) => new Optical(opts) });

// --- Grover's search ------------------------------------------------------------------------------------------------------------
function countOf(obj, least, most = Infinity) {
  for (const [k, v] of Object.entries(obj)) {
    if (!Number.isInteger(v) || v < least || v > most) {
      throw new RangeError(`${k} must be a whole number ${most === Infinity ? `from ${least}` : `from ${least} to ${most}`}, got ${v}`);
    }
  }
}
class Search {
  constructor({ items, marked = 1 }) {
    countOf({ items }, 1);
    countOf({ marked }, 1, items);
    const angle = Math.asin(Math.sqrt(marked / items));
    // The nearest whole step to the top of the first hump; of two that tie, the earlier.
    Object.assign(this, { items, marked, angle, best: Math.max(0, Math.ceil(PI / (4 * angle) - 1 - 1e-9)) });
  }
  amplitudes(steps) {
    if (!(steps >= 0)) throw new RangeError(`steps must not be negative, got ${steps}`);
    const whole = Math.floor(steps);
    const part = steps - whole;
    const [c, s] = [Math.cos(this.angle), Math.sin(this.angle)];
    const a = (2 * whole + 1) * this.angle;
    // Along the even sum of the other items, and along that of the marked ones.
    let rest = [Math.cos(a), 0];
    let marked = C.scale(C.expi(2 * PI * Math.min(part, 0.5)), Math.sin(a));
    if (part > 0.5) {
      const along = C.add(C.scale(rest, c), C.scale(marked, s));
      const turn = C.expi(-2 * PI * (part - 0.5));
      const go = (v, on) => C.add(C.scale(along, on), C.mul(turn, C.sub(v, C.scale(along, on))));
      [rest, marked] = [go(rest, c), go(marked, s)];
    }
    const each = (v, n) => (n ? { re: v[0] / Math.sqrt(n), im: v[1] / Math.sqrt(n) } : { re: 0, im: 0 });
    return { marked: each(marked, this.marked), rest: each(rest, this.items - this.marked) };
  }
  success(steps) {
    const { re, im } = this.amplitudes(steps).marked;
    return this.marked * (re * re + im * im);
  }
  classical(looks) {
    countOf({ looks }, 0);
    let missed = 1;
    for (let i = 0; i < looks && missed > 0; i++) missed *= Math.max(this.items - this.marked - i, 0) / (this.items - i);
    return 1 - missed;
  }
}
const grover = Object.freeze({ search: (opts) => new Search(opts) });

// --- Shor's algorithm -------------------------------------------------------------------------------------------------------------
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const MOST_QUBITS = 26; // products of two readings stay exact in a double
function power(base, exponent, modulus) {
  let [out, b] = [1 % modulus, base % modulus];
  for (let e = exponent; e > 0; e = Math.floor(e / 2)) {
    if (e % 2) out = (out * b) % modulus;
    b = (b * b) % modulus;
  }
  return out;
}
function moduli({ base, modulus }) {
  countOf({ modulus }, 2, 2 ** (MOST_QUBITS / 2));
  countOf({ base }, 1);
}
class Register {
  constructor({ period, qubits }) {
    countOf({ qubits }, 1, MOST_QUBITS);
    const size = 2 ** qubits;
    countOf({ period }, 1, size);
    Object.assign(this, { period, qubits, size });
  }
  teeth(offset = 0) {
    countOf({ offset }, 0, this.period - 1);
    return Math.ceil((this.size - offset) / this.period);
  }
  /** Σ e^{2πi·j·y/size} over so many teeth: its size with a sign, and the phase that goes with it. */
  #sum(reading, teeth) {
    const y = (this.period * reading) % this.size;
    if (y === 0) return [teeth, 0];
    const turn = (n) => (PI * ((n * y) % (2 * this.size))) / this.size;
    return [Math.sin(turn(teeth)) / Math.sin(turn(1)), turn(teeth - 1)];
  }
  amplitude(reading, { offset = 0, teeth = null } = {}) {
    countOf({ reading }, 0, this.size - 1);
    const all = this.teeth(offset);
    const n = teeth ?? all;
    countOf({ teeth: n }, 1, all);
    const [size, phase] = this.#sum(reading, n);
    const [re, im] = C.scale(C.expi(phase + (2 * PI * ((offset * reading) % this.size)) / this.size), size / Math.sqrt(this.size * n));
    return { re, im };
  }
  probability(reading) {
    countOf({ reading }, 0, this.size - 1);
    const few = Math.floor(this.size / this.period);
    const longer = this.size - few * this.period; // so many offsets have one tooth more
    return (longer * this.#sum(reading, few + 1)[0] ** 2 + (this.period - longer) * this.#sum(reading, few)[0] ** 2) / this.size ** 2;
  }
  probabilities() {
    return Float64Array.from({ length: this.size }, (_, c) => this.probability(c));
  }
}
const shor = Object.freeze({
  power({ base, exponent, modulus }) {
    moduli({ base, modulus });
    countOf({ exponent }, 0);
    return power(base, exponent, modulus);
  },
  order({ base, modulus }) {
    moduli({ base, modulus });
    if (gcd(base, modulus) !== 1) throw new RangeError(`${base} and ${modulus} share a factor, so no power of one is 1 modulo the other`);
    let r = 1;
    for (let v = base % modulus; v !== 1; v = (v * (base % modulus)) % modulus) r++;
    return r;
  },
  qubits({ modulus }) {
    moduli({ base: 1, modulus });
    let t = 1;
    while (2 ** t < modulus * modulus) t++;
    return t;
  },
  register: (opts) => new Register(opts),
  convergents({ reading, qubits, modulus }) {
    countOf({ qubits }, 1, MOST_QUBITS);
    moduli({ base: 1, modulus });
    const size = 2 ** qubits;
    countOf({ reading }, 0, size - 1);
    const out = [];
    let [p0, q0, p1, q1] = [0, 1, 1, 0];
    for (let [a, b] = [reading, size]; b; ) {
      const n = Math.floor(a / b);
      [p0, q0, p1, q1] = [p1, q1, n * p1 + p0, n * q1 + q0];
      [a, b] = [b, a - n * b];
      if (q1 >= modulus) break;
      out.push([p1, q1]);
    }
    return out;
  },
  period({ reading, qubits, base, modulus }) {
    moduli({ base, modulus });
    return shor.convergents({ reading, qubits, modulus }).find(([, q]) => power(base, q, modulus) === 1 % modulus)?.[1] ?? 0;
  },
  factors({ base, period, modulus }) {
    moduli({ base, modulus });
    countOf({ period }, 0);
    if (period === 0 || period % 2) return [];
    const half = power(base, period / 2, modulus);
    for (const v of [half - 1, half + 1]) {
      const f = gcd(v, modulus);
      if (f > 1 && f < modulus) return [Math.min(f, modulus / f), Math.max(f, modulus / f)];
    }
    return [];
  },
  chance({ base, modulus, qubits = shor.qubits({ modulus }) }) {
    const register = new Register({ period: shor.order({ base, modulus }), qubits });
    let sum = 0;
    for (let reading = 0; reading < register.size; reading++) {
      const p = register.probability(reading);
      if (p > 1e-15 && shor.factors({ base, period: shor.period({ reading, qubits, base, modulus }), modulus }).length) sum += p;
    }
    return sum;
  },
});

// --- two trapped ions and the motion they share --------------------------------------------------------------------------------------
class Gate {
  constructor({ coupling, detuning, nbar = 0, heating = 0 }) {
    positive({ coupling, detuning: Math.abs(detuning) });
    for (const [k, v] of Object.entries({ nbar, heating })) if (!(v >= 0)) throw new RangeError(`${k} must not be negative, got ${v}`);
    Object.assign(this, { coupling, detuning, nbar, heating, radius: coupling / Math.abs(detuning), loopTime: (2 * PI) / Math.abs(detuning) });
  }
  displacement(t) {
    const r = -this.coupling / this.detuning;
    return mapXc(t, (v) => [r * (Math.cos(this.detuning * v) - 1), r * Math.sin(this.detuning * v)]);
  }
  phase(t) {
    return mapX(t, (v) => this.radius ** 2 * (this.detuning * v - Math.sin(this.detuning * v)));
  }
  blur(t) {
    return mapX(t, (v) => {
      const turn = this.detuning * v;
      const size = 4 * (this.radius * Math.sin(turn / 2)) ** 2;
      return size * (this.nbar + 0.5) + 2 * this.heating * this.radius ** 2 * (v - Math.sin(turn) / this.detuning);
    });
  }
  populations(t) {
    const b = this.blur(t);
    const even = (3 + Math.exp(-4 * b)) / 8;
    const swing = (Math.exp(-b) * Math.cos(this.phase(t))) / 2;
    return { both0: even + swing, odd: (1 - Math.exp(-4 * b)) / 4, both1: even - swing };
  }
  fidelity(t) {
    const b = this.blur(t);
    return (3 + Math.exp(-4 * b) + 4 * Math.exp(-b) * Math.sin(Math.abs(this.phase(t)))) / 8;
  }
}
const ions = Object.freeze({
  gate: (opts) => new Gate(opts),
  design({ coupling, loops = 1 }) {
    positive({ coupling });
    positiveInt({ loops });
    const detuning = 2 * coupling * Math.sqrt(loops);
    return { detuning, time: (2 * PI * loops) / detuning };
  },
});

// --- the quantum Zeno effect ------------------------------------------------------------------------------------------------------
// (1 − e^{−x})/x, and the same less 1. Each keeps its digits, the one for large x and the other for small x.
function decayFraction(x) {
  if (C.abs2(x) > 1) {
    const whole = C.div(C.sub([1, 0], C.exp(C.scale(x, -1))), x);
    return [whole, C.sub(whole, [1, 0])];
  }
  let term = C.scale(x, -1 / 2);
  let total = term;
  for (let k = 3; C.abs2(term) > 1e-34 * C.abs2(total); k++) {
    term = C.mul(term, C.scale(x, -1 / k));
    total = C.add(total, term);
  }
  return [C.add([1, 0], total), total];
}
// log(1 + y) − y for y up to 0.3, to its last digits for small y too.
function logTail(y) {
  let power = C.scale(C.mul(y, y), -1);
  let term = C.scale(power, 1 / 2);
  let total = term;
  for (let k = 3; C.abs2(term) > 1e-34 * C.abs2(total); k++) {
    power = C.mul(power, C.scale(y, -1));
    term = C.scale(power, 1 / k);
    total = C.add(total, term);
  }
  return total;
}
class Decay {
  constructor({ rate, width, detuning = 0 }) {
    positive({ rate, width });
    Object.assign(this, { rate, width, detuning, golden: rate / (1 + (detuning / width) ** 2), zenoTime: Math.sqrt(2 / (rate * width)) });
  }
  #slow(t) {
    // With a = (μ − D)/2 the amplitude is e^{−at}(1 + at·(1 − e^{−Dt})/(Dt)), which cannot overflow and has no trouble at D = 0. In a slow
    // decay a is a small difference of large numbers, so it is written as rate·width/(μ + D). In one that swings fast it is not,
    // and there its phase has to keep in step with D's. Returns at, that fraction, and it less 1.
    const mu = [this.width, -this.detuning];
    const pull = this.rate * this.width;
    const d = C.sqrt(C.sub(C.mul(mu, mu), [2 * pull, 0]));
    const a = 2 * pull < C.abs2(mu) ? C.div([pull, 0], C.add(mu, d)) : C.scale(C.sub(mu, d), 1 / 2);
    return [C.scale(a, t), ...decayFraction(C.scale(d, t))];
  }
  amplitude(t) {
    const [at, fraction] = this.#slow(t);
    const [re, im] = C.mul(C.exp(C.scale(at, -1)), C.add([1, 0], C.mul(at, fraction)));
    return { re, im };
  }
  survival(t) {
    return mapX(t, (v) => C.abs2(cplx(this.amplitude(v))));
  }
  #logSurvival(t) {
    // Not the logarithm of survival(t), which has no digits left once that rounds to 1.
    const [at, fraction, tail] = this.#slow(t);
    const y = C.mul(at, fraction);
    if (Math.max(C.abs2(at), C.abs2(y)) > 0.09) return 2 * (Math.log(Math.hypot(1 + y[0], y[1])) - at[0]);
    return 2 * (C.mul(at, tail)[0] + logTail(y)[0]);
  }
  watched(t, n) {
    positiveInt({ n });
    return Math.exp(n * this.#logSurvival(t / n));
  }
  watchedRate(interval) {
    positive({ interval });
    return -this.#logSurvival(interval) / interval;
  }
}
const zeno = Object.freeze({
  driven({ n, angle = PI }) {
    positiveInt({ n });
    return Math.cos(angle / (2 * n)) ** (2 * n);
  },
  population({ n, angle = PI }) {
    positiveInt({ n });
    return (1 + Math.cos(angle / n) ** n) / 2;
  },
  decay: (opts) => new Decay(opts),
});

// --- atoms that arrive together or apart ----------------------------------------------------------------------------------------
const SOURCES = { bosons: 1, fermions: -1, coherent: 0 };
const hbt = Object.freeze({
  length({ size, t, m = 1, hbar = 1 }) {
    positive({ size, t, m, hbar });
    return (hbar * t) / (m * size);
  },
  g2(distance, { length, statistics = "bosons", blur = 0, axes = 1 }) {
    positive({ length });
    positiveInt({ axes });
    if (!(blur >= 0)) throw new RangeError(`blur must not be negative, got ${blur}`);
    if (!Object.hasOwn(SOURCES, statistics)) throw new RangeError(`statistics must be one of ${Object.keys(SOURCES).join(", ")}, got ${statistics}`);
    const wide = length ** 2 + 4 * blur ** 2;
    const top = SOURCES[statistics] * (length / Math.sqrt(wide)) ** axes;
    return mapX(distance, (d) => 1 + top * Math.exp(-(d * d) / wide));
  },
  filling({ density, length, axes = 1 }) {
    positive({ density, length });
    positiveInt({ axes });
    return density * (Math.sqrt(2 * PI) * length) ** axes;
  },
});

// --- a spin of any size ---------------------------------------------------------------------------------------------------------
const MOST_SPIN = 400; // the largest 2j
function twiceSpin(j) {
  const n = 2 * j;
  if (!(Number.isInteger(n) && n >= 0 && n <= MOST_SPIN)) throw new RangeError(`j must be 0, 1/2, 1, … up to ${MOST_SPIN / 2}, got ${j}`);
  return n;
}
function manySpins(n) {
  if (!(Number.isInteger(n) && n >= 2 && n <= 1000)) throw new RangeError(`n must be a whole number from 2 to 1000, got ${n}`);
}
function spinState(state) {
  const { re, im = new Float64Array(re.length) } = state.re ? state : { re: state };
  if (!(re.length >= 2 && re.length <= 1001 && im.length === re.length)) throw new RangeError(`a state is a list of 2 to 1001 numbers, got ${re.length}`);
  return { re, im, n: re.length - 1 };
}
/** The largest eigenvalue of a symmetric matrix of three rows, by turning it in one plane after the other until it is diagonal. */
function longestAxis(matrix) {
  const v = matrix.map((row) => [...row]);
  for (let turn = 0; turn < 24; turn++) {
    const [p, q] = [[0, 1], [0, 2], [1, 2]][turn % 3];
    if (v[p][q] === 0) continue;
    const angle = Math.atan2(2 * v[p][q], v[p][p] - v[q][q]) / 2;
    const [c, s] = [Math.cos(angle), Math.sin(angle)];
    for (const row of v) [row[p], row[q]] = [c * row[p] + s * row[q], c * row[q] - s * row[p]];
    [v[p], v[q]] = [v[p].map((x, i) => c * x + s * v[q][i]), v[q].map((x, i) => c * x - s * v[p][i])];
  }
  return Math.max(v[0][0], v[1][1], v[2][2]);
}
function spinMoments(state) {
  const { re, im, n } = spinState(state);
  const size = Math.sqrt(re.reduce((sum, v, k) => sum + v * v + im[k] * im[k], 0));
  if (!(size > 0 && Number.isFinite(size))) throw new RangeError("the zero state has no moments");
  const [a, b] = [re, im].map((part) => Float64Array.from(part, (v) => v / size));
  // J_x, J_y and J_z of the state, as [re, im].
  const turned = [0, 1, 2].map(() => [new Float64Array(n + 1), new Float64Array(n + 1)]);
  for (let k = 0; k <= n; k++) {
    const above = k > 0 ? Math.sqrt(k * (n - k + 1)) / 2 : 0;
    const below = k < n ? Math.sqrt((k + 1) * (n - k)) / 2 : 0;
    const [aUp, bUp, aDown, bDown] = [k > 0 ? above * a[k - 1] : 0, k > 0 ? above * b[k - 1] : 0, k < n ? below * a[k + 1] : 0, k < n ? below * b[k + 1] : 0];
    turned[0][0][k] = aDown + aUp;
    turned[0][1][k] = bDown + bUp;
    turned[1][0][k] = bDown - bUp; // (J₊ − J₋)/2i
    turned[1][1][k] = aUp - aDown;
    turned[2][0][k] = (n / 2 - k) * a[k];
    turned[2][1][k] = (n / 2 - k) * b[k];
  }
  const arrow = turned.map(([x, y]) => x.reduce((sum, v, k) => sum + a[k] * v + b[k] * y[k], 0));
  // What is left of J ψ across ψ: its products are the covariances, with nothing large to cancel.
  turned.forEach(([x, y], i) => {
    for (let k = 0; k <= n; k++) {
      x[k] -= arrow[i] * a[k];
      y[k] -= arrow[i] * b[k];
    }
  });
  const spread = turned.map(([x, y]) => turned.map(([u, w]) => x.reduce((sum, v, k) => sum + v * u[k] + y[k] * w[k], 0) / (n / 4)));
  return { arrow: arrow.map((v) => v / (n / 2)), spread };
}
/** The matrix for k halves from that for one less: a spin of k halves is k spins of one half, symmetrised, and this adds one more. */
function growSpin(d, k, c, s) {
  const up = (i) => Math.sqrt(k - i); // √(j + m), where a parent has this half up
  const down = (i) => Math.sqrt(i + 1); // √(j − m), where it has it down
  const next = new Float64Array((k + 1) ** 2);
  for (let a = 0; a < k; a++) {
    for (let b = 0; b < k; b++) {
      const v = d[a * k + b] / k;
      const at = a * (k + 1) + b;
      next[at] += c * up(a) * up(b) * v;
      next[at + k + 1] += s * down(a) * up(b) * v;
      next[at + 1] -= s * up(a) * down(b) * v;
      next[at + k + 2] += c * down(a) * down(b) * v;
    }
  }
  return next;
}
const spin = Object.freeze({
  matrices(j) {
    const n = twiceSpin(j);
    const [x, y, z] = [0, 1, 2].map(() => zeros((n + 1) ** 2));
    for (let i = 0; i <= n; i++) {
      z.re[i * (n + 2)] = n / 2 - i;
      if (i === n) break;
      const [above, below] = [i * (n + 2) + 1, i * (n + 2) + n + 1];
      x.re[above] = x.re[below] = y.im[below] = Math.sqrt((i + 1) * (n - i)) / 2; // half of √(j(j+1) − m(m+1))
      y.im[above] = -y.im[below];
    }
    return { x, y, z };
  },
  rotation({ j, angle }) {
    const n = twiceSpin(j);
    const [c, s] = [Math.cos(angle / 2), Math.sin(angle / 2)];
    let d = Float64Array.of(1);
    for (let k = 1; k <= n; k++) d = growSpin(d, k, c, s);
    return d;
  },
  kernel(j, s = 0) {
    const n = twiceSpin(j);
    if (!(s >= -1 && s <= 1)) throw new RangeError(`s must lie from -1 to 1, got ${s}`);
    const half = (n >> 1) + 1; // from the top down to the middle; the rest follows by symmetry
    const out = new Float64Array(n + 1);
    const t = new Float64Array(half);
    let share = 1; // ⟨j j; k 0 | j j⟩, how much of its k-th multipole a sharp arrow has
    for (let k = 0; k <= n; k++) {
      // The k-th multipole along the axis, from its own difference equation in m. From the top inwards it loses no digits.
      t[0] = share * Math.sqrt((2 * k + 1) / (n + 1));
      for (let i = 0; i < half - 1; i++) {
        const down = (n - i) * (i + 1);
        const back = i * (n - i + 1);
        t[i + 1] = ((down + back - k * (k + 1)) * t[i] - (i ? back * t[i - 1] : 0)) / down;
      }
      const weight = Math.sqrt((2 * k + 1) / (n + 1)) * share ** -s;
      for (let i = 0; i < half; i++) {
        out[i] += weight * t[i];
        if (n - i >= half) out[n - i] += (k % 2 ? -weight : weight) * t[i];
      }
      share *= Math.sqrt((n - k) / (n + k + 2));
    }
    return out;
  },
  twisted({ n, angle }) {
    manySpins(n);
    const [re, im] = [new Float64Array(n + 1), new Float64Array(n + 1)];
    let size = 2 ** (-n / 2);
    for (let k = 0; k <= n; k++) {
      const m = n / 2 - k;
      re[k] = size * Math.cos(angle * m * m);
      im[k] = -size * Math.sin(angle * m * m);
      size *= Math.sqrt((n - k) / (k + 1));
    }
    return { re, im };
  },
  twist({ n, angle }) {
    manySpins(n);
    const a = 1 - Math.cos(2 * angle) ** (n - 2);
    const b = 4 * Math.sin(angle) * Math.cos(angle) ** (n - 2);
    const root = Math.hypot(a, b);
    const q = (n - 1) / 4;
    const mean = Math.cos(angle) ** (n - 1);
    const square = mean * mean;
    // 1 + q(a − root), written so that nothing is lost where the two nearly cancel. For two spins it is 1 − |sin|, which vanishes along with the mean.
    const least = n === 2 ? square / (1 + Math.abs(Math.sin(angle))) : a + root > 0 ? 1 - (q * b * b) / (a + root) : 1;
    return { mean, least, most: 1 + q * (a + root), tilt: root > 0 ? Math.atan2(b, a) / 2 : PI / 4, wineland: square > 0 ? least / square : Infinity };
  },
  evolve(state, { t, field = [0, 0, 0], twist = [[0, 0, 0], [0, 0, 0], [0, 0, 0]] }) {
    const { re, im, n } = spinState(state);
    const all = [t, ...field, ...twist.flat()];
    if (field.length !== 3 || twist.length !== 3 || twist.some((row) => row.length !== 3) || !all.every(Number.isFinite)) {
      throw new RangeError("field is three finite numbers, twist three rows of three, and t a finite time");
    }
    if ([[0, 1], [0, 2], [1, 2]].some(([a, b]) => twist[a][b] !== twist[b][a])) throw new RangeError("twist must be symmetric");
    // H joins a state to its next two neighbours at most: `flat` on the diagonal, then the parts of the two lines beside it.
    const size = n + 1;
    const [flat, oneRe, oneIm, twoRe, twoIm, reach] = Array.from({ length: 6 }, () => new Float64Array(size));
    const raise = (k) => Math.sqrt((k + 1) * (n - k)); // what J₊ makes of the state k + 1 places from the top
    for (let k = 0; k < size; k++) {
      const m = n / 2 - k;
      flat[k] = twist[2][2] * m * m + ((twist[0][0] + twist[1][1]) / 2) * ((n / 2) * (n / 2 + 1) - m * m) + field[2] * m;
      if (k < n) {
        oneRe[k] = (raise(k) * (field[0] + twist[0][2] * (2 * m - 1))) / 2;
        oneIm[k] = (-raise(k) * (field[1] + twist[1][2] * (2 * m - 1))) / 2;
      }
      if (k < n - 1) {
        twoRe[k] = (raise(k) * raise(k + 1) * (twist[0][0] - twist[1][1])) / 4;
        twoIm[k] = (-raise(k) * raise(k + 1) * twist[0][1]) / 2;
      }
    }
    const middle = (flat.reduce((a, b) => Math.max(a, b)) + flat.reduce((a, b) => Math.min(a, b))) / 2;
    flat.forEach((v, k) => {
      flat[k] = v - middle;
      reach[k] += Math.abs(flat[k]);
      const [one, two] = [Math.hypot(oneRe[k], oneIm[k]), Math.hypot(twoRe[k], twoIm[k])];
      reach[k] += one + two;
      if (k < n) reach[k + 1] += one;
      if (k < n - 1) reach[k + 2] += two;
    });
    const phase = Math.max(...reach) * Math.abs(t);
    if (phase > 1e5) throw new RangeError("t is too long: over 100000 radians for the fastest part of the state");
    const steps = Math.max(1, Math.ceil(phase / 2));
    const dt = t / steps;
    const [a, b] = [Float64Array.from(re), Float64Array.from(im)];
    let [termRe, termIm, nextRe, nextIm] = Array.from({ length: 4 }, () => new Float64Array(size));
    const length = (x, y) => Math.sqrt(x.reduce((sum, v, k) => sum + v * v + y[k] * y[k], 0));
    for (let step = 0; step < steps; step++) {
      termRe.set(a);
      termIm.set(b);
      const whole = length(a, b);
      for (let order = 1; order < 60; order++) {
        for (let k = 0; k < size; k++) {
          let x = flat[k] * termRe[k];
          let y = flat[k] * termIm[k];
          if (k < n) {
            x += oneRe[k] * termRe[k + 1] - oneIm[k] * termIm[k + 1];
            y += oneRe[k] * termIm[k + 1] + oneIm[k] * termRe[k + 1];
          }
          if (k > 0) {
            x += oneRe[k - 1] * termRe[k - 1] + oneIm[k - 1] * termIm[k - 1];
            y += oneRe[k - 1] * termIm[k - 1] - oneIm[k - 1] * termRe[k - 1];
          }
          if (k < n - 1) {
            x += twoRe[k] * termRe[k + 2] - twoIm[k] * termIm[k + 2];
            y += twoRe[k] * termIm[k + 2] + twoIm[k] * termRe[k + 2];
          }
          if (k > 1) {
            x += twoRe[k - 2] * termRe[k - 2] + twoIm[k - 2] * termIm[k - 2];
            y += twoRe[k - 2] * termIm[k - 2] - twoIm[k - 2] * termRe[k - 2];
          }
          nextRe[k] = (y * dt) / order; // times −i dt/order
          nextIm[k] = (-x * dt) / order;
        }
        [termRe, nextRe, termIm, nextIm] = [nextRe, termRe, nextIm, termIm];
        for (let k = 0; k < size; k++) {
          a[k] += termRe[k];
          b[k] += termIm[k];
        }
        if (length(termRe, termIm) <= 1e-17 * whole) break;
      }
    }
    const [c, s] = [Math.cos(middle * t), Math.sin(middle * t)];
    return { re: a.map((v, k) => c * v + s * b[k]), im: b.map((v, k) => c * v - s * a[k]) };
  },
  moments: spinMoments,
  squeezing(state) {
    const { arrow, spread } = spinMoments(state);
    const mean = Math.hypot(...arrow);
    const u = mean > 1e-9 ? arrow.map((v) => v / mean) : [1, 0, 0];
    const flat = Math.hypot(u[0], u[1]);
    const p = flat > 1e-9 ? [-u[1] / flat, u[0] / flat, 0] : [0, 1, 0];
    const q = [u[1] * p[2] - u[2] * p[1], u[2] * p[0] - u[0] * p[2], u[0] * p[1] - u[1] * p[0]];
    const along = (a, b) => a.reduce((sum, v, i) => sum + v * b.reduce((t, w, k) => t + spread[i][k] * w, 0), 0);
    const [pp, qq, pq] = [along(p, p), along(q, q), along(p, q)];
    const root = Math.hypot((pp - qq) / 2, pq);
    const least = Math.max((pp + qq) / 2 - root, 0);
    return {
      mean, least, most: (pp + qq) / 2 + root, tilt: Math.atan2(2 * pq, pp - qq) / 2,
      wineland: mean > 1e-9 ? least / mean ** 2 : Infinity, fisher: longestAxis(spread),
    };
  },
});

// --- a condensate -----------------------------------------------------------------------------------------------------------------
const ZETA2 = PI ** 2 / 6;
const ZETA3 = 1.2020569031595942;
const ZETA4 = PI ** 4 / 90;
// ζ(0), ζ(−1), ζ(−3), … over the factorials that go with them, by power of ln z.
const LI2 = [[2, -1 / 4], [3, -1 / 72], [5, 1 / 14400], [7, -1 / 1270080], [9, 1 / 87091200], [11, -1 / 5269017600], [13, 691 / 32760 / 6227020800]];
const LI3 = [[3, -1 / 12], [4, -1 / 288], [6, 1 / 86400], [8, -1 / 10160640], [10, 1 / 870912000], [12, -1 / 63228211200]];
const LI4 = [[4, -1 / 48], [5, -1 / 1440], [7, 1 / 604800], [9, -1 / 91445760], [11, 1 / 9580032000], [13, -1 / 821966745600]];
function li(order, z) {
  if (z < 0.5) {
    let out = 0;
    for (let k = 1, power = z; power > 1e-18 * z && k < 80; k++, power *= z) out += power / k ** order;
    return out;
  }
  const u = Math.log(z);
  if (u === 0) return [ZETA2, ZETA3, ZETA4][order - 2];
  let tail = 0;
  for (const [k, c] of [LI2, LI3, LI4][order - 2]) tail += c * u ** k;
  if (order === 2) return ZETA2 + u * (1 - Math.log(-u)) + tail;
  if (order === 3) return ZETA3 + ZETA2 * u + ((u * u) / 2) * (1.5 - Math.log(-u)) + tail;
  return ZETA4 + ZETA3 * u + (ZETA2 * u * u) / 2 + (u ** 3 / 6) * (11 / 6 - Math.log(-u)) + tail;
}
function flown(flight) {
  if (!(flight >= 0)) throw new RangeError(`flight must not be negative, got ${flight}`);
}
class Trap {
  constructor({ atoms, axial, radial, a = 0, m = 1, hbar = 1 }) {
    positive({ atoms, axial, radial, m, hbar });
    if (!(a >= 0)) throw new RangeError(`a must not be negative, got ${a}`);
    const omega = Math.cbrt(axial * radial * radial);
    Object.assign(this, { atoms, axial, radial, a, m, hbar, omega, length: Math.sqrt(hbar / (m * omega)), kTc: hbar * omega * Math.cbrt(atoms / ZETA3) });
    this.eta = this.chemical(1) / this.kTc;
  }
  /** The Thomas–Fermi chemical potential with this share of the atoms condensed. */
  chemical(share) {
    return 0.5 * this.hbar * this.omega * ((15 * share * this.atoms * this.a) / this.length) ** 0.4;
  }
  fraction(t) {
    positive({ t });
    if (t >= 1) return 0;
    const k = (ZETA2 / ZETA3) * this.eta * t * t;
    const most = 1 - t ** 3;
    return k > 0 ? bisect((f) => f + k * f ** 0.4 - most, 0, most) : most;
  }
  fugacity(t) {
    positive({ t });
    return t <= 1 ? 1 : bisect((z) => li(3, z) - ZETA3 / t ** 3, 0, 1);
  }
  /** How many times the condensate has grown along the axis and across it, after Castin and Dum. */
  scales(flight) {
    flown(flight);
    const [wa, wr] = [this.axial, this.radial];
    if (this.a === 0) return [Math.hypot(1, wa * flight), Math.hypot(1, wr * flight)];
    const n = Math.max(1, Math.ceil(50 * Math.max(wa, wr) * flight));
    const h = flight / n;
    const pull = (p, q) => {
      const volume = p * q * q;
      return [(wa * wa) / (p * volume), (wr * wr) / (q * volume)];
    };
    let [p, q, u, v] = [1, 1, 0, 0];
    for (let i = 0; i < n; i++) {
      const [a1, b1] = pull(p, q);
      const [a2, b2] = pull(p + (h / 2) * u, q + (h / 2) * v);
      const [a3, b3] = pull(p + (h / 2) * u + ((h * h) / 4) * a1, q + (h / 2) * v + ((h * h) / 4) * b1);
      const [a4, b4] = pull(p + h * u + ((h * h) / 2) * a2, q + h * v + ((h * h) / 2) * b2);
      p += h * u + ((h * h) / 6) * (a1 + a2 + a3);
      u += (h / 6) * (a1 + 2 * a2 + 2 * a3 + a4);
      q += h * v + ((h * h) / 6) * (b1 + b2 + b3);
      v += (h / 6) * (b1 + 2 * b2 + 2 * b3 + b4);
    }
    return [p, q];
  }
  cloud(t, flight = 0) {
    positive({ t });
    flown(flight);
    const speed = Math.sqrt((t * this.kTc) / this.m);
    return [this.axial, this.radial].map((w) => (speed / w) * Math.hypot(1, w * flight));
  }
  core(t, flight = 0) {
    const share = this.fraction(t);
    const [p, q] = this.scales(flight);
    if (this.a === 0) {
      const rest = (w) => Math.sqrt(this.hbar / (2 * this.m * w));
      return [rest(this.axial) * p, rest(this.radial) * q];
    }
    const speed = Math.sqrt((2 * this.chemical(share)) / this.m);
    return [(speed / this.axial) * p, (speed / this.radial) * q];
  }
  column(x, y, { t, flight = 0 }) {
    const [share, z] = [this.fraction(t), this.fugacity(t)];
    const [sa, sr] = this.cloud(t, flight);
    const over = (f) => {
      const out = new Float64Array(x.length * y.length);
      for (let i = 0, q = 0; i < x.length; i++) for (let j = 0; j < y.length; j++) out[q++] = f(x[i], y[j]);
      return out;
    };
    const level = ((1 - share) * this.atoms) / (2 * PI * sa * sr * li(3, z));
    const thermal = over((u, v) => level * li(2, z * Math.exp(-((u / sa) ** 2 + (v / sr) ** 2) / 2)));
    if (share === 0) return { thermal, core: new Float64Array(thermal.length) };
    const [ra, rr] = this.core(t, flight);
    const r2 = (u, v) => (u / ra) ** 2 + (v / rr) ** 2;
    const most = (share * this.atoms) / (2 * PI * ra * rr);
    const core = over(this.a === 0 ? (u, v) => most * Math.exp(-r2(u, v) / 2) : (u, v) => 5 * most * Math.max(1 - r2(u, v), 0) ** 1.5);
    return { thermal, core };
  }
}
const condensate = Object.freeze({
  /** One prescribed axial mode at fixed areal density. The sine profile is frozen. */
  slabMode({ height, coupling, density, k, profile = "periodic", m = 1, hbar = 1 }) {
    if (!["periodic", "sine"].includes(profile)) throw new RangeError("profile must be periodic or sine");
    positive({ height, density, m, hbar });
    if (![height, coupling, density, k, m, hbar].every(Number.isFinite) || coupling < 0) throw new RangeError("slabMode needs finite inputs and non-negative coupling");
    const shape = profile === "periodic" ? 1 : 1.5;
    const overlap = shape / height;
    const planar = scaledProduct([coupling, shape], [height]);
    const interaction = [density, coupling, shape];
    const mu = scaledProduct(interaction, [height]);
    const speed = scaledProduct(interaction, [height, m], true);
    const q = Math.abs(k);
    // Scale the outer wave number so a subnormal frequency rounds only after hypot.
    function frequency(outer) {
      const acoustic = scaledProduct([...interaction, outer, outer], [height, m], true);
      const recoil = scaledProduct([hbar, q, outer], [2, m]);
      return Math.hypot(acoustic, recoil);
    }
    let omega = frequency(q);
    if (q && omega < 2 ** -1022) omega = frequency(q / Number.EPSILON) * Number.EPSILON;
    if (![overlap, planar, mu, speed, omega].every(Number.isFinite)) throw new RangeError("slabMode result is outside the finite range");
    return { overlap, planar, mu, speed, omega };
  },
  trap: (opts) => new Trap(opts),
  polylog(order, z) {
    if (![2, 3, 4].includes(order)) throw new RangeError(`order must be 2, 3 or 4, got ${order}`);
    return mapX(z, (v) => {
      if (!(v >= 0 && v <= 1)) throw new RangeError(`z must lie in [0, 1], got ${v}`);
      return li(order, v);
    });
  },
});

// --- a Fermi gas ------------------------------------------------------------------------------------------------------------------
/** −Li_s(−z) for z from 0 to 1. The odd terms of Li_s keep their sign and the even ones change it. */
const below = (order, z) => li(order, z) - 2 ** (1 - order) * li(order, z * z);
function fermiIntegral(order, u) {
  if (u <= 0) return below(order, Math.exp(u));
  const rest = below(order, Math.exp(-u));
  if (order === 2) return ZETA2 + (u * u) / 2 - rest;
  if (order === 3) return u * (ZETA2 + (u * u) / 6) + rest;
  return 0.7 * ZETA2 * ZETA2 + ((u * u) / 2) * (ZETA2 + (u * u) / 12) - rest;
}
const COLD = 1e-9; // Below this share of the Fermi temperature the gas is drawn at absolute zero: the difference is of the order t².
function warmth(t) {
  if (!(t >= 0 && t < Infinity)) throw new RangeError(`t must not be negative, got ${t}`);
}
class FermiTrap {
  constructor({ atoms, axial, radial, m = 1, hbar = 1 }) {
    positive({ atoms, axial, radial, m, hbar });
    const omega = Math.cbrt(axial * radial * radial);
    Object.assign(this, { atoms, axial, radial, m, hbar, omega, EF: hbar * omega * Math.cbrt(6 * atoms) });
  }
  /** The chemical potential over the Fermi energy. It lies between that of a classical gas and 1. */
  #level(t) {
    warmth(t);
    if (t < COLD) return 1;
    const cube = 6 * t ** 3;
    return bisect((x) => cube * fermiIntegral(3, x / t) - 1, -t * Math.log(cube), 1);
  }
  chemical(t) {
    return this.EF * this.#level(t);
  }
  /** The share of a level of the energy E that is filled. */
  occupation(E, t) {
    const level = this.#level(t);
    return mapX(E, (e) => 0.5 * (1 - (t === 0 ? Math.sign(e / this.EF - 1) : Math.tanh((e / this.EF - level) / (2 * t)))));
  }
  /** The mean energy of an atom, half of it in the trap's pull. */
  energy(t) {
    const level = this.#level(t);
    return this.EF * (t < COLD ? 0.75 : 18 * t ** 4 * fermiIntegral(4, level / t));
  }
  #grown(flight) {
    flown(flight);
    return [this.axial, this.radial].map((w) => Math.hypot(1, w * flight) / w);
  }
  /** The Fermi radii, where the cloud ends at t = 0. */
  edge(flight = 0) {
    return this.#grown(flight).map((b) => Math.sqrt((2 * this.EF) / this.m) * b);
  }
  /** The cloud's two widths, as standard deviations. */
  cloud(t, flight = 0) {
    const speed = Math.sqrt(this.energy(t) / (3 * this.m));
    return this.#grown(flight).map((b) => speed * b);
  }
  column(x, y, { t, flight = 0 }) {
    const level = this.#level(t);
    const [ra, rr] = this.edge(flight);
    const most = (3 * this.atoms) / (PI * ra * rr);
    const out = new Float64Array(x.length * y.length);
    for (let i = 0, q = 0; i < x.length; i++) {
      for (let j = 0; j < y.length; j++) {
        const r2 = (x[i] / ra) ** 2 + (y[j] / rr) ** 2;
        out[q++] = most * (t < COLD ? Math.max(1 - r2, 0) ** 2 : 2 * t * t * fermiIntegral(2, (level - r2) / t));
      }
    }
    return out;
  }
}
const fermi = Object.freeze({
  trap: (opts) => new FermiTrap(opts),
  integral(order, u) {
    if (![2, 3, 4].includes(order)) throw new RangeError(`order must be 2, 3 or 4, got ${order}`);
    return mapX(u, (v) => {
      if (!Number.isFinite(v)) throw new RangeError(`u must be a number, got ${v}`);
      return fermiIntegral(order, v);
    });
  },
});

// --- teleportation ----------------------------------------------------------------------------------------------------------------
// What each of Alice's four answers has done to Bob's arrow: nothing, or half a turn about z, x or y.
const TURNS = [[1, 1, 1], [-1, -1, 1], [1, -1, -1], [-1, 1, -1]];
const ALIKE = [1, -1, 1]; // how the two of |00⟩ + |11⟩ come out along x, y and z
function arrowOf(v) {
  if (v.length !== 3 || !(v[0] ** 2 + v[1] ** 2 + v[2] ** 2 <= 1 + 1e-9)) throw new RangeError("a state is an arrow of three numbers, no longer than 1");
  return v;
}
const teleport = Object.freeze({
  arrows(v, { quality = 1 } = {}) {
    share({ quality });
    arrowOf(v);
    return TURNS.map((turn) => turn.map((s, i) => quality * s * v[i]));
  },
  fix(v, answer) {
    if (!TURNS[answer]) throw new RangeError(`answer must be 0, 1, 2 or 3, got ${answer}`);
    return TURNS[answer].map((s, i) => s * arrowOf(v)[i]);
  },
  fidelity(quality = 1) {
    share({ quality });
    return (1 + quality) / 2;
  },
  intact(quality = 1, qubits = 1) {
    share({ quality });
    countOf({ qubits }, 1);
    return ((1 + 3 * quality) / 4) ** qubits;
  },
  /** Every qubit's half turn at once: the answers 2 and 3 flip its digit in the number of the place, 1 and 3 change the sign where it is 1. */
  register(psi, answers) {
    const { re, im } = asComplex(psi);
    const n = re.length;
    if (!answers.length || !Array.from(answers).every((a) => TURNS[a])) throw new RangeError("answers must be a list of 0, 1, 2 or 3, one for each qubit");
    if (n !== 2 ** answers.length || im.length !== n) throw new RangeError(`psi must hold 2^${answers.length} amplitudes for ${answers.length} answers, got ${n}`);
    let [flip, sign, turns] = [0, 0, 0];
    for (const a of answers) {
      flip = 2 * flip + (a > 1 ? 1 : 0);
      sign = 2 * sign + (a % 2);
      turns += a === 3 ? 1 : 0;
    }
    const [c, s] = [[1, 0], [0, -1], [-1, 0], [0, 1]][turns % 4]; // (−i) for each half turn about y
    const out = { re: new Float64Array(n), im: new Float64Array(n) };
    for (let i = 0; i < n; i++) {
      let odd = i & sign;
      for (let by = 16; by; by >>= 1) odd ^= odd >>> by;
      const [k, by] = [i ^ flip, odd & 1 ? -1 : 1];
      out.re[i] = by * (c * re[k] - s * im[k]);
      out.im[i] = by * (c * im[k] + s * re[k]);
    }
    return out;
  },
  swap(first = 1, second = 1) {
    share({ first, second });
    return TURNS.map((turn) => turn.map((s, i) => first * second * s * ALIKE[i]));
  },
});

// --- Bragg pulses ------------------------------------------------------------------------------------------------------------------
// ω_r = ħk²/2M is the unit of rate, 1/ω_r of time and ħk of momentum. The lattice stands still and cos(2kz) couples m to m ± 2.
const BRAGG_CUT = 5; // a Gaussian pulse is followed this many widths to either side
// Six stages of fourth order (Blanes and Moan 2002): shares of a step for the free phases and, between them, for the light.
const FREE = [0.0792036964311957, 0.353172906049774, -0.0420650803577195];
const LIGHT = [0.209515106613362, -0.143851773179818];
FREE.push(1 - 2 * (FREE[0] + FREE[1] + FREE[2]), FREE[2], FREE[1], FREE[0]);
LIGHT.push(0.5 - LIGHT[0] - LIGHT[1], 0.5 - LIGHT[0] - LIGHT[1], LIGHT[1], LIGHT[0]);
// The reburp pulse of Geen and Freeman (1991): its cosines, divided by their sum so that the peak is 1.
const REBURP = [0.48, 1.03, 1.09, 1.59, 0.86, 0.44, 0.27, 0.17, 0.1, 0.08, 0.04, 0.04, 0.01, 0.02, 0, 0.02].map((a) => a / 6.24);
/** ∫ sin(u)/u du from 0 to x, by Simpson's rule. */
function sineIntegral(x) {
  const n = 2 * Math.ceil(100 + 20 * x);
  let sum = 1 + Math.sin(x) / x;
  for (let i = 1; i < n; i++) sum += ((i % 2 ? 4 : 2) * Math.sin((x * i) / n) * n) / (x * i);
  return (sum * x) / (3 * n);
}
/** Turns the i-th of some amplitudes by i times the angle that has this cosine and sine. */
function wind(re, im, cos, sin) {
  for (let i = 1, c = cos, s = sin; i < re.length; i++) {
    const [x, y] = [re[i], im[i]];
    re[i] = x * c - y * s;
    im[i] = x * s + y * c;
    const next = c * cos - s * sin;
    s = c * sin + s * cos;
    c = next;
  }
}
class BraggPulse {
  constructor({ order, rabi, width, shape = "gaussian", step = 0.05, zeros = 3, tones = [[1, 0, 0]] }) {
    positiveInt({ order });
    positive({ width, step, zeros });
    tones = Array.from(tones ?? [], (it) => Array.from(it ?? []));
    if (!tones.length || !tones.every((it) => it.length === 3 && it.every(Number.isFinite))) throw new RangeError("tones must be one or more of [share, rate, phase]");
    if (!(rabi >= 0)) throw new RangeError(`rabi must not be negative, got ${rabi}`);
    const shapes = {
      gaussian: [BRAGG_CUT * width, SQRT_2PI * width, width / 3, (t) => Math.exp((-t * t) / (2 * width * width))],
      sine: [width / 2, width / 2, width / 12, (t) => Math.cos((PI * t) / width) ** 2],
      square: [width / 2, width, Infinity, () => 1],
      sinc: [width / 2, shape === "sinc" ? (width * sineIntegral(PI * zeros)) / (PI * zeros) : 0, width / (12 * Math.max(zeros, 1)), (t) => {
        const x = (2 * PI * zeros * t) / width;
        return x === 0 ? 1 : Math.sin(x) / x;
      }],
      reburp: [width / 2, width * REBURP[0], width / 180, (t) => REBURP.reduce((sum, a, n) => sum + a * Math.cos((2 * PI * n * t) / width), 0)],
    };
    if (!Object.hasOwn(shapes, shape)) throw new RangeError(`shape must be one of ${Object.keys(shapes).join(", ")}, got ${shape}`);
    const [half, area, smooth, rise] = shapes[shape];
    Object.assign(this, { order, rabi, width, shape, step, smooth, start: -half, end: half, area: rabi * area, rise, zeros, tones });
    this.strongest = rabi * this.tones.reduce((sum, [share]) => sum + Math.abs(share), 0);
  }
  envelope(t) {
    return mapX(t, (v) => (Math.abs(v) <= this.end ? this.rabi * this.rise(v) : 0));
  }
  /** The sum of the tones at time t, without the envelope: what takes m to m + 2. */
  #sum(t) {
    let [re, im] = [0, 0];
    for (const [share, rate, phase] of this.tones) {
      const turn = rate * t + phase;
      re += share * Math.cos(turn);
      im -= share * Math.sin(turn);
    }
    return [re, im];
  }
  drive(t) {
    const one = (v) => {
      const [rise, [re, im]] = [this.envelope(v), this.#sum(v)];
      return { re: rise * re, im: rise * im };
    };
    if (typeof t === "number") return one(t);
    const all = Array.from(t, one);
    return { re: Float64Array.from(all, (z) => z.re), im: Float64Array.from(all, (z) => z.im) };
  }
  /** What a run at one offset needs: the states m, enough of them that none of the edge is ever reached, and their free energies. */
  #basis(offset) {
    const { order, strongest, step, smooth } = this;
    // About the largest momentum that the light gives. Several tones can hand an atom on from one to the next, as far as any is resonant: at
    // rate/4 − offset, halfway between two states.
    const reach = Math.sqrt(strongest + order * order) + Math.max(Math.abs(offset), ...this.tones.map(([, rate]) => Math.max(Math.abs(rate / 4), Math.abs(rate / 4 - offset))));
    const more = 4 + Math.ceil(Math.max(reach - order, 0) / 2);
    const n = order + 1 + 2 * more;
    const m = Float64Array.from({ length: n }, (_, i) => 2 * (i - more) - order);
    const re = new Float64Array(n);
    re[more] = 1; // every atom starts in −order
    // Shorter steps for strong light, for neighbours far apart in energy and for fast tones, whose phase must not come round within one, and for
    // short pulses.
    const most = Math.min(step, Math.min(40 * step, 8) / strongest, Math.min(40 * step, 4) / (4 * (reach + 1)), smooth);
    return { n, m, most, energy: m.map((v) => (v + offset) ** 2), re, im: new Float64Array(n), into: more + order };
  }
  /** Carries the amplitudes in `b` from t0 to t1, in equal steps no longer than `b.most`. */
  #carry(b, t0, t1) {
    if (!(t1 > t0)) return;
    const { n, energy, most, re, im } = b;
    const steps = Math.max(Math.ceil((t1 - t0) / most - 1e-9), 1);
    const dt = (t1 - t0) / steps;
    const turn = FREE.map((a) => energy.map((e) => Math.cos(a * dt * e)));
    const lean = FREE.map((a) => energy.map((e) => -Math.sin(a * dt * e)));
    const u = new Float64Array(n + 2); // a term of the series, with a zero at either end
    const v = new Float64Array(n + 2);
    for (let k = 0; k < steps; k++) {
      let t = t0 + k * dt;
      for (let s = 0; s < 7; s++) {
        const c = turn[s];
        const d = lean[s];
        for (let i = 0; i < n; i++) {
          const x = re[i];
          re[i] = x * c[i] - im[i] * d[i];
          im[i] = x * d[i] + im[i] * c[i];
        }
        if (s === 6) break;
        t += FREE[s] * dt;
        // A phase of the light is a phase between neighbours: it is taken out of the states and put back after.
        const [f, g] = this.#sum(t);
        const whole = g === 0 ? f : Math.hypot(f, g);
        // e^{−iθX} with X the step to either neighbour, halved, which is never longer than 1: its power series, to the last digit.
        const angle = this.rabi * this.rise(t) * LIGHT[s] * dt * whole;
        if (Math.abs(angle) < 1e-16) continue; // too faint to change a digit, and maybe to have a phase
        if (g !== 0) wind(re, im, f / whole, -g / whole);
        for (let i = 0; i < n; i++) {
          u[i + 1] = re[i];
          v[i + 1] = im[i];
        }
        let size = 1;
        for (let j = 1; ; j++) {
          size *= Math.abs(angle) / j;
          if (size < 1e-16) break;
          const half = angle / (2 * j);
          let x = 0; // the neighbour below, as it was
          let y = 0;
          for (let i = 1; i <= n; i++) {
            const p = u[i];
            const q = v[i];
            const a = half * (y + v[i + 1]);
            const b = -half * (x + u[i + 1]);
            u[i] = a;
            v[i] = b;
            re[i - 1] += a;
            im[i - 1] += b;
            x = p;
            y = q;
          }
        }
        if (g !== 0) wind(re, im, f / whole, g / whole);
      }
    }
  }
  amplitudes(offset = 0, t = this.end) {
    const b = this.#basis(offset);
    this.#carry(b, this.start, Math.min(t, this.end));
    return { orders: b.m, re: b.re, im: b.im };
  }
  transfer(offset = 0) {
    return mapX(offset, (q) => {
      const b = this.#basis(q);
      this.#carry(b, this.start, this.end);
      return b.re[b.into] ** 2 + b.im[b.into] ** 2;
    });
  }
  trace(times, offset = 0) {
    const b = this.#basis(offset);
    let at = this.start;
    const rows = Array.from(times, (t) => {
      const to = Math.min(Math.max(t, this.start), this.end);
      if (to < at) throw new RangeError("times must not go back");
      this.#carry(b, at, to);
      at = to;
      return b.re.map((v, i) => v * v + b.im[i] ** 2);
    });
    return { orders: b.m, rows };
  }
}
const bragg = Object.freeze({
  pulse: (opts) => new BraggPulse(opts),
  effectiveRabi({ order, rabi }) {
    positiveInt({ order });
    let f = 1;
    for (let j = 1; j < order; j++) f *= rabi / (8 * j * j);
    return rabi * f;
  },
  twoLevel({ order, rabi, time, offset = 0 }) {
    const w = bragg.effectiveRabi({ order, rabi });
    return mapX(offset, (q) => {
      const all = w * w + (4 * order * q) ** 2;
      return all === 0 ? 0 : ((w * w) / all) * Math.sin((Math.sqrt(all) * time) / 2) ** 2;
    });
  },
});

// --- small matrices ------------------------------------------------------------------------------------------------------------------
/** A list of numbers read as complex ones, with every one of them finite. */
function finite(value, name) {
  const v = asComplex(value);
  if (v.re.length !== v.im.length) throw new RangeError(`${name} must have as many imaginary parts as real ones`);
  if (!v.re.every(Number.isFinite) || !v.im.every(Number.isFinite)) throw new RangeError(`${name} must hold finite numbers`);
  return v;
}
/** A square matrix, row by row, as `{n, re, im}`; with `size` rows where that is given. */
function square(value, name, size = 0) {
  const v = finite(value, name);
  const n = Math.round(Math.sqrt(v.re.length));
  if (n === 0 || n * n !== v.re.length) throw new RangeError(`${name} must be a square matrix, row by row, got ${v.re.length} numbers`);
  if (size && n !== size) throw new RangeError(`${name} must have ${size} rows, got ${n}`);
  return { n, re: v.re, im: v.im };
}
const HERMITIAN = 1e-10; // how far a matrix may be from its adjoint, as a share of its largest entry
function hermitian(value, name, size = 0) {
  const a = square(value, name, size);
  const { n, re, im } = a;
  let [most, off] = [0, 0];
  for (let i = 0; i < n; i++) {
    for (let j = 0; j <= i; j++) {
      const [p, q] = [i * n + j, j * n + i];
      most = Math.max(most, Math.hypot(re[p], im[p]), Math.hypot(re[q], im[q]));
      off = Math.max(off, Math.hypot(re[p] - re[q], im[p] + im[q]));
      re[p] = re[q] = (re[p] + re[q]) / 2;
      im[p] = (im[p] - im[q]) / 2;
      im[q] = -im[p];
    }
  }
  if (off > HERMITIAN * most) throw new RangeError(`${name} must be Hermitian`);
  return a;
}
function stateOf(value, name = "psi", size = 0) {
  const v = finite(value, name);
  if (v.re.length === 0) throw new RangeError(`${name} must be a list of amplitudes`);
  if (size && v.re.length !== size) throw new RangeError(`${name} must have ${size} amplitudes, got ${v.re.length}`);
  if (sizeOf(v) === 0) throw new RangeError(`${name} must not be zero`);
  return v;
}
function timesOf(value) {
  const t = Float64Array.from(value);
  if (!t.every((v, i) => Number.isFinite(v) && v >= (i ? t[i - 1] : 0))) throw new RangeError("times must be a list of times from 0 on that never go back");
  return t;
}
const zeros = (n) => ({ re: new Float64Array(n), im: new Float64Array(n) });
/** Σ|v|². */
function sizeOf({ re, im }) {
  let s = 0;
  for (let i = 0; i < re.length; i++) s += re[i] * re[i] + im[i] * im[i];
  return s;
}
function largest({ re, im }) {
  let most = 0;
  for (let q = 0; q < re.length; q++) most = Math.max(most, Math.abs(re[q]), Math.abs(im[q]));
  return most;
}
const scaled = ({ re, im }, by) => ({ re: re.map((v) => v * by), im: im.map((v) => v * by) });

function multiply(a, b) {
  const { n } = a;
  const out = zeros(n * n);
  for (let i = 0; i < n; i++) {
    for (let k = 0; k < n; k++) {
      const [x, y] = [a.re[i * n + k], a.im[i * n + k]];
      if (x === 0 && y === 0) continue;
      for (let j = 0; j < n; j++) {
        const [u, v] = [b.re[k * n + j], b.im[k * n + j]];
        out.re[i * n + j] += x * u - y * v;
        out.im[i * n + j] += x * v + y * u;
      }
    }
  }
  return out;
}
function dagger({ n, re, im }) {
  const out = zeros(n * n);
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      out.re[j * n + i] = re[i * n + j];
      out.im[j * n + i] = 0 - im[i * n + j];
    }
  }
  return out;
}

/** Eigenvalues, ascending, and eigenvectors as columns, of a Hermitian matrix: reflections make it real with three diagonals, then QL. */
function hermitianEigen({ n, re, im }) {
  const most = largest({ re, im }) || 1;
  const [a, b] = [re.map((v) => v / most), im.map((v) => v / most)];
  const vectors = zeros(n * n);
  let values;
  if (b.every((v) => v === 0)) {
    const it = symmetricEigen(a, n);
    values = it.values;
    for (let k = 0; k < n; k++) it.vector(k).forEach((v, i) => (vectors.re[i * n + k] = v));
  } else {
    const reflections = [];
    const [d, e] = [new Float64Array(n), new Float64Array(n)];
    const turn = [[1, 0]]; // the phases that make the entries beside the diagonal real
    for (let k = 0; k < n - 1; k++) {
      const m = n - k - 1;
      const [x, y] = [new Float64Array(m), new Float64Array(m)];
      let rest = 0;
      for (let i = 0; i < m; i++) {
        x[i] = a[(k + 1 + i) * n + k];
        y[i] = b[(k + 1 + i) * n + k];
        if (i) rest += x[i] * x[i] + y[i] * y[i];
      }
      const lead = Math.hypot(x[0], y[0]);
      let phase = lead > 0 ? [x[0] / lead, y[0] / lead] : [1, 0];
      e[k] = lead;
      if (rest > 0) {
        const length = Math.sqrt(lead * lead + rest);
        e[k] = length;
        x[0] = phase[0] * (lead + length);
        y[0] = phase[1] * (lead + length);
        phase = [-phase[0], -phase[1]];
        const beta = 1 / (length * (length + lead));
        // The matrix less v w† + w v†, with w = βAv − ½β(v†βAv)v.
        const [p, q] = [new Float64Array(m), new Float64Array(m)];
        let along = 0;
        for (let i = 0; i < m; i++) {
          let [s, t] = [0, 0];
          const row = (k + 1 + i) * n + k + 1;
          for (let j = 0; j < m; j++) {
            s += a[row + j] * x[j] - b[row + j] * y[j];
            t += a[row + j] * y[j] + b[row + j] * x[j];
          }
          p[i] = beta * s;
          q[i] = beta * t;
          along += x[i] * p[i] + y[i] * q[i];
        }
        for (let i = 0; i < m; i++) {
          p[i] -= 0.5 * beta * along * x[i];
          q[i] -= 0.5 * beta * along * y[i];
        }
        for (let i = 0; i < m; i++) {
          const row = (k + 1 + i) * n + k + 1;
          for (let j = 0; j < m; j++) {
            a[row + j] -= x[i] * p[j] + y[i] * q[j] + p[i] * x[j] + q[i] * y[j];
            b[row + j] -= y[i] * p[j] - x[i] * q[j] + q[i] * x[j] - p[i] * y[j];
          }
        }
        reflections.push({ k, beta, x, y });
      }
      turn.push(C.mul(turn[k], phase));
    }
    for (let i = 0; i < n; i++) d[i] = a[i * n + i];
    const z = new Float64Array(n * n);
    for (let i = 0; i < n; i++) z[i * n + i] = 1;
    const it = tridiagonalEigen(d, e, z);
    values = it.values;
    for (let k = 0; k < n; k++) {
      const v = it.vector(k);
      for (let i = 0; i < n; i++) {
        vectors.re[i * n + k] = turn[i][0] * v[i];
        vectors.im[i * n + k] = turn[i][1] * v[i];
      }
    }
    for (const { k, beta, x, y } of reflections.reverse()) {
      const [s, t] = [new Float64Array(n), new Float64Array(n)];
      for (let i = 0; i < x.length; i++) {
        const row = (k + 1 + i) * n;
        for (let j = 0; j < n; j++) {
          s[j] += x[i] * vectors.re[row + j] + y[i] * vectors.im[row + j];
          t[j] += x[i] * vectors.im[row + j] - y[i] * vectors.re[row + j];
        }
      }
      for (let i = 0; i < x.length; i++) {
        const row = (k + 1 + i) * n;
        for (let j = 0; j < n; j++) {
          vectors.re[row + j] -= beta * (x[i] * s[j] - y[i] * t[j]);
          vectors.im[row + j] -= beta * (x[i] * t[j] + y[i] * s[j]);
        }
      }
    }
  }
  // Each vector is turned until the first of its largest entries is real and positive. Sizes that differ by round-off count as equal.
  for (let k = 0; k < n; k++) {
    const size = (i) => Math.hypot(vectors.re[i * n + k], vectors.im[i * n + k]);
    let top = 0;
    for (let i = 0; i < n; i++) top = Math.max(top, size(i));
    let lead = 0;
    while (!(size(lead) > (1 - 1e-6) * top)) lead++;
    const [c, s] = [vectors.re[lead * n + k] / size(lead), -vectors.im[lead * n + k] / size(lead)];
    for (let q = k; q < n * n; q += n) {
      const [u, v] = [vectors.re[q], vectors.im[q]];
      vectors.re[q] = u * c - v * s;
      vectors.im[q] = u * s + v * c + 0;
    }
    vectors.im[lead * n + k] = 0;
  }
  return { values: Float64Array.from(values, (v) => v * most), vectors };
}

const matrix = Object.freeze({
  eigh: (H) => hermitianEigen(hermitian(H, "H")),
  evolve({ H, psi, t, hbar = 1 }) {
    const a = hermitian(H, "H");
    const { n } = a;
    const start = stateOf(psi, "psi", n);
    positive({ hbar });
    const { values, vectors: v } = hermitianEigen(a);
    const c = zeros(n); // how much of each eigenstate there is
    for (let i = 0; i < n; i++) {
      for (let k = 0; k < n; k++) {
        c.re[k] += v.re[i * n + k] * start.re[i] + v.im[i * n + k] * start.im[i];
        c.im[k] += v.re[i * n + k] * start.im[i] - v.im[i * n + k] * start.re[i];
      }
    }
    const at = (time) => {
      const out = zeros(n);
      for (let k = 0; k < n; k++) {
        const [x, y] = C.mul([c.re[k], c.im[k]], C.expi((-values[k] * time) / hbar));
        for (let i = 0; i < n; i++) {
          out.re[i] += v.re[i * n + k] * x - v.im[i * n + k] * y;
          out.im[i] += v.re[i * n + k] * y + v.im[i * n + k] * x;
        }
      }
      return out;
    };
    return typeof t === "number" ? at(t) : Array.from(t, at);
  },
  kron(A, B) {
    const [a, b] = [square(A, "A"), square(B, "B")];
    const n = a.n * b.n;
    const out = zeros(n * n);
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        const p = Math.floor(i / b.n) * a.n + Math.floor(j / b.n);
        const q = (i % b.n) * b.n + (j % b.n);
        out.re[i * n + j] = a.re[p] * b.re[q] - a.im[p] * b.im[q];
        out.im[i * n + j] = a.re[p] * b.im[q] + a.im[p] * b.re[q];
      }
    }
    return out;
  },
  // What other languages have of their own.
  multiply(A, B) {
    const a = square(A, "A");
    return multiply(a, square(B, "B", a.n));
  },
  dagger: (A) => dagger(square(A, "A")),
  sum(terms) {
    if (!terms.length) throw new RangeError("a sum needs at least one term");
    const { n } = square(terms[0][1], "a matrix");
    const out = zeros(n * n);
    for (const [factor, A] of terms) {
      const [a, [x, y]] = [square(A, "a matrix", n), cplx(factor)];
      for (let q = 0; q < n * n; q++) {
        out.re[q] += x * a.re[q] - y * a.im[q];
        out.im[q] += x * a.im[q] + y * a.re[q];
      }
    }
    return out;
  },
});

// --- density matrices ----------------------------------------------------------------------------------------------------------------
function outer({ re, im }) {
  const n = re.length;
  const out = zeros(n * n);
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      out.re[i * n + j] = re[i] * re[j] + im[i] * im[j];
      out.im[i * n + j] = im[i] * re[j] - re[i] * im[j];
    }
  }
  return out;
}
/** Where the states of the kept parts (rows) and of the others (columns) stand in the whole: `place(row) + there(column)`. */
function split(size, dims, keep) {
  const all = typeof dims === "number" ? [dims] : Array.from(dims);
  const kept = typeof keep === "number" ? [keep] : Array.from(keep);
  for (const d of all) positiveInt({ dims: d });
  const product = (list) => list.reduce((p, k) => p * all[k], 1);
  const states = product(all.map((_, k) => k));
  if (states !== size) throw new RangeError(`dims ${all} make ${states} states, not ${size}`);
  if (!kept.length || new Set(kept).size !== kept.length || !kept.every((k) => Number.isInteger(k) && k >= 0 && k < all.length)) {
    throw new RangeError(`keep must name parts from 0 to ${all.length - 1}, each once, got ${kept}`);
  }
  const step = all.map((_, k) => all.slice(k + 1).reduce((p, d) => p * d, 1));
  const places = (parts) => {
    let out = [0];
    for (const k of parts) out = out.flatMap((at) => Array.from({ length: all[k] }, (_, i) => at + i * step[k]));
    return out;
  };
  return [places(kept), places(all.map((_, k) => k).filter((k) => !kept.includes(k)))];
}
/** A density matrix over its trace, which must be above zero. */
function withUnitTrace(value) {
  const { n, re, im } = hermitian(value, "rho");
  let total = 0;
  for (let i = 0; i < n; i++) total += re[i * n + i];
  if (!(total > 0)) throw new RangeError("rho must have a positive trace");
  return { n, ...scaled({ re, im }, 1 / total) };
}

const density = Object.freeze({
  pure: (psi) => outer(stateOf(psi)),
  reduce(psi, { dims, keep }) {
    const v = stateOf(psi);
    const [rows, others] = split(v.re.length, dims, keep);
    const n = rows.length;
    const out = zeros(n * n);
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        for (const o of others) {
          const [p, q] = [rows[i] + o, rows[j] + o];
          out.re[i * n + j] += v.re[p] * v.re[q] + v.im[p] * v.im[q];
          out.im[i * n + j] += v.im[p] * v.re[q] - v.re[p] * v.im[q];
        }
      }
    }
    return out;
  },
  partialTrace(rho, { dims, keep }) {
    const a = square(rho, "rho");
    const [rows, others] = split(a.n, dims, keep);
    const n = rows.length;
    const out = zeros(n * n);
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        for (const o of others) {
          const q = (rows[i] + o) * a.n + rows[j] + o;
          out.re[i * n + j] += a.re[q];
          out.im[i * n + j] += a.im[q];
        }
      }
    }
    return out;
  },
  /** Of a matrix `rho`, or of a state. */
  expect(rho, A) {
    const { n, re, im } = square(A, "A");
    const v = finite(rho, "rho");
    let [x, y] = [0, 0];
    if (v.re.length === n && n > 1) {
      stateOf(v, "rho", n);
      for (let i = 0; i < n; i++) {
        for (let j = 0; j < n; j++) {
          const [p, q] = [v.re[i] * v.re[j] + v.im[i] * v.im[j], v.re[i] * v.im[j] - v.im[i] * v.re[j]]; // conj(ψ_i) ψ_j
          x += re[i * n + j] * p - im[i * n + j] * q;
          y += re[i * n + j] * q + im[i * n + j] * p;
        }
      }
      return { re: x, im: y };
    }
    const r = square(v, "rho", n);
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        const [p, q] = [i * n + j, j * n + i];
        x += r.re[p] * re[q] - r.im[p] * im[q];
        y += r.re[p] * im[q] + r.im[p] * re[q];
      }
    }
    return { re: x, im: y };
  },
  purity: (rho) => sizeOf(withUnitTrace(rho)),
  entropy(rho, { base = 2 } = {}) {
    if (!(base > 0 && base !== 1)) throw new RangeError(`base must be positive and not 1, got ${base}`);
    let sum = 0;
    for (const p of hermitianEigen(withUnitTrace(rho)).values) if (p > 0) sum += p * Math.log(p);
    return Math.abs(sum) / Math.log(base);
  },
  concurrence(psi) {
    const { re, im } = stateOf(psi, "psi", 4);
    const at = (k) => [re[k], im[k]];
    return (2 * Math.sqrt(C.abs2(C.sub(C.mul(at(0), at(3)), C.mul(at(1), at(2)))))) / sizeOf({ re, im });
  },
});

// --- loss, heat and single runs ------------------------------------------------------------------------------------------------------
const REACH = 3; // the largest norm of a step's exponent: far enough to be quick, short enough that no digits cancel
const SLOW = 1e-10; // the rate, over the fastest, that tells what stays from what goes
const LESS = [0.05, 0.005, 0.0005]; // three smaller ε, a tenth of each other, to count the steady states by, as shares of the first

/** The entries of a matrix that are not zero, row by row: `{n, start, at, re, im}`. */
function sparse({ n, re, im }) {
  const start = new Int32Array(n + 1);
  const [at, x, y] = [[], [], []];
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      const q = i * n + j;
      if (re[q] === 0 && im[q] === 0) continue;
      at.push(j);
      x.push(re[q]);
      y.push(im[q]);
    }
    start[i + 1] = at.length;
  }
  return { n, start, at: Int32Array.from(at), re: Float64Array.from(x), im: Float64Array.from(y) };
}
/** Adds S·v to `out`, for a `v` with so many columns. */
function addLeft(S, v, out, columns) {
  for (let i = 0; i < S.n; i++) {
    for (let e = S.start[i]; e < S.start[i + 1]; e++) {
      const [x, y] = [S.re[e], S.im[e]];
      let from = S.at[e] * columns;
      for (let to = i * columns; to < (i + 1) * columns; to++, from++) {
        out.re[to] += x * v.re[from] - y * v.im[from];
        out.im[to] += x * v.im[from] + y * v.re[from];
      }
    }
  }
}
/** Adds v·S† to `out`, both square. */
function addRight(S, v, out) {
  const { n } = S;
  for (let i = 0; i < n * n; i += n) {
    for (let j = 0; j < n; j++) {
      let [s, t] = [0, 0];
      for (let e = S.start[j]; e < S.start[j + 1]; e++) {
        const from = i + S.at[e];
        s += v.re[from] * S.re[e] + v.im[from] * S.im[e];
        t += v.im[from] * S.re[e] - v.re[from] * S.im[e];
      }
      out.re[i + j] += s;
      out.im[i + j] += t;
    }
  }
}

/** dρ/dt = Gρ + ρG† + Σ LρL†, with G = −iH/ħ − ½ΣL†L. */
class Generator {
  constructor(H, jumps, hbar) {
    positive({ hbar });
    const { n, re, im } = hermitian(H, "H");
    const each = Array.from(jumps, (L) => square(L, "each jump", n));
    const loss = zeros(n * n);
    for (const L of each) {
      const K = multiply({ n, ...dagger(L) }, L);
      for (let q = 0; q < n * n; q++) {
        loss.re[q] += K.re[q];
        loss.im[q] += K.im[q];
      }
    }
    let [low, high] = [Infinity, -Infinity];
    for (let i = 0; i < n; i++) {
      low = Math.min(low, re[i * n + i]);
      high = Math.max(high, re[i * n + i]);
    }
    // Taking the middle out of H changes no density matrix, and shortens the series.
    for (let i = 0; i < n; i++) re[i * n + i] -= (low + high) / 2;
    this.n = n;
    this.shift = (low + high) / 2 / hbar;
    this.size = widest({ n, re, im }) / hbar + widest({ n, ...loss }) / 2;
    if (!Number.isFinite(this.size)) throw new RangeError("H and the jumps are too large");
    this.G = sparse({ n, re: im.map((v, q) => v / hbar - loss.re[q] / 2), im: re.map((v, q) => -v / hbar - loss.im[q] / 2) });
    this.jumps = each.map(sparse);
  }
  apply(rho) {
    const { n, G, jumps } = this;
    const out = zeros(n * n);
    addLeft(G, rho, out, n);
    addRight(G, rho, out);
    for (const L of jumps) {
      const half = zeros(n * n);
      addLeft(L, rho, half, n);
      addRight(L, half, out);
    }
    return out;
  }
  start(rho) {
    const v = finite(rho, "rho");
    return v.re.length === this.n && this.n > 1 ? outer(stateOf(v, "rho")) : square(v, "rho", this.n);
  }
  flow(rho, t) {
    return along((v) => this.apply(v), 2 * this.size, rho, t);
  }
}
/** The terms (t·act)^k v / k! until they no longer count, and their sum. */
function series(act, v, t) {
  const total = { re: Float64Array.from(v.re), im: Float64Array.from(v.im) };
  const terms = [v];
  let [size, small] = [0, 0];
  while (small < 2) { // one term may vanish and the next not
    const next = act(terms[terms.length - 1]);
    const by = t / terms.length;
    for (let q = 0; q < total.re.length; q++) {
      total.re[q] += next.re[q] *= by;
      total.im[q] += next.im[q] *= by;
    }
    terms.push(next);
    size = Math.max(size, largest(total));
    small = largest(next) <= 1e-17 * size ? small + 1 : 0;
  }
  return { terms, total };
}

/** Solves with a real matrix given by its columns, `[[row, value], …]` each. Its rows are put in an order that keeps it narrow first. */
class Narrow {
  constructor(columns) {
    const n = columns.length;
    const near = Array.from({ length: n }, () => new Set());
    columns.forEach((column, c) => {
      for (const [r] of column) {
        near[r].add(c);
        near[c].add(r);
      }
    });
    // After Cuthill and McKee: outwards from a place at the edge, those with few neighbours first.
    const place = new Int32Array(n).fill(-1);
    const order = [];
    const few = (a, b) => near[a].size - near[b].size;
    for (const first of Array.from({ length: n }, (_, i) => i).sort(few)) {
      if (place[first] >= 0) continue;
      place[first] = order.length;
      order.push(first);
      for (let k = place[first]; k < order.length; k++) {
        for (const to of [...near[order[k]]].sort(few)) {
          if (place[to] >= 0) continue;
          place[to] = order.length;
          order.push(to);
        }
      }
    }
    let [below, above] = [0, 0];
    columns.forEach((column, c) => {
      for (const [r] of column) {
        below = Math.max(below, place[r] - place[c]);
        above = Math.max(above, place[c] - place[r]);
      }
    });
    const reach = Math.min(above + below, n - 1); // exchanging rows widens it
    const width = Math.min(below + reach + 1, n);
    const row = (r) => (width === n ? r * n : r * width - r + below); // where column 0 of a row would be
    const a = new Float64Array(n * width);
    columns.forEach((column, c) => {
      for (const [r, v] of column) a[row(place[r]) + place[c]] += v;
    });
    const swaps = new Int32Array(n);
    for (let k = 0; k < n; k++) {
      const [last, end] = [Math.min(k + below, n - 1), Math.min(k + reach, n - 1)];
      let p = k;
      for (let r = k + 1; r <= last; r++) if (Math.abs(a[row(r) + k]) > Math.abs(a[row(p) + k])) p = r;
      swaps[k] = p;
      const top = row(k);
      if (p !== k) for (let c = k; c <= end; c++) [a[top + c], a[row(p) + c]] = [a[row(p) + c], a[top + c]];
      for (let r = k + 1; r <= last; r++) {
        const at = row(r);
        if (a[at + k] === 0) continue;
        const f = (a[at + k] /= a[top + k]);
        for (let c = k + 1; c <= end; c++) a[at + c] -= f * a[top + c];
      }
    }
    Object.assign(this, { n, a, row, below, reach, swaps, place });
  }
  /** ln|det| */
  size() {
    const { n, a, row } = this;
    let sum = 0;
    for (let k = 0; k < n; k++) sum += Math.log(Math.abs(a[row(k) + k]));
    return sum;
  }
  solve(b) {
    const { n, a, row, below, reach, swaps, place } = this;
    const x = new Float64Array(n);
    for (let i = 0; i < n; i++) x[place[i]] = b[i];
    for (let k = 0; k < n; k++) {
      const p = swaps[k];
      if (p !== k) [x[k], x[p]] = [x[p], x[k]];
      for (let r = k + 1; r <= Math.min(k + below, n - 1); r++) x[r] -= a[row(r) + k] * x[k];
    }
    for (let k = n - 1; k >= 0; k--) {
      for (let c = k + 1; c <= Math.min(k + reach, n - 1); c++) x[k] -= a[row(k) + c] * x[c];
      x[k] /= a[row(k) + k];
    }
    return Float64Array.from({ length: n }, (_, i) => x[place[i]]);
  }
}

/** The columns of ε − 𝓛 for a Hermitian ρ written as the real matrix Re ρ + Im ρ. */
function realColumns({ n, G, jumps }, eps) {
  const turned = ({ start, at, re, im }) => { // by columns: [row, re, im]
    const out = Array.from({ length: n }, () => []);
    for (let i = 0; i < n; i++) for (let e = start[i]; e < start[i + 1]; e++) out[at[e]].push([i, re[e], im[e]]);
    return out;
  };
  const [drift, kicks] = [turned(G), jumps.map(turned)];
  const sum = new Float64Array(n * n);
  const columns = [];
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      const touched = new Set();
      const add = (q, x, y) => {
        touched.add(q);
        sum[q] -= x + y;
      };
      for (const [a, b, z] of i === j ? [[i, i, [1, 0]]] : [[i, j, [0.5, 0.5]], [j, i, [0.5, -0.5]]]) {
        for (const [r, x, y] of drift[a]) add(r * n + b, ...C.mul(z, [x, y]));
        for (const [c, x, y] of drift[b]) add(a * n + c, ...C.mul(z, [x, -y]));
        for (const L of kicks) {
          for (const [r, x, y] of L[a]) {
            const half = C.mul(z, [x, y]);
            for (const [c, u, v] of L[b]) add(r * n + c, ...C.mul(half, [u, -v]));
          }
        }
      }
      const q = i * n + j;
      add(q, -eps, 0);
      columns.push(Array.from(touched, (r) => [r, sum[r]]));
      for (const r of touched) sum[r] = 0;
    }
  }
  return columns;
}

function drawn(random) {
  const v = random();
  if (!(v >= 0 && v < 1)) throw new RangeError(`random must give numbers from 0 up to but not 1, got ${v}`);
  return v;
}

/** `size` real numbers, or none of them, which are zeros. */
function listed(value, name, size) {
  if (value === undefined || value === null) return new Float64Array(size);
  const out = Float64Array.from(typeof value === "number" ? [value] : value);
  if (out.length !== size) throw new RangeError(`${name} must hold ${size} numbers, got ${out.length}`);
  if (!out.every(Number.isFinite)) throw new RangeError(`${name} must hold finite numbers`);
  return out;
}
/** Σ (x + iy)·A over parts [x, y, A], for matrices of n rows. */
function gather(n, parts) {
  const out = { n, ...zeros(n * n) };
  for (const [x, y, A] of parts) {
    for (let q = 0; q < n * n; q++) {
      out.re[q] += x * A.re[q] - y * A.im[q];
      out.im[q] += x * A.im[q] + y * A.re[q];
    }
  }
  return out;
}
function widest({ n, re, im }) {
  let most = 0;
  for (let i = 0; i < n; i++) {
    let sum = 0;
    for (let j = 0; j < n; j++) sum += Math.hypot(re[i * n + j], im[i * n + j]);
    most = Math.max(most, sum);
  }
  return most;
}
/** e^{t·act} on v, in steps short enough for the series. `size` is a bound on the norm of `act`. */
function along(act, size, v, t) {
  const steps = Math.ceil((size * Math.abs(t)) / REACH);
  for (let k = 0; k < steps; k++) v = series(act, v, t / steps).total;
  return v;
}

/**
 * dρ = 𝓛ρ dt + Σ√η (Lρ + ρL† − ⟨L + L†⟩ρ) dW, with the record √η⟨L + L†⟩ + dW/dt averaged over each step.
 *
 * Without the last term it is linear in ρ: dρ = 𝓛ρ dt + Σ 𝓑ρ dY with 𝓑ρ = √η(Lρ + ρL†). For one step that gives e^(D dt/2) e^(𝓑Y) e^(D dt/2)
 * with D = 𝓛 − ½Σ𝓑², and each of the three keeps a density matrix positive and a pure state pure where nothing is missed.
 *
 * The middle c = tr L/n of a jump tells nothing: L − c with iħ(c*L − cL†)/2 more in H moves the same states, and adds 2√η Re c to the record. So
 * it is taken out first, or the likelihoods would cancel only after the digits are gone.
 */
class Monitor {
  #n;
  #apart; // what the middles add to the record
  #G;
  #kicks;
  #missed;
  #drives;
  #turn;
  #size;
  #seen;
  #mean;
  #push;
  #joint;
  constructor({ H, jumps, dt, efficiency = 1, drives = [], hbar = 1 }) {
    positive({ dt });
    const { n } = new Generator(H, jumps, hbar);
    const given = Array.from(jumps, (L) => square(L, "each jump", n));
    const middles = given.map(({ re, im }) => [re, im].map((v) => v.reduce((s, x, q) => (q % (n + 1) ? s : s + x / n), 0)));
    const each = given.map(({ re, im }, k) => {
      const [out, [a, b]] = [{ n, re: Float64Array.from(re), im: Float64Array.from(im) }, middles[k]];
      for (let q = 0; q < n * n; q += n + 1) [out.re[q], out.im[q]] = [out.re[q] - a, out.im[q] - b];
      return out;
    });
    const turning = each.flatMap((L, k) => {
      const [a, b] = middles[k].map((v) => (hbar / 2) * v);
      return [[b, a, L], [b, -a, { n, ...dagger(L) }]]; // i(c*L − cL†)ħ/2
    });
    const gen = new Generator(gather(n, [[1, 0, hermitian(H, "H")], ...turning]), each, hbar);
    const eta = typeof efficiency === "number" ? new Float64Array(each.length).fill(efficiency) : listed(efficiency, "efficiency", each.length);
    if (!eta.every((v) => v >= 0 && v <= 1)) throw new RangeError(`efficiency must lie in [0, 1], got ${efficiency}`);
    const flip = (A) => ({ n, ...dagger(A) });
    const times = (...all) => all.reduce((A, B) => ({ n, ...multiply(A, B) }));
    const whole = { n, ...zeros(n * n) }; // the generator's G in full
    for (let i = 0; i < n; i++) {
      for (let e = gen.G.start[i]; e < gen.G.start[i + 1]; e++) {
        whole.re[i * n + gen.G.at[e]] = gen.G.re[e];
        whole.im[i * n + gen.G.at[e]] = gen.G.im[e];
      }
    }
    const kicks = each.map((L, k) => gather(n, [[Math.sqrt(eta[k]), 0, L]])); // √η L
    const squares = kicks.map((K) => times(K, K));
    const pushes = Array.from(drives, (F) => gather(n, [[0, -1 / hbar, hermitian(F, "each drive", n)]]));
    this.dt = dt;
    this.#n = n;
    this.#apart = middles.map(([a], k) => 2 * Math.sqrt(eta[k]) * a);
    this.#G = sparse(gather(n, [[1, 0, whole], ...squares.map((S) => [-0.5, 0, S])]));
    this.#kicks = kicks.map((K, k) => ({ on: eta[k] > 0, op: sparse(K), size: widest(K) }));
    this.#missed = each.flatMap((L, k) => (eta[k] < 1 ? [sparse(gather(n, [[Math.sqrt(1 - eta[k]), 0, L]]))] : []));
    this.#drives = pushes.map((F) => ({ op: sparse(F), size: widest(F) }));
    this.#size = gen.size + squares.reduce((s, S) => s + widest(S) / 2, 0);
    this.#turn = C.expi(-gen.shift * dt);
    // What the record of a step is on average, ⟨mean + Σu·push⟩, and how the records of the channels vary together beside the noise.
    const seen = kicks.map((K) => gather(n, [[1, 0, K], [1, 0, flip(K)]]));
    this.#seen = seen.map(sparse);
    this.#mean = seen.map((c) => sparse(gather(n, [[1, 0, c], [dt / 2, 0, times(flip(whole), c)], [dt / 2, 0, times(c, whole)], ...each.map((L) => [dt / 2, 0, times(flip(L), c, L)])])));
    this.#push = seen.map((c) => pushes.map((F) => sparse(gather(n, [[dt / 2, 0, times(c, F)], [-dt / 2, 0, times(F, c)]]))));
    this.#joint = seen.map((c, j) => seen.map((d, k) => sparse(gather(n, [[c, kicks[k]], [d, kicks[j]]].flatMap(([a, K]) => [[0.5, 0, times(a, K)], [0.5, 0, times(flip(K), a)]])))));
  }
  /** A state stays one where all is seen. */
  #begin(rho) {
    const n = this.#n;
    const v = finite(rho, "rho");
    if (v.re.length === n && n > 1 && !this.#missed.length) return scaled(stateOf(v, "rho"), 1 / Math.sqrt(sizeOf(v)));
    const { re, im } = v.re.length === n && n > 1 ? outer(stateOf(v, "rho")) : square(v, "rho", n);
    return this.#whole({ re, im }, "rho must have a positive trace");
  }
  #whole(v, problem) {
    let total = 0;
    if (v.re.length === this.#n && this.#n > 1) total = Math.sqrt(sizeOf(v));
    else for (let q = 0; q < v.re.length; q += this.#n + 1) total += v.re[q];
    if (!(total > 0 && Number.isFinite(total))) throw new RangeError(problem);
    return scaled(v, 1 / total);
  }
  /** e^{t·act} on a state, made whole after every short piece: the state may stay near 1 where its likelihood leaves the range of numbers. */
  #along(act, size, v, t) {
    const steps = Math.ceil((size * Math.abs(t)) / REACH);
    if (!(steps <= 1e6)) throw new RangeError("the step is too long for what is measured or driven");
    for (let k = 0; k < steps; k++) v = this.#whole(series(act, v, t / steps).total, "this record cannot come from this state");
    return v;
  }
  #after(rho, record, drive) {
    const n = this.#n;
    const pure = rho.re.length === n && n > 1;
    let size = this.#size;
    const ways = [this.#G];
    this.#drives.forEach(({ op, size: w }, k) => {
      if (drive[k] === 0) return;
      ways.push({ ...op, ...scaled(op, drive[k]) });
      size += Math.abs(drive[k]) * w;
    });
    const act = (ops, missed) => (v) => {
      const out = zeros(v.re.length);
      for (const A of ops) {
        addLeft(A, v, out, pure ? 1 : n);
        if (!pure) addRight(A, v, out);
      }
      for (const L of missed) {
        const half = zeros(n * n);
        addLeft(L, v, half, n);
        addRight(L, half, out);
      }
      return out;
    };
    const half = (v) => this.#along(act(ways, this.#missed), 2 * size, v, this.dt / 2);
    rho = half(rho);
    const kicks = this.#kicks.map(({ on, op, size: w }, k) => ({ on, op, w, y: record[k] * this.dt })).filter(({ on }) => on);
    // There and back, so that the order of the channels makes no first-order difference.
    const there = kicks.slice(0, -1).map((k) => ({ ...k, y: k.y / 2 }));
    for (const { op, w, y } of [...there, ...kicks.slice(-1), ...there.toReversed()]) rho = this.#along(act([op], []), 2 * w, rho, y);
    rho = half(rho);
    if (!pure) return rho;
    const [c, s] = this.#turn;
    return { re: rho.re.map((v, i) => v * c - rho.im[i] * s), im: rho.im.map((v, i) => v * c + rho.re[i] * s) };
  }
  /** The state after a step in which the detectors gave this record. */
  follow(rho, { record, drive }) {
    if (record === undefined) throw new RangeError("follow needs a record");
    return this.#after(this.#begin(rho), listed(record, "record", this.#kicks.length).map((r, k) => r - this.#apart[k]), listed(drive, "drive", this.#drives.length));
  }
  /** The record that these normal numbers make, and the state after it. */
  step(rho, { noise, drive }) {
    if (noise === undefined) throw new RangeError("step needs noise");
    const count = this.#kicks.length;
    const { dt } = this;
    const xi = listed(noise, "noise", count).map((v, k) => (this.#kicks[k].on ? v : 0));
    const u = listed(drive, "drive", this.#drives.length);
    const at = this.#begin(rho);
    const n = this.#n;
    const pure = at.re.length === n && n > 1;
    const of = (A) => { // Re tr(ρA)
      let sum = 0;
      for (let i = 0; i < n; i++) {
        for (let e = A.start[i]; e < A.start[i + 1]; e++) {
          const j = A.at[e];
          const [x, y] = pure
            ? [at.re[j] * at.re[i] + at.im[j] * at.im[i], at.im[j] * at.re[i] - at.re[j] * at.im[i]]
            : [at.re[j * n + i], at.im[j * n + i]];
          sum += x * A.re[e] - y * A.im[e];
        }
      }
      return sum;
    };
    const now = this.#seen.map(of);
    const record = Float64Array.from({ length: count }, (_, j) => {
      if (!this.#kicks[j].on) return 0;
      let mean = of(this.#mean[j]);
      this.#push[j].forEach((P, k) => (mean += u[k] ? u[k] * of(P) : 0));
      let more = 0;
      for (let k = 0; k < count; k++) if (xi[k]) more += (of(this.#joint[j][k]) - now[j] * now[k]) * xi[k];
      return mean + (xi[j] + (dt / 2) * more) / Math.sqrt(dt);
    });
    return { state: this.#after(at, record, u), record: record.map((r, k) => r + this.#apart[k]) };
  }
}

const lindblad = Object.freeze({
  evolve({ H, jumps, rho, times, hbar = 1 }) {
    const gen = new Generator(H, jumps, hbar);
    let [now, at] = [0, gen.start(rho)];
    return Array.from(timesOf(times), (t) => {
      at = gen.flow(at, t - now);
      now = t;
      return { re: at.re.slice(), im: at.im.slice() };
    });
  },
  stepper({ H, jumps, dt, hbar = 1 }) {
    positive({ dt });
    const gen = new Generator(H, jumps, hbar);
    return Object.freeze({
      dt,
      step(rho, steps = 1) {
        if (!(Number.isInteger(steps) && steps >= 0)) throw new RangeError(`steps must be a whole number from 0, got ${steps}`);
        const { re, im } = gen.flow(gen.start(rho), dt * steps);
        return { re, im };
      },
    });
  },
  /**
   * ε(ε − 𝓛)⁻¹ρ is the mean of ρ(t) over a very long time. It is taken of two starts, which must come to the same. Two starts can be alike in
   * just what a system keeps, so the steady states are counted too: each makes det(ε − 𝓛) smaller in step with ε. What fades, at a rate λ, adds
   * ln(λ + ε) to ln det, which is nearly straight in ε. Three ε a tenth of each other take that out, however many slow rates there are.
   */
  steady({ H, jumps, hbar = 1 }) {
    const gen = new Generator(H, jumps, hbar);
    const { n } = gen;
    if (n === 1) return { re: Float64Array.of(1), im: Float64Array.of(0) };
    const refuse = () => { throw new RangeError("there is more than one steady state"); };
    if (gen.size === 0) refuse();
    // A mixture with shares √1, √2, …, and a pure state with even shares and uneven phases. No set of the n states but all of them has the same
    // chance in both: the largest prime p up to n is over n/2, so √p comes in once and nothing cancels it.
    let a = new Float64Array(n * n);
    for (let i = 0; i < n; i++) a[i * n + i] = Math.sqrt(i + 1);
    const wave = zeros(n);
    for (let i = 0; i < n; i++) [wave.re[i], wave.im[i]] = C.expi(i * i);
    const pair = outer(wave);
    let b = pair.re.map((v, q) => v + pair.im[q]);
    const eps = SLOW * 2 * gen.size;
    const inverse = new Narrow(realColumns(gen, eps));
    const next = (x) => {
      const y = inverse.solve(x);
      let total = 0;
      for (let i = 0; i < n; i++) total += y[i * n + i];
      return y.map((v) => v / total);
    };
    let apart = Infinity;
    for (let k = 0; k < 20 && !(apart < 1e-13); k++) {
      [a, b] = [next(a), next(b)];
      apart = a.reduce((most, v, q) => Math.max(most, Math.abs(v - b[q])), 0);
    }
    if (!(apart < 1e-9)) refuse();
    const [p, q, r] = LESS.map((share) => new Narrow(realColumns(gen, share * eps)).size());
    if (!((10 * (q - r) - (p - q)) / (9 * Math.LN10) < 1.9)) refuse();
    const out = zeros(n * n);
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        out.re[i * n + j] = (a[i * n + j] + a[j * n + i]) / 2;
        out.im[i * n + j] = (a[i * n + j] - a[j * n + i]) / 2;
      }
    }
    return out;
  },
  trajectory({ H, jumps, psi, times, random, hbar = 1 }) {
    const gen = new Generator(H, jumps, hbar);
    const { n } = gen;
    const at0 = stateOf(psi, "psi", n);
    let [now, at] = [0, scaled(at0, 1 / Math.sqrt(sizeOf(at0)))];
    const [states, clicks] = [[], []];
    const drift = (v) => {
      const out = zeros(n);
      addLeft(gen.G, v, out, 1);
      return out;
    };
    let least = drawn(random); // the next click comes when the chance that there was none falls to this
    for (const t of timesOf(times)) {
      while (now < t) {
        const step = gen.size > 0 ? Math.min(t - now, REACH / gen.size) : t - now;
        const { terms } = series(drift, at, step);
        const part = (s) => {
          const out = zeros(n);
          for (let k = terms.length - 1; k >= 0; k--) {
            for (let i = 0; i < n; i++) {
              out.re[i] = out.re[i] * s + terms[k].re[i];
              out.im[i] = out.im[i] * s + terms[k].im[i];
            }
          }
          return out;
        };
        const end = part(1);
        if (sizeOf(end) <= least) {
          let [lo, hi] = [0, 1];
          for (let mid = 0.5; lo < mid && mid < hi; mid = (lo + hi) / 2) {
            if (sizeOf(part(mid)) > least) lo = mid;
            else hi = mid;
          }
          const last = part(hi);
          const after = gen.jumps.map((L) => {
            const out = zeros(n);
            addLeft(L, last, out, 1);
            return out;
          });
          let total = 0;
          const sums = after.map((v) => (total += sizeOf(v)));
          if (total > 0) { // or it was round-off that made the norm fall
            const pick = drawn(random) * total;
            const which = Math.max(sums.findIndex((s) => s > pick), 0);
            at = scaled(after[which], 1 / Math.sqrt(sizeOf(after[which])));
            now += hi * step;
            clicks.push({ t: now, jump: which });
            least = drawn(random);
            continue;
          }
        }
        // With 0 drawn no click ever comes, and the norm would fall until nothing is left of it.
        at = least === 0 ? scaled(end, 1 / Math.sqrt(sizeOf(end))) : end;
        now = step === t - now ? t : now + step;
      }
      const [c, s] = C.scale(C.expi(-gen.shift * t), 1 / Math.sqrt(sizeOf(at)));
      states.push({ re: at.re.map((v, i) => v * c - at.im[i] * s), im: at.im.map((v, i) => v * c + at.re[i] * s) });
    }
    return { states, clicks };
  },
  monitor: (opts) => new Monitor(opts),
});

// --- an oscillator that is watched and steered ---------------------------------------------------------------------------------------
function numberFrom(name, v, least = -Infinity) {
  if (!(typeof v === "number" && Number.isFinite(v) && v >= least)) throw new RangeError(`${name} must be a finite number${least === -Infinity ? "" : ` from ${least}`}, got ${v}`);
  return v;
}
/** a − sin a, without the loss of digits where a is small. */
function lessSine(a) {
  if (Math.abs(a) > 0.5) return a - Math.sin(a);
  let term = a ** 3 / 6;
  let total = term;
  for (let k = 4; Math.abs(term) > 1e-17 * Math.abs(total); k += 2) total += term *= (-a * a) / (k * (k + 1));
  return total;
}

/**
 * Its state is Gaussian: the means `x` and `p`, the variances `xx` and `pp`, and the covariance `xp`. The measurement is the jump √strength·x: it
 * kicks p by ħ²·strength a unit of time, and its record is x with white noise of density 1/(4·efficiency·strength). `heating` kicks p as so much
 * more strength would, and nobody sees it.
 */
class WatchedOscillator {
  constructor({ strength, efficiency = 1, heating = 0, omega = 1, m = 1, hbar = 1 }) {
    positive({ strength, omega, m, hbar });
    if (!(efficiency > 0 && efficiency <= 1)) throw new RangeError(`efficiency must lie in (0, 1], got ${efficiency}`);
    Object.assign(this, { strength, efficiency, heating: numberFrom("heating", heating, 0), omega, m, hbar });
    const [kick, seen, spring] = [this._kick, this._seen, m * omega ** 2];
    // Where the filter settles: 4ηk·xp² + 2mω²·xp = ħ²(k + heating), written so that it keeps its digits when little is seen.
    const xp = kick / (spring + Math.sqrt(spring ** 2 + seen * kick));
    const xx = Math.sqrt((2 * xp) / (seen * m));
    this.variances = { xx, pp: m * xx * (spring + seen * xp), xp };
    this.purity = Math.sqrt((efficiency * strength) / (strength + heating));
    this.floor = spring * xx + (seen * xx * xp) / 2 + omega * xp;
  }
  get _kick() { return this.hbar ** 2 * (this.strength + this.heating); }
  get _seen() { return 4 * this.efficiency * this.strength; }
  thermal(nbar = 0) {
    const n = numberFrom("nbar", nbar, 0) + 0.5;
    return { x: 0, p: 0, xx: (n * this.hbar) / (this.m * this.omega), pp: n * this.hbar * this.m * this.omega, xp: 0 };
  }
  energy(state) {
    const [x, p, xx, pp] = this._read(state);
    return (p * p + pp) / (2 * this.m) + (this.m * this.omega ** 2 * (x * x + xx)) / 2;
  }
  stepper({ dt }) { return new WatchedStepper(this, dt); }
  control({ gain, stiffness = null }) { return new Control(this, gain, stiffness); }
  _read(state) {
    const [x, p, xx, pp, xp] = ["x", "p", "xx", "pp", "xp"].map((k) => numberFrom(k, state[k]));
    if (!(xx > 0 && pp > 0 && xx * pp - xp * xp >= (this.hbar ** 2 / 4) * (1 - 1e-9))) throw new RangeError("no state has these variances: xx·pp − xp² must be at least ħ²/4");
    return [x, p, xx, pp, xp];
  }
}
/** Steps of dt, each with a force that holds still. The record is the mean of a step, and the state is what follows from the records so far. */
class WatchedStepper {
  constructor(atom, dt) {
    positive({ dt });
    this.dt = dt;
    this._atom = atom;
    const { omega: w, m } = atom;
    const a = w * dt;
    const [c, s, v] = [Math.cos(a), Math.sin(a), 2 * Math.sin(a / 2) ** 2]; // v = 1 − cos
    this._move = [c, s / (m * w), -m * w * s, c];
    this._area = [s / w, v / (m * w * w)]; // ∫x dt over the step is this much of x and p at its start
    this._push = [v / (m * w * w), s / w, lessSine(a) / (m * w ** 3)]; // what one unit of force adds to x, p and the area
    // Kicks of p that come during the step, on x, p and the area.
    const [k, one, two] = [atom._kick / w, lessSine(a), lessSine(2 * a) / 4];
    this._stir = [(k * two) / (m * w) ** 2, k * (a - two), (k * s * s) / (2 * m * w), (k * v * v) / (2 * m * m * w ** 3), (k * (two - one)) / (m * w * w), (k * (2 * one - two)) / (m * w * w) ** 2];
  }
  /** The state after the step if nobody looked, the area, its variance, and how it goes together with x and p. */
  _ahead(state, force) {
    const [x, p, xx, pp, xp] = this._atom._read(state);
    numberFrom("force", force);
    const [a, b, c, d] = this._move;
    const [e, f] = this._area;
    const [qxx, qpp, qxp, qxy, qpy, qyy] = this._stir;
    const [fx, fp, fy] = this._push;
    const [ux, up] = [xx * e + xp * f, xp * e + pp * f];
    return {
      x: a * x + b * p + fx * force, p: c * x + d * p + fp * force, area: e * x + f * p + fy * force,
      xx: a * a * xx + 2 * a * b * xp + b * b * pp + qxx, pp: c * c * xx + 2 * c * d * xp + d * d * pp + qpp, xp: a * c * xx + (a * d + b * c) * xp + b * d * pp + qxp,
      vary: e * ux + f * up + qyy + this.dt / this._atom._seen, gx: a * ux + b * up + qxy, gp: c * ux + d * up + qpy,
    };
  }
  /** Once the area has turned out to be so far off what was expected. */
  _after({ x, p, xx, pp, xp, vary, gx, gp }, off) {
    return { x: x + (gx / vary) * off, p: p + (gp / vary) * off, xx: xx - (gx * gx) / vary, pp: pp - (gp * gp) / vary, xp: xp - (gx * gp) / vary };
  }
  follow(state, { record, force = 0 }) {
    const ahead = this._ahead(state, force);
    return this._after(ahead, numberFrom("record", record) * this.dt - ahead.area);
  }
  step(state, { noise, force = 0 }) {
    const ahead = this._ahead(state, force);
    const off = numberFrom("noise", noise) * Math.sqrt(ahead.vary);
    return { state: this._after(ahead, off), record: (ahead.area + off) / this.dt };
  }
}
/** The force −gain·p − m·stiffness·x at the expected place and momentum, and what it comes to in the long run. */
class Control {
  constructor(atom, gain, stiffness) {
    this.gain = numberFrom("gain", gain, 0);
    positive({ gain });
    const { omega: w, m, variances: { xx, pp: own, xp }, _seen: seen } = atom;
    this.stiffness = stiffness === null ? (w * gain * gain) / (Math.sqrt(4 * w * w + gain * gain) + 2 * w) : numberFrom("stiffness", stiffness);
    const pull = w * w + this.stiffness;
    if (!(pull > 0)) throw new RangeError("stiffness must be above −omega²");
    this._m = m;
    // How far the expected place and momentum still wander, stirred by the record's noise: 0 = As + sAᵀ + bbᵀ.
    const [bx, bp] = [seen * xx * xx, seen * xp * xp]; // b², and the product of the two is seen·xx·xp
    const pp = (bp + m * m * pull * bx) / (2 * gain);
    this.wander = { xx: (pp / m + (gain * m * bx) / 2 + seen * xx * xp) / (m * pull), pp, xp: (-m * bx) / 2 };
    this.spread = { xx: xx + this.wander.xx, pp: own + pp, xp: xp + this.wander.xp };
    this.energy = this.spread.pp / (2 * m) + (m * w * w * this.spread.xx) / 2;
  }
  force({ x, p }) { return -this.gain * numberFrom("p", p) - this._m * this.stiffness * numberFrom("x", x); }
}
const feedback = Object.freeze({
  oscillator: (opts) => new WatchedOscillator(opts),
  /** Stationary moments for feedback against the derivative of the filtered position. Only the detector noise drives the mode. */
  filteredMoments({ omega, gain, bandwidth, noise, m = 1 }) {
    positive({ omega, gain, bandwidth, m });
    if (![omega, gain, bandwidth, noise, m].every(Number.isFinite) || noise < 0) throw new RangeError("filteredMoments needs finite inputs and non-negative noise");
    const xx = scaledProduct([gain, noise, 0.5]);
    const zz = scaledProduct([bandwidth, noise, 0.5]);
    const vz = -scaledProduct([gain, bandwidth, noise, 0.5]);
    // Scale the sum ω² + γB before forming it. An energy can be representable
    // even when the corresponding variance rounds to zero.
    const scale = Math.max(omega, Math.sqrt(gain) * Math.sqrt(bandwidth));
    const a = (omega / scale) ** 2;
    const b = scaledProduct([gain, bandwidth], [scale, scale]);
    const base = [gain, noise, scale, scale];
    const vv = scaledProduct([...base, a + b, 0.5]);
    const inferred = scaledProduct([m, omega, omega, gain, noise, 0.5]);
    const potential = scaledProduct([m, omega, omega, gain, noise, 0.25]);
    const kinetic = scaledProduct([...base, m, a + b, 0.25]);
    const total = scaledProduct([...base, m, 2 * a + b, 0.25]);
    if (![xx, zz, vz, vv, inferred, total].every(Number.isFinite)) throw new RangeError("filteredMoments result is outside the finite range");
    return { xx, xv: 0, xz: 0, vv, vz, zz, potential, kinetic, total, inferred };
  },
});

// --- a flat quantum fluid -----------------------------------------------------------------------------------------------------------
const CORE = 1 / 0.8249 ** 2; // n = r²/(r² + CORE·ξ²) has the right slope in the middle of a vortex (Bradley and Anderson, PRX 2, 041001)
const THIN = 1e-3; // the least density, as a share of the usual one, that a smooth flow is worked out with

/** The waves of a grid. Every table of them is in the order that `forward` leaves them in: the second axis first, and both in bit-reversed order. */
class Sheet {
  constructor({ gx, gy, nx, ny, size }) {
    for (const n of [nx, ny]) if (n < 4 || (n & (n - 1)) !== 0) throw new RangeError(`fluid needs a power of two from 4 along each axis, got ${n}`);
    const [px, py] = (this.plans = [rowsPlan(nx), rowsPlan(ny)]);
    Object.assign(this, { nx, ny, size });
    const along = (g, { rev }) => Float64Array.from(rev, (f) => (f < g.n / 2 ? f : f - g.n) * g.dk);
    const back = ({ rev }, n) => Uint32Array.from(rev, (f) => rev[(n - f) % n]); // where the wave that runs the other way is
    const [ax, ay, bx, by] = [along(gx, px), along(gy, py), back(px, nx), back(py, ny)];
    for (const name of ["kx", "ky", "k2", "sx", "sy"]) this[name] = new Float64Array(size);
    this.other = new Uint32Array(size);
    for (let j = 0, q = 0; j < ny; j++) {
      for (let i = 0; i < nx; i++, q++) {
        this.kx[q] = ax[i];
        this.ky[q] = ay[j];
        this.k2[q] = ax[i] ** 2 + ay[j] ** 2;
        // A slope of the one wave that is its own opposite has no direction.
        this.sx[q] = px.rev[i] === nx / 2 ? 0 : ax[i];
        this.sy[q] = py.rev[j] === ny / 2 ? 0 : ay[j];
        this.other[q] = by[j] * nx + bx[i];
      }
    }
    this.spare = [];
  }
  room() {
    return this.spare.pop() ?? { re: new Float64Array(this.size), im: new Float64Array(this.size) };
  }
  /** Takes rooms that nobody needs any more, to give them out again. */
  done(...rooms) {
    this.spare.push(...rooms);
  }
  #turn(f, n, b) {
    const room = this.room();
    transpose(f.re, room.re, n, b);
    transpose(f.im, room.im, n, b);
    [f.re, room.re, f.im, room.im] = [room.re, f.re, room.im, f.im];
    this.done(room);
  }
  forward(f) {
    const { nx, ny, plans: [px, py] } = this;
    forwardRows(f.re, f.im, nx, ny, px);
    this.#turn(f, nx, ny);
    forwardRows(f.re, f.im, ny, nx, py);
    return f;
  }
  /** Back again. */
  inverse(f) {
    const { nx, ny, size, plans: [px, py] } = this;
    inverseRows(f.re, f.im, ny, nx, py);
    this.#turn(f, ny, nx);
    inverseRows(f.re, f.im, nx, ny, px);
    for (let q = 0; q < size; q++) {
      f.re[q] /= size;
      f.im[q] /= size;
    }
    return f;
  }
  /** Two real fields in one: a + ib. */
  pair(a, b) {
    const f = this.room();
    for (let q = 0; q < this.size; q++) [f.re[q], f.im[q]] = [a(q), b(q)];
    return f;
  }
  /** The slope of what has the waves `f`: along x with s = sx, along y with s = sy. */
  slope(f, s) {
    const out = this.room();
    for (let q = 0; q < this.size; q++) {
      out.re[q] = -s[q] * f.im[q];
      out.im[q] = s[q] * f.re[q];
    }
    return this.inverse(out);
  }
}
/** ln θ₁(π(x + iy)/wide) for a square lattice as a phase e^{i·arg}: once around at every place of the lattice, and 0 on it. */
function latticePhase(xs, ys, wide) {
  const terms = [0, 1, 2, 3, 4, 5, 6, 7].map((j) => ({ a: ((2 * j + 1) * PI) / wide, size: (j & 1 ? -1 : 1) * Math.exp(-PI * j * (j + 1)) }));
  const across = Array.from(xs, (x) => terms.map(({ a, size }) => [size * Math.sin(a * x), size * Math.cos(a * x)]));
  const up = Array.from(ys, (y) => terms.map(({ a }) => [Math.cosh(a * y), Math.sinh(a * y)]));
  return (i, j) => {
    let [re, im] = [0, 0];
    for (let t = 0; t < terms.length; t++) {
      re += across[i][t][0] * up[j][t][0];
      im += across[i][t][1] * up[j][t][1];
    }
    const r = Math.hypot(re, im);
    return r > 0 ? [re / r, im / r] : [0, 0];
  };
}
const middleOf = (g) => g.x[0] + g.length / 2;

/** `density` is the usual one, n₀, and the push of the atoms on each other is g|ψ|². */
/** J₀ and J₂, by their series, and by Hankel's from where that loses digits: good to about 1e-11. */
function besselEven(n, z) {
  if (z < 14) {
    let term = n === 0 ? 1 : (z * z) / 8;
    let sum = term;
    for (let j = 1; j < 48 && Math.abs(term) > 1e-18; j++) sum += term *= -(z * z) / (4 * j * (j + n));
    return sum;
  }
  let [p, q, term] = [1, 0, 1];
  for (let j = 1; j < 26 && Math.abs(term) > 1e-18; j++) {
    term *= (4 * n * n - (2 * j - 1) ** 2) / (8 * j * z);
    const part = (j >> 1) & 1 ? -term : term;
    if (j & 1) q += part;
    else p += part;
  }
  const at = z - (n * PI) / 2 - PI / 4;
  return Math.sqrt(2 / (PI * z)) * (p * Math.cos(at) - q * Math.sin(at));
}

class Gas {
  constructor({ grid, g = 1, density = 1, m = 1, hbar = 1 }) {
    if (!(grid instanceof Grid2D)) throw new RangeError("fluid needs a Grid2D");
    positive({ g, density, m, hbar });
    this._waves = new Sheet(grid);
    const mu = g * density;
    Object.assign(this, { grid, g, density, m, hbar, mu, healing: hbar / Math.sqrt(m * mu), speed: Math.sqrt(mu / m) });
    // In a step the shortest wave turns by its kinetic energy, and by up to 2·arctan(mu·dt/ħ) more by the push. Half a turn in all is too much.
    const turn = (hbar * PI * PI * (1 / grid.dx ** 2 + 1 / grid.dy ** 2)) / (2 * m);
    this.longestStep = bisect((dt) => turn * dt + 2 * Math.atan((mu * dt) / hbar) - PI, 0, PI / turn);
  }
  #field(name, f) {
    if (f.length !== this.grid.size) throw new RangeError(`${name} must have one value per grid point (${this.grid.size})`);
    return f;
  }
  #psi(psi) {
    const f = asComplex(psi);
    this.#field("psi", f.re);
    return f;
  }
  /** Of sound with the wavenumber k, after Bogoliubov. */
  frequency(k) {
    if (typeof k !== "number") return Float64Array.from(k, (v) => this.frequency(v));
    const free = (this.hbar * k) ** 2 / (2 * this.m);
    return Math.sqrt(free * (free + 2 * this.mu)) / this.hbar;
  }
  /** The amplitudes (u, −v) of a mode and the static structure factor at zero temperature. */
  bogoliubov(k) {
    if (typeof k !== "number") {
      const modes = Array.from(k, (q) => this.bogoliubov(Number(q)));
      return Object.fromEntries(["u", "v", "structure"].map((name) => [name, Float64Array.from(modes, (mode) => mode[name])]));
    }
    if (!(k > 0 && k < Infinity)) throw new RangeError(`bogoliubov needs wavenumbers above 0, got ${k}`);
    const x = k * (this.healing / 2);
    const y = Math.hypot(1, x);
    const structure = x / y;
    const scale = 2 * Math.sqrt(structure);
    // 1 − S = 1 / (y²(1 + S)), even for short waves where S rounds to 1.
    return { u: (1 + structure) / scale, v: 1 / scale / (1 + structure) / y / y, structure };
  }
  /** The rate beyond which a loop that looks every `time`, and holds its answer, feeds this wave: none from a quarter of a turn on. */
  fastestFading(k, time) {
    positive({ time });
    if (typeof k !== "number") return Float64Array.from(k, (v) => this.fastestFading(v, time));
    const w = this.frequency(k);
    const turn = w * time;
    if (!(turn > 0)) return 1 / time;
    return turn < PI / 2 ? (Math.cos(turn) * w * w * time) / (4 * Math.sin(turn / 2) ** 2) : 0;
  }
  /** ∫ħ²|∇ψ|²/2m + V|ψ|² + g(|ψ|² − n₀)²/2, which is zero for the fluid at rest. */
  energy(psi, { V = null } = {}) {
    const f = this.#psi(psi);
    const { _waves: w, g, density, grid: { size, dA } } = this;
    if (V) this.#field("V", V);
    let [rest, moving] = [0, 0];
    for (let q = 0; q < size; q++) {
      const n = f.re[q] ** 2 + f.im[q] ** 2;
      rest += (g / 2) * (n - density) ** 2 + (V ? V[q] * n : 0);
    }
    w.forward(f);
    for (let q = 0; q < size; q++) moving += w.k2[q] * (f.re[q] ** 2 + f.im[q] ** 2);
    return (rest + (this.hbar ** 2 * moving) / (2 * this.m * size)) * dA;
  }
  /** Total mass and momentum, centre-of-mass velocity and kinetic energies, with no vector potential. */
  motion(psi) {
    const { _waves: w, m, hbar, grid: { size, dA } } = this;
    const f = w.forward(this.#psi(psi));
    const per = dA / size;
    let [total, x, y] = [0, 0, 0];
    for (let q = 0; q < size; q++) {
      const weight = f.re[q] ** 2 + f.im[q] ** 2;
      total += weight;
      x += weight * w.sx[q];
      y += weight * w.sy[q];
    }
    const mass = m * per * total;
    if (!Number.isFinite(mass) || mass <= 0) throw new RangeError("motion needs a finite positive total mass");
    const [px, py] = [hbar * per * x, hbar * per * y];
    const [vx, vy] = [px / mass, py / mass];
    const bulk = (px * vx + py * vy) / 2;
    // Centre before squaring to keep small ripples on a fast flow. A Nyquist wave has energy but no signed momentum.
    const [mx, my] = [x / total, y / total];
    let variance = 0;
    for (let q = 0; q < size; q++) {
      const spread = (w.sx[q] - mx) ** 2 + (w.sy[q] - my) ** 2 + (w.kx[q] - w.sx[q]) ** 2 + (w.ky[q] - w.sy[q]) ** 2;
      variance += (f.re[q] ** 2 + f.im[q] ** 2) * spread;
    }
    const internal = (hbar ** 2 / (2 * m)) * per * variance;
    return { mass, px, py, vx, vy, kinetic: bulk + internal, bulk, internal };
  }
  /**
   * The energy by scale, in rings of wavenumbers `k`: that of the flow √n·v around vortices (without divergence) and of sound (without curl), of
   * the slopes of √n, and of the squeezing, where `inside` weighs the places.
   */
  spectra(psi, { inside = null } = {}) {
    const [flow, press, dense] = this.#parts(psi, inside);
    const { _waves: w, grid: { gx, gy, nx, ny, size, dA } } = this;
    const { kx, ky, k2, other } = w;
    for (const it of [flow, press, dense]) w.forward(it);
    const dk = Math.max(gx.dk, gy.dk);
    const rings = Math.floor(Math.min(nx * gx.dk, ny * gy.dk) / (2 * dk) + 1e-9);
    const [vortical, sound, pressure, squeezed] = Array.from({ length: 4 }, () => new Float64Array(rings + 1));
    const [kin, push] = [this.hbar ** 2 / (2 * this.m), this.g / 2].map((v) => (v * dA) / size / dk);
    for (let q = 0; q < size; q++) {
      const ring = Math.floor(Math.sqrt(k2[q]) / dk + 0.5);
      if (ring > rings) continue;
      const o = other[q];
      const [xr, xi, yr, yi] = [flow.re[q] + flow.re[o], flow.im[q] - flow.im[o], flow.im[q] + flow.im[o], flow.re[o] - flow.re[q]]; // twice each
      const along = k2[q] > 0 ? ((kx[q] * xr + ky[q] * yr) ** 2 + (kx[q] * xi + ky[q] * yi) ** 2) / k2[q] : 0;
      sound[ring] += (kin * along) / 4;
      vortical[ring] += (kin * (xr * xr + xi * xi + yr * yr + yi * yi - along)) / 4;
      pressure[ring] += kin * (press.re[q] ** 2 + press.im[q] ** 2); // over a ring the two fields part by themselves
      squeezed[ring] += push * (dense.re[q] ** 2 + dense.im[q] ** 2);
    }
    w.done(flow, press, dense);
    return { k: Float64Array.from({ length: rings + 1 }, (_, i) => i * dk), vortical, sound, pressure, squeezed };
  }
  /** √n·v, ∇√n and the squeezing. Two real fields to each. */
  #parts(psi, inside) {
    const f = this.#psi(psi);
    if (inside) this.#field("inside", inside);
    const { _waves: w, grid: { size } } = this;
    const waves = w.forward({ re: f.re.slice(), im: f.im.slice() });
    const [u, v] = [w.slope(waves, w.sx), w.slope(waves, w.sy)];
    // ψ*∇ψ/|ψ|: its real part is ∇√n and its imaginary part √n·v.
    const [flow, press, dense] = [w.room(), w.room(), w.room()];
    for (let q = 0; q < size; q++) {
      const [a, b] = [f.re[q], f.im[q]];
      const far = Math.hypot(a, b);
      const r = far > 0 ? 1 / far : 0;
      flow.re[q] = (a * u.im[q] - b * u.re[q]) * r;
      flow.im[q] = (a * v.im[q] - b * v.re[q]) * r;
      press.re[q] = (a * u.re[q] + b * u.im[q]) * r;
      press.im[q] = (a * v.re[q] + b * v.im[q]) * r;
      dense.re[q] = (a * a + b * b - this.density) * (inside ? inside[q] : 1);
      dense.im[q] = 0;
    }
    w.done(waves, u, v);
    return [flow, press, dense];
  }
  /**
   * The same parts at any wavenumbers `k`, for fields that have nothing beyond the grid: smooth curves, with no sorting into rings. The integral over the directions of k
   * is done by hand, which leaves the correlations of the fields weighed by Bessel functions of the distance (Bradley, Kumar, Pal and Yu, PRA 106, 043322).
   */
  spectraAt(psi, k, { inside = null } = {}) {
    const list = Float64Array.from(typeof k === "number" ? [k] : k);
    if (!list.every((v) => v > 0 && v < Infinity)) throw new RangeError(`spectraAt needs wavenumbers above 0, got ${list}`);
    const parts = this.#parts(psi, inside);
    const { grid: { gx, gy, nx, ny, dx, dy, dA, size } } = this;
    // On twice as many points each way no field meets its own images.
    const [mx, my] = [2 * nx, 2 * ny];
    const w = new Sheet({ gx: { n: mx, dk: gx.dk / 2 }, gy: { n: my, dk: gy.dk / 2 }, nx: mx, ny: my, size: 4 * size });
    const [flow, press, dense] = parts.map(({ re, im }) => {
      const f = { re: new Float64Array(4 * size), im: new Float64Array(4 * size) };
      for (let i = 0; i < nx; i++) for (const name of ["re", "im"]) f[name].set((name === "re" ? re : im).subarray(i * ny, (i + 1) * ny), i * my);
      return w.forward(f);
    });
    this._waves.done(...parts);
    // Of two real fields in one, f = x + iy, with f' for the wave that runs the other way: |x|² + |y|² = (|f|² + |f'|²)/2 and |x|² − |y|² + 2i·Re(x*y) = f·f'.
    const [even, turning] = [w.room(), w.room()];
    const steep = w.room();
    const both = (f, q, o) => (f.re[q] ** 2 + f.im[q] ** 2 + f.re[o] ** 2 + f.im[o] ** 2) / 2;
    for (let q = 0; q < w.size; q++) {
      const o = w.other[q];
      even.re[q] = both(flow, q, o);
      even.im[q] = both(press, q, o);
      turning.re[q] = flow.re[q] * flow.re[o] - flow.im[q] * flow.im[o];
      turning.im[q] = flow.re[q] * flow.im[o] + flow.im[q] * flow.re[o];
      steep.re[q] = both(dense, q, o);
      steep.im[q] = 0;
    }
    for (const f of [even, turning, steep]) w.inverse(f);
    // What all pairs of points i and j steps apart add up to, forwards and backwards.
    const sums = Array.from({ length: 5 }, () => new Float64Array(size));
    for (let i = 0, q = 0; i < nx; i++) {
      for (let j = 0; j < ny; j++, q++) {
        const [here, there] = [i * my + j, (i ? mx - i : 0) * my + j];
        const twice = ((i ? 2 : 1) * (j ? 2 : 1)) / 2;
        const [x, y] = [i * dx, j * dy];
        const r2 = x * x + y * y;
        sums[0][q] = Math.sqrt(r2);
        sums[1][q] = twice * (even.re[here] + even.re[there]);
        sums[2][q] = r2 ? (twice * ((x * x - y * y) * (turning.re[here] + turning.re[there]) + 2 * x * y * (turning.im[here] - turning.im[there]))) / r2 : 0;
        sums[3][q] = twice * (even.im[here] + even.im[there]);
        sums[4][q] = twice * (steep.re[here] + steep.re[there]);
      }
    }
    const [r, whole, turned, slopes, squeezes] = sums;
    const out = Object.fromEntries(["vortical", "sound", "pressure", "squeezed"].map((name) => [name, new Float64Array(list.length)]));
    const [kin, push] = [this.hbar ** 2 / (2 * this.m), this.g / 2].map((v) => (v * dA * dA) / (2 * PI));
    list.forEach((k, at) => {
      let [a, b, c, d] = [0, 0, 0, 0];
      for (let q = 0; q < size; q++) {
        const [j0, j2] = [besselEven(0, k * r[q]), besselEven(2, k * r[q])];
        a += j0 * whole[q];
        b += j2 * turned[q];
        c += j0 * slopes[q];
        d += j0 * squeezes[q];
      }
      out.vortical[at] = (kin * k * (a + b)) / 2;
      out.sound[at] = (kin * k * (a - b)) / 2;
      out.pressure[at] = kin * k * c;
      out.squeezed[at] = push * k * d;
    });
    return { k: list, ...out };
  }
  /** The places that the phase runs around once, `[{ x, y, sign }]`, in the squares of four points whose corners all have `inside` above 0. */
  vortices(psi, { inside = null } = {}) {
    const { re, im } = this.#psi(psi);
    if (inside) this.#field("inside", inside);
    const { nx, ny, dx, dy, x, y, size } = this.grid;
    const phase = new Float64Array(size);
    for (let q = 0; q < size; q++) phase[q] = Math.atan2(im[q], re[q]);
    const wrap = (v) => (v > PI ? v - 2 * PI : v < -PI ? v + 2 * PI : v);
    const out = [];
    for (let i = 0; i < nx; i++) {
      const [here, east] = [i * ny, ((i + 1) % nx) * ny];
      for (let j = 0; j < ny; j++) {
        const north = (j + 1) % ny;
        const [a, b, c, d] = [here + j, east + j, east + north, here + north];
        const turns = wrap(phase[b] - phase[a]) + wrap(phase[c] - phase[b]) + wrap(phase[d] - phase[c]) + wrap(phase[a] - phase[d]);
        if (!(Math.abs(turns) > 1)) continue;
        if (inside && !(inside[a] > 0 && inside[b] > 0 && inside[c] > 0 && inside[d] > 0)) continue;
        // Where the plane through the four corners is zero.
        const [r, s] = [re, im].map((f) => [(f[a] + f[b] + f[c] + f[d]) / 4, (f[b] + f[c] - f[a] - f[d]) / 2, (f[c] + f[d] - f[a] - f[b]) / 2]);
        const det = r[1] * s[2] - r[2] * s[1];
        const at = det === 0 ? [0, 0] : [(r[2] * s[0] - r[0] * s[2]) / det, (r[0] * s[1] - r[1] * s[0]) / det];
        const [u, v] = at.map((w) => Math.min(Math.max(w, -0.5), 0.5) + 0.5);
        out.push({ x: x[i] + u * dx, y: y[j] + v * dy, sign: turns > 0 ? 1 : -1 });
      }
    }
    return out;
  }
  /**
   * For each wavenumber K of `scales`, the density and the flow of momentum are smoothed with e^{−k²/2K²}. `held` is the energy of that smooth motion, and the other four
   * add up to its rate of change: what comes `up` from smaller scales through the stresses that the smoothing hides, what the `pressure` does where the smooth
   * flow spreads, and what the forces of `V` (`beams`) and of a loop's potential (`loop`) do.
   */
  flux(psi, scales, { V = null, loop = null } = {}) {
    const f = this.#psi(psi);
    const { _waves: w, grid: { size, dA }, hbar, m } = this;
    const { k2, sx, sy, kx, ky } = w;
    const list = typeof scales === "number" ? [scales] : Array.from(scales);
    for (const K of list) if (!(K > 0)) throw new RangeError(`scales must be positive wavenumbers, got ${K}`);
    const { re: a, im: b } = f;
    const waves = w.forward({ re: a.slice(), im: b.slice() });
    const [u, v] = [w.slope(waves, sx), w.slope(waves, sy)];
    const dens = Float64Array.from(a, (r, q) => r * r + b[q] * b[q]);
    const thick = w.forward(w.pair((q) => dens[q], () => 0));
    const kin = hbar ** 2 / m;
    const push = this.g / 2;
    // Pairs of real fields: the flow of momentum, what of it is carried along x and across, along y, and the forces.
    const flow = w.forward(w.pair((q) => hbar * (a[q] * u.im[q] - b[q] * u.re[q]), (q) => hbar * (a[q] * v.im[q] - b[q] * v.re[q])));
    const one = w.forward(w.pair((q) => kin * (u.re[q] ** 2 + u.im[q] ** 2) + push * dens[q] ** 2, (q) => kin * (u.re[q] * v.re[q] + u.im[q] * v.im[q])));
    const two = w.forward(w.pair((q) => kin * (v.re[q] ** 2 + v.im[q] ** 2) + push * dens[q] ** 2, () => 0));
    for (let q = 0; q < size; q++) {
      const [xx, xy, yy] = [kx[q] ** 2, sx[q] * sy[q], ky[q] ** 2].map((k) => (kin * k) / 4);
      one.re[q] += xx * thick.re[q] - xy * thick.im[q];
      one.im[q] += xx * thick.im[q] + xy * thick.re[q];
      two.re[q] += yy * thick.re[q];
      two.im[q] += yy * thick.im[q];
    }
    const force = (name, U) => {
      if (!U) return null;
      this.#field(name, U);
      const up = w.forward(w.pair((q) => U[q], () => 0));
      const [x, y] = [w.slope(up, sx), w.slope(up, sy)];
      return w.forward(w.pair((q) => -dens[q] * x.re[q], (q) => -dens[q] * y.re[q]));
    };
    const [beams, steer] = [force("V", V), force("loop", loop)];
    const out = Object.fromEntries(["held", "up", "pressure", "beams", "loop"].map((name) => [name, new Float64Array(list.length)]));
    list.forEach((K, at) => {
      const soft = (f) => {
        const g = w.room();
        for (let q = 0; q < size; q++) {
          const blur = Math.exp(-k2[q] / (2 * K * K));
          g.re[q] = f.re[q] * blur;
          g.im[q] = f.im[q] * blur;
        }
        return w.inverse(g);
      };
      const [n, j, S, T] = [thick, flow, one, two].map(soft);
      const mass = Float64Array.from(n.re, (v) => m * Math.max(v, THIN * this.density));
      const vel = w.pair((q) => j.re[q] / mass[q], (q) => j.im[q] / mass[q]);
      const [vx, vy] = [vel.re.slice(), vel.im.slice()];
      w.forward(vel);
      const [ddx, ddy] = [w.slope(vel, sx), w.slope(vel, sy)]; // how both components change along x, and along y
      let [held, up, pressure] = [0, 0, 0];
      for (let q = 0; q < size; q++) {
        const [x, y] = [vx[q], vy[q]];
        const [Rxx, Rxy, Ryy] = [S.re[q] - mass[q] * x * x, S.im[q] - mass[q] * x * y, T.re[q] - mass[q] * y * y];
        held += (mass[q] * (x * x + y * y)) / 2;
        up += ((Rxx - Ryy) / 2) * (ddx.re[q] - ddy.im[q]) + Rxy * (ddy.re[q] + ddx.im[q]);
        pressure += ((Rxx + Ryy) / 2) * (ddx.re[q] + ddy.im[q]);
      }
      [out.held[at], out.up[at], out.pressure[at]] = [held * dA, up * dA, pressure * dA];
      for (const [name, F] of [["beams", beams], ["loop", steer]]) {
        if (!F) continue;
        const g = soft(F);
        let sum = 0;
        for (let q = 0; q < size; q++) sum += vx[q] * g.re[q] + vy[q] * g.im[q];
        out[name][at] = sum * dA;
        w.done(g);
      }
      w.done(n, j, S, T, vel, ddx, ddy);
    });
    return out;
  }
  loop(options) {
    return new Loop(this, options);
  }
  /** ψ with vortices `[{ x, y, sign }]` in it, each with the flow that the four walls of a box make of it, `side` wide around the middle of the grid. */
  imprint(psi, { vortices, side }) {
    const { re, im } = this.#psi(psi);
    positive({ side });
    const { gx, gy } = this.grid;
    const half = side / 2;
    const [cx, cy] = [middleOf(gx), middleOf(gy)];
    const within = (g, c) => Float64Array.from(g.x, (v) => Math.min(Math.max(v - c, -half), half));
    const [x, y] = [within(gx, cx), within(gy, cy)];
    for (const vortex of vortices) {
      const { sign } = vortex;
      if (sign !== 1 && sign !== -1) throw new RangeError(`the sign of a vortex is 1 or -1, got ${sign}`);
      const [X, Y] = [vortex.x - cx, vortex.y - cy];
      if (!(Math.abs(X) < half && Math.abs(Y) < half)) throw new RangeError(`a vortex must be inside the box, got (${vortex.x}, ${vortex.y})`);
      // The flow between four walls is that of the vortex and its mirror images, and of theirs: a lattice twice as wide as the box.
      const around = [[X, Y, sign], [-side - X, Y, -sign], [X, -side - Y, -sign], [-side - X, -side - Y, sign]].map(
        ([u, v, way]) => [latticePhase(x.map((s) => s - u), y.map((s) => s - v), 2 * side), way]);
      for (let i = 0, q = 0; i < x.length; i++) {
        for (let j = 0; j < y.length; j++, q++) {
          const r2 = (x[i] - X) ** 2 + (y[j] - Y) ** 2;
          let [c, s] = [Math.sqrt(r2 / (r2 + CORE * this.healing ** 2)), 0];
          for (const [phase, way] of around) {
            const [k, l] = phase(i, j);
            [c, s] = [c * k - s * way * l, c * way * l + s * k];
          }
          [re[q], im[q]] = [re[q] * c - im[q] * s, re[q] * s + im[q] * c];
        }
      }
    }
    return { re, im };
  }
  /** Lets ψ come to rest for a while in V at the chemical potential `mu`: steps of about 0.2ħ/mu in imaginary time. */
  settle(psi, { V, time }) {
    const f = this.#psi(psi);
    this.#field("V", V);
    positive({ time });
    const { _waves: w, hbar, m, g, mu, grid: { size } } = this;
    const steps = Math.max(Math.floor((time * mu) / (0.2 * hbar) + 0.5), 1);
    const step = time / steps / hbar;
    const fade = w.k2.map((k2) => Math.exp((-step * hbar ** 2 * k2) / (2 * m)));
    const press = () => {
      for (let q = 0; q < size; q++) {
        const by = Math.exp((-step / 2) * (V[q] + g * (f.re[q] ** 2 + f.im[q] ** 2) - mu));
        f.re[q] *= by;
        f.im[q] *= by;
      }
    };
    for (let i = 0; i < steps; i++) {
      press();
      w.forward(f);
      for (let q = 0; q < size; q++) {
        f.re[q] *= fade[q];
        f.im[q] *= fade[q];
      }
      w.inverse(f);
      press();
    }
    return f;
  }
}

/**
 * A loop that looks at the density every `time` and answers with a potential that has, for each wave, 2mΓ(k)/(n₀k²) times how fast that wave changes.
 * Sound then fades as e^{−Γt}, and grows where Γ is below 0. No Γ is more than half the fastest fading.
 */
class Loop {
  #gas;
  #last = null;
  #waiting = [];
  constructor(gas, { rate, time, most = Infinity, delay = 0 }) {
    positive({ time, most });
    if (!Number.isInteger(delay) || delay < 0) throw new RangeError(`delay must be a whole number from 0, got ${delay}`);
    Object.assign(this, { time, most, delay });
    this.#gas = gas;
    this._gain = gas._waves.k2.map((k2) => {
      if (k2 === 0) return 0;
      const k = Math.sqrt(k2);
      const asked = typeof rate === "function" ? rate(k) : rate;
      if (!Number.isFinite(asked)) throw new RangeError("rate must be finite for every k above 0");
      const limit = gas.fastestFading(k, time) / 2;
      return (2 * gas.m * Math.min(Math.max(asked, -limit), limit)) / (gas.density * k2);
    });
  }
  /** The same loop, before it has looked at anything. */
  again() {
    const other = new Loop(this.#gas, { rate: 0, time: this.time, most: this.most, delay: this.delay });
    other._gain = this._gain;
    return other;
  }
  /** The potential to go on with, after this look at the density. The first looks give none. */
  look(density) {
    const { grid: { size }, _waves: w } = this.#gas;
    if (density.length !== size) throw new RangeError(`density must have one value per grid point (${size})`);
    const now = Float64Array.from(density);
    const [last, gain, most] = [this.#last, this._gain, this.most];
    this.#last = now;
    let push = new Float64Array(size);
    if (last) {
      const f = w.forward(w.pair((q) => (now[q] - last[q]) / this.time, () => 0));
      for (let q = 0; q < size; q++) {
        f.re[q] *= gain[q];
        f.im[q] *= gain[q];
      }
      w.inverse(f);
      push = f.re.map((v) => Math.min(Math.max(v, -most), most));
      w.done(f);
    }
    this.#waiting.push(push);
    return this.#waiting.length > this.delay ? this.#waiting.shift() : new Float64Array(size);
  }
}

// Right-handed boundary walks for x−, x+, y−, y+, t−, t+. The vertex bits are x, y and t.
const vortexFaces = [[0, 4, 6, 2], [1, 3, 7, 5], [0, 1, 5, 4], [2, 6, 7, 3], [0, 2, 3, 1], [4, 5, 7, 6]];

/** Trace signed paths on successive phase images, with x varying fastest and NaN at undefined vertices. */
function worldlines(phases, shape, { periodic = false } = {}) {
  if (typeof periodic !== "boolean") throw new RangeError("periodic must be a boolean");
  if (shape?.length !== 3 || !Array.from(shape).every((n) => Number.isSafeInteger(n) && n >= 2)) throw new RangeError("shape needs three integer lengths of at least two");
  const [nx, ny, nt] = shape;
  if (periodic && Math.min(nx, ny) < 3) throw new RangeError("a periodic plane needs at least three points per axis");
  if (phases?.length !== nx * ny * nt) throw new RangeError("give one phase per vertex");
  for (const a of phases) if (typeof a !== "number" || Math.abs(a) > PI) throw new RangeError("give principal phases in radians or NaN");
  const edges = new Map(), incoming = new Set(), paths = [], ambiguous = [], masked = [];
  const v = new Float64Array(8);
  function centre(x, y, t, face) {
    const p = [x + 0.5, y + 0.5, t + 0.5];
    const axis = face >> 1;
    p[axis] += (face & 1) - 0.5;
    if (periodic && axis < 2) p[axis] %= shape[axis];
    return p;
  }
  for (let t = 0; t < nt - 1; t++) for (let y = 0; y < (periodic ? ny : ny - 1); y++) for (let x = 0; x < (periodic ? nx : nx - 1); x++) {
    let hidden = false;
    for (let i = 0; i < 8; i++) {
      const col = (x + (i & 1)) % nx, row = (y + ((i >> 1) & 1)) % ny;
      v[i] = phases[col + nx * (row + ny * (t + (i >> 2)))];
      if (Number.isNaN(v[i])) hidden = true;
    }
    if (hidden) {
      masked.push([x, y, t]);
      continue;
    }
    let enter = -1, exit = -1, count = 0, unsure = false;
    for (let f = 0; f < 6; f++) {
      const face = vortexFaces[f];
      let winding = 0;
      for (let i = 0; i < 4; i++) {
        const d = v[face[(i + 1) % 4]] - v[face[i]];
        if (Math.abs(Math.abs(d) - PI) <= 1e-12) unsure = true;
        // Raw differences telescope. Each wrap contributes an integer.
        winding += d < -PI ? 1 : d > PI ? -1 : 0;
      }
      if (winding) count++;
      if (winding < 0) enter = f;
      if (winding > 0) exit = f;
    }
    if (unsure || count > 2) ambiguous.push([x, y, t]);
    else if (count === 2) {
      const a = centre(x, y, t, enter), b = centre(x, y, t, exit);
      edges.set(a.join(), [a, b]);
      incoming.add(b.join());
    }
  }
  // Open paths start where no segment arrives. What remains is a set of cycles.
  for (const loop of [false, true]) for (const [key, [point]] of edges) {
    if (!loop && incoming.has(key)) continue;
    const path = [point];
    let at = key;
    while (edges.has(at)) {
      const next = edges.get(at)[1];
      edges.delete(at);
      path.push(next);
      at = next.join();
    }
    paths.push(path);
  }
  return { paths, ambiguous, masked };
}

function vortexLinks(before, after, { reach, period = null }, nearest) {
  if (!(reach > 0 && Number.isFinite(reach))) throw new RangeError("reach must be finite and positive");
  if (period !== null && (period.length !== 2 || !Array.from(period).every((v) => Number.isFinite(v) && v > 2 * reach))) {
    throw new RangeError("period needs two finite lengths above twice the reach");
  }
  for (const { x, y, sign } of [...before, ...after]) {
    if (!Number.isFinite(x) || !Number.isFinite(y) || (sign !== 1 && sign !== -1)) throw new RangeError("each vortex needs finite coordinates and sign 1 or -1");
  }
  const step = (d, axis) => {
    if (period === null) return d;
    const length = period[axis], r = d % length;
    return Math.abs(r) > length / 2 ? r - Math.sign(r) * length : r;
  };
  const choices = (frame) => Array.from(frame, () => ({ count: 0, band: 2, best: Infinity, link: null }));
  const left = choices(before), right = choices(after);
  for (const [i, a] of before.entries()) for (const [j, b] of after.entries()) {
    if (a.sign !== b.sign) continue;
    const dx = step(b.x - a.x, 0), dy = step(b.y - a.y, 1);
    // Admit by the rounded root, rank by the square. A common binary scale
    // within each extreme range preserves equal grid distances.
    let square = dx * dx + dy * dy;
    const band = square < 2 ** -1022 ? -1 : square === Infinity ? 1 : 0;
    const scale = band === 0 ? 1 : band < 0 ? 2 ** 600 : 2 ** -600;
    if (band !== 0) {
      const x = dx * scale, y = dy * scale;
      square = x * x + y * y;
    }
    if (Math.sqrt(square) / scale <= reach) {
      // In link all candidates tie. In nearest a later candidate can break a tie.
      const group = nearest ? band : 0, score = nearest ? square : 0, link = { i, j, dx, dy };
      for (const end of [left[i], right[j]]) {
        end.count++;
        if (group < end.band || (group === end.band && score < end.best)) {
          end.band = group;
          end.best = score;
          end.link = link;
        } else if (group === end.band && score === end.best) end.link = null;
      }
    }
  }
  const links = left.map((a) => a.link).filter((e) => e && right[e.j].link === e);
  return { links, before: left.map((a) => a.count), after: right.map((b) => b.count) };
}

const fluid = Object.freeze({
  worldlines,
  gas: (opts) => new Gas(opts),
  /** What a gas becomes that a trap with the angular frequency `omega` squeezes flat: `strength` is √(8π)·a/thickness, and `g` that times ħ²/m. */
  flat({ a, omega, m = 1, hbar = 1 }) {
    positive({ a, omega, m, hbar });
    const thickness = Math.sqrt(hbar / (m * omega));
    const strength = (Math.sqrt(8 * PI) * a) / thickness;
    return { thickness, strength, g: (strength * hbar ** 2) / m };
  },
  /** Two equal signed circulations in the open plane. Positive circulation turns anticlockwise. */
  vortexPair({ x1, y1, x2, y2, circulation, t }) {
    if (![x1, y1, x2, y2, circulation, t].every(Number.isFinite)) throw new RangeError("a vortex pair needs six finite real numbers");
    const dx = x1 - x2, dy = y1 - y2, distance = Math.hypot(dx, dy);
    if (!(distance > 0 && Number.isFinite(distance))) throw new RangeError("the vortex separation must be finite and positive");
    // The turn can survive even when omega rounds to zero.
    const gamma = Math.abs(circulation), direction = Math.sign(circulation) * Math.sign(t);
    const omega = Math.sign(circulation) * scaledProduct([gamma], [PI, distance, distance]);
    const scale = [2 * PI, distance, distance];
    const half = direction * scaledProduct([gamma, Math.abs(t)], scale);
    if (![omega, half].every(Number.isFinite)) throw new RangeError("the vortex rate or turn is too large");
    const s = Math.sin(half), c = Math.cos(half);
    // Form the chord before rounding a subnormal half-angle.
    const chord = (z) => Math.abs(half) < 2 ** -1022
      ? direction * Math.sign(z) * scaledProduct([gamma, Math.abs(t), Math.abs(z)], scale) : s * z;
    const u = chord(dx), v = chord(dy);
    const x = -s * u - c * v, y = c * u - s * v;
    const out = { x1: x1 + x, y1: y1 + y, x2: x2 - x, y2: y2 - y, distance, omega };
    if (!Object.values(out).every(Number.isFinite)) throw new RangeError("a vortex position is outside the finite range");
    return out;
  },
  /** One linear sound mode with q′ = ωp and p′ = −ωq − 2Γp. Sum the energy lost at each midpoint. */
  dampedMode({ omega, rate, q, p, dt, steps }) {
    countOf({ steps }, 0, 1_000_000);
    if (![omega, rate, q, p, dt].every(Number.isFinite) || omega < 0 || rate < 0 || dt <= 0) {
      throw new RangeError("a damped mode needs finite inputs, non-negative omega and rate and positive dt");
    }
    const turn = omega * dt, drag = rate * dt, a = turn / 2, twice = 2 * drag, d = 1 + drag + a * a;
    if (!Number.isFinite(d) || !Number.isFinite(twice)) throw new RangeError("dt is too large for this mode");
    let loss = 0;
    for (let i = 0; i < steps; i++) {
      const mid = (p - a * q) / d;
      q += turn * mid;
      p = 2 * mid - p;
      loss += twice * mid * mid;
    }
    if (![q, p, loss].every(Number.isFinite)) throw new RangeError("the mode or its loss is too large");
    return { q, p, loss };
  },
  /** A box with a flat bottom, `side` wide around the middle of the grid, and walls that climb to `height` over about `edge`. */
  box({ grid, side, height, edge = 1 }) {
    positive({ side, edge });
    const [x, y] = [grid.gx, grid.gy].map((g) => g.x.map((v) => Math.abs(v - middleOf(g))));
    const out = new Float64Array(grid.size);
    for (let i = 0, q = 0; i < grid.nx; i++) for (let j = 0; j < grid.ny; j++, q++) out[q] = (height / 2) * (1 + Math.tanh((Math.max(x[i], y[j]) - side / 2) / edge));
    return out;
  },
  /** The share of vortices whose nearest neighbour turns the same way: ½ for signs drawn by lot, less for pairs and more for groups. */
  likeness(vortices) {
    if (vortices.length < 2) return 0.5;
    let same = 0;
    for (const a of vortices) {
      let [far, sign] = [Infinity, 0];
      for (const b of vortices) {
        const d = (a.x - b.x) ** 2 + (a.y - b.y) ** 2;
        if (d < far && a !== b) [far, sign] = [d, b.sign];
      }
      if (sign === a.sign) same++;
    }
    return same / vortices.length;
  },
  /** Keep pairs of the same sign within reach only when neither end has another candidate. */
  link: (before, after, options) => vortexLinks(before, after, options, false),
  /** Spend one remaining observation interval. A gap of zero ends the block. */
  nextGap(short, long, preferLong) {
    for (const n of [short, long]) if (!Number.isInteger(n) || n < 0 || n >= 2 ** 32) throw new RangeError("gap counts must be unsigned 32-bit integers");
    if (typeof preferLong !== "boolean") throw new RangeError("preferLong must be a boolean");
    if (long && (preferLong || !short)) return { gap: 2, short, long: long - 1 };
    if (short) return { gap: 1, short: short - 1, long };
    return { gap: 0, short: 0, long: 0 };
  },
  /** Keep pairs of the same sign within reach only when each is the unique nearest candidate of the other. */
  nearest: (before, after, options) => vortexLinks(before, after, options, true),
});

// --- a free field -------------------------------------------------------------------------------------------------------------------
class ScalarField {
  constructor({ mass = 0, c = 1, hbar = 1 } = {}) {
    positive({ c, hbar });
    if (!(mass >= 0 && mass < Infinity)) throw new RangeError(`mass must be zero or positive, got ${mass}`);
    Object.assign(this, { mass, c, hbar, gap: (mass * c * c) / hbar });
  }
  frequency(k) {
    return mapX(k, (q) => Math.hypot(this.c * q, this.gap));
  }
  /** The group velocity c²k/ω, and 0 for a massless field at k = 0, where it has two. */
  velocity(k) {
    return mapX(k, (q) => {
      const w = Math.hypot(this.c * q, this.gap);
      return w > 0 ? (this.c * this.c * q) / w : 0;
    });
  }
  #on(grid) {
    if (grid.kind !== "periodic") throw new RangeError("a field needs a periodic grid");
    const w = this.frequency(grid.k);
    // √(ħ/2ω) for each wave. A massless field has none at k = 0, and that one is left out.
    return { w, root: w.map((v) => (v > 0 ? Math.sqrt(this.hbar / (2 * v)) : 0)) };
  }
  static #waves(name, f, grid) {
    const { length } = f?.re ?? f;
    if (length !== grid.n) throw new RangeError(`${name} must have one value per grid point (${grid.n}), got ${length}`);
    return grid.toK(f);
  }
  /** φ and π = ∂φ/∂t a time `t` later, exactly: every wave turns at its own ω. */
  evolve(phi, pi, grid, t) {
    const { w } = this.#on(grid);
    const a = ScalarField.#waves("phi", phi, grid);
    const b = ScalarField.#waves("pi", pi, grid);
    for (let m = 0; m < grid.n; m++) {
      const [cos, sin] = [Math.cos(w[m] * t), Math.sin(w[m] * t)];
      const over = w[m] > 0 ? sin / w[m] : t;
      for (const part of ["re", "im"]) {
        const [u, v] = [a[part][m], b[part][m]];
        a[part][m] = u * cos + v * over;
        b[part][m] = v * cos - u * w[m] * sin;
      }
    }
    return { phi: grid.fromK(a).re, pi: grid.fromK(b).re };
  }
  /** The energy density ½(π² + c²(∂φ/∂x)² + ω₀²φ²). */
  energy(phi, pi, grid) {
    this.#on(grid);
    const a = ScalarField.#waves("phi", phi, grid);
    ScalarField.#waves("pi", pi, grid);
    const slope = grid.fromK({ re: a.im.map((v, m) => -grid.k[m] * v), im: a.re.map((v, m) => grid.k[m] * v) });
    const [cc, gg] = [this.c * this.c, this.gap * this.gap];
    return Float64Array.from({ length: grid.n }, (_, j) => 0.5 * (pi[j] * pi[j] + cc * (slope.re[j] ** 2 + slope.im[j] ** 2) + gg * phi[j] * phi[j]));
  }
  #wave(psi, grid, t) {
    const { w, root } = this.#on(grid);
    const a = ScalarField.#waves("psi", psi, grid);
    for (let m = 0; m < grid.n; m++) {
      const [cos, sin] = w[m] > 0 ? [Math.cos(w[m] * t), Math.sin(w[m] * t)] : [0, 0]; // that wave holds no particle
      const re = a.re[m] * cos + a.im[m] * sin;
      a.im[m] = a.im[m] * cos - a.re[m] * sin;
      a.re[m] = re;
    }
    return { a, w, root, by: (f) => grid.fromK({ re: a.re.map((v, m) => v * f[m]), im: a.im.map((v, m) => v * f[m]) }) };
  }
  /** The mean field of the coherent state whose particles all have the wavefunction `psi`, Σ|ψ|² dx of them on average. */
  ripple(psi, grid, t = 0) {
    const { w, root, by } = this.#wave(psi, grid, t);
    return { phi: by(root).re.map((v) => 2 * v), pi: by(root.map((v, m) => v * w[m])).im.map((v) => 2 * v) };
  }
  /** One particle: its wavefunction at `t`, and the energy density above that of the vacuum. */
  particle(psi, grid, t = 0) {
    const { a, w, root, by } = this.#wave(psi, grid, t);
    const energy = new Float64Array(grid.n);
    for (const f of [w, grid.k.map((k) => this.c * k), w.map(() => this.gap)]) {
      const { re, im } = by(root.map((v, m) => v * f[m]));
      for (let j = 0; j < grid.n; j++) energy[j] += re[j] * re[j] + im[j] * im[j];
    }
    return { psi: grid.fromK(a), energy };
  }
  /** The mean number of particles in each wave of `grid.k`. */
  quanta(phi, pi, grid) {
    const { w, root } = this.#on(grid);
    const a = ScalarField.#waves("phi", phi, grid);
    const b = ScalarField.#waves("pi", pi, grid);
    return w.map((v, m) => ((v * a.re[m] - b.im[m]) ** 2 + (v * a.im[m] + b.re[m]) ** 2) * (root[m] / this.hbar) ** 2 * grid.dk);
  }
  /** ⟨φ(x)φ(x + j dx)⟩ in the vacuum, for each j. */
  correlation(grid) {
    const { root } = this.#on(grid);
    const [re, im] = [Math.cos, Math.sin].map((f) => root.map((v, m) => v * v * f(-grid.k[m] * grid.x[0])));
    return grid.fromK({ re, im }).re.map((v) => v / SQRT_2PI);
  }
  /** Σ ½ħω over the waves of the grid. */
  zeroPoint(grid) {
    return 0.5 * this.hbar * this.#on(grid).w.reduce((sum, v) => sum + v, 0);
  }
  /** A field drawn from the vacuum, made of one standard normal number for each point. */
  sample(normals, grid) {
    const { root } = this.#on(grid);
    const { re, im } = ScalarField.#waves("normals", normals, grid);
    return grid.fromK({ re: re.map((v, m) => v * root[m]), im: im.map((v, m) => v * root[m]) }).re.map((v) => v / Math.sqrt(grid.dx));
  }
}
const field = Object.freeze({ scalar: (opts) => new ScalarField(opts) });

// --- number states -------------------------------------------------------------------------------------------------------------------
const MODES = 8; // the most fermion modes, which make 256 states
/** e^{−root²/2} rootⁿ/√n! for n below `count`. */
function numberAmplitudes(root, count) {
  const out = new Float64Array(count);
  let [now, power] = [1, (-root * root) / 2];
  for (let n = 0; n < count; n++) {
    out[n] = whole(now, power);
    [, now, power] = tame(0, (now * root) / Math.sqrt(n + 1), power);
  }
  return out;
}
function modeSizes(sizes) {
  const all = typeof sizes === "number" ? [sizes] : Array.from(sizes);
  if (!all.length) throw new RangeError("sizes must name at least one mode");
  for (const s of all) positiveInt({ sizes: s });
  return all;
}

const fock = Object.freeze({
  /** Symmetrised beat weight for distinct modes, given ⟨Na⟩, ⟨Nb⟩ and ⟨Na Nb⟩. */
  beatWeight({ meanA, meanB, joint }) {
    if (![meanA, meanB, joint].every((v) => Number.isFinite(v) && v >= 0)) throw new RangeError("the number moments must be finite and non-negative");
    if ((meanA === 0 || meanB === 0) && joint !== 0) throw new RangeError("an empty mode requires a zero joint moment");
    // Halve small moments together to keep subnormals, large means apart to avoid overflow.
    const weight = Math.max(meanA, meanB, joint) < 1
      ? (2 * joint + (meanA + meanB)) / 2 : joint + (meanA / 2 + meanB / 2);
    if (!Number.isFinite(weight)) throw new RangeError("the beat weight is outside the finite range");
    return { weight, intensity: weight + 0.25, offset: 0.25 };
  },
  lower(size) {
    positiveInt({ size });
    const out = zeros(size * size);
    for (let n = 1; n < size; n++) out.re[(n - 1) * size + n] = Math.sqrt(n);
    return out;
  },
  poisson(mean, n) {
    if (!(mean >= 0 && Number.isFinite(mean))) throw new RangeError(`mean must not be negative, got ${mean}`);
    const places = typeof n === "number" ? [n] : Array.from(n);
    for (const v of places) if (!(Number.isInteger(v) && v >= 0)) throw new RangeError(`n must be whole numbers from 0, got ${v}`);
    const sizes = numberAmplitudes(Math.sqrt(mean), places.reduce((a, b) => Math.max(a, b), -1) + 1);
    return mapX(n, (v) => sizes[v] ** 2);
  },
  coherent(alpha, size) {
    positiveInt({ size });
    const [x, y] = cplx(alpha);
    const mean = x * x + y * y;
    if (!Number.isFinite(mean)) throw new RangeError("alpha must be finite");
    const sizes = numberAmplitudes(Math.hypot(x, y), size + 1);
    let lost = 0;
    if (mean < size) { // what is cut off, term by term, so that a small share keeps its digits
      for (let n = size, term = sizes[size] ** 2; term > 1e-17 * lost; term *= mean / n) {
        lost += term;
        n++;
      }
    } else lost = Math.max(1 - sizes.subarray(0, size).reduce((s, v) => s + v * v, 0), 0);
    const angle = Math.atan2(y, x);
    const out = zeros(size);
    for (let n = 0; n < size; n++) [out.re[n], out.im[n]] = C.scale(C.expi(n * angle), sizes[n]);
    return { ...out, lost };
  },
  modes(sizes) {
    const all = modeSizes(sizes);
    const one = (n) => Float64Array.from({ length: n * n }, (_, q) => (q % (n + 1) === 0 ? 1 : 0));
    const product = (list) => list.reduce((p, s) => p * s, 1);
    return all.map((s, j) => matrix.kron(matrix.kron(one(product(all.slice(0, j))), fock.lower(s)), one(product(all.slice(j + 1)))));
  },
  beamSplitter(psi, { sizes, theta, phase = 0 }) {
    const all = modeSizes(sizes);
    if (all.length !== 2 || all[0] + all[1] - 2 > MOST_SPIN) throw new RangeError(`sizes must be those of two modes, for at most ${MOST_SPIN} quanta together, got ${all}`);
    const [first, second] = all;
    const v = stateOf(psi, "psi", first * second);
    const [c, s] = [Math.cos(theta), Math.sin(theta)];
    const out = zeros(first * second);
    const turn = Array.from({ length: first + second }, (_, n) => C.expi((phase + PI / 2) * n));
    let lost = 0;
    let d = Float64Array.of(1);
    // Two modes that hold `total` quanta are a spin total/2, with m half the difference, and the mixing turns it about an axis across z.
    for (let total = 0; total < first + second - 1; total++) {
      if (total) d = growSpin(d, total, c, s);
      const place = (n) => (total - n) * second + n; // n counts the quanta in the second mode
      const part = [];
      for (let n = Math.max(0, total - first + 1); n <= Math.min(total, second - 1); n++) {
        const q = place(n);
        if (v.re[q] !== 0 || v.im[q] !== 0) part.push([n, ...C.mul([v.re[q], v.im[q]], turn[n])]);
      }
      if (!part.length) continue;
      for (let n = 0; n <= total; n++) {
        let [x, y] = [0, 0];
        for (const [from, re, im] of part) {
          const w = d[n * (total + 1) + from];
          x += w * re;
          y += w * im;
        }
        if (n < second && total - n < first) [out.re[place(n)], out.im[place(n)]] = C.mul([x, y], [turn[n][0], -turn[n][1]]);
        else lost += x * x + y * y;
      }
    }
    return { ...out, lost };
  },
  fermions(modes) {
    if (!(Number.isInteger(modes) && modes >= 1 && modes <= MODES)) throw new RangeError(`modes must be a whole number from 1 to ${MODES}, got ${modes}`);
    const size = 2 ** modes;
    return Array.from({ length: modes }, (_, j) => {
      const out = zeros(size * size);
      const bit = 2 ** (modes - 1 - j);
      for (let from = 0; from < size; from++) {
        if (!(from & bit)) continue;
        let before = Math.floor(from / (2 * bit)); // the modes before this one: a minus for every fermion there
        let sign = 1;
        for (; before; before >>= 1) if (before & 1) sign = -sign;
        out.re[(from - bit) * size + from] = sign;
      }
      return out;
    });
  },
});

// --- an atom in a cavity -------------------------------------------------------------------------------------------------------------
class JaynesCummings {
  constructor({ g, delta = 0, hbar = 1 }) {
    positive({ g, hbar });
    Object.assign(this, { g, delta, hbar });
  }
  rabi(n) {
    if (!(Number.isInteger(n) && n >= 0)) throw new RangeError(`n must be a whole number from 0, got ${n}`);
    return Math.hypot(this.delta, 2 * this.g * Math.sqrt(n + 1));
  }
  levels(n) {
    const half = (this.hbar * this.rabi(n)) / 2;
    return [-half, half];
  }
  excited(amplitudes, t) {
    const { re, im } = stateOf(amplitudes, "amplitudes");
    const weight = re.map((v, n) => v * v + im[n] * im[n]);
    const rate = weight.map((_, n) => this.rabi(n));
    return mapX(t, (time) => weight.reduce((sum, w, n) => sum + w * (1 - (4 * this.g ** 2 * (n + 1) * Math.sin((rate[n] * time) / 2) ** 2) / rate[n] ** 2), 0));
  }
}
const cavity = Object.freeze({ jaynesCummings: (opts) => new JaynesCummings(opts) });

// --- atoms in six beams of light ------------------------------------------------------------------------------------------------------
const three = (name, v) => {
  if (v?.length !== 3 || !Array.from(v).every(Number.isFinite)) throw new RangeError(`${name} must have three parts, all finite numbers, got ${v}`);
  return Array.from(v);
};
/** The atom has one state below and three above, m = −1, 0 and 1. The field is moment·gradient·(−x/2, −y/2, z). */
class LightTrap {
  constructor({ detuning, saturation, gradient = 0, waist = Infinity, moment = 1, gamma = 1, k = 1, hbar = 1 }) {
    positive({ saturation, waist, gamma, k, hbar });
    for (const [name, v] of Object.entries({ detuning, saturation, gradient, moment })) if (!Number.isFinite(v)) throw new RangeError(`${name} must be a finite number, got ${v}`);
    const d = detuning / gamma;
    const full = 1 + 6 * saturation + 4 * d * d;
    const damping = (-8 * hbar * k * k * saturation * d) / (full * full);
    Object.assign(this, {
      detuning, saturation, gradient, waist, moment, gamma, k, hbar, damping,
      stiffness: (damping * moment * gradient) / (hbar * k), kT: d < 0 ? (hbar * gamma * full) / (-8 * d) : Infinity,
    });
  }
  rates(position, velocity) {
    const at = three("position", position);
    const v = three("velocity", velocity);
    const { gamma } = this;
    const shift = (this.moment * this.gradient) / (this.hbar * gamma);
    const field = [(-shift * at[0]) / 2, (-shift * at[1]) / 2, shift * at[2]];
    const size = Math.hypot(...field);
    const parts = []; // the beam, how much light, and its detuning in linewidths
    for (let axis = 0; axis < 3; axis++) {
      const off = at.reduce((sum, a, i) => (i === axis ? sum : sum + a * a), 0);
      const bright = this.saturation * Math.exp((-2 * off) / this.waist ** 2);
      const along = size ? field[axis] / size : Number(axis === 2);
      const turn = axis === 2 ? along : -along; // the light on the axis of the coils turns the other way
      for (const [side, sign] of [1, -1].entries()) {
        const seen = (this.detuning - sign * this.k * v[axis]) / gamma;
        for (const [q, share] of [[1, (1 + sign * turn) ** 2 / 4], [0, (1 - along * along) / 2], [-1, (1 - sign * turn) ** 2 / 4]]) parts.push([2 * axis + side, bright * share, seen - q * size]);
      }
    }
    const wide = 1 + parts.reduce((sum, [, s]) => sum + s, 0) / 2;
    const out = [0, 0, 0, 0, 0, 0];
    for (const [beam, s, d] of parts) {
      const full = parts.reduce((sum, [, t, e]) => sum + t / (1 + (4 * (d - e) ** 2) / wide), 0);
      out[beam] += ((gamma / 2) * s) / (1 + full + 4 * d * d);
    }
    return out;
  }
  force(position, velocity) {
    const r = this.rates(position, velocity);
    return [0, 1, 2].map((i) => this.hbar * this.k * (r[2 * i] - r[2 * i + 1]));
  }
}
const cooling = Object.freeze({
  trap: (opts) => new LightTrap(opts),
  coldest({ saturation = 0, gamma = 1, hbar = 1 } = {}) {
    positive({ gamma, hbar });
    if (!(saturation >= 0 && saturation < Infinity)) throw new RangeError(`saturation must be a finite number from 0, got ${saturation}`);
    const wide = Math.sqrt(1 + 6 * saturation);
    return { detuning: (-gamma * wide) / 2, kT: (hbar * gamma * wide) / 2 };
  },
});

// --- a few levels whose matrix changes -----------------------------------------------------------------------------------------------
const STEP_ERROR = 1e-10; // how far a step may be off
const CLOSE = 1e-9; // levels closer than this share of the largest one count as equal
const CLEAR = 0.75; // a state goes on in the one that holds at least this share of it
const NODE = Math.sqrt(0.15); // the outer two of Gauss's three places, from the middle of a step

/** Σ factor·A, with real factors. */
function blend(...terms) {
  const { n } = terms[0][1];
  const out = { n, ...zeros(n * n) };
  for (const [by, a] of terms) {
    for (let q = 0; q < n * n; q++) {
      out.re[q] += by * a.re[q];
      out.im[q] += by * a.im[q];
    }
  }
  return out;
}
/** −i[a, b], Hermitian if both are. */
function swap(a, b) {
  const { n } = a;
  const c = multiply(a, b);
  const out = { n, ...zeros(n * n) };
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      const [p, q] = [i * n + j, j * n + i];
      out.re[p] = c.im[p] + c.im[q];
      out.im[p] = c.re[q] - c.re[p];
    }
  }
  return out;
}
/** The Hermitian O for which e^{−iO} is the step, to sixth order in d and to fourth (Magnus; Blanes, Casas, Oteo and Ros 2009). */
function magnus([first, middle, last], d) {
  const a = blend([d, middle]);
  const b = blend([(Math.sqrt(15) * d) / 3, last], [(-Math.sqrt(15) * d) / 3, first]);
  const c = blend([(10 * d) / 3, last], [(-20 * d) / 3, middle], [(10 * d) / 3, first]);
  const ab = swap(a, b);
  const mean = blend([1, a], [1 / 12, c]);
  const more = swap(blend([-20, a], [-1, c], [1, ab]), blend([1, b], [-1 / 60, swap(a, blend([2, c], [1, ab]))]));
  return [blend([1, mean], [1 / 240, more]), blend([1, mean], [-1 / 12, ab])];
}
/** O·v for a state v. */
function times({ n, re, im }, v) {
  const out = zeros(n);
  for (let i = 0; i < n; i++) {
    for (let j = 0, q = i * n; j < n; j++, q++) {
      out.re[i] += re[q] * v.re[j] - im[q] * v.im[j];
      out.im[i] += re[q] * v.im[j] + im[q] * v.re[j];
    }
  }
  return out;
}
/** e^{−iO}ψ as a power series, summed until its terms no longer count. */
function turned(O, psi) {
  const { n, re, im } = O;
  let [low, high, most] = [Infinity, -Infinity, 0];
  for (let i = 0; i < n; i++) {
    low = Math.min(low, re[i * n + i]);
    high = Math.max(high, re[i * n + i]);
  }
  const middle = (low + high) / 2;
  for (let i = 0; i < n; i++) {
    re[i * n + i] -= middle;
    let sum = 0;
    for (let q = i * n; q < (i + 1) * n; q++) sum += Math.hypot(re[q], im[q]);
    most = Math.max(most, sum);
  }
  const act = (v) => {
    const { re: x, im: y } = times(O, v);
    return { re: y, im: x.map((u) => -u) };
  };
  const parts = Math.max(1, Math.ceil(most / REACH));
  for (let k = 0; k < parts; k++) psi = series(act, psi, 1 / parts).total;
  const [c, s] = C.expi(-middle);
  return { re: psi.re.map((v, i) => v * c - psi.im[i] * s), im: psi.im.map((v, i) => v * c + psi.re[i] * s) };
}

/** The levels at a new place, each put where the state goes on that it holds most of. Equal ones are mixed until they fit. */
function lineUp(old, { values, vectors }, close) {
  const n = values.length;
  const groups = [];
  for (let k = 0; k < n; k++) {
    if (k && values[k] - values[k - 1] <= close) groups[groups.length - 1].push(k);
    else groups.push([k]);
  }
  /** ⟨a's column i|b's column j⟩ */
  const overlap = (a, i, b, j) => {
    let [x, y] = [0, 0];
    for (let q = 0; q < n * n; q += n) {
      x += a.re[q + i] * b.re[q + j] + a.im[q + i] * b.im[q + j];
      y += a.re[q + i] * b.im[q + j] - a.im[q + i] * b.re[q + j];
    }
    return [x, y];
  };
  const shares = groups.map((group) => Array.from({ length: n }, (_, line) => group.reduce((s, k) => s + C.abs2(overlap(vectors, k, old, line)), 0)));
  const takes = groups.map(() => []);
  const taken = new Array(n).fill(false);
  let clear = 1;
  for (let k = 0; k < n; k++) {
    let [best, g, line] = [-1, 0, 0];
    shares.forEach((row, i) => {
      if (takes[i].length === groups[i].length) return;
      row.forEach((share, j) => { if (!taken[j] && share > best) [best, g, line] = [share, i, j]; });
    });
    clear = Math.min(clear, best);
    takes[g].push(line);
    taken[line] = true;
  }
  const out = { values: new Float64Array(n), vectors: zeros(n * n) };
  const u = out.vectors;
  const add = (line, [x, y], from, k) => {
    for (let q = 0; q < n * n; q += n) {
      u.re[q + line] += x * from.re[q + k] - y * from.im[q + k];
      u.im[q + line] += x * from.im[q + k] + y * from.re[q + k];
    }
  };
  groups.forEach((group, g) => {
    takes[g].sort((a, b) => a - b).forEach((line, i) => {
      out.values[line] = values[group[i]];
      for (const k of group) add(line, overlap(vectors, k, old, line), vectors, k);
      for (const other of takes[g].slice(0, i)) add(line, C.scale(overlap(u, other, u, line), -1), u, other);
      const by = 1 / Math.sqrt(overlap(u, line, u, line)[0]);
      for (let q = line; q < n * n; q += n) {
        u.re[q] *= by;
        u.im[q] *= by;
      }
    });
  });
  return { ...out, clear };
}
const widestLevel = (...lists) => Math.max(...lists.map((list) => Math.max(...Array.from(list, Math.abs))));
/** Whether no two levels have changed places. */
function keepsOrder(a, b, close) {
  for (let i = 0; i < a.length; i++) {
    for (let j = 0; j < i; j++) {
      const [x, y] = [a[i] - a[j], b[i] - b[j]];
      if (x * y < 0 && Math.abs(x) > close && Math.abs(y) > close) return false;
    }
  }
  return true;
}

const levels = Object.freeze({
  evolve({ H, psi, times: at, hbar = 1, start = 0, step = null }) {
    let state = stateOf(psi, "psi");
    const n = state.re.length;
    positive({ hbar });
    if (step !== null) positive({ step });
    const all = Float64Array.from(at);
    if (!Number.isFinite(start) || !all.every((v, i) => Number.isFinite(v) && v >= (i ? all[i - 1] : start))) {
      throw new RangeError("times must be a list of times from the start on that never go back");
    }
    const span = all.length ? all[all.length - 1] - start : 0;
    if (step !== null && span + step === span) throw new RangeError("step is too short to count beside the time from the start to the last of the times");
    const most = step ?? span / 100;
    const size = Math.sqrt(sizeOf(state));
    let [from, d] = [start, most];
    return Array.from(all, (time) => {
      // The way to each time counts from the one before, because a short step added to a large time would be rounded, or lost.
      let now = 0;
      const until = time - from;
      while (now < until) {
        const rest = until - now;
        const h = Math.min(d, rest);
        const here = [0.5 - NODE, 0.5, 0.5 + NODE].map((s) => hermitian(H(from + (now + h * s)), "H", n));
        const [fine, rough] = magnus(here, h / hbar);
        const error = Math.sqrt(sizeOf(times(blend([1, fine], [-1, rough]), state))) / size;
        if (!Number.isFinite(error)) throw new RangeError("H is too large");
        const change = error > 0 ? Math.min(4, Math.max(0.2, 0.9 * (STEP_ERROR / error) ** 0.2)) : 4;
        if (error > STEP_ERROR && h > 1e-13 * span) {
          d = h * change;
          continue;
        }
        state = turned(fine, state);
        now = h === rest ? until : now + h;
        // A step cut short by the time asked for says nothing about the next, unless it was too long already.
        if (h !== rest || change < 1) d = Math.min(most, h * change);
      }
      from = time;
      return { re: state.re.slice(), im: state.im.slice() };
    });
  },
  follow({ H, values }) {
    const places = Float64Array.from(values);
    if (!places.length || !places.every(Number.isFinite)) throw new RangeError("values must be a list of finite numbers");
    const at = (x) => hermitianEigen(hermitian(H(x), "H"));
    const go = (a, here, b, there, close) => {
      // The places still ahead, the nearest last. H may jump, and only numbers with none between them end the search then: a thousand halvings.
      for (const ahead = [[b, there]]; ahead.length; ) {
        const [to, then] = ahead[ahead.length - 1];
        const next = lineUp(here.vectors, then, close);
        const middle = (a + to) / 2;
        if ((next.clear >= CLEAR && keepsOrder(here.values, next.values, close)) || !(Math.min(a, to) < middle && middle < Math.max(a, to))) {
          [a, here] = [to, next];
          ahead.pop();
        } else ahead.push([middle, at(middle)]); // Two of them may have met on the way, or only come near each other: look closer.
      }
      return here;
    };
    let here = at(places[0]);
    const close = CLOSE * widestLevel(here.values);
    if (places.length > 1 && here.values.some((v, k) => k && v - here.values[k - 1] <= close)) {
      // Equal at the start: what they are just after tells them apart.
      here = lineUp(at(places[0] + 1e-4 * (places[1] - places[0])).vectors, here, close);
    }
    const out = [here];
    for (let i = 1; i < places.length; i++) {
      const there = at(places[i]);
      out.push(go(places[i - 1], out[i - 1], places[i], there, CLOSE * widestLevel(out[i - 1].values, there.values)));
    }
    return { values: out.map((v) => v.values), vectors: out.map((v) => v.vectors) };
  },
});

// --- perturbation theory ---------------------------------------------------------------------------------------------------------------
const SAME = 1e-9; // levels closer than this share of the largest distance between two count as equal
const MOST_ORDERS = 200;
const LEAST_ORDERS = 8; // that say how far a series reaches
/** a·b for a flat matrix of `rows` × `inner` and one of `inner` × `cols`, times `by` and added to `out`. */
function addProduct(out, a, b, rows, inner, cols, by = 1) {
  for (let i = 0; i < rows; i++) {
    for (let k = 0; k < inner; k++) {
      const [x, y] = [by * a.re[i * inner + k], by * a.im[i * inner + k]];
      if (x === 0 && y === 0) continue;
      for (let j = 0, q = k * cols, to = i * cols; j < cols; j++, q++, to++) {
        out.re[to] += x * b.re[q] - y * b.im[q];
        out.im[to] += x * b.im[q] + y * b.re[q];
      }
    }
  }
  return out;
}
/** The adjoint of a flat matrix of `rows` × `cols`. */
function turnedOver({ re, im }, rows, cols) {
  const out = zeros(rows * cols);
  for (let i = 0; i < rows; i++) {
    for (let j = 0; j < cols; j++) {
      out.re[j * rows + i] = re[i * cols + j];
      out.im[j * rows + i] = -im[i * cols + j];
    }
  }
  return out;
}
/** The levels of H0, ascending, its states as columns, and V between them. */
function between(H0, V, level) {
  const a = hermitian(H0, "H0");
  const b = hermitian(V, "V");
  const { n } = a;
  if (b.n !== n) throw new RangeError(`V must have ${n} rows, got ${b.n}`);
  countOf({ level }, 0, n - 1);
  const { values, vectors } = hermitianEigen(a);
  const pushed = addProduct(zeros(n * n), b, vectors, n, n, n);
  return { n, values, vectors, v: addProduct(zeros(n * n), turnedOver(vectors, n, n), pushed, n, n, n), same: SAME * (values[n - 1] - values[0]) };
}
/** The coefficients of a product of two series of matrices, as far as both go. */
const seriesProduct = (a, b, rows, inner, cols) => a.map((_, k) => {
  const out = zeros(rows * cols);
  for (let j = 0; j <= k; j++) addProduct(out, a[j], b[k - j], rows, inner, cols);
  return out;
});
const unitMatrix = (n) => {
  const out = zeros(n * n);
  for (let i = 0; i < n; i++) out.re[i * (n + 1)] = 1;
  return out;
};
/** What `expand` gives. */
class Series {
  constructor(levels, h, states) {
    const size = levels.length;
    Object.assign(this, { levels, h, states, order: h.length - 1 });
    this.energies = Float64Array.from(h, ({ re }) => levels.reduce((s, _, i) => s + re[i * (size + 1)], 0));
  }
  at(strength, { order = this.order } = {}) {
    countOf({ order }, 0, this.order);
    if (!Number.isFinite(strength)) throw new RangeError("strength must be finite");
    const summed = (list) => {
      const out = { re: list[order].re.slice(), im: list[order].im.slice() };
      for (let k = order - 1; k >= 0; k--) {
        for (let q = 0; q < out.re.length; q++) {
          out.re[q] = list[k].re[q] + strength * out.re[q];
          out.im[q] = list[k].im[q] + strength * out.im[q];
        }
      }
      return out;
    };
    const size = this.levels.length;
    const { values, vectors: turn } = hermitianEigen(hermitian(summed(this.h), "the sum"));
    const states = summed(this.states);
    const n = states.re.length / size;
    const vectors = addProduct(zeros(n * size), states, turn, n, size, size);
    for (let j = 0; j < size; j++) {
      const sizes = Array.from({ length: n }, (_, i) => Math.hypot(vectors.re[i * size + j], vectors.im[i * size + j]));
      const top = Math.max(...sizes);
      const lead = sizes.findIndex((v) => v > (1 - 1e-6) * top) * size + j; // real and positive, as in matrix.eigh
      const by = 1 / (Math.hypot(...sizes) * Math.hypot(vectors.re[lead], vectors.im[lead]));
      const [x, y] = [vectors.re[lead] * by, -vectors.im[lead] * by];
      for (let q = j; q < n * size; q += size) [vectors.re[q], vectors.im[q]] = [vectors.re[q] * x - vectors.im[q] * y, vectors.re[q] * y + vectors.im[q] * x];
    }
    return { values, vectors };
  }
}
/**
 * The nearest singular points, r·e^{±iφ}, of a series whose coefficients c_k go as k^{−3/2}·cos(kφ + …)/r^k, as they do near a square root:
 * [r, φ]. Then a_k = c_k·k^{3/2} has a_k = s·a_{k−1} − q·a_{k−2}, and s and q come from the last orders by least squares.
 */
function nearestPoints(c) {
  const last = c.length - 1;
  const h = Math.max(3, Math.floor(last / 4));
  const most = (from, to) => c.slice(from, to).reduce((m, v) => Math.max(m, Math.abs(v)), 0);
  const [before, after] = [most(last - 2 * h + 1, last - h + 1), most(last - h + 1, last + 1)];
  if (after === 0) return [Infinity, 0];
  const grows = before > 0 ? (Math.log(after) - Math.log(before)) / h : 0; // the power goes out first, so that the numbers left are of one size
  const a = Array.from(c.slice(last - 2 * h), (v, i) => Math.max(last - 2 * h + i, 1) ** 1.5 * (v / after) * Math.exp(-grows * (i - 2 * h)));
  let [aa, ab, bb, ay, by] = [0, 0, 0, 0, 0];
  for (let i = 2; i < a.length; i++) {
    aa += a[i - 1] * a[i - 1];
    ab -= a[i - 1] * a[i - 2];
    bb += a[i - 2] * a[i - 2];
    ay += a[i - 1] * a[i];
    by -= a[i - 2] * a[i];
  }
  const det = aa * bb - ab * ab;
  const [s, q] = det > 1e-12 * (aa + bb) ** 2 ? [(ay * bb - by * ab) / det, (aa * by - ab * ay) / det] : [aa > 0 ? ay / aa : 0, 0];
  const under = (s * s) / 4 - q;
  const [root, angle] = under < 0 ? [Math.sqrt(q), Math.atan2(Math.sqrt(-under), s / 2)] : [Math.abs(s) / 2 + Math.sqrt(under), s >= 0 ? 0 : Math.PI];
  return [root > 0 ? Math.exp(-grows) / root : Infinity, angle];
}

const perturb = Object.freeze({
  expand(H0, V, { level, order = 2, within = 0 }) {
    const { n, values, vectors, v, same } = between(H0, V, level);
    countOf({ order }, 0, MOST_ORDERS);
    if (!(within >= 0)) throw new RangeError(`within must not be negative, got ${within}`);
    let [first, last] = [level, level];
    while (first > 0 && (values[level] - values[first - 1] <= within || values[first] - values[first - 1] <= same)) first--;
    while (last < n - 1 && (values[last + 1] - values[level] <= within || values[last + 1] - values[last] <= same)) last++;
    const size = last - first + 1;
    // Bloch's way: (H0 + sV)Ω = Ωa, where Ω is 1 among the levels themselves. What Ω has of the others goes order by order.
    const omega = [zeros(n * size)];
    const a = [zeros(size * size)];
    for (let i = 0; i < size; i++) {
      omega[0].re[(first + i) * size + i] = 1;
      a[0].re[i * (size + 1)] = values[first + i];
    }
    for (let k = 1; k <= order; k++) {
      const pushed = addProduct(zeros(n * size), v, omega[k - 1], n, n, size);
      a.push({ re: pushed.re.slice(first * size, (last + 1) * size), im: pushed.im.slice(first * size, (last + 1) * size) });
      for (let j = 1; j < k; j++) addProduct(pushed, omega[j], a[k - j], n, size, size, -1);
      for (let i = 0; i < n; i++) {
        for (let j = 0; j < size; j++) {
          const by = i < first || i > last ? 1 / (values[first + j] - values[i]) : 0;
          pushed.re[i * size + j] *= by;
          pushed.im[i * size + j] *= by;
        }
      }
      omega.push(pushed);
    }
    // Ω†Ω = x² with x Hermitian. Then Ωx⁻¹ has orthonormal columns, and x a x⁻¹ is Hermitian, in every order.
    const overlap = seriesProduct(omega.map((w) => turnedOver(w, n, size)), omega, size, n, size);
    const [x, y] = [[unitMatrix(size)], [unitMatrix(size)]];
    for (let k = 1; k <= order; k++) {
      const next = overlap[k];
      for (let j = 1; j < k; j++) addProduct(next, x[j], x[k - j], size, size, size, -1);
      x.push(scaled(next, 0.5));
      const back = zeros(size * size);
      for (let j = 1; j <= k; j++) addProduct(back, x[j], y[k - j], size, size, size, -1);
      y.push(back);
    }
    const h = seriesProduct(seriesProduct(x, a, size, size, size), y, size, size, size).map((m) => {
      const over = turnedOver(m, size, size);
      return { re: m.re.map((w, q) => (w + over.re[q]) / 2), im: m.im.map((w, q) => (w + over.im[q]) / 2) };
    });
    const states = seriesProduct(omega, y, n, size, size).map((w) => addProduct(zeros(n * size), vectors, w, n, n, size));
    if (![...h, ...states].every(({ re, im }) => re.every(Number.isFinite) && im.every(Number.isFinite))) {
      throw new RangeError("the coefficients are too large for numbers: take a lower order or a smaller V");
    }
    return new Series(Array.from({ length: size }, (_, i) => first + i), h, states);
  },
  mixing(H0, V, { level }) {
    const { n, values, v, same } = between(H0, V, level);
    const others = Array.from({ length: n }, (_, i) => i).filter((i) => i !== level);
    const gaps = others.map((i) => values[level] - values[i]);
    if (gaps.some((gap) => Math.abs(gap) <= same)) throw new RangeError("another level has the same energy: `expand` takes them together");
    const amplitudes = {
      re: Float64Array.from(others, (i, k) => v.re[i * n + level] / gaps[k]), im: Float64Array.from(others, (i, k) => v.im[i * n + level] / gaps[k]),
    };
    return { levels: others, amplitudes, parts: Float64Array.from(gaps, (gap, k) => gap * (amplitudes.re[k] ** 2 + amplitudes.im[k] ** 2)) };
  },
  radius(coefficients) {
    const c = Float64Array.from(coefficients);
    if (c.length <= LEAST_ORDERS || !c.every(Number.isFinite)) {
      throw new RangeError(`coefficients must be a list of finite numbers, those of the orders 0 to ${LEAST_ORDERS} at least`);
    }
    const top = c.slice(1).reduce((m, v) => Math.max(m, Math.abs(v)), 0);
    // A series in the square of the strength: two pairs of points, so take the square for the variable.
    const even = c.length > 2 * LEAST_ORDERS && c.every((v, k) => k % 2 === 0 || Math.abs(v) <= 1e-12 * top);
    const short = c.length - Math.floor(c.length / 6);
    const part = (list) => (even ? list.filter((_, k) => k % 2 === 0) : list);
    let [[r, angle], [other]] = [nearestPoints(part(c)), nearestPoints(part(c.slice(0, short)))];
    if (even) [r, other, angle] = [Math.sqrt(r), Math.sqrt(other), angle / 2];
    return { radius: r, angle, error: r === other ? 0 : Math.abs(r - other) };
  },
});

// --- bosons on a few sites -----------------------------------------------------------------------------------------------------------
const MOST_STATES = 10000;
const MOST_SITES = 200;
/** All ways to put the atoms on the sites, those with the most on the first site first. */
function occupations(atoms, sites) {
  if (sites === 1) return [[atoms]];
  return Array.from({ length: atoms + 1 }, (_, n) => occupations(n, sites - 1).map((rest) => [atoms - n, ...rest])).flat();
}
class Chain {
  constructor({ atoms, sites, J = 1, U = 0, ring = false, hbar = 1 }) {
    positiveInt({ atoms, sites });
    positive({ hbar });
    if (!(Number.isFinite(J) && J >= 0 && Number.isFinite(U))) throw new RangeError("J and U must be finite, and J not negative");
    if (sites > MOST_SITES) throw new RangeError(`at most ${MOST_SITES} sites, got ${sites}`);
    let count = 1;
    for (let k = 1; k < sites && count <= MOST_STATES; k++) count = (count * (atoms + k)) / k;
    if (count > MOST_STATES) throw new RangeError(`more than ${MOST_STATES} states`);
    Object.assign(this, { atoms, sites, J, U, ring, hbar, states: occupations(atoms, sites) });
    this._place = new Map(this.states.map((n, i) => [n.join(), i]));
    this._levels = Float64Array.from(this.states, (n) => (U / 2) * n.reduce((s, v) => s + v * (v - 1), 0));
    const bonds = Array.from({ length: sites - 1 }, (_, i) => [i, i + 1]);
    if (ring && sites > 2) bonds.push([sites - 1, 0]);
    this._hops = bonds.flatMap(([a, b]) => [...this._hop(a, b), ...this._hop(b, a)]).map(([to, from, by]) => [to, from, J * by]);
  }
  /** a_i†a_j: which state comes of which, and by how much, for two different sites. */
  _hop(i, j) {
    return this.states.flatMap((n, from) => {
      if (!n[j]) return [];
      const after = n.slice();
      after[j]--;
      after[i]++;
      return [[this._place.get(after.join()), from, Math.sqrt(n[j] * after[i])]];
    });
  }
  _state(psi) {
    const v = stateOf(psi, "psi", this.states.length);
    return scaled(v, 1 / Math.sqrt(sizeOf(v)));
  }
  _act(x, levels) {
    const out = x.map((v, i) => levels[i] * v);
    for (const [to, from, by] of this._hops) out[to] -= by * x[from];
    return out;
  }
  /** Lanczos, from the even sum of all states: with J > 0 the ground state is positive everywhere, so that sum has something of it. */
  ground() {
    const size = this.states.length;
    const dot = (a, b) => {
      let s = 0;
      for (let i = 0; i < size; i++) s += a[i] * b[i];
      return s;
    };
    const basis = [new Float64Array(size).fill(1 / Math.sqrt(size))];
    const [along, beside] = [[], []];
    const reach = widestLevel(this._levels) + 4 * this.J * this.atoms;
    for (;;) {
      const last = basis[basis.length - 1];
      const w = this._act(last, this._levels);
      along.push(dot(w, last));
      for (let pass = 0; pass < 2; pass++) {
        for (const v of basis) {
          const s = dot(v, w);
          for (let i = 0; i < size; i++) w[i] -= s * v[i];
        }
      }
      const rest = Math.sqrt(dot(w, w));
      const n = basis.length;
      const one = Float64Array.from({ length: n * n }, (_, q) => (q % (n + 1) === 0 ? 1 : 0));
      const { values, vector } = tridiagonalEigen(Float64Array.from(along), Float64Array.from([...beside, 0]), one);
      const mix = vector(0);
      if (rest * Math.abs(mix[n - 1]) <= 1e-15 * reach || n === size) {
        const psi = new Float64Array(size);
        basis.forEach((v, k) => v.forEach((x, i) => (psi[i] += mix[k] * x)));
        const by = (psi.reduce((s, v) => s + v, 0) < 0 ? -1 : 1) / Math.sqrt(dot(psi, psi));
        return { energy: values[0], psi: psi.map((v) => v * by) };
      }
      beside.push(rest);
      basis.push(w.map((v) => v / rest));
    }
  }
  evolve(psi, t) {
    let at = stateOf(psi, "psi", this.states.length);
    const each = typeof t === "number" ? [t] : Array.from(t);
    if (!each.every(Number.isFinite)) throw new RangeError("t must be finite");
    const middle = (this._levels.reduce((a, b) => Math.max(a, b)) + this._levels.reduce((a, b) => Math.min(a, b))) / 2;
    const levels = this._levels.map((v) => (v - middle) / this.hbar);
    const sums = levels.map(Math.abs);
    for (const [to, , by] of this._hops) sums[to] += by / this.hbar;
    const rate = sums.reduce((a, b) => Math.max(a, b));
    const hops = this._hops.map(([to, from, by]) => [to, from, by / this.hbar]);
    const act = ({ re, im }) => { // −iH/ħ
      const out = { re: im.map((v, i) => levels[i] * v), im: re.map((v, i) => -levels[i] * v) };
      for (const [to, from, by] of hops) {
        out.re[to] -= by * im[from];
        out.im[to] += by * re[from];
      }
      return out;
    };
    let now = 0;
    const out = new Array(each.length);
    for (const i of each.map((_, k) => k).sort((a, b) => each[a] - each[b])) {
      const parts = Math.ceil((rate * Math.abs(each[i] - now)) / REACH);
      for (let k = 0; k < parts; k++) at = series(act, at, (each[i] - now) / parts).total;
      now = each[i];
      const [c, s] = C.expi((-middle * now) / this.hbar);
      out[i] = { re: at.re.map((v, k) => v * c - at.im[k] * s), im: at.im.map((v, k) => v * c + at.re[k] * s) };
    }
    return typeof t === "number" ? out[0] : out;
  }
  numbers(psi) {
    const { re, im } = this._state(psi);
    const out = new Float64Array(this.sites);
    this.states.forEach((n, i) => n.forEach((v, site) => (out[site] += v * (re[i] * re[i] + im[i] * im[i]))));
    return out;
  }
  variance(psi) {
    const { re, im } = this._state(psi);
    const mean = this.numbers(psi);
    const out = new Float64Array(this.sites);
    this.states.forEach((n, i) => n.forEach((v, site) => (out[site] += (v - mean[site]) ** 2 * (re[i] * re[i] + im[i] * im[i]))));
    return out;
  }
  coherence(psi) {
    const { re, im } = this._state(psi);
    const { sites } = this;
    const out = zeros(sites * sites);
    this.numbers(psi).forEach((v, i) => (out.re[i * (sites + 1)] = v));
    for (let i = 0; i < sites; i++) {
      for (let j = 0; j < i; j++) {
        let [x, y] = [0, 0];
        for (const [to, from, by] of this._hop(i, j)) {
          x += by * (re[to] * re[from] + im[to] * im[from]);
          y += by * (re[to] * im[from] - im[to] * re[from]);
        }
        out.re[i * sites + j] = out.re[j * sites + i] = x;
        out.im[i * sites + j] = y;
        out.im[j * sites + i] = -y;
      }
    }
    return out;
  }
  momentum(psi, k) {
    const { sites } = this;
    const c = this.coherence(psi);
    return mapX(k, (v) => {
      let sum = 0;
      for (let i = 0; i < sites; i++) for (let j = 0; j < sites; j++) sum += c.re[i * sites + j] * Math.cos(v * (i - j)) - c.im[i * sites + j] * Math.sin(v * (i - j));
      return sum / sites;
    });
  }
}
const hubbard = Object.freeze({
  chain: (opts) => new Chain(opts),
  lobe(mu, { filling = 1 } = {}) {
    positiveInt({ filling });
    return mapX(mu, (v) => (v >= filling - 1 && v <= filling ? ((filling - v) * (v - filling + 1)) / (1 + v) : 0));
  },
});

// --- uncertainty: errors carried through any calculation --------------------------------------------------------------------
const STEP = 0.1; // of an error: how far the derivative looks to either side, and twice as far
// Where five points stand for a normal distribution, in standard deviations, and what each weighs: exact for powers up to the ninth.
const NEAR = Math.sqrt(5 - Math.sqrt(10));
const FAR = Math.sqrt(5 + Math.sqrt(10));
const FIVE = [[NEAR, (7 + 2 * Math.sqrt(10)) / 60], [-NEAR, (7 + 2 * Math.sqrt(10)) / 60], [FAR, (7 - 2 * Math.sqrt(10)) / 60], [-FAR, (7 - 2 * Math.sqrt(10)) / 60]];
const SHARES = [0.15865525393145705, 0.8413447460685429]; // of a normal distribution, below −σ and below +σ
const allErrors = (errors) => errors.every((v) => v >= 0 && Number.isFinite(v));

const ROUNDING = 1e-15; // as a share of the largest number that goes in: less than this is nothing
/**
 * The lower triangle L with LLᵀ = cov, as rows. A direction without spread gives a column of zeros. Where next to nothing is left of a
 * direction, it counts if the rest of the matrix agrees with it, and as the rounding of the matrix if not.
 */
function rootOf(cov) {
  const n = cov.length;
  const like = (a, b) => Math.abs(a - b) <= 1e-9 * Math.abs(b);
  if (cov.some((row, i) => row.length !== n || row.some((v, j) => !Number.isFinite(v) || !like(v, cov[j][i])))) {
    throw new RangeError("a covariance matrix must be square, symmetric and finite");
  }
  const size = cov.map((row, i) => Math.sqrt(Math.max(row[i], 0)));
  const L = cov.map(() => new Float64Array(n));
  for (let j = 0; j < n; j++) {
    const less = (i, m) => {
      let v = cov[i][m];
      for (let k = 0; k < j; k++) v -= L[i][k] * L[m][k];
      return v;
    };
    const rest = (i) => less(i, j);
    const left = rest(j);
    const slack = 1e-10 * size[j] * size[j];
    const agrees = () => cov.every((_, i) => i <= j || rest(i) ** 2 / left <= less(i, i) + 1e-10 * size[i] * size[i]);
    if (left > slack || (left > (j + 1) * ROUNDING * size[j] * size[j] && agrees())) {
      L[j][j] = Math.sqrt(left);
      for (let i = j + 1; i < n; i++) L[i][j] = rest(i) / L[j][j];
    } else if (left < -slack || L.some((_, i) => i > j && Math.abs(rest(i)) > 1e-5 * size[j] * size[i])) {
      throw new RangeError("no set of errors has this covariance matrix: it is not positive");
    }
  }
  return L;
}
// How far apart x − by and x + by are, once rounded.
const apart = (x, by) => x + by - (x - by);
function errorsOf(values, errors) {
  const got = readErrors(values, errors);
  if (got.x.some((v, i) => got.sigma[i] > 0 && apart(v, STEP * got.sigma[i]) === 0)) {
    throw new RangeError("an error is too small beside its value to be told from none: give the value from a nearer origin, or an error of 0");
  }
  return got;
}
function readErrors(values, errors) {
  const x = typeof values === "number" ? [values] : Array.from(values);
  if (x.length === 0 || !x.every(Number.isFinite)) throw new RangeError("values must be a list of finite numbers");
  const given = typeof errors === "number" ? [errors] : Array.from(errors);
  if (given.length !== x.length) throw new RangeError("errors must hold one number for each value, or be their covariance matrix, as a list of rows");
  if (given.every((v) => typeof v === "number")) {
    if (!allErrors(given)) throw new RangeError("errors must not be negative");
    return { x, sigma: given, L: given.map((v, i) => Float64Array.from(given, (_, j) => (i === j ? v : 0))) };
  }
  const cov = given.map((row) => Array.from(row));
  return { x, L: rootOf(cov), sigma: cov.map((row, i) => Math.sqrt(Math.max(row[i], 0))) };
}
/** The function, giving its real numbers as a list whose length may not change. */
function asked(f, x) {
  let count = null;
  const at = (point) => {
    const got = f(...point);
    const list = typeof got === "number" ? [got] : ArrayBuffer.isView(got) || Array.isArray(got) ? Array.from(got) : [];
    if (list.length === 0 || !list.every((v) => typeof v === "number")) throw new RangeError("f must give a real number or a list of them");
    count ??= typeof got === "number" ? -1 : list.length;
    if (count !== (typeof got === "number" ? -1 : list.length)) throw new RangeError("f must give as many numbers each time");
    return list;
  };
  const finite = (point) => {
    const list = at(point);
    if (!list.every(Number.isFinite)) throw new RangeError(`f gives ${list} at ${point}, which lies within the errors`);
    return list;
  };
  return { at, finite, centre: finite(x), one: count === -1 };
}
function byDerivative({ at, finite, centre }, x, sigma, L) {
  const outputs = centre.map((_, o) => o);
  const moved = (by) => x.map((v, i) => v + by(i));
  // What a whole error in each input changes, on the tangent.
  const slope = x.map((_, i) => {
    if (sigma[i] === 0) return outputs.map(() => 0);
    const [a, b, c, d] = [1, -1, 2, -2].map((s) => finite(moved((k) => (k === i ? s * STEP * sigma[i] : 0))));
    const [near, far] = [STEP * sigma[i], 2 * STEP * sigma[i]].map((by) => apart(x[i], by));
    return outputs.map((o) => (sigma[i] * ((4 * (a[o] - b[o])) / near - (c[o] - d[o]) / far)) / 3);
  });
  const along = x.map((_, j) => outputs.map((o) => x.reduce((sum, _x, i) => sum + (sigma[i] > 0 ? (L[i][j] * slope[i][o]) / sigma[i] : 0), 0)));
  // How far f strays from its tangent, along each direction of the errors and where two of them go together.
  const used = x.map((_, j) => j).filter((j) => L.some((row) => row[j] !== 0));
  const square = outputs.map(() => 0);
  const shift = outputs.map(() => 0);
  const size = centre.map(Math.abs);
  let stray;
  try {
    const beside = [];
    for (const j of used) {
      const there = FIVE.map(([z]) => at(moved((i) => z * L[i][j])));
      beside[j] = there[0];
      for (const o of outputs) {
        let [mean, mean2] = [0, 0];
        FIVE.forEach(([z, w], k) => {
          const off = there[k][o] - centre[o] - z * along[j][o];
          size[o] = Math.max(size[o], Math.abs(there[k][o]));
          mean += w * off;
          mean2 += w * off * off;
        });
        shift[o] += mean;
        square[o] += mean2 - mean * mean;
      }
    }
    used.forEach((j, a) => used.slice(a + 1).forEach((k) => {
      const both = at(moved((i) => NEAR * (L[i][j] + L[i][k])));
      for (const o of outputs) square[o] += ((both[o] - beside[j][o] - beside[k][o] + centre[o]) / (NEAR * NEAR)) ** 2;
    }));
    stray = outputs.map((o) => {
      const v = Math.sqrt(Math.max(square[o] + shift[o] ** 2, 0));
      return Number.isNaN(v) ? Infinity : v;
    });
  } catch (error) {
    if (!(error instanceof RangeError)) throw error;
    stray = outputs.map(() => Infinity); // f does not accept what lies within the errors
  }
  const spread = outputs.map((o) => Math.sqrt(along.reduce((sum, d) => sum + d[o] ** 2, 0)));
  // Where all that f does is lost in the rounding, which the short step of the derivative magnifies, f counts as constant.
  const share = outputs.map((o) => (stray[o] <= ROUNDING * size[o] && spread[o] <= (ROUNDING / STEP) * size[o] ? 0 : stray[o] / spread[o]));
  return { slope, along, stray, spread, share };
}
const uncertainty = Object.freeze({
  /** The covariance matrix, as a list of rows, of these errors with this correlation matrix. */
  covariance(errors, correlation) {
    const s = Array.from(errors);
    const rows = Array.from(correlation, (row) => Array.from(row));
    if (!allErrors(s)) throw new RangeError("errors must be a list of numbers that are not negative");
    if (rows.length !== s.length || rows.some((row, i) => row.length !== s.length || row[i] !== 1)) {
      throw new RangeError("correlation must be a square matrix, as large as errors is long, with 1 on its diagonal");
    }
    const out = rows.map((row, i) => Float64Array.from(row, (v, j) => v * s[i] * s[j]));
    rootOf(out);
    return out;
  },
  propagate(f, values, errors, { method = "auto", tolerance = 0.1, samples = 2000, random = Math.random } = {}) {
    if (!["auto", "derivative", "sampling"].includes(method)) throw new RangeError(`method must be "auto", "derivative" or "sampling", got ${method}`);
    if (!(tolerance >= 0)) throw new RangeError(`tolerance must not be negative, got ${tolerance}`);
    if (!Number.isInteger(samples) || samples < 10) throw new RangeError(`samples must be a whole number from 10, got ${samples}`);
    const { x, sigma, L } = errorsOf(values, errors);
    const ask = asked(f, x);
    const { centre, one } = ask;
    const outputs = centre.map((_, o) => o);
    const list = (v) => (one ? v[0] : Float64Array.from(v));
    const matrix = (entry) => (one ? entry(0, 0) : outputs.map((a) => Float64Array.from(outputs, (b) => entry(a, b))));
    let about = { nonlinearity: null, linear: null, contributions: null };
    if (method !== "sampling") {
      const { slope, along, stray, spread, share } = byDerivative(ask, x, sigma, L);
      const linear = share.every((v) => v <= tolerance);
      about = { nonlinearity: list(share), linear, contributions: one ? Float64Array.from(slope, (row) => Math.abs(row[0])) : slope.map((row) => Float64Array.from(row, Math.abs)) };
      if (linear || method === "derivative") {
        return {
          value: list(centre), sigma: list(spread), low: list(outputs.map((o) => centre[o] - spread[o])), high: list(outputs.map((o) => centre[o] + spread[o])),
          mean: list(centre), method: "derivative", sigmaError: list(stray), ...about, covariance: matrix((a, b) => along.reduce((sum, d) => sum + d[a] * d[b], 0)),
        };
      }
    }
    // Pairs of normal numbers from pairs of even ones (Box and Muller).
    let spare = null;
    const normal = () => {
      if (spare !== null) {
        const v = spare;
        spare = null;
        return v;
      }
      const [u, v] = [drawn(random), drawn(random)];
      const r = Math.sqrt(-2 * Math.log(1 - u));
      spare = r * Math.sin(2 * PI * v);
      return r * Math.cos(2 * PI * v);
    };
    const y = [];
    for (let s = 0; s < samples; s++) {
      const z = x.map(normal);
      y.push(ask.finite(x.map((v, i) => v + z.reduce((sum, w, j) => sum + L[i][j] * w, 0))));
    }
    const over = (g) => y.reduce((sum, row) => sum + g(row), 0);
    // Counted from the first sample, so that a large offset costs no digits.
    const lead = outputs.map((o) => over((row) => row[o] - y[0][o]) / samples);
    const mean = outputs.map((o) => y[0][o] + lead[o]);
    const off = (row, o) => row[o] - y[0][o] - lead[o];
    const cov = (a, b) => over((row) => off(row, a) * off(row, b)) / (samples - 1);
    const spread = outputs.map((o) => Math.sqrt(cov(o, o)));
    const doubt = outputs.map((o) => {
      const second = (spread[o] ** 2 * (samples - 1)) / samples;
      return second > 0 ? spread[o] * Math.sqrt(Math.max(over((row) => off(row, o) ** 4) / samples / second ** 2 - 1, 0) / (4 * samples)) : 0;
    });
    const [low, high] = SHARES.map((share) => outputs.map((o) => {
      const sorted = Float64Array.from(y, (row) => row[o]).sort();
      const at = share * (samples - 1);
      const i = Math.floor(at);
      return sorted[i] + (at - i) * (sorted[i + 1] - sorted[i]);
    }));
    return {
      value: list(centre), sigma: list(spread), low: list(low), high: list(high), mean: list(mean), method: "sampling", sigmaError: list(doubt), ...about, covariance: matrix(cov),
    };
  },
});

// --- conventions: textbook choices, translated to and from the library's (spec/conventions.md) -------------------------------------
// For each quantity what the names stand for: the value is A·v^p, with v in the library's convention, which comes first.
const TRANSLATIONS = {
  gaussian_width: { sigma: [1, 1], amplitude: [Math.SQRT2, 1], waist: [2, 1], fwhm: [2 * Math.sqrt(2 * Math.LN2), 1], exponent: [0.25, -2] },
  size: { width: [1, 1], half_width: [0.5, 1] },
  frequency: { angular: [1, 1], cycles: [1 / (2 * PI), 1], period: [2 * PI, -1] },
  rabi: { full: [1, 1], half: [0.5, 1], cycles: [1 / (2 * PI), 1] },
  detuning: { light_minus_atom: [1, 1], atom_minus_light: [-1, 1] },
  decay: { population: [1, 1], amplitude: [0.5, 1], lifetime: [1, -1], half_life: [Math.LN2, -1], linewidth: [1 / (2 * PI), 1] },
  lattice_depth: { full: [1, 1], cosine: [0.5, 1] },
  measurement: { jump: [1, 1], double_commutator: [0.5, 1], record: [4, 1], noise: [0.25, -1] },
};
// Where a well of width w starts, and its width, as shares of what the book calls its size.
const LAYOUTS = { from_zero: [0, 1], centred: [-0.5, 1], half_width: [-1, 2] };
function choose(what, name, among) {
  if (!Object.hasOwn(among, name)) throw new RangeError(`${what} must be one of ${Object.keys(among).join(", ")}, got ${name}`);
  return among[name];
}
/** φ'(q) = factor ∫ψ(x) e^{−i·scale·q·x} dx, and ψ(x) = inverse ∫φ'(q) e^{+i·scale·q·x} dq. */
class FourierConvention {
  constructor(factor, scale) {
    if (!(factor > 0 && Number.isFinite(factor))) throw new RangeError(`factor must be positive, got ${factor}`);
    if (!(scale !== 0 && Number.isFinite(scale))) throw new RangeError(`scale must be a finite number other than 0, got ${scale}`);
    const inverse = Math.abs(scale) / (2 * PI * factor);
    Object.assign(this, { factor, scale, inverse, weight: inverse / factor });
  }
  fromCore(k, phi) {
    return { q: mapX(k, (v) => v / this.scale), phi: timesReal(phi, this.factor * SQRT_2PI) };
  }
  toCore(q, phi) {
    return { k: mapX(q, (v) => v * this.scale), phi: timesReal(phi, 1 / (this.factor * SQRT_2PI)) };
  }
}
function timesReal(v, by) {
  return v.re !== undefined ? { re: mapX(v.re, (a) => a * by), im: mapX(v.im, (a) => a * by) } : mapX(v, (a) => a * by);
}
/** A well of the library, seen from other axes: x_core = x + shift, E = E_core + lift, and a state may have the other sign. */
class PlacedWell {
  constructor(core, start, width, coreStart, lift) {
    Object.assign(this, { core, left: start, right: start + width, shift: coreStart - start, lift, m: core.m, hbar: core.hbar, nMin: 1 });
  }
  _sign() { return 1; }
  energy(n) { return this.core.energy(n) + this.lift; }
  psi(n, x) {
    const sign = this._sign(n);
    const out = this.core.psi(n, mapX(x, (v) => v + this.shift));
    return mapX(out, (v) => sign * v);
  }
}
/** The states of a well that is centred are cos for odd n and +sin for even n, as books write them. */
class PlacedInfiniteWell extends PlacedWell {
  constructor({ size, layout = "from_zero", m = 1, hbar = 1 }) {
    const [start, width] = choose("layout", layout, LAYOUTS);
    positive({ size });
    super(new InfiniteWell({ L: width * size, m, hbar }), start * size, width * size, 0, 0);
    this._turned = layout !== "from_zero";
  }
  _sign(n) { return this._turned && Math.floor(n / 2) % 2 ? -1 : 1; }
  k(n) { return this.core.k(n); }
  meanX(n) { return this.core.meanX(n) - this.shift; }
  sigmaX(n) { return this.core.sigmaX(n); }
  sigmaP(n) { return this.core.sigmaP(n); }
  xMatrix(i, j) { return i === j ? this.meanX(i) : this._sign(i) * this._sign(j) * this.core.xMatrix(i, j); }
}
/** `zero` says where the energy is 0: at the "rim" of the well, as in the library, or at its "bottom". */
class PlacedFiniteWell extends PlacedWell {
  constructor({ V0, size, layout = "half_width", zero = "rim", m = 1, hbar = 1 }) {
    const [start, width] = choose("layout", layout, LAYOUTS);
    const lift = choose("zero", zero, { rim: 0, bottom: 1 });
    positive({ size, V0 });
    super(new FiniteWell({ V0, a: (width * size) / 2, m, hbar }), start * size, width * size, (-width * size) / 2, lift * V0);
    this.count = this.core.count;
  }
}
const conventions = Object.freeze({
  convert(value, quantity, source, target) {
    const table = choose("quantity", quantity, TRANSLATIONS);
    const [a, p] = choose("source", source, table);
    const [b, q] = choose("target", target, table);
    return mapX(value, (v) => {
      if (source === target) return v;
      if (p === 1 && q === 1) return v * (b / a);
      if (!(v > 0)) throw new RangeError(`${quantity} must be positive here, got ${v}`);
      return b * (v / a) ** (q / p);
    });
  },
  /** A convention by its name, or by its own `factor` and `scale`. */
  fourier({ name = "symmetric", sign = -1, hbar = 1, factor = null, scale = null } = {}) {
    positive({ hbar });
    if (sign !== 1 && sign !== -1) throw new RangeError(`sign must be -1 or 1, got ${sign}`);
    const [a, s] = choose("name", name, {
      symmetric: [1 / SQRT_2PI, 1], one_sided: [1, 1], forward: [1 / (2 * PI), 1], cycles: [1, 2 * PI], momentum: [1 / Math.sqrt(2 * PI * hbar), 1 / hbar],
    });
    return new FourierConvention(factor ?? a, -sign * (scale ?? s));
  },
  infiniteWell: (opts) => new PlacedInfiniteWell(opts),
  finiteWell: (opts) => new PlacedFiniteWell(opts),
});

const version = "0.1.0";
return { fft, units, Grid, Grid2D, wells, scatter, packets, fourier, superpose, solve1d, evolve1d, evolve2d, solve2d, phaseSpace, hydrogen, qubit, bell, eraser, ghost, paths, hom, frames, lattice, grover, shor, ions, zeno, hbt, spin, condensate, fermi, teleport, bragg, matrix, density, lindblad, feedback, fluid, field, fock, cavity, cooling, levels, perturb, hubbard, uncertainty, conventions, version };
})();

return { ...m_js_qmkit_js };
};
globalThis.QMKit = BUNDLE();
})();
