// QMKit's demos as one plain script: window.QMKitDemos, and TeXCast components on a TeXCast deck.
// Made by tools/bundle.mjs from demos/bundle.js. Change that, not this.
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
// large spins, a condensate, teleportation, Bragg pulses) as one zero-dependency ES module.
//
// The API is specified in spec/api.md and the conventions in spec/conventions.md. Names are the Python names in
// camelCase; module functions and constructors take one options object, methods take positional arguments.
// Complex scalars are {re, im}; complex arrays are {re: Float64Array, im: Float64Array}. Every function that takes
// a wavefunction also accepts a plain real array.

const PI = Math.PI;
const SQRT_2PI = Math.sqrt(2 * PI);

// --- checks and helpers -----------------------------------------------------------------------------------------------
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
const H = 6.62607015e-34;
const CL = 299792458.0;
const E_CHARGE = 1.602176634e-19;
const ME = 9.1093837139e-31;
const C_NMFS = (CL * 1e9) / 1e15;
const units = Object.freeze({
  NATURAL: Object.freeze({ name: "natural", hbar: 1, h: 2 * PI, c: 1, mE: 1, length: "1", time: "1", energy: "1", mass: "1" }),
  SI: Object.freeze({ name: "SI", hbar: H / (2 * PI), h: H, c: CL, mE: ME, length: "m", time: "s", energy: "J", mass: "kg" }),
  EV_NM_FS: Object.freeze({
    name: "eV-nm-fs",
    hbar: (H / (2 * PI) / E_CHARGE) * 1e15,
    h: (H / E_CHARGE) * 1e15,
    c: C_NMFS,
    mE: (ME * CL * CL) / E_CHARGE / (C_NMFS * C_NMFS),
    length: "nm", time: "fs", energy: "eV", mass: "eV fs^2/nm^2",
  }),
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
      const E = (hbar * l) ** 2 / (2 * m) - V0;
      const kappa = Math.sqrt(Math.max(-2 * m * E, 0)) / hbar;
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

/** Solve a tridiagonal system with partial pivoting (LAPACK dgtsv); zero pivots become tiny. */
function solveTridiagonal(dl, d, du, b) {
  const n = d.length;
  const tiny = 1e-300;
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
    // Inverse iteration from a fixed, non-symmetric start vector.
    let v = Float64Array.from({ length: n }, (_, j) => 1 + 0.5 * Math.sin(1.7 * j + 0.3));
    for (let it = 0; it < 3; it++) {
      const dl = new Float64Array(n - 1).fill(-t);
      const du = new Float64Array(n - 1).fill(-t);
      const dd = Float64Array.from(d, (x) => x - lam);
      solveTridiagonal(dl, dd, du, v);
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

const solve1d = Object.freeze({ eigen, shoot });

// --- evolve1d ---------------------------------------------------------------------------------------------------------------
class SplitStep {
  constructor({ grid, V, dt, m = 1, hbar = 1, mask = null }) {
    if (grid.kind !== "periodic") throw new RangeError("splitStep needs a periodic grid");
    positive({ m, hbar });
    const n = grid.n;
    if (V.length !== n) throw new RangeError(`V must have one value per grid point (${n})`);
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
  }
  step(psi, steps = 1) {
    positiveInt({ steps });
    const { re, im } = asComplex(psi);
    const n = re.length;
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

const evolve1d = Object.freeze({ splitStep: (opts) => new SplitStep(opts), absorbingMask });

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
  constructor({ grid, V, dt, m = 1, hbar = 1, mask = null, A = null }) {
    if (!(grid instanceof Grid2D)) throw new RangeError("evolve2d needs a Grid2D");
    positive({ m, hbar });
    const { nx, ny, size } = grid;
    for (const n of [nx, ny]) {
      if (n < 2 || (n & (n - 1)) !== 0) throw new RangeError(`evolve2d needs a power of two along each axis, got ${n}`);
    }
    if (V.length !== size) throw new RangeError(`V must have one value per grid point (${size})`);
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
    // The first half step of the potential, the half step that closes a run (with the mask), and the two merged between steps.
    this._half = { c: new Float64Array(size), s: new Float64Array(size) };
    this._last = { c: new Float64Array(size), s: new Float64Array(size) };
    this._full = { c: new Float64Array(size), s: new Float64Array(size) };
    this._loss = mask ? Float64Array.from(mask, (w) => 1 - w * w) : null;
    for (let q = 0; q < size; q++) {
      const ph = (-0.5 * V[q] * dt) / hbar;
      const w = mask ? mask[q] : 1;
      this._half.c[q] = Math.cos(ph);
      this._half.s[q] = Math.sin(ph);
      this._last.c[q] = w * this._half.c[q];
      this._last.s[q] = w * this._half.s[q];
      this._full.c[q] = w * Math.cos(2 * ph);
      this._full.s[q] = w * Math.sin(2 * ph);
    }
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
  static #multiply(re, im, { c, s }) {
    for (let q = 0; q < re.length; q++) {
      const r = re[q];
      re[q] = r * c[q] - im[q] * s[q];
      im[q] = r * s[q] + im[q] * c[q];
    }
  }
  #kinetic(re, im) {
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
  #kineticA(re, im) {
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
    SplitStep2D.#multiply(re, im, this._half);
    for (let s = 1; s <= steps; s++) {
      if (gauge) this.#kineticA(re, im);
      else this.#kinetic(re, im);
      // The potential only turns phases, so |ψ|² here is already |ψ|² at the end of the step, before the mask.
      if (absorbed && loss) for (let q = 0; q < size; q++) absorbed[q] += loss[q] * (re[q] * re[q] + im[q] * im[q]);
      SplitStep2D.#multiply(re, im, s < steps ? this._full : this._last);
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
    const reduced = k - G * Math.floor(k / G + 0.5); // into −π/d ≤ k < π/d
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
const spin = Object.freeze({
  rotation({ j, angle }) {
    const n = twiceSpin(j);
    const [c, s] = [Math.cos(angle / 2), Math.sin(angle / 2)];
    let d = Float64Array.of(1);
    // A spin of k halves is k spins of one half, symmetrised: each step adds one more.
    for (let k = 1; k <= n; k++) {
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
      d = next;
    }
    return d;
  },
  kernel(j) {
    const n = twiceSpin(j);
    const dot = (a, b) => a.reduce((sum, v, i) => sum + v * b[i], 0);
    const p = [new Float64Array(n + 1).fill(1 / Math.sqrt(n + 1))];
    const out = new Float64Array(n + 1).fill(1 / (n + 1));
    // The polynomials in m that are orthonormal over its values, each made from the one before and cleaned twice.
    for (let k = 1; k <= n; k++) {
      let v = p[k - 1].map((x, i) => x * (n / 2 - i));
      for (let pass = 0; pass < 2; pass++) {
        for (const q of p) {
          const along = dot(q, v);
          v = v.map((x, i) => x - along * q[i]);
        }
      }
      const norm = Math.sqrt(dot(v, v));
      v = v.map((x) => x / norm);
      p.push(v);
      const weight = Math.sqrt((2 * k + 1) / (n + 1));
      for (let i = 0; i <= n; i++) out[i] += weight * v[i];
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
});

// --- a condensate -----------------------------------------------------------------------------------------------------------------
const ZETA2 = PI ** 2 / 6;
const ZETA3 = 1.2020569031595942;
// ζ(0), ζ(−1), ζ(−3), … over the factorials that go with them, by power of ln z.
const LI2 = [[2, -1 / 4], [3, -1 / 72], [5, 1 / 14400], [7, -1 / 1270080], [9, 1 / 87091200], [11, -1 / 5269017600], [13, 691 / 32760 / 6227020800]];
const LI3 = [[3, -1 / 12], [4, -1 / 288], [6, 1 / 86400], [8, -1 / 10160640], [10, 1 / 870912000], [12, -1 / 63228211200]];
function li(order, z) {
  if (z < 0.5) {
    let out = 0;
    for (let k = 1, power = z; power > 1e-18 * z && k < 80; k++, power *= z) out += power / (order === 2 ? k * k : k * k * k);
    return out;
  }
  const u = Math.log(z);
  if (u === 0) return order === 2 ? ZETA2 : ZETA3;
  let tail = 0;
  for (const [k, c] of order === 2 ? LI2 : LI3) tail += c * u ** k;
  return order === 2 ? ZETA2 + u * (1 - Math.log(-u)) + tail : ZETA3 + ZETA2 * u + ((u * u) / 2) * (1.5 - Math.log(-u)) + tail;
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
  trap: (opts) => new Trap(opts),
  polylog(order, z) {
    if (order !== 2 && order !== 3) throw new RangeError(`order must be 2 or 3, got ${order}`);
    return mapX(z, (v) => {
      if (!(v >= 0 && v <= 1)) throw new RangeError(`z must lie in [0, 1], got ${v}`);
      return li(order, v);
    });
  },
});

// --- teleportation ----------------------------------------------------------------------------------------------------------------
// What each of Alice's four answers has done to Bob's arrow: nothing, or half a turn about z, x or y.
const TURNS = [[1, 1, 1], [-1, -1, 1], [1, -1, -1], [-1, 1, -1]];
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

const version = "0.1.0";
return { fft, units, Grid, Grid2D, wells, scatter, packets, fourier, superpose, solve1d, evolve1d, evolve2d, phaseSpace, hydrogen, qubit, bell, eraser, ghost, paths, hom, frames, lattice, grover, shor, ions, zeno, hbt, spin, condensate, teleport, bragg, version };
})();

// demos/kit/draw.js
const m_demos_kit_draw_js = (() => {
// What pictures drawn with a 2D context share: two themes, a few strokes, and a context that writes SVG instead of pixels, so that
// the code that draws a demo on the screen also draws its still.

const SANS = "-apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif";
const SERIF = "'STIX Two Text', 'Times New Roman', serif";

/**
 * Greys only: colour always means phase. Each name says what it is for, never how light it is, so that both themes work.
 *   paper   the background             ink     words and values          strong  the brightest line, the result itself
 *   soft    secondary words and lines  bar     counted things             rule    axes
 *   line    the faintest line          well    a slightly raised box
 * `veil(a)` is the strong colour at an opacity.
 */
const theme = (name, colours, rgb) => Object.freeze({ name, ...colours, veil: (a) => `rgb(${rgb} / ${a})` });
const themes = Object.freeze({
  dark: theme("dark", {
    paper: "#000000", ink: "#f1eff6", strong: "#ffffff", soft: "#a9a6b6", bar: "#8b8798", rule: "#5d5a6b", line: "#34323f", well: "#0d0c11",
  }, "255 255 255"),
  light: theme("light", {
    paper: "#ffffff", ink: "#1b1a21", strong: "#000000", soft: "#5d5a6b", bar: "#9a96a8", rule: "#8b8798", line: "#d4d2dc", well: "#f3f2f6",
  }, "0 0 0"),
});
const themeOf = (it) => {
  if (typeof it === "object") return it;
  if (!themes[it]) throw new RangeError(`theme can be ${Object.keys(themes).join(" or ")}, not "${it}"`);
  return themes[it];
};

const percent = (p) => `${(100 * Math.min(Math.max(p, 0), 1)).toFixed(1)}%`;
const count = (n) => n.toLocaleString("en-AU");
/** A number with a real minus sign. */
const signed = (v, digits, plus = "") => `${v < 0 ? "−" : plus}${Math.abs(v).toFixed(digits)}`;

function polyline(c, points, style, width = 2, dash = []) {
  c.beginPath();
  points.forEach(([x, y], i) => c[i ? "lineTo" : "moveTo"](x, y));
  c.setLineDash(dash);
  c.strokeStyle = style;
  c.lineWidth = width;
  c.stroke();
  c.setLineDash([]);
}
function disc(c, x, y, r, fill, edge = null, width = 1.5) {
  c.beginPath();
  c.arc(x, y, r, 0, 2 * Math.PI);
  if (fill) {
    c.fillStyle = fill;
    c.fill();
  }
  if (!edge) return;
  c.strokeStyle = edge;
  c.lineWidth = width;
  c.stroke();
}
/** A soft light, such as a source of particles. */
function glow(c, x, y, r, theme) {
  const g = c.createRadialGradient(x, y, 0, x, y, r);
  g.addColorStop(0, theme.veil(0.9));
  g.addColorStop(0.25, theme.veil(0.35));
  g.addColorStop(1, theme.veil(0));
  c.fillStyle = g;
  c.fillRect(x - r, y - r, 2 * r, 2 * r);
}

/**
 * Pixels made by a function: `fill(data)` gets the RGBA bytes, row by row from the top. It draws on any context that pictures are
 * drawn on, the SVG one included. `keep`, an object of the caller's, spares a new canvas for every frame, and with a `key` even the
 * work of filling it for as long as that stays the same.
 */
function pixels(c, { width, height, fill, at: [x, y, w, h], smooth = true, keep = {}, key = null }) {
  if (c instanceof Recorder) {
    const data = new Uint8ClampedArray(4 * width * height);
    fill(data);
    c.picture(png(width, height, data), x, y, w, h, smooth);
    return;
  }
  if (keep.canvas?.width !== width || keep.canvas.height !== height) {
    keep.canvas = Object.assign(document.createElement("canvas"), { width, height });
    keep.context = keep.canvas.getContext("2d");
    keep.image = keep.context.createImageData(width, height);
    keep.key = null;
  }
  if (key === null || key !== keep.key) {
    keep.key = key;
    fill(keep.image.data);
    keep.context.putImageData(keep.image, 0, 0);
  }
  c.imageSmoothingEnabled = smooth;
  c.drawImage(keep.canvas, x, y, w, h);
  c.imageSmoothingEnabled = true;
}

// --- SVG ----------------------------------------------------------------------------------------------------------------------
const n = (v) => String(Math.round(v * 100) / 100);
const escape = (s) => String(s).replace(/[&<>"]/g, (ch) => `&#${ch.charCodeAt(0)};`);
/** "rgb(1 2 3 / 0.4)" is newer than some of what reads SVG, so opacity goes in an attribute of its own. */
function paint(style, attribute, alpha) {
  const m = /^rgb\(([\d.]+)[ ,]+([\d.]+)[ ,]+([\d.]+)(?: *[/,] *([\d.]+))?\)$/.exec(style);
  const colour = m ? `#${m.slice(1, 4).map((v) => Math.round(v).toString(16).padStart(2, "0")).join("")}` : style;
  const a = alpha * (m?.[4] ?? 1);
  return ` ${attribute}="${escape(colour)}"${a < 1 ? ` ${attribute}-opacity="${n(a)}"` : ""}`;
}
/**
 * The part of a canvas's 2D context that the demos draw with, as SVG. Anything else a picture calls is missing here, so it fails
 * in the tests rather than leave a hole in a still.
 */
class Recorder {
  #body = [];
  #defs = [];
  #path = "";
  #dash = [];
  #stack = [];
  fillStyle = "#000";
  strokeStyle = "#000";
  lineWidth = 1;
  globalAlpha = 1;
  font = `13px ${SANS}`;
  textAlign = "start";
  textBaseline = "alphabetic";
  lineJoin = "miter";
  lineCap = "butt";
  imageSmoothingEnabled = true;
  constructor(id = "q") {
    this.id = id;
  }
  static #kept = ["fillStyle", "strokeStyle", "lineWidth", "globalAlpha", "font", "textAlign", "textBaseline", "lineJoin", "lineCap"];
  save() {
    this.#stack.push([Recorder.#kept.map((k) => this[k]), this.#dash, 0]);
  }
  restore() {
    const [kept, dash, groups] = this.#stack.pop();
    Recorder.#kept.forEach((k, i) => (this[k] = kept[i]));
    this.#dash = dash;
    this.#body.push("</g>".repeat(groups));
  }
  #group(attributes) {
    if (!this.#stack.length) throw new Error("save() before moving, turning or clipping a still");
    this.#stack.at(-1)[2]++;
    this.#body.push(`<g ${attributes}>`);
  }
  translate(x, y) {
    this.#group(`transform="translate(${n(x)} ${n(y)})"`);
  }
  rotate(a) {
    this.#group(`transform="rotate(${n((a * 180) / Math.PI)})"`);
  }
  scale(x, y) {
    this.#group(`transform="scale(${x} ${y})"`);
  }
  clip() {
    const id = `${this.id}${this.#defs.length}`;
    this.#defs.push(`<clipPath id="${id}"><path d="${this.#path}"/></clipPath>`);
    this.#group(`clip-path="url(#${id})"`);
  }
  beginPath() {
    this.#path = "";
  }
  closePath() {
    this.#path += "Z";
  }
  moveTo(x, y) {
    this.#path += `M${n(x)} ${n(y)}`;
  }
  lineTo(x, y) {
    this.#path += `${this.#path ? "L" : "M"}${n(x)} ${n(y)}`;
  }
  quadraticCurveTo(a, b, x, y) {
    this.#path += `Q${n(a)} ${n(b)} ${n(x)} ${n(y)}`;
  }
  bezierCurveTo(a, b, c, d, x, y) {
    this.#path += `C${n(a)} ${n(b)} ${n(c)} ${n(d)} ${n(x)} ${n(y)}`;
  }
  rect(x, y, w, h) {
    this.#path += `M${n(x)} ${n(y)}h${n(w)}v${n(h)}h${n(-w)}Z`;
  }
  arc(x, y, r, from, to, back = false) {
    this.ellipse(x, y, r, r, 0, from, to, back);
  }
  ellipse(x, y, rx, ry, turn, from, to, back = false) {
    const [c, s] = [Math.cos(turn), Math.sin(turn)];
    const at = (a) => {
      const [u, v] = [rx * Math.cos(a), ry * Math.sin(a)];
      return `${n(x + u * c - v * s)} ${n(y + u * s + v * c)}`;
    };
    // An arc of SVG cannot be a whole turn, so every arc goes in two halves.
    const full = 2 * Math.PI;
    let sweep = to - from;
    if (Math.abs(sweep) >= full) sweep = Math.sign(sweep) * full;
    else if (back) sweep = -((((-sweep % full) + full) % full));
    else sweep = ((sweep % full) + full) % full;
    const half = `A${n(rx)} ${n(ry)} ${n((turn * 180) / Math.PI)} 0 ${sweep < 0 ? 0 : 1}`;
    this.#path += `${this.#path && !this.#path.endsWith("Z") ? "L" : "M"}${at(from)}${half} ${at(from + sweep / 2)}${half} ${at(from + sweep)}`;
  }
  setLineDash(dash) {
    this.#dash = dash;
  }
  #ink(style, attribute) {
    return paint(typeof style === "string" ? style : style.url(), attribute, this.globalAlpha);
  }
  fill() {
    this.#body.push(`<path d="${this.#path}"${this.#ink(this.fillStyle, "fill")}/>`);
  }
  stroke() {
    const dash = this.#dash.length ? ` stroke-dasharray="${this.#dash.map(n).join(" ")}"` : "";
    this.#body.push(`<path d="${this.#path}" fill="none"${this.#ink(this.strokeStyle, "stroke")} stroke-width="${n(this.lineWidth)}" stroke-linejoin="${this.lineJoin}" stroke-linecap="${this.lineCap}"${dash}/>`);
  }
  fillRect(x, y, w, h) {
    if (w <= 0 || h <= 0) return;
    this.#body.push(`<rect x="${n(x)}" y="${n(y)}" width="${n(w)}" height="${n(h)}"${this.#ink(this.fillStyle, "fill")}/>`);
  }
  strokeRect(x, y, w, h) {
    this.beginPath();
    this.rect(x, y, w, h);
    this.stroke();
  }
  measureText(text) {
    return { width: 0.52 * parseFloat(/([\d.]+)px/.exec(this.font)[1]) * [...String(text)].length }; // near enough to lay words out by
  }
  fillText(text, x, y) {
    const [, style, weight, size, family] = /^(italic )?(?:(\d+|bold) )?([\d.]+)px (.*)$/.exec(this.font);
    const anchor = { center: "middle", right: "end", end: "end" }[this.textAlign] ?? "start";
    // Not every reader of SVG knows dominant-baseline, so the line is moved by hand.
    const drop = { middle: 0.34, top: 0.78, hanging: 0.78, bottom: -0.2 }[this.textBaseline] ?? 0;
    this.#body.push(`<text x="${n(x)}" y="${n(y + drop * size)}" font-family="${escape(family)}" font-size="${size}"${style ? ' font-style="italic"' : ""}${weight ? ` font-weight="${weight}"` : ""} text-anchor="${anchor}"${this.#ink(this.fillStyle, "fill")}>${escape(text)}</text>`);
  }
  #gradient(kind, place) {
    const stops = [];
    const id = `${this.id}${this.#defs.length}`;
    const slot = this.#defs.push("") - 1;
    return {
      addColorStop: (at, colour) => stops.push(`<stop offset="${n(at)}"${paint(colour, "stop-color", 1).replace("stop-color-opacity", "stop-opacity")}/>`),
      url: () => {
        this.#defs[slot] = `<${kind} id="${id}" gradientUnits="userSpaceOnUse" ${place}>${stops.join("")}</${kind}>`;
        return `url(#${id})`;
      },
    };
  }
  createLinearGradient(x1, y1, x2, y2) {
    return this.#gradient("linearGradient", `x1="${n(x1)}" y1="${n(y1)}" x2="${n(x2)}" y2="${n(y2)}"`);
  }
  createRadialGradient(x0, y0, r0, x1, y1, r1) {
    return this.#gradient("radialGradient", `cx="${n(x1)}" cy="${n(y1)}" r="${n(r1)}"`);
  }
  /** A picture given as a data address, such as `png` makes. */
  picture(address, x, y, w, h, smooth = true) {
    const alpha = this.globalAlpha < 1 ? ` opacity="${n(this.globalAlpha)}"` : "";
    this.#body.push(`<image x="${n(x)}" y="${n(y)}" width="${n(w)}" height="${n(h)}" preserveAspectRatio="none"${smooth ? "" : ' image-rendering="pixelated"'}${alpha} xlink:href="${address}"/>`);
  }
  svg(width, height, { title = "", paper = null } = {}) {
    const back = paper ? `<rect width="${n(width)}" height="${n(height)}" fill="${paper}"/>` : "";
    return `<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" width="${n(width)}" height="${n(height)}" viewBox="0 0 ${n(width)} ${n(height)}">${title && `<title>${escape(title)}</title>`}<defs>${this.#defs.join("")}</defs>${back}${this.#body.join("")}</svg>`;
  }
}

// --- PNG ----------------------------------------------------------------------------------------------------------------------
const TABLE = Uint32Array.from({ length: 256 }, (_, k) => {
  for (let i = 0; i < 8; i++) k = k & 1 ? 0xedb88320 ^ (k >>> 1) : k >>> 1;
  return k;
});
function base64(bytes) {
  const digits = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const out = [];
  for (let i = 0; i < bytes.length; i += 3) {
    const v = (bytes[i] << 16) | ((bytes[i + 1] ?? 0) << 8) | (bytes[i + 2] ?? 0);
    out.push(digits[v >> 18] + digits[(v >> 12) & 63] + (i + 1 < bytes.length ? digits[(v >> 6) & 63] : "=") + (i + 2 < bytes.length ? digits[v & 63] : "="));
  }
  return out.join("");
}
/** RGBA bytes as a PNG in a data address. Not compressed: that needs nothing from the page or from Node, and a PDF packs it anyway. */
function png(width, height, rgba) {
  const row = 3 * width + 1;
  const raw = new Uint8Array(row * height); // opaque, so three bytes a pixel, after one that says the row is as it is
  for (let j = 0, q = 0; j < height; j++) {
    for (let i = 0, p = j * row + 1; i < width; i++, q += 4) {
      raw[p++] = rgba[q];
      raw[p++] = rgba[q + 1];
      raw[p++] = rgba[q + 2];
    }
  }
  const blocks = Math.max(1, Math.ceil(raw.length / 65535));
  const packed = new Uint8Array(raw.length + 5 * blocks + 6);
  packed.set([0x78, 0x01]);
  let at = 2;
  for (let b = 0; b < blocks; b++) {
    const part = raw.subarray(65535 * b, 65535 * (b + 1));
    packed.set([b === blocks - 1 ? 1 : 0, part.length & 255, part.length >> 8, ~part.length & 255, (~part.length >> 8) & 255], at);
    packed.set(part, at + 5);
    at += 5 + part.length;
  }
  let [a, b] = [1, 0];
  for (let i = 0; i < raw.length; i++) {
    a = (a + raw[i]) % 65521;
    b = (b + a) % 65521;
  }
  const big = (v) => [v >>> 24, (v >>> 16) & 255, (v >>> 8) & 255, v & 255];
  packed.set(big(((b << 16) | a) >>> 0), at);
  const chunk = (name, data) => {
    const body = new Uint8Array(4 + data.length);
    body.set(Array.from(name, (ch) => ch.charCodeAt(0)));
    body.set(data, 4);
    let crc = 0xffffffff;
    for (const v of body) crc = TABLE[(crc ^ v) & 255] ^ (crc >>> 8);
    return [big(data.length), body, big((crc ^ 0xffffffff) >>> 0)];
  };
  const parts = [[137, 80, 78, 71, 13, 10, 26, 10], ...chunk("IHDR", [...big(width), ...big(height), 8, 2, 0, 0, 0]), ...chunk("IDAT", packed), ...chunk("IEND", [])];
  const file = new Uint8Array(parts.reduce((s, p) => s + p.length, 0));
  let from = 0;
  for (const p of parts) {
    file.set(p, from);
    from += p.length;
  }
  return `data:image/png;base64,${base64(file)}`;
}
return { SANS, SERIF, themes, themeOf, percent, count, signed, polyline, disc, glow, pixels, Recorder, png };
})();

// demos/kit/define.js
const m_demos_kit_define_js = (() => {
// What a demo is: settings, a simulation and pictures of it, written down as plain data and functions. docs/demos.md is the guide.
// Nothing in here touches a page, so a demo can be loaded, run and checked anywhere JavaScript runs.

/**
 * A setting on a slider: `[least, most, step]`, then its starting value.
 *   text(value, params)   how its value reads, "4.5" by default
 *   off(params)           true while it means nothing, so that a control for it is greyed out
 *   when(params)          false while it does not apply, so that there is no control for it
 *   look: true            it changes only what is drawn, never the simulation
 *   exact: true           its value can be typed too, any number in range; `unit` is what stands after it
 *   log: true             the slider goes by ratios. Its least value must be above 0
 */
const range = (label, [min, max, step], value, more = {}) => ({ kind: "range", label, min, max, step, value, text: String, ...more });

/** A setting picked from a few: `[[value, words], …]`, then its starting value. Takes `off`, `when` and `look` as a slider does. */
const choice = (label, options, value, more = {}) => ({
  kind: "choice", label, options, value, ...more, text: (v) => options.find(([o]) => o === v)?.[1] ?? String(v),
});

/** What a demo can be for: its `kind`, then the heading and the sentence over its part of the grid, in the order of the parts. */
const KINDS = {
  educational: ["Educational", "Watch an effect happen, change what causes it, and read how it is worked out."],
  games: ["Games and sandboxes", "Throw, trap, sculpt and catch a wavefunction."],
  utilities: ["Utilities", "Calculators for the lab, and a check of your graphics card."],
};

/** Where `tell().story` goes among a demo's `words`. */
const STORY = Symbol("story");

/** Checks a demo's parts when it is written rather than when it is first drawn, and fills in what may be left out. */
function define(demo) {
  for (const need of ["name", "title", "params", "clock", "simulate", "pictures"]) {
    if (!demo[need]) throw new TypeError(`demo ${demo.name ?? "with no name"}: it needs ${need}`);
  }
  if (demo.kind !== undefined && !Object.hasOwn(KINDS, demo.kind)) {
    throw new TypeError(`demo ${demo.name}: its kind can be ${Object.keys(KINDS).join(", ")}, not "${demo.kind}"`);
  }
  if (!demo.pictures.stage) throw new TypeError(`demo ${demo.name}: one of its pictures must be called stage`);
  for (const [name, p] of Object.entries(demo.params)) {
    if (settleOne(demo, name, p.value) !== p.value) throw new TypeError(`demo ${demo.name}: ${name} cannot start at ${p.value}`);
  }
  return Object.freeze({ kind: "educational", line: "", thumb: {}, still: 0, readings: () => ({}), tell: () => ({}), presets: {}, buttons: [], words: [STORY], notes: [], ...demo });
}

function settleOne(demo, name, given) {
  const p = demo.params[name];
  const wrong = (why) => new RangeError(`demo ${demo.name}: ${name} ${why}`);
  if (!p) throw wrong(`is not one of its settings, which are ${Object.keys(demo.params).join(", ")}`);
  if (p.kind === "range") {
    const v = Number(given);
    if (given === "" || !Number.isFinite(v)) throw wrong(`must be a number, not "${given}"`);
    return Math.min(Math.max(v, p.min), p.max);
  }
  const found = p.options.find(([o]) => String(o) === String(given));
  if (found) return found[0];
  // Between numbers, as when a slide moves from one to the next, anything within their range will do.
  const all = p.options.map(([o]) => o);
  const v = Number(given);
  if (all.every((o) => typeof o === "number") && given !== "" && Number.isFinite(v)) return Math.min(Math.max(v, Math.min(...all)), Math.max(...all));
  throw wrong(`can be ${all.join(", ")}, not "${given}"`);
}

const defaults = (demo) => Object.fromEntries(Object.entries(demo.params).map(([k, p]) => [k, p.value]));

/** `given` on top of `from`: names checked, text turned into numbers, and numbers kept in range. */
function settle(demo, given = {}, from = defaults(demo)) {
  const out = { ...from };
  for (const [name, value] of Object.entries(given)) if (value !== undefined) out[name] = settleOne(demo, name, value);
  return out;
}
return { range, choice, KINDS, STORY, define, defaults, settle };
})();

// demos/kit/colour.js
const m_demos_kit_colour_js = (() => {
// One colour rule for the whole gallery: hue is the phase of ψ, brightness its size. The hues share one OKLCH lightness and
// chroma, so no phase looks brighter than another. The GLSL and JavaScript versions are the same function.

const LIGHTNESS = 0.76;
const CHROMA = 0.125;

const GLSL_COLOUR = `
vec3 phaseColour(vec2 z) {
  float r = max(length(z), 1e-9);
  float a = ${CHROMA} * z.x / r, b = ${CHROMA} * z.y / r;
  float l = ${LIGHTNESS} + 0.3963377774 * a + 0.2158037573 * b;
  float m = ${LIGHTNESS} - 0.1055613458 * a - 0.0638541728 * b;
  float s = ${LIGHTNESS} - 0.0894841775 * a - 1.2914855480 * b;
  l = l * l * l; m = m * m * m; s = s * s * s;
  return max(vec3(4.0767416621 * l - 3.3077115913 * m + 0.2309699292 * s,
                  -1.2684380046 * l + 2.6097574011 * m - 0.3413193965 * s,
                  -0.0041960863 * l - 0.7034186147 * m + 1.7076147010 * s), 0.0);
}
vec3 encode(vec3 c) {
  c = clamp(c, 0.0, 1.0);
  return mix(12.92 * c, 1.055 * pow(c, vec3(1.0 / 2.4)) - 0.055, step(0.0031308, c));
}`;

/** Linear-light RGB of the phase of re + i·im. */
function phaseColour(re, im) {
  const r = Math.max(Math.hypot(re, im), 1e-9);
  const a = (CHROMA * re) / r;
  const b = (CHROMA * im) / r;
  const l = (LIGHTNESS + 0.3963377774 * a + 0.2158037573 * b) ** 3;
  const m = (LIGHTNESS - 0.1055613458 * a - 0.0638541728 * b) ** 3;
  const s = (LIGHTNESS - 0.0894841775 * a - 1.291485548 * b) ** 3;
  return [
    4.0767416621 * l - 3.3077115913 * m + 0.2309699292 * s,
    -1.2684380046 * l + 2.6097574011 * m - 0.3413193965 * s,
    -0.0041960863 * l - 0.7034186147 * m + 1.707614701 * s,
  ].map((v) => Math.max(v, 0));
}

function css(linear, gain = 1) {
  const f = (v) => {
    const c = Math.min(Math.max(v * gain, 0), 1);
    return Math.round(255 * (c <= 0.0031308 ? 12.92 * c : 1.055 * c ** (1 / 2.4) - 0.055));
  };
  return `rgb(${f(linear[0])} ${f(linear[1])} ${f(linear[2])})`;
}
return { LIGHTNESS, CHROMA, GLSL_COLOUR, phaseColour, css };
})();

// demos/kit/surface.js
const m_demos_kit_surface_js = (() => {
// Draws a complex field with WebGL2: as a lit surface with the obstacles standing in it, or as a flat map.
// Takes a context and sizes, and knows nothing about the page.

const { GLSL_COLOUR } = m_demos_kit_colour_js;

/** Linear light of what has no phase, where it stands beside what has one. */
const GREY = [0.44, 0.45, 0.5];

// ψ is a two-channel half-float texture: every WebGL2 device can read one, and none needs an extension to do it.
// Catmull-Rom through 16 texels keeps the phase smooth at a few points per wavelength.
const GLSL_FIELD = `#version 300 es
precision highp float;
precision highp sampler2D;
uniform sampler2D field;
vec2 texel(ivec2 p) {
  return texelFetch(field, clamp(p, ivec2(0), textureSize(field, 0) - 1), 0).rg;
}
vec4 weights(float t) {
  return vec4(((-0.5 * t + 1.0) * t - 0.5) * t, (1.5 * t - 2.5) * t * t + 1.0,
              ((-1.5 * t + 2.0) * t + 0.5) * t, (0.5 * t - 0.5) * t * t);
}
vec2 sampleField(vec2 cell) {
  vec2 f = floor(cell);
  vec4 wx = weights(cell.x - f.x), wy = weights(cell.y - f.y);
  ivec2 p = ivec2(f) - 1;
  vec2 sum = vec2(0.0);
  for (int j = 0; j < 4; j++)
    for (int i = 0; i < 4; i++) sum += wx[i] * wy[j] * texel(p + ivec2(i, j));
  return sum;
}`;

const SURFACE_VERTEX = `${GLSL_FIELD}
uniform mat4 view;
uniform vec4 extent;   // x min, y min, x size, y size
uniform vec2 cells;    // grid points along x and y
uniform float relief;
uniform float sign_;   // 1 where the field is real and its sign goes below the floor, 0 where height is |ψ|
uniform float part;    // 1 where the field is a height and the share of it that has a phase
in vec2 corner;
out vec2 at;
void main() {
  at = corner;
  // The texture's rows are x and its columns y.
  vec2 z = sampleField(vec2(corner.y * cells.y, corner.x * cells.x));
  float height = relief * mix(length(z), z.x, max(sign_, part));
  gl_Position = view * vec4(extent.xy + corner * extent.zw, height, 1.0);
}`;

const SURFACE_FRAGMENT = `${GLSL_FIELD}
${GLSL_COLOUR}
uniform vec4 extent;
uniform vec2 cells;
uniform vec3 eye;
uniform float relief;
uniform float gain;
uniform float cut;     // nothing is drawn past this x
uniform float sign_;
uniform float part;
uniform vec2 hue;      // the phase of that share
uniform float lines;   // floor lines are this far apart
uniform vec3 paper;    // the background from 0 (black) to 1 (white), then how strong colours and shadows are on it
in vec2 at;
out vec4 colour;
vec2 field_(vec2 p) { return sampleField(vec2(p.y * cells.y, p.x * cells.x)); }
float tall(vec2 z) { return mix(length(z), z.x, max(sign_, part)); }
void main() {
  vec2 world = extent.xy + at * extent.zw;
  if (world.x > cut) discard;
  vec2 z = field_(at);
  float size = mix(length(z), abs(z.x), part);
  vec2 d = 1.0 / cells;
  vec2 slope = relief * vec2(tall(field_(at + vec2(d.x, 0.0))) - tall(field_(at - vec2(d.x, 0.0))),
                             tall(field_(at + vec2(0.0, d.y))) - tall(field_(at - vec2(0.0, d.y)))) / (2.0 * d * extent.zw);
  vec3 normal = normalize(vec3(-slope, 1.0));
  vec3 look = normalize(eye - vec3(world, relief * tall(z)));
  vec3 light = normalize(vec3(-0.35, 0.55, 0.9));
  float lit = mix(1.0, mix(0.35, 0.6, sign_) + mix(0.85, 0.7, sign_) * max(dot(normal, light), 0.0), min(relief, 1.0) * paper.z);
  float shine = min(relief, 1.0) * pow(max(dot(normal, normalize(light + look)), 0.0), 60.0);
  float glow = 1.0 - exp(-gain * size);
  // Floor lines one pixel wide at any distance.
  vec2 g = abs(fract(world / lines + 0.5) - 0.5) * lines / fwidth(world);
  float line = mix(0.022, -0.16, paper.x) * (1.0 - min(min(g.x, g.y), 1.0));
  vec3 tone = part > 0.5 ? mix(vec3(${GREY.map((v) => v.toFixed(2)).join(", ")}), phaseColour(hue), clamp(z.y, 0.0, 1.0)) : phaseColour(z);
  vec3 wave = tone * lit * paper.y + 0.45 * shine;
  colour = vec4(encode(mix(vec3(paper.x + line), wave, glow)), 1.0);
}`;

const SOLID_VERTEX = `#version 300 es
uniform mat4 view;
uniform float size;
in vec3 position;
void main() { gl_Position = view * vec4(position, 1.0); gl_PointSize = size; }`;

const SOLID_FRAGMENT = `#version 300 es
precision highp float;
uniform vec4 tint;
uniform bool round_;
out vec4 colour;
void main() {
  float a = tint.a;
  if (round_) {
    float r = length(gl_PointCoord - 0.5) * 2.0;
    a *= 1.0 - smoothstep(0.55, 1.0, r);
  }
  colour = vec4(tint.rgb * a, a);
}`;

function program(gl, vertex, fragment, attribute) {
  const p = gl.createProgram();
  for (const [type, source] of [[gl.VERTEX_SHADER, vertex], [gl.FRAGMENT_SHADER, fragment]]) {
    const s = gl.createShader(type);
    gl.shaderSource(s, source);
    gl.compileShader(s);
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS) && !gl.isContextLost()) throw new Error(gl.getShaderInfoLog(s));
    gl.attachShader(p, s);
  }
  gl.bindAttribLocation(p, 0, attribute);
  gl.linkProgram(p);
  if (!gl.getProgramParameter(p, gl.LINK_STATUS) && !gl.isContextLost()) throw new Error(gl.getProgramInfoLog(p));
  const at = {};
  return { p, at: (name) => (at[name] ??= gl.getUniformLocation(p, name)) };
}

const MESH = [320, 220];

function fieldTexture(gl) {
  const t = gl.createTexture();
  gl.bindTexture(gl.TEXTURE_2D, t);
  for (const [k, v] of [["MIN_FILTER", "NEAREST"], ["MAG_FILTER", "NEAREST"], ["WRAP_S", "CLAMP_TO_EDGE"], ["WRAP_T", "CLAMP_TO_EDGE"]]) {
    gl.texParameteri(gl.TEXTURE_2D, gl[`TEXTURE_${k}`], gl[v]);
  }
  return t;
}
function upload(gl, texture, width, height, data) {
  gl.bindTexture(gl.TEXTURE_2D, texture);
  gl.pixelStorei(gl.UNPACK_ALIGNMENT, 4);
  gl.texImage2D(gl.TEXTURE_2D, 0, gl.RG16F, width, height, 0, gl.RG, gl.FLOAT, data);
}
function buffer(gl, data, target = gl.ARRAY_BUFFER) {
  const b = gl.createBuffer();
  gl.bindBuffer(target, b);
  gl.bufferData(target, data, gl.STATIC_DRAW);
  return b;
}

// --- a little camera ------------------------------------------------------------------------------------------------------
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const unit = (a) => a.map((v) => v / Math.hypot(...a));

/** View-projection matrix looking at `target` from `yaw`, `pitch` and `distance`; z is up. */
function camera({ target, yaw, pitch, distance, aspect, shift = [0, 0], fov = 0.6 }) {
  const back = [Math.sin(yaw) * Math.cos(pitch), -Math.cos(yaw) * Math.cos(pitch), Math.sin(pitch)];
  const eye = target.map((v, i) => v + distance * back[i]);
  const right = [Math.cos(yaw), Math.sin(yaw), 0];
  const up = cross(back, right);
  const f = 1 / Math.tan(fov / 2);
  const near = distance * 0.05;
  const far = distance * 6;
  const rows = [
    [...right, -dot(right, eye)].map((v) => (v * f) / aspect),
    [...up, -dot(up, eye)].map((v) => v * f),
    [...back, -dot(back, eye)].map((v) => (v * (near + far)) / (near - far)),
    [...back, -dot(back, eye)].map((v) => -v),
  ];
  rows[2][3] += (2 * near * far) / (near - far);
  for (let i = 0; i < 4; i++) {
    rows[0][i] += shift[0] * rows[3][i];
    rows[1][i] += shift[1] * rows[3][i];
  }
  const m = new Float32Array(16);
  for (let r = 0; r < 4; r++) for (let c = 0; c < 4; c++) m[4 * c + r] = rows[r][c];
  return { matrix: m, eye };
}
function project(m, [x, y, z]) {
  const w = m[3] * x + m[7] * y + m[11] * z + m[15];
  return [(m[0] * x + m[4] * y + m[8] * z + m[12]) / w, (m[1] * x + m[5] * y + m[9] * z + m[13]) / w];
}
/** How the 3D pictures look on each theme: linear light, as the shaders take it, and the tints of glass, its edges and dots. */
const looks = {
  dark: { paper: 0, strength: 1, shadow: 1, gain: 1, glass: [0.72, 0.76, 0.86], rim: [0.85, 0.88, 0.95], dot: [1, 1, 1] },
  light: { paper: 1, strength: 0.88, shadow: 0.55, gain: 1.6, glass: [0.3, 0.33, 0.42], rim: [0.2, 0.22, 0.28], dot: [0.06, 0.05, 0.09] },
};

/** The camera that just fits `points` inside the frame, from the given direction. */
function fit(points, { yaw, pitch, aspect, margin = 0.94 }) {
  const target = [0, 1, 2].map((i) => {
    const v = points.map((p) => p[i]);
    return (Math.min(...v) + Math.max(...v)) / 2;
  });
  let distance = 60;
  let shift = [0, 0];
  for (let pass = 0; pass < 24; pass++) {
    const { matrix } = camera({ target, yaw, pitch, distance, aspect });
    const q = points.map((p) => project(matrix, p));
    const range = [0, 1].map((i) => [Math.min(...q.map((p) => p[i])), Math.max(...q.map((p) => p[i]))]);
    const span = Math.max(...range.map(([a, b]) => (b - a) / 2)) / margin;
    shift = range.map(([a, b]) => -(a + b) / 2);
    distance *= 0.5 + 0.5 * span;
  }
  return camera({ target, yaw, pitch, distance, aspect, shift });
}

/** Glass that carries light of its own, as a coil with a current does, is brighter. */
const glass = (look, light) => [look.glass[0] + light / 4, look.glass[1] + light / 4, look.glass[2]];

/**
 * A body of revolution as triangles and lines: `lathe` is its outline, [[radius, height], …] from the bottom up, and it stands at
 * `at`. `lean` tips it over the edge of its foot, from 0 upright to π/2 lying down, in the direction `toward`.
 */
function turnedBody({ lathe, at: [x, y], lean = 0, toward = 0, sides = 14, rings = [] }) {
  const foot = lathe[0][0];
  const [c, s, ct, st] = [Math.cos(lean), Math.sin(lean), Math.cos(toward), Math.sin(toward)];
  const place = (r, h, k) => {
    const a = (2 * Math.PI * k) / sides;
    const [u, v] = [r * Math.cos(a) - foot, r * Math.sin(a)];
    const along = foot + u * c + h * s;
    return [x + along * ct - v * st, y + along * st + v * ct, Math.max(h * c - u * s, 0)];
  };
  const faces = [];
  const rims = [];
  for (let i = 0; i + 1 < lathe.length; i++) {
    for (let k = 0; k < sides; k++) {
      const [p, q, r, t] = [place(...lathe[i], k), place(...lathe[i], k + 1), place(...lathe[i + 1], k + 1), place(...lathe[i + 1], k)];
      faces.push(...p, ...q, ...r, ...p, ...r, ...t);
    }
  }
  for (const i of rings) for (let k = 0; k < sides; k++) rims.push(...place(...lathe[i], k), ...place(...lathe[i], k + 1));
  return { faces, rims };
}

// --- the surface --------------------------------------------------------------------------------------------------------------
class Surface {
  /**
   * `mesh` is the number of quads along x and y; `cut` hides the field past that x; floor lines are `lines` apart. A `signed`
   * field is real, and rises above the floor where it is positive and sinks below it where it is negative. In a `part` one the first number is
   * a height and the second the share of it that is one wave, with the phase `hue` given to draw(); the rest is grey.
   */
  constructor(gl, { mesh = MESH, cut = 1e9, lines = 10, signed = false, part = false } = {}) {
    Object.assign(this, { gl, lines, signed, part });
    this.cut = cut;
    this.surface = program(gl, SURFACE_VERTEX, SURFACE_FRAGMENT, "corner");
    this.solid = program(gl, SOLID_VERTEX, SOLID_FRAGMENT, "position");
    this.texture = fieldTexture(gl);
    const [mx, my] = mesh;
    const corners = new Float32Array(2 * (mx + 1) * (my + 1));
    for (let i = 0, q = 0; i <= mx; i++) {
      for (let j = 0; j <= my; j++) {
        corners[q++] = i / mx;
        corners[q++] = j / my;
      }
    }
    const index = new Uint32Array(6 * mx * my);
    for (let i = 0, q = 0; i < mx; i++) {
      for (let j = 0; j < my; j++) {
        const a = i * (my + 1) + j;
        const b = a + my + 1;
        index.set([a, b, a + 1, a + 1, b, b + 1], q);
        q += 6;
      }
    }
    this.corners = buffer(gl, corners);
    this.index = buffer(gl, index, gl.ELEMENT_ARRAY_BUFFER);
    this.count = index.length;
    this.solids = [];
    this.dots = { buffer: gl.createBuffer(), count: 0, room: 0 };
  }
  setField(grid, data) {
    this.grid = grid;
    upload(this.gl, this.texture, grid.ny, grid.nx, data);
  }
  /**
   * Prisms `{ outline: [[x, y], …], height, light = 0.1 }` with convex outlines: glass walls with bright edges. Or bodies of
   * revolution, as turnedBody takes them. Those that stay as they were keep their buffers.
   */
  setSolids(prisms) {
    const { gl } = this;
    const old = new Map(this.solids.map((s) => [s.key, s]));
    this.solids = prisms.map((it) => {
      const key = JSON.stringify(it);
      const same = old.get(key);
      old.delete(key);
      return same ?? { key, ...this.#solid(it) };
    });
    for (const s of old.values()) for (const b of [s.faces, s.rims]) gl.deleteBuffer(b);
  }
  #solid({ outline, height, light = 0.1, ...body }) {
    const { gl } = this;
    const { faces, rims } = body.lathe ? turnedBody(body) : { faces: [], rims: [] };
    if (outline) {
      const n = outline.length;
      outline.forEach(([x0, y0], i) => {
        const [x1, y1] = outline[(i + 1) % n];
        faces.push(x0, y0, 0, x1, y1, 0, x1, y1, height, x0, y0, 0, x1, y1, height, x0, y0, height);
        faces.push(...outline[0], height, x0, y0, height, x1, y1, height);
        rims.push(x0, y0, height, x1, y1, height, x0, y0, 0, x1, y1, 0);
        if (n <= 8) rims.push(x0, y0, 0, x0, y0, height);
      });
    }
    return {
      light, faces: buffer(gl, new Float32Array(faces)), faceCount: faces.length / 3,
      rims: buffer(gl, new Float32Array(rims)), rimCount: rims.length / 3,
    };
  }
  /** The upright detector screen at x, from y0 to y1 and up to `height`. */
  setScreen(x, y0, y1, height) {
    const quad = [x, y0, 0, x, y1, 0, x, y1, height, x, y0, 0, x, y1, height, x, y0, height];
    const rim = [x, y0, 0, x, y1, 0, x, y1, 0, x, y1, height, x, y1, height, x, y0, height, x, y0, height, x, y0, 0];
    this.#dropScreen();
    this.screen = { quad: buffer(this.gl, new Float32Array(quad)), rim: buffer(this.gl, new Float32Array(rim)) };
  }
  #dropScreen() {
    if (this.screen) for (const b of [this.screen.quad, this.screen.rim]) this.gl.deleteBuffer(b);
  }
  /** Points as x, y, z triples. Give the same ones with more at the end as they gather, and only the new ones are sent. */
  setDots(xyz, count = xyz.length / 3) {
    const { gl, dots } = this;
    if (count === dots.count) return;
    gl.bindBuffer(gl.ARRAY_BUFFER, dots.buffer);
    if (count > dots.room || count < dots.count) {
      dots.room = Math.max(1024, 2 * count);
      gl.bufferData(gl.ARRAY_BUFFER, 12 * dots.room, gl.DYNAMIC_DRAW);
      dots.count = 0;
    }
    gl.bufferSubData(gl.ARRAY_BUFFER, 12 * dots.count, xyz.subarray(3 * dots.count, 3 * count));
    dots.count = count;
  }
  #draw(buf, mode, count, tint, round = 0) {
    const { gl, solid } = this;
    gl.bindBuffer(gl.ARRAY_BUFFER, buf);
    gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 0, 0);
    gl.uniform4fv(solid.at("tint"), tint);
    gl.uniform1i(solid.at("round_"), round);
    gl.drawArrays(mode, 0, count);
  }
  draw({ width, height, view, relief, gain = 2.2, dotSize = 3, hue = 0, look = looks.dark }) {
    const { gl, grid, surface, solid } = this;
    gl.viewport(0, 0, width, height);
    gl.clearColor(look.paper, look.paper, look.paper, 1);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.enableVertexAttribArray(0);
    if (!grid) return;
    gl.enable(gl.DEPTH_TEST);
    gl.disable(gl.BLEND);

    gl.useProgram(surface.p);
    gl.activeTexture(gl.TEXTURE0);
    gl.bindTexture(gl.TEXTURE_2D, this.texture);
    gl.uniform1i(surface.at("field"), 0);
    gl.uniformMatrix4fv(surface.at("view"), false, view.matrix);
    gl.uniform4f(surface.at("extent"), grid.x[0], grid.y[0], grid.nx * grid.dx, grid.ny * grid.dy);
    gl.uniform2f(surface.at("cells"), grid.nx, grid.ny);
    gl.uniform3fv(surface.at("eye"), view.eye);
    gl.uniform1f(surface.at("relief"), relief);
    gl.uniform1f(surface.at("gain"), gain * look.gain);
    gl.uniform1f(surface.at("cut"), this.cut);
    gl.uniform1f(surface.at("sign_"), this.signed ? 1 : 0);
    gl.uniform1f(surface.at("part"), this.part ? 1 : 0);
    gl.uniform2f(surface.at("hue"), Math.cos(hue), Math.sin(hue));
    gl.uniform1f(surface.at("lines"), this.lines);
    gl.uniform3f(surface.at("paper"), look.paper, look.strength, look.shadow);
    gl.bindBuffer(gl.ARRAY_BUFFER, this.corners);
    gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0);
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, this.index);
    gl.drawElements(gl.TRIANGLES, this.count, gl.UNSIGNED_INT, 0);

    // Glass and light on top: tested against the surface, but not hiding one another.
    gl.useProgram(solid.p);
    gl.uniformMatrix4fv(solid.at("view"), false, view.matrix);
    gl.uniform1f(solid.at("size"), dotSize);
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    gl.depthMask(false);
    for (const s of this.solids) {
      this.#draw(s.faces, gl.TRIANGLES, s.faceCount, [...glass(look, s.light), s.light]);
      this.#draw(s.rims, gl.LINES, s.rimCount, [...look.rim, 0.55]);
    }
    if (this.screen) {
      this.#draw(this.screen.quad, gl.TRIANGLES, 6, [...look.glass.map((v) => 0.86 * v), 0.07]);
      this.#draw(this.screen.rim, gl.LINES, 8, [...look.rim, 0.45]);
    }
    if (this.dots.count) {
      gl.disable(gl.DEPTH_TEST);
      this.#draw(this.dots.buffer, gl.POINTS, this.dots.count, [...look.dot, 0.8], 1);
    }
    gl.depthMask(true);
  }
}
return { GREY, program, MESH, buffer, camera, project, looks, fit, glass, turnedBody, Surface };
})();

// demos/kit/plain.js
const m_demos_kit_plain_js = (() => {
// A scene without WebGL 2, on an ordinary 2D canvas: straight from above. PlainSurface takes the same calls as Surface in
// surface.js, so what uses them need not care which it has.

const { phaseColour } = m_demos_kit_colour_js;
const { GREY, looks } = m_demos_kit_surface_js;

// Hue and brightness are looked up rather than computed: a frame has 65,000 points and this runs on the page's own thread.
const HUES = 1024;
const hues = new Float32Array(3 * HUES);
for (let i = 0; i < HUES; i++) {
  const a = (2 * Math.PI * i) / HUES;
  hues.set(phaseColour(Math.cos(a), Math.sin(a)), 3 * i);
}
const LEVELS = 4096;
const encoded = new Uint8ClampedArray(LEVELS + 1);
for (let i = 0; i <= LEVELS; i++) {
  const c = i / LEVELS;
  encoded[i] = Math.round(255 * (c <= 0.0031308 ? 12.92 * c : 1.055 * c ** (1 / 2.4) - 0.055));
}
const level = (c) => encoded[Math.min(LEVELS, Math.round(c * LEVELS))];

/** Colours `data` (re, im pairs) into the bytes `out`. `size` turns |ψ|² into what brightness follows.
 * With a `hue`, `data` is a height and the share of it that has that phase, as in a `part` surface. */
function paint(data, out, { gain, size = Math.sqrt, phase = true, hue = null, look = looks.dark }) {
  const turn = HUES / (2 * Math.PI);
  const { paper, strength } = look;
  gain *= look.gain;
  const grey = paper ? [0.03, 0.03, 0.05] : [0.92, 0.94, 1];
  const own = hue === null ? null : phaseColour(Math.cos(hue), Math.sin(hue));
  for (let i = 0, n = data.length / 2; i < n; i++) {
    const re = data[2 * i];
    const im = data[2 * i + 1];
    if (own) {
      const glow = 1 - Math.exp(-gain * Math.abs(re));
      const share = Math.min(Math.max(im, 0), 1);
      for (let k = 0; k < 3; k++) out[4 * i + k] = level(paper * (1 - glow) + (GREY[k] * (1 - share) + own[k] * share) * strength * glow);
      out[4 * i + 3] = 255;
      continue;
    }
    const glow = 1 - Math.exp(-gain * size(re * re + im * im));
    if (phase) {
      const h = 3 * ((Math.round(Math.atan2(im, re) * turn) + HUES) % HUES);
      for (let k = 0; k < 3; k++) out[4 * i + k] = level(paper * (1 - glow) + hues[h + k] * strength * glow);
    } else {
      for (let k = 0; k < 3; k++) out[4 * i + k] = level(paper * (1 - glow) + grey[k] * glow);
    }
    out[4 * i + 3] = 255;
  }
}

function layer(width, height) {
  const canvas = document.createElement("canvas");
  canvas.width = width;
  canvas.height = height;
  return { canvas, context: canvas.getContext("2d") };
}
/** A hidden canvas with one pixel per value of a field `width` across and `height` down. */
function sheet(old, width, height) {
  if (old?.canvas.width === width && old.canvas.height === height) return old;
  const it = layer(width, height);
  return { ...it, image: it.context.createImageData(width, height) };
}

/**
 * The map from the floor to a `width` by `height` canvas, as setTransform's six numbers. `yaw` turns the view as the camera's
 * does: at 0 x runs to the right, at -π/2 it runs up. `bounds` is what must fit: x min, x max, y min, y max.
 */
function fromAbove([x0, x1, y0, y1], { width, height, yaw, margin = 0.94 }) {
  const [c, s] = [Math.cos(yaw), Math.sin(yaw)];
  const across = Math.abs(c) * (x1 - x0) + Math.abs(s) * (y1 - y0);
  const up = Math.abs(s) * (x1 - x0) + Math.abs(c) * (y1 - y0);
  const k = margin * Math.min(width / across, height / up);
  const [mx, my] = [(x0 + x1) / 2, (y0 + y1) / 2];
  return [k * c, k * s, k * s, -k * c, width / 2 - k * (c * mx + s * my), height / 2 - k * (s * mx - c * my)];
}

/** What a body of revolution covers on the floor: a disc, or a strip as long as it is tall once it lies down. */
function shadow({ lathe, at: [x, y], lean = 0, toward = 0 }) {
  const wide = Math.max(...lathe.map(([r]) => r));
  const long = lathe.at(-1)[1] * Math.sin(lean);
  const [c, s] = [Math.cos(toward), Math.sin(toward)];
  return Array.from({ length: 24 }, (_, i) => {
    const a = (2 * Math.PI * (i + 0.5)) / 24;
    const u = wide * Math.cos(a) + (Math.cos(a) > 0 ? long : 0);
    const v = wide * Math.sin(a);
    return [x + u * c - v * s, y + u * s + v * c];
  });
}

const rgb = (tint) => tint.map((v) => Math.round(255 * v)).join(" ");

class PlainSurface {
  flat = true;
  constructor(context, { cut = 1e9, lines = 10, part = false } = {}) {
    Object.assign(this, { context, cut, lines, part });
    this.solids = [];
    this.dots = { xyz: null, count: 0, drawn: 0, layer: null, key: "" };
  }
  setField(grid, data) {
    this.grid = grid;
    this.data = data;
    this.stale = true;
  }
  setSolids(prisms) {
    this.solids = prisms;
  }
  setScreen(x, y0, y1, height) {
    this.screen = { x, y0, y1, height };
  }
  setDots(xyz, count) {
    if (count < this.dots.count) this.dots.key = ""; // cleared, so start the layer again
    Object.assign(this.dots, { xyz, count });
  }
  draw({ width, height, yaw, points, gain = 2.2, dotSize = 3, hue = 0, look = looks.dark }) {
    const { context: c, grid, screen } = this;
    const dark = look.paper === 0;
    c.setTransform(1, 0, 0, 1, 0, 0);
    c.fillStyle = dark ? "#000" : "#fff";
    c.fillRect(0, 0, width, height);
    if (!grid) return;
    if (this.stale || this.look !== look || this.hue !== hue) {
      this.stale = false;
      this.look = look;
      this.hue = hue;
      // The field's rows are x and its columns y, so the sheet has y across and x down.
      this.field = sheet(this.field, grid.ny, grid.nx);
      paint(this.data, this.field.image.data, { gain, hue: this.part ? hue : null, look });
      this.field.context.putImageData(this.field.image, 0, 0);
    }
    const [xs, ys] = [0, 1].map((i) => points.map((p) => p[i]));
    // The upright screen is a line from here, so it is laid on its back, away from the slits.
    const bounds = [Math.min(...xs), Math.max(...xs, screen ? screen.x + screen.height : -Infinity), Math.min(...ys), Math.max(...ys)];
    const at = fromAbove(bounds, { width, height, yaw });
    this.at = at;
    const pixel = 1 / Math.hypot(at[0], at[1]);
    c.setTransform(...at);

    const rows = Math.min(grid.nx, Math.ceil((this.cut - grid.x[0]) / grid.dx));
    c.save();
    c.transform(0, grid.dy, grid.dx, 0, grid.x[0] - grid.dx / 2, grid.y[0] - grid.dy / 2);
    c.imageSmoothingEnabled = true;
    c.drawImage(this.field.canvas, 0, 0, grid.ny, rows, 0, 0, grid.ny, rows);
    c.restore();

    // Floor lines, only where the wave is fainter than they are.
    const [xa, xb] = [grid.x[0], grid.x[0] + rows * grid.dx];
    const [ya, yb] = [grid.y[0], grid.y[0] + grid.ny * grid.dy];
    c.globalCompositeOperation = dark ? "lighten" : "darken";
    c.beginPath();
    const { lines } = this;
    for (let x = lines * Math.ceil(xa / lines); x < xb; x += lines) c.moveTo(x, ya), c.lineTo(x, yb);
    for (let y = lines * Math.ceil(ya / lines); y < yb; y += lines) c.moveTo(xa, y), c.lineTo(xb, y);
    c.lineWidth = pixel;
    c.strokeStyle = dark ? "#282828" : "#ececef";
    c.stroke();
    c.globalCompositeOperation = "source-over";

    const outline = (corners, fill, stroke) => {
      c.beginPath();
      corners.forEach(([x, y], i) => c[i ? "lineTo" : "moveTo"](x, y));
      c.closePath();
      c.fillStyle = fill;
      c.fill();
      c.lineWidth = 1.5 * pixel;
      c.strokeStyle = stroke;
      c.stroke();
    };
    for (const s of this.solids) outline(s.outline ?? shadow(s), `rgb(${rgb(look.glass)} / ${0.15 + (s.light ?? 0.1)})`, `rgb(${rgb(look.rim)} / 0.7)`);
    if (screen) {
      const { x, y0, y1, height: tall } = screen;
      outline([[x, y0], [x + tall, y0], [x + tall, y1], [x, y1]], `rgb(${rgb(look.glass)} / 0.09)`, `rgb(${rgb(look.rim)} / 0.55)`);
      this.#dots(width, height, at, dotSize, `rgb(${rgb(look.dot)} / 0.8)`);
    }
  }
  /** Dots stay where they land, so each is drawn once, on a layer of its own. */
  #dots(width, height, at, size, style) {
    const { dots, screen, context: c } = this;
    const key = [width, height, style, ...at].join();
    if (dots.key !== key) {
      dots.key = key;
      dots.drawn = 0;
      dots.layer = layer(width, height);
      dots.layer.context.fillStyle = style;
    }
    const { context: l, canvas } = dots.layer;
    for (let i = dots.drawn; i < dots.count; i++) {
      const x = screen.x + dots.xyz[3 * i + 2];
      const y = dots.xyz[3 * i + 1];
      l.fillRect(at[0] * x + at[2] * y + at[4] - size / 2, at[1] * x + at[3] * y + at[5] - size / 2, size, size);
    }
    dots.drawn = dots.count;
    c.setTransform(1, 0, 0, 1, 0, 0);
    c.drawImage(canvas, 0, 0);
  }
}
return { HUES, hues, level, paint, fromAbove, PlainSurface };
})();

// demos/kit/volume.js
const m_demos_kit_volume_js = (() => {
// Draws a wavefunction in three dimensions as a glowing cloud: WebGL 2 walks a ray through it for every pixel. Cloud reads a hydrogen
// state, or two superposed, from two small tables, one along r and one along cos θ. Fog reads any ψ from a block of values.
// Both take a context, data and sizes, and know nothing about the page.

const { GLSL_COLOUR } = m_demos_kit_colour_js;
const { buffer, looks, program } = m_demos_kit_surface_js;

const GAIN = 20;

const VERTEX = `#version 300 es
in vec2 corner;
out vec2 at;
void main() { at = corner; gl_Position = vec4(corner, 0.0, 1.0); }`;

const FRAGMENT = (source) => `#version 300 es
precision highp float;
precision highp sampler2D;
precision highp sampler3D;
uniform vec3 eye, right, up, back; // the camera, with the edge of what there is at 1
uniform vec2 lens;         // half the picture's width and height at a distance of 1
uniform float gain;
uniform float cut;         // density below this does not show
uniform vec2 paper;        // the background from 0 (black) to 1 (white), and how strong colours are on it
in vec2 at;
out vec4 colour;
${GLSL_COLOUR}
${source}
void main() {
  vec3 ray = normalize(at.x * lens.x * right + at.y * lens.y * up - back);
  float b = dot(eye, ray);
  float d = b * b - dot(eye, eye) + 1.0;
  vec3 light = vec3(0.0);
  float clear = 1.0;           // the share of what lies behind that still shows
  if (d > 0.0) {
    const int STEPS = 72;
    float half_ = sqrt(d);
    float stride = 2.0 * half_ / float(STEPS);
    // Starting each ray at its own depth trades bands for fine grain.
    float s = -b - half_ + stride * fract(52.9829189 * fract(dot(gl_FragCoord.xy, vec2(0.06711056, 0.00583715))));
    for (int i = 0; i < STEPS && clear > 0.01; i++, s += stride) {
      vec3 p = eye + s * ray;
      if (dot(p, p) > 1.0) continue;
      vec2 z = psi(p);
      float here = max(dot(z, z) - cut, 0.0);
      float glow = 1.0 - exp(-gain * here * stride);
      if (glow < 0.002) continue;
      // Shaded by whether the cloud thins out or thickens towards the lamp, which gives it a body.
      vec2 lamp = psi(p + 0.07 * normalize(0.55 * up + 0.35 * back - 0.75 * right));
      float open_ = 1.0 - max(dot(lamp, lamp) - cut, 0.0) / (here + 0.02);
      light += clear * glow * paper.y * phaseColour(z) * clamp(0.62 + 0.55 * open_, 0.16, 1.25);
      clear *= 1.0 - glow;
    }
  }
  // The z axis, one pixel wide, behind everything that glows.
  vec3 side = cross(ray, vec3(0.0, 0.0, 1.0));
  float miss = abs(dot(eye, side)) / max(length(side), 1e-6);
  float along = (eye.z - ray.z * dot(eye, ray)) / max(dot(side, side), 1e-6);
  if (abs(along) < 1.0) light += mix(0.06, -0.45, paper.x) * clear * (1.0 - smoothstep(0.5, 1.5, miss / fwidth(miss)));
  colour = vec4(encode(light + clear * paper.x), 1.0);
}`;

const ATOM = `
uniform sampler2D radial;  // R₁, R₂ against r, up to the atom's edge
uniform sampler2D polar;   // Θ₁, Θ₂ against cos θ
uniform ivec2 turns;       // m₁, m₂
uniform vec2 beat;         // e^{−i(E₂−E₁)t}
vec2 times(vec2 a, vec2 b) { return vec2(a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x); }
vec2 around(vec2 e, int m) {   // e^{imφ} from e^{iφ}
  if (m < 0) e.y = -e.y;
  vec2 z = vec2(1.0, 0.0);
  for (int i = 0; i < abs(m); i++) z = times(z, e);
  return z;
}
vec2 psi(vec3 p) {
  float r = length(p);
  // Texel centres: the tables' first and last entries sit on the ends of their ranges.
  vec2 R = texture(radial, vec2((r * 1023.0 + 0.5) / 1024.0, 0.5)).rg;
  vec2 T = texture(polar, vec2(((0.5 + 0.5 * p.z / max(r, 1e-6)) * 511.0 + 0.5) / 512.0, 0.5)).rg;
  vec2 e = p.xy / max(length(p.xy), 1e-6);
  return R.x * T.x * around(e, turns.x) + R.y * T.y * times(beat, around(e, turns.y));
}
`;

/** ψ in a block of n × n × n values. The nucleus has more of them than the edge: a value at u from −1 to 1 sits at u·|u|^½. */
const BLOCK = `
uniform sampler3D block;
uniform float n;
vec2 psi(vec3 p) {
  vec3 u = sign(p) * pow(abs(p), vec3(2.0 / 3.0));
  return texture(block, (0.5 + 0.5 * u) * (1.0 - 1.0 / n) + 0.5 / n).rg;
}`;


function table(gl, width, data) {
  const t = gl.createTexture();
  gl.bindTexture(gl.TEXTURE_2D, t);
  for (const [k, v] of [["MIN_FILTER", "LINEAR"], ["MAG_FILTER", "LINEAR"], ["WRAP_S", "CLAMP_TO_EDGE"], ["WRAP_T", "CLAMP_TO_EDGE"]]) {
    gl.texParameteri(gl.TEXTURE_2D, gl[`TEXTURE_${k}`], gl[v]);
  }
  gl.pixelStorei(gl.UNPACK_ALIGNMENT, 4);
  gl.texImage2D(gl.TEXTURE_2D, 0, gl.RG16F, width, 1, 0, gl.RG, gl.FLOAT, data);
  return t;
}

class Volume {
  constructor(gl, source) {
    this.gl = gl;
    this.program = program(gl, VERTEX, FRAGMENT(source), "corner");
    this.quad = buffer(gl, new Float32Array([-1, -1, 1, -1, -1, 1, 1, 1]));
  }
  /** `own(at)` sets what is particular to the kind of volume. */
  render({ width, height, yaw, pitch, gain = GAIN, cut = 0, look = looks.dark }, own) {
    const { gl, program: { p, at } } = this;
    gl.viewport(0, 0, width, height);
    const back = [Math.sin(yaw) * Math.cos(pitch), -Math.cos(yaw) * Math.cos(pitch), Math.sin(pitch)];
    const right = [Math.cos(yaw), Math.sin(yaw), 0];
    const up = [-Math.sin(yaw) * Math.sin(pitch), Math.cos(yaw) * Math.sin(pitch), Math.cos(pitch)];
    const { distance, lens } = Cloud.frame(width / height);
    gl.disable(gl.DEPTH_TEST);
    gl.disable(gl.BLEND);
    gl.useProgram(p);
    own(at);
    gl.uniform3fv(at("eye"), back.map((v) => v * distance));
    gl.uniform3fv(at("right"), right);
    gl.uniform3fv(at("up"), up);
    gl.uniform3fv(at("back"), back);
    gl.uniform2fv(at("lens"), lens);
    gl.uniform1f(at("gain"), gain);
    gl.uniform1f(at("cut"), cut);
    gl.uniform2f(at("paper"), look.paper, look.strength);
    gl.enableVertexAttribArray(0);
    gl.bindBuffer(gl.ARRAY_BUFFER, this.quad);
    gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0);
    gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
  }
  /** A camera that lets the outer sixth of the sphere, where there is next to nothing, run off the frame. */
  static frame(aspect) {
    const distance = 3.6;
    const edge = 0.84 / Math.sqrt(distance * distance - 1);
    return { distance, lens: aspect > 1 ? [edge * aspect, edge] : [edge, edge / aspect] };
  }
}

class Cloud extends Volume {
  constructor(gl) {
    super(gl, ATOM);
  }
  setAtom(atom) {
    const { gl } = this;
    for (const t of [this.radial, this.polar]) if (t) gl.deleteTexture(t);
    // Half floats run out near 6e-8, so the radial table is sent in units of the picture's own scale.
    this.radial = table(gl, 1024, atom.radial.map((v) => v / atom.scale));
    this.polar = table(gl, 512, atom.polar);
    this.atom = atom;
  }
  /** `beat` is the phase of the second state against the first's, −(E₂ − E₁)t/ħ. */
  draw({ beat, ...state }) {
    const { gl, atom } = this;
    if (!atom) return;
    this.render(state, (at) => {
      [this.radial, this.polar].forEach((t, i) => {
        gl.activeTexture(gl.TEXTURE0 + i);
        gl.bindTexture(gl.TEXTURE_2D, t);
      });
      gl.uniform1i(at("radial"), 0);
      gl.uniform1i(at("polar"), 1);
      gl.uniform2i(at("turns"), atom.states[0][2], atom.states[1]?.[2] ?? 0);
      gl.uniform2f(at("beat"), Math.cos(beat), Math.sin(beat));
    });
  }
}

/** Where along an axis, from −1 to 1, the values of a Fog's block sit. */
const places = (n) => Float64Array.from({ length: n }, (_, i) => {
  const u = (2 * i) / (n - 1) - 1;
  return u * Math.sqrt(Math.abs(u));
});
class Fog extends Volume {
  constructor(gl) {
    super(gl, BLOCK);
  }
  /** `data` has re, im pairs with x running fastest and z slowest, on `places(n)` along each axis. */
  setBlock(data, n) {
    const { gl } = this;
    if (!this.block) {
      this.block = gl.createTexture();
      gl.bindTexture(gl.TEXTURE_3D, this.block);
      for (const [k, v] of [["MIN_FILTER", "LINEAR"], ["MAG_FILTER", "LINEAR"], ["WRAP_S", "CLAMP_TO_EDGE"], ["WRAP_T", "CLAMP_TO_EDGE"], ["WRAP_R", "CLAMP_TO_EDGE"]]) {
        gl.texParameteri(gl.TEXTURE_3D, gl[`TEXTURE_${k}`], gl[v]);
      }
    }
    gl.bindTexture(gl.TEXTURE_3D, this.block);
    gl.pixelStorei(gl.UNPACK_ALIGNMENT, 4);
    if (this.n === n) gl.texSubImage3D(gl.TEXTURE_3D, 0, 0, 0, 0, n, n, n, gl.RG, gl.FLOAT, data);
    else gl.texImage3D(gl.TEXTURE_3D, 0, gl.RG16F, n, n, n, 0, gl.RG, gl.FLOAT, data);
    this.n = n;
  }
  draw(state) {
    const { gl, block, n } = this;
    if (!block) return;
    this.render(state, (at) => {
      gl.activeTexture(gl.TEXTURE0);
      gl.bindTexture(gl.TEXTURE_3D, block);
      gl.uniform1i(at("block"), 0);
      gl.uniform1f(at("n"), n);
    });
  }
}
return { GAIN, Cloud, places, Fog };
})();

// demos/kit/soft.js
const m_demos_kit_soft_js = (() => {
// The 3D pictures without a graphics card, a browser or a hurry: the shaders of surface.js and volume.js worked out in plain
// JavaScript, for stills. A second or two for each, and the same picture as on the screen.

const { phaseColour } = m_demos_kit_colour_js;
const { camera, glass, GREY, looks, MESH, project, turnedBody } = m_demos_kit_surface_js;
const { Cloud, GAIN } = m_demos_kit_volume_js;

const encode = (v) => 255 * (v <= 0.0031308 ? 12.92 * Math.max(v, 0) : 1.055 * Math.min(v, 1) ** (1 / 2.4) - 0.055);
const mix = (a, b, t) => a + (b - a) * t;
const unit = (v) => {
  const l = Math.hypot(...v);
  return v.map((x) => x / l);
};

/** ψ between the grid's points, by Catmull-Rom through sixteen of them as in the shader. `u` counts along y and `v` along x. */
function sampler({ nx, ny }, data) {
  const w = (t) => [((-0.5 * t + 1) * t - 0.5) * t, (1.5 * t - 2.5) * t * t + 1, ((-1.5 * t + 2) * t + 0.5) * t, (0.5 * t - 0.5) * t * t];
  const keep = (i, n) => Math.min(Math.max(i, 0), n - 1);
  return (u, v) => {
    const [j0, i0] = [Math.floor(u), Math.floor(v)];
    const [a, b] = [w(u - j0), w(v - i0)];
    let re = 0;
    let im = 0;
    for (let i = 0; i < 4; i++) {
      const row = keep(i0 - 1 + i, nx) * ny;
      for (let j = 0; j < 4; j++) {
        const q = 2 * (row + keep(j0 - 1 + j, ny));
        const weight = a[j] * b[i];
        re += weight * data[q];
        im += weight * data[q + 1];
      }
    }
    return [re, im];
  };
}

/** What Surface.draw draws, into the RGBA bytes `out`. */
function softSurface(out, { width, height, view, relief, gain, look = looks.dark, dotSize, grid, data, solids = [], screen = null, dots = null, cut = 1e9, lines = 10, signed = false, part = false, hue = 0 }) {
  const { matrix: m } = view;
  const at = sampler(grid, data);
  const [x0, y0, sx, sy] = [grid.x[0], grid.y[0], grid.nx * grid.dx, grid.ny * grid.dy];
  const field = (p, q) => at(q * grid.ny, p * grid.nx);
  const tall = (z) => (signed || part ? z[0] : Math.hypot(z[0], z[1]));
  const own = phaseColour(Math.cos(hue), Math.sin(hue));
  const tone = (z) => (part ? own.map((v, k) => mix(GREY[k], v, Math.min(Math.max(z[1], 0), 1))) : phaseColour(z[0], z[1]));
  /** Pixel across, pixel down, 1/w (largest for what is nearest), for a point of the scene. */
  const put = (x, y, z) => {
    const w = m[3] * x + m[7] * y + m[11] * z + m[15];
    return [((m[0] * x + m[4] * y + m[8] * z + m[12]) / w + 1) * (width / 2), (1 - (m[1] * x + m[5] * y + m[9] * z + m[13]) / w) * (height / 2), 1 / w];
  };
  const near = new Float32Array(width * height); // 1/w of what shows at each pixel
  const place = new Float32Array(2 * width * height).fill(-1); // where on the floor that is, as shares of the field
  const triangle = (a, b, c, each) => {
    const area = (b[0] - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (b[1] - a[1]);
    if (!area) return;
    const from = Math.max(0, Math.ceil(Math.min(a[1], b[1], c[1]) - 0.5));
    const to = Math.min(height - 1, Math.floor(Math.max(a[1], b[1], c[1]) - 0.5));
    const left = Math.max(0, Math.ceil(Math.min(a[0], b[0], c[0]) - 0.5));
    const right = Math.min(width - 1, Math.floor(Math.max(a[0], b[0], c[0]) - 0.5));
    for (let j = from; j <= to; j++) {
      for (let i = left; i <= right; i++) {
        const [x, y] = [i + 0.5, j + 0.5];
        const u = ((x - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (y - a[1])) / area;
        const v = ((b[0] - a[0]) * (y - a[1]) - (x - a[0]) * (b[1] - a[1])) / area;
        if (u < 0 || v < 0 || u + v > 1) continue;
        each(j * width + i, a[2] + u * (b[2] - a[2]) + v * (c[2] - a[2]), u, v);
      }
    }
  };

  // The surface: first which part of it shows at each pixel, then its colour there, once.
  const [mx, my] = MESH;
  const corners = [];
  for (let i = 0; i <= mx; i++) {
    for (let j = 0; j <= my; j++) corners.push(put(x0 + (i / mx) * sx, y0 + (j / my) * sy, relief * tall(field(i / mx, j / my))));
  }
  for (let i = 0; i < mx; i++) {
    for (let j = 0; j < my; j++) {
      const q = i * (my + 1) + j;
      for (const [a, b, c] of [[[i, j], [i + 1, j], [i, j + 1]], [[i, j + 1], [i + 1, j], [i + 1, j + 1]]]) {
        const [A, B, C] = [a, b, c].map(([k, l]) => corners[q + (k - i) * (my + 1) + (l - j)]);
        triangle(A, B, C, (pixel, d, u, v) => {
          if (d <= near[pixel]) return;
          const along = (n, k) => (a[n] * A[2] * (1 - u - v) + b[n] * B[2] * u + c[n] * C[2] * v) / d / k;
          const p = along(0, mx);
          if (x0 + p * sx > cut) return;
          near[pixel] = d;
          place[2 * pixel] = p;
          place[2 * pixel + 1] = along(1, my);
        });
      }
    }
  }
  const { paper, strength, shadow } = look;
  const rgb = new Float32Array(3 * width * height).fill(encode(paper));
  const light = unit([-0.35, 0.55, 0.9]);
  const flat = Math.min(relief, 1);
  const [dp, dq] = [1 / grid.nx, 1 / grid.ny];
  const world = (pixel) => [x0 + place[2 * pixel] * sx, y0 + place[2 * pixel + 1] * sy];
  for (let j = 0, pixel = 0; j < height; j++) {
    for (let i = 0; i < width; i++, pixel++) {
      if (!near[pixel]) continue;
      const [p, q] = [place[2 * pixel], place[2 * pixel + 1]];
      const z = field(p, q);
      const size = part ? Math.abs(z[0]) : Math.hypot(z[0], z[1]);
      const shown = 1 - Math.exp(-gain * look.gain * size);
      const [x, y] = world(pixel);
      const normal = unit([
        (-relief * (tall(field(p + dp, q)) - tall(field(p - dp, q)))) / (2 * dp * sx),
        (-relief * (tall(field(p, q + dq)) - tall(field(p, q - dq)))) / (2 * dq * sy), 1,
      ]);
      const look_ = unit([view.eye[0] - x, view.eye[1] - y, view.eye[2] - relief * tall(z)]);
      const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
      const lit = mix(1, (signed ? 0.6 : 0.35) + (signed ? 0.7 : 0.85) * Math.max(dot(normal, light), 0), flat * shadow);
      const shine = flat * Math.max(dot(normal, unit(light.map((v, k) => v + look_[k]))), 0) ** 60;
      // How far a pixel reaches on the floor, for floor lines one pixel wide.
      const beside = i + 1 < width && near[pixel + 1] ? pixel + 1 : pixel - 1;
      const below = j + 1 < height && near[pixel + width] ? pixel + width : pixel - width;
      const steps = [beside, below].map((o) => (near[o] ? world(o) : [x, y]));
      const reach = [0, 1].map((k) => Math.abs(steps[0][k] - [x, y][k]) + Math.abs(steps[1][k] - [x, y][k]) || 1e-6);
      const g = [x, y].map((v, k) => (Math.abs(v / lines - Math.round(v / lines)) * lines) / reach[k]);
      const line = mix(0.022, -0.16, paper) * (1 - Math.min(g[0], g[1], 1));
      tone(z).forEach((v, k) => (rgb[3 * pixel + k] = encode(mix(paper + line, v * lit * strength + 0.45 * shine, shown))));
    }
  }

  // Glass and light on top, tested against the surface but not hiding one another. The tints are the screen's own values.
  const lay = (pixel, tint, a) => {
    for (let k = 0; k < 3; k++) rgb[3 * pixel + k] = mix(rgb[3 * pixel + k], 255 * tint[k], a);
  };
  const face = (points, tint, a) => {
    const q = points.map((p) => put(...p));
    for (let i = 2; i < q.length; i++) triangle(q[0], q[i - 1], q[i], (pixel, d) => d >= near[pixel] && lay(pixel, tint, a));
  };
  const thick = Math.max(1, Math.round(width / 900));
  const edge = (from, to, tint, a) => {
    const [p, q] = [put(...from), put(...to)];
    const n = Math.ceil(Math.max(Math.abs(q[0] - p[0]), Math.abs(q[1] - p[1]), 1));
    const steep = Math.abs(q[1] - p[1]) > Math.abs(q[0] - p[0]);
    for (let i = 0; i < n; i++) {
      const [x, y, d] = p.map((v, k) => mix(v, q[k], (i + 0.5) / n));
      for (let o = 0; o < thick; o++) {
        const [X, Y] = [Math.floor(x) + (steep ? o : 0), Math.floor(y) + (steep ? 0 : o)];
        const pixel = Y * width + X;
        if (X >= 0 && Y >= 0 && X < width && Y < height && d >= near[pixel] * 0.9995) lay(pixel, tint, a);
      }
    }
  };
  for (const { outline, height: h, light: own = 0.1, ...body } of solids) {
    const tint = glass(look, own);
    if (body.lathe) {
      const { faces, rims } = turnedBody(body);
      const point = (a, i) => a.slice(3 * i, 3 * i + 3);
      for (let i = 0; i < faces.length / 3; i += 3) face([point(faces, i), point(faces, i + 1), point(faces, i + 2)], tint, own);
      for (let i = 0; i < rims.length / 3; i += 2) edge(point(rims, i), point(rims, i + 1), look.rim, 0.55);
      continue;
    }
    const n = outline.length;
    face(outline.map((p) => [...p, h]), tint, own);
    outline.forEach((p, i) => {
      const q = outline[(i + 1) % n];
      face([[...p, 0], [...q, 0], [...q, h], [...p, h]], tint, own);
      edge([...p, h], [...q, h], look.rim, 0.55);
      edge([...p, 0], [...q, 0], look.rim, 0.55);
      if (n <= 8) edge([...p, 0], [...p, h], look.rim, 0.55);
    });
  }
  if (screen) {
    const { x, y0: a, y1: b, height: h } = screen;
    const corners4 = [[x, a, 0], [x, b, 0], [x, b, h], [x, a, h]];
    face(corners4, look.glass.map((v) => 0.86 * v), 0.07);
    corners4.forEach((p, i) => edge(p, corners4[(i + 1) % 4], look.rim, 0.45));
  }
  const r = dotSize / 2;
  for (let i = 0; i < (dots?.length ?? 0); i += 3) {
    const [x, y] = put(dots[i], dots[i + 1], dots[i + 2]);
    for (let Y = Math.max(0, Math.floor(y - r)); Y <= Math.min(height - 1, y + r); Y++) {
      for (let X = Math.max(0, Math.floor(x - r)); X <= Math.min(width - 1, x + r); X++) {
        const s = Math.min(Math.max((Math.hypot(X + 0.5 - x, Y + 0.5 - y) / r - 0.55) / 0.45, 0), 1);
        if (s < 1) lay(Y * width + X, look.dot, 0.8 * (1 - s * s * (3 - 2 * s)));
      }
    }
  }
  spread(rgb, out);
}
function spread(rgb, out) {
  for (let i = 0, n = rgb.length / 3; i < n; i++) {
    for (let k = 0; k < 3; k++) out[4 * i + k] = rgb[3 * i + k];
    out[4 * i + 3] = 255;
  }
}

/** ψ of one or two hydrogen states, from the tables of an Atom. */
function fromTables(atom, beat) {
  const [m1, m2] = [atom.states[0][2], atom.states[1]?.[2] ?? 0];
  const [c, s] = [Math.cos(beat), Math.sin(beat)];
  const table = (t, u) => {
    const i = Math.min(Math.floor(u), t.length / 2 - 2);
    return [mix(t[2 * i], t[2 * i + 2], u - i), mix(t[2 * i + 1], t[2 * i + 3], u - i)];
  };
  return (x, y, z) => {
    const r = Math.min(Math.hypot(x, y, z), 1);
    const R = table(atom.radial, r * 1023);
    const T = table(atom.polar, (0.5 + (0.5 * z) / Math.max(r, 1e-6)) * 511);
    const phi = Math.atan2(y, x);
    const [a, b] = [(R[0] * T[0]) / atom.scale, (R[1] * T[1]) / atom.scale];
    const [cu, su] = [Math.cos(m2 * phi), Math.sin(m2 * phi)];
    return [a * Math.cos(m1 * phi) + b * (c * cu - s * su), a * Math.sin(m1 * phi) + b * (c * su + s * cu)];
  };
}
/** ψ out of a Fog's block, between its values as a graphics card reads them. */
function fromBlock(block, n) {
  const place = (v) => (0.5 + 0.5 * Math.sign(v) * Math.cbrt(v * v)) * (n - 1);
  const [across, up] = [2 * n, 2 * n * n];
  return (x, y, z) => {
    const [u, v, w] = [place(x), place(y), place(z)];
    const [i, j, k] = [Math.min(Math.floor(u), n - 2), Math.min(Math.floor(v), n - 2), Math.min(Math.floor(w), n - 2)];
    const [a, b, c] = [u - i, v - j, w - k];
    const q = 2 * i + across * j + up * k;
    const row = (p) => (1 - a) * block[p] + a * block[p + 2];
    const plane = (p) => (1 - b) * row(p) + b * row(p + across);
    return [(1 - c) * plane(q) + c * plane(q + up), (1 - c) * plane(q + 1) + c * plane(q + up + 1)];
  };
}

/** What Cloud.draw or Fog.draw draws, into the RGBA bytes `out`. */
function softCloud(out, { width, height, atom, block, n, yaw, pitch, beat, gain = GAIN, cut = 0, look = looks.dark }) {
  const back = [Math.sin(yaw) * Math.cos(pitch), -Math.cos(yaw) * Math.cos(pitch), Math.sin(pitch)];
  const right = [Math.cos(yaw), Math.sin(yaw), 0];
  const up = [-Math.sin(yaw) * Math.sin(pitch), Math.cos(yaw) * Math.sin(pitch), Math.cos(pitch)];
  const { distance, lens } = Cloud.frame(width / height);
  const eye = back.map((v) => v * distance);
  const psi = block ? fromBlock(block, n) : fromTables(atom, beat);
  const lampward = unit(up.map((v, k) => 0.55 * v + 0.35 * back[k] - 0.75 * right[k])).map((v) => 0.07 * v);
  const { paper, strength } = look;
  const STEPS = 72;
  const axis = (0.0015 * 900) / Math.min(width, height); // about as wide on paper as a pixel's line on a screen
  for (let j = 0, q = 0; j < height; j++) {
    for (let i = 0; i < width; i++, q += 4) {
      const [u, v] = [(2 * i + 1) / width - 1, 1 - (2 * j + 1) / height];
      const ray = unit([0, 1, 2].map((k) => u * lens[0] * right[k] + v * lens[1] * up[k] - back[k]));
      const b = eye[0] * ray[0] + eye[1] * ray[1] + eye[2] * ray[2];
      const d = b * b - distance * distance + 1;
      const light = [0, 0, 0];
      let clear = 1;
      if (d > 0) {
        const half = Math.sqrt(d);
        const stride = (2 * half) / STEPS;
        const grain = 52.9829189 * ((i * 0.06711056 + j * 0.00583715) % 1);
        let at = -b - half + stride * (grain % 1);
        for (let n = 0; n < STEPS && clear > 0.01; n++, at += stride) {
          const [x, y, z] = [eye[0] + at * ray[0], eye[1] + at * ray[1], eye[2] + at * ray[2]];
          if (x * x + y * y + z * z > 1) continue;
          const [re, im] = psi(x, y, z);
          const here = Math.max(re * re + im * im - cut, 0);
          const shown = 1 - Math.exp(-gain * here * stride);
          if (shown < 0.002) continue;
          const lamp = psi(x + lampward[0], y + lampward[1], z + lampward[2]);
          const open = 1 - Math.max(lamp[0] ** 2 + lamp[1] ** 2 - cut, 0) / (here + 0.02);
          const f = clear * shown * strength * Math.min(Math.max(0.62 + 0.55 * open, 0.16), 1.25);
          phaseColour(re, im).forEach((hue, k) => (light[k] += f * hue));
          clear *= 1 - shown;
        }
      }
      const side = [ray[1], -ray[0], 0];
      const across = Math.max(Math.hypot(side[0], side[1]), 1e-6);
      const miss = Math.abs(eye[0] * side[0] + eye[1] * side[1]) / across;
      const along = (eye[2] - ray[2] * b) / across ** 2;
      const line = Math.abs(along) < 1 && miss < axis ? mix(0.06, -0.45, paper) * clear : 0;
      for (let k = 0; k < 3; k++) out[q + k] = encode(light[k] + line + clear * paper);
      out[q + 3] = 255;
    }
  }
}
return { camera, project, softSurface, softCloud };
})();

// demos/kit/pictures.js
const m_demos_kit_pictures_js = (() => {
// The kinds of picture a demo can have. Each one draws on a canvas in a page and writes the same picture as SVG for a still, from
// the same state: { frame, params, t, w, h, theme, angle, keep, still, room, ratio }. None of them knows where its canvas is. `room` is
// how much of the height buttons take up at the bottom, and `ratio` how many pixels go to a point.

const { Recorder, SANS, SERIF, pixels } = m_demos_kit_draw_js;
const { PlainSurface } = m_demos_kit_plain_js;
const { softCloud, softSurface } = m_demos_kit_soft_js;
const { Surface, camera, fit, looks, project } = m_demos_kit_surface_js;
const { Cloud, Fog } = m_demos_kit_volume_js;

/*
 * What all of them may say about themselves:
 *   label      what the picture shows, for someone who cannot see it
 *   home       (aspect, state) => { yaw, pitch }, in radians: it can be turned, and this is how it starts
 *   low, high  how far it tips
 *   above      true if it also has a view from straight above; `home` then gives the turn there too, as `above`
 *   touch      (x, y, state) => a time to go to, or null, for a press or a drag at that place
 *   hand       what a hand can do on it: functions `down`, `move`, `up`, `cancel`, `over` (no button pressed) and `leave`, each
 *              called with a point { x, y, touch } in the picture, and `key` with a key's name. Then come the state, with `floor(x, y)`
 *              for the place on the floor of a 3D picture, and the view, to `act` on or `set`. What they return false for goes on to
 *              turn the view as usual. `scroll: true` leaves a finger's up and down strokes to the page, and
 *              `scroll: "free"` does so too, but not for a stroke that `down` took hold with. What a hand is in the middle of
 *              belongs in `state.keep`, where `draw` finds it. `state.hands` is true there if hands are allowed at all
 *   dense      the most pixels it is drawn with for each point, 2 by default
 */

/** Pixels to a point in the parts of a still that are pixels: about `fine`, but no more than programs that read SVG take in one picture. */
const density = (fine, { w, h }) => Math.min(fine, Math.sqrt(2.2e6 / (w * h)));

/**
 * A picture drawn with a 2D context: `draw(c, state)`, on `state.w` by `state.h` points. The background is there already. A
 * still is made by the same function on a context that writes SVG, which has the calls listed in draw.js.
 */
const canvas = (draw, more = {}) => ({
  ...more,
  live(element) {
    const c = element.getContext("2d");
    return {
      draw(state) {
        const [kx, ky] = [element.width / state.w, element.height / state.h];
        c.setTransform(kx, 0, 0, ky, 0, 0);
        c.globalAlpha = 1;
        c.fillStyle = state.theme.paper;
        c.fillRect(0, 0, state.w, state.h);
        begin(c);
        draw(c, state);
      },
      destroy() {},
    };
  },
  still(c, state) {
    begin(c);
    draw(c, state);
  },
});
function begin(c) {
  c.lineJoin = "round";
  c.lineCap = "butt";
  c.textAlign = "left";
  c.textBaseline = "alphabetic";
  c.font = `13px ${SANS}`;
}

/** Keeps a WebGL 2 picture through a lost context, and gives a plain one instead where there is no WebGL 2. */
function graphics(element, { gpu, plain, again }) {
  const gl = element.getContext("webgl2", { antialias: true, alpha: false, powerPreference: "high-performance" });
  if (!gl) return { flat: true, made: plain(element.getContext("2d", { alpha: false })), destroy() {} };
  const it = { flat: false, made: null, failed: false };
  const make = () => {
    try {
      it.made = gpu(gl);
    } catch (e) {
      console.error(e);
      it.failed = true;
    }
  };
  const lost = (e) => {
    e.preventDefault();
    it.made = null;
  };
  const back = () => {
    make();
    again();
  };
  element.addEventListener("webglcontextlost", lost);
  element.addEventListener("webglcontextrestored", back);
  make();
  it.destroy = () => {
    element.removeEventListener("webglcontextlost", lost);
    element.removeEventListener("webglcontextrestored", back);
    it.made = null;
    gl.getExtension("WEBGL_lose_context")?.loseContext(); // a page may only have a few of these, so it goes back at once
  };
  return it;
}

/**
 * A complex field over a floor, as a lit surface with glass standing in it. `scene(state)` says what there is now:
 *   field        { grid, data }: re, im pairs, and the grid they are on
 *   corners(up)  the points that must fit in the picture, with heights times `up`
 *   relief       the height of |ψ| = 1; `gain` is how fast brightness follows
 *   solids       prisms { outline, height, light }; `screen` an upright one { x, y0, y1, height }; `dots` x, y, z triples on it
 *   pins         words at points of the scene, [{ text, at }]. Those with a `rank` give way to a higher one that they would cover
 *   hue          for a `part` surface, the phase of the share that has one
 * `cut`, `lines`, `signed` and `part` are as in surface.js.
 */
const surface = (scene, { cut, lines, signed, part, ...more }) => ({
  high: 1.45, low: 0.12, ...more,
  live(element, again) {
    const g = graphics(element, {
      gpu: (gl) => new Surface(gl, { cut, lines, signed, part }),
      plain: (c) => new PlainSurface(c, { cut, lines, part }),
      again,
    });
    let [on, data, solids, screen] = [];
    let seen = null; // the camera of the last picture
    return {
      /** The point of the floor under a point of the picture, given as shares of its width and height. */
      floor(u, v) {
        if (g.flat) {
          const [a, b, c, d, e, f] = g.made?.at ?? [];
          const [x, y] = [u * element.width - e, v * element.height - f];
          return a === undefined ? null : [(d * x - c * y) / (a * d - b * c), (a * y - b * x) / (a * d - b * c)];
        }
        return seen && onFloor(seen, 2 * u - 1, 1 - 2 * v);
      },
      get at() { return g.made?.at; },
      get flat() { return g.flat; },
      get failed() { return g.failed; },
      draw(state) {
        if (!g.made) return [];
        if (on !== g.made) [on, data, solids, screen] = [g.made];
        const s = scene(state);
        if (data !== s.field.data) g.made.setField(s.field.grid, (data = s.field.data));
        const [now, wall] = [JSON.stringify(s.solids ?? []), JSON.stringify(s.screen ?? null)];
        if (now !== solids) g.made.setSolids(JSON.parse((solids = now)));
        if (wall !== screen) {
          screen = wall;
          if (s.screen) g.made.setScreen(s.screen.x, s.screen.y0, s.screen.y1, s.screen.height);
        }
        if (s.dots) g.made.setDots(s.dots, s.dots.length / 3);
        const { width, height } = element;
        const look = looks[state.theme.name] ?? looks.dark;
        const dotSize = (2.6 * width) / state.w;
        if (g.flat) {
          g.made.draw({ width, height, yaw: state.home.above ?? 0, points: s.corners(0), gain: s.gain, hue: s.hue, dotSize, look });
          const m = g.made.at;
          return (s.pins ?? []).map(({ text, at: [x, y] }) => ({ text, at: [(m[0] * x + m[2] * y + m[4]) / width, (m[1] * x + m[3] * y + m[5]) / height] }));
        }
        const { view, relief } = eye(s, state);
        seen = view.matrix;
        g.made.draw({ width, height, view, relief, gain: s.gain, hue: s.hue, dotSize, look });
        return pinned(s.pins, view.matrix, state);
      },
      destroy: g.destroy,
    };
  },
  still(c, state) {
    const s = scene(state);
    const { view, relief } = eye(s, state);
    const fine = density(2.4, state);
    const [width, height] = [state.w, state.h].map((v) => Math.round(v * fine));
    pixels(c, {
      width, height, at: [0, 0, state.w, state.h],
      fill: (out) => softSurface(out, {
        width, height, view, relief, gain: s.gain, look: looks[state.theme.name], dotSize: 2.6 * fine,
        ...s.field, hue: s.hue, solids: s.solids, screen: s.screen, dots: s.dots, cut, lines, signed, part,
      }),
    });
    letter(c, pinned(s.pins, view.matrix, state), state);
  },
});
function eye(s, { angle: { yaw, pitch, flat }, w, h }) {
  return { view: fit(s.corners(1 - flat), { yaw, pitch, aspect: w / h }), relief: s.relief * (1 - flat) };
}
/** Where the line of sight through (u, v), each from −1 to 1, meets the floor. Null where it does not. */
function onFloor(m, u, v) {
  const [a, b, e] = [m[0] - u * m[3], m[4] - u * m[7], u * m[15] - m[12]];
  const [c, d, f] = [m[1] - v * m[3], m[5] - v * m[7], v * m[15] - m[13]];
  const det = a * d - b * c;
  const at = [(e * d - b * f) / det, (a * f - e * c) / det];
  return Math.abs(det) > 1e-12 && m[3] * at[0] + m[7] * at[1] + m[15] > 0 ? at : null;
}
const pinned = (pins = [], matrix, { w, h } = {}) => {
  const out = [];
  for (const { text, at, rank } of ranked(pins)) {
    const [x, y] = project(matrix, at);
    const it = { text, at: [(1 + x) / 2, (1 - y) / 2] };
    const covers = ({ text: other, at: [a, b] }) => Math.abs(a - it.at[0]) * w < 4.8 * (text.length + other.length) && Math.abs(b - it.at[1]) * h < 17;
    if (rank === undefined || !w || !out.some(covers)) out.push(it);
  }
  return out;
};
const ranked = (pins) => (pins.some(({ rank }) => rank !== undefined) ? [...pins].sort((a, b) => (b.rank ?? Infinity) - (a.rank ?? Infinity)) : pins);
/** Pins as words in a still; on a page they are elements over the canvas. */
function letter(c, pins, { w, h, theme }) {
  c.font = `italic 19px ${SERIF}`;
  c.textAlign = "center";
  c.textBaseline = "middle";
  c.fillStyle = theme.ink;
  for (const { text, at: [x, y] } of pins) if (Math.min(x, y, 1 - x, 1 - y) >= 0) c.fillText(text, x * w, y * h);
}

/**
 * A glowing cloud in three dimensions. `scene(state)` gives { atom, beat } for hydrogen states from the tables of an Atom, or, with
 * `block: true` among the rest, { block, n } for any ψ as a block of values (see Fog in volume.js). `slice(c, state, size)` draws a
 * plane of it where there is no WebGL 2. `cut` hides what is thinner than that, and `gain` is how fast the rest becomes solid.
 */
const cloud = (scene, slice, more) => ({
  high: 1.45, low: -1.45, dense: 1.25, ...more, // every pixel is a walk through the atom, so it is drawn a little coarser
  live(element, again) {
    const g = graphics(element, { gpu: (gl) => (more.block ? new Fog(gl) : new Cloud(gl)), plain: (c) => c, again });
    let [on, atom] = [];
    return {
      get flat() { return g.flat; },
      get failed() { return g.failed; },
      draw(state) {
        if (!g.made) return [];
        const { width, height } = element;
        const s = scene(state);
        const look = looks[state.theme.name] ?? looks.dark;
        if (g.flat) {
          const c = g.made;
          c.setTransform(1, 0, 0, 1, 0, 0);
          c.fillStyle = state.theme.paper;
          c.fillRect(0, 0, width, height);
          return slice(c, { ...state, look }, [width, height]);
        }
        if (on !== g.made) [on, atom] = [g.made];
        if (s.block) {
          if (atom !== s.block) g.made.setBlock((atom = s.block), s.n);
        } else if (atom !== s.atom.radial) {
          atom = s.atom.radial;
          g.made.setAtom(s.atom);
        }
        const { yaw, pitch } = state.angle;
        g.made.draw({ width, height, yaw, pitch, beat: s.beat, gain: s.gain, cut: s.cut, look });
        return pinned(s.pins, across(state));
      },
      destroy: g.destroy,
    };
  },
  still(c, state) {
    const s = scene(state);
    const { yaw, pitch } = state.angle;
    const [width, height] = [state.w, state.h].map((v) => Math.round(v * density(1.6, state)));
    pixels(c, { width, height, at: [0, 0, state.w, state.h], fill: (out) => softCloud(out, { width, height, ...s, yaw, pitch, look: looks[state.theme.name] }) });
    letter(c, pinned(s.pins, across(state)), state);
  },
});
function across({ angle: { yaw, pitch }, w, h }) {
  const { distance, lens } = Cloud.frame(w / h);
  return camera({ target: [0, 0, 0], yaw, pitch, distance, aspect: lens[0] / lens[1], fov: 2 * Math.atan(lens[1]) }).matrix;
}

/** Where a picture is seen from: its own first view, turned by hand or by the page, or straight from above. */
class Turntable {
  yaw = null;
  pitch = null;
  above = 0; // on the way from 0, the turned view, to 1
  goal = 0;
  constructor({ low = 0.12, high = 1.45 }) {
    Object.assign(this, { low, high });
  }
  turn(dx, dy) {
    if (this.yaw === null || this.above > 0) return false;
    this.yaw += dx;
    this.pitch = Math.min(Math.max(this.pitch + dy, this.low), this.high);
    return true;
  }
  /** Moves on towards the view it is going to. True while it is on the way. */
  advance(seconds) {
    if (this.above === this.goal) return false;
    const step = seconds / 0.7;
    this.above = this.goal > this.above ? Math.min(this.goal, this.above + step) : Math.max(this.goal, this.above - step);
    return true;
  }
  angles(home) {
    this.yaw ??= home.yaw;
    this.pitch ??= home.pitch;
    const s = this.above * this.above * (3 - 2 * this.above);
    return { yaw: this.yaw * (1 - s) + (home.above ?? 0) * s, pitch: this.pitch * (1 - s) + (Math.PI / 2 - 2e-4) * s, flat: s };
  }
}

/**
 * One of a demo's pictures as SVG text, drawn from a frame with no page and no graphics card. `width` and `height` are in points.
 * `yaw`, `pitch` and `above` turn it as they do a live one.
 */
function draw(demo, { frame, params, t }, { picture = "stage", width = 640, height = 360, theme, yaw = null, pitch = null, above = 0 }) {
  const p = demo.pictures[picture];
  const c = new Recorder(`${demo.name}-`);
  const state = { frame, params, t, w: width, h: height, theme, keep: {}, still: true, room: 0, ratio: 1 };
  if (p.home) {
    const table = Object.assign(new Turntable(p), { yaw, pitch, above });
    state.home = p.home(width / height, state);
    state.angle = table.angles(state.home);
  }
  p.still(c, state);
  return c.svg(width, height, { title: p.label, paper: theme.paper });
}
return { canvas, surface, onFloor, cloud, Turntable, draw };
})();

// demos/sim.js
const m_demos_sim_js = (() => {
// The physics behind the gallery, on QMKit alone: no drawing and no DOM, so tests/js/demos.test.mjs runs it in Node.
//
// Natural units, ħ = m = 1, unless a demo says otherwise: a packet of wavenumber k moves at speed k with energy k²/2.

const qm = m_js_qmkit_js;

// Each demo's simulation keeps to one form, which kit/run.js drives: `t` is its clock, `advance(by)` moves that on, and `frame()` is
// what there is to see and to read. Some also have `end`, `set`, `seek` or something that can be asked of them by name.

const sum = (a, from, to) => {
  let s = 0;
  for (let i = from; i < to; i++) s += a[i];
  return s;
};

/** One particle on a 2D grid, evolved with an absorbing edge that remembers what it took. */
class Scene {
  constructor({ grid, V, A = null, mask, psi, dt, tEnd }) {
    Object.assign(this, { grid, V, psi, dt, tEnd, t: 0 });
    this.stepper = qm.evolve2d.splitStep({ grid, V, dt, mask, A });
    this.absorbed = new Float64Array(grid.size);
    let peak = 0;
    for (let q = 0; q < grid.size; q++) peak = Math.max(peak, psi.re[q] ** 2 + psi.im[q] ** 2);
    this.peak = Math.sqrt(peak); // |ψ| at the start, the unit of height and brightness
    this.start = { re: psi.re.slice(), im: psi.im.slice() };
  }
  /** Back to the start, without working out the potential again. */
  rewind() {
    this.psi = { re: this.start.re.slice(), im: this.start.im.slice() };
    this.absorbed.fill(0);
    this.t = 0;
  }
  advance(steps) {
    this.psi = this.stepper.step(this.psi, steps, this.absorbed);
    this.t += steps * this.dt;
  }
  /** ψ in units of its starting peak, interleaved for a two-channel texture. */
  texture(out = new Float32Array(2 * this.grid.size)) {
    const { re, im } = this.psi;
    for (let q = 0; q < re.length; q++) {
      out[2 * q] = re[q] / this.peak;
      out[2 * q + 1] = im[q] / this.peak;
    }
    return out;
  }
  /** What the page shows of a frame, besides the wave. */
  report() {
    return {};
  }
  /** Probability in each column of cells, on the grid and already absorbed, so the total stays 1. */
  columns() {
    const { nx, ny, dx, dA } = this.grid;
    const p = this.grid.marginals(this.psi).x;
    for (let i = 0; i < nx; i++) p[i] = p[i] * dx + sum(this.absorbed, i * ny, (i + 1) * ny) * dA;
    return p;
  }
}

/** A scene from its start to its end, on a clock that runs from 0 to 1. */
class Pass {
  t = 0;
  end = 1;
  constructor(scene) {
    this.scene = scene;
    this.steps = Math.ceil(scene.tEnd / scene.dt);
    this.done = 0;
  }
  advance(by) {
    this.t = Math.min(this.t + by, this.end);
    const to = Math.floor(this.t * this.steps + 1e-6);
    if (to > this.done) this.scene.advance(to - this.done);
    this.done = to;
  }
  frame() {
    const { grid: { x, y, nx, ny, dx, dy }, edges, expected } = this.scene;
    const data = this.scene.texture();
    return { grid: { x, y, nx, ny, dx, dy }, data, edges, expected, ...this.scene.report(), spare: [data] };
  }
}

/** ∫|φ(k)|² T(k²/2) dk: what a wall that is straight along y lets through of a packet with a spread of k_x. */
function averageT(packet, barrier) {
  const s = packet.sigmaK;
  const lo = Math.max(packet.k0 - 7 * s, 1e-3);
  const n = 1200;
  const dk = (packet.k0 + 7 * s - lo) / n;
  const k = Float64Array.from({ length: n }, (_, i) => lo + (i + 0.5) * dk);
  const phi = packet.phi(k);
  let total = 0;
  for (let i = 0; i < n; i++) total += (phi.re[i] ** 2 + phi.im[i] ** 2) * barrier.solve(k[i] ** 2 / 2).T;
  return total * dk;
}

// --- tunnelling ----------------------------------------------------------------------------------------------------------
// dt stays below 4π/k_max² (k_max = π/dx): above that, split-step couples the packet to grid waves with 2π/dt more energy,
// which show up as faint fast streaks.
const TUNNEL = { length: [56, 40], n: [512, 128], start: -13, sigma: 2.2, gap: 1.5, edge: 5, dt: 0.014 };

class Tunnelling extends Scene {
  constructor({ shape = "wall", energy = 4.5, height = 6, size = 0.5, angle = 0 } = {}) {
    const { n, length, start, sigma, gap, edge, dt } = TUNNEL;
    const grid = qm.Grid2D.periodic({ n, length });
    const k = Math.sqrt(2 * energy);
    const th = (angle * Math.PI) / 180;
    const px = qm.packets.freeGaussian({ sigma0: sigma, x0: start, k0: k * Math.cos(th) });
    const py = qm.packets.freeGaussian({ sigma0: sigma, x0: start * Math.tan(th), k0: k * Math.sin(th) });

    // The edges of the walls along x, or a round pillar with an edge softened over about one cell.
    const edges = shape === "double" ? [0, size, size + gap, 2 * size + gap] : [0, size];
    let V = new Float64Array(grid.size);
    if (height > 0 && shape === "pillar") {
      for (let i = 0; i < grid.nx; i++) {
        for (let j = 0; j < grid.ny; j++) {
          const r = Math.hypot(grid.x[i], grid.y[j]);
          V[i * grid.ny + j] = height / (1 + Math.exp((r - size) / (0.3 * grid.dx)));
        }
      }
    } else if (height > 0) {
      const wall = new Float64Array(grid.nx);
      for (let e = 0; e < edges.length; e += 2) {
        grid.gx.coverage(edges[e], edges[e + 1]).forEach((c, i) => (wall[i] += height * c));
      }
      V = grid.product(wall, new Float64Array(grid.ny).fill(1));
    }
    super({
      grid, V, dt,
      mask: qm.evolve2d.absorbingMask({ grid, width: edge }),
      psi: grid.normalize(grid.product(px.psi(grid.x), py.psi(grid.y))),
      tEnd: (3.2 * -start) / px.k0,
    });
    this.edges = shape === "pillar" ? [-size, size] : edges;
    this.expected = null;
    if (shape !== "pillar") {
      const levels = edges.map((_, i) => (i % 2 === 0 ? height : 0));
      this.expected = averageT(px, qm.scatter.piecewise({ edges, V: [0, ...levels] }));
    }
  }
  report() {
    return { shares: this.shares() };
  }
  /** Probability before, inside and beyond the obstacle. For a pillar, beyond means past it in x, either side. */
  shares() {
    const p = this.columns();
    const { x, nx, dx } = this.grid;
    const [a, b] = [this.edges[0], this.edges[this.edges.length - 1]];
    const out = { before: 0, inside: 0, beyond: 0 };
    for (let i = 0; i < nx; i++) {
      // The cell's share left of each face, so that a wall edge inside a cell splits it.
      const left = (e) => Math.min(Math.max((e - x[i]) / dx + 0.5, 0), 1);
      out.before += p[i] * left(a);
      out.inside += p[i] * (left(b) - left(a));
      out.beyond += p[i] * (1 - left(b));
    }
    return out;
  }
}

// --- double slit ------------------------------------------------------------------------------------------------------------
const SLITS = {
  length: [52, 60], center: [-2, 0], n: [256, 256], start: -16, sigma: [2.2, 3.4],
  wall: [-5, -4.2], height: 80, screen: 18, edge: 5, dt: 0.01,
  tube: { at: [-4.6, 0], radius: 0.5, shield: 1.1 }, // the solenoid of the Aharonov-Bohm demo, and the solid sleeve round it
};

class DoubleSlit extends Scene {
  /**
   * `flux`, unless null, puts a long solenoid inside the wall between the slits, in a sleeve the electron cannot enter: a flux
   * in units of h/e, pointing up. The charge is −e, so in the units of h/q that QMKit takes it counts negative.
   */
  constructor({ k = 5, separation = 6, width = 1.2, open = "both", flux = null } = {}) {
    const { n, length, center, start, sigma, wall, height, screen, edge, dt, tube } = SLITS;
    const grid = qm.Grid2D.periodic({ n, length, center });
    const px = qm.packets.freeGaussian({ sigma0: sigma[0], x0: start, k0: k });
    const py = qm.packets.freeGaussian({ sigma0: sigma[1] });
    const slits = [];
    if (open !== "lower") slits.push([separation / 2 - width / 2, separation / 2 + width / 2]);
    if (open !== "upper") slits.push([-separation / 2 - width / 2, -separation / 2 + width / 2]);
    const solid = new Float64Array(grid.ny).fill(height);
    for (const [a, b] of slits) grid.gy.coverage(a, b).forEach((c, j) => (solid[j] -= height * c));
    // A thin absorbing edge on three sides; on the fourth, an absorbing layer that starts at the screen and is the detector.
    const right = center[0] + length[0] / 2;
    const thin = qm.evolve1d.absorbingMask({ grid: grid.gx, width: edge });
    const deep = qm.evolve1d.absorbingMask({ grid: grid.gx, width: right - screen });
    const mx = grid.x.map((x, i) => (x < center[0] ? thin[i] : deep[i]));
    const my = qm.evolve1d.absorbingMask({ grid: grid.gy, width: edge });
    const V = grid.product(grid.gx.coverage(...wall), solid);
    const psi = grid.normalize(grid.product(px.psi(grid.x), py.psi(grid.y)));
    let A = null;
    const core = [];
    if (flux !== null) {
      A = qm.evolve2d.fluxTube({ grid, flux: -flux, radius: tube.radius, center: tube.at });
      for (let i = 0, q = 0; i < grid.nx; i++) {
        for (let j = 0; j < grid.ny; j++, q++) {
          const [x, y] = [grid.x[i] - tube.at[0], grid.y[j] - tube.at[1]];
          const r = Math.hypot(x, y);
          V[q] = Math.max(V[q], height / (1 + Math.exp((r - tube.shield) / (0.4 * grid.dx))));
          if (r < tube.radius) core.push(q);
          // Off the tube A is a gradient, so the packet that starts there is the free one times e^{iθ·flux}.
          const turn = -flux * (((Math.atan2(y, x) + 2 * Math.PI) % (2 * Math.PI)) - Math.PI);
          const [c, s, re] = [Math.cos(turn), Math.sin(turn), psi.re[q]];
          psi.re[q] = re * c - psi.im[q] * s;
          psi.im[q] = re * s + psi.im[q] * c;
        }
      }
    }
    super({ grid, dt, V, A, psi, mask: grid.product(mx, my), tEnd: (screen - start + 12) / k });
    this.core = core;
    this.inTube = 0; // the largest probability of finding the electron where the field is, at any moment so far
    if (flux) this.reference = noFlux({ k, separation, width, open });
    this.slits = slits;
    this.first = grid.x.findIndex((x) => x > screen);
    this.fringe = (((2 * Math.PI) / k) * (screen - wall[1])) / separation; // λD/d
  }
  advance(steps) {
    super.advance(steps);
    if (this.core.length) {
      const { re, im } = this.psi;
      this.inTube = Math.max(this.inTube, this.core.reduce((sum, q) => sum + re[q] ** 2 + im[q] ** 2, 0) * this.grid.dA);
    }
    // The same setting with no flux, run once alongside and then remembered.
    if (this.reference && this.reference.t < this.reference.tEnd) this.reference.advance(steps);
  }
  report() {
    const { reference: r } = this;
    return { clicks: this.clicks(), inTube: this.inTube, without: r && r.t >= r.tEnd ? r.clicks() : null };
  }
  /** Probability absorbed behind the screen so far, in each row of cells along y. */
  clicks() {
    const { nx, ny, dA } = this.grid;
    const p = new Float64Array(ny);
    for (let i = this.first; i < nx; i++) for (let j = 0; j < ny; j++) p[j] += this.absorbed[i * ny + j] * dA;
    return p;
  }
}

const plainRuns = new Map();
function noFlux(params) {
  const key = JSON.stringify(params);
  if (!plainRuns.has(key)) {
    plainRuns.clear();
    plainRuns.set(key, new DoubleSlit({ ...params, flux: 0 }));
  }
  return plainRuns.get(key);
}

/** How far the fringes of `curve` have moved against those of `reference`, as a phase in degrees from 0 to 360. */
function fringePhase(curve, reference, y, spacing) {
  const q = (2 * Math.PI) / spacing;
  const at = (p) => p.reduce(([re, im], v, j) => [re + v * Math.cos(q * y[j]), im + v * Math.sin(q * y[j])], [0, 0]);
  const [a, b] = [at(curve), at(reference)];
  return (((Math.atan2(a[1], a[0]) - Math.atan2(b[1], b[0])) * 180) / Math.PI + 720) % 360;
}

/** Draws one row from non-negative weights, then a point inside its cell, uniformly. `total` is the sum of the weights. */
function sampleRow(weights, total, y, dy, random = Math.random) {
  let u = random() * total;
  let j = 0;
  while (j < weights.length - 1 && (u -= weights[j]) >= 0) j++;
  return y[j] + (random() - 0.5) * dy;
}

/** The detector screen: half its width, the height of the picture of it, bars along it, and dots kept one by one. */
const SCREEN = { reach: 24, tall: 9, bins: 72, room: 60000 };
const PAUSE = 0.0974; // between two passes, as a share of one

/**
 * Particles fired at a double slit in passes, `rate` of them in each, and the dots they leave. The clock counts passes. The wave does
 * the same in every pass, so from the second one on the dots need no more of it than what was noted down in the first.
 */
class SlitRun {
  end = Infinity;
  constructor(params, { rate = 1000, random = Math.random } = {}) {
    Object.assign(this, { rate, random });
    this.scene = new DoubleSlit(params);
    this.steps = Math.ceil(this.scene.tEnd / this.scene.dt);
    this.period = Math.round(this.steps * (1 + PAUSE));
    this.arrivals = []; // what each step of a pass brings to each row of the screen
    this.whole = null; // and all of them together
    this.waved = 0; // steps the wave itself has made in the pass it is in
    this.clear();
  }
  /** Wipes the screen and starts a new pass. */
  clear() {
    this.t = 0;
    this.done = 0;
    this.hits = 0;
    this.fired = 0;
    this.dots = new Float32Array(3 * SCREEN.room);
    this.bins = new Float64Array(SCREEN.bins);
    this.#begin();
    this.#wave(0);
  }
  #begin() {
    // Each particle fired gets a number, and leaves its dot when the total chance of arrival passes it.
    this.left = Array.from({ length: Math.round(this.rate) }, () => this.random()).sort((p, q) => q - p);
    this.fired += this.left.length;
    this.sum = 0;
    this.landed = false;
    this.arrived = this.whole ?? new Float64Array(this.scene.grid.ny);
  }
  /** Brings the wave to this step of a pass. */
  #wave(step) {
    if (step < this.waved) {
      this.scene.rewind();
      this.waved = 0;
    }
    if (step > this.waved) this.scene.advance(step - this.waved);
    this.waved = step;
  }
  advance(passes) {
    this.t += passes;
    const to = Math.floor(this.t * this.period + 1e-6);
    for (; this.done < to; this.done++) {
      const step = this.done % this.period;
      if (step === 0 && this.done > 0) this.#begin();
      if (step >= this.steps) continue;
      if (!this.arrivals[step]) {
        const before = step === 0 ? new Float64Array(this.scene.grid.ny) : this.arrived;
        this.#wave(step + 1);
        this.arrived = this.scene.clicks();
        this.arrivals.push(this.arrived.map((v, j) => Math.max(v - before[j], 0)));
        if (step === this.steps - 1) this.whole = this.arrived;
      }
      this.#land(this.arrivals[step]);
    }
    this.#wave(Math.min(this.done % this.period, this.steps));
  }
  #land(fresh) {
    const { reach, tall, bins, room } = SCREEN;
    const { y, dy } = this.scene.grid;
    const total = sum(fresh, 0, fresh.length);
    this.sum += total;
    while (this.left.length && this.left[this.left.length - 1] < this.sum) {
      this.left.pop();
      this.landed = true;
      const at = sampleRow(fresh, total, y, dy, this.random);
      const up = 0.35 + (tall - 0.7) * this.random(); // means nothing, and only keeps dots apart
      if (Math.abs(at) > reach) continue; // beyond the ends of the screen: a miss
      if (this.hits < room) this.dots.set([SLITS.screen, at, up], 3 * this.hits);
      this.bins[Math.min(bins - 1, Math.floor(((at + reach) / (2 * reach)) * bins))]++;
      this.hits++;
    }
  }
  frame() {
    const { scene, whole, hits, fired } = this;
    const { grid: { x, y, nx, ny, dx, dy }, slits, fringe } = scene;
    const { inTube, without } = scene.report();
    const data = scene.texture();
    const dots = this.dots.slice(0, 3 * Math.min(hits, SCREEN.room));
    return {
      grid: { x, y, nx, ny, dx, dy }, data, slits, fringe, hits, fired, dots, bins: this.bins.slice(), inTube, without,
      flying: !this.landed && this.done % this.period < this.steps, // fired, and none of this pass has arrived yet
      curve: whole ?? this.arrived, finished: whole !== null, // the chance of a dot in each row, complete after one pass
      shift: whole && without ? fringePhase(whole, without, y, fringe) : null,
      spare: [data, dots],
    };
  }
}

// --- quantum carpet -----------------------------------------------------------------------------------------------------------
/** A packet in a box of width 1, as a sum of its energy eigenstates. `period` is the full revival time 2πħ/E₁. */
function carpetState({ start = "packet", x0 = 0.3, sigma = 0.05, momentum = 0, count = 100 } = {}) {
  const well = qm.wells.infinite({ L: 1 });
  const grid = qm.Grid.dirichlet({ n: 1023, xMin: 0, xMax: 1 });
  const psi = start === "flat"
    ? new Float64Array(grid.n).fill(1)
    : qm.packets.freeGaussian({ sigma0: sigma, x0, k0: momentum * Math.PI }).psi(grid.x);
  const coeffs = [];
  let kept = 0;
  const all = grid.norm(psi) ** 2;
  for (let n = 1; n <= count && kept < 0.99999 * all; n++) {
    const c = grid.overlap(well.psi(n, grid.x), psi);
    coeffs.push(c);
    kept += c.re ** 2 + c.im ** 2;
  }
  const state = qm.superpose({ basis: well, coeffs });
  return { state, period: (2 * Math.PI) / well.energy(1), kept: kept / all };
}

/** A carpet as something to look at: the clock counts revival periods, up to the `window` that shows. */
const CARPET = { columns: 256, rows: 1400, now: 240 };
class CarpetRun {
  t = 0;
  constructor(params) {
    this.set(params, ["start"]);
  }
  set({ start, place, width, push, window }, changed) {
    if (window !== this.end) {
      this.t *= window / (this.end ?? window); // the same place on the picture
      this.end = window;
    }
    if (!this.made || changed.some((k) => k !== "window")) this.made = carpetState({ start, x0: place, sigma: width, momentum: push });
    const { state, period } = this.made;
    this.map = carpetTexture(state, 0, window * period, CARPET.rows, CARPET.columns);
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  frame() {
    const { map, end: window, made: { state, period } } = this;
    const t = this.t * period;
    return { map, window, now: carpetTexture(state, t, t, 1, CARPET.now), back: returned(state, t), levels: state.coeffs.length };
  }
}

/** |⟨Ψ(0)|Ψ(t)⟩|², 1 at a full revival. */
function returned(state, t) {
  let re = 0;
  let im = 0;
  state.probabilities.forEach((p, i) => {
    re += p * Math.cos(state.energies[i] * t);
    im -= p * Math.sin(state.energies[i] * t);
  });
  return re * re + im * im;
}

/** Ψ on nt × nx points, times e^{i⟨E⟩t}, a phase common to all of Ψ that nothing can measure; interleaved, one row per time. */
function carpetTexture(state, t0, t1, nt, nx) {
  const x = Float64Array.from({ length: nx }, (_, i) => (i + 0.5) / nx);
  const t = Float64Array.from({ length: nt }, (_, r) => t0 + ((t1 - t0) * (r + 0.5)) / nt);
  const { re, im } = state.psiMap(x, t);
  const out = new Float32Array(2 * nt * nx);
  for (let r = 0, q = 0; r < nt; r++) {
    const c = Math.cos(state.meanEnergy * t[r]);
    const s = Math.sin(state.meanEnergy * t[r]);
    for (let i = 0; i < nx; i++, q++) {
      out[2 * q] = re[q] * c - im[q] * s;
      out[2 * q + 1] = re[q] * s + im[q] * c;
    }
  }
  return out;
}

// --- a cat state in phase space ----------------------------------------------------------------------------------------------
/** An oscillator in two places at once, losing energy: lengths in x₀ = √(ħ/mω), momenta in ħ/x₀, time in turns of 2π/ω. */
const CAT = { reach: 7.2, n: 160, turns: 8 };

class CatState {
  /** `loss` is the share of its energy above the ground state that the oscillator loses in each turn. */
  constructor({ alpha = 2.5, phase = 0, loss = 0.05 } = {}) {
    Object.assign(this, { alpha, phase, kappa: -Math.log(1 - loss) / (2 * Math.PI) });
    const { reach, n } = CAT;
    const step = (2 * reach) / (n - 1);
    this.x = Float64Array.from({ length: n }, (_, i) => i * step - reach);
    this.grid = { x: this.x, y: this.x, dx: step, dy: step, nx: n, ny: n };
  }
  /** `riding` turns with the oscillator, so that what is left to see is the loss alone. */
  at(turns, riding = false) {
    const t = 2 * Math.PI * turns;
    const alpha = riding ? { re: this.alpha * Math.cos(t), im: this.alpha * Math.sin(t) } : this.alpha;
    const cat = qm.phaseSpace.cat({ alpha, phase: this.phase, kappa: this.kappa });
    const W = cat.wigner(this.x, this.x, t);
    const data = new Float32Array(2 * W.length); // πħW, which runs from −1 to 1; it is real, so its phase is 0 or π
    let lowest = 0;
    W.forEach((w, q) => {
      data[2 * q] = Math.PI * w;
      lowest = Math.min(lowest, Math.PI * w);
    });
    return { data, lowest, density: cat.density(this.x, t), coherence: cat.coherence(t), energy: Math.exp(-this.kappa * t), purity: cat.purity(t) };
  }
  /** Turns until half the interference is gone, and until half the energy is. */
  halves() {
    if (this.kappa === 0) return null;
    const left = 1 - Math.LN2 / (2 * this.alpha ** 2);
    return { interference: left > 0 ? -Math.log(left) / this.kappa / (2 * Math.PI) : Infinity, energy: Math.LN2 / this.kappa / (2 * Math.PI) };
  }
}

/** A cat state fading, with a clock that counts turns of the oscillator. */
class CatRun {
  t = 0;
  constructor(params) {
    this.set(params);
  }
  set({ alpha, loss, phase, watch }) {
    this.cat = new CatState({ alpha, phase: (phase * Math.PI) / 180, loss: loss / 100 });
    this.riding = watch === "riding";
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  frame() {
    return { ...this.cat.at(this.t, this.riding), grid: this.cat.grid, halves: this.cat.halves() };
  }
}

// --- hydrogen -----------------------------------------------------------------------------------------------------------------
/** Atomic units in the everyday ones: a₀ in nm, a hartree in eV, and ħ over a hartree in fs. */
function atomicUnits() {
  const u = qm.units.EV_NM_FS;
  const fineStructure = 7.2973525643e-3; // CODATA 2022
  const { a } = qm.hydrogen({ m: u.mE, hbar: u.hbar, k: fineStructure * u.hbar * u.c });
  const energy = (u.hbar * u.hbar) / (u.mE * a * a);
  return { length: a, energy, time: u.hbar / energy, hc: u.h * u.c };
}

/** One state of hydrogen, or two of them superposed, as the tables a picture is made from. States are [n, l, m]. */
class Atom {
  constructor({ first = [2, 1, 0], second = null, share = 0.5 } = {}) {
    const h = qm.hydrogen();
    const states = second ? [first, second] : [first];
    const size = second ? [Math.sqrt(1 - share), Math.sqrt(share)] : [1];
    // The sphere that holds all but one part in 300 of every state in use.
    const reach = (n, l) => {
      const dr = 0.05 * n;
      let sum = 0;
      let r = dr / 2;
      while (sum < 1 - 1 / 300) {
        sum += (h.radial(n, l, r) * r) ** 2 * dr;
        r += dr;
      }
      return r;
    };
    this.states = states;
    this.size = size;
    this.radius = Math.max(...states.map(([n, l]) => reach(n, l)));
    this.energies = states.map(([n]) => h.energy(n));
    const gap = second ? Math.abs(this.energies[1] - this.energies[0]) : 0;
    this.period = gap ? (2 * Math.PI) / gap : null;
    this.turn = second ? this.energies[1] - this.energies[0] : 0;
    // ⟨r⟩(t) = 2 Re(c₁c₂⟨1|r|2⟩ e^{−i(E₂−E₁)t}): no state of definite l has a mean position of its own.
    this.swing = second ? h.positionMatrix(first, second).map((v) => ({ re: 2 * size[0] * size[1] * v.re, im: 2 * size[0] * size[1] * v.im })) : null;

    // ψ_i = radial[i](r) · polar[i](cos θ) · e^{imφ}, tabulated for r from 0 to `radius` and cos θ from −1 to 1.
    const pairs = (n, f) => {
      const out = new Float32Array(2 * n);
      states.forEach((s, i) => f(s).forEach((v, j) => (out[2 * j + i] = v * size[i])));
      return out;
    };
    const r = Float64Array.from({ length: 1024 }, (_, j) => (this.radius * j) / 1023);
    const u = Float64Array.from({ length: 512 }, (_, j) => (2 * j) / 511 - 1);
    this.radial = pairs(r.length, ([n, l]) => h.radial(n, l, r));
    this.polar = new Float32Array(2 * u.length);
    states.forEach(([, l, m], i) => h.polar(l, m, u).forEach((v, j) => (this.polar[2 * j + i] = v)));
    // Brightness is counted from the density where the electron is likeliest to be, not at the nucleus, where it is highest.
    let best = 0;
    r.forEach((v, j) => (best = Math.max(best, Math.hypot(this.radial[2 * j], this.radial[2 * j + 1]) * v)));
    this.scale = best / (0.42 * this.radius);
  }
  mean(t) {
    if (!this.swing) return [0, 0, 0];
    const [c, s] = [Math.cos(this.turn * t), Math.sin(this.turn * t)];
    return this.swing.map((v) => v.re * c + v.im * s);
  }
  /** ψ on the plane through the nucleus that holds the x and z axes, over the first state's own phase, in units of `scale`. */
  slice(t, n = 180) {
    const [c, s] = [Math.cos(this.turn * t), -Math.sin(this.turn * t)];
    const out = new Float32Array(2 * n * n);
    this.plane ??= this.#plane(n);
    for (let q = 0; q < n * n; q++) {
      const [a, b] = [this.plane[2 * q], this.plane[2 * q + 1]];
      out[2 * q] = a + b * c;
      out[2 * q + 1] = b * s;
    }
    return out;
  }
  /** Row by row from the bottom: z is the first axis and x the second. */
  #plane(n) {
    const h = qm.hydrogen();
    const at = Float64Array.from({ length: n }, (_, i) => this.radius * ((2 * i + 1) / n - 1));
    const x = Float64Array.from({ length: n * n }, (_, q) => at[q % n]);
    const z = Float64Array.from({ length: n * n }, (_, q) => at[Math.floor(q / n)]);
    const out = new Float32Array(2 * n * n);
    this.states.forEach((s, i) => h.psi(s, x, new Float64Array(n * n), z).re.forEach((v, q) => (out[2 * q + i] = (v * this.size[i]) / this.scale)));
    return out;
  }
}

/** The states a picture can be asked for, as [n, l, m]. */
const STATES = {
  "1s": [1, 0, 0], "2s": [2, 0, 0], "2p0": [2, 1, 0], "2p1": [2, 1, 1], "3p0": [3, 1, 0], "3d0": [3, 2, 0], "3d1": [3, 2, 1], "3d2": [3, 2, 2],
  "4f0": [4, 3, 0], "4f2": [4, 3, 2],
};
/** One or two states of hydrogen, with a clock that counts beats between them. */
class AtomRun {
  t = 0;
  constructor(params) {
    this.set(params);
  }
  set({ first, second, share }) {
    this.alone = second === "none" || second === first;
    this.atom = new Atom({ first: STATES[first], second: this.alone ? null : STATES[second], share: share / 100 });
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  frame() {
    const { atom, alone, t } = this;
    const at = t * (atom.period ?? 0);
    return { atom, alone, at, beat: -atom.turn * at, mean: atom.mean(at) };
  }
}

// --- a driven qubit ------------------------------------------------------------------------------------------------------------
/** Frequencies in MHz, not angular, and times in µs. The drive's axis lies in the equator, at `phase` from x. */
class Qubit {
  constructor() {
    this.reset();
  }
  reset() {
    this.v = [0, 0, 1];
    this.t = 0;
  }
  advance(dt, { rabi = 0, detuning = 0, phase = 0 }) {
    this.v = qm.qubit.rotate(this.v, { omega: 2 * Math.PI * rabi, delta: 2 * Math.PI * detuning, phase, t: dt });
    this.t += dt;
  }
  get p1() {
    return qm.qubit.p1(this.v);
  }
}
/** The drive through a sequence: `[length, on]` pieces. `along(t)` is the piece running at t and what is left of it. */
function sequence(mode, { rabi, wait, window }) {
  const quarter = 1 / (4 * rabi);
  const pieces = mode === "ramsey" ? [[quarter, true], [wait, false], [quarter, true]] : [[window, true]];
  const total = pieces.reduce((s, [length]) => s + length, 0);
  return {
    pieces, total,
    along(t) {
      let from = 0;
      for (const [length, on] of pieces) {
        if (t < from + length - 1e-12) return { on, left: from + length - t };
        from += length;
      }
      return null;
    },
  };
}
const rabiCurve = ({ rabi, detuning }, t) => qm.qubit.rabi({ omega: 2 * Math.PI * rabi, delta: 2 * Math.PI * detuning, t });
const ramseyCurve = ({ rabi, wait }, detuning) => qm.qubit.ramsey({ omega: 2 * Math.PI * rabi, delta: 2 * Math.PI * detuning, wait });
/** The share of `shots` measurements that find state 1. */
function measure(p, shots, random = Math.random) {
  let ones = 0;
  for (let i = 0; i < shots; i++) if (random() < p) ones++;
  return ones / shots;
}

/** `shots` measurements to a dot, `window` µs of Rabi drive before it starts again, and the pause before that. */
const BLOCH = { shots: 100, window: 4, pause: 0.63, tick: 0.008, trail: 900, history: 1400 };
/**
 * A qubit in one of three modes: "rabi" and "ramsey" run their sequence over and over, and in "hand" it is driven while `drive` says so.
 * The clock counts µs, and starts again when a setting does.
 */
class BlochRun {
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.qubit = new Qubit();
    this.dots = []; // Ramsey runs measured: [detuning, share found in 1]
    this.held = null; // the phase of the drive a hand is on
    this.set(params, ["mode"]);
  }
  set({ mode, rabi, detuning, wait }, changed) {
    const fresh = changed.includes("mode");
    Object.assign(this, { mode, rabi, detuning });
    this.plan = mode === "hand" ? null : sequence(mode, { rabi, wait, window: BLOCH.window });
    if (mode === "ramsey") {
      if (fresh || changed.includes("rabi") || changed.includes("wait")) this.dots = [];
      else this.#take(ramseyCurve({ rabi, wait }, detuning));
    }
    if (mode !== "hand" || fresh) this.#restart();
    return true;
  }
  #restart() {
    this.t = 0;
    this.ticks = 0;
    this.#again();
  }
  #again() {
    this.qubit.reset();
    this.trail = [[...this.qubit.v, false]];
    this.history = [[0, 0]]; // [t, P₁]
  }
  #take(p) {
    this.dots = [...this.dots.slice(-399), [this.detuning, measure(p, BLOCH.shots, this.random)]];
  }
  /** Starts the runs and the dots over. */
  again() {
    this.dots = [];
    this.#restart();
  }
  drive(phase) {
    this.held = phase;
  }
  #turn(time, on, phase = 0) {
    this.qubit.advance(time, { rabi: on ? this.rabi : 0, detuning: this.detuning, phase });
    this.trail.push([...this.qubit.v, on]);
    this.history.push([this.qubit.t, this.qubit.p1]);
  }
  advance(by) {
    this.t += by;
    const { tick, pause } = BLOCH;
    const { plan, qubit } = this;
    const last = Math.floor(this.t / tick + 1e-6);
    const round = plan && Math.ceil((plan.total + pause) / tick);
    for (; this.ticks < last; this.ticks++) {
      if (!plan) {
        this.#turn(tick, this.held !== null, this.held ?? 0);
        continue;
      }
      if (this.ticks && this.ticks % round === 0) this.#again();
      let left = tick;
      for (let piece = plan.along(qubit.t); piece && left > 1e-12; piece = plan.along(qubit.t)) {
        const step = Math.min(left, piece.left);
        this.#turn(step, piece.on);
        left -= step;
        if (this.mode === "ramsey" && !plan.along(qubit.t)) this.#take(qubit.p1);
      }
    }
    this.trail = this.trail.slice(-BLOCH.trail);
    this.history = this.history.slice(-BLOCH.history);
  }
  frame() {
    const { qubit, trail, history, dots, mode, plan, held } = this;
    const on = mode === "hand" ? held !== null : Boolean(plan.along(qubit.t)?.on);
    return { v: qubit.v, p1: qubit.p1, time: qubit.t, trail, history, dots, on, held };
  }
}

// --- a Bell test ---------------------------------------------------------------------------------------------------------------
const BELL = { local: 2, quantum: 2 * Math.SQRT2, best: [0, 90, 45, 135] };

/** Spin pairs measured one at a time, each side choosing one of its two settings at random. Angles are a, a′, b, b′ in degrees. */
class BellRun {
  constructor({ angles = BELL.best, visibility = 1, source = "quantum" } = {}, { random = Math.random } = {}) {
    this.random = random;
    this.due = 0;
    this.every = 1; // each pair whose number this divides is remembered in `latest`, for a picture to show it one by one
    this.latest = []; // { n, setting, outcome }, oldest first
    const [a, a2, b, b2] = angles.map((d) => (d * Math.PI) / 180);
    this.source = source;
    this.pairs = [[a, b], [a, b2], [a2, b], [a2, b2]];
    this.expected = this.pairs.map(([p, q]) => (source === "quantum" ? qm.bell.correlation(p, q, visibility) : qm.bell.localCorrelation(p, q)));
    this.limit = qm.bell.chsh(this.expected);
    this.chances = this.pairs.map(([p, q]) => Object.values(qm.bell.probabilities(p, q, visibility)));
    this.counts = this.pairs.map(() => [0, 0, 0, 0]); // ++, +−, −+, −−
    this.n = 0;
    this.history = [];
    this.mark = 10;
  }
  /** Its clock counts pairs. */
  get t() {
    return this.due;
  }
  advance(pairs) {
    this.due += pairs;
    this.fire(Math.floor(this.due + 1e-6) - this.n);
  }
  frame() {
    return {
      n: this.n, counts: this.counts, expected: this.expected, limit: this.limit, history: this.history, ...this.estimate(),
      latest: this.latest,
    };
  }
  /** One pair: which settings were chosen, and what each side found. `hidden` is the direction that it carries, if its source gives it one. */
  pair(random = this.random, hidden = null) {
    const setting = Math.floor(4 * random());
    let outcome = 0;
    if (this.source === "quantum") {
      let u = random();
      while (outcome < 3 && (u -= this.chances[setting][outcome]) >= 0) outcome++;
    } else {
      // Both carry one hidden direction, drawn at the source, and each side answers from it and its own setting alone.
      const way = hidden ?? 2 * Math.PI * random();
      const [a, b] = this.pairs[setting].map((angle) => Math.cos(angle - way) > 0);
      outcome = (a ? 0 : 2) + (b ? 1 : 0);
    }
    return { setting, outcome };
  }
  count(last) {
    this.counts[last.setting][last.outcome]++;
    this.n++;
    if (this.n % this.every === 0) this.latest = [...this.latest.slice(-7), { n: this.n, ...last }];
    if (this.n >= this.mark) {
      const { S, sigmaS } = this.estimate();
      this.history.push([this.n, S, sigmaS]);
      this.mark = Math.max(this.n + 1, Math.ceil(this.n * 1.02));
    }
    return last;
  }
  fire(count, random = this.random) {
    let last = null;
    for (let i = 0; i < count; i++) last = this.count(this.pair(random));
    return last;
  }
  estimate() {
    return qm.bell.estimate(this.counts);
  }
}

// --- a quantum eraser ----------------------------------------------------------------------------------------------------------
/** Millimetres: light of 810 nm, slits 0.1 mm wide, and a screen 1 m away that is 16 mm across. `room` pairs are kept one by one. */
const ERASER = { reach: 8, width: 0.1, wavelength: 8.1e-4, distance: 1000, bins: 96, room: 60000 };
const WAITING = 2;

/**
 * Pairs of photons, one at a time. Each signal's place is drawn first, from the pattern that holds whatever its partner is asked, so
 * nothing about the question can reach it. The partner's answer, 0 for + or 1 for −, is drawn afterwards, given that place.
 */
class EraserRun {
  /** `turn` is the angle of the partner's polariser in degrees: 0 or 90 reads the path, 45 erases it. `phase` is in degrees. */
  constructor({ separation = 0.4, coherence = 1, turn = 45, phase = 0, later = false } = {}, { random = Math.random } = {}) {
    const { width, wavelength, distance, room, reach } = ERASER;
    Object.assign(this, { later, random });
    this.asked = 0; // how often dots already there have been sorted anew
    this.every = 1; // each pair whose number this divides is remembered in `latest`, for a picture to show it one by one
    this.points = Float64Array.from({ length: 401 }, (_, i) => (i / 200 - 1) * reach); // where the curves are worked out
    this.slits = qm.eraser.slits({ separation, width, wavelength, distance });
    this.coherence = coherence;
    this.x = new Float32Array(room);
    this.answer = new Uint8Array(room);
    this.kept = 0; // pairs held one by one; the counts below go on past `room`
    this.peak = this.slits.total(0);
    // The shape of light on this screen, for the estimates: a midpoint rule fine enough for the narrowest fringes.
    const n = 4000;
    this.at = Float64Array.from({ length: n }, (_, i) => reach * ((2 * i + 1) / n - 1));
    this.light = this.slits.total(this.at);
    this.#ask(turn, phase);
    this.#clear();
  }
  #ask(turn, phase) {
    this.theta = (turn * Math.PI) / 90; // half as far round for a polariser as for the state it picks out
    this.phase = (phase * Math.PI) / 180;
    this.visibility = qm.eraser.visibility(this.theta, this.coherence);
    this.distinguishability = qm.eraser.distinguishability(this.theta);
    const wave = (x) => Math.cos((2 * Math.PI * x) / this.slits.fringe - this.phase);
    const mean = (f) => this.light.reduce((s, w, i) => s + w * f(this.at[i]), 0) / this.light.reduce((s, w) => s + w, 0);
    this.wave = wave;
    this.moments = [mean(wave), mean((x) => wave(x) ** 2)];
  }
  #clear() {
    this.all = new Float64Array(ERASER.bins);
    this.sorted = [new Float64Array(ERASER.bins), new Float64Array(ERASER.bins)];
    this.n = 0;
    this.t = 0;
    this.latest = []; // { n, x, answer }, oldest first
    this.answered = [0, 0];
    this.sums = { all: 0, sorted: 0 }; // of cos(2πx/Λ − φ), and of the same times ±1 for the answer
  }
  get waiting() {
    return this.n - this.answered[0] - this.answered[1];
  }
  #bin(x) {
    return Math.min(ERASER.bins - 1, Math.floor(((x + ERASER.reach) / (2 * ERASER.reach)) * ERASER.bins));
  }
  #land(x) {
    this.all[this.#bin(x)]++;
    this.sums.all += this.wave(x);
    this.n++;
  }
  /** The partner of a signal that landed at `x` is measured. */
  #answer(x, random) {
    const { plus, minus } = this.slits.joint(x, { theta: this.theta, phase: this.phase, coherence: this.coherence });
    const answer = random() * (plus + minus) < plus ? 0 : 1;
    this.sorted[answer][this.#bin(x)]++;
    this.answered[answer]++;
    this.sums.sorted += answer ? -this.wave(x) : this.wave(x);
    return answer;
  }
  /** Fires pairs. With `later`, their partners are kept waiting, and no more fit once `room` of them are. */
  fire(count, { later = this.later, random = this.random } = {}) {
    for (let i = 0; i < count && !(later && this.kept === ERASER.room); i++) {
      let x;
      do x = ERASER.reach * (2 * random() - 1); while (random() * this.peak > this.slits.total(x));
      this.#land(x);
      const answer = later ? WAITING : this.#answer(x, random);
      if (this.n % this.every === 0) this.latest = [...this.latest.slice(-1), { n: this.n, x, answer }];
      if (this.kept === ERASER.room) continue;
      this.x[this.kept] = x;
      this.answer[this.kept++] = answer;
    }
  }
  /** Measures every partner still waiting. */
  measure(random = this.random) {
    this.asked++;
    this.latest = [];
    for (let i = 0; i < this.kept; i++) if (this.answer[i] === WAITING) this.answer[i] = this.#answer(this.x[i], random);
  }
  /** Asks something else from now on. Pairs already answered are spent, so they go; those still waiting stay where they landed. */
  ask(turn, phase) {
    this.#ask(turn, phase);
    this.#clear();
    let kept = 0;
    for (let i = 0; i < this.kept; i++) {
      if (this.answer[i] !== WAITING) continue;
      this.x[kept] = this.x[i];
      this.answer[kept++] = WAITING;
      this.#land(this.x[i]);
    }
    this.kept = kept;
    this.asked++;
    this.t = this.n;
  }
  /** Its clock counts pairs. */
  advance(pairs) {
    const from = Math.floor(this.t + 1e-6);
    this.t += pairs;
    this.fire(Math.floor(this.t + 1e-6) - from);
  }
  frame() {
    const { x, answer, kept, asked, n, waiting, answered, all, sorted, latest, visibility, distinguishability, phase } = this;
    const curves = this.curves(this.points, n - waiting);
    return {
      x, answer, kept, asked, n, waiting, answered, counts: [all, ...sorted], latest, visibility, distinguishability, phase,
      full: waiting === ERASER.room, points: this.points, curves: [this.curves(this.points, n).all, curves.plus, curves.minus], contrast: this.contrast(),
    };
  }
  /** The contrast of the fringes, measured from the dots: among the sorted ones, and in all of them together. Each with its error. */
  contrast() {
    const [mean, square] = this.moments;
    const estimate = (sum, n, offset) => {
      if (n < 2) return { value: 0, error: Infinity };
      return { value: (sum / n - offset) / square, error: Math.sqrt(Math.max(square - (sum / n) ** 2, 0) / n) / square };
    };
    return { sorted: estimate(this.sums.sorted, this.n - this.waiting, 0), all: estimate(this.sums.all, this.n, mean) };
  }
  /** What the bars tend to for `n` pairs in all: the curves for all, + and −, at each of `at`. */
  curves(at, n) {
    const scale = (n * this.light.length) / ERASER.bins / this.light.reduce((s, w) => s + w, 0);
    const { plus, minus } = this.slits.joint(at, { theta: this.theta, phase: this.phase, coherence: this.coherence });
    return { all: this.slits.total(at).map((v) => v * scale), plus: plus.map((v) => v * scale), minus: minus.map((v) => v * scale) };
  }
}

// --- ghost imaging ---------------------------------------------------------------------------------------------------------------
/** Millimetres. `spread` is that of a pair's middle; the camera is square, `reach` from its centre to each edge, `pixels` a side. */
const GHOST = { spread: 1, reach: 2.4, pixels: 64 };
/** What stands in the first beam, as openings [x0, x1, y0, y1] in mm. */
const OBJECTS = {
  slits: [[-0.75, -0.35, -1, 1], [0.35, 0.75, -1, 1]],
  F: [[-0.75, -0.35, -1.2, 1.2], [-0.35, 0.85, 0.8, 1.2], [-0.35, 0.45, -0.1, 0.3]],
  psi: [[-0.2, 0.2, -1.3, 1.3], [-1, -0.65, -0.2, 0.9], [0.65, 1, -0.2, 0.9], [-1, -0.2, -0.55, -0.2], [0.2, 1, -0.55, -0.2]],
};

/** Pairs sent one at a time: one of each to the object and the detector behind it, the other to a camera. */
class GhostRun {
  /** `source` is entangled, classical or thermal, `plane` position or momentum, and `delta` how close a pair's two places are. */
  constructor({ source = "entangled", plane = "position", object = "F", delta = 0.12 } = {}, { random = Math.random } = {}) {
    const { spread, reach, pixels } = GHOST;
    this.random = random;
    this.t = 0;
    this.shown = 1; // each pair whose number this divides is remembered in `latest`, for a picture to show it one by one
    this.latest = null; // { n, first, second, click }
    this.clicked = -Infinity; // the number of the last pair that clicked
    this.pairs = qm.ghost[source]({ delta, spread });
    this.plane = plane;
    // In the far field a lens turns wavenumber into place, 2·delta·spread mm for each rad/mm: with that, entangled pairs make a beam
    // there as wide as at the source, and with their places as sharply opposite as they were alike.
    this.lens = plane === "momentum" ? 2 * delta * spread : 1;
    this.object = OBJECTS[object];
    this.rects = this.object.map((r) => r.map((v) => v / this.lens));
    this.parts = this.pairs.parts(plane).map(({ weight, var: v, cov }) => ({
      weight, v, cov, size: this.lens * Math.sqrt(v), slope: cov / v, blur: this.lens * Math.sqrt(v - (cov * cov) / v),
    }));
    this.centres = Float64Array.from({ length: pixels }, (_, i) => reach * ((2 * i + 1) / pixels - 1));
    this.every = new Float64Array(pixels * pixels); // the camera on its own, and with a click from the other side
    this.kept = new Float64Array(pixels * pixels);
    this.sent = 0;
    this.clicks = 0;
    this.chance = this.pairs.click(plane, this.rects);
    // What the camera's kept photons tend to, per pair sent and pixel.
    const at = this.centres.map((v) => v / this.lens);
    const pixel = ((2 * reach) / pixels / this.lens) ** 2;
    this.expected = this.pairs.image(plane, this.rects, at, at).map((v) => v * pixel);
    // What each column would keep, per pair sent, if the clicks had nothing to do with the camera.
    const beam = this.pairs.beam(plane, at, at);
    this.byChance = at.map((_, i) => sum(beam, i * pixels, (i + 1) * pixels) * pixel * this.chance);
    // The share of kept photons whose partner had anything to do with them: the rest are there by chance.
    const share = (p) => p.weight * this.#passes(p.size);
    this.genuine = this.parts.reduce((s, p) => s + (p.cov === 0 ? 0 : share(p)), 0) / this.parts.reduce((s, p) => s + share(p), 0);
    const real = this.parts.find((p) => p.cov !== 0);
    this.blur = real ? real.blur / Math.abs(real.slope) : null; // in the object's own scale
    this.upsideDown = Boolean(real && real.slope < 0);
  }
  /** The chance that a round Gaussian beam of this size passes the object. */
  #passes(size) {
    const beam = qm.ghost.classical({ delta: size, spread: size * Math.sqrt(3 / 4) }); // of variance size² on each side
    return beam.click("position", this.object);
  }
  /** One pair: where each of the two arrives, and whether the first got through. */
  #pair(random) {
    let u = random();
    let i = 0;
    while (i < this.parts.length - 1 && (u -= this.parts[i].weight) >= 0) i++;
    const { size, slope, blur } = this.parts[i];
    const normal = () => {
      const r = Math.sqrt(-2 * Math.log(1 - random()));
      const a = 2 * Math.PI * random();
      return [r * Math.cos(a), r * Math.sin(a)];
    };
    const [a, b] = [normal(), normal()];
    const first = [size * a[0], size * a[1]];
    return {
      first, second: [slope * first[0] + blur * b[0], slope * first[1] + blur * b[1]],
      click: this.object.some(([x0, x1, y0, y1]) => first[0] > x0 && first[0] < x1 && first[1] > y0 && first[1] < y1),
    };
  }
  /** Its clock counts pairs. */
  advance(pairs) {
    this.t += pairs;
    this.fire(Math.floor(this.t + 1e-6) - this.sent);
  }
  frame() {
    const { sent, clicks, every, kept, object, latest, clicked, blur, genuine, byChance, pairs: { product } } = this;
    const { counted, expected } = this.columns();
    return { sent, clicks, every, kept, object, latest, clicked, blur, genuine, product, byChance, counted, expected, all: this.columns(every).counted };
  }
  fire(count, random = this.random) {
    const { reach, pixels } = GHOST;
    let last = null;
    for (let i = 0; i < count; i++) {
      last = this.#pair(random);
      this.sent++;
      this.clicks += last.click;
      if (last.click) this.clicked = this.sent;
      if (this.sent % this.shown === 0) this.latest = { n: this.sent, ...last };
      const [x, y] = last.second.map((v) => Math.floor(((v + reach) / (2 * reach)) * pixels));
      if (x < 0 || y < 0 || x >= pixels || y >= pixels) continue; // it misses the camera
      this.every[x * pixels + y]++;
      if (last.click) this.kept[x * pixels + y]++;
    }
    return last;
  }
  /**
   * The kept photons, or with `lessChance` how many more were kept in each pixel than if clicks and camera had nothing to do with each
   * other: the camera's own count times the share of pairs that click is what chance alone would give.
   */
  picture(lessChance = false) {
    if (!lessChance) return this.kept;
    const share = this.clicks / Math.max(this.sent, 1);
    return this.kept.map((v, i) => v - share * this.every[i]);
  }
  /** Kept photons, or another picture, in each column of pixels, and what the kept ones tend to. */
  columns(picture = this.kept) {
    const { pixels } = GHOST;
    const add = (a, scale) => Float64Array.from({ length: pixels }, (_, i) => scale * sum(a, i * pixels, (i + 1) * pixels));
    return { counted: add(picture, 1), expected: add(this.expected, this.sent) };
  }
}

/** An electron in the same setting, for a sense of scale: lengths in nm, so time and energy come out in fs and eV. */
function electron(nm = 1) {
  const u = qm.units.EV_NM_FS;
  return { time: (u.mE * nm * nm) / u.hbar, energy: (u.hbar * u.hbar) / (u.mE * nm * nm) };
}
return { Pass, averageT, TUNNEL, Tunnelling, SLITS, DoubleSlit, fringePhase, sampleRow, SCREEN, SlitRun, carpetState, CARPET, CarpetRun, returned, carpetTexture, CAT, CatState, CatRun, atomicUnits, Atom, STATES, AtomRun, Qubit, sequence, rabiCurve, ramseyCurve, measure, BLOCH, BlochRun, BELL, BellRun, ERASER, WAITING, EraserRun, GHOST, OBJECTS, GhostRun, electron };
})();

// demos/tunnelling.js
const m_demos_tunnelling_js = (() => {
// A wavepacket meets a wall, two walls or a pillar.

const { STORY, choice, define, range } = m_demos_kit_define_js;
const { percent } = m_demos_kit_draw_js;
const { surface } = m_demos_kit_pictures_js;
const { Pass, TUNNEL, Tunnelling, electron } = m_demos_sim_js;

const { energy, time } = electron(1);
const UNITS = ["Units", `ħ and the particle's mass are 1. For an electron with lengths in nanometres, one unit of energy is ${energy.toFixed(4)} eV and one unit of time is ${time.toFixed(2)} fs.`];
const METHOD = ["Method", "This solves the time-dependent Schrödinger equation in two dimensions, by split-step Fourier evolution on about 65,000 points. Waves that reach the edge are absorbed and still counted."];
const HEIGHT = ["Height and brightness", "Both follow |ψ|, not |ψ|², so that faint waves stay visible. Glass walls are drawn taller for a higher potential, but on their own scale. Floor lines are 10 units apart."];

/** The corners of a box, for what must fit in a picture. */
const box = (x0, x1, y0, y1, h0, h1 = h0) => [y0, y1].flatMap((y) => [[x0, y, 0], [x0, y, h0], [x1, y, 0], [x1, y, h1]]);
const slab = (x0, x1, y0, y1, height) => ({ outline: [[x0, y0], [x1, y0], [x1, y1], [x0, y1]], height });

/** The outline of something round. */
const ring = ([x, y], r, n = 48) => Array.from({ length: n }, (_, i) => [x + r * Math.cos((2 * Math.PI * i) / n), y + r * Math.sin((2 * Math.PI * i) / n)]);

const it_ = define({
  name: "tunnelling",
  title: "Tunnelling",
  line: "A wave meets a wall too high to climb, and some of it gets through.",
  thumb: { from: 0.05, to: 0.95 },
  params: {
    shape: choice("Obstacle", [["wall", "Wall"], ["double", "Two walls"], ["pillar", "Pillar"]], "wall"),
    energy: range("Packet energy", [1.5, 9, 0.1], 4.5, { text: (v) => v.toFixed(1) }),
    height: range("Wall height", [0, 16, 0.25], 6, { text: (v) => v.toFixed(2) }),
    size: range((p) => (p.shape === "pillar" ? "Pillar radius" : "Wall thickness"), [0.2, 3, 0.05], 0.5, { text: (v) => v.toFixed(2) }),
    angle: range("Angle", [0, 40, 1], 0, { text: (v) => `${Math.round(v)}°` }),
  },
  // The clock runs from 0 to 1 over one pass, and about the same distance is covered on screen each second, whatever the energy.
  clock: { unit: "passes", end: 1, rest: 0.8, most: 0.03, pace: (p, run) => 5.2 / Math.sqrt(2 * p.energy) / run.scene.tEnd },
  still: 0.38,
  heavy: true,
  simulate: (params) => new Pass(new Tunnelling(params)),
  readings: ({ shares, expected }) => ({ ...shares, expected }),

  pictures: {
    stage: surface(({ frame, params }) => {
      const { edges } = frame;
      const tall = 0.8 + 0.45 * params.height;
      const reach = TUNNEL.length[1] / 2;
      return {
        field: frame,
        relief: 6,
        gain: 2.2,
        corners: (up) => box(-18, 18, -11, 11, 4.5 * up),
        solids: params.height === 0
          ? []
          : params.shape === "pillar"
            ? [{ outline: ring([0, 0], edges[1], 64), height: tall }]
            : edges.flatMap((e, i) => (i % 2 ? [] : [slab(e, edges[i + 1], -reach, reach, tall)])),
      };
    }, {
      label: "A wavepacket meets a wall. Its height is the size of ψ and its colour the phase. Arrow keys turn the view.",
      flatLabel: "A wavepacket meets a wall, seen from above. Its brightness is the size of ψ and its colour the phase.",
      flatNotice: "No WebGL 2 in this browser, so this is the view from above.",
      above: true,
      home: (aspect) => (aspect > 1 ? { yaw: -0.5, pitch: 0.6, above: 0 } : { yaw: -0.95, pitch: 0.72, above: -Math.PI / 2 }),
    }),
  },

  tell: ({ shares, expected }, { shape, energy, height, angle }) => {
    const pillar = shape === "pillar";
    const forward = energy * Math.cos((angle * Math.PI) / 180) ** 2;
    return {
      story: height === 0
        ? "With no wall there is nothing to tunnel through. The packet only spreads as it moves."
        : pillar
          ? "The wave splits round the pillar and the two halves interfere behind it, while rings spread out from the front."
          : shape === "double"
            ? "Two thin walls make a trap. At the right energy the waves inside build up, and the pair lets through more than you would expect from one wall after another."
            : forward < height
              ? "The packet has too little energy to climb the wall, so a classical particle would always bounce. Part of the wave gets through anyway."
              : "The packet has enough energy to clear the wall, so a classical particle would never bounce. Part of the wave turns back anyway.",
      figure: [percent(shares.beyond), pillar ? "past the pillar" : shape === "double" ? "through both walls" : "through the wall"],
      bar: { value: shares.beyond, mark: expected },
      rows: [
        ["Closed form for this packet", expected === null ? null : percent(expected)],
        ["Still inside", percent(shares.inside)],
        ["In front", percent(shares.before)],
      ],
    };
  },
  words: [STORY, "In front of the wall, the incoming and reflected waves overlap and stand in ridges half a wavelength apart."],
  notes: [UNITS, METHOD, HEIGHT, ["The closed-form figure", "It averages the exact transmission of a straight wall over the packet's spread of momentum. The simulation agrees to about half a percentage point."]],
});
return { default: it_, UNITS, METHOD, HEIGHT, box, slab, ring };
})();

// demos/slits.js
const m_demos_slits_js = (() => {
// The double slit, built up one detection at a time: on its own, and with a solenoid behind its wall whose field no electron ever enters.

const { STORY, choice, define, range } = m_demos_kit_define_js;
const { count, percent, polyline } = m_demos_kit_draw_js;
const { canvas, surface } = m_demos_kit_pictures_js;
const { SCREEN, SLITS, SlitRun } = m_demos_sim_js;
const { HEIGHT, METHOD, UNITS, box, ring, slab } = m_demos_tunnelling_js;

const { reach: REACH, tall: TALL, bins: BINS } = SCREEN;

const two = (v) => v.toFixed(2);
const wave = range("Wavelength", [1.1, 2.4, 0.05], 1.25, { text: two });
const fired = (words, rates) => choice(words, rates.map((n) => [n, count(n)]), 1000);

const DETECTIONS = ["Detections", "The screen is an absorbing layer. Each dot's position along it is drawn at random from the probability absorbed there. Its height on the screen means nothing and only keeps dots from overlapping, because the simulation has no third dimension. Most particles hit the wall and leave no dot."];

/** What both have in common. `tube` says whether the coil is there. */
const slits = (tube, { settings, ...more }) => define({
  // A pass takes about nine seconds to watch, whatever the wavelength.
  clock: { unit: "passes", step: 0.05, most: 0.03, whole: true, pace: (p, run) => (5.6 * p.wave) / (2 * Math.PI) / (run.period * run.scene.dt) },
  still: 0.35,
  print: 3.4, // by then there are dots
  heavy: true,
  simulate: (p, { random }) => {
    const run = new SlitRun(settings(p), { rate: p.rate, random });
    run.set = (now, changed) => {
      run.rate = now.rate; // from the next pass on
      return changed.every((k) => k === "rate");
    };
    return run;
  },
  readings: ({ hits, fired, fringe, shift, inTube }) => ({ hits, fired, fringe, ...(tube && { shift, inTube }) }),
  again: { label: "Clear the screen", act: "clear", play: false },
  pictures: {
    stage: surface(({ frame, params }) => {
      const [a, b] = SLITS.wall;
      const solids = [];
      let from = -REACH;
      for (const [lo, hi] of [...frame.slits].sort((p, q) => p[0] - q[0])) {
        solids.push(slab(a, b, from, lo, 5));
        from = hi;
      }
      solids.push(slab(a, b, from, REACH, 5));
      if (tube) {
        const { at, radius, shield } = SLITS.tube;
        solids.push({ outline: ring(at, shield), height: 7.5 });
        solids.push({ outline: ring(at, radius), height: 9, light: 0.12 + 0.3 * Math.min(Math.abs(params.flux), 2) });
      }
      return {
        field: frame, solids, dots: frame.dots,
        screen: { x: SLITS.screen, y0: -REACH, y1: REACH, height: TALL },
        relief: 5,
        gain: 4,
        corners: (up) => [...box(-15, 0, -REACH + 6, REACH - 6, (tube ? 5 : 2) * up), ...box(SLITS.screen, SLITS.screen, -REACH, REACH, TALL * up)],
      };
    }, {
      cut: SLITS.screen,
      above: true,
      home: (aspect) => (aspect > 1 ? { yaw: -0.78, pitch: 0.5, above: 0 } : { yaw: -0.9, pitch: 0.62, above: -Math.PI / 2 }),
      label: `A wavepacket passes two slits${tube ? " on either side of a shielded coil" : ""} and reaches an upright screen, where detections build up as dots. Arrow keys turn the view.`,
      flatLabel: `A wavepacket passes two slits${tube ? " on either side of a shielded coil" : ""}, seen from above, and reaches a screen laid flat, where detections build up as dots.`,
      flatNotice: "No WebGL 2 in this browser, so this is the view from above, with the detector screen laid flat.",
    }),
    chart: canvas(chart, {
      label: `Dots counted along the screen, with the computed probability as a line${tube ? " and the same with no flux as a dashed line" : ""}`,
    }),
  },
  ...more,
});

/** Bars for the dots counted, and as a line the chance they are drawn from, scaled to them. */
function chart(c, { frame, theme, w, h }) {
  const { grid, curve, bins, hits, without, finished } = frame;
  const total = curve.reduce((s, v) => s + v, 0);
  const scale = ((hits || 1) / Math.max(total, 1e-12)) * ((2 * REACH) / BINS / grid.dy);
  const trace = (p) => {
    const out = [];
    for (let j = 0; j < grid.ny; j++) if (Math.abs(grid.y[j]) <= REACH) out.push([((grid.y[j] + REACH) / (2 * REACH)) * w, p[j] * scale]);
    return out;
  };
  const line = trace(curve);
  const other = without && finished ? trace(without) : [];
  const top = Math.max(...bins, ...line.map((p) => p[1]), ...other.map((p) => p[1]), 1e-9) * 1.06;
  const y = (v) => h - 1 - (v / top) * (h - 4);
  const step = w / BINS;
  c.fillStyle = theme.rule;
  c.fillRect(0, h - 1, w, 1);
  c.fillStyle = theme.bar;
  bins.forEach((n, i) => c.fillRect(i * step + 0.5, y(n), step - 1, h - 1 - y(n)));
  if (total < 1e-6) return;
  const place = (points) => points.map(([x, v]) => [x, y(v)]);
  if (other.length) polyline(c, place(other), theme.soft, 1.5, [4, 4]);
  polyline(c, place(line), theme.strong, 2);
}
const dotted = ({ hits, fired, flying }) => [count(hits), `dots from ${count(fired)} fired${flying ? ", the latest still in flight" : ""}`];
const key = ({ finished }) => `Bars count dots along the screen. The line is the probability they are drawn from${finished ? "" : ", still arriving"}.`;

const doubleSlit = slits(false, {
  name: "double-slit",
  title: "Double slit",
  line: "Particles land one at a time, and fringes build up out of the dots.",
  thumb: { from: 2, to: 4, seconds: 7 },
  settings: (p) => ({ open: p.open, separation: p.separation, width: p.width, k: (2 * Math.PI) / p.wave }),
  params: {
    open: choice("Slits open", [["both", "Both"], ["upper", "Far one"], ["lower", "Near one"]], "both"),
    rate: fired("Particles fired each pass", [10, 100, 1000, 10000]),
    separation: range("Slit separation", [3, 10, 0.25], 6, { text: two }),
    width: range("Slit width", [0.5, 2.5, 0.1], 1.2, { text: (v) => v.toFixed(1) }),
    wave,
  },
  words: ["Every dot is one particle, found at a random place with probability |ψ|². No dot shows a pattern. The fringes only appear as the dots pile up.", STORY],
  tell: (frame, { open }) => ({
    story: "Close one slit and the dark bands fill in.",
    figure: dotted(frame),
    key: key(frame),
    rows: [["Fringe spacing, λD/d", open === "both" ? frame.fringe.toFixed(1) : "one slit, no fringes"]],
  }),
  notes: [UNITS, METHOD, HEIGHT, DETECTIONS],
});

const aharonovBohm = slits(true, {
  name: "aharonov-bohm",
  title: "Aharonov–Bohm effect",
  tab: "Aharonov–Bohm",
  line: "A magnetic field that the electron never meets still moves its fringes.",
  thumb: { from: 2, to: 4, seconds: 7 },
  settings: (p) => ({ flux: p.flux, separation: p.separation, k: (2 * Math.PI) / p.wave }),
  params: {
    flux: range("Flux in the coil", [0, 2, 0.05], 0.5, { text: (v) => `${v.toFixed(2)} h/e` }),
    separation: range("Slit separation", [4, 10, 0.25], 6, { text: two }),
    wave,
    rate: fired("Electrons fired each pass", [100, 1000, 10000]),
  },
  words: ["A long coil stands inside the wall, between the slits, in a sleeve the electron cannot enter. All of its magnetic field is inside the coil. Where the electron goes there is none, and yet the flux moves the fringes.", STORY],
  tell: (frame, { flux }) => ({
    story: flux === 0
      ? "With no current in the coil this is an ordinary double slit."
      : flux % 1 === 0
        ? "A whole number of flux quanta turns the two paths against each other by full circles, so the fringes are back where they were."
        : flux % 1 === 0.5
          ? "Half a flux quantum puts the two paths exactly out of step. Where the brightest band was, there is now a dark one."
          : "The two paths pick up different phases as they pass the coil on either side, so the fringes slide along under the same envelope.",
    figure: dotted(frame),
    key: `${key(frame)} Dashed: the same with no flux.`,
    rows: [
      ["Phase between the paths, 2πΦe/h", `${Math.round(360 * flux) % 360}°`],
      ["Fringe shift in the simulation", frame.finished ? `${Math.round(frame.shift ?? 0) % 360}°` : "after one pass"],
      ["Chance of being in the field", frame.inTube < 1e-6 ? "less than 1 in a million" : percent(frame.inTube)],
    ],
  }),
  notes: [
    UNITS, METHOD, HEIGHT, DETECTIONS,
    ["The coil", "The electron's vector potential is in the equation, and the flux is not put into the fringes by hand. The coil's field is uniform out to a radius of 0.5, inside a sleeve of radius 1.1. Both are drawn at the right width and an arbitrary height. Flux is in units of h/e, about 4.14 × 10⁻¹⁵ Wb."],
    ["Colour and gauge", "The colour of ψ depends on the choice of gauge, here the symmetric one. Its brightness and the dots do not."],
  ],
});
return { doubleSlit, aharonovBohm };
})();

// demos/bell.js
const m_demos_bell_js = (() => {
// A Bell test, one simulated pair at a time. In greys, because nothing here is a phase.

const { STORY, choice, define, range } = m_demos_kit_define_js;
const { SANS, SERIF, count, disc, glow, polyline, signed } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;
const { BELL, BellRun } = m_demos_sim_js;

const FLIGHT = 0.55; // seconds a drawn pair takes to reach its detectors
const DRAWN = 5; // pairs drawn each second at most; the rest are only counted

const quantum = (p) => p.source === "quantum";
const dial = (label, value) => range(label, [0, 180, 5], value, { text: (v) => `${Math.round(v)}°` });

/** A pair out of every so many is shown in flight, so that at most DRAWN are each second. */
const setPace = (run, { rate }) => Object.assign(run, { every: Math.max(1, Math.ceil(rate / DRAWN)) });

const it_ = define({
  name: "bell",
  title: "Bell test",
  line: "Pairs of spins agree more than any answers fixed in advance could.",
  thumb: { from: 12, to: 9000, log: true, hold: 1 },
  params: {
    source: choice("What the pairs share", [["quantum", "Entanglement"], ["local", "A hidden direction"]], "quantum"),
    rate: choice("Pairs each second", [[2, "2"], [20, "20"], [200, "200"], [2000, "2,000"]], 20),
    a: dial("Left detector, a", BELL.best[0]),
    a2: dial("Left detector, a′", BELL.best[1]),
    b: dial("Right detector, b", BELL.best[2]),
    b2: dial("Right detector, b′", BELL.best[3]),
    quality: range("Quality of the entanglement", [0, 100, 1], 100, { text: (v, p) => (quantum(p) ? `${Math.round(v)}%` : ""), off: (p) => !quantum(p) }),
  },
  presets: { "Best angles for S": Object.fromEntries(["a", "a2", "b", "b2"].map((k, i) => [k, BELL.best[i]])) },
  clock: { unit: "pairs", step: 1, pace: (p) => p.rate },
  still: 2000,
  simulate: (p, { random }) => {
    const run = new BellRun({ angles: [p.a, p.a2, p.b, p.b2], visibility: p.quality / 100, source: p.source }, { random });
    // Only how fast they come may change without a new count.
    run.set = (now, changed) => changed.every((k) => k === "rate") && Boolean(setPace(run, now));
    return setPace(run, p);
  },
  readings: ({ n, S, sigmaS, limit }) => ({ n, S, sigmaS, limit }),

  pictures: { stage: canvas(draw, {
    label: "A source sends pairs of spins to two detectors. Below, the value of S as pairs are counted, against the local bound of 2 and the quantum bound of 2√2.",
  }) },

  words: [STORY, "S adds up how well the answers agree over the four pairs of settings. If the answers were fixed at the source, S could not pass 2 except by luck. Quantum pairs reach 2√2, about 2.83."],
  tell: ({ n, counts, expected, limit, E, S, sigmaS }, p) => {
    const enough = n >= 20;
    const digits = sigmaS < 0.02 ? 3 : 2;
    const above = (S - BELL.local) / sigmaS;
    return {
      story: quantum(p)
        ? "Each pair leaves the source with its two spins opposite but neither one decided. Each side picks one of two directions at random and finds + or −."
        : "Here each pair leaves with a hidden direction that both carry, and each side answers from that and its own setting. However you turn the detectors, a model like this stays at 2 or below.",
      figure: [enough ? S.toFixed(digits) : "–", `± ${enough ? sigmaS.toFixed(digits) : "–"}, from ${count(n)} pairs`],
      rows: [
        ["This run is", !enough ? "too few pairs yet" : above > 1 ? `${above.toFixed(1)} standard errors above 2` : above > -1 ? "within one standard error of 2" : "below 2"],
        ["S these settings tend to", limit.toFixed(3)],
        ...["a, b", "a, b′", "a′, b", "a′, b′"].map((pair, i) => [
          `Agreement at ${pair}`,
          counts[i].some(Boolean) ? `${signed(E[i], 2, "+")}, expected ${signed(expected[i], 2, "+")}` : "–",
        ]),
      ],
    };
  },
  notes: [
    ["The pairs", "These are simulated spins in the singlet state, so the test shows what quantum mechanics predicts and proves nothing about nature. Every pair gets settings chosen at random and one outcome drawn from the quantum probabilities."],
    ["The numbers", "The band is one standard error. Agreement is the mean product of the two answers. Quality below 100% mixes in pairs with random answers."],
  ],
});

function draw(c, { frame, params, t, theme, w, h, still, room }) {
  const { n, history, S, sigmaS, latest } = frame;
  const small = w < 620;
  const gutter = small ? 16 : Math.min(48, 0.04 * w);
  const beam = h * (small ? 0.2 : 0.21);
  const dial = Math.min(h * 0.13, small ? 44 : 62);
  const ends = [gutter + dial + 6, w - gutter - dial - 6];
  const middle = w / 2;
  c.textBaseline = "middle";

  // The line of flight, the source, and a detector at each end with its two settings.
  polyline(c, [[ends[0] + dial, beam], [ends[1] - dial, beam]], theme.line, 1);
  glow(c, middle, beam, 26, theme);
  const age = (pair) => (still ? Infinity : (t - pair.n) / params.rate);
  const arrived = latest.findLast((pair) => age(pair) >= FLIGHT);
  ends.forEach((x, side) => {
    disc(c, x, beam, dial, theme.well, theme.rule);
    const mine = arrived && (side === 0 ? arrived.setting >> 1 : arrived.setting & 1);
    [0, 1].forEach((k) => {
      const angle = (params[["a", "a2", "b", "b2"][2 * side + k]] * Math.PI) / 180;
      const [dx, dy] = [Math.sin(angle), -Math.cos(angle)];
      const on = mine === k;
      polyline(c, [[x, beam], [x + dx * dial * 0.8, beam + dy * dial * 0.8]], on ? theme.strong : theme.rule, on ? 3 : 1.5);
      c.font = `italic 16px ${SERIF}`;
      c.textAlign = "center";
      c.fillStyle = on ? theme.strong : theme.soft;
      c.fillText(["a", "a′", "b", "b′"][2 * side + k], x + dx * (dial + 13), beam + dy * (dial + 13));
    });
    if (!arrived) return;
    const plus = side === 0 ? arrived.outcome < 2 : arrived.outcome % 2 === 0;
    const [bx, by] = [x + (side === 0 ? 1 : -1) * (dial + 30), beam + dial * 0.75];
    disc(c, bx, by, 13, plus ? theme.strong : theme.paper, theme.strong);
    c.font = `600 18px ${SANS}`;
    c.fillStyle = plus ? theme.paper : theme.strong;
    c.fillText(plus ? "+" : "−", bx, by + 1);
  });
  for (const pair of latest) {
    const s = age(pair) / FLIGHT;
    if (s >= 1) continue;
    ends.forEach((x, side) => {
      const to = x + (side === 0 ? dial : -dial);
      const px = middle + (to - middle) * s;
      const tail = middle + (to - middle) * Math.max(s - 0.14, 0);
      const g = c.createLinearGradient(tail, 0, px, 0);
      g.addColorStop(0, theme.veil(0));
      g.addColorStop(1, theme.veil(0.9));
      polyline(c, [[tail, beam], [px, beam]], g, 2.5);
      disc(c, px, beam, 4.5, theme.strong);
    });
  }

  // S against the number of pairs, from 10 on a logarithmic scale.
  const top = beam + dial + 40;
  const bottom = h - 34 - room;
  const left = gutter + 34;
  const right = w - gutter - (small ? 4 : 120);
  const [low, high] = [0.8, 4.05];
  const decades = Math.max(3, Math.ceil(Math.log10(Math.max(n, 10)) * 1.0001));
  const x = (n) => left + ((Math.log10(n) - 1) / (decades - 1)) * (right - left);
  const y = (S) => bottom - ((Math.min(Math.max(S, low), high) - low) / (high - low)) * (bottom - top);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  for (let d = 1; d <= decades; d++) {
    polyline(c, [[x(10 ** d), bottom], [x(10 ** d), bottom + 5]], theme.rule, 1);
    c.textAlign = d === decades ? "right" : "center";
    c.fillText(count(10 ** d), x(10 ** d) + (d === decades ? 6 : 0), bottom + 16);
  }
  c.textAlign = "right";
  for (const S of [1, 2, 3, 4]) c.fillText(String(S), left - 8, y(S));
  polyline(c, [[left, bottom], [right, bottom]], theme.rule, 1);
  c.fillStyle = theme.veil(0.05);
  c.fillRect(left, y(BELL.local), right - left, bottom - y(BELL.local));
  polyline(c, [[left, y(BELL.local)], [right, y(BELL.local)]], theme.strong, 1.5);
  polyline(c, [[left, y(BELL.quantum)], [right, y(BELL.quantum)]], theme.soft, 1.5, [6, 6]);
  c.textAlign = small ? "right" : "left";
  const tag = small ? right : right + 10;
  c.fillStyle = theme.ink;
  c.fillText("local bound, 2", tag, y(BELL.local) + (small ? 12 : 0));
  c.fillStyle = theme.soft;
  c.fillText("quantum, 2√2", tag, y(BELL.quantum) - (small ? 10 : 0));
  const line = n > 10 ? [...history, [n, S, sigmaS]] : history;
  if (line.length < 2) return;
  c.beginPath();
  line.forEach(([n, S, e], i) => c[i ? "lineTo" : "moveTo"](x(n), y(S + e)));
  for (const [n, S, e] of line.toReversed()) c.lineTo(x(n), y(S - e));
  c.fillStyle = theme.veil(0.2);
  c.fill();
  polyline(c, line.map(([n, S]) => [x(n), y(S)]), theme.strong, 2.5);
  disc(c, x(n), y(line.at(-1)[1]), 5, theme.strong);
}
return { default: it_ };
})();

// demos/bloch-oscillations.js
const m_demos_bloch_oscillations_js = (() => {
// A particle in a lattice with a steady force along it: it swings instead of falling, unless it tunnels out of its band. The full
// Schrödinger equation in one dimension, with nothing about bands put in.

const qm = m_js_qmkit_js;
const { css, phaseColour } = m_demos_kit_colour_js;
const { STORY, define, range } = m_demos_kit_define_js;
const { SANS, disc, percent, pixels, polyline, signed } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;

const N = 2048;
const SITES = 128; // lattice periods on the grid, with ħ = m = d = 1
const EDGE = 14; // width of the layer at each end that takes away what reaches it
const PERIODS = 4;
const ROWS = 240; // times kept for the map
const COLUMNS = 320;
const BANDS = 3;

class Tilted {
  t = 0; // in Bloch periods
  end = PERIODS;
  constructor({ depth, force, width }) {
    this.grid = qm.Grid.periodic({ n: N, length: SITES });
    const recoil = Math.PI ** 2 / 2;
    this.lattice = qm.lattice.optical({ depth: depth * recoil });
    this.force = force * recoil;
    this.period = this.lattice.blochPeriod(this.force);
    this.swing = this.lattice.swing(this.force);
    // Room for the swing: to the right of the start, or to both sides for a packet of one well.
    this.middle = width < 0.5 ? 0 : this.swing / 2;
    const room = width < 0.5 ? 1.25 * this.swing + 1 : Math.max(1.1 * this.swing, 3.2 * width + this.swing / 2 + 1);
    this.half = Math.min(Math.max(room, 6), SITES / 2 - EDGE - this.middle);
    this.psi = this.lattice.packet({ grid: this.grid, sigma: width });
    this.peak = this.psi.re.reduce((m, v, i) => Math.max(m, v * v + this.psi.im[i] ** 2), 0);
    const V = this.lattice.potential(this.grid.x).map((v, i) => v - this.force * this.grid.x[i]);
    this.steps = Math.ceil(this.period / 0.01 / ROWS) * ROWS; // to a period, so that every row falls on a step
    const mask = qm.evolve1d.absorbingMask({ grid: this.grid, width: EDGE });
    this.solver = qm.evolve1d.splitStep({ grid: this.grid, V, dt: this.period / this.steps, mask });
    this.done = 0;
    this.map = new Uint8Array(ROWS * COLUMNS);
    this.lines = Array.from({ length: BANDS }, (_, band) => Array.from({ length: 65 }, (_, i) => this.lattice.energy(Math.PI * (i / 32 - 1), band) / recoil));
    this.held = [];
    // Where the lowest band alone would put the middle of the packet: its energy goes up as the particle goes down the slope.
    const e0 = this.lattice.energy(0);
    this.path = Array.from({ length: 65 }, (_, i) => (this.lattice.energy((2 * Math.PI * i) / 64) - e0) / this.force);
    this.#note();
  }
  advance(by) {
    this.t = Math.min(this.t + by, this.end);
    const to = Math.floor(this.t * this.steps + 1e-6);
    const each = (this.steps * PERIODS) / ROWS;
    while (this.done < to) {
      const next = Math.min(to, (Math.floor(this.done / each + 1e-9) + 1) * each);
      this.psi = this.solver.step(this.psi, Math.round(next - this.done));
      this.done = Math.round(next);
      if (this.done % each === 0) this.#note();
    }
  }
  /** Remembers this moment: a row of the map, and what is left in the lowest band. */
  #note() {
    const row = Math.min(Math.round((this.done / this.steps / PERIODS) * ROWS), ROWS);
    if (row < ROWS) {
      const from = this.middle - this.half;
      const { x, dx } = this.grid;
      const density = (i) => this.psi.re[i] ** 2 + this.psi.im[i] ** 2;
      for (let j = 0; j < COLUMNS; j++) {
        const at = (from + ((j + 0.5) * 2 * this.half) / COLUMNS - x[0]) / dx;
        const i = Math.floor(at);
        const d = density(i) + (at - i) * (density(i + 1) - density(i));
        this.map[row * COLUMNS + j] = Math.min(255, 255 * (d / this.peak) ** 0.7);
      }
    }
    if (row % 4 === 0) this.held.push([this.done / this.steps, this.lattice.populations(this.psi, this.grid, 1)[0]]);
  }
  frame() {
    const { grid, psi, lattice, swing, middle, half, t, map, lines, path, period, held } = this;
    const shown = [];
    for (let i = 0; i < N; i++) if (Math.abs(grid.x[i] - middle) <= half) shown.push([grid.x[i], psi.re[i], psi.im[i]]);
    const bands = Array.from(lattice.populations(psi, grid, BANDS));
    let [near, sum] = [0, 0];
    for (const [x, re, im] of shown) {
      sum += re * re + im * im;
      near += x * (re * re + im * im);
    }
    const copy = map.slice();
    const k = ((((t + 0.5) % 1) + 1) % 1) - 0.5; // crystal momentum, as a share of the zone
    // After the first pass of the zone's edge, and a while for the bands to settle, the share that crossed can be read off.
    const crossed = t >= 1 ? 1 - held.find(([at]) => at >= 1)[1] : null;
    return {
      shown, peak: this.peak, swing, middle, half, map: copy, rows: Math.min(Math.floor((this.done / this.steps / PERIODS) * ROWS) + 1, ROWS), lines, path, bands, k, period, t,
      place: sum > 0 ? near / sum : 0, left: held.at(-1)[1], crossed, zener: lattice.zener(this.force), spare: [copy],
    };
  }
}

const it_ = define({
  name: "bloch-oscillations",
  title: "Bloch oscillations",
  line: "A steady push on a wave in a lattice only makes it swing to and fro.",
  thumb: { from: 0, to: 3, seconds: 7 },
  params: {
    depth: range("Depth of the lattice", [1, 10, 0.25], 2.5, { text: (v) => `${v.toFixed(2)} E_R` }),
    force: range("Force along it", [0.02, 0.5, 0.01], 0.06, { text: (v) => `${v.toFixed(2)} E_R/d` }),
    width: range("Width of the packet", [0.2, 6, 0.1], 2, { text: (v) => `${v.toFixed(1)} d` }),
  },
  presets: { "Swings": { depth: 2.5, force: 0.06, width: 2 }, "Breathes in place": { depth: 2.5, force: 0.06, width: 0.2 }, "Tunnels out": { depth: 1, force: 0.2, width: 2 } },
  clock: { unit: "Bloch periods", end: PERIODS, rest: 1.5, pace: () => 1 / 6 },
  still: 2.5,
  print: PERIODS,
  heavy: true,
  simulate: (p) => new Tilted(p),
  readings: ({ place, left, zener, crossed, bands, k, period }) => ({ place, inBand: left, zener, crossed, bands, k, period }),

  pictures: {
    stage: canvas(draw, { label: "Above, a wavepacket in a lattice of wells with a force to the right, coloured by phase. Below, where it was at each moment, with time running down." }),
    chart: canvas(chart, { label: "Energy bands against crystal momentum, with a dot where the packet is" }),
  },

  words: [STORY, "The force pushes the crystal momentum along at a steady rate. At the edge of the zone the wave is as long as two wells, the lattice reflects it, and the momentum comes back in at the other edge. After each round the packet is where it started."],
  tell: ({ place, left, swing, zener, crossed, bands, k }, p) => ({
    story: zener > 0.12
      ? "The force is strong against the gap between the bands. At each pass of the zone's edge part of the packet jumps the gap instead of turning back, and that part falls away down the slope. This is Zener tunnelling."
      : p.width < 0.5
        ? "A packet that starts in a single well holds every momentum at once. Its parts swing in opposite directions, so it breathes in place."
        : "The force pushes to the right all the time, and yet the packet swings out and comes back. In free space it would simply fall.",
    figure: [`${signed(place, 1)} d`, "from the start, on average"],
    key: "The lowest three bands, and the edges of the zone at the sides. Dots: the packet's share in each band.",
    rows: [
      ["Width of the swing, by the band", `${swing.toFixed(1)} d`],
      ["Still in the lowest band", percent(left)],
      ["Crossed the gap in the first round", crossed === null ? "after one round" : percent(crossed)],
      ["Landau–Zener formula", percent(zener)],
    ],
  }),
  notes: [
    ["Units", "Lengths are in lattice periods d and energies in recoil energies E_R = π²ħ²/2md². The Bloch period is h/Fd and depends on nothing else. For strontium-88 in a lattice of 266 nm period that hangs under gravity, Fd/h is 574 Hz."],
    ["Method", "The one-dimensional Schrödinger equation with the lattice and the force in it, by split-step evolution on 2,048 points. No band is put in by hand. The bands in the chart, and the packet's shares in them, are worked out separately from plane waves. What runs off the ends of the grid is taken away."],
    ["The formula", "Landau and Zener give the share that crosses as e to the power −Δ²md/4ħ²F, with Δ the gap. It takes the bands as two straight lines that would cross, which suits weak lattices best. From the second round on, the parts in different bands can meet again and interfere, so later rounds need not repeat the first."],
  ],
});

function draw(c, { frame, params, t, w, h, theme, keep, room }) {
  const { shown, middle, half, map, rows, path } = frame;
  const small = w < 620;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - 24 - room;
  const [left, right] = [gutter + (small ? 26 : 40), w - gutter];
  const top = 24;
  const split = top + (bottom - top) * 0.4;
  const x = (v) => left + ((v - middle + half) / (2 * half)) * (right - left);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;

  // The packet over the wells. The slope is drawn far too shallow, or the wells would not show.
  const rise = Math.min(34, (split - top) * 0.2);
  const deep = Math.min(16, (split - top) * 0.12);
  const floor = (v) => split - 14 - deep + (rise * (v - middle)) / half - deep * (0.5 - 0.5 * Math.cos(2 * Math.PI * v));
  const tall = (split - 14 - deep - rise - top) / (1.08 * Math.sqrt(frame.peak));
  const points = [];
  for (let v = middle - half; v <= middle + half; v += Math.min(1 / 12, half / 150)) points.push([x(v), floor(v)]);
  const crest = ([v, re, im]) => [x(v), Math.max(floor(v) - tall * Math.hypot(re, im), top)];
  for (let i = 1; i < shown.length; i++) {
    const [p, q] = [shown[i - 1], shown[i]];
    const [re, im] = [p[1] + q[1], p[2] + q[2]];
    if (Math.hypot(re, im) < 0.008) continue;
    const [[x0, y0], [x1, y1]] = [crest(p), crest(q)];
    c.beginPath(); // a slice of the packet, a little too wide so that no gap shows beside the next one
    c.moveTo(x0, floor(p[0]));
    c.lineTo(x0, y0);
    c.lineTo(x1 + 1, y1);
    c.lineTo(x1 + 1, floor(q[0]));
    c.closePath();
    c.fillStyle = css(phaseColour(re, im), theme.name === "light" ? 0.8 : 1);
    c.fill();
  }
  polyline(c, points, theme.soft, 1.5);
  const arrow = Math.min(64, (right - left) * 0.14);
  const ay = top - 8;
  c.textAlign = "left";
  c.fillStyle = theme.soft;
  c.fillText("Force", left, ay + 4);
  polyline(c, [[left + 42, ay], [left + 42 + arrow, ay]], theme.soft, 2);
  polyline(c, [[left + 36 + arrow, ay - 5], [left + 42 + arrow, ay], [left + 36 + arrow, ay + 5]], theme.soft, 2);

  // Where it has been, time running down.
  const roof = split + 12;
  const light = theme.name === "light";
  c.save();
  c.beginPath();
  c.rect(left, roof, right - left, bottom - roof);
  c.clip();
  pixels(c, {
    width: COLUMNS, height: ROWS, at: [left, roof, right - left, bottom - roof], keep,
    fill: (out) => {
      for (let q = 0; q < map.length; q++) {
        const v = q < rows * COLUMNS ? map[q] : 0;
        out[4 * q] = out[4 * q + 1] = out[4 * q + 2] = light ? 255 - v : v;
        out[4 * q + 3] = 255;
      }
    },
  });
  const y = (s) => roof + (s / PERIODS) * (bottom - roof);
  const curve = Array.from({ length: PERIODS * 32 + 1 }, (_, i) => [x(path[(2 * i) % 64]), y(i / 32)]);
  polyline(c, curve, theme.name === "light" ? theme.soft : theme.bar, 1.5, [4, 5]);
  c.restore();
  polyline(c, [[left, y(t)], [right, y(t)]], theme.rule, 1);
  c.textAlign = "right";
  c.textBaseline = "middle";
  for (let i = 0; i <= PERIODS; i++) c.fillText(String(i), left - 8, y(i));
  c.textAlign = "left";
  c.save();
  c.translate(gutter + 2, y(PERIODS) - 4);
  c.rotate(-Math.PI / 2);
  if (!small || bottom - roof > 130) c.fillText("← Bloch periods", 0, 0);
  c.restore();
  // A ruler of whole wells.
  const ruler = [1, 2, 5, 10, 20].findLast((v) => (v / (2 * half)) * (right - left) < 130) ?? 1;
  const from = right - (ruler / (2 * half)) * (right - left);
  polyline(c, [[from, bottom + 8], [right, bottom + 8]], theme.soft, 2);
  c.textAlign = "right";
  c.fillText(ruler === 1 ? "1 well" : `${ruler} wells`, from - 8, bottom + 8);
}

function chart(c, { frame, w, h, theme }) {
  const { lines, bands, k } = frame;
  const top = Math.min(Math.max(...lines[BANDS - 1]), 11) * 1.03;
  const low = Math.min(...lines[0]) - 0.4;
  const [x, y] = [(s) => 8 + (s + 0.5) * (w - 16), (e) => h - 8 - ((e - low) / (top - low)) * (h - 16)];
  polyline(c, [[x(-0.5), 0], [x(-0.5), h]], theme.line, 1);
  polyline(c, [[x(0.5), 0], [x(0.5), h]], theme.line, 1);
  lines.forEach((band) => polyline(c, band.map((e, i) => [x(i / 64 - 0.5), y(e)]), theme.soft, 1.5));
  bands.forEach((share, b) => {
    if (share < 0.002) return;
    const at = (k + 0.5) * 64;
    const i = Math.min(Math.floor(at), 63);
    disc(c, x(k), y(lines[b][i] + (at - i) * (lines[b][i + 1] - lines[b][i])), 2 + 6 * Math.sqrt(share), theme.strong);
  });
}
return { default: it_, PERIODS, Tilted };
})();

// demos/kit/globe.js
const m_demos_kit_globe_js = (() => {
// A ball seen from an angle, for pictures drawn in 2D: where its points fall, its circles, its shaded skin and an arrow in it.

const { css, phaseColour } = m_demos_kit_colour_js;
const { SERIF, disc, pixels, polyline } = m_demos_kit_draw_js;

const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const POLE = 0.02; // nearer the axis than this, there is no phase to speak of
const encode = (v) => 255 * (v <= 0.0031308 ? 12.92 * v : 1.055 * Math.min(v, 1) ** (1 / 2.4) - 0.055);

class Globe {
  /** `angle` is the picture's own { yaw, pitch }; the ball's middle is at `[x, y]` on the picture. */
  constructor({ yaw, pitch }, [x, y], radius) {
    const [cy, sy, cp, sp] = [Math.cos(yaw), Math.sin(yaw), Math.cos(pitch), Math.sin(pitch)];
    Object.assign(this, { yaw, pitch, x, y, radius, right: [cy, sy, 0], up: [-sy * sp, cy * sp, cp], back: [sy * cp, -cy * cp, sp] });
  }
  put(p) {
    return [this.x + this.radius * dot(p, this.right), this.y - this.radius * dot(p, this.up)];
  }
  near(p) {
    return dot(p, this.back) >= 0;
  }
  /** A closed curve on the ball, `f(angle)`: the far half faint, the near half clear. */
  circle(c, theme, f, [clear, faint] = [0.32, 0.1]) {
    let side = this.near(f(0));
    let points = [this.put(f(0))];
    for (let i = 1; i <= 96; i++) {
      const p = f((i * Math.PI) / 48);
      points.push(this.put(p));
      if (this.near(p) !== side || i === 96) {
        polyline(c, points, theme.veil(side ? clear : faint), 1);
        points = [this.put(p)];
        side = this.near(p);
      }
    }
  }
  circles(c, theme) {
    this.circle(c, theme, (a) => [Math.cos(a), Math.sin(a), 0]);
    this.circle(c, theme, (a) => [Math.cos(a), 0, Math.sin(a)]);
    this.circle(c, theme, (a) => [0, Math.cos(a), Math.sin(a)]);
  }
  /** Letters just outside the ball: `[[text, point, how far out], …]`. */
  letters(c, theme, list, size = 17) {
    c.textAlign = "center";
    c.textBaseline = "middle";
    c.font = `${size}px ${SERIF}`;
    for (const [text, p, gap = 1.16] of list) {
      c.fillStyle = this.near(p) ? theme.ink : theme.bar;
      c.fillText(text, ...this.put(p.map((q) => q * gap)));
    }
  }
  /**
   * The ball's face as pixels. `colour(n)` gives linear light for the point `n` of the unit ball, and with `own` that is all; without
   * it the ball is lit from above, as glass. `keep` and `key` are as in `pixels`.
   */
  skin(c, { theme, colour = byPhase, own = false, keep, key = "", most = 300 }) {
    const { radius, right, up, back } = this;
    const size = Math.max(1, Math.round(Math.min(2 * radius, most)));
    const light = [-0.4, 0.62, 0.67];
    const dark = theme.name === "dark";
    const paper = dark ? 0 : 255;
    const fill = (out) => {
      for (let j = 0, q = 0; j < size; j++) {
        for (let i = 0; i < size; i++, q += 4) {
          out[q] = out[q + 1] = out[q + 2] = paper;
          out[q + 3] = 255;
          const a = (2 * i + 1) / size - 1;
          const b = 1 - (2 * j + 1) / size;
          const r2 = a * a + b * b;
          if (r2 >= 1) continue;
          const d = Math.sqrt(1 - r2);
          const n = [0, 1, 2].map((k) => a * right[k] + b * up[k] + d * back[k]);
          const edge = Math.min(1, (1 - Math.sqrt(r2)) * size * 0.5);
          const lit = Math.max(a * light[0] + b * light[1] + d * light[2], 0);
          const linear = colour(n, lit, d);
          for (let k = 0; k < 3; k++) {
            const shade = own ? linear[k]
              : dark ? (0.05 + 0.16 * lit + 0.34 * (1 - d) ** 2) * linear[k] : 1 - (0.16 + 0.3 * (1 - lit) + 0.3 * (1 - d) ** 2) * (1 - 0.8 * linear[k]);
            out[q + k] = paper + (encode(shade) - paper) * edge;
          }
        }
      }
    };
    pixels(c, { width: size, height: size, at: [this.x - radius, this.y - radius, 2 * radius, 2 * radius], keep, key: [this.yaw, this.pitch, size, theme.name, key].join(), fill });
  }
  /** A qubit's arrow. Its tip has the colour of its phase. */
  arrow(c, theme, v, { strength = 1, tip = 9, width = 3 } = {}) {
    const end = this.put(v);
    const was = c.globalAlpha;
    c.globalAlpha = was * strength;
    polyline(c, [[this.x, this.y], end], theme.strong, width);
    disc(c, ...end, tip, Math.hypot(v[0], v[1]) < POLE ? theme.strong : css(phaseColour(v[0], v[1])), theme.strong, 2);
    c.globalAlpha = was;
  }
}

/** Hue is the angle round the equator, which is the phase between a qubit's two states. A pole has no phase, so it has no colour. */
function byPhase(n) {
  const round = n[0] * n[0] + n[1] * n[1];
  return phaseColour(n[0], n[1]).map((v) => v * round + 0.5 * (1 - round));
}
return { Globe, byPhase };
})();

// demos/bloch.js
const m_demos_bloch_js = (() => {
// A qubit on the Bloch sphere, driven by hand or through the two textbook pulse sequences.

const { css, phaseColour } = m_demos_kit_colour_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { disc, percent, polyline, signed } = m_demos_kit_draw_js;
const { Globe } = m_demos_kit_globe_js;
const { canvas } = m_demos_kit_pictures_js;
const { BLOCH, BlochRun, rabiCurve, ramseyCurve, sequence } = m_demos_sim_js;

const SPAN = 1.5; // MHz of detuning either side in the Ramsey chart
const POLE = 0.02; // nearer the axis than this, there is no phase to speak of
const flat = (v) => Math.hypot(v[0], v[1]);

const STORIES = {
  hand: "Hold a button to shine the drive on the qubit, and let go to leave it alone. With some detuning it keeps turning about the poles while it waits. Try to land it on state 1.",
  rabi: "A steady drive walks the state from 0 to 1 and back. Detune the drive and the circle tilts, so it turns faster and no longer reaches 1.",
  ramsey: "A quarter turn, a wait, and another quarter turn. The wait turns any detuning into an angle, and the second pulse turns that angle into a probability. This is how atomic clocks are read.",
};
const KEYS = {
  hand: "How likely state 1 has been over the last few microseconds.",
  rabi: "Line: closed form. Bold: this run.",
  ramsey: `Line: closed form against detuning. Dots: runs measured ${BLOCH.shots} times each. Drag the detuning to take more.`,
};
const byHand = (p) => p.mode === "hand";
const drive = (axis, phase) => ({ label: `Hold: drive about ${axis}`, hold: ["drive", phase], release: ["drive", null], when: byHand });

const it_ = define({
  name: "bloch",
  title: "Bloch sphere",
  line: "The state of one qubit is a point on a ball, and pulses drive it round.",
  thumb: { from: 0, to: (p) => sequence(p.mode, { ...p, window: BLOCH.window }).total, width: 440 },
  params: {
    mode: choice("Pulses", [["rabi", "Rabi"], ["ramsey", "Ramsey"], ["hand", "By hand"]], "rabi"),
    rabi: range("Strength of the drive", [0.25, 2, 0.05], 1, { text: (v) => `${v.toFixed(2)} MHz` }),
    detuning: range("Detuning", [-1.5, 1.5, 0.05], 0.4, { text: (v) => `${signed(v, 2)} MHz` }),
    wait: range("Wait between the pulses", [0.5, 4, 0.1], 2, { text: (v) => `${v.toFixed(1)} µs`, off: (p) => p.mode !== "ramsey" }),
  },
  clock: { unit: "µs", step: 0.1, pace: () => 0.45 },
  still: (p) => (byHand(p) ? 0 : 0.6 * sequence(p.mode, { ...p, window: BLOCH.window }).total),
  simulate: (params, more) => new BlochRun(params, more),
  readings: ({ v, p1, time }) => ({ x: v[0], y: v[1], z: v[2], p1, time }),
  again: { act: "again" },
  buttons: [drive("x", 0), drive("y", Math.PI / 2)],
  pictures: {
    stage: canvas(draw, {
      home: () => ({ yaw: 2.6, pitch: 0.32 }),
      low: -1.2,
      high: 1.2,
      label: "The Bloch sphere of a qubit, with its state as an arrow and the path it has taken. Arrow keys turn the view.",
    }),
    chart: canvas(chart, { label: "The chance of finding state 1, against time or against detuning" }),
  },
  words: ["Every pure state of a qubit is a point on this ball. State 0 is at the top, state 1 at the bottom, and equal superpositions of the two run round the middle, where the colour is the phase between them.", STORY],
  tell: ({ v, p1, time }, { mode }) => ({
    story: STORIES[mode],
    key: KEYS[mode],
    figure: [percent(p1), "chance of finding state 1"],
    rows: [
      ["Phase between the two states", flat(v) < POLE ? "none at a pole" : `${Math.round(((Math.atan2(v[1], v[0]) * 180) / Math.PI + 360) % 360)}°`],
      ["Time in the pulse sequence", `${time.toFixed(2)} µs`],
    ],
  }),
  notes: [
    ["The model", "An ideal qubit in the frame that turns with the drive, so nothing here decoheres. Every step is an exact rotation."],
    ["Units", "Frequencies are ordinary ones, not angular, and a microsecond takes about 2.2 seconds."],
    ["The dots", "Dots in the Ramsey chart are simulated measurements: 100 random outcomes each, drawn from the computed probability."],
  ],
});

function draw(c, state) {
  const { frame: { v, trail, on, held }, params, angle, theme, w, h, keep, room } = state;
  // Buttons run under the ball, on a narrow screen in more than one row.
  const [share, middle] = !room ? [0.42, 0.5] : w >= 620 ? [0.37, 0.475] : byHand(params) ? [0.26, 0.33] : [0.33, 0.43];
  const ball = new Globe(angle, [w / 2, h * middle], Math.min(w * 0.36, h * share));
  ball.skin(c, { theme, keep });
  ball.circles(c, theme);
  ball.letters(c, theme, [["|0⟩", [0, 0, 1], 1.13], ["|1⟩", [0, 0, -1], 1.13], ["x", [1, 0, 0]], ["y", [0, 1, 0]]]);

  // The axis the state turns about, which tilts while the drive is on.
  const omega = on ? params.rabi : 0;
  const speed = Math.hypot(omega, params.detuning);
  if (speed > 0) {
    const phase = held ?? 0;
    const axis = [omega * Math.cos(phase), omega * Math.sin(phase), params.detuning].map((q) => q / speed);
    polyline(c, [ball.put(axis.map((q) => -q)), ball.put(axis)], theme.veil(0.5), 1.5, [6, 6]);
  }
  for (let i = 1; i < trail.length; i++) {
    const [a, b] = [trail[i - 1], trail[i]];
    c.globalAlpha = (ball.near(b) ? 1 : 0.35) * (1 - (trail.length - i) / BLOCH.trail) ** 1.5;
    polyline(c, [ball.put(a), ball.put(b)], css(phaseColour(b[0], b[1])), b[3] ? 3 : 2);
  }
  c.globalAlpha = 1;
  ball.arrow(c, theme, v);
}

function chart(c, { frame: { time, history, dots }, params, theme, w, h }) {
  const y = (p) => h - 3 - p * (h - 8);
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  const curve = (f) => Array.from({ length: 401 }, (_, i) => [(i / 400) * w, y(f(i / 400))]);
  if (params.mode === "ramsey") {
    const x = (d) => ((d + SPAN) / (2 * SPAN)) * w;
    for (const [d, p] of dots) disc(c, x(d), y(p), 3, theme.bar);
    polyline(c, curve((s) => ramseyCurve(params, (2 * s - 1) * SPAN)), theme.strong, 2);
    polyline(c, [[x(params.detuning), 0], [x(params.detuning), h]], theme.veil(0.45), 1);
    return;
  }
  const from = byHand(params) ? Math.max(0, time - BLOCH.window) : 0;
  if (!byHand(params)) polyline(c, curve((s) => rabiCurve(params, s * BLOCH.window)), theme.soft, 1.5);
  polyline(c, history.filter(([t]) => t >= from).map(([t, p]) => [((t - from) / BLOCH.window) * w, y(p)]), theme.strong, byHand(params) ? 2 : 3.5);
}
return { default: it_ };
})();

// demos/pins.js
const m_demos_pins_js = (() => {
// Ten pins and a ball after the first touch: discs that slide and knock one another over, and the score of a game. All of it is
// ordinary mechanics and arithmetic. What decides the first touch is in bowling.js.

/** Pin spots, from the head pin back, with x down the lane. The pins stand 3 apart, as real ones stand 12 inches apart. */
const SPACING = 3;
const PINS = [0, 1, 2, 3].flatMap((row) => Array.from({ length: row + 1 }, (_, i) => [row * SPACING * Math.sqrt(0.75), (row / 2 - i) * SPACING]));

/**
 * `ball` and `pin` are radii for what touches what. A falling pin sweeps up more than its own width, so between two pins `reach`
 * counts in place of `pin`. Masses are as in the real game, 15 lb against 3.5 lb. `bounce` is how much of the speed of approach a
 * knock gives back.
 */
const BODIES = { ball: 0.35, pin: 0.55, reach: 0.86, mass: 4.3, bounce: 0.65, slide: 0.55, dt: 0.01, time: 5 };

/**
 * What falls once the ball touches pin `first`, at the angle `at` round that pin, on its way in the direction `heading` at `speed`.
 * `standing` lists the pins that are up. A pin that is hit at all falls. Gives the pins that went down in order, each as
 * { pin, time, heading }, and with `trace` where everything was, every `every` steps.
 */
function topple({ standing, first, at, heading, speed }, { trace = false, every = 2 } = {}) {
  const { ball, pin, reach, mass, bounce, slide, dt, time } = BODIES;
  const [px, py] = PINS[first];
  const touch = ball + pin;
  // Body 0 is the ball.
  const bodies = [{ x: px + touch * Math.cos(at), y: py + touch * Math.sin(at), vx: speed * Math.cos(heading), vy: speed * Math.sin(heading), m: mass, up: false }];
  for (const i of standing) bodies.push({ pin: i, x: PINS[i][0], y: PINS[i][1], vx: 0, vy: 0, m: 1, up: true });
  const down = [];
  const path = [];
  const note = () => path.push(bodies.map(({ x, y }) => [x, y]));
  const steps = Math.round(time / dt);
  let over = false; // nothing moves fast enough any more to knock anything down, whether or not the picture still follows it
  for (let s = 0; s <= steps; s++) {
    let moving = false;
    for (let i = 0; i < bodies.length && !over; i++) {
      const a = bodies[i];
      for (let j = i + 1; j < bodies.length; j++) {
        const b = bodies[j];
        if (a.up && b.up) continue;
        const [dx, dy] = [b.x - a.x, b.y - a.y];
        const gap = i === 0 ? touch : 2 * reach;
        // The first touch is a touch by the rules of the game, however the rounding falls.
        const forced = s === 0 && i === 0 && b.pin === first;
        const d = Math.hypot(dx, dy) || 1e-9;
        if (d > gap && !forced) continue;
        const [nx, ny] = [dx / d, dy / d];
        const closing = (a.vx - b.vx) * nx + (a.vy - b.vy) * ny;
        if (closing <= 0 && !forced) continue;
        const push = (Math.max(closing, 0) * (1 + bounce)) / (1 / a.m + 1 / b.m);
        a.vx -= (push / a.m) * nx;
        a.vy -= (push / a.m) * ny;
        b.vx += (push / b.m) * nx;
        b.vy += (push / b.m) * ny;
        for (const it of [a, b]) {
          if (!it.up) continue;
          it.up = false;
          const still = Math.hypot(it.vx, it.vy) < 1e-9;
          down.push({ pin: it.pin, time: s * dt, heading: still ? Math.atan2(ny, nx) : Math.atan2(it.vy, it.vx) });
        }
      }
    }
    if (trace && s % every === 0) note();
    bodies.forEach((it, i) => {
      if (it.up) return;
      const keep = i === 0 ? 1 : Math.exp(-slide * dt);
      it.vx *= keep;
      it.vy *= keep;
      it.x += it.vx * dt;
      it.y += it.vy * dt;
      moving ||= it.x < 12 && Math.abs(it.y) < 8 && Math.hypot(it.vx, it.vy) > 0.3;
    });
    over ||= !moving;
    if (over && !trace) break;
  }
  return trace ? { down, path, step: every * dt, order: standing } : { down };
}

// --- the score --------------------------------------------------------------------------------------------------------------------------
/**
 * A game of ten frames from the pins that fell with each ball: the frames so far as { balls, total }, with `total` null while it
 * waits for later balls, the running `score`, whether the game is `over`, and the frame and ball that come next.
 */
function score(balls) {
  const frames = [];
  let at = 0;
  let sum = 0;
  for (let f = 0; f < 10 && at < balls.length; f++) {
    const last = f === 9;
    const [a, b, c] = balls.slice(at, at + 3);
    const strike = a === 10;
    const spare = !strike && b !== undefined && a + b === 10;
    const need = strike || spare ? 3 : 2;
    const take = last ? need : strike ? 1 : 2;
    const known = balls.length >= at + need;
    const worth = [a, b, c].slice(0, need).reduce((s, v) => s + (v ?? 0), 0);
    if (known && sum !== null) sum += worth;
    else sum = null;
    const own = balls.slice(at, at + take);
    frames.push({ balls: own, total: sum, done: own.length === take });
    at += take;
  }
  const over = frames.length === 10 && frames[9].done;
  const open = frames.length && !frames.at(-1).done ? frames.at(-1) : null;
  return {
    frames, over,
    score: frames.reduce((s, f) => f.total ?? s, 0),
    frame: over ? 10 : open ? frames.length : Math.min(frames.length + 1, 10),
    ball: over ? 0 : open ? open.balls.length + 1 : 1,
  };
}
/** Whether all ten pins stand again before the next ball, given those thrown so far. */
function freshRack(balls) {
  const { frames, over } = score(balls);
  const last = frames.at(-1);
  if (!last || over || last.done) return true;
  const [a, b] = last.balls;
  // Only in the tenth frame can a frame go on after all ten have fallen.
  return last.balls.length === 1 ? a === 10 : a === 10 ? b === 10 : a + b === 10;
}

/** A ball's mark on the score sheet: X, / or a number. */
function marks(balls) {
  let first = null; // what the ball before took of the same ten pins
  return balls.map((n) => {
    const all = (first ?? 0) + n === 10;
    const mark = all ? (first === null ? "X" : "/") : n === 0 ? "–" : String(n);
    first = all || first !== null ? null : n;
    return mark;
  });
}
return { SPACING, PINS, BODIES, topple, score, freshRack, marks };
})();

// demos/table.js
const m_demos_table_js = (() => {
// One particle on a table whose ground can change while it moves: what the sandbox and the games on a table run on. No drawing here.
//
// Natural units, ħ = m = 1. The grid is periodic, so a strip along its edges absorbs what reaches it, as if the table went on for
// ever. What is absorbed has left: `lost` is the chance of that, and it stays in the books through every measurement.

const qm = m_js_qmkit_js;

/** A step from 1 inside to 0 outside, over about a cell. `d` is the distance out from the edge. */
const soft = (d, over) => 1 / (1 + Math.exp(Math.min(Math.max(d / over, -40), 40)));

/** How far a point is from the stretch between two others. */
function toSegment(x, y, [ax, ay], [bx, by]) {
  const [ux, uy] = [bx - ax, by - ay];
  const s = Math.min(Math.max(((x - ax) * ux + (y - ay) * uy) / (ux * ux + uy * uy || 1), 0), 1);
  return Math.hypot(x - ax - s * ux, y - ay - s * uy);
}

/** A standard normal number out of two uniform ones. */
const normal = (random) => Math.sqrt(-2 * Math.log(1 - random())) * Math.cos(2 * Math.PI * random());

class Table {
  #stepper = null;
  #version = null;
  constructor({ n, length, edge = 3.5, dt }) {
    this.grid = qm.Grid2D.periodic({ n, length });
    this.dt = dt;
    this.mask = edge ? qm.evolve2d.absorbingMask({ grid: this.grid, width: edge }) : null;
    this.V = new Float64Array(this.grid.size);
    this.changed();
    this.empty();
    const { nx, ny, dx, dy } = this.grid;
    const [a, b] = [Math.ceil(edge / dx), Math.ceil(edge / dy)];
    this.crop = { i0: a, i1: nx - a + 1, j0: b, j1: ny - b + 1 }; // what is not in the strip
  }
  /** The part of the table that shows, from the first cell's point to the last one's. */
  get extent() {
    const { grid: { x, y }, crop: { i0, i1, j0, j1 } } = this;
    return { x0: x[i0], x1: x[i1 - 1], y0: y[j0], y1: y[j1 - 1] };
  }
  /** A number that goes with what is in V: another table with the same ground has the same one, and any other ground another. */
  get version() {
    if (this.#version === null) {
      let h = 2166136261;
      for (const v of new Uint32Array(Float32Array.from(this.V).buffer)) h = Math.imul(h ^ v ^ (v >>> 15), 16777619);
      this.#version = h >>> 0;
    }
    return this.#version;
  }
  /** Say so after writing to V. */
  changed() {
    this.#version = null;
    this.#stepper = null;
  }
  empty() {
    this.psi = { re: new Float64Array(this.grid.size), im: new Float64Array(this.grid.size) };
    this.lost = 0;
    this.waves = 0; // how many have been thrown into the one there is
  }
  /** Sets V to f(x, y) everywhere. */
  shape(f) {
    const { grid: { x, y, nx, ny }, V } = this;
    for (let i = 0, q = 0; i < nx; i++) for (let j = 0; j < ny; j++, q++) V[q] = f(x[i], y[j]);
    this.changed();
  }
  /** A Gaussian wave of width `sigma` (that of |ψ|²) round (x, y), moving with momentum (kx, ky). */
  wave({ x, y, kx = 0, ky = 0, sigma = 1.5 }) {
    const { grid } = this;
    const [sx, sy] = [sigma].flat().length === 2 ? sigma : [sigma, sigma];
    const px = qm.packets.freeGaussian({ sigma0: sx, x0: x, k0: kx }).psi(grid.x);
    const py = qm.packets.freeGaussian({ sigma0: sy, x0: y, k0: ky }).psi(grid.y);
    return grid.normalize(grid.product(px, py));
  }
  /**
   * Throws a wave in. With `add` it joins what is there already: still one particle, now with one more way to be, each as likely
   * as the others were when they were thrown. Either way all chances add up to 1 again.
   */
  throwIn(packet, { add = false } = {}) {
    const wave = this.wave(packet);
    const { psi } = this;
    if (!add || !this.waves || this.norm() < 1e-6) {
      this.psi = wave;
      this.waves = 1;
    } else {
      const old = Math.sqrt(this.waves / this.norm());
      for (let q = 0; q < wave.re.length; q++) {
        wave.re[q] += old * psi.re[q];
        wave.im[q] += old * psi.im[q];
      }
      this.psi = this.grid.normalize(wave);
      this.waves++;
    }
    this.lost = 0;
  }
  advance(steps) {
    if (steps < 1) return;
    if (!this.waves) return;
    this.#stepper ??= qm.evolve2d.splitStep({ grid: this.grid, V: this.V, dt: this.dt, mask: this.mask });
    this.psi = this.#stepper.step(this.psi, steps);
    this.lost = Math.max(1 - this.norm(), 0);
  }
  /** The chance that the particle is on the table. */
  norm() {
    return this.grid.norm(this.psi) ** 2;
  }
  /** Changes the ground along a stroke from `from` to `to`: up to at least `height`, or down to it if that is negative, or back to 0. */
  stroke({ from, to, radius, height }) {
    const { grid: { x, y, nx, ny, dx }, V } = this;
    for (let i = 0, q = 0; i < nx; i++) {
      for (let j = 0; j < ny; j++, q++) {
        const d = toSegment(x[i], y[j], from, to) - radius;
        if (d > 5 * dx) continue;
        const s = soft(d, 0.35 * dx);
        if (height > 0) V[q] = Math.max(V[q], height * s);
        else if (height < 0) V[q] = Math.min(V[q], height * s);
        else V[q] *= 1 - s;
      }
    }
    this.changed();
  }
  /** Multiplies ψ by f(q) and makes all chances add up to 1 again, with what has left in the same proportion. */
  #weigh(f, lost) {
    const { psi: { re, im }, grid } = this;
    let s = 0;
    for (let q = 0; q < re.length; q++) {
      const w = f(q);
      re[q] *= w;
      im[q] *= w;
      s += re[q] * re[q] + im[q] * im[q];
    }
    const all = s * grid.dA + lost;
    const k = 1 / Math.sqrt(all);
    for (let q = 0; q < re.length; q++) {
      re[q] *= k;
      im[q] *= k;
    }
    this.lost = lost / all;
  }
  /** The chance that a look at (x, y) finds the particle there: a soft spot whose sensitivity falls to 0.61 at `radius`. */
  chanceAt(x, y, radius) {
    const { grid, psi: { re, im } } = this;
    let s = 0;
    for (let i = 0, q = 0; i < grid.nx; i++) {
      for (let j = 0; j < grid.ny; j++, q++) {
        const d = (grid.x[i] - x) ** 2 + (grid.y[j] - y) ** 2;
        s += Math.exp(-d / (2 * radius * radius)) * (re[q] * re[q] + im[q] * im[q]);
      }
    }
    return s * grid.dA;
  }
  /**
   * Looks at one spot: is it there? Yes leaves the part of ψ inside the spot, and no leaves the rest, with a hole in it. The spot
   * is soft, E = e^{−r²/2w²}, and the two answers multiply ψ by √E and √(1 − E).
   */
  lookAt(x, y, radius, random) {
    const { grid } = this;
    const chance = this.chanceAt(x, y, radius);
    const yes = random() < chance;
    const at = (q) => Math.exp(-((grid.x[Math.floor(q / grid.ny)] - x) ** 2 + (grid.y[q % grid.ny] - y) ** 2) / (2 * radius * radius));
    this.#weigh(yes ? (q) => Math.sqrt(at(q)) : (q) => Math.sqrt(1 - at(q)), yes ? 0 : this.lost);
    if (yes) this.waves = 1;
    return { yes, chance };
  }
  /**
   * Asks where it is, to within `blur`: a place drawn from |ψ|² blurred by that much, and ψ narrowed to round it, which is the
   * measurement with operators ∝ e^{−(r−r₀)²/4w²}. Null if the particle turns out to have left.
   */
  find(blur, random) {
    const { grid, psi: { re, im } } = this;
    let u = random();
    let q = 0;
    let s = 0;
    for (; q < re.length; q++) {
      s += (re[q] * re[q] + im[q] * im[q]) * grid.dA;
      if (s > u) break;
    }
    if (q === re.length) {
      this.empty();
      this.lost = 1;
      return null;
    }
    const x = grid.x[Math.floor(q / grid.ny)] + (random() - 0.5) * grid.dx + blur * normal(random);
    const y = grid.y[q % grid.ny] + (random() - 0.5) * grid.dy + blur * normal(random);
    this.#weigh((p) => Math.exp(-((grid.x[Math.floor(p / grid.ny)] - x) ** 2 + (grid.y[p % grid.ny] - y) ** 2) / (4 * blur * blur)), 0);
    this.waves = 1;
    return { x, y };
  }
  /** ψ as re, im pairs, with `unit` as 1. */
  texture(unit = 1) {
    const { psi: { re, im } } = this;
    const out = new Float32Array(2 * re.length);
    for (let q = 0; q < re.length; q++) {
      out[2 * q] = re[q] / unit;
      out[2 * q + 1] = im[q] / unit;
    }
    return out;
  }
  /** The mean energy of what is on the table, and its two parts, by the grid's own derivatives. */
  energy() {
    const { grid: { nx, ny, dx, dy, dA }, psi: { re, im }, V } = this;
    const p = this.norm();
    if (p < 1e-9) return null;
    let [kinetic, potential] = [0, 0];
    // −ψ*∇²ψ/2 with fourth-order differences.
    for (let i = 0, q = 0; i < nx; i++) {
      for (let j = 0; j < ny; j++, q++) {
        const at = (a, k, l) => a[((i + k + nx) % nx) * ny + ((j + l + ny) % ny)];
        const second = (a) => (16 * (at(a, 1, 0) + at(a, -1, 0)) - at(a, 2, 0) - at(a, -2, 0) - 30 * a[q]) / (12 * dx * dx)
          + (16 * (at(a, 0, 1) + at(a, 0, -1)) - at(a, 0, 2) - at(a, 0, -2) - 30 * a[q]) / (12 * dy * dy);
        if (re[q] || im[q]) kinetic -= 0.5 * (re[q] * second(re) + im[q] * second(im));
        potential += V[q] * (re[q] * re[q] + im[q] * im[q]);
      }
    }
    return { kinetic: (kinetic * dA) / p, potential: (potential * dA) / p };
  }
}

/** A clock of whole steps: `count(t)` is how many steps of `dt` fit in t, the same however the time was cut into frames. */
const count = (t, dt) => Math.floor(t / dt + 1e-6);
return { soft, toSegment, normal, Table, count };
})();

// demos/bowling.js
const m_demos_bowling_js = (() => {
// Bowling with a wave: it rolls down the lane at ten pins, goes round and between them all at once, and then one of them is asked
// whether it was hit. The simulation first, then the picture.

const { STORY, choice, define, range } = m_demos_kit_define_js;
const { percent, polyline } = m_demos_kit_draw_js;
const { canvas, surface } = m_demos_kit_pictures_js;
const { BODIES, PINS, freshRack, marks, score, topple } = m_demos_pins_js;
const { count, soft } = m_demos_table_js;
const { slab } = m_demos_tunnelling_js;
const qm = m_js_qmkit_js;

const LANE = {
  n: [256, 128], length: [40, 16], center: [-3, 0], half: 5.25, start: -15, long: 1.4, dt: 0.01, chunk: 4,
  front: 2.5, pit: 10, soak: 14, push: 0.7, turns: 48, trip: 42,
};
const RADIUS = BODIES.ball + BODIES.pin; // from the ball's centre to the pin's when they touch
const ALL = PINS.map((_, i) => i);
const SPLIT = [6, 9]; // the back corners, as places in PINS
const { cos, sin, tan, atan2, hypot, abs, PI } = Math;

/** The packet's middle, `ahead` down the lane from where it starts. `side` is the way it is pushed: 1, 0 or −1. */
const path = ({ stand, aim, speed }, side, ahead) => {
  const a = (aim * PI) / 180;
  const time = ahead / (speed * cos(a));
  return stand + ahead * tan(a) + (side * LANE.push * time * time) / 2;
};
const sides = { none: [0], left: [1], right: [-1], both: [1, -1] };

/** One ball on its way: a wave for each way its spin can point, and pins that soak up what reaches them. */
class Throw {
  constructor({ stand, aim, waist, speed, spin }, standing) {
    const { n, length, center, start, long, dt, front, pit, soak, push, half, trip } = LANE;
    const grid = qm.Grid2D.periodic({ n, length, center });
    const a = (aim * PI) / 180;
    const [vx, vy] = [speed * cos(a), speed * sin(a)];
    const flight = -start / vx; // until the packet's middle is level with the head pin
    const along = qm.packets.freeGaussian({ sigma0: long, x0: start, k0: vx }).psi(grid.x);
    // Across the lane it is thrown so as to be narrowest at the head pin, which makes it wide here.
    const across = qm.packets.freeGaussian({ sigma0: waist, x0: stand + vy * flight, k0: vy });
    this.width = across.sigma(-flight);
    const wave = grid.normalize(grid.product(along, across.psi(grid.y, -flight)));
    const thin = qm.evolve1d.absorbingMask({ grid: grid.gx, width: front });
    const deep = qm.evolve1d.absorbingMask({ grid: grid.gx, width: center[0] + length[0] / 2 - pit });
    const gutters = qm.evolve1d.absorbingMask({ grid: grid.gy, width: length[1] / 2 - half });
    const mask = grid.product(grid.x.map((x, i) => (x < center[0] ? thin[i] : deep[i])), gutters);
    this.cells = []; // of each standing pin: [pin, cell]
    for (const pin of standing) {
      const [px, py] = PINS[pin];
      for (let i = 0; i < grid.nx; i++) {
        if (abs(grid.x[i] - px) > RADIUS + 1) continue;
        for (let j = 0; j < grid.ny; j++) {
          const s = soft(hypot(grid.x[i] - px, grid.y[j] - py) - RADIUS, 0.3 * grid.dy);
          if (s < 1e-3) continue;
          const q = i * grid.ny + j;
          mask[q] *= Math.exp(-soak * dt * s);
          this.cells.push([pin, q]);
        }
      }
    }
    Object.assign(this, { grid, standing, speed, start, done: 0, steps: Math.ceil(trip / vx / dt / LANE.chunk) });
    this.taken = new Float64Array(grid.size); // the chance soaked up in each cell so far
    this.flow = [new Float64Array(grid.size), new Float64Array(grid.size)]; // and the momentum it came with, times that chance
    this.parts = sides[spin].map((side) => {
      const V = new Float64Array(grid.size);
      if (side) for (let i = 0, q = 0; i < grid.nx; i++) for (let j = 0; j < grid.ny; j++, q++) V[q] = -side * push * grid.y[j];
      return {
        side, weight: 1 / sides[spin].length, absorbed: new Float64Array(grid.size),
        psi: { re: wave.re.slice(), im: wave.im.slice() }, stepper: qm.evolve2d.splitStep({ grid, V, dt, mask }),
      };
    });
    this.unit = Math.sqrt(wave.re.reduce((m, v, q) => Math.max(m, v * v + wave.im[q] ** 2), 0));
  }
  /** Goes on to a share of the trip, from 0 to 1. */
  to(share) {
    const { grid: { ny, dx, dy, dA }, cells, taken, flow } = this;
    const goal = Math.min(count(share, 1 / this.steps), this.steps);
    for (; this.done < goal; this.done++) {
      for (const part of this.parts) {
        const { absorbed, weight } = part;
        const { re, im } = (part.psi = part.stepper.step(part.psi, LANE.chunk, absorbed));
        for (const [, q] of cells) {
          // What this cell took since last time, and Im(ψ*∇ψ)/|ψ|², the local momentum of what is there.
          const p = re[q] * re[q] + im[q] * im[q];
          const more = absorbed[q] - (part.before?.[q] ?? 0);
          if (p < 1e-14 || more <= 0) continue;
          const slope = (d) => (re[q] * (im[q + d] - im[q - d]) - im[q] * (re[q + d] - re[q - d])) / p;
          flow[0][q] += weight * more * dA * (slope(ny) / (2 * dx));
          flow[1][q] += weight * more * dA * (slope(1) / (2 * dy));
        }
        part.before ??= new Float64Array(absorbed.length);
        for (const [, q] of cells) part.before[q] = absorbed[q];
      }
    }
    taken.fill(0);
    for (const { absorbed, weight } of this.parts) for (let q = 0; q < taken.length; q++) taken[q] += weight * absorbed[q] * dA;
  }
  /** The chance that each pin was touched first, by place in PINS. */
  touched() {
    const out = new Array(10).fill(0);
    for (const [pin, q] of this.cells) out[pin] += this.taken[q];
    return out;
  }
  /** The chance that is still on its way. */
  left() {
    return this.parts.reduce((s, { psi, weight }) => s + weight * this.grid.norm(psi) ** 2, 0);
  }
  /**
   * Every way it can turn out, with its chance: a touch of a pin at one of `turns` places round it, or a miss. The place and the
   * direction of a touch are those of the flow that the pin soaked up, traced back to its rim.
   */
  outcomes() {
    const { grid, taken, flow, parts } = this;
    const { half, pit, turns, front } = LANE;
    const at = (q) => [grid.x[Math.floor(q / grid.ny)], grid.y[q % grid.ny]];
    const touches = new Map();
    const pinned = new Uint8Array(grid.size);
    for (const [pin, q] of this.cells) {
      pinned[q] = 1;
      const p = taken[q];
      if (p < 1e-12) continue;
      const long = hypot(flow[0][q], flow[1][q]) || 1;
      const [u, v] = [flow[0][q] / long, flow[1][q] / long];
      const [x, y] = at(q);
      const [dx, dy] = [x - PINS[pin][0], y - PINS[pin][1]];
      const b = dx * u + dy * v;
      const back = b + Math.sqrt(Math.max(b * b - dx * dx - dy * dy + RADIUS * RADIUS, 0));
      const turn = (atan2(dy - back * v, dx - back * u) / (2 * PI) + 1) % 1;
      const key = pin * turns + (Math.floor(turn * turns) % turns);
      const it = touches.get(key) ?? { kind: "pin", pin, at: ((key % turns) + 0.5) * ((2 * PI) / turns), p: 0, u: 0, v: 0 };
      it.p += p;
      it.u += p * u;
      it.v += p * v;
      touches.set(key, it);
    }
    const miss = Object.fromEntries(["left", "right", "through", "back"].map((kind) => [kind, { kind, p: 0, y: 0 }]));
    const tally = (q, p) => {
      if (pinned[q] || !p) return;
      const [x, y] = at(q);
      const it = miss[y > half && x < pit ? "left" : y < -half && x < pit ? "right" : x < grid.x[0] + front + 6 ? "back" : "through"];
      it.p += p;
      it.y += p * y;
    };
    for (let q = 0; q < taken.length; q++) tally(q, taken[q]);
    // The little that is still between the pins when the clock runs out counts by where it is.
    for (const { psi: { re, im }, weight } of parts) for (let q = 0; q < re.length; q++) tally(q, weight * (re[q] ** 2 + im[q] ** 2) * grid.dA);
    return [
      ...[...touches.entries()].sort(([a], [b]) => a - b).map(([, { u, v, ...it }]) => ({ ...it, heading: atan2(v, u) })),
      ...Object.values(miss).map(({ y, ...it }) => ({ ...it, y: it.p ? y / it.p : 0 })),
    ];
  }
  /** The wave in units of its peak at the start. With two ways of the spin: the size of both, in the colour of the larger. */
  texture(fade = 1) {
    const { parts, unit, grid } = this;
    const out = new Float32Array(2 * grid.size);
    const k = fade / unit;
    if (parts.length === 1) {
      const { re, im } = parts[0].psi;
      for (let q = 0; q < re.length; q++) {
        out[2 * q] = k * re[q];
        out[2 * q + 1] = k * im[q];
      }
      return out;
    }
    const [a, b] = parts.map((p) => p.psi);
    for (let q = 0; q < a.re.length; q++) {
      const [p, r] = [a.re[q] ** 2 + a.im[q] ** 2, b.re[q] ** 2 + b.im[q] ** 2];
      const by = p >= r ? a : b;
      const more = k * Math.sqrt((p + r) / 2 / (Math.max(p, r) || 1));
      out[2 * q] = more * by.re[q];
      out[2 * q + 1] = more * by.im[q];
    }
    return out;
  }
}

/** Picks one of several things that have a chance `p` each. */
function draw(list, random) {
  let u = random() * list.reduce((s, it) => s + it.p, 0);
  return list.find((it) => (u -= it.p) < 0) ?? list.at(-1);
}

// --- the game -------------------------------------------------------------------------------------------------------------------------
/** Seconds: a ball rolls, its pins fall, the result stands. `quick` is how much of the pins' own time goes by in one of them. */
const TIMES = { roll: 5, fall: 2.6, rest: 1.6, quick: 1.9 };

/**
 * The lane with its clock, in seconds. Until somebody bowls it throws warm-up balls by itself, which do not count. Then it is a game
 * and waits for each ball.
 */
class Game {
  t = 0;
  constructor(params, { random }) {
    Object.assign(this, { random, params, warm: true, balls: [], tries: 0, made: 0, result: null });
    this.#rack();
    this.#roll();
  }
  get split() {
    return this.params.play === "split";
  }
  #rack() {
    this.standing = this.split ? [...SPLIT] : [...ALL];
  }
  #enter(phase) {
    this.phase = phase;
    this.since = 0;
  }
  #ready() {
    this.ball = new Throw(this.params, this.standing);
    this.result = null;
  }
  #roll() {
    this.#ready();
    this.#enter("roll");
  }
  /** Asks the pins. */
  #measure() {
    const { ball, standing } = this;
    const ways = ball.outcomes();
    const speed = ball.speed;
    const fell = new Map(ways.map((w) => [w, w.kind === "pin" ? topple({ standing, first: w.pin, at: w.at, heading: w.heading, speed }).down.length : 0]));
    const hit = draw(ways, this.random);
    const odds = new Array(standing.length + 1).fill(0);
    for (const [w, n] of fell) odds[n] += w.p;
    const whole = odds.reduce((s, v) => s + v, 0);
    const play = hit.kind === "pin" ? topple({ standing, first: hit.pin, at: hit.at, heading: hit.heading, speed }, { trace: true }) : null;
    this.result = { hit, n: fell.get(hit), odds: odds.map((v) => v / whole), touched: ball.touched(), play };
    if (!this.warm) {
      if (this.split) {
        this.tries++;
        if (this.result.n === 2) this.made++;
      } else this.balls = [...this.balls, this.result.n];
    }
    this.#enter("fall");
  }
  /** Clears the lane for the next ball. */
  #next() {
    if (this.warm || this.split) this.#rack();
    else if (freshRack(this.balls)) this.#rack();
    else {
      const down = this.result?.play?.down.map((d) => d.pin) ?? [];
      this.standing = this.standing.filter((pin) => !down.includes(pin));
    }
    if (this.warm) return this.#roll();
    this.#ready();
    this.#enter("aim");
  }
  get over() {
    return !this.split && score(this.balls).over;
  }
  advance(by) {
    this.t += by;
    for (let left = by; left > 1e-9;) {
      if (this.phase === "aim") return;
      const go = Math.min(left, TIMES[this.phase] - this.since);
      this.since += go;
      left -= go;
      const full = this.since >= TIMES[this.phase] - 1e-9;
      if (this.phase === "roll") {
        this.ball.to(full ? 1 : this.since / TIMES.roll);
        if (full) this.#measure();
      } else if (full && this.phase === "fall") this.#enter("rest");
      else if (full) this.#next();
    }
  }
  /** A new ball, thrown as the settings are. The first one starts the game. */
  bowl() {
    if (this.warm || this.over) this.newGame();
    else if (this.phase === "roll") return;
    else if (this.phase !== "aim") this.#next();
    this.#roll();
  }
  newGame() {
    Object.assign(this, { warm: false, balls: [], tries: 0, made: 0 });
    this.#rack();
    this.#ready();
    this.#enter("aim");
  }
  set(params, changed) {
    this.params = params;
    if (changed.includes("play")) return false;
    if (this.phase === "aim") this.#ready();
    else if (this.warm && this.phase === "roll") this.#roll();
    return true;
  }
  frame() {
    const { ball, phase, since, result, standing, warm, balls, tries, made } = this;
    const { x, y, nx, ny, dx, dy } = ball.grid;
    // Once somebody has looked, the wave is gone.
    const fade = phase === "roll" || phase === "aim" ? 1 : phase === "fall" ? Math.max(1 - since / 0.25, 0) : 0;
    const data = ball.texture(fade);
    const now = phase === "fall" ? since * TIMES.quick : phase === "rest" ? TIMES.fall * TIMES.quick : 0;
    const play = result?.play;
    const spot = (i) => play.path[Math.min(Math.round(now / play.step), play.path.length - 1)][i];
    const pins = standing.map((pin, i) => {
      const fallen = play?.down.find((d) => d.pin === pin && d.time <= now);
      if (!fallen) return { pin, at: PINS[pin], lean: 0, toward: 0 };
      const s = Math.min((now - fallen.time) / 0.75, 1);
      return { pin, at: spot(i + 1), lean: (PI / 2) * s * s, toward: fallen.heading };
    });
    const miss = result && !play ? { left: [2, 6.6], right: [2, -6.6], through: [11, result.hit.y], back: [-19, 0] }[result.hit.kind] : null;
    return {
      grid: { x, y, nx, ny, dx, dy }, data, phase, warm, pins, standing,
      touched: result?.touched ?? ball.touched(),
      marble: result ? (play ? spot(0) : miss) : null,
      result: result && { kind: result.hit.kind, pin: result.hit.pin ?? null, n: result.n, odds: result.odds, before: standing.length },
      balls, tries, made, width: ball.width, spare: [data],
    };
  }
}

// --- the picture ------------------------------------------------------------------------------------------------------------------------
const PIN = [[0.3, 0], [0.5, 0.45], [0.58, 1.0], [0.5, 1.6], [0.27, 2.25], [0.25, 2.5], [0.34, 2.9], [0.27, 3.25], [0.05, 3.4]];
const MARBLE = Array.from({ length: 9 }, (_, i) => [0.55 * sin((PI * i) / 8) + 0.001, 0.55 - 0.55 * cos((PI * i) / 8)]);
/** The name a bowler gives the pins: 1 is the head pin, and they count from left to right. */
const called = (pin) => String(pin + 1);

const limits = (name, v) => {
  const { min, max } = bowling.params[name];
  return Math.min(Math.max(v, min), max);
};
/** The angle that brings the ball from where it stands to a place on the lane, spin and all. */
function aimAt({ stand, speed, spin }, [x, y]) {
  const ahead = Math.max(x - LANE.start, 2);
  const [side] = spin === "both" ? [0] : sides[spin];
  const drift = path({ stand: 0, aim: 0, speed }, side, ahead);
  return Math.round(((atan2(y - drift - stand, ahead) * 180) / PI) * 4) / 4;
}
const hand = {
  cursor: "pointer",
  scroll: true,
  down(p, state, view) {
    const at = state.floor(p.x, p.y);
    if (!at || abs(at[1]) > LANE.half + 0.8 || at[0] < LANE.start - 6 || at[0] > LANE.pit) return false;
    state.keep.moves = abs(at[0] - LANE.start) < 4 ? "stand" : "aim";
    return this.move(p, state, view);
  },
  move(p, { floor, params, keep }, view) {
    const at = floor(p.x, p.y);
    if (!at) return true;
    if (keep.moves === "stand") view.set({ stand: limits("stand", Math.round(10 * at[1]) / 10) });
    else view.set({ aim: limits("aim", aimAt(params, at)) });
    return true;
  },
  up: () => true,
  cancel: () => true,
  key(key, { params }, view) {
    if (key === "ArrowLeft" || key === "ArrowRight") view.set({ aim: limits("aim", params.aim + (key === "ArrowLeft" ? 0.5 : -0.5)) });
    else if (key === " " || key === "Enter") {
      view.act("bowl");
      view.play();
    } else return false;
    return true;
  },
};

/** Marks on the lane along the way the middle of the packet will go. */
function trail(params) {
  const out = [];
  for (const side of sides[params.spin]) {
    for (let ahead = 3; ahead < 14.5; ahead += 1.6) {
      const [y, on] = [path(params, side, ahead), path(params, side, ahead + 0.1)];
      if (abs(y) > LANE.half) break;
      const [x, a] = [LANE.start + ahead, atan2(on - y, 0.1)];
      const point = (u, v) => [x + u * cos(a) - v * sin(a), y + u * sin(a) + v * cos(a)];
      out.push({ outline: [point(0.5, 0), point(-0.35, 0.3), point(-0.35, -0.3)], height: 0.03, light: 0.45 });
    }
  }
  return out;
}

function scene({ frame, params }) {
  const { pins, touched, marble, phase, warm } = frame;
  const { half, pit } = LANE;
  const [x0, x1] = [-21.5, pit + 1];
  const shows = phase === "roll" || phase === "fall";
  return {
    field: { grid: frame.grid, data: frame.data },
    relief: 2.8,
    gain: 3,
    corners: (up) => [[-17.5, -4.5, 0], [-17.5, 4.5, 0], [pit, -6, 0], [pit, 6, 0], [8, -5, 5 * up], [8, 5, 5 * up]],
    solids: [
      slab(x0, x1, half, half + 0.18, 0.12), slab(x0, x1, -half - 0.18, -half, 0.12),
      ...(phase === "aim" || (warm && phase === "roll") ? trail(params) : []),
      ...pins.map(({ pin, at, lean, toward }) => ({
        lathe: PIN, rings: [0, 2, 4, 5, 7], at, lean, toward, light: 0.12 + 0.35 * Math.sqrt(shows ? touched[pin] : 0),
      })),
      ...(marble ? [{ lathe: MARBLE, rings: [2, 4, 6], at: marble, light: 0.4 }] : []),
    ],
    pins: phase === "roll" ? pins.filter(({ pin }) => touched[pin] >= 0.03).map(({ pin, at }) => ({ text: `${Math.round(100 * touched[pin])}%`, at: [...at, 4.1], rank: touched[pin] })) : [],
  };
}

/** The score sheet, and under it the chance of each number of pins. */
function sheet(c, { frame, params, theme, w, h }) {
  const { balls, warm, result, tries, made } = frame;
  const top = 44;
  c.textAlign = "center";
  if (params.play === "split") {
    c.font = c.font.replace("13px", "14px");
    c.fillStyle = theme.ink;
    c.fillText(tries ? `${made} of ${tries} splits picked up` : "Both corner pins, one ball", w / 2, 25);
  } else {
    const { frames } = score(balls);
    const wide = (w - 1) / 10.6;
    for (let f = 0; f < 10; f++) {
      const x = 0.5 + f * wide;
      const own = f === 9 ? 1.6 * wide : wide;
      c.strokeStyle = theme.rule;
      c.lineWidth = 1;
      c.strokeRect(x, 0.5, own, top - 4);
      const it = frames[f];
      if (!it) continue;
      c.fillStyle = theme.ink;
      marks(it.balls).forEach((m, i) => c.fillText(m, x + (own * (i + 0.5)) / (f === 9 ? 3 : 2) + (m === "X" && f < 9 ? own / 2 : 0), 16));
      c.fillStyle = theme.soft;
      if (it.total !== null) c.fillText(String(it.total), x + own / 2, 34);
    }
  }
  const odds = result?.odds;
  const n = (odds?.length ?? (params.play === "split" ? 3 : 11));
  const wide = w / n;
  const [y0, y1] = [top + 14, h - 16];
  polyline(c, [[0, y1], [w, y1]], theme.rule, 1);
  const most = Math.max(...(odds ?? [1]), 0.05);
  for (let i = 0; i < n; i++) {
    const tall = odds ? ((y1 - y0) * odds[i]) / most : 0;
    const it = result && result.n === i;
    c.fillStyle = it ? theme.strong : theme.bar;
    c.fillRect(i * wide + 2, y1 - tall, wide - 4, tall);
    c.fillStyle = it ? theme.ink : theme.soft;
    c.fillText(String(i), (i + 0.5) * wide, h - 3);
    if (it) c.fillText(`${Math.round(100 * odds[i])}%`, (i + 0.5) * wide, y1 - tall - 4);
  }
  if (!odds) {
    c.fillStyle = theme.soft;
    c.fillText(warm ? "The odds come with the first ball" : "The odds come with the ball", w / 2, (y0 + y1) / 2 + 6);
  }
}

const place = (v, [plus, minus], unit, digits = 1) => (abs(v) < 1e-9 ? (unit ? "straight" : "middle") : `${abs(v).toFixed(digits)}${unit} ${v > 0 ? plus : minus}`);
const words = (n) => ["no pins", "one pin"][n] ?? `${n} pins`;
/** What the ball did, once it has been found. */
function said({ kind, pin, n, before }, split) {
  if (kind === "left" || kind === "right") return `Gutter ball: this time it was found in the ${kind} gutter.`;
  if (kind === "through") return "It slipped between the pins without touching one.";
  if (kind === "back") return "It came back up the lane, turned round by the pins without touching one.";
  if (split) return n === 2 ? `Found at pin ${called(pin)}, which slid right across the lane and took the other with it. That is a split picked up.` : `The wave went to both corners. The particle was found at pin ${called(pin)}, so the other one still stands.`;
  if (n === 10) return `Strike! It was found at pin ${called(pin)}, and that was enough for all ten.`;
  if (n === before) return `Found at pin ${called(pin)}, and everything that was left went down.`;
  return `It was found at pin ${called(pin)}. ${n === 1 ? "That one fell and touched no other." : `That one took ${n - 1 === 1 ? "one other" : `${n - 1} others`} with it.`}`;
}

const bowling = define({
  name: "bowling",
  title: "Wavefunction bowling",
  tab: "Bowling",
  shape: "full",
  kind: "games",
  line: "A wave rolls at ten pins, goes round all of them, and one touch decides which ones fall.",
  thumb: { from: 0.4, to: 8.4, seconds: 7 },
  params: {
    play: choice("Play", [["game", "A game"], ["split", "7–10 split"]], "game"),
    aim: range("Aim", [-12, 12, 0.25], 0, { text: (v) => place(v, ["left", "right"], "°") }),
    stand: range("Where you stand", [-4, 4, 0.1], 0, { text: (v) => place(v, ["left", "right"], "") }),
    waist: range("Width of the wave at the pins", [0.4, 2.2, 0.1], 0.9, { text: (v) => v.toFixed(1) }),
    speed: range("Speed", [5, 8, 0.1], 6.5, { text: (v) => v.toFixed(1) }),
    spin: choice("Spin", [["none", "None"], ["left", "Hooks left"], ["right", "Hooks right"], ["both", "Both at once"]], "none"),
  },
  clock: { unit: "s", step: 0.25, most: 0.12, pace: () => 1 },
  still: 2,
  heavy: true,
  simulate: (params, { random }) => new Game(params, { random }),
  readings: ({ balls, touched, tries, made }) => ({ score: score(balls).score, balls: balls.length, touched, tries, made }),
  again: { label: "New game", act: "newGame", play: false },
  buttons: [{ label: "Bowl", act: "bowl", main: true, play: true, off: ({ phase, warm }) => phase === "roll" && !warm }],
  pictures: {
    stage: surface(scene, {
      lines: 4,
      above: true,
      hand,
      home: (aspect) => (aspect > 1 ? { yaw: -PI / 2 + 0.16, pitch: 0.3, above: 0 } : { yaw: -PI / 2, pitch: 0.55, above: -PI / 2 }),
      label: "A bowling lane with ten glass pins and a wave rolling towards them. Press on the lane to aim, or on the ball to move it. Left and right arrows aim, Enter bowls.",
      flatLabel: "A bowling lane from above, with ten pins and a wave rolling towards them. Press on the lane to aim, or on the ball to move it. Left and right arrows aim, Enter bowls.",
      flatNotice: "No WebGL 2 in this browser, so this is the view from above.",
    }),
    chart: canvas(sheet, { label: "The score sheet, and the computed chance of each number of pins for the last ball" }),
  },
  presets: {
    Straight: { play: "game", aim: 0, stand: 0, spin: "none", waist: 0.9 },
    "Into the pocket": { play: "game", aim: 0, stand: -2.6, spin: "left", waist: 0.7 },
    "Both corners": { play: "split", aim: 0, stand: 0, spin: "both", waist: 0.9 },
  },
  words: [
    STORY,
    "The wave goes round and between the pins, and the number over each one is the chance that it was touched first. When the wave has passed, one touch is drawn from those chances. From there on the pins fall like ordinary pins.",
    "Press on the lane to aim, or on the ball to move it. A wave that is narrow at the pins has to start out wide, and then the gutters take their share.",
  ],
  tell: (frame, params) => {
    const { warm, phase, balls, result, touched, width, tries, made } = frame;
    const split = params.play === "split";
    const { score: total, frame: at, ball, over } = score(balls);
    const any = touched.reduce((s, v) => s + v, 0);
    return {
      story: phase === "aim"
        ? over ? `That was the tenth frame. You finished on ${total}.` : split ? "Pins 7 and 10, as far apart as they get. Set your ball and press Bowl." : `Frame ${at}, ball ${ball}. Set your ball and press Bowl.`
        : phase === "roll"
          ? warm ? "This is a warm-up ball. Change anything you like, then press Bowl to start your game." : params.spin === "both" ? "One ball, hooking left and right at once." : "One ball, on every way through the pins at once."
          : said(result, split),
      figure: split ? [warm ? "–" : `${made} of ${tries}`, "splits picked up"] : [warm ? "–" : String(total), warm ? "your score, once you bowl" : over ? "final score" : "points so far"],
      key: "Bars: the computed chance of each number of pins. White: what this ball did.",
      rows: [
        ["Chance that it touched a pin", phase === "aim" ? "–" : percent(any)],
        ["Pins to expect", result ? result.odds.reduce((s, p, n) => s + p * n, 0).toFixed(1) : null],
        ["This ball", result ? words(result.n) : "–"],
        ["Width when thrown", width.toFixed(1)],
      ],
    };
  },
  notes: [
    ["What is quantum here", "The ball, up to its first touch. Its wave obeys the Schrödinger equation in two dimensions on 32,768 points, and each pin and each gutter soaks up what reaches it, as a detector does. The draw from those chances is the measurement. Asking the pins at once instead of at the end would change no chance."],
    ["Where the game takes a liberty", "A particle that light would not topple anything. After the touch the ball is an ordinary one of 4.3 pin masses, at the place and in the direction in which the wave flowed into that pin, and ball and pins are discs that slide and bounce. A falling pin reaches further than its foot."],
    ["Narrow here, wide there", "The wave is thrown like a focused beam: narrowest at the head pin, and wider before it by the usual law of a Gaussian packet. The setting is the width there, as the standard deviation of |ψ|²."],
    ["Spin", "The ball has spin ½ on a lane with a magnetic gradient, so spin up is pushed left and spin down right, as in a Stern–Gerlach magnet. Both at once is two waves that do not interfere, because the spin tells them apart. Where they overlap, the picture shows the size of both in the colour of the larger."],
    ["The lane", "Pins stand 3 units apart, as real ones stand 12 inches, and the lane is as wide as a real one beside them but much shorter. The ball is small enough to pass between two pins. Scores follow the usual rules."],
  ],
});
const it_ = bowling;
return { default: it_, LANE, SPLIT, path, Throw, draw, TIMES, Game };
})();

// demos/helium.js
const m_demos_helium_js = (() => {
// Metastable helium and light near 1083 nm: masses, and the lines from 2³S₁ to 2³P, for turning a laser into a lattice.

const qm = m_js_qmkit_js;

const { h: H, hbar: HBAR, c: LIGHT } = qm.units.SI;
const UNIT = 1.66053906892e-27; // kg, CODATA 2022
const D0 = 276764.0947; // GHz: 2³S₁ → 2³P₀ of helium-4, which laser frequencies are counted from
const GAMMA = 1.0216e7; // 1/s, how fast 2³P decays
const SATURATION = (H * LIGHT * GAMMA * Math.PI) / (3 * (LIGHT / (1e9 * D0)) ** 3); // W/m², of the closed transition: 0.167 mW/cm²

/**
 * Lines as [GHz from D0, share of the whole strength]. Helium-4: centroid from arXiv:1201.1362, splittings 29,616.95 and 2,291.18 MHz.
 * Helium-3: from 2³S₁, F = 3/2, the state that is trapped; frequencies from arXiv:1201.1362, strengths from arXiv:physics/0203040, table 9.
 */
const atoms = {
  he4: { name: "helium-4", mass: 4.002603254 * UNIT, lines: [["D0", 0, 1 / 9], ["D1", -29.61695, 3 / 9], ["D2", -31.90813, 5 / 9]] },
  he3: {
    name: "helium-3", mass: 3.016029322 * UNIT,
    lines: [["C9", -31.0975, 0.09371], ["C7", -58.5224, 0.00892], ["C6", -59.1904, 0.07296], ["C5", -63.7026, 0.32442], ["C3", -65.4835, 0.5]],
  },
};
/**
 * What the lines of helium-4 weigh for one spin state and linearly polarised light: squares of Clebsch-Gordan coefficients, D0, D1, D2.
 * Helium-3 always takes the mean over its spin states.
 */
const spins = {
  mean: [1 / 9, 3 / 9, 5 / 9],
  zeroAlong: [1 / 3, 0, 2 / 3],
  zeroAcross: [0, 1 / 2, 1 / 2],
  oneAlong: [0, 1 / 2, 1 / 2],
  oneAcross: [1 / 6, 1 / 4, 7 / 12],
};

/** Two beams that cross at `angle` degrees: the lattice's k in 1/m, and for this atom the recoil in m/s and ω_r in 1/s. */
function lattice(atom, { angle, laser = 0 }) {
  const k = ((2 * Math.PI * 1e9 * (D0 + laser)) / LIGHT) * Math.sin((angle * Math.PI) / 360);
  const recoil = (HBAR * k) / atoms[atom].mass;
  return { k, recoil, rate: (k * recoil) / 2 };
}

/**
 * What two equal beams do to an atom at their centre: `power` in mW each, `waist` in mm (1/e² radius), `laser` in GHz from D0.
 *   rabi     the two-photon Rabi frequency Ω₁Ω₂/2Δ summed over the lines, in rad/s, negative for a net red detuning
 *   scatter  photons a second scattered while the light is at its peak
 *   near     the closest line, as [name, GHz away]
 */
function light(atom, { power, waist, laser, spin = "mean" }) {
  const intensity = (2e-3 * power) / (Math.PI * (1e-3 * waist) ** 2);
  const single = (GAMMA * GAMMA * intensity) / (2 * SATURATION); // Ω₁² of a line that had all of the strength
  let [rabi, scatter, near] = [0, 0, [null, Infinity]];
  atoms[atom].lines.forEach(([name, at, mean], i) => {
    const share = atom === "he4" ? spins[spin][i] : mean;
    const away = laser - at;
    if (share === 0) return;
    if (Math.abs(away) < Math.abs(near[1])) near = [name, away];
    const delta = 2 * Math.PI * 1e9 * (Math.abs(away) < 1e-6 ? 1e-6 : away);
    rabi += (share * single) / (2 * delta);
    scatter += (GAMMA * share * single) / (2 * delta * delta); // both beams together, far from saturation
  });
  return { intensity, rabi, scatter, near };
}
return { D0, GAMMA, atoms, spins, lattice, light };
})();

// demos/bragg.js
const m_demos_bragg_js = (() => {
// A Bragg pulse on a cloud of metastable helium, to work with rather than to watch: what a pulse does, and which pulse does the job.
// Every order of diffraction is kept, so short pulses that leak are right too. All of it is worked out when a setting changes; the
// clock only moves a line along the pulse.

const qm = m_js_qmkit_js;
const { D0, atoms, lattice, light } = m_demos_helium_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { SANS, disc, percent, pixels, polyline, signed } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;

const TAU = 2 * Math.PI;
const FWHM = { gaussian: 2 * Math.sqrt(2 * Math.LN2), sine: 0.5, square: 1 }; // of Ω(t), in units of the pulse's width
const TIMES = 120; // moments kept of the pulse
const VIEW = 0.7; // of a Gaussian pulse, the share that is worth showing. It is followed further than that
const MAP = { columns: 30, rows: 24, step: 0.2, finer: 4 };
const STRONGEST = 1000; // kHz, the most that Ω/2π can be here
const VELOCITIES = 101; // points of the curve against velocity, and more around a narrow resonance

/** Settings in the lab's units turned into the library's: ω_r for rates, 1/ω_r for times, ħk for momenta. */
function scales(p) {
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
function pulseOf(p, { duration = p.duration, rabi = null, step = 0.08 } = {}) {
  const s = scales(p);
  return qm.bragg.pulse({
    order: p.order, shape: p.shape, step,
    rabi: rabi === null ? Math.abs(s.rabi) / s.rate : rabi * s.perKHz, // a lattice of the other sign is the same one, half a period along
    width: (duration * s.perMicrosecond) / FWHM[p.shape],
  });
}
/** Velocities along the lattice in a cloud and their weights, close enough together for what a pulse of this length can tell apart. */
function classes(p, { fine = 3, wide = 4.5, fewest = 8 } = {}) {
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
function quick(pulse, list) {
  let sum = 0;
  outwards(pulse, list, (q, w) => {
    const go = pulse.transfer(q);
    sum += w * go;
    return go < 0.002;
  });
  return sum;
}
/** The share of the cloud that a pulse transfers. */
const transferred = (p, change) => mean(pulseOf(p, change), half(classes({ ...p, ...(change?.duration && { duration: change.duration }) })));

/** Rounds up to a scale's end that reads well. */
const nice = (v) => {
  const ten = 10 ** Math.floor(Math.log10(v));
  return [1, 1.5, 2, 3, 5, 7.5, 10].find((n) => n * ten >= v * (1 - 1e-9)) * ten;
};
const least = (v, places = 4) => +v.toPrecision(places);

// --- finding a pulse ---------------------------------------------------------------------------------------------------------------
/** The shares of the cloud transferred and left where they were. */
function outcome(pulse, list) {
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
function solve(p, goal = "mirror", { duration = p.duration, looks = 30, rounds = 12, most = STRONGEST } = {}) {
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
function bestMirror(p, { give = 0.005, from = 1, to = 100 } = {}) {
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
    this.shape = times.slice(0, -1).map((t) => pulse.rise(t));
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
    const key = JSON.stringify([p.atom, p.order, p.shape, p.detuning, p.spread, s.rate, long, strong]);
    if (this.map?.key === key) return;
    // Far along both scales the atoms swing faster than any such map can show, and every point is a lot of work: fewer do.
    const all = { ...p, duration: long };
    const last = pulseOf(all, { rabi: strong });
    const reach = Math.sqrt(last.rabi + p.order ** 2) + Math.abs(s.miss);
    const work = classes(all, sparse).length * (last.end - last.start) * (reach + 1) * (reach + 5); // about, for the corner that takes most
    const fewer = long * strong > 1e5 || work > 6e5 ? 3 : long * strong > 3e4 || work > 8e4 ? 2 : 1;
    const [columns, rows] = [MAP.columns / fewer, MAP.rows / fewer];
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
    this.weaker = quick(pulseOf(p, { rabi: 0.95 * this.kHz }), list);
    this.stronger = quick(pulseOf(p, { rabi: 1.05 * this.kHz }), list);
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

const it_ = define({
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
    rabi: range("Peak two-photon Rabi frequency Ω/2π", [0.5, STRONGEST, 0.1], 68.8, { text: (v) => `${near3(v)} kHz`, unit: "kHz", when: (p) => !byLaser(p), ...long }),
    power: range("Power in each beam", [0.01, 1000, 0.01], 10, { text: (v) => `${near3(v)} mW`, unit: "mW", when: byLaser, ...long }),
    waist: range("Beam radius at 1/e²", [0.05, 20, 0.01], 2, { text: (v) => `${near3(v)} mm`, unit: "mm", when: byLaser, ...long }),
    laser: range("Laser above the 2³S₁ → 2³P₀ line of helium-4", [-100, 60, 0.1], 2.3, { text: (v) => `${signed(v, 1)} GHz`, unit: "GHz", when: byLaser, ...typed }),
    spin: choice("Spin state and linear polarisation", [
      ["mean", "Mean of all"], ["zeroAlong", "m = 0, along B"], ["zeroAcross", "m = 0, across B"], ["oneAlong", "m = 1, along B"], ["oneAcross", "m = 1, across B"],
    ], "mean", { when: (p) => byLaser(p) && p.atom === "he4" }),
    detuning: range("Beams' difference frequency, off resonance", [-200, 200, 0.5], 0, { text: (v) => `${signed(v, 1)} kHz`, unit: "kHz", ...typed }),
    spread: range("Velocity spread of the cloud, rms", [0, 40, 0.1], 2, { text: (v) => `${near3(v)} mm/s`, unit: "mm/s", ...typed }),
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
      label: "On the left, the share of the cloud in each momentum state through the pulse. On the right, the share transferred for every duration and Rabi frequency, with a cross at the pulse in use.",
      hand: {
        scroll: true,
        down: (at, state, view) => pick(at, state, view),
        move: (at, state, view) => pick(at, state, view, true),
        key: (name, { params: p }, view) => {
          const by = { ArrowLeft: [0.98, 1], ArrowRight: [1.02, 1], ArrowDown: [1, 0.98], ArrowUp: [1, 1.02] }[name];
          if (!by) return false;
          view.set({ duration: least(p.duration * by[0]), ...(byLaser(p) ? { power: least(p.power * by[1]) } : { rabi: least(p.rabi * by[1]) }) });
        },
      },
    }),
    chart: canvas(chart, { label: "Share transferred against an atom's velocity along the lattice, over the spread of velocities in the cloud" }),
  },

  words: [
    STORY,
    "Two beams make a moving lattice of light. An atom takes n photons from one and gives n to the other, so its momentum changes by 2nħk, where k is the lattice's share of the light's wavenumber. Energy has to balance too, and a short pulse is loose about energy: it lets in more of the cloud, and more of the wrong orders.",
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
          ? `A mirror: almost every atom has changed its momentum by ${2 * p.order}ħk.`
        : Math.abs(go - stay) < 0.06
          ? "A beam splitter: each atom is left in both states at once, in equal parts."
        : "Neither a mirror nor a beam splitter yet. The atoms swing between the two states as the pulse goes on, and this one stops part of the way.",
      figure: [percent(go), `transferred by ${2 * p.order}ħk`],
      bar: { value: go, mark: null },
      key: "Share transferred against velocity along the lattice. Shaded: the velocities in the cloud.",
      rows: [
        ["Left where they were", percent(stay)],
        ["In other orders", percent(lost)],
        ["With 5% less or more light", `${percent(f.weaker)}, ${percent(f.stronger)}`],
        ["Range of velocities it turns over", accepts === null ? "wider than shown" : `${near3(accepts)} mm/s`],
        ["Phase between the ports, off 90° by", f.skew === null ? null : `${f.skew.toFixed(1)}°`],
        ["Rabi frequency Ω/2π", byLaser(p) ? `${f.over ? "over " : ""}${near3(f.kHz)} kHz${f.red ? ", red" : ""}` : null],
        ["Photons scattered by an atom", f.photons === null ? null : f.photons < 1e-4 ? "under 0.0001" : near3(f.photons)],
        [`The same light on ${other?.name ?? "the other isotope"}`, !other ? null : other.go === null ? `over ${STRONGEST} kHz, too strong for this page` : `${percent(other.go)}, at ${near3(other.kHz)} kHz`],
        ["Change of velocity", `${f.kick.toFixed(1)} mm/s`],
        ["Beams' difference, for atoms at rest", `${(4 * p.order * f.unit).toFixed(1)} kHz`],
        ["Recoil frequency ω_r/2π", `${f.unit.toFixed(2)} kHz`],
        ["Ω in units of ω_r", near3(f.strength)],
        ["Gaussian σ of Ω", f.sigma === null ? null : `${near3(f.sigma)} µs`],
      ],
    };
  },
  notes: [
    ["The model", "One atom in a lattice, in one dimension. In units of ħω_r, with ω_r = ħk²/2M, a state of momentum (m + q)ħk has energy (m + q)², and the light couples m to m ± 2 with strength Ω/2. The atom starts at m = −n and is wanted at m = +n. All orders that could matter are kept, and the equations are integrated through the pulse for every velocity in the cloud. For a mirror on ±nħk the two beams have the same frequency; to kick an atom that starts at rest they differ by 4nω_r."],
    ["Conventions", "Ω is the two-photon Rabi frequency Ω₁Ω₂/2Δ, so the lattice is ħΩ cos 2kz deep to either side, as in Müller, Chiow and Chu, Physical Review A 77, 023609 (2008). For the first order a long pulse is a mirror when ∫Ω dt = π. The duration is the full width at half maximum of Ω, which is also that of the light's intensity when both beams are switched together. k is the light's wavenumber times the sine of half the angle between the beams."],
    ["From laser to lattice", "The beams have equal power and are Gaussian, and the atom sits at their centre. Ω adds up over the 2³S₁ → 2³P lines of the isotope, each with its own strength and detuning; the frequencies are measured ones (arXiv:1201.1362). Helium-4 can be taken in one spin state, with light polarised along the magnetic field or across it. Helium-3 is in F = 3/2, averaged over its spin states (strengths from arXiv:physics/0203040)."],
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
  const light = theme.name === "light";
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
    width: map.width, height: map.height, at: [b.x0, b.y0, b.x1 - b.x0, b.y1 - b.y0], keep, key: `${map.key}${light}`,
    fill: (out) => {
      for (let r = 0, q = 0; r < map.height; r++) {
        for (let i = (map.height - 1 - r) * map.width, k = 0; k < map.width; k++, i++, q += 4) {
          const v = map.data[i];
          out[q] = out[q + 1] = out[q + 2] = light ? 255 - 0.8 * v : 12 + 0.95 * v;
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
return { default: it_, MAP, scales, pulseOf, classes, quick, transferred, outcome, solve, bestMirror, Bragged };
})();

// demos/carpet.js
const m_demos_carpet_js = (() => {
// A quantum carpet: a particle in a box, with position along one axis and time along the other.

const { choice, define, range } = m_demos_kit_define_js;
const { css, phaseColour } = m_demos_kit_colour_js;
const { SERIF, percent, pixels, polyline } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;
const { paint } = m_demos_kit_plain_js;
const { looks } = m_demos_kit_surface_js;
const { CARPET, CarpetRun } = m_demos_sim_js;
const { UNITS } = m_demos_tunnelling_js;

const GAIN = 0.38;
const FINE = 512; // pixels across the box; ψ is worked out at half as many places and is smooth between them
const MARKS = { 1: ["0", "¼ T", "½ T", "¾ T", "T"], 0.5: ["0", "⅛ T", "¼ T", "⅜ T", "½ T"], 0.125: ["0", "T/16", "⅛ T"] };
const flat = (p) => p.start === "flat";

const it_ = define({
  name: "carpet",
  title: "Quantum carpet",
  line: "A particle in a box spreads, splits into copies of itself and comes back whole.",
  thumb: { from: 0, to: 1, fade: 0 },
  shape: "weave",
  bare: true, // the picture fills its place to the edges, so its button goes with the figures
  params: {
    start: choice("Start as", [["packet", "A packet"], ["flat", "A flat wave"]], "packet"),
    window: choice("Show", [[1, "All of T"], [0.5, "Half"], [0.125, "An eighth"]], 1),
    colour: choice("Colour by", [["phase", "Phase"], ["density", "Density only"]], "phase", { look: true }),
    place: range("Starting place", [0.15, 0.85, 0.01], 0.3, { text: (v) => v.toFixed(2), off: flat }),
    width: range("Packet width", [0.015, 0.1, 0.005], 0.025, { text: (v) => v.toFixed(3), off: flat }),
    push: range("Push", [0, 20, 1], 0, { text: (v) => `${Math.round(v)} πħ/L`, off: flat }),
  },
  clock: { unit: "T, the revival period", rest: 0, pace: (p) => p.window / 28 },
  still: (p) => p.window / 4,
  scrub: { step: 0.0005, text: (t) => `${t.toFixed(3)} T` },
  simulate: (params) => new CarpetRun(params),
  readings: ({ back, levels }) => ({ back, levels }),
  pictures: { stage: canvas(draw, {
    label: "Space and time map of the wavefunction in a box, with the probability density at the chosen time beside it",
    touch: (x, y, state) => {
      const { map: [left, top, wide, tall], upright } = place(state);
      if (x < left || y < top || x > left + wide || y > top + tall) return null;
      return state.end * (upright ? (y - top) / tall : (x - left) / wide);
    },
  }) },
  words: [
    "A particle is released inside a box with hard walls. One axis is position and the other is time, so the whole history lies flat. The packet spreads, breaks into smaller copies of itself, and comes back whole.",
    "Energies in a box go as n², so every phase realigns after one revival period T. Halfway there, the packet stands mirrored on the other side.",
  ],
  tell: ({ back, levels }) => ({ figure: [percent(back), "overlap with the start"], rows: [["Energy levels in the sum", String(levels)]] }),
  notes: [
    UNITS,
    ["Method", "A sum of exact energy states, up to 100 of them, with the average energy's phase taken out. A flat start would need infinitely many, so its sharpest edges are rounded."],
  ],
});

/** Time runs across, or down where the picture is taller than wide. The density stands along the same edge as position. */
function place({ w, h }) {
  const upright = h > w;
  const gutter = Math.min(Math.max(16, 0.04 * w), 48);
  const inner = w - 2 * gutter;
  if (upright) return { upright, strip: [gutter, 0, inner - 34, 96], map: [gutter, 96, inner - 34, h - 96] };
  const strip = Math.max(Math.min(90, inner / 4), 0.15 * inner);
  return { upright, strip: [gutter, 0, strip, h - 30], map: [gutter + strip, 0, inner - strip, h - 30] };
}

/** The map's values at every pixel, with time along the longer side of the picture. */
function weave(map, upright) {
  const { columns, rows } = CARPET;
  const out = new Float32Array(2 * FINE * rows);
  const weights = Array.from({ length: FINE }, (_, i) => {
    const x = ((i + 0.5) * columns) / FINE - 0.5;
    const t = x - Math.floor(x);
    return [Math.floor(x) - 1, ((-0.5 * t + 1) * t - 0.5) * t, (1.5 * t - 2.5) * t * t + 1, ((-1.5 * t + 2) * t + 0.5) * t, (0.5 * t - 0.5) * t * t];
  });
  for (let r = 0; r < rows; r++) {
    for (let i = 0; i < FINE; i++) {
      const [first, ...four] = weights[i];
      let re = 0;
      let im = 0;
      for (let k = 0; k < 4; k++) {
        const q = 2 * (r * columns + Math.min(Math.max(first + k, 0), columns - 1));
        re += four[k] * map[q];
        im += four[k] * map[q + 1];
      }
      const to = 2 * (upright ? r * FINE + i : (FINE - 1 - i) * rows + r);
      out[to] = re;
      out[to + 1] = im;
    }
  }
  return out;
}

const names = new WeakMap(); // so that a map can be told from the next by a short key
let named = 0;
const nameOf = (map) => names.get(map) ?? (names.set(map, ++named), named);

function draw(c, state) {
  const { frame: { map, now, window }, params, t, theme, keep } = state;
  const { upright, strip, map: at } = place(state);
  const phase = params.colour === "phase";
  const [width, height] = upright ? [FINE, CARPET.rows] : [CARPET.rows, FINE];
  pixels(c, {
    width, height, at, keep: (keep.map ??= {}), key: [nameOf(map), upright, phase, theme.name].join(),
    fill: (out) => paint(weave(map, upright), out, { gain: GAIN, size: (v) => v, phase, look: looks[theme.name] }),
  });

  // |Ψ|² at the chosen time, along the same edge of the carpet that position runs along.
  const n = CARPET.now;
  const [long, deep] = upright ? [strip[2] / n, strip[3]] : [strip[3] / n, strip[2]];
  for (let i = 0; i < n; i++) {
    const [re, im] = [now[2 * i], now[2 * i + 1]];
    const reach = deep * (1 - Math.exp(-0.16 * (re * re + im * im))) * 0.97;
    c.fillStyle = phase ? css(phaseColour(re, im)) : theme.ink;
    if (upright) c.fillRect(strip[0] + i * long, strip[1] + deep - reach, long + 0.6, reach);
    else c.fillRect(strip[0] + deep - reach, strip[3] - (i + 1) * long, reach, long + 0.6);
  }
  const [x, y, wide, tall] = at;
  const share = Math.min(t / window, 1);
  const line = upright ? [[x, y + share * tall], [x + wide, y + share * tall]] : [[x + share * wide, y], [x + share * wide, y + tall]];
  polyline(c, line, theme.paper, 4);
  polyline(c, line, theme.strong, 2);

  c.font = `15px ${SERIF}`;
  c.fillStyle = theme.soft;
  c.textBaseline = "middle";
  const marks = MARKS[window] ?? ["0", `${window.toFixed(2)} T`];
  marks.forEach((text, i) => {
    const s = i / (marks.length - 1);
    const end = i === 0 ? "left" : i === marks.length - 1 ? "right" : "center";
    c.textAlign = upright ? "left" : end;
    if (upright) c.fillText(text, x + wide + 8, y + s * tall + { left: 8, right: -8, center: 0 }[end]);
    else c.fillText(text, x + s * wide, y + tall + 17);
  });
}
return { default: it_ };
})();

// demos/cat.js
const m_demos_cat_js = (() => {
// A cat state in phase space: its Wigner function as a surface that sinks below the floor where it is negative.

const { choice, define, range } = m_demos_kit_define_js;
const { percent, polyline } = m_demos_kit_draw_js;
const { canvas, surface } = m_demos_kit_pictures_js;
const { CAT, CatRun } = m_demos_sim_js;
const { ring } = m_demos_tunnelling_js;

const RELIEF = 4.2;
const turns = (v) => (v === Infinity ? "never" : `${v < 10 ? v.toFixed(2) : Math.round(v)} turns`);

const it_ = define({
  name: "cat",
  title: "A cat state fading",
  tab: "Cat state",
  line: "In two places at once, until a little lost energy makes it one or the other.",
  thumb: { from: 0, to: 5, seconds: 7 },
  params: {
    alpha: range("Distance between the two places", [0.8, 3, 0.1], 2.4, { text: (v) => `${(2 * Math.SQRT2 * v).toFixed(1)} x₀` }),
    loss: range("Energy lost each turn", [0, 30, 1], 4, { text: (v) => `${Math.round(v)}%` }),
    phase: choice("Phase between them", [[0, "0°"], [90, "90°"], [180, "180°"]], 0),
    watch: choice("Watch", [["still", "Standing still"], ["riding", "Riding along"]], "still"),
  },
  clock: { unit: "turns", end: CAT.turns, rest: 1.5, step: 0.125, pace: () => 1 / 6.5 },
  still: 0.12,
  scrub: { step: 0.005, text: (t) => `${t.toFixed(2)} turns` },
  simulate: (params) => new CatRun(params),
  readings: ({ coherence, energy, lowest, purity }) => ({ coherence, energy, lowest, purity }),
  pictures: {
    stage: surface(({ frame, params }) => {
      // The state goes round in a disc, so that is what has to fit.
      const edge = Math.SQRT2 * params.alpha + 2;
      return {
        field: frame,
        relief: RELIEF,
        gain: 4,
        corners: (up) => [...ring([0, 0], edge, 24).map((p) => [...p, 0]), [0, 0, RELIEF * up]],
        pins: [{ text: "x", at: [edge, 0, 0] }, { text: "p", at: [0, edge, 0] }],
      };
    }, {
      lines: 2,
      signed: true,
      above: true,
      home: () => ({ yaw: -0.5, pitch: 0.72, above: 0 }),
      label: "The Wigner function of a cat state over position and momentum: two hills, and between them ripples that dip below zero. Arrow keys turn the view.",
      flatLabel: "The Wigner function of a cat state over position and momentum, seen from above: two bright patches, and between them stripes of alternating sign.",
      flatNotice: "No WebGL 2 in this browser, so this is the view from above.",
    }),
    chart: canvas((c, { frame: { density }, theme, w, h }) => {
      const points = Array.from(density, (v, i) => [(i / (density.length - 1)) * w, h - 1 - (v / 1.16) * (h - 4)]);
      c.beginPath();
      c.moveTo(0, h);
      for (const [x, y] of points) c.lineTo(x, y);
      c.lineTo(w, h);
      c.fillStyle = theme.line;
      c.fill();
      polyline(c, points, theme.strong, 2);
    }, { label: "The probability density of position at this moment" }),
  },
  words: [
    "An oscillator is in two places at once. Its Wigner function is the nearest thing to a map of position and momentum together: two hills for the two places, and ripples between them that dip below zero, which no ordinary probability can do.",
    "Leaking a little energy hardly moves the hills, but it wipes out the ripples. The further apart the two places are, the faster they go. What is left is an ordinary either-or.",
  ],
  tell: ({ coherence, energy, lowest, halves }) => ({
    figure: [percent(coherence), "of the interference left"],
    key: "Where the oscillator would be found now: the map added up along p. It shows fringes each time the two hills line up.",
    rows: [
      ["Energy above the ground state left", percent(energy)],
      ["Half the interference is gone in", halves ? turns(halves.interference) : "never, with no loss"],
      ["Half the energy is gone in", halves ? turns(halves.energy) : "never, with no loss"],
      ["Lowest point, where −1 is the limit", lowest > -5e-4 ? "nowhere negative" : `−${Math.abs(lowest).toFixed(2)}`],
    ],
  }),
  notes: [
    ["The model", "A harmonic oscillator that loses quanta one at a time to surroundings at zero temperature, as light leaks from a cavity, solved in closed form. Other surroundings, warm ones for example, would wash the ripples out at other rates."],
    ["The picture", "Height is πħW. W is a real number, so its phase is 0 where it is positive and π where it is negative, and it takes those two colours."],
    ["Units", "Lengths are in x₀ = √(ħ/mω) and momenta in ħ/x₀, so the ground state is a round hill. Floor lines are 2 units apart. A turn is one period of the oscillator."],
  ],
});
return { default: it_ };
})();

// demos/kit/field.js
const m_demos_kit_field_js = (() => {
// A wave on a table seen from straight above, with the ground under it: hills and hollows of the potential as shaded relief, and ψ
// in colour on top. On a 2D canvas or in a still, so it needs no WebGL 2 and looks the same everywhere.

const { pixels } = m_demos_kit_draw_js;
const { HUES, hues, level } = m_demos_kit_plain_js;

/**
 * Where a table that spans `x0` to `x1` and `y0` to `y1` goes in the picture: as large as fits between the rows of buttons, with x
 * to the right, or up where the picture is taller than it is wide. `put(x, y)` is a place in the picture and `find(px, py)` the
 * place on the table under it.
 */
function lay({ x0, x1, y0, y1 }, { w, h, room = 0, head = 0 }, margin = 12) {
  const top = head ? head + 14 : margin;
  const free = [w - 2 * margin, h - top - (room ? room + 14 : margin)];
  const size = [x1 - x0, y1 - y0];
  const turned = free[1] > free[0];
  const k = turned ? Math.min(free[0] / size[1], free[1] / size[0]) : Math.min(free[0] / size[0], free[1] / size[1]);
  const [wide, tall] = turned ? [size[1] * k, size[0] * k] : [size[0] * k, size[1] * k];
  const [left, up] = [(w - wide) / 2, top + (free[1] - tall) / 2];
  return {
    k, turned, at: [left, up, wide, tall],
    put: (x, y) => (turned ? [left + (y1 - y) * k, up + (x1 - x) * k] : [left + (x - x0) * k, up + (y1 - y) * k]),
    find: (px, py) => (turned ? [x1 - (py - up) / k, y1 - (px - left) / k] : [x0 + (px - left) / k, y1 - (py - up) / k]),
    inside: (px, py) => px >= left && py >= up && px <= left + wide && py <= up + tall,
  };
}

/** One value halfway between each pair along both axes, by Catmull-Rom, so that a wave of five points a turn stays round. */
function finer(a, stride, offset, { ny }, { i0, i1, j0, j1 }, keep) {
  const [ni, nj] = [i1 - i0, j1 - j0];
  const [W, H] = [2 * ni - 1, 2 * nj - 1];
  const out = keep?.length === W * H ? keep : new Float32Array(W * H);
  for (let i = 0; i < ni; i++) {
    for (let j = 0, q = (i + i0) * ny + j0, p = 2 * i * H; j < nj; j++, q++, p += 2) {
      const v = a[stride * q + offset];
      out[p] = v;
      if (j === nj - 1) continue;
      const next = a[stride * (q + 1) + offset];
      const [before, after] = [j ? a[stride * (q - 1) + offset] : v, j < nj - 2 ? a[stride * (q + 2) + offset] : next];
      out[p + 1] = 0.5625 * (v + next) - 0.0625 * (before + after);
    }
  }
  for (let i = 0; i < ni - 1; i++) {
    const [b, c] = [2 * i * H, 2 * (i + 1) * H];
    const [a_, d] = [i ? b - 2 * H : b, i < ni - 2 ? c + 2 * H : c];
    for (let j = 0, p = b + H; j < H; j++, p++) out[p] = 0.5625 * (out[b + j] + out[c + j]) - 0.0625 * (out[a_ + j] + out[d + j]);
  }
  return out;
}

/** How light the bare ground is: grey, lit from the upper left of the picture, so that hills stand up and hollows sink. */
function relief(V, grid, crop, turned, tallest) {
  const h = finer(V, 1, 0, grid, crop);
  const H = 2 * (crop.j1 - crop.j0) - 1;
  const W = h.length / H;
  const out = new Float32Array(h.length);
  const f = (v) => Math.sign(v) * (1 - Math.exp((-2.2 * Math.abs(v)) / tallest));
  for (let q = 0; q < h.length; q++) h[q] = f(h[q]);
  const [lx, ly] = turned ? [0.7, 0.7] : [-0.7, 0.7]; // towards the lamp, in the table's own directions
  for (let i = 0, q = 0; i < W; i++) {
    for (let j = 0; j < H; j++, q++) {
      const v = h[q];
      const sx = h[i < W - 1 ? q + H : q] - h[i ? q - H : q];
      const sy = h[j < H - 1 ? q + 1 : q] - h[j ? q - 1 : q];
      const slope = -(sx * lx + sy * ly);
      const flat = v > 0 ? 0.13 * v : 0.012 * v;
      out[q] = Math.max(flat + 0.42 * Math.max(slope, 0) - 0.1 * Math.max(-slope, 0) + 0.05 * Math.hypot(sx, sy), 0);
    }
  }
  return out;
}

/**
 * Draws `data` (re, im pairs on `grid`) over the ground `V` at the place `on`, which `lay` made. `crop` is the part of the grid that
 * shows, as { i0, i1, j0, j1 }; `tallest` the height of ground that counts as high; `version` goes with what is in V.
 */
function table(c, { grid, data, V, version, crop, on, theme, keep, gain = 3, tallest = 20 }) {
  const { turned } = on;
  const [W, H] = [2 * (crop.i1 - crop.i0) - 1, 2 * (crop.j1 - crop.j0) - 1];
  const key = `${version} ${turned} ${tallest}`;
  if (keep.ground !== key) {
    keep.ground = key;
    keep.shade = relief(V, grid, crop, turned, tallest);
  }
  keep.re = finer(data, 2, 0, grid, crop, keep.re);
  keep.im = finer(data, 2, 1, grid, crop, keep.im);
  const { re, im, shade } = keep;
  const light = theme.name === "light";
  const turn = HUES / (2 * Math.PI);
  const strength = light ? 0.88 : 1;
  const bright = gain * (light ? 1.6 : 1);
  const [width, height] = turned ? [H, W] : [W, H];
  pixels(c, {
    width, height, at: on.at, keep: (keep.sheet ??= {}),
    fill: (out) => {
      for (let i = 0, q = 0; i < W; i++) {
        for (let j = 0; j < H; j++, q++) {
          const p = 4 * (turned ? (W - 1 - i) * width + (H - 1 - j) : (H - 1 - j) * width + i);
          const [a, b] = [re[q], im[q]];
          const shown = 1 - Math.exp(-bright * Math.sqrt(a * a + b * b));
          const hue = 3 * ((Math.round(Math.atan2(b, a) * turn) + HUES) % HUES);
          const ground = light ? Math.max(1 - 1.5 * shade[q], 0) : shade[q];
          const rest = (1 - shown) * ground;
          out[p] = level(rest + hues[hue] * strength * shown);
          out[p + 1] = level(rest + hues[hue + 1] * strength * shown);
          out[p + 2] = level(rest + hues[hue + 2] * strength * shown);
          out[p + 3] = 255;
        }
      }
    },
  });
}
return { lay, table };
})();

// demos/sandbox.js
const m_demos_sandbox_js = (() => {
// A table to play on: paint hills and hollows, throw waves at them, and look for the particle.

const { STORY, choice, define, range } = m_demos_kit_define_js;
const { disc, percent, polyline } = m_demos_kit_draw_js;
const { lay, table: drawTable } = m_demos_kit_field_js;
const { canvas } = m_demos_kit_pictures_js;
const { Table, count, soft, toSegment } = m_demos_table_js;

const SANDBOX = { n: [256, 128], length: [57.6, 32], edge: 3.6, dt: 0.02, fastest: 5, pull: 0.45, still: 0.6, look: 1.3, blur: 0.6, undo: 40 };
const HARD = 40; // walls nothing here gets over

const { cos, sin, PI, hypot, abs } = Math;
/** What the table starts with: its ground, and the wave that is thrown at it. */
const SCENES = {
  pinball: {
    words: "Pinball",
    ground: (x, y, over) => {
      let v = 0;
      for (let i = -2; i <= 2; i++) for (let j = -2; j <= 2; j++) v = Math.max(v, HARD * soft(hypot(x - 2 - 5.2 * i, y - 4.8 * (j + (i & 1) / 2)) - 1.1, over));
      return v;
    },
    packet: { x: -17, y: 0.6, kx: 3.2, ky: 0.35, sigma: 1.7 },
  },
  empty: { words: "Empty", ground: () => 0, packet: { x: -14, y: 0, kx: 2.5, ky: 0, sigma: 1.5 } },
  slits: {
    words: "Two slits",
    ground: (x, y, over) => HARD * soft(abs(x + 3) - 0.45, over) * (1 - soft(abs(abs(y) - 2.6) - 0.75, over)),
    packet: { x: -14, y: 0, kx: 3.8, ky: 0, sigma: 2.4 },
  },
  wall: {
    words: "Thin wall",
    ground: (x, y, over) => 7.5 * soft(abs(x) - 0.4, over),
    packet: { x: -13, y: 0, kx: 3.4, ky: 0, sigma: 2 },
  },
  ring: {
    words: "Ring",
    ground: (x, y, over) => HARD * soft(abs(hypot(x, y) - 10) - 0.6, over),
    packet: { x: -4.5, y: 0, kx: 0, ky: 2.4, sigma: 1.2 },
  },
  stadium: {
    words: "Stadium",
    ground: (x, y, over) => HARD * soft(abs(toSegment(x, y, [-8, 0], [8, 0]) - 9.5) - 0.6, over),
    packet: { x: -8, y: 2, kx: 3, ky: 1.6, sigma: 1.2 },
  },
  bowl: {
    words: "Round bowl", // V = ω²r²/2, in which this very width neither spreads nor shrinks
    omega: 0.35,
    ground: (x, y) => Math.min(0.5 * 0.35 ** 2 * (x * x + y * y), 22),
    packet: { x: -8, y: 0, kx: 0, ky: 1.6, sigma: Math.sqrt(1 / (2 * 0.35)) },
  },
};

const TOOLS = [["throw", "Throw"], ["wall", "Hill"], ["well", "Hollow"], ["erase", "Flatten"], ["look", "Look"]];
const paints = (tool) => tool === "wall" || tool === "well" || tool === "erase";

/** The table with its clock, what happened last on it, and what can be undone. */
class SandboxRun {
  t = 0;
  constructor(params, { random }) {
    this.random = random;
    this.params = params;
    this.table = new Table(SANDBOX);
    this.steps = 0;
    this.past = [];
    const { ground, packet } = SCENES[params.scene];
    const over = 0.35 * this.table.grid.dx;
    this.table.shape((x, y) => ground(x, y, over));
    this.put(packet, "scene");
  }
  set(params, changed) {
    this.params = params;
    return !changed.includes("scene");
  }
  advance(by) {
    this.t += by;
    const to = count(this.t, this.table.dt);
    this.table.advance(to - this.steps);
    this.steps = to;
  }
  put(packet, by = "hand") {
    const add = by === "hand" && this.params.join === "add";
    this.table.throwIn(packet, { add });
    const { kx, ky, sigma } = packet;
    this.thrown = { energy: (kx * kx + ky * ky) / 2 + 1 / (4 * sigma * sigma) };
    this.event = { kind: by === "scene" ? "start" : this.table.waves > 1 ? "joined" : "thrown", waves: this.table.waves };
  }
  // --- what a hand can do ---
  /** Before a stroke: from here on is one thing to undo. */
  mark() {
    this.past.push(Float32Array.from(this.table.V));
    if (this.past.length > SANDBOX.undo) this.past.shift();
  }
  paint(tool, from, to) {
    const { strength, brush } = this.params;
    this.table.stroke({ from, to, radius: brush / 2, height: { wall: strength, well: -strength, erase: 0 }[tool] });
  }
  undo() {
    if (!this.past.length) return;
    this.table.V.set(this.past.pop());
    this.table.changed();
  }
  lookAt(x, y) {
    if (!this.table.waves) return;
    const { yes, chance } = this.table.lookAt(x, y, SANDBOX.look, this.random);
    this.event = { kind: yes ? "here" : "not", x, y, chance, at: this.t };
  }
  find() {
    if (!this.table.waves) return;
    const { lost } = this.table;
    const at = this.table.find(SANDBOX.blur, this.random);
    this.event = at ? { kind: "found", ...at, chance: 1 - lost, at: this.t } : { kind: "gone", chance: lost };
  }
  clear() {
    this.table.empty();
    this.event = { kind: "cleared" };
  }
  frame() {
    const { table } = this;
    const { grid: { x, y, nx, ny, dx, dy }, crop, extent, version, lost, waves, V } = table;
    const data = table.texture();
    let peak = 0;
    for (let q = 0; q < data.length; q += 2) peak = Math.max(peak, data[q] * data[q] + data[q + 1] * data[q + 1]);
    return {
      grid: { x, y, nx, ny, dx, dy }, crop, extent, data, V: Float32Array.from(V), version,
      peak: Math.sqrt(peak), on: waves ? 1 - lost : 0, waves, event: this.event, energy: this.thrown.energy, undo: this.past.length, spare: [data],
    };
  }
}

// --- hands ---------------------------------------------------------------------------------------------------------------------------
const layout = (frame, state) => lay(frame.extent, state);
const clampTo = ({ x0, x1, y0, y1 }, [x, y]) => [Math.min(Math.max(x, x0), x1), Math.min(Math.max(y, y0), y1)];
/** The packet that a pull from `from` to `to` throws: a short one leaves it standing still. */
function pulled({ from, to }, width) {
  const [dx, dy] = [to[0] - from[0], to[1] - from[1]];
  const long = hypot(dx, dy);
  const k = long < SANDBOX.still ? 0 : Math.min(SANDBOX.pull * long, SANDBOX.fastest);
  return { x: from[0], y: from[1], kx: (k * dx) / (long || 1), ky: (k * dy) / (long || 1), sigma: width };
}
const hand = {
  down(p, state, view) {
    const { frame, params: { tool }, keep } = state;
    const on = layout(frame, state);
    if (!on.inside(p.x, p.y)) return false;
    const at = on.find(p.x, p.y);
    if (tool === "look") {
      keep.cursor = p.touch ? null : at;
      view.act("lookAt", ...at);
    } else if (paints(tool)) {
      view.act("mark");
      view.act("paint", tool, at, at);
      keep.draft = { tool, last: at };
      keep.cursor = at;
    } else keep.draft = { tool, from: at, to: at };
    return true;
  },
  move(p, state, view) {
    const { frame, keep } = state;
    const at = clampTo(frame.extent, layout(frame, state).find(p.x, p.y));
    const { draft } = keep;
    if (!draft) return true;
    if (draft.tool === "throw") draft.to = at;
    else {
      view.act("paint", draft.tool, draft.last, at);
      draft.last = keep.cursor = at;
    }
    return true;
  },
  up(p, { params, keep }, view) {
    const { draft } = keep;
    keep.draft = null;
    if (p?.touch) keep.cursor = null;
    if (draft?.tool === "throw") view.act("put", pulled(draft, params.width));
    return true;
  },
  cancel(p, { keep }) {
    keep.draft = null;
    keep.cursor = null;
    return true;
  },
  over(p, state) {
    const on = layout(state.frame, state);
    state.keep.cursor = on.inside(p.x, p.y) ? on.find(p.x, p.y) : null;
    return true;
  },
  leave(p, { keep }) {
    keep.cursor = null;
    keep.draft = null;
    return true;
  },
  /** The arrow keys move the pointer, and Enter or the space bar puts it down and lifts it. */
  key(key, state, view) {
    const { frame, keep } = state;
    const on = layout(frame, state);
    const step = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1] }[key];
    const spot = (at) => ({ x: on.put(...at)[0], y: on.put(...at)[1], touch: false });
    keep.cursor ??= [0, 0];
    if (step) {
      const [a, b] = on.turned ? [step[1], -step[0]] : step;
      const { from, to } = keep.draft ?? {};
      const at = clampTo(frame.extent, [(to ?? keep.cursor)[0] + 0.8 * a, (to ?? keep.cursor)[1] + 0.8 * b]);
      if (!from) keep.cursor = at;
      if (keep.draft) this.move(spot(at), state, view);
      return true;
    }
    if (key === "Escape" && keep.draft) {
      keep.draft = null;
      return true;
    }
    if (key !== "Enter" && key !== " ") return false;
    if (keep.draft) return this.up(null, state, view);
    return this.down(spot(keep.cursor), state, view);
  },
};

// --- the picture ----------------------------------------------------------------------------------------------------------------------
function draw(c, state) {
  const { frame, params, theme, keep, t } = state;
  const on = layout(frame, state);
  // A wave that has spread out all over the table is faint, so the picture opens up a little, as an eye does.
  const gain = 9 * Math.min(Math.max(0.16 / Math.max(frame.peak, 1e-3), 0.6), 2.4);
  drawTable(c, { ...frame, on, theme, keep, gain, tallest: 22 });
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.strokeRect(...on.at);

  const { event } = frame;
  if (event.at !== undefined && t - event.at < 1.6) {
    const [x, y] = on.put(event.x, event.y);
    const r = (event.kind === "found" ? 1 + 2 * (t - event.at) : SANDBOX.look) * on.k;
    const line = theme.veil(Math.max(0.95 - 0.6 * (t - event.at), 0));
    c.setLineDash(event.kind === "not" ? [5, 5] : []);
    disc(c, x, y, r, null, line, 2);
    c.setLineDash([]);
    const words = { here: "Here", not: "Not here", found: "Found" }[event.kind];
    label(c, on, theme, words, x, y - r - 8);
  }
  const { draft, cursor } = keep;
  if (draft?.tool === "throw") aim(c, on, theme, draft, params.width);
  else if (cursor) {
    const [x, y] = on.put(...cursor);
    const r = { throw: params.width, look: SANDBOX.look }[params.tool] ?? params.brush / 2;
    c.setLineDash(paints(params.tool) ? [] : [4, 4]);
    disc(c, x, y, r * on.k, null, theme.veil(0.75), 1.25);
    c.setLineDash([]);
  }
}
/** Words centred on a place, kept inside the table. */
function label(c, on, theme, words, x, y) {
  const [left, top, wide] = on.at;
  c.fillStyle = theme.ink;
  c.textAlign = "center";
  c.fillText(words, Math.min(Math.max(x, left + 34), left + wide - 34), Math.max(y, top + 15));
}
/** The wave that is about to be thrown: its width, its way and its energy. */
function aim(c, on, theme, draft, width) {
  const packet = pulled(draft, width);
  const [x, y] = on.put(packet.x, packet.y);
  disc(c, x, y, width * on.k, theme.veil(0.12), theme.veil(0.9), 1.5);
  const k = hypot(packet.kx, packet.ky);
  if (!k) return;
  const reach = k / SANDBOX.pull;
  const [u, v] = on.put(packet.x + (packet.kx / k) * reach, packet.y + (packet.ky / k) * reach);
  polyline(c, [[x, y], [u, v]], theme.strong, 2);
  const a = Math.atan2(v - y, u - x);
  polyline(c, [2.6, -2.6].map((s) => [u + 11 * cos(a + s), v + 11 * sin(a + s)]).toSpliced(1, 0, [u, v]), theme.strong, 2);
  label(c, on, theme, `energy ${(k * k / 2 + 1 / (4 * width * width)).toFixed(1)}`, u, v - 12);
}

const one = (v) => v.toFixed(1);
const it_ = define({
  name: "sandbox",
  title: "Wavefunction sandbox",
  tab: "Sandbox",
  shape: "full",
  kind: "games",
  line: "Paint hills and hollows, throw waves at them, and look for the particle.",
  thumb: { from: 0, to: 14, seconds: 6, width: 520 },
  modes: "tool",
  params: {
    tool: choice("What a press on the table does", TOOLS, "throw", { look: true }),
    scene: choice("Start from", Object.entries(SCENES).map(([name, { words }]) => [name, words]), "pinball"),
    strength: range("Height of a hill, depth of a hollow", [1, 40, 0.5], 12, { text: one }),
    brush: range("Brush", [0.6, 5, 0.1], 1.4, { text: one }),
    width: range("Width of a thrown wave", [0.7, 3, 0.1], 1.5, { text: one }),
    join: choice("Another throw", [["add", "Joins the wave"], ["replace", "Starts over"]], "add"),
  },
  clock: { unit: "ħ/E", step: 0.25, most: 0.12, pace: () => 2.6 },
  still: 5,
  heavy: true,
  simulate: (params, { random }) => new SandboxRun(params, { random }),
  readings: ({ on, waves, energy }) => ({ on, waves, energy }),
  again: { label: "Clear the wave", act: "clear", play: false },
  buttons: [
    { label: "Find it", act: "find", main: true, off: ({ on }) => on === 0 },
    { label: "Undo", act: "undo", off: ({ undo }) => undo === 0 },
  ],
  pictures: {
    stage: canvas(draw, {
      hand,
      label: "A table seen from above, with a wave on it. Hills and hollows are shaded in grey. Drag to throw a wave or to paint. With the keyboard, the arrow keys move the pointer and Enter puts it down and lifts it.",
    }),
  },
  words: [
    "Drag on the table to throw a wave: press where it starts, pull the way it should go, and let go. The longer the pull, the faster. Pick Hill or Hollow to paint what stands in its way, even while it moves.",
    STORY,
  ],
  tell: ({ on, waves, event, energy }, { strength, tool }) => ({
    story: {
      start: "There is one particle on this table, and the wave is all the places where it might be.",
      thrown: "One particle, thrown once. It goes round both sides of whatever you put in its way.",
      joined: `Still one particle, now thrown in ${waves === 2 ? "two" : waves} ways at once. Where the waves meet, they interfere.`,
      here: `It was there. The chance of that was ${percent(event.chance ?? 0)}, and now the whole wave is where you looked. Pinned down that tightly, it spreads out fast.`,
      not: `Not there. The chance of finding it was ${percent(event.chance ?? 0)}. Even so the look left a hole in the wave, although nothing was touched.`,
      found: "Found. Of all the places on the table it turned up at one, picked by chance with weight |ψ|², and the rest of the wave is gone.",
      gone: `It had already left the table. The chance of that was ${percent(event.chance ?? 0)}.`,
      cleared: "The table is clear. Throw something in.",
    }[event.kind],
    figure: [waves ? percent(on) : "–", "chance that it is still on the table"],
    bar: { value: on, mark: null },
    rows: [
      ["Energy of the last throw", one(energy)],
      ["Hills you paint", tool === "erase" ? "flattened" : `${one(strength)}, ${energy < strength ? "higher than it can climb" : "low enough to climb"}`],
      ["Left over the edges", waves ? percent(1 - on) : "–"],
    ],
  }),
  notes: [
    ["What is computed", "The time-dependent Schrödinger equation in two dimensions, by split-step Fourier evolution on 32,768 points, with ħ and the mass set to 1. Hills and hollows are its potential, and painting changes that at once. The edges absorb, as if the table went on for ever."],
    ["Look and Find it", "Look asks one question: is the particle in this soft spot? Yes keeps the part of the wave inside it, and no keeps the rest. Find it asks where the particle is, to within 0.6 units, and takes the answer from |ψ|². Both change the wave exactly as the rules of measurement say."],
    ["Several throws", "A second throw does not add a second particle. It adds another way for the same particle to have been thrown, and all chances are scaled to add up to 1 again. In a lab that would take a beam splitter before the table."],
    ["Colour and shade", "Colour is the phase of ψ. Brightness follows |ψ|, and opens up a little as the wave thins out. Grey is the ground, lit from the upper left, on a scale that flattens the highest hills."],
  ],
});
return { default: it_, SANDBOX, SCENES, SandboxRun, clampTo, pulled, label, aim };
})();

// demos/catch.js
const m_demos_catch_js = (() => {
// Catch the electron: a wave crosses the table and spreads as it goes, and a round trap follows your pointer. Get it round the wave,
// slow it down, squeeze as tightly as you dare, and see whether the electron is in there when the time is up.

const { STORY, define, range } = m_demos_kit_define_js;
const { disc, percent, polyline } = m_demos_kit_draw_js;
const { lay, table: drawTable } = m_demos_kit_field_js;
const { canvas } = m_demos_kit_pictures_js;
const { clampTo, label } = m_demos_sandbox_js;
const { Table, count } = m_demos_table_js;

const { cos, exp, hypot, max, min, round, sin } = Math;
const CHASE = {
  n: [256, 128], length: [57.6, 32], edge: 3.6, dt: 0.02, chunk: 4,
  wide: 3, narrow: 0.35, squeeze: 0.28, open: 0.8, follow: 3, fastest: 6, // the trap's size, how fast it changes, and how it moves
  time: 26, pace: 2.6, rounds: 5, sigma: 1.5,
};
const REST = 2.2;

/** A trap of this size, held still, whose ground state has just this much energy above its floor, in the middle of the well. */
const jitter = (depth, size) => Math.sqrt(depth) / size;
/** What a catch is worth: ten for a trap of width 1, and more the tighter it is. */
const worth = (size) => max(1, round(10 / (size * size)));

class Chase {
  t = 0;
  constructor(params, { random }) {
    Object.assign(this, { random, params, table: new Table(CHASE), show: true, rounds: [] });
    this.#start();
  }
  /** Sends in an electron. */
  #start() {
    const { random, show } = this;
    const speed = show ? 2 : 1.7 + 0.9 * random();
    const y = show ? -5 : 14 * random() - 7;
    const turn = show ? 0.3 : (-0.5 * y) / 7 + 0.3 * (random() - 0.5);
    this.electron = { x: -21, y, vx: speed * cos(turn), vy: speed * sin(turn) };
    this.table.throwIn({ x: -21, y, kx: this.electron.vx, ky: this.electron.vy, sigma: CHASE.sigma });
    this.trap = show ? { x: -21, y } : { ...(this.target ?? { x: 0, y: 0 }) };
    Object.assign(this, { target: this.target ?? { x: 0, y: 0 }, size: CHASE.wide, held: false, phase: "run", since: 0, steps: 0, curve: [], result: null });
    this.#dig();
  }
  #dig() {
    const { trap: { x, y }, size, table, params: { depth } } = this;
    const key = [x, y, size, depth].join();
    if (key === this.dug) return; // it stands still
    this.dug = key;
    table.shape((a, b) => {
      const d = ((a - x) ** 2 + (b - y) ** 2) / (2 * size * size);
      return d < 20 ? -depth * exp(-d) : 0;
    });
  }
  /** What the show does: it runs along with the electron, brings it to a stop and squeezes until it bursts out. */
  #demonstrate(now) {
    const { x, y, vx, vy } = this.electron;
    const [run, brake] = [6, 7];
    const s = min(max((now - run) / brake, 0), 1);
    const far = now < run ? now : run + brake * (s - (s * s) / 2);
    this.target = { x: x + vx * far, y: y + vy * far };
    this.held = now > run + brake;
  }
  #chunk() {
    const { dt, chunk, wide, narrow, squeeze, open, follow, fastest } = CHASE;
    const h = dt * chunk;
    const { trap } = this;
    if (this.show) this.#demonstrate(this.steps * dt);
    const [dx, dy] = [this.target.x - trap.x, this.target.y - trap.y];
    const k = min(1 - exp(-follow * h), (fastest * h) / (hypot(dx, dy) || 1));
    this.trap = this.show ? { ...this.target } : { x: trap.x + k * dx, y: trap.y + k * dy };
    this.size = min(max(this.size * exp((this.held ? -squeeze : open) * h), narrow), wide);
    this.#dig();
    this.table.advance(chunk);
    this.steps += chunk;
    if (this.steps % (5 * chunk) === 0) this.curve.push([this.inside(), this.size]);
  }
  /** The chance that the electron is in the trap: within twice its width. */
  inside() {
    const { trap: { x, y }, size, table: { grid, psi: { re, im } } } = this;
    let s = 0;
    for (let i = 0, q = 0; i < grid.nx; i++) {
      for (let j = 0; j < grid.ny; j++, q++) if (hypot(grid.x[i] - x, grid.y[j] - y) < 2 * size) s += re[q] * re[q] + im[q] * im[q];
    }
    return s * grid.dA;
  }
  #whistle() {
    const chance = this.inside();
    const caught = this.random() < chance;
    this.result = { caught, chance, size: this.size, points: caught ? worth(this.size) : 0 };
    if (!this.show) this.rounds = [...this.rounds, this.result.points];
    this.phase = "over";
    this.since = 0;
  }
  advance(by) {
    this.t += by;
    for (let left = by; left > 1e-9;) {
      if (this.phase === "over" && !this.show) return;
      const whole = this.phase === "run" ? CHASE.time / CHASE.pace : REST;
      const go = min(left, whole - this.since);
      this.since += go;
      left -= go;
      if (this.phase === "run") {
        const to = count(this.since * CHASE.pace, CHASE.dt * CHASE.chunk);
        while (this.steps / CHASE.chunk < to) this.#chunk();
      }
      if (this.since < whole - 1e-9) continue;
      if (this.phase === "run") this.#whistle();
      else this.#start();
    }
  }
  // --- what a hand can do ---
  /** Moves the pointer that the trap follows. */
  aim(x, y) {
    if (!this.show) this.target = { x, y };
    else this.waiting = { x, y };
  }
  /** Starts the game, or its next electron. */
  next() {
    if (!this.show && this.phase === "run") return;
    if (this.show || this.rounds.length === CHASE.rounds) this.rounds = [];
    if (this.show) this.target = this.waiting ?? { x: 0, y: 0 };
    this.show = false;
    this.#start();
  }
  squeeze(on) {
    if (!this.show) this.held = on;
  }
  anew() {
    this.show = false;
    this.rounds = [];
    this.#start();
  }
  set(params) {
    this.params = params;
    if (this.phase === "run") this.#dig();
    return true;
  }
  frame() {
    const { table, trap, size, held, show, phase, since, rounds, result, curve, params: { depth } } = this;
    const { grid: { x, y, nx, ny, dx, dy }, crop, extent, version, V } = table;
    const data = table.texture();
    let peak = 0;
    for (let q = 0; q < data.length; q += 2) peak = max(peak, data[q] ** 2 + data[q + 1] ** 2);
    return {
      grid: { x, y, nx, ny, dx, dy }, crop, extent, data, V: Float32Array.from(V), version, peak: Math.sqrt(peak),
      trap: { ...trap, size }, held, show, phase, since, left: phase === "run" ? max(CHASE.time / CHASE.pace - since, 0) : 0,
      rounds, result, curve: curve.slice(), inside: phase === "run" ? this.inside() : result.chance, jitter: jitter(depth, size), spare: [data],
    };
  }
}

// --- hands and picture ----------------------------------------------------------------------------------------------------------------
const hand = {
  cursor: "none",
  down(p, state, view) {
    const { frame } = state;
    const on = lay(frame.extent, state);
    if (!on.inside(p.x, p.y)) return false;
    view.act("aim", ...on.find(p.x, p.y));
    if (frame.show || frame.phase !== "run") {
      view.act("next");
      view.play();
    } else if (!p.touch) view.act("squeeze", true); // a finger only leads, and the button squeezes
    return true;
  },
  move(p, state, view) {
    view.act("aim", ...clampTo(state.frame.extent, lay(state.frame.extent, state).find(p.x, p.y)));
    return true;
  },
  over(p, state, view) {
    state.keep.cursor = state.frame.show || state.frame.phase !== "run" ? [p.x, p.y] : null;
    return this.move(p, state, view);
  },
  up(p, state, view) {
    if (!p?.touch) view.act("squeeze", false);
    return true;
  },
  cancel(p, state, view) {
    view.act("squeeze", false);
    return true;
  },
  leave(p, { keep }) {
    keep.cursor = null;
    return true;
  },
  /** Arrow keys lead the trap, the space bar squeezes until it is pressed again, and Enter sends the next electron. */
  key(key, state, view) {
    const { frame } = state;
    const step = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1] }[key];
    if (key === "Enter" || (key === " " && (frame.show || frame.phase !== "run"))) {
      view.act("next");
      view.play();
    } else if (key === " ") view.act("squeeze", !frame.held);
    else if (step) {
      const [a, b] = lay(frame.extent, state).turned ? [step[1], -step[0]] : step;
      view.act("aim", ...clampTo(frame.extent, [frame.trap.x + 3.2 * a, frame.trap.y + 3.2 * b]));
    } else return false;
    return true;
  },
};

function draw(c, state) {
  const { frame, theme, keep } = state;
  const { trap, held, phase, result, since, left, inside, show } = frame;
  const on = lay(frame.extent, state);
  drawTable(c, { ...frame, on, theme, keep, gain: 9 * (phase === "over" ? 0.45 : 1) * min(max(0.16 / max(frame.peak, 1e-3), 0.6), 2.4), tallest: 7 });
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.strokeRect(...on.at);
  const [x, y] = on.put(trap.x, trap.y);
  const r = 2 * trap.size * on.k;
  disc(c, x, y, r, null, theme.strong, held ? 3 : 1.75);
  if (phase === "run") {
    label(c, on, theme, percent(inside), x, y - r - 9);
    // The time that is left, along the top edge.
    const [x0, y0, wide] = on.at;
    c.fillStyle = theme.veil(0.75);
    c.fillRect(x0, y0, wide * (left / (CHASE.time / CHASE.pace)), 3);
  } else {
    disc(c, x, y, r * (1 + 1.2 * min(since, 1)), null, theme.veil(result.caught ? max(1 - since, 0) : 0), 3);
    label(c, on, theme, result.caught ? (show ? "Caught" : `Caught, ${result.points} points`) : "It got away", x, y - r - 9);
  }
  if (keep.cursor) disc(c, ...keep.cursor, 4, theme.veil(0.9));
}

/** How the chance and the size of the trap have run. */
function chart(c, { frame: { curve }, theme, w, h }) {
  const n = CHASE.time / CHASE.dt / CHASE.chunk / 5;
  const x = (i) => ((i + 1) / n) * w;
  polyline(c, [[0, h - 1], [w, h - 1]], theme.rule, 1);
  polyline(c, [[0, 3], [w, 3]], theme.line, 1, [3, 4]);
  if (curve.length < 2) return;
  polyline(c, curve.map(([, s], i) => [x(i), h - 1 - (s / CHASE.wide) * (h - 4)]), theme.soft, 2, [5, 5]);
  polyline(c, curve.map(([p], i) => [x(i), h - 1 - p * (h - 4)]), theme.strong, 2);
}

const one = (v) => v.toFixed(1);
const it_ = define({
  name: "catch",
  title: "Catch the electron",
  shape: "full",
  kind: "games",
  line: "Lead a trap to a passing electron and squeeze. Too hard, and it bursts out.",
  thumb: { from: 0, to: 10, seconds: 7, width: 520, hold: 0.6 },
  params: {
    depth: range("Depth of the trap", [1.5, 10, 0.5], 5, { text: one }),
  },
  clock: { unit: "s", step: 0.25, most: 0.1, pace: () => 1 },
  still: 4.4,
  heavy: true,
  simulate: (params, { random }) => new Chase(params, { random }),
  readings: ({ inside, trap, rounds }) => ({ inside, size: trap.size, points: rounds.reduce((s, v) => s + v, 0), rounds: rounds.length }),
  again: { label: "New game", act: "anew" },
  buttons: [{ label: "Hold: squeeze", hold: ["squeeze", true], release: ["squeeze", false] }],
  pictures: {
    stage: canvas(draw, {
      hand,
      label: "A table seen from above. A wave, the electron, crosses it, and a round trap follows your pointer. Press to start, and press again to squeeze. With the keyboard, arrow keys lead the trap, the space bar squeezes and Enter sends the next electron.",
    }),
    chart: canvas(chart, { label: "The chance that the electron is in the trap, and the width of the trap, over this round" }),
  },
  words: [
    "The trap follows your pointer. Get it round the electron while you move along with it, then slow down gently. Hold the mouse button to squeeze, or the button on the picture if you play by touch.",
    STORY,
    "The tighter the trap when the time is up, the more a catch is worth. But a wave in a small space has to have a lot of momentum in it, and that is what bursts out.",
  ],
  tell: ({ show, phase, inside, trap, rounds, result, jitter: shake }, { depth }) => {
    const total = rounds.reduce((s, v) => s + v, 0);
    const over = rounds.length === CHASE.rounds;
    return {
      story: show
        ? "This is a show round. Press on the table to start for real."
        : phase === "over"
          ? `${result.caught ? `Caught, in a trap of width ${result.size.toFixed(2)}. That is ${result.points === 1 ? "one point" : `${result.points} points`}.` : `It was not in the trap. The chance that it would be was ${percent(result.chance)}.`} ${over ? `That was the last of ${CHASE.rounds}: ${total} points. Press for a new game.` : "Press for the next one."}`
          : shake > depth
            ? "So small a trap cannot hold it: the energy of being squeezed is more than the walls are high."
            : inside > 0.8 ? "You have it. Now squeeze, but not too fast." : "Lead the trap to the electron, and move with it.",
      figure: [percent(inside), "chance that it is in the trap"],
      bar: { value: inside, mark: null },
      key: "Line: that chance over the round. Dashed: the width of the trap.",
      rows: [
        ["Points", show ? "–" : String(total)],
        ["Electron", show ? "–" : `${min(rounds.length + (phase === "run" ? 1 : 0), CHASE.rounds)} of ${CHASE.rounds}`],
        ["Width of the trap", trap.size.toFixed(2)],
        ["A catch now is worth", String(worth(trap.size))],
        ["Energy of being squeezed", `${one(shake)} of ${one(depth)} deep`],
      ],
    };
  },
  notes: [
    ["What is computed", "The Schrödinger equation in two dimensions on 32,768 points, with ħ and the mass set to 1. The trap is a Gaussian hollow in the potential, and it moves and shrinks while the wave is in it. The edges absorb what reaches them."],
    ["Why it bursts out", "A wave held to a width w has a spread of momentum of at least 1/2w, which costs energy. In a small hollow of width w and depth V the lowest state lies about √V/w above the floor. Once that is close to V, hardly anything holds it. Squeezing or jerking too quickly shakes it loose even earlier."],
    ["When the time is up", "Somebody looks inside the ring, whose radius is twice the trap's width. It is caught with just the chance that shows there. A catch is worth ten points at width 1, and as the inverse square of the width otherwise."],
  ],
});
return { default: it_, CHASE, jitter, worth, Chase };
})();

// demos/condensate.js
const m_demos_condensate_js = (() => {
// A cloud of metastable helium-4, cooled until it condenses, or let go to fly. The hill is what a camera beside the cloud would see. Only the
// condensate has a phase, so only the condensate has a colour.

const qm = m_js_qmkit_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { disc, percent, polyline } = m_demos_kit_draw_js;
const { canvas, surface } = m_demos_kit_pictures_js;

const SI = qm.units.SI;
const BOLTZMANN = 1.380649e-23;
const HELIUM = { m: 6.6464731e-27, a: 7.512e-9 }; // kg, and the scattering length of two atoms with their spins alike, m
const ATOMS = 5e5;
const RADIAL = 2 * Math.PI * 400;
const N = 160;
const SIDE = 20; // of the floor, in the scene's own units
const RELIEF = 11;
const RAMP = [1.35, 0.12]; // shares of the critical temperature, from the start of the cooling to its end

const trapOf = ({ shape, push }) => qm.condensate.trap({ atoms: ATOMS, axial: shape * RADIAL, radial: RADIAL, a: push === "yes" ? HELIUM.a : 0, m: HELIUM.m, hbar: SI.hbar });

class Cooling {
  t = 0;
  constructor(params, { random = Math.random } = {}) {
    this.phase = 2 * Math.PI * random(); // which one a condensate gets is chance, and only differences between two can be seen
    this.#take(params);
  }
  #take(params) {
    this.params = params;
    this.trap = trapOf(params);
    this.wide = this.#window(params.mode === "cool" ? params.flight : 0);
    // While it cools, every picture is on one scale, or the spike would not grow.
    this.peak = this.#peak(RAMP[1], params.flight);
  }
  set(params) {
    this.#take(params);
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  get now() {
    const { mode, temperature, flight } = this.params;
    const s = this.t;
    return mode === "cool" ? { t: RAMP[0] + s * (RAMP[1] - RAMP[0]), flight } : { t: temperature / 100, flight: flight * s };
  }
  /** Half the side of the picture, in metres. */
  #window(flight) {
    const { mode, temperature } = this.params;
    if (mode === "cool") return 3.1 * Math.max(...this.trap.cloud(1, flight / 1000));
    const t = temperature / 100;
    const core = t < 1 ? Math.max(...this.trap.core(t, flight / 1000)) * (this.trap.a ? 1.25 : 3) : 0;
    return Math.max(core, 1.7 * Math.max(...this.trap.cloud(t, flight / 1000)));
  }
  #peak(t, flight) {
    const { thermal, core } = this.trap.column([0], [0], { t, flight: flight / 1000 });
    return thermal[0] + core[0];
  }
  frame() {
    const { trap, params, phase } = this;
    const { t, flight } = this.now;
    const flying = params.mode === "fly";
    const half = flying ? this.#window(flight) : this.wide;
    const axis = Float64Array.from({ length: N }, (_, i) => (2 * (i + 0.5)) / N - 1);
    const metres = axis.map((v) => v * half);
    const { thermal, core } = trap.column(metres, metres, { t, flight: flight / 1000 });
    const peak = flying ? this.#peak(t, flight) : this.peak;
    const data = new Float32Array(2 * N * N);
    for (let i = 0; i < N * N; i++) {
      const all = thermal[i] + core[i];
      data[2 * i] = Math.sqrt(all / peak);
      data[2 * i + 1] = all > 0 ? core[i] / all : 0;
    }
    const share = trap.fraction(t);
    const ratio = ([a, r]) => a / r;
    const places = axis.map((v) => (v * SIDE) / 2);
    const step = SIDE / N;
    return {
      grid: { nx: N, ny: N, dx: step, dy: step, x: [places[0]], y: [places[0]] }, data, phase, t, flight, half, share, kelvin: (trap.kTc * t) / BOLTZMANN,
      core: share > 0 ? ratio(trap.core(t, flight / 1000)) : null, cloud: ratio(trap.cloud(t, flight / 1000)), critical: trap.kTc / BOLTZMANN,
      fractions: flying ? null : Array.from({ length: 71 }, (_, i) => [0.02 * (i + 1), trap.fraction(0.02 * (i + 1))]),
      ratios: flying ? Array.from({ length: 49 }, (_, i) => {
        const at = (params.flight * i) / 48000;
        return [i / 48, share > 0 ? ratio(trap.core(t, at)) : null, ratio(trap.cloud(t, at))];
      }) : null,
    };
  }
}

const long = (metres) => (metres < 1e-3 ? `${Math.round(metres * 1e6)} µm` : `${(metres * 1e3).toFixed(1)} mm`);

const it_ = define({
  name: "condensate",
  title: "Bose–Einstein condensation",
  tab: "Condensation",
  thumb: { from: 0, to: 1, seconds: 6, hold: 1 },
  line: "Cool a cloud of helium and one sharp wave rises out of the hill.",
  params: {
    mode: choice("Watch it", [["cool", "Cool down"], ["fly", "Fly apart"]], "cool"),
    push: choice("The atoms", [["yes", "Push each other away"], ["no", "Ignore each other"]], "yes"),
    temperature: range("Temperature", [10, 140, 1], 45, { text: (v) => `${Math.round(v)}% of critical`, off: (p) => p.mode === "cool" }),
    flight: range("Time of flight", [1, 20, 0.5], 10, { text: (v) => `${v.toFixed(1)} ms` }),
    shape: range("Pull along the axis, against across it", [0.1, 3, 0.05], 0.2, { text: (v) => v.toFixed(2) }),
  },
  presets: { "The famous picture": { mode: "cool", push: "yes", flight: 10, shape: 0.2 }, "Inside out": { mode: "fly", temperature: 30, shape: 0.2, flight: 12, push: "yes" } },
  clock: { unit: "of the run", end: 1, rest: 2.5, step: 0.05, pace: () => 1 / 11 },
  still: 0.85,
  scrub: { label: "How far along", step: 0.002, text: (t) => `${Math.round(100 * t)}%` },
  simulate: (p, more) => new Cooling(p, more),
  readings: ({ t, flight, share, kelvin, core, cloud }) => ({ temperature: t, flight, fraction: share, kelvin, core, cloud }),

  pictures: {
    stage: surface(({ frame }) => ({
      field: frame,
      hue: frame.phase,
      relief: RELIEF,
      gain: 3.4,
      corners: (up) => [[-1, -1], [1, -1], [1, 1], [-1, 1]].map(([x, y]) => [x * SIDE * 0.5, y * SIDE * 0.5, 0]).concat([[0, 0, RELIEF * up], [-0.62 * SIDE, 0, 0], [0, -0.58 * SIDE, 0]]),
      pins: [{ text: "along the axis", at: [0, -0.56 * SIDE, 0] }, { text: "across", at: [-0.56 * SIDE, 0, 0] }],
    }), {
      lines: SIDE / 10,
      part: true,
      above: true,
      home: () => ({ yaw: -0.62, pitch: 0.42, above: 0 }),
      spin: 0.05,
      label: "The density of a cloud of atoms as a landscape: a low grey hill, out of which a sharp coloured peak rises as it cools. Arrow keys turn the view.",
      flatLabel: "The density of a cloud of atoms from straight above, grey where it is thermal and coloured where it has condensed.",
      flatNotice: "No WebGL 2 in this browser, so this is the cloud from straight above.",
    }),
    chart: canvas(chart, { label: "While cooling, the condensed share against temperature. While flying, how long the cloud is along the axis against across it, over time." }),
  },

  words: [STORY, "The colour is the condensate's phase. A thermal cloud has none, so it stays grey. In the trap all the condensed atoms share a single one, and which one is a matter of chance, new in every run."],
  tell: ({ t, flight, half, share, kelvin, core, critical }, p) => {
    const flying = p.mode === "fly";
    return {
      story: flying
        ? share === 0
          ? "Above the critical temperature there is only the thermal cloud. Let go, it flies apart the same way in every direction and ends up round, whatever the shape of the trap."
          : Math.abs(Math.log(p.shape)) < 0.12
            ? "This trap pulls almost equally in every direction, so there is no narrow way out, and the condensate stays round. Give the trap a longer shape to see it turn inside out."
          : Math.log(core) / Math.log(1 / p.shape) > 0.8
            ? "The trap has just been switched off, and the condensate still has the trap's shape."
            : p.push === "yes"
              ? "The atoms push hardest where they were squeezed most. So the condensate shoots out the narrow way, and its shape turns inside out. An ordinary warm cloud ends up round, so this was one of the first signs that atoms had condensed."
              : "Even without any push, a wave that was squeezed more in one direction spreads faster that way, by the uncertainty principle. So the shape still turns inside out."
        : t > 1
          ? "Too warm to condense. The atoms spread over very many states of the trap, and after the flight they make one smooth, round hill."
          : share < 0.12
            ? "Below the critical temperature the atoms crowd into the lowest state of the trap, although each of them could have the energy for many others. A spike starts to grow out of the hill."
            : share < 0.8
              ? "A peak on a hill: two clouds in one place. The peak is a single wave with hundreds of thousands of atoms in it. The hill is the rest, still warm."
              : "Nearly every atom is in the one wave now. What is left of the hill hardly shows.",
      figure: [percent(share), "of the atoms are condensed"],
      key: flying ? "Length along the axis over length across. Line: condensate. Dashed: thermal cloud. The faint line is a round cloud." : "Condensed share against temperature. Line: these atoms. Dashed: atoms that ignore each other, 1 − (T/Tc)³.",
      rows: [
        ["Temperature", `${(1e6 * kelvin).toFixed(2)} µK, ${Math.round(100 * t)}% of critical`],
        ["Critical temperature", `${(1e6 * critical).toFixed(2)} µK`],
        ["Time of flight", `${flight.toFixed(1)} ms`],
        ["Side of the picture", long(2 * half)],
        ["Condensate, along over across", core === null ? "none yet" : core.toFixed(2)],
      ],
    };
  },
  notes: [
    ["The atoms", "Half a million helium-4 atoms in their metastable state, in a trap of 400 Hz across its axis. The thermal cloud is an ideal Bose gas. The condensate has its Thomas–Fermi shape, and grows in flight by the equations of Castin and Dum (Physical Review Letters 77, 5315, 1996)."],
    ["What is left out", "Interactions push some atoms out of the condensate, and that is counted to first order. They also move the critical temperature down a little and dent the thermal cloud, and that is not. Nor is the small effect of having half a million atoms rather than infinitely many, or the loss of atoms that real cooling needs."],
    ["The picture", "Height is the square root of the number of atoms in line with the camera, so that the hill still shows beside the peak. While the cloud cools all pictures share one scale. While it flies each is scaled to its own peak, and the frame grows with the cloud. The flight also winds the condensate's phase up from its middle outwards, in rings far too fine to show, so the colour is that of the middle. Anderson and others made the first such pictures, with rubidium, in 1995 (Science 269, 198)."],
  ],
});

function chart(c, { frame, params, w, h, theme }) {
  const { fractions, ratios, t, share, core, cloud } = frame;
  if (fractions) {
    const [x, y] = [(v) => 5 + (v / 1.4) * (w - 10), (v) => h - 5 - v * (h - 12)];
    polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
    polyline(c, Array.from({ length: 51 }, (_, i) => [x(i / 50), y(1 - (i / 50) ** 3)]), theme.soft, 1.5, [5, 5]);
    polyline(c, fractions.map(([a, b]) => [x(a), y(b)]), theme.strong, 2);
    disc(c, x(t), y(share), 5, theme.strong);
    return;
  }
  const values = ratios.flatMap(([, a, b]) => (a === null ? [b] : [a, b]));
  const [low, high] = [Math.log(Math.min(...values, 0.8)), Math.log(Math.max(...values, 1.25))];
  const [x, y] = [(s) => 5 + s * (w - 10), (v) => h - 7 - ((Math.log(v) - low) / (high - low)) * (h - 14)];
  polyline(c, [[0, y(1)], [w, y(1)]], theme.rule, 1);
  polyline(c, ratios.map(([s, , b]) => [x(s), y(b)]), theme.soft, 1.5, [5, 5]);
  if (core !== null) polyline(c, ratios.map(([s, a]) => [x(s), y(a)]), theme.strong, 2);
  disc(c, x(frame.flight / params.flight), y(core ?? cloud), 5, theme.strong);
}
return { default: it_, HELIUM, ATOMS, RAMP, trapOf, Cooling };
})();

// demos/eraser.js
const m_demos_eraser_js = (() => {
// A quantum eraser, one simulated pair at a time: every signal photon on the screen, and below it the same dots sorted by what
// their partners answered. The colour of a sorted dot is the phase between the two paths that its partner's answer picks out, and it
// fades to grey where the answer says nothing about the phase.

const { css, phaseColour } = m_demos_kit_colour_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { count, disc, glow, polyline, signed } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;
const { ERASER, EraserRun, WAITING } = m_demos_sim_js;

const FLIGHT = 0.7; // seconds a drawn pair takes
const APART = 0.95; // seconds from one drawn pair to the next
const DOTS = 12000; // pairs drawn as dots; the rest are only counted

const reads = (turn) => turn === 0 || turn === 90;
const later = (p) => p.when === "later";
const setPace = (run, { rate }) => Object.assign(run, { every: Math.max(1, Math.ceil(rate * APART)) });

const it_ = define({
  name: "eraser",
  title: "Quantum eraser",
  line: "Sort the same dots by what their partners answered, and fringes appear.",
  thumb: { from: 30, to: 4000, log: true, hold: 1, width: 560 },
  shape: "tall",
  params: {
    turn: range("Partner's polariser", [0, 90, 1], 45, { text: (v) => `${Math.round(v)}°, ${reads(v) ? "reads the path" : v === 45 ? "erases the path" : "a bit of each"}` }),
    when: choice("Measure the partner", [["now", "At once"], ["later", "Later, when I say"]], "now"),
    rate: choice("Pairs each second", [[3, "3"], [200, "200"], [5000, "5,000"]], 200),
    phase: range("Phase the partner is asked about", [0, 360, 5], 0, { text: (v) => `${Math.round(v)}°` }),
    coherence: range("Entanglement of the pair", [0, 100, 1], 100, { text: (v) => `${Math.round(v)}%` }),
    separation: range("Slit separation", [0.25, 0.6, 0.01], 0.4, { text: (v) => `${v.toFixed(2)} mm` }),
  },
  clock: { unit: "pairs", step: 1, pace: (p) => p.rate },
  still: 3000,
  simulate: (p, { random }) => {
    const run = new EraserRun({ ...p, coherence: p.coherence / 100, later: later(p) }, { random });
    run.set = (now, changed) => {
      setPace(run, now);
      const asked = changed.filter((k) => k !== "rate");
      // Another question: the dots whose partners wait stay where they are. Pairs already answered are spent, so it is a new count.
      if (asked.some((k) => k !== "turn" && k !== "phase") || (asked.length && !later(now))) return false;
      if (asked.length) run.ask(now.turn, now.phase);
      return true;
    };
    return setPace(run, p);
  },
  readings: ({ n, waiting, visibility, distinguishability, contrast }) => ({ n, waiting, visibility, distinguishability, sorted: contrast.sorted.value, all: contrast.all.value }),
  buttons: [{ label: "Measure the partners", act: "measure", when: later, off: ({ waiting }) => waiting === 0 }],
  pictures: {
    stage: canvas(draw, {
      label: "Dots of signal photons along a screen behind two slits. All of them together make one wide band. Sorted by their partners' answers, the same dots make two piles, with fringes in one where the other has gaps.",
    }),
    chart: canvas(bound, { label: "Fringe contrast against how well the partner's answer names the slit, with the quarter circle they cannot pass" }),
  },
  words: [
    "Photons are made in pairs. One of each pair, the signal, passes two slits and lands on the screen. Its partner's polarisation holds a record of the slit, and with that record in existence the screen shows no fringes.",
    STORY,
    "The top row looks the same whatever you ask the partners, early or late, so nothing is sent to the screen or back in time.",
  ],
  tell: ({ n, waiting, full, contrast: { sorted, all }, visibility, distinguishability }, p) => {
    const share = (v) => `${signed(Math.abs(v) < 0.0005 ? 0 : 100 * v, 1)}%`;
    const enough = n - waiting >= 50;
    return {
      story: p.coherence === 0
        ? "These pairs share the path and nothing more, like two copies of one note. You can read a copy, but no question put to it brings fringes back."
        : later(p)
          ? "The dots are already on the screen while their partners wait. Pick a polariser angle, then measure the partners. No dot moves. Your choice only decides how they sort."
          : reads(p.turn)
            ? "At this angle the partner's answer names the slit, and neither pile of dots has fringes."
            : p.turn === 45
              ? "At this angle the partner's answer says nothing about the slit, only about the phase between the two paths. Sorted by it, the same dots make fringes in one pile and the opposite fringes in the other."
              : "At this angle the answer says a little about the slit and a little about the phase. The surer the slit, the fainter the fringes.",
      figure: [enough ? `${Math.round(100 * Math.min(Math.max(sorted.value, 0), 1))}%` : "–", `fringe contrast in the sorted dots${enough ? ` ± ${(100 * sorted.error).toFixed(1)}%` : ""}`],
      key: "V is the fringe contrast and D is how well the answer names the slit. No setting gets past the arc. Ring: computed. Dot: measured.",
      rows: [
        ["Contrast in all the dots together", n >= 50 ? `${share(all.value)} ± ${(100 * all.error).toFixed(1)}%` : "too few dots yet"],
        ["Contrast expected when sorted", share(visibility)],
        ["Answer names the right slit", share((1 + distinguishability) / 2)],
        ["Pairs so far", count(n)],
        ["Partners still waiting", `${count(waiting)}${full ? ", no room for more" : ""}`],
      ],
    };
  },
  notes: [
    ["The order of things", "The code draws where each signal lands before it looks at the partner's setting, and the partner's answer afterwards, given that place. The results are exactly those of quantum mechanics, so the fringes need no message to the screen."],
    ["The setting", "Light of 810 nm, slits 0.1 mm wide and a screen 1 m away, with ideal detectors. A dot's height in its row means nothing. All three rows share one scale. When you turn the polariser, pairs already measured are dropped, because a partner can only be measured once."],
    ["Colour and entanglement", "A sorted dot's colour is the phase between the two paths that the answer picks out, faded towards grey as V falls. Entanglement is the concurrence of the pair, its coherence between the two paths. At 0% only the record of the path is left."],
  ],
});

/** The colours of the two sorted piles. */
const colours = ({ phase, visibility }, theme) => {
  const grey = theme.name === "dark" ? 0.58 : 0.25;
  const strength = theme.name === "dark" ? 1 : 0.8;
  return [0, Math.PI].map((more) => css(phaseColour(Math.cos(phase + more), Math.sin(phase + more)).map((v) => grey + (strength * v - grey) * visibility)));
};

/** Draws the dots from number `from` on. `pens` has a context for each row, which gives it from 0 to `wide` and from 0 to `tall`. */
function dots({ x, answer, kept }, from, pens, [wide, tall], size) {
  const to = Math.min(kept, DOTS);
  for (let i = from; i < to; i++) {
    const across = ((x[i] + ERASER.reach) / (2 * ERASER.reach)) * wide - size / 2;
    const up = ((i * 0.6180339887) % 1) * (tall - size); // spread up the band, which means nothing
    pens[0](across, up, size);
    if (answer[i] !== WAITING) pens[1 + answer[i]](across, up, size);
  }
  return to;
}

function draw(c, state) {
  const { frame, params, t, theme, w, h, keep, still, room, ratio } = state;
  const { n, waiting, answered, counts, points, curves, latest } = frame;
  const { turn, separation, rate } = params;
  c.textBaseline = "middle";
  const small = w < 620;
  const gutter = small ? 16 : Math.min(48, 0.04 * w);
  const strip = small ? Math.min(118, 0.34 * h) : Math.min(150, 0.22 * h);
  const left = small ? gutter : gutter + 150;
  const right = w - gutter;
  const gap = small ? 22 : 12;
  const height = (h - strip - 20 - room - 2 * gap) / 3;
  const rows = [0, 1, 2].map((i) => {
    const top = strip + i * (height + gap);
    return { top, bottom: top + height, split: top + 0.42 * height }; // dots above the split, bars below it
  });
  const colour = colours(frame, theme);
  const ink = [theme.name === "dark" ? "#c9c6d4" : theme.rule, ...colour];

  // The apparatus: the partner's polariser on the left, the pair's source, and on the right the slits and the screen seen from above.
  const beam = small ? 38 : strip * 0.42;
  const dial = small ? 28 : Math.min(strip * 0.3, 38);
  const dialX = gutter + dial + 2;
  const source = left + (right - left) * (small ? 0.42 : 0.36);
  const wall = right - (small ? 92 : 170);
  const screen = right - 4;
  const half = Math.max(9, separation * 34);
  polyline(c, [[dialX + dial, beam], [wall, beam]], theme.line, 1);
  for (const s of [-1, 1]) polyline(c, [[source, beam], [wall, beam + (s * half) / 2], [screen, beam]], theme.line, 1);
  for (const [y0, y1] of [[-dial, -half / 2 - 3], [-half / 2 + 3, half / 2 - 3], [half / 2 + 3, dial]]) {
    polyline(c, [[wall, beam + y0], [wall, beam + y1]], theme.soft, 3);
  }
  polyline(c, [[screen, beam - dial], [screen, beam + dial]], theme.ink, 2);
  glow(c, source, beam, 20, theme);
  disc(c, dialX, beam, dial, theme.well, theme.rule);
  const [dx, dy] = [Math.sin((turn * Math.PI) / 180) * dial * 0.8, Math.cos((turn * Math.PI) / 180) * dial * 0.8];
  polyline(c, [[dialX - dx, beam + dy], [dialX + dx, beam - dy]], theme.strong, 2.5);
  c.fillStyle = theme.soft;
  const caption = beam + dial + 14;
  c.textAlign = "left";
  c.fillText(later(params) && waiting ? `${count(waiting)} partners wait` : "partner's polariser", gutter, caption);
  c.textAlign = "center";
  c.fillText("source", source, caption);
  c.textAlign = "right";
  c.fillText(small ? "slits, 16 mm of screen" : "slits and screen", right, caption);
  const age = (pair) => (still ? Infinity : (t - pair.n) / rate);
  const flying = latest.findLast((pair) => age(pair) < FLIGHT + 0.25);
  if (flying && age(flying) < FLIGHT) {
    const s = age(flying) / FLIGHT;
    const photon = (x, y) => disc(c, x, y, 4, theme.strong);
    // The signal goes by both slits. With a late question the partner stops short of the polariser.
    const gone = s * (screen - source);
    for (const side of [-1, 1]) {
      const y = gone < wall - source ? (gone / (wall - source)) * (side * half) / 2 : (1 - (gone - wall + source) / (screen - wall)) * (side * half) / 2;
      photon(source + gone, beam + y);
    }
    photon(source - s * (source - dialX - dial - (later(params) ? 16 : 0)), beam);
  }

  // Three rows of the same dots along the screen: all of them, and the two piles.
  const band = [right - left, rows[0].split - rows[0].top - 2];
  for (const { top, bottom } of rows) {
    c.fillStyle = theme.well;
    c.fillRect(left, top, right - left, bottom - top);
  }
  if (still) {
    c.globalAlpha = 0.75;
    dots(frame, 0, rows.map(({ top }, i) => (x, y, size) => {
      c.fillStyle = ink[i];
      c.fillRect(left + x, top + 2 + y, size, size);
    }), band, 1.5);
    c.globalAlpha = 1;
  } else layers(c, frame, keep, rows.map(({ top }) => [left, top + 2, ...band]), ink, ratio);
  const x = (mm) => left + ((mm + ERASER.reach) / (2 * ERASER.reach)) * (right - left);
  const highest = Math.max(...counts[0], ...curves[0], 4) * 1.04;
  const names = ["Every signal photon", reads(turn) ? "Partner says one slit" : "Partner answers +", reads(turn) ? "Partner says the other" : "Partner answers −"];
  rows.forEach(({ top, bottom, split }, i) => {
    const under = split + 4;
    const y = (v) => Math.max(bottom - (v / highest) * (bottom - under), under);
    const step = (right - left) / ERASER.bins;
    c.globalAlpha = 0.55;
    c.fillStyle = i === 0 ? theme.bar : colour[i - 1];
    counts[i].forEach((n, b) => c.fillRect(left + b * step + 0.5, y(n), step - 1, bottom - y(n)));
    c.globalAlpha = 1;
    polyline(c, Array.from(points, (p, k) => [x(p), y(curves[i][k])]), theme.strong, 1.5);
    polyline(c, [[left, bottom], [right, bottom]], theme.rule, 1);
    const total = count(i === 0 ? n : answered[i - 1]);
    c.fillStyle = theme.ink;
    c.textAlign = "left";
    c.fillText(names[i], small ? left : gutter, small ? top - 10 : (top + bottom) / 2 - 9);
    c.fillStyle = theme.soft;
    c.textAlign = small ? "right" : "left";
    c.fillText(total, small ? right : gutter, small ? top - 10 : (top + bottom) / 2 + 9);
  });
  c.textAlign = "right";
  if (!small) c.fillText("16 mm of screen", right, rows[2].bottom + 14); // on a phone the buttons reach that far
  if (flying && age(flying) >= FLIGHT) {
    const mark = ({ top, split }) => disc(c, x(flying.x), (top + split) / 2, 6, null, theme.strong, 2);
    mark(rows[0]);
    if (flying.answer !== WAITING) mark(rows[1 + flying.answer]);
  }
}

/** On a page, dots stay where they land, so each is drawn once, on a layer of its row's own. */
function layers(c, frame, keep, places, ink, ratio) {
  const [wide, tall] = places[0].slice(2).map((v) => Math.max(1, Math.round(v * ratio)));
  const key = [wide, tall, frame.asked, ...ink].join();
  if (keep.key !== key || keep.x !== frame.x) { // another size, theme or question, or another run: start again
    if (!keep.rows) keep.rows = places.map(() => document.createElement("canvas"));
    for (const layer of keep.rows) Object.assign(layer, { width: wide, height: tall }); // which also wipes it
    Object.assign(keep, { key, x: frame.x, drawn: 0 });
  }
  const pens = keep.rows.map((layer, i) => {
    const pen = layer.getContext("2d");
    pen.fillStyle = ink[i];
    pen.globalAlpha = 0.75;
    return (x, y, size) => pen.fillRect(x, y, size, size);
  });
  keep.drawn = dots(frame, keep.drawn, pens, [wide, tall], Math.max(1.5, 1.8 * ratio));
  keep.rows.forEach((layer, i) => c.drawImage(layer, ...places[i]));
}

/** What the answer tells of the slit against what it leaves of the fringes, inside the quarter circle that bounds them. */
function bound(c, { frame: { n, waiting, contrast: { sorted }, visibility, distinguishability }, theme, w, h }) {
  const size = h - 30; // leaves room for the ring at the top
  const [ox, oy] = [Math.min(38, w * 0.12), h - 20];
  c.fillStyle = theme.veil(0.06);
  c.beginPath();
  c.moveTo(ox, oy);
  c.arc(ox, oy, size, -Math.PI / 2, 0);
  c.closePath();
  c.fill();
  polyline(c, Array.from({ length: 61 }, (_, i) => [ox + size * Math.sin((i * Math.PI) / 120), oy - size * Math.cos((i * Math.PI) / 120)]), theme.soft, 1.5);
  polyline(c, [[ox, oy - size], [ox, oy], [ox + size, oy]], theme.rule, 1);
  const [px, py] = [ox + size * distinguishability, oy - size * visibility];
  disc(c, px, py, 7, null, theme.soft);
  if (n - waiting >= 50) {
    const v = Math.max(sorted.value, 0);
    polyline(c, [[px, oy - size * Math.min(v + sorted.error, 1.05)], [px, oy - size * Math.max(v - sorted.error, 0)]], theme.strong, 2);
    disc(c, px, oy - size * v, 3.5, theme.strong);
  }
  c.textBaseline = "middle";
  c.fillStyle = theme.soft;
  c.textAlign = "center";
  c.fillText("D", ox + size, oy + 11);
  c.textAlign = "right";
  c.fillText("V", ox - 14, oy - size + 5);
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  c.fillText(`V² + D² = ${(visibility ** 2 + distinguishability ** 2).toFixed(2)}`, ox + size + 24, oy - size / 2);
}
return { default: it_ };
})();

// demos/galton.js
const m_demos_galton_js = (() => {
// The quantum Galton board: at every peg a wave goes both ways, and where its parts meet again they interfere. Watch which way it goes
// at some of the pegs, and the bell curve of an ordinary Galton board comes back.

const { STORY, choice, define, range } = m_demos_kit_define_js;
const { count: grouped, percent, pixels, polyline, signed } = m_demos_kit_draw_js;
const { HUES, hues, level } = m_demos_kit_plain_js;
const { canvas } = m_demos_kit_pictures_js;

const { atan2, cos, exp, floor, max, min, round, sin, sqrt, PI } = Math;

// --- the walk ------------------------------------------------------------------------------------------------------------------------
/**
 * A walk down `rows` rows of pegs, each a half-silvered mirror: what comes in from either side goes on with amplitude 1/√2 and is
 * turned back with i/√2. Row n has the pegs 0 to n. A way between two pegs is numbered 2j for the one that arrives at peg (or bin) j
 * going left, and 2j + 1 for the one that arrives there going right. `way` in gives the two amplitudes at the first peg.
 *
 * `watched` is the chance, at each row, that something notes which way the ball went. That multiplies what the density matrix has
 * between two different ways by 1 − watched, which is done exactly, for all balls at once.
 *
 * Gives for each stage, from the way in to the bins, the chances `p` of all ways and `a`, the amplitude of the part that nobody
 * ever noted, whose size falls as (1 − watched)^{n/2}.
 */
function walk({ rows, watched, way }) {
  const h = Math.SQRT1_2;
  let size = 2;
  // The density matrix ρ = |a⟩⟨a|, row by row, as real and imaginary parts.
  let re = new Float64Array(4);
  let im = new Float64Array(4);
  let a = way.map(([x, y]) => [x, y]);
  for (let i = 0; i < 2; i++) {
    for (let j = 0; j < 2; j++) {
      re[2 * i + j] = a[i][0] * a[j][0] + a[i][1] * a[j][1];
      im[2 * i + j] = a[i][1] * a[j][0] - a[i][0] * a[j][1];
    }
  }
  const stages = [];
  const note = () => stages.push({ p: Float64Array.from({ length: size }, (_, i) => re[i * size + i]), a: a.map((z) => [...z]) });
  note();
  /** One row of pegs on a list of `n` complex numbers, `step` apart: from ways into pegs to ways out of them. `sign` −1 conjugates. */
  const split = (ar, ai, from, step, n, br, bi, to, out, sign) => {
    for (let j = 0; j < n / 2; j++) {
      const [l, r] = [from + 2 * j * step, from + (2 * j + 1) * step];
      const [left, right] = [to + 2 * j * out, to + (2 * j + 3) * out]; // to peg j going left, and to peg j + 1 going right
      br[left] = h * (ar[l] - sign * ai[r]);
      bi[left] = h * (ai[l] + sign * ar[r]);
      br[right] = h * (ar[r] - sign * ai[l]);
      bi[right] = h * (ai[r] + sign * ar[l]);
    }
  };
  for (let row = 0; row < rows; row++) {
    const next = size + 2;
    const [r1, i1] = [new Float64Array(next * size), new Float64Array(next * size)];
    for (let j = 0; j < size; j++) split(re, im, j, size, size, r1, i1, j, size, 1); // U ρ
    const [r2, i2] = [new Float64Array(next * next), new Float64Array(next * next)];
    for (let i = 0; i < next; i++) split(r1, i1, i * size, 1, size, r2, i2, i * next, 1, -1); // (U ρ) U†
    const kept = 1 - watched;
    for (let i = 0; i < next; i++) for (let j = 0; j < next; j++) if (i !== j) (r2[i * next + j] *= kept), (i2[i * next + j] *= kept);
    const [ar, ai] = [0, 1].map((k) => Float64Array.from(a, (z) => z[k]));
    const [br, bi] = [new Float64Array(next), new Float64Array(next)];
    split(ar, ai, 0, 1, size, br, bi, 0, 1, 1);
    a = Array.from(br, (v, i) => [v * sqrt(kept), bi[i] * sqrt(kept)]);
    [re, im, size] = [r2, i2, next];
    note();
  }
  return stages;
}
/** The chance of each bin: from a wave that comes in from either side of it. */
const bins = ({ p }) => Array.from({ length: p.length / 2 }, (_, j) => p[2 * j] + p[2 * j + 1]);
/** What an ordinary board gives: n choose k over 2ⁿ. */
function binomial(n) {
  let row = [1];
  for (let i = 0; i < n; i++) row = Array.from({ length: row.length + 1 }, (_, k) => ((row[k - 1] ?? 0) + (row[k] ?? 0)) / 2);
  return row;
}
const spread = (p) => {
  const mean = p.reduce((s, v, k) => s + v * k, 0);
  return sqrt(p.reduce((s, v, k) => s + v * (k - mean) ** 2, 0));
};
const wayIn = ({ from, phase }) => {
  const h = Math.SQRT1_2;
  const a = (phase * PI) / 180;
  return from === "one" ? [[0, 0], [1, 0]] : [[h, 0], [h * cos(a), h * sin(a)]];
};

/** Balls dropped down the board, `rate` in every drop. The clock counts drops. */
const LANDS = 0.86; // the share of a drop after which its balls are in the bins
class Board {
  t = 0;
  end = Infinity;
  constructor(params, { random }) {
    this.random = random;
    this.params = params;
    this.stages = walk({ rows: params.rows, watched: params.watched / 100, way: wayIn(params) });
    this.odds = bins(this.stages.at(-1));
    this.clear();
  }
  clear() {
    this.t = 0;
    this.drops = 0;
    this.n = 0;
    this.piles = new Array(this.odds.length).fill(0);
    this.last = null;
  }
  advance(by) {
    this.t += by;
    for (const to = floor(this.t + 1 - LANDS + 1e-9); this.drops < to; this.drops++) {
      for (let i = 0; i < this.params.rate; i++) {
        let u = this.random();
        let k = 0;
        while (k < this.odds.length - 1 && (u -= this.odds[k]) >= 0) k++;
        this.piles[k]++;
        this.last = k;
      }
      this.n += this.params.rate;
    }
  }
  set(params, changed) {
    this.params = params;
    return changed.every((k) => k === "rate"); // from the next drop on
  }
  frame() {
    const { stages, odds, piles, n, last } = this;
    return { stages, odds, piles: [...piles], n, last, bell: binomial(this.params.rows) };
  }
}

// --- the picture -----------------------------------------------------------------------------------------------------------------------
const FINE = 18; // points of the field to one row
const WAVES = 1.25; // turns of phase on the way from one row to the next
const WIDE = 0.15; // of a beam, in units of the rows' distance
const ABOVE = 0.9; // how much of the way in shows above the first peg

/** The light on the board, as amounts of what still has a phase (re, im) and of all there is, on a grid of FINE points to a row. */
function field(stages, stretch) {
  const rows = stages.length - 1;
  // Rows are at heights 0, 1, 2 …, peg j of row n at (j − n/2)·stretch.
  const reach = (rows / 2 + 1) * stretch;
  const [W, H] = [round(2 * reach * FINE), round((rows + ABOVE + 0.95) * FINE)];
  const out = { W, H, reach, re: new Float32Array(W * H), im: new Float32Array(W * H), all: new Float32Array(W * H) };
  const long = sqrt(1 + stretch * stretch / 4);
  const box = 3.2 * WIDE * long;
  stages.forEach(({ p, a }, n) => {
    for (let i = 0; i < p.length; i++) {
      if (p[i] < 1e-7) continue;
      const j = i >> 1;
      const right = i & 1;
      const x1 = (j - n / 2) * stretch; // arrives here, at height n, from half a peg to the other side
      const x0 = x1 + ((right ? -1 : 1) * stretch) / 2;
      const [size, phase] = [Math.hypot(...a[i]), atan2(a[i][1], a[i][0])];
      const rest = max(p[i] - size * size, 0);
      for (let row = max(round((n - 1 + ABOVE) * FINE), 0); row < min(round((n + ABOVE) * FINE), H); row++) {
        const s = row / FINE - ABOVE - (n - 1); // from 0 at the peg above to 1
        const mid = x0 + (x1 - x0) * s;
        for (let col = max(floor((mid - box + reach) * FINE), 0); col <= min((mid + box + reach) * FINE, W - 1); col++) {
          const d = (col / FINE - reach - mid) / long;
          const g = exp(-(d * d) / (4 * WIDE * WIDE));
          // Along the beam the phase runs, and it has the walk's own phase where it arrives.
          const turn = phase + 2 * PI * WAVES * (s - 1);
          const q = row * W + col;
          out.re[q] += size * g * cos(turn);
          out.im[q] += size * g * sin(turn);
          out.all[q] += rest * g * g;
        }
      }
    }
  });
  return out;
}

function draw(c, state) {
  const { frame, params, theme, w, h, t, room, keep } = state;
  const { stages, odds, piles, n, bell, last } = frame;
  const rows = stages.length - 1;
  const [top, bottom] = [10, h - (room ? room + 16 : 10)];
  const tall = max((bottom - top) * 0.3, 50); // the bins
  const down = (bottom - top - tall - 6) / (rows + ABOVE + 0.95);
  const across = min((w - 24) / (rows + 2), down * 2.4);
  const stretch = across / down;
  const key = [rows, params.watched, params.from, params.phase, stretch.toFixed(2)].join();
  if (keep.key !== key) Object.assign(keep, { key, light: field(stages, round(stretch * 100) / 100) });
  const { light: { W, H, reach, re, im, all } } = keep;
  const light = theme.name === "light";
  // Each drop is a pulse that runs down the board over a faint picture of the whole way.
  const share = (t % 1) / LANDS;
  const at = share * (rows + 2.4) - 0.9;
  const turn = HUES / (2 * PI);
  const width = 2 * reach * down;
  pixels(c, {
    width: W, height: H, at: [w / 2 - width / 2, top, width, (H / FINE) * down], keep: (keep.sheet ??= {}),
    fill: (data) => {
      for (let row = 0, q = 0; row < H; row++) {
        const y = row / FINE - ABOVE;
        const pulse = 0.22 + 2 * exp(-((y - at) ** 2) / 1.6);
        for (let col = 0; col < W; col++, q++) {
          const own = re[q] * re[q] + im[q] * im[q];
          const whole = own + all[q];
          const p = 4 * q;
          const shown = whole < 1e-9 ? 0 : 1 - exp(-4.2 * pulse * sqrt(whole));
          const part = whole < 1e-9 ? 0 : own / whole; // what is left of the phase is what there is of colour
          const hue = 3 * ((round(atan2(im[q], re[q]) * turn) + HUES) % HUES);
          for (let k = 0; k < 3; k++) {
            const tint = (light ? 0.88 : 1) * (part * hues[hue + k] + (1 - part) * (light ? 0.22 : 0.42));
            data[p + k] = level((light ? 1 - shown : 0) + tint * shown);
          }
          data[p + 3] = 255;
        }
      }
    },
  });
  const x = (j, row) => w / 2 + (j - row / 2) * across;
  const y = (row) => top + (row + ABOVE) * down;
  c.fillStyle = theme.ink;
  for (let row = 0; row < rows; row++) {
    for (let j = 0; j <= row; j++) {
      c.beginPath();
      c.arc(x(j, row), y(row), max(min(down * 0.11, 4), 1.6), 0, 2 * PI);
      c.fill();
    }
  }

  // The bins, scaled to the tallest thing in them.
  const floor_ = bottom;
  const most = max(...odds, ...bell, ...piles.map((v) => v / max(n, 1)), 0.05) * 1.08;
  const up = (v) => floor_ - (v / most) * (tall - 4);
  const bar = across * 0.78;
  odds.forEach((_, k) => {
    const v = n ? piles[k] / n : 0;
    const fresh = last === k && share > 1 && params.rate === 1;
    c.fillStyle = fresh ? theme.strong : theme.bar;
    c.fillRect(x(k, rows) - bar / 2, up(v), bar, floor_ - up(v));
  });
  polyline(c, [[x(-0.6, rows), floor_], [x(rows + 0.6, rows), floor_]], theme.rule, 1);
  const curve = (p) => p.map((v, k) => [x(k, rows), up(v)]);
  polyline(c, curve(bell), theme.soft, 1.5, [5, 5]);
  polyline(c, curve(odds), theme.strong, 2);
}

const degrees = (v) => `${round(v)}°`;
const it_ = define({
  name: "galton",
  title: "Quantum Galton board",
  tab: "Galton board",
  shape: "tall",
  kind: "games",
  line: "A wave goes both ways at every peg. Watch it on the way down, and the bell curve returns.",
  thumb: { from: 0, to: 4, seconds: 7, fade: 0, params: { rate: 1000 } },
  params: {
    watched: range("Watched at each row", [0, 100, 1], 0, { text: (v) => `${round(v)}%` }),
    from: choice("Dropped in", [["both", "From both sides at once"], ["one", "From one side"]], "both"),
    phase: range("Phase between the two sides", [0, 360, 5], 0, { text: degrees, off: ({ from }) => from === "one" }),
    rows: range("Rows of pegs", [2, 20, 1], 12, { text: (v) => String(round(v)) }),
    rate: choice("Balls in each drop", [[1, "1"], [10, "10"], [100, "100"], [1000, "1,000"]], 10),
  },
  clock: { unit: "drops", step: 0.1, pace: () => 1 / 2.6 },
  still: 3.55,
  print: 40.55,
  simulate: (params, { random }) => new Board({ ...params, rows: round(params.rows) }, { random }),
  readings: ({ odds, bell, n }) => ({ n, spread: spread(odds), bell: spread(bell) }),
  again: { label: "Empty the bins", act: "clear", play: false },
  presets: { "Nobody watches": { watched: 0 }, "Watched a little": { watched: 15 }, "Always watched": { watched: 100 } },
  pictures: {
    stage: canvas(draw, {
      label: "A triangle of pegs with beams of light between them, coloured by phase, and bins below. Bars count the balls in each bin. A line gives the chances they are drawn from, and a dashed line the bell curve of an ordinary board.",
    }),
  },
  words: [
    "An ordinary Galton board drops balls through rows of pegs. Each peg sends a ball left or right at random, and the bins fill up in a bell curve. Here every peg is a half-silvered mirror, and one ball takes both ways.",
    STORY,
    "Bars: the balls so far. Line: the chances they are drawn from. Dashed: the bell curve.",
  ],
  tell: ({ odds, bell, n }, { watched, from, phase }) => {
    const [own, plain] = [spread(odds), spread(bell)];
    return {
      story: watched === 0
        ? from === "both" && phase === 90
          ? "At this phase the two sides cancel in one direction, right at the first peg. The whole wave starts out to one side."
          : "Nobody watches, so the ways to each bin add up like waves. In some bins they cancel, and most balls end up far out."
        : watched >= 100
          ? "At every row something notes which way the ball went. The ways to a bin can no longer cancel, their chances just add up, and out comes the bell curve."
          : "Now and then something notes which way the ball went. What was noted loses its phase, shown here as its colour, and the two peaks sink towards the bell curve.",
      figure: [own.toFixed(2), "bins: the spread of the balls"],
      rows: [
        ["Spread of the bell curve", plain.toFixed(2)],
        ["Likeliest bin", percent(max(...odds))],
        ["Never watched on the way", percent((1 - watched / 100) ** (bell.length - 1))],
        ["Average bin, from the middle", signed(odds.reduce((s, v, k) => s + v * k, 0) - (odds.length - 1) / 2, 2, "+")],
        ["Balls so far", grouped(n)],
      ],
    };
  },
  notes: [
    ["What is computed", "The wave between the pegs, exactly: two amplitudes for each peg, for a ball coming from either side. A peg lets a wave straight on with amplitude 1/√2 and turns it back with i/√2. This is called a quantum walk, and labs have built it with light and with atoms."],
    ["Watching", "At each row, with the chance you set, something records which way the ball went. The code works that out for all balls at once with a density matrix, so nothing about it is a rough average. Whether anybody reads the record makes no difference."],
    ["Colour", "Colour is the phase of the part of the wave that has never been recorded on its way. The rest is grey. The beams are drawn with a width and a wavelength that suit the eye. Only their strength and phase at each peg are computed."],
    ["Spread", "The bell curve spreads as the square root of the number of rows. The quantum walk spreads in step with the number itself, so with more rows it gets ever further ahead."],
  ],
});
return { default: it_, walk, bins, binomial, spread, LANDS, Board };
})();

// demos/ghost.js
const m_demos_ghost_js = (() => {
// Ghost imaging, one simulated pair at a time: an object in one beam with a detector behind it that only clicks, and a camera in the
// other beam. In greys, because nothing here is a phase.

const { STORY, choice, define, range } = m_demos_kit_define_js;
const { count, disc, glow, pixels, polyline } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;
const { GHOST, GhostRun } = m_demos_sim_js;

const DRAWN = 6; // pairs drawn each second at most; the rest are only counted
const SHOWN = 0.45; // seconds a drawn pair stays
const { pixels: SIDE, reach } = GHOST;

const STORIES = {
  entangled: {
    position: "Here the two photons of a pair always turn up at almost the same place, so a click behind the object marks its shape on the camera.",
    momentum: "In the far field the same pairs turn up opposite each other, and the image is upside down. It is as sharp as before. Pairs that are sharp both ways like this have to be entangled.",
  },
  classical: {
    position: "These pairs also turn up side by side, but with no entanglement. In this plane they make the very same image, so an image here proves nothing quantum.",
    momentum: "Here the same pairs head off in unrelated directions. The clicks still come, but they say nothing about the camera, and the image is gone.",
  },
  thermal: {
    position: "Photons from a hot source tend to arrive in bunches, so a click makes a photon at the same place a little likelier. The image is there on top of many chance coincidences. Take those away, send plenty of pairs, and it shows. A larger distance between the two places brings it out sooner.",
    momentum: "Thermal light keeps its faint image in the far field too, and the right way up. The chance coincidences stay with it, and that is what sets it apart from entangled pairs.",
  },
};
const setPace = (run, { rate }) => Object.assign(run, { shown: Math.max(1, Math.ceil(rate / DRAWN)) });
const less = (p) => p.show === "less";

const it_ = define({
  name: "ghost",
  title: "Ghost imaging",
  line: "A camera pictures an object that none of its own photons went near.",
  thumb: { from: 200, to: 100000, log: true, hold: 1, width: 560 },
  shape: "tall",
  params: {
    source: choice("Light", [["entangled", "Entangled pairs"], ["classical", "Same-place pairs"], ["thermal", "Thermal light"]], "entangled"),
    plane: choice("Object and camera are in", [["position", "An image of the source"], ["momentum", "The far field"]], "position"),
    object: choice("Object", [["F", "F"], ["psi", "ψ"], ["slits", "Two slits"]], "F"),
    show: choice("Show with a click", [["all", "Every photon kept"], ["less", "Less those by chance"]], "all", { look: true }),
    rate: choice("Pairs each second", [[10, "10"], [1000, "1,000"], [10000, "10,000"], [200000, "200,000"]], 1000),
    delta: range("Distance between a pair's two places", [0.05, 0.5, 0.01], 0.12, { text: (v) => `${v.toFixed(2)} mm` }),
  },
  clock: { unit: "pairs", step: 1, pace: (p) => p.rate },
  still: 100000,
  simulate: (p, more) => {
    const run = new GhostRun(p, more);
    run.set = (now, changed) => changed.every((k) => k === "rate") && Boolean(setPace(run, now));
    return setPace(run, p);
  },
  readings: ({ sent, clicks, blur, genuine, product }) => ({ sent, clicks, blur, genuine, product }),
  pictures: {
    stage: canvas(draw, {
      label: "Three squares: an object with a detector behind it, a camera's picture of every photon, which is a round blur, and the same camera's picture with only the photons whose partners passed the object, which shows its shape.",
    }),
    chart: canvas(chart, { label: "Kept photons in each column of the camera, with what they tend to as a line" }),
  },
  words: [
    "The photons that meet the object end in a detector that only clicks and cannot tell where. The photons that reach the camera never went near the object. Neither one has a picture. Keep only the camera's photons that came with a click, and the object appears.",
    STORY,
  ],
  tell: ({ sent, clicks, blur, genuine, product }, p) => ({
    story: STORIES[p.source][p.plane],
    figure: [count(clicks), `clicks from ${count(sent)} pairs`],
    key: less(p)
      ? "Bars: kept photons in each column of the camera, less those expected by chance. Line: what they tend to."
      : "Bars: kept photons in each column of the camera. Line: what they tend to. Dashed: what chance alone would give.",
    rows: [
      ["Blur of the image", blur ? `${blur.toFixed(2)} mm` : "no image"],
      ["Kept photons that carry the image", `${(100 * genuine).toFixed(genuine > 0 && genuine < 0.1 ? 1 : 0)}%`],
      ["Δ(x₁ − x₂) · Δ(k₁ + k₂)", product.toFixed(2)],
      ["These pairs are", product < 0.995 ? "below 1, so entangled" : product < 1.005 ? "at the limit of 1" : "above 1"],
    ],
  }),
  notes: [
    ["The pairs", "Textbook models with Gaussian beams, 1 mm wide at the source, and ideal detectors. Each pair is drawn from the model's joint probability, and the first photon then passes the object or does not. Real pairs from a crystal are close to the entangled model, not equal to it."],
    ["Less those by chance", "Chance would keep the camera's own count times the share of pairs that click. The sum is over the same pairs, so more than chance in one place means a little less than chance in others."],
    ["The far field", "A lens turns each photon's direction into a place. The lens is chosen so that the picture from entangled pairs keeps its size, whatever the distance between a pair's two places. The object and its size are the same in both planes."],
    ["The test of entanglement", "Δ is a standard deviation along one direction, over all pairs, before the object. For pairs that are not entangled the product of the two is never below 1. Same-place pairs are two separate packets round one random centre, the best that such pairs can do."],
  ],
});

/** A picture of the camera with a pixel for each of its own, scaled to its brightest ones. Counts are light, whatever the theme. */
const exposure = (picture) => (out) => {
  const top = Math.max(Float64Array.from(picture).sort()[Math.floor(0.997 * picture.length)], 1);
  for (let i = 0; i < SIDE; i++) {
    for (let j = 0; j < SIDE; j++) {
      const v = Math.min(Math.max(picture[i * SIDE + j] / top, 0), 1);
      const q = 4 * ((SIDE - 1 - j) * SIDE + i);
      out[q] = out[q + 1] = out[q + 2] = Math.round(255 * v ** 0.8);
      out[q + 3] = 255;
    }
  }
};
/** Where the three squares go, each as [left, top, side]. */
function place(w, h, room) {
  const small = w < 620 && h > 0.8 * w;
  const gutter = w < 620 ? 16 : Math.min(48, 0.04 * w);
  const space = h - 20 - room; // above the buttons
  if (small) {
    const gap = 14;
    const lower = Math.min(space * 0.56 - 26, w - 2 * gutter);
    const upper = Math.min(space * 0.44 - 26, (w - 2 * gutter - gap) / 2);
    const middle = (w - gap) / 2;
    return { small, object: [middle - upper, 28, upper], every: [middle + gap, 28, upper], kept: [(w - lower) / 2, 28 + upper + 30, lower] };
  }
  const side = Math.min(space - 44, (w - 2 * gutter) / 3.35);
  const spare = w - 2 * gutter - 3 * side;
  const top = 32 + (space - 44 - side) / 2;
  const gap = Math.min(spare * 0.3, 40);
  const between = Math.min(spare - gap, side * 0.6);
  const left = (w - 3 * side - gap - between) / 2;
  return { small, object: [left, top, side], every: [left + side + between, top, side], kept: [left + 2 * side + between + gap, top, side] };
}

function draw(c, { frame, params, t, theme, w, h, keep, still, room }) {
  const { every, kept, object, latest, clicked, clicks, sent } = frame;
  const { rate } = params;
  const at = place(w, h, room);
  const inside = ([x0, y0, side], [x, y]) => [x0 + ((x + reach) / (2 * reach)) * side, y0 + ((reach - y) / (2 * reach)) * side];
  const age = (n) => (still ? Infinity : (t - n) / rate);

  // The source stands between the object and the camera, where there is room to show it.
  if (!at.small) {
    const y = at.object[1] + at.object[2] / 2;
    const [from, to] = [at.object[0] + at.object[2], at.every[0]];
    polyline(c, [[from, y], [to, y]], theme.line, 1);
    glow(c, (from + to) / 2, y, Math.min(22, (to - from) / 2), theme);
  }
  // The object is a plate with openings. Behind it, one detector takes whatever comes through.
  const [ox, oy, side] = at.object;
  c.fillStyle = theme.name === "dark" ? "#26242f" : theme.soft;
  c.fillRect(ox, oy, side, side);
  c.fillStyle = theme.name === "dark" ? "#b9b5c6" : theme.paper;
  for (const [x0, x1, y0, y1] of object) {
    const [a, b] = [inside(at.object, [x0, y1]), inside(at.object, [x1, y0])];
    c.fillRect(a[0] - 0.25, a[1] - 0.25, b[0] - a[0] + 0.5, b[1] - a[1] + 0.5); // touching openings leave no seam
  }
  const share = clicks / Math.max(sent, 1);
  const shown = less(params) ? kept.map((v, i) => v - share * every[i]) : kept;
  [["every", every], ["kept", shown]].forEach(([name, picture]) => {
    const [x, y, size] = at[name];
    pixels(c, { width: SIDE, height: SIDE, at: [x, y, size, size], smooth: false, keep: (keep[name] ??= {}), fill: exposure(picture) });
    polyline(c, [[x, y], [x + size, y], [x + size, y + size], [x, y + size], [x, y]], theme.line, 1);
  });
  if (latest && age(latest.n) < SHOWN) {
    const mark = (box, spot, bright) => {
      const [x, y] = inside(box, spot);
      if (x < box[0] || x > box[0] + box[2] || y < box[1] || y > box[1] + box[2]) return;
      disc(c, x, y, 5, null, "#000000", 5);
      disc(c, x, y, 5, null, bright ? "#ffffff" : "#8b8798", 2);
    };
    mark(at.object, latest.first, latest.click);
    mark(at.every, latest.second, latest.click);
    if (latest.click) mark(at.kept, latest.second, true);
  }
  c.fillStyle = theme.ink;
  const names = side < 250 ? ["The object", "Camera, every photon", "Camera, with a click"] : ["The object, and a detector behind it", "The camera, every photon", "The camera, with a click"];
  [at.object, at.every, at.kept].forEach(([x, y, size], i) => {
    c.fillStyle = theme.ink;
    c.fillText(i === 2 && less(params) ? `${names[i]}, less chance` : names[i], x, y - 9);
    if (i === 0) disc(c, x + size - 6, y - 13, 5, age(clicked) < 0.12 ? theme.strong : theme.line); // the lamp lights with each click
  });
}

function chart(c, { frame: { counted, expected, all, clicks, sent, byChance }, params, theme, w, h }) {
  const net = less(params);
  const chance = all.map((v) => (v * clicks) / Math.max(sent, 1));
  const bars = net ? counted.map((v, i) => v - chance[i]) : counted;
  const line = net ? expected.map((v, i) => v - byChance[i] * sent) : expected;
  const top = Math.max(...bars, ...line, 1) * 1.06;
  const low = Math.min(0, net ? Math.max(Math.min(...bars, ...line), -top) : 0);
  const y = (v) => h - 2 - ((Math.max(v, low) - low) / (top - low)) * (h - 6);
  const step = w / SIDE;
  c.fillStyle = theme.bar;
  bars.forEach((v, i) => c.fillRect(i * step + 0.5, Math.min(y(v), y(0)), step - 1, Math.abs(y(v) - y(0))));
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  if (!net) polyline(c, Array.from(byChance, (v, i) => [(i + 0.5) * step, y(v * sent)]), theme.soft, 1.5, [4, 4]);
  polyline(c, Array.from(line, (v, i) => [(i + 0.5) * step, y(v)]), theme.strong, 2);
}
return { default: it_ };
})();

// demos/golf.js
const m_demos_golf_js = (() => {
// Mini golf with a wave: a putt sends it round, over and through what stands on the green, and the cup soaks up what reaches it. When
// the wave has run its time somebody looks. Either the ball is in the cup, or it lies where it was found and is putted from there.

const { STORY, choice, define, range } = m_demos_kit_define_js;
const { disc, percent, polyline } = m_demos_kit_draw_js;
const { lay, table: drawTable } = m_demos_kit_field_js;
const { canvas } = m_demos_kit_pictures_js;
const { aim, clampTo, label, pulled } = m_demos_sandbox_js;
const { Table, count, soft } = m_demos_table_js;

const { abs, hypot, max, min } = Math;
const GREEN = { n: [256, 128], length: [57.6, 32], edge: 0, dt: 0.02, half: [24.5, 11.5], wall: 40, cup: 1.4, soak: 9, blur: 0.6, run: 14, pace: 2.8 };
const WALL = 40;

/** The holes: where the ball starts and the cup is, what stands between, par, and a putt that shows how it might be done. */
const HOLES = [
  { name: "Straight on", par: 2, tee: [-19, 0], cup: [15, 0], ground: () => 0, putt: [4.8, 0] },
  {
    name: "Off the bank", par: 3, tee: [-19, -6], cup: [17, -6], putt: [3.6, 3],
    ground: (x, y, over) => WALL * soft(abs(x + 1) - 0.8, over) * soft(y - 2.5, over),
  },
  {
    name: "Over the hill", par: 3, tee: [-19, 0], cup: [16, 0], putt: [4.7, 0], // the top is at 7.5
    ground: (x, y) => 7.5 * Math.exp(-((x - 1) ** 2) / 18 - y ** 2 / 60),
  },
  {
    name: "Through the wall", par: 4, tee: [-17, 0], cup: [13, 0], putt: [4.4, 0], // higher than any putt can climb, and thin
    ground: (x, y, over) => 16 * soft(abs(hypot(x - 13, y) - 4) - 0.17, over),
  },
  {
    name: "Two doors", par: 3, tee: [-19, 0], cup: [14, 0], putt: [4, 0],
    ground: (x, y, over) => WALL * soft(abs(x + 3) - 0.6, over) * (1 - soft(abs(abs(y) - 3.2) - 1.3, over)),
  },
  {
    name: "Pinball", par: 5, tee: [-20, 0], cup: [19, 0], putt: [4.8, 0.5],
    ground: (x, y, over) => {
      let v = 0;
      for (let i = 0; i < 4; i++) for (let j = -2; j <= 2; j++) v = max(v, WALL * soft(hypot(x + 9 - 6 * i, y - 6.4 * (j + (i & 1) / 2)) - 0.9, over));
      return v;
    },
  },
];
const holeOf = (name) => HOLES[name - 1];

/** Seconds the result stands before a show putt starts over, and before the ball can be putted again. */
const REST = 1.8;

/** The green with its clock, in seconds, and the score card. Until somebody putts it shows a putt of its own, over and over. */
class Golf {
  t = 0;
  constructor(params, { random }) {
    Object.assign(this, { random, params, card: {}, show: true });
    this.#open();
    this.#go(this.hole.putt);
  }
  get hole() {
    return holeOf(this.params.hole);
  }
  /** Sets up the hole with the ball on its tee. */
  #open() {
    const { half, cup, soak, dt } = GREEN;
    const { ground, cup: [a, b], tee } = this.hole;
    const table = (this.table = new Table(GREEN));
    const { grid } = table;
    const over = 0.35 * grid.dx;
    table.shape((x, y) => max(ground(x, y, over), WALL * soft(min(half[0] - abs(x), half[1] - abs(y)), over)));
    table.mask = new Float64Array(grid.size);
    for (let i = 0, q = 0; i < grid.nx; i++) for (let j = 0; j < grid.ny; j++, q++) table.mask[q] = Math.exp(-soak * dt * soft(hypot(grid.x[i] - a, grid.y[j] - b) - cup, over));
    const [k, l] = [half[0] + 1.4, half[1] + 1.4]; // what shows: the green and the wall round it
    const from = (g, v) => g.x.findIndex((it) => it > -v);
    const to = (g, v) => g.x.findLastIndex((it) => it < v) + 1;
    table.crop = { i0: from(grid.gx, k), i1: to(grid.gx, k), j0: from(grid.gy, l), j1: to(grid.gy, l) };
    this.strokes = 0;
    this.#place(tee);
    this.event = null;
  }
  #place(at) {
    this.ball = at;
    this.phase = "lie";
    this.since = 0;
    this.table.throwIn({ x: at[0], y: at[1], sigma: this.params.width });
    this.curve = [];
  }
  #go([kx, ky]) {
    this.table.throwIn({ x: this.ball[0], y: this.ball[1], kx, ky, sigma: this.params.width });
    Object.assign(this, { phase: "roll", since: 0, steps: 0, curve: [0], event: null });
  }
  /** A putt by hand. The first one takes the ball back to the tee and starts the count. */
  putt(kx, ky) {
    if (this.phase === "roll" && !this.show) return;
    if (this.show || this.phase === "in") {
      this.#open();
      this.show = false;
    }
    this.strokes++;
    this.#go([kx, ky]);
  }
  /** Looks for the ball, before its time if asked to. */
  look() {
    if (this.phase !== "roll") return;
    const { table, random, show } = this;
    const chance = table.lost;
    const at = table.find(GREEN.blur, random);
    this.since = 0;
    if (at) {
      this.event = { kind: "lies", chance, at: this.#free([at.x, at.y]) };
      this.phase = "found";
      if (!show) this.ball = this.event.at;
      return;
    }
    this.event = { kind: "in", chance };
    this.phase = "in";
    if (!show) this.card = { ...this.card, [this.params.hole]: this.strokes };
  }
  /** The nearest place where the ball can lie: not in a wall. */
  #free([x, y]) {
    const { grid, V } = this.table;
    let best = [Infinity, this.ball];
    for (let i = 0, q = 0; i < grid.nx; i++) {
      for (let j = 0; j < grid.ny; j++, q++) {
        if (V[q] > 5 || abs(grid.x[i]) > GREEN.half[0] - 1 || abs(grid.y[j]) > GREEN.half[1] - 1) continue;
        const d = hypot(grid.x[i] - x, grid.y[j] - y);
        if (d < best[0]) best = [d, [grid.x[i], grid.y[j]]];
      }
    }
    return best[1];
  }
  advance(by) {
    this.t += by;
    for (let left = by; left > 1e-9;) {
      if (this.phase === "lie" || (this.phase === "in" && !this.show)) return;
      const whole = this.phase === "roll" ? GREEN.run / GREEN.pace : REST;
      const go = min(left, whole - this.since);
      this.since += go;
      left -= go;
      if (this.phase === "roll") {
        const to = count(this.since * GREEN.pace, GREEN.dt);
        while (this.steps < to) {
          const next = min(10 - (this.steps % 10), to - this.steps);
          this.table.advance(next);
          this.steps += next;
          if (this.steps % 10 === 0) this.curve.push(this.table.lost);
        }
      }
      if (this.since < whole - 1e-9) continue;
      if (this.phase === "roll") this.look();
      else if (this.show) {
        this.#open();
        this.#go(this.hole.putt);
      } else this.#place(this.ball);
    }
  }
  set(params, changed) {
    this.params = params;
    if (changed.includes("hole") || this.show) {
      this.#open();
      if (this.show) this.#go(this.hole.putt);
    } else if (this.phase === "lie") this.#place(this.ball);
    return true;
  }
  /** Another go at this hole. */
  again() {
    this.show = false;
    const { [this.params.hole]: gone, ...card } = this.card;
    this.card = card;
    this.#open();
  }
  frame() {
    const { table, phase, ball, event, strokes, card, show, curve } = this;
    const { grid: { x, y, nx, ny, dx, dy }, crop, extent, version, V, lost } = table;
    const data = table.texture();
    let peak = 0;
    for (let q = 0; q < data.length; q += 2) peak = max(peak, data[q] ** 2 + data[q + 1] ** 2);
    return {
      grid: { x, y, nx, ny, dx, dy }, crop, extent, data, V: Float32Array.from(V), version, peak: Math.sqrt(peak),
      phase, ball, event, strokes, card, show, holed: phase === "roll" ? lost : event?.chance ?? 0, curve: curve.slice(), since: this.since, spare: [data],
    };
  }
}

// --- hands and picture --------------------------------------------------------------------------------------------------------------
/** The ball is putted towards the pointer: the further away, the harder. */
const from = ({ show, phase, ball }, { hole }) => (show || phase === "in" ? holeOf(hole).tee : ball);
const ready = ({ show, phase }) => show || phase !== "roll";
const hand = {
  down(p, state, view) {
    const on = lay(state.frame.extent, state);
    if (!on.inside(p.x, p.y) || !ready(state.frame)) return false;
    return this.move(p, state, view, true);
  },
  move(p, { frame, params, keep, ...state }, view, start = false) {
    if (!keep.draft && !start) return true;
    keep.draft = { from: from(frame, params), to: clampTo(frame.extent, lay(frame.extent, state).find(p.x, p.y)) };
    return true;
  },
  up(p, { params, keep }, view) {
    const { draft } = keep;
    keep.draft = null;
    if (!draft) return true;
    const { kx, ky } = pulled(draft, params.width);
    if (kx || ky) {
      view.act("putt", kx, ky);
      view.play();
    }
    return true;
  },
  cancel(p, { keep }) {
    keep.draft = null;
    return true;
  },
  leave(p, { keep }) {
    keep.draft = null;
    return true;
  },
  /** Arrow keys move the far end of the line, Enter putts. */
  key(key, { frame, params, keep, ...state }, view) {
    const step = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1] }[key];
    if (step && ready(frame)) {
      const start = from(frame, params);
      const { to } = keep.draft ?? { to: start };
      const [a, b] = lay(frame.extent, state).turned ? [step[1], -step[0]] : step;
      keep.draft = { from: start, to: clampTo(frame.extent, [to[0] + 0.7 * a, to[1] + 0.7 * b]) };
      return true;
    }
    if (key === "Escape") return this.cancel(null, { keep });
    if ((key !== "Enter" && key !== " ") || !keep.draft) return false;
    return this.up(null, { params, keep }, view);
  },
};

function draw(c, state) {
  const { frame, params, theme, keep } = state;
  const { phase, event, holed, since } = frame;
  const on = lay(frame.extent, state);
  const seen = phase === "found" || phase === "in" ? 0.5 : 1;
  drawTable(c, { ...frame, on, theme, keep, gain: 9 * seen * min(max(0.16 / max(frame.peak, 1e-3), 0.6), 2.4), tallest: 22 });
  const [x, y] = on.put(...holeOf(params.hole).cup);
  const r = GREEN.cup * on.k;
  disc(c, x, y, r, theme.veil(0.1 + 0.6 * Math.sqrt(holed)), theme.strong, 2);
  polyline(c, [[x, y], [x, y - 3.4 * on.k]], theme.strong, 1.5);
  c.beginPath();
  c.moveTo(x, y - 3.4 * on.k);
  c.lineTo(x + 1.5 * on.k, y - 2.85 * on.k);
  c.lineTo(x, y - 2.3 * on.k);
  c.closePath();
  c.fillStyle = theme.strong;
  c.fill();
  if (phase === "roll") label(c, on, theme, percent(holed), x, y + r + 17);
  if (phase === "in") {
    disc(c, x, y, r * (1.2 + 2 * min(since, 1)), null, theme.veil(max(1 - since, 0.25)), 2);
    label(c, on, theme, "In the cup", x, y + r + 17);
  }
  const lie = phase === "found" ? event.at : phase === "lie" ? frame.ball : null;
  if (lie) {
    const [u, v] = on.put(...lie);
    disc(c, u, v, 0.45 * on.k, theme.strong);
    if (phase === "found") {
      disc(c, u, v, on.k * (0.6 + 2 * min(since, 1)), null, theme.veil(max(0.9 - since, 0)), 2);
      label(c, on, theme, "Found here", u, v - on.k - 8);
    }
  }
  if (keep.draft) aim(c, on, theme, keep.draft, params.width);
}

/** The card, and under it how the chance of being in the cup has grown. */
function sheet(c, { frame, params, theme, w, h }) {
  const top = 46;
  const wide = (w - 1) / HOLES.length;
  c.textAlign = "center";
  HOLES.forEach(({ par }, i) => {
    const x = 0.5 + i * wide;
    if (i + 1 === params.hole) {
      c.fillStyle = theme.veil(0.12);
      c.fillRect(x, 0.5, wide, top - 4);
    }
    c.strokeStyle = theme.rule;
    c.lineWidth = 1;
    c.strokeRect(x, 0.5, wide, top - 4);
    c.fillStyle = theme.soft;
    c.fillText(`par ${par}`, x + wide / 2, 16);
    c.fillStyle = theme.ink;
    const done = frame.card[i + 1];
    c.fillText(done ? String(done) : i + 1 === params.hole && frame.strokes ? `${frame.strokes}…` : "–", x + wide / 2, 35);
  });
  const [y0, y1] = [top + 8, h - 2];
  polyline(c, [[0, y1], [w, y1]], theme.rule, 1);
  const n = GREEN.run / GREEN.dt / 10;
  const at = (v, i) => [(i / n) * w, y1 - v * (y1 - y0)];
  polyline(c, [[0, y0], [w, y0]], theme.line, 1, [3, 4]);
  if (frame.curve.length > 1) {
    polyline(c, frame.curve.map(at), theme.strong, 2);
    const [x, y] = at(frame.curve.at(-1), frame.curve.length - 1);
    disc(c, x, y, 4, theme.strong);
  }
}

const against = (strokes, par) => (strokes === 1 ? "A hole in one!" : ["Two under par.", "One under par.", "Par.", "One over par."][strokes - par + 2] ?? (strokes < par ? "Far under par." : `${strokes - par} over par.`));
const it_ = define({
  name: "golf",
  title: "Quantum mini golf",
  tab: "Mini golf",
  shape: "full",
  kind: "games",
  line: "Putt a wave over hills and through thin walls, then see whether it is in the cup.",
  thumb: { from: 0, to: 6.4, seconds: 6, width: 520, params: { hole: 5 } },
  params: {
    hole: choice("Hole", HOLES.map(({ name }, i) => [i + 1, name]), 1),
    width: range("Width of the ball", [0.8, 3, 0.1], 1.8, { text: (v) => v.toFixed(1) }),
  },
  clock: { unit: "s", step: 0.25, most: 0.1, pace: () => 1 },
  still: 3,
  heavy: true,
  simulate: (params, { random }) => new Golf(params, { random }),
  readings: ({ strokes, holed, card }) => ({ strokes, holed, done: Object.keys(card).length, total: Object.values(card).reduce((s, v) => s + v, 0) }),
  again: { label: "Back to the tee", act: "again", play: false },
  buttons: [
    { label: "Look now", act: "look", off: ({ phase, show }) => phase !== "roll" || show },
    { label: "Next hole", set: ({ hole }) => ({ hole: (hole % HOLES.length) + 1 }) },
  ],
  pictures: {
    stage: canvas(draw, {
      hand,
      label: "A mini golf green from above, with a wave rolling towards the cup. Press and pull: the ball is putted from where it lies towards your pointer. With the keyboard, arrow keys aim and Enter putts.",
    }),
    chart: canvas(sheet, { label: "The score card, and how the chance that the ball is in the cup has grown during this putt" }),
  },
  words: [
    "Press on the green and pull: a line runs from the ball to your pointer, and the longer it is, the harder the putt. Let go to putt.",
    STORY,
    "The cup soaks up whatever reaches it, and its number is the chance that the ball has dropped in. After five seconds somebody looks. You can also ask sooner.",
  ],
  tell: ({ show, phase, strokes, event, holed, card }, { hole }) => {
    const { name, par } = holeOf(hole);
    const done = Object.values(card);
    const over = Object.entries(card).reduce((s, [i, v]) => s + v - holeOf(i).par, 0);
    const extra = { 4: " Even the hardest putt has less energy than this wall is high, but the wall is thin.", 5: " It goes through both doors, and the cup is where the two waves agree." }[hole] ?? "";
    return {
      story: show
        ? `This is a show putt. Pull on the green to start for real.${extra}`
        : phase === "lie"
          ? `${name}, par ${par}.${strokes ? ` The ball lies where it was found. This will be stroke ${strokes + 1}.` : extra}`
          : phase === "roll"
            ? `Stroke ${strokes}. The ball is everywhere the wave is.`
            : phase === "in"
              ? `In the cup, with ${strokes === 1 ? "one stroke" : `${strokes} strokes`}. ${against(strokes, par)} The chance of it this time was ${percent(event.chance)}.`
              : `Not in the cup. The chance was ${percent(event.chance)}, and the ball turned up elsewhere.`,
      figure: [percent(holed), phase === "roll" ? "chance that it is in the cup" : "chance on this putt"],
      key: "Line: the chance that the ball is in the cup, over the five seconds of a putt.",
      rows: [
        ["Hole", `${hole} of ${HOLES.length}, par ${par}`],
        ["Strokes on this hole", show ? "–" : String(strokes)],
        ["Round so far", done.length ? `${done.reduce((s, v) => s + v, 0)}, ${over === 0 ? "level with par" : `${abs(over)} ${over > 0 ? "over" : "under"} par`}` : "–"],
      ],
    };
  },
  notes: [
    ["What is computed", "The Schrödinger equation in two dimensions on 32,768 points, with ħ and the mass set to 1. Walls and hills are its potential. Nothing rubs the ball, so it never slows down, and the wall round the green sends all of it back."],
    ["The cup", "The cup is a detector: a round spot of radius 1.4 that absorbs the wave. What it has absorbed by the end is the chance that the ball is in it. Nobody reads it before the end, which changes no chance."],
    ["Finding the ball", "If the cup is empty, the ball is found at one place, drawn from what is left of |ψ|², to within 0.6 units. The game then holds it still there, as a fresh wave of the width you chose. A real particle would need to be caught and cooled first."],
    ["Width of the ball", "A narrow ball has a wide spread of momentum, so it runs apart faster. A wide one keeps together longer but fits through less."],
  ],
});
return { default: it_, GREEN, HOLES, Golf };
})();

// demos/grover.js
const m_demos_grover_js = (() => {
// Grover's search over a floor of places: every place is a column as high as its amplitude and coloured by its phase, and beside them
// the same state as an arrow that two mirrors turn. The state between two steps is a real one too, so nothing here is filled in.

const qm = m_js_qmkit_js;
const { css, phaseColour } = m_demos_kit_colour_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { SANS, count, disc, percent, polyline } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;

const SHOWN = 2.2; // seconds that the result of a look stays up
const whole = (v, least) => Math.max(least, Math.round(v));
const searchOf = (p) => {
  const items = whole(p.items, 16);
  return qm.grover.search({ items, marked: Math.min(whole(p.marked, 1), items) });
};
const paceOf = (search) => Math.min(Math.max(search.best / 9, 0.55), 3);

class Hunt {
  t = 0;
  start = 0; // when the present search began
  found = null;
  looks = 0;
  hits = 0;
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.search = searchOf(params);
    const { items, marked } = this.search;
    const places = new Set();
    // The first right answer stands in the open, away from the edges, so that it is easy to follow.
    const side = Math.ceil(Math.sqrt(items));
    const inner = () => Math.floor(side * (0.25 + 0.5 * random()));
    places.add(Math.min(inner() * side + inner(), items - 1));
    while (places.size < marked) places.add(Math.min(Math.floor(random() * items), items - 1));
    this.places = [...places].sort((a, b) => a - b);
  }
  advance(by) {
    this.t += by;
    if (this.found && this.t >= this.start) this.found = null;
  }
  get steps() {
    return Math.max(this.t - this.start, 0);
  }
  /** Opens one place, drawn with the chances of this moment. The state is gone after that, so a new search follows. */
  look() {
    if (this.found) return;
    const { search, places } = this;
    const chance = search.success(this.steps);
    const hit = this.random() < chance || places.length === search.items;
    let place;
    if (hit) place = places[Math.floor(this.random() * places.length)];
    else {
      place = Math.floor(this.random() * (search.items - places.length));
      for (const p of places) if (place >= p) place++;
    }
    this.looks++;
    this.hits += hit ? 1 : 0;
    this.found = { place, hit, steps: this.steps, chance };
    this.start = this.t + SHOWN * paceOf(search);
  }
  frame() {
    const { search, places, steps, found, looks, hits } = this;
    const { items, marked, angle, best } = search;
    const a = search.amplitudes(steps);
    return {
      steps, items, places, angle, best, looks, hits, found: found && { ...found },
      marked: [a.marked.re, a.marked.im], rest: [a.rest.re, a.rest.im],
      success: marked * (a.marked.re ** 2 + a.marked.im ** 2), top: search.success(best), next: search.success(best + 1),
    };
  }
}

const it_ = define({
  name: "grover",
  title: "Grover's search",
  line: "A quantum computer finds one place out of a thousand in 25 steps.",
  thumb: { from: 0, to: 24, seconds: 8, width: 520 },
  params: {
    items: choice("Places to search", [[16, "16"], [64, "64"], [256, "256"], [1024, "1,024"]], 256),
    marked: range("Right answers among them", [1, 8, 1], 1),
  },
  presets: { "One step is enough": { items: 16, marked: 4 }, "A long search": { items: 1024, marked: 1 } },
  clock: { unit: "steps", step: 1, pace: (p) => paceOf(searchOf(p)) },
  still: (p) => Math.max(1, Math.round(0.62 * searchOf(p).best)),
  simulate: (p, more) => new Hunt(p, more),
  readings: ({ steps, success, best, top, looks, hits }) => ({ steps, success, best, top, looks, hits }),
  buttons: [{ label: "Look now", act: "look", off: ({ found }) => Boolean(found) }],
  pictures: {
    stage: canvas(draw, {
      label: "A floor with a column for every place, as high as its amplitude. The columns start level, and the one at the right answer grows. Beside it, the same state as an arrow on a circle that turns towards the right answers.",
    }),
    chart: canvas(chart, { label: "The chance of finding a right answer against the number of steps, which rises, falls and rises again" }),
  },
  words: [
    "One place out of many holds the right answer, and there is nothing to go by. The register starts in every place at once, all with the same amplitude. A step first turns over the sign of the right answer, then reflects every amplitude about their mean.",
    STORY,
  ],
  tell: ({ steps, items, places, best, success, top, looks, hits, found }) => {
    const M = places.length;
    const after = steps / Math.max(best, 1);
    const steady = `${count(best)} step${best === 1 ? "" : "s"}`;
    return {
      story: found
        ? found.hit
          ? "Found it. Looking leaves the register in the one place that was opened, so the next search starts from the beginning."
          : "Wrong place. A look opens only one, and it ends the search, so the next one starts from the beginning."
        : best === 0
          ? "So many of the places are right that a step cannot help. Just look."
          : after < 0.75
            ? `Each step moves a little amplitude from all the wrong places to ${M === 1 ? "the right one" : "the right ones"}. ${success < 0.5 ? "Look now and you will most likely find a wrong one." : `A look now would more likely than not find ${M === 1 ? "it" : "one"}, and at the best time it is likelier still.`}`
            : after < 1.2
              ? "Now is the time to look. Nearly all the amplitude stands at the right answer."
              : after < 2
                ? "Too long. The state has turned past the right answer, and every further step takes amplitude away from it."
                : "It goes round and round. Without knowing how many answers are right, you would not know when to stop.",
      figure: [percent(success), `chance that a look now finds ${M === 1 ? "it" : "one"}`],
      key: "That chance against the number of steps. Dashed: opening as many places one by one.",
      rows: [
        ["Steps so far", steps.toFixed(1)],
        ["Best time to look", `after ${steady}, at ${percent(top)}`],
        ["Opening places one by one", `${((items + 1) / (M + 1)).toFixed(1)} on average`],
        ["Your looks", looks ? `${count(hits)} of ${count(looks)} found ${M === 1 ? "it" : "one"}` : "none yet"],
      ],
    };
  },
  notes: [
    ["The model", "An ideal quantum computer, worked out here on an ordinary one. Grover's method (Physical Review Letters 79, 325, 1997) takes some (π/4)√N steps for one right place among N, and (π/4)√(N/M) for M of them. No quantum method can do it in far fewer."],
    ["Between the steps", "Colour is the phase of an amplitude. In the first half of a step the phase of the right answers turns by half a turn, and in the second half so does everything that differs from the even start. Each moment on the way is a state that the machine could really be in, and the chart follows it: turning a sign changes no chance, so the curve rests in the first half and moves in the second."],
    ["The arrow", "All the right places together make one direction and all the wrong ones the other, so the state is an arrow in a plane. Two mirrors make a turn: each step takes the arrow round by twice the angle it started at. While a mirror is at work the arrow is seen turning about it, from the side."],
  ],
});

// --- the pictures ---------------------------------------------------------------------------------------------------------------------
/** The three faces of a column that anyone sees, darker away from the light. */
const FACES = { dark: [1, 0.42, 0.2], light: [0.92, 0.6, 0.36] };

function draw(c, state) {
  const { frame, w, h, theme, room } = state;
  const { items, places, marked, rest, found, best, steps } = frame;
  const small = w < 620;
  const stacked = w < 1.15 * (h - room);
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - room - 12;
  const dial = stacked ? Math.min(0.17 * bottom, 0.2 * w) : Math.min(0.17 * w, 0.33 * bottom);
  const floor = stacked
    ? { x: gutter, y: 2 * dial + 62, w: w - 2 * gutter, h: bottom - 2 * dial - 62 }
    : { x: gutter, y: 26, w: w - 3 * gutter - 2 * dial - 70, h: bottom - 26 };
  field(c, state, floor);
  const at = stacked ? [w - gutter - dial - 34, dial + 34] : [w - gutter - dial - 34, 0.5 * bottom + 8];
  turning(c, state, at, dial);

  c.textBaseline = "alphabetic";
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  c.font = `600 ${small ? 17 : 20}px ${SANS}`;
  const done = found ? Math.floor(found.steps) : Math.floor(steps + 1e-9);
  c.fillText(found ? (found.hit ? "Found" : "Not here") : `${count(done)} step${done === 1 ? "" : "s"}`, gutter, 30);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  const part = steps - Math.floor(steps + 1e-9);
  const say = found
    ? [`after ${found.steps.toFixed(1)} steps,`, `at a chance of ${percent(found.chance)}`]
    : part < 1e-6 || best === 0 ? ["best to look", `after ${best}`] : part < 0.5 ? ["turning the sign", "of the right answer"] : ["reflecting", "about the mean"];
  say.forEach((line, i) => c.fillText(line, gutter, 50 + 17 * i));
}

function field(c, { theme, frame }, box) {
  const { items, places, marked, rest, found } = frame;
  const side = Math.ceil(Math.sqrt(items));
  const half = Math.min(box.w / 2, box.h * 0.62); // from the middle of the floor to its left and right corners
  const deep = 0.42 * half;
  const tall = box.h - 2 * deep;
  const [cx, top] = [box.x + box.w / 2, box.y + tall]; // the far corner of the floor
  const [a, b] = [half / side, deep / side];
  const at = (i, j, up = 0) => [cx + (i - j) * a, top + (i + j) * b - up];
  const face = (points) => points.forEach(([x, y], i) => c[i ? "lineTo" : "moveTo"](x, y));

  c.beginPath();
  face([at(0, 0), at(side, 0), at(side, side), at(0, side)]);
  c.closePath();
  c.fillStyle = theme.well;
  c.fill();
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.stroke();

  const right = new Set(places);
  const m = side > 24 ? 0.06 : 0.09; // the gap round a column
  const height = (z) => (z[0] ** 2 + z[1] ** 2) ** 0.5 * tall;
  // Brightness is the size of the amplitude, against the most that a right answer can have.
  const paints = (z, plain = false) => FACES[theme.name].map((g) => {
    if (plain) return theme.veil(g);
    const bright = 0.16 + 0.84 * Math.min(Math.hypot(...z) * Math.sqrt(places.length), 1) ** 0.8;
    return css(phaseColour(z[0], z[1]).map((v) => (theme.name === "dark" ? v * g * bright : 1 - (1 - v * g) * (0.35 + 0.65 * bright))));
  });
  // Columns on one diagonal never hide each other, so each diagonal goes in one go, from the back to the front.
  const columns = (cells, up, [lid, left, near]) => {
    if (!cells.length || up < 0.3) return;
    const faces = [
      [left, (i, j) => [at(i + m, j + 1 - m), at(i + 1 - m, j + 1 - m), at(i + 1 - m, j + 1 - m, up), at(i + m, j + 1 - m, up)]],
      [near, (i, j) => [at(i + 1 - m, j + m), at(i + 1 - m, j + 1 - m), at(i + 1 - m, j + 1 - m, up), at(i + 1 - m, j + m, up)]],
      [lid, (i, j) => [at(i + m, j + m, up), at(i + 1 - m, j + m, up), at(i + 1 - m, j + 1 - m, up), at(i + m, j + 1 - m, up)]],
    ];
    for (const [paint, corners] of faces) {
      c.beginPath();
      for (const [i, j] of cells) {
        face(corners(i, j));
        c.closePath();
      }
      c.fillStyle = paint;
      c.fill();
    }
  };
  const most = tall / Math.sqrt(places.length); // as high as a right answer can get
  const colours = [paints(rest), paints(found ? [1 / Math.sqrt(places.length), 0] : marked), paints([1, 0], true)];
  for (let d = 0; d <= 2 * (side - 1); d++) {
    const cells = [[], []];
    for (let i = Math.max(0, d - side + 1); i <= Math.min(d, side - 1); i++) {
      const place = i * side + d - i;
      if (place < items) cells[right.has(place) ? 1 : 0].push([i, d - i, place]);
    }
    if (found) {
      const here = cells.flat().filter(([, , place]) => place === found.place);
      for (const [i, j] of cells[1]) polyline(c, [at(i + 0.5, j + 0.5), at(i + 0.5, j + 0.5, most)], theme.rule, 1, [3, 4]);
      columns(here, tall, found.hit ? colours[1] : colours[2]);
      continue;
    }
    columns(cells[0], height(rest), colours[0]);
    for (const [i, j] of cells[1]) polyline(c, [at(i + 0.5, j + 0.5, height(marked)), at(i + 0.5, j + 0.5, most)], theme.soft, 1, [3, 4]);
    columns(cells[1], height(marked), colours[1]);
  }
}

/** The arrow of the whole state, between "all wrong" across and "all right" up. */
function turning(c, { theme, frame }, [x, y], r) {
  const { items, places, marked, rest, found, angle, steps } = frame;
  const M = places.length;
  const put = (u, v) => [x + u * r, y - v * r];
  disc(c, x, y, r, null, theme.rule, 1);
  polyline(c, [put(-1, 0), put(1, 0)], theme.line, 1);
  polyline(c, [put(0, -1), put(0, 1)], theme.line, 1);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textBaseline = "middle";
  c.textAlign = "center";
  c.fillText("right", x, y - r - 12);
  c.textAlign = "left";
  c.fillText("wrong", x + r + 6, y);
  if (found) {
    const to = found.hit ? [0, 1] : [1, 0];
    polyline(c, [[x, y], put(...to)], theme.strong, 3);
    disc(c, ...put(...to), 6, theme.strong);
    return;
  }
  const done = Math.floor(steps + 1e-9);
  const part = steps - done;
  // Where it stood after each whole step.
  for (let k = Math.max(0, done - 40); k <= done; k++) {
    const a = (2 * k + 1) * angle;
    polyline(c, [[x, y], put(Math.cos(a), Math.sin(a))], theme.veil(0.12 + 0.2 * (1 - (done - k) / 41) ** 3), 1.5);
  }
  if (part > 1e-6) {
    const mirror = part < 0.5 ? 0 : angle;
    const [u, v] = [Math.cos(mirror) * 1.08, Math.sin(mirror) * 1.08];
    polyline(c, [put(-u, -v), put(u, v)], theme.soft, 1.5, [6, 5]);
  }
  const tip = put(rest[0] * Math.sqrt(items - M), marked[0] * Math.sqrt(M));
  polyline(c, [[x, y], tip], theme.strong, 3);
  disc(c, ...tip, 5, theme.strong);
}

function chart(c, { frame, params, w, h, theme }) {
  const { steps, best, success, found } = frame;
  const search = searchOf(params);
  const end = Math.max(4, Math.ceil(2.4 * (search.best + 1)), Math.ceil(steps / 4) * 4);
  const [x, y] = [(k) => 5 + (k / end) * (w - 10), (v) => h - 5 - v * (h - 12)];
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  // Between two steps as well: turning a sign changes no chance, and the reflection does all of it.
  const each = Math.max(8, Math.ceil(240 / end));
  polyline(c, Array.from({ length: each * end + 1 }, (_, i) => [x(i / each), y(search.success(i / each))]), theme.soft, 1.5);
  polyline(c, Array.from({ length: end + 1 }, (_, k) => [x(k), y(search.classical(Math.min(k, search.items)))]), theme.soft, 1.5, [5, 5]);
  const every = Math.ceil(end / 60);
  for (let k = 0; k <= end; k += every) disc(c, x(k), y(search.success(k)), k === best ? 4 : 2.5, k === best ? theme.strong : theme.bar);
  if (!found) {
    polyline(c, [[x(steps), y(0)], [x(steps), y(success)]], theme.strong, 1.5);
    disc(c, x(steps), y(success), 4.5, theme.strong);
  }
}
return { default: it_, Hunt };
})();

// demos/hanbury-brown-twiss.js
const m_demos_hanbury_brown_twiss_js = (() => {
// Atoms of both isotopes of helium, shot after shot, landing on a detector. Every shot is drawn from the many-atom state itself, so the
// bunching is there to be counted and is never put in. The wave behind the bosons has colour; the atoms are only counts.

const qm = m_js_qmkit_js;
const { phaseColour } = m_demos_kit_colour_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { SANS, count, disc, pixels, polyline } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;

const HBAR = qm.units.SI.hbar;
const MASS = { four: 6.6464731e-27, three: 5.0082344e-27 }; // kg
const FIELD = 96; // points of the drawn wave, each way
const REACH = 2.5; // mm, how far apart pairs are counted
const BINS = 20;
const SWEEP = 0.55; // of a slow shot, the share in which its atoms arrive

/** The length over which atoms of this mass know of each other, in mm. */
const lengthOf = (kind, { size, fall }) => 1e3 * qm.hbt.length({ size: 1e-6 * size, t: 1e-3 * fall, m: MASS[kind], hbar: HBAR });

/** Plane waves on a square of side `side` that repeats, each filled `top·e^{−k²l²/2}` on average, so that pairs know of each other over l. */
function modes({ side, length, top }) {
  const unit = (2 * Math.PI) / side;
  const most = Math.ceil(Math.sqrt(2 * Math.log(1e6)) / (unit * length));
  const list = [];
  for (let i = -most; i <= most; i++) {
    for (let j = -most; j <= most; j++) {
      const filled = top * Math.exp(-(((i * i + j * j) * (unit * length) ** 2) / 2));
      if (filled > 1e-7) list.push([i, j, filled]);
    }
  }
  return { list, most, unit, side };
}
const normal = (random) => Math.sqrt(-2 * Math.log(1 - random())) * Math.cos(2 * Math.PI * random());
function poisson(mean, random) {
  let n = 0;
  for (let left = mean; ; n++) {
    left += Math.log(1 - random());
    if (left < 0) return n;
  }
}

/** Fermions: each wave holds one atom or none, and the atoms then fall where a Slater determinant of the full ones puts them. */
function fermions({ list, unit, side }, random) {
  const full = list.filter(([, , filled]) => random() < filled);
  const n = full.length;
  const wave = (x, y) => {
    const v = new Float64Array(2 * n);
    full.forEach(([i, j], k) => {
      const phase = unit * (i * x + j * y);
      v[2 * k] = Math.cos(phase);
      v[2 * k + 1] = Math.sin(phase);
    });
    return v;
  };
  const taken = []; // orthonormal directions that earlier atoms have used up
  const atoms = [];
  while (atoms.length < n) {
    const [x, y] = [side * random(), side * random()];
    const v = wave(x, y);
    const room = n * (1 - random());
    let used = 0;
    for (const e of taken) {
      let [re, im] = [0, 0];
      for (let k = 0; k < 2 * n; k += 2) {
        re += e[k] * v[k] + e[k + 1] * v[k + 1];
        im += e[k] * v[k + 1] - e[k + 1] * v[k];
      }
      used += re * re + im * im;
      if (used >= room) break;
    }
    if (used >= room) continue;
    atoms.push([x, y]);
    for (let pass = 0; pass < 2; pass++) {
      for (const e of taken) {
        let [re, im] = [0, 0];
        for (let k = 0; k < 2 * n; k += 2) {
          re += e[k] * v[k] + e[k + 1] * v[k + 1];
          im += e[k] * v[k + 1] - e[k + 1] * v[k];
        }
        for (let k = 0; k < 2 * n; k += 2) {
          v[k] -= re * e[k] - im * e[k + 1];
          v[k + 1] -= re * e[k + 1] + im * e[k];
        }
      }
    }
    const size = Math.sqrt(v.reduce((s, q) => s + q * q, 0));
    taken.push(v.map((q) => q / size));
  }
  return atoms;
}

/** Bosons: thermal light and thermal atoms alike are a wave with a random amplitude in each mode, and atoms fall by its brightness. */
function bosons({ list, most, unit, side }, random) {
  const wide = 2 * most + 1;
  const [re, im] = [new Float64Array(wide * wide), new Float64Array(wide * wide)];
  for (const [i, j, filled] of list) {
    const q = (i + most) * wide + j + most;
    re[q] = Math.sqrt(filled / 2) * normal(random);
    im[q] = Math.sqrt(filled / 2) * normal(random);
  }
  const turns = (x) => Float64Array.from({ length: 2 * wide }, (_, k) => (k % 2 ? Math.sin : Math.cos)(unit * ((k >> 1) - most) * x));
  /** The wave along a line of constant x, as amplitudes of its waves in y. */
  const line = (ex) => {
    const out = new Float64Array(2 * wide);
    for (let i = 0, q = 0; i < wide; i++) {
      const [c, s] = [ex[2 * i], ex[2 * i + 1]];
      for (let j = 0; j < wide; j++, q++) {
        out[2 * j] += c * re[q] - s * im[q];
        out[2 * j + 1] += c * im[q] + s * re[q];
      }
    }
    return out;
  };
  const at = (row, ey) => {
    let [a, b] = [0, 0];
    for (let j = 0; j < 2 * wide; j += 2) {
      a += row[j] * ey[j] - row[j + 1] * ey[j + 1];
      b += row[j] * ey[j + 1] + row[j + 1] * ey[j];
    }
    return [a, b];
  };
  const places = Array.from({ length: FIELD }, (_, i) => turns(((i + 0.5) * side) / FIELD));
  const field = new Float32Array(2 * FIELD * FIELD); // its mean square is the mean number of atoms
  const bright = new Float64Array(FIELD * FIELD);
  let mean = 0;
  places.forEach((ex, i) => {
    const row = line(ex);
    places.forEach((ey, j) => {
      const q = i * FIELD + j;
      const [a, b] = at(row, ey);
      field[2 * q] = a;
      field[2 * q + 1] = b;
      mean += bright[q] = (a * a + b * b) / FIELD ** 2;
    });
  });
  // More atoms than there are, cell by cell, and then only those that the wave's true brightness at their place lets through.
  const atoms = [];
  for (let i = 0; i < FIELD; i++) {
    for (let j = 0; j < FIELD; j++) {
      let top = 0.03 * (mean / FIELD ** 2);
      for (const di of [FIELD - 1, 0, 1]) for (const dj of [FIELD - 1, 0, 1]) top = Math.max(top, 1.3 * bright[((i + di) % FIELD) * FIELD + ((j + dj) % FIELD)]);
      for (let n = poisson(top, random); n > 0; n--) {
        const [x, y] = [((i + random()) * side) / FIELD, ((j + random()) * side) / FIELD];
        const [a, b] = at(line(turns(x)), turns(y));
        if (random() * top * FIELD ** 2 < a * a + b * b) atoms.push([x, y]);
      }
    }
  }
  // They came cell by cell, but no atom lands before another, so mix them before anyone watches them arrive.
  for (let i = atoms.length - 1; i > 0; i--) {
    const j = Math.floor((i + 1) * random());
    [atoms[i], atoms[j]] = [atoms[j], atoms[i]];
  }
  return { atoms, field };
}

/** Pairs by distance on a square that repeats. */
function pairs(atoms, side) {
  const out = new Array(BINS).fill(0);
  for (let i = 1; i < atoms.length; i++) {
    for (let j = 0; j < i; j++) {
      const [dx, dy] = [0, 1].map((k) => {
        const d = Math.abs(atoms[i][k] - atoms[j][k]);
        return Math.min(d, side - d);
      });
      const bin = Math.floor((Math.hypot(dx, dy) * BINS) / REACH);
      if (bin < BINS) out[bin]++;
    }
  }
  return out;
}

class Shots {
  t = 0;
  done = 0;
  constructor(params, { random = Math.random } = {}) {
    this.params = params;
    this.random = random;
    this.length = { four: lengthOf("four", params), three: lengthOf("three", params) };
    this.side = Math.min(16, 30 * this.length.three); // mm; tighter correlations are looked at from closer, so that a shot stays countable
    const top = params.crowd / 100;
    // The same number of atoms of each kind on the same area, so that nothing but their kind tells the two pictures apart.
    this.three = modes({ side: this.side, length: this.length.three, top });
    this.four = params.four === "condensate" ? null : modes({ side: this.side, length: this.length.four, top: top * (this.length.four / this.length.three) ** 2 });
    this.mean = {
      three: this.three.list.reduce((s, [, , f]) => s + f, 0),
      four: (this.four ?? this.three).list.reduce((s, [, , f]) => s + f, 0),
    };
    this.tally = {};
    for (const k of ["four", "three"]) this.tally[k] = { atoms: 0, sum: new Array(BINS).fill(0), squares: new Array(BINS).fill(0) };
    this.#next();
  }
  set(params, changed) {
    if (changed.some((k) => k !== "rate")) return false;
    this.params = params;
    return true;
  }
  #next() {
    this.last = this.shot;
    const { random, side } = this;
    let four;
    if (this.four) four = bosons(this.four, random);
    else {
      // Every atom of a condensate is in the one wave, which has one phase and is equally bright everywhere here.
      const phase = 2 * Math.PI * random();
      const size = Math.sqrt(this.mean.four);
      const field = new Float32Array(2 * FIELD * FIELD).map((_, k) => size * (k % 2 ? Math.sin(phase) : Math.cos(phase)));
      four = { atoms: Array.from({ length: poisson(this.mean.four, random) }, () => [side * random(), side * random()]), field };
    }
    const blur = this.params.blur / 1000;
    const seen = (atoms) => atoms.map((p) => p.map((v) => (((v + (blur ? blur * normal(random) : 0)) % side) + side) % side));
    this.shot = { four: seen(four.atoms), three: seen(fermions(this.three, random)), field: four.field };
  }
  advance(by) {
    this.t += by;
    while (this.done < Math.floor(this.t + 1e-9)) {
      this.done++;
      for (const k of ["four", "three"]) {
        const found = pairs(this.shot[k], this.side);
        this.tally[k].atoms += this.shot[k].length;
        found.forEach((v, i) => {
          this.tally[k].sum[i] += v;
          this.tally[k].squares[i] += v * v;
        });
      }
      this.#next();
    }
  }
  /** g⁽²⁾ in each bin with its error, from how much the shots differ among themselves. */
  measured(kind) {
    const { atoms, sum, squares } = this.tally[kind];
    const n = this.done;
    if (n < 3 || !atoms) return sum.map(() => ({ value: null, error: null }));
    return sum.map((s, i) => {
      const area = Math.PI * (REACH / BINS) ** 2 * ((i + 1) ** 2 - i ** 2);
      const alone = ((atoms / n / this.side) ** 2 * area) / 2; // pairs in a shot if the atoms were strangers
      const spread = Math.max(squares[i] / n - (s / n) ** 2, (s + 1) / (n * n));
      return { value: s / n / alone, error: Math.sqrt(spread / (n - 1)) / alone };
    });
  }
  frame() {
    const { t, done, side, length, params } = this;
    const s = t - done;
    const early = params.rate === 1 && s < 0.04 && this.last;
    const shot = early ? this.last : this.shot;
    const field = shot.field.slice();
    return {
      shots: done, side, length, field, shown: early || params.rate > 1 ? 1 : Math.min(1, s / SWEEP), four: shot.four, three: shot.three, mean: this.mean.three,
      measured: { four: this.measured("four"), three: this.measured("three") }, bright: this.mean.four, spare: [field],
    };
  }
}

const SIGNS = { thermal: "bosons", condensate: "coherent" };
const curve = (kind, { four, blur }, length) => (d) => qm.hbt.g2(d, { length: length[kind], statistics: kind === "three" ? "fermions" : SIGNS[four], blur: blur / 1000, axes: 2 });
/** The same, averaged over a bin as the counts are. */
const inBin = (g, i) => {
  const [a, b] = [(i * REACH) / BINS, ((i + 1) * REACH) / BINS];
  let [sum, all] = [0, 0];
  for (let k = 0; k < 16; k++) {
    const d = a + ((k + 0.5) * (b - a)) / 16;
    sum += d * g(d);
    all += d;
  }
  return sum / all;
};
/** The first quarter of a correlation length or so, as one number: nearest neighbours against strangers. */
const close = (measured) => {
  const used = measured.slice(0, 2).filter((m) => m.value !== null);
  if (!used.length) return null;
  const weights = used.map((_, i) => 2 * i + 1);
  const all = weights.reduce((a, b) => a + b, 0);
  return { value: used.reduce((s, m, i) => s + weights[i] * m.value, 0) / all, error: Math.sqrt(used.reduce((s, m, i) => s + (weights[i] * m.error) ** 2, 0)) / all };
};

const it_ = define({
  name: "hanbury-brown-twiss",
  title: "Hanbury Brown–Twiss",
  thumb: { from: 0, to: 40, seconds: 6, hold: 1, params: { rate: 10 }, width: 520 },
  line: "Helium-4 atoms land in clumps, and helium-3 atoms keep their distance.",
  params: {
    four: choice("The helium-4", [["thermal", "Just above condensing"], ["condensate", "A condensate"]], "thermal"),
    rate: choice("Shots each second", [[1, "1"], [10, "10"]], 1),
    size: range("Size of the source", [8, 18, 0.5], 12, { text: (v) => `${v.toFixed(1)} µm` }),
    fall: range("Time they fall", [250, 500, 1], 358, { text: (v) => `${Math.round(v)} ms` }),
    crowd: range("How full the fullest helium-3 state is", [20, 100, 1], 90, { text: (v) => `${Math.round(v)}%` }),
    blur: range("Blur of the detector", [0, 500, 10], 0, { text: (v) => `${Math.round(v)} µm` }),
  },
  presets: { "A bigger source": { size: 18 }, "Blurred away": { blur: 400 }, "Condense the helium-4": { four: "condensate", rate: 10 } },
  clock: { unit: "shots", step: 1, pace: (p) => p.rate, most: 2 },
  still: 60.9,
  heavy: true,
  simulate: (p, { random }) => new Shots(p, { random }),
  readings: ({ shots, length, measured }) => ({ shots, lengthFour: length.four, lengthThree: length.three, four: close(measured.four)?.value ?? null, three: close(measured.three)?.value ?? null }),

  pictures: {
    stage: canvas(draw, { label: "Two squares of a detector. On the left helium-4 atoms land in clumps on a patchy coloured wave, on the right helium-3 atoms land spread out. Beside them, how often two atoms land at each distance, against unrelated ones." }),
  },

  words: [STORY, "Hanbury Brown and Twiss first saw this with starlight, and sized up a star by it. Here the smaller the source, the farther apart two atoms can land and still know of each other."],
  tell: ({ shots, length, measured }, p) => {
    const [a, b] = [close(measured.four), close(measured.three)];
    const told = (m) => (m ? `${m.value.toFixed(2)} ± ${m.error.toFixed(2)}` : "after a few shots");
    const goal = (kind) => ((inBin(curve(kind, p, length), 0) + 3 * inBin(curve(kind, p, length), 1)) / 4).toFixed(2);
    return {
      story: p.blur >= length.four * 400
        ? "The detector smears each atom by as much as the atoms know of each other. The clumps and the gaps are still there, but hardly show. This is why the first experiments with helium saw only a few per cent."
        : p.four === "condensate"
          ? "In a condensate every atom is in the same wave, with one phase throughout. There are no brighter patches to land in, so its atoms fall like raindrops, independent of each other. The helium-3 still spreads out."
          : "Two helium-4 atoms are bosons and like to land together. Two helium-3 atoms are fermions and never land in the same place. Nothing pushes or pulls them: the atoms do not touch on the way down.",
      figure: [a ? a.value.toFixed(2) : "–", `helium-4 pairs within ${((2 * REACH) / BINS).toFixed(2)} mm, for each pair of strangers`],
      key: "White dots are atoms. The colour behind the helium-4 is the wave they are drawn from, a new one in every shot. No detector sees it.",
      rows: [
        ["Helium-4, counted", `${told(a)}, expected ${goal("four")}`],
        ["Helium-3, counted", `${told(b)}, expected ${goal("three")}`],
        ["Correlation length, helium-4", p.four === "condensate" ? "none" : `${length.four.toFixed(2)} mm`],
        ["Correlation length, helium-3", `${length.three.toFixed(2)} mm`],
        ["Shots so far", count(shots)],
      ],
    };
  },
  notes: [
    ["How a shot is made", "The atoms are an ideal gas, and each shot is one draw from its full many-atom state. For helium-3 every plane wave holds one atom or none, and the places follow from the Slater determinant of the full ones. For helium-4 every plane wave has a random amplitude, and atoms fall by the brightness of the sum. The curves are 1 ± exp(−d²/l²), and nothing in the draws knows about them."],
    ["The length", "Two atoms know of each other over l = ħt/ms, with t the time they fall, m the mass and s the size of the source. Helium-3 is lighter, so its length is 4/3 of that of helium-4. The settings start near those of Jeltes and others, who compared the two isotopes in 2007 (Nature 445, 402): a source 12 µm across that falls 63 cm. Schellekens and others saw the helium-4 bunch, and a condensate not, in 2005 (Science 310, 648)."],
    ["What is left out", "The squares show one thin slice in time from the middle of the cloud, as if the cloud were even there, and their edges wrap round. All the helium-3 has its spin the same way. Real clouds are far less crowded, so there are fewer pairs to count, but the curves are the same. The crowding of the helium-4 is set to give as many atoms as the helium-3."],
  ],
});

function draw(c, { frame, params, w, h, theme, keep, room }) {
  const { side, field, shown, length, measured, bright } = frame;
  const small = w < 620;
  const stacked = w < 1.25 * h;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - 26 - room;
  const top = 28;
  const gap = small ? 12 : 24;
  // Two squares and a chart: all in a row where there is room, and the chart below them where there is not.
  const square = stacked ? Math.min((w - 2 * gutter - gap) / 2, (bottom - top) * 0.56) : Math.min(bottom - top, (w - 2 * gutter) * 0.32);
  const y0 = stacked ? top : top + (bottom - top - square) / 2;
  const from = stacked ? (w - 2 * square - gap) / 2 : gutter;
  const dark = theme.name === "dark";
  c.font = `13px ${SANS}`;
  [["four", params.four === "condensate" && square > 170 ? "Helium-4, condensed" : "Helium-4", from], ["three", "Helium-3", from + square + gap]].forEach(([kind, name, x0]) => {
    c.fillStyle = theme.soft;
    c.textAlign = "left";
    c.fillText(name, x0, y0 - 10);
    if (kind === "four") {
      pixels(c, {
        width: FIELD, height: FIELD, at: [x0, y0, square, square], keep: (keep.wave ??= {}),
        fill: (out) => {
          for (let q = 0; q < FIELD * FIELD; q++) {
            const [i, j] = [q % FIELD, Math.floor(q / FIELD)]; // x runs across and y up
            const k = 2 * (i * FIELD + (FIELD - 1 - j));
            const [re, im] = [field[k], field[k + 1]];
            const glow = 0.62 * (1 - Math.exp((-0.9 * (re * re + im * im)) / bright));
            phaseColour(re, im).forEach((v, n) => (out[4 * q + n] = encode(dark ? v * glow : 1 - glow * 1.25 * (1 - v))));
            out[4 * q + 3] = 255;
          }
        },
      });
    }
    c.strokeStyle = theme.rule;
    c.lineWidth = 1;
    c.strokeRect(x0, y0, square, square);
    const atoms = frame[kind];
    const r = Math.min(3.4, Math.max(1.6, square / 95));
    for (let n = 0; n < atoms.length * shown; n++) {
      const [x, y] = atoms[n];
      const p = [x0 + (x / side) * square, y0 + square - (y / side) * square];
      if (kind === "four") disc(c, ...p, r + 1.2, theme.paper);
      disc(c, ...p, r, theme.strong);
    }
  });
  const ruler = side >= 8 ? 2 : 1;
  const long = (ruler / side) * square;
  const end = from + 2 * square + gap;
  polyline(c, [[end - long, y0 + square + 10], [end, y0 + square + 10]], theme.soft, 2);
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  c.textBaseline = "middle";
  c.fillText(`${ruler} mm`, end - long - 8, y0 + square + 11);

  // Pairs at each distance, against strangers.
  const left = stacked ? gutter + 26 : end + (small ? 36 : 64);
  const right = w - gutter - 4;
  const roof = stacked ? y0 + square + 48 : y0;
  const base = stacked ? bottom : y0 + square;
  const x = (d) => left + (d / REACH) * (right - left);
  const y = (g) => base - (Math.min(g, 2.3) / 2.3) * (base - roof);
  for (const g of [0, 1, 2]) {
    c.fillText(String(g), left - 8, y(g));
    polyline(c, [[left, y(g)], [right, y(g)]], g === 1 ? theme.rule : theme.line, 1, g === 1 ? [5, 5] : []);
  }
  c.textAlign = "left";
  c.textBaseline = "alphabetic";
  c.fillText(right - left > 170 ? "Pairs, against strangers" : "Pairs", left, roof - 10);
  for (const kind of ["four", "three"]) {
    const g = curve(kind, params, length);
    polyline(c, Array.from({ length: 101 }, (_, i) => [x((i * REACH) / 100), y(g((i * REACH) / 100))]), kind === "four" ? theme.strong : theme.soft, 1.5);
    measured[kind].forEach((m, i) => {
      if (m.value === null) return;
      const at = x(((i + 0.5) * REACH) / BINS);
      if (m.value - m.error < 2.3) polyline(c, [[at, y(m.value + m.error)], [at, y(Math.max(m.value - m.error, 0))]], kind === "four" ? theme.strong : theme.soft, 1.5);
      if (m.value > 2.3) return;
      if (kind === "four") disc(c, at, y(m.value), small ? 2.4 : 3.2, theme.strong);
      else disc(c, at, y(m.value), small ? 2.4 : 3.2, theme.paper, theme.soft, 1.5);
    });
  }
  c.textBaseline = "middle";
  const [high, low] = [y(curve("four", params, length)(0.12 * REACH)), y(curve("three", params, length)(0.1 * REACH))];
  c.textAlign = "left";
  if (right - left > 170) {
    c.fillStyle = theme.ink;
    c.fillText("helium-4", x(0.3 * REACH), Math.min(high, y(1) - 26));
    c.fillStyle = theme.soft;
    c.fillText("helium-3", x(0.3 * REACH), Math.max(low, y(1) + 26));
  }
  c.textAlign = "center";
  for (const d of [0, 1, 2]) c.fillText(d && (right - left > 170 || d === 2) ? `${d} mm` : String(d), x(d), base + 14);
}
const encode = (v) => 255 * (v <= 0.0031308 ? 12.92 * Math.max(v, 0) : 1.055 * Math.min(v, 1) ** (1 / 2.4) - 0.055);
return { default: it_, REACH, BINS, lengthOf, modes, fermions, bosons, pairs, Shots, inBin };
})();

// demos/hong-ou-mandel.js
const m_demos_hong_ou_mandel_js = (() => {
// Two particles meet at a beam splitter, pair by pair, while the delay between them is swept or set by hand. In greys: only counts here.

const qm = m_js_qmkit_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { SANS, count, disc, percent, polyline, signed } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;

const SIGMA = 0.01; // the packets' spread in frequency, in radians per femtosecond
const LIGHT = 0.299792458; // micrometres per femtosecond
const REACH = 300; // femtoseconds either way
const BINS = 41;
const SWEEP = 12; // seconds from one end to the other
const FLIGHT = 0.9; // seconds a drawn pair takes
const DRAWN = 1.6; // pairs drawn each second at most

const degrees = (v) => (v * Math.PI) / 180;
const delayOf = (bin) => -REACH + (2 * REACH * bin) / (BINS - 1);
const alike = (p) => (delay) => qm.hom.overlap(delay, { sigma: SIGMA, angle: degrees(p.angle), purity: p.purity / 100 });

/** Chances for one pair: a click on each side, both in the first output, both in the second. */
function chances(p, delay) {
  const reflectivity = p.reflectivity / 100;
  const overlap = alike(p)(delay);
  if (p.kind !== "laser") return Object.values(qm.hom.probabilities(overlap, { reflectivity, statistics: p.kind }));
  const apart = qm.hom.classical(overlap, { reflectivity }) / 2; // of the clicks that come in twos, half when nothing interferes
  return [apart, (1 - apart) / 2, (1 - apart) / 2];
}

class PairCount {
  due = 0;
  n = 0;
  place = 0; // how far along the sweep, from 0 to 2: there and back
  latest = [];
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.each = Array.from({ length: BINS }, () => [0, 0, 0]);
    this.#take(params);
  }
  #take(params) {
    this.params = params;
    this.every = Math.max(1, Math.ceil(params.rate / DRAWN));
    this.table = Array.from({ length: BINS }, (_, i) => chances(params, delayOf(i)));
    this.far = chances({ ...params, angle: 90 }, 0)[0];
  }
  /** The delay and how it moves are the experimenter's to change while the counting goes on. */
  set(params, changed) {
    if (!changed.every((k) => ["delay", "scan", "rate"].includes(k))) return false;
    this.#take(params);
    return true;
  }
  get t() {
    return this.due;
  }
  get bin() {
    const s = this.params.scan === "sweep" ? (this.place < 1 ? this.place : 2 - this.place) : (this.params.delay + REACH) / (2 * REACH);
    return Math.min(Math.max(Math.round(s * (BINS - 1)), 0), BINS - 1);
  }
  advance(by) {
    this.due += by;
    while (this.n < Math.floor(this.due + 1e-6)) {
      this.n++;
      const bin = this.bin;
      const [apart, first] = this.table[bin];
      const u = this.random();
      const outcome = u < apart ? 0 : u < apart + first ? 1 : 2;
      this.each[bin][outcome]++;
      if (this.n % this.every === 0) this.latest = [...this.latest.slice(-3), { n: this.n, outcome, bin, crossed: this.random() < 0.5 }];
      if (this.params.scan === "sweep") this.place = (this.place + 1 / (SWEEP * this.params.rate)) % 2;
    }
  }
  frame() {
    const { n, bin, each, latest, table, far } = this;
    const share = ([a, b, c]) => {
      const total = a + b + c;
      const mean = (a + 1) / (total + 2);
      return { total, value: total ? a / total : 0, error: Math.sqrt((mean * (1 - mean)) / (total + 3)) };
    };
    return { n, bin, delay: delayOf(bin), latest, far, measured: each.map(share), here: each[bin], expected: table.map((p) => p[0]) };
  }
}

const it_ = define({
  name: "hong-ou-mandel",
  title: "Hong–Ou–Mandel",
  line: "Two identical photons that meet at a half mirror leave it together.",
  thumb: { from: 200, to: 60000, log: true, hold: 1 },
  params: {
    kind: choice("What meets", [["bosons", "Two photons"], ["fermions", "Two fermions"], ["laser", "Two laser pulses"]], "bosons"),
    scan: choice("Delay", [["sweep", "Sweeps"], ["hold", "By hand"]], "sweep"),
    rate: choice("Pairs each second", [[2, "2"], [400, "400"], [20000, "20,000"]], 400),
    delay: range("Delay of the second one", [-REACH, REACH, 15], 0, { text: (v) => `${signed(v, 0)} fs, ${signed(LIGHT * v, 0)} µm`, off: (p) => p.scan === "sweep" }),
    angle: range("Angle between their polarisations", [0, 90, 1], 0, { text: (v) => `${Math.round(v)}°` }),
    purity: range("Purity of each packet", [20, 100, 1], 100, { text: (v) => `${Math.round(v)}%` }),
    reflectivity: range("Share the mirror reflects", [10, 90, 1], 50, { text: (v) => `${Math.round(v)}%` }),
  },
  clock: { unit: "pairs", step: 1, pace: (p) => p.rate },
  still: 60000,
  simulate: (p, { random }) => new PairCount(p, { random }),
  readings: ({ n, delay, measured, bin, expected }) => ({ n, delay, coincidence: measured[bin].value, error: measured[bin].error, expected: expected[bin] }),

  pictures: { stage: canvas(draw, { label: "Two particles meet at a half mirror with a detector on each side. Below, how often both detectors click, against the delay between the two." }) },

  words: [STORY, "One click on each side can happen in two ways: both went straight on, or both were reflected. If nothing could ever tell which, the two amplitudes add before they are squared. For photons at an even mirror they are equal and opposite."],
  tell: ({ n, bin, delay, measured, here, expected, far }, p) => {
    const overlap = alike(p)(delay);
    const m = measured[bin];
    const best = expected[(BINS - 1) / 2];
    return {
      story: p.kind === "fermions"
        ? "Fermions change the sign between the two ways, so the ways reinforce each other instead. Two alike fermions never leave by the same side, and the dip turns into a peak."
        : p.kind === "laser"
          ? "Two ordinary light pulses with a random phase between them also make a dip, because a wave that gets brighter on one side gets dimmer on the other. But it never goes below half the level far away. A deeper dip needs single photons."
          : p.angle > 80
            ? "Turned across each other, the photons could be told apart by their polarisation, whether or not anyone looks. The dip is gone."
            : p.purity < 70
              ? "Each photon's arrival jitters at random, more than its colour makes necessary. Then two photons are rarely in the same state even at zero delay, and the dip is only as deep as their purity."
              : "Far from zero delay each photon picks a side for itself, and half the pairs split up. As the two become alike, they start to leave together, and at zero delay they always do.",
      figure: [m.total >= 20 ? percent(m.value) : "–", `of pairs split up at ${signed(delay, 0)} fs${m.total >= 20 ? `, ± ${(100 * m.error).toFixed(1)}%` : ""}`],
      rows: [
        ["Expected at this delay", percent(expected[bin])],
        ["How alike the two are here", percent(overlap)],
        [p.kind === "fermions" ? "Height of the peak" : "Depth of the dip", percent(Math.abs(1 - best / far))],
        ["Pairs counted at this delay", count(here[0] + here[1] + here[2])],
        ["Pairs in all", count(n)],
      ],
    };
  },
  notes: [
    ["The model", "Two Gaussian packets of one colour, each lasting some 100 fs, meet at a mirror without losses. The detectors are perfect and much slower than the packets, as in every experiment of this kind. Each pair's outcome is drawn from the quantum probabilities. Hong, Ou and Mandel did this in 1987 (Physical Review Letters 59, 2044)."],
    ["Alike", "How alike two photons are is the overlap of their states, Tr ρ₁ρ₂. It sets the depth of the dip, times 2RT/(R² + T²) for a mirror that reflects a share R and passes T. Delay, colour, polarisation and purity all count, and it does not matter whether anyone checks."],
    ["The laser pulses", "Only events with two clicks are counted, in the limit of faint pulses with equal mean energy. Far from zero delay half of them fall on opposite sides. The dashed line is half of that level."],
  ],
});

function draw(c, { frame, params, t, w, h, theme, still, room }) {
  const { latest, measured, expected, bin, delay, far } = frame;
  const small = w < 620;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - 40 - room;
  const top = 14;
  const split = top + (bottom - top) * (small ? 0.4 : 0.46);

  // The mirror lies flat in the middle; one packet comes from above and one from below, and each side has a detector.
  const [mx, my] = [w / 2, (top + split) / 2 - 4];
  const [ax, ay] = [Math.min(w * 0.5 - gutter - 26, 230), (split - top) / 2 - 18];
  const legs = [[-1, -1], [-1, 1], [1, -1], [1, 1]];
  for (const [sx, sy] of legs) polyline(c, [[mx, my], [mx + sx * ax, my + sy * ay]], theme.line, 1);
  const wide = Math.min(46, ax * 0.3);
  polyline(c, [[mx - wide, my], [mx + wide, my]], theme.soft, 4);
  c.textBaseline = "middle";
  const pace = params.rate;
  const age = (pair) => (still ? 0.36 : (t - pair.n) / pace / FLIGHT);
  const shown = still ? latest.slice(-1) : latest;
  const landed = still ? null : latest.findLast((pair) => age(pair) >= 1 && age(pair) < 1.6);
  for (const [side, sy] of [[0, -1], [1, 1]]) {
    const [x, y] = [mx + ax, my + sy * ay];
    const clicks = landed ? (landed.outcome === 0 ? 1 : landed.outcome === side + 1 ? 2 : 0) : 0;
    c.beginPath();
    c.arc(x, y, 13, -Math.PI / 2, Math.PI / 2);
    c.closePath();
    c.fillStyle = clicks ? theme.strong : theme.well;
    c.fill();
    c.strokeStyle = theme.soft;
    c.lineWidth = 1.5;
    c.stroke();
    c.font = `600 15px ${SANS}`;
    c.textAlign = "left";
    c.fillStyle = theme.ink;
    if (clicks) c.fillText(clicks === 2 ? "2" : "1", x + 20, y);
  }
  // Where a packet is after a share s of the flight: the mirror is met at the half, by the first one.
  const lag = (delay / REACH) * 0.16;
  const blob = (x, y, angle, strength = 1) => {
    // A packet is longer, not wider, when its arrival is less certain.
    const long = 9 + 5 / Math.sqrt(params.purity / 100);
    for (const [k, a] of [[1.7, 0.16], [1.2, 0.3], [0.7, 0.85]]) {
      c.beginPath();
      c.ellipse(x, y, long * k, 6 * k, angle, 0, 2 * Math.PI);
      c.fillStyle = theme.veil(a * strength);
      c.fill();
    }
  };
  for (const pair of shown) {
    const s = age(pair);
    if (s < 0 || s >= 1.08) continue;
    const slope = Math.atan2(ay, ax);
    [[-1, 0], [1, 1]].forEach(([sy, i]) => {
      const u = 2 * (s - (i ? lag / 2 : -lag / 2)) - 1; // from −1 at the source through 0 at the mirror to 1 at the detector
      if (u < -1 || u > 1) return;
      if (u < 0) return blob(mx + u * ax, my - u * sy * ay, -sy * slope);
      // Behind the mirror a packet is in both arms until a detector finds it.
      for (const out of [-1, 1]) blob(mx + u * ax, my + u * out * ay, out * slope, 0.5);
    });
  }
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  if (!small || w > 360) c.fillText("half mirror", mx + wide + 12, my);

  // How often both sides click, against the delay.
  const left = gutter + 40;
  const right = w - gutter;
  const roof = split + 22;
  const x = (d) => left + ((d + REACH) / (2 * REACH)) * (right - left);
  const y = (v) => bottom - v * (bottom - roof);
  c.textAlign = "right";
  for (const v of [0, 0.5, 1]) {
    c.fillStyle = theme.soft;
    c.fillText(`${100 * v}%`, left - 10, y(v));
    polyline(c, [[left, y(v)], [right, y(v)]], theme.line, 1);
  }
  c.textAlign = "left";
  c.fillText("Pairs that split up", left, roof - 14);
  if (params.kind !== "fermions") polyline(c, [[left, y(far / 2)], [right, y(far / 2)]], theme.soft, 1.5, [5, 5]);
  if (params.kind !== "fermions" && !small) {
    c.textAlign = "right";
    c.fillText("the lowest that light pulses reach", right, y(far / 2) - 10);
  }
  polyline(c, [[x(delay), y(0)], [x(delay), roof - 4]], theme.rule, 1);
  const smooth = alike(params);
  polyline(c, Array.from({ length: 201 }, (_, i) => {
    const d = -REACH + (i * REACH) / 100;
    return [x(d), y(chanceApart(params, smooth(d)))];
  }), theme.soft, 1.5);
  measured.forEach((m, i) => {
    if (!m.total) return;
    const at = x(delayOf(i));
    const mean = m.value;
    polyline(c, [[at, y(Math.min(mean + m.error, 1))], [at, y(Math.max(mean - m.error, 0))]], theme.strong, 1.5);
    disc(c, at, y(mean), i === bin ? 5 : small ? 2.5 : 3.2, theme.strong);
  });
  c.textAlign = "center";
  c.fillStyle = theme.soft;
  for (const d of [-300, -150, 0, 150, 300]) c.fillText(`${signed(d, 0)}${d === 0 ? " fs" : ""}`, Math.min(Math.max(x(d), left + 12), right - 14), bottom + 16);
}
function chanceApart({ kind, reflectivity }, overlap) {
  const R = { reflectivity: reflectivity / 100 };
  return kind === "laser" ? qm.hom.classical(overlap, R) / 2 : qm.hom.probabilities(overlap, { ...R, statistics: kind }).coincidence;
}
return { default: it_, BINS, delayOf, chances, PairCount };
})();

// demos/hydrogen.js
const m_demos_hydrogen_js = (() => {
// Hydrogen's electron in one state or two at once, as a cloud coloured by phase.

const { STORY, choice, define, range } = m_demos_kit_define_js;
const { disc, pixels, polyline } = m_demos_kit_draw_js;
const { canvas, cloud } = m_demos_kit_pictures_js;
const { paint } = m_demos_kit_plain_js;
const { AtomRun, atomicUnits } = m_demos_sim_js;

const units = atomicUnits();
const NAMES = [["1s", "1s"], ["2s", "2s"], ["2p0", "2p₀"], ["2p1", "2p₁"], ["3p0", "3p₀"], ["3d0", "3d₀"], ["3d1", "3d₁"], ["3d2", "3d₂"], ["4f0", "4f₀"], ["4f2", "4f₂"]];
const single = (p) => p.second === "none" || p.second === p.first;
const swingOf = (atom) => (atom.swing ? Math.max(...atom.swing.map((v) => Math.hypot(v.re, v.im))) : 0);
const femtoseconds = (atom) => atom.period && atom.period * units.time;
const nanometres = (atom) => units.hc / (Math.abs(atom.turn) * units.energy);

const it_ = define({
  name: "hydrogen",
  title: "Hydrogen",
  line: "In a mix of two states the electron's cloud swings from side to side.",
  thumb: { from: 0, to: 1, fade: 0 },
  params: {
    first: choice("One state", NAMES, "2p0"),
    second: choice("Plus another", [["none", "None"], ...NAMES], "3d0"),
    share: range("Share of the second", [5, 95, 5], 50, { text: (v, p) => (single(p) ? "" : `${Math.round(v)}%`), off: single }),
  },
  // One swing takes 4.5 seconds to watch, whatever its real length. A single energy has nothing to count.
  clock: { unit: "beats", step: 0.05, pace: (p, run) => (run.atom.period ? 1 / 4.5 : 0) },
  still: 0.15,
  simulate: (params) => new AtomRun(params),
  readings: ({ atom, mean }) => ({ energies: atom.energies.map((e) => e * units.energy), period: femtoseconds(atom), swing: swingOf(atom), x: mean[0], z: mean[2] }),
  again: { label: "Straighten the view", straighten: true },
  pictures: {
    stage: cloud(({ frame: { atom, beat } }) => ({ atom, beat, pins: [{ text: "z", at: [0, 0, 0.78] }] }), slice, {
      home: () => ({ yaw: 0.45, pitch: 0.2 }),
      spin: 0.1, // radians a second, while it plays
      label: "The electron of a hydrogen atom as a glowing cloud, coloured by phase. Arrow keys turn the view.",
      flatLabel: "A slice through a hydrogen atom, with the electron's wavefunction coloured by phase.",
      flatNotice: "No WebGL 2 in this browser, so this is a slice through the nucleus, with x across and z up.",
    }),
    chart: canvas(chart, { label: "The electron's mean position along z and x over one beat" }),
  },
  words: [STORY, "The electron is a cloud of possible places. Opposite colours have opposite sign, and where they meet the electron is never found."],
  tell: ({ atom, alone, mean }) => {
    const swing = swingOf(atom);
    const fs = femtoseconds(atom);
    const off = Math.hypot(...mean);
    const nm = fs && nanometres(atom);
    return {
      story: alone
        ? "In a state of one energy only the phase turns, all of it together, so the cloud stands still for ever. Its colour still shows how the phase winds round the atom."
        : !fs
          ? "Both states have the same energy, so they never slip out of step. The cloud stays lopsided and still, which is how an electric field deforms an atom."
          : swing > 1e-9
            ? "Two energies at once, and the cloud swings from side to side. The moving charge is a tiny aerial, and it swings at exactly the frequency of the light the atom gives off when it drops from one level to the other."
            : "The cloud changes shape as the two states slip past each other, but its middle never moves. With no swinging charge, this jump gives off almost no light: it is a forbidden one.",
      figure: fs ? [fs.toFixed(fs < 1 ? 3 : 2), "femtoseconds for one full beat"] : ["still", alone ? "one energy, so nothing beats" : "the two energies are equal"],
      key: "The electron's mean position over one beat. Line: along z. Dashed: along x.",
      rows: [
        ["Energies", [...new Set(atom.energies.map((e) => `−${Math.abs(e * units.energy).toFixed(2)} eV`))].join(" and ")],
        ["Light of the same frequency", fs ? `${nm.toFixed(nm < 200 ? 1 : 0)} nm` : "none"],
        ["Swing of the mean position", fs ? (swing > 1e-9 ? `${swing.toFixed(2)} a₀ either way` : "none") : off > 1e-9 ? `none, it stays ${off.toFixed(2)} a₀ off centre` : "none"],
        ["Width of the cloud shown", `${Math.round(2 * atom.radius)} a₀, or ${(2 * atom.radius * units.length).toFixed(1)} nm`],
      ],
    };
  },
  notes: [
    ["The states", "Exact states of an electron round a fixed nucleus, without spin or relativity. The small numbers are m, the turns of phase round z."],
    ["The picture", "Brightness follows |ψ|², counted from its value where the electron is likeliest to be, so the bright centre of an s state is cut short. The phase that both states share is taken out."],
    ["Time", "One beat is slowed down to 4.5 seconds, whatever its real length."],
  ],
});

/** Without WebGL 2: the plane through the nucleus that holds x and z, as a square in the middle. */
function slice(c, { frame: { atom, at }, look, keep }, [width, height]) {
  const n = 180;
  const side = Math.min(width, height) * 0.96;
  const rows = atom.slice(at, n);
  const up = new Float32Array(rows.length); // its rows run up from the bottom, and a picture's run down
  for (let j = 0; j < n; j++) up.set(rows.subarray(2 * n * j, 2 * n * (j + 1)), 2 * n * (n - 1 - j));
  pixels(c, {
    width: n, height: n, at: [(width - side) / 2, (height - side) / 2, side, side], keep,
    fill: (out) => paint(up, out, { gain: 3.2, size: (v) => v, look }),
  });
  return [{ text: "z", at: [0.5, 0.035] }];
}

function chart(c, { frame: { atom, mean }, t, theme, w, h }) {
  const top = Math.max(swingOf(atom) * 1.15, 1e-3 * atom.radius);
  const y = (v) => h / 2 - (v / top) * (h / 2 - 3);
  polyline(c, [[0, h / 2], [w, h / 2]], theme.rule, 1);
  const curve = (axis) => Array.from({ length: 161 }, (_, i) => [(i / 160) * w, y(atom.mean((i / 160) * (atom.period ?? 0))[axis])]);
  polyline(c, curve(0), theme.soft, 2, [5, 5]);
  polyline(c, curve(2), theme.strong, 2);
  if (!atom.period) return;
  const x = (t % 1) * w;
  polyline(c, [[x, 0], [x, h]], theme.veil(0.45), 1);
  disc(c, x, y(mean[0]), 4.5, theme.soft);
  disc(c, x, y(mean[2]), 4.5, theme.strong);
}
return { default: it_ };
})();

// demos/ladder.js
const m_demos_ladder_js = (() => {
// A cloud of helium flown through one Bragg pulse after another, along the lattice: how much of it ends up in each momentum state, how
// that depends on the phase of the light, and where the cloud is on the way. Nothing in here draws.
//
// Seen from halfway between the first two momentum states, an atom has the momentum (2r − 1 + q)ħk. The whole number r is its rung, which
// only pulses change. The rest, q, comes from the spread of velocities in the cloud and never changes. So a pulse is one matrix between
// rungs for each q, worked out by qm.bragg with every order kept, and between two pulses a rung only turns its phase at a rate of its own.
// Times are in µs and places in µm.

const qm = m_js_qmkit_js;
const { pulseOf, scales, solve } = m_demos_bragg_js;

const { PI, abs, cos, sin, sqrt, max, min, ceil, exp, atan2 } = Math;
const G = 9.80665e-6; // µm/µs²
const RUNGS = { low: -3, high: 4 };
const R = RUNGS.high - RUNGS.low + 1;
const WIDE = 4; // the cloud is followed this many widths of its velocity spread to either side
const NODES = 41; // velocities at which a pulse is worked out. Between them its matrix is a polynomial
/** Rung r as a place in a list, and the momentum that goes with it, in ħk. */
const place = (r) => r - RUNGS.low;
const momentum = (r) => 2 * r - 1;
const fresh = (n) => ({ re: Array.from({ length: R }, () => new Float64Array(n)), im: Array.from({ length: R }, () => new Float64Array(n)) });

/**
 * `window` is how much of space the picture of the cloud can hold, in µm, on `points` points. Clouds a whole window apart would seem to
 * meet, in the picture and in the fringe alike, because the velocities are that far apart. `fine` puts more of them in between, for loops
 * that many times as wide.
 */
class Ladder {
  #matrices = new Map();
  #pulses = {};
  constructor({ atom = "he4", angle = 90, duration = 10, spread = 2, window = 460, points = 512, fine = 1 } = {}) {
    this.p = { atom, angle, duration, spread, order: 1, shape: "gaussian", drive: "rabi", rabi: 1, detuning: 0 };
    const s = scales(this.p);
    Object.assign(this, { duration, points, fine, window, sigma: s.spread, rate: s.perMicrosecond, k: 1e-6 * s.k, recoil: 1e6 * s.recoil * 1e-6 }); // recoil in µm/µs
    this.dq = (2 * PI) / (this.k * window * fine);
    this.dx = window / points;
    this.half = max(ceil((WIDE * this.sigma) / this.dq), 1);
    if (2 * this.half + 1 > points * fine) throw new RangeError(`${points} points are too few for a spread of ${spread} mm/s in a window of ${window} µm`);
    this.n = 2 * this.half + 1;
    this.q = Float64Array.from({ length: this.n }, (_, j) => (j - this.half) * this.dq);
    const raw = this.q.map((q) => exp((-q * q) / (2 * this.sigma * this.sigma)));
    const all = raw.reduce((a, b) => a + b, 0);
    this.weight = raw.map((w) => w / all);
    // Chebyshev points over those velocities, and what each one counts for at each velocity.
    const reach = this.half * this.dq;
    this.nodes = Float64Array.from({ length: NODES }, (_, i) => reach * cos((PI * (i + 0.5)) / NODES));
    const bary = this.nodes.map((_, i) => (i % 2 ? -1 : 1) * sin((PI * (i + 0.5)) / NODES));
    this.mix = Array.from(this.q, (q) => {
      const hit = this.nodes.findIndex((x) => abs(x - q) < 1e-14);
      if (hit >= 0) return Float64Array.from(this.nodes, (_, i) => +(i === hit));
      const parts = bary.map((b, i) => b / (q - this.nodes[i]));
      const sum = parts.reduce((a, b) => a + b, 0);
      return parts.map((v) => v / sum);
    });
  }
  /** The width in µm that the cloud starts with: the least that its spread of velocities allows. */
  get size() {
    return 1 / (2 * this.sigma * this.k);
  }
  /** The pulse that turns an atom at rest in the lattice over, or half of the way. */
  pulse(kind) {
    return (this.#pulses[kind] ??= pulseOf(this.p, { rabi: solve({ ...this.p, spread: 0 }, kind).rabi, step: 0.12 }));
  }
  rabi(kind) {
    return (this.pulse(kind).rabi * this.rate * 1e3) / (2 * PI); // kHz
  }
  /**
   * What a pulse makes of an atom that is `s` rungs above the lower one of its pair: for each rung above that one again, a list of numbers
   * over q. The phase that each rung turns by itself is taken out, before the middle of the pulse and after it.
   */
  #column(kind, s) {
    const key = `${kind} ${s}`;
    const had = this.#matrices.get(key);
    if (had) return had;
    const out = new Map();
    if (s <= 0) {
      // Mirrored in space, the lower rung of the pair is the upper one, and q is −q.
      for (const [to, { re, im }] of this.#column(kind, 1 - s)) out.set(1 - to, { re: re.toReversed(), im: im.toReversed() });
    } else {
      const pulse = this.pulse(kind);
      const found = Array.from(this.nodes, (q) => {
        const { orders, re, im } = pulse.amplitudes(q + 2 * s);
        const turn = (to) => (2 * to - 1 + q) ** 2 * pulse.end;
        return new Map(Array.from(orders, (m, i) => {
          const to = (m + 1) / 2 + s;
          const a = turn(to) + turn(s);
          return [to, [re[i] * cos(a) - im[i] * sin(a), re[i] * sin(a) + im[i] * cos(a)]];
        }));
      });
      for (let to = s - R; to <= s + R; to++) {
        const v = found.map((it) => it.get(to) ?? [0, 0]);
        if (v.every(([a, b]) => a * a + b * b < 1e-12)) continue;
        const [re, im] = [new Float64Array(this.n), new Float64Array(this.n)];
        this.mix.forEach((row, j) => row.forEach((c, i) => {
          re[j] += c * v[i][0];
          im[j] += c * v[i][1];
        }));
        out.set(to, { re, im });
      }
    }
    this.#matrices.set(key, out);
    return out;
  }
  /** The share of atoms with q = 0 that a pulse takes from rung `r` to `to`, as an amplitude [re, im] without the phases of the way. */
  amplitude({ kind, pair }, r, to) {
    const it = this.#column(kind, r - pair).get(to - pair);
    return it ? [it.re[this.half], it.im[this.half]] : [0, 0];
  }
  /** A cloud on one rung that is at x = 0 at the time `at`, and smallest at `smallest`. */
  start(r, { at = 0, smallest = 0 } = {}) {
    const cloud = fresh(this.n);
    this.q.forEach((q, j) => {
      const a = this.rate * (2 * momentum(r) * q * at + q * q * smallest);
      cloud.re[place(r)][j] = cos(a);
      cloud.im[place(r)][j] = sin(a);
    });
    return cloud;
  }
  /** What a pulse { kind, pair, t } makes of a cloud. It joins the rungs `pair` and `pair + 1`, and `phase` is that of its light. */
  hit(cloud, { kind, pair, t }, phase = 0, only = null) {
    const { n, q, rate } = this;
    const out = fresh(n);
    for (let i = 0; i < R; i++) {
      if (only !== null && only !== i) continue;
      const [a, b] = [cloud.re[i], cloud.im[i]];
      if (!a.some((v, j) => v * v + b[j] * b[j] > 1e-14)) continue;
      const from = i + RUNGS.low - pair;
      for (const [to, { re, im }] of this.#column(kind, from)) {
        const f = place(to + pair);
        if (f < 0 || f >= R) continue;
        const [c, d] = [out.re[f], out.im[f]];
        // (2·to − 1 + q)² − (2·from − 1 + q)² is a constant and a multiple of q.
        const gap = 4 * (to - from);
        const still = (to + from - 1) * gap * t * rate + phase * (to - from);
        for (let j = 0; j < n; j++) {
          const w = still + gap * q[j] * t * rate;
          const [x, y] = [cos(w), sin(w)];
          const u = re[j] * x - im[j] * y;
          const v = re[j] * y + im[j] * x;
          c[j] += u * a[j] - v * b[j];
          d[j] += u * b[j] + v * a[j];
        }
      }
    }
    return out;
  }
  /** The cloud before the first pulse and after each one. The light's phase is that of the last. */
  fly(cloud, pulses, phase = 0) {
    const all = [cloud];
    pulses.forEach((it, i) => all.push(this.hit(all[i], it, i === pulses.length - 1 ? phase : 0)));
    return all;
  }
  /** The share of the cloud on each rung, in order from RUNGS.low. */
  shares({ re, im }) {
    return re.map((a, i) => a.reduce((sum, v, j) => sum + this.weight[j] * (v * v + im[i][j] ** 2), 0));
  }
  /** Σ over velocities of a·b*, for one rung of one cloud with one of another. */
  overlap(a, i, b, k) {
    let [x, y] = [0, 0];
    for (let j = 0; j < this.n; j++) {
      x += this.weight[j] * (a.re[i][j] * b.re[k][j] + a.im[i][j] * b.im[k][j]);
      y += this.weight[j] * (a.im[i][j] * b.re[k][j] - a.re[i][j] * b.im[k][j]);
    }
    return [x, y];
  }
  /**
   * How the shares after a pulse depend on the phase of its light, for a cloud as it is before that pulse. Gives a function of the phase.
   * Each output is a sum over pairs of rungs that lead there, and the phase turns a pair by how many rungs it is apart.
   */
  fringe(before, pulse) {
    const parts = Array.from({ length: R }, (_, i) => this.hit(before, pulse, 0, i));
    const used = parts.map((_, i) => i).filter((i) => before.re[i].some((v, j) => v * v + before.im[i][j] ** 2 > 1e-10));
    const terms = Array.from({ length: R }, (_, f) => {
      const apart = Array.from({ length: R }, () => [0, 0]);
      for (const a of used) {
        for (const b of used) {
          if (b > a) continue;
          const [x, y] = this.overlap(parts[a], f, parts[b], f);
          const twice = a === b ? 1 : 2;
          apart[a - b][0] += twice * x;
          apart[a - b][1] += twice * y;
        }
      }
      return apart;
    });
    return (phase) => terms.map((apart) => apart.reduce((sum, [x, y], d) => sum + x * cos(d * phase) + y * sin(d * phase), 0));
  }
  /**
   * |ψ|² of a cloud at the time `t`, and at `count` times in all that are `by` apart, on `points` places `dx` apart, from −window/2 up. It is
   * added to `out` from the row `at` on, three numbers a place: how much there is, and that times e^{iφ}, with φ the phase of its envelope.
   * Different rungs do not interfere in it, because their fringes are half a micrometre apart. With `all` it holds `fine` windows of space,
   * and as many times more places.
   */
  look({ re, im }, t, out, at = 0, scale = 1, { by = 0, count = 1, all = false } = {}) {
    const { n, q, rate, weight } = this;
    const N = this.points * (all ? this.fine : 1);
    const skip = all ? 1 : this.fine; // every so many of the velocities
    const first = this.half % skip;
    const [a, b] = [new Float64Array(N), new Float64Array(N)];
    const [x, y, c, s] = Array.from({ length: 4 }, () => new Float64Array(n));
    for (let i = 0; i < R; i++) {
      const p = 2 * momentum(i + RUNGS.low);
      let some = 0;
      for (let j = first; j < n; j += skip) {
        const turn = -(p + q[j]) * q[j] * rate;
        const u = scale * sqrt((weight[j] * skip) / N); // so that all places add up to 1
        const [k, l] = [u * cos(turn * t), u * sin(turn * t)];
        x[j] = re[i][j] * k - im[i][j] * l;
        y[j] = re[i][j] * l + im[i][j] * k;
        c[j] = cos(turn * by);
        s[j] = sin(turn * by);
        some += x[j] * x[j] + y[j] * y[j];
      }
      if (some * N < 1e-4) continue;
      for (let row = 0; row < count; row++) {
        a.fill(0);
        b.fill(0);
        for (let j = first; j < n; j += skip) {
          const back = (this.half - j) / skip;
          const k = back < 0 ? back + N : back; // the transform has e^{−iqx}, so q goes in backwards
          const v = x[j];
          a[k] = v;
          b[k] = y[j];
          x[j] = v * c[j] - y[j] * s[j];
          y[j] = v * s[j] + y[j] * c[j];
        }
        qm.fft(a, b);
        for (let l = 0, o = 3 * N * (at + row); l < N; l++, o += 3) {
          const m = l < N / 2 ? l + N / 2 : l - N / 2;
          const d = a[m] * a[m] + b[m] * b[m];
          if (d < 1e-12) continue;
          const r = sqrt(d);
          out[o] += d;
          out[o + 1] += r * a[m];
          out[o + 2] += r * b[m];
        }
      }
    }
  }
  /**
   * The ways that atoms with q = 0 can take, as [{ rungs, weight }], with `rungs` the one before the first pulse and after each. Ways that
   * fewer than one atom in 500 takes are left out.
   */
  ways(starts, pulses, least = 0.002) {
    let list = starts.map((r) => ({ rungs: [r], weight: 1 / starts.length }));
    for (const it of pulses) {
      list = list.flatMap(({ rungs, weight }) => Array.from({ length: R }, (_, i) => i + RUNGS.low).map((to) => {
        const [x, y] = this.amplitude(it, rungs.at(-1), to);
        return { rungs: [...rungs, to], weight: weight * (x * x + y * y) };
      })).filter(({ weight }) => weight > least);
    }
    return list;
  }
  /** Where such a way has got to at the time `t`, in µm, if it was at x = 0 at the time `at`. */
  where({ rungs }, pulses, at, t) {
    let [x, from, i] = [0, min(at, t), 0];
    if (t < at) return momentum(rungs[0]) * this.recoil * (t - at);
    for (; i < pulses.length && pulses[i].t < t; i++) {
      const to = max(pulses[i].t, from);
      x += momentum(rungs[i]) * this.recoil * (to - from);
      from = to;
    }
    return x + momentum(rungs[i]) * this.recoil * (t - from);
  }
  /** How far apart two ways get before the last pulse, in µm. They part and turn only at pulses. */
  widest(a, b, pulses, at) {
    return pulses.reduce((most, { t }) => max(most, abs(this.where(a, pulses, at, t) - this.where(b, pulses, at, t))), 0);
  }
  /** The phase in rad that falling under gravity writes between two ways, for a lattice that points up and does not move. */
  fall(a, b, pulses) {
    return pulses.reduce((sum, { t }, i) => {
      const steps = (w) => w.rungs[i + 1] - w.rungs[i];
      return sum + (steps(a) - steps(b)) * this.k * G * t * t;
    }, 0);
  }
}

/** The two states, and what each is worth, that a mixture [[a, c], [c*, d]] of two others can be thought of as made of. */
function halves(a, d, [x, y]) {
  const mean = (a + d) / 2;
  const off = Math.hypot((a - d) / 2, x, y);
  if (off < 1e-15) return [[mean, [1, 0], [0, 0]], [mean, [0, 0], [1, 0]]];
  return [mean + off, mean - off].map((value) => {
    // (c, value − a) or (value − d, c*), whichever is longer.
    const [u, v] = abs(value - a) > abs(value - d) ? [[x, y], [value - a, 0]] : [[value - d, 0], [x, -y]];
    const size = Math.hypot(...u, ...v) || 1;
    return [max(value, 0), u.map((it) => it / size), v.map((it) => it / size)];
  });
}
/** z·cloud + w·other, for complex numbers z and w. */
function add(z, a, w, b) {
  const out = fresh(a.re[0].length);
  for (let i = 0; i < R; i++) {
    for (let j = 0; j < out.re[i].length; j++) {
      out.re[i][j] = z[0] * a.re[i][j] - z[1] * a.im[i][j] + w[0] * b.re[i][j] - w[1] * b.im[i][j];
      out.im[i][j] = z[0] * a.im[i][j] + z[1] * a.re[i][j] + w[0] * b.im[i][j] + w[1] * b.re[i][j];
    }
  }
  return out;
}
const angle = ([x, y]) => atan2(y, x);
return { RUNGS, momentum, Ladder, halves, add, angle };
})();

// demos/interferometer.js
const m_demos_interferometer_js = (() => {
// Close the interferometer: a cloud of helium falls, pulses of light split it and turn its halves around, and it interferes with itself
// only if they are brought back to one place at one speed. The player puts the pulses in. demos/ladder.js flies the cloud.

const { Ladder, RUNGS, add, halves, momentum } = m_demos_ladder_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { SANS, disc, percent, pixels, polyline, signed } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;
const { HUES, hues, level: shade } = m_demos_kit_plain_js;

const { PI, SQRT2, abs, atan2, hypot, max, min, round, sin, sqrt } = Math;
const TAU = 2 * PI;
const BENCH = { from: 0, to: 3200, first: 300, last: 2700, columns: 320, apart: 3, pace: 0.4, part: 50 }; // µs; `apart` in durations, `part` in µm
const MOST = 330; // µm that the picture ever shows to either side
const STIFF = 20; // µm that a pulse is dragged up or down before it lets go of its pair
const LOOKS = 48; // phases that a fringe is worked out at

const split = (t, pair = 0) => ({ kind: "splitter", t, pair });
const mirror = (t, pair = 0) => ({ kind: "mirror", t, pair });
const fixed = (it) => ({ ...it, fixed: true });
const OPEN = [fixed(split(BENCH.first))];
const ENDS = [...OPEN, fixed(split(BENCH.last))];
const wide = { window: 900, points: 1024, fine: 4 };
/**
 * The levels. `given` are pulses that stay where they are, `left` how many the player has, `spread` the cloud's in mm/s, `goal` the fringe
 * that is wanted, `dark` when there is no light, `least` and `most` limits for the phase that gravity writes, in rad, `pairs` for atoms that
 * come in twos out of a collision, and `rungs` where a pulse can be aimed at one cloud. `answer` is one way to do it. The halves
 * always have to get BENCH.part µm apart on the way: two splitters side by side are one long pulse, whose fringe needs no loop.
 */
const LEVELS = [
  {
    name: "First loop", hint: "Place a mirror, then a beam splitter where the halves meet", given: OPEN, left: { mirror: 1, splitter: 1 }, spread: 2, goal: 0.9,
    words: "The first pulse has split the cloud in two. Send the halves back with a mirror, then bring them together on a second beam splitter.",
    done: "The halves spent as long apart as they did coming back.", answer: { duration: 10, pulses: [mirror(1400), split(2500)] },
  },
  {
    name: "No mirrors", hint: "Two beam splitters and no mirror", given: OPEN, left: { mirror: 0, splitter: 2 }, spread: 2, goal: 0.45,
    words: "Only beam splitters are left. They turn half of each cloud around, and that half can still meet.",
    done: "Half of the atoms take ways that never meet, so half is the most there is to get.", answer: { duration: 10, pulses: [split(1400), split(2500)] },
  },
  {
    name: "Lights out", hint: "Two mirrors, one on each side of the dark", given: ENDS, left: { mirror: 2, splitter: 0 }, spread: 2, goal: 0.85, dark: [1150, 1850],
    words: "The laser is off just when one mirror would have to come. Two mirrors can do it.",
    done: "The clouds crossed on the way, and the time spent on either side came out the same.", answer: { duration: 10, pulses: [mirror(700), mirror(1900)] },
  },
  {
    name: "Blind to gravity", hint: "Close it, then slide both mirrors until gravity cancels", given: ENDS, left: { mirror: 2, splitter: 0 }, spread: 2, goal: 0.85, most: 5,
    words: "Falling writes a phase between the halves. Close the loop so that gravity adds up to less than 5 rad.",
    done: "A figure of eight: what falling writes in the first half, the second takes back.", answer: { duration: 10, pulses: [mirror(900), mirror(2100)] },
  },
  {
    name: "Warm cloud", hint: "The duration of the pulses is set under the picture", given: OPEN, left: { mirror: 1, splitter: 1 }, spread: 8, goal: 0.88,
    words: "This cloud holds four times the spread of velocities, and a long pulse turns only some of them. Change the duration of the pulses too.",
    done: "Short enough for the whole cloud, and long enough to leave the other momentum states alone.", answer: { duration: 7, pulses: [mirror(1400), split(2500)] },
  },
  {
    name: "Two halves", hint: "What do two half turns make?", given: OPEN, left: { mirror: 0, splitter: 3 }, spread: 2, goal: 0.9,
    words: "No mirror again, and this time nearly every atom has to come back. What do two half turns make?",
    done: "Two beam splitters in quick succession turn every atom over, as one mirror would.", answer: { duration: 7, pulses: [split(1389), split(1411), split(2500)] },
  },
  {
    name: "Wider apart", hint: "Press beside a cloud, on the side to kick it to", given: OPEN, left: { mirror: 5, splitter: 1 }, spread: 2, goal: 0.8, least: 200, rungs: true, ...wide,
    words: "Let gravity write at least 200 rad. One kick each way gives 116 at most, so kick one cloud again: a pulse turns only the clouds with the momentum it is made for. Press beside a cloud, on the side that it should be kicked to.",
    done: "Twice as far apart for most of the way, and so twice the phase.",
    answer: { duration: 10, pulses: [mirror(400, 1), mirror(1400, 1), mirror(1500), mirror(1600, 1), mirror(2600, 1), split(2700)] },
  },
  {
    name: "Pairs", hint: "Close the loop for both atoms at once", given: [], left: { mirror: 1, splitter: 1 }, spread: 4, goal: 2.5, pairs: true,
    words: "Two atoms fly out of a collision, one up and one down, in both ways at once. The pulses act on both. Either atom alone shows no fringe. Together they can: get S to 2.5.",
    done: "No account in which each atom carries its own answers gets past 2.", answer: { duration: 7, pulses: [mirror(1400), split(2500)] },
  },
  {
    name: "Free bench", hint: "Any pulses, anywhere", given: [], left: { mirror: Infinity, splitter: Infinity }, spread: null, rungs: true, ...wide,
    words: "Any pulses, anywhere, on any of the clouds.", start: [split(300), mirror(1400), split(2500)],
    answer: { duration: 10, pulses: [split(300), split(1100), split(1700), split(2500)] },
  },
];
const levelOf = ({ level }) => LEVELS[level - 1];
const byTime = (a, b) => a.t - b.t;
const phases = Array.from({ length: LOOKS + 1 }, (_, i) => (TAU * i) / LOOKS);
const at = (r) => r - RUNGS.low;

// --- the simulation ----------------------------------------------------------------------------------------------------------------
/** Ladders are costly to set up, so one is kept for each cloud and duration, up to a few. */
const ladders = new Map();
function ladderFor(level, duration, spread) {
  const { window = 460, points = 512, fine = 1 } = level;
  const key = [duration, spread, window].join();
  const it = ladders.get(key) ?? new Ladder({ duration, spread, window, points, fine });
  ladders.delete(key);
  ladders.set(key, it);
  if (ladders.size > 6) ladders.delete(ladders.keys().next().value);
  return it;
}

/**
 * CHSH from four settings: the correlation for each phase of one atom's light, with that of the other's at 0 and a quarter turn on. The first
 * atom's two settings are a quarter turn apart too, wherever they do best. A pair of which an atom went elsewhere counts 0 and is not left
 * out, so the bound of 2 for accounts in which each atom carries its own answers needs no fair sampling.
 */
function chsh(one, two) {
  let best = 0;
  for (let i = 0; i < LOOKS; i++) {
    const j = (i + LOOKS / 4) % LOOKS;
    const E = [one[i], one[j], two[i], two[j]];
    const all = E.reduce((a, b) => a + b, 0);
    for (const v of E) best = max(best, abs(all - 2 * v));
  }
  return best;
}
/** Everything about one arrangement of pulses that does not depend on the phase of the last. */
function arrange(ladder, pulses, { pairs = false } = {}) {
  const birth = pulses.length && !pairs ? pulses[0].t : BENCH.first; // where x = 0
  const starts = pairs ? [0, 1] : [0];
  const clouds = starts.map((r) => ladder.start(r, { at: birth, smallest: pairs ? birth : 0 }));
  const last = pulses.at(-1) ?? null;
  // Sources: what is flown, each with how much of it there is.
  let sources = [[1, clouds[0]]];
  let outputs, turned;
  if (pairs) {
    // One atom was found going up. That leaves the other in a mixture of the two ways, which is taken apart into two pure clouds.
    const other = (phase) => {
      const ends = clouds.map((it) => ladder.fly(it, pulses, phase).at(-1));
      return [0, 1].map((r) => partner(ends, r));
    };
    const partner = (ends, r) => {
      const [i, j] = [at(r), at(r)];
      const cross = ladder.overlap(ends[0], i, ends[1], j);
      return halves(ladder.overlap(ends[0], i, ends[0], j)[0] / 2, ladder.overlap(ends[1], i, ends[1], j)[0] / 2, cross.map((v) => v / 2))
        .filter(([worth]) => worth > 1e-9).map(([worth, up, down]) => [worth, add(up, clouds[1], down, clouds[0])]);
    };
    const scan = (both) => both.map((list) => list.map(([worth, it]) => [worth, last ? ladder.fringe(ladder.fly(it, pulses).at(-2), last) : () => ladder.shares(it)]));
    const both = other(0);
    sources = both[1];
    outputs = scan(both);
    turned = scan(other(PI / 2)); // and with the other atom's light a quarter turn on
  } else outputs = [[[1, last ? ladder.fringe(ladder.fly(clouds[0], pulses).at(-2), last) : () => ladder.shares(clouds[0])]]];
  const sum = (list, phase) => list.reduce((all, [worth, f]) => f(phase).map((v, i) => worth * v + (all[i] ?? 0)), []);
  const all = sources.reduce((s, [worth]) => s + worth, 0);
  const shares = (phase) => sum(outputs.at(-1), phase).map((v) => v / all);

  // The fringe: how far the phase moves the best output, as a share of all atoms.
  const swing = (values) => [Math.min(...values), Math.max(...values)];
  let [height, contrast, lines, S] = [0, 0, [], null];
  if (pairs) {
    const joint = (parts) => phases.map((f) => {
      const [down, up] = parts.map((list) => sum(list, f));
      const same = up[at(1)] + down[at(0)];
      return [same, up[at(0)] + down[at(1)]];
    });
    const table = joint(outputs);
    const E = table.map(([same, other]) => (same - other) / max(same + other, 1e-12));
    const [low, high] = swing(E);
    height = contrast = (high - low) / 2;
    S = chsh(...[table, joint(turned)].map((rows) => rows.map(([same, other]) => same - other)));
    lines = [["Both the same way", table.map(([v]) => v)], ["Opposite ways", table.map(([, v]) => v)]];
  } else {
    const table = phases.map(shares);
    const each = table[0].map((_, i) => swing(table.map((row) => row[i])));
    const best = each.reduce((m, [low, high], i) => (high - low > each[m][1] - each[m][0] ? i : m), 0);
    height = each[best][1] - each[best][0];
    contrast = height / max(each[best][0] + each[best][1], 1e-12);
    lines = each.map(([, high], i) => [i, high]).filter(([, high]) => high > 0.05).sort((a, b) => b[1] - a[1]).slice(0, 3)
      .map(([i]) => [output(i + RUNGS.low), table.map((row) => row[i])]);
  }

  // The two ways that the last pulse is to join, and how far apart they are when it comes.
  const before = pulses.slice(0, -1);
  const ways = ladder.ways(starts, pulses);
  let join = null;
  if (last) {
    const early = ladder.ways(starts, before);
    for (const a of early) {
      if (a.rungs.at(-1) !== last.pair) continue;
      for (const b of early) {
        if (b.rungs.at(-1) !== last.pair + 1 || (pairs && a.rungs[0] === b.rungs[0])) continue;
        const gap = ladder.where(b, before, birth, last.t) - ladder.where(a, before, birth, last.t);
        const worth = sqrt(a.weight * b.weight) * (1 + 1 / (1 + abs(gap) / 10));
        if (!join || worth > join.worth) join = { worth, gap, widest: ladder.widest(a, b, before, birth), fall: ladder.fall({ rungs: [...a.rungs, last.pair] }, { rungs: [...b.rungs, last.pair] }, pulses) };
      }
    }
  }
  return { ladder, pulses, pairs, birth, sources: sources.map(([worth, it]) => [worth / all, it]), shares, height, contrast, lines, S, ways, join };
}
/** What an output is called. */
const output = (r) => {
  const m = momentum(r);
  return `${signed(m, 0, "+")}ħk`.replace("1ħ", "ħ");
};

class Puzzle {
  t = 0; // turns of the last pulse's phase
  constructor(params) {
    this.params = params;
    this.benches = {}; // the player's pulses, level by level
    this.solved = {};
    this.held = null;
    this.chosen = null;
    this.show = params.level === 1 && params.bench === "yours"; // until somebody touches it, the first level closes and opens by itself
  }
  get level() {
    return levelOf(this.params);
  }
  get own() {
    const { level } = this;
    return (this.benches[this.params.level] ??= [...level.given, ...(level.start ?? [])].map((it) => ({ ...it, id: (this.count = (this.count ?? 0) + 1) })));
  }
  set own(list) {
    this.benches[this.params.level] = list;
  }
  get answering() {
    return this.params.bench === "answer" || this.show;
  }
  get duration() {
    return this.answering ? this.level.answer.duration : this.params.duration;
  }
  get ladder() {
    return ladderFor(this.level, this.duration, this.level.spread ?? this.params.spread);
  }
  /** The pulses in use, in order. */
  get pulses() {
    if (!this.answering) return this.own.toSorted(byTime);
    const list = [...this.level.given, ...this.level.answer.pulses].sort(byTime);
    // The show slides the last pulse through the place where the clouds meet.
    if (this.show) list.push({ ...list.pop(), t: this.level.answer.pulses.at(-1).t + 170 * sin((TAU * this.t) / 6) ** 3 });
    return list;
  }
  set(params, changed) {
    this.params = params;
    if (changed.includes("level")) {
      this.held = this.chosen = null;
      this.show = false;
      this.#settle();
    }
    if (changed.includes("bench")) this.show = false;
    if (changed.includes("duration")) this.#settle();
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  // --- what a hand can do ---
  /** How many of a kind are left to place. */
  left(kind) {
    return this.level.left[kind] - this.own.filter((it) => it.kind === kind && !it.fixed).length;
  }
  /** The time nearest to `t` at which a pulse can be, or null: apart from the others, and while there is light. */
  nearest(t, id = null) {
    const { level, own } = this;
    const { duration } = this.params;
    const gap = BENCH.apart * duration;
    const ends = own.filter((it) => it.fixed).map((it) => it.t);
    const low = level.pairs ? BENCH.first + gap : ends.length ? min(...ends) : 60;
    const high = ends.length > 1 ? max(...ends) : level.start ? BENCH.to - 60 : BENCH.last;
    const shut = own.filter((it) => it.id !== id).map((it) => [it.t - gap, it.t + gap]);
    if (level.dark) shut.push([level.dark[0] - duration, level.dark[1] + duration]);
    const open = (v) => v >= low - 1e-9 && v <= high + 1e-9 && shut.every(([a, b]) => v <= a + 1e-9 || v >= b - 1e-9);
    const places = [min(max(t, low), high), low, high, ...shut.flat()].filter(open);
    return places.length ? places.reduce((a, b) => (abs(b - t) < abs(a - t) ? b : a)) : null;
  }
  /** Keeps the pulses apart when they get longer. */
  #settle() {
    const all = this.own.toSorted(byTime);
    this.own = all.filter((it) => it.fixed);
    for (const it of all) {
      if (it.fixed) continue;
      const t = this.nearest(it.t);
      if (t !== null) this.own = [...this.own, { ...it, t }];
    }
  }
  /** The pair of rungs that a pulse at this place joins: the cloud nearest to it and the next rung on that side of it. */
  #aim(t, x, id) {
    if (!this.level.rungs || x === null) return 0;
    const before = this.own.filter((it) => it.t < t && it.id !== id).sort(byTime);
    return aimed(this.ladder.ways([0], before, 0.02).map((it) => [it.rungs.at(-1), this.ladder.where(it, before, before[0]?.t ?? BENCH.first, t)]), x);
  }
  #start() {
    this.show = false;
  }
  /** A press at the time `t` and the height `x`: takes hold of a pulse within `reach` µs, or puts one there. */
  grab(kind, t, x, reach) {
    this.#start();
    const near = this.own.filter((it) => !it.fixed).reduce((best, it) => (abs(it.t - t) < (best ? abs(best.t - t) : reach) ? it : best), null);
    if (kind === "remove") {
      if (near) this.remove(near.id);
      return;
    }
    if (near) this.held = { id: near.id, from: t - near.t, x }; // it keeps its pair until it is dragged up or down
    else this.place(kind, t, x);
    if (this.held) this.chosen = this.held.id;
  }
  place(kind, t, x) {
    const use = this.left(kind) > 0 ? kind : ["mirror", "splitter"].find((it) => this.left(it) > 0);
    if (!use) return;
    const to = this.nearest(t);
    if (to === null) return;
    const id = (this.count = (this.count ?? 0) + 1);
    this.own = [...this.own, { kind: use, t: to, pair: this.#aim(to, x), id }];
    this.held = { id, from: 0, x: null };
    this.chosen = id;
  }
  drag(t, x) {
    if (!this.held) return;
    const { id, from, x: was } = this.held;
    const aims = x !== null && (was === null || abs(x - was) > STIFF);
    if (aims) this.held.x = null;
    this.#move(id, t - from, aims ? x : null);
  }
  drop() {
    this.held = null;
  }
  #move(id, t, x = null) {
    const to = this.nearest(t, id);
    if (to === null) return;
    const pair = x === null ? null : this.#aim(to, x, id);
    this.own = this.own.map((it) => (it.id === id ? { ...it, t: to, pair: pair ?? it.pair } : it));
  }
  remove(id = this.chosen) {
    this.own = this.own.filter((it) => it.id !== id || it.fixed);
    if (this.chosen === id) this.chosen = this.held = null;
  }
  clear() {
    this.#start();
    this.chosen = this.held = null;
    delete this.benches[this.params.level];
    if (this.level.start) this.own = [];
  }
  /** Keys: a step in time for the chosen pulse, another pair of rungs for it, or the next pulse. */
  nudge(by) {
    this.#start();
    const it = this.own.find(({ id }) => id === this.chosen);
    if (it) this.#move(it.id, it.t + by);
  }
  climb(by) {
    if (!this.level.rungs) return;
    this.own = this.own.map((it) => (it.id === this.chosen ? { ...it, pair: min(max(it.pair + by, RUNGS.low), RUNGS.high - 1) } : it));
  }
  next(by) {
    const list = this.own.filter((it) => !it.fixed).sort(byTime);
    if (list.length) this.chosen = list[(list.findIndex(({ id }) => id === this.chosen) + by + list.length) % list.length].id;
  }
  /** Puts a pulse in the middle of the longest stretch without one. */
  insert(kind) {
    this.#start();
    const times = [...this.own.map((it) => it.t), BENCH.first, BENCH.last].sort((a, b) => a - b);
    let [best, middle] = [0, 1500];
    times.forEach((t, i) => { if (i && t - times[i - 1] > best) [best, middle] = [t - times[i - 1], (t + times[i - 1]) / 2]; });
    this.place(kind, middle, null);
    this.held = null;
  }

  /** The picture of the cloud: brightness and phase by place and time. All but the part after the last pulse is kept while only its phase moves. */
  #picture(it, phase) {
    const { columns, from, to } = BENCH;
    const { ladder, pulses, sources, pairs, birth } = it;
    const by = (to - from) / columns;
    const time = (c) => from + (c + 0.5) * by;
    const film = (cloud, first, end, worth) => end > first && ladder.look(cloud, time(first), it.map, first, sqrt(worth), { by, count: end - first, all: it.all });
    // Where a cloud flies so far off that it would come back in on the other side, the picture is worked out on more of space.
    const far = max(...it.ways.map((way) => max(...[...pulses.map((p) => p.t), to].map((t) => abs(ladder.where(way, pulses, birth, t))))));
    it.all ??= ladder.fine > 1 && far > ladder.window - MOST - 60;
    const N = (it.points = ladder.points * (it.all ? ladder.fine : 1));
    if (!it.map) {
      it.map = new Float32Array(3 * N * columns);
      it.flown = sources.map(([worth, cloud]) => [worth, ladder.fly(cloud, pulses)]);
      // The first column after each pulse. What comes before a collision is left dark.
      const after = (t) => min(max(Math.ceil((t - from) / by - 0.5), 0), columns);
      const cuts = [pairs ? after(birth) : 0, ...pulses.map((p) => after(p.t))];
      it.after = pulses.length ? cuts.at(-1) : columns;
      for (const [worth, all] of it.flown) all.forEach((cloud, i) => i < max(pulses.length, 1) && film(cloud, cuts[i], cuts[i + 1] ?? columns, worth));
    }
    if (it.phase !== phase && pulses.length) {
      it.phase = phase;
      it.map.fill(0, 3 * N * it.after);
      for (const [worth, all] of it.flown) film(ladder.hit(all.at(-2), pulses.at(-1), phase), it.after, columns, worth);
    }
    return it.map;
  }
  frame() {
    const { level, params, show, chosen, held, duration, ladder } = this;
    const { pulses } = this;
    const key = JSON.stringify([params.level, duration, level.spread ?? params.spread, pulses.map(({ kind, t, pair }) => [kind, t, pair])]);
    if (this.it?.key !== key) this.it = { ...arrange(ladder, pulses, level), key };
    const { it } = this;
    const phase = TAU * (this.t % 1);
    const { S, height, join, ways, birth } = it;
    const value = level.pairs ? S : height;
    const limits = (level.least === undefined || (join && abs(join.fall) >= level.least)) && (level.most === undefined || (join && abs(join.fall) <= level.most));
    const closed = level.goal !== undefined && value >= level.goal;
    const parted = Boolean(join && join.widest >= BENCH.part);
    const won = closed && parted && limits;
    if (won && !this.answering) this.solved[params.level] = true;
    const shares = it.shares(phase);
    const outs = shares.map((share, i) => ({ rung: i + RUNGS.low, share })).filter(({ share }, i) => share > 0.03 || it.lines.some(([name]) => name === output(i + RUNGS.low)));
    const marks = [...new Set([birth, ...pulses.map((p) => p.t), BENCH.to])].filter((t) => t >= birth);
    const lines = ways.map((w) => ({ weight: w.weight, rungs: w.rungs, points: marks.map((t) => [t, ladder.where(w, pulses, birth, t)]) }));
    const data = this.#picture(it, phase).slice();
    return {
      data, spare: [data], points: it.points, dx: ladder.dx, extent: extent(level, lines), peak: ladder.dx / (sqrt(TAU) * ladder.size),
      pulses: pulses.map((p) => ({ kind: p.kind, t: p.t, pair: p.pair, fixed: Boolean(p.fixed), id: p.id ?? null })), chosen, held: held !== null, birth, lines,
      left: { mirror: this.left("mirror"), splitter: this.left("splitter") }, outs, phase, show, answering: this.answering, duration,
      height, contrast: it.contrast, S, gap: join ? join.gap : null, fall: join ? join.fall : null, fringe: it.lines, value, closed, parted, widest: join ? join.widest : null, won, solved: { ...this.solved },
      size: cloudSize(ladder, pulses.at(-1)?.t ?? birth, level.pairs ? birth : 0), lost: max(1 - shares.reduce((a, b) => a + b, 0), 0),
      rabi: { mirror: ladder.rabi("mirror"), splitter: ladder.rabi("splitter") }, recoil: ladder.recoil,
    };
  }
}
/** The width of a cloud in µm that has spread since it was smallest. */
const cloudSize = (ladder, t, from) => hypot(ladder.size, (2 * ladder.sigma * ladder.rate * (t - from)) / ladder.k);
/** Which pair a pulse at the height `x` joins, for clouds [rung, height]. */
function aimed(clouds, x) {
  if (!clouds.length) return 0;
  const [r, y] = clouds.reduce((a, b) => (abs(b[1] - x) < abs(a[1] - x) ? b : a));
  return min(max(x >= y ? r : r - 1, RUNGS.low), RUNGS.high - 1);
}
/** The part of space that shows: the same through a level, and on the wide ones as much as the clouds need, in steps. */
function extent(level, lines) {
  let [low, high] = [-130, 130];
  if (level.rungs) {
    for (const { weight, points } of lines) {
      if (weight < 0.02) continue;
      for (const [, x] of points) [low, high] = [min(low, x - 15), max(high, x + 15)];
    }
  }
  const snap = (v) => min(Math.ceil(v / 50 - 0.6) * 50 + 30, MOST);
  return { x0: BENCH.from, x1: BENCH.to, y0: -snap(-low), y1: snap(high) };
}

// --- where things go -----------------------------------------------------------------------------------------------------------------
/** Time goes to the right, or down where the picture is taller than it is wide. */
function lay({ x0, x1, y0, y1 }, { w, h, room = 0, head = 0 }) {
  const turned = h > 1.15 * w;
  const small = w < 560; // words take two lines
  const top = (head ? head + 14 : 10) + (small ? 38 : 24);
  const base = h - (room ? room + 12 : 6);
  const box = turned ? [40, top, w - 52, base - top - 46] : [12, top, w - 24 - (small ? 58 : 84), base - top - 38];
  const [left, up, wideness, tall] = box;
  const put = turned
    ? (t, x) => [left + ((x - y0) / (y1 - y0)) * wideness, up + ((t - x0) / (x1 - x0)) * tall]
    : (t, x) => [left + ((t - x0) / (x1 - x0)) * wideness, up + ((y1 - x) / (y1 - y0)) * tall];
  const find = turned
    ? (px, py) => [x0 + ((py - up) / tall) * (x1 - x0), y0 + ((px - left) / wideness) * (y1 - y0)]
    : (px, py) => [x0 + ((px - left) / wideness) * (x1 - x0), y1 - ((py - up) / tall) * (y1 - y0)];
  return {
    turned, small, at: box, put, find, perPoint: (x1 - x0) / (turned ? tall : wideness), // µs
    over: (px, py) => px >= left && py >= up && px <= left + wideness && py <= up + tall,
    inside: (px, py) => px >= left - (turned ? 30 : 6) && py >= up - 6 && px <= left + wideness + (turned ? 6 : 0) && py <= up + tall + (turned ? 0 : 38),
  };
}

// --- hands ---------------------------------------------------------------------------------------------------------------------------
const hand = {
  cursor: "crosshair",
  down(p, state, view) {
    const on = lay(state.frame.extent, state);
    if (!on.inside(p.x, p.y)) return false;
    const [t, x] = on.find(p.x, p.y);
    if (state.params.bench !== "yours") view.set({ bench: "yours" });
    view.act("grab", state.params.tool, t, on.over(p.x, p.y) ? x : null, (p.touch ? 22 : 10) * on.perPoint);
    state.keep.cursor = null;
    return true;
  },
  move(p, state, view) {
    const on = lay(state.frame.extent, state);
    const [t, x] = on.find(p.x, p.y);
    view.act("drag", t, on.over(p.x, p.y) ? x : null); // by its handle it only moves in time
    return true;
  },
  up(p, state, view) {
    view.act("drop");
    return true;
  },
  cancel(p, state, view) {
    view.act("drop");
    return true;
  },
  over(p, state) {
    const on = lay(state.frame.extent, state);
    state.keep.cursor = on.inside(p.x, p.y) ? on.find(p.x, p.y) : null;
    return true;
  },
  leave(p, { keep }) {
    keep.cursor = null;
    return true;
  },
  /** Arrow keys move the chosen pulse by a microsecond, or to other clouds. Brackets choose another, Enter puts one in, Delete takes it out. */
  key(name, state, view) {
    const { turned } = lay(state.frame.extent, state);
    const { tool } = state.params;
    const along = { [turned ? "ArrowUp" : "ArrowLeft"]: -1, [turned ? "ArrowDown" : "ArrowRight"]: 1 }[name];
    const across = { [turned ? "ArrowLeft" : "ArrowDown"]: -1, [turned ? "ArrowRight" : "ArrowUp"]: 1 }[name];
    if (state.params.bench !== "yours" && (along || name === "Enter")) view.set({ bench: "yours" });
    if (along) view.act("nudge", along);
    else if (across) view.act("climb", across);
    else if (name === "[" || name === "]") view.act("next", name === "]" ? 1 : -1);
    else if (name === "Enter") view.act("insert", tool === "remove" ? "mirror" : tool);
    else if (name === "Delete" || name === "Backspace") view.act("remove");
    else return false;
    return true;
  },
};

// --- the picture ----------------------------------------------------------------------------------------------------------------------
/** A few words on the picture itself: what to do, or how far off the last pulse is. */
function hint(f, params) {
  const level = levelOf(params);
  if (f.show) return "Press to place your own pulses";
  if (f.won || f.answering) return "";
  const { gap, size, pulses, left } = f;
  const all = left.mirror + left.splitter === 0;
  if (f.closed && !f.parted) return `Let the clouds get ${BENCH.part} µm apart first`;
  const last = pulses.at(-1);
  if (gap === null || (last.fixed && !all)) return level.hint;
  return abs(gap) > size / 2 && last.kind === "splitter" ? `${near2(abs(gap))} µm apart on the last pulse: they have ${gap > 0 ? "already crossed" : "yet to meet"}` : level.hint;
}
/** Words within `wide`, line under line. */
function wrapped(c, text, x, y, wide) {
  let line = "";
  for (const word of text.split(" ")) {
    if (line && c.measureText(`${line} ${word}`).width > wide) {
      c.fillText(line, x, y);
      [line, y] = [word, y + 17];
    } else line = line ? `${line} ${word}` : word;
  }
  c.fillText(line, x, y);
}

/** The mark at the end of a pulse: full for a mirror, half full for a beam splitter. */
function badge(c, x, y, r, { kind, fixed: still }, theme, turned) {
  disc(c, x, y, r, theme.paper, null);
  if (kind === "mirror") disc(c, x, y, r, theme.ink);
  else {
    c.beginPath();
    c.arc(x, y, r, turned ? -PI / 2 : 0, turned ? PI / 2 : PI);
    c.closePath();
    c.fillStyle = theme.ink;
    c.fill();
  }
  disc(c, x, y, r, null, still ? theme.soft : theme.ink, 1.5);
}
const want = ({ goal, pairs }) => (pairs ? goal.toFixed(1) : `${round(100 * goal)}%`);
const reached = (value, { pairs }) => (pairs ? value.toFixed(2) : percent(value));

function draw(c, state) {
  const { frame: f, params, theme, keep, w } = state;
  const level = levelOf(params);
  const on = lay(f.extent, state);
  const { at: [left, up, wideness, tall], put, turned, small } = on;
  const light = theme.name === "light";
  const { points: N, dx, data } = f;
  const { columns, from, to } = BENCH;
  const low = Math.floor(f.extent.y0 / dx) + N / 2;
  const rows = Math.ceil((f.extent.y1 - f.extent.y0) / dx);
  const [width, height] = turned ? [rows, columns] : [columns, rows];
  const gain = light ? 5 : 3;
  pixels(c, {
    width, height, at: on.at, keep: (keep.sheet ??= {}),
    fill: (out) => {
      for (let i = 0; i < columns; i++) {
        for (let j = 0; j < rows; j++) {
          const p = 4 * (turned ? i * width + j : (rows - 1 - j) * width + i);
          const q = 3 * (i * N + min(max(low + j, 0), N - 1));
          const d = data[q];
          out[p + 3] = 255;
          if (d < 1e-9) {
            out[p] = out[p + 1] = out[p + 2] = light ? 255 : 0;
            continue;
          }
          const [a, b] = [data[q + 1], data[q + 2]];
          const shown = 1 - Math.exp(-gain * (d / f.peak) ** 0.8);
          const pure = min(hypot(a, b) / d, 1); // less where clouds of other phases cross
          const hue = 3 * ((round((atan2(b, a) * HUES) / TAU) + HUES) % HUES);
          for (let k = 0; k < 3; k++) out[p + k] = shade((light ? 1 - shown : 0) + (light ? 0.88 : 1) * shown * (pure * hues[hue + k] + (1 - pure) * 0.5));
        }
      }
    },
  });
  c.save();
  c.beginPath();
  c.rect(left, up, wideness, tall);
  c.clip();
  if (level.dark) {
    const [a, b] = [put(level.dark[0], f.extent.y1), put(level.dark[1], f.extent.y0)];
    const [x, y, u, v] = [min(a[0], b[0]), min(a[1], b[1]), max(a[0], b[0]), max(a[1], b[1])];
    c.fillStyle = theme.veil(0.07);
    c.fillRect(x, y, u - x, v - y);
    c.font = `13px ${SANS}`;
    c.fillStyle = theme.soft;
    c.textAlign = "center";
    c.fillText("laser off", (x + u) / 2, turned ? (y + v) / 2 : y + 18);
  }
  // The pulses, as wide as they last, and a dot on each cloud that they turn.
  const line = (t) => [put(t, f.extent.y0), put(t, f.extent.y1)];
  f.pulses.forEach((it) => {
    const mine = it.id !== null && it.id === f.chosen;
    polyline(c, line(it.t), theme.veil(mine ? 0.5 : 0.26), max(f.duration / on.perPoint, 1.5));
    const seen = new Set();
    f.lines.forEach(({ weight, points, rungs }) => {
      const i = f.pulses.indexOf(it);
      const x = points.find(([t]) => t === it.t)?.[1];
      if (weight < 0.02 || x === undefined || (rungs[i] !== it.pair && rungs[i] !== it.pair + 1) || seen.has(round(x))) return;
      seen.add(round(x));
      disc(c, ...put(it.t, x), 3.5, theme.strong, theme.paper, 1);
    });
  });
  if (level.pairs) disc(c, ...put(f.birth, 0), 7, null, theme.strong, 2);
  const { cursor } = keep;
  if (cursor && params.tool !== "remove" && !f.held) {
    const [t, x] = cursor;
    polyline(c, line(t), theme.veil(0.35), 1, [4, 5]);
    if (level.rungs) {
      const clouds = f.lines.filter((l) => l.weight > 0.02).map(({ points, rungs }) => {
        const i = max(points.findLastIndex(([s]) => s <= t), 0);
        const [s, y] = points[i];
        const r = rungs[f.pulses.filter((it) => it.t < t).length];
        return [r, y + momentum(r) * f.recoil * (t - s)];
      });
      if (clouds.length) {
        const pair = aimed(clouds, x);
        c.font = `13px ${SANS}`;
        c.fillStyle = theme.ink;
        c.textAlign = "left";
        const [a, b] = put(t, x);
        c.fillText(`${output(pair)} ↔ ${output(pair + 1)}`, min(a + 12, left + wideness - 96), b - 10);
      }
    }
  }
  c.restore();
  const words = state.still ? "" : hint(f, params);
  if (words) {
    c.font = `13px ${SANS}`;
    c.textAlign = "left";
    c.fillStyle = theme.ink;
    wrapped(c, words, left + 10, up + 20, wideness - 20);
  }
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.strokeRect(left, up, wideness, tall);

  // Handles, and the time, along the edge.
  c.font = `13px ${SANS}`;
  c.textBaseline = "middle";
  f.pulses.forEach((it) => {
    const [a, b] = turned ? [left - 14, put(it.t, 0)[1]] : [put(it.t, 0)[0], up + tall + 14];
    if (it.id !== null && it.id === f.chosen) disc(c, a, b, 11, null, theme.strong, 2);
    badge(c, a, b, 7, it, theme, turned);
  });
  c.fillStyle = theme.soft;
  for (const ms of [0, 1, 2, 3]) {
    const [a, b] = put(1000 * ms, 0);
    c.textAlign = turned ? "right" : "center";
    if (turned) c.fillText(String(ms), left - 27, b);
    else c.fillText(ms === 3 ? "3 ms" : String(ms), a, up + tall + 31);
  }
  // The outputs, with what is in them now.
  c.textAlign = turned ? "center" : "left";
  const ends = f.outs.map((it) => {
    const y = f.lines.filter((l) => l.rungs.at(-1) === it.rung).sort((a, b) => b.weight - a.weight)[0]?.points.at(-1)[1] ?? 0;
    return { ...it, at: min(max(y, f.extent.y0 + 12), f.extent.y1 - 12) };
  }).sort((a, b) => a.at - b.at);
  const step = turned ? 74 : 44;
  let last = -Infinity;
  const spots = ends.map((it) => {
    const spot = turned ? put(BENCH.to, it.at)[0] : -put(BENCH.to, it.at)[1];
    last = max(spot, last + step);
    return last;
  });
  spots.reduceRight((next, spot, i) => (spots[i] = min(spot, next - step)), (turned ? left + wideness - 26 : -up - 16) + step);
  ends.forEach((it, i) => {
    const [a, b] = turned ? [spots[i], up + tall + 14] : [left + wideness + 10, -spots[i]];
    c.fillStyle = theme.soft;
    c.fillText(output(it.rung), a, b - (turned ? 0 : 9));
    c.fillStyle = theme.ink;
    c.fillText(`${round(100 * it.share)}%`, a, b + (turned ? 17 : 8));
    c.fillStyle = theme.strong;
    c.fillRect(turned ? a - 20 * min(it.share, 1) : a, b + (turned ? 27 : 18), 40 * min(it.share, 1), 3);
  });

  // The level, how far it is, and what is left to place.
  c.textBaseline = "alphabetic";
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  c.font = `15px ${SANS}`;
  const kinds = [["mirror", "mirror"], ["splitter", "splitter"]].filter(([k]) => Number.isFinite(f.left[k]) && f.left[k] > 0).map(([k, name]) => `${f.left[k]} ${name}${f.left[k] > 1 ? "s" : ""}`);
  const first = `${level.name}: ${level.pairs ? "S" : "fringe"} ${reached(f.value, level)}${level.goal === undefined ? "" : f.won ? ", closed" : ` of ${want(level)}`}`;
  const limit = level.least ?? level.most;
  const second = [limit === undefined ? null : `gravity ${f.fall === null ? "–" : round(abs(f.fall))} of ${level.least ? "at least" : "at most"} ${limit} rad`, f.answering || !kinds.length ? null : `left: ${kinds.join(", ")}`].filter(Boolean).join(" · ");
  const [x, y] = [turned ? 12 : left, up - (small ? 24 : 9)];
  c.fillText(first, x, y);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  if (small) c.fillText(second, x, y + 17);
  else {
    c.textAlign = "right";
    c.fillText(second, turned ? w - 12 : left + wideness, y);
  }
}

/** The shares in the outputs over a whole turn of the last pulse's phase. */
function chart(c, { frame: { fringe, phase, value }, params, w, h, theme }) {
  const level = levelOf(params);
  const y = (v) => h - 18 - v * (h - 26);
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  polyline(c, [[0, y(1)], [w, y(1)]], theme.line, 1, [3, 4]);
  const styles = [[theme.strong, 2.25, []], [theme.soft, 2, [6, 4]], [theme.bar, 1.5, [2, 4]]];
  fringe.forEach(([, line], i) => {
    polyline(c, line.map((v, k) => [(k / LOOKS) * w, y(v)]), ...styles[i]);
    const k = min((phase / TAU) * LOOKS, LOOKS - 1e-6);
    const j = Math.floor(k);
    disc(c, (k / LOOKS) * w, y(line[j] + (k - j) * (line[j + 1] - line[j])), 3.5, styles[i][0]);
  });
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  c.fillText("0", 2, h - 4);
  c.textAlign = "right";
  c.fillText("one turn", w - 2, h - 4);
}

// --- in words ---------------------------------------------------------------------------------------------------------------------------
const ms = (t) => (t / 1000).toFixed(3);
const near2 = (v) => (v < 9.95 ? v.toFixed(1) : String(round(v)));
function story(f, params) {
  const level = levelOf(params);
  const { left, gap, size, closed, won, pulses, show, answering } = f;
  if (show) return "The last pulse slides to and fro. Where the two clouds meet on it, the phase of its light sends the atoms up or down. Elsewhere it does nothing. Press on the picture to place your own.";
  const placed = pulses.some((it) => !it.fixed);
  const last = pulses.at(-1);
  if (won) return `Closed. ${level.done}${answering ? "" : params.level < LEVELS.length ? " On to the next level." : ""}`;
  if (!placed) return level.words;
  if (level.goal === undefined) return `${level.words} ${gap === null ? "Nothing meets on the last pulse." : `On the last pulse the clouds are ${near2(abs(gap))} µm apart.`}`;
  if (closed && !f.parted) return `The atoms swing with the phase, but the clouds were never more than ${near2(f.widest ?? 0)} µm apart. That is one longer pulse in two parts, not a loop. Let them part by at least ${BENCH.part} µm.`;
  if (closed) return level.least ? `The loop is closed, but gravity writes only ${round(abs(f.fall))} rad. Keep the clouds further apart, for longer.` : `The loop is closed, but gravity writes ${round(abs(f.fall))} rad. Slide both mirrors together.`;
  if (left.mirror + left.splitter > 0 && pulses.length < 2 + level.given.length) return level.words;
  if (gap === null && left.mirror + left.splitter > 0) return level.words;
  if (gap === null) return "The last pulse finds clouds in only one of the two momentum states that it joins. There is nothing for it to bring together.";
  if (last.kind === "mirror") return "The last pulse is a mirror. It turns every cloud around and mixes nothing. A loop closes on a beam splitter.";
  if (abs(gap) > size / 2) return `The clouds pass ${near2(abs(gap))} µm from each other on the last pulse, and each is ${near2(size)} µm wide. They have ${gap > 0 ? "already crossed" : "yet to meet"}.`;
  return f.duration > 12 ? "The clouds meet, but these pulses are too slow for the faster and slower atoms. Shorter ones take more of the cloud along." : "The clouds meet, but too many atoms went another way. Look for a way with fewer losses, or another duration.";
}

const it_ = define({
  name: "interferometer",
  title: "Close the interferometer",
  tab: "Interferometer",
  shape: "full",
  kind: "games",
  line: "Place pulses of light so that the halves of an atom cloud meet and interfere.",
  thumb: { from: 0, to: 6, seconds: 8, width: 560, fade: 0 },
  modes: "tool",
  params: {
    tool: choice("What a press puts in", [["mirror", "Mirror"], ["splitter", "Beam splitter"], ["remove", "Remove"]], "mirror", { look: true }),
    level: choice("Level", LEVELS.map(({ name }, i) => [i + 1, `${i + 1}. ${name}`]), 1),
    bench: choice("Pulses", [["yours", "Yours"], ["answer", "A worked answer"]], "yours"),
    duration: range("Duration of a pulse, full width at half maximum", [5, 60, 1], 20, { text: (v) => `${v} µs`, off: (p) => p.bench === "answer" }),
    spread: range("Velocity spread of the cloud, rms", [1, 8, 0.5], 2, { text: (v) => `${v} mm/s`, when: (p) => levelOf(p).spread === null }),
  },
  clock: { unit: "turns", step: 0.05, pace: () => BENCH.pace },
  still: 0.3,
  heavy: true,
  simulate: (params) => new Puzzle(params),
  readings: ({ height, contrast, S, gap, fall, won, solved }) => ({ fringe: height, contrast, S, gap, gravity: fall, closed: +won, solved: Object.keys(solved).length }),
  again: { label: "Clear", act: "clear", play: true },
  buttons: [
    { label: "Next level", set: ({ level }) => ({ level: (level % LEVELS.length) + 1, bench: "yours" }), play: true },
  ],
  pictures: {
    stage: canvas(draw, {
      hand,
      label: "A cloud of atoms in space and time. Pulses of light cross the picture where they are fired, and split the cloud or turn it around. Press to place a pulse, and drag it along. With the keyboard, Enter places one, the arrow keys move it, square brackets choose another and Delete takes it out.",
    }),
    chart: canvas(chart, { label: "The share of atoms in each output, over a whole turn of the last pulse's phase" }),
  },
  words: [
    "Time runs one way and height the other. The light fills the whole picture at once: a full mark turns clouds around, a half full one splits them. Press to place a pulse and drag it into place, or move it by a microsecond with the arrow keys.",
    STORY,
    "The phase of the last pulse turns all the time. Once the halves meet on it, the outputs blink in turn. The height of that fringe, as a share of all atoms, is what counts.",
  ],
  tell: (f, params) => {
    const level = levelOf(params);
    const names = f.fringe.map(([name]) => name);
    return {
      story: story(f, params),
      figure: level.pairs ? [f.S.toFixed(2), `S from four settings, all pairs counted. Wanted ${want(level)}. Local accounts stop at 2`] : [percent(f.height), level.goal ? `fringe height, wanted ${want(level)}` : "fringe height"],
      bar: { value: level.pairs ? f.S / (2 * SQRT2) : f.height, mark: level.goal === undefined ? null : level.pairs ? level.goal / (2 * SQRT2) : level.goal },
      key: names.length ? `Share of ${level.pairs ? "pairs" : "atoms"} against the last pulse's phase. ${names.map((n, i) => `${["Line", "Dashed", "Dotted"][i]}: ${n}`).join(". ")}.` : "",
      rows: [
        ["Levels closed", `${Object.keys(f.solved).length} of ${LEVELS.length - 1}`],
        ["Contrast of that output", level.pairs ? null : percent(f.contrast)],
        ["Visibility among pairs in the main outputs", level.pairs ? percent(f.contrast) : null],
        ["Clouds apart on the last pulse", f.gap === null ? "–" : `${near2(abs(f.gap))} µm`],
        ["Width of a cloud there, rms", `${near2(f.size)} µm`],
        ["Furthest apart on the way", f.widest === null ? "–" : `${near2(f.widest)} µm`],
        ["Phase that gravity writes", level.pairs ? null : f.fall === null ? "–" : `${round(abs(f.fall))} rad`],
        ["Atoms in other momentum states", percent(1 - f.outs.reduce((s, { share }) => s + share, 0))],
        ["Duration of a pulse", `${f.duration} µs`],
        ["Peak Rabi frequency, mirror", `${f.rabi.mirror.toFixed(1)} kHz`],
        ["Peak Rabi frequency, splitter", `${f.rabi.splitter.toFixed(1)} kHz`],
        ["Velocity spread of the cloud", `${level.spread ?? params.spread} mm/s`],
        ["Times of the pulses", f.pulses.length ? f.pulses.map(({ t }) => ms(t)).join(", ") + " ms" : "–"],
      ],
    };
  },
  notes: [
    ["What is computed", "The Schrödinger equation of one atom in one dimension. A pulse is a matrix between momentum states, integrated through its Gaussian envelope for each velocity in the cloud, with every order of diffraction kept that could matter. So pulses that are too long for the cloud, or short enough to leak, do what they would. Between pulses each state only turns its phase. The fringe is what is left after the cloud's velocities are averaged over."],
    ["The numbers", "Metastable helium-4 and first-order Bragg pulses from two beams at 1083 nm that cross at 90°. One kick is 2ħk, or 130 mm/s, so clouds that differ by one move 130 µm apart in a millisecond. The strength of each pulse is set for an atom at rest in its lattice: a mirror for as many atoms as possible, a beam splitter for half."],
    ["The picture", "It falls with the cloud, and rises with half of the first kick. Colour is the phase of the wave's envelope and brightness follows its size. The cloud starts as small as its spread of velocities allows. A real one is larger, which would blur the picture and leave the fringe as it is, because the outputs are told apart by momentum. Fringes between clouds that cross are half a micrometre apart and are not drawn."],
    ["Gravity", "The beams' frequencies follow the fall, as in a gravimeter, so every pulse stays on resonance. The phase given is what falling along the lattice would add if they did not: k_eff g T² for one loop. The fringe scan leaves it out, because a phase that is the same for every atom only shifts the fringe."],
    ["Pairs", "The two atoms leave one place with opposite momenta, in both ways at once, and each has a velocity spread of its own. They are helium-4 both, and the same pulses act on both. The last pulse's phase is turned for one of them only. The picture shows that atom, given that the other came out going up. S is worked out from all four correlations of a CHSH test, with two phases a quarter turn apart for each atom, at the best of them. An atom that ends up in neither main output counts as 0, so no pair is left out and the bound of 2 holds as it is. That is for detectors that miss nothing. In a lab, pairs are lost, and either the lost ones are counted or fair sampling has to be assumed."],
    ["What is left out", "Interactions between atoms, uneven light, laser noise, and losses of any kind. Pulses stay three durations apart, so that they hardly overlap. Real loops do worse than these."],
  ],
});
return { default: it_, BENCH, LEVELS, chsh, arrange, Puzzle };
})();

// demos/ion-gate.js
const m_demos_ion_gate_js = (() => {
// Two trapped ions become entangled through the motion they share. Light pushes the parts of their state round loops in phase space; when
// the loops close, the motion is as it was, and only the phase that the area gave is left. That phase is the colour.

const qm = m_js_qmkit_js;
const { css, phaseColour } = m_demos_kit_colour_js;
const { STORY, define, range } = m_demos_kit_define_js;
const { SANS, SERIF, disc, percent, polyline, signed } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;

const COUPLING = 2 * Math.PI * 0.005; // radians a microsecond, so that a gate of one loop takes 100 µs
const TREMBLE = 9; // swings of the drawn ions in a gate; real ones make a hundred and more
const SPAN = 4; // kHz either way
const EDGE = 2.3; // spreads from the middle of a patch to where it has faded out

/** The gate with these settings, and the time that its light is on: always the one that would be right without the error. */
function gateFor({ loops, off, warm, heating }, error = off) {
  const { detuning, time } = qm.ions.design({ coupling: COUPLING, loops: Math.max(1, Math.round(loops)) });
  return { gate: qm.ions.gate({ coupling: COUPLING, detuning: detuning + 2 * Math.PI * error * 1e-3, nbar: warm, heating: heating * 1e-6 }), time };
}

class IonGate {
  t = 0;
  constructor(params) {
    this.set(params);
  }
  set(params) {
    const { gate, time } = gateFor(params);
    Object.assign(this, { gate, end: time, spread: Math.sqrt(params.warm + 0.5) / Math.SQRT2 });
    const n = 160;
    this.curves = Array.from({ length: n + 1 }, (_, i) => {
      const { both0, odd, both1 } = gate.populations((i * time) / n);
      return [i / n, both0, both1, odd];
    });
    this.t = Math.min(this.t, time);
    return true;
  }
  advance(by) {
    this.t = Math.min(this.t + by, this.end);
  }
  seek(t) {
    this.t = Math.min(t, this.end);
  }
  frame() {
    const { gate, t, end, curves, spread } = this;
    const a = gate.displacement(t);
    const points = Math.max(2, Math.ceil((t / gate.loopTime) * 72));
    const path = Array.from({ length: points + 1 }, (_, i) => gate.displacement((i * t) / points)).map((z) => [z.re, z.im]);
    return {
      s: t / end, end, alpha: [a.re, a.im], path, phase: gate.phase(t), radius: gate.radius, spread, curves,
      ...gate.populations(t), fidelity: gate.fidelity(t), last: gate.fidelity(end), apart: Math.hypot(a.re, a.im),
    };
  }
}

const it_ = define({
  name: "ion-gate",
  title: "Trapped-ion gate",
  line: "Two ions share a wobble, trace a loop with it and come out entangled.",
  thumb: { from: 0, to: (p, end) => end, seconds: 6, hold: 1, width: 560 },
  params: {
    loops: range("Loops", [1, 5, 1], 1),
    off: range("Error in the detuning", [-SPAN, SPAN, 0.1], 0, { text: (v) => `${signed(v, 1)} kHz` }),
    warm: range("Motion at the start", [0, 10, 0.5], 0, { text: (v) => (v ? `${v.toFixed(1)} quanta` : "none") }),
    heating: range("Heating by stray fields", [0, 3000, 100], 0, { text: (v) => (v ? `${v} quanta/s` : "none") }),
  },
  presets: {
    "Just right": { loops: 1, off: 0, warm: 0, heating: 0 },
    "Warm, but closed": { loops: 1, off: 0, warm: 6, heating: 0 },
    "Warm and not closed": { loops: 1, off: 1.5, warm: 6, heating: 0 },
    "Three loops": { loops: 3, off: 0, warm: 0, heating: 0 },
  },
  clock: { unit: "µs", rest: 2.5, step: 5, pace: (p, run) => (run?.end ?? 100) / 8 },
  still: (p) => 0.62 * gateFor(p).time,
  scrub: { step: 0.5, text: (t) => `${t.toFixed(0)} µs` },
  simulate: (params) => new IonGate(params),
  readings: ({ both0, both1, odd, fidelity, last, phase }) => ({ both0, both1, odd, fidelity, last, phase }),
  pictures: {
    stage: canvas(draw, {
      label: "Two ions side by side, and under them phase space. Two patches leave the middle in opposite directions, run round a loop each and come back, while their colour changes. To the right, the chances to find both ions in 0 or both in 1, which meet at a half.",
    }),
    chart: canvas(chart, { label: "How good the gate is at its end, against the error in the detuning" }),
  },
  words: [
    "Two ions repel each other, so they move as one. Light that depends on their spins pushes them: one way if both point along +x, the other way if both point along −x, and not at all if they differ. Both ions start in 0, and that is all three at once, in superposition.",
    STORY,
  ],
  tell: ({ s, both0, both1, odd, phase, fidelity, last, apart }, p) => {
    const ended = s > 0.999;
    const closed = apart < 0.03;
    return {
      story: !ended
        ? s < 0.02
          ? "Both ions start in 0. No spin has a partner yet."
          : "The pushed parts run round their loops, and their colour shows the phase that they pick up on the way. As long as they are apart, the motion knows which way the spins point, and that spoils the entanglement."
        : last > 0.999
          ? `The loop${p.loops > 1 ? "s are" : " is"} closed. The motion has forgotten everything, and only the phase is left: a quarter turn. The ions are now either both 0 or both 1, and neither is until someone looks.`
          : !closed && p.warm > 2
            ? "The loop did not close, and the ions were warm. The warmer they start, the finer the detail that the motion keeps about the spins, so a small gap costs a lot."
            : !closed
              ? "The loop did not close. The motion still holds a little of what the spins did, and the phase is off as well."
              : p.heating
                ? "The loop closed, but stray fields kicked the ions while they were out on it, so the phase is no longer sure. Smaller loops, and more of them, suffer less from each kick."
                : "The loops closed, but not with the right phase.",
      figure: [percent(fidelity), "match with the fully entangled pair"],
      key: "That match at the end of the gate, against the error in the detuning. Dashed: the same gate with cold ions and no stray fields.",
      rows: [
        ["Both in 0", percent(both0)],
        ["Both in 1", percent(both1)],
        ["One in each", percent(odd)],
        ["Phase from the loops", `${((phase * 180) / Math.PI).toFixed(0)}°, and 90° is wanted`],
        ["Match at the end of the gate", percent(last)],
        ["Surely entangled now", fidelity > 0.5 + 1e-6 ? "yes, being above 50%" : "not shown, being 50% or less"],
      ],
    };
  },
  notes: [
    ["The model", "The gate of Sørensen and Mølmer (Physical Review Letters 82, 1971, 1999; Physical Review A 62, 022311, 2000), for one shared mode and ions that stay small compared with the light's wavelength, solved in closed form. The coupling is 5 kHz, so one loop takes 100 µs and more loops take longer. The light goes off at the time that would be right without the error."],
    ["Warm ions", "The loop is the same wherever the motion starts, so a warm start does no harm to a loop that closes. In a real trap it does some, because the push itself depends a little on the motion. That is left out here. Heating is another matter: kicks during the gate cost about the rate times the time over twice the number of loops."],
    ["The picture", "A patch is where the shared motion may be found, in position across and momentum up, seen from a frame that turns with the trap. The filled loop has the colour of its phase, which starts at the colour of the patch that stays put. The ions above are drawn out of scale and slowed down, with a ghost for each of the three parts."],
  ],
});

// --- the pictures ----------------------------------------------------------------------------------------------------------------------------------
const thin = (colour, a) => colour.replace(")", ` / ${a.toFixed(3)})`);

function draw(c, state) {
  const { w, h, theme, room, frame } = state;
  const small = w < 620;
  const stacked = w < 1.15 * (h - room);
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - room;
  const hue = css(phaseColour(Math.cos(frame.phase), Math.sin(frame.phase)));
  const still = css(phaseColour(1, 0));
  const parts = [[0, still, 0.5], [1, hue, 0.25], [-1, hue, 0.25]];
  if (stacked) {
    pair(c, state, { x: 0, y: 0, w, h: 0.17 * bottom }, parts);
    loop(c, state, { x: gutter, y: 0.17 * bottom, w: w - 2 * gutter, h: 0.46 * bottom }, parts);
    curves(c, state, { x: gutter + 34, y: 0.68 * bottom, w: w - 2 * gutter - 34 - 34, h: 0.32 * bottom - 28 });
    return;
  }
  const wide = 0.54 * w;
  pair(c, state, { x: 0, y: 0, w: wide, h: 0.24 * bottom }, parts);
  loop(c, state, { x: gutter, y: 0.22 * bottom, w: wide - gutter, h: 0.78 * bottom - 8 }, parts);
  curves(c, state, { x: wide + 70, y: 44, w: w - wide - 70 - gutter - 40, h: bottom - 44 - 36 });
}

/** The ions themselves: one glow for each part of the state. */
function pair(c, { frame, theme }, box, parts) {
  const { alpha, s } = frame;
  const middle = box.y + 0.56 * box.h;
  const r = Math.min(0.2 * box.h, 17);
  const gap = Math.min(0.17 * box.w, 88);
  const swing = Math.min(0.28 * gap, 26);
  const turn = 2 * Math.PI * TREMBLE * s;
  const by = swing * (alpha[0] * Math.cos(turn) + alpha[1] * Math.sin(turn));
  const x0 = box.x + box.w / 2;
  polyline(c, [[x0 - 2.4 * gap, middle], [x0 + 2.4 * gap, middle]], theme.line, 1);
  for (const side of [-1, 1]) {
    for (const [m, colour, weight] of parts) {
      const x = x0 + side * gap + m * by;
      const g = c.createRadialGradient(x, middle, 0, x, middle, 2.3 * r);
      g.addColorStop(0, thin(colour, 0.35 + weight));
      g.addColorStop(0.3, thin(colour, 0.2 + 0.7 * weight));
      g.addColorStop(1, thin(colour, 0));
      c.fillStyle = g;
      c.fillRect(x - 2.3 * r, middle - 2.3 * r, 4.6 * r, 4.6 * r);
    }
    for (const [m, , weight] of parts) disc(c, x0 + side * gap + m * by, middle, 0.36 * r, theme.veil(0.2 + weight));
  }
}

function loop(c, { frame, theme }, box, parts) {
  const { alpha, path, radius, spread, phase } = frame;
  const reach = 2 * radius + EDGE * spread;
  const [x0, y0] = [box.x + box.w / 2, box.y + box.h / 2];
  const scale = Math.min(box.w / 2 / reach, box.h / 2 / (radius + EDGE * spread));
  const put = (m, [a, b]) => [x0 + m * a * scale, y0 - m * b * scale];
  polyline(c, [[box.x, y0], [box.x + box.w, y0]], theme.line, 1);
  polyline(c, [[x0, box.y + 4], [x0, box.y + box.h - 4]], theme.line, 1);
  const colour = parts[1][1];
  // The area so far. Every loop lies on the last one, so more of them are more solid.
  for (const m of [1, -1]) {
    c.beginPath();
    path.forEach((p, i) => c[i ? "lineTo" : "moveTo"](...put(m, p)));
    c.closePath();
    c.fillStyle = thin(colour, Math.min(0.24 + 0.05 * Math.abs(phase), 0.45));
    c.fill();
  }
  for (const [m, tint, weight] of parts) {
    const [x, y] = put(m, alpha);
    const r = EDGE * spread * scale;
    const g = c.createRadialGradient(x, y, 0, x, y, r);
    const fade = (v) => (Math.exp(-((EDGE * v) ** 2) / 2) - Math.exp(-(EDGE ** 2) / 2)) / (1 - Math.exp(-(EDGE ** 2) / 2));
    for (const v of [0, 0.12, 0.25, 0.37, 0.5, 0.65, 0.8, 1]) g.addColorStop(v, thin(tint, (0.35 + weight) * fade(v)));
    c.fillStyle = g;
    c.fillRect(x - r, y - r, 2 * r, 2 * r);
  }
  for (const [m, tint] of parts) disc(c, ...put(m, alpha), spread * scale, null, thin(tint, 0.6), 1);
  for (const m of [1, -1]) polyline(c, path.map((p) => put(m, p)), colour, 2.5);
  for (const [m] of parts) disc(c, ...put(m, alpha), 4, theme.strong);
  c.font = `17px ${SERIF}`;
  c.fillStyle = theme.ink;
  c.textBaseline = "middle";
  c.textAlign = "center";
  const apart = Math.hypot(...alpha) * scale;
  if (apart > 34) {
    for (const [m, text] of [[1, "|++⟩"], [-1, "|−−⟩"]]) {
      const [x, y] = put(m, alpha);
      c.fillText(text, Math.min(Math.max(x + (m * alpha[0] >= 0 ? 28 : -28), box.x + 20), box.x + box.w - 20), y - 14);
    }
    c.fillStyle = theme.soft;
    c.fillText("|+−⟩, |−+⟩", x0, y0 + 20);
  }
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  c.fillText("position", box.x + box.w, y0 + 14);
  c.textAlign = "left";
  c.fillText("momentum", x0 + 8, box.y + 12);
}

function curves(c, { frame, theme }, box) {
  const { s, curves, end, both0, both1, odd } = frame;
  const [x, y] = [(v) => box.x + v * box.w, (v) => box.y + (1 - v) * box.h];
  c.font = `13px ${SANS}`;
  c.textBaseline = "middle";
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  for (const v of [0, 0.5, 1]) {
    c.fillText(`${100 * v}%`, box.x - 8, y(v));
    polyline(c, [[x(0), y(v)], [x(1), y(v)]], theme.line, 1);
  }
  c.textAlign = "left";
  c.fillText("Found in", box.x, box.y - 16);
  c.textAlign = "center";
  c.fillText(`${Math.round(s * end)} µs`, Math.min(Math.max(x(s), box.x + 20), x(1) - 10), box.y + box.h + 16);
  const now = [both0, both1, odd];
  [[1, theme.strong, 3, []], [2, theme.strong, 1.5, []], [3, theme.soft, 1.5, [5, 4]]].forEach(([k, style, width, dash], i) => {
    polyline(c, curves.map((p) => [x(p[0]), y(p[k])]), theme.line, 1);
    polyline(c, [...curves.filter((p) => p[0] < s).map((p) => [x(p[0]), y(p[k])]), [x(s), y(now[i])]], style, width, dash);
    disc(c, x(s), y(now[i]), i === 2 ? 3 : 4.5, i === 2 ? theme.soft : theme.strong);
  });
  // Names at the ends of the lines, kept from lying on each other.
  const names = [["00", 1, theme.ink], ["11", 2, theme.ink], ["01, 10", 3, theme.soft]].map(([text, k, style]) => ({ text, style, y: y(curves.at(-1)[k]) - (k === 1 ? 1 : 0) }));
  names.sort((a, b) => a.y - b.y);
  for (let i = 1; i < 3; i++) names[i].y = Math.max(names[i].y, names[i - 1].y + 16);
  c.textAlign = "left";
  for (const it of names) {
    c.fillStyle = it.style;
    c.fillText(it.text, x(1) + 8, it.y);
  }
}

function chart(c, { frame, params, w, h, theme }) {
  const [x, y] = [(v) => 5 + ((v + SPAN) / (2 * SPAN)) * (w - 10), (v) => h - 4 - v * (h - 10)];
  const curve = (p) => Array.from({ length: 121 }, (_, i) => -SPAN + (i * SPAN) / 60).map((v) => {
    const { gate, time } = gateFor(p, v);
    return [x(v), y(gate.fidelity(time))];
  });
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  polyline(c, [[0, y(0.5)], [w, y(0.5)]], theme.line, 1);
  if (params.warm || params.heating) polyline(c, curve({ ...params, warm: 0, heating: 0 }), theme.soft, 1.5, [5, 5]);
  polyline(c, curve(params), theme.strong, 2);
  disc(c, x(params.off), y(frame.last), 4.5, theme.strong);
}
return { default: it_, gateFor, IonGate };
})();

// demos/noughts-rules.js
const m_demos_noughts_rules_js = (() => {
// The rules of quantum noughts and crosses, the quantum state behind a position, and a search that plays it without a mistake.
// Allan Goff's rules: American Journal of Physics 74, 962 (2006). What draws and plays it is in noughts.js.

/** Rows, columns and diagonals. Squares count from 0, row by row. */
const LINES = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8], [0, 4, 8], [2, 4, 6]];
/** Whose turn it is once `n` moves are made, and also who picks if the last of them closed a loop. Crosses are 0 and noughts 1. */
const mover = (n) => n % 2;

/**
 * A position is `marks`, the two squares of each move in turn, the same square twice once it is settled, and `loop`: the numbers of the
 * moves in the loop that the last one closed, while it waits to be settled, or null. Moves are numbered from 0 here and from 1 on the board.
 */
const START = Object.freeze({ marks: Object.freeze([]), loop: null });
const settled = ([a, b]) => a === b;

/** The squares that a mark can still go to. */
function free({ marks }) {
  const taken = new Set(marks.filter(settled).map(([a]) => a));
  return [0, 1, 2, 3, 4, 5, 6, 7, 8].filter((s) => !taken.has(s));
}

/** The moves that lead from square `a` to square `b` through squares they share, or null if none do. There is never more than one way. */
function path(marks, a, b, used = []) {
  if (a === b) return [];
  for (let i = 0; i < marks.length; i++) {
    const [c, d] = marks[i];
    if (c === d || used.includes(i) || (a !== c && a !== d)) continue;
    const rest = path(marks, a === c ? d : c, b, [...used, i]);
    if (rest) return [i, ...rest];
  }
  return null;
}

/** The position after a mark in squares `a` and `b`. Only the last free square takes both halves of a mark. */
function place(position, a, b) {
  const { marks, loop } = position;
  const open = free(position);
  if (loop || !open.includes(a) || !open.includes(b) || (a === b) !== (open.length === 1)) throw new RangeError(`no mark can go to ${a} and ${b}`);
  const way = a === b ? null : path(marks, a, b);
  return { marks: [...marks, [a, b]], loop: way && [...way, marks.length] };
}

/** Settles move `i` in `square`, and with it every mark that this pushes out of a square. `order` is how it ran through them. */
function settle(marks, i, square) {
  const out = marks.slice();
  const order = [];
  for (const queue = [[i, square]]; queue.length;) {
    const [k, s] = queue.shift();
    if (settled(out[k])) continue;
    out[k] = [s, s];
    order.push(k);
    out.forEach(([a, b], j) => a !== b && (a === s || b === s) && queue.push([j, a === s ? b : a]));
  }
  return { marks: out, order };
}
/** The two ways to settle the loop that waits. */
const outcomes = ({ marks }) => marks.at(-1).map((s) => settle(marks, marks.length - 1, s));

/**
 * The points of crosses and noughts, the lines that earned them, and whether the game is over. Only settled marks count. If both
 * have a line at once, the one that was complete with an earlier move is worth a point and the other half a point.
 */
function score(marks) {
  const at = Array(9).fill(null);
  marks.forEach(([a, b], i) => a === b && (at[a] = i));
  const best = [null, null];
  for (const squares of LINES) {
    const moves = squares.map((s) => at[s]);
    if (moves.includes(null) || new Set(moves.map(mover)).size > 1) continue;
    const who = mover(moves[0]);
    const last = Math.max(...moves);
    if (!best[who] || last < best[who].last) best[who] = { who, squares, last };
  }
  const lines = best.filter(Boolean).sort((p, q) => p.last - q.last);
  const points = [0, 0];
  lines.forEach(({ who }, i) => (points[who] = i ? 0.5 : 1));
  return { points, lines, over: lines.length > 0 || !at.includes(null) };
}

// --- the state ------------------------------------------------------------------------------------------------------------------------
/**
 * Every board that the marks can still settle to: the square of each move, no two in the same one. A position's state is the sum of
 * them all with equal amplitudes. That is what is left of (|a⟩ + |b⟩)/√2 for each move once the terms with two marks in a square are gone.
 * There are at most 27.
 */
function boards(marks) {
  return marks.reduce((all, mark) => all.flatMap((board) => [...new Set(mark)].filter((s) => !board.includes(s)).map((s) => [...board, s])), [[]]);
}

/** For each move the odds that it is in its first square, and how entangled it is with all the others, in bits. */
function odds(marks) {
  const all = boards(marks);
  const known = new Set(all.map(String));
  return marks.map(([a, b], i) => {
    if (a === b) return { first: 1, bits: 0 };
    const here = all.filter((board) => board[i] === a);
    // The mark's own state is [[p, c], [c, 1 − p]]: c counts the boards that stay possible when this mark alone changes places.
    const p = here.length / all.length;
    const c = here.filter((board) => known.has(String(board.map((s, j) => (j === i ? b : s))))).length / all.length;
    const r = Math.hypot(2 * p - 1, 2 * c);
    return { first: p, bits: [(1 + r) / 2, (1 - r) / 2].reduce((s, v) => (v > 1e-12 ? s - v * Math.log2(v) : s), 0) };
  });
}

/** Of runs in which every mark goes to either of its squares at random, the share that never puts two in one: what a laboratory would keep. */
const kept = (marks) => boards(marks).length / 2 ** marks.filter((m) => !settled(m)).length;

// --- perfect play -----------------------------------------------------------------------------------------------------------------------
// Pairs of squares, a ≤ b, have numbers from 0 to 44. A position is then a number in base 46 with a digit for each move, which a
// double holds exactly, and of the eight ways to turn and flip the board the least one stands for all.
const PAIR = Array.from({ length: 9 }, () => new Uint8Array(9));
const PAIRS = [];
for (let a = 0; a < 9; a++) for (let b = a; b < 9; b++) PAIR[a][b] = PAIR[b][a] = PAIRS.push([a, b]) - 1;
const TURNS = Array.from({ length: 8 }, (_, s) => Array.from({ length: 9 }, (_, i) => {
  let [r, c] = [Math.floor(i / 3), i % 3];
  if (s & 4) [r, c] = [c, r];
  if (s & 1) r = 2 - r;
  if (s & 2) c = 2 - c;
  return 3 * r + c;
}));
const DIGIT = Float64Array.from({ length: 8 * 9 * 81 }, (_, q) => {
  const [turn, i, a, b] = [Math.floor(q / 729), Math.floor(q / 81) % 9, Math.floor(q / 9) % 9, q % 9];
  return (PAIR[TURNS[turn][a]][TURNS[turn][b]] + 1) * 46 ** i;
});
const MASKS = LINES.map((l) => l.reduce((m, s) => m | (1 << s), 0));

/**
 * Searches every way that a game can go on. A value is the points of crosses less those of noughts, with best play from both.
 * With `chance` a loop settles either way with odds of one half, and a value is an average.
 */
class Search {
  #known = new Map();
  #a = Array.from({ length: 10 }, () => new Uint8Array(9)); // the squares of each move, for each depth
  #b = Array.from({ length: 10 }, () => new Uint8Array(9));
  constructor({ chance = false } = {}) {
    this.chance = chance;
  }
  /** What a position is worth. */
  value({ marks, loop }, low = -1, high = 1) {
    if (score(marks).over) return score(marks).points.reduce((x, o) => x - o);
    const [a, b] = [this.#a[marks.length], this.#b[marks.length]];
    marks.forEach(([p, q], i) => ([a[i], b[i]] = [p, q]));
    return loop ? this.#settle(marks.length, a[marks.length - 1], b[marks.length - 1], low, high) : this.#turn(marks.length, low, high);
  }
  /** All the moves, or ways to settle, that are worth the most to whoever has to choose: pairs of squares, or 0 and 1. */
  best(position) {
    const { marks, loop } = position;
    const sign = mover(marks.length) ? -1 : 1;
    const open = free(position);
    const options = loop
      ? outcomes(position).map(({ marks: next }, i) => [i, { marks: next, loop: null }])
      : open.length === 1 ? [[[open[0], open[0]], place(position, open[0], open[0])]]
        : open.flatMap((a) => open.filter((b) => b > a).map((b) => [[a, b], place(position, a, b)]));
    const top = loop ? Math.max(...options.map(([, next]) => sign * this.value(next))) : sign * this.value(position);
    // Whether a move is as good as the best takes less work to find out than what it is worth.
    const least = top - 1 / 1024;
    return options.filter(([, next]) => (sign > 0 ? this.value(next, least, top) >= top : -this.value(next, -top, -least) >= top)).map(([it]) => it);
  }
  /** The least of the eight numbers of a position. */
  #key(n) {
    const [a, b] = [this.#a[n], this.#b[n]];
    let key = Infinity;
    for (let turn = 0; turn < 8; turn++) {
      let k = 0;
      for (let i = 0, q = 729 * turn; i < n; i++, q += 81) k += DIGIT[q + 9 * a[i] + b[i]];
      if (k < key) key = k;
    }
    return key;
  }
  /** Worth with `n` moves made and nothing waiting to settle, exact between `low` and `high`, and otherwise a bound on the right side. */
  #turn(n, low, high) {
    const key = this.#key(n);
    const seen = this.#known.get(key);
    let [least, most] = seen ?? [-1, 1];
    if (least >= high || least === most) return least;
    if (most <= low) return most;
    const [from, to] = [low = Math.max(low, least), high = Math.min(high, most)];
    const crosses = mover(n) === 0;
    const [a, b, group] = [this.#a[n], this.#b[n], [0, 1, 2, 3, 4, 5, 6, 7, 8]];
    let full = 0;
    for (let i = 0; i < n; i++) {
      if (a[i] === b[i]) full |= 1 << a[i];
      else {
        const [g, h] = [group[a[i]], group[b[i]]];
        for (let s = 0; s < 9; s++) if (group[s] === g) group[s] = h;
      }
    }
    let value = crosses ? -Infinity : Infinity;
    const last = 31 - Math.clz32(511 & ~full);
    if (full === (511 & ~(1 << last))) value = this.#put(n, last, last, false, low, high);
    // Loops first: they leave the least to look at.
    else search: for (const closes of [true, false]) {
      for (let p = 0; p < 9; p++) {
        if (full & (1 << p)) continue;
        for (let q = p + 1; q < 9; q++) {
          if (full & (1 << q) || (group[p] === group[q]) !== closes) continue;
          const v = this.#put(n, p, q, closes, low, high);
          if (crosses) {
            if (v > value) value = v;
            if (v > low) low = v;
          } else {
            if (v < value) value = v;
            if (v < high) high = v;
          }
          if (low >= high) break search;
        }
      }
    }
    if (value <= from) most = Math.min(most, value);
    else if (value >= to) least = Math.max(least, value);
    else least = most = value;
    this.#known.set(key, [least, most]);
    return value;
  }
  #put(n, p, q, closes, low, high) {
    const [a, b] = [this.#a[n + 1], this.#b[n + 1]];
    a.set(this.#a[n]);
    b.set(this.#b[n]);
    [a[n], b[n]] = [p, q];
    if (p === q) return this.#points(n + 1) ?? 0;
    return closes ? this.#settle(n + 1, p, q, low, high) : this.#turn(n + 1, low, high);
  }
  /** Worth once the last move has closed a loop between `p` and `q`. */
  #settle(n, p, q, low, high) {
    const [a, b] = [this.#a[n].slice(), this.#b[n].slice()];
    const one = (square, low, high) => {
      this.#a[n].set(a);
      this.#b[n].set(b);
      this.#push(n, n - 1, square);
      return this.#points(n) ?? this.#turn(n, low, high);
    };
    let value;
    if (this.chance) {
      // The other half is worth between −1 and 1, which says how closely this one has to be known.
      const first = one(p, 2 * low - 1, 2 * high + 1);
      if (first + 1 <= 2 * low) value = (first + 1) / 2;
      else if (first - 1 >= 2 * high) value = (first - 1) / 2;
      else value = (first + one(q, 2 * low - first, 2 * high - first)) / 2;
    } else if (mover(n) === 0) {
      value = one(p, low, high);
      if (value < high) value = Math.max(value, one(q, Math.max(low, value), high));
    } else {
      value = one(p, low, high);
      if (value > low) value = Math.min(value, one(q, low, Math.min(high, value)));
    }
    this.#a[n].set(a);
    this.#b[n].set(b);
    return value;
  }
  #push(n, i, square) {
    const [a, b] = [this.#a[n], this.#b[n]];
    if (a[i] === b[i]) return;
    a[i] = b[i] = square;
    for (let j = 0; j < n; j++) {
      if (a[j] === b[j]) continue;
      if (a[j] === square) this.#push(n, j, b[j]);
      else if (b[j] === square) this.#push(n, j, a[j]);
    }
  }
  /** Points of crosses less those of noughts, or null while there is no line and a square is free. */
  #points(n) {
    const [a, b] = [this.#a[n], this.#b[n]];
    const masks = [0, 0];
    for (let i = 0; i < n; i++) if (a[i] === b[i]) masks[i % 2] |= 1 << a[i];
    let [x, o] = [Infinity, Infinity];
    for (const line of MASKS) {
      const mine = (masks[0] & line) === line ? 0 : (masks[1] & line) === line ? 1 : -1;
      if (mine < 0) continue;
      let last = 0;
      for (let i = mine; i < n; i += 2) if (a[i] === b[i] && line & (1 << a[i])) last = i;
      if (mine) o = Math.min(o, last);
      else x = Math.min(x, last);
    }
    if (x < Infinity && o < Infinity) return x < o ? 0.5 : -0.5;
    return x < Infinity ? 1 : o < Infinity ? -1 : (masks[0] | masks[1]) === 511 ? 0 : null;
  }
}

/** What `Search.best` gives for the first two moves, which take it seconds: by who settles a loop, then by the first mark. */
const BOOK = {
  player: {
    "": [[0, 8], [2, 6]],
    "0,1": [[0, 2], [0, 4], [2, 4], [2, 8], [4, 8]],
    "0,2": [[1, 4]],
    "0,4": [[0, 2], [0, 4], [0, 6]],
    "0,5": [[0, 2], [1, 4], [2, 3], [2, 4], [2, 8], [3, 4], [4, 7], [4, 8], [6, 8]],
    "0,8": [[0, 2], [0, 4], [0, 6], [2, 4], [2, 6], [2, 8], [4, 6], [4, 8], [6, 8]],
    "1,3": [[0, 2], [0, 4], [0, 6], [0, 8], [1, 7], [2, 4], [2, 5], [2, 6], [2, 7], [2, 8], [3, 5], [4, 5], [4, 6], [4, 7], [4, 8], [5, 6], [6, 7], [6, 8]],
    "1,4": [[0, 8], [2, 6], [4, 7], [6, 8]],
    "1,7": [[0, 1], [0, 2], [0, 4], [0, 6], [0, 7], [0, 8], [1, 2], [1, 4], [1, 6], [1, 7], [1, 8], [2, 4], [2, 6], [2, 7], [2, 8], [3, 4], [4, 5], [4, 6], [4, 7], [4, 8], [6, 7], [6, 8], [7, 8]],
  },
  chance: {
    "": [[0, 2], [0, 6], [2, 8], [6, 8]],
    "0,1": [[4, 6]],
    "0,2": [[0, 1], [0, 2], [0, 4], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [2, 4], [3, 4], [4, 5], [4, 7], [6, 8]],
    "0,4": [[0, 4], [0, 8]],
    "0,5": [[0, 6]],
    "0,8": [[0, 8], [2, 6]],
    "1,3": [[2, 4], [2, 8], [4, 6], [6, 8]],
    "1,4": [[6, 8]],
    "1,7": [[0, 4], [2, 4], [4, 6], [4, 8]],
  },
};
const known = {};
/** All the best moves in a position, or ways to settle its loop. Where chance settles loops, the best on average. */
function best(position, chance = false) {
  const { marks } = position;
  const book = BOOK[chance ? "chance" : "player"];
  if (!marks.length) return book[""];
  if (marks.length === 1) {
    for (const turn of TURNS) {
      const found = book[marks[0].map((s) => turn[s]).sort()];
      if (found) return found.map((pair) => pair.map((s) => turn.indexOf(s)));
    }
  }
  return (known[chance] ??= new Search({ chance })).best(position);
}
return { LINES, mover, START, settled, free, path, place, settle, outcomes, score, boards, odds, kept, TURNS, Search, BOOK, best };
})();

// demos/noughts.js
const m_demos_noughts_js = (() => {
// Quantum noughts and crosses: every mark goes in two squares at once. Marks that share a square are entangled, and once they close a
// loop it has to settle one way or the other, which turns its marks into real ones. The rules, the state and the search for the best
// move are in noughts-rules.js. The game is Allan Goff's.

const { STORY, choice, define } = m_demos_kit_define_js;
const { SANS, SERIF, disc, percent, polyline } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;
const { START, best, boards, free, kept, mover, odds, outcomes, path, place, score, settled } = m_demos_noughts_rules_js;

const { PI, ceil, cos, floor, hypot, max, min, sin } = Math;
const clamp = (v) => min(max(v, 0), 1);
const ease = (v) => clamp(v) ** 2 * (3 - 2 * clamp(v));

/** Seconds: before a mark that is not yours, before a loop is settled for you, before play goes on after that, and after a show game. */
const WAIT = { mark: 1, loop: 1.9, after: 1.9, over: 4.5 };
/** How often the computer puts a mark anywhere at all, and not where it is best. */
const SLIPS = { easy: 1, medium: 0.35, perfect: 0 };
/** The show game: pairs of squares, and which of the two ways a loop settles. It ends with a line for each side. */
const SHOW = [[3, 5], [3, 8], [5, 6], [0, 2], [5, 8], 1, [1, 2], [0, 7], [1, 4], [4, 7], 0];

/** A game with its clock, in seconds. Until somebody plays, it shows a game of its own, over and over. */
class Noughts {
  t = 0;
  constructor(params, { random }) {
    Object.assign(this, { random, params, show: true, round: 0 }); // `round` goes up with each new game and each step back
    this.#clear();
    this.#open();
  }
  #clear() {
    this.points = [0, 0];
  }
  #open() {
    this.past = [];
    this.#take({ position: START, fell: [] });
  }
  #take(state) {
    Object.assign(this, state, { since: 0 });
    const { marks } = this.position;
    this.score = score(marks);
    this.boards = boards(marks);
    this.odds = odds(marks);
  }
  #go(position, fell = []) {
    this.past.push({ position: this.position, fell: this.fell });
    this.#take({ position, fell });
    if (this.over && !this.show) this.#count(1);
  }
  #count(sign) {
    this.points = this.points.map((v, i) => v + sign * this.score.points[i]);
  }
  get over() {
    return this.score.over;
  }
  /** Who does the next thing: "hand", "computer", "chance", or "show" while nobody plays. */
  get next() {
    const { position: { marks, loop }, params: { rival, side, pick }, show } = this;
    if (this.over) return null;
    if (loop && pick === "chance") return "chance";
    if (show) return "show";
    return rival === "friend" || mover(marks.length) === (side === "crosses" ? 0 : 1) ? "hand" : "computer";
  }
  #wait() {
    const { next, position, fell } = this;
    if (next === null) return this.show ? WAIT.over : Infinity;
    if (next === "hand") return Infinity;
    return position.loop ? WAIT.loop : fell.length ? WAIT.after : WAIT.mark;
  }
  #act() {
    if (this.over) return this.#open();
    const { position, random, next, params: { pick, level } } = this;
    const any = (list) => list[floor(random() * list.length)];
    const chance = pick === "chance";
    if (position.loop) {
      if (next === "chance") return this.#settle(any([0, 1]));
      if (next === "show") return this.#settle(SHOW[this.past.length]);
      if (level !== "easy") return this.#settle(any(best(position, chance)));
      // It takes a line if it sees one, and otherwise does not mind.
      const sign = mover(position.marks.length) ? -1 : 1;
      const worth = outcomes(position).map(({ marks }) => sign * score(marks).points.reduce((x, o) => x - o));
      return this.#settle(any([0, 1].filter((i) => worth[i] === max(...worth))));
    }
    const open = free(position);
    const anywhere = () => {
      const a = any(open);
      return open.length === 1 ? [a, a] : [a, any(open.filter((s) => s !== a))];
    };
    const plan = SHOW[this.past.length];
    if (next === "show") this.#mark(...(Array.isArray(plan) && plan.every((s) => open.includes(s)) ? plan : anywhere()));
    else this.#mark(...(random() < SLIPS[level] ? anywhere() : any(best(position, chance))));
  }
  #mark(a, b) {
    this.#go(place(this.position, a, b));
  }
  #settle(way) {
    const { marks } = this.position;
    const it = outcomes(this.position)[way];
    this.#go({ marks: it.marks, loop: null }, it.order.map((i) => ({ i, from: marks[i], to: it.marks[i][0] })));
  }
  // --- what a hand can do ---
  /** Clears the board for a game that somebody plays. */
  begin() {
    this.show = false;
    this.round++;
    this.#open();
  }
  mark(a, b) {
    if (this.show) this.begin();
    const open = free(this.position);
    if (this.next !== "hand" || this.position.loop || !open.includes(a) || !open.includes(b) || (a === b) !== (open.length === 1)) return;
    this.#mark(a, b);
  }
  /** Settles the loop so that the last mark is in the first of its squares, or with 1 in the second. */
  settle(way) {
    if (this.next === "hand" && this.position.loop) this.#settle(way);
  }
  /** Back to the last thing that a hand decided. */
  back() {
    if (this.show || !this.past.length) return;
    if (this.over) this.#count(-1);
    this.round++;
    do this.#take(this.past.pop()); while (this.past.length && this.next !== "hand");
  }
  advance(by) {
    this.t += by;
    for (let left = by; left > 1e-9;) {
      const go = min(left, max(this.#wait() - this.since, 0));
      this.since += go;
      left -= go;
      if (this.since >= this.#wait() - 1e-9) this.#act();
    }
  }
  set(params, changed) {
    this.params = params;
    // Points so far belong to who played whom, and by what rule. How well the computer plays can change on the way.
    if (changed.some((name) => name !== "level")) {
      this.#clear();
      if (this.show) this.#open();
      else this.begin();
    }
    return true;
  }
  frame() {
    const { position: { marks, loop }, past, fell, since, show, over, next, points, round } = this;
    const { lines, points: won } = this.score;
    const flat = Uint8Array.from(this.boards.flat());
    return {
      marks, loop, ways: loop && outcomes(this.position).map((it) => it.marks), boards: flat, count: this.boards.length, odds: this.odds,
      kept: kept(marks), lines, won, over, next, turn: mover(marks.length), show, round, since, fell, points,
      at: moment(round, past.length), back: !show && past.length > 0, spare: [flat],
    };
  }
}

// --- the picture --------------------------------------------------------------------------------------------------------------------------
/** Where things are: the board, a square of `size` at (x, y), and beside or below it the room for the boards that are possible. */
function lay({ w, h, room, head = 0 }) {
  const edge = min(16, 0.04 * min(w, h) + 4);
  const [top, tall] = [head + edge, h - room - head - 2 * edge - (room ? 6 : 0)];
  const wide = w - 2 * edge;
  if (wide > 1.2 * tall) {
    const gap = 0.09 * tall;
    const size = min(tall, 0.56 * (wide - gap));
    const more = min(wide - gap - size, 1.15 * size);
    const x = (w - size - gap - more) / 2;
    const y = top + (tall - size) / 2;
    return { x, y, size, side: { x: x + size + gap, y, w: more, h: size } };
  }
  const size = min(wide, 0.64 * tall);
  const x = (w - size) / 2;
  return { x, y: top, size, side: { x: edge, y: top + size + 14, w: wide, h: tall - size - 14 } };
}
const HEADING = 26;
/** The boards in the room beside: `columns` of them, each `size` across, as large as they fit. */
function rack({ x, y, w, h }, count, most = 0.46) {
  let [size, columns] = [0, 1];
  const gap = 0.24; // of a board, for the plus signs
  for (let n = 1; n <= count; n++) {
    const s = min(w / (n * (1 + gap)), (h - HEADING) / (ceil(count / n) * (1 + gap) - gap), most * max(w, h));
    if (s > size - 0.01) [size, columns] = [s, n]; // side by side where that makes them no smaller
  }
  const step = size * (1 + gap);
  return Array.from({ length: count }, (_, i) => ({ x: x + (i % columns) * step, y: y + HEADING + floor(i / columns) * step, size }));
}
const cell = ({ x, y, size }, s) => [x + ((s % 3) + 0.5) * (size / 3), y + (floor(s / 3) + 0.5) * (size / 3)];
/** Each move has a place of its own in every square: the first at the top left, the ninth at the bottom right. */
const slot = (board, s, i) => {
  const [x, y] = cell(board, s);
  const step = board.size / 10;
  return [x + ((i % 3) - 1) * step, y + (floor(i / 3) - 1) * step];
};

/** A cross for even moves and a nought for odd ones, `r` from its middle to its edge, with its number from 1. */
function mark(c, i, x, y, r, style, { width = 0.24 * r, number = r > 6 } = {}) {
  if (mover(i)) disc(c, x, y, r * 0.92, null, style, width);
  else {
    const d = 0.8 * r;
    c.beginPath(); // in one stroke, so that a faint cross is no brighter where its lines meet
    c.moveTo(x - d, y - d);
    c.lineTo(x + d, y + d);
    c.moveTo(x - d, y + d);
    c.lineTo(x + d, y - d);
    c.strokeStyle = style;
    c.lineWidth = width;
    c.stroke();
  }
  if (!number) return;
  c.font = `${max(0.72 * r, 8.5).toFixed(1)}px ${SANS}`;
  c.fillStyle = style;
  c.textAlign = "left";
  c.fillText(String(i + 1), x + 0.98 * r, y + 1.22 * r);
}
function grid(c, { x, y, size }, style, width) {
  for (const k of [1, 2]) {
    polyline(c, [[x + (k * size) / 3, y], [x + (k * size) / 3, y + size]], style, width);
    polyline(c, [[x, y + (k * size) / 3], [x + size, y + (k * size) / 3]], style, width);
  }
}
/** The thread between the two halves of a mark, from `r` outside the middle of one to as far from the other. */
function thread(c, [x, y], [u, v], r, style, width, reach = 1) {
  const n = 24;
  const bend = 0.14;
  const points = [];
  const off = r / hypot(u - x, v - y);
  for (let k = 0; k <= n * reach; k++) {
    const s = off + (1 - 2 * off) * (k / n);
    const side = 4 * bend * s * (1 - s);
    points.push([x + (u - x) * s - (v - y) * side, y + (v - y) * s + (u - x) * side]);
  }
  if (points.length > 1) polyline(c, points, style, width);
}

/** Which way of settling a loop keeps move `i` in square `s`. */
const wayOf = (ways, i, s) => ways.findIndex((marks) => marks[i][0] === s);
/** What lies under a point: a square, or while a loop waits, one of the ways to settle it. */
function under({ x, y }, state) {
  const { frame: { loop, ways, marks } } = state;
  const at = lay(state);
  const [i, j] = [floor((3 * (x - at.x)) / at.size), floor((3 * (y - at.y)) / at.size)];
  const square = min(i, j) >= 0 && max(i, j) < 3 ? 3 * j + i : null;
  if (!loop) return square === null ? null : { square };
  const board = rack(at.side, 2).findIndex((b) => x >= b.x && x <= b.x + b.size && y >= b.y && y <= b.y + b.size);
  if (board >= 0) return { way: board };
  // On the board itself, the mark of the loop that is nearest is the one to stay.
  const here = loop.filter((k) => marks[k].includes(square));
  if (!here.length) return null;
  const far = (k) => hypot(...slot(at, square, k).map((v, q) => v - [x, y][q]));
  return { way: wayOf(ways, here.reduce((p, q) => (far(q) < far(p) ? q : p)), square) };
}
const same = (p, q) => p && q && p.square === q.square && p.way === q.way;
const playing = ({ next, loop }) => next === "hand" && !loop;

/** Names a turn. A first square that a hand has pressed belongs to one, and is forgotten when a new game or a step back ends it. */
const moment = (round, done) => `${round} ${done}`;
const held = ({ first }, frame) => (first && first.at === frame.at && free(frame).includes(first.square) ? first.square : null);

/** What a press on `it` does. */
function press(it, { frame, params, keep }, view) {
  const { loop, next, over, show, since } = frame;
  if (show || over) {
    if (!show && since < 1) return; // the press that ended the game may have been one of two
    view.act("begin");
    const starts = it?.square !== undefined && (params.rival === "friend" || params.side === "crosses");
    keep.first = starts ? { square: it.square, at: moment(frame.round + 1, 0) } : null;
  } else if (loop) {
    if (it?.way !== undefined && next === "hand") view.act("settle", it.way);
  } else if (next === "hand" && it?.square !== undefined) {
    const open = free(frame);
    if (!open.includes(it.square)) return;
    if (open.length === 1) view.act("mark", it.square, it.square);
    else {
      const first = held(keep, frame);
      if (first === null) {
        keep.first = { square: it.square, at: frame.at };
        return;
      }
      if (first !== it.square) view.act("mark", first, it.square);
    }
    keep.first = null;
  } else return;
  view.play();
}
const hand = {
  cursor: "pointer",
  scroll: true,
  down(p, state) {
    const { keep, frame } = state;
    keep.down = keep.at = under(p, state);
    // A drag from one square to another is a mark in both.
    if (keep.down?.square !== undefined && playing(frame) && !frame.over && free(frame).includes(keep.down.square)) keep.drag = keep.down.square;
    return true;
  },
  move(p, state) {
    state.keep.at = under(p, state);
    return true;
  },
  over(p, state) {
    const it = under(p, state);
    if (same(it, state.keep.at) || (!it && !state.keep.at)) return false;
    state.keep.at = it;
    return true;
  },
  up(p, state, view) {
    const { keep } = state;
    const it = under(p, state);
    const { down, drag } = keep;
    keep.down = keep.drag = null;
    if (same(it, down) || (!it && !down)) press(it, state, view);
    else if (drag !== null && drag !== undefined && it?.square !== undefined) {
      keep.first = { square: drag, at: state.frame.at };
      press(it, state, view);
    }
    if (p.touch) keep.at = null;
    return true;
  },
  cancel(p, { keep }) {
    keep.down = keep.drag = keep.at = null;
    return true;
  },
  leave(p, { keep }) {
    keep.at = null;
    return true;
  },
  /** Arrow keys go from square to square, or from one way of settling to the other. Enter or the space bar presses, and Escape lets go. */
  key(key, state, view) {
    const { keep, frame: { loop } } = state;
    const step = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[key];
    if (step) {
      if (loop) keep.at = { way: keep.at?.way === undefined ? 0 : 1 - keep.at.way };
      else {
        const from = keep.at?.square ?? 4;
        const [i, j] = keep.at?.square === undefined ? [1, 1] : [(from % 3) + step[0], floor(from / 3) + step[1]];
        keep.at = { square: 3 * min(max(j, 0), 2) + min(max(i, 0), 2) };
      }
      return true;
    }
    if (key === "Escape") {
      keep.first = null;
      return true;
    }
    if (key !== "Enter" && key !== " ") return false;
    press(keep.at ?? null, state, view);
    return true;
  },
};

function draw(c, state) {
  const { frame, theme, keep } = state;
  const { marks, loop, ways, odds: share, fell, lines, since, turn, over } = frame;
  const at = lay(state);
  const { size } = at;
  const [small, large] = [0.031 * size, 0.092 * size];
  const thin = max(1.25, size / 260);
  const mine = playing(frame);
  const open = over ? [] : free(frame);
  const first = !mine ? null : held(keep, frame) ?? (open.includes(keep.drag) ? keep.drag : null);
  const spot = mine && open.includes(keep.at?.square) ? keep.at.square : null;
  const way = loop && frame.next === "hand" ? keep.at?.way ?? null : null;

  // The square that a hand has taken, the one it is over, and those that would close a loop with the first.
  const box = (s, inset, style, dash = []) => {
    const [x, y] = cell(at, s);
    const d = size / 6 - inset;
    polyline(c, [[x - d, y - d], [x + d, y - d], [x + d, y + d], [x - d, y + d], [x - d, y - d]], style, thin, dash);
  };
  for (const [s, light] of [[spot, 0.07], [first, 0.14]]) {
    if (s === null) continue;
    const [x, y] = cell(at, s);
    c.fillStyle = theme.veil(light);
    c.fillRect(x - size / 6, y - size / 6, size / 3, size / 3);
  }
  if (first !== null) for (const s of open) if (s !== first && path(marks, first, s)) box(s, 0.03 * size, theme.soft, [4, 5]);
  grid(c, at, theme.rule, 1.4 * thin);

  // Threads first, so that they run under the marks.
  const lit = (i) => loop?.includes(i) || (spot !== null && first === null && marks[i].includes(spot));
  marks.forEach((pair, i) => {
    if (settled(pair)) return;
    const [p, q] = pair.map((s) => slot(at, s, i));
    const fresh = i === marks.length - 1 ? ease(since / 0.45) : 1;
    thread(c, p, q, 1.25 * small, lit(i) ? theme.veil(0.9) : theme.veil(0.3), lit(i) ? 1.5 * thin : thin, fresh);
  });
  marks.forEach((pair, i) => {
    const fall = fell.findIndex((it) => it.i === i);
    if (settled(pair)) {
      // Settling goes from mark to mark along the threads.
      const s = fall < 0 ? 1 : ease((since - 0.16 * fall) / 0.4);
      const end = cell(at, pair[0]);
      if (s < 1) {
        const { from, to } = fell[fall];
        const start = slot(at, to, i);
        const other = from[0] === to ? from[1] : from[0];
        thread(c, ...from.map((it) => slot(at, it, i)), 1.25 * small, theme.veil(0.9 * (1 - s)), 1.5 * thin);
        mark(c, i, ...slot(at, other, i), small, theme.veil(0.9 * (1 - s)));
        mark(c, i, start[0] + (end[0] - start[0]) * s, start[1] + (end[1] - start[1]) * s, small + (large - small) * s, theme.strong);
      } else mark(c, i, ...end, large, theme.strong, { width: 0.17 * large });
      return;
    }
    const p = share[i].first;
    pair.forEach((s, half) => {
      const stays = way === null || ways[way][i][0] === s || !settled(ways[way][i]);
      const light = stays ? 0.4 + 0.6 * (half ? 1 - p : p) : 0.18;
      mark(c, i, ...slot(at, s, i), small * (way !== null && stays && settled(ways[way][i]) ? 1.35 : 1), theme.veil(loop?.includes(i) && stays ? 1 : light));
    });
  });
  // The odds of the marks in the square under the pointer, where there is room to write them.
  if (spot !== null && first === null && size > 380) {
    c.font = `11px ${SANS}`;
    c.textAlign = "center";
    c.fillStyle = theme.ink;
    marks.forEach((pair, i) => {
      if (settled(pair) || !pair.includes(spot)) return;
      const [x, y] = slot(at, spot, i);
      const p = pair[0] === spot ? share[i].first : 1 - share[i].first;
      c.fillText(fraction(p, frame.count), x, y - small - 5);
    });
  }
  // The mark that is being made.
  if (first !== null || spot !== null) {
    const i = marks.length;
    const ends = open.length === 1 ? [spot] : [first, spot].filter((s, k, all) => s !== null && all.indexOf(s) === k);
    if (ends.length === 2) thread(c, ...ends.map((s) => slot(at, s, i)), 1.25 * small, theme.veil(0.5), thin);
    for (const s of ends) mark(c, i, ...slot(at, s, i), small, theme.veil(s === first ? 0.9 : 0.5));
  }
  const done = 0.16 * fell.length + 0.4;
  lines.forEach(({ squares }, k) => {
    const s = ease((since - done - 0.35 * k) / 0.45);
    if (!s) return;
    const [[x, y], [u, v]] = [cell(at, squares[0]), cell(at, squares[2])];
    const more = 0.12; // past the middles of the outer squares
    const [x0, y0, x1, y1] = [x - more * (u - x), y - more * (v - y), u + more * (u - x), v + more * (v - y)];
    polyline(c, [[x0, y0], [x0 + (x1 - x0) * s, y0 + (y1 - y0) * s]], theme.veil(k ? 0.55 : 0.85), (k ? 2.2 : 4) * thin);
  });
  aside(c, state, at.side, way);
}

/** Beside the board: the boards that it still can be, or the two that a loop can settle to. */
function aside(c, { frame, theme }, side, way) {
  const { marks, loop, ways, boards: all, count, next, turn, over, won } = frame;
  c.font = `14px ${SANS}`;
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  const says = over
    ? won[0] && won[1] ? "Two lines at once" : won[0] || won[1] ? "Three in a row" : "Nobody has a line"
    : loop
      ? { hand: "Press the board to keep", chance: "Either, by chance", computer: "The computer will keep one", show: `${turn ? "Noughts" : "Crosses"} keep one` }[next]
      : marks.length ? (count === 1 ? "One board" : `The sum of ${count} boards`) : "An empty board";
  c.fillText(says, side.x, side.y + 13);
  if (loop) {
    rack(side, 2).forEach((b, k) => {
      const { x, y, size } = b;
      if (way === k) {
        c.fillStyle = theme.veil(0.14);
        c.fillRect(x, y, size, size);
      }
      c.strokeStyle = way === k ? theme.strong : theme.rule;
      c.lineWidth = way === k ? 2 : 1;
      c.strokeRect(x, y, size, size);
      grid(c, b, theme.line, 1);
      ways[k].forEach((pair, i) => {
        if (settled(pair)) mark(c, i, ...cell(b, pair[0]), 0.1 * size, loop.includes(i) ? theme.strong : theme.veil(0.7), { number: size > 100 });
        else for (const s of pair) mark(c, i, ...slot(b, s, i), 0.028 * size, theme.veil(0.55), { number: false, width: 1 });
      });
    });
    return;
  }
  if (!marks.length) return;
  if (over) {
    const r = min(0.09 * side.w, 0.07 * side.h, 30);
    c.font = `${(2.6 * r).toFixed(1)}px ${SERIF}`;
    won.forEach((v, i) => {
      const y = side.y + HEADING + 12 + (2 * i + 1) * 1.7 * r;
      mark(c, i, side.x + r, y, r, v ? theme.strong : theme.soft, { number: false, width: 0.2 * r });
      c.fillStyle = v ? theme.strong : theme.soft;
      c.fillText(points(v), side.x + 3.4 * r, y + 0.88 * r);
    });
    return;
  }
  const n = marks.length;
  rack(side, count, 0.34).forEach((b, k) => {
    grid(c, b, theme.line, 1);
    for (let i = 0; i < n; i++) {
      const sure = settled(marks[i]);
      mark(c, i, ...cell(b, all[k * n + i]), 0.11 * b.size, theme.veil(sure ? 0.45 : 1), { number: false, width: max(1, 0.028 * b.size) });
    }
    if (k === count - 1) return;
    const [x, y, d] = [b.x + 1.12 * b.size, b.y + b.size / 2, min(4, 0.05 * b.size)];
    polyline(c, [[x - d, y], [x + d, y]], theme.soft, 1);
    polyline(c, [[x, y - d], [x, y + d]], theme.soft, 1);
  });
}

/** How entangled each mark is with the others, in bits: a column for each move. */
function bars(c, { frame: { marks, odds: share }, theme, w, h }) {
  const base = h - 20;
  polyline(c, [[0, 4], [w, 4]], theme.line, 1, [3, 4]);
  polyline(c, [[0, base], [w, base]], theme.rule, 1);
  const step = w / 9;
  for (let i = 0; i < 9; i++) {
    const x = (i + 0.5) * step;
    const on = i < marks.length;
    mark(c, i, x, h - 8, 4.5, on ? theme.ink : theme.line, { number: false, width: 1.4 });
    if (!on) continue;
    const tall = share[i].bits * (base - 4);
    c.fillStyle = theme.bar;
    c.fillRect(x - 0.3 * step, base - tall, 0.6 * step, tall);
  }
}

// --- words --------------------------------------------------------------------------------------------------------------------------------
/** Points, which come in halves. */
const points = (v) => (v % 1 ? `${floor(v) || ""}½` : String(v));
/** A share of `n` as a fraction in its lowest terms. */
function fraction(p, n) {
  let [a, b] = [Math.round(p * n), n];
  for (let [u, v] = [a, b]; ; [u, v] = [v, u % v]) if (!v) return `${a / u}/${b / u}`;
}
const names = ({ show }, { rival, side }) => (show || rival === "friend" ? ["Crosses", "Noughts"] : side === "crosses" ? ["You", "The computer"] : ["The computer", "You"]);

function story(frame, params) {
  const { marks, loop, next, over, won, turn, show, count, fell } = frame;
  const who = names(frame, params);
  const does = (i, you, they) => `${who[i]} ${who[i] === "You" ? you : they}`;
  const plural = who[turn] === "Noughts" || who[turn] === "Crosses";
  const start = show ? "This is a show game: press the board to play. " : "";
  if (over) {
    const [x, o] = won;
    const again = show ? "" : " Press the board for the next game.";
    if (!x && !o) return `${start}The board is full and nobody has a line.${again}`;
    const first = x > o ? 0 : 1;
    const has = plural ? "have" : who[first] === "You" ? "have" : "has";
    if (x && o) return `${start}Both have a line at once. ${does(first, "had yours with the earlier mark, which is a point. The other line is worth half.", `${has} the one that was complete with the earlier mark, which is a point. The other line is worth half.`)}${again}`;
    return `${start}${who[first]} ${has} three in a row.${again}`;
  }
  if (loop) {
    const what = `The last mark closed a loop of ${loop.length}: where one of them is decides where all the others are.`;
    if (next === "chance") return `${start}${what} It is measured, and each of the two ways has a chance of one half.`;
    return `${start}${what} ${does(turn, "did not close it, so you choose which way it settles.", plural ? "did not close it, so they choose which way it settles." : "did not close it, so it chooses which way it settles.")}`;
  }
  if (next === "hand" && !marks.length) return `${params.rival === "friend" ? "Crosses start. " : ""}Press two squares, or drag from one to the other. The cross is then in both.`;
  const left = 9 - marks.filter(settled).length;
  if (next === "hand" && left === 1) return "Only one square is left, and it takes both halves of the last cross.";
  const turns = next === "hand"
    ? params.rival === "friend" ? `${who[turn]} are next.` : "It is your turn."
    : next === "computer" ? "The computer is about to move." : "";
  const now = fell.length
    ? `The loop has settled, and ${fell.length} marks are real.`
    : !marks.length ? "" : count === 1 ? "" : `The marks can still turn out in ${count} ways, and the state is all of them at once.`;
  return `${start}${[now, turns].filter(Boolean).join(" ")}`.trim() || "The board is empty.";
}

const it_ = define({
  name: "noughts",
  title: "Quantum noughts and crosses",
  tab: "Noughts and crosses",
  shape: "full",
  kind: "games",
  line: "Each mark sits in two squares at once, until a loop of them has to settle.",
  thumb: { from: 1.6, to: 9.8, seconds: 8, width: 520 },
  params: {
    rival: choice("Play against", [["computer", "The computer"], ["friend", "Someone beside you"]], "computer"),
    level: choice("How the computer plays", [["easy", "Anyhow"], ["medium", "With slips"], ["perfect", "Perfectly"]], "medium", { when: ({ rival }) => rival === "computer" }),
    side: choice("You are", [["crosses", "Crosses, and start"], ["noughts", "Noughts"]], "crosses", { when: ({ rival }) => rival === "computer" }),
    pick: choice("A loop is settled by", [["player", "Who did not close it"], ["chance", "Chance, as in nature"]], "player"),
  },
  clock: { unit: "s", step: 0.5, most: 0.1, pace: () => 1 },
  still: 5.8,
  heavy: true, // the perfect player thinks for up to a second
  simulate: (params, { random }) => new Noughts(params, { random }),
  readings: ({ count, odds: share, kept: runs, points: [crosses, noughts] }) => ({ boards: count, bits: share.at(-1)?.bits ?? 0, kept: runs, crosses, noughts }),
  again: { label: "New game", act: "begin", play: true },
  buttons: [{ label: "Take back", act: "back", off: ({ back }) => !back }],
  pictures: {
    stage: canvas(draw, {
      hand,
      label: "A board of three by three squares. Each move is a small cross or nought in two squares with a thread between them. Beside it are all the boards that it can still turn into. Press two squares to make a mark. When a loop has closed, press one of the two boards that are left. With the keyboard, arrow keys choose, Enter presses and Escape lets go of the first square.",
    }),
    chart: canvas(bars, { label: "How entangled each of the nine marks is with all the others, from 0 to 1 bit" }),
  },
  words: [
    "Three real marks in a row win, as ever. But each mark you make goes in two squares, and small marks that share a square depend on each other: if one is there, the other is not.",
    STORY,
    "When marks close a loop, it has to settle, and only one thing is left to choose: which of two ways. Every mark that hangs on the loop settles with it. Once you have pressed a first square, a dashed frame shows where the second would close a loop.",
  ],
  tell: (frame, params) => {
    const { count, points: [crosses, noughts], odds: share, marks, kept: runs, show, loop } = frame;
    const who = names(frame, params);
    const last = share.at(-1)?.bits;
    return {
      story: story(frame, params),
      figure: [String(count), count === 1 ? "board is possible" : "boards are possible"],
      key: "Columns: how entangled each mark is with all the others. The dashed line is 1 bit, the most there can be.",
      rows: [
        [`${who[0]}, points`, show ? "–" : points(crosses)],
        [`${who[1]}, points`, show ? "–" : points(noughts)],
        ["The last mark", !marks.length ? "–" : loop ? "1 bit entangled" : last < 5e-3 ? "not entangled" : `${last.toFixed(2)} bits entangled`],
        ["Runs that a laboratory would keep", percent(runs)],
      ],
    };
  },
  notes: [
    ["Whose game it is", "Allan Goff invented it to show superposition without mathematics, and described it in the American Journal of Physics 74, 962 (2006). The rules here are his, down to the half point. The sum of boards, the figures and the computer's play were worked out for this page."],
    ["What is quantum mechanics", "A mark in squares a and b is the state (|a⟩ + |b⟩)/√2. The boards beside the game are the terms of the whole state, all with the same amplitude, and the entanglement is computed from that. Two marks in the same two squares are a Bell pair. A longer loop is a GHZ state: two boards are left, each mark holds one bit of entanglement, and to see one mark is to know them all."],
    ["What is only the game's: the measurement", "In nature nothing makes a loop settle. It could stay in both ways for as long as nobody looks. And whoever looks cannot choose what to find: each way comes up half the time. In Goff's game the player who did not close the loop chooses. Set the loop to be settled by chance for the rule that nature has."],
    ["What is only the game's: no two in a square", "Marks that go to either of their squares at random would often meet. The game drops those terms and shares out what is left evenly. In a laboratory that means throwing runs away: a loop of n marks survives in 2 of 2ⁿ. You can see that something was thrown away. A cross alone has odds of 1/2 for each square, but once a nought shares one of them, 2/3 for the other. No operation that only asks where the cross is, and moves the nought accordingly, can change the odds of the cross."],
    ["What the game cannot show", "Suppose that each mark sat in just one of its squares all along and nobody knew which. With the same runs thrown away, and loops settled by chance, the games would come out just the same. What tells the two apart is interference between the boards, or a Bell test, and no move in the game does either. So the state here is a true one, but the game never puts it to the proof."],
    ["Perfect play", "The computer goes through every way that a game can go on. By Goff's rule crosses can always get one point to a half, but only if they start in two opposite corners. After any other start best play ends level. If chance settles the loops, the best start is two corners on the same side, worth a lead of half a point on average."],
  ],
});
return { default: it_, WAIT, SHOW, Noughts, lay, rack, under, points, fraction };
})();

// demos/path-integral.js
const m_demos_path_integral_js = (() => {
// The path integral of a free particle: every path adds an arrow whose direction is its action over ħ. Either every path with one kink,
// taken in order from the straight one outwards, through open space or slits, or zigzags with many kinks drawn at random.

const qm = m_js_qmkit_js;
const { css, phaseColour } = m_demos_kit_colour_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { SANS, count, disc, percent, polyline } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;

const REACH = 4; // kinks up to this far from the straight path
const HALF = 1; // time to the kink, and from it to the detector
const SPREAD = 1; // of the random paths' extra action, in ħ, for each two kinks
const LINES = 90; // paths drawn as lines at most
const POINTS = 700; // places kept along the chain of arrows at most

const slits = ({ paths, separation, width }) => {
  const at = { open: null, one: [0], two: [-separation / 2, separation / 2] }[paths];
  return at && at.map((y) => [y - width / 2, y + width / 2]);
};

/** Every path with one kink, or as many as the slits let through, added from the straight one outwards. */
class KinkSum {
  t = 0;
  constructor({ paths, hbar, detector, separation, width }) {
    this.k = qm.paths.kinked({ t1: HALF, t2: HALF, hbar });
    this.detector = detector;
    this.openings = slits({ paths, separation, width });
    this.at = this.k.straight(0, detector);
    // Midpoints close enough together that neighbours never differ by more than a tenth of a turn, and that slits hold plenty.
    const ranges = this.openings ?? [[this.at - REACH, this.at + REACH]];
    const fine = Math.min(0.02, (0.6 * hbar) / (2 * REACH), (ranges[0][1] - ranges[0][0]) / 120);
    const each = Math.ceil((ranges[0][1] - ranges[0][0]) / fine);
    const step = (ranges[0][1] - ranges[0][0]) / each;
    this.kinks = ranges.flatMap(([from]) => Array.from({ length: each }, (_, i) => from + (i + 0.5) * step)).sort((p, q) => Math.abs(p - this.at) - Math.abs(q - this.at));
    this.end = this.kinks.length;
    const { re, im } = this.k.arrow(0, Float64Array.from(this.kinks), detector);
    const whole = this.k.whole.kernel(0, detector);
    const unit = Math.hypot(whole.re, whole.im); // everything is told against the propagator of open space
    this.arrows = this.kinks.map((y, i) => [(re[i] * step) / unit, (im[i] * step) / unit]);
    const total = ranges.map(([a, b]) => this.k.opening(0, detector, a, b));
    this.goal = [total.reduce((s, z) => s + z.re, 0) / unit, total.reduce((s, z) => s + z.im, 0) / unit];
    this.whole = [whole.re / unit, whole.im / unit];
    // The brightness along the screen, by the closed form.
    this.pattern = this.openings && Array.from({ length: 161 }, (_, i) => {
      const b = -REACH + (i * REACH) / 80;
      const z = this.openings.map(([y0, y1]) => this.k.opening(0, b, y0, y1));
      return [b, (z.reduce((s, v) => s + v.re, 0) ** 2 + z.reduce((s, v) => s + v.im, 0) ** 2) / unit ** 2];
    });
    // How far the running sum is from the propagator as the kinks reach out.
    this.sums = [[0, 0]];
    for (const [x, y] of this.arrows) this.sums.push([this.sums.at(-1)[0] + x, this.sums.at(-1)[1] + y]);
  }
  advance(by) {
    this.t = Math.min(this.t + by, this.end);
  }
  seek(t) {
    this.t = Math.min(Math.max(t, 0), this.end);
  }
  frame() {
    const n = Math.floor(this.t + 1e-6);
    // The chain runs from the lowest kink so far to the highest, so that neighbours on it are neighbours in space.
    const order = this.kinks.slice(0, n).map((y, i) => [y, i]).sort((a, b) => a[0] - b[0]);
    const group = Math.max(1, Math.ceil(n / POINTS));
    const chain = [[0, 0]];
    let [x, y] = [0, 0];
    order.forEach(([, i], j) => {
      x += this.arrows[i][0];
      y += this.arrows[i][1];
      if ((j + 1) % group === 0 || j === n - 1) chain.push([x, y]);
    });
    const skip = Math.max(1, Math.ceil(n / LINES));
    const lines = order.filter((_, j) => j % skip === Math.floor(skip / 2)).map(([at, i]) => ({ points: [0, at, this.detector], arrow: this.arrows[i] }));
    const every = Math.max(1, Math.floor(this.end / 200));
    return {
      n, end: this.end, lines, chain, sum: this.sums[n], goal: this.goal, whole: this.whole, zone: this.k.zone, straight: [0, this.at, this.detector],
      openings: this.openings, pattern: this.pattern, brightness: this.goal[0] ** 2 + this.goal[1] ** 2,
      reached: n ? Math.abs(this.kinks[n - 1] - this.at) : 0,
      trace: this.openings ? null : this.sums.filter((_, i) => i % every === 0 && i <= n).map((s, i) => [Math.abs(this.kinks[Math.max(i * every - 1, 0)] - this.at), Math.hypot(...s)]),
    };
  }
}

/** Zigzags with `kinks` free kinks, at random, their extra action spread over a few ħ. The clock counts paths. */
class RandomPaths {
  constructor({ hbar, detector, kinks }, { random = Math.random } = {}) {
    Object.assign(this, { hbar, detector, kinks, random, due: 0, n: 0, sum: [0, 0], chain: [[0, 0]], group: 1, latest: [], trace: [], mark: 1 });
    this.dt = (2 * HALF) / (kinks + 1);
    this.straight = Array.from({ length: kinks + 2 }, (_, j) => (detector * j) / (kinks + 1));
    this.least = qm.paths.action({ x: this.straight, dt: this.dt });
    const { re, im } = qm.paths.meanArrow({ kinks, spread: SPREAD });
    this.expected = [re, im];
  }
  get t() {
    return this.due;
  }
  advance(by) {
    this.due += by;
    while (this.n < Math.floor(this.due + 1e-6)) this.#one();
  }
  #one() {
    const step = Math.sqrt(this.hbar * SPREAD * this.dt);
    const walk = [0];
    for (let j = 0; j <= this.kinks; j++) {
      const normal = Math.sqrt(-2 * Math.log(1 - this.random())) * Math.cos(2 * Math.PI * this.random());
      walk.push(walk[j] + step * normal);
    }
    const last = walk.at(-1);
    const points = this.straight.map((x, j) => x + walk[j] - (last * j) / (this.kinks + 1));
    const turn = (qm.paths.action({ x: points, dt: this.dt }) - this.least) / this.hbar;
    const arrow = [Math.cos(turn), Math.sin(turn)];
    this.sum = [this.sum[0] + arrow[0], this.sum[1] + arrow[1]];
    this.n++;
    this.latest = [...this.latest.slice(1 - LINES), { points, arrow }];
    if (this.n % this.group === 0) this.chain.push(this.sum);
    if (this.chain.length > POINTS) {
      this.chain = this.chain.filter((_, i) => i % 2 === 0);
      this.group *= 2;
    }
    if (this.n >= this.mark) {
      this.trace.push([this.n, Math.hypot(...this.sum) / this.n]);
      this.mark = Math.max(this.n + 1, Math.ceil(this.n * 1.06));
    }
  }
  frame() {
    const { n, sum, expected, latest, trace, straight } = this;
    return { n, lines: latest, chain: [...this.chain, sum], sum, expected, trace, straight, mean: Math.hypot(...sum) / Math.max(n, 1), limit: Math.hypot(...expected) };
  }
}

const wild = (p) => p.paths === "wild";
const inSlits = (p) => p.paths === "one" || p.paths === "two";
const two = (v) => (Math.abs(v) < 0.005 ? 0 : v).toFixed(2).replace("-", "−");

const it_ = define({
  name: "path-integral",
  title: "Path integral",
  line: "Every path adds an arrow. Most of them cancel, and what is left is the answer.",
  thumb: { from: 0, to: (p, end) => end, hold: 1 },
  params: {
    paths: choice("Paths", [["open", "One kink"], ["one", "One slit"], ["two", "Two slits"], ["wild", "Many kinks"]], "open"),
    hbar: range("Size of ħ", [0.05, 1, 0.01], 0.3, { text: two }),
    detector: range("Detector", [-3, 3, 0.05], 0.8, { text: two }),
    separation: range("Slit separation", [0.8, 3, 0.05], 1.6, { text: two, off: (p) => p.paths !== "two" }),
    width: range("Slit width", [0.1, 0.8, 0.05], 0.3, { text: two, off: (p) => !inSlits(p) }),
    kinks: range("Kinks in each path", [1, 24, 1], 6, { off: (p) => !wild(p) }),
    rate: choice("Paths each second", [[10, "10"], [200, "200"], [3000, "3,000"]], 200, { off: (p) => !wild(p) }),
  },
  clock: { unit: "paths", step: 1, rest: 2.5, pace: (p, run) => (wild(p) ? p.rate : run.end / 7) },
  still: (p) => (wild(p) ? 600 : 1e6),
  simulate: (p, { random }) => {
    const run = wild(p) ? new RandomPaths(p, { random }) : new KinkSum(p);
    run.set = (now, changed) => changed.every((k) => k === "rate" || (k === "kinks" && !wild(now)) || (k === "separation" && now.paths !== "two") || (k === "width" && !inSlits(now)));
    return run;
  },
  readings: ({ n, sum, goal, brightness, mean, limit }) => ({ n, re: sum[0], im: sum[1], goal: goal ? Math.hypot(...goal) : null, brightness: brightness ?? null, mean: mean ?? null, limit: limit ?? null }),

  pictures: {
    stage: canvas(draw, { label: "Paths from a source to a detector, coloured by phase, and beside them the arrows that they add, laid end to end." }),
    chart: canvas(chart, { label: "What the sum comes to" }),
  },

  words: [STORY, "Each path adds an arrow of one length. Its direction is the path's action divided by ħ, and its colour shows that direction. The arrow from start to end of the chain is the amplitude, and its square is the chance of arriving."],
  tell: (f, p) => {
    const size = Math.hypot(...f.sum);
    if (wild(p)) {
      const noise = 1 / Math.sqrt(Math.max(f.n, 1));
      return {
        story: p.kinks < 5
          ? "With few kinks most random paths stay near the straight one, their arrows nearly agree, and the chain marches off in one direction."
          : p.kinks < 13
            ? "More kinks give each path more ways to add action, so the arrows agree less, and the chain staggers. The average is still there, and it takes more paths to see it."
            : "Now almost every arrow is cancelled by another. What survives is far smaller than the scatter, so the chain looks like a drunkard's walk. This is why nobody computes real-time path integrals by drawing paths at random.",
        figure: [f.n ? f.mean.toFixed(3) : "–", `mean arrow, from ${count(f.n)} paths`],
        key: "White: length of the mean arrow. Dashed: what it tends to. Grey: the scatter you expect from chance alone.",
        rows: [["It tends to", f.limit.toFixed(3)], ["Scatter from chance", noise.toFixed(3)], ["Paths needed to see it at 3 to 1", count(Math.ceil(9 / f.limit ** 2))], ["Zone the arrows agree in", null], ["Brightness here", null]],
      };
    }
    const off = Math.hypot(f.sum[0] - f.whole[0], f.sum[1] - f.whole[1]);
    return {
      story: inSlits(p)
        ? p.paths === "two"
          ? "Only paths through the slits count. Each slit bends its own piece of chain, and whether the two pieces point the same way or fold back on each other decides if the detector sits in a bright or a dark band. The double slit tab shows the same thing as a wave."
          : "Only paths through the slit count. A slit narrower than the zone passes a short, nearly straight piece of the chain, so the light spreads almost evenly. That is diffraction."
        : p.hbar < 0.15
          ? "With a small ħ the arrows spin fast, and all but the paths hugging the straight one cancel. That is the classical limit: the straight path wins because its neighbours agree with it, and not because the others are left out."
          : "Near the straight path the action hardly changes, so the arrows line up and carry the sum. Further out they spin and curl into the two spirals, which add nothing but a wobble.",
      figure: inSlits(p) ? [percent(size * size), "of the brightness without a wall"] : [size.toFixed(3), "of the exact propagator's length"],
      key: inSlits(p) ? "Brightness along the screen, from the closed form. Dot: the detector, from the arrows added so far." : "Length of the sum as the kinks reach further from the straight path. Dashed: the exact propagator.",
      rows: [
        ["Paths added", `${count(f.n)} of ${count(f.end)}`],
        ["Off from the exact propagator by", inSlits(p) ? null : `${(100 * off).toFixed(1)}%`],
        ["Closed form for these slits", inSlits(p) ? percent(f.brightness) : null],
        ["Zone the arrows agree in", `${two(f.zone)} either side`],
      ],
    };
  },
  notes: [
    ["What is added up", "Source and detector are points, 2 units of time apart, for a particle with mass 1. A path runs straight to its kink at half time and straight on. For a free particle the kinks at one moment already give the exact propagator, once all of them are counted. Here they stop 4 units out, and the sum circles the exact value ever closer, with an error that falls as one over the reach."],
    ["Many kinks", "Paths are drawn at random with probability falling as e to the minus extra action over ħ, and each still adds an arrow of length 1. With K kinks the mean arrow has length 2 to the power −K/4, so the number of paths you need doubles with every 2 kinks more."],
    ["The slits", "Motion towards the wall is taken as steady, so all paths cross it at half time. The wall stops every path that misses a slit, and nothing else about it matters. Feynman set the method out in Reviews of Modern Physics 20, 367 (1948)."],
  ],
});

const tint = ([x, y]) => css(phaseColour(x, y));
/** Darker on paper, so that thin coloured lines still show. */
const ink = (arrow, theme) => (theme.name === "light" ? css(phaseColour(...arrow), 0.62) : tint(arrow));

function draw(c, { frame, params, w, h, theme, room }) {
  const small = w < 620;
  const stacked = w < 1.2 * h;
  const bottom = h - 24 - room;
  const gutter = small ? 14 : Math.min(44, 0.04 * w);
  const space = stacked ? { x: gutter, y: 22, w: w - 2 * gutter, h: (bottom - 22) * 0.44 } : { x: gutter, y: 26, w: w * 0.5 - gutter, h: bottom - 26 };
  const plane = stacked ? { x: gutter, y: space.y + space.h + 46, w: w - 2 * gutter, h: bottom - space.y - space.h - 34 } : { x: w * 0.54, y: 26, w: w * 0.46 - gutter, h: bottom - 26 };

  // Space upwards, time to the right.
  const y = (v) => space.y + space.h / 2 - (v / (REACH + 0.6)) * (space.h / 2);
  const x = (s) => space.x + 10 + s * (space.w - 20);
  c.save();
  c.beginPath();
  c.rect(space.x, space.y, space.w, space.h);
  c.clip();
  if (!wild(params)) {
    c.fillStyle = theme.veil(0.13);
    const [a, b] = [frame.straight[1] - frame.zone, frame.straight[1] + frame.zone];
    c.beginPath();
    [[0, 0], [0.5, b], [1, params.detector], [0.5, a]].forEach(([s, v], i) => c[i ? "lineTo" : "moveTo"](x(s), y(v)));
    c.closePath();
    c.fill();
  }
  c.globalAlpha = wild(params) ? 0.55 : 0.75;
  for (const { points, arrow } of frame.lines) polyline(c, points.map((v, j) => [x(j / (points.length - 1)), y(v)]), ink(arrow, theme), 1);
  c.globalAlpha = 1;
  polyline(c, frame.straight.map((v, j) => [x(j / (frame.straight.length - 1)), y(v)]), theme.strong, 2, [6, 5]);
  if (frame.openings) {
    const edges = [-REACH - 1, ...frame.openings.flat(), REACH + 1];
    for (let i = 0; i < edges.length; i += 2) polyline(c, [[x(0.5), y(edges[i])], [x(0.5), y(edges[i + 1])]], theme.soft, 5);
  }
  c.restore();
  disc(c, x(0), y(0), 6, theme.strong);
  disc(c, x(1), y(params.detector), 6, theme.paper, theme.strong, 2.5);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  const under = space.y + space.h + 14;
  c.fillText("source", space.x, under);
  c.textAlign = "center";
  c.fillText(wild(params) ? "time →" : frame.openings ? "wall" : "kink", x(0.5), under);
  c.textAlign = "right";
  c.fillText("detector", space.x + space.w, under);
  c.textAlign = "left";
  c.fillText(wild(params) ? `The last ${Math.min(frame.n, LINES)} paths` : "Paths, in space and time", space.x, space.y - 9);
  c.fillText("Their arrows, end to end", plane.x, plane.y - 9);

  // The chain of arrows in the complex plane.
  const chain = frame.chain;
  let fit;
  if (wild(params)) {
    const [px, py] = [chain.map((p) => p[0]), chain.map((p) => p[1])];
    const ends = [frame.expected[0] * frame.n, frame.expected[1] * frame.n];
    fit = { x0: Math.min(...px, 0, ends[0]), x1: Math.max(...px, 1, ends[0]), y0: Math.min(...py, 0, ends[1]), y1: Math.max(...py, 1, ends[1]) };
  } else {
    // Centred on the middle of the propagator, and with room for the spirals round both of its ends.
    const [mx, my] = [frame.whole[0] / 2, frame.whole[1] / 2];
    fit = { x0: mx - 0.86, x1: mx + 0.86, y0: my - 0.86, y1: my + 0.86 };
  }
  const scale = Math.min((plane.w - 16) / (fit.x1 - fit.x0), (plane.h - 16) / (fit.y1 - fit.y0));
  // Kinks are added outwards from the middle, so the chain grows at both ends and its middle stays put.
  const from = wild(params) ? [0, 0] : [(frame.whole[0] - frame.sum[0]) / 2, (frame.whole[1] - frame.sum[1]) / 2];
  const at = ([px, py]) => [plane.x + plane.w / 2 + (px + from[0] - (fit.x0 + fit.x1) / 2) * scale, plane.y + plane.h / 2 - (py + from[1] - (fit.y0 + fit.y1) / 2) * scale];
  const fixed = ([px, py]) => at([px - from[0], py - from[1]]);
  if (wild(params)) polyline(c, [fixed([0, 0]), fixed([frame.expected[0] * frame.n, frame.expected[1] * frame.n])], theme.soft, 1.5, [5, 5]);
  else polyline(c, [fixed([0, 0]), fixed(frame.whole)], theme.soft, 1.5, [5, 5]);
  c.lineCap = "round";
  for (let i = 1; i < chain.length; i++) polyline(c, [at(chain[i - 1]), at(chain[i])], ink([chain[i][0] - chain[i - 1][0], chain[i][1] - chain[i - 1][1]], theme), small ? 2 : 2.5);
  c.lineCap = "butt";
  if (frame.n) pointer(c, at([0, 0]), at(frame.sum), theme.strong);
}
/** An arrow from one place to another. */
function pointer(c, [x0, y0], [x1, y1], style) {
  const length = Math.hypot(x1 - x0, y1 - y0);
  if (length < 2) return;
  const [ux, uy] = [(x1 - x0) / length, (y1 - y0) / length];
  const head = Math.min(13, 0.5 * length);
  polyline(c, [[x0, y0], [x1 - ux * head * 0.8, y1 - uy * head * 0.8]], style, 3);
  c.beginPath();
  c.moveTo(x1, y1);
  c.lineTo(x1 - ux * head - uy * head * 0.45, y1 - uy * head + ux * head * 0.45);
  c.lineTo(x1 - ux * head + uy * head * 0.45, y1 - uy * head - ux * head * 0.45);
  c.closePath();
  c.fillStyle = style;
  c.fill();
}

function chart(c, { frame, params, w, h, theme }) {
  const base = h - 2;
  polyline(c, [[0, base], [w, base]], theme.rule, 1);
  if (wild(params)) {
    if (!frame.trace.length) return;
    const decades = Math.max(2, Math.log10(Math.max(frame.n, 1)));
    const [x, y] = [(n) => (Math.log10(n) / decades) * w, (v) => base - Math.min(v, 1) * (h - 8)];
    polyline(c, Array.from({ length: 61 }, (_, i) => 10 ** ((i / 60) * decades)).map((n) => [x(n), y(1 / Math.sqrt(n))]), theme.bar, 1.5);
    polyline(c, [[0, y(frame.limit)], [w, y(frame.limit)]], theme.soft, 1.5, [5, 5]);
    polyline(c, [...frame.trace, [frame.n, frame.mean]].map(([n, v]) => [x(n), y(v)]), theme.strong, 2);
    return;
  }
  if (frame.pattern) {
    const top = Math.max(...frame.pattern.map((p) => p[1]), 1e-6) * 1.12;
    const [x, y] = [(b) => ((b + REACH) / (2 * REACH)) * w, (v) => base - Math.min(v / top, 1) * (h - 10)];
    polyline(c, frame.pattern.map(([b, v]) => [x(b), y(v)]), theme.strong, 2);
    disc(c, x(params.detector), y(frame.sum[0] ** 2 + frame.sum[1] ** 2), 5, theme.paper, theme.strong, 2);
    return;
  }
  const [x, y] = [(r) => (r / REACH) * w, (v) => base - (v / 1.45) * (h - 6)];
  polyline(c, [[0, y(1)], [w, y(1)]], theme.soft, 1.5, [5, 5]);
  polyline(c, frame.trace.map(([r, v]) => [x(r), y(v)]), theme.strong, 2);
}
return { default: it_, slits, KinkSum, RandomPaths };
})();

// demos/elements.js
const m_demos_elements_js = (() => {
// The elements: their names, and what is known of each atom in its ground state. Nothing here is worked out.
//
// Which subshells the electrons are in, and the energy that takes the first of them away, are as listed by the National Institute of Standards
// and Technology: W. C. Martin, A. Musgrove, S. Kotochigova and J. E. Sansonetti, "Ground Levels and Ionization Energies for the Neutral
// Atoms", NIST Standard Reference Database 111, doi:10.18434/T42P4C. That list ends at hassium, 108.

/** The last element of that list. The ones after it are given the regular order here. */
const LISTED = 108;

const TEXT = `H Hydrogen,He Helium,Li Lithium,Be Beryllium,B Boron,C Carbon,N Nitrogen,O Oxygen,F Fluorine,Ne Neon,Na Sodium,Mg Magnesium,Al Aluminium,
Si Silicon,P Phosphorus,S Sulfur,Cl Chlorine,Ar Argon,K Potassium,Ca Calcium,Sc Scandium,Ti Titanium,V Vanadium,Cr Chromium,Mn Manganese,Fe Iron,
Co Cobalt,Ni Nickel,Cu Copper,Zn Zinc,Ga Gallium,Ge Germanium,As Arsenic,Se Selenium,Br Bromine,Kr Krypton,Rb Rubidium,Sr Strontium,Y Yttrium,
Zr Zirconium,Nb Niobium,Mo Molybdenum,Tc Technetium,Ru Ruthenium,Rh Rhodium,Pd Palladium,Ag Silver,Cd Cadmium,In Indium,Sn Tin,Sb Antimony,
Te Tellurium,I Iodine,Xe Xenon,Cs Caesium,Ba Barium,La Lanthanum,Ce Cerium,Pr Praseodymium,Nd Neodymium,Pm Promethium,Sm Samarium,Eu Europium,
Gd Gadolinium,Tb Terbium,Dy Dysprosium,Ho Holmium,Er Erbium,Tm Thulium,Yb Ytterbium,Lu Lutetium,Hf Hafnium,Ta Tantalum,W Tungsten,Re Rhenium,
Os Osmium,Ir Iridium,Pt Platinum,Au Gold,Hg Mercury,Tl Thallium,Pb Lead,Bi Bismuth,Po Polonium,At Astatine,Rn Radon,Fr Francium,Ra Radium,
Ac Actinium,Th Thorium,Pa Protactinium,U Uranium,Np Neptunium,Pu Plutonium,Am Americium,Cm Curium,Bk Berkelium,Cf Californium,Es Einsteinium,
Fm Fermium,Md Mendelevium,No Nobelium,Lr Lawrencium,Rf Rutherfordium,Db Dubnium,Sg Seaborgium,Bh Bohrium,Hs Hassium,Mt Meitnerium,
Ds Darmstadtium,Rg Roentgenium,Cn Copernicium,Nh Nihonium,Fl Flerovium,Mc Moscovium,Lv Livermorium,Ts Tennessine,Og Oganesson`;
/** `ELEMENTS[z - 1]` is [symbol, name]. */
const ELEMENTS = TEXT.split(",").map((it) => it.trim().split(" "));

/** First ionisation energies in electronvolts, from hydrogen to hassium. Some of the heaviest are estimates. */
const IONISATION = [
  13.598, 24.587, 5.392, 9.323, 8.298, 11.26, 14.534, 13.618, 17.423, 21.565, 5.139, 7.646, 5.986, 8.152, 10.487, 10.36, 12.968, 15.76, 4.341, 6.113,
  6.561, 6.828, 6.746, 6.767, 7.434, 7.902, 7.881, 7.64, 7.726, 9.394, 5.999, 7.899, 9.789, 9.752, 11.814, 14, 4.177, 5.695, 6.217, 6.634, 6.759, 7.092,
  7.119, 7.361, 7.459, 8.337, 7.576, 8.994, 5.786, 7.344, 8.608, 9.01, 10.451, 12.13, 3.894, 5.212, 5.577, 5.539, 5.47, 5.525, 5.582, 5.644, 5.67, 6.15,
  5.864, 5.939, 6.022, 6.108, 6.184, 6.254, 5.426, 6.825, 7.55, 7.864, 7.834, 8.438, 8.967, 8.959, 9.226, 10.438, 6.108, 7.417, 7.286, 8.418, 9.318,
  10.749, 4.073, 5.278, 5.38, 6.307, 5.89, 6.194, 6.266, 6.026, 5.974, 5.992, 6.198, 6.282, 6.368, 6.5, 6.58, 6.626, 4.96, 6.02, 6.8, 7.8, 7.7, 7.6,
];

const LETTERS = "spdf";
/** A subshell: `n`, `l`, its name, and how many states it has: 2l + 1 shapes, with two spins each. */
const subshell = (n, l) => Object.freeze({ n, l, key: `${n}${LETTERS[l]}`, room: 2 * (2 * l + 1) });
/** The regular order: by n + l, and by n where that is the same. */
const REGULAR = Array.from({ length: 8 }, (_, n) => Array.from({ length: Math.min(n + 1, 4) }, (_, l) => subshell(n + 1, l))).flat()
  .sort((a, b) => a.n + a.l - b.n - b.l || a.n - b.n);
const SHELLS = Object.freeze(Object.fromEntries(REGULAR.map((it) => [it.key, it])));

// Where a ground state departs from the regular order: the subshells that hold another number than it gives.
const EXCEPTIONS = {
  24: "3d5 4s1", 29: "3d10 4s1", 41: "4d4 5s1", 42: "4d5 5s1", 44: "4d7 5s1", 45: "4d8 5s1", 46: "4d10 5s0", 47: "4d10 5s1",
  57: "4f0 5d1", 58: "4f1 5d1", 64: "4f7 5d1", 78: "5d9 6s1", 79: "5d10 6s1",
  89: "5f0 6d1", 90: "5f0 6d2", 91: "5f2 6d1", 92: "5f3 6d1", 93: "5f4 6d1", 96: "5f7 6d1", 103: "6d0 7p1",
};
const irregular = (z) => Object.hasOwn(EXCEPTIONS, z);

/** Puts `z` electrons into subshells one after the other: { "1s": 2, … }. */
function pour(z, order = REGULAR) {
  const out = {};
  for (const { key, room } of order) {
    if (z <= 0) break;
    out[key] = Math.min(z, room);
    z -= out[key];
  }
  return out;
}
/** The ground state of element `z`: how many electrons are in each subshell, as listed. */
function ground(z) {
  const out = pour(z);
  for (const it of EXCEPTIONS[z]?.split(" ") ?? []) {
    out[it.slice(0, 2)] = Number(it.slice(2));
    if (!out[it.slice(0, 2)]) delete out[it.slice(0, 2)];
  }
  return out;
}
return { LISTED, ELEMENTS, IONISATION, LETTERS, REGULAR, SHELLS, irregular, pour, ground };
})();

// demos/atoms.js
const m_demos_atoms_js = (() => {
// Atoms built up one electron at a time. For each element: how tightly the next electron would be held in every subshell that has room, in
// the field of the nucleus and of the electrons that are there already.
//
// The electrons that are there make a field that agrees with their own cloud (a self-consistent field). They push on the next one with
// their charge, spread evenly around, and exchange is that of an even electron gas of the same density, −(3n/π)^⅓. No number is fitted.
// Relativity is left out, which matters for the heaviest atoms.

const { REGULAR, SHELLS, ground, pour } = m_demos_elements_js;

const { PI, abs, cbrt, exp, log, max, min, sqrt } = Math;
const HARTREE = 27.211386; // electronvolts
const BOHR = 0.529177; // ångströms

// Radii in Bohr radii, evenly spaced in their logarithm, and u(r) = √r y(ln r), for which Numerov's method holds on such a grid.
const N = 420;
const [FROM, TO] = [-8.5, log(60)];
const H = (TO - FROM) / (N - 1);
const R = Float64Array.from({ length: N }, (_, i) => exp(FROM + i * H));

/** Walks out from the nucleus at energy E. Returns how often the wave changed sign before it is far outside of what it may reach. */
function nodes(V, l, E) {
  const spin = (l + 0.5) ** 2;
  const f = (i) => 1 - (H * H / 12) * (spin + 2 * R[i] * R[i] * (V[i] - E));
  let [a, b, count] = [1e-30, 1e-30 * exp((l + 0.5) * H), 0]; // close to the nucleus u goes as r^(l + 1)
  let [before, here] = [f(0), f(1)];
  for (let i = 1; i < N - 1; i++) {
    const next = f(i + 1);
    if (next < 0.8 && i > 9) break;
    const c = ((12 - 10 * here) * b - before * a) / next;
    if (c * b < 0) count++;
    [a, b, before, here] = [b, c, here, next];
    if (abs(b) > 1e100) [a, b] = [a / 1e100, b / 1e100];
  }
  return count;
}
/** The energy of a subshell in the potential V, in hartrees. `near` is a guess that saves time. */
function level(V, { n, l }, z, near = 0) {
  const inner = n - l - 1;
  let [low, high] = [(-z * z) / (2 * n * n) - 1, -1e-4];
  if (near < 0) {
    const [a, b] = [1.02 * near, 0.98 * near];
    if (a > low && nodes(V, l, a) <= inner) low = a;
    if (b < high && nodes(V, l, b) > inner) high = b;
  }
  while (high - low > 1e-6 * abs(low) + 1e-7) {
    const middle = (low + high) / 2;
    if (nodes(V, l, middle) > inner) high = middle;
    else low = middle;
  }
  return (low + high) / 2;
}
/** Its wave y at that energy, joined from both ends where it turns back, so that ∫u² dr = 1. */
function wave(V, { l }, E) {
  const spin = (l + 0.5) ** 2;
  const q = (i) => spin + 2 * R[i] * R[i] * (V[i] - E);
  const f = (i) => 1 - (H * H / 12) * q(i);
  const y = new Float64Array(N);
  let turn = N - 3;
  while (turn > 2 && q(turn) > 0) turn--;
  y[0] = 1e-30;
  y[1] = y[0] * exp((l + 0.5) * H);
  for (let i = 1; i < turn; i++) {
    y[i + 1] = ((12 - 10 * f(i)) * y[i] - f(i - 1) * y[i - 1]) / f(i + 1);
    if (abs(y[i + 1]) > 1e100) for (let j = 0; j <= i + 1; j++) y[j] /= 1e100;
  }
  let [end, fade] = [turn, 0];
  while (end < N - 1 && fade < 40) fade += H * sqrt(max(q(end++), 0));
  const back = new Float64Array(N);
  back[end - 1] = 1e-30;
  for (let i = end - 1; i > turn; i--) back[i - 1] = ((12 - 10 * f(i)) * back[i] - f(i + 1) * back[i + 1]) / f(i - 1);
  const join = y[turn] / back[turn];
  let norm = 0;
  for (let i = 0; i < N; i++) {
    if (i >= turn) y[i] = back[i] * join;
    norm += y[i] * y[i] * R[i] * R[i] * H;
  }
  return y.map((v) => v / sqrt(norm));
}
/** What an electron feels at each radius from the nucleus and from the others, `cloud` of them per Bohr radius. */
function field(z, cloud, exchange) {
  const V = new Float64Array(N);
  let within = 0;
  for (let i = 0; i < N; i++) {
    const shell = cloud[i] * R[i] * H;
    V[i] = (within + shell / 2 - z) / R[i];
    within += shell;
  }
  let beyond = 0;
  for (let i = N - 1; i >= 0; i--) {
    const ring = cloud[i] * H;
    V[i] += beyond + ring / 2;
    beyond += ring;
    if (exchange) V[i] -= cbrt((3 * cloud[i]) / (4 * PI * R[i] * R[i]) / PI);
  }
  return V;
}
/** The field that these electrons make around a nucleus `z`, and that they are at rest in. `cloud` and `known` are where to start from. */
function settleField(z, config, { exchange = true, cloud = new Float64Array(N), known = {} } = {}) {
  const held = Object.entries(config).map(([key, count]) => [SHELLS[key], count]);
  const all = held.reduce((s, [, count]) => s + count, 0);
  cloud = cloud.slice();
  const energies = { ...known };
  // Without exchange an electron would push on itself, so each feels only the others.
  const own = exchange || !all ? 1 : (all - 1) / all;
  for (let round = 0; round < 90 && all; round++) {
    const V = field(z, own === 1 ? cloud : cloud.map((v) => own * v), exchange);
    const now = new Float64Array(N);
    for (const [shell, count] of held) {
      const E = (energies[shell.key] = level(V, shell, z, energies[shell.key]));
      wave(V, shell, E).forEach((y, i) => (now[i] += count * y * y * R[i]));
    }
    let off = 0;
    for (let i = 0; i < N; i++) {
      off += abs(now[i] - cloud[i]) * R[i] * H;
      cloud[i] += 0.45 * (now[i] - cloud[i]);
    }
    if (off < 2e-4 * all) break;
  }
  return { V: field(z, cloud, exchange), cloud, energies };
}

/** How many points a cloud or a wave is given on for drawing, and how far out they go, in Bohr radii. They are evenly spaced in √r. */
const POINTS = 72;
const REACH = 9;
const radius = (i) => REACH * (i / (POINTS - 1)) ** 2;
const sample = (of) => Float64Array.from({ length: POINTS }, (_, i) => {
  const at = min(max((log(max(radius(i), 1e-9)) - FROM) / H, 0), N - 1.001);
  const k = Math.floor(at);
  return of(k) * (1 - at + k) + of(k + 1) * (at - k);
});

/** What the electrons can be. `last` is the last element there is a place for in the table. */
const RULES = {
  /** As they are: they push on each other, and no two share a state. */
  real: { last: 118, config: ground },
  /** They do not push on each other, so every atom has the levels of hydrogen, and a shell is one height. Four rows. Within a shell any
   *  order is as good as another, and `config` gives one of them. */
  alone: { last: 60, config: (z) => pour(z, [...REGULAR].sort((a, b) => a.n - b.n || a.l - b.l)) },
  /** Any number may share a state. */
  shared: { last: 118, config: (z) => (z ? { "1s": z } : {}) },
};
/** How many electrons a subshell takes. */
const roomOf = (rule, { room }) => (rule === "shared" ? Infinity : room);

const made = { real: [], alone: [], shared: [] };
/**
 * Element `z` on the way: the atom before it with one more charge in the nucleus, and one electron still to come.
 *   levels   the subshells with electrons, and in each of s, p, d and f the lowest with room: { key, count, energy } in electronvolts
 *   lowest   the ones with room where the next electron is held most tightly
 *   right    the ones that gain an electron by the time that the new atom is in its ground state
 * Without repulsion the electrons that are there may be given as `config`, since they can be in the levels of a shell in any order.
 */
function step(rule, z, config) {
  if (rule === "alone") return alone(z, config);
  const list = made[rule];
  for (let k = list.length + 1; k <= z; k++) list.push(make(rule, k, list[k - 2]));
  return list[z - 1];
}
function alone(z, config = RULES.alone.config(z - 1)) {
  const it = sort("alone", z, config, ({ n }) => (-z * z) / (2 * n * n));
  return { ...it, V: R.map((r) => -z / r), config, right: it.lowest };
}
function make(rule, z, before) {
  const { config: of } = RULES[rule];
  const [config, next] = [of(z - 1), of(z)];
  const { V, cloud, energies } = settleField(z, config, { exchange: rule === "real", cloud: before?.cloud, known: before?.energies });
  const right = Object.keys(next).filter((key) => next[key] > (config[key] ?? 0));
  return { ...sort(rule, z, config, (it) => (config[it.key] ? energies[it.key] : level(V, it, z))), V, cloud, energies, config, right };
}
/** The levels to show, from the lowest up. `energy` is in hartrees. */
function sort(rule, z, config, energy) {
  const free = (it) => (config[it.key] ?? 0) < roomOf(rule, it);
  const shown = REGULAR.filter((it) => config[it.key] || (free(it) && !REGULAR.some((o) => o.l === it.l && o.n < it.n && free(o))));
  const levels = shown.map((it) => ({ key: it.key, count: config[it.key] ?? 0, energy: HARTREE * energy(it) })).sort((a, b) => a.energy - b.energy);
  const open = levels.filter(({ key }) => free(SHELLS[key]));
  const best = open[0].energy;
  return { z, levels, lowest: open.filter((it) => it.energy < best + 1e-9 * abs(best)).map(({ key }) => key) };
}
const seen = new Map();
/** For drawing: electrons per unit of √r in the whole atom, and the wave u/r of the electron that came last, into `key`, scaled to at most 1. */
function pictures(rule, z, key, before) {
  const name = `${rule} ${z} ${key} ${rule === "alone" ? JSON.stringify(before) : ""}`;
  if (!seen.has(name)) {
    if (seen.size > 500) seen.clear();
    const { V, cloud, config } = step(rule, z, before);
    const waveOf = (it) => wave(V, it, level(V, it, z));
    const y = waveOf(SHELLS[key]);
    const all = Float64Array.from(cloud ?? new Float64Array(N));
    if (!cloud) for (const [k, count] of Object.entries(config)) waveOf(SHELLS[k]).forEach((v, i) => (all[i] += count * v * v * R[i]));
    y.forEach((v, i) => (all[i] += v * v * R[i]));
    const amplitude = sample((i) => y[i] / sqrt(R[i]));
    const most = amplitude.reduce((m, v) => max(m, abs(v)), 0);
    seen.set(name, { cloud: sample((i) => 2 * sqrt(R[i]) * all[i]), wave: amplitude.map((v) => v / most) });
  }
  return seen.get(name);
}
/** The radius inside which half of the last electron's cloud lies, in Bohr radii. */
function size(rule, z, key = step(rule, z).right.at(-1)) {
  const { V } = step(rule, z);
  const shell = SHELLS[key];
  let sum = 0;
  return R[wave(V, shell, level(V, shell, z)).findIndex((y, i) => (sum += y * y * R[i] * R[i] * H) > 0.5)];
}
/** True where the sums here put the last electron in the subshell that the measured ground state has it in. */
const agrees = (z) => step("real", z).right.includes(step("real", z).lowest[0]);
return { HARTREE, BOHR, level, wave, field, settleField, POINTS, REACH, radius, RULES, roomOf, step, pictures, size, agrees };
})();

// demos/periodic.js
const m_demos_periodic_js = (() => {
// Build the periodic table: a game in which electrons go into an atom one at a time, no two in the same state, and each one makes the next
// element. The sums are in atoms.js, and what has been measured is in elements.js.
//
// The levels stand under the part of the table that they fill: s, f, d and p from left to right, as in the long form of the table.

const { STORY, choice, define } = m_demos_kit_define_js;
const { css, phaseColour } = m_demos_kit_colour_js;
const { SANS, disc, pixels, polyline } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;
const { BOHR, POINTS, REACH, RULES, pictures, roomOf, size, step } = m_demos_atoms_js;
const { ELEMENTS, IONISATION, LETTERS, SHELLS, irregular } = m_demos_elements_js;

const { PI, abs, ceil, floor, log10, max, min, sin, sqrt } = Math;
const clamp = (v) => min(max(v, 0), 1);
const ease = (v) => clamp(v) ** 2 * (3 - 2 * clamp(v));

/** Seconds: a race, what a slip costs, how long the show rests when its table is full, and how long a finished race waits for the next player. */
const TIME = { race: 60, slip: 2, rest: 5, idle: 25 };
/** What the show does wrong on purpose: at this many electrons it first tries this subshell. */
const TRIES = { 2: "1s", 18: "3d" };
const pause = (z) => (z < 5 ? 0.62 : max(0.09, 0.42 * 0.93 ** (z - 5)));

// --- the table ----------------------------------------------------------------------------------------------------------------------------
/** The blocks of the long table, from left to right: `l`, and the first of their columns. */
const BLOCKS = [{ l: 0, first: 0 }, { l: 3, first: 2 }, { l: 2, first: 16 }, { l: 1, first: 26 }];
const FIRST = { 0: 0, 3: 2, 2: 16, 1: 26 };
/** The order in which the table is filled: for each element the subshell that it is counted to, and which electron of it that is, from 0. */
const orders = Object.fromEntries(Object.entries(RULES).map(([rule, { last, config }]) => {
  if (rule === "shared") return [rule, []];
  const full = Object.entries(rule === "real" ? regular(last) : config(last)).map(([key, count]) => [SHELLS[key], count]);
  return [rule, full.flatMap(([shell, count]) => Array.from({ length: count }, (_, k) => ({ shell, k })))];
}));
function regular(z) {
  const out = {};
  for (const { key, room } of Object.values(SHELLS)) if (z > 0) z -= out[key] = min(z, room);
  return out;
}
/** Where element `z` goes: `row` from 1, and `column` of the long table from 0. A new row starts with each s subshell. */
function place(rule, z) {
  if (rule === "shared") return { row: 1, column: 0, l: 0 };
  const { shell, k } = orders[rule][z - 1];
  return spot(rule, z, shell, k);
}
/** The place that belongs to the electron `k`, from 0, of a subshell. */
function spot(rule, z, { n, l }, k) {
  const row = rule === "real" ? n + max(l - 1, 0) : n;
  // Helium goes with the others whose row is full, as in every table on a wall.
  return z === 2 ? { row: 1, column: 31, l: 1 } : { row, column: FIRST[l] + k, l };
}
/** True if a row of the table ends with element `z`. */
const closes = (rule, z) => rule !== "shared" && z > 0 && (z === RULES[rule].last || place(rule, z + 1).row > place(rule, z).row);

// --- the game with its clock ------------------------------------------------------------------------------------------------------------------
/** Until somebody plays, it builds a table of its own, over and over. */
class Periodic {
  t = 0;
  best = 0;
  constructor(params) {
    Object.assign(this, { params, show: true });
    this.#clear();
  }
  #clear() {
    Object.assign(this, { z: 0, config: {}, spots: [], left: TIME.race, started: false, over: false, slips: 0, last: null, newest: null, since: 0, tried: false });
  }
  get rule() {
    return this.params.rule;
  }
  get next() {
    return step(this.rule, this.z + 1, this.config);
  }
  get racing() {
    return this.params.clock === "race" && !this.show;
  }
  /** An electron let go over a subshell. */
  #drop(key) {
    const { rule, z, next } = this;
    const level = next.levels.find((it) => it.key === key);
    if (!level) return;
    this.started = true;
    this.since = 0;
    if (level.count >= roomOf(rule, SHELLS[key])) {
      this.last = { what: "full", tried: key, key };
      return this.#slip();
    }
    // The lowest level with room is right by the sums, and the one that gains an electron by measurement. Where the two differ, both will do.
    const fine = next.right.includes(key);
    const near = next.lowest.includes(key);
    const to = fine ? key : next.right[0];
    const before = this.config;
    // Without repulsion the levels of a shell can fill in any order, so there it is the player's.
    const after = rule === "alone" ? { ...before, [to]: (before[to] ?? 0) + 1 } : RULES[rule].config(z + 1);
    const from = Object.keys(before).find((k) => before[k] > (after[k] ?? 0)) ?? null;
    this.last = { what: fine ? "fits" : near ? "near" : "fell", tried: key, key: to, from, before };
    this.newest = this.last;
    this.z++;
    this.config = after;
    this.spots = [...this.spots, rule === "alone" ? spot(rule, this.z, SHELLS[to], after[to] - 1) : place(rule, this.z)];
    if (!fine && !near) this.#slip();
    if (this.z === RULES[rule].last) this.#end();
  }
  #slip() {
    this.slips++;
    if (!this.racing) return;
    this.left -= TIME.slip;
    if (this.left <= 0) this.#end();
  }
  #end() {
    this.left = max(this.left, 0);
    this.over = true;
    this.since = 0;
    if (!this.show) this.best = max(this.best, this.z);
  }
  // --- what a hand can do ---
  /** Clears the table for somebody to play. */
  begin() {
    this.show = false;
    this.#clear();
  }
  drop(key) {
    if (this.show) this.begin();
    if (!this.over) this.#drop(key);
  }
  advance(by) {
    this.t += by;
    if (this.racing && this.started && !this.over) {
      const run = min(by, this.left);
      [this.left, this.since, by] = [this.left - run, this.since + run, by - run];
      if (this.left > 1e-9) return;
      this.#end();
    }
    if (!this.show) {
      this.since += by;
      if (!this.over || !this.racing || this.since < TIME.idle) return;
      by = this.since - TIME.idle;
      this.show = true;
      this.#clear();
    }
    while (by > 1e-9) {
      const wait = this.over ? TIME.rest : this.last && this.last.what !== "fits" ? 1.5 : pause(this.z);
      const go = min(by, max(wait - this.since, 0));
      this.since += go;
      by -= go;
      if (this.since < wait - 1e-9) return;
      if (this.over) this.#clear();
      else if (this.rule === "real" && TRIES[this.z] && !this.tried) {
        this.tried = true;
        this.#drop(TRIES[this.z]);
      } else {
        this.tried = false;
        this.#drop(this.next.right[0]);
      }
    }
  }
  set(params, changed) {
    this.params = params;
    if (changed.length) this.best = 0;
    this.#clear();
    return true;
  }
  frame() {
    const { rule, z, config, spots, next, last, since, left, started, over, show, best, slips } = this;
    const was = z && last && last.what !== "full" ? Object.fromEntries(step(rule, z, last.before).levels.map(({ key, energy }) => [key, energy])) : {};
    const levels = next.levels.map((it) => ({ ...it, was: was[it.key] ?? it.energy }));
    const { key = null, before } = this.newest ?? {};
    const { cloud, wave } = key ? pictures(rule, z, key, before) : { cloud: new Float64Array(POINTS), wave: new Float64Array(POINTS) };
    const seen = { cloud: cloud.slice(), wave: wave.slice() };
    return {
      z, config, spots, levels, last, since, left, started, over, show, best, slips, key, seat: key ? config[key] - 1 : 0, right: next.right, ...seen,
      size: z ? size(rule, z, key) * BOHR : 0, spare: [seen.cloud, seen.wave],
    };
  }
}

// --- where things are ------------------------------------------------------------------------------------------------------------------------
const DEEP = 0.8; // the share of the height for energies up to 80 eV. All the rest is squeezed into what is left
/** How far down an energy in eV stands, from 0 to 1. */
function depth(energy) {
  const [top, bend, bottom] = [0.6, 80, 2.2e5].map(log10);
  const e = log10(max(-energy, 0.6));
  return e < bend ? (DEEP * (e - top)) / (bend - top) : DEEP + ((1 - DEEP) * (e - bend)) / (bottom - bend);
}
/** The same without repulsion, for an energy over Z²: from the 1s level near the bottom to the 5th shell near the top. */
const lone = (energy) => (0.94 * log10(max(-energy, 0.45) / 0.45)) / log10(14 / 0.45);
/** Everything's place in the picture. The long table has all 32 columns side by side. On a narrow screen the f block goes below the others. */
function lay({ w, h, room = 0, head = 0, params }) {
  const edge = clamp(w / 900) * 16 + 8;
  const top = head + (head ? 10 : edge);
  const tall = h - room - top - (room ? 10 : edge);
  const long = w > 1.15 * tall;
  const font = min(max(min(w / 62, tall / 34), 11), 22);
  const gap = long ? 0.35 : 0;
  const tile = long ? min((w - 2 * edge) / (32 + 3 * gap), (0.47 * tall) / 7) : min((w - 2 * edge) / 18, (0.36 * tall) / 9.4);
  const wide = long ? (32 + 3 * gap) * tile : 18 * tile;
  const x = (w - wide) / 2;
  const block = (l) => ({ 0: 0, 3: 1, 2: 2, 1: 3 })[l];
  const at = ({ row, column, l }) => {
    if (long) return [x + (column + gap * block(l)) * tile, top + (row - 1) * tile];
    if (l === 3) return [x + column * tile, top + (row + 1.4) * tile]; // under the rest: rows 6 and 7
    return [x + (column < 2 ? column : column - 14) * tile, top + (row - 1) * tile];
  };
  const under = top + (long ? 7 : 9.4) * tile;
  const strip = long ? 0 : min(0.13 * tall, 96);
  const say = { x: long ? x : edge + 2 * strip + 14, y: under + (long ? 0.35 * font : 8), w: 0, h: long ? 1.9 * font : strip };
  say.w = (long ? x + wide : w - edge) - say.x;
  // Without repulsion the third row has a d block already, and the fourth an f block.
  const alone = params?.rule === "alone";
  const free = alone ? 1.2 : 2.15; // half the height of the round pictures, in tiles
  const high = alone ? 1.9 : 2.8;
  const [discs, card] = long
    ? [
      [0, 1].map((k) => ({ x: x + (2 + gap + 3.5 + 6.8 * k) * tile, y: top + free * tile, r: free * tile })),
      { x: x + (16.4 + 2 * gap) * tile, y: top, w: 9.6 * tile, h: high * tile },
    ]
    : [
      [0, 1].map((k) => ({ x: edge + (k + 0.5) * strip + 4 * k, y: say.y + strip / 2, r: strip / 2 })),
      { x: x + 2.3 * tile, y: top, w: 9.5 * tile, h: high * tile },
    ];
  const y = say.y + say.h + (long ? 0.9 : 1.2) * font;
  const space = { y, h: top + tall - y };
  // In the long form a level is as wide as its part of the table, and an electron stands under the element that it makes.
  const seat = long ? tile : (w - 2 * edge - 42) / 16;
  let from = edge;
  const lanes = BLOCKS.map(({ l, first }) => {
    const across = long ? (2 * (2 * l + 1)) * tile : (2 * l + 1) * seat;
    const lane = { l, x: long ? x + (first + gap * block(l)) * tile : from, w: across };
    from += across + 14;
    return lane;
  });
  return { long, font, edge, tile, at, top, under, wide, x, say, discs, card, space, lanes, seat };
}
/** The levels in the picture: for each subshell its middle `y`, half its height `r`, and its lane. `glide` from 0 to 1 is how far it has moved to where it is now. */
function shelves(L, { levels, z }, rule, glide = 1) {
  const thick = min(L.long ? 0.42 * L.tile : 0.92 * L.seat, 0.075 * L.space.h, 19);
  // Alone, electrons have the levels of hydrogen times Z², so they are shown over Z² to stay where they are.
  const down = rule === "alone" ? (energy, at) => lone(energy / max(at, 1) ** 2) : depth;
  const y = (energy, at) => L.space.y + thick + down(energy, at) * (L.space.h - 2 * thick);
  const out = levels.map((it) => {
    const [a, b] = [y(it.was, z), y(it.energy, z + 1)];
    return { ...it, ...SHELLS[it.key], lane: L.lanes.find(({ l }) => l === SHELLS[it.key].l), y: a + (b - a) * glide, r: thick };
  });
  for (const it of out) {
    const near = min(...out.filter((o) => o !== it && o.l === it.l).map((o) => abs(o.y - it.y)));
    it.r = min(thick, 0.42 * near);
  }
  for (const it of out) {
    const over = out.filter((o) => o.l === it.l && o.y < it.y).map((o) => o.y + o.r);
    it.clear = it.y - it.r - max(...over, -Infinity); // what is free above it, for its name
  }
  return out;
}
/** The middle of one electron's place on a level. Spins that point up come first, one for each shape, and then those that point down. */
function seatOf(L, { lane, y, r, l }, k) {
  const half = 2 * l + 1;
  if (L.long) return [lane.x + (k + 0.5) * L.tile, y];
  return [lane.x + ((k % half) + 0.5) * L.seat, y + (k < half ? -0.5 : 0.5) * r];
}
/** The level that a press at (x, y) is meant for: the nearest one of the lane there, or null. */
function under({ x, y }, state) {
  const L = lay(state);
  if (y < L.space.y - 26 || x < 0 || x > state.w) return null;
  const ends = L.lanes.slice(1).map((lane, i) => (L.lanes[i].x + L.lanes[i].w + lane.x) / 2);
  ends[0] = max(ends[0], L.lanes[0].x + 46); // room for a finger on the narrow s levels
  const { l } = L.lanes[ends.filter((end) => x > end).length];
  const near = shelves(L, state.frame, state.params.rule).filter((it) => it.l === l).sort((a, b) => abs(a.y - y) - abs(b.y - y))[0];
  return near && abs(near.y - y) < near.r + 30 ? near.key : null;
}

// --- the hand -------------------------------------------------------------------------------------------------------------------------------
function press(key, { frame }, view) {
  const { show, over, since } = frame;
  if (show || over) {
    if (over && !show && since < 1) return; // it was meant for the race that has just ended
    view.act("begin");
  } else if (key) view.act("drop", key);
  else return;
  view.play();
}
const hand = {
  cursor: "pointer",
  scroll: true,
  down(p, state) {
    state.keep.down = state.keep.at = under(p, state);
    return true;
  },
  move(p, state) {
    state.keep.at = under(p, state);
    return true;
  },
  over(p, state) {
    const key = under(p, state);
    if (key === (state.keep.at ?? null)) return false;
    state.keep.at = key;
    return true;
  },
  up(p, state, view) {
    const { keep } = state;
    const key = under(p, state);
    // A finger lifted a little off still means the level that it was put on.
    if (key === keep.down || key === null) press(keep.down, state, view);
    keep.down = null;
    if (p.touch) keep.at = null;
    return true;
  },
  cancel(p, { keep }) {
    keep.down = keep.at = null;
    return true;
  },
  leave(p, { keep }) {
    keep.at = null;
    return true;
  },
  /** S, P, D and F let an electron go over the lowest level of that kind with room. Arrow keys choose any level, and Enter or the space bar lets go. */
  key(name, state, view) {
    const { keep, frame: { levels }, params: { rule } } = state;
    const l = LETTERS.indexOf(name.toLowerCase());
    if (name.length === 1 && l >= 0) {
      const open = levels.filter(({ key, count }) => SHELLS[key].l === l && count < roomOf(rule, SHELLS[key]));
      press(open[0]?.key ?? null, state, view);
      return true;
    }
    if (name === "Enter" || name === " ") {
      press(keep.at ?? null, state, view);
      return true;
    }
    const [side, down] = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[name] ?? [];
    if (side === undefined) return false;
    const all = shelves(lay(state), state.frame, rule);
    const here = all.find(({ key }) => key === keep.at) ?? all.find(({ key }) => key === "1s");
    if (keep.at === null || keep.at === undefined) keep.at = here.key;
    else if (side) {
      const order = BLOCKS.map((it) => it.l);
      const to = order[min(max(order.indexOf(here.l) + side, 0), 3)];
      keep.at = all.filter((it) => it.l === to).sort((a, b) => abs(a.y - here.y) - abs(b.y - here.y))[0].key;
    } else keep.at = all.filter((it) => it.l === here.l && (it.y - here.y) * down > 0).sort((a, b) => abs(a.y - here.y) - abs(b.y - here.y))[0]?.key ?? here.key;
    return true;
  },
};

// --- the picture --------------------------------------------------------------------------------------------------------------------------
const SMALL = "⁰¹²³⁴⁵⁶⁷⁸⁹";
const raised = (n) => [...String(n)].map((d) => SMALL[d]).join("");
const CORES = [[86, "Rn"], [54, "Xe"], [36, "Kr"], [18, "Ar"], [10, "Ne"], [2, "He"]];
/** A configuration in short, such as [Ar] 3d⁵ 4s¹. */
function written(rule, z, config = RULES[rule].config(z)) {
  const [core, name] = (CORES.find(([n]) => n < z)) ?? [0, null];
  if (rule === "alone") {
    // Only the outermost shell, or the line would grow too long.
    const top = max(...Object.keys(config).map((key) => SHELLS[key].n));
    return [top > 1 && "…", ...Object.keys(config).filter((key) => SHELLS[key].n === top).sort((a, b) => SHELLS[a].l - SHELLS[b].l).map((key) => key + raised(config[key]))].filter(Boolean).join(" ");
  }
  const inner = core ? RULES.real.config(core) : {};
  const rest = Object.keys(config).filter((key) => !inner[key]).sort((a, b) => SHELLS[a].n - SHELLS[b].n || SHELLS[a].l - SHELLS[b].l);
  return [name && `[${name}]`, ...rest.map((key) => key + raised(config[key]))].filter(Boolean).join(" ");
}

/** The real shapes of l = 0 to 3 on the unit sphere, each at most 1 in size. */
const SHAPES = [
  [() => 1],
  [(x) => x, (x, y) => y, (x, y, z) => z],
  [(x, y) => 2 * x * y, (x, y, z) => 2 * y * z, (x, y, z) => (3 * z * z - 1) / 2, (x, y, z) => 2 * x * z, (x, y) => x * x - y * y],
  [
    (x, y) => y * (3 * x * x - y * y), (x, y, z) => 5.196 * x * y * z, (x, y, z) => 0.727 * y * (5 * z * z - 1), (x, y, z) => (z * (5 * z * z - 3)) / 2,
    (x, y, z) => 0.727 * x * (5 * z * z - 1), (x, y, z) => 2.598 * z * (x * x - y * y), (x, y) => x * (x * x - 3 * y * y),
  ],
];
/** The state of the newest electron, seen from a little above: for each pixel the strongest place along the line of sight, coloured by its sign. */
function orbital(c, { x, y, r }, { frame: { wave, key, seat }, theme, keep, ratio = 1, still, w }) {
  const { l } = SHELLS[key];
  const shape = SHAPES[l][seat % (2 * l + 1)];
  const n = min(ceil(2 * r * (still ? 1 : ratio)), 150);
  const [ca, sa, cb, sb] = [Math.cos(0.5), sin(0.5), Math.cos(0.4), sin(0.4)];
  const hues = [phaseColour(1, 0), phaseColour(-1, 0)];
  const paper = theme.name === "dark" ? 0 : 1;
  const encode = (v) => 255 * (v <= 0.0031308 ? 12.92 * v : 1.055 * v ** (1 / 2.4) - 0.055);
  pixels(c, {
    width: n, height: n, at: [x - r, y - r, 2 * r, 2 * r], keep: (keep.orbital ??= {}), key: `${key} ${seat} ${wave[8]} ${wave[20]} ${theme.name} ${n} ${w}`,
    fill(out) {
      for (let j = 0; j < n; j++) {
        for (let i = 0; i < n; i++) {
          const [u, v] = [(2 * (i + 0.5)) / n - 1, 1 - (2 * (j + 0.5)) / n];
          let most = 0;
          const reach = 1 - u * u - v * v;
          for (let k = 0; reach > 0 && k < 30; k++) {
            const d = sqrt(reach) * ((2 * (k + 0.5)) / 30 - 1);
            const s = max(sqrt(u * u + v * v + d * d), 1e-6);
            const [a, b, e] = [u / s, (v * cb + d * sb) / s, (d * cb - v * sb) / s]; // b is up
            const at = s * (POINTS - 1);
            const p = floor(at);
            const value = (wave[p] + (wave[min(p + 1, POINTS - 1)] - wave[p]) * (at - p)) * shape(a * ca + e * sa, e * ca - a * sa, b);
            if (abs(value) > abs(most)) most = value;
          }
          const light = clamp(abs(most)) ** 0.9;
          const hue = hues[most < 0 ? 1 : 0];
          for (let q = 0; q < 3; q++) out[4 * (j * n + i) + q] = encode(clamp(paper + (hue[q] * (paper ? 0.62 : 1) - paper) * light));
          out[4 * (j * n + i) + 3] = 255;
        }
      }
    },
  });
}
/** The whole atom: brighter where there are more electrons at that distance from the middle. */
function atom(c, { x, y, r }, { frame: { cloud }, theme }) {
  const g = c.createRadialGradient(x, y, 0, x, y, r);
  const most = max(...cloud, 1);
  for (let i = 0; i < POINTS; i += 1) g.addColorStop(i / (POINTS - 1), theme.veil((0.95 * (cloud[i] / most) ** 0.6 * clamp((POINTS - 1 - i) / 8)).toFixed(3)));
  c.fillStyle = g;
  c.beginPath();
  c.arc(x, y, r, 0, 2 * PI);
  c.fill();
  disc(c, x, y, max(1.2, 0.02 * r), theme.strong);
}

/** An electron, with its spin as an arrow where there is room for one. */
function electron(c, [x, y], r, up, theme, light = 1) {
  disc(c, x, y, r, light < 1 ? theme.veil(light) : theme.strong);
  if (r < 4.5) return;
  const [a, b] = [0.55 * r, up ? -1 : 1];
  const width = max(1.1, 0.17 * r);
  polyline(c, [[x, y - a * b], [x, y + a * b]], theme.paper, width);
  polyline(c, [[x - 0.6 * a, y + 0.35 * a * b], [x, y + a * b], [x + 0.6 * a, y + 0.35 * a * b]], theme.paper, width);
}

function draw(c, state) {
  const { frame, params: { rule }, theme } = state;
  const { z, last, since, show, over } = frame;
  const L = lay(state);
  tiles(c, L, state);
  if (z) {
    atom(c, L.discs[0], state);
    orbital(c, L.discs[1], state);
    if (L.long && L.tile > 21) {
      c.font = `${(0.72 * L.font).toFixed(1)}px ${SANS}`;
      c.fillStyle = theme.soft;
      c.textAlign = "center";
      for (const [i, words] of ["The whole atom", "The newest electron"].entries()) c.fillText(words, L.discs[i].x, L.discs[i].y + L.discs[i].r + 0.95 * L.font);
      c.textAlign = "left";
    }
  }
  card(c, L, state);
  clock(c, L, state);

  const all = shelves(L, frame, rule, last?.what === "full" ? 1 : ease(since / 0.22));
  scale(c, L, all, rule, theme);
  const aim = !show && !over ? state.keep.at : null;
  const help = !over && !show && since > (z < 4 ? 1 : 3) ? frame.right[0] : null;
  for (const it of all) shelf(c, L, it, state, { aim: it.key === aim, help: it.key === help });
  if (last) flight(c, L, all, state);
  speak(c, L, state);
}

function tiles(c, L, { frame: { z, spots, since, last }, params: { rule }, theme }) {
  const { tile } = L;
  const inset = max(0.5, 0.03 * tile);
  const now = spots[z - 1];
  const fresh = last?.what === "full" ? 1 : ease(since / 0.25);
  const flash = closes(rule, z) ? 1 - clamp(since / 0.9) : 0;
  for (let k = rule === "shared" ? z : 1; k <= z; k++) {
    if (!k) break;
    const at = spots[k - 1];
    const [x, y] = L.at(at);
    const newest = k === z;
    const kin = !newest && at.column === now.column && at.l === now.l;
    const grow = newest ? 0.82 + 0.18 * fresh : 1;
    const d = (tile - 2 * inset) * grow;
    const [a, b] = [x + (tile - d) / 2, y + (tile - d) / 2];
    c.fillStyle = newest ? theme.strong : kin ? theme.veil(0.3) : flash && at.row === now.row ? theme.veil(0.12 + 0.6 * flash) : theme.veil(0.12);
    c.fillRect(a, b, d, d);
    if (kin) {
      c.strokeStyle = theme.strong;
      c.lineWidth = max(1, 0.05 * tile);
      c.strokeRect(a, b, d, d);
    }
    const ink = newest ? theme.paper : theme.ink;
    if (tile >= 14) {
      c.fillStyle = ink;
      c.textAlign = "center";
      c.font = `${newest ? 600 : 400} ${(tile * (tile > 29 ? 0.44 : 0.52)).toFixed(1)}px ${SANS}`;
      c.fillText(ELEMENTS[k - 1][0], x + tile / 2, y + tile * (tile > 29 ? 0.75 : 0.68));
      if (tile > 29) {
        c.font = `${(0.25 * tile).toFixed(1)}px ${SANS}`;
        c.textAlign = "left";
        c.fillText(String(k), x + 0.1 * tile, y + 0.31 * tile);
      }
    }
    // A dot for a ground state that does not follow the regular order.
    if (rule === "real" && irregular(k) && tile > 11) disc(c, x + tile * 0.84, y + tile * 0.18, max(1.3, 0.055 * tile), ink);
  }
  c.textAlign = "left";
  if (rule === "shared" && z > 1) {
    const [x, y] = L.at(now);
    c.fillStyle = theme.ink;
    c.font = `${L.font.toFixed(1)}px ${SANS}`;
    c.fillText(`${z} elements`, x, y + tile + 1.2 * L.font);
    c.fillText("on one square", x, y + tile + 2.4 * L.font);
  }
}

/** Beside the table: the element that has just been made. */
function card(c, L, { frame: { z, config }, params: { rule }, theme }) {
  if (!z) return;
  const { x, y, h } = L.card;
  const [symbol, name] = ELEMENTS[z - 1];
  const big = L.long ? h : 0.94 * h;
  c.strokeStyle = theme.soft;
  c.lineWidth = 1;
  c.strokeRect(x + 0.5, y + 0.5, big - 1, big - 1);
  c.fillStyle = theme.strong;
  c.textAlign = "center";
  c.font = `600 ${(0.5 * big).toFixed(1)}px ${SANS}`;
  c.fillText(symbol, x + big / 2, y + 0.78 * big);
  c.font = `${(0.2 * big).toFixed(1)}px ${SANS}`;
  c.textAlign = "left";
  c.fillText(String(z), x + 0.09 * big, y + 0.27 * big);
  const line = min(max(0.21 * h, 10.5), 1.25 * L.font);
  const left = x + big + 0.6 * line;
  c.font = `${line.toFixed(1)}px ${SANS}`;
  c.fillText(name, left, y + 1.05 * line);
  c.font = `${(0.86 * line).toFixed(1)}px ${SANS}`;
  c.fillStyle = theme.ink;
  c.fillText(rule === "shared" ? `1s, ${z} times` : written(rule, z, config), left, y + 2.35 * line);
}
/** The seconds that are left, in figures and as a line along the top. */
function clock(c, L, { frame: { left, show, over, started, best }, params, theme, w }) {
  if (show || params.clock !== "race") return;
  const { card: { x, y, h, w: wide }, font } = L;
  const line = min(max(0.21 * h, 10.5), 1.25 * font);
  const big = L.long ? h : 0.94 * h;
  c.fillStyle = theme.strong;
  c.font = `600 ${(1.15 * line).toFixed(1)}px ${SANS}`;
  // Beside the name where there is no third line.
  const beside = h < 3.9 * line;
  c.textAlign = beside ? "right" : "left";
  c.fillText(`${ceil(left)} s`, beside ? x + wide - 0.3 * line : x + big + 0.6 * line, beside ? y + 1.05 * line : y + h - 0.12 * line);
  if (best) {
    c.fillStyle = theme.soft;
    c.font = `${(0.86 * line).toFixed(1)}px ${SANS}`;
    c.textAlign = "right";
    c.fillText(`Best ${best}`, x + wide - 0.3 * line, y + h - 0.12 * line);
    c.textAlign = "left";
  }
  if (!started || over) return;
  c.fillStyle = theme.strong;
  c.fillRect(0, L.top - (L.long ? 8 : 7), w * (left / TIME.race), 3);
}

/** Faint lines that say how high the levels are. */
function scale(c, L, all, rule, theme) {
  if (rule === "alone" || L.space.h < 150) return;
  const thick = min(L.long ? 0.42 * L.tile : 0.92 * L.seat, 0.075 * L.space.h, 19);
  c.font = `${max(10, 0.68 * L.font).toFixed(1)}px ${SANS}`;
  c.textAlign = "left";
  const right = L.lanes[3].x + L.lanes[3].w;
  for (const e of [1, 10, 100]) {
    const y = L.space.y + thick + depth(-e) * (L.space.h - 2 * thick);
    polyline(c, [[L.lanes[0].x, y], [right, y]], theme.line, 1, [2, 5]);
    c.fillStyle = theme.soft;
    // The words stand in the f lane, which is empty the longest, and give way to a level there.
    if (all.every((it) => it.l !== 3 || abs(it.y - y) > it.r + 2 * L.font)) c.fillText(`−${e} eV`, L.lanes[1].x, y - 3);
  }
}

function shelf(c, L, it, { frame, params: { rule }, theme }, { aim, help }) {
  const { key, count, lane, y, r, l } = it;
  const { last, since } = frame;
  const half = 2 * l + 1;
  const full = count >= roomOf(rule, it);
  const high = L.long ? r : r + 1;
  const radius = L.long ? min(0.8 * r, 0.36 * L.tile) : min(0.44 * r, 0.4 * L.seat);
  const struck = last?.what === "full" && last.key === key ? 1 - clamp(since / 0.9) : 0;
  if (aim || struck) {
    c.fillStyle = theme.veil(struck ? 0.35 * struck : 0.14);
    c.fillRect(lane.x - 3, y - high - 2, lane.w + 6, 2 * high + 4);
  }
  if (r < 2.6) {
    polyline(c, [[lane.x, y], [lane.x + lane.w, y]], theme.bar, max(1, r));
    return;
  }
  c.fillStyle = aim || struck ? theme.well : theme.paper;
  c.fillRect(lane.x, y - high, lane.w, 2 * high);
  if (struck) {
    c.fillStyle = theme.veil(0.4 * struck);
    c.fillRect(lane.x, y - high, lane.w, 2 * high);
  }
  c.strokeStyle = full && !struck ? theme.rule : theme.soft;
  c.lineWidth = 1;
  c.strokeRect(lane.x, y - high, lane.w, 2 * high);
  if (help) {
    const [a, b, d, e] = [lane.x - 5, y - high - 7 - 0.9 * L.font, lane.x + lane.w + 5, y + high + 5];
    polyline(c, [[a, b], [d, b], [d, e], [a, e], [a, b]], theme.strong, 1.6, [6, 5]);
  }
  if (rule === "shared" && key === "1s") {
    const seen = min(count, max(floor(lane.w / (2.4 * radius)), 1));
    for (let k = 0; k < seen; k++) electron(c, [lane.x + ((k + 0.5) * lane.w) / max(seen, 1), y], radius, k % 2 === 0, theme);
  } else {
    // The newest is still on its way.
    const flying = last && last.what !== "full" && last.key === key && since < arrival(last) ? frame.seat : -1;
    for (let k = 0; k < it.room; k++) {
      const at = seatOf(L, it, k);
      if (k < count && k !== flying) electron(c, at, radius, k < half, theme, full ? 0.66 : 1);
      else if (radius > 2) disc(c, ...at, radius * 0.8, null, theme.rule, 1);
    }
  }
  if (r > 6 && it.clear > 1.1 * L.font + 2) {
    c.font = `${max(11, 0.86 * L.font).toFixed(1)}px ${SANS}`;
    c.fillStyle = full ? theme.soft : theme.strong;
    c.textAlign = "left";
    c.fillText(rule === "shared" && key === "1s" ? `1s: ${count}` : key, lane.x, y - high - 4);
  }
}
const arrival = ({ what }) => (what === "fits" ? 0.16 : 0.62);

/** The electron on its way to its place, back from a full level, or down from one that was too high. */
function flight(c, L, all, { frame: { last, since, seat }, theme, params: { rule } }) {
  const { what, tried, key } = last;
  const [first, to] = [tried, key].map((k) => all.find((it) => it.key === k));
  if (!first || !to || (what !== "full" && since > arrival(last) + 0.5)) return;
  const r = L.long ? min(0.34 * L.tile, 13) : 0.36 * L.seat;
  const above = [first.lane.x + first.lane.w / 2, L.space.y - 4];
  if (what === "full") {
    if (since > 0.75) return;
    const s = since / 0.75;
    const lip = first.y - max(first.r, 3) - r;
    const y = s < 0.35 ? above[1] + (lip - above[1]) * (s / 0.35) ** 2 : lip - (lip - above[1]) * 0.6 * sin(PI * ((s - 0.35) / 0.65));
    return electron(c, [above[0] + (s > 0.35 ? 34 * (s - 0.35) : 0), y], r, true, theme, 1 - clamp((s - 0.7) / 0.3) * 0.9);
  }
  const place = seatOf(L, to, rule === "shared" ? 0 : seat);
  const up = seat < 2 * to.l + 1;
  const mix = (a, b, s) => a.map((v, i) => v + (b[i] - v) * s);
  if (what === "fits") {
    if (since < arrival(last)) electron(c, mix([place[0], above[1]], place, ease(since / arrival(last))), r, up, theme);
    return;
  }
  const stop = [first.lane.x + min(first.lane.w / 2, L.tile), first.y];
  if (since < 0.14) electron(c, mix(above, stop, since / 0.14), r, up, theme);
  else if (since < arrival(last)) electron(c, mix(stop, place, ease((since - 0.3) / 0.32)), r, up, theme);
  if (what === "near" || since < 0.4) return;
  // Light, from half way down, straight out of the atom.
  const s = (since - 0.4) / 0.72;
  const [x, y] = mix(stop, place, 0.5);
  const long = 60;
  const run = x < L.x + L.wide / 2 ? 1 : -1;
  const wave = Array.from({ length: 40 }, (_, i) => [x + run * (s * 260 + (i / 39) * long), y + 7 * sin((i / 39) * 6 * PI) * sin((PI * i) / 39)]);
  polyline(c, wave, theme.veil(1 - 0.8 * clamp(s)), 2.2);
}

/** What has just happened, in a line between the table and the levels, or beside the atom on a narrow screen. */
function speak(c, L, { frame, params, theme, still }) {
  const { say, long, font, space } = L;
  const text = message(frame, params);
  const call = frame.show && !still ? "Press anywhere to play" : "";
  const px = long ? min(1.25 * font, (1.86 * say.w) / max(text.length + call.length, 40)) : min(1.15 * font, 17);
  if (call) {
    c.font = `600 ${px.toFixed(1)}px ${SANS}`;
    c.fillStyle = theme.strong;
    c.textAlign = long ? "right" : "left";
    c.fillText(call, long ? say.x + say.w : say.x, long ? say.y + 1.35 * px : say.y - 0.4 * px);
  }
  c.font = `${px.toFixed(1)}px ${SANS}`;
  c.fillStyle = theme.strong;
  c.textAlign = "left";
  if (long) c.fillText(text, say.x, say.y + 1.35 * px);
  else {
    const lines = wrap(c, text, say.w).slice(0, 5);
    const from = say.y + say.h / 2 - ((lines.length - 1) / 2) * 1.25 * px + 0.35 * px;
    lines.forEach((it, i) => c.fillText(it, say.x, from + i * 1.25 * px));
  }
  if (!frame.over || frame.show) return;
  // The end of a game goes over the levels, large.
  const { z, best, left } = frame;
  const all = z === RULES[params.rule].last;
  const lines = [all ? "The whole table" : `You reached ${name(z)}`, all && params.clock === "race" ? `with ${left.toFixed(1)} s left` : `element ${z} of ${RULES[params.rule].last}${best > z ? `, best ${best}` : ""}`, "Press to play again"];
  c.fillStyle = theme.name === "dark" ? "rgb(0 0 0 / 0.9)" : "rgb(255 255 255 / 0.92)";
  const middle = L.x + L.wide / 2;
  const line = min(0.16 * space.h, 2.6 * font);
  const across = min(L.wide, 15 * line);
  c.fillRect(middle - across / 2, space.y + 0.12 * space.h, across, 4.6 * line);
  c.textAlign = "center";
  lines.forEach((it, i) => {
    c.font = `${i ? 400 : 600} ${(line * (i ? 0.62 : min(1, (1.6 * across) / (line * it.length)))).toFixed(1)}px ${SANS}`;
    c.fillStyle = i === 1 ? theme.ink : theme.strong;
    c.fillText(it, middle, space.y + 0.12 * space.h + (1.45 + 1.2 * i) * line);
  });
  c.textAlign = "left";
}
function wrap(c, text, wide) {
  const lines = [""];
  for (const word of text.split(" ")) {
    const longer = `${lines.at(-1)} ${word}`.trim();
    if (c.measureText(longer).width > wide && lines.at(-1)) lines.push(word);
    else lines[lines.length - 1] = longer;
  }
  return lines;
}

// --- words --------------------------------------------------------------------------------------------------------------------------------
const name = (z) => ELEMENTS[z - 1][1].toLowerCase();
const capital = (text) => text[0].toUpperCase() + text.slice(1);
/** One line on what has just happened. */
function message({ z, last, show, over, started, levels }, { rule, clock: by }) {
  if (show && over) return `The whole table: ${z} elements, each with one electron more.`;
  if (!last) return show ? "An empty atom, with a place for every state." : `Press the lowest level that has room.${by === "race" && !started ? " The clock starts with your first electron." : ""}`;
  const cost = by === "race" && !show ? ` ${TIME.slip} s lost.` : "";
  const { what, key, tried, from } = last;
  if (what === "full") return `${key} is full: ${SHELLS[key].room} states, ${SHELLS[key].room} electrons. No two can share one.${cost}`;
  if (what === "fell") return `Too high: it falls from ${tried} to ${key} and gives off light.${cost}`;
  const it = capital(name(z));
  const seen = z < 103 ? " That is measured." : "";
  if (rule === "shared") return `${it}: nothing keeps an electron out of 1s, so no level ever fills.`;
  if (what === "near") return `${it}: in nature this one goes to ${key}, not ${tried}. The sums here miss that.`;
  if (from) return `${it}: one ${from} electron moves over to ${key} as well.${seen}`;
  if (rule === "real" && z > 2 && SHELLS[key].l !== place(rule, z).l) {
    return SHELLS[key].l ? `${it}: this one goes to ${key}, out of the regular order.${seen}` : `${it}: ${key} still had a place, and this one takes it.`;
  }
  if (closes(rule, z)) return `${it}: the row is full. The next electron has to start a new one.`;
  if (rule === "real" && SHELLS[key].l === 0 && levels.find((o) => o.key === key).count === 1) {
    if (z === 1) return `Hydrogen: one electron, in the lowest state there is.`;
    return z === 3 ? "Lithium: 1s was full, so this one is in 2s, further out." : `${it}: one electron outside a full row, like ${name(z - gapAbove(z))} above it.`;
  }
  const left = SHELLS[key].room - levels.find((o) => o.key === key).count;
  return `${it}: ${left ? `${key} has room for ${left} more.` : `${key} is full.`}`;
}
/** How many elements lie between an alkali metal and the one above it. */
const gapAbove = (z) => ({ 11: 8, 19: 8, 37: 18, 55: 18, 87: 32 })[z];

function story(frame, params) {
  const { z, show, over, best, slips } = frame;
  if (over && !show) return `You reached ${name(z)}, element ${z}, with ${slips} ${slips === 1 ? "slip" : "slips"}.${best > z ? ` Your best is ${best}.` : ""} Press the picture to play again.`;
  return message(frame, params);
}

/** What it takes to pull one electron off, for each element so far. */
function bars(c, { frame: { z }, params: { rule }, theme, w, h }) {
  const base = h - 4;
  polyline(c, [[0, base], [w, base]], theme.rule, 1);
  const wide = w / IONISATION.length;
  IONISATION.forEach((v, i) => {
    const on = i < z && rule === "real";
    c.fillStyle = on ? (closes("real", i + 1) ? theme.strong : theme.bar) : theme.line;
    const tall = on ? (v / 26) * (base - 14) : 1;
    c.fillRect(i * wide + 0.15 * wide, base - tall, 0.7 * wide, tall);
    if (!on || !closes("real", i + 1) || i + 1 > IONISATION.length) return;
    c.fillStyle = theme.ink;
    c.font = `10.5px ${SANS}`;
    c.textAlign = i < 3 ? "left" : "center";
    c.fillText(ELEMENTS[i][0], (i + (i < 3 ? 0 : 0.5)) * wide, base - tall - 4);
  });
}

const it_ = define({
  name: "periodic",
  title: "Build the periodic table",
  tab: "Periodic table",
  shape: "full",
  kind: "games",
  line: "Add electrons, no two in the same state, and the table takes shape by itself.",
  thumb: { from: 0.2, to: 18, seconds: 9, width: 560 },
  params: {
    rule: choice("Electrons", [["real", "Real"], ["alone", "No repulsion"], ["shared", "No exclusion"]], "real"),
    clock: choice("Time", [["race", "60 seconds"], ["calm", "No clock"]], "race"),
  },
  modes: "rule",
  clock: { unit: "s", step: 0.5, most: 0.1, pace: () => 1 },
  still: 12.5,
  heavy: true, // a new element is a new atom to work out
  simulate: (params) => new Periodic(params),
  readings: ({ z, left, slips, best }) => ({ elements: z, left, slips, best }),
  again: { label: "New game", act: "begin", play: true },
  pictures: {
    stage: canvas(draw, {
      hand,
      label: "Above, the periodic table so far. Below, the levels that electrons can be in, higher up where they are held less tightly, with a place for each state. Press a level to let an electron go there. With the keyboard, S, P, D and F choose the lowest level of that kind with room, arrow keys choose any level, and Enter lets go.",
    }),
    chart: canvas(bars, { label: "The energy that it takes to pull one electron off each element so far. It peaks where a row of the table ends" }),
  },
  words: [
    "Each electron needs a state of its own. Press the lowest level that has room, and the atom becomes the next element. A full level turns the electron away. From a level that is too high it falls, and gives off light.",
    STORY,
    "The rows and blocks of the table are the levels filling up: 2 states in s, 6 in p, 10 in d and 14 in f. With the buttons along the top you can switch off what makes it so, and see what is left.",
  ],
  tell: (frame, params) => {
    const { z, config, best, size: across, show } = frame;
    const { rule } = params;
    const energy = rule === "real" ? IONISATION[z - 1] : null;
    return {
      story: story(frame, params),
      figure: [String(z), z === 1 ? "element" : "elements"],
      key: "Columns: the energy that takes one electron away, as measured, up to hassium. It is highest where a row ends and lowest where the next begins.",
      rows: [
        ["Electrons", z ? (rule === "shared" ? `1s, ${z} times` : written(rule, z, config)) : "–"],
        ["To pull one off", energy ? `${energy.toFixed(2)} eV` : "–"],
        ["Half of the newest lies within", z ? `${across.toPrecision(2)} Å` : "–"],
        ["Your best", show && !best ? "–" : String(best)],
      ],
    };
  },
  notes: [
    ["What comes from quantum mechanics alone", "An electron in an atom has a shape and a spin. There is 1 shape of kind s, 3 of p, 5 of d and 7 of f, and each comes with 2 spins: 2, 6, 10 and 14 states. No two electrons can be in the same one. That is Pauli's exclusion principle, and the widths of the table's blocks follow from it."],
    ["What needs the other electrons", "In hydrogen 2s and 2p have the same energy, and so have 3s, 3p and 3d. With no repulsion between electrons every atom would be like that, and rows would be 2, 8, 18 and 32 long: try it, and fill the levels of a row in any order you like. In a real atom the inner electrons hide part of the nucleus. An s electron spends some time inside them, close to the nucleus, so it is held more tightly. That is why 4s fills before 3d, and why the real rows are 2, 8, 8, 18, 18, 32 and 32 long."],
    ["How the levels are worked out", "For each new element, the electrons that are already there are worked out together with the field that they make, and the picture shows how tightly that field would hold one more. Exchange is taken as in an even gas of electrons. No number is fitted, and relativity is left out. The lowest level with room is then the right one for 109 of the 118 elements. It is wrong for Mn, Tc, La, Gd, Ra, Ac, Th, Cm and Lr."],
    ["What is measured", "Which levels the atoms really fill is taken from the list of ground states of the National Institute of Standards and Technology (doi:10.18434/T42P4C), and the table always goes by that. Where the sums say otherwise, the game lets you go by either. A dot marks the 20 elements that do not follow the regular order, such as chromium and copper, where a 4s electron moves over to 3d. For the heaviest atoms the list rests on calculation, and it ends at hassium. The ten elements after that are given the regular order here."],
    ["What the picture shows", "Heights are energies, on a scale that is squeezed more and more towards the bottom. Without repulsion they are divided by Z². The two round pictures have the same scale, which is squeezed too: twice as far from the middle is four times the distance, and the edge is at 4.8 Å. On the left is the whole atom, and on the right the shape of the newest electron, with one colour for each sign of its wave. A level takes spins that point up first, one for each shape. Real atoms do that too (Hund's rule), but the sums here cannot tell."],
    ["If electrons could share a state", "Then every electron would drop to 1s, as helium-4 atoms can all drop to the lowest state of a trap. There would be no rows and no columns, and no chemistry like ours. Heavier atoms would even be smaller: watch the atom shrink. The room that matter takes up is owed to the exclusion principle."],
    ["Where things go in the table", "This is the long form, which has the f block in its place. Lutetium stands under yttrium, as some tables have it, because it is the 1st of its row's d block by count. By the same count helium would stand over beryllium. It is put at the other end, with the elements whose row is full."],
  ],
});
return { default: it_, TIME, BLOCKS, place, closes, Periodic, depth, lay, shelves, under, written, message };
})();

// demos/reference-frames.js
const m_demos_reference_frames_js = (() => {
// Two particles and a laboratory, described from the lab, then from one particle, then from the other. The state is only relabelled.

const qm = m_js_qmkit_js;
const { css, phaseColour } = m_demos_kit_colour_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { SANS, disc, pixels, polyline } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;

const GRID = { n: 160, length: 20 }; // of the state itself, on which every number is worked out
const VIEW = 6; // half the width of the pictures
const APART = 2.4; // from A to B where they keep together, and from the lab to B
const SAMPLES = 3000; // measurements of the distance made in each frame
const BINS = 60;

/** The lumps of the state as the lab gives it: where A and B are, and with what amplitude. */
function lumps({ state, separation, phase }) {
  const [half, turn] = [separation / 2, (phase * Math.PI) / 180];
  const other = [Math.cos(turn), Math.sin(turn)];
  if (state === "split") return [{ a: -half, b: APART, z: [1, 0] }, { a: half, b: APART, z: other }];
  if (state === "together") return [{ a: -half, b: APART - half, z: [1, 0] }, { a: half, b: APART + half, z: other }];
  return [-half, half].flatMap((a, i) => [-0.3, 0.9].map((d) => ({ a, b: APART + d, z: i ? other : [1, 0] })));
}
/** Where a point of the lab's plane (x_A, x_B) goes, a share s of the way through the jump that takes it to (x_B − x_A, −x_A). */
function carry([a, b], s) {
  // The jump is a third of a turn in skewed axes: three of them make a whole one. So a share of it is a share of that turn.
  const angle = (2 * Math.PI * s) / 3;
  const [c, k] = [Math.cos(angle), Math.sin(angle) / (Math.sqrt(3) / 2)];
  return [c * a + k * (-a + b + a / 2), c * b + k * (-a + b / 2)];
}
/** Rests at each frame, and moves between them. */
const eased = (t) => {
  const whole = Math.floor(t);
  const s = Math.min(Math.max((t - whole - 0.45) / 0.55, 0), 1);
  return whole + s * s * (3 - 2 * s);
};

class Frames {
  t = 0;
  end = 3;
  constructor(params, { random = Math.random } = {}) {
    const { n, length } = GRID;
    this.grid = qm.Grid.periodic({ n, length });
    this.sharp = [params.sharp, params.wide];
    this.lumps = lumps(params);
    const g2 = qm.Grid2D.periodic({ n, length });
    const psi = { re: new Float64Array(n * n), im: new Float64Array(n * n) };
    for (const { a, b, z } of this.lumps) {
      const p = g2.product(qm.packets.freeGaussian({ sigma0: this.sharp[0], x0: a }).psi(this.grid.x), qm.packets.freeGaussian({ sigma0: this.sharp[1], x0: b }).psi(this.grid.x));
      for (let q = 0; q < n * n; q++) {
        psi.re[q] += z[0] * p.re[q];
        psi.im[q] += z[1] * p.re[q];
      }
    }
    // From the lab, from A, from B. Each is the library's change of frame applied to the one before.
    this.states = [g2.normalize(psi)];
    for (let i = 0; i < 2; i++) this.states.push(qm.frames.change(this.states[i]));
    this.terms = this.states.map((s) => 1 / qm.frames.purity(s));
    this.size = 1 / Math.sqrt(this.lumps.reduce((s, { z }) => s + z[0] ** 2 + z[1] ** 2, 0));
    // How far B is from A, measured over and over by the lab, and as often by A for itself.
    this.distance = [0, 1].map((i) => this.#measure(this.states[i], i ? (b) => b : (a, b) => b - a, random));
    const exact = new Float64Array(n);
    const [re, im] = [this.states[0].re, this.states[0].im];
    for (let i = 0, q = 0; i < n; i++) for (let j = 0; j < n; j++, q++) exact[(j - i + n / 2 + n) % n] += (re[q] ** 2 + im[q] ** 2) * g2.dA;
    this.exact = exact;
  }
  #measure({ re, im }, distance, random) {
    const { n } = GRID;
    const sums = new Float64Array(n * n);
    let total = 0;
    for (let q = 0; q < n * n; q++) sums[q] = total += re[q] ** 2 + im[q] ** 2;
    const bins = new Array(BINS).fill(0);
    let [mean, square] = [0, 0];
    for (let k = 0; k < SAMPLES; k++) {
      const u = random() * total;
      let [lo, hi] = [0, n * n - 1];
      while (lo < hi) {
        const mid = (lo + hi) >> 1;
        if (sums[mid] < u) lo = mid + 1;
        else hi = mid;
      }
      const at = distance(this.grid.x[Math.floor(lo / n)], this.grid.x[lo % n]) + (random() - 0.5) * this.grid.dx;
      mean += at / SAMPLES;
      square += (at * at) / SAMPLES;
      const bin = Math.floor(((at + VIEW) / (2 * VIEW)) * BINS);
      if (bin >= 0 && bin < BINS) bins[bin]++;
    }
    return { bins, mean, spread: Math.sqrt(square - mean * mean) };
  }
  seek(t) {
    this.t = Math.min(Math.max(t, 0), this.end);
  }
  advance(by) {
    this.seek(this.t + by);
  }
  frame() {
    const s = eased(this.t);
    const { lumps, sharp, size, terms, distance, exact, grid } = this;
    return { s, at: Math.round(s) % 3, resting: Math.abs(s - Math.round(s)) < 1e-9, lumps, sharp, size, terms, distance, exact: { x: grid.x, dx: grid.dx, p: exact } };
  }
}

const WHO = ["the lab", "A", "B"];
const AXES = [["A", "B"], ["B", "lab"], ["lab", "A"]];
const metres = (v) => v.toFixed(2).replace("-", "−");

const it_ = define({
  name: "reference-frames",
  title: "Reference frames",
  line: "Seen from a particle in two places, the lab is what is in two places.",
  thumb: { from: 0, to: 3, seconds: 8, fade: 0, width: 520 },
  params: {
    state: choice("The state, as the lab puts it", [["split", "A in two places"], ["together", "A and B two places, together"], ["both", "Each in two places"]], "split"),
    separation: range("Between the two places", [1, 4, 0.1], 3, { text: (v) => v.toFixed(1) }),
    phase: range("Phase between them", [0, 360, 5], 120, { text: (v) => `${Math.round(v)}°` }),
    sharp: range("Spread of A round each place", [0.12, 0.5, 0.01], 0.13, { text: (v) => v.toFixed(2) }),
    wide: range("Spread of B round each place", [0.12, 0.5, 0.01], 0.3, { text: (v) => v.toFixed(2) }),
  },
  clock: { unit: "jumps", end: 3, rest: 0, pace: () => 0.3 },
  still: 1.2,
  scrub: { label: "Jump: lab, A, B, lab", step: 0.01, text: (t) => `${WHO[Math.round(eased(t)) % 3]}'s view` },
  simulate: (p, { random }) => new Frames(p, { random }),
  readings: ({ at, terms, distance }) => ({ frame: at, schmidtLab: terms[0], schmidtA: terms[1], schmidtB: terms[2], distanceLab: distance[0].mean, distanceA: distance[1].mean }),

  pictures: {
    stage: canvas(draw, { label: "On the left the joint wavefunction of the two bodies being described. On the right the same three bodies on a line, seen from the lab, from A and from B." }),
    chart: canvas(chart, { label: "Distance from A to B, measured in the lab and measured by A" }),
  },

  words: [STORY, "Only distances between bodies mean anything here, so A may call itself the origin just as well as the lab may. If A is in two places for the lab, then the lab is in two places for A."],
  tell: ({ at, resting, terms, distance, s }, p) => {
    const near = Math.round(s) % 3;
    const k = terms[near];
    const story = {
      split: [
        "The lab finds A in two places at once and B in one. A and B share nothing: the state is one thing for A times another for B.",
        "A is at 0 by its own account, so it is the rest of the world that is in two places. B and the lab moved together, so A finds the two of them entangled.",
        "B finds the lab in one place and A in two. What entangles them now is B's own spread: wherever B really is, the lab and A shift together. Make B sharper and A less sharp, and it fades.",
      ],
      together: [
        "The lab finds A and B in two places, always the same distance apart: entangled.",
        "A finds B in one place, at a fixed distance. Only the lab is in two places, and the entanglement is gone.",
        "B finds A in one place too, and the lab in two. B's own spread shifts them both alike, and that is the entanglement left.",
      ],
      both: [
        "The lab finds A in two places and B in two, each for itself. There are four combinations and no entanglement.",
        "A sees B at up to four distances, each tied to where the lab is. So B and the lab are entangled.",
        "B sees the same from its side: the lab and A are entangled.",
      ],
    }[p.state][near];
    return {
      story,
      figure: [k.toFixed(2), `terms in the entangled state from ${WHO[near]}${near ? "'s side" : ""}, and 1 means none`],
      key: "Distance from A to B. Bars: 3,000 measurements by the lab. Dots: 3,000 by A. Line: the state, which gives one curve for both.",
      rows: [
        ["Entangled terms, seen by the lab, A and B", terms.map((v) => v.toFixed(2)).join(", ")],
        ["Mean distance A to B, by the lab", `${metres(distance[0].mean)} ± ${metres(distance[0].spread / Math.sqrt(SAMPLES))}`],
        ["Mean distance A to B, by A", `${metres(distance[1].mean)} ± ${metres(distance[1].spread / Math.sqrt(SAMPLES))}`],
      ],
    };
  },
  notes: [
    ["The jump", "From the lab to A, the state ψ(x_A, x_B) becomes ψ(−q_lab, q_B − q_lab), where q is a position as A gives it. This is the transformation of Giacomini, Castro-Ruiz and Brukner, Nature Communications 10, 494 (2019), and it keeps every probability. Three jumps lead back to the start. The slide in between is only there for the eye to follow."],
    ["What it assumes", "Only distances matter, along one line and at one moment. Each body can carry a frame without taking up space, and only position is handed over: no velocity, no turning, no clocks. The lab is treated as a quantum body like the others."],
    ["Entangled terms", "This is one over the purity of either body, which counts the products needed to write the state. Entanglement is a statement about a split into two parts, and the lab splits the world into A and B, while A splits it into B and the lab. A frame that is itself a little spread out passes its spread on to all it sees, so the counts are not whole numbers."],
  ],
});

function draw(c, { frame, params, w, h, theme, keep, still, room }) {
  const small = w < 620;
  const stacked = w < 1.2 * h;
  const bottom = h - 30 - room;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const side = stacked ? Math.min((bottom - 30) * 0.56, w - 2 * gutter - 40) : Math.min(bottom - 30, (w - 2 * gutter) * 0.44);
  const map = { x: stacked ? (w - side) / 2 + 10 : gutter + 26, y: 28, size: side };
  const line = stacked ? { x: gutter, y: map.y + side + 40, w: w - 2 * gutter, h: bottom - map.y - side - 40 } : { x: map.x + side + (small ? 24 : 56), y: 28, w: 0, h: bottom - 28 };
  if (!stacked) line.w = w - gutter - line.x;

  // The joint state on a plane, carried along by the jump. Its lumps are known in closed form, so it is worked out point by point.
  const { lumps, sharp, size, s } = frame;
  const cells = still ? 260 : 150;
  const [sa, sb] = [1 / (4 * sharp[0] ** 2), 1 / (4 * sharp[1] ** 2)];
  // Which lab point a pixel shows: the jump undone, which is linear.
  const [ex, ey] = [carry([1, 0], -s), carry([0, 1], -s)];
  const light = theme.name === "light";
  pixels(c, {
    width: cells, height: cells, at: [map.x, map.y, side, side], keep,
    fill: (out) => {
      for (let j = 0, q = 0; j < cells; j++) {
        const v = VIEW * (1 - (2 * j + 1) / cells);
        for (let i = 0; i < cells; i++, q += 4) {
          const u = VIEW * ((2 * i + 1) / cells - 1);
          const [a, b] = [u * ex[0] + v * ey[0], u * ex[1] + v * ey[1]];
          let [re, im] = [0, 0];
          for (const l of lumps) {
            const g = Math.exp(-sa * (a - l.a) ** 2 - sb * (b - l.b) ** 2);
            re += l.z[0] * g;
            im += l.z[1] * g;
          }
          const glow = Math.min(1.5 * Math.hypot(re, im), 1);
          const rgb = glow > 0.004 ? phaseColour(re, im) : [0, 0, 0];
          for (let k = 0; k < 3; k++) {
            const lit = light ? 1 - glow * (1 - rgb[k] * 0.8) : rgb[k] * glow;
            out[q + k] = 255 * (lit <= 0.0031308 ? 12.92 * lit : 1.055 * Math.min(lit, 1) ** (1 / 2.4) - 0.055);
          }
          out[q + 3] = 255;
        }
      }
    },
  });
  const px = (u) => map.x + ((u + VIEW) / (2 * VIEW)) * side;
  const py = (v) => map.y + ((VIEW - v) / (2 * VIEW)) * side;
  polyline(c, [[px(0), map.y], [px(0), map.y + side]], theme.rule, 1);
  polyline(c, [[map.x, py(0)], [map.x + side, py(0)]], theme.rule, 1);
  polyline(c, [[map.x, map.y], [map.x + side, map.y], [map.x + side, map.y + side], [map.x, map.y + side], [map.x, map.y]], theme.line, 1);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  const near = Math.round(s) % 3;
  c.textAlign = "left";
  c.fillText(`Joint state, from ${WHO[near]}${near ? "'s side" : ""}`, map.x, map.y - 10);
  if (frame.resting) {
    c.textAlign = "right";
    c.fillText(`where ${AXES[near][0] === "lab" ? "the lab" : AXES[near][0]} is →`, map.x + side, map.y + side + 16);
    c.save();
    c.translate(map.x - 8, map.y);
    c.rotate(-Math.PI / 2);
    c.fillText(`where ${AXES[near][1] === "lab" ? "the lab" : AXES[near][1]} is →`, 0, 0);
    c.restore();
  }

  // The three bodies on a line, once for each way they can be. Whoever is looking stands at 0.
  const x = (v) => line.x + line.w / 2 + (v / VIEW) * (line.w / 2);
  const ways = lumps.map(({ a, b, z }) => {
    const bodies = [0, a, b];
    const share = s - Math.floor(s);
    const [from, to] = [bodies[Math.floor(s) % 3], bodies[(Math.floor(s) + 1) % 3]];
    const origin = from + (to - from) * share;
    return { z, places: bodies.map((v) => v - origin) };
  });
  const rows = ways.length;
  const strip = Math.min((line.h - 8) / (rows + 1.2), 86);
  const first = line.y + (line.h - strip * (rows + 1)) / 2 + strip * 0.5;
  polyline(c, [[x(0), first - strip * 0.45], [x(0), first + strip * (rows + 0.35)]], theme.rule, 1, [4, 4]);
  const names = ["lab", "A", "B"];
  const token = (at, y, k, alpha, edge) => {
    const r = small ? 10 : 14;
    c.globalAlpha = alpha;
    if (k === 0) {
      c.fillStyle = theme.well;
      c.fillRect(at - r * 1.35, y - r * 0.85, 2.7 * r, 1.7 * r);
      polyline(c, [[at - r * 1.35, y - r * 0.85], [at + r * 1.35, y - r * 0.85], [at + r * 1.35, y + r * 0.85], [at - r * 1.35, y + r * 0.85], [at - r * 1.35, y - r * 0.85]], edge, 2);
    } else disc(c, at, y, r, k === 1 ? theme.strong : theme.paper, edge, 2);
    c.font = `600 ${small ? 11 : 13}px ${SANS}`;
    c.textAlign = "center";
    c.textBaseline = "middle";
    c.fillStyle = k === 1 ? theme.paper : theme.strong;
    c.fillText(names[k], at, y + 0.5);
    c.globalAlpha = 1;
  };
  ways.forEach(({ z, places }, i) => {
    const y = first + i * strip;
    polyline(c, [[line.x, y], [line.x + line.w, y]], css(phaseColour(...z), light ? 0.7 : 1), 2);
    [...places.keys()].sort((p, q) => (p === near) - (q === near)).forEach((k) => token(x(places[k]), y, k, 1, theme.strong));
    if (i) {
      c.font = `13px ${SANS}`;
      c.textBaseline = "middle";
      c.textAlign = "left";
      c.fillStyle = theme.soft;
      c.fillText("and", line.x, y - strip / 2);
    }
  });
  // All of it at once: one place is solid, and two places are two ghosts.
  const y = first + rows * strip;
  polyline(c, [[line.x, y], [line.x + line.w, y]], theme.rule, 1.5);
  for (const k of [0, 1, 2]) {
    const seen = [];
    for (const { places } of ways) {
      const found = seen.find((it) => Math.abs(it.at - places[k]) < 0.05);
      if (found) found.share += 1 / rows;
      else seen.push({ at: places[k], share: 1 / rows });
    }
    for (const { at, share } of seen) token(x(at), y, k, share > 0.99 ? 1 : 0.45, theme.strong);
  }
  c.font = `13px ${SANS}`;
  c.textBaseline = "alphabetic";
  c.textAlign = "left";
  c.fillStyle = theme.soft;
  c.fillText(rows === 2 ? "Both at once" : "All at once", line.x, y - strip * 0.36);
  c.fillText(`The ${rows === 2 ? "two" : "four"} parts, seen from ${WHO[near]}`, line.x, line.y - 10);
}

function chart(c, { frame, w, h, theme }) {
  const [lab, own] = frame.distance;
  const { x, dx, p } = frame.exact;
  const each = (2 * VIEW) / BINS;
  const curve = Array.from(x, (v, i) => [v, (p[i] / dx) * each * SAMPLES]).filter(([v]) => Math.abs(v) <= VIEW);
  const top = Math.max(...lab.bins, ...own.bins, ...curve.map((q) => q[1])) * 1.06;
  const [px, py] = [(v) => ((v + VIEW) / (2 * VIEW)) * w, (v) => h - 2 - (v / top) * (h - 8)];
  c.fillStyle = theme.bar;
  lab.bins.forEach((n, i) => c.fillRect((i * w) / BINS + 0.5, py(n), w / BINS - 1, h - 2 - py(n)));
  polyline(c, curve.map(([v, n]) => [px(v), py(n)]), theme.strong, 1.5);
  own.bins.forEach((n, i) => n && disc(c, ((i + 0.5) * w) / BINS, py(n), 2.5, theme.paper, theme.strong, 1.5));
  polyline(c, [[0, h - 2], [w, h - 2]], theme.rule, 1);
}
return { default: it_, BINS, lumps, carry, eased, Frames };
})();

// demos/sculptor.js
const m_demos_sculptor_js = (() => {
// The orbital sculptor: eight states of hydrogen, each on a slider, added up into one glowing cloud that turns and, where its states
// have different energies, moves.

const { STORY, define, range } = m_demos_kit_define_js;
const { disc, pixels, polyline, signed } = m_demos_kit_draw_js;
const { canvas, cloud } = m_demos_kit_pictures_js;
const { paint } = m_demos_kit_plain_js;
const { places } = m_demos_kit_volume_js;
const { atomicUnits } = m_demos_sim_js;
const qm = m_js_qmkit_js;

const units = atomicUnits();
const { abs, cos, hypot, max, min, round, sin, sqrt, PI } = Math;
/** What there is to mix, as [n, l, m]. */
const CLAY = { s2: [2, 0, 0], p0: [2, 1, 0], pp: [2, 1, 1], pm: [2, 1, -1], d0: [3, 2, 0], d2: [3, 2, 2], f0: [4, 3, 0], f3: [4, 3, 3] };
const NAMES = { s2: "2s", p0: "2p₀", pp: "2p₊₁", pm: "2p₋₁", d0: "3d₀", d2: "3d₊₂", f0: "4f₀", f3: "4f₊₃" };
const KEYS = Object.keys(CLAY);
const REACH = { 2: 14, 3: 26, 4: 41 }; // what of the atom shows, in Bohr radii, by the highest level in use
const N = 56; // values along each side of the block

const whole = (p) => KEYS.reduce((s, k) => s + p[k] * p[k], 0);
/** The amplitudes, all together worth 1. */
const amplitudes = (p) => Object.fromEntries(KEYS.map((k) => [k, p[k] / (sqrt(whole(p)) || 1)]));

/** Hydrogen states sampled on the block's places, kept for as long as the block spans the same. */
class Samples {
  #kept = new Map();
  constructor(reach) {
    this.reach = reach;
    const at = places(N).map((v) => v * reach);
    const size = N ** 3;
    [this.x, this.y, this.z] = [0, 1, 2].map((axis) => Float64Array.from({ length: size }, (_, q) => at[Math.floor(q / N ** axis) % N]));
  }
  of(key) {
    if (!this.#kept.has(key)) this.#kept.set(key, qm.hydrogen().psi(CLAY[key], this.x, this.y, this.z));
    return this.#kept.get(key);
  }
}

/** The mixture with its clock, in femtoseconds. */
class Sculpture {
  t = 0;
  constructor(params) {
    this.set(params);
  }
  set(params) {
    const c = (this.c = amplitudes(params));
    const used = (this.used = KEYS.filter((k) => c[k]));
    const h = qm.hydrogen();
    const levels = [...new Set(used.map((k) => CLAY[k][0]))].sort();
    const reach = REACH[levels.at(-1) ?? 2];
    if (this.samples?.reach !== reach) this.samples = new Samples(reach);
    this.levels = levels.map((n) => {
      const [re, im] = [new Float32Array(N ** 3), new Float32Array(N ** 3)];
      for (const k of used.filter((it) => CLAY[it][0] === n)) {
        const psi = this.samples.of(k);
        for (let q = 0; q < re.length; q++) {
          re[q] += c[k] * psi.re[q];
          im[q] += c[k] * psi.im[q];
        }
      }
      return { n, energy: h.energy(n), share: used.reduce((s, k) => s + (CLAY[k][0] === n ? c[k] ** 2 : 0), 0), re, im };
    });
    // Brightness is counted from the density where the electron is likeliest to be, as for a single state.
    const { x, y, z } = this.samples;
    let best = 0;
    for (let q = 0; q < N ** 3; q++) best = max(best, this.levels.reduce((s, { re, im }) => s + re[q] ** 2 + im[q] ** 2, 0) * (x[q] ** 2 + y[q] ** 2 + z[q] ** 2));
    this.scale = (sqrt(best) * 1.9) / (0.42 * reach) || 1;
    // The mean place: 2 Re Σ c₁c₂⟨1|r|2⟩ e^{i(E₁ − E₂)t} over pairs.
    this.pairs = used.flatMap((a, i) => used.slice(i + 1).map((b) => ({
      gap: (h.energy(CLAY[a][0]) - h.energy(CLAY[b][0])) / units.time, r: h.positionMatrix(CLAY[a], CLAY[b]).map((v) => ({ re: 2 * c[a] * c[b] * v.re, im: 2 * c[a] * c[b] * v.im })),
    })));
    const gaps = levels.slice(1).map((n, i) => (h.energy(n) - h.energy(levels[i])) / units.time);
    this.beat = gaps.length ? (2 * PI) / min(...gaps) : null; // the slowest beat between neighbouring levels, in fs
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  mean(t) {
    return [0, 1, 2].map((axis) => this.pairs.reduce((s, { gap, r }) => s + r[axis].re * cos(gap * t) - r[axis].im * sin(gap * t), 0));
  }
  /** ψ now, over the phase of its lowest level, in units of `scale`. */
  block() {
    const out = new Float32Array(2 * N ** 3);
    const { levels, scale, t } = this;
    for (const { energy, re, im } of levels) {
      const a = ((levels[0].energy - energy) * t) / units.time;
      const [c, s] = [cos(a) / scale, sin(a) / scale];
      for (let q = 0; q < re.length; q++) {
        out[2 * q] += re[q] * c - im[q] * s;
        out[2 * q + 1] += re[q] * s + im[q] * c;
      }
    }
    return out;
  }
  frame() {
    const { levels, beat, used, c, samples: { reach }, t } = this;
    const block = this.block();
    const steps = 120;
    return {
      block, n: N, reach, beat, used: used.length, mean: this.mean(t), turn: used.reduce((s, k) => s + c[k] ** 2 * CLAY[k][2], 0),
      levels: levels.map(({ n, energy, share }) => ({ n, share, energy: energy * units.energy })),
      swing: beat ? Array.from({ length: steps + 1 }, (_, i) => this.mean(t + ((i / steps) - 0.5) * 2 * beat)) : [], spare: [block],
    };
  }
}

/** The density below which nothing shows. */
const thin = (p) => (0.6 * p.cut) / 100;

/** Without WebGL 2: the plane y = 0, with x across and z up. */
function slice(c, { frame: { block, n }, params, look, keep }, [width, height]) {
  const size = 160;
  const side = min(width, height) * 0.96;
  const row = floorOf(n);
  const at = Array.from({ length: size }, (_, i) => {
    const v = (2 * i + 1) / size - 1;
    const u = (0.5 + 0.5 * Math.sign(v) * Math.cbrt(v * v)) * (n - 1);
    return [min(Math.floor(u), n - 2), u - Math.floor(u)];
  });
  const value = (i, k, part) => 0.5 * (block[2 * ((k * n + row) * n + i) + part] + block[2 * ((k * n + row + 1) * n + i) + part]);
  const plane = new Float32Array(2 * size * size);
  for (let j = 0, q = 0; j < size; j++) {
    const [k, b] = at[size - 1 - j];
    for (let i = 0; i < size; i++) {
      const [l, a] = at[i];
      for (let part = 0; part < 2; part++, q++) {
        plane[q] = (1 - b) * ((1 - a) * value(l, k, part) + a * value(l + 1, k, part)) + b * ((1 - a) * value(l, k + 1, part) + a * value(l + 1, k + 1, part));
      }
      const density = plane[q - 2] ** 2 + plane[q - 1] ** 2;
      const left = density ? sqrt(max(1 - thin(params) / density, 0)) : 0;
      plane[q - 2] *= left;
      plane[q - 1] *= left;
    }
  }
  pixels(c, { width: size, height: size, at: [(width - side) / 2, (height - side) / 2, side, side], keep, fill: (out) => paint(plane, out, { gain: 3.2, size: (v) => v, look }) });
  return [{ text: "z", at: [0.5, 0.035] }];
}
const floorOf = (n) => n / 2 - 1; // the two rows either side of y = 0

function chart(c, { frame: { swing, beat, mean }, theme, w, h }) {
  polyline(c, [[0, h / 2], [w, h / 2]], theme.rule, 1);
  if (!beat) return;
  const top = max(...swing.flat().map(abs), 1e-3) * 1.1;
  const y = (v) => h / 2 - (v / top) * (h / 2 - 3);
  const curve = (axis) => swing.map((r, i) => [(i / (swing.length - 1)) * w, y(r[axis])]);
  polyline(c, curve(0), theme.soft, 2, [5, 5]);
  polyline(c, curve(2), theme.strong, 2);
  polyline(c, [[w / 2, 0], [w / 2, h]], theme.veil(0.45), 1);
  disc(c, w / 2, y(mean[0]), 4.5, theme.soft);
  disc(c, w / 2, y(mean[2]), 4.5, theme.strong);
}

const much = (key) => range(NAMES[key], [-100, 100, 5], { pp: 25, d2: 65, f3: 80 }[key] ?? 0, {
  text: (v, p) => (v ? `${round((100 * v * v) / whole(p))}%${v < 0 ? ", turned over" : ""}` : "none"),
});
const mix = (some) => ({ ...Object.fromEntries(KEYS.map((k) => [k, 0])), ...some });
const it_ = define({
  name: "sculptor",
  title: "Orbital sculptor",
  shape: "tall",
  kind: "games",
  line: "Mix eight states of hydrogen into one glowing cloud, and watch it move.",
  thumb: { from: 0, to: 8.8, seconds: 7 },
  params: {
    ...Object.fromEntries(KEYS.map((k) => [k, much(k)])),
    cut: range("Leave out what is thin", [0, 60, 2], 20, { text: (v) => (v ? `below ${v}%` : "nothing"), look: true }),
  },
  clock: { unit: "fs", step: 0.25, pace: (p, run) => (run.beat ? run.beat / 7 : 0) },
  still: 1,
  heavy: true,
  simulate: (params) => new Sculpture(params),
  readings: ({ beat, turn, mean, levels }) => ({ beat, turn, x: mean[0], y: mean[1], z: mean[2], energy: levels.reduce((s, l) => s + l.share * l.energy, 0) }),
  again: { label: "Straighten the view", straighten: true },
  presets: {
    Planet: mix({ pp: 25, d2: 65, f3: 80 }),
    Fountain: mix({ p0: 70, d0: 70, f0: 70 }),
    "Pointed drop": mix({ s2: 70, p0: 70 }),
    "Lying dumb-bell": mix({ pp: -70, pm: 70 }),
    Propeller: mix({ d2: 80, pm: 60 }),
    "Start from nothing": mix({}),
  },
  pictures: {
    stage: cloud(({ frame, params }) => ({
      block: frame.block, n: frame.n, cut: thin(params), gain: 20 + 1.2 * params.cut, pins: [{ text: "z", at: [0, 0, 0.78] }],
    }), slice, {
      block: true,
      home: () => ({ yaw: 0.45, pitch: 0.75 }),
      spin: 0.1,
      label: "The electron of a hydrogen atom as a glowing cloud, coloured by phase. Drag it, or use the arrow keys, to turn it.",
      flatLabel: "A slice through a hydrogen atom, with the electron's wavefunction coloured by phase.",
      flatNotice: "No WebGL 2 in this browser, so this is a slice through the nucleus, with x across and z up.",
    }),
    chart: canvas(chart, { label: "The electron's mean position along z and x, a slow beat before and after now" }),
  },
  words: [
    "Each slider adds one state of hydrogen to the cloud. To the left of the middle it adds the same state turned over, with the opposite sign. Where two states agree the cloud grows, and where they disagree it goes dark.",
    STORY,
    "Drag the cloud to turn it.",
  ],
  tell: ({ used, levels, beat, turn, mean, reach }) => {
    const off = hypot(...mean);
    return {
      story: !used
        ? "There is nothing in the mixture. Move a slider."
        : !beat
          ? used === 1 ? "One state alone stands still. Only its phase turns, all of it together, and that is taken out here." : "All of these states have the same energy, so the shape you made stands still. This is how atoms bend their clouds to make bonds."
          : "States of different energy turn their phases at different rates. Where they agree keeps shifting, and so the cloud moves.",
      figure: beat ? [beat.toFixed(2), "femtoseconds for the slowest beat"] : ["still", used ? "one energy, so nothing beats" : "nothing here yet"],
      key: "The electron's mean position, with now in the middle. Line: along z. Dashed: along x.",
      rows: [
        ["Mean energy", used ? `−${abs(levels.reduce((s, l) => s + l.share * l.energy, 0)).toFixed(2)} eV` : "–"],
        ["Levels in the mixture", used ? levels.map((l) => `n = ${l.n}: ${round(100 * l.share)}%`).join(", ") : "–"],
        ["Turning about z", used ? `${signed(abs(turn) < 5e-3 ? 0 : turn, 2)} ħ on average` : "–"],
        ["Mean distance off centre", used ? `${off.toFixed(2)} a₀` : "–"],
        ["Width of the cloud shown", `${2 * reach} a₀, or ${(2 * reach * units.length).toFixed(1)} nm`],
      ],
    };
  },
  notes: [
    ["The states", "Exact states of an electron round a fixed nucleus, without spin or relativity. The first number is the level, the letter the shape, and the small number m the turns of phase round z. Together the shares always make 100%."],
    ["The picture", "Brightness follows |ψ|², counted from its value where the electron is likeliest to be. The cloud is sampled on 56 × 56 × 56 points that crowd towards the nucleus, so the finest detail right at the centre is smoothed."],
    ["Time", "The slowest beat between two neighbouring levels is slowed down to seven seconds. The phase of the lowest level is taken out, so what you see turn is only what turns against it."],
    ["The planet", "The states 2p₊₁, 3d₊₂ and 4f₊₃ are the ones closest to a circular orbit. Added up, they make a lump that goes round the nucleus, which is as near as quantum mechanics comes to Bohr's picture with so few states."],
  ],
});
return { default: it_, CLAY, N, amplitudes, Sculpture };
})();

// demos/shor.js
const m_demos_shor_js = (() => {
// Shor's algorithm on small numbers, one run after another. The powers of a number repeat, and the comb of places where one value turns
// up is a grating: tooth by tooth its interference sharpens into peaks, and where the reading falls gives the period and the factors.

const qm = m_js_qmkit_js;
const { phaseColour } = m_demos_kit_colour_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { SANS, SERIF, count, disc, percent, pixels, polyline } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;

const NUMBERS = [15, 21, 35, 55, 91];
const PACE = 0.105; // runs a second
/** The parts of a run, as shares of it: powers appear, one value is found, the peaks form, the reading falls, and what follows from it. */
const PARTS = { powers: 0.13, value: 0.2, peaks: 0.66, read: 0.72, period: 0.79, factors: 0.86 };
const ROWS = 150;
const KEPT = 300; // readings remembered for one base

const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const numberOf = (p) => NUMBERS.reduce((a, b) => (Math.abs(b - p.modulus) < Math.abs(a - p.modulus) ? b : a));
/** The bases that a run may draw: from 2 to N − 2, without those that share a factor with N and so give it away at once. */
const bases = (N) => Array.from({ length: N - 3 }, (_, i) => i + 2).filter((a) => gcd(a, N) === 1);
/** The base for a place of the slider: the nearest one from there on. */
function baseFor(p) {
  if (Math.round(p.base) <= 1) return null;
  const all = bases(numberOf(p));
  return all.find((a) => a >= p.base) ?? all.at(-1);
}

const known = new Map();
/** The chance that one run splits N, for each base. It depends on the period, and on whether that one splits N at all. */
function chances(N) {
  if (known.has(N)) return known.get(N);
  const same = new Map();
  const out = bases(N).map((base) => {
    const period = qm.shor.order({ base, modulus: N });
    const good = qm.shor.factors({ base, period, modulus: N }).length > 0;
    if (good && !same.has(period)) same.set(period, qm.shor.chance({ base, modulus: N }));
    return { base, period, chance: good ? same.get(period) : 0 };
  });
  known.set(N, out);
  return out;
}

class Runs {
  t = 0;
  done = 0; // runs whose end has been seen
  hits = 0;
  earlier = {}; // base → readings
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.modulus = numberOf(params);
    this.fixed = baseFor(params);
    this.qubits = qm.shor.qubits(this);
    this.#next();
  }
  /** Draws everything about a run when it begins. */
  #next() {
    const { modulus, qubits, random } = this;
    const all = bases(modulus);
    const base = this.fixed ?? all[Math.floor(random() * all.length)];
    const period = qm.shor.order({ base, modulus });
    const register = qm.shor.register({ period, qubits });
    // Finding a value of aˣ picks the places x that have it, each x being as likely as any other.
    const offset = Math.floor(random() * register.size) % period;
    let u = random();
    let reading = -1;
    while (u >= 0 && reading < register.size - 1) {
      const { re, im } = register.amplitude(++reading, { offset });
      u -= re * re + im * im;
    }
    const read = qm.shor.period({ reading, qubits, base, modulus });
    const fraction = qm.shor.convergents({ reading, qubits, modulus }).find(([, q]) => q === read) ?? qm.shor.convergents({ reading, qubits, modulus }).at(-1);
    this.run = { base, period, offset, reading, read, fraction, factors: qm.shor.factors({ base, period: read, modulus }), size: register.size, teeth: register.teeth(offset) };
  }
  #finish() {
    const { base, reading, factors } = this.run;
    this.done++;
    this.hits += factors.length ? 1 : 0;
    const list = (this.earlier[base] ??= []);
    list.push(reading);
    if (list.length > KEPT) list.shift();
  }
  advance(by) {
    const to = this.t + by;
    while (Math.floor(this.t + 1e-9) < Math.floor(to + 1e-9)) {
      this.#finish();
      this.#next();
      this.t = Math.floor(this.t + 1e-9) + 1;
    }
    this.t = to;
  }
  frame() {
    const { modulus, qubits, run, done, hits, earlier } = this;
    const at = Math.max(this.t - Math.floor(this.t + 1e-9), 0);
    const over = at >= PARTS.factors ? 1 : 0;
    return { modulus, qubits, ...run, at, n: done + 1, tried: done + over, hits: hits + (over && run.factors.length ? 1 : 0), earlier: [...(earlier[run.base] ?? [])], fixed: this.fixed !== null };
  }
}

/** Why a run gave nothing, or that it did. */
function verdict({ base, modulus, period, read, reading, factors }) {
  if (factors.length) return "factors";
  if (reading === 0) return "zero";
  if (read !== period) return "missed"; // none, or a multiple
  if (read % 2) return "odd";
  return qm.shor.power({ base, exponent: period / 2, modulus }) === modulus - 1 ? "minus" : "missed";
}
const raised = (n) => String(n).replace(/\d/g, (d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[d]);

const it_ = define({
  name: "shor",
  title: "Shor's algorithm",
  line: "A hidden period turns into sharp lines of interference, and they split a number.",
  thumb: { params: { base: 2 }, from: 1.02, to: 1.99, seconds: 8, hold: 1, width: 600 },
  shape: "tall",
  params: {
    modulus: choice("Number to split", NUMBERS.map((n) => [n, String(n)]), 21),
    base: range("Base a", [1, 89, 1], 1, { text: (v, p) => (baseFor({ ...p, base: v }) === null ? "drawn for each run" : String(baseFor({ ...p, base: v }))) }),
  },
  presets: { "Sharpest peaks": { modulus: 15, base: 7 }, "A base that never works": { modulus: 21, base: 4 }, "The largest": { modulus: 91, base: 2 } },
  clock: { unit: "runs", step: 1, pace: () => PACE },
  still: 1.98,
  simulate: (p, more) => new Runs(p, more),
  readings: ({ modulus, base, period, reading, read, factors, tried, hits }) => ({ modulus, base, period, reading, read, factors, tried, hits }),
  pictures: {
    stage: canvas(draw, {
      label: "At the top, dots for the powers of a number modulo another, which repeat. Below, the interference of the places where one value turns up: a glow that sharpens downwards into narrow lines. Under them, the reading and the factors that follow from it.",
    }),
    chart: canvas(chart, { label: "A bar for each base: the chance that one run with it splits the number" }),
  },
  words: [
    "Raise a to the power x and keep only the remainder after dividing by N. The remainders repeat, and whoever knows their period can split N. The register holds every x at once. Finding one remainder leaves only the places that have it: a comb, whose teeth stand one period apart.",
    STORY,
  ],
  tell: (f) => {
    const { modulus: N, at, base, period, reading, size, read, fraction, factors, tried, hits, teeth } = f;
    const all = chances(N);
    const mean = all.reduce((s, v) => s + v.chance, 0) / all.length;
    const [p, q] = factors;
    const why = {
      factors: `The period is ${read}, so ${base}${raised(read / 2)} is one short of or one past a multiple of a factor of ${N}. An ordinary computer finds that factor at once: ${N} = ${p} × ${q}.`,
      zero: "The reading was 0, the one peak that says nothing about the period. Run it again.",
      odd: `The period came out as ${read}, which is odd, so there is no half of it to use. Run it again with another base.`,
      minus: `The period is ${read}, but ${base}${raised(period / 2)} leaves the remainder −1, which only gives back ${N} itself. Run it again with another base.`,
      missed: `The fraction nearest to this reading has the denominator ${fraction[1]}, which hides the period or misses it. Run it again.`,
    };
    return {
      story: at < PARTS.value
        ? `The powers of ${base} modulo ${N}. One remainder is found at random, and every x without it is gone.`
        : at < PARTS.read
          ? `Now the quantum Fourier transform. The comb acts like a grating with ${count(teeth)} slits: the more teeth add their waves, the narrower the lines where all of them agree.`
          : why[verdict(f)],
      figure: [at < PARTS.factors ? "…" : factors.length ? `${N} = ${p} × ${q}` : "No luck", at < PARTS.factors ? "still at work" : "from this run"],
      key: `The chance that one run splits ${N}, for each base. Dashed: the mean.`,
      rows: [
        ["Base, and the period to be found", `${base}, ${period}`],
        ["Reading", at < PARTS.read ? "–" : `${count(reading)} of ${count(size)}`],
        ["As a fraction", at < PARTS.period ? "–" : `${reading * fraction[1] === size * fraction[0] ? "" : "near "}${fraction.join("/")}`],
        ["Runs that split it", tried ? `${count(hits)} of ${count(tried)}` : "none yet"],
        ["Chance for this base", percent(all.find((v) => v.base === base).chance)],
        ["Chance for a base at random", percent(mean)],
      ],
    };
  },
  notes: [
    ["What this is", "An ordinary computer worked this out, which is only possible because the numbers are small. The largest here, 91, takes a register of 14 qubits and another of 7. The numbers that keep messages secret have hundreds of digits. The reading of each run is drawn with the exact quantum probabilities."],
    ["The picture", "Colour is the phase of the amplitude and brightness its size, on a scale that is set anew for each row. The teeth of the comb are added one after another from the top down, so that you can watch the peaks form. The quantum computer has them all there at once, and takes the transform gate by gate."],
    ["From reading to factors", "The reading over the size of the register is close to a whole number of periods over the period. Its continued fraction gives the period, if the two have no factor in common. Each run gets one try, with the smallest denominator that proves to be a period, and no repairs. Cleverer reading makes more runs work. Bases that share a factor with the number are left out, because they give it away without any quantum computer."],
  ],
});

// --- the pictures ----------------------------------------------------------------------------------------------------------------------------
/** The amplitudes of the readings, across, for the comb's first few teeth, downwards on a logarithmic scale up to all of them. */
function fringes({ period, qubits, offset, teeth, size }, wide, theme) {
  const register = qm.shor.register({ period, qubits });
  const dark = theme.name === "dark";
  const encode = (v) => 255 * (v <= 0.0031308 ? 12.92 * v : 1.055 * Math.min(v, 1) ** (1 / 2.4) - 0.055);
  // A column that covers many readings shows the one nearest to a peak, if it has one, so that no line is lost.
  const shown = Array.from({ length: wide }, (_, i) => {
    const [from, to] = [(i * size) / wide, ((i + 1) * size) / wide];
    const peak = Math.round((Math.round((((from + to) / 2) * period) / size) * size) / period);
    const has = peak >= from && peak < to;
    return { from, peak: has, reading: Math.min(has ? peak : Math.floor((from + to) / 2), size - 1) };
  });
  const each = size / wide; // readings to a column
  /** Writes one row into the RGBA bytes of the whole picture. */
  return (j, out) => {
    const n = Math.max(1, Math.round(teeth ** (j / (ROWS - 1))));
    const scale = Math.sqrt(size / n);
    for (let i = 0, q = 4 * j * wide; i < wide; i++, q += 4) {
      const { from, peak, reading } = shown[i];
      const { re, im } = register.amplitude(reading, { offset, teeth: n });
      let much = re * re + im * im;
      if (!peak && each > 2 && n * period > 0.35 * wide) {
        // Ripples finer than a column: their mean, because single ones would make patterns that are not there.
        much = 0;
        for (const s of [0.07, 0.26, 0.45, 0.66, 0.87]) {
          const v = register.amplitude(Math.min(Math.floor(from + s * each), size - 1), { offset, teeth: n });
          much += (v.re * v.re + v.im * v.im) / 5;
        }
      }
      const bright = Math.min(Math.sqrt(much) * scale, 1) ** 1.3;
      phaseColour(re, im).forEach((v, k) => (out[q + k] = encode(dark ? v * bright : 1 - bright * (1 - 0.85 * v))));
      out[q + 3] = 255;
    }
  };
}

function draw(c, state) {
  const { frame, w, h, theme, keep, room } = state;
  const { modulus: N, base, period, offset, reading, size, teeth, at, earlier, read, fraction, factors, n } = frame;
  const small = w < 620;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const [left, right] = [gutter + (small ? 0 : 74), w - gutter];
  const part = (from, to) => Math.min(Math.max((at - from) / (to - from), 0), 1);
  const bottom = h - room;
  c.textBaseline = "middle";
  c.font = `13px ${SANS}`;

  // The powers: every place x with its remainder, as many as can be told apart.
  const strip = { top: small ? 48 : 38, h: 0.17 * bottom };
  const wide = right - left;
  const across = Math.min(size, Math.max(Math.round(wide / 11), Math.min(3 * period, Math.round(wide / 5))));
  const x = (v) => left + ((v + 0.5) / across) * wide;
  const y = (v) => strip.top + strip.h * (1 - v / N);
  polyline(c, [[left, y(0)], [right, y(0)]], theme.line, 1);
  const swept = part(0, PARTS.powers) * across;
  const chosen = part(PARTS.powers, PARTS.value);
  const value = qm.shor.power({ base, exponent: offset, modulus: N });
  const dot = Math.min(4, Math.max(1.6, (0.32 * wide) / across));
  if (chosen > 0) polyline(c, [[left, y(value)], [right, y(value)]], theme.rule, 1, [4, 5]);
  for (let i = 0, v = 1; i < swept; i++, v = (v * base) % N) {
    const mine = v === value && chosen > 0;
    if (mine) polyline(c, [[x(i), y(v)], [x(i), strip.top + strip.h + 12 * chosen]], theme.veil(0.45 * chosen), 1);
    disc(c, x(i), y(v), mine ? dot + 1 : dot, mine ? theme.strong : theme.veil(0.7 - 0.5 * chosen));
  }
  c.fillStyle = theme.ink;
  c.textAlign = "left";
  c.font = `600 ${small ? 15 : 17}px ${SANS}`;
  c.fillText(`${base}ˣ mod ${N}`, gutter, small ? 16 : 18);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  if (chosen > 0.5) c.fillText(small ? `found ${value}` : `remainder found: ${value}`, right, small ? 16 : 18);
  if (small) c.textAlign = "left";
  c.fillText(small ? `x from 0 to ${across - 1}` : `x to ${across - 1}`, small ? gutter : left - 12, small ? 34 : y(0) - 6);

  // The waves of the teeth, added up.
  const foot = small ? 96 : 84;
  const map = { top: strip.top + strip.h + 14, bottom: bottom - foot };
  const tall = map.bottom - map.top;
  const cells = Math.max(16, Math.min(Math.round(wide), 720, size));
  const shown = part(PARTS.value, PARTS.peaks);
  if (shown > 0) {
    // Row by row as they come into view, so that no single frame has to work out all of them.
    const key = [N, base, offset, cells, theme.name].join();
    if (keep.waves?.key !== key) keep.waves = { key, rows: 0, row: fringes(frame, cells, theme), data: new Uint8ClampedArray(4 * cells * ROWS) };
    const { waves } = keep;
    for (const need = Math.min(Math.ceil(shown * ROWS) + 1, ROWS); waves.rows < need; waves.rows++) waves.row(waves.rows, waves.data);
    pixels(c, { width: cells, height: ROWS, at: [left, map.top, wide, tall], keep, key: `${key},${waves.rows}`, fill: (out) => out.set(waves.data) });
    if (shown < 1) {
      c.fillStyle = theme.paper;
      c.fillRect(left - 1, map.top + shown * tall, wide + 2, (1 - shown) * tall + 1);
      polyline(c, [[left, map.top + shown * tall], [right, map.top + shown * tall]], theme.veil(0.5), 1);
    }
  }
  c.fillStyle = theme.soft;
  if (!small) {
    c.textAlign = "right";
    const marks = [1, ...[10, 100, 1000].filter((v) => v < teeth / 2.5), teeth];
    for (const v of marks) {
      const s = Math.log(v) / Math.log(teeth);
      if (s <= shown && shown > 0) c.fillText(v === 1 ? "1 tooth" : count(v), left - 12, map.top + Math.min(Math.max(s * tall, 7), tall - 7));
    }
  }

  // What the readings can be, and the ones there were.
  const px = (v) => left + ((v + 0.5) / size) * wide;
  polyline(c, [[left, map.bottom], [right, map.bottom]], theme.rule, 1);
  const stack = {};
  for (const v of earlier) {
    const bin = Math.round((px(v) - left) / 5);
    stack[bin] = (stack[bin] ?? 0) + 1;
    if (stack[bin] <= 5) disc(c, px(v), map.bottom + 1 + 4.5 * stack[bin], 1.8, theme.bar);
  }
  const fall = part(PARTS.peaks, PARTS.read);
  const line = map.bottom + (small ? 46 : 50);
  if (fall > 0) {
    const to = map.top + (map.bottom - map.top) * fall ** 2;
    polyline(c, [[px(reading), map.top], [px(reading), to]], theme.veil(0.5), 1);
    disc(c, px(reading), to, 6, theme.strong, theme.paper, 2);
  }
  // The arithmetic, a piece at a time.
  const pieces = [];
  if (at >= PARTS.read) pieces.push(`${count(reading)}/${count(size)}`);
  if (at >= PARTS.period) pieces.push(` ${reading * fraction[1] === size * fraction[0] ? "=" : "≈"} ${fraction[0]}/${fraction[1]}`);
  const kind = verdict(frame);
  const end = kind === "factors" ? `${N} = ${factors[0]} × ${factors[1]}`
    : { zero: "a reading of 0 says nothing", odd: `period ${read} is odd`, minus: `period ${read}, but only ${N} comes out`, missed: "not the period" }[kind];
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  c.font = `${small ? 16 : 19}px ${SERIF}`;
  const middle = small ? line : line + 6;
  const words = pieces.join("");
  if (words) c.fillText(words, small ? gutter : left, middle);
  if (at >= PARTS.period && kind !== "missed" && read) {
    c.fillStyle = theme.soft;
    c.font = `${small ? 14 : 16}px ${SANS}`;
    c.textAlign = small ? "right" : "center";
    c.fillText(`period ${read}`, small ? right : (left + right) / 2, middle);
  }
  if (at >= PARTS.factors) {
    c.font = `600 ${factors.length ? (small ? 21 : 26) : small ? 15 : 17}px ${SANS}`;
    c.fillStyle = factors.length ? theme.strong : theme.soft;
    c.textAlign = small ? "left" : "right";
    c.fillText(end, small ? gutter : right, small ? line + 28 : middle);
  }
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  if (at < PARTS.read) {
    c.textAlign = "left";
    c.fillText(`run ${count(n)}`, small ? gutter : left, middle);
  }
}

function chart(c, { frame, w, h, theme }) {
  const all = chances(frame.modulus);
  const [base, top] = [h - 2, 6];
  const y = (v) => base - v * (base - top);
  const each = w / all.length;
  const mean = all.reduce((s, v) => s + v.chance, 0) / all.length;
  all.forEach((v, i) => {
    c.fillStyle = v.base === frame.base ? theme.strong : theme.bar;
    const tall = Math.max(base - y(v.chance), v.base === frame.base ? 3 : 1);
    c.fillRect(i * each + 0.12 * each, base - tall, 0.76 * each, tall);
  });
  polyline(c, [[0, base], [w, base]], theme.rule, 1);
  polyline(c, [[0, y(mean)], [w, y(mean)]], theme.soft, 1.5, [5, 5]);
}
return { default: it_, PARTS, bases, baseFor, chances, Runs, verdict };
})();

// demos/squeezing.js
const m_demos_squeezing_js = (() => {
// Many atoms as one large spin, twisted until its noise is squeezed, and then too far. The ball shows the spin's Wigner function, or its
// Husimi function; both come from the exact state of the whole ensemble.

const qm = m_js_qmkit_js;
const { phaseColour } = m_demos_kit_colour_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { SANS, disc, polyline, signed } = m_demos_kit_draw_js;
const { Globe } = m_demos_kit_globe_js;
const { canvas } = m_demos_kit_pictures_js;

const ROWS = 65; // from pole to pole
const COLUMNS = 128; // round the equator
const decibels = (v) => 10 * Math.log10(v);

/** The twist after which an angle can be read best. */
function bestTwist(n) {
  let [a, b] = [0, 4 * n ** (-2 / 3)];
  const f = (v) => qm.spin.twist({ n, angle: v }).wineland;
  const golden = (Math.sqrt(5) - 1) / 2;
  for (let i = 0; i < 60; i++) {
    const [p, q] = [b - golden * (b - a), a + golden * (b - a)];
    if (f(p) < f(q)) b = q;
    else a = p;
  }
  return (a + b) / 2;
}

/** A picture on the sphere of a spin made of n halves: what does not change while the state does. */
class SpinMap {
  constructor(n) {
    this.n = n;
    this.size = n + 1;
    const delta = qm.spin.kernel(n / 2);
    this.turns = Array.from({ length: ROWS }, (_, i) => qm.spin.rotation({ j: n / 2, angle: (Math.PI * i) / (ROWS - 1) }));
    // ⟨m|R Δ R†|m′⟩ for a tilt by each θ. The turn by φ goes in as a phase later.
    this.kernels = this.turns.map((d) => {
      const { size } = this;
      const out = new Float64Array(size * size);
      for (let a = 0; a < size; a++) {
        for (let b = 0; b <= a; b++) {
          let sum = 0;
          for (let k = 0; k < size; k++) sum += d[a * size + k] * delta[k] * d[b * size + k];
          out[a * size + b] = out[b * size + a] = sum;
        }
      }
      return out;
    });
    this.waves = Array.from({ length: COLUMNS }, (_, j) => Float64Array.from({ length: 2 * this.size }, (_, q) => (q % 2 ? Math.sin : Math.cos)(((q >> 1) * 2 * Math.PI * j) / COLUMNS)));
  }
  wigner({ re, im }) {
    const { size, waves } = this;
    const out = new Float32Array(ROWS * COLUMNS);
    this.kernels.forEach((kernel, i) => {
      const parts = new Float64Array(2 * size); // the share that turns q times round the axis
      for (let q = 0; q < size; q++) {
        // m runs down the list, so the entry q places earlier has m larger by q.
        for (let b = q; b < size; b++) {
          const k = kernel[(b - q) * size + b];
          parts[2 * q] += k * (re[b - q] * re[b] + im[b - q] * im[b]);
          parts[2 * q + 1] += k * (im[b - q] * re[b] - re[b - q] * im[b]);
        }
      }
      for (let j = 0; j < COLUMNS; j++) {
        let sum = parts[0];
        for (let q = 1; q < size; q++) sum += 2 * (parts[2 * q] * waves[j][2 * q] - parts[2 * q + 1] * waves[j][2 * q + 1]);
        out[i * COLUMNS + j] = sum;
      }
    });
    return out;
  }
  /** The chance to find every atom pointing along each direction. */
  husimi({ re, im }) {
    const { size, waves } = this;
    const out = new Float32Array(ROWS * COLUMNS);
    this.turns.forEach((d, i) => {
      for (let j = 0; j < COLUMNS; j++) {
        let [a, b] = [0, 0];
        for (let k = 0; k < size; k++) {
          const v = d[k * size]; // the turned state with all spins up
          const [c, s] = [waves[j][2 * k], waves[j][2 * k + 1]]; // e^{−iφk}, apart from a phase that all share
          a += v * (re[k] * c + im[k] * s);
          b += v * (im[k] * c - re[k] * s);
        }
        out[i * COLUMNS + j] = a * a + b * b;
      }
    });
    return out;
  }
}

/** How likely each result is when the spin is measured along (0, cos a, sin a), an axis across the way it points. */
function results({ re, im }, n, a) {
  const d = qm.spin.rotation({ j: n / 2, angle: Math.PI / 2 - a });
  const out = new Float64Array(n + 1);
  for (let k = 0; k <= n; k++) {
    let [x, y] = [0, 0];
    for (let m = 0; m <= n; m++) {
      // e^{iφm} with φ = π/2, apart from a phase that all share: down the list, each step is a factor −i.
      const [c, s] = [[1, 0], [0, -1], [-1, 0], [0, 1]][m % 4];
      const v = d[m * (n + 1) + k];
      x += v * (re[m] * c - im[m] * s);
      y += v * (im[m] * c + re[m] * s);
    }
    out[k] = x * x + y * y;
  }
  return out;
}

class Twisting {
  t = 0; // χt, for H = ħχJ_z²
  constructor(params) {
    this.params = params;
    this.map = new SpinMap(params.atoms);
    this.best = bestTwist(params.atoms);
    this.end = params.reach === "cat" ? Math.PI / 2 : 3 * this.best;
    const { best, end } = this;
    this.curve = Array.from({ length: 161 }, (_, i) => [(i / 160) * 3 * best, decibels(qm.spin.twist({ n: params.atoms, angle: (i / 160) * 3 * best }).wineland)]);
    this.speed = params.reach === "cat" ? end / 26 : end / 13;
  }
  set(params, changed) {
    if (changed.some((k) => k !== "show" && k !== "along")) return false;
    this.params = params;
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  frame() {
    const { t, params: { atoms: n, show, along }, best, curve, end } = this;
    const state = qm.spin.twisted({ n, angle: t });
    const now = qm.spin.twist({ n, angle: t });
    const axis = now.tilt + (along === "quiet" ? Math.PI / 2 : 0);
    const chances = results(state, n, axis);
    const still = results(qm.spin.twisted({ n, angle: 0 }), n, axis);
    return {
      map: this.map[show](state), n, t, best, end, axis, ...now, wineland: now.wineland < 1e6 ? now.wineland : null, top: decibels(qm.spin.twist({ n, angle: best }).wineland),
      chances: Array.from(chances), still: Array.from(still), curve,
    };
  }
}

const it_ = define({
  name: "squeezing",
  title: "Spin squeezing",
  thumb: { from: 0, to: (p, end) => end, seconds: 7, params: { reach: "cat", atoms: 24 }, hold: 1 },
  line: "Twist the noise of many atoms until they beat the standard quantum limit.",
  params: {
    reach: choice("Twist", [["squeeze", "To the best and past it"], ["cat", "All the way to a cat"]], "squeeze"),
    atoms: range("Atoms", [6, 60, 2], 40),
    show: choice("On the ball", [["wigner", "Wigner function"], ["husimi", "Husimi function"]], "wigner"),
    along: choice("Measure along", [["quiet", "The quiet direction"], ["loud", "The loud one"]], "quiet"),
  },
  clock: { unit: "of twist", rest: 1.5, pace: (_, sim) => sim.speed },
  scrub: { label: "Twist", step: 0.0005, text: (t) => `χt = ${t.toFixed(3)}` },
  still: (p) => (p.reach === "cat" ? Math.PI / 2 : bestTwist(p.atoms)),
  simulate: (p) => new Twisting(p),
  readings: ({ wineland, least, most, mean, best, axis }) => ({ wineland, least, most, mean, best, axis }),

  pictures: {
    stage: canvas(draw, {
      home: () => ({ yaw: Math.PI / 2 - 0.45, pitch: 0.3 }),
      low: -1.2,
      high: 1.2,
      label: "A ball with the state of many atoms on it: a round spot that is sheared into a thin tilted ellipse, and later into fringes. Beside it, how likely each result of a measurement is. Arrow keys turn the view.",
    }),
    chart: canvas(chart, { label: "Noise of an angle read from the atoms, in decibels against the standard quantum limit, as the twist grows" }),
  },

  words: ["Each atom is a qubit, and together they are one long arrow. Its tip is never sharp: atoms that know nothing of each other leave a round spot of noise, and that is the standard quantum limit.", STORY],
  tell: ({ n, t, best, wineland, least, most, mean, axis, top }) => {
    const db = wineland === null ? null : decibels(wineland);
    return {
      story: t < 0.03 * best
        ? "To begin with every atom points the same way, and no direction across the arrow is quieter than any other."
        : t < 1.25 * best
          ? "The twist turns the top of the spot one way and the bottom the other, because each atom's turn depends on where all the others point. The spot is sheared into a thin ellipse, quieter than independent atoms can be along one direction."
          : t < Math.max(0.32, 2 * best)
            ? "Now the ellipse is so long that it bends round the ball. It is thinner in the middle, but no straight cut through it is, so the gain is lost again. This is twisting too far."
            : t < 1.5
              ? "Wrapped all the way round, the state meets itself and interferes. The two colours are the Wigner function above and below zero, which no cloud of ordinary arrows can give. At simple fractions of a turn it gathers into several spots."
              : "Every atom points one way and every atom points the opposite way, both at once: a cat state. The stripes between the two spots are what tells it from a mere either-or.",
      figure: [db === null ? "–" : `${Math.abs(db).toFixed(1)} dB`, db === null ? "the arrow has no length left to read" : db < -0.05 ? "below the standard quantum limit in noise" : db < 0.05 ? "at the standard quantum limit" : "above the standard quantum limit in noise"],
      key: "Line: closed form, against the twist. Dashed: independent atoms, the standard quantum limit. Lower is better.",
      rows: [
        ["Best that twisting reaches", `${signed(top, 1)} dB at χt = ${best.toFixed(3)}`],
        ["Variance along the quiet direction", `${(100 * least).toFixed(least < 0.1 ? 1 : 0)}% of independent atoms'`],
        ["Along the loud one", `${most.toFixed(1)} times theirs`],
        ["Length of the arrow", `${(100 * mean).toFixed(1)}%`],
        ["As good as this many independent atoms", wineland === null ? "none" : `${(n / wineland).toFixed(0)}`],
        ["Direction measured", `${Math.round((((axis * 180) / Math.PI) % 180 + 180) % 180)}° from the equator`],
      ],
    };
  },
  notes: [
    ["The model", "Atoms of spin one half that only act together, under H = ħχJ_z², which is one-axis twisting. Interactions between atoms do this in a condensate, and light in a cavity does it for cold atoms. Kitagawa and Ueda worked it out in 1993 (Physical Review A 47, 5138). Nothing is lost here, and the state is exact at every moment."],
    ["The number", "What counts is the noise along the quiet direction against the length of the arrow, both squared, and against independent atoms: ξ² = n·(ΔJ)²/⟨J⟩², after Wineland and others. An angle, and so the phase of a clock or an atom interferometer, is read with an error √(ξ²/n). For many atoms the best that this twist can do falls as n to the power −2/3."],
    ["The ball", "The Wigner function of a spin: averaged over the rings round any axis, it gives the chances along that axis. Its colour is that of its sign, one hue above zero and the opposite one below. The Husimi function is the chance to find every atom pointing the same given way. It is never negative, and so it hides the interference."],
    ["The bars", "How likely each result is when the atoms are measured along the dashed line on the ball. The outline is what independent atoms would give."],
  ],
});

function draw(c, state) {
  const { frame, params, angle, theme, w, h, keep, room } = state;
  const { map, chances, still, axis, n, t } = frame;
  const stacked = w < 1.05 * h;
  const gutter = w < 620 ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - 14 - room;
  const split = stacked ? 0.66 * bottom : bottom;
  const radius = Math.min(stacked ? w * 0.36 : w * 0.24, (split - 30) * 0.42);
  const ball = new Globe(angle, [stacked ? w / 2 : gutter + 24 + Math.max(radius * 1.15, w * 0.25), 10 + (split - 10) / 2], radius);
  const dark = theme.name === "dark";
  const [plus, minus] = [phaseColour(1, 0), phaseColour(-1, 0)];
  const gain = params.show === "husimi" ? 3.2 : 1.1;
  ball.skin(c, {
    theme, keep, own: true, most: 340, key: `${params.show} ${n} ${t}`,
    colour: (p, lit, d) => {
      const u = (Math.acos(Math.min(Math.max(p[2], -1), 1)) / Math.PI) * (ROWS - 1);
      const v = ((Math.atan2(p[1], p[0]) / (2 * Math.PI) + 1) % 1) * COLUMNS;
      const [i, j] = [Math.min(Math.floor(u), ROWS - 2), Math.floor(v) % COLUMNS];
      const [a, b] = [u - i, v - Math.floor(v)];
      const at = (r, s) => map[r * COLUMNS + (s % COLUMNS)];
      const value = (1 - a) * ((1 - b) * at(i, j) + b * at(i, j + 1)) + a * ((1 - b) * at(i + 1, j) + b * at(i + 1, j + 1));
      const glow = 1 - Math.exp(-gain * Math.abs(value));
      const hue = value > 0 ? plus : minus;
      const glass = dark ? 0.02 + 0.03 * lit + 0.1 * (1 - d) ** 2 : 1 - (0.06 + 0.1 * (1 - lit) + 0.2 * (1 - d) ** 2);
      return hue.map((q) => glass * (1 - glow) + (dark ? q : 0.85 * q) * glow * (0.88 + 0.3 * lit));
    },
  });
  ball.circles(c, theme);
  ball.letters(c, theme, [["x", [1, 0, 0]], ["y", [0, 1, 0]], ["z", [0, 0, 1], 1.12]]);
  const across = [0, Math.cos(axis), Math.sin(axis)];
  polyline(c, [ball.put(across.map((v) => -1.02 * v)), ball.put(across.map((v) => 1.02 * v))], theme.strong, 1.5, [6, 6]);

  // What a measurement along the dashed line finds.
  const left = stacked ? gutter + 6 : ball.x + radius * 1.15 + (w < 620 ? 26 : 70);
  const right = w - gutter;
  const roof = stacked ? split + 24 : Math.max(44, bottom / 2 - 130);
  const base = stacked ? bottom - 20 : Math.min(bottom - 24, bottom / 2 + 130);
  c.font = `13px ${SANS}`;
  c.textAlign = "left";
  c.textBaseline = "alphabetic";
  c.fillStyle = theme.soft;
  c.fillText(right - left > 310 ? "Atoms up less atoms down, along the dashed line" : right - left > 210 ? "Up less down, along the line" : "Atoms up less down", left, roof - 12);
  // Near its middle only every other result can come up once the state is a cat, so the scale follows the tallest bar.
  const top = Math.max(...chances, ...still) * 1.06;
  const cell = (right - left) / (n + 1);
  const x = (k) => left + (n - k) * cell;
  const y = (v) => base - (v / top) * (base - roof);
  c.fillStyle = theme.bar;
  chances.forEach((v, k) => c.fillRect(x(k) + Math.min(0.12 * cell, 1.5), y(v), cell - Math.min(0.24 * cell, 3), base - y(v)));
  polyline(c, still.flatMap((_, i) => [[x(n - i), y(still[n - i])], [x(n - i) + cell, y(still[n - i])]]), theme.strong, 1.5);
  polyline(c, [[left, base], [right, base]], theme.rule, 1);
  c.fillStyle = theme.soft;
  c.textBaseline = "middle";
  c.fillText(signed(-n, 0), left, base + 13);
  c.textAlign = "center";
  c.fillText("0", (left + right) / 2, base + 13);
  c.textAlign = "right";
  c.fillText(String(n), right, base + 13);
}

function chart(c, { frame: { curve, wineland, t, best }, w, h, theme }) {
  const far = 3 * best;
  const low = Math.min(...curve.map((p) => p[1])) - 1.2;
  const x = (v) => 5 + (v / far) * (w - 10);
  const y = (db) => 6 + ((4 - Math.min(db, 4)) / (4 - low)) * (h - 12);
  polyline(c, [[0, y(0)], [w, y(0)]], theme.soft, 1.5, [5, 5]);
  polyline(c, curve.filter((p) => p[1] <= 4).map(([a, b]) => [x(a), y(b)]), theme.strong, 2);
  if (t <= far && wineland !== null && decibels(wineland) <= 4) disc(c, x(t), y(decibels(wineland)), 5, theme.strong);
}
return { default: it_, decibels, bestTwist, SpinMap, results, Twisting };
})();

// demos/stern-gerlach.js
const m_demos_stern_gerlach_js = (() => {
// Atoms go one by one through a chain of Stern–Gerlach magnets, each turned to an angle of its own, by hand if you like, and land on a
// screen. In greys: only counts here.

const qm = m_js_qmkit_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { SANS, count, disc, percent, polyline } = m_demos_kit_draw_js;
const { Globe } = m_demos_kit_globe_js;
const { canvas } = m_demos_kit_pictures_js;

const SPOT = 0.13; // how wide a spot is, against how far the outer ones are from the middle
const DOTS = 1200;
const FLIGHT = 2.4; // seconds that a drawn atom takes
const DRAWN = 3; // atoms drawn each second at most
const BINS = 45;
const EDGE = 1.6;
const radians = (v) => (v * Math.PI) / 180;
const degrees = (v) => `${Math.round(v) < 0 ? "−" : ""}${Math.abs(Math.round(v))}°`;
const SPINS = { half: 0.5, one: 1 };
const NAMES = ["first", "second", "third"]; // the settings that hold the magnets' angles
const STEP = 5; // degrees that a magnet turns by at a time
/** The angle between two directions, from 0 to 180°. */
const apart = (a, b) => Math.abs(within(a - b));
/** The same direction as an angle above −180° and up to 180°. */
const within = (v) => 180 - ((((180 - v) % 360) + 360) % 360);

/** The magnets of a chain: their angles, and what is done with the beams between them. Without its angle the first one stands upright. */
function chainOf({ chain, first = 0, second, third, middle }) {
  const angles = [first, second, third].slice(0, chain).map(radians);
  return angles.map((angle, i) => ({ angle, after: i === chain - 1 ? "screen" : i === 0 ? "keep" : middle }));
}
/**
 * For a spin j: the chance that an atom gets through each selection, and where the last magnet sends those that do, from the upper spot down.
 * Beams that are kept apart, or looked at, count by their chances. Beams that come together again unseen leave the state as it was.
 */
function chances(params) {
  const j = SPINS[params.atoms];
  const n = 2 * j + 1;
  const magnets = chainOf(params);
  const turn = (from, to) => qm.spin.rotation({ j, angle: to - from }).map((v) => v * v); // chances to go from beam m (column) to m′ (row)
  let state = null; // chances of the beams of the magnet at `at`, or null for atoms fresh from the oven
  let at = 0;
  let through = 1;
  const passed = [];
  const fans = []; // how the atoms that reach each magnet divide there
  const spread = (angle) => {
    if (!state) return new Array(n).fill(1 / n);
    const d = turn(at, angle);
    return state.map((_, row) => state.reduce((s, p, column) => s + p * d[row * n + column], 0));
  };
  for (const { angle, after } of magnets) {
    const beams = spread(angle);
    fans.push(beams);
    if (after === "screen") return { beams, through, passed, fans };
    if (after === "rejoin") {
      passed.push(1);
      continue;
    }
    if (after === "look") {
      passed.push(1);
      state = beams;
    } else {
      passed.push(beams[0]);
      through *= beams[0];
      state = beams.map((_, i) => (i ? 0 : 1));
    }
    at = angle;
  }
  throw new Error("a chain ends at a screen");
}

const FAN = [1, 0.6, 0.2, -0.2, -0.6, -1]; // the beams that stand for a smear
const along = (angle) => [-Math.sin(angle), Math.cos(angle)]; // across the beam: y, then z. A magnet at 90° leans to the right for an atom
const normal = (random) => Math.sqrt(-2 * Math.log(1 - random())) * Math.cos(2 * Math.PI * random());

/** What little classical magnets would do, from points spread evenly over the sphere: the share that gets through, and where those land. */
function classical(params) {
  const magnets = chainOf(params);
  const points = 40000;
  const bins = new Array(BINS).fill(0);
  const fans = magnets.map(() => new Array(FAN.length).fill(0));
  let [through, upper] = [0, 0];
  for (let i = 0; i < points; i++) {
    const z = 1 - (2 * i + 1) / points;
    const phi = i * Math.PI * (3 - Math.sqrt(5));
    const s = [Math.sqrt(1 - z * z) * Math.cos(phi), z];
    const lean = ({ angle }) => s[0] * along(angle)[0] + s[1] * along(angle)[1];
    const gone = magnets.findIndex((m) => m.after === "keep" && lean(m) <= 0);
    magnets.slice(0, gone < 0 ? magnets.length : gone + 1).forEach((m, k) => fans[k][Math.min(FAN.length - 1, Math.floor(((1 - lean(m)) / 2) * FAN.length))]++);
    if (gone >= 0) continue;
    through++;
    const u = lean(magnets.at(-1));
    if (u > 0) upper++;
    bins[Math.floor(((u + EDGE) / (2 * EDGE)) * BINS)]++;
  }
  return { through: through / points, upper: upper / Math.max(through, 1), density: bins.map((v) => v / Math.max(through, 1)), fans: fans.map((f) => f.map((v) => v / Math.max(f.reduce((a, b) => a + b), 1))) };
}

class Beam {
  t = 0;
  n = 0;
  landed = 0;
  upper = 0;
  dots = [];
  latest = [];
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.params = params;
    this.magnets = chainOf(params);
    this.j = SPINS[params.atoms] ?? null;
    this.bins = new Array(BINS).fill(0);
    if (this.j === null) this.smear = classical(params);
    else {
      this.odds = chances(params);
      this.spots = this.odds.beams.map(() => 0);
      this.turns = new Map();
    }
    this.#pace();
  }
  #pace() {
    this.every = Math.max(1, Math.ceil(this.params.rate / DRAWN));
  }
  set(params, changed) {
    if (changed.some((k) => k !== "rate")) return false;
    this.params = params;
    this.#pace();
    return true;
  }
  #turn(angle) {
    if (!this.turns.has(angle)) this.turns.set(angle, qm.spin.rotation({ j: this.j, angle }).map((v) => v * v));
    return this.turns.get(angle);
  }
  /** One atom's way: where each magnet sends it, from 1 for the upper beam to −1, with null for both at once. It ends early at a stop. */
  #fly() {
    const { random, magnets, j } = this;
    const way = [];
    if (j === null) {
      const z = 2 * random() - 1;
      const phi = 2 * Math.PI * random();
      const s = [Math.sqrt(1 - z * z) * Math.cos(phi), z];
      for (const { angle, after } of magnets) {
        const [a, b] = along(angle);
        way.push(s[0] * a + s[1] * b);
        if (after === "keep" && way.at(-1) <= 0) break;
      }
      return way;
    }
    const n = 2 * j + 1;
    let [state, at] = [Math.floor(random() * n), null];
    for (const { angle, after } of magnets) {
      if (after === "rejoin") {
        way.push(null);
        continue;
      }
      if (at !== null) {
        const d = this.#turn(angle - at);
        let u = random();
        let row = 0;
        while (row < n - 1 && (u -= d[row * n + state]) >= 0) row++;
        state = row;
      }
      at = angle;
      way.push(1 - state / j);
      if (after === "keep" && state > 0) break;
    }
    return way;
  }
  advance(by) {
    this.t += by;
    const { random, magnets } = this;
    while (this.n < Math.floor(this.t + 1e-6)) {
      this.n++;
      const way = this.#fly();
      if (way.length === magnets.length) {
        const u = way.at(-1);
        const [a, b] = along(magnets.at(-1).angle);
        const [p, q] = [u + SPOT * normal(random), SPOT * normal(random)]; // along the last magnet, and across it
        this.landed++;
        if (this.spots) this.spots[Math.round((1 - u) * this.j)]++;
        if (u > (this.j === null ? 0 : 0.99)) this.upper++;
        const bin = Math.floor(((p + EDGE) / (2 * EDGE)) * BINS);
        if (bin >= 0 && bin < BINS) this.bins[bin]++;
        this.dots.push([p * a - q * b, p * b + q * a]);
        if (this.dots.length > 2 * DOTS) this.dots.splice(0, DOTS);
      }
      if (this.n % this.every === 0) this.latest = [...this.latest.slice(-7), { n: this.n, way }];
    }
  }
  frame() {
    const { n, landed, upper, dots, latest, bins, spots, odds, smear, j } = this;
    const share = landed ? upper / landed : null;
    const mean = (upper + 1) / (landed + 2);
    const { through } = smear ?? odds;
    const none = through < 1e-12; // a second magnet upside down lets nothing on to the third, and then there is nothing to expect of it
    const shape = Array.from({ length: BINS }, (_, i) => {
      const u = -EDGE + ((i + 0.5) * 2 * EDGE) / BINS;
      const bump = (v) => Math.exp(-(((u - v) / SPOT) ** 2) / 2) / (SPOT * Math.sqrt(2 * Math.PI));
      if (none) return 0;
      return j === null
        ? smear.density.reduce((s, v, k) => s + v * bump(-EDGE + ((k + 0.5) * 2 * EDGE) / BINS), 0)
        : odds.beams.reduce((s, v, k) => s + v * bump(1 - k / j), 0);
    });
    return {
      n, landed, share, error: Math.sqrt((mean * (1 - mean)) / (landed + 3)), dots: dots.slice(-DOTS), latest, bins: bins.slice(), shape, spots: spots ? spots.slice() : null,
      expected: none ? null : j === null ? smear.upper : odds.beams[0], through, beams: j === null ? null : odds.beams, passed: odds?.passed ?? null, fans: (smear ?? odds).fans,
    };
  }
}

// --- hands ------------------------------------------------------------------------------------------------------------------------------
const EDGEWISE = 0.35; // seen more from the side than this, a magnet turns as if it were seen from here

/** Whether a point lies within the outline that a rubber band would make round some others. */
function inside([x, y], points) {
  const angles = points.map(([a, b]) => Math.atan2(b - y, a - x)).sort((a, b) => a - b);
  return angles.every((v, i) => (i ? v - angles[i - 1] : v - angles.at(-1) + 2 * Math.PI) < Math.PI);
}
/** Which magnet is at a point of the picture, or null: one whose knob is near, or else the one in front of those that cover it. */
function magnetAt({ eye, middle, stands }, { x, y, touch }) {
  const put = (a, [b, c]) => eye.put([a - middle, b, c]);
  const knobs = stands.map((s, i) => {
    const [a, b] = put(nearEnd(eye, s), round(s, s.angle, RING));
    return { i, off: Math.hypot(a - x, b - y) };
  }).sort((a, b) => a.off - b.off);
  if (knobs[0].off < (touch ? 24 : 14)) return knobs[0].i;
  const covering = stands.map((s, i) => i).filter((i) => {
    const s = stands[i];
    return inside([x, y], [...NORTH, ...SOUTH].flatMap((p) => [s.x0, s.x0 + lengthOf(s)].map((a) => put(a, onFace(s, p)))));
  });
  return (eye.back[0] > 0 ? covering.at(-1) : covering[0]) ?? null;
}
/** The angle round a magnet's axis that a point of the picture stands for, or null too near the axis to tell. */
function angleAt({ eye, middle, stands }, i, { x, y }) {
  const s = stands[i];
  const [a, b] = eye.put([nearEnd(eye, s) - middle, ...s.from]);
  if (Math.hypot(x - a, y - b) < 0.15 * eye.radius) return null;
  const side = Math.abs(eye.right[1]) < EDGEWISE ? (eye.right[1] > 0 ? EDGEWISE : -EDGEWISE) : eye.right[1];
  const across = (x - a) / side;
  const up = (b - y - eye.up[1] * across) / eye.up[2];
  return (Math.atan2(-across, up) * 180) / Math.PI;
}
/** `steps` of 5° on from an angle, on the marks. */
const onward = (angle, steps) => within(STEP * Math.round(angle / STEP + steps));

/** A press on a magnet takes hold of it, and it follows the hand round. Anywhere else, a drag turns the view. */
const hand = {
  scroll: "free",
  down(p, { params, keep }) {
    if (!keep.scene) return false;
    const i = magnetAt(keep.scene, p);
    if (i === null) return false;
    delete keep.pick;
    keep.held = { i, start: params[NAMES[i]], round: 0, last: angleAt(keep.scene, i, p) };
    return true;
  },
  move(p, { params, keep }, view) {
    const { held } = keep;
    if (!held || held.i >= keep.scene.stands.length) return false;
    const now = angleAt(keep.scene, held.i, p);
    if (now === null) return false;
    held.round += within(now - (held.last ?? now));
    held.last = now;
    const steps = Math.round(held.round / STEP);
    if (!steps && !held.moved) return false;
    held.moved = keep.used = true;
    const to = onward(held.start, steps);
    if (to !== params[NAMES[held.i]]) view.set({ [NAMES[held.i]]: to });
    return true;
  },
  up(p, { keep }) {
    delete keep.held;
    keep.over = p.touch || !keep.scene ? null : magnetAt(keep.scene, p);
    return true;
  },
  cancel(p, { keep }) {
    delete keep.held;
    keep.over = null;
    return true;
  },
  over(p, { keep }) {
    const i = keep.scene ? magnetAt(keep.scene, p) : null;
    if (i === (keep.over ?? null)) return false;
    keep.over = i;
    return true;
  },
  leave(p, { keep }) {
    if (keep.pick === undefined && (keep.over ?? null) === null) return false;
    delete keep.pick;
    keep.over = null;
    return true;
  },
  key(name, { params, keep }, view) {
    const i = ["1", "2", "3"].indexOf(name);
    const by = { ArrowLeft: -1, ArrowRight: 1 }[name];
    if (i >= 0 && i < params.chain) keep.pick = i;
    else if (keep.pick === undefined || keep.pick >= params.chain) return false;
    else if (name === "Escape") delete keep.pick;
    else if (by) {
      keep.used = true;
      view.set({ [NAMES[keep.pick]]: onward(params[NAMES[keep.pick]], by) });
    } else return false;
    return true;
  },
};

// --- the demo ----------------------------------------------------------------------------------------------------------------------------
const three = (p) => p.chain === 3;
const it_ = define({
  name: "stern-gerlach",
  title: "Stern–Gerlach",
  thumb: { from: 20, to: 6000, log: true, hold: 1, width: 620 },
  line: "A magnet splits a beam of atoms in two, and a second one makes them forget it.",
  params: {
    atoms: choice("Atoms", [["half", "Silver, spin ½"], ["one", "Metastable helium, spin 1"], ["classical", "Little classical magnets"]], "half"),
    chain: choice("Magnets", [[1, "One"], [2, "Two"], [3, "Three"]], 3),
    first: range("Angle of the first", [-180, 180, STEP], 0, { text: degrees }),
    second: range("Angle of the second", [-180, 180, STEP], 90, { text: degrees, off: (p) => p.chain < 2 }),
    middle: choice("After the second", [["keep", "Keep its upper beam"], ["rejoin", "Bring its beams together"], ["look", "Look, then together"]], "keep", { off: (p) => !three(p) }),
    third: range("Angle of the third", [-180, 180, STEP], 0, { text: degrees, off: (p) => !three(p) }),
    rate: choice("Atoms each second", [[4, "4"], [100, "100"], [4000, "4,000"]], 100),
  },
  presets: { "1922": { atoms: "half", chain: 1, first: 0 }, "Scramble it": { atoms: "half", chain: 3, first: 0, second: 90, third: 0, middle: "keep" }, "Undo it": { atoms: "half", chain: 3, first: 0, second: 90, third: 0, middle: "rejoin" } },
  clock: { unit: "atoms", step: 1, pace: (p) => p.rate },
  still: 4000,
  simulate: (p, more) => new Beam(p, more),
  readings: ({ n, landed, share, error, expected, through }) => ({ n, landed, share, error, expected, through }),

  pictures: {
    stage: canvas(draw, {
      home: () => ({ yaw: -0.5, pitch: 0.3 }),
      low: -0.3,
      high: 1.2,
      hand,
      label: "A beam of atoms goes through a row of magnets, each turned to its own angle, and splits at each. The atoms leave separate spots on a screen at the end. Arrow keys turn the view. Press 1, 2 or 3 to take hold of a magnet: the left and right arrow keys then turn it, and Escape lets go.",
    }),
    chart: canvas(chart, { label: "Atoms counted along the direction of the last magnet, in separate peaks" }),
  },

  words: [STORY, "A magnet with a pointed pole pulls an atom up or down by how its spin stands along that magnet. Whatever its angle, it never finds anything in between. Drag a magnet round to ask along another direction."],
  tell: ({ n, landed, share, error, expected, through }, p) => {
    const upper = p.atoms === "classical" ? "upper half" : "upper spot";
    const again = apart(p.second, p.first); // 0 or 180° if the second magnet asks what the first one did
    const same = apart(p.third, p.first) < 1e-9;
    const parallel = again < 1e-9 || again > 180 - 1e-9;
    return {
      story: p.atoms === "classical"
        ? p.chain === 1
          ? "This is what was expected before 1922. Little magnets that point every way are pulled by every amount, and smear out evenly from one end to the other."
          : "Classical magnets keep their direction. Sorting them by one magnet and then by another narrows down where they point, and nothing learned at the first is ever lost at the second."
        : p.chain === 1
          ? p.atoms === "half"
            ? "The beam comes out in two, with nothing in between. Stern and Gerlach saw this in 1922, before anyone knew that electrons have spin. Turn the magnet and the spots turn with it, still half and half."
            : "Metastable helium has spin 1, so its beam splits in three: one pulled each way, and one not pulled at all. Turn the magnet and the spots turn with it."
          : p.chain === 2
            ? "Only the upper beam of the first magnet goes on. The second one splits it again, unless both stand at the same angle. How the atoms divide depends only on the angle between the two."
            : p.middle === "keep"
              ? same
                ? `Every atom here was in the upper beam of the first magnet, and the third stands at the same angle. After ${again < 1e-9 ? "a second one at that angle too they all still are" : parallel ? "a second one turned right round none is left to ask" : "the second one some are found in the lower beam. Asking along another direction has made them forget the first answer"}.`
                : "Each magnet asks along its own direction, and the last answer is the only one that an atom still has."
              : p.middle === "rejoin"
                ? "The second magnet splits the beam and brings it together again, and nothing tells which way an atom took. Then it is as if that magnet were not there, and the first answer still stands."
                : parallel
                  ? "Something notes which way each atom took at the second magnet. But that magnet stands along the first, so it asks what was already known, and nothing is forgotten. Turn it, and the note begins to matter."
                  : "The beams come together just as before, but now something noted which way each atom took. That alone is enough to make it forget, though nothing was blocked.",
      figure: [share === null ? "–" : percent(share), share === null ? (expected === null ? "none get as far as the screen" : `in the ${upper}, once some land`) : `of those that land are in the ${upper}, ± ${(100 * error).toFixed(1)}%`],
      key: `Atoms counted along the last magnet. Line: expected. ${p.atoms === "classical" ? "" : "A classical magnet would fill the space between."}`,
      rows: [
        [`Expected in the ${upper}`, expected === null ? "–" : percent(expected)],
        ["Expected to reach the screen", percent(through)],
        ["Atoms sent", count(n)],
        ["Atoms on the screen", count(landed)],
      ],
    };
  },
  notes: [
    ["The chances", "An atom that left one magnet in a given beam goes to each beam of the next with the square of an element of the rotation matrix for the angle between them. For spin ½ that is cos²(θ/2) for the same beam. Each atom's way is drawn from these chances, magnet by magnet."],
    ["The atoms", "A silver atom has one outer electron, and its spin ½ is all that the magnet feels. Metastable helium, the 2³S₁ state used in experiments with single atoms, has spin 1. From the oven they come unpolarised: every beam of the first magnet is equally full, however that magnet is turned."],
    ["Turning the magnets", "Drag a magnet in the picture, or use the sliders. Angles are from upright, clockwise as an atom flying along sees them, in steps of 5°. A magnet's upper beam is the one towards its pointed pole, also when the magnet is upside down. Only the angles between magnets matter to the shares, so turning them all together turns the spots and nothing else. Every turn starts the count again: atoms from two settings are never added up."],
    ["The picture", "The beams are drawn far wider apart than they are: Stern and Gerlach's were 0.2 mm apart. The magnets are ideal, and the way between them turns no spin. The classical magnets are imagined to keep their direction in flight; real ones would also turn round the field."],
  ],
});

// --- the scene -------------------------------------------------------------------------------------------------------------------------
const LONG = 1.3; // of a magnet
const DRIFT = 1.45; // from its end to the next stop
const WIDE = 0.62; // how far the outer beams have moved by then
/** Where everything stands along the beam. A kept beam goes on where it is, so later magnets stand a little to its side. */
function layout(params) {
  let x = 1.1;
  let at = [0, 0];
  const stands = chainOf(params).map(({ angle, after }) => {
    const n = along(angle);
    const it = { angle, after, n, from: at, x0: x, x1: x + LONG + DRIFT };
    if (after === "keep") at = [at[0] + WIDE * n[0], at[1] + WIDE * n[1]];
    x = it.x1 + (after === "screen" ? 0 : 0.35);
    return it;
  });
  return { stands, end: x };
}
/** How far a beam has moved aside, as a share, at a share s of the way from a magnet's front to the next stop. */
const aside = (s, after) => {
  if (after === "rejoin" || after === "look") return 0.75 * Math.sin(Math.PI * Math.min(s, 1)) ** 2;
  const a = LONG / (LONG + DRIFT);
  return s < a ? (s * s) / (a * (2 - a)) : (2 * s - a) / (2 - a);
};
const RING = 1.28; // the radius of the ring that a magnet is turned by
const NORTH = [[-0.3, 1.02], [0.3, 1.02], [0.3, 0.76], [0, 0.46], [-0.3, 0.76]];
const SOUTH = [[-0.3, -1.02], [0.3, -1.02], [0.3, -0.5], [0.14, -0.5], [0, -0.68], [-0.14, -0.5], [-0.3, -0.5]];

const lengthOf = (s) => (s.after === "rejoin" || s.after === "look" ? LONG + DRIFT - 0.1 : LONG);
/** A point of a magnet's pole, across it and along it, as y and z. */
const onFace = ({ n, from }, [p, q]) => [from[0] + p * n[1] + q * n[0], from[1] - p * n[0] + q * n[1]];
/** The point at an angle on a circle round a magnet, as y and z. */
const round = ({ from }, angle, r) => [from[0] + r * along(angle)[0], from[1] + r * along(angle)[1]];
/** The end of a magnet that is nearer to whoever looks. */
const nearEnd = (eye, s) => (eye.back[0] > 0 ? s.x0 + lengthOf(s) : s.x0);

function draw(c, { frame, params, t, angle, theme, w, h, still, room, hands, keep }) {
  const { latest, dots, fans } = frame;
  const small = w < 620;
  const stacked = w < 1.25 * h;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - 12 - room;
  const side = stacked ? Math.min(w * 0.62, bottom * (hands ? 0.36 : 0.42)) : Math.min(bottom - 52, w * 0.27);
  const box = { x: stacked ? (w - side) / 2 : w - gutter - side, y: stacked ? bottom - side - 4 : (bottom - side) / 2 + 12 };
  const { stands, end } = layout(params);
  const place = [gutter, hands ? 30 : 10, (stacked ? w : box.x - 18) - gutter, (stacked ? box.y - 34 : bottom) - (hands ? 16 : 0)]; // words above, angles below

  // Turned and moved so that the whole row fits. Where the magnets can be turned by hand it fits however they stand, or everything would
  // shift under the hand that turns one.
  const middle = end / 2;
  const D = 1.02; // half the screen
  const last = stands.at(-1);
  const corners = [[-D, -D], [D, -D], [D, D], [-D, D]].map(([y, z]) => [end, last.from[0] + y, last.from[1] + z]);
  const points = [[-0.3, -0.3, 0]];
  let far = 0; // how far aside the beam can be by then, whichever way the magnets stand
  const ways = Array.from({ length: 24 }, (_, i) => along((i * Math.PI) / 12));
  for (const s of stands) {
    for (const x of [s.x0, s.x0 + LONG]) {
      if (hands) points.push(...ways.map(([y, z]) => [x, (far + RING) * y, (far + RING) * z]));
      else for (const y of [-1.05, 1.05]) for (const z of [-1.4, 1.05]) points.push([x, s.from[0] + y, s.from[1] + z]);
    }
    if (hands && s === last) for (const [y, z] of ways) for (const a of [-D, D]) for (const b of [-D, D]) points.push([end, far * y + a, far * z + b]);
    if (s.after === "keep") far += WIDE;
  }
  if (!hands) points.push(...corners);
  const flat = new Globe(angle, [0, 0], 1);
  const seen = points.map(([x, y, z]) => flat.put([x - middle, y, z]));
  const [xs, ys] = [0, 1].map((k) => [Math.min(...seen.map((p) => p[k])), Math.max(...seen.map((p) => p[k]))]);
  const scale = Math.min((place[2] - place[0]) / (xs[1] - xs[0]), (place[3] - place[1]) / (ys[1] - ys[0]));
  const eye = new Globe(angle, [(place[0] + place[2]) / 2 - (scale * (xs[0] + xs[1])) / 2, (place[1] + place[3]) / 2 - (scale * (ys[0] + ys[1])) / 2], scale);
  const put = (x, y, z) => eye.put([x - middle, y, z]);
  const face = (corners, fill, edge) => {
    c.beginPath();
    corners.forEach((p, i) => c[i ? "lineTo" : "moveTo"](...put(...p)));
    c.closePath();
    if (fill) {
      c.fillStyle = theme.veil(fill);
      c.fill();
    }
    if (edge) {
      c.strokeStyle = theme.veil(edge);
      c.lineWidth = 1;
      c.stroke();
    }
  };
  const beam = (path, strength) => {
    const line = path.map((p) => put(...p));
    for (const [width, a] of [[8, 0.09], [4, 0.2], [1.6, 0.85]]) polyline(c, line, theme.veil(a * strength), small ? 0.7 * width : width);
  };
  const steps = Array.from({ length: 25 }, (_, i) => i / 24);
  const way = (s, u) => steps.map((v) => {
    const off = WIDE * u * aside(v, s.after);
    return [s.x0 + v * (s.x1 - s.x0), s.from[0] + off * s.n[0], s.from[1] + off * s.n[1]];
  });
  const pole = (s, outline) => {
    const at = (p, x) => [x, ...onFace(s, p)];
    const long = lengthOf(s);
    outline.forEach((p, i) => {
      const q = outline[(i + 1) % outline.length];
      face([at(p, s.x0), at(q, s.x0), at(q, s.x0 + long), at(p, s.x0 + long)], 0.045, 0.3);
    });
    for (const x of [s.x0, s.x0 + long]) face(outline.map((p) => at(p, x)), 0.08, 0.6);
  };

  // The screen at the end, behind everything.
  face(corners, 0.05, 0.45);
  const every = Math.ceil(dots.length / 260);
  dots.forEach(([y, z], i) => i % every === 0 && Math.max(Math.abs(y), Math.abs(z)) * WIDE < D && disc(c, ...put(end, last.from[0] + WIDE * y, last.from[1] + WIDE * z), small ? 0.8 : 1.3, theme.veil(0.6)));

  // The oven, and the beams with the magnets they run through.
  const levels = params.atoms === "half" ? [1, -1] : params.atoms === "one" ? [1, 0, -1] : FAN;
  face([[-0.3, -0.22, -0.22], [-0.3, 0.22, -0.22], [-0.3, 0.22, 0.22], [-0.3, -0.22, 0.22]], 0.12, 0.5);
  face([[0, -0.22, -0.22], [0, 0.22, -0.22], [0, 0.22, 0.22], [0, -0.22, 0.22]], 0.2, 0.7);
  for (const [y, z] of [[-0.22, -0.22], [0.22, -0.22], [0.22, 0.22], [-0.22, 0.22]]) polyline(c, [put(-0.3, y, z), put(0, y, z)], theme.veil(0.5), 1);
  beam([[0, 0, 0], [stands[0].x0, 0, 0]], 1);
  let strength = 1;
  stands.forEach((s, i) => {
    pole(s, SOUTH);
    levels.forEach((u, k) => {
      const share = fans[i][k] * levels.length;
      const path = way(s, u);
      if (share > 0.004 && strength) beam(path, Math.min(1, strength * (params.atoms === "classical" ? 0.45 : 1) * Math.sqrt(share)));
      if (s.after === "keep" && (params.atoms === "classical" ? u < 0 : k > 0)) { // a stop
        const [x, y, z] = path.at(-1);
        face([[x, y - 0.17, z - 0.17], [x, y + 0.17, z - 0.17], [x, y + 0.17, z + 0.17], [x, y - 0.17, z + 0.17]], 0.4, 0.8);
      }
      if (s.after === "look") disc(c, ...put(...path[12]), small ? 4 : 7, null, theme.strong, 1.5);
    });
    pole(s, NORTH);
    const next = stands[i + 1];
    strength *= s.after === "keep" && levels.every((u, k) => !(params.atoms === "classical" ? u > 0 : k === 0) || fans[i][k] < 1e-12) ? 0 : 0.85;
    if (next && strength) beam([[s.x1, ...next.from], [next.x0, ...next.from]], strength);
    c.font = `${small ? 11 : 13}px ${SANS}`;
    c.fillStyle = theme.soft;
    c.textAlign = "center";
    c.textBaseline = "middle";
    if (!hands) c.fillText(degrees((s.angle * 180) / Math.PI), ...put(s.x0 + LONG / 2, s.from[0], s.from[1] - 1.28));
  });

  // What a hand can take hold of: a ring round the near end of each magnet, with a knob at its pointed pole.
  if (hands) {
    keep.scene = { eye, middle, stands, small };
    const mine = keep.held?.i ?? keep.over ?? keep.pick;
    stands.forEach((s, i) => {
      const hot = i === mine;
      const x = nearEnd(eye, s);
      const ring = (from, to, r = RING) => Array.from({ length: 73 }, (_, k) => put(x, ...round(s, from + ((to - from) * k) / 72, r)));
      polyline(c, ring(0, 2 * Math.PI), theme.veil(hot ? 0.5 : 0.22), 1);
      polyline(c, [put(x, ...round(s, 0, RING - 0.07)), put(x, ...round(s, 0, RING + 0.07))], theme.veil(0.6), 1); // upright
      polyline(c, [put(x, ...round(s, s.angle, 1.02)), put(x, ...round(s, s.angle, RING))], theme.veil(hot ? 0.9 : 0.6), 1.5);
      for (const way of [-1, 1]) { // arrows both ways round
        const tip = s.angle + 0.5 * way;
        polyline(c, ring(s.angle + 0.2 * way, tip), theme.veil(hot ? 1 : 0.7), 2);
        polyline(c, [[tip - 0.13 * way, RING - 0.09], [tip, RING], [tip - 0.13 * way, RING + 0.09]].map(([a, r]) => put(x, ...round(s, a, r))), theme.veil(hot ? 1 : 0.7), 2);
      }
      disc(c, ...put(x, ...round(s, s.angle, RING)), (small ? 5 : 6.5) + (hot ? 1.5 : 0), hot ? theme.strong : theme.paper, theme.strong, 2);
      c.font = `${small ? 11 : 13}px ${SANS}`;
      c.fillStyle = hot ? theme.ink : theme.soft;
      const [px, py] = put(x, s.from[0], s.from[1] - RING);
      c.fillText(degrees((s.angle * 180) / Math.PI), px, py + 17);
    });
    const words = keep.pick !== undefined ? `The ${NAMES[keep.pick]} magnet: ← and → turn it, Escape lets go` : keep.used ? "" : "Drag a magnet to turn it";
    c.font = `13px ${SANS}`;
    c.fillStyle = theme.ink;
    c.textAlign = "left";
    if (words) c.fillText(words, gutter, 18);
  }

  // Single atoms on their way.
  if (!still) {
    for (const { n, way: turns } of latest) {
      const s = (t - n) / params.rate / FLIGHT;
      if (s < 0 || s > 1) continue;
      const x = s * end;
      const k = stands.findIndex((it) => x < it.x1 + (it.after === "screen" ? 1 : 0.35));
      if (k < 0 || k >= turns.length) continue;
      const it = stands[k];
      const v = (x - it.x0) / (it.x1 - it.x0);
      if (v > 1 && it.after === "keep" && turns[k] < 0.99 && params.atoms !== "classical") continue;
      const blob = (u, a) => {
        const off = v < 0 ? 0 : WIDE * u * aside(Math.min(v, 1), it.after);
        disc(c, ...put(x, it.from[0] + off * it.n[0], it.from[1] + off * it.n[1]), small ? 3 : 5, theme.veil(a));
      };
      if (turns[k] === null && v > 0 && v < 1) for (const u of levels) blob(u, 0.55);
      else blob(turns[k] ?? 0, 1);
    }
  }

  // The screen, seen by an atom that is about to hit it.
  c.strokeStyle = theme.rule;
  c.lineWidth = 1;
  c.strokeRect(box.x, box.y, side, side);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  c.textBaseline = "alphabetic";
  c.fillText(side > 130 ? "The screen, face on" : "The screen", box.x, box.y - 9);
  const [mx, my, k] = [box.x + side / 2, box.y + side / 2, side / (2 * EDGE)];
  const [a, b] = last.n;
  polyline(c, [[mx + 1.5 * k * a, my + 1.5 * k * b], [mx - 1.5 * k * a, my - 1.5 * k * b]], theme.line, 1, [4, 5]);
  const r = small ? 1 : 1.5;
  for (const [y, z] of dots) if (Math.max(Math.abs(y), Math.abs(z)) < EDGE - 0.03) disc(c, mx - k * y, my - k * z, r, theme.veil(0.55));
}

function chart(c, { frame: { bins, shape, landed }, w, h, theme }) {
  const base = h - 4;
  const wide = (2 * EDGE) / BINS;
  const expected = shape.map((v) => v * wide * landed);
  const top = Math.max(...expected, ...bins, 1) * 1.05;
  const cell = w / BINS;
  const y = (v) => base - (v / top) * (h - 10);
  c.fillStyle = theme.bar;
  bins.forEach((v, i) => c.fillRect(i * cell + 0.5, y(v), cell - 1, base - y(v)));
  polyline(c, shape.map((v, i) => [(i + 0.5) * cell, landed ? y(expected[i]) : base - (v / (Math.max(...shape, 1e-9) * 1.05)) * (h - 10)]), theme.strong, 1.5);
  polyline(c, [[0, base], [w, base]], theme.rule, 1);
}
return { default: it_, BINS, within, chainOf, chances, Beam };
})();

// demos/superposed-bragg.js
const m_demos_superposed_bragg_js = (() => {
// Two Bragg resonances from one pulse of light, each with a phase of its own: what each does to a cloud of metastable helium, how much one
// disturbs the other, and what is left for a Bell test. After arXiv:2411.09284 and arXiv:2609.02009.

const qm = m_js_qmkit_js;
const { lattice } = m_demos_helium_js;
const { css, phaseColour } = m_demos_kit_colour_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { SANS, disc, percent, pixels, polyline, signed } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;

const { PI } = Math;
const TAU = 2 * PI;
const STRONGEST = 500; // kHz, the most that Ω/2π can be here
const MAP = { columns: 90, rows: 30 };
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
function scales(p) {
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
function pulseOf(p, { rabi = p.rabi, tones = tonesOf(p), flip = false, good = 1e-3 } = {}) {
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
function matrix(p, q, change = {}) {
  const [up, down] = [pulseOf(p, change).amplitudes(q), pulseOf(p, { ...change, flip: true }).amplitudes(-q)];
  return { ll: at(up, -1), ul: at(up, 1), uu: at(down, -1), lu: at(down, 1) };
}
/** The phase that a pulse gives, the φ of a lattice cos(2kz − ωt − φ), as the one closest to `near`: half of it is all that atoms can tell. */
function imprint({ ul, lu }, near) {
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
function windows(p, rough = false) {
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
function fringes(a, b, weights = a.map(() => 1 / a.length)) {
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
function solve(p, goal = "mirror") {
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

class Superposed {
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
    const { p, s, pulse, span } = this;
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
      let place = mine[top][0];
      if (mine[top - 1] && mine[top + 1]) {
        const [[x0, y0], [x1, y1], [x2, y2]] = [mine[top - 1], mine[top], mine[top + 1]];
        const [d0, d1] = [(y1 - y0) / (x1 - x0), (y2 - y1) / (x2 - x1)];
        if (d0 > d1) place = (x0 + x1) / 2 + (d0 * (x2 - x0)) / 2 / (d0 - d1);
      }
      return { place, value: mine[top][1], width: low === null || high === null ? null : high - low };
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
    const key = JSON.stringify([p.atom, p.angle, p.shape, p.shape === "sinc" ? p.zeros : 0, p.duration, p.rabi, p.balance, p.modulation, most, reach]);
    if (this.map?.key === key) return;
    const good = 0.03; // for a picture
    const { long, step } = sizes(p, p.rabi, good);
    // What a velocity costs. The dearer, the fewer of them, and of rows.
    const work = (long / step) * (p.shape === "sinc" || p.shape === "reburp" ? 1.5 : 1);
    const { columns } = MAP;
    const rows = MAP.rows / (work > 5000 ? 5 : work > 1000 ? 3 : work > 400 ? 2 : 1);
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
function waveform(p, { samples = 0 } = {}) {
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
const turns = (v) => `${signed(v, 2)}π`; // a phase given in π
const typed = { exact: true };
const long = { exact: true, log: true };

const it_ = define({
  name: "superposed-bragg",
  title: "Superposed Bragg pulses",
  tab: "Two Bragg pulses in one",
  kind: "utilities",
  line: "Address two velocities with one pulse of light, and give each its own phase.",
  thumb: { from: 0, to: (_, end) => end, params: { separation: 21, modulation: 0.25 }, hold: 1.2, width: 520 },
  params: {
    atom: choice("Atom", [["he4", "Helium-4"], ["he3", "Helium-3"]], "he4"),
    shape: choice("Shape of the pulse", [["gaussian", "Gaussian"], ["sinc", "Sinc"], ["reburp", "Reburp"], ["sine", "Sine squared"], ["square", "Square"]], "gaussian"),
    angle: range("Angle between the beams", [10, 180, 1], 90, { text: (v) => `${near3(v)}°`, unit: "°", ...typed }),
    duration: range((p) => (whole(p.shape) ? "Duration, from start to end" : "Duration, full width at half maximum of the envelope"), [5, 2000, 0.1], 44.3, { text: (v) => `${near3(v)} µs`, unit: "µs", ...long }),
    zeros: range("Zeros of the sinc on each side", [1, 8, 0.01], 3, { text: near3, when: (p) => p.shape === "sinc", ...typed }),
    rabi: range("Peak of Ω/2π, both resonances together", [0.05, STRONGEST, 0.01], 21.1, { text: (v) => `${near3(v)} kHz`, unit: "kHz", ...long }),
    separation: range("Modulation frequency ω_m/2π", [0, 100, 0.1], 21, { text: (v) => `${near3(v)} kHz`, unit: "kHz", ...typed }),
    modulation: range("Modulation phase φ_m", [-1, 1, 0.01], 0.25, { text: turns, unit: "π", ...typed }),
    phase: range("Laser phase φ₀", [-1, 1, 0.01], 0, { text: turns, unit: "π", ...typed }),
    balance: range("Share of the light for A", [0, 1, 0.01], 0.5, { text: (v) => `${Math.round(100 * v)}%` }),
    window: range("Velocities counted around each resonance, full width", [0, 20, 0.1], 10, { text: (v) => `${near3(v)} mm/s`, unit: "mm/s", ...typed }),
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
      label: "On the left, the light through the pulse, and the phases of A and B for every modulation phase. On the right, the share transferred against velocity, over the same for every modulation frequency.",
      hand: {
        scroll: true,
        down: (point, state, view) => pick(point, state, view),
        move: (point, state, view) => pick(point, state, view, true),
        key: (name, { params: p }, view) => {
          const by = { ArrowLeft: { modulation: p.modulation - 0.02 }, ArrowRight: { modulation: p.modulation + 0.02 }, ArrowDown: { separation: p.separation - 0.5 }, ArrowUp: { separation: p.separation + 0.5 } }[name];
          if (!by) return false;
          view.set(Object.fromEntries(Object.entries(by).map(([k, v]) => [k, +v.toFixed(3)])));
        },
      },
    }),
    chart: canvas(chart, { label: "Phase given to A and to B across the velocities counted, less the phase asked for" }),
  },

  words: [
    "One pulse, made of two that differ in frequency by 2ω_m. Atoms move, so each frequency finds its own velocity along the lattice: A on one side of the middle and B as far on the other. For equal shares that is one pulse whose strength follows cos(ω_m t + φ_m).",
    STORY,
    "Moving φ_m turns the phases of A and B in opposite directions, and φ₀ turns both together. So the two can be set apart, as a Bell test needs. Mirror and Beam splitter keep the duration and find the weakest light that does it, for the atoms that a pulse this long can reach. Press on the map for another ω_m, or on the phases for another φ_m.",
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
        ["Area ∫Ω dt of A and of B", f.area.map((v) => `${v.toFixed(2)}π`).join(", ")],
        ["φ_m if the cosine starts with the pulse", f.first === null || p.separation === 0 ? null : turns(f.first - 2 * Math.round(f.first / 2))],
        ["Change of velocity", `${(2 * f.recoil).toFixed(1)} mm/s`],
        ["Recoil frequency ω_r/2π", `${f.unit.toFixed(2)} kHz`],
      ],
    };
  },
  notes: [
    ["The model", "One atom in one dimension, with every momentum state that could matter. The light is Ω(t)·[s·e^{−i(ω_m t + φ₀ + φ_m)} + (1 − s)·e^{−i(−ω_m t + φ₀ − φ_m)}]: two lattices that move apart, where s is A's share. The equations are integrated through the pulse for every velocity. Nothing assumes that the resonances are separate, so what each does to the other is in the result."],
    ["Conventions", "Ω is the two-photon Rabi frequency Ω₁Ω₂/2Δ. As in both papers its peak is that of the whole pulse, so each of two equal resonances gets half, and a mirror needs an area ∫Ω dt of 2π. A is at ω₀ + ω_m, on the side the atoms are kicked to, with the phase φ₀ + φ_m of a lattice cos(2kz − ωt − φ). Velocities are along the lattice, from the one that ω₀ alone would address. Phases count from the middle of the pulse. The peak of a reburp is 6.24 times the Ω_M of its formula."],
    ["The phase given", "Half of the phase between the two ways across, up and down. It does not depend on where the phases of free flight are counted from. A pulse whose light reads the same backwards gives every velocity the same phase; a cosine with φ_m = 0 does, and with another φ_m only when the resonances are far enough apart."],
    ["Bell fringes", "For a pair in |p, p′⟩ + |q, q′⟩ the correlation is E = −V cos(φ_A + φ_B). This is the V that would be left if all else were perfect: each pair is followed through this pulse as the beam splitter, one atom in A and the other as far on the opposite side in B, and averaged over the velocities counted. V is half of the swing of E as φ₀ goes round. Losses to other pairs, the mirror pulse and the paths of the atoms come on top."],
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
/** A press on the map sets ω_m, and one on the phases φ_m. */
function pick({ x, y }, state, view, held = false) {
  const { frame, w, h, room, keep } = state;
  const { map, dial } = plan(w, h, room);
  const inside = (r) => r && x >= r.x0 && x <= r.x1 && y >= r.y0 && y <= r.y1;
  const on = held ? keep.held : inside(map) ? "map" : inside(dial) ? "dial" : null;
  if (!on || (on === "dial" && !dial)) return false; // a narrower window has no dial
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
  const bright = theme.name === "light";
  pixels(c, {
    width: map.columns, height: map.rows, at: [m.x0, m.y0, m.x1 - m.x0, m.y1 - m.y0], keep, key: `${map.key}${bright}`,
    fill: (out) => {
      for (let r = 0, q = 0; r < map.rows; r++) {
        for (let i = (map.rows - 1 - r) * map.columns, k = 0; k < map.columns; k++, i++, q += 4) {
          const v = 255 * Math.min(Math.max(map.data[i], 0), 1);
          out[q] = out[q + 1] = out[q + 2] = bright ? 255 - 0.8 * v : 12 + 0.95 * v;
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
return { default: it_, MAP, scales, tonesOf, pulseOf, matrix, imprint, windows, fringes, solve, Superposed, waveform };
})();

// demos/teleportation.js
const m_demos_teleportation_js = (() => {
// A qubit's state is sent from Alice to Bob with half a pair each and two bits, run after run. What Bob holds at every moment is worked out
// from the state of all three qubits; only Alice's answers and the check at the end are chance.

const qm = m_js_qmkit_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { SANS, count, disc, glow, percent, polyline } = m_demos_kit_draw_js;
const { Globe } = m_demos_kit_globe_js;
const { canvas } = m_demos_kit_pictures_js;

const SHOWN = 6; // seconds that a drawn run takes
/** The steps of a drawn run, as shares of it. */
const STEPS = { ask: 0.2, send: 0.34, turn: 0.64, there: 0.8 };
const AXES = [null, [0, 0, 1], [1, 0, 0], [0, 1, 0]]; // what Bob turns about after each answer
const BITS = ["00", "01", "10", "11"];
const CLASSICAL = 2 / 3;

const arrowOf = ({ tilt, turn }) => {
  const [a, b] = [(tilt * Math.PI) / 180, (turn * Math.PI) / 180];
  return [Math.sin(a) * Math.cos(b), Math.sin(a) * Math.sin(b), Math.cos(a)];
};
/** `v` turned by `angle` about the unit vector `k`. */
const turned = (v, k, angle) => {
  const [c, s] = [Math.cos(angle), Math.sin(angle)];
  const along = (1 - c) * (k[0] * v[0] + k[1] * v[1] + k[2] * v[2]);
  return [v[0] * c + (k[1] * v[2] - k[2] * v[1]) * s + k[0] * along, v[1] * c + (k[2] * v[0] - k[0] * v[2]) * s + k[1] * along, v[2] * c + (k[0] * v[1] - k[1] * v[0]) * s + k[2] * along];
};

class Teleporting {
  t = 0;
  n = 0; // runs drawn, one ahead of those that are over
  passed = 0;
  answers = [0, 0, 0, 0];
  results = {}; // quality and what Bob does → runs, and how many arrived
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.#take(params);
    this.#run();
  }
  #take(params) {
    this.params = params;
    this.v = arrowOf(params);
    this.arrows = qm.teleport.arrows(this.v, { quality: params.quality / 100 });
    this.every = Math.max(1, Math.round(params.rate * SHOWN));
  }
  /** Another state, pair or pace: the count starts afresh, and the chart keeps what other pairs gave. */
  set(params, changed) {
    const count = changed.some((k) => k !== "rate");
    this.#take(params);
    if (count) {
      this.passed = 0;
      this.answers = [0, 0, 0, 0];
      this.from = this.n - 1;
      const { answer } = this.now;
      this.now = this.#check(answer);
    }
    return true;
  }
  /** Bob's qubit is measured along the arrow that was sent. Does it come out as that state would? */
  #check(answer) {
    const { arrows, params, v } = this;
    const held = params.bits === "use" ? qm.teleport.fix(arrows[answer], answer) : arrows[answer];
    const chance = (1 + held[0] * v[0] + held[1] * v[1] + held[2] * v[2]) / 2;
    return { answer, passed: this.random() < chance };
  }
  #run() {
    this.now = this.#check(Math.floor(this.random() * 4));
    this.n++;
    if (this.shown === undefined || (this.n - 1) % this.every === 0) this.shown = this.now.answer;
  }
  advance(by) {
    this.t += by;
    while (this.n <= Math.floor(this.t + 1e-9)) {
      const { answer, passed } = this.now;
      this.answers[answer]++;
      this.passed += passed;
      const { quality, bits } = this.params;
      const it = (this.results[`${quality} ${bits}`] ??= { quality: quality / 100, bits, runs: 0, passed: 0 });
      it.runs++;
      it.passed += passed;
      this.#run();
    }
  }
  frame() {
    const { t, n, from = 0, every, shown, v, arrows, answers, passed, params, results } = this;
    const runs = n - 1 - from;
    const s = (t / every) % 1;
    const told = params.bits === "use";
    const axis = AXES[shown];
    const spun = s <= STEPS.turn ? 0 : Math.min(1, (s - STEPS.turn) / (STEPS.there - STEPS.turn));
    const quality = params.quality / 100;
    const mean = (passed + 1) / (runs + 2);
    return {
      s, answer: s >= STEPS.ask ? shown : null, v, arrows, runs, answers: answers.slice(), share: runs > 0 ? passed / runs : null, error: Math.sqrt((mean * (1 - mean)) / (runs + 3)),
      held: told && s >= STEPS.turn ? (axis ? turned(arrows[shown], axis, Math.PI * spun * spun * (3 - 2 * spun)) : arrows[shown]) : null,
      expected: told ? qm.teleport.fidelity(quality) : 0.5, quality,
      results: Object.values(results).filter((r) => r.bits === params.bits && r.runs >= 20).map(({ quality, runs, passed }) => {
        const p = (passed + 1) / (runs + 2);
        return { quality, value: passed / runs, error: Math.sqrt((p * (1 - p)) / (runs + 3)) };
      }),
    };
  }
}

/** One run, step by step. What Bob ends up with is only as good as the pair: his arrow has the direction of Alice's and `quality` of its length. */
function slowly(s, answer, quality) {
  const whole = quality > 0.995;
  if (s < STEPS.ask) {
    // White noise leaves a pair entangled only while more than a third of its correlation is left.
    const pair = whole ? "an entangled pair" : quality > 1 / 3 ? "a worn pair, which is still entangled" : quality ? "a pair too worn to be entangled" : "a pair that is nothing but noise";
    return `Alice has a qubit in a state that she does not know. She and Bob each hold half of ${pair}, and neither half has an arrow of its own.`;
  }
  if (s < STEPS.send) {
    return `Alice measures her qubit together with her half of the pair. Her arrow is gone: a quantum state can be moved, but never copied. ${
      whole ? "Bob's qubit is now one of four arrows." : quality ? "Bob's qubit is now one of four arrows, all of them shorter than hers was." : "Nothing of it has reached Bob's qubit, which still has no arrow."}`;
  }
  if (s < STEPS.turn) {
    return `Her answer is one of four, so two bits hold it: ${BITS[answer]}. They travel to Bob like any message, no faster than light. ${
      quality ? "Until then he cannot tell his four arrows apart." : "This time there is nothing for them to put right."}`;
  }
  const does = answer === 0 ? "so Bob does nothing" : `so Bob gives his qubit half a turn about ${"zxy"[answer - 1]}`;
  const has = whole ? (answer === 0 ? "His arrow is already the one that Alice had." : "Now it is the state that Alice had.")
    : quality ? `His arrow ${answer === 0 ? "already points" : "now points"} as Alice's did, but it has only ${Math.round(100 * quality)}% of the length. The noise of the pair stays in it.`
      : "It makes no difference. His qubit has no arrow, and the check is a coin toss.";
  return `The bits say ${BITS[answer]}, ${does}. ${has}`;
}

const it_ = define({
  name: "teleportation",
  title: "Teleportation",
  thumb: { from: 0, to: 1, seconds: 7, hold: 0.6, width: 640 },
  line: "Send an unknown quantum state across with one shared pair and two bits.",
  params: {
    tilt: range("Tilt of Alice's arrow", [0, 180, 5], 60, { text: (v) => `${Math.round(v)}°` }),
    turn: range("Its phase", [0, 355, 5], 130, { text: (v) => `${Math.round(v)}°` }),
    quality: range("Quality of the shared pair", [0, 100, 1], 100, { text: (v) => `${Math.round(v)}%` }),
    bits: choice("When the two bits arrive", [["use", "Bob does what they say"], ["ignore", "Bob never hears them"]], "use"),
    rate: choice("Runs each second", [[1 / SHOWN, "One at a time"], [50, "50"], [2000, "2,000"]], 1 / SHOWN),
  },
  presets: { "A worn-out pair": { quality: 33, rate: 2000 }, "Cut the line": { bits: "ignore", rate: 2000 } },
  clock: { unit: "runs", step: 0.1, pace: (p) => p.rate },
  still: 60.72,
  simulate: (p, more) => new Teleporting(p, more),
  readings: ({ runs, share, error, expected, quality }) => ({ runs, share, error, expected, quality }),

  pictures: {
    stage: canvas(draw, {
      home: () => ({ yaw: 2.6, pitch: 0.3 }),
      low: -1.2,
      high: 1.2,
      label: "Two balls. On the left Alice's qubit as an arrow, on the right Bob's. A shared pair links them, and two bits travel along a wire. At the end Bob's arrow points as Alice's did. Arrow keys turn both.",
    }),
    chart: canvas(chart, { label: "How well the state arrives, against the quality of the pair, with the best that works without a pair" }),
  },

  words: [STORY, "Nothing travels but the two bits, and they say nothing about the state: all four answers are equally likely whatever Alice sends. Until they arrive Bob's qubit is pure chance to him, so this is never faster than light."],
  tell: ({ s, answer, runs, share, error, expected, answers, quality }, p) => {
    const slow = p.rate < 1;
    return {
      story: p.bits === "ignore"
        ? `${quality ? "Without the two bits Bob has one of four arrows and no way to know which. Over many runs they cancel out." : "Nothing is left of the link between the pair, and the two bits never arrive."} Whatever he measures, he gets a coin toss, and Alice's state has not reached him.`
        : !slow
          ? quality < 1 / 3 + 0.005
            ? "This pair is so worn that Alice might as well measure her qubit and phone Bob the result. A pair has to be better than this to be of any use."
            : quality < 0.995
              ? "A worn pair makes Bob's arrow shorter than Alice's was. Some runs then fail the check, and more often the worse the pair is."
              : "With a perfect pair the state arrives every time. Each run is checked by measuring Bob's qubit along the arrow that Alice sent."
          : slowly(s, answer, quality),
      figure: [share === null ? "–" : percent(share), share === null ? "of runs pass the check, once the first ends" : `of runs pass the check, ± ${(100 * error).toFixed(1)}%`],
      key: "Line: expected. Dots: runs so far, for each pair that was tried. Dashed: two thirds, the best on average with no pair at all.",
      rows: [
        ["Expected", percent(expected)],
        ["Alice's answers 00, 01, 10, 11", runs ? answers.map((a) => `${Math.round((100 * a) / runs)}%`).join(", ") : "–"],
        ["Length of Bob's arrow before the bits", "0"],
        ["and after", p.bits === "use" ? quality.toFixed(2) : "0"],
        ["Runs", count(runs)],
      ],
    };
  },
  notes: [
    ["The steps", "The pair starts as (|00⟩ + |11⟩)/√2. Alice's measurement asks which of the four entangled states of this kind her two qubits are in. Each answer leaves Bob's qubit turned by nothing, or by half a turn about z, x or y. Bennett and others proposed it in 1993 (Physical Review Letters 70, 1895)."],
    ["The pair", "Its quality is the share of its correlation that is left after white noise. Bob's arrow then has that share of its length, and the state arrives with a fidelity of (1 + quality)/2. Measuring the qubit and telling Bob the result reaches 2/3 on average over all states, so a pair helps only above a quality of 1/3."],
    ["The check", "Each run ends with Bob's qubit measured along the arrow that was sent, and each outcome is drawn from the quantum probability. Alice's answers are drawn with equal chance, as the state of the three qubits has it. The gates and the measurement are perfect."],
  ],
});

function draw(c, { frame, params, angle, theme, w, h, keep, room }) {
  const { s, answer, v, arrows, held } = frame;
  const fast = params.rate > 1;
  const small = w < 620;
  const stacked = w < 0.95 * h;
  const bottom = h - room;
  const radius = stacked ? Math.min(w * 0.27, bottom * 0.16) : Math.min(w * 0.17, bottom * 0.34, 210);
  const [ax, ay] = stacked ? [w * 0.5, bottom * 0.07 + 24 + radius] : [Math.max(w * 0.2, radius * 1.25), bottom * 0.52];
  const [bx, by] = stacked ? [w * 0.5, bottom - 24 - radius * 1.12] : [w - ax, ay];
  const size = small ? 15 : 17;
  c.textBaseline = "middle";
  for (const [name, x, y, part] of [["Alice", ax, ay, "alice"], ["Bob", bx, by, "bob"]]) {
    const ball = new Globe(angle, [x, y], radius);
    ball.skin(c, { theme, keep: (keep[part] ??= {}) });
    ball.circles(c, theme);
    ball.letters(c, theme, [["|0⟩", [0, 0, 1], 1.14], ["|1⟩", [0, 0, -1], 1.14]], size);
    c.font = `${small ? 13 : 15}px ${SANS}`;
    c.fillStyle = theme.soft;
    c.textAlign = "left";
    if (stacked) c.fillText(name, 14, y);
    else {
      c.textAlign = "center";
      c.fillText(name, x, y - radius * 1.14 - 26);
    }
    if (part === "alice") {
      if (answer === null) ball.arrow(c, theme, v, { tip: small ? 7 : 9 });
      else { // where it was
        const fade = Math.max(0, 1 - (s - STEPS.ask) / 0.06);
        if (fade > 0) ball.arrow(c, theme, v, { strength: fade, tip: small ? 7 : 9 });
        disc(c, x, y, 4, theme.soft);
      }
    } else if (held) ball.arrow(c, theme, held, { tip: small ? 7 : 9 });
    else if (answer !== null) {
      const come = Math.min(1, (s - STEPS.ask) / 0.05);
      for (const a of arrows) ball.arrow(c, theme, a, { strength: 0.5 * come, tip: small ? 5 : 6, width: 2 });
      disc(c, x, y, 4, theme.strong);
    } else disc(c, x, y, small ? 5 : 6, theme.strong);
  }

  // The pair that they share, while it lasts, and the wire for the bits.
  const gap = radius * 1.32;
  const ends = stacked ? [[ax, ay + gap], [bx, by - gap]] : [[ax + gap, ay], [bx - gap, by]];
  const at = (u, off) => [ends[0][0] + u * (ends[1][0] - ends[0][0]) + (stacked ? off : 0), ends[0][1] + u * (ends[1][1] - ends[0][1]) + (stacked ? 0 : off)];
  const pair = (stacked ? -0.16 * w : -0.16 * bottom);
  const wire = -pair * 0.8;
  c.font = `13px ${SANS}`;
  const linked = Math.max(0, 1 - Math.max(0, s - STEPS.ask) / 0.05) * (0.25 + 0.75 * frame.quality);
  const wave = Array.from({ length: 81 }, (_, i) => at(i / 80, pair + (small ? 5 : 8) * Math.sin((i / 80) * 10 * Math.PI) * Math.sin((Math.PI * i) / 80)));
  if (linked > 0) {
    polyline(c, wave, theme.veil(0.85 * linked), 2);
    for (const u of [0, 1]) glow(c, ...at(u, pair), small ? 10 : 16, theme);
  }
  const word = (text, off, side) => {
    c.fillStyle = theme.soft;
    c.textAlign = stacked ? (side < 0 ? "right" : "left") : "center";
    c.fillText(text, ...(stacked ? [ends[0][0] + off + side * 24, (ends[0][1] + ends[1][1]) / 2] : [w / 2, ay + off + side * 24]));
  };
  if (linked > 0.05) word(small ? "pair" : "one shared pair", pair, -1);
  const cut = params.bits === "ignore";
  polyline(c, [at(0, wire), at(cut ? 0.55 : 1, wire)], theme.rule, 1.5);
  if (cut) polyline(c, [at(0.7, wire), at(1, wire)], theme.rule, 1.5);
  word(cut ? "wire cut" : small ? "two bits" : "two ordinary bits", wire, 1);
  if (answer !== null && !fast && s < STEPS.turn + 0.02) {
    const u = Math.min(Math.max((s - STEPS.send) / (STEPS.turn - STEPS.send), 0), cut ? 0.5 : 1);
    const [x, y] = at(u, wire);
    const half = small ? 13 : 17;
    c.fillStyle = theme.paper;
    c.fillRect(x - half, y - half * 0.75, 2 * half, 1.5 * half);
    c.strokeStyle = theme.strong;
    c.lineWidth = 1.5;
    c.strokeRect(x - half, y - half * 0.75, 2 * half, 1.5 * half);
    c.fillStyle = theme.ink;
    c.textAlign = "center";
    c.fillText(BITS[answer], x, y + 0.5);
  }
}

function chart(c, { frame: { results, quality }, params, w, h, theme }) {
  const [x, y] = [(q) => 6 + q * (w - 12), (f) => h - 6 - ((f - 0.4) / 0.62) * (h - 12)];
  polyline(c, [[0, y(0.4) + 5], [w, y(0.4) + 5]], theme.rule, 1);
  polyline(c, [[0, y(CLASSICAL)], [w, y(CLASSICAL)]], theme.soft, 1.5, [5, 5]);
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.fillText("no pair needed", 4, y(CLASSICAL) - 6);
  c.textAlign = "right";
  c.fillText("a perfect pair", w - 4, h - 10);
  const line = (q) => (params.bits === "use" ? qm.teleport.fidelity(q) : 0.5);
  polyline(c, [[x(0), y(line(0))], [x(1), y(line(1))]], theme.strong, 1.5);
  polyline(c, [[x(quality), 0], [x(quality), h]], theme.line, 1);
  for (const r of results) {
    polyline(c, [[x(r.quality), y(Math.min(r.value + r.error, 1.02))], [x(r.quality), y(Math.max(r.value - r.error, 0.4))]], theme.strong, 1.5);
    disc(c, x(r.quality), y(Math.max(r.value, 0.4)), 4, theme.strong);
  }
}
return { default: it_, SHOWN, STEPS, BITS, arrowOf, Teleporting };
})();

// demos/zeno.js
const m_demos_zeno_js = (() => {
// Many atoms at once, each asked at every look whether it is still where it started. In greys: only counts here.

const qm = m_js_qmkit_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { SANS, count, disc, percent, polyline } = m_demos_kit_draw_js;
const { canvas } = m_demos_kit_pictures_js;

const ATOMS = 400;
const LASTS = 2; // how long a decaying atom is followed, in lifetimes of the golden rule at zero detuning
const MOST = 200; // looks in a round at most

/** The chance that an atom found in place is found there again after a share s of the round. */
const staying = (p) => {
  if (p.kind === "driven") return (s) => Math.cos((Math.PI * s) / 2) ** 2;
  const decay = qm.zeno.decay({ rate: 1, width: p.width, detuning: p.detuning });
  return (s) => decay.survival(LASTS * s);
};

class Watched {
  t = 0; // in rounds
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.results = {}; // looks in a round → how many atoms were followed, and how many never left
    this.params = params;
    this.#round();
  }
  #round() {
    this.stay = staying(this.params);
    this.once = this.stay(1 / this.params.looks);
    this.done = 0;
    this.here = new Uint8Array(ATOMS).fill(1); // found in place at the last look
    this.never = new Uint8Array(ATOMS).fill(1); // found in place at every look
    this.marks = [[0, 1, 1]];
  }
  /** Another number of looks starts a new round, and keeps what earlier rounds found. */
  set(params, changed) {
    if (!changed.every((k) => k === "looks" || (params.kind === "driven" && k !== "kind"))) return false;
    this.params = params;
    this.t = Math.ceil(this.t - 1e-9);
    this.#round();
    return true;
  }
  advance(by) {
    const to = this.t + by;
    const { looks } = this.params;
    for (;;) {
      const round = Math.floor(this.t + 1e-9);
      const next = round + (this.done + 1) / looks;
      if (next > to + 1e-9) break;
      this.#look();
      this.t = next;
      if (this.done < looks) continue;
      const it = (this.results[looks] ??= { atoms: 0, never: 0, here: 0 });
      it.atoms += ATOMS;
      it.never += this.never.reduce((s, v) => s + v, 0);
      it.here += this.here.reduce((s, v) => s + v, 0);
      this.last = { here: this.here, never: this.never, marks: this.marks };
      this.#round();
    }
    this.t = Math.max(to, this.t);
  }
  #look() {
    const { kind, looks } = this.params;
    this.done++;
    for (let i = 0; i < ATOMS; i++) {
      // A driven atom found in the other state may be driven back. A decayed one has lost its energy for good.
      const chance = this.here[i] ? this.once : kind === "driven" ? 1 - this.once : 0;
      this.here[i] = this.random() < chance ? 1 : 0;
      this.never[i] &= this.here[i];
    }
    const mean = (a) => a.reduce((s, v) => s + v, 0) / ATOMS;
    this.marks.push([this.done / looks, mean(this.never), mean(this.here)]);
  }
  frame() {
    const { params, t, stay, results } = this;
    const { looks } = params;
    const s = t - Math.floor(t + 1e-9);
    // Just after the end of a round there is nothing to see yet, so the end stays in view for a moment.
    const old = this.last && s < 0.06 ? this.last : null;
    const { here, never, marks } = old ?? this;
    const tally = Object.entries(results).map(([n, { atoms, never, here }]) => {
      const mean = (never + 1) / (atoms + 2);
      return { looks: +n, atoms, value: never / atoms, back: here / atoms, error: Math.sqrt((mean * (1 - mean)) / (atoms + 3)) };
    });
    return {
      s: old ? 1 : Math.max(s, 0), here: Array.from(here), never: Array.from(never), marks, looks, tally, alone: stay(1), expected: this.once ** looks,
      ends: Array.from({ length: 61 }, (_, i) => Math.round(MOST ** (i / 60))).filter((v, i, a) => v !== a[i - 1]).map((n) => [n, stay(1 / n) ** n]),
      free: Array.from({ length: 81 }, (_, i) => [i / 80, stay(i / 80)]),
      between: Array.from({ length: 13 }, (_, i) => stay(i / 12 / looks)),
      golden: params.kind === "driven" ? null : Math.exp(-LASTS * qm.zeno.decay({ rate: 1, width: params.width, detuning: params.detuning }).golden),
      back: params.kind === "driven" ? qm.zeno.population({ n: looks }) : null,
    };
  }
}

const decays = (p) => p.kind === "decay";

const it_ = define({
  name: "zeno",
  title: "Quantum Zeno",
  line: "Look at an atom often enough and it hardly ever leaves.",
  thumb: { from: 0, to: 1, hold: 1 },
  params: {
    kind: choice("The atoms", [["driven", "Driven from one state to another"], ["decay", "Left to decay"]], "driven"),
    looks: range("Looks in each round", [1, MOST, 1], 8),
    width: range("Width of the band it decays into", [0.2, 20, 0.2], 2, { text: (v) => `${v.toFixed(1)} Γ`, off: (p) => !decays(p) }),
    detuning: range("How far off its centre", [0, 10, 0.2], 0, { text: (v) => `${v.toFixed(1)} Γ`, off: (p) => !decays(p) }),
  },
  presets: {
    "Freeze it": { kind: "driven", looks: 100 },
    "Short memory": { kind: "decay", looks: 3, width: 20, detuning: 0 },
    "Speed it up": { kind: "decay", looks: 6, width: 1, detuning: 6 },
  },
  clock: { unit: "rounds", step: 1, pace: () => 0.28 },
  still: 0.8,
  print: 1,
  simulate: (p, { random }) => new Watched(p, { random }),
  readings: ({ looks, expected, alone, tally, golden }) => ({ looks, expected, alone, golden, measured: tally.find((r) => r.looks === looks)?.value ?? null }),

  pictures: {
    stage: canvas(draw, { label: "Four hundred atoms, bright while they have been found in place at every look, and beside them the share that never left, against time." }),
    chart: canvas(chart, { label: "Share that never left by the end of a round, against how often it was looked at" }),
  },

  words: [STORY, "Each look asks only one thing: are you still there? A yes puts the atom back at the start of its curve, where the curve is flat. That is the whole trick, and it needs a curve that starts flat."],
  tell: ({ looks, expected, alone, tally, golden, back }, p) => {
    const it = tally.find((r) => r.looks === looks);
    const faster = expected < alone - 0.02;
    return {
      story: !decays(p)
        ? looks === 1
          ? "Left alone for the whole round, every atom goes over to the other state. Look once at the end, and none is left."
          : looks < 20
            ? `Between looks each atom starts to turn over, but only a little. Being asked ${looks} times, more of them never make it.`
            : "Asked this often, hardly any atom ever leaves, though the drive is on all the time."
        : faster
          ? "Here looking speeds the decay up. The band lies off to one side, and looks at this pace blur the atom's energy enough to reach it. This is the anti-Zeno effect."
          : looks === 1
            ? "One look, at the end, finds the decay as it runs by itself. Add looks along the way to see what they do."
            : expected < alone + 0.04
              ? "These looks change next to nothing. The curve is flat only for as long as the band remembers the atom, and they come later than that. A decay that has settled into its steady rate cannot be slowed by looking."
            : "The band remembers the atom for a while, and for that long the decay has not settled into its steady rate. Looks inside that time keep sending it back to the slow start.",
      figure: [it ? percent(it.value) : "–", it ? `never left, ± ${(100 * it.error).toFixed(1)}%, from ${count(it.atoms)} atoms` : "never left, once the first round ends"],
      key: `Share that never left, against looks in a round, from 1 to ${MOST}. Dots: rounds so far. Line: closed form.${decays(p) ? " Dashed: a decay with no memory, which no looking can change." : ""}`,
      rows: [
        ["Closed form for this many looks", percent(expected)],
        ["With one look, at the end", percent(alone)],
        ["In place at the last look, returns included", back === null ? null : `${it ? percent(it.back) : "–"}, expected ${percent(back)}`],
        ["Steady decay without memory", golden === null ? null : percent(golden)],
      ],
    };
  },
  notes: [
    ["Driven atoms", "A steady resonant drive turns the atom over once in a round, so the chance to be in place falls as cos² of the elapsed angle. With N equal looks, it is found in place every time with probability cos²ᴺ(π/2N). Itano and others measured the populations at the end, which also count atoms that left and came back (Physical Review A 41, 2295, 1990)."],
    ["Decaying atoms", "The atom is coupled to a band with a Lorentz profile, for which the decay is known exactly. Γ is the rate for a wide band at its centre, and a round lasts 2/Γ. The width of the band is one over its memory. An atom found decayed stays so."],
    ["What a look is", "An ideal, instant yes or no. Each answer is drawn at random with the quantum probability. Nothing disturbs the atom beyond the answer itself, and the answers need not be read by anyone. Whether looking slows a decay or speeds it up is worked out by Kofman and Kurizki, Nature 405, 546 (2000)."],
  ],
});

function draw(c, { frame, w, h, theme, room }) {
  const { here, never, marks, looks, s, free, between } = frame;
  const small = w < 620;
  const stacked = w < 1.2 * h;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - 30 - room;
  const top = 28;
  const side = stacked ? Math.min((bottom - top) * 0.5, w - 2 * gutter) : Math.min(bottom - top, (w - 2 * gutter) * 0.4);
  const box = { x: stacked ? (w - side) / 2 : gutter, y: stacked ? top : top + (bottom - top - side) / 2, size: side };
  const across = Math.sqrt(ATOMS);
  const cell = side / across;
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  c.fillText(`${ATOMS} atoms`, box.x, box.y - 10);
  for (let i = 0; i < ATOMS; i++) {
    const [x, y] = [box.x + ((i % across) + 0.5) * cell, box.y + (Math.floor(i / across) + 0.5) * cell];
    if (never[i]) disc(c, x, y, cell * 0.34, theme.strong);
    else if (here[i]) disc(c, x, y, cell * 0.28, theme.rule);
    else disc(c, x, y, cell * 0.26, null, theme.rule, 1);
  }

  const left = stacked ? gutter + 36 : box.x + side + (small ? 52 : 100);
  const right = w - gutter - 6;
  const roof = stacked ? box.y + side + 40 : top;
  const [x, y] = [(v) => left + v * (right - left), (v) => bottom - v * (bottom - roof)];
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  c.textBaseline = "middle";
  for (const v of [0, 0.5, 1]) {
    c.fillText(`${100 * v}%`, left - 8, y(v));
    polyline(c, [[left, y(v)], [right, y(v)]], theme.line, 1);
  }
  c.textAlign = "left";
  c.textBaseline = "alphabetic";
  c.fillText("Never left, during a round", left, roof - 10);
  // Left alone, the chance runs down this curve to the end.
  polyline(c, free.map(([a, b]) => [x(a), y(b)]), theme.soft, 1.5, [5, 5]);
  // Looked at, it starts afresh on the same curve at every look.
  let kept = 1;
  const steps = [];
  for (let i = 0; i < looks; i++) {
    between.forEach((v, j) => steps.push([x((i + j / 12) / looks), y(kept * v)]));
    kept *= between[12];
  }
  polyline(c, steps, theme.soft, 1.5);
  if (looks <= 40) for (let i = 1; i <= looks; i++) polyline(c, [[x(i / looks), bottom], [x(i / looks), bottom + 6]], i / looks <= s + 1e-9 ? theme.strong : theme.rule, 2);
  polyline(c, [[left, bottom], [right, bottom]], theme.rule, 1);
  if (s > 0) polyline(c, [[x(s), roof], [x(s), bottom]], theme.rule, 1);
  const line = marks.flatMap(([a, v], i) => (i ? [[x(a), y(marks[i - 1][1])], [x(a), y(v)]] : [[x(a), y(v)]]));
  polyline(c, [...line, [x(Math.max(s, marks.at(-1)[0])), y(marks.at(-1)[1])]], theme.strong, 2.5);
  c.fillStyle = theme.soft;
  c.textAlign = "center";
  c.textBaseline = "middle";
  c.fillText(looks === 1 ? "one look, at the end" : `${looks} looks`, (left + right) / 2, bottom + 18);
}

function chart(c, { frame, params, w, h, theme }) {
  const { ends, tally, golden } = frame;
  const base = h - 6;
  const [x, y] = [(n) => 6 + (Math.log(n) / Math.log(MOST)) * (w - 12), (v) => base - v * (h - 14)];
  polyline(c, [[0, base], [w, base]], theme.rule, 1);
  if (golden !== null) polyline(c, [[0, y(golden)], [w, y(golden)]], theme.soft, 1.5, [5, 5]);
  polyline(c, ends.map(([n, v]) => [x(n), y(v)]), theme.soft, 1.5);
  for (const { looks, value, error } of tally) {
    polyline(c, [[x(looks), y(Math.min(value + error, 1))], [x(looks), y(Math.max(value - error, 0))]], theme.strong, 1.5);
    disc(c, x(looks), y(value), looks === params.looks ? 4.5 : 3, theme.strong);
  }
}
return { default: it_, ATOMS, staying, Watched };
})();

// demos/all.js
const m_demos_all_js = (() => {
// Every demo, in the order of the grid, which has a part for each `kind`. A new one is a file of its own and a line in each list here; its page follows by itself.

const bell = m_demos_bell_js.default;
const blochOscillations = m_demos_bloch_oscillations_js.default;
const bloch = m_demos_bloch_js.default;
const bowling = m_demos_bowling_js.default;
const bragg = m_demos_bragg_js.default;
const carpet = m_demos_carpet_js.default;
const cat = m_demos_cat_js.default;
const catchElectron = m_demos_catch_js.default;
const condensate = m_demos_condensate_js.default;
const eraser = m_demos_eraser_js.default;
const galton = m_demos_galton_js.default;
const ghost = m_demos_ghost_js.default;
const golf = m_demos_golf_js.default;
const grover = m_demos_grover_js.default;
const hanburyBrownTwiss = m_demos_hanbury_brown_twiss_js.default;
const hongOuMandel = m_demos_hong_ou_mandel_js.default;
const hydrogen = m_demos_hydrogen_js.default;
const interferometer = m_demos_interferometer_js.default;
const ionGate = m_demos_ion_gate_js.default;
const noughts = m_demos_noughts_js.default;
const pathIntegral = m_demos_path_integral_js.default;
const periodic = m_demos_periodic_js.default;
const referenceFrames = m_demos_reference_frames_js.default;
const sandbox = m_demos_sandbox_js.default;
const sculptor = m_demos_sculptor_js.default;
const shor = m_demos_shor_js.default;
const { aharonovBohm, doubleSlit } = m_demos_slits_js;
const squeezing = m_demos_squeezing_js.default;
const sternGerlach = m_demos_stern_gerlach_js.default;
const superposedBragg = m_demos_superposed_bragg_js.default;
const teleportation = m_demos_teleportation_js.default;
const tunnelling = m_demos_tunnelling_js.default;
const zeno = m_demos_zeno_js.default;

const demos = [
  tunnelling, doubleSlit, pathIntegral, aharonovBohm, carpet, blochOscillations, cat, hydrogen,
  bloch, zeno, bell, eraser, ghost, hongOuMandel, referenceFrames,
  grover, shor, ionGate,
  hanburyBrownTwiss, condensate, sternGerlach, squeezing, teleportation,
  sandbox, bowling, golf, galton, sculptor, catchElectron, interferometer, noughts, periodic,
  bragg, superposedBragg,
];
const find = (name) => demos.find((demo) => demo.name === name);
return { demos, find };
})();

// demos/kit/run.js
const m_demos_kit_run_js = (() => {
// A demo's simulation with its settings and its clock, and nothing to look at. It runs in a page, in a worker and in Node alike.

const { settle } = m_demos_kit_define_js;

/** Random numbers from 0 up to 1 that are the same every time for the same seed (mulberry32). */
function randomFrom(seed) {
  let a = Math.floor(seed) >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/**
 * `new Run(demo, settings, { seed })`. The clock counts in the demo's own unit, `demo.clock.unit`: pairs, passes, turns.
 * With a seed, everything it does depends only on the settings, the seed and the time, however the time was cut into frames.
 * Without one, each start is another sample.
 */
class Run {
  #sim;
  #frame = null;
  constructor(demo, given = {}, { seed = null } = {}) {
    this.demo = demo;
    this.seed = seed;
    this.params = settle(demo, given);
    this.reset();
  }
  /** Back to time 0. */
  reset() {
    this.#sim = this.demo.simulate(this.params, { random: randomFrom(this.seed ?? Math.random() * 2 ** 32) });
    this.#frame = null;
  }
  get t() {
    return this.#sim.t;
  }
  /** Where the run stops, or Infinity. */
  get end() {
    return this.#sim.end ?? this.demo.clock.end ?? Infinity;
  }
  /** How far the clock goes in a second when it plays. */
  get pace() {
    return this.demo.clock.pace(this.params, this.#sim);
  }
  /**
   * Changes some settings. Says what it took: "look" if the simulation was not concerned, "kept" if it took the change in its
   * stride, and "fresh" if it started again from time 0.
   */
  set(given) {
    const before = this.params;
    this.params = settle(this.demo, given, before);
    const changed = Object.keys(this.params).filter((k) => this.params[k] !== before[k]);
    if (changed.length) this.#frame = null;
    const deep = changed.filter((k) => !this.demo.params[k].look);
    if (!deep.length) return "look";
    const t = this.t;
    if (this.#sim.set?.(this.params, deep)) return this.t < t && this.t === 0 ? "fresh" : "kept";
    this.reset();
    return "fresh";
  }
  advance(by) {
    const to = Math.min(this.t + by, this.end);
    if (to > this.t) {
      this.#sim.advance(to - this.t);
      this.#frame = null;
    }
  }
  /** One of the demo's own steps on, a twentieth of the whole where it names none. */
  step(n = 1) {
    this.seek(this.t + n * stepOf(this.demo, this.end));
  }
  /** To a time, earlier or later. Going back starts again from 0, unless the simulation can go anywhere at once. */
  seek(t) {
    const to = Math.min(Math.max(t, 0), this.end);
    if (this.#sim.seek) {
      this.#sim.seek(to);
      this.#frame = null;
      return;
    }
    if (to < this.t) this.reset();
    this.advance(to - this.t);
  }
  /** Does something the simulation offers by name, such as measuring what waits. */
  act(name, ...rest) {
    this.#sim[name](...rest);
    this.#frame = null;
  }
  /** What there is to draw and to read now, as plain data. */
  get frame() {
    return (this.#frame ??= this.#sim.frame());
  }
  /** Makes the next frame anew, because this one has been given away. */
  spend() {
    this.#frame = null;
  }
  /** The numbers behind the picture. */
  get readings() {
    return this.demo.readings(this.frame, this.params);
  }
}
const stepOf = (demo, end) => demo.clock.step ?? (Number.isFinite(end) ? end / 20 : 1);

/**
 * A run at the other end of a line: it takes one message at a time and answers each with a frame. A view talks to one of these,
 * and it makes no difference to the view whether that is in the same thread or in a worker.
 */
function engine(find, send) {
  let run = null;
  return ({ open, reset, set, acts = [], seek, step, advance }) => {
    if (open) run = new Run(find(open.name), open.params, { seed: open.seed });
    else if (reset) run.reset();
    const fresh = (set && run.set(set) === "fresh") || Boolean(open || reset);
    for (const [name, ...rest] of acts) run.act(name, ...rest);
    if (seek !== undefined) run.seek(seek);
    if (step) run.step(step);
    if (advance) run.advance(advance);
    send({ frame: run.frame, params: run.params, t: run.t, end: run.end, pace: run.pace, fresh });
    if (run.frame.spare) run.spend();
  };
}
return { randomFrom, Run, stepOf, engine };
})();

// demos/kit/thread.js
const m_demos_kit_thread_js = (() => {
const { find } = m_demos_all_js;
function worker(demo) {
  if (typeof Worker === "undefined" || typeof Blob === "undefined" || find(demo.name) !== demo) return null;
  const url = URL.createObjectURL(new Blob(["(" + BUNDLE + ")()"], { type: "text/javascript" }));
  try {
    return new Worker(url);
  } catch {
    return null;
  } finally {
    setTimeout(() => URL.revokeObjectURL(url), 10000);
  }
}
return { worker };
})();

// demos/kit/mount.js
const m_demos_kit_mount_js = (() => {
// A demo running in a page: mount(element, demo, options) gives a View, which is all that a page, a slide or the gallery has to know.
// It keeps to its element. It sets nothing global, asks nothing of the page's styles, and destroy() leaves nothing behind.

const { settle } = m_demos_kit_define_js;
const { themeOf } = m_demos_kit_draw_js;
const { Turntable, draw: drawStill } = m_demos_kit_pictures_js;
const { engine, stepOf } = m_demos_kit_run_js;
const { worker } = m_demos_kit_thread_js;

// :where() has no weight of its own, so any rule of the page's wins over these.
const STYLE = `
:where(.qmkit-picture) { position: relative; width: 100%; height: 100%; overflow: hidden; }
:where(.qmkit-picture canvas) { display: block; width: 100%; height: 100%; touch-action: pan-y; }
:where(.qmkit-pin) { position: absolute; transform: translate(-50%, -50%); pointer-events: none; font: italic calc(19px * var(--qmkit-size, 1))/1 "STIX Two Text", "Times New Roman", serif; }
:where(.qmkit-notice) { position: absolute; inset: 0 0 auto; margin: 0; padding: 4px 8px; font: calc(14px * var(--qmkit-size, 1))/1.4 system-ui, sans-serif; }
:where(.qmkit-buttons) { position: absolute; left: 12px; right: 12px; bottom: 12px; display: flex; flex-wrap: wrap; gap: 8px; pointer-events: none; }
:where(.qmkit-buttons button) { pointer-events: auto; min-height: 44px; padding: 0 16px; font: 15px system-ui, sans-serif; color: inherit; background: none; border: 1px solid currentcolor; border-radius: 6px; cursor: pointer; }
:where(.qmkit-buttons.qmkit-tools) { top: 12px; bottom: auto; }
:where(.qmkit-buttons button[aria-pressed="true"], .qmkit-buttons button.qmkit-main) { color: var(--qmkit-paper); background: var(--qmkit-ink); }
:where(.qmkit-buttons button:disabled) { opacity: 0.4; cursor: default; }
:where(.qmkit-buttons button.qmkit-hold) { touch-action: none; user-select: none; -webkit-user-select: none; -webkit-touch-callout: none; }
:where(.qmkit-caption) { margin: 0.5em 0 0; font: calc(14px * var(--qmkit-size, 1))/1.45 system-ui, sans-serif; }
:where(.qmkit-picture, .qmkit-buttons, .qmkit-caption) [hidden], :where(.qmkit-notice)[hidden] { display: none; }`;

const make = (tag, name, parent, text) => {
  const e = document.createElement(tag);
  e.className = name;
  if (text !== undefined) e.textContent = text;
  parent?.append(e);
  return e;
};

/** One picture of a view, in an element of its own. */
class Shown {
  #gone = new AbortController();
  #pins = [];
  #size = "";
  constructor(view, element, name, { units = null, hands = true, notices = true, yaw = null, pitch = null, above = false }) {
    const picture = view.demo.pictures[name];
    if (!picture) throw new RangeError(`demo ${view.demo.name}: its pictures are ${Object.keys(view.demo.pictures).join(", ")}, not "${name}"`);
    Object.assign(this, { view, picture, units, hands, dirty: true, keep: {}, room: 0, head: 0 });
    this.style = make("style", "", element, STYLE);
    this.box = make("div", "qmkit-picture", element);
    this.canvas = make("canvas", "", this.box);
    this.canvas.setAttribute("role", "img");
    this.canvas.setAttribute("aria-label", picture.label ?? view.demo.title);
    this.drawn = picture.live(this.canvas, () => (this.dirty = true));
    if (picture.home) {
      this.table = Object.assign(new Turntable(picture), { yaw, pitch, above: +above, goal: +above });
    }
    this.turns = Boolean(this.table && !this.drawn.flat);
    this.notice = make("p", "qmkit-notice", this.box);
    this.notice.hidden = true;
    if (this.drawn.flat) {
      this.canvas.setAttribute("aria-label", picture.flatLabel ?? picture.label);
      if (notices && picture.flatNotice) this.#say(picture.flatNotice);
    }
    if (hands) this.#hands();
  }
  #say(text) {
    this.notice.textContent = text;
    this.notice.hidden = false;
  }
  #hands() {
    const { canvas, picture, view } = this;
    const { signal } = this.#gone;
    const on = (type, f) => canvas.addEventListener(type, f, { signal });
    if (picture.hand) this.#hand(picture.hand, on);
    if (picture.touch) {
      const go = (e) => {
        const r = canvas.getBoundingClientRect();
        const { w, h } = this.#points();
        const t = picture.touch(((e.clientX - r.left) / r.width) * w, ((e.clientY - r.top) / r.height) * h, { ...view.shown, w, h, end: view.end });
        if (t !== null) view.seek(t);
        return t !== null;
      };
      let held = false;
      canvas.style.cursor = picture.cursor ?? "crosshair";
      on("pointerdown", (e) => {
        if (e.pointerType === "touch") return; // a finger's drag is a scroll; its tap comes as a click
        held = go(e);
        if (!held) return;
        canvas.setPointerCapture(e.pointerId);
        view.hold(true);
      });
      on("pointermove", (e) => held && go(e));
      on("click", go);
      for (const end of ["pointerup", "pointercancel"]) on(end, () => (held = false, view.hold(false)));
    }
    if (!this.turns) return;
    canvas.tabIndex = 0;
    canvas.style.cursor = "grab";
    let from = null;
    on("pointerdown", (e) => {
      if (this.busy) return; // a hand of the picture's own took it
      from = [e.clientX, e.clientY];
      canvas.setPointerCapture(e.pointerId);
      canvas.style.cursor = "grabbing";
    });
    on("pointermove", (e) => {
      if (!from) return;
      this.turn((from[0] - e.clientX) * 0.006, e.pointerType === "touch" ? 0 : (e.clientY - from[1]) * 0.005);
      from = [e.clientX, e.clientY];
    });
    for (const end of ["pointerup", "pointercancel"]) on(end, () => (from = null, canvas.style.cursor = "grab"));
    on("keydown", (e) => {
      if (e.defaultPrevented) return;
      const by = { ArrowLeft: [0.1, 0], ArrowRight: [-0.1, 0], ArrowUp: [0, 0.07], ArrowDown: [0, -0.07] }[e.key];
      if (!by || e.altKey || e.ctrlKey || e.metaKey) return;
      e.preventDefault();
      this.turn(...by);
    });
  }
  /** What a picture lets a hand do on it: draw, throw, aim. See `hand` in pictures.js. */
  #hand(hand, on) {
    const { canvas, view } = this;
    canvas.tabIndex = 0;
    canvas.style.cursor = hand.cursor ?? "crosshair";
    canvas.style.touchAction = hand.scroll ? "pan-y" : "none";
    const tell = (name, what) => {
      if (!hand[name] || !view.shown) return false;
      const state = { ...view.shown, params: view.params, ...this.#points(), room: this.room, head: this.head, keep: this.keep, floor: (x, y) => this.#floor(x, y) };
      const took = hand[name](what, state, view);
      if (took !== false) this.dirty = true;
      return took !== false;
    };
    const spot = (e) => {
      const r = canvas.getBoundingClientRect();
      const { w, h } = this.#points();
      return { x: ((e.clientX - r.left) / r.width) * w, y: ((e.clientY - r.top) / r.height) * h, touch: e.pointerType === "touch" };
    };
    on("pointerdown", (e) => {
      if (this.busy || (e.button ?? 0) > 0) return;
      this.busy = tell("down", spot(e));
      if (this.busy) canvas.setPointerCapture(e.pointerId);
      this.finger = e.pointerId;
    });
    on("pointermove", (e) => {
      if (this.busy ? e.pointerId === this.finger : e.pointerType !== "touch") tell(this.busy ? "move" : "over", spot(e));
    });
    const end = (name) => (e) => {
      if (!this.busy || e.pointerId !== this.finger) return;
      this.busy = false;
      tell(name, spot(e));
    };
    on("pointerup", end("up"));
    on("pointercancel", end("cancel"));
    on("pointerleave", () => !this.busy && tell("leave", null));
    on("blur", () => tell("leave", null));
    // A finger that has taken hold of something must not scroll the page too. pointerdown comes first, so that is known by now.
    if (hand.scroll === "free") {
      for (const type of ["touchstart", "touchmove"]) canvas.addEventListener(type, (e) => this.busy && e.cancelable && e.preventDefault(), { signal: this.#gone.signal, passive: false });
    }
    let pressed = null;
    on("keydown", (e) => {
      if (e.altKey || e.ctrlKey || e.metaKey) return;
      // Held down, an arrow goes on moving. Any other key does its thing once, and must not scroll the page meanwhile.
      const again = e.repeat && !e.key.startsWith("Arrow");
      if (again ? e.key !== pressed : !tell("key", e.key)) return;
      pressed = e.key;
      e.preventDefault();
    });
  }
  /** The point of the floor that shows at a point of a picture with depth, or null. */
  #floor(x, y) {
    const { w, h } = this.#points();
    return this.drawn.floor?.(x / w, y / h) ?? null;
  }
  turn(dx, dy) {
    if (this.table?.turn(dx, dy)) this.dirty = true;
  }
  #points() {
    const [cw, ch] = [this.canvas.clientWidth, this.canvas.clientHeight];
    const w = this.units ?? cw;
    return { w, h: (w * ch) / Math.max(cw, 1) };
  }
  tick(seconds) {
    const { canvas, table, picture, view } = this;
    const ratio = Math.min(devicePixelRatio || 1, picture.dense ?? 2);
    const [width, height] = [canvas.clientWidth, canvas.clientHeight].map((v) => Math.max(1, Math.round(v * ratio)));
    if (canvas.width !== width || canvas.height !== height) {
      Object.assign(canvas, { width, height });
      this.dirty = true;
    }
    if (table?.advance(seconds)) this.dirty = true;
    if (view.playing && this.turns && picture.spin && table.yaw !== null) this.turn(seconds * picture.spin, 0);
    if (this.dirty && view.shown) this.draw();
  }
  draw() {
    const { canvas, view, table, picture } = this;
    const { w, h } = this.#points();
    if (!w || !h) return; // nothing to see yet, so it stays due
    this.dirty = false;
    const state = { ...view.shown, w, h, theme: view.theme, keep: this.keep, still: false, hands: this.hands, room: this.room, head: this.head, ratio: canvas.width / w };
    if (table) {
      state.home = picture.home(w / h, state);
      state.angle = table.angles(state.home);
    }
    const pins = this.drawn.draw(state) ?? [];
    if (this.drawn.failed && this.notice.hidden) this.#say("This picture's graphics did not start in this browser.");
    const size = `${this.units ? (canvas.clientWidth / this.units).toFixed(4) : 1} ${view.theme.name}`;
    if (size !== this.#size) {
      this.#size = size;
      this.box.style.setProperty("--qmkit-size", size.split(" ")[0]);
      this.box.style.setProperty("--qmkit-ink", view.theme.ink);
      this.box.style.setProperty("--qmkit-paper", view.theme.paper);
      this.box.style.color = view.theme.ink;
      this.box.style.background = view.theme.paper;
      this.notice.style.color = view.theme.soft;
    }
    // Words in the picture keep clear of a notice, which lies along the top.
    const under = this.notice.hidden || !pins.length ? 0 : this.notice.offsetTop + this.notice.offsetHeight;
    pins.forEach(({ text, at: [x, y] }, i) => {
      const pin = (this.#pins[i] ??= make("span", "qmkit-pin", this.box, text));
      if (pin.textContent !== text) pin.textContent = text;
      pin.hidden = Math.min(x, y, 1 - x, 1 - y) < 0;
      pin.style.left = `${(100 * x).toFixed(2)}%`;
      pin.style.top = under ? `max(${(100 * y).toFixed(2)}%, ${under}px + 0.6em)` : `${(100 * y).toFixed(2)}%`;
    });
    this.#pins.splice(pins.length).forEach((pin) => pin.remove());
  }
  destroy() {
    this.#gone.abort();
    this.drawn.destroy();
    this.canvas.width = this.canvas.height = 1; // some browsers hold on to a canvas's pixels for a while
    this.style.remove();
    this.box.remove();
  }
}

/**
 * Runs `demo` in `element`, which needs a size of its own. The options, all of them optional:
 *   params     settings to start from, by name; the rest start as the demo has them
 *   time       a time to stand at, in the demo's own unit. Without it the demo plays
 *   play       whether it plays. False where the reader has asked for less motion
 *   seed       a whole number: the same settings and time then always give the same picture
 *   theme      "dark" or "light"
 *   picture    which of the demo's pictures; "stage", the main one, if left out
 *   units      how many points wide the picture is laid out, so that its words grow and shrink with it. Without it a point is a CSS
 *              pixel and words keep their size
 *   yaw, pitch, above   where a picture that can be turned is seen from, in radians, and from straight above
 *   hands      false to leave pointers and keys alone
 *   buttons    true for the demo's own buttons on the picture
 *   caption    true for a sentence under it that says what is going on
 *   watch      the element whose being on screen keeps it running, if not `element`
 *   worker     false to keep heavy work on the page's own thread
 */
function mount(element, demo, options = {}) {
  return new View(element, demo, options);
}

class View {
  #shown = [];
  #heard = new Map();
  #gone = new AbortController();
  #post;
  #busy = false;
  #due = {}; // what to tell the run next: set, reset, acts
  #took = false; // whether the last thing it was told was news, and not a time to go to
  #goal = null; // the time to be at, while it is not
  #pinned = null; // a time asked for while it stands still, which a change of settings does not lose
  #owed = 0; // time played that the run has not been given yet
  #rest = 0;
  #held = false;
  #waiting = [];
  constructor(element, demo, { params = {}, time = null, play, seed = null, theme = "dark", picture = "stage", watch = element, worker: off = true, ...look } = {}) {
    this.demo = demo;
    this.params = settle(demo, params);
    this.theme_ = themeOf(theme);
    this.playing = time === null && (play ?? !matchMedia("(prefers-reduced-motion: reduce)").matches);
    this.shown = null;
    this.t = 0;
    this.end = demo.clock.end ?? Infinity;
    this.pace = 0;
    this.element = element;
    this.#pinned = time;
    this.#post = connect(demo, (m) => this.#receive(m), off);
    this.main = this.show(element, picture, look);
    if (look.buttons) {
      buttons(this, this.main.box, this.#gone.signal);
      this.main.room = 50;
      if (demo.modes) this.main.head = 50;
    }
    if (look.caption) {
      const p = make("p", "qmkit-caption", element);
      this.main.box.style.height = "auto";
      this.main.box.style.flex = "1 1 0";
      const was = element.style.cssText;
      Object.assign(element.style, { display: "flex", flexDirection: "column" });
      this.on("frame", () => p.textContent !== this.caption && (p.textContent = this.caption));
      this.#gone.signal.addEventListener("abort", () => (p.remove(), (element.style.cssText = was)));
    }
    this.#due.open = { name: demo.name, params: this.params, seed };
    this.#ask();
    this.#watch(watch);
  }

  // --- what a page does with it ---------------------------------------------------------------------------------------------
  /** Another picture of the same run, in another element: a chart beside the text, say. */
  show(element, picture = "stage", look = {}) {
    const it = new Shown(this, element, picture, look);
    this.#shown.push(it);
    return it;
  }
  /**
   * Changes some settings, by name. The run takes them in its stride or starts again, as the demo has it. `time` is where to be
   * with them, for a picture that stands still.
   */
  set(params, { time = null } = {}) {
    const now = settle(this.demo, params, this.params);
    const changed = Object.keys(now).filter((name) => now[name] !== this.params[name]);
    this.params = now;
    if (changed.length) this.#due.set = { ...this.#due.set, ...Object.fromEntries(changed.map((name) => [name, now[name]])) };
    if (time !== null) this.#goal = this.#pinned = Math.max(time, 0);
    this.#ask();
  }
  play() {
    this.#pinned = this.#goal = null;
    this.#turnTo(true);
  }
  pause() {
    this.#turnTo(false);
  }
  /** Stands still and moves on by `n` steps of the demo's own, or back. */
  step(n = 1) {
    this.pause();
    return this.seek((this.#pinned ?? this.t) + n * stepOf(this.demo, this.end));
  }
  /** Goes to a time, in the demo's own unit. The promise is kept once that is on the screen. */
  seek(t) {
    this.#goal = Math.min(Math.max(t, 0), this.end);
    if (!this.playing) this.#pinned = this.#goal;
    this.#owed = this.#rest = 0;
    this.#ask();
    return this.settled();
  }
  /** Back to the start; with no seed, another sample. */
  reset() {
    this.#due.reset = true;
    this.#goal = null;
    this.#pinned = this.playing ? null : 0;
    this.#owed = this.#rest = 0;
    this.#ask();
  }
  /** One of the things this demo's simulation can be told to do. */
  act(name, ...rest) {
    (this.#due.acts ??= []).push([name, ...rest]);
    this.#ask();
  }
  /** While a hand is on the time, playing waits. */
  hold(on) {
    this.#held = on;
  }
  /** While a button of the demo's is held down, time runs even if it stood still. */
  press(on) {
    this.pressed = on;
  }
  /** Turns the picture by these angles, in radians. */
  turn(yaw, pitch = 0) {
    this.main.turn(yaw, pitch);
  }
  /** Looks from given angles, in radians, and with `above` from 0 to 1 on the way to straight above. */
  look({ yaw, pitch, above }) {
    const { table } = this.main;
    if (!table) return;
    if (yaw !== undefined) table.yaw = yaw;
    if (pitch !== undefined) table.pitch = pitch;
    if (above !== undefined) table.above = table.goal = Math.min(Math.max(+above, 0), 1);
    this.main.dirty = true;
  }
  /** Glides to the view from straight above, or back. */
  fromAbove(on) {
    if (this.main.table) this.main.table.goal = on ? 1 : 0;
  }
  get theme() {
    return this.theme_;
  }
  set theme(name) {
    this.theme_ = themeOf(name);
    this.resize();
  }
  /** Draws again at the size it has now. It looks at its size by itself on every frame, so this is seldom needed. */
  resize() {
    for (const it of this.#shown) it.dirty = true;
  }
  /** The numbers behind the picture, by name. */
  get readings() {
    return this.shown ? this.demo.readings(this.shown.frame, this.shown.params) : {};
  }
  /** One or two sentences on what is going on. */
  get caption() {
    return (this.shown && this.demo.tell(this.shown.frame, this.shown.params).story) || this.demo.title;
  }
  /** What shows now as SVG text, at any size and on either theme. */
  still({ theme = this.theme, ...rest } = {}) {
    const { yaw, pitch, above } = this.main.table ?? {};
    return drawStill(this.demo, this.shown, { yaw, pitch, above, ...rest, theme: themeOf(theme) });
  }
  /** Calls `f(view)` on each "frame", and on each "play" for starts and stops. Returns what stops the calls. */
  on(type, f) {
    if (!this.#heard.has(type)) this.#heard.set(type, new Set());
    this.#heard.get(type).add(f);
    return () => this.#heard.get(type).delete(f);
  }
  /** A promise kept once everything asked for so far has been worked out and drawn. */
  settled() {
    return new Promise((done) => {
      this.#waiting.push(done);
      this.#rested();
    });
  }
  destroy() {
    if (this.#gone.signal.aborted) return;
    this.#gone.abort();
    this.#post.close();
    for (const it of this.#shown) it.destroy();
    this.#heard.clear();
    this.#waiting.splice(0).forEach((done) => done());
  }

  // --- how it works ---------------------------------------------------------------------------------------------------------------
  #tell(type) {
    for (const f of this.#heard.get(type) ?? []) f(this);
  }
  #turnTo(playing) {
    if (this.playing === playing) return;
    this.playing = playing;
    this.#owed = 0;
    this.#tell("play");
  }
  /** Gives the run what is due, if it is free: one message is on its way at a time, and what piles up meanwhile goes as one. */
  #ask() {
    if (this.#busy || this.#gone.signal.aborted) return;
    // Settings that change on every frame, as in a slide's glide, take turns with the way to a time, or it would never get there.
    const onward = this.#goal !== null && this.#took && !this.#due.reset;
    const message = onward ? {} : this.#due;
    if (!onward) this.#due = {};
    this.#took = Boolean(Object.keys(message).length);
    if (!this.#took) {
      if (this.#goal !== null) {
        const { most = Infinity, whole = false } = this.demo.clock;
        const goal = Math.min(this.#goal, this.end);
        const by = this.#goal < this.t ? goal : goal - this.t;
        const from = this.#goal < this.t ? 0 : this.t;
        message.seek = by <= most ? goal : from + (whole && by >= 1 ? Math.floor(by) : most);
        if (message.seek === goal) this.#goal = null;
      } else if (this.#owed > 0) {
        message.advance = this.#owed;
        this.#owed = 0;
      } else return this.#rested();
    }
    this.#busy = true;
    this.#post(message);
  }
  #preview() {
    const { still } = this.demo;
    return typeof still === "function" ? still(this.params) : still;
  }
  #receive({ frame, params, t, end, pace, fresh, failed }) {
    if (this.#gone.signal.aborted) return;
    this.#busy = false;
    if (failed) throw new Error(failed);
    Object.assign(this, { shown: { frame, params, t }, t, end, pace });
    if (fresh) {
      this.#owed = this.#rest = 0;
      if (!this.playing) this.#goal ??= this.#pinned ?? this.#preview();
    }
    this.resize();
    this.#tell("frame");
    this.#ask();
  }
  #rested() {
    if (this.#busy || this.#goal !== null || !this.shown || !this.#waiting.length) return;
    for (const it of this.#shown) if (it.dirty) it.draw();
    this.#waiting.splice(0).forEach((done) => done());
  }
  #watch(element) {
    let id = 0;
    let last;
    const loop = (now) => {
      id = requestAnimationFrame(loop);
      // Time is counted from the first frame: a frame's own clock can read earlier than the moment that asked for it.
      // An element that has just been hidden can get a frame or two before the observer hears of it.
      if (!element.hidden) this.#tick(Math.min((now - (last ?? now)) / 1000, 0.1));
      last = now;
    };
    const observer = new IntersectionObserver((entries) => {
      const on = entries.at(-1).isIntersecting; // several can arrive together, oldest first
      if (on && !id) {
        last = undefined;
        id = requestAnimationFrame(loop);
      } else if (!on) {
        cancelAnimationFrame(id);
        id = 0;
      }
    });
    observer.observe(element);
    this.#gone.signal.addEventListener("abort", () => {
      observer.disconnect();
      cancelAnimationFrame(id);
    });
  }
  #tick(seconds) {
    if ((this.playing || this.pressed) && !this.#held && this.shown && this.#goal === null) {
      if (this.t >= this.end) {
        this.#rest += seconds;
        const { rest = 1 } = this.demo.clock;
        if (rest !== null && this.#rest > rest && !this.#busy) {
          this.#rest = 0;
          this.#due.reset = true;
        }
      } else this.#owed = Math.min(this.#owed + seconds * this.pace, this.demo.clock.most ?? Infinity);
      this.#ask();
    }
    for (const it of this.#shown) it.tick(seconds);
  }
}

/** The buttons a demo has, on its picture. */
function buttons(view, box, signal) {
  const { demo } = view;
  const row = make("div", "qmkit-buttons", box);
  const add = (text, press, parent = row) => {
    const b = make("button", "", parent, text);
    b.type = "button";
    if (press) b.addEventListener("click", press, { signal });
    return b;
  };
  let top = null;
  const bar = () => {
    if (!top) {
      top = make("div", "qmkit-buttons qmkit-tools", box);
      top.setAttribute("role", "group");
      top.setAttribute("aria-label", demo.params[demo.modes].label);
    }
    return top;
  };
  const play = playButton(view, row, signal);
  const again = { label: "Start again", play: true, ...demo.again };
  add(again.label, () => {
    if (again.straighten) return view.look({ yaw: null, pitch: null });
    if (again.act) view.act(again.act);
    else view.reset();
    if (again.play) view.play();
  });
  if (demo.pictures.stage.above && view.main.turns) {
    const above = add("From above", () => {
      const on = view.main.table.goal === 0;
      view.fromAbove(on);
      above.setAttribute("aria-pressed", String(on));
    });
    above.setAttribute("aria-pressed", String(view.main.table.goal === 1));
  }
  const own = demo.buttons.map((it) => {
    const b = add(it.label, (it.act || it.set) && (() => {
      if (it.set) view.set(it.set(view.params));
      if (it.act) view.act(...[it.act].flat());
      if (it.play) view.play();
    }));
    if (it.main) b.classList.add("qmkit-main");
    if (it.hold) holdButton(view, b, it, signal);
    return [b, it];
  });
  // The setting that says what a press on the picture does, as a row of its own along the top.
  const modes = demo.modes ? demo.params[demo.modes].options.map(([value, words]) => [add(words, () => (view.set({ [demo.modes]: value }), show()), bar()), value]) : [];
  const show = () => {
    for (const [b, value] of modes) b.setAttribute("aria-pressed", String(view.params[demo.modes] === value));
    for (const [b, it] of own) {
      b.hidden = Boolean(it.when && !it.when(view.params));
      b.disabled = Boolean(view.shown && it.off?.(view.shown.frame, view.shown.params));
    }
  };
  view.on("frame", show);
  show();
  return { row, play };
}
function holdButton(view, b, it, signal) {
  b.classList.add("qmkit-hold");
  b.setAttribute("aria-pressed", "false");
  let down = false;
  const press = (e) => {
    down = true;
    if (e.pointerId !== undefined) b.setPointerCapture(e.pointerId);
    b.setAttribute("aria-pressed", "true");
    view.act(...it.hold);
    view.press(true);
  };
  const release = () => {
    if (!down) return;
    down = false;
    b.setAttribute("aria-pressed", "false");
    view.act(...it.release);
    view.press(false);
  };
  const on = (type, f) => b.addEventListener(type, f, { signal });
  on("pointerdown", press);
  for (const end of ["pointerup", "pointercancel", "blur", "keyup"]) on(end, release);
  on("contextmenu", (e) => e.preventDefault()); // a long press on a phone would open one
  on("keydown", (e) => {
    if (e.key !== " " && e.key !== "Enter") return;
    e.preventDefault();
    if (!e.repeat) press(e);
  });
}
/** A button that starts and stops a view, for anywhere on the page. */
function playButton(view, parent, signal) {
  const b = make("button", "qmkit-play", parent);
  b.type = "button";
  const show = () => (b.textContent = view.playing ? "Pause" : "Play");
  b.addEventListener("click", () => (view.playing ? view.pause() : view.play()), { signal });
  view.on("play", show);
  show();
  return b;
}

/** The run at the other end: in a worker for a demo that says it is heavy, where workers can be had, and otherwise right here. */
function connect(demo, receive, allowed) {
  const here = engine(() => demo, receive);
  const post = (message) => here(message);
  post.close = () => {};
  if (!demo.heavy) return post;
  let closed = false;
  const later = Object.assign((message) => setTimeout(() => closed || here(message)), { close: () => (closed = true) });
  const thread = allowed && worker(demo);
  if (!thread) return later;
  let first = null; // the message that starts the run, until something answers
  let to = (message) => thread.postMessage(message);
  thread.onmessage = (e) => {
    first = null;
    receive(e.data);
  };
  thread.onerror = (e) => {
    e.preventDefault?.();
    if (!first) return receive({ failed: e.message });
    to = later; // workers do not start here, on a page opened from a folder for one
    later(first);
    first = null;
  };
  return Object.assign((message) => {
    if (message.open) first = message;
    to(message);
  }, { close: () => (thread.terminate(), later.close()) });
}
return { mount, View, playButton };
})();

// demos/kit/still.js
const m_demos_kit_still_js = (() => {
// A still picture of a demo as SVG text, for a PDF, for print, or for a page before its scripts run. Works in Node.

const { themeOf } = m_demos_kit_draw_js;
const { draw } = m_demos_kit_pictures_js;
const { Run } = m_demos_kit_run_js;

const value = (v, params) => (typeof v === "function" ? v(params) : v);
/** The time a still shows where nobody names one: `demo.print`, or else `demo.still`. */
const stillTime = (demo, params) => value(demo.print ?? demo.still, params);

/** `still(demo, { params, time, seed, picture, width, height, theme, yaw, pitch, above })`, all of them optional. */
function still(demo, { params, time, seed = 1, theme = "light", ...rest } = {}) {
  const run = new Run(demo, params, { seed });
  run.seek(time ?? stillTime(demo, run.params));
  return draw(demo, run, { ...rest, theme: themeOf(theme) });
}
return { stillTime, still };
})();

// demos/texcast.js
const m_demos_texcast_js = (() => {
// QMKit's demos as TeXCast components, qmkit-tunnelling and so on. In a slide:
//
//   \Component[in=figure,align=center,script=qmkit-demos.js,width=100,height=56,
//     params={energy=4.5,height=6,time=0.2},at={2}{time=0.6,duration=5}]{qmkit-tunnelling}
//
// The params are the demo's own settings and a few that every demo has (OWN below). TeXCast moves them between steps, draws the demo
// live in the player, and asks for the same picture as SVG for the PDF, which needs no browser.

const { demos } = m_demos_all_js;
const { mount } = m_demos_kit_mount_js;
const { still } = m_demos_kit_still_js;

const DEGREE = Math.PI / 180;
const POINTS = 4.4; // points to the slide's millimetre: with 13-point words in a picture, about 8.5 pt on the slide
const OWN = ["time", "play", "seed", "theme", "picture", "points", "yaw", "pitch", "above"];
const yes = (v) => !["off", "false", "no", "0"].includes(String(v));

/** What a slide gives, sorted into the demo's settings and the rest. */
function sort(values) {
  const params = { ...values };
  const own = {};
  for (const name of OWN) {
    if (params[name] !== undefined && params[name] !== "") own[name] = params[name];
    delete params[name];
  }
  const number = (name, by = 1) => (own[name] === undefined ? undefined : +own[name] * by);
  return {
    params, own, time: number("time") ?? null, seed: number("seed") ?? 1, theme: own.theme ?? "light", picture: own.picture ?? "stage",
    points: number("points") ?? POINTS,
    angles: Object.fromEntries([["yaw", number("yaw", DEGREE)], ["pitch", number("pitch", DEGREE)], ["above", number("above")]].filter(([, v]) => v !== undefined)),
  };
}

const component = (demo) => ({
  svg(values, box) {
    const { params, time, seed, theme, picture, points, angles } = sort(values);
    return still(demo, { params, seed, theme, picture, ...angles, time: time ?? undefined, width: box.width * points, height: box.height * points })
      .replace(/ width="[^"]*" height="[^"]*"/, ` width="${box.width}mm" height="${box.height}mm"`);
  },
  mount(element, values, box) {
    let was = sort(values);
    const start = (it) => mount(element, demo, {
      params: it.params, time: it.time, seed: it.seed, theme: it.theme, picture: it.picture, units: box.width * it.points,
      play: it.own.play === undefined ? undefined : yes(it.own.play), hands: false, notices: false, ...it.angles,
    });
    let view = start(was);
    return {
      update(values) {
        const now = sort(values);
        if (["seed", "picture", "points"].some((k) => now[k] !== was[k])) {
          view.destroy();
          view = start(now);
        } else {
          if (now.theme !== was.theme) view.theme = now.theme;
          if (JSON.stringify(now.angles) !== JSON.stringify(was.angles)) view.look(now.angles);
          const moved = now.time !== was.time;
          if (moved && now.time !== null) view.pause();
          if (moved || JSON.stringify(now.params) !== JSON.stringify(was.params)) view.set(now.params, { time: moved ? now.time : null });
          if (now.own.play !== was.own.play && now.time === null) yes(now.own.play) ? view.play() : view.pause();
        }
        was = now;
      },
      destroy: () => view.destroy(),
      // The player sends a drag on the figure here, as shares of its size, and does not step the deck.
      ...(demo.pictures[was.picture]?.home && {
        drag: ({ phase, dx, dy }) => phase === "move" && view.turn(-dx * element.clientWidth * 0.006, dy * element.clientHeight * 0.005),
      }),
      view, // for tests, and for a deck's own scripts
    };
  },
});

/** Registers every demo with a TeXCast, the one on the page unless another is given. */
function register(texcast = globalThis.TeXCast) {
  for (const demo of demos) texcast.component(`qmkit-${demo.name}`, component(demo));
}
return { component, register };
})();

// demos/kit/panel.js
const m_demos_kit_panel_js = (() => {
// What a page can put beside a demo's picture: what it means, what to change and what comes out, made from the demo's own words and
// settings. Plain elements with class names and no styles; the gallery's style.css is one way to dress them.

const { STORY } = m_demos_kit_define_js;
const { playButton } = m_demos_kit_mount_js;

const make = (tag, name, parent, text) => {
  const e = document.createElement(tag);
  if (name) e.className = name;
  if (text !== undefined) e.textContent = text;
  parent?.append(e);
  return e;
};
/** Sets a text only where it changed, so that a selection in it survives. */
const put = (e, text) => e.textContent !== text && (e.textContent = text);
const follow = (view, show) => {
  view.on("frame", show);
  if (view.shown) show();
};

/** The title and a few sentences, one of which follows what is going on. */
function words(view, parent, { heading = "h2" } = {}) {
  const box = make("div", "words", parent);
  make(heading, "", box, view.demo.title);
  for (const text of view.demo.words) {
    const p = make("p", "", box, text === STORY ? "" : text);
    if (text === STORY) follow(view, () => put(p, view.caption));
  }
  return box;
}

const tidy = (v) => String(+v.toPrecision(5));
/** A field for a number, with its unit after it. */
function box(parent, p) {
  const wrap = make("span", "exact", parent);
  const field = make("input", "", wrap);
  Object.assign(field, { type: "number", min: p.min, max: p.max, step: "any", inputMode: p.min < 0 ? "text" : "decimal" });
  if (p.unit) make("span", "", wrap, p.unit);
  return field;
}
let forms = 0;
/** A form with a control for each setting. It follows the settings when something else changes them. */
function controls(view, parent) {
  const { demo } = view;
  const form = make("form", "controls", parent);
  const id = `qmkit${++forms}`;
  form.addEventListener("submit", (e) => e.preventDefault());
  const rows = Object.entries(demo.params).map(([name, p]) => {
    const label = () => (typeof p.label === "function" ? p.label(view.params) : p.label);
    const off = () => Boolean(p.off?.(view.params));
    const gone = () => Boolean(p.when && !p.when(view.params));
    if (p.kind === "choice") {
      const set = make("fieldset", "choice", form);
      const legend = make("legend", "", set, label());
      const inputs = p.options.map(([value, text]) => {
        const l = make("label", "", set);
        const input = Object.assign(make("input", "", l), { type: "radio", name: `${id}-${name}`, value: String(value) });
        input.dataset.param = name;
        make("span", "", l, text);
        input.addEventListener("input", () => change({ [name]: value }));
        return [input, value];
      });
      return () => {
        put(legend, label());
        set.disabled = off();
        set.hidden = gone();
        for (const [input, value] of inputs) input.checked = view.params[name] === value;
      };
    }
    const row = make("label", "slide", form);
    const words = make("span", "", row);
    const field = p.exact ? box(row, p) : null;
    const output = field ? null : make("output", "", row);
    const input = make("input", "", row);
    const scale = p.log ? { min: 0, max: 1000, step: 1 } : p;
    Object.assign(input, { type: "range", min: scale.min, max: scale.max, step: scale.step });
    input.dataset.param = name;
    // On a slider that goes by ratios, three digits are as fine as a hand is.
    const from = (s) => (p.log ? Math.min(Math.max(+(p.min * (p.max / p.min) ** (s / 1000)).toPrecision(3), p.min), p.max) : s);
    const to = (v) => (p.log ? Math.round((1000 * Math.log(v / p.min)) / Math.log(p.max / p.min)) : v);
    input.addEventListener("input", () => change({ [name]: from(+input.value) }));
    if (field) {
      field.dataset.exact = name;
      input.setAttribute("aria-label", label());
      field.addEventListener("change", () => {
        const v = Number(field.value);
        if (field.value !== "" && Number.isFinite(v)) change({ [name]: v });
        field.value = tidy(view.params[name]);
      });
    }
    return () => {
      const v = view.params[name];
      put(words, label());
      if (output) output.value = p.text(v, view.params);
      else if (document.activeElement !== field) field.value = tidy(v);
      if (+input.value !== to(v)) input.value = to(v);
      input.disabled = off();
      if (field) field.disabled = off();
      row.hidden = gone();
      row.classList.toggle("off", input.disabled);
    };
  });
  const show = () => rows.forEach((f) => f());
  const change = (params) => {
    view.set(params);
    show();
  };
  const presets = Object.entries(demo.presets);
  if (presets.length) {
    const row = make("div", "buttons inline", form);
    for (const [text, params] of presets) {
      const b = make("button", "", row, text);
      b.type = "button";
      b.addEventListener("click", () => change(params));
    }
  }
  show();
  view.on("frame", show);
  return form;
}

/** The result in large, a chart where there is one, the time where it can be chosen, and a list of figures. */
function numbers(view, parent) {
  const { demo } = view;
  const box = make("div", "numbers", parent);
  const figure = make("div", "figure", box);
  const [value, unit] = [make("b", "", figure), make("span", "", figure)];
  figure.insertBefore(document.createTextNode(" "), unit);
  let bar = null;
  if (demo.pictures.chart) view.show(make("div", "chart", box), "chart");
  const key = make("p", "key", box);
  let time = null;
  if (demo.scrub) {
    const row = make("label", "slide", box);
    make("span", "", row, demo.scrub.label ?? "Time");
    const output = make("output", "", row);
    const input = make("input", "", row);
    Object.assign(input, { type: "range", min: 0, step: demo.scrub.step });
    input.dataset.param = "time";
    input.addEventListener("input", () => view.seek(+input.value));
    input.addEventListener("pointerdown", () => view.hold(true));
    for (const end of ["pointerup", "pointercancel", "change"]) input.addEventListener(end, () => view.hold(false));
    time = () => {
      output.value = demo.scrub.text(view.t);
      input.max = view.end;
      input.value = view.t;
    };
  }
  if (demo.bare) playButton(view, make("div", "buttons inline", box));
  const list = make("dl", "", box);
  const rows = new Map();
  follow(view, () => {
    const { frame, params } = view.shown;
    const told = demo.tell(frame, params);
    put(value, told.figure?.[0] ?? "");
    put(unit, told.figure?.[1] ?? "");
    if (told.bar) {
      if (!bar) {
        const e = make("div", "bar");
        e.setAttribute("aria-hidden", "true");
        figure.after(e);
        bar = [make("i", "", e), make("u", "", e)];
      }
      const share = (v) => `${(100 * Math.min(Math.max(v, 0), 1)).toFixed(1)}%`;
      bar[0].style.width = share(told.bar.value);
      bar[1].hidden = told.bar.mark === null;
      bar[1].style.left = share(told.bar.mark ?? 0);
    }
    key.hidden = !told.key;
    put(key, told.key ?? "");
    const now = told.rows ?? [];
    const named = new Set(now.map(([name]) => name));
    for (const [name, [row]] of rows) if (!named.has(name)) row.hidden = true; // a row whose name has changed, for one
    let above = null;
    for (const [name, text] of now) {
      if (!rows.has(name)) {
        const row = make("div", "", list);
        if (above) above.after(row);
        else list.prepend(row);
        make("dt", "", row, name);
        rows.set(name, [row, make("dd", "", row)]);
      }
      const [row, dd] = rows.get(name);
      row.hidden = text === null;
      put(dd, text ?? "");
      above = row;
    }
    time?.();
  });
  return box;
}

/** All three side by side. `heading` is the element of the title, "h2" unless told otherwise. */
function panel(view, parent, options) {
  const box = make("div", "panel", parent);
  words(view, box, options);
  controls(view, box);
  numbers(view, box);
  return box;
}
return { words, controls, numbers, panel };
})();

// demos/index.js
const m_demos_index_js = (() => {
// Everything a project needs to use the demos. docs/demos.md says how.

const qm = m_js_qmkit_js;
const { demos, find } = m_demos_all_js;
const draw = m_demos_kit_draw_js;
const { mount: mountDemo } = m_demos_kit_mount_js;
const { Run } = m_demos_kit_run_js;
const { still: stillOf } = m_demos_kit_still_js;
const { component, register } = m_demos_texcast_js;

/** A demo by its name, or a demo of your own as `define` gives it. */
const pick = (it) => {
  const demo = typeof it === "string" ? find(it) : it;
  if (!demo) throw new RangeError(`no demo called "${it}": there are ${demos.map((d) => d.name).join(", ")}`);
  return demo;
};
const mount = (element, demo, options) => mountDemo(element, pick(demo), options);
const still = (demo, options) => stillOf(pick(demo), options);
const run = (demo, params, options) => new Run(pick(demo), params, options);
return { STORY: m_demos_kit_define_js.STORY, choice: m_demos_kit_define_js.choice, define: m_demos_kit_define_js.define, range: m_demos_kit_define_js.range, canvas: m_demos_kit_pictures_js.canvas, cloud: m_demos_kit_pictures_js.cloud, surface: m_demos_kit_pictures_js.surface, controls: m_demos_kit_panel_js.controls, numbers: m_demos_kit_panel_js.numbers, panel: m_demos_kit_panel_js.panel, words: m_demos_kit_panel_js.words, component, demos, draw, qm, register, mount, still, run };
})();

// demos/bundle.js
const m_demos_bundle_js = (() => {
// The entry of dist/qmkit-demos.js, which tools/bundle.mjs makes: everything in index.js as window.QMKitDemos, and on a TeXCast deck
// every demo registered as a component.

const { register } = m_demos_index_js;


if (typeof globalThis.TeXCast?.component === "function") register();
return { ...m_demos_index_js };
})();

// demos/kit/worker.js
const m_demos_kit_worker_js = (() => {
// Runs one demo's simulation off the page's own thread: messages in, frames out, as engine() in run.js has them.

const { find } = m_demos_all_js;
const { engine } = m_demos_kit_run_js;

const buffers = (it, found = new Set()) => {
  if (ArrayBuffer.isView(it)) found.add(it.buffer);
  else if (it && typeof it === "object") for (const v of Object.values(it)) buffers(v, found);
  return found;
};
function serve(scope) {
  // Whatever a heavy demo's frame() lists under `spare` was made for this frame alone, so it is handed over instead of copied.
  const receive = engine(find, (message) => {
    const { spare = [], ...frame } = message.frame;
    scope.postMessage({ ...message, frame }, [...buffers(spare)]);
  });
  scope.onmessage = (e) => receive(e.data);
}
if (typeof WorkerGlobalScope !== "undefined" && globalThis instanceof WorkerGlobalScope) serve(globalThis);
return { serve };
})();

return { ...m_demos_bundle_js, ...m_demos_kit_worker_js };
};
globalThis.QMKitDemos = BUNDLE();
})();
