// QMKit's demos as one plain script: window.QMKitDemos, and TeXCast components on a TeXCast deck.
// Made by tools/bundle.mjs from demos/bundle.js. Change that, not this.
(function () {
const BUNDLE = function QMKitBundle() {
const BUNDLE = QMKitBundle;
"use strict";
// js/qmkit.js
const m_js_qmkit_js = (() => {
// QMKit, Python track's browser half: the 1D teaching toolkit, 2D evolution and the demo gallery's
// physics (phase space, hydrogen, a driven qubit, a Bell test, a quantum eraser, ghost imaging) as one zero-dependency ES module.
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
    let s = 0;
    for (let i = 0; i < f.length; i++) s += f[i];
    return s * this.dx;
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
    if (f.length !== this.size) throw new RangeError(`expected ${this.size} values, got ${f.length}`);
    let s = 0;
    for (let q = 0; q < f.length; q++) s += f[q];
    return s * this.dA;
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
      let cur = c0 * Math.exp(-0.5 * xi * xi);
      for (let j = 1; j <= n; j++) {
        const next = Math.sqrt(2 / j) * xi * cur - Math.sqrt((j - 1) / j) * prev;
        prev = cur;
        cur = next;
      }
      return cur;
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

function eigen({ V, grid, m = 1, hbar = 1, count = 5 }) {
  const Vg = dirichletV(grid, V);
  positive({ m, hbar });
  positiveInt({ count });
  const n = grid.n;
  if (count > n) throw new RangeError("count is larger than the number of grid points");
  const t = (hbar * hbar) / (2 * m * grid.dx * grid.dx);
  const d = Float64Array.from(Vg, (v) => v + 2 * t);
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
      const inv = 1 / Math.sqrt(s * grid.dx);
      for (let j = 0; j < n; j++) v[j] *= inv;
    }
    states.push(fixSign(v));
  }
  return { energies, states };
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
    // (n−l−1)!/(n+l)! as a product, so nothing overflows.
    let ratio = 1;
    for (let j = n - l; j <= n + l; j++) ratio /= j;
    const norm = Math.sqrt(((2 / (n * this.a)) ** 3 * ratio) / (2 * n));
    return mapX(r, (v) => {
      const rho = (2 * v) / (n * this.a);
      // Associated Laguerre L_q^{2l+1} by its recurrence in q.
      let prev = 0;
      let lag = 1;
      for (let q = 0; q < n - l - 1; q++) {
        [prev, lag] = [lag, ((2 * q + 2 * l + 2 - rho) * lag - (q + 2 * l + 1) * prev) / (q + 1)];
      }
      return norm * Math.exp(-rho / 2) * rho ** l * lag;
    });
  }
  polar(l, m, u) {
    quantumNumbers(l + 1, l, m);
    const q = Math.abs(m);
    let norm = 1 / Math.sqrt(4 * PI);
    for (let j = 1; j <= q; j++) norm *= -Math.sqrt((2 * j + 1) / (2 * j));
    if (m < 0 && q % 2) norm = -norm;
    return mapX(u, (c) => {
      let prev = 0;
      let now = norm * Math.sqrt(Math.max(1 - c * c, 0)) ** q;
      for (let j = q + 1; j <= l; j++) {
        const back = Math.sqrt(((j - 1) ** 2 - q * q) / (4 * (j - 1) ** 2 - 1));
        [prev, now] = [now, Math.sqrt((4 * j * j - 1) / (j * j - q * q)) * (c * now - back * prev)];
      }
      return now;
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
    const last = Math.ceil(64 * Math.log(n * (4 * n + 80)));
    const r = Float64Array.from({ length: last + 641 }, (_, i) => this.a * Math.exp((i - 640) / 64));
    const f = this.radial(n1, l1, r);
    const g = this.radial(n2, l2, r);
    let sum = 0;
    for (let i = 0; i < r.length; i++) sum += f[i] * g[i] * r[i] ** 4;
    return sum / 64;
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

const version = "0.1.0";
return { fft, units, Grid, Grid2D, wells, scatter, packets, fourier, superpose, solve1d, evolve1d, evolve2d, phaseSpace, hydrogen, qubit, bell, eraser, ghost, version };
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
 *   look: true            it changes only what is drawn, never the simulation
 */
const range = (label, [min, max, step], value, more = {}) => ({ kind: "range", label, min, max, step, value, text: String, ...more });

/** A setting picked from a few: `[[value, words], …]`, then its starting value. Takes `off` and `look` as a slider does. */
const choice = (label, options, value, more = {}) => ({
  kind: "choice", label, options, value, ...more, text: (v) => options.find(([o]) => o === v)?.[1] ?? String(v),
});

/** Where `tell().story` goes among a demo's `words`. */
const STORY = Symbol("story");

/** Checks a demo's parts when it is written rather than when it is first drawn, and fills in what may be left out. */
function define(demo) {
  for (const need of ["name", "title", "params", "clock", "simulate", "pictures"]) {
    if (!demo[need]) throw new TypeError(`demo ${demo.name ?? "with no name"}: it needs ${need}`);
  }
  if (!demo.pictures.stage) throw new TypeError(`demo ${demo.name}: one of its pictures must be called stage`);
  for (const [name, p] of Object.entries(demo.params)) {
    if (settleOne(demo, name, p.value) !== p.value) throw new TypeError(`demo ${demo.name}: ${name} cannot start at ${p.value}`);
  }
  return Object.freeze({ still: 0, readings: () => ({}), tell: () => ({}), presets: {}, buttons: [], words: [STORY], notes: [], ...demo });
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
return { range, choice, STORY, define, defaults, settle };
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
in vec2 corner;
out vec2 at;
void main() {
  at = corner;
  // The texture's rows are x and its columns y.
  vec2 z = sampleField(vec2(corner.y * cells.y, corner.x * cells.x));
  float height = relief * mix(length(z), z.x, sign_);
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
uniform float lines;   // floor lines are this far apart
uniform vec3 paper;    // the background from 0 (black) to 1 (white), then how strong colours and shadows are on it
in vec2 at;
out vec4 colour;
vec2 field_(vec2 p) { return sampleField(vec2(p.y * cells.y, p.x * cells.x)); }
float tall(vec2 z) { return mix(length(z), z.x, sign_); }
void main() {
  vec2 world = extent.xy + at * extent.zw;
  if (world.x > cut) discard;
  vec2 z = field_(at);
  float size = length(z);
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
  vec3 wave = phaseColour(z) * lit * paper.y + 0.45 * shine;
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

// --- the surface --------------------------------------------------------------------------------------------------------------
class Surface {
  /**
   * `mesh` is the number of quads along x and y; `cut` hides the field past that x; floor lines are `lines` apart. A `signed`
   * field is real, and rises above the floor where it is positive and sinks below it where it is negative.
   */
  constructor(gl, { mesh = MESH, cut = 1e9, lines = 10, signed = false } = {}) {
    Object.assign(this, { gl, lines, signed });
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
  /** Prisms `{ outline: [[x, y], …], height, light = 0.1 }` with convex outlines: glass walls with bright edges. */
  setSolids(prisms) {
    const { gl } = this;
    for (const s of this.solids) for (const b of [s.faces, s.rims]) gl.deleteBuffer(b);
    this.solids = prisms.map(({ outline, height, light = 0.1 }) => {
      const faces = [];
      const rims = [];
      const n = outline.length;
      outline.forEach(([x0, y0], i) => {
        const [x1, y1] = outline[(i + 1) % n];
        faces.push(x0, y0, 0, x1, y1, 0, x1, y1, height, x0, y0, 0, x1, y1, height, x0, y0, height);
        faces.push(...outline[0], height, x0, y0, height, x1, y1, height);
        rims.push(x0, y0, height, x1, y1, height, x0, y0, 0, x1, y1, 0);
        if (n <= 8) rims.push(x0, y0, 0, x0, y0, height);
      });
      return {
        light, faces: buffer(gl, new Float32Array(faces)), faceCount: faces.length / 3,
        rims: buffer(gl, new Float32Array(rims)), rimCount: rims.length / 3,
      };
    });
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
  draw({ width, height, view, relief, gain = 2.2, dotSize = 3, look = looks.dark }) {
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
return { program, MESH, buffer, camera, project, looks, fit, glass, Surface };
})();

// demos/kit/plain.js
const m_demos_kit_plain_js = (() => {
// A scene without WebGL 2, on an ordinary 2D canvas: straight from above. PlainSurface takes the same calls as Surface in
// surface.js, so what uses them need not care which it has.

const { phaseColour } = m_demos_kit_colour_js;
const { looks } = m_demos_kit_surface_js;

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

/** Colours `data` (re, im pairs) into the bytes `out`. `size` turns |ψ|² into what brightness follows. */
function paint(data, out, { gain, size = Math.sqrt, phase = true, look = looks.dark }) {
  const turn = HUES / (2 * Math.PI);
  const { paper, strength } = look;
  gain *= look.gain;
  const grey = paper ? [0.03, 0.03, 0.05] : [0.92, 0.94, 1];
  for (let i = 0, n = data.length / 2; i < n; i++) {
    const re = data[2 * i];
    const im = data[2 * i + 1];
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

const rgb = (tint) => tint.map((v) => Math.round(255 * v)).join(" ");

class PlainSurface {
  flat = true;
  constructor(context, { cut = 1e9, lines = 10 } = {}) {
    Object.assign(this, { context, cut, lines });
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
  draw({ width, height, yaw, points, gain = 2.2, dotSize = 3, look = looks.dark }) {
    const { context: c, grid, screen } = this;
    const dark = look.paper === 0;
    c.setTransform(1, 0, 0, 1, 0, 0);
    c.fillStyle = dark ? "#000" : "#fff";
    c.fillRect(0, 0, width, height);
    if (!grid) return;
    if (this.stale || this.look !== look) {
      this.stale = false;
      this.look = look;
      // The field's rows are x and its columns y, so the sheet has y across and x down.
      this.field = sheet(this.field, grid.ny, grid.nx);
      paint(this.data, this.field.image.data, { gain, look });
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
    for (const s of this.solids) outline(s.outline, `rgb(${rgb(look.glass)} / ${0.15 + (s.light ?? 0.1)})`, `rgb(${rgb(look.rim)} / 0.7)`);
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
return { paint, fromAbove, PlainSurface };
})();

// demos/kit/volume.js
const m_demos_kit_volume_js = (() => {
// Draws a hydrogen state, or two superposed, as a glowing cloud: WebGL 2 walks a ray through the atom for every pixel and reads ψ
// from two small tables, one along r and one along cos θ. Takes a context, tables and sizes, and knows nothing about the page.

const { GLSL_COLOUR } = m_demos_kit_colour_js;
const { buffer, looks, program } = m_demos_kit_surface_js;

const GAIN = 20;

const VERTEX = `#version 300 es
in vec2 corner;
out vec2 at;
void main() { at = corner; gl_Position = vec4(corner, 0.0, 1.0); }`;

const FRAGMENT = `#version 300 es
precision highp float;
precision highp sampler2D;
uniform sampler2D radial;  // R₁, R₂ against r, up to the atom's edge
uniform sampler2D polar;   // Θ₁, Θ₂ against cos θ
uniform ivec2 turns;       // m₁, m₂
uniform vec2 beat;         // e^{−i(E₂−E₁)t}
uniform vec3 eye, right, up, back; // the camera, with the atom's edge at 1
uniform vec2 lens;         // half the picture's width and height at a distance of 1
uniform float gain;
uniform vec2 paper;        // the background from 0 (black) to 1 (white), and how strong colours are on it
in vec2 at;
out vec4 colour;
${GLSL_COLOUR}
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
      float here = dot(z, z);
      float glow = 1.0 - exp(-gain * here * stride);
      if (glow < 0.002) continue;
      // Shaded by whether the cloud thins out or thickens towards the lamp, which gives it a body.
      vec2 lamp = psi(p + 0.07 * normalize(0.55 * up + 0.35 * back - 0.75 * right));
      float open_ = 1.0 - dot(lamp, lamp) / (here + 0.02);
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

class Cloud {
  constructor(gl) {
    this.gl = gl;
    this.program = program(gl, VERTEX, FRAGMENT, "corner");
    this.quad = buffer(gl, new Float32Array([-1, -1, 1, -1, -1, 1, 1, 1]));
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
  draw({ width, height, yaw, pitch, beat, gain = GAIN, look = looks.dark }) {
    const { gl, atom, program: { p, at } } = this;
    gl.viewport(0, 0, width, height);
    if (!atom) return;
    const back = [Math.sin(yaw) * Math.cos(pitch), -Math.cos(yaw) * Math.cos(pitch), Math.sin(pitch)];
    const right = [Math.cos(yaw), Math.sin(yaw), 0];
    const up = [-Math.sin(yaw) * Math.sin(pitch), Math.cos(yaw) * Math.sin(pitch), Math.cos(pitch)];
    const { distance, lens } = Cloud.frame(width / height);
    gl.disable(gl.DEPTH_TEST);
    gl.disable(gl.BLEND);
    gl.useProgram(p);
    [this.radial, this.polar].forEach((t, i) => {
      gl.activeTexture(gl.TEXTURE0 + i);
      gl.bindTexture(gl.TEXTURE_2D, t);
    });
    gl.uniform1i(at("radial"), 0);
    gl.uniform1i(at("polar"), 1);
    gl.uniform2i(at("turns"), atom.states[0][2], atom.states[1]?.[2] ?? 0);
    gl.uniform2f(at("beat"), Math.cos(beat), Math.sin(beat));
    gl.uniform3fv(at("eye"), back.map((v) => v * distance));
    gl.uniform3fv(at("right"), right);
    gl.uniform3fv(at("up"), up);
    gl.uniform3fv(at("back"), back);
    gl.uniform2fv(at("lens"), lens);
    gl.uniform1f(at("gain"), gain);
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
return { GAIN, Cloud };
})();

// demos/kit/soft.js
const m_demos_kit_soft_js = (() => {
// The 3D pictures without a graphics card, a browser or a hurry: the shaders of surface.js and volume.js worked out in plain
// JavaScript, for stills. A second or two for each, and the same picture as on the screen.

const { phaseColour } = m_demos_kit_colour_js;
const { camera, glass, looks, MESH, project } = m_demos_kit_surface_js;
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
function softSurface(out, { width, height, view, relief, gain, look = looks.dark, dotSize, grid, data, solids = [], screen = null, dots = null, cut = 1e9, lines = 10, signed = false }) {
  const { matrix: m } = view;
  const at = sampler(grid, data);
  const [x0, y0, sx, sy] = [grid.x[0], grid.y[0], grid.nx * grid.dx, grid.ny * grid.dy];
  const field = (p, q) => at(q * grid.ny, p * grid.nx);
  const tall = (z) => (signed ? z[0] : Math.hypot(z[0], z[1]));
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
      const size = Math.hypot(z[0], z[1]);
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
      phaseColour(z[0], z[1]).forEach((hue, k) => (rgb[3 * pixel + k] = encode(mix(paper + line, hue * lit * strength + 0.45 * shine, shown))));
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
  for (const { outline, height: h, light: own = 0.1 } of solids) {
    const tint = glass(look, own);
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

/** What Cloud.draw draws, into the RGBA bytes `out`. */
function softCloud(out, { width, height, atom, yaw, pitch, beat, gain = GAIN, look = looks.dark }) {
  const back = [Math.sin(yaw) * Math.cos(pitch), -Math.cos(yaw) * Math.cos(pitch), Math.sin(pitch)];
  const right = [Math.cos(yaw), Math.sin(yaw), 0];
  const up = [-Math.sin(yaw) * Math.sin(pitch), Math.cos(yaw) * Math.sin(pitch), Math.cos(pitch)];
  const { distance, lens } = Cloud.frame(width / height);
  const eye = back.map((v) => v * distance);
  const [m1, m2] = [atom.states[0][2], atom.states[1]?.[2] ?? 0];
  const [c, s] = [Math.cos(beat), Math.sin(beat)];
  const table = (t, u) => {
    const i = Math.min(Math.floor(u), t.length / 2 - 2);
    return [mix(t[2 * i], t[2 * i + 2], u - i), mix(t[2 * i + 1], t[2 * i + 3], u - i)];
  };
  const psi = (x, y, z) => {
    const r = Math.min(Math.hypot(x, y, z), 1);
    const R = table(atom.radial, r * 1023);
    const T = table(atom.polar, (0.5 + (0.5 * z) / Math.max(r, 1e-6)) * 511);
    const phi = Math.atan2(y, x);
    const [a, b] = [(R[0] * T[0]) / atom.scale, (R[1] * T[1]) / atom.scale];
    const [cu, su] = [Math.cos(m2 * phi), Math.sin(m2 * phi)];
    return [a * Math.cos(m1 * phi) + b * (c * cu - s * su), a * Math.sin(m1 * phi) + b * (c * su + s * cu)];
  };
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
          const here = re * re + im * im;
          const shown = 1 - Math.exp(-gain * here * stride);
          if (shown < 0.002) continue;
          const lamp = psi(x + lampward[0], y + lampward[1], z + lampward[2]);
          const open = 1 - (lamp[0] ** 2 + lamp[1] ** 2) / (here + 0.02);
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
const { Cloud } = m_demos_kit_volume_js;

/*
 * What all of them may say about themselves:
 *   label      what the picture shows, for someone who cannot see it
 *   home       (aspect, state) => { yaw, pitch }, in radians: it can be turned, and this is how it starts
 *   low, high  how far it tips
 *   above      true if it also has a view from straight above; `home` then gives the turn there too, as `above`
 *   touch      (x, y, state) => a time to go to, or null, for a press or a drag at that place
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
 *   pins         words at points of the scene, [{ text, at }]
 * `cut`, `lines` and `signed` are as in surface.js.
 */
const surface = (scene, { cut, lines, signed, ...more }) => ({
  high: 1.45, low: 0.12, ...more,
  live(element, again) {
    const g = graphics(element, {
      gpu: (gl) => new Surface(gl, { cut, lines, signed }),
      plain: (c) => new PlainSurface(c, { cut, lines }),
      again,
    });
    let [on, data, solids, screen] = [];
    return {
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
          g.made.draw({ width, height, yaw: state.home.above ?? 0, points: s.corners(0), gain: s.gain, dotSize, look });
          const m = g.made.at;
          return (s.pins ?? []).map(({ text, at: [x, y] }) => ({ text, at: [(m[0] * x + m[2] * y + m[4]) / width, (m[1] * x + m[3] * y + m[5]) / height] }));
        }
        const { view, relief } = eye(s, state);
        g.made.draw({ width, height, view, relief, gain: s.gain, dotSize, look });
        return pinned(s.pins, view.matrix);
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
        ...s.field, solids: s.solids, screen: s.screen, dots: s.dots, cut, lines, signed,
      }),
    });
    letter(c, pinned(s.pins, view.matrix), state);
  },
});
function eye(s, { angle: { yaw, pitch, flat }, w, h }) {
  return { view: fit(s.corners(1 - flat), { yaw, pitch, aspect: w / h }), relief: s.relief * (1 - flat) };
}
const pinned = (pins = [], matrix) => pins.map(({ text, at }) => {
  const [x, y] = project(matrix, at);
  return { text, at: [(1 + x) / 2, (1 - y) / 2] };
});
/** Pins as words in a still; on a page they are elements over the canvas. */
function letter(c, pins, { w, h, theme }) {
  c.font = `italic 19px ${SERIF}`;
  c.textAlign = "center";
  c.textBaseline = "middle";
  c.fillStyle = theme.ink;
  for (const { text, at: [x, y] } of pins) if (Math.min(x, y, 1 - x, 1 - y) >= 0) c.fillText(text, x * w, y * h);
}

/** A hydrogen state as a glowing cloud, from the tables of an Atom: `scene(state)` gives { atom, beat }, and `slice(state, n)` a plane of it. */
const cloud = (scene, slice, more) => ({
  high: 1.45, low: -1.45, dense: 1.25, ...more, // every pixel is a walk through the atom, so it is drawn a little coarser
  live(element, again) {
    const g = graphics(element, { gpu: (gl) => new Cloud(gl), plain: (c) => c, again });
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
        if (atom !== s.atom.radial) {
          atom = s.atom.radial;
          g.made.setAtom(s.atom);
        }
        const { yaw, pitch } = state.angle;
        g.made.draw({ width, height, yaw, pitch, beat: s.beat, look });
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
return { canvas, surface, cloud, Turntable, draw };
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
  /** One pair: which settings were chosen, and what each side found. */
  #pair(random) {
    const setting = Math.floor(4 * random());
    let outcome = 0;
    if (this.source === "quantum") {
      let u = random();
      while (outcome < 3 && (u -= this.chances[setting][outcome]) >= 0) outcome++;
    } else {
      // Both carry one hidden direction, drawn at the source, and each side answers from it and its own setting alone.
      const hidden = 2 * Math.PI * random();
      const [a, b] = this.pairs[setting].map((angle) => Math.cos(angle - hidden) > 0);
      outcome = (a ? 0 : 2) + (b ? 1 : 0);
    }
    return { setting, outcome };
  }
  fire(count, random = this.random) {
    let last = null;
    for (let i = 0; i < count; i++) {
      last = this.#pair(random);
      this.counts[last.setting][last.outcome]++;
      this.n++;
      if (this.n % this.every === 0) this.latest = [...this.latest.slice(-7), { n: this.n, ...last }];
      if (this.n >= this.mark) {
        const { S, sigmaS } = this.estimate();
        this.history.push([this.n, S, sigmaS]);
        this.mark = Math.max(this.n + 1, Math.ceil(this.n * 1.02));
      }
    }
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

// demos/bloch.js
const m_demos_bloch_js = (() => {
// A qubit on the Bloch sphere, driven by hand or through the two textbook pulse sequences.

const { css, phaseColour } = m_demos_kit_colour_js;
const { STORY, choice, define, range } = m_demos_kit_define_js;
const { SERIF, disc, percent, pixels, polyline, signed } = m_demos_kit_draw_js;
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

/** The ball itself, shaded for one view: hue is the angle round the equator, which is the phase between the two states. */
function ball(size, { right, up, back }, theme) {
  const light = [-0.4, 0.62, 0.67];
  const dark = theme.name === "dark";
  const encode = (v) => 255 * (v <= 0.0031308 ? 12.92 * v : 1.055 * Math.min(v, 1) ** (1 / 2.4) - 0.055);
  const paper = dark ? 0 : 255;
  return (out) => {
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
        const round = n[0] * n[0] + n[1] * n[1]; // sin²θ: a pole has no phase, so it has no colour
        const lit = Math.max(a * light[0] + b * light[1] + d * light[2], 0);
        const edge = Math.min(1, (1 - Math.sqrt(r2)) * size * 0.5);
        phaseColour(n[0], n[1]).forEach((v, k) => {
          const colour = v * round + 0.5 * (1 - round);
          const shade = dark ? (0.05 + 0.16 * lit + 0.34 * (1 - d) ** 2) * colour : 1 - (0.16 + 0.3 * (1 - lit) + 0.3 * (1 - d) ** 2) * (1 - 0.8 * colour);
          out[q + k] = paper + (encode(shade) - paper) * edge;
        });
      }
    }
  };
}

function draw(c, state) {
  const { frame: { v, trail, on, held }, params, angle: { yaw, pitch }, theme, w, h, keep, room } = state;
  c.textBaseline = "middle";
  const [cy, sy, cp, sp] = [Math.cos(yaw), Math.sin(yaw), Math.cos(pitch), Math.sin(pitch)];
  const frame = { right: [cy, sy, 0], up: [-sy * sp, cy * sp, cp], back: [sy * cp, -cy * cp, sp] };
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  // Buttons run under the ball, on a narrow screen in more than one row.
  const [share, middle] = !room ? [0.42, 0.5] : w >= 620 ? [0.37, 0.475] : byHand(params) ? [0.26, 0.33] : [0.33, 0.43];
  const radius = Math.min(w * 0.36, h * share);
  const [x0, y0] = [w / 2, h * middle];
  const put = (p) => [x0 + radius * dot(p, frame.right), y0 - radius * dot(p, frame.up)];
  const near = (p) => dot(p, frame.back) >= 0;

  const size = Math.round(Math.min(2 * radius, 300));
  pixels(c, { width: size, height: size, at: [x0 - radius, y0 - radius, 2 * radius, 2 * radius], keep, key: [yaw, pitch, size, theme.name].join(), fill: ball(size, frame, theme) });

  // Circles: the far half faint, the near half clear.
  const circle = (f) => {
    let side = near(f(0));
    let points = [put(f(0))];
    for (let i = 1; i <= 96; i++) {
      const p = f((i * Math.PI) / 48);
      points.push(put(p));
      if (near(p) !== side || i === 96) {
        polyline(c, points, theme.veil(side ? 0.32 : 0.1), 1);
        points = [put(p)];
        side = near(p);
      }
    }
  };
  circle((a) => [Math.cos(a), Math.sin(a), 0]);
  circle((a) => [Math.cos(a), 0, Math.sin(a)]);
  circle((a) => [0, Math.cos(a), Math.sin(a)]);
  c.textAlign = "center";
  c.font = `17px ${SERIF}`;
  for (const [text, p, gap] of [["|0⟩", [0, 0, 1], 1.13], ["|1⟩", [0, 0, -1], 1.13], ["x", [1, 0, 0], 1.16], ["y", [0, 1, 0], 1.16]]) {
    c.fillStyle = near(p) ? theme.ink : theme.bar;
    c.fillText(text, ...put(p.map((q) => q * gap)));
  }

  // The axis the state turns about, which tilts while the drive is on.
  const omega = on ? params.rabi : 0;
  const speed = Math.hypot(omega, params.detuning);
  if (speed > 0) {
    const phase = held ?? 0;
    const axis = [omega * Math.cos(phase), omega * Math.sin(phase), params.detuning].map((q) => q / speed);
    polyline(c, [put(axis.map((q) => -q)), put(axis)], theme.veil(0.5), 1.5, [6, 6]);
  }
  for (let i = 1; i < trail.length; i++) {
    const [a, b] = [trail[i - 1], trail[i]];
    c.globalAlpha = (near(b) ? 1 : 0.35) * (1 - (trail.length - i) / BLOCH.trail) ** 1.5;
    polyline(c, [put(a), put(b)], css(phaseColour(b[0], b[1])), b[3] ? 3 : 2);
  }
  c.globalAlpha = 1;
  const tip = put(v);
  polyline(c, [[x0, y0], tip], theme.strong, 3);
  disc(c, ...tip, 9, flat(v) < POLE ? theme.strong : css(phaseColour(v[0], v[1])), theme.strong, 2);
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

// demos/all.js
const m_demos_all_js = (() => {
// Every demo, in the order of the gallery's tabs. A new one is a file of its own and a line in each list here.

const bell = m_demos_bell_js.default;
const bloch = m_demos_bloch_js.default;
const carpet = m_demos_carpet_js.default;
const cat = m_demos_cat_js.default;
const eraser = m_demos_eraser_js.default;
const ghost = m_demos_ghost_js.default;
const hydrogen = m_demos_hydrogen_js.default;
const { aharonovBohm, doubleSlit } = m_demos_slits_js;
const tunnelling = m_demos_tunnelling_js.default;

const demos = [tunnelling, doubleSlit, aharonovBohm, carpet, cat, hydrogen, bloch, bell, eraser, ghost];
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
    Object.assign(this, { view, picture, units, dirty: true, keep: {}, room: 0 });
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
      const by = { ArrowLeft: [0.1, 0], ArrowRight: [-0.1, 0], ArrowUp: [0, 0.07], ArrowDown: [0, -0.07] }[e.key];
      if (!by || e.altKey || e.ctrlKey || e.metaKey) return;
      e.preventDefault();
      this.turn(...by);
    });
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
    const state = { ...view.shown, w, h, theme: view.theme, keep: this.keep, still: false, room: this.room, ratio: canvas.width / w };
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
      this.box.style.color = view.theme.ink;
      this.box.style.background = view.theme.paper;
      this.notice.style.color = view.theme.soft;
    }
    pins.forEach(({ text, at: [x, y] }, i) => {
      const pin = (this.#pins[i] ??= make("span", "qmkit-pin", this.box, text));
      if (pin.textContent !== text) pin.textContent = text;
      pin.hidden = Math.min(x, y, 1 - x, 1 - y) < 0;
      pin.style.left = `${(100 * x).toFixed(2)}%`;
      pin.style.top = `${(100 * y).toFixed(2)}%`;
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
  const add = (text, press) => {
    const b = make("button", "", row, text);
    b.type = "button";
    if (press) b.addEventListener("click", press, { signal });
    return b;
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
    const b = add(it.label, it.act && (() => view.act(...[it.act].flat())));
    if (it.hold) holdButton(view, b, it, signal);
    return [b, it];
  });
  const show = () => {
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
function words(view, parent) {
  const box = make("div", "words", parent);
  make("h2", "", box, view.demo.title);
  for (const text of view.demo.words) {
    const p = make("p", "", box, text === STORY ? "" : text);
    if (text === STORY) follow(view, () => put(p, view.caption));
  }
  return box;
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
        for (const [input, value] of inputs) input.checked = view.params[name] === value;
      };
    }
    const row = make("label", "slide", form);
    const words = make("span", "", row);
    const output = make("output", "", row);
    const input = make("input", "", row);
    Object.assign(input, { type: "range", min: p.min, max: p.max, step: p.step });
    input.dataset.param = name;
    input.addEventListener("input", () => change({ [name]: +input.value }));
    return () => {
      const v = view.params[name];
      put(words, label());
      output.value = p.text(v, view.params);
      if (+input.value !== v) input.value = v;
      input.disabled = off();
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
    for (const [name, text] of told.rows ?? []) {
      if (!rows.has(name)) {
        const row = make("div", "", list);
        make("dt", "", row, name);
        rows.set(name, [row, make("dd", "", row)]);
      }
      const [row, dd] = rows.get(name);
      row.hidden = text === null;
      put(dd, text ?? "");
    }
    time?.();
  });
  return box;
}

/** All three side by side. */
function panel(view, parent) {
  const box = make("div", "panel", parent);
  words(view, box);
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
