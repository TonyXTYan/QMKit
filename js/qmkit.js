// QMKit, Python track's browser half: the 1D teaching toolkit as one zero-dependency ES module.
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
export function fft(re, im) {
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
export const units = Object.freeze({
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
export class Grid {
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

export const wells = Object.freeze({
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

export const scatter = Object.freeze({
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

export const packets = Object.freeze({ freeGaussian: (opts) => new FreeGaussian(opts) });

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

export const fourier = Object.freeze({ box: (opts) => new Box(opts) });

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

export function superpose(opts) {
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

export const solve1d = Object.freeze({ eigen, shoot });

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

export const evolve1d = Object.freeze({ splitStep: (opts) => new SplitStep(opts), absorbingMask });

export const version = "0.1.0";
