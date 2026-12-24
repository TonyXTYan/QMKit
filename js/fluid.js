// A two-dimensional quantum fluid in a box with flat bottom and steep walls, with beams that stir it and a loop that cools it or feeds it at the
// length scales that you choose. And what is measured in such a fluid: its energies and their spectra, its vortices, and the flow of energy
// between large and small scales. It is for one demo, whose units it counts in. What is of use beyond it is in the library too, as `fluid`, in every
// language: docs/quantum-fluid.md is the guide.
//
//     import { Fluid, rubidium } from "./js/fluid.js";
//     const gas = new Fluid({ n: 256, box: 236 });
//     gas.imprint([{ x: -20, y: 0, sign: 1 }, { x: 20, y: 0, sign: -1 }]);
//     gas.cool({ rate: (k) => 0.05 });
//     gas.run(400);
//     gas.vortices(); gas.spectra(); gas.flux([0.05, 0.1, 0.2]);
//
// The model is the Gross–Pitaevskii equation, iħ∂ψ/∂t = (−ħ²∇²/2m + V + g|ψ|²)ψ, in the units that belong to the fluid at its usual density n₀:
// lengths in healing lengths ξ = ħ/√(m g n₀), times in ξ/c with the speed of sound c = √(g n₀/m), energies in μ = g n₀, and |ψ|² = 1 where nothing
// is in the way. `rubidium` turns these into micrometres and milliseconds.

const PI = Math.PI;
const TAU = 2 * PI;
/** How the density climbs out of a vortex: n = r²/(r² + CORE), which has the right slope in the middle (Bradley and Anderson, PRX 2, 041001). */
export const CORE = 1 / 0.8249 ** 2;

// --- transforms -----------------------------------------------------------------------------------------------------------------------------
// The passes of evolve2d in js/qmkit.js, which keeps its own to itself: forward by decimation in frequency, back by decimation in time, so that
// nothing is ever put in order. What is in between has the second axis first, and both in bit-reversed order.
const plans = new Map();
function planOf(n) {
  if (!plans.has(n)) {
    const p = { cos: new Float64Array(n), sin: new Float64Array(n), rev: new Uint32Array(n), odd: Math.log2(n) % 2 === 1 };
    for (let k = 0; k < n; k++) {
      p.cos[k] = Math.cos((TAU * k) / n);
      p.sin[k] = -Math.sin((TAU * k) / n);
      p.rev[k] = k & 1 ? (p.rev[k >> 1] >> 1) | (n >> 1) : p.rev[k >> 1] >> 1;
    }
    plans.set(n, p);
  }
  return plans.get(n);
}
function pairs(re, im, n, wide) {
  for (let blk = 0; blk < n; blk += 2) {
    for (let p = blk * n, q = p + n, end = p + wide; p < end; p++, q++) {
      const [r, i] = [re[q], im[q]];
      re[q] = re[p] - r;
      im[q] = im[p] - i;
      re[p] += r;
      im[p] += i;
    }
  }
}
/** Along the first axis, for the first `wide` numbers of each row. */
function forwardRows(re, im, n, { cos, sin, odd }, wide = n) {
  for (let len = n; len >= 4; len >>= 2) {
    const quarter = len >> 2;
    const st = n / len;
    for (let blk = 0; blk < n; blk += len) {
      for (let k = 0; k < quarter; k++) {
        const w1r = cos[k * st], w1i = sin[k * st];
        const w2r = cos[2 * k * st], w2i = sin[2 * k * st];
        const w3r = cos[3 * k * st], w3i = sin[3 * k * st];
        let i0 = (blk + k) * n;
        let i1 = i0 + quarter * n, i2 = i1 + quarter * n, i3 = i2 + quarter * n;
        for (const end = i0 + wide; i0 < end; i0++, i1++, i2++, i3++) {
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
  if (odd) pairs(re, im, n, wide);
}
function inverseRows(re, im, n, { cos, sin, odd }, wide = n) {
  if (odd) pairs(re, im, n, wide);
  for (let len = odd ? 8 : 4; len <= n; len *= 4) {
    const quarter = len >> 2;
    const st = n / len;
    for (let blk = 0; blk < n; blk += len) {
      for (let k = 0; k < quarter; k++) {
        const w1r = cos[k * st], w1i = -sin[k * st];
        const w2r = cos[2 * k * st], w2i = -sin[2 * k * st];
        const w3r = cos[3 * k * st], w3i = -sin[3 * k * st];
        let i0 = (blk + k) * n;
        let i1 = i0 + quarter * n, i2 = i1 + quarter * n, i3 = i2 + quarter * n;
        for (const end = i0 + wide; i0 < end; i0++, i1++, i2++, i3++) {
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
/** In place, in blocks that stay in the cache. */
function transpose(a, n) {
  for (let i0 = 0; i0 < n; i0 += 16) {
    for (let j0 = i0; j0 < n; j0 += 16) {
      for (let i = i0; i < i0 + 16 && i < n; i++) {
        for (let j = i0 === j0 ? i + 1 : j0; j < j0 + 16 && j < n; j++) {
          const v = a[i * n + j];
          a[i * n + j] = a[j * n + i];
          a[j * n + i] = v;
        }
      }
    }
  }
}

/**
 * What does the passes: the transforms, the turn of each wave by its kinetic energy, and the kick by the potential and the push of the atoms. These are in
 * JavaScript. js/fluid-rust.js has the same in WebAssembly, for the option `rows` of `Fluid`, with the same numbers to the last bit.
 */
export const ROWS = Object.freeze({
  /** Room for so many numbers, where the passes find them soonest. */
  room: (length) => new Float64Array(length),
  /** Waves, in place, on n × n points, of which only the first `wide` of each row are not zero. */
  forward({ re, im }, n, wide = n) {
    const plan = planOf(n);
    forwardRows(re, im, n, plan, wide);
    transpose(re, n);
    transpose(im, n);
    forwardRows(re, im, n, plan);
  },
  /** Back again, times n², for the first `wide` numbers of each row. */
  inverse({ re, im }, n, wide = n) {
    const plan = planOf(n);
    inverseRows(re, im, n, plan);
    transpose(re, n);
    transpose(im, n);
    inverseRows(re, im, n, plan, wide);
  },
  /** Each number times c + is. */
  turn({ re, im }, { c, s }) {
    for (let q = 0; q < re.length; q++) {
      const r = re[q] * c[q] - im[q] * s[q];
      im[q] = re[q] * s[q] + im[q] * c[q];
      re[q] = r;
    }
  },
  /** Each number times e^{iu} with u = by·(V + |ψ|² − 1), and times e^{rub·u}. */
  kick({ re, im }, V, by, rub) {
    for (let q = 0; q < re.length; q++) {
      const [a, b] = [re[q], im[q]];
      const u = by * (V[q] + a * a + b * b - 1);
      let v = u, twice = 0;
      for (; Math.abs(v) >= 0.3 && twice < 60; twice++) v /= 2;
      // Good to 1e-11, and with sums and products alone the same wherever it is worked out.
      const w = v * v;
      let c = 1 - w * (0.5 - w * (1 / 24 - w * (1 / 720 - w / 40320)));
      let s = v * (1 - w * (1 / 6 - w * (1 / 120 - w * (1 / 5040 - w / 362880))));
      for (; twice > 0; twice--) [c, s] = [1 - 2 * s * s, 2 * s * c];
      if (rub) {
        const f = Math.exp(rub * u);
        c *= f;
        s *= f;
      }
      re[q] = a * c - b * s;
      im[q] = a * s + b * c;
    }
  },
});

/** A square of n × n points, `side` across, and the waves that fit on it. Every table of waves is in the order that `forward` leaves them in. */
export class Waves {
  constructor(n, side, rows = ROWS) {
    if (!(n >= 4) || (n & (n - 1)) !== 0) throw new RangeError(`the grid needs a power of two along each side, got ${n}`);
    const { rev } = (this.plan = planOf(n));
    const size = n * n;
    Object.assign(this, { n, side, size, rows, dx: side / n, dk: TAU / side });
    this.x = Float64Array.from({ length: n }, (_, i) => (i + 0.5 - n / 2) * this.dx);
    const along = Float64Array.from(rev, (f) => (f < n / 2 ? f : f - n) * this.dk);
    const back = new Uint32Array(n); // where the wave that runs the other way is
    for (let i = 0; i < n; i++) back[i] = rev[(n - rev[i]) % n];
    for (const name of ["kx", "ky", "k2"]) this[name] = new Float64Array(size);
    this.other = new Uint32Array(size);
    this.ring = new Uint16Array(size);
    for (let j = 0, q = 0; j < n; j++) {
      for (let i = 0; i < n; i++, q++) {
        this.kx[q] = along[i];
        this.ky[q] = along[j];
        this.k2[q] = along[i] ** 2 + along[j] ** 2;
        this.other[q] = back[j] * n + back[i];
        this.ring[q] = Math.round(Math.sqrt(this.k2[q]) / this.dk);
      }
    }
    // A slope of the one wave that is its own opposite has no direction.
    this.sx = this.kx.map((v) => (Math.abs(v) > (n / 2 - 0.5) * this.dk ? 0 : v));
    this.sy = this.ky.map((v) => (Math.abs(v) > (n / 2 - 0.5) * this.dk ? 0 : v));
  }
  room() {
    return { re: this.rows.room(this.size), im: this.rows.room(this.size) };
  }
  forward(z) {
    this.rows.forward(z, this.n);
  }
  /** Back again, times `size`. */
  inverse(z) {
    this.rows.inverse(z, this.n);
  }
}

// --- the atoms ------------------------------------------------------------------------------------------------------------------------------
export const RUBIDIUM = Object.freeze({ m: 1.443160648e-25, a: 100.4 * 5.29177210544e-11 }); // ⁸⁷Rb: kg, and m for two atoms that are both in F = 1 or both in F = 2, to about 1%
const HBAR = 1.0545718176461563913e-34;
/**
 * The units of a flat gas of these atoms: `density` in atoms per µm², squeezed flat by a trap of `squeeze` kHz. `push` is g̃ = √(8π)·a/ℓ, the
 * strength of the interaction without its units; `length` is ξ in µm, `time` ξ/c in ms, `speed` c in mm/s, `energy` μ/h in kHz and `atoms` how many
 * there are to ξ². `flat` is μ over ħω of the squeeze, which has to be below 1 for the gas to have no thickness to speak of.
 */
export function scales({ density, squeeze, m, a }) {
  const omega = TAU * 1e3 * squeeze;
  const push = (Math.sqrt(8 * PI) * a) / Math.sqrt(HBAR / (m * omega));
  const length = 1 / Math.sqrt(push * density * 1e12);
  const speed = HBAR / (m * length);
  const mu = m * speed * speed;
  return { push, length: 1e6 * length, time: (1e3 * length) / speed, speed: 1e3 * speed, energy: (1e-3 * mu) / (TAU * HBAR), atoms: 1 / push, flat: mu / (HBAR * omega) };
}
export const rubidium = ({ density, squeeze }) => scales({ density, squeeze, ...RUBIDIUM });

// --- vortices put in by hand ----------------------------------------------------------------------------------------------------------------
const lattices = new Map();
/**
 * θ₁(πz/L), on a torus twice as wide as the box: the flow around a vortex between four walls is that of the vortex and its mirror images. As phases e^{i·arg},
 * at every distance that a point can have from a vortex or an image of it: from −box to 2·box, always half a cell off.
 */
function lattice(cells, dx) {
  const key = `${cells} ${dx}`;
  if (!lattices.has(key)) {
    if (lattices.size > 1) lattices.clear();
    const m = 3 * cells;
    const [c, s] = [new Float32Array(m * m), new Float32Array(m * m)];
    // Σ (−1)^l e^{−πl(l+1)} sin((2l+1)(u + iv)), whose terms are products of one of u and one of v.
    const TERMS = 9;
    const [sin, cos, cosh, sinh] = ["sin", "cos", "cosh", "sinh"].map((f) => Float64Array.from({ length: TERMS * m }, (_, q) => {
      const l = q % TERMS;
      const w = f.endsWith("h") ? 1 : (l & 1 ? -1 : 1) * Math.exp(-PI * l * (l + 1));
      return w * Math[f](((2 * l + 1) * PI * (Math.floor(q / TERMS) - cells + 0.5)) / (2 * cells));
    }));
    for (let i = 0, q = 0; i < m; i++) {
      for (let j = 0; j < m; j++, q++) {
        let [re, im] = [0, 0];
        for (let l = 0, a = TERMS * i, b = TERMS * j; l < TERMS; l++, a++, b++) {
          re += sin[a] * cosh[b];
          im += cos[a] * sinh[b];
        }
        const r = Math.sqrt(re * re + im * im) || 1;
        c[q] = re / r;
        s[q] = im / r;
      }
    }
    lattices.set(key, { m, c, s });
  }
  return lattices.get(key);
}

/**
 * The longest step in time that leaves the fluid at rest in peace, with points `dx` apart: π²dt/dx² + 2·arctan(dt) = π. In one step the kinetic energy
 * turns the shortest wave by π²dt/dx², and the push of the atoms on each other by up to 2·arctan(dt) more. Past half a turn in all, the
 * wave meets itself again at every step and grows.
 */
export function longestStep(dx) {
  let [lo, hi] = [0, (dx * dx) / PI];
  for (let i = 0; i < 60; i++) {
    const mid = (lo + hi) / 2;
    if ((PI * PI * mid) / (dx * dx) + 2 * Math.atan(mid) < PI) lo = mid;
    else hi = mid;
  }
  return lo;
}
/** The frequency of sound, after Bogoliubov. */
export const soundAt = (k) => k * Math.sqrt(1 + (k * k) / 4);
/**
 * The fastest fading that a loop can ask of sound at the frequency `w` before it feeds it instead, when it looks every `time` and its answer stands still until
 * the next look. From the change between two looks it is where 2Γ(1 − cos wτ)/(w²τ) = cos wτ, and none from a quarter of a turn on. With `followed`, for a loop
 * that knows how fast the wave changes at the moment of the look, it is (w/2)·cot(wτ/2), and none from half a turn on.
 */
export function fastestFading(w, time, followed = false) {
  const a = w * time;
  if (!(a > 0)) return 1 / time;
  if (followed) return a < PI ? w / 2 / Math.tan(a / 2) : 0;
  return a < PI / 2 ? (Math.cos(a) * w * w * time) / (4 * Math.sin(a / 2) ** 2) : 0;
}

/**
 * The gains of the steady Kalman filter for a wave of the frequency `w` that is looked at every `time`: by how much of the difference between a picture and
 * what was expected the place and the speed are put right. Between two looks the wave swings freely. At each look the light also kicks its speed, by D·time in the
 * mean square, and the picture has a noise of R/time, so that all that counts is `known` = √(D/R). For looks in quick succession they are √(2b)·time and
 * b·time with b = √(w⁴ + known²) − w², those of a camera that looks all the time. The error that is left dies out as ρʲ over j looks, with ρ below 1, though from one look to the next it can grow.
 */
export function steadyGains(w, time, known) {
  const [c, s] = [Math.cos(w * time), Math.sin(w * time)];
  const m = ((known * time * s) / w / 2) ** 2;
  if (!(m > 0)) return [0, 0];
  // The poles z solve (z + 1/z)/2 = c ± i√m. With h = (ρ + 1/ρ)/2 this is h² − 1, written so that no digits cancel.
  const over = (m + (2 * m * (1 + c * c) + m * m) / (Math.sqrt(s ** 4 + 2 * m * (1 + c * c) + m * m) + s * s)) / 2;
  const h = Math.sqrt(1 + over);
  const rho = 1 / (h + Math.sqrt(over));
  return [1 - rho * rho, (2 * rho * c * w * over) / (s * h)];
}

// --- spectra at any wave number -------------------------------------------------------------------------------------------------------------
/** The Bessel function Jₙ of a whole order, by its series, and by Hankel's from where that loses digits: good to 1e-9 for the orders 0 and 2. */
export function bessel(n, z) {
  if (z < 12) {
    let term = 1;
    for (let i = 1; i <= n; i++) term *= z / 2 / i;
    let sum = term;
    for (let m = 1; m < 60 && Math.abs(term) > 1e-17; m++) sum += term *= (-z * z) / 4 / m / (m + n);
    return sum;
  }
  let [p, q, term] = [1, 0, 1];
  for (let m = 1; m < 24; m++) {
    term *= (4 * n * n - (2 * m - 1) ** 2) / (m * 8 * z);
    const signed = (m >> 1) & 1 ? -term : term;
    if (m & 1) q += signed;
    else p += signed;
    if (Math.abs(term) < 1e-17) break;
  }
  const at = z - (n * PI) / 2 - PI / 4;
  return Math.sqrt(2 / (PI * z)) * (p * Math.cos(at) - q * Math.sin(at));
}
const FINE = 8; // points of the radial grid to a cell
const NEAR = 6; // how many of them a distance is shared out over
/**
 * Spectra at the wave numbers `k`, as many and as close as one likes, of fields on n × n points `dx` apart that vanish outside. Nothing is added up in
 * rings: the integral over all directions of k is done by hand, and what is left is the correlation of the field with itself, weighed at each distance r by
 * k·J₀(kr)/2π. This is the method of A. S. Bradley, R. K. Kumar, S. Pal and X. Yu, "Spectral analysis for compressible quantum fluids",
 * Phys. Rev. A 106, 043322 (2022), written from the paper. The correlation takes twice as many points each way, so that no field meets its own images.
 *
 * The parts along and across k come from the correlations of the flow itself, by the same integral with the direction of k in it:
 * ∫dθ/2π k̂ₐk̂_b e^{ik·x} = ½δₐ_b J₀(kr) − (x̂ₐx̂_b − ½δₐ_b) J₂(kr). So they are those of a flow in open space, with no images of the box around it.
 */
export class Directions {
  #rooms = [];
  constructor(n, dx, k, rows = ROWS) {
    const m = 2 * n;
    Object.assign(this, { n, m, dx, rows, k: Float64Array.from(k), plan: planOf(m) });
    if (this.k.some((v) => !(v > 0 && v < PI / dx))) throw new RangeError(`with points ${dx} apart, wave numbers must be above 0 and below ${PI / dx}`);
    const { rev } = this.plan;
    this.back = Uint32Array.from({ length: m }, (_, i) => rev[(m - rev[i]) % m]);
    this.along = Float64Array.from(rev, (f) => ((f < n ? f : f - m) * TAU) / (m * dx));
    // Where the distance of i and j steps falls on a radial grid, and its shares of the nearest points there, after Lagrange.
    this.first = new Int32Array((n * (n + 1)) / 2);
    this.share = new Float64Array(NEAR * this.first.length);
    for (let i = 0, p = 0; i < n; i++) {
      for (let j = 0; j <= i; j++, p++) {
        const r = FINE * Math.hypot(i, j);
        const from = (this.first[p] = Math.floor(r) - NEAR / 2 + 1);
        for (let a = 0; a < NEAR; a++) {
          let w = 1;
          for (let b = 0; b < NEAR; b++) if (b !== a) w *= (r - from - b) / (a - b);
          this.share[NEAR * p + a] = w;
        }
      }
    }
    this.reach = Math.ceil(FINE * Math.SQRT2 * n) + NEAR;
    [this.j0, this.j2] = [0, 2].map((order) => {
      const table = new Float64Array(this.k.length * this.reach);
      this.k.forEach((v, l) => {
        for (let r = 0; r < this.reach; r++) table[l * this.reach + r] = bessel(order, (v * r * dx) / FINE);
      });
      return table;
    });
  }
  room(i) {
    return (this.#rooms[i] ??= { re: new Float64Array(this.m ** 2), im: new Float64Array(this.m ** 2) });
  }
  /** A field on n × n points in waves, in the `i`th room. */
  waves({ re, im }, i) {
    const { n, m, rows } = this;
    const z = this.room(i);
    for (const [to, from] of [[z.re, re], [z.im, im]]) {
      to.fill(0);
      for (let a = 0; a < n; a++) to.set(from.subarray(a * n, (a + 1) * n), a * m);
    }
    rows.forward(z, m, n);
    return z;
  }
  /** Back to places, times m², for the first n numbers of each row. */
  places(z) {
    this.rows.inverse(z, this.m, this.n);
  }
  /**
   * What fields add up to at each distance from the middle, from their values at m × m places. `even` is the same at x and at −x. With `other` the two are the
   * parts of a flow's correlation that turn with twice the angle φ of the place, C_xx − C_yy and C_xy + C_yx, and are weighed by cos 2φ and sin 2φ.
   */
  #around(even, other = null) {
    const { n, m, first, share, reach } = this;
    const out = new Float64Array(reach);
    for (let i = 0, p = 0; i < n; i++) {
      const down = i ? m - i : 0;
      for (let j = 0; j <= i; j++, p++) {
        // i, j and −i, j, and the same with the two the other way round: as much again is at the opposite of each, but for the axes.
        const left = j ? m - j : 0;
        let v = even[i * m + j] + even[down * m + j];
        if (other) {
          const [c, s] = i ? [(i * i - j * j) / (i * i + j * j), (2 * i * j) / (i * i + j * j)] : [0, 0];
          v = c * v + s * (other[i * m + j] - other[down * m + j]);
          if (i !== j) v += s * (other[j * m + i] - other[left * m + i]) - c * (even[j * m + i] + even[left * m + i]);
        } else if (i !== j) v += even[j * m + i] + even[left * m + i];
        v *= j ? 2 : i ? 1 : 0.5;
        for (let a = 0, at = first[p], q = NEAR * p; a < NEAR; a++, at++, q++) out[at < 0 ? -at : at] += v * share[q];
      }
    }
    return out;
  }
  /** Σ over the distances, times `table`, for each k. */
  #under(table, list) {
    const { reach, k, dx, m } = this;
    const per = dx ** 4 / (m * m) / (4 * PI);
    return Float64Array.from(k, (v, i) => {
      let sum = 0;
      for (let r = 0, q = i * reach; r < reach; r++, q++) sum += table[q] * list[r];
      return v * per * sum;
    });
  }
  /** The spectrum of a field from its correlation with itself. */
  spectrum(even) {
    return this.#under(this.j0, this.#around(even));
  }
  /** Of a flow, the part along k and the part across it, from C_xx + C_yy, C_xx − C_yy and C_xy + C_yx. */
  parts(even, difference, cross) {
    const all = this.#under(this.j0, this.#around(even));
    const turned = this.#under(this.j2, this.#around(difference, cross));
    return [all.map((v, i) => (v - turned[i]) / 2), all.map((v, i) => (v + turned[i]) / 2)];
  }
}

const SLOW = 40; // ξ/c: a camera's loop takes what has not moved for this long for a hole and not for sound, unless told otherwise

/** A random number from the normal distribution, from two uniform ones. */
const normal = (random) => Math.sqrt(-2 * Math.log(1 - random())) * Math.cos(TAU * random());

/** Adds a beam's potential where it is not too small to matter. */
function spot(V, { x: X, y: Y, height, waist }, { x, n, dx }) {
  const reach = 2.4 * waist;
  const range = (at) => [Math.max(Math.ceil((at - reach - x[0]) / dx), 0), Math.min(Math.floor((at + reach - x[0]) / dx), n - 1)];
  const [i0, i1] = range(X);
  const [j0, j1] = range(Y);
  const across = [];
  for (let j = j0; j <= j1; j++) across.push(Math.exp(-2 * ((x[j] - Y) / waist) ** 2));
  for (let i = i0; i <= i1; i++) {
    const here = height * Math.exp(-2 * ((x[i] - X) / waist) ** 2);
    for (let j = j0; j <= j1; j++) V[i * n + j] += here * across[j - j0];
  }
}

/** Adds light in waves: `height`·cos(kx·x + ky·y + phase) for each, and `tilt`·(x, y) for a potential that leans. */
function ripple(V, waves, { x, n }) {
  for (const { kx = 0, ky = 0, height = 0, phase = 0, tilt = null } of waves) {
    const across = Float64Array.from(x, (y) => height * Math.cos(ky * y)), beside = Float64Array.from(x, (y) => height * Math.sin(ky * y));
    for (let i = 0, q = 0; i < n; i++) {
      const c = Math.cos(kx * x[i] + phase), s = Math.sin(kx * x[i] + phase);
      const lean = tilt ? tilt[0] * x[i] : 0;
      if (tilt) for (let j = 0; j < n; j++) V[q + j] += lean + tilt[1] * x[j];
      if (height) for (let j = 0; j < n; j++) V[q + j] += c * across[j] - s * beside[j];
      q += n;
    }
  }
}

/**
 * `box` is the side of the square that holds the fluid, in ξ, in a grid of n × n points that are `dx` apart. Walls are `wall` high and climb over
 * about `edge`. The longest step in time that the method takes is `longestStep(dx)`.
 */
export class Fluid {
  t = 0;
  #count = 0;
  #beams = [];
  #cooler = null;
  #warm = 0;
  #card = null;
  #there = false; // whether the card has ψ as it is now
  #told = null; // the loop that it follows, whose looks are there and not here
  constructor({ n = 256, dx = 1, box = null, dt = Math.min(0.25 * dx * dx, 0.95 * longestStep(dx)), wall = 5, edge = 1, psi = null, rows = ROWS } = {}) {
    if (!(dt > 0 && dt <= longestStep(dx))) throw new RangeError(`a step in time must be above 0 and at most ${longestStep(dx)} with points ${dx} apart, got ${dt}`);
    const grid = (this.grid = new Waves(n, n * dx, rows));
    // Whole cells, with a point in the middle of each, so that a vortex put in on a corner of a cell has its mirror images on corners too.
    const cells = box === null ? n : 2 * Math.round(box / dx / 2);
    if (cells > n || cells < 8) throw new RangeError(`the box must be between 8 cells and ${n * dx} wide, got ${box}`);
    Object.assign(this, { n, dx, dt, dA: dx * dx, box: cells * dx, cells, open: box === null });
    const { size, x } = grid;
    this.walls = new Float64Array(size);
    this.inside = new Uint8Array(size); // well inside, where vortices are looked for
    const up = Float64Array.from(x, (v) => (this.open ? -1e9 : Math.abs(v) - this.box / 2));
    for (let i = 0, q = 0; i < n; i++) {
      for (let j = 0; j < n; j++, q++) {
        const out = Math.max(up[i], up[j]);
        this.walls[q] = out < -20 * edge ? 0 : (wall / 2) * (1 + Math.tanh(out / edge));
        this.inside[q] = out < -3 ? 1 : 0;
      }
    }
    this.V = rows.room(size); // all of it, beams and loop too
    this.V.set(this.walls);
    this.control = new Float64Array(size);
    this.turn = { c: rows.room(size), s: rows.room(size) };
    for (let q = 0; q < size; q++) {
      this.turn.c[q] = Math.cos((-grid.k2[q] * dt) / 2) / size;
      this.turn.s[q] = Math.sin((-grid.k2[q] * dt) / 2) / size;
    }
    this.psi = grid.room();
    this.spare = [grid.room(), grid.room(), grid.room()];
    this.density = new Float64Array(size);
    this.work = 0; // that the loop has done on the fluid, while the steps are taken here
    if (psi) {
      this.psi.re.set(psi.re);
      this.psi.im.set(psi.im);
    } else {
      this.psi.re.forEach((_, q) => (this.psi.re[q] = Math.sqrt(Math.max(1 - this.walls[q], 0))));
      this.settle(12);
    }
  }

  // --- what acts on it --------------------------------------------------------------------------------------------------------------------
  /**
   * Beams of light that push the atoms away: a function of the time that gives a list of `{ x, y, height, waist }`, whose potential is
   * height·e^{−2r²/waist²}, or null for none.
   */
  stir(beams) {
    this.moving = beams;
    this.#build();
  }
  /** Light in waves, such as a lattice whose depth swings: a function of the time that gives a list of `{ kx, ky, height, phase }`, or `{ tilt: [a, b] }` for one that leans, or null. */
  sway(waves) {
    this.swaying = waves;
    this.#build();
  }
  /** Walls of another shape, one number to a point, on top of the square ones. The fluid is where they are next to nothing. Then it comes to rest in them. */
  enclose(V) {
    const { n, inside, walls, psi } = this;
    for (let q = 0; q < walls.length; q++) {
      walls[q] += V[q];
      if (walls[q] > 0.5) inside[q] = 0;
      const least = Math.sqrt(Math.max(1 - walls[q], 0));
      psi.re[q] = least;
      psi.im[q] = 0;
    }
    // A strip as wide as at the square walls stays out of the search for vortices.
    const was = Uint8Array.from(inside);
    const near = Math.ceil(3 / this.dx);
    for (let i = 0, q = 0; i < n; i++) {
      for (let j = 0; j < n; j++, q++) {
        if (!was[q]) continue;
        for (let a = -near; a <= near && inside[q]; a++) if (!was[q + a * n] || !was[q + a]) inside[q] = 0;
      }
    }
    this.#build();
    this.settle(12);
  }
  /** A potential of your own, one number to a point, on top of the walls. It stays until another is given. */
  block(V) {
    this.fixed = V;
    this.#build();
  }
  /**
   * The loop. It looks at the density every `every` steps and answers with a potential whose part with the wave number k is 2·rate(k, kx, ky)/k² times how fast
   * that part of the density changes. That takes a sound wave's energy away, and its amplitude fades as e^{−rate·t}; where `rate` is below 0
   * it feeds the wave. A loop that looks now and then can do this only up to `fastestFading`, and beyond it feeds what it should cool, so no wave gets
   * more than half of that. `most` is the deepest potential it can make. `delay` counts looks between seeing and
   * acting: a time T late, sound fades at rate·cos(ωT), so it is fed from a quarter of its period to three quarters, and cooled again about a whole period late.
   * With `switched` the light at each place is only on, off or the other way round, always `most` strong, and off where less than a tenth of that is asked for.
   *
   * By itself it sees the density as it is. With `camera: { light, efficiency, blur, atoms, memory }` it goes by pictures: `light` is the strength κ of the
   * measurement, the rate at which it scatters the phase of the atoms at each place, `blur` the finest detail it carries, `atoms` how many are in ξ²,
   * and `memory` the longest time over which the loop averages, however faint the pictures are. What stays put for `still` counts as a hole and not as
   * sound. The light kicks the atoms `kick` times as hard as it must. `trust` is how much more the filter goes by its pictures than would be best, or less if
   * below 1. `random` gives numbers from 0 to 1.
   *
   * A loop that is changed while it runs goes on: the potential of the one before stays, no deeper than the new `most`, until the next look, which comes as long after
   * the last one as the new `every` says, and answers that are still on their way arrive. Only what a camera's filter knows is found out anew.
   */
  cool(options) {
    this.#pay();
    if (!options) {
      this.#cooler = null;
      this.control.fill(0);
      return this.#build();
    }
    const { rate, every = 2, most = Infinity, delay = 0, camera = null, switched = false, random = Math.random } = options;
    const { size, k2, kx, ky } = this.grid;
    if (switched && !Number.isFinite(most)) throw new RangeError("a loop that only switches needs `most`, how strong its light is");
    const gain = new Float64Array(size);
    for (let q = 1; q < size; q++) {
      const k = Math.sqrt(k2[q]);
      const most = fastestFading(soundAt(k), every * this.dt, camera !== null) / 2;
      gain[q] = (2 * Math.min(Math.max(rate(k, kx[q], ky[q]), -most), most)) / k2[q] / size;
    }
    const before = this.#cooler;
    this.#cooler = { gain, every, most, delay, camera, switched, random, at: this.#count, waiting: [], last: null, taken: Float64Array.from(this.#look()), far: false };
    if (before) this.#goOn(before);
    if (camera) {
      const { light, efficiency, blur, atoms, memory = Infinity, still = SLOW, kick = 1, trust = 1 } = camera;
      const { grid } = this;
      const time = every * this.dt;
      const soft = Float64Array.from(k2, (v) => Math.exp((-v * blur * blur) / 2));
      const turn = { c: new Float64Array(size), s: new Float64Array(size), w: new Float64Array(size) };
      const [first, second] = [new Float64Array(size), new Float64Array(size)];
      for (let q = 0; q < size; q++) {
        const w = soundAt(Math.sqrt(k2[q])) || 1e-9;
        [turn.w[q], turn.c[q], turn.s[q]] = [w, Math.cos(w * time), Math.sin(w * time)];
        // The light's kicks against the camera's noise: √(D/R), for D = κk⁴ and R = 1/(4ηκ·atoms²), both seen through the blur.
        const known = 2 * trust * Math.sqrt(efficiency * kick) * light * atoms * k2[q] * soft[q] ** 2;
        // Where the light carries little there is little to go by, but the average goes over `memory` at most.
        const least = k2[q] > 0 ? soft[q] ** 4 / (2 * memory * memory) : 0;
        const [a, b] = steadyGains(w, time, Math.max(known, Math.sqrt(least * (least + 2 * w * w))));
        const by = soft[q] > 1e-3 ? 1 / soft[q] : 0;
        [first[q], second[q]] = [a * by, b * by];
      }
      Object.assign(this.#cooler, {
        soft, turn, first, second, seen: 0, q: grid.room(), p: grid.room(), mean: grid.room(), share: 1 - Math.exp(-time / still),
        grain: 1 / (atoms * Math.sqrt(4 * efficiency * light * time * this.dA)), kick: Math.sqrt((kick * light * time) / this.dA),
      });
    }
  }
  /** Has the loop go on from what the one before saw and did. */
  #goOn({ at, last, waiting, far }) {
    const it = this.#cooler;
    const { most, delay } = it;
    const held = (list) => {
      for (let q = 0; q < list.length; q++) list[q] = Math.min(Math.max(list[q], -most), most);
      return list;
    };
    // A camera sees through its filter, which starts anew.
    Object.assign(it, { at, last: it.camera ? null : last, far, waiting: delay ? waiting.slice(-delay).map((list) => held(Float64Array.from(list))) : [] });
    held(this.control);
    this.#build();
  }
  /** Fetches what a loop on the card has seen and what is on its way there. */
  async #recall() {
    const it = this.#cooler;
    const { last, waiting, since } = await this.#card.looks();
    Object.assign(this.#told, { last, waiting, at: this.#count - since, far: false });
    if (it === this.#told) it.taken.set(this.#look());
    else this.#goOn(this.#told);
  }
  /** Leaves on the card what its loop has seen, which cannot be had without waiting for it: this one looks anew. */
  #part() {
    if (this.#cooler?.far) Object.assign(this.#cooler, { last: null, waiting: [], far: false });
  }
  /** Adds up what the loop's potential has done on the fluid since this was last asked. */
  #pay() {
    const it = this.#cooler;
    if (!it) return;
    const { control } = this;
    const n = this.#look();
    let done = 0;
    for (let q = 0; q < n.length; q++) {
      done -= control[q] * (n[q] - it.taken[q]);
      it.taken[q] = n[q];
    }
    this.work += done * this.dA;
  }
  /** A thermal cloud that rubs on the fluid at every scale alike, for comparison: (i − γ)ħ∂ψ/∂t = (H − μ)ψ. */
  warm(gamma) {
    this.#warm = gamma;
    const { k2, size } = this.grid;
    for (let q = 0; q < size; q++) {
      const fade = Math.exp((-gamma * k2[q] * this.dt) / 2) / size;
      this.turn.c[q] = Math.cos((-k2[q] * this.dt) / 2) * fade;
      this.turn.s[q] = Math.sin((-k2[q] * this.dt) / 2) * fade;
    }
  }

  // --- its motion ---------------------------------------------------------------------------------------------------------------------------
  run(steps = 1) {
    const { grid, psi, turn } = this;
    this.#there = false;
    this.#part();
    this.#kick(0.5);
    for (let s = 1; s <= steps; s++) {
      grid.forward(psi);
      grid.rows.turn(psi, turn);
      grid.inverse(psi);
      this.#count++;
      this.t += this.dt;
      this.#answer();
      this.#build();
      this.#kick(s < steps ? 1 : 0.5);
    }
    return this;
  }
  /** Turns every phase by the potential and the push for this share of a step. */
  #kick(share) {
    this.grid.rows.kick(this.psi, this.V, -share * this.dt, this.#warm);
  }
  /** Lets a graphics card take the steps of `runOn`: a stepper of js/qmkit-webgpu.js for this grid, this dt, g = 1 and `walls` less 1, on "gpu". Null takes it away. */
  lend(card) {
    this.#part();
    [this.#card, this.#there, this.#told] = [card, false, null];
  }
  /** Why the card cannot take the steps as things are, or null. */
  get near() {
    if (!this.#card) return "no graphics card is there";
    if (this.#warm) return "a warm cloud is worked out on the processor";
    return this.#cooler?.camera ? "a loop with a camera is worked out on the processor" : null;
  }
  /**
   * The same as `run` on the card, if one is lent and can do it, and here if not. `each` is called before every step, for whoever moves the beams, and has to be there
   * if they do move. The card counts in single precision, and does not add up what its loop does: `work` is no number from then on. Everything is back here when the promise is kept, and nothing may be changed before.
   */
  async runOn(steps = 1, each = null) {
    const card = this.#card;
    const it = this.#cooler;
    if (it?.far && (this.near || it !== this.#told || !this.#there)) await this.#recall();
    if (this.near) {
      for (let s = 0; s < steps; s++) {
        each?.();
        this.run(1);
      }
      return this;
    }
    const { psi, control, grid: { size } } = this;
    if (!this.#there) card.load(psi);
    if (it !== this.#told || !this.#there) {
      let loop = null;
      if (it) {
        // Waves are in the same order there as here.
        loop = { _gain: it.gain.map((v) => v * size), time: it.every * this.dt, most: it.most, delay: it.delay, switched: it.switched };
      }
      card.follow(loop, it?.every ?? 1, it && { last: it.last, held: control, waiting: it.waiting, since: this.#count - it.at });
    }
    [this.#there, this.#told] = [true, it];
    if (it) it.far = true;
    this.#build(true);
    card.setPotential(this.V);
    card.run(steps, {
      soon: true,
      each: each && (() => {
        each();
        this.t += this.dt;
        this.#build(true);
        return this.V;
      }),
    });
    if (!each) this.t += steps * this.dt;
    this.#count += steps;
    if (it) this.work = NaN;
    const [wave, answer] = await Promise.all([card.interleaved(), card.answer()]);
    for (let q = 0; q < size; q++) [psi.re[q], psi.im[q]] = [wave[2 * q], wave[2 * q + 1]];
    control.set(answer);
    this.#build();
    return this;
  }
  #look() {
    const { density, psi: { re, im } } = this;
    for (let q = 0; q < density.length; q++) density[q] = re[q] * re[q] + im[q] * im[q];
    return density;
  }
  #answer() {
    const it = this.#cooler;
    if (!it || this.#count - it.at < it.every) return;
    const time = (this.#count - it.at) * this.dt; // more than `every` steps where the loop has just been told to look more often
    it.at = this.#count;
    const { control, grid, density: n, spare: [z] } = this;
    const { size } = grid;
    this.#pay();
    if (it.camera) this.#watch(it, z, time);
    else {
      if (!it.last) {
        it.last = Float64Array.from(n);
        return;
      }
      for (let q = 0; q < size; q++) {
        z.re[q] = (n[q] - it.last[q]) / time;
        z.im[q] = 0;
        it.last[q] = n[q];
      }
      grid.forward(z);
      for (let q = 0; q < size; q++) {
        z.re[q] *= it.gain[q];
        z.im[q] *= it.gain[q];
      }
      grid.inverse(z);
    }
    let next = z.re;
    if (it.switched) for (let q = 0; q < size; q++) next[q] = Math.abs(next[q]) > it.most / 10 ? Math.sign(next[q]) * it.most : 0;
    else for (let q = 0; q < size; q++) next[q] = Math.min(Math.max(next[q], -it.most), it.most);
    if (it.delay) {
      it.waiting.push(Float64Array.from(next));
      if (it.waiting.length <= it.delay) return;
      next = it.waiting.shift();
    }
    control.set(next);
  }
  /**
   * One picture, and what the loop makes of it. Each wave of the density is taken for an oscillator with the frequency of sound, which the light
   * shakes: `q` is where the loop thinks it stands and `p` how fast it changes. A picture corrects both by the gains of the steady Kalman filter.
   * What stays as it is for a long time, such as the holes of vortices, is no sound, so its mean is taken out first.
   */
  #watch(it, z, time) {
    const { grid, density: n, psi: { re, im } } = this;
    const { size, other } = grid;
    const { q: x, p: v, mean, soft, turn, first, second, gain, share } = it;
    // The density with the camera's noise, and beside it the random phases that the light leaves behind, in one transform.
    for (let q = 0; q < size; q++) {
      z.re[q] = n[q];
      z.im[q] = it.kick * normal(it.random);
    }
    grid.forward(z);
    const noise = it.grain * Math.sqrt(size / 2);
    for (let q = 0; q < size; q++) {
      const o = other[q];
      if (o < q) continue; // the wave that runs the other way is its mirror image
      const [br, bi] = [((z.im[q] + z.im[o]) / 2) * soft[q], ((z.re[o] - z.re[q]) / 2) * soft[q]];
      let [yr, yi] = [((z.re[q] + z.re[o]) / 2) * soft[q], ((z.im[q] - z.im[o]) / 2) * soft[q]];
      const alone = o === q ? Math.SQRT2 : 1;
      yr += alone * noise * normal(it.random);
      if (o !== q) yi += noise * normal(it.random);
      if (it.seen === 0) [mean.re[q], mean.im[q]] = [yr, yi];
      mean.re[q] += share * (yr - mean.re[q]);
      mean.im[q] += share * (yi - mean.im[q]);
      // On to the time of this picture, with the push of the potential that has stood still meanwhile: −2Γ times the speed of the look before.
      const [c, s, w] = [turn.c[q], turn.s[q], turn.w[q]];
      const push = gain[q] * size * grid.k2[q];
      const [far, fast] = [s / w - (push * (1 - c)) / (w * w), c - (push * s) / w];
      let [xr, xi] = [x.re[q] * c + v.re[q] * far, x.im[q] * c + v.im[q] * far];
      let [wr, wi] = [v.re[q] * fast - x.re[q] * w * s, v.im[q] * fast - x.im[q] * w * s];
      const [er, ei] = [yr - mean.re[q] - soft[q] * xr, yi - mean.im[q] - soft[q] * xi];
      xr += first[q] * er;
      xi += first[q] * ei;
      wr += second[q] * er;
      wi += second[q] * ei;
      [x.re[q], x.im[q], v.re[q], v.im[q]] = [xr, xi, wr, wi];
      // The answer in the real part, and the kick in the imaginary one: A + iB, and the same for the mirror image.
      const [ar, ai] = [gain[q] * wr, gain[q] * wi];
      z.re[q] = ar - bi / size;
      z.im[q] = ai + br / size;
      if (o !== q) {
        z.re[o] = ar + bi / size;
        z.im[o] = -ai + br / size;
      }
    }
    it.seen++;
    grid.inverse(z);
    for (let q = 0; q < size; q++) {
      const [c, s] = [Math.cos(z.im[q]), Math.sin(z.im[q])];
      const r = re[q] * c - im[q] * s;
      im[q] = re[q] * s + im[q] * c;
      re[q] = r;
    }
  }
  /** Adds up everything that pushes on the atoms now. A card has the loop's part itself, and takes the rest less 1, which is the push at rest. */
  #build(far = false) {
    const { V, walls, control, fixed, grid: { x }, n, dx } = this;
    if (far) for (let q = 0; q < V.length; q++) V[q] = walls[q] - 1 + (fixed ? fixed[q] : 0);
    else if (fixed) for (let q = 0; q < V.length; q++) V[q] = walls[q] + control[q] + fixed[q];
    else for (let q = 0; q < V.length; q++) V[q] = walls[q] + control[q];
    this.#beams = this.moving?.(this.t) ?? [];
    for (const beam of this.#beams) spot(V, beam, { x, n, dx });
    const waves = this.swaying?.(this.t);
    if (waves) ripple(V, waves, this.grid);
  }
  get beams() {
    return this.#beams;
  }
  /** Lets it come to rest for a while, with what is in the way held still: steps in imaginary time. */
  settle(time) {
    const { grid, psi, V } = this;
    const { size, k2 } = grid;
    this.#there = false;
    this.#build();
    const step = 0.2;
    const fade = Float64Array.from(k2, (v) => Math.exp((-v * step) / 2) / size);
    const press = () => {
      for (let q = 0; q < size; q++) {
        const f = Math.exp((-step / 2) * (V[q] + psi.re[q] ** 2 + psi.im[q] ** 2 - 1));
        psi.re[q] *= f;
        psi.im[q] *= f;
      }
    };
    for (let i = 0; i < Math.round(time / step); i++) {
      press();
      grid.forward(psi);
      for (let q = 0; q < size; q++) {
        psi.re[q] *= fade[q];
        psi.im[q] *= fade[q];
      }
      grid.inverse(psi);
      press();
    }
    // What a loop saw before is of no use now.
    if (this.#cooler) Object.assign(this.#cooler, { last: null, waiting: [], far: false, taken: Float64Array.from(this.#look()) });
  }
  /** Puts vortices in, at the nearest corner between four points, each with the flow that the walls make of it, and lets them settle. */
  imprint(list) {
    const { n, dx, cells, psi: { re, im } } = this;
    const from = (n - cells) / 2;
    const { m, c, s } = lattice(cells, dx);
    const corner = (v) => Math.min(Math.max(Math.round(v / dx + cells / 2), 1), cells - 1);
    for (const { x, y, sign } of list) {
      const [a, b] = [corner(x), corner(y)];
      for (const [u, v, way] of [[a, b, sign], [-a, b, -sign], [a, -b, -sign], [-a, -b, sign]]) {
        const real = u > 0 && v > 0;
        for (let i = 0; i < n; i++) {
          // Outside the box there is next to nothing to turn.
          const p = Math.min(Math.max(i - from, 0), cells - 1);
          for (let j = 0, q = i * n; j < n; j++, q++) {
            const o = Math.min(Math.max(j - from, 0), cells - 1);
            const at = (p - u + cells) * m + o - v + cells;
            let [k, l] = [c[at], way * s[at]];
            if (real) {
              const r2 = ((p + 0.5 - u) ** 2 + (o + 0.5 - v) ** 2) * dx * dx;
              const low = Math.sqrt(r2 / (r2 + CORE));
              k *= low;
              l *= low;
            }
            const r = re[q] * k - im[q] * l;
            im[q] = re[q] * l + im[q] * k;
            re[q] = r;
          }
        }
      }
    }
    this.settle(3);
  }
  /** Sets it flowing `times` whole turns of the phase around the middle, for walls that leave the middle empty. */
  wind(times) {
    const { n, grid: { x }, psi: { re, im } } = this;
    for (let i = 0, q = 0; i < n; i++) {
      for (let j = 0; j < n; j++, q++) {
        const a = times * Math.atan2(x[j], x[i]);
        const [c, s] = [Math.cos(a), Math.sin(a)];
        const r = re[q] * c - im[q] * s;
        im[q] = re[q] * s + im[q] * c;
        re[q] = r;
      }
    }
    this.settle(3);
  }
  /**
   * Vortices between round walls `round` from the middle: each with the flow that such a wall makes of it, which is that of a second one beyond the wall that
   * turns the other way. A wall inside the fluid is not reckoned with, and there some of the flow starts out as sound.
   */
  imprintRound(list, round) {
    const { n, dx, grid: { x }, psi: { re, im } } = this;
    const corner = (v) => Math.round(v / dx) * dx; // between four points
    for (const { x: a, y: b, sign } of list) {
      const [u, v] = [corner(a), corner(b)];
      const far = u || v ? round ** 2 / (u * u + v * v) : 0;
      for (let i = 0, q = 0; i < n; i++) {
        for (let j = 0; j < n; j++, q++) {
          const [px, py] = [x[i] - u, x[j] - v];
          const [ox, oy] = far ? [x[i] - u * far, x[j] - v * far] : [1, 0]; // one in the middle has its image beyond everything
          const r2 = px * px + py * py;
          const low = Math.sqrt(r2 / (r2 + CORE)) / Math.sqrt(r2 * (ox * ox + oy * oy));
          const [k, l] = [low * (px * ox + py * oy), sign * low * (py * ox - px * oy)];
          const r = re[q] * k - im[q] * l;
          im[q] = re[q] * l + im[q] * k;
          re[q] = r;
        }
      }
    }
    this.settle(3);
  }
  /**
   * Leaves it as after a sudden cooling: every place has taken a phase of its own, alike only over about `length`, and the density has filled up since. Vortices of
   * both signs are all over it, with much sound.
   */
  quench(length, random = Math.random) {
    const { grid, psi, walls, spare: [z] } = this;
    const { size, k2 } = grid;
    for (let q = 0; q < size; q++) [z.re[q], z.im[q]] = [normal(random), normal(random)];
    grid.forward(z);
    for (let q = 0; q < size; q++) {
      const soft = Math.exp((-k2[q] * length * length) / 2);
      z.re[q] *= soft;
      z.im[q] *= soft;
    }
    grid.inverse(z);
    let mean = 0;
    for (let q = 0; q < size; q++) mean += (z.re[q] ** 2 + z.im[q] ** 2) / size;
    const by = 1 / Math.sqrt(mean);
    for (let q = 0; q < size; q++) {
      const there = Math.sqrt(Math.max(1 - walls[q], 0));
      [psi.re[q], psi.im[q]] = [by * z.re[q] * there, by * z.im[q] * there];
    }
    this.settle(4);
  }
  /** Shakes it: a potential of random waves, `strong` in size and with wave numbers around `k`, for an instant. What comes of it is sound. */
  shake({ strong, k, wide = k / 3, random }) {
    const { grid, psi: { re, im }, spare: [z] } = this;
    this.#there = false;
    for (let q = 0; q < grid.size; q++) [z.re[q], z.im[q]] = [normal(random), 0];
    grid.forward(z);
    let sum = 0;
    for (let q = 0; q < grid.size; q++) {
      const f = Math.exp(-((Math.sqrt(grid.k2[q]) - k) ** 2) / (2 * wide * wide));
      z.re[q] *= f;
      z.im[q] *= f;
    }
    grid.inverse(z);
    for (const v of z.re) sum += v * v;
    const by = strong / Math.sqrt(sum / grid.size);
    for (let q = 0; q < grid.size; q++) {
      const [c, s] = [Math.cos(by * z.re[q]), Math.sin(by * z.re[q])];
      const r = re[q] * c - im[q] * s;
      im[q] = re[q] * s + im[q] * c;
      re[q] = r;
    }
  }

  // --- what is measured ---------------------------------------------------------------------------------------------------------------------
  /**
   * The energy above that of the fluid at rest, in units of μ·n₀ξ², in its parts, and where it sits: `{ k, vortical, sound, pressure, squeezed }`, one
   * number to each ring of wave numbers, so that their sum times `dk` is that part's energy. √n·v is split into a part without divergence,
   * the flow around vortices, and one without curl, that of sound. `pressure` is the quantum pressure, |∇√n|²/2, and `squeezed` (n − 1)²/2.
   */
  spectra() {
    const { grid, psi, spare: [z, u, w], dA } = this;
    const { size, n, kx, ky, k2, other, ring, dk } = grid;
    this.#slopes(u, w);
    // Two real fields to each transform. First √n·v.
    for (let q = 0; q < size; q++) {
      const [a, b] = [psi.re[q], psi.im[q]];
      const r = 1 / Math.max(Math.hypot(a, b), 1e-9);
      const [ax, bx, ay, by] = [u.re[q], u.im[q], w.re[q], w.im[q]];
      z.re[q] = (a * bx - b * ax) * r;
      z.im[q] = (a * by - b * ay) * r;
      u.re[q] = (a * ax + b * bx) * r;
      u.im[q] = (a * ay + b * by) * r;
      w.re[q] = this.inside[q] ? a * a + b * b - 1 : 0;
      w.im[q] = 0;
    }
    const rings = Math.floor(n / 2);
    const [vortical, sound, pressure, squeezed] = Array.from({ length: 4 }, () => new Float64Array(rings + 1));
    for (const f of [z, u, w]) grid.forward(f);
    const per = dA / size / 2 / dk;
    for (let q = 0; q < size; q++) {
      const r = ring[q];
      if (r > rings) continue;
      const o = other[q];
      const [xr, xi, yr, yi] = [z.re[q] + z.re[o], z.im[q] - z.im[o], z.im[q] + z.im[o], z.re[o] - z.re[q]]; // twice each
      const along = k2[q] > 0 ? ((kx[q] * xr + ky[q] * yr) ** 2 + (kx[q] * xi + ky[q] * yi) ** 2) / k2[q] : 0;
      const all = xr * xr + xi * xi + yr * yr + yi * yi;
      sound[r] += (along / 4) * per;
      vortical[r] += ((all - along) / 4) * per;
      pressure[r] += (u.re[q] ** 2 + u.im[q] ** 2) * per;
      squeezed[r] += (w.re[q] ** 2 + w.im[q] ** 2) * per;
    }
    return { k: Float64Array.from({ length: rings + 1 }, (_, i) => i * dk), dk, vortical, sound, pressure, squeezed };
  }
  /** The energies of the four parts, `{ vortical, sound, pressure, squeezed }`, without their spectra and so several times as fast. Those of the walls and what is close to them are left out. */
  energies() {
    const { grid, psi, inside, spare: [z, u, w], dA } = this;
    const { size, kx, ky, k2, other } = grid;
    this.#slopes(u, w);
    let [pressure, squeezed, along, all] = [0, 0, 0, 0];
    for (let q = 0; q < size; q++) {
      const a = psi.re[q], b = psi.im[q];
      const n = a * a + b * b;
      const r = 1 / Math.max(Math.sqrt(n), 1e-9);
      z.re[q] = (a * u.im[q] - b * u.re[q]) * r;
      z.im[q] = (a * w.im[q] - b * w.re[q]) * r;
      if (!inside[q]) continue;
      pressure += ((a * u.re[q] + b * u.im[q]) ** 2 + (a * w.re[q] + b * w.im[q]) ** 2) * r * r;
      squeezed += (n - 1) ** 2;
    }
    grid.forward(z);
    for (let q = 0; q < size; q++) {
      const o = other[q];
      const fr = z.re[q], fi = z.im[q], or = z.re[o], oi = z.im[o];
      const plain = fr * fr + fi * fi;
      all += plain;
      // As in spectraAt: |k̂·v|² from a wave and the one that runs the other way.
      if (k2[q]) along += (plain + ((kx[q] * kx[q] - ky[q] * ky[q]) * (fr * or - fi * oi) + 2 * kx[q] * ky[q] * (fr * oi + fi * or)) / k2[q]) / 2;
    }
    return { vortical: ((all - along) * dA) / size / 2, sound: (along * dA) / size / 2, pressure: (pressure * dA) / 2, squeezed: (squeezed * dA) / 2 };
  }
  /**
   * The same parts at the wave numbers of `ways`, a `Directions` for this grid: smooth curves with as many points as one likes, where `spectra` has a sum for each
   * ring. Each is a density in k whose integral over all k is that part's energy, in `energies`, with `squeezed` among them too. For the flow
   * it is the power spectrum of √n·v, which leaves the phase of the atoms out.
   *
   * With `phase` it is in, as the paper has it: ∇ψ is made of the three parts times e^{iΘ}, and their spectra and `coupling`, what each two of them
   * make together, add up at every k to `kinetic`, the spectrum of the whole kinetic energy. `coupling` is above and below zero and adds up to nothing.
   *
   * The walls and what is close to them have a quantum pressure too, more than many vortices. With `edges` false it is left out, but with `phase` only of `energies`, since the spectra have to add up.
   */
  spectraAt(ways, { phase = false, edges = true } = {}) {
    const { grid, psi, spare: [z, u, w], dA } = this;
    const { size } = grid;
    if (ways.n !== this.n || ways.dx !== this.dx) throw new RangeError(`these directions are for ${ways.n} points each way ${ways.dx} apart, and the fluid has ${this.n}, ${this.dx} apart`);
    const { m } = ways;
    this.#slopes(u, w);
    const energies = { vortical: 0, sound: 0, pressure: 0, squeezed: 0 };
    for (let q = 0; q < size; q++) {
      const [a, b] = [psi.re[q], psi.im[q]];
      const r = 1 / Math.max(Math.hypot(a, b), 1e-9);
      const [ax, bx, ay, by] = [u.re[q], u.im[q], w.re[q], w.im[q]];
      z.re[q] = (a * bx - b * ax) * r;
      z.im[q] = (a * by - b * ay) * r;
      const whole = edges || phase || this.inside[q] ? r : 0;
      u.re[q] = (a * ax + b * bx) * whole;
      u.im[q] = (a * ay + b * by) * whole;
      if (edges || this.inside[q]) energies.pressure += ((u.re[q] ** 2 + u.im[q] ** 2) * dA) / 2;
      if (this.inside[q]) energies.squeezed += ((a * a + b * b - 1) ** 2 * dA) / 2;
    }
    const { along: ks, back } = ways;
    if (!phase) {
      const flow = ways.waves(z, 0);
      let [along, all] = [0, 0];
      const press = ways.waves(u, 1);
      const [t, d] = [ways.room(2), ways.room(3)];
      // Two real fields packed as f = x + iy have |x|² + |y|² = (|f|² + |f'|²)/2, with f' the wave that runs the other way, and |x|² − |y|² + 2i·Re(x*y) = f·f'.
      for (let j = 0, q = 0; j < m; j++) {
        for (let i = 0, ky = ks[j]; i < m; i++, q++) {
          const o = back[j] * m + back[i];
          const kx = ks[i];
          const k2 = kx * kx + ky * ky || 1;
          const fr = flow.re[q], fi = flow.im[q], or = flow.re[o], oi = flow.im[o];
          const plain = (fr * fr + fi * fi + or * or + oi * oi) / 2, x = fr * or - fi * oi, y = fr * oi + fi * or;
          all += plain;
          along += (plain + ((kx * kx - ky * ky) * x + 2 * kx * ky * y) / k2) / 2;
          t.re[q] = plain;
          t.im[q] = x;
          d.re[q] = y;
          d.im[q] = (press.re[q] ** 2 + press.im[q] ** 2 + press.re[o] ** 2 + press.im[o] ** 2) / 2;
        }
      }
      [energies.sound, energies.vortical] = [(along * dA) / (m * m) / 2, ((all - along) * dA) / (m * m) / 2];
      ways.places(t);
      ways.places(d);
      const [sound, vortical] = ways.parts(t.re, t.im, d.re);
      return { k: ways.k, vortical, sound, pressure: ways.spectrum(d.im), energies };
    }
    // The part along k, k̂(k̂·v), packed the same way: (f + e^{2iθ} f'*)/2. Then back to the places. This is done on the points of the grid, as in spectra(): the parts then
    // stay where the fluid is, what each adds up to is its energy, and the two together have none. A flow of the whole box goes with the part across.
    const [flow, part] = [grid.room(), grid.room()];
    flow.re.set(z.re);
    flow.im.set(z.im);
    grid.forward(flow);
    let [along, all] = [0, 0];
    for (let q = 0; q < size; q++) {
      const { other, kx, ky, k2 } = grid;
      const o = other[q];
      all += flow.re[q] ** 2 + flow.im[q] ** 2;
      if (!k2[q]) continue;
      const c = (kx[q] ** 2 - ky[q] ** 2) / k2[q], s = (2 * kx[q] * ky[q]) / k2[q];
      part.re[q] = (flow.re[q] + c * flow.re[o] + s * flow.im[o]) / 2;
      part.im[q] = (flow.im[q] + s * flow.re[o] - c * flow.im[o]) / 2;
      along += part.re[q] ** 2 + part.im[q] ** 2;
    }
    [energies.sound, energies.vortical] = [(along * dA) / size / 2, ((all - along) * dA) / size / 2];
    grid.inverse(part);
    // Each part times e^{iΘ}, and i for the two of the flow, along x and along y, in waves.
    const [px, py] = [grid.room(), grid.room()];
    const pieces = [0, 1, 2].map((which) => {
      for (let i = 0, q = 0; i < this.n; i++) {
        for (let j = 0; j < this.n; j++, q++) {
          const r = 1 / Math.max(Math.hypot(psi.re[q], psi.im[q]), 1e-9);
          const c = psi.re[q] * r, s = psi.im[q] * r;
          const sx = part.re[q] / size, sy = part.im[q] / size;
          const vx = which === 0 ? z.re[q] - sx : which === 1 ? sx : u.re[q];
          const vy = which === 0 ? z.im[q] - sy : which === 1 ? sy : u.im[q];
          const er = which === 2 ? c : -s, ei = which === 2 ? s : c;
          px.re[q] = vx * er;
          px.im[q] = vx * ei;
          py.re[q] = vy * er;
          py.im[q] = vy * ei;
        }
      }
      return [ways.waves(px, 2 + 2 * which), ways.waves(py, 3 + 2 * which)];
    });
    const [t, d] = [ways.room(0), ways.room(1)];
    for (const f of [t.re, t.im, d.re, d.im]) f.fill(0);
    const [[ax, ay], [bx, by], [cx, cy]] = pieces;
    for (const [a, b, c] of [[ax, bx, cx], [ay, by, cy]]) {
      for (const name of ["re", "im"]) {
        const [x, y, w] = [a[name], b[name], c[name]];
        for (let q = 0; q < m * m; q++) {
          t.re[q] += x[q] * x[q];
          t.im[q] += y[q] * y[q];
          d.re[q] += w[q] * w[q];
          d.im[q] += (x[q] + y[q] + w[q]) ** 2;
        }
      }
    }
    // The means of each wave and the one that runs the other way, which have the same directions around them.
    for (const f of [t.re, t.im, d.re, d.im]) {
      for (let j = 0, q = 0; j < m; j++) {
        for (let i = 0; i < m; i++, q++) {
          const o = back[j] * m + back[i];
          if (o > q) f[q] = f[o] = (f[q] + f[o]) / 2;
        }
      }
    }
    ways.places(t);
    ways.places(d);
    const [vortical, sound, pressure, kinetic] = [t.re, t.im, d.re, d.im].map((f) => ways.spectrum(f));
    return { k: ways.k, vortical, sound, pressure, kinetic, coupling: kinetic.map((v, i) => v - vortical[i] - sound[i] - pressure[i]), energies };
  }
  /** ∂ψ/∂x and ∂ψ/∂y. */
  #slopes(u, w, psi = this.psi) {
    const { grid } = this;
    const { size, sx, sy } = grid;
    u.re.set(psi.re);
    u.im.set(psi.im);
    grid.forward(u);
    for (let q = 0; q < size; q++) {
      const [a, b] = [u.re[q] / size, u.im[q] / size];
      w.re[q] = -sy[q] * b;
      w.im[q] = sy[q] * a;
      u.re[q] = -sx[q] * b;
      u.im[q] = sx[q] * a;
    }
    grid.inverse(u);
    grid.inverse(w);
  }
  /** All the energy there is, less that of as many atoms with n = 1 and nothing in the way: Σ |∇ψ|²/2 + V|ψ|² + (|ψ|² − 1)²/2, with the walls and the beams and without the loop. */
  energy() {
    const { grid, psi, V, control, spare: [z], dA } = this;
    const { size, k2 } = grid;
    z.re.set(psi.re);
    z.im.set(psi.im);
    grid.forward(z);
    let sum = 0;
    for (let q = 0; q < size; q++) sum += (0.5 * k2[q] * (z.re[q] ** 2 + z.im[q] ** 2)) / size;
    for (let q = 0; q < size; q++) {
      const n = psi.re[q] ** 2 + psi.im[q] ** 2;
      sum += (V[q] - control[q]) * n + 0.5 * n * n - n;
    }
    return sum * dA;
  }
  /** How many atoms there are, in units of n₀ξ². */
  atoms() {
    return this.#look().reduce((s, v) => s + v, 0) * this.dA;
  }
  /**
   * The vortices, as `[{ x, y, sign }]`: places that the phase runs around once. Only well inside the box, and not where a beam has pushed the atoms
   * away, since a phase means nothing where there are none.
   */
  vortices() {
    const { n, dx, inside, psi: { re, im }, V, walls, control, grid: { x } } = this;
    // How often the short way from one value of ψ to the next goes through the negative real axis, upwards −1 and downwards 1: around four points that adds up to
    // the turns of the phase.
    const through = (p, q) => {
      const up = im[p] < 0;
      if (up === im[q] < 0) return 0;
      const side = re[p] * im[q] - re[q] * im[p]; // where it meets the axis, times im[q] − im[p]
      return up ? (side < 0 ? -1 : 0) : side > 0 ? 1 : 0;
    };
    const out = [];
    for (let i = 0; i < n - 1; i++) {
      for (let j = 0, q = i * n; j < n - 1; j++, q++) {
        if (!inside[q]) continue;
        const low = im[q] < 0;
        if (low === im[q + n] < 0 && low === im[q + n + 1] < 0 && low === im[q + 1] < 0) continue;
        const round = through(q, q + n) + through(q + n, q + n + 1) + through(q + n + 1, q + 1) + through(q + 1, q);
        if (!round) continue;
        if (V[q] - walls[q] - control[q] > 0.4) continue;
        // Where the plane through the four corners is zero.
        const [r, s] = [re, im].map((f) => [(f[q] + f[q + n] + f[q + 1] + f[q + n + 1]) / 4, (f[q + n] + f[q + n + 1] - f[q] - f[q + 1]) / 2, (f[q + 1] + f[q + n + 1] - f[q] - f[q + n]) / 2]);
        const det = r[1] * s[2] - r[2] * s[1];
        const at = [(r[2] * s[0] - r[0] * s[2]) / det, (r[0] * s[1] - r[1] * s[0]) / det].map((v) => (Math.abs(v) < 0.5 ? v : Math.sign(v) * 0.5 || 0));
        out.push({ x: x[i] + (0.5 + at[0]) * dx, y: x[j] + (0.5 + at[1]) * dx, sign: round > 0 ? 1 : -1 });
      }
    }
    return out;
  }
  /**
   * Who gives energy to the motion at large scales. For each K the density and the current are smoothed with e^{−k²/2K²}, and `held` is the energy of
   * that smooth motion, ∫|j̄|²/2n̄. It changes by what comes `up` from the smaller scales through the stresses that the smoothing hides, by the
   * pressure where the smooth flow spreads or converges (`pressure`), by the `beams` with the walls, and by the `loop`: these four add up to its rate
   * of change. `up` below zero is energy handed down, as in a stirred cup of tea; above zero it is an inverse transfer.
   */
  flux(list) {
    const { grid, psi, V, control, spare: [z, u, w] } = this;
    const { size, k2 } = grid;
    const coarse = this.#coarse();
    const { small, pick } = coarse;
    // Pairs of real fields, each as one complex one, in waves that the smaller grid has too.
    const kept = [];
    const keep = (a, b) => {
      for (let q = 0; q < size; q++) [z.re[q], z.im[q]] = [a(q), b(q)];
      grid.forward(z);
      const it = small.room();
      for (let p = 0; p < small.size; p++) if (pick[p] >= 0) [it.re[p], it.im[p]] = [z.re[pick[p]] / size, z.im[pick[p]] / size];
      kept.push(it);
    };
    const { re: a, im: b } = psi;
    this.#slopes(u, w);
    const [ux, uy] = [u, w].map((f) => ({ re: Float64Array.from(f.re), im: Float64Array.from(f.im) }));
    // The density and what the pressure and the stresses add up to along the diagonal.
    const bump = grid.room();
    for (let q = 0; q < size; q++) bump.re[q] = a[q] * a[q] + b[q] * b[q];
    const dens = Float64Array.from(bump.re);
    grid.forward(bump);
    for (let q = 0; q < size; q++) {
      bump.re[q] *= (0.25 * k2[q]) / size;
      bump.im[q] *= (0.25 * k2[q]) / size;
    }
    grid.inverse(bump);
    const trace = (q) => (ux.re[q] ** 2 + ux.im[q] ** 2 + uy.re[q] ** 2 + uy.im[q] ** 2 + bump.re[q] + dens[q] * dens[q]) / 2;
    keep((q) => dens[q], trace);
    keep((q) => a[q] * ux.im[q] - b[q] * ux.re[q], (q) => a[q] * uy.im[q] - b[q] * uy.re[q]);
    // How the current changes under a part h = Hψ of the motion: with ψ̇ = −ih it is Re(h̄∇ψ − ψ̄∇h).
    const h = grid.room();
    const pushed = (part) => {
      part(h);
      this.#slopes(u, w, h);
      const change = (s, d) => (q) => h.re[q] * s.re[q] + h.im[q] * s.im[q] - a[q] * d.re[q] - b[q] * d.im[q];
      keep(change(ux, u), change(uy, w));
    };
    pushed((h) => {
      h.re.set(a);
      h.im.set(b);
      grid.forward(h);
      for (let q = 0; q < size; q++) {
        h.re[q] *= (0.5 * k2[q]) / size;
        h.im[q] *= (0.5 * k2[q]) / size;
      }
      grid.inverse(h);
      for (let q = 0; q < size; q++) {
        h.re[q] += dens[q] * a[q];
        h.im[q] += dens[q] * b[q];
      }
    });
    const change = Float64Array.from({ length: size }, (_, q) => 2 * (a[q] * h.im[q] - b[q] * h.re[q]));
    keep((q) => change[q], () => 0);
    const by = (field) => pushed((h) => {
      for (let q = 0; q < size; q++) {
        const v = field(q);
        h.re[q] = v * a[q];
        h.im[q] = v * b[q];
      }
    });
    by((q) => V[q] - control[q]);
    by((q) => control[q]);
    const dS = small.dx * small.dx;
    const f = kept.map(() => small.room());
    const [g, d] = [small.room(), small.room()];
    return list.map((K) => {
      kept.forEach((it, i) => {
        for (let p = 0; p < small.size; p++) {
          const soft = Math.exp(-small.k2[p] / (2 * K * K));
          f[i].re[p] = it.re[p] * soft;
          f[i].im[p] = it.im[p] * soft;
        }
        small.inverse(f[i]);
      });
      const [{ re: dn, im: tr }, { re: jx, im: jy }, { re: ax, im: ay }, { re: grow }, { re: bx, im: by_ }, { re: cx, im: cy }] = f;
      // ∇·ū, both components in one transform again.
      for (let p = 0; p < small.size; p++) {
        const rho = Math.max(dn[p], 1e-3);
        g.re[p] = jx[p] / rho;
        g.im[p] = jy[p] / rho;
      }
      const [vx, vy] = [Float64Array.from(g.re), Float64Array.from(g.im)];
      small.forward(g);
      for (let p = 0; p < small.size; p++) {
        const o = small.other[p];
        const [xr, xi, yr, yi] = [g.re[p] + g.re[o], g.im[p] - g.im[o], g.im[p] + g.im[o], g.re[o] - g.re[p]];
        d.re[p] = -(small.sx[p] * xi + small.sy[p] * yi) / 2 / small.size;
        d.im[p] = (small.sx[p] * xr + small.sy[p] * yr) / 2 / small.size;
      }
      small.inverse(d);
      let [held, pressure, inner, beams, loop] = [0, 0, 0, 0, 0];
      for (let p = 0; p < small.size; p++) {
        const v2 = vx[p] * vx[p] + vy[p] * vy[p];
        held += 0.5 * dn[p] * v2;
        pressure += (tr[p] - 0.5 * dn[p] * v2) * d.re[p];
        inner += vx[p] * ax[p] + vy[p] * ay[p] - 0.5 * v2 * grow[p];
        beams += vx[p] * bx[p] + vy[p] * by_[p];
        loop += vx[p] * cx[p] + vy[p] * cy[p];
      }
      return { K, held: held * dS, up: (inner - pressure) * dS, pressure: pressure * dS, beams: beams * dS, loop: loop * dS };
    });
  }
  /** Half as many points each way, and where each of its waves is among those of the full grid. */
  #coarse() {
    if (this.coarse) return this.coarse;
    const { grid, n } = this;
    const small = new Waves(n / 2, grid.side, grid.rows);
    const at = new Map();
    const name = (g, q) => Math.round(g.kx[q] / g.dk) * 65536 + Math.round(g.ky[q] / g.dk);
    for (let q = 0; q < grid.size; q++) at.set(name(grid, q), q);
    const edge = n / 4;
    const pick = Int32Array.from({ length: small.size }, (_, p) => (Math.round(Math.abs(small.kx[p]) / small.dk) >= edge || Math.round(Math.abs(small.ky[p]) / small.dk) >= edge ? -1 : at.get(name(small, p))));
    return (this.coarse = { small, pick });
  }
}

/** The share of vortices whose nearest neighbour turns the same way: ½ for signs drawn by lot, less for pairs and more for groups. */
export function likeness(list) {
  if (list.length < 2) return 0.5;
  let same = 0;
  for (const a of list) {
    let [far, sign] = [Infinity, 0];
    for (const b of list) {
      const d = (a.x - b.x) ** 2 + (a.y - b.y) ** 2;
      if (d < far && a !== b) [far, sign] = [d, b.sign];
    }
    if (sign === a.sign) same++;
  }
  return same / list.length;
}
