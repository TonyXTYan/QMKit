// Hofstadter butterfly and chiral edge states: a Harper–Hofstadter lattice in a uniform flux, with a packet that can be launched on an edge
// or in the bulk, and sites that a hand can cut out. ħ = J = a = 1. Landau gauge A = (+B y, 0, 0), so a hop to the right at height y carries
// the Peierls phase exp(+i 2π α y). A positive α is a field into the page for a positive charge. The gap with Chern number sign(α), counted
// as ∂n/∂α, stays open for 0 < |α| < 1/2. Outside 0.08 to 0.45 the lattice is too small to show that edge state, and the launch is a plain
// boundary packet.

import { css, phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, percent, pixels, polyline, signed } from "./kit/draw.js";
import { axes } from "./kit/axes.js";
import { canvas } from "./kit/pictures.js";

const { PI, abs, atan2, cos, exp, floor, hypot, max, min, round, sin, sqrt } = Math;

export const NX = 32;
export const NY = 24;
export const N_SITES = NX * NY;
export const DT = 0.15; // ħ/J, one Chebyshev step
export const E_MAX = 4.05; // above ||H|| ≤ 4J, so the scaled Hamiltonian stays inside [−1, 1]
export const CHEB_ORDER = 12;
const SIGMA_X = 2.5;
const BULK = { x: 12, y: 11, kx: 2.4, ky: 1.8 };
const FLUX_MARKS = [
  [0, "0"], [0.25, "+1/4"], [-0.25, "−1/4"], [1 / 3, "+1/3"], [-1 / 3, "−1/3"],
  [1 / 6, "+1/6"], [-1 / 6, "−1/6"], [0.5, "+1/2"], [-0.5, "−1/2"],
];

const gcd = (a, b) => {
  let x = abs(a);
  let y = abs(b);
  while (y) [x, y] = [y, x % y];
  return x;
};

/** Bessel J_0(x) … J_max(x) by Miller's downward recurrence, normalised by J_0 + 2 J_2 + 2 J_4 + …. */
export function besselJ(maxK, x) {
  if (!(x > 0)) {
    const out = new Float64Array(maxK + 1);
    out[0] = 1;
    return out;
  }
  const M = maxK + 24;
  const v = new Float64Array(M + 2);
  v[M] = 1e-30;
  for (let k = M; k >= 1; k--) v[k - 1] = ((2 * k) / x) * v[k] - v[k + 1];
  let sum = v[0];
  for (let k = 2; k <= M; k += 2) sum += 2 * v[k];
  return Float64Array.from({ length: maxK + 1 }, (_, k) => v[k] / sum);
}
const BESSEL = besselJ(CHEB_ORDER, E_MAX * DT);

/** Eigenvalues, and eigenvectors if asked, of a real symmetric n × n matrix in row-major order. Jacobi rotations. */
export function jacobiSym(A, n, needVecs = false) {
  const a = Float64Array.from(A);
  const v = new Float64Array(needVecs ? n * n : 0);
  if (needVecs) for (let i = 0; i < n; i++) v[i * n + i] = 1;
  for (let iter = 0; iter < 60 * n * n; iter++) {
    let p = 0;
    let q = 1;
    let maxOff = 0;
    for (let i = 0; i < n; i++) {
      for (let j = i + 1; j < n; j++) {
        const off = abs(a[i * n + j]);
        if (off > maxOff) [maxOff, p, q] = [off, i, j];
      }
    }
    if (maxOff < 1e-12) break;
    const [app, aqq, apq] = [a[p * n + p], a[q * n + q], a[p * n + q]];
    const tau = (aqq - app) / (2 * apq);
    const t = tau >= 0 ? 1 / (tau + hypot(1, tau)) : -1 / (-tau + hypot(1, tau));
    const c = 1 / hypot(1, t);
    const s = t * c;
    a[p * n + p] = app - t * apq;
    a[q * n + q] = aqq + t * apq;
    a[p * n + q] = a[q * n + p] = 0;
    for (let k = 0; k < n; k++) {
      if (k === p || k === q) continue;
      const [akp, akq] = [a[k * n + p], a[k * n + q]];
      a[k * n + p] = a[p * n + k] = c * akp - s * akq;
      a[k * n + q] = a[q * n + k] = s * akp + c * akq;
    }
    if (needVecs) {
      for (let k = 0; k < n; k++) {
        const [vkp, vkq] = [v[k * n + p], v[k * n + q]];
        v[k * n + p] = c * vkp - s * vkq;
        v[k * n + q] = s * vkp + c * vkq;
      }
    }
  }
  return { vals: Float64Array.from({ length: n }, (_, i) => a[i * n + i]), vecs: v };
}

/** Eigenvalues of a real symmetric matrix: Householder tridiagonal form, then implicit QL. */
export function eigSym(A, n) {
  const a = Float64Array.from(A);
  const d = new Float64Array(n);
  const e = new Float64Array(n);
  for (let i = 0; i < n - 1; i++) {
    let scale = 0;
    for (let k = i + 1; k < n; k++) scale += abs(a[k * n + i]);
    if (scale === 0) {
      e[i] = a[(i + 1) * n + i];
      continue;
    }
    let h = 0;
    for (let k = i + 1; k < n; k++) {
      a[k * n + i] /= scale;
      h += a[k * n + i] * a[k * n + i];
    }
    let f = a[(i + 1) * n + i];
    let g = f > 0 ? -sqrt(h) : sqrt(h);
    e[i] = scale * g;
    h -= f * g;
    a[(i + 1) * n + i] = f - g;
    f = 0;
    for (let j = i + 1; j < n; j++) {
      a[i * n + j] = a[j * n + i] / h;
      g = 0;
      for (let k = i + 1; k <= j; k++) g += a[j * n + k] * a[k * n + i];
      for (let k = j + 1; k < n; k++) g += a[k * n + j] * a[k * n + i];
      e[j] = g / h;
      f += e[j] * a[j * n + i];
    }
    const hh = f / (h + h);
    for (let j = i + 1; j < n; j++) {
      f = a[j * n + i];
      e[j] = g = e[j] - hh * f;
      for (let k = i + 1; k <= j; k++) a[j * n + k] -= f * e[k] + g * a[k * n + i];
    }
  }
  d[n - 1] = a[(n - 1) * n + n - 1];
  e[n - 1] = 0;
  for (let i = 0; i < n - 1; i++) d[i] = a[i * n + i];
  for (let l = 0; l < n; l++) {
    for (let iter = 0; iter < 40; iter++) {
      let m = l;
      while (m < n - 1) {
        if (abs(e[m]) <= 1e-14 * (abs(d[m]) + abs(d[m + 1]))) break;
        m++;
      }
      if (m === l) break;
      let g = (d[l + 1] - d[l]) / (2 * e[l]);
      let r = hypot(g, 1);
      g = d[m] - d[l] + e[l] / (g + (g >= 0 ? r : -r));
      let s = 1;
      let c = 1;
      let p = 0;
      let i = m - 1;
      for (; i >= l; i--) {
        const f = s * e[i];
        const b = c * e[i];
        r = hypot(f, g);
        e[i + 1] = r;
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
      }
      if (r === 0 && i >= l) continue;
      d[l] -= p;
      e[l] = g;
      e[m] = 0;
    }
  }
  return d;
}

/** Harper matrix of flux p/q at momenta (kx, ky) of the magnetic Brillouin zone. Real embedding of the Hermitian q × q problem. */
export function harperEigenvalues(p, q, kx, ky) {
  const alpha = p / q;
  const n = 2 * q;
  const A = new Float64Array(n * n);
  const add = (i, j, re, im) => {
    A[i * n + j] += re;
    A[(i + q) * n + (j + q)] += re;
    A[i * n + (j + q)] -= im;
    A[(i + q) * n + j] += im;
  };
  for (let m = 0; m < q; m++) {
    add(m, m, -2 * cos(kx - 2 * PI * alpha * m), 0);
    const next = (m + 1) % q;
    const phase = m === q - 1 ? q * ky : 0;
    add(m, next, -cos(phase), -sin(phase));
    add(next, m, -cos(phase), sin(phase));
  }
  const sorted = [...eigSym(A, n)].sort((a, b) => a - b);
  return Float64Array.from({ length: q }, (_, i) => 0.5 * (sorted[2 * i] + sorted[2 * i + 1]));
}

/** Band edges of the infinite lattice at a rational flux, from a sample of the magnetic Brillouin zone. */
export function bandEdges(p, q, samples = 10) {
  const bands = Array.from({ length: q }, () => [Infinity, -Infinity]);
  for (let ix = 0; ix < samples; ix++) {
    const kx = (2 * PI * ix) / (q * samples);
    for (let iy = 0; iy < samples; iy++) {
      const e = harperEigenvalues(p, q, kx, (2 * PI * iy) / (q * samples));
      e.forEach((v, i) => {
        bands[i][0] = min(bands[i][0], v);
        bands[i][1] = max(bands[i][1], v);
      });
    }
  }
  return bands.sort((a, b) => a[0] - b[0]);
}

const BUTTERFLY = { cols: 241, rows: 161, e0: -4.2, e1: 4.2 };
let butterflyCache = null;
/** Histogram of the Hofstadter spectrum on α ∈ [−1/2, 1/2], denser than a handful of momenta. */
export function butterfly() {
  if (butterflyCache) return butterflyCache;
  const { cols, rows, e0, e1 } = BUTTERFLY;
  const hist = new Float32Array(cols * rows);
  const add = (alpha, energy) => {
    const i = round(((alpha + 0.5) / 1) * (cols - 1));
    const j = round(((e1 - energy) / (e1 - e0)) * (rows - 1));
    if (i >= 0 && i < cols && j >= 0 && j < rows) hist[j * cols + i] += 1;
  };
  for (let ix = 0; ix < 36; ix++) {
    for (let iy = 0; iy < 36; iy++) {
      const e = -2 * cos((2 * PI * ix) / 36) - 2 * cos((2 * PI * iy) / 36);
      add(0, e);
    }
  }
  for (let q = 2; q <= 22; q++) {
    const samples = q <= 8 ? 8 : 6;
    for (let p = 1; p <= q; p++) {
      if (gcd(p, q) !== 1) continue;
      for (const sign of p === q ? [1] : [1, -1]) {
        const alpha = (sign * p) / q;
        if (abs(alpha) > 0.5 + 1e-12) continue;
        for (let ix = 0; ix < samples; ix++) {
          const kx = (2 * PI * ix) / (q * samples);
          for (let iy = 0; iy < samples; iy++) {
            for (const e of harperEigenvalues(sign * p, q, kx, (2 * PI * iy) / (q * samples))) add(alpha, e);
          }
        }
      }
    }
  }
  let peak = 1;
  for (const v of hist) peak = max(peak, v);
  return (butterflyCache = { ...BUTTERFLY, hist, peak });
}

/** Spectrum at one flux, for tests: every energy that the histogram counted near that α. */
export function spectrumAt(alpha, width = 0.012) {
  const { cols, rows, e0, e1, hist } = butterfly();
  const out = [];
  const i0 = max(0, floor(((alpha - width + 0.5) / 1) * (cols - 1)));
  const i1 = min(cols - 1, Math.ceil(((alpha + width + 0.5) / 1) * (cols - 1)));
  for (let j = 0; j < rows; j++) {
    let hit = 0;
    for (let i = i0; i <= i1; i++) hit += hist[j * cols + i];
    if (hit) out.push(e1 - ((e1 - e0) * j) / (rows - 1));
  }
  return out;
}

export function buildMask(preset) {
  const mask = new Uint8Array(N_SITES).fill(1);
  if (preset === "notch") {
    for (let y = NY - 4; y < NY; y++) for (let x = 14; x < 18; x++) mask[y * NX + x] = 0;
  } else if (preset === "corner") {
    for (let y = NY - 6; y < NY; y++) for (let x = NX - 6; x < NX; x++) mask[y * NX + x] = 0;
    for (let y = NY - 3; y < NY; y++) for (let x = 15; x < 18; x++) mask[y * NX + x] = 0;
  }
  return mask;
}

/**
 * Harper–Hofstadter Hamiltonian on the occupied sites. Hopping to the right at height y is −J exp(+i 2π α y), and hopping up is −J.
 * `scale` multiplies the result, so the same loop serves H and H / E_max.
 */
export function applyH(reIn, imIn, reOut, imOut, mask, alpha, scale = 1) {
  reOut.fill(0);
  imOut.fill(0);
  for (let y = 0; y < NY; y++) {
    const th = 2 * PI * alpha * y;
    const cy = cos(th);
    const sy = sin(th);
    const row = y * NX;
    for (let x = 0; x < NX; x++) {
      const idx = row + x;
      if (!mask[idx]) continue;
      let sr = 0;
      let si = 0;
      if (x + 1 < NX && mask[idx + 1]) {
        const rr = reIn[idx + 1];
        const ii = imIn[idx + 1];
        sr -= cy * rr + sy * ii;
        si -= cy * ii - sy * rr;
      }
      if (x - 1 >= 0 && mask[idx - 1]) {
        const rr = reIn[idx - 1];
        const ii = imIn[idx - 1];
        sr -= cy * rr - sy * ii;
        si -= cy * ii + sy * rr;
      }
      if (y + 1 < NY && mask[idx + NX]) {
        sr -= reIn[idx + NX];
        si -= imIn[idx + NX];
      }
      if (y - 1 >= 0 && mask[idx - NX]) {
        sr -= reIn[idx - NX];
        si -= imIn[idx - NX];
      }
      reOut[idx] = sr * scale;
      imOut[idx] = si * scale;
    }
  }
}

/** How many ribbon eigensystems have been solved since the page, or the test, started. */
export let ribbonSolves = 0;

/** Ribbon H(kx) of a strip open in y: on-site −2 cos(kx − 2π α y), hop −1 between rows. */
export function ribbonStates(alpha, kx) {
  ribbonSolves++;
  const M = new Float64Array(NY * NY);
  for (let y = 0; y < NY; y++) {
    M[y * NY + y] = -2 * cos(kx - 2 * PI * alpha * y);
    if (y + 1 < NY) M[y * NY + y + 1] = M[(y + 1) * NY + y] = -1;
  }
  const { vals, vecs } = jacobiSym(M, NY, true);
  return [...vals.keys()].map((i) => {
    let top = 0;
    let bot = 0;
    const vec = new Float64Array(NY);
    for (let y = 0; y < NY; y++) {
      vec[y] = vecs[y * NY + i];
      if (y >= NY - 4) top += vec[y] * vec[y];
      if (y < 4) bot += vec[y] * vec[y];
    }
    if (vec[NY - 1] < 0) for (let y = 0; y < NY; y++) vec[y] = -vec[y];
    return { E: vals[i], vec, top, bot };
  }).sort((a, b) => a.E - b.E);
}

/** Chern number of the gap above the lowest `r` bands at flux p/q, from the Diophantine equation r = q s + p t. */
export function gapChern(p, q, r = 1) {
  const sign = p < 0 ? -1 : 1;
  p = abs(p);
  for (let t = -Math.floor(q / 2); t <= Math.floor(q / 2); t++) {
    if ((r - p * t) % q === 0) return sign * t;
  }
  return null;
}

/** Exact small-denominator flux, or null. The slider step is 0.01, so a hit is closer than half a step. */
export function rationalFlux(alpha) {
  const marks = [[1, 6], [1, 5], [1, 4], [1, 3], [2, 5], [1, 2]];
  for (const [p, q] of marks) {
    if (abs(abs(alpha) - p / q) < 0.005) return [alpha < 0 ? -p : p, q];
  }
  return null;
}

/** The flux the Hamiltonian uses: a slider value beside 1/6 or 1/3 is taken as that exact fraction. */
export function snappedFlux(alpha) {
  const rat = rationalFlux(alpha);
  return rat ? rat[0] / rat[1] : alpha;
}

const gapCache = new Map();
const launchCache = new Map();

/** Top-edge state in the gap with Chern number ±1, or null if none is well localised there. */
export function topEdgeMode(alpha, kx, gap = lowestGap(alpha)) {
  let best = null;
  for (const state of ribbonStates(alpha, kx)) {
    if (state.top < 0.45) continue;
    if (gap && (state.E < gap[0] - 0.08 || state.E > gap[1] + 0.08)) continue;
    if (!best || state.top > best.top) best = state;
  }
  return best;
}

/**
 * The gap with Chern number sign(α), from n = s + t α with s = 0 and t = 1.
 * At flux p/q that is the gap above band p. It stays open for every flux between 0 and 1/2.
 * Outside 0.08 to 0.45 the edge state is wider than the 24 rows, so the gap is not used.
 */
export function lowestGap(alpha) {
  alpha = snappedFlux(alpha);
  if (gapCache.has(alpha)) return gapCache.get(alpha);
  let [p, q] = rationalFlux(alpha) ?? [round(alpha * 100), 100];
  p = abs(p);
  const g = gcd(p, q);
  [p, q] = [p / g, q / g];
  let gap = null;
  if (q > 0 && p / q > 0.075 && p / q < 0.455) {
    let below = -Infinity;
    let above = Infinity;
    for (const kx of [0, PI / q]) for (const ky of [0, PI / q]) {
      const e = harperEigenvalues(p, q, kx, ky);
      below = max(below, e[p - 1]);
      above = min(above, e[p]);
    }
    if (above - below > 0.15) gap = [below, above, Math.sign(alpha)];
  }
  gapCache.set(alpha, gap);
  return gap;
}

/** Hellmann–Feynman velocity of a ribbon state: ⟨∂H/∂kx⟩, which cannot exceed 2. */
export function ribbonVelocity(alpha, kx, vec) {
  let v = 0;
  for (let y = 0; y < NY; y++) v += 2 * sin(kx - 2 * PI * alpha * y) * vec[y] * vec[y];
  return v;
}

const boundaryProfile = () => Float64Array.from({ length: NY }, (_, y) => exp(-0.5 * ((NY - 1 - y) / 1.15) ** 2));

/** A certified chiral edge packet, or a plain boundary packet when this flux has no validated gap state. */
export function edgeLaunch(alpha) {
  alpha = snappedFlux(alpha);
  if (launchCache.has(alpha)) return launchCache.get(alpha);
  const gap = lowestGap(alpha);
  let launch;
  if (!gap) {
    launch = { kx: alpha < 0 ? -1.18 : 1.18, profile: boundaryProfile(), E: 0, top: 1, vg: 0, chiral: false, chern: null };
  } else {
    const want = Math.sign(gap[2]) || (alpha > 0 ? 1 : -1);
    let best = null;
    for (let j = 0; j < 64; j++) {
      const kx = -PI + (2 * PI * (j + 0.5)) / 64;
      const mode = topEdgeMode(alpha, kx, gap);
      if (!mode || mode.top < 0.7) continue;
      if (mode.E < gap[0] - 0.05 || mode.E > gap[1] + 0.05) continue;
      const vg = ribbonVelocity(alpha, kx, mode.vec);
      if (abs(vg) > 2 + 1e-9) continue;
      if (vg * want <= 0.08) continue;
      const centre = 0.5 * (gap[0] + gap[1]);
      const score = mode.top - 0.15 * abs(mode.E - centre) + 0.05 * abs(vg);
      if (!best || score > best.score) best = { kx, profile: mode.vec, E: mode.E, top: mode.top, vg, score, chiral: true, chern: gap[2] };
    }
    launch = best ?? { kx: alpha < 0 ? -1.18 : 1.18, profile: boundaryProfile(), E: 0, top: 1, vg: 0, chiral: false, chern: gap[2] };
  }
  launchCache.set(alpha, launch);
  return launch;
}

export function initWavepacket(re, im, mask, alpha, packet, width = SIGMA_X) {
  alpha = snappedFlux(alpha);
  re.fill(0);
  im.fill(0);
  let n2 = 0;
  if (packet === "edge") {
    const { kx, profile, vg } = edgeLaunch(alpha);
    const x0 = vg < 0 || (vg === 0 && alpha < -0.02) ? 23 : 8;
    for (let y = 0; y < NY; y++) {
      for (let x = 0; x < NX; x++) {
        const idx = y * NX + x;
        if (!mask[idx]) continue;
        const dx = x - x0;
        const env = exp(-0.5 * (dx / width) ** 2) * profile[y];
        re[idx] = env * cos(kx * dx);
        im[idx] = env * sin(kx * dx);
        n2 += re[idx] * re[idx] + im[idx] * im[idx];
      }
    }
  } else {
    const { x: x0, y: y0, kx, ky } = BULK;
    const sigma = width;
    for (let y = 0; y < NY; y++) {
      for (let x = 0; x < NX; x++) {
        const idx = y * NX + x;
        if (!mask[idx]) continue;
        const env = exp(-0.5 * ((x - x0) ** 2 + (y - y0) ** 2) / (sigma * sigma));
        const ph = kx * (x - x0) + ky * (y - y0);
        re[idx] = env * cos(ph);
        im[idx] = env * sin(ph);
        n2 += re[idx] * re[idx] + im[idx] * im[idx];
      }
    }
  }
  if (n2 > 0) {
    const inv = 1 / sqrt(n2);
    for (let i = 0; i < N_SITES; i++) {
      re[i] *= inv;
      im[i] *= inv;
    }
  }
}

export function norm2(re, im, mask) {
  let s = 0;
  for (let i = 0; i < N_SITES; i++) if (mask[i]) s += re[i] * re[i] + im[i] * im[i];
  return s;
}

export function meanEnergy(re, im, mask, alpha) {
  const hr = new Float64Array(N_SITES);
  const hi = new Float64Array(N_SITES);
  applyH(re, im, hr, hi, mask, alpha, 1);
  let e = 0;
  let n = 0;
  for (let i = 0; i < N_SITES; i++) {
    if (!mask[i]) continue;
    e += re[i] * hr[i] + im[i] * hi[i];
    n += re[i] * re[i] + im[i] * im[i];
  }
  return n > 0 ? e / n : 0;
}

export function centre(re, im, mask) {
  let n = 0;
  let x = 0;
  let y = 0;
  for (let j = 0; j < NY; j++) {
    for (let i = 0; i < NX; i++) {
      const k = j * NX + i;
      if (!mask[k]) continue;
      const p = re[k] * re[k] + im[k] * im[k];
      n += p;
      x += i * p;
      y += j * p;
    }
  }
  return n > 0 ? { x: x / n, y: y / n, n } : { x: 0, y: 0, n: 0 };
}

function nearBoundary(mask, x, y) {
  const idx = y * NX + x;
  if (x <= 1 || x >= NX - 2 || y <= 1 || y >= NY - 2) return true;
  for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1], [2, 0], [-2, 0], [0, 2], [0, -2]]) {
    const u = x + dx;
    const v = y + dy;
    if (u >= 0 && u < NX && v >= 0 && v < NY && !mask[v * NX + u]) return true;
  }
  return false;
}

export function observables(re, im, mask, alpha, launch = edgeLaunch(alpha)) {
  alpha = snappedFlux(alpha);
  let n = 0;
  let edge = 0;
  let past = 0;
  let back = 0;
  let top = 0;
  const goLeft = launch.vg < 0 || (launch.vg === 0 && alpha < -0.02);
  for (let y = 0; y < NY; y++) {
    for (let x = 0; x < NX; x++) {
      const idx = y * NX + x;
      if (!mask[idx]) continue;
      const p = re[idx] * re[idx] + im[idx] * im[idx];
      n += p;
      if (nearBoundary(mask, x, y)) edge += p;
      if (goLeft ? x <= 13 : x >= 18) past += p;
      if (goLeft ? x >= 20 : x <= 10) back += p;
      if (y >= NY - 3) top += p;
    }
  }
  const energy = meanEnergy(re, im, mask, alpha);
  return {
    norm: n,
    energy,
    edge: n > 0 ? edge / n : 0,
    past: n > 0 ? past / n : 0,
    back: n > 0 ? back / n : 0,
    top: n > 0 ? top / n : 0,
  };
}

/** Gauge-invariant bond currents, added onto each site from the bonds that meet there. Positive x is to the right. */
export function currents(re, im, mask, alpha) {
  const jx = new Float64Array(N_SITES);
  const jy = new Float64Array(N_SITES);
  for (let y = 0; y < NY; y++) {
    const th = 2 * PI * alpha * y;
    const cy = cos(th);
    const sy = sin(th);
    for (let x = 0; x < NX; x++) {
      const idx = y * NX + x;
      if (!mask[idx]) continue;
      const r0 = re[idx];
      const i0 = im[idx];
      if (x + 1 < NX && mask[idx + 1]) {
        const rr = re[idx + 1];
        const ii = im[idx + 1];
        const tr = cy * rr + sy * ii;
        const ti = cy * ii - sy * rr;
        const j = 2 * (r0 * ti - i0 * tr);
        jx[idx] += j;
        jx[idx + 1] += j;
      }
      if (y + 1 < NY && mask[idx + NX]) {
        const j = 2 * (r0 * im[idx + NX] - i0 * re[idx + NX]);
        jy[idx] += j;
        jy[idx + NX] += j;
      }
    }
  }
  return { jx, jy };
}

/** One step ψ ← exp(−i H Δt) ψ by a Chebyshev expansion of order 12. */
export function chebyshevStep(re, im, mask, alpha, work, dir = 1) {
  const { t0Re, t0Im, t1Re, t1Im, t2Re, t2Im, outRe, outIm } = work;
  t0Re.set(re);
  t0Im.set(im);
  for (let i = 0; i < N_SITES; i++) {
    outRe[i] = BESSEL[0] * t0Re[i];
    outIm[i] = BESSEL[0] * t0Im[i];
  }
  applyH(t0Re, t0Im, t1Re, t1Im, mask, alpha, 1 / E_MAX);
  const c1 = 2 * BESSEL[1] * dir;
  for (let i = 0; i < N_SITES; i++) {
    outRe[i] += c1 * t1Im[i];
    outIm[i] -= c1 * t1Re[i];
  }
  let [aRe, aIm, bRe, bIm, cRe, cIm] = [t0Re, t0Im, t1Re, t1Im, t2Re, t2Im];
  for (let k = 2; k <= CHEB_ORDER; k++) {
    applyH(bRe, bIm, cRe, cIm, mask, alpha, 2 / E_MAX);
    for (let i = 0; i < N_SITES; i++) {
      cRe[i] -= aRe[i];
      cIm[i] -= aIm[i];
    }
    const ck = 2 * BESSEL[k];
    const mod = k & 3;
    if (mod === 0) for (let i = 0; i < N_SITES; i++) { outRe[i] += ck * cRe[i]; outIm[i] += ck * cIm[i]; }
    else if (mod === 1) for (let i = 0; i < N_SITES; i++) { outRe[i] += dir * ck * cIm[i]; outIm[i] -= dir * ck * cRe[i]; }
    else if (mod === 2) for (let i = 0; i < N_SITES; i++) { outRe[i] -= ck * cRe[i]; outIm[i] -= ck * cIm[i]; }
    else for (let i = 0; i < N_SITES; i++) { outRe[i] -= dir * ck * cIm[i]; outIm[i] += dir * ck * cRe[i]; }
    [aRe, bRe, cRe] = [bRe, cRe, aRe];
    [aIm, bIm, cIm] = [bIm, cIm, aIm];
  }
  re.set(outRe);
  im.set(outIm);
}

const buffers = () => ({
  t0Re: new Float64Array(N_SITES), t0Im: new Float64Array(N_SITES),
  t1Re: new Float64Array(N_SITES), t1Im: new Float64Array(N_SITES),
  t2Re: new Float64Array(N_SITES), t2Im: new Float64Array(N_SITES),
  outRe: new Float64Array(N_SITES), outIm: new Float64Array(N_SITES),
});

export class Hofstadter {
  t = 0;
  constructor(params) {
    this.work = buffers();
    this.re = new Float64Array(N_SITES);
    this.im = new Float64Array(N_SITES);
    this.set(params);
  }
  set(params, changed = []) {
    this.params = params;
    if (changed.length && changed.every((k) => k === "view")) return true;
    if (!this.mask || !changed.length || changed.includes("lattice")) this.mask = buildMask(params.lattice);
    this.alpha = snappedFlux(params.flux);
    this.launch = edgeLaunch(this.alpha);
    this.restart();
    return true;
  }
  restart() {
    this.t = 0;
    this.steps = 0;
    initWavepacket(this.re, this.im, this.mask, this.alpha, this.params.packet, this.params.width);
  }
  #to(t) {
    const goal = max(0, t);
    if (goal + 1e-12 < this.steps * DT) this.restart();
    while ((this.steps + 1) * DT <= goal + 1e-12) {
      chebyshevStep(this.re, this.im, this.mask, this.alpha, this.work);
      this.steps++;
    }
    this.t = goal;
  }
  advance(by) {
    this.#to(this.t + by);
  }
  seek(t) {
    this.#to(t);
  }
  /** Cut a site out, or put it back. Cutting projects the wave and restores the norm. */
  carve(x, y, occupy = null) {
    const i = Math.round(x);
    const j = Math.round(y);
    if (i < 0 || i >= NX || j < 0 || j >= NY) return;
    const idx = j * NX + i;
    const next = occupy === null ? (this.mask[idx] ? 0 : 1) : occupy ? 1 : 0;
    if (this.mask[idx] === next) return;
    if (!next) {
      let live = 0;
      for (const v of this.mask) live += v;
      if (live <= 1) return;
    }
    if (!next) {
      const held = this.re[idx] * this.re[idx] + this.im[idx] * this.im[idx];
      const left = norm2(this.re, this.im, this.mask) - held;
      if (left < 1e-6) return; // a cut that would leave almost no particle is refused
    }
    this.mask[idx] = next;
    if (!next) {
      this.re[idx] = 0;
      this.im[idx] = 0;
      const n = norm2(this.re, this.im, this.mask);
      const inv = 1 / sqrt(n);
      for (let k = 0; k < N_SITES; k++) {
        this.re[k] *= inv;
        this.im[k] *= inv;
      }
    }
  }
  paint(occupy, x0, y0, x1, y1) {
    const n = max(1, round(hypot(x1 - x0, y1 - y0) * 2));
    for (let s = 0; s <= n; s++) this.carve(x0 + ((x1 - x0) * s) / n, y0 + ((y1 - y0) * s) / n, occupy);
  }
  frame() {
    const { re, im, mask, params, t, alpha, launch } = this;
    const obs = observables(re, im, mask, alpha, launch);
    const flow = currents(re, im, mask, alpha);
    let peak = 1e-8;
    for (let i = 0; i < N_SITES; i++) if (mask[i]) peak = max(peak, re[i] * re[i] + im[i] * im[i]);
    return {
      t, re: re.slice(), im: im.slice(), mask: mask.slice(), peak, ...obs, jx: flow?.jx, jy: flow?.jy,
      carved: mask.reduce((s, v) => s + (v ? 0 : 1), 0),
      launch, alpha,
    };
  }
}

export const fluxWords = (alpha) => {
  for (const [value, words] of FLUX_MARKS) if (abs(alpha - value) < 0.005) return words;
  return signed(alpha, 2, "+");
};

// --- pictures -----------------------------------------------------------------------------------------------------------------------
function layout({ w, h, room = 0, head = 0 }) {
  const pad = 8;
  const top = (head ? head + 6 : 6);
  const bot = room ? room + 6 : 6;
  const innerW = w - 2 * pad;
  const innerH = max(40, h - top - bot);
  if (w >= 1.25 * h && w >= 420) {
    const left = innerW * 0.56;
    return { lattice: [pad, top, left - 6, innerH], butter: [pad + left, top, innerW - left, innerH] };
  }
  const upper = innerH * 0.54;
  return { lattice: [pad, top, innerW, upper - 4], butter: [pad, top + upper, innerW, innerH - upper] };
}

function latticeBox(box) {
  const [x, y, w, h] = box;
  const title = 16;
  const cell = min((w - 4) / NX, (h - title - 4) / NY);
  const wide = cell * NX;
  const tall = cell * NY;
  return { cell, at: [x + (w - wide) / 2, y + title + (h - title - tall) / 2, wide, tall] };
}

function siteAt(box, px, py) {
  const { cell, at: [x, y, wide, tall] } = latticeBox(box);
  const i = floor((px - x) / cell);
  const j = NY - 1 - floor((py - y) / cell);
  if (i < 0 || i >= NX || j < 0 || j >= NY || px < x || py < y || px > x + wide || py > y + tall) return null;
  return [i, j];
}

function fluxAt(box, px) {
  const plot = butterflyPlot(box);
  return min(0.5, max(-0.5, round(100 * (-0.5 + (px - plot.x) / plot.w)) / 100));
}

function butterflyPlot(box) {
  const [x, y, w, h] = box;
  const left = w < 220 ? 28 : 36;
  const bottom = h < 160 ? 22 : 30;
  return { x: x + left, y: y + 16, w: max(20, w - left - 8), h: max(20, h - 16 - bottom) };
}

function siteColour(theme, re, im, glow, phase) {
  const g = min(1, glow * (theme.light ? 1.45 : 1));
  if (!phase) return `rgb(${theme.tone(0, g)} ${theme.tone(1, g)} ${theme.tone(2, g)})`;
  const tone = phaseColour(re, im);
  return css(tone.map((v, k) => theme.ground[k] * (1 - g) + v * theme.look.strength * g));
}

function drawLattice(c, state, box) {
  const { frame, params, theme } = state;
  const { cell, at } = latticeBox(box);
  const [x, y, wide, tall] = at;
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  const title = params.view === "phase" ? "Lattice, hue for phase" : params.view === "current" ? "Lattice, density and current" : "Lattice, density";
  c.fillText(box[2] < 280 ? "Lattice" : title, box[0], box[1] + 12);
  const phase = params.view === "phase";
  const gain = (theme.light ? 9.5 : 4.4) * min(max(0.12 / sqrt(frame.peak), 0.7), 2.4);
  const gap = cell > 5 ? 0.6 : 0;
  for (let j = 0; j < NY; j++) {
    for (let i = 0; i < NX; i++) {
      const src = (NY - 1 - j) * NX + i;
      const px = x + i * cell;
      const py = y + j * cell;
      if (!frame.mask[src]) {
        c.fillStyle = theme.well;
        c.fillRect(px, py, cell, cell);
        if (cell > 6) polyline(c, [[px + 1.5, py + 1.5], [px + cell - 1.5, py + cell - 1.5]], theme.rule, 1);
        continue;
      }
      const re = frame.re[src];
      const im = frame.im[src];
      const glow = 1 - exp(-gain * (re * re + im * im));
      c.fillStyle = siteColour(theme, re, im, glow, phase);
      c.fillRect(px + gap / 2, py + gap / 2, cell - gap, cell - gap);
    }
  }
  c.strokeStyle = theme.rule;
  c.lineWidth = 1;
  c.strokeRect(x, y, wide, tall);
  if (params.view === "current" && frame.jx) {
    c.strokeStyle = theme.strong;
    c.fillStyle = theme.strong;
    const scale = cell * 0.55 / max(frame.peak, 1e-4);
    for (let j = 0; j < NY; j++) {
      for (let i = 0; i < NX; i++) {
        const src = j * NX + i;
        if (!frame.mask[src]) continue;
        const p = frame.re[src] ** 2 + frame.im[src] ** 2;
        if (p < 0.04 * frame.peak) continue;
        const jx = frame.jx[src];
        const jy = frame.jy[src];
        const mag = hypot(jx, jy);
        if (mag < 0.02 * frame.peak) continue;
        const len = min(cell * 0.85, mag * scale);
        const ux = (jx / mag) * len;
        const uy = -(jy / mag) * len;
        const cx = x + (i + 0.5) * cell;
        const cy = y + (NY - 1 - j + 0.5) * cell;
        polyline(c, [[cx - 0.3 * ux, cy - 0.3 * uy], [cx + ux, cy + uy]], theme.strong, 1.2);
        const ang = atan2(uy, ux);
        polyline(c, [
          [cx + ux - 3.1 * cos(ang - 0.45), cy + uy - 3.1 * sin(ang - 0.45)],
          [cx + ux, cy + uy],
          [cx + ux - 3.1 * cos(ang + 0.45), cy + uy - 3.1 * sin(ang + 0.45)],
        ], theme.strong, 1.2);
      }
    }
  }
}

function drawButterfly(c, state, box) {
  const { frame, params, theme, keep } = state;
  const plot = butterflyPlot(box);
  const map = butterfly();
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  c.fillText(box[2] < 220 ? "Butterfly" : "Hofstadter butterfly", box[0], box[1] + 12);
  pixels(c, {
    width: map.cols, height: map.rows, at: [plot.x, plot.y, plot.w, plot.h], smooth: false, keep: (keep.fly ??= {}),
    key: theme.name,
    fill: (out) => {
      for (let i = 0; i < map.hist.length; i++) {
        const glow = 1 - exp(-2.4 * map.hist[i] / map.peak);
        for (let k = 0; k < 3; k++) out[4 * i + k] = round(theme.tone(k, glow));
        out[4 * i + 3] = 255;
      }
    },
  });
  const xOf = (a) => plot.x + ((a + 0.5) / 1) * plot.w;
  const yOf = (e) => plot.y + ((map.e1 - e) / (map.e1 - map.e0)) * plot.h;
  axes(c, theme, [plot.x, plot.y, plot.w, plot.h], {
    bottom: { at: xOf, ticks: [[-0.5, "−1/2"], [-0.25, "−1/4"], [0, "0"], [0.25, "+1/4"], [0.5, "+1/2"]], name: box[3] > 150 ? "Flux α = Φ/Φ₀" : "" },
    left: { at: yOf, ticks: [[-4, "−4"], [-2, "−2"], [0, "0"], [2, "2"], [4, "4"]], name: box[2] > 180 ? "E / J" : "" },
  });
  const gap = lowestGap(frame.alpha ?? params.flux);
  if (gap) {
    c.fillStyle = theme.veil(0.12);
    const y1 = yOf(gap[1]);
    const y0 = yOf(gap[0]);
    c.fillRect(xOf(frame.alpha ?? params.flux) - 5, y1, 10, y0 - y1);
  }
  const flux = frame.alpha ?? params.flux;
  polyline(c, [[xOf(flux), plot.y], [xOf(flux), plot.y + plot.h]], theme.soft, 1.2, [4, 4]);
  disc(c, xOf(flux), yOf(min(map.e1, max(map.e0, frame.energy))), 4.5, theme.strong, theme.paper, 1.4);
}

function draw(c, state) {
  const lay = layout(state);
  drawLattice(c, state, lay.lattice);
  drawButterfly(c, state, lay.butter);
}

function drawChart(c, state) {
  drawButterfly(c, state, [8, 8, state.w - 16, state.h - 16 - (state.room || 0)]);
}

const hand = {
  down(p, state, view) {
    const lay = layout(state);
    const site = siteAt(lay.lattice, p.x, p.y);
    if (site) {
      const occupy = state.frame.mask[site[1] * NX + site[0]] ? 0 : 1;
      state.keep.draft = { occupy, last: site };
      view.act("carve", site[0], site[1], occupy);
      return true;
    }
    const plot = butterflyPlot(lay.butter);
    if (p.x >= plot.x && p.x <= plot.x + plot.w && p.y >= plot.y && p.y <= plot.y + plot.h) {
      state.keep.sweep = true;
      view.set({ flux: fluxAt(lay.butter, p.x) });
      return true;
    }
    return false;
  },
  move(p, state, view) {
    const lay = layout(state);
    if (state.keep.draft) {
      const site = siteAt(lay.lattice, p.x, p.y);
      if (site) {
        view.act("paint", state.keep.draft.occupy, ...state.keep.draft.last, ...site);
        state.keep.draft.last = site;
      }
      return true;
    }
    if (state.keep.sweep) {
      view.set({ flux: fluxAt(lay.butter, p.x) });
      return true;
    }
    return false;
  },
  up(_, { keep }) {
    keep.draft = null;
    keep.sweep = false;
    return true;
  },
  cancel(_, { keep }) {
    keep.draft = null;
    keep.sweep = false;
    return true;
  },
};

const chartHand = {
  down(p, state, view) {
    const box = [8, 8, state.w - 16, state.h - 16 - (state.room || 0)];
    const plot = butterflyPlot(box);
    if (p.x < plot.x || p.x > plot.x + plot.w) return false;
    state.keep.sweep = true;
    view.set({ flux: fluxAt(box, p.x) });
    return true;
  },
  move(p, state, view) {
    if (!state.keep.sweep) return false;
    view.set({ flux: fluxAt([8, 8, state.w - 16, state.h - 16 - (state.room || 0)], p.x) });
    return true;
  },
  up(_, { keep }) {
    keep.sweep = false;
    return true;
  },
};

const fluxText = (v) => fluxWords(v);

export default define({
  name: "hofstadter",
  title: "Hofstadter butterfly",
  tab: "Hofstadter",
  line: "Flux opens gaps in the Hofstadter butterfly, and an edge packet goes round a defect.",
  thumb: { from: 0, to: 24, seconds: 6, width: 520 },
  still: 12,
  backends: ["js"],
  params: {
    flux: range("Flux α = Φ/Φ₀", [-0.5, 0.5, 0.01], 0.25, { text: fluxText }),
    packet: choice("Packet", [["edge", "Chiral edge"], ["bulk", "Bulk"]], "edge"),
    lattice: choice("Lattice", [["notch", "Boundary notch"], ["corner", "Corner step"], ["clean", "Clean lattice"]], "notch"),
    view: choice("Picture", [["phase", "Phase and density"], ["current", "Density and current"], ["density", "Density"]], "phase", { look: true }),
    width: range("Packet width", [2, 4, 0.1], SIGMA_X, {
      advanced: true, text: (v) => v.toFixed(1), note: "How wide the packet is along the lattice when it is launched. Below 2 a larger share of it lies in the bulk bands.",
    }),
  },
  presets: {
    "Flux +1/4": { flux: 0.25, packet: "edge", lattice: "notch" },
    "Flux −1/4": { flux: -0.25, packet: "edge", lattice: "notch" },
    "Flux +1/3": { flux: 1 / 3, packet: "edge", lattice: "notch" },
    "Flux +1/6": { flux: 1 / 6, packet: "edge", lattice: "notch" },
    "No field": { flux: 0, packet: "edge", lattice: "notch" },
    "Clean lattice": { lattice: "clean" },
    "Bulk packet": { packet: "bulk", lattice: "clean" },
  },
  clock: { unit: "ħ/J", step: DT, most: 1.2, pace: () => 4.5 },
  simulate: (params) => new Hofstadter(params),
  readings: ({ t, norm, energy, edge, past, back, top, carved }) => ({ t, norm, energy, edge, past, back, top, carved }),
  pictures: {
    stage: canvas(draw, {
      hand,
      label: "A square lattice with a wave on it, hue for phase, beside the Hofstadter butterfly of energy against flux. A press on the lattice cuts a site out or puts it back. A press on the butterfly sets the flux.",
    }),
    chart: canvas(drawChart, {
      hand: chartHand,
      label: "The Hofstadter butterfly: allowed energies against the flux through one plaquette. A dashed line is the flux now, and a dot is the mean energy of the packet.",
    }),
  },
  words: [
    "A charged particle hopping on a square lattice in a magnetic field has a spectrum that breaks into bands and gaps as the flux through each plaquette is changed. Plotted against that flux, the allowed energies make the Hofstadter butterfly.",
    STORY,
    "Press a site to cut it out of the lattice, or to put it back. Press the butterfly to choose the flux. The packet starts again whenever the flux, the packet, the width or the lattice preset changes. A cut made by hand stays when the flux changes, and the lattice preset replaces it.",
  ],
  tell: (frame, params) => {
    const launch = frame.launch ?? edgeLaunch(params.flux);
    const way = launch.vg < 0 ? "to the left along the top" : "to the right along the top";
    const story = params.packet === "bulk"
      ? "A packet in the bulk feels the magnetic field as cyclotron motion. It is a Gaussian in the interior, not a state of one magnetic band, and its mean energy can lie in a gap even while the weight is spread over several bands."
      : !launch.chiral
        ? abs(frame.alpha ?? params.flux) < 1e-12
          ? "With no flux there is no gap and no chiral edge. The packet leaves the boundary, spreads into the lattice, and scatters from whatever stands in its way."
          : abs(frame.alpha ?? params.flux) < 0.08 || abs(frame.alpha ?? params.flux) > 0.45
          ? "On this lattice the edge state of the gap with Chern number ±1 is too wide to show at this flux. The packet starts on the boundary, and it may leave that boundary or reverse."
          : "This flux has no edge state localised enough to launch. The packet starts on the boundary, and it may leave that boundary or reverse."
        : params.lattice === "clean"
          ? `The packet stays on the edge and runs ${way}. Watch it turn the corners: that is the chiral current of a gap whose Chern number is ${signed(launch.chern, 0, "+")}.`
          : `The packet stays on the edge, runs ${way}, and follows the walls of the cut. A gap with a Chern number has no channel that would carry it the other way along the same edge.`;
    return {
      story,
      figure: params.lattice === "clean" || params.packet === "bulk"
        ? [percent(frame.edge), "of the particle on the edge"]
        : [percent(frame.past), launch.vg < 0 || (launch.vg === 0 && params.flux < -0.02) ? "of the particle to the left of the cut" : "of the particle to the right of the cut"],
      rows: [
        ["Time", `${frame.t.toFixed(1)} ħ/J`],
        ["Flux α", fluxWords(params.flux)],
        ["Norm ‖ψ‖²", frame.norm.toFixed(8)],
        ["Mean energy ⟨E⟩ / J", signed(frame.energy, 3)],
        ["On the edge, within two sites", percent(frame.edge)],
        [launch.vg < 0 || (launch.vg === 0 && params.flux < -0.02) ? "To the right of the start" : "To the left of the start", percent(frame.back)],
        ["Sites cut out", String(frame.carved)],
      ],
    };
  },
  notes: [
    ["What is computed", "The Harper–Hofstadter model on a 32 × 24 square lattice with hard walls. Landau gauge A = (+B y, 0, 0): each hop to the right at height y carries the Peierls phase exp(+i 2π α y), with α = Φ/Φ₀ the flux through one plaquette. A positive α is a field into the page for a positive charge. The wave is stepped by a Chebyshev expansion of exp(−i H Δt) of order 12, with Δt = 0.15 ħ/J. For 0.08 ≤ |α| ≤ 0.45 an edge packet is built from a localised top-edge eigenstate of a strip, in the gap with Chern number sign(α), with Hellmann–Feynman velocity ⟨∂H/∂kx⟩. Outside that range the lattice is too small to show the edge state, and the launch is a plain boundary packet. The butterfly is the spectrum of the infinite lattice at every reduced fraction with denominator up to 22, sampled across the magnetic Brillouin zone."],
    ["Chirality", "The Chern number of a gap is fixed by the Diophantine equation of Thouless, Kohmoto, Nightingale and den Nijs, and counted as ∂n/∂α. The gap with Chern number +1 at positive flux, and −1 at negative flux, stays open for every flux between 0 and 1/2. At α = p/q it is the gap above band p. At α = +1/4 that is the gap above the lowest band, and the top-edge current runs to the right. Changing the sign of α leaves the butterfly as it was, because the spectrum is even in the flux, and reverses the current. The two readouts of place — how much of the particle is past the cut, and how much is still on the starting side — are populations on the lattice, not scattering probabilities."],
    ["Cutting a site", "A site that is cut out is gone from the Hamiltonian. If the wave was there, that amplitude is dropped and the rest is scaled back to norm 1, which is a projection, not a unitary step. A cut that would leave less than a millionth of the particle is refused."],
    ["What is assumed", "One spinless particle, nearest-neighbour hops of strength J, a uniform flux, and open boundaries. ħ = J = a = 1."],
    ["Checks", "The Hamiltonian is Hermitian, and the Chebyshev step keeps the norm to a few parts in 10¹⁴. A step forward and a step back return the wave. At α = 1/4 the infinite-lattice bands reach ±2√2 and touch at E = 0. At half flux the spectrum stays inside ±2√2. The butterfly is even in α. An edge packet at α = +1/4 runs to the right along the top and stays on the boundary when it meets a notch; the same launch at α = 0 leaves the edge and spreads. Reversing the flux reverses the motion. Every launched edge velocity stays within 2."],
    ["Where it stops being right", "Interactions, disorder, next-nearest hops and a lattice small enough that opposite edges hybridise are left out. On 32 × 24 the edge state of the gap with Chern number ±1 is shown for flux from 0.08 to 0.45. Outside that the gap may still be open, but the edge state is wider than the lattice. At α = 1/2 the gap is closed. A bulk Gaussian is not projected onto one magnetic band."],
    ["Where to read more", "D. R. Hofstadter, Physical Review B 14, 2239 (1976), for the butterfly. D. J. Thouless, M. Kohmoto, M. P. Nightingale and M. den Nijs, Physical Review Letters 49, 405 (1982), for the Chern number of a gap. Y. Hatsugai, Physical Review Letters 71, 3697 (1993), for the edge states that fill it."],
  ],
});
