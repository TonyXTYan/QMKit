// How atoms in two wells move by themselves: H = χ Jz² + Ω Jx, the Bose–Hubbard model of two modes. χ is the repulsion of atoms in the same well and Ω the tunnelling. ħ = 1.
//
// For the Hamiltonian χ(n_L² + n_R²)/2 + K(a_L†a_R + a_R†a_L), Ω is 2K, and what depends on the number of atoms alone is left out. Next to a light that reads Jz none of this
// commutes, so there is no closed form for a run: demos/parts/meter-run.js goes step by step. docs/measurement.md derives it.

import { bessel, matrixOf, toX } from "./meter.js";

const { abs, exp, max, min, sqrt } = Math;
const TINY = 1e-13; // of an amplitude, and what is left out of a matrix

/** ⟨i − 1|J₊|i⟩ for the index i of m = j − i. */
const ladder = (n) => Float64Array.from({ length: n + 2 }, (_, i) => (i && i <= n ? sqrt(i * (n - i + 1)) : 0));

/**
 * exp(−i(χt Jz² + Ωt Jx)) for n atoms, up to a phase that is the same for all: `re` and `im` by rows, and `band`, how far from the diagonal anything is. With `axis` "x" it is for
 * amplitudes by the values of Jx. By Chebyshev's polynomials of H, whose eigenvalues lie within Gershgorin's circles.
 */
export function moved(n, omega, chi, axis = "z") {
  const size = n + 1;
  const up = ladder(n);
  const on = Float64Array.from(up, (v) => (omega * v) / 2); // between i − 1 and i
  const own = Float64Array.from({ length: size }, (_, i) => chi * (n / 2 - i) ** 2);
  let [low, high] = [Infinity, -Infinity];
  for (let i = 0; i < size; i++) {
    const r = abs(on[i]) + abs(on[i + 1]);
    [low, high] = [min(low, own[i] - r), max(high, own[i] + r)];
  }
  const [mid, half] = [(low + high) / 2, (high - low) / 2 + 1e-300];
  const J = bessel(half);
  const out = { n: size, band: 0, re: new Float64Array(size * size), im: new Float64Array(size * size) };
  for (let col = 0; col < size; col++) {
    let last = new Float64Array(size);
    last[col] = 1;
    const act = (v, before, by) => Float64Array.from(v, (x, i) => (by * ((own[i] - mid) * x + on[i] * (i ? v[i - 1] : 0) + on[i + 1] * (i < n ? v[i + 1] : 0))) / half - (before ? before[i] : 0));
    let now = act(last, null, 1);
    const [re, im] = [last.map((v) => J[0] * v), new Float64Array(size)];
    for (let k = 1; k < J.length; k++) {
      const w = 2 * J[k] * (k % 4 === 1 || k % 4 === 2 ? -1 : 1); // (−i)^k
      const part = k % 2 ? im : re;
      for (let i = 0; i < size; i++) part[i] += w * now[i];
      [last, now] = [now, act(now, last, 2)];
    }
    for (let i = 0; i < size; i++) {
      out.re[i * size + col] = re[i];
      out.im[i * size + col] = im[i];
    }
  }
  if (axis === "x") { // d U dᵀ
    for (let turn = 0; turn < 2; turn++) {
      const cols = Array.from({ length: size }, (_, c) => toX({ re: Float64Array.from({ length: size }, (_, i) => out.re[i * size + c]), im: Float64Array.from({ length: size }, (_, i) => out.im[i * size + c]) }));
      cols.forEach((v, c) => { // and turned over, so that the second time does the other side
        for (let i = 0; i < size; i++) {
          out.re[c * size + i] = v.re[i];
          out.im[c * size + i] = v.im[i];
        }
      });
    }
  }
  for (let a = 0; a < size; a++) for (let b = 0; b < size; b++) if (abs(out.re[a * size + b]) + abs(out.im[a * size + b]) > TINY) out.band = max(out.band, abs(a - b));
  return out;
}
/** U v */
export function carry(U, v) {
  const { n, band } = U;
  const out = { re: new Float64Array(n), im: new Float64Array(n) };
  for (let a = 0; a < n; a++) {
    let [x, y] = [0, 0];
    for (let b = max(0, a - band), end = min(n - 1, a + band); b <= end; b++) {
      const [r, i] = [U.re[a * n + b], U.im[a * n + b]];
      x += r * v.re[b] - i * v.im[b];
      y += r * v.im[b] + i * v.re[b];
    }
    out.re[a] = x;
    out.im[a] = y;
  }
  return out;
}
/** U ρ U†, of which only half is worked out because the rest is its mirror image, and only where there are atoms: |ρ(a, b)|² ≤ ρ(a, a) ρ(b, b). */
export function carryBoth(U, rho) {
  const { n, band, re: ur, im: ui } = U;
  const { re, im } = rho;
  let [low, high] = [0, n - 1];
  while (low < high && re[low * (n + 1)] < TINY * TINY) low++;
  while (high > low && re[high * (n + 1)] < TINY * TINY) high--;
  const [from, to] = [max(0, low - band), min(n - 1, high + band)];
  const [hr, hi] = [new Float64Array(n * n), new Float64Array(n * n)]; // U ρ
  for (let b = low; b <= high; b++) {
    for (let a = from; a <= to; a++) {
      let [x, y] = [0, 0];
      const [row, col] = [a * n, b * n];
      for (let k = max(low, a - band), end = min(high, a + band); k <= end; k++) { // ρ(k, b) = ρ(b, k)*
        const r = ur[row + k], i = ui[row + k], p = re[col + k], q = -im[col + k];
        x += r * p - i * q;
        y += r * q + i * p;
      }
      hr[a * n + b] = x;
      hi[a * n + b] = y;
    }
  }
  const out = { n, re: new Float64Array(n * n), im: new Float64Array(n * n) };
  for (let a = from; a <= to; a++) {
    const row = a * n;
    for (let b = from; b <= a; b++) {
      let [x, y] = [0, 0];
      const col = b * n;
      for (let k = max(low, b - band), end = min(high, b + band); k <= end; k++) {
        const r = ur[col + k], i = ui[col + k], p = hr[row + k], q = hi[row + k];
        x += p * r + q * i;
        y += q * r - p * i;
      }
      out.re[row + b] = out.re[col + a] = x;
      if (a === b) continue;
      out.im[row + b] = y;
      out.im[col + a] = -y;
    }
  }
  return out;
}

/** ⟨J⟩ and the symmetric covariances of Jx, Jy and Jz, from a density matrix by Jz. */
export function moments({ n: size, re, im }) {
  const n = size - 1;
  const up = ladder(n);
  const at = (a, b) => (a < 0 || b < 0 || a > n || b > n ? [0, 0] : [re[a * size + b], im[a * size + b]]);
  let [z, zz, pr, pi, qr, qi, zr, zi, flat] = [0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let i = 0; i <= n; i++) {
    const m = n / 2 - i;
    const w = at(i, i)[0];
    z += m * w;
    zz += m * m * w;
    flat += (up[i] ** 2 + up[i + 1] ** 2) * w; // J₊J₋ + J₋J₊
    // tr(ρ J₊) = Σ ⟨i − 1|J₊|i⟩ ρ(i, i − 1), and with Jz on both sides, and J₊²
    const [a, b] = at(i, i - 1);
    pr += up[i] * a;
    pi += up[i] * b;
    zr += up[i] * (2 * m + 1) * a;
    zi += up[i] * (2 * m + 1) * b;
    const [c, d] = at(i, i - 2);
    if (i > 1) {
      qr += up[i] * up[i - 1] * c;
      qi += up[i] * up[i - 1] * d;
    }
  }
  const mean = [pr, pi, z];
  const second = [[(flat + 2 * qr) / 4, qi / 2, zr / 2], [qi / 2, (flat - 2 * qr) / 4, zi / 2], [zr / 2, zi / 2, zz]];
  return { mean, spread: second.map((row, a) => row.map((v, b) => v - mean[a] * mean[b])) };
}

/**
 * Kalman's filter for all three parts of the spin, for atoms that move: a Gaussian guess with the right first and second moments at the start. Between readings the mean goes as
 * Ω and χ have it and the spread by the slope of that. A reading z = 2 u₀ J + noise sharpens it, and the light turns the spin about J by a random angle of variance `back`.
 * Where nothing moves, what it says of J is what the filter for a number that stays says.
 */
export class SpinFilter {
  constructor(rho, axis) {
    const { mean, spread } = moments(rho);
    this.mean = mean;
    this.C = spread;
    this.e = axis === "x" ? 0 : 2;
  }
  move(omega, chi) {
    const steps = Math.ceil(max((abs(omega) + 2 * abs(chi) * (abs(this.mean[0]) + abs(this.mean[1]) + abs(this.mean[2]))) / 0.1, 1));
    const h = 1 / steps;
    const slope = ([x, y, z], C) => {
      const A = [[0, -2 * chi * z, -2 * chi * y], [2 * chi * z, 0, 2 * chi * x - omega], [0, omega, 0]];
      const AC = A.map((row) => [0, 1, 2].map((b) => row[0] * C[0][b] + row[1] * C[1][b] + row[2] * C[2][b]));
      return [[-2 * chi * (y * z + C[1][2]), 2 * chi * (x * z + C[0][2]) - omega * z, omega * y], AC.map((row, a) => row.map((v, b) => v + AC[b][a]))];
    };
    const plus = ([m, C], [dm, dC], by) => [m.map((v, a) => v + by * dm[a]), C.map((row, a) => row.map((v, b) => v + by * dC[a][b]))];
    for (let s = 0; s < steps; s++) { // Runge and Kutta's
      const at = [this.mean, this.C];
      const a = slope(...at);
      const b = slope(...plus(at, a, h / 2));
      const c = slope(...plus(at, b, h / 2));
      const d = slope(...plus(at, c, h));
      [this.mean, this.C] = [[a, h / 6], [b, h / 3], [c, h / 3], [d, h / 6]].reduce((sum, [k, by]) => plus(sum, k, by), at);
    }
  }
  read(z, [u, v], back, turn = 0) {
    const r = this.e;
    const [p, q] = [(r + 1) % 3, (r + 2) % 3]; // so that p, q, r are a right-handed frame
    const { mean: m, C } = this;
    const g = 2 * u;
    const noise = 1 + g * g * C[r][r];
    const gain = [0, 1, 2].map((a) => g * C[a][r]);
    gain[p] += v * m[q]; // what the reading tells of the turn that came with it
    gain[q] -= v * m[p];
    const off = (z - g * m[r]) / noise;
    // The random turn on average: what lies across the axis fades, the second moments with it.
    const second = C.map((row, a) => row.map((c, b) => c + m[a] * m[b]));
    const [one, two] = [exp(-back / 2), exp(-2 * back)];
    const [sum, less] = [(second[p][p] + second[q][q]) / 2, ((second[p][p] - second[q][q]) / 2) * two];
    second[p][p] = sum + less;
    second[q][q] = sum - less;
    second[p][q] = second[q][p] = second[p][q] * two;
    for (const a of [p, q]) second[a][r] = second[r][a] = second[a][r] * one;
    const faded = m.slice();
    faded[p] *= one;
    faded[q] *= one;
    this.C = second.map((row, a) => row.map((c, b) => c - faded[a] * faded[b] - (gain[a] * gain[b]) / noise));
    this.mean = faded.map((c, a) => c + gain[a] * off);
    if (turn) { // about the axis, by a known angle
      const [c, s] = [Math.cos(turn), Math.sin(turn)];
      const R = [[0, 0, 0], [0, 0, 0], [0, 0, 0]];
      R[p][p] = R[q][q] = c;
      R[p][q] = -s;
      R[q][p] = s;
      R[r][r] = 1;
      this.mean = R.map((row) => row.reduce((t, w, b) => t + w * this.mean[b], 0));
      const RC = R.map((row) => [0, 1, 2].map((b) => row.reduce((t, w, k) => t + w * this.C[k][b], 0)));
      this.C = RC.map((row) => [0, 1, 2].map((b) => row.reduce((t, w, k) => t + w * R[b][k], 0)));
    }
  }
  get reading() {
    return { mean: this.mean[this.e], variance: max(this.C[this.e][this.e], 0) };
  }
}
export { matrixOf };
