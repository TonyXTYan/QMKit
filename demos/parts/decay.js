// How a density matrix fades when each kind of disturbance takes its state up or down a ladder by a fixed number of rungs: quanta of an
// oscillator lost one, two or three at a time, noise in its phase, qubits that relax together. No drawing and no page.
//
// Each such jump has an operator L = Σᵢ size(i) |i + step⟩⟨i|, and the state follows the Lindblad equation
// dρ/dt = Σ (L ρ L† − ½{L†L, ρ}). An element ρ[i, j] then only ever feeds elements with the same i − j, so every diagonal of ρ is a small
// problem of its own, dv/dt = M v with M real and only a few bands wide. The answer at any time is found at once and not in steps:
//
//     e^{tM} v = (1/2πi) ∮ e^z (z − tM)⁻¹ v dz,
//
// on a contour round the negative axis, where the eigenvalues of M are. The contour is Weideman's cotangent (Trefethen, Weideman and Schmelzer, BIT 46,
// 653, 2006), and its error falls by 3.9 with each point: 24 of them, half of which are mirror images, give nine digits however long the time.
// demos.test.mjs and decoherence.test.mjs hold it to closed forms and to a general solver.

const POINTS = 24;
const CONTOUR = Array.from({ length: POINTS / 2 }, (_, q) => {
  const a = ((2 * q + 1) * Math.PI) / POINTS;
  const [b, cot] = [0.6407 * a, 1 / Math.tan(0.6407 * a)];
  const [x, y] = [POINTS * (0.5017 * a * cot - 0.6122), POINTS * 0.2645 * a];
  const [dx, dy] = [0.5017 * cot - (0.5017 * b) / Math.sin(b) ** 2, 0.2645];
  // 2 e^z z′ / (i · POINTS), the 2 for the mirror image.
  const size = 2 * Math.exp(x);
  const [c, s] = [size * Math.cos(y), size * Math.sin(y)];
  return { x, y, re: c * dy + s * dx, im: s * dy - c * dx };
});

/** An operator on `n` levels, as its elements by rows: { n, re, im }. */
export const matrix = (n) => ({ n, re: new Float64Array(n * n), im: new Float64Array(n * n) });
/** The density matrix |ψ⟩⟨ψ| of amplitudes { re, im }. */
export function pure({ re, im }) {
  const n = re.length;
  const rho = matrix(n);
  for (let i = 0, q = 0; i < n; i++) {
    for (let j = 0; j < n; j++, q++) {
      rho.re[q] = re[i] * re[j] + im[i] * im[j];
      rho.im[q] = im[i] * re[j] - re[i] * im[j];
    }
  }
  return rho;
}
export const trace = ({ n, re }) => {
  let sum = 0;
  for (let i = 0; i < n; i++) sum += re[i * (n + 1)];
  return sum;
};
/** Tr ρ², which is 1 for a state known in full and 1/n for one of which nothing is known. */
export const purity = ({ re, im }) => {
  let sum = 0;
  for (let q = 0; q < re.length; q++) sum += re[q] * re[q] + im[q] * im[q];
  return sum;
};
/** Σ f(i) ρ[i, i]. */
export const average = ({ n, re }, f) => {
  let sum = 0;
  for (let i = 0; i < n; i++) sum += f(i) * re[i * (n + 1)];
  return sum;
};

export class Decay {
  /** `jumps` are { step, size }: how many rungs a jump goes up, down if negative, and its size from the level i, with the root of its rate in it. */
  constructor(n, jumps) {
    this.n = n;
    this.jumps = jumps.map(({ step, size }) => ({ step, size: Float64Array.from({ length: n }, (_, i) => (i + step >= 0 && i + step < n ? size(i) : 0)) }))
      .filter(({ size }) => size.some(Boolean));
    this.below = Math.max(0, ...this.jumps.map(({ step }) => step));
    this.above = Math.max(0, ...this.jumps.map(({ step }) => -step));
  }
  /** M for the elements ρ[i + k, i], i down the rows: band b of row i is what comes from the element at i + b − below. */
  bands(k) {
    const { n, below, above, jumps } = this;
    const wide = below + above + 1;
    const out = new Float64Array((n - k) * wide);
    for (const { step, size } of jumps) {
      for (let i = 0; i + k < n; i++) {
        const [a, b] = [size[i + k], size[i]];
        // A jump that stays on its rung is written as one square, so that nothing is lost where the two are nearly the same.
        out[i * wide + below] -= step ? (a * a + b * b) / 2 : (a - b) ** 2 / 2;
        if (step && i + step >= 0 && i + step + k < n) out[(i + step) * wide + below - step] += a * b;
      }
    }
    return out;
  }
  /** The state a time `t` after `rho`. */
  after(rho, t) {
    const { n } = this;
    const out = matrix(n);
    for (let k = 0; k < n; k++) {
      const m = n - k;
      const [re, im] = [new Float64Array(m), new Float64Array(m)];
      let most = 0;
      for (let i = 0; i < m; i++) {
        const q = (i + k) * n + i;
        re[i] = rho.re[q];
        im[i] = rho.im[q];
        most = Math.max(most, Math.abs(re[i]), Math.abs(im[i]));
      }
      if (most < 1e-12) continue;
      const [x, y] = t > 0 && this.jumps.length ? this.#carry(k, t, re, im) : [re, im];
      for (let i = 0; i < m; i++) {
        const [q, p] = [(i + k) * n + i, i * n + i + k];
        out.re[q] = out.re[p] = x[i];
        out.im[q] = y[i];
        out.im[p] = -y[i];
      }
      if (k === 0) out.im.fill(0);
    }
    return out;
  }
  #carry(k, t, re, im) {
    const { below, above } = this;
    const wide = below + above + 1;
    const m = re.length;
    const M = this.bands(k);
    if (wide === 1) return [re, im].map((v) => v.map((x, i) => x * Math.exp(t * M[i])));
    const parts = im.some(Boolean) ? [re, im] : [re];
    const outs = parts.map(() => new Float64Array(m));
    const [ar, ai] = [new Float64Array(m * wide), new Float64Array(m * wide)];
    const rows = parts.map(() => [new Float64Array(m), new Float64Array(m)]);
    for (const z of CONTOUR) {
      // (z − tM) y = v: Gauss's elimination within the bands, then back from the last row.
      for (let q = 0; q < M.length; q++) {
        ar[q] = -t * M[q];
        ai[q] = 0;
      }
      for (let i = 0; i < m; i++) {
        ar[i * wide + below] += z.x;
        ai[i * wide + below] = z.y;
      }
      rows.forEach(([yr, yi], p) => {
        yr.set(parts[p]);
        yi.fill(0);
      });
      for (let i = 0; i < m; i++) {
        const d = i * wide + below;
        const size = ar[d] * ar[d] + ai[d] * ai[d];
        for (let s = 1; s <= below && i + s < m; s++) {
          const l = (i + s) * wide + below - s;
          if (ar[l] === 0 && ai[l] === 0) continue;
          const [fr, fi] = [(ar[l] * ar[d] + ai[l] * ai[d]) / size, (ai[l] * ar[d] - ar[l] * ai[d]) / size];
          for (let b = 1; b <= above; b++) {
            ar[l + b] -= fr * ar[d + b] - fi * ai[d + b];
            ai[l + b] -= fr * ai[d + b] + fi * ar[d + b];
          }
          for (const [yr, yi] of rows) {
            yr[i + s] -= fr * yr[i] - fi * yi[i];
            yi[i + s] -= fr * yi[i] + fi * yr[i];
          }
        }
      }
      rows.forEach(([yr, yi], p) => {
        const out = outs[p];
        for (let i = m - 1; i >= 0; i--) {
          const d = i * wide + below;
          let [r, s] = [yr[i], yi[i]];
          for (let b = 1; b <= above && i + b < m; b++) {
            r -= ar[d + b] * yr[i + b] - ai[d + b] * yi[i + b];
            s -= ar[d + b] * yi[i + b] + ai[d + b] * yr[i + b];
          }
          const size = ar[d] * ar[d] + ai[d] * ai[d];
          yr[i] = (r * ar[d] + s * ai[d]) / size;
          yi[i] = (s * ar[d] - r * ai[d]) / size;
          out[i] += z.re * yr[i] - z.im * yi[i];
        }
      });
    }
    return [outs[0], outs[1] ?? im];
  }
}

/** √(n (n − 1) …), `k` factors: how strongly aᵏ takes the number state n down. */
const falling = (n, k) => {
  let out = 1;
  for (let i = 0; i < k; i++) out *= Math.max(n - i, 0);
  return Math.sqrt(out);
};
/**
 * What can disturb an oscillator, in number states from 0 up. Rates are for the operators named, in one unit of time:
 *   one      a, quanta lost one at a time; with `warmth`, the mean number of quanta that the surroundings hold in such a mode,
 *            that is √(1 + warmth) a, and √warmth a† as well
 *   two      a², in pairs, and `three`, a³
 *   phase    a†a, a random walk of the phase
 */
export const oscillatorJumps = ({ one = 0, warmth = 0, two = 0, three = 0, phase = 0 }) => [
  { step: -1, size: (n) => Math.sqrt(one * (1 + warmth)) * falling(n, 1) },
  { step: 1, size: (n) => Math.sqrt(one * warmth * (n + 1)) },
  { step: -2, size: (n) => Math.sqrt(two) * falling(n, 2) },
  { step: -3, size: (n) => Math.sqrt(three) * falling(n, 3) },
  { step: 0, size: (n) => Math.sqrt(phase) * n },
];
/**
 * What can disturb `n` qubits that all feel the same, as a spin j = n/2 with level k for J_z = j − k, that is k qubits in the state 1:
 *   phase    J_z, a common random walk of the phase
 *   relax    J₊, which takes 1 to 0; with `warmth` as above, that is √(1 + warmth) J₊, and √warmth J₋ as well
 *   turns    J_x, J_y and J_z alike: small random turns about every axis
 */
export const qubitJumps = (n, { phase = 0, relax = 0, warmth = 0, turns = 0 }) => {
  const fall = (k) => Math.sqrt(k * (n - k + 1)); // J₊
  const rise = (k) => Math.sqrt((k + 1) * (n - k)); // J₋
  return [
    { step: 0, size: (k) => Math.sqrt(phase + turns) * (n / 2 - k) },
    // J_x ρ J_x + J_y ρ J_y = ½ (J₊ ρ J₋ + J₋ ρ J₊)
    { step: -1, size: (k) => Math.sqrt(relax * (1 + warmth) + turns / 2) * fall(k) },
    { step: 1, size: (k) => Math.sqrt(relax * warmth + turns / 2) * rise(k) },
  ];
};
