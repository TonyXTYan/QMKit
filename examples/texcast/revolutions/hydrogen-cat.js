// A cat in three dimensions, made of the states of one hydrogen atom. No drawing here, and no DOM.
//
// The cat is a wavefunction that was chosen: |ψ| is 1 inside, and the phase is the hue of its fur, its eyes and its nose. Its share in each state |n, ℓ, m⟩ is
// ⟨nℓm|cat⟩, and what the film shows is the sum of those shares up to a highest n. That is not the whole cat: the bound states of an atom leave out the free ones, and the sum
// stops. `share` says how much of it is there. The atom has to be large, because at the distance r from the nucleus a bound electron has no wave shorter than 2π√(r/2)
// Bohr radii, which is a smaller part of a larger cat.

import * as qm from "../../../js/qmkit.js";

const { PI, abs, acos, atan2, ceil, cos, exp, floor, max, min, sin, sqrt } = Math;
const clamp = (v, a, b) => min(max(v, a), b);
const ATOM = qm.hydrogen();

// --- the cat that was chosen: x to the right as one looks at it, y up and z out of its face, from about −1 to 1 --------------------------------------------------------------------
const FUR = 62; // degrees of phase, which are hues, as in demos/parts/cat-picture.js
const CREAM = 88;
const PINK = 5;
const GREEN = 150;
const BLUE = 268;
// Every place of the cat is asked for half a million times, so these are plain sums, with no lists made on the way.
/** How far a point is into something with an edge at d = 1, from 0 to 1. */
const into = (d, soft) => 1 / (1 + exp(min((d - 1) / soft, 60)));
/** How far out of an ellipsoid round (a, b, c) a point is, 1 on its skin. */
const oval = ([a, b, c], [p, q, r]) => (x, y, z) => {
  const [u, v, w] = [(x - a) / p, (y - b) / q, (z - c) / r];
  return sqrt(u * u + v * v + w * w);
};
/** The same for a rod from `a` to `b`, `p` thick at one end and `q` at the other. */
const rod = ([a, b, c], [a1, b1, c1], p, q, flat = 1) => {
  const [u, v, w] = [a1 - a, b1 - b, c1 - c];
  const long = u * u + v * v + w * w;
  return (x, y, z) => {
    const [dx, dy, dz] = [x - a, y - b, z - c];
    const s = clamp((dx * u + dy * v + dz * w) / long, 0, 1);
    const [e, f, g] = [dx - s * u, dy - s * v, (dz - s * w) / flat];
    return sqrt(e * e + f * f + g * g) / (p + (q - p) * s);
  };
};
const TAIL = Array.from({ length: 13 }, (_, i) => {
  const s = i / 12;
  return [0.3 + 0.62 * sin(2 * s) - 0.12 * s ** 3, -0.8 + 0.06 * s + 0.95 * s ** 1.7, -0.22];
}).flatMap((at, i, all) => (i ? [rod(all[i - 1], at, 0.115, 0.115)] : []));
/** Each part, over those before it: its shape, how soft its edge is, |ψ|, its hue, and whether it is on both sides. */
const PARTS = [
  [oval([0, -0.42, -0.04], [0.4, 0.5, 0.38]), 0.07, 1, FUR], // body
  [oval([0.26, -0.7, 0.06], [0.24, 0.24, 0.34]), 0.1, 1, FUR, true], // haunches
  [oval([0, -0.32, 0.3], [0.2, 0.3, 0.16]), 0.12, 1, CREAM], // chest
  [oval([0.16, -0.86, 0.38], [0.14, 0.11, 0.19]), 0.15, 1, CREAM, true], // paws
  [rod([0.24, 0.55, 0.04], [0.35, 1.04, 0], 0.21, 0.05, 0.6), 0.12, 1, FUR, true], // ears
  [oval([0, 0.34, 0.04], [0.44, 0.36, 0.36]), 0.07, 1, FUR], // head
  [rod([0.27, 0.6, 0.17], [0.345, 0.9, 0.1], 0.11, 0.04, 0.6), 0.2, 1, PINK, true],
  [oval([0.085, 0.16, 0.38], [0.12, 0.1, 0.12]), 0.15, 1, CREAM, true], // muzzle
  [oval([0.185, 0.41, 0.37], [0.11, 0.125, 0.11]), 0.15, 1, GREEN, true],
  [oval([0.18, 0.41, 0.42], [0.05, 0.095, 0.08]), 0.2, 1, BLUE, true], // pupils
  [oval([0, 0.265, 0.49], [0.075, 0.055, 0.075]), 0.2, 1.1, PINK], // nose
].map(([shape, soft, size, hue, both]) => ({ shape, soft, re: size * cos((hue * PI) / 180), im: size * sin((hue * PI) / 180), both }));
const [FURRY, TIP] = [FUR, CREAM].map((hue) => [cos((hue * PI) / 180), sin((hue * PI) / 180)]);
/** ψ of the cat at a point, as [re, im]. */
export function cat(x, y, z) {
  let [tail, along] = [9, 0];
  for (let i = 0; i < TAIL.length; i++) {
    const d = TAIL[i](x, y, z);
    if (d < tail) [tail, along] = [d, i + 1];
  }
  const share = into(tail, 0.18);
  const hue = along > 0.86 * TAIL.length ? TIP : FURRY;
  let [re, im] = [share * hue[0], share * hue[1]];
  for (let i = 0; i < PARTS.length; i++) {
    const it = PARTS[i];
    const s = into(it.shape(it.both ? abs(x) : x, y, z), it.soft);
    re += s * (it.re - re);
    im += s * (it.im - im);
  }
  return [re, im];
}

// --- the atom ----------------------------------------------------------------------------------------------------------------------------------------------------
/** The points and weights of Gauss and Legendre, from 1 down to −1. */
function legendre(n) {
  const [x, w] = [new Float64Array(n), new Float64Array(n)];
  for (let i = 0; i < n; i++) {
    let z = cos((PI * (i + 0.75)) / (n + 0.5));
    let slope = 1;
    for (let k = 0; k < 8; k++) {
      let [a, b] = [1, 0];
      for (let j = 0; j < n; j++) [a, b] = [((2 * j + 1) * z * a - j * b) / (j + 1), a];
      slope = (n * (z * a - b)) / (z * z - 1);
      z -= a / slope;
    }
    [x[i], w[i]] = [z, 2 / ((1 - z * z) * slope * slope)];
  }
  return { x, w };
}

/** The box that the film draws, in the cat's own lengths: its corner, its sides, and how many points along each. */
export const BOX = { from: [-0.78, -1.12, -0.72], size: [1.98, 2.3, 1.38], n: [84, 98, 60] };
const REACH = 1.7; // how far the grid goes out

/**
 * The sums go one coordinate after another, since each state is R(r) P(θ) e^{imφ}/√2π. All that a mixture of levels needs is, for each r and θ, one number for each m: `rows`.
 * They take 5 million products for all 4,900 states, and what is left is a sum over 24 |m| at each point, which a graphics card can do for just the points that it draws.
 */
export class HydrogenCat {
  /**
   * `size` is a length of 1 of the cat in Bohr radii, and `nucleus` where the atom's middle is: near the face, where the cat has its finest parts. `known` is what `pack` gave
   * for another one like it, in another thread.
   */
  constructor({ levels = 24, size = 400, nucleus = [0, 0.32, 0.22], radial = 130, known = null } = {}) {
    Object.assign(this, { levels, size, nucleus, states: (levels * (levels + 1) * (2 * levels + 1)) / 6 });
    const [nr, nt, np] = (this.n = [radial, 2 * levels + 6, 4 * ceil((3 * levels) / 4)]);
    const { x: up, w: wt } = legendre(nt);
    this.up = up;
    // Evenly in √r, along which the waves of an atom are evenly long
    this.step = sqrt(REACH * size) / nr;
    const r = (this.r = Float64Array.from({ length: nr }, (_, i) => ((i + 0.5) * this.step) ** 2));
    const wr = r.map((v) => 2 * sqrt(v) * this.step * v * v);
    this.weight = (i, j) => wr[i] * wt[j] * ((2 * PI) / np);
    this.polar = [];
    for (let l = 0; l < levels; l++) for (let m = -l; m <= l; m++) this.polar.push(ATOM.polar(l, m, up));
    this.turn = Array.from({ length: np }, (_, k) => [cos((2 * PI * k) / np), sin((2 * PI * k) / np)]);
    this.radial = Array.from({ length: levels }, (_, i) => Array.from({ length: i + 1 }, (_, l) => ATOM.radial(i + 1, l, r)));
    if (known) Object.assign(this, known);
    else this.#project();
  }
  /** What took long to work out, to be handed to another thread. */
  pack() {
    return { share: this.share, amplitudes: this.amplitudes };
  }
  /** Where a point of the grid is, in the cat's lengths. The atom's axis stands upright, and φ = 0 is where the cat looks. */
  #place(r, up, [c, s]) {
    const [a, b, d] = this.nucleus;
    const flat = (r * sqrt(max(1 - up * up, 0))) / this.size;
    return [flat * s + a, (r * up) / this.size + b, flat * c + d];
  }
  /** ⟨nℓm|cat⟩ for every state, and the share of the cat in all levels up to each. */
  #project() {
    const { levels: N, n: [nr, nt, np], r, up, turn, polar, radial } = this;
    const parts = new Float64Array(2 * N * N * nr); // of each ℓ and m, by r
    const row = new Float64Array(2 * np);
    const [cs, sn] = [0, 1].map((d) => Float64Array.from(turn, (it) => it[d]));
    let whole = 0;
    for (let i = 0; i < nr; i++) for (let j = 0; j < nt; j++) {
      const w = this.weight(i, j);
      let any = false;
      for (let k = 0; k < np; k++) {
        const [re, im] = cat(...this.#place(r[i], up[j], turn[k]));
        [row[2 * k], row[2 * k + 1]] = [re, im];
        whole += (re * re + im * im) * w;
        any ||= re * re + im * im > 1e-24;
      }
      if (!any) continue; // nothing of the cat is here
      for (let m = 1 - N; m < N; m++) {
        let [a, b] = [0, 0];
        const by = (m + np) % np;
        for (let k = 0, q = 0; k < np; k++, q = (q + by) % np) {
          a += row[2 * k] * cs[q] + row[2 * k + 1] * sn[q];
          b += row[2 * k + 1] * cs[q] - row[2 * k] * sn[q];
        }
        for (let l = abs(m); l < N; l++) {
          const o = 2 * ((l * l + l + m) * nr + i);
          const p = polar[l * l + l + m][j] * w;
          parts[o] += a * p;
          parts[o + 1] += b * p;
        }
      }
    }
    this.share = [0];
    this.amplitudes = radial.map((R, i) => {
      const out = new Float64Array(2 * (i + 1) ** 2);
      R.forEach((f, l) => {
        for (let q = l * l; q < (l + 1) ** 2; q++) for (let x = 0; x < nr; x++) {
          out[2 * q] += f[x] * parts[2 * (q * nr + x)];
          out[2 * q + 1] += f[x] * parts[2 * (q * nr + x) + 1];
        }
      });
      this.share.push(this.share[i] + out.reduce((s, v) => s + v * v, 0) / whole);
      return out;
    });
  }
  /** By how much each level counts, as [re, im]: all up to `upTo`, of the next one the share that is left, and each turned by its own energy for the time `t`, in atomic units.
   *  The phase that all share is that of level `levels`. */
  mixture(upTo, t = 0) {
    return Array.from({ length: this.levels }, (_, i) => {
      const by = clamp(upTo - i, 0, 1);
      const angle = -(ATOM.energy(i + 1) - ATOM.energy(this.levels)) * t;
      return [by * cos(angle), by * sin(angle)];
    });
  }
  /** The mixture of levels `c` for each ℓ, m and r, in that order, as [re, im]: Σ_n c_n ⟨nℓm|cat⟩ R_nℓ(r). */
  parts(c, out = null) {
    const { levels: N, n: [nr], radial, amplitudes } = this;
    out ??= new Float32Array(2 * N * N * nr);
    out.fill(0);
    const [g, h] = [new Float64Array(nr), new Float64Array(nr)];
    const top = this.top(c);
    for (let l = 0; l < top; l++) for (let q = l * l; q < (l + 1) ** 2; q++) {
      g.fill(0);
      h.fill(0);
      for (let n = l + 1; n <= top; n++) {
        const [cr, ci] = c[n - 1];
        const [ar, ai] = [amplitudes[n - 1][2 * q], amplitudes[n - 1][2 * q + 1]];
        const [x, y] = [cr * ar - ci * ai, cr * ai + ci * ar];
        const f = radial[n - 1][l];
        for (let i = 0; i < nr; i++) {
          g[i] += x * f[i];
          h[i] += y * f[i];
        }
      }
      for (let i = 0, o = 2 * q * nr; i < nr; i++) {
        out[o++] = g[i];
        out[o++] = h[i];
      }
    }
    return out;
  }
  /** The highest level that a mixture has anything of. */
  top(c) {
    return c.findLastIndex(([re, im]) => re || im) + 1;
  }
  /**
   * The mixture of levels `c` for each |m|, θ and r, in that order, as four numbers: ψ = Σ_{μ≥0} (A cos μφ + B sin μφ), with A as [re, im] and then B.
   */
  rows(c) {
    const { levels: N, n: [nr, nt], polar } = this;
    const out = new Float32Array(4 * N * nr * nt);
    const parts = this.parts(c);
    const top = this.top(c);
    for (let l = 0; l < top; l++) for (let m = -l; m <= l; m++) {
      const q = l * l + l + m;
      const from = 2 * q * nr;
      const p = polar[q];
      const s = m < 0 ? -1 : 1; // e^{imφ} = cos μφ ± i sin μφ
      for (let j = 0, o = 4 * abs(m) * nr * nt; j < nt; j++) {
        const v = p[j];
        for (let i = 0; i < nr; i++, o += 4) {
          const [a, b] = [v * parts[from + 2 * i], v * parts[from + 2 * i + 1]];
          out[o] += a;
          out[o + 1] += b;
          out[o + 2] -= s * b;
          out[o + 3] += s * a;
        }
      }
    }
    return out;
  }
  /** ψ on the grid of r, up and φ, out of the rows of a mixture. A quarter of the turn is enough: at π − φ and −φ the cosines and sines are the same but for their signs. */
  spread(rows) {
    const { levels: N, n: [nr, nt, np], turn } = this;
    const psi = new Float32Array(2 * nr * nt * np);
    const [cs, sn] = [0, 1].map((d) => Float64Array.from(turn, (it) => it[d]));
    const half = np / 2;
    const quarter = floor(np / 4);
    const plane = 4 * nr * nt;
    const row = new Float64Array(4 * N);
    for (let j = 0; j < nt; j++) for (let i = 0; i < nr; i++) {
      let far = 0; // the highest |m| that is there
      for (let mu = 0, at = 4 * (j * nr + i); mu < N; mu++, at += plane) {
        for (let d = 0; d < 4; d++) row[4 * mu + d] = rows[at + d];
        if (abs(row[4 * mu]) + abs(row[4 * mu + 1]) + abs(row[4 * mu + 2]) + abs(row[4 * mu + 3]) > 1e-9) far = mu + 1;
      }
      if (!far) continue;
      const o = 2 * np * (i * nt + j);
      for (let k = 0; k <= quarter; k++) {
        // Of even and of odd |m|: the cosines, and the sines
        let [ar, ai, br, bi, cr, ci, dr, di] = [0, 0, 0, 0, 0, 0, 0, 0];
        for (let mu = 0, q = 0; mu < far; mu += 2) {
          const [c, s, e] = [cs[q], sn[q], 4 * mu];
          ar += row[e] * c;
          ai += row[e + 1] * c;
          cr += row[e + 2] * s;
          ci += row[e + 3] * s;
          q = (q + k) % np;
          if (mu + 1 < far) {
            const [f, g] = [cs[q], sn[q]];
            br += row[e + 4] * f;
            bi += row[e + 5] * f;
            dr += row[e + 6] * g;
            di += row[e + 7] * g;
          }
          q = (q + k) % np;
        }
        const put = (at, a, b, c) => { // cos μ(π − φ) = ±cos μφ, with + for even μ, and sin the other way round
          psi[o + 2 * at] = ar + a * br + b * cr + c * dr;
          psi[o + 2 * at + 1] = ai + a * bi + b * ci + c * di;
        };
        put(k, 1, 1, 1);
        put(half - k, -1, -1, 1);
        if (k) put(np - k, 1, -1, -1);
        put(half + k, -1, 1, -1);
      }
    }
    return psi;
  }
  /** ψ on the grid of r, up and φ with all levels up to `upTo` in it, and of the next one the share that is left. It is not made to have the length 1. `t` is the time, if the clock runs. */
  sum(upTo, t = 0) {
    const key = `${upTo} ${t}`;
    if (this.now?.key !== key) this.now = { key, psi: this.spread(this.rows(this.mixture(upTo, t))) };
    return this.now.psi;
  }
  /** The sum on n points of a box, as [re, im] of each, x first. A graphics card does the same with ATOM_F in stage.js. */
  boxed(upTo, { box = BOX, n: points = BOX.n, t = 0 } = {}) {
    const psi = this.sum(upTo, t);
    const { n: [nr, nt, np] } = this;
    const { from: ats, part } = box === BOX && points === BOX.n ? (this.places ??= this.#places(box, points)) : this.#places(box, points);
    const out = new Float32Array(2 * ats.length);
    for (let q = 0; q < ats.length; q++) {
      if (ats[q] < 0) continue;
      const k = ats[q] % np;
      const base = ats[q] - k;
      const [u, v, w] = [part[3 * q], part[3 * q + 1], part[3 * q + 2]];
      const [k0, k1] = [k, (k + 1) % np];
      for (let i = 0; i < 2; i++) for (let j = 0; j < 2; j++) {
        const s = (i ? u : 1 - u) * (j ? v : 1 - v);
        const o = base + (i * nt + j) * np;
        out[2 * q] += s * ((1 - w) * psi[2 * (o + k0)] + w * psi[2 * (o + k1)]);
        out[2 * q + 1] += s * ((1 - w) * psi[2 * (o + k0) + 1] + w * psi[2 * (o + k1) + 1]);
      }
    }
    return out;
  }
  #places(box, points) {
    const { n: [nr, nt, np], size, nucleus: [a, b, c], step } = this;
    const [nx, ny, nz] = points;
    const from = new Int32Array(nx * ny * nz);
    const part = new Float32Array(3 * nx * ny * nz);
    const [sx, sy, sz] = box.size.map((v, d) => v / (points[d] - 1));
    for (let k = 0, q = 0; k < nz; k++) for (let j = 0; j < ny; j++) for (let i = 0; i < nx; i++, q++) {
      const [dx, dy, dz] = [box.from[0] + sx * i - a, box.from[1] + sy * j - b, box.from[2] + sz * k - c];
      const far = sqrt(dx * dx + dy * dy + dz * dz);
      const u = max(sqrt(far * size) / step - 0.5, 0);
      if (u >= nr - 1) {
        from[q] = -1;
        continue;
      }
      const v = clamp((acos(far ? clamp(dy / far, -1, 1) : 1) * (nt + 0.5)) / PI - 0.75, 0, nt - 1.001);
      const w = ((atan2(dx, dz) / (2 * PI) + 1) % 1) * np;
      const [u0, v0, w0] = [floor(u), floor(v), floor(w)];
      from[q] = (u0 * nt + v0) * np + (w0 % np);
      part[3 * q] = u - u0;
      part[3 * q + 1] = v - v0;
      part[3 * q + 2] = w - w0;
    }
    return { from, part };
  }
  /** Where the electron is found, one look at one atom at a time, drawn from |ψ|² of the whole sum: [x, y, z] in the cat's lengths. */
  looks(count, random) {
    const psi = this.sum(this.levels);
    const { n: [nr, nt, np], step } = this;
    const sums = new Float64Array(nr * nt * np);
    let all = 0;
    for (let i = 0, q = 0; i < nr; i++) for (let j = 0; j < nt; j++) {
      const w = this.weight(i, j);
      for (let k = 0; k < np; k++, q++) sums[q] = all += w * (psi[2 * q] ** 2 + psi[2 * q + 1] ** 2);
    }
    return Array.from({ length: count }, () => {
      const u = random() * all;
      let [lo, hi] = [0, sums.length - 1];
      while (lo < hi) {
        const m = (lo + hi) >> 1;
        if (sums[m] < u) lo = m + 1;
        else hi = m;
      }
      const [k, j, i] = [lo % np, floor(lo / np) % nt, floor(lo / np / nt)];
      const angle = ((k + random() - 0.5) * 2 * PI) / np;
      const down = clamp((PI * (j + 0.75 + random() - 0.5)) / (nt + 0.5), 0, PI);
      return this.#place(((i + random()) * step) ** 2, cos(down), [cos(angle), sin(angle)]);
    });
  }
  /** |⟨ψ(0)|ψ(t)⟩|², if the clock of the atom ran: each level turns at its own energy. `t` is in atomic units of time. */
  kept(t) {
    let [a, b] = [0, 0];
    for (let n = 1; n <= this.levels; n++) {
      const s = (this.share[n] - this.share[n - 1]) / this.share[this.levels];
      a += s * cos(ATOM.energy(n) * t);
      b += s * sin(ATOM.energy(n) * t);
    }
    return a * a + b * b;
  }
}
