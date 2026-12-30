// A cat in three dimensions, made of the states of one hydrogen atom. No drawing here, and no DOM.
//
// The cat is a wavefunction that was chosen: |ψ| is 1 inside, and the phase is the hue of its fur, its eyes and its nose. Its share in each state |n, ℓ, m⟩ is
// ⟨nℓm|cat⟩, and what the film shows is the sum of those shares up to a highest n. That is not the whole cat: the bound states of an atom leave out the free ones, and the sum
// stops. `share` says how much of it is there. The atom has to be large, because at the distance r from the nucleus a bound electron has no wave shorter than 2π√(r/2)
// Bohr radii, which is a smaller part of a larger cat.

import * as qm from "../../../js/qmkit.js";

const { PI, abs, acos, atan2, ceil, cos, exp, floor, hypot, max, min, sin, sqrt } = Math;
const clamp = (v, a, b) => min(max(v, a), b);
const ATOM = qm.hydrogen();

// --- the cat that was chosen: x to the right as one looks at it, y up and z out of its face, from about −1 to 1 --------------------------------------------------------------------
const FUR = 62; // degrees of phase, which are hues, as in demos/parts/cat-picture.js
const CREAM = 88;
const PINK = 5;
const GREEN = 150;
const BLUE = 268;
/** How far a point is into something with an edge at d = 1, from 0 to 1. */
const into = (d, soft) => 1 / (1 + exp(min((d - 1) / soft, 60)));
const oval = ([x, y, z], [a, b, c], [p, q, r]) => hypot((x - a) / p, (y - b) / q, (z - c) / r);
/** A rod from `a` to `b`, `p` thick at one end and `q` at the other. */
const rod = (at, a, b, p, q, flat = 1) => {
  const d = b.map((v, i) => v - a[i]);
  const u = clamp(d.reduce((s, v, i) => s + v * (at[i] - a[i]), 0) / hypot(...d) ** 2, 0, 1);
  return hypot(at[0] - a[0] - u * d[0], at[1] - a[1] - u * d[1], (at[2] - a[2] - u * d[2]) / flat) / (p + (q - p) * u);
};
const TAIL = Array.from({ length: 13 }, (_, i) => {
  const s = i / 12;
  return [0.3 + 0.62 * sin(2 * s) - 0.12 * s ** 3, -0.8 + 0.06 * s + 0.95 * s ** 1.7, -0.22];
});
/** ψ of the cat at a point, as [re, im]. */
export function cat(x, y, z) {
  const at = [x, y, z];
  const both = [abs(x), y, z]; // what it has on either side
  let [re, im] = [0, 0];
  const put = (share, size, hue) => {
    re += share * (size * cos((hue * PI) / 180) - re);
    im += share * (size * sin((hue * PI) / 180) - im);
  };
  let [tail, along] = [9, 0];
  for (let i = 1; i < TAIL.length; i++) {
    const d = rod(at, TAIL[i - 1], TAIL[i], 0.115, 0.115);
    if (d < tail) [tail, along] = [d, i / 12];
  }
  put(into(tail, 0.18), 1, along > 0.86 ? CREAM : FUR);
  put(into(oval(at, [0, -0.42, -0.04], [0.4, 0.5, 0.38]), 0.07), 1, FUR); // body
  put(into(oval(both, [0.26, -0.7, 0.06], [0.24, 0.24, 0.34]), 0.1), 1, FUR); // haunches
  put(into(oval(at, [0, -0.32, 0.3], [0.2, 0.3, 0.16]), 0.12), 1, CREAM); // chest
  put(into(oval(both, [0.16, -0.86, 0.38], [0.14, 0.11, 0.19]), 0.15), 1, CREAM); // paws
  put(into(rod(both, [0.24, 0.55, 0.04], [0.35, 1.04, 0], 0.21, 0.05, 0.6), 0.12), 1, FUR); // ears
  put(into(oval(at, [0, 0.34, 0.04], [0.44, 0.36, 0.36]), 0.07), 1, FUR); // head
  put(into(rod(both, [0.27, 0.6, 0.17], [0.345, 0.9, 0.1], 0.11, 0.04, 0.6), 0.2), 1, PINK);
  put(into(oval(both, [0.085, 0.16, 0.38], [0.12, 0.1, 0.12]), 0.15), 1, CREAM); // muzzle
  put(into(oval(both, [0.185, 0.41, 0.37], [0.11, 0.125, 0.11]), 0.15), 1, GREEN);
  put(into(oval(both, [0.18, 0.41, 0.42], [0.05, 0.095, 0.08]), 0.2), 1, BLUE); // pupils
  put(into(oval(at, [0, 0.265, 0.49], [0.075, 0.055, 0.075]), 0.2), 1.1, PINK); // nose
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

export class HydrogenCat {
  /** `size` is a length of 1 of the cat in Bohr radii, and `nucleus` where the atom's middle is: near the face, where the cat has its finest parts. */
  constructor({ levels = 24, size = 400, nucleus = [0, 0.32, 0.22], radial = 130 } = {}) {
    Object.assign(this, { levels, size, nucleus, states: (levels * (levels + 1) * (2 * levels + 1)) / 6 });
    const [nr, nt, np] = (this.n = [radial, 2 * levels + 6, 3 * levels]);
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
    this.#project();
    this.now = { psi: new Float32Array(2 * nr * nt * np), given: [] };
    this.parts = [];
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
    let whole = 0;
    for (let i = 0; i < nr; i++) for (let j = 0; j < nt; j++) {
      const w = this.weight(i, j);
      for (let k = 0; k < np; k++) {
        const [re, im] = cat(...this.#place(r[i], up[j], turn[k]));
        [row[2 * k], row[2 * k + 1]] = [re, im];
        whole += (re * re + im * im) * w;
      }
      for (let m = 1 - N; m < N; m++) {
        let [a, b] = [0, 0];
        for (let k = 0; k < np; k++) {
          const [c, s] = turn[(((m * k) % np) + np) % np];
          a += row[2 * k] * c + row[2 * k + 1] * s;
          b += row[2 * k + 1] * c - row[2 * k] * s;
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
  /** All of level n that is in the cat, on the grid. It is kept, since the film goes back and forth, and with it the clock can run. */
  level(n) {
    return (this.parts[n] ??= this.#level(n));
  }
  #level(n) {
    const { n: [nr, nt, np], turn, polar, radial, amplitudes } = this;
    const psi = new Float32Array(2 * nr * nt * np);
    const c = amplitudes[n - 1];
    const [cs, sn] = [0, 1].map((d) => Float64Array.from(turn, (it) => it[d]));
    const [a, b] = [new Float64Array(2 * n - 1), new Float64Array(2 * n - 1)]; // of each m
    for (let i = 0; i < nr; i++) for (let j = 0; j < nt; j++) {
      a.fill(0);
      b.fill(0);
      for (let l = 0, q = 0; l < n; l++) {
        const f = radial[n - 1][l][i];
        for (let m = -l; m <= l; m++, q++) {
          const v = f * polar[q][j];
          a[m + n - 1] += v * c[2 * q];
          b[m + n - 1] += v * c[2 * q + 1];
        }
      }
      const o = 2 * np * (i * nt + j);
      for (let m = 1 - n; m < n; m++) {
        const [x, y] = [a[m + n - 1], b[m + n - 1]];
        if (abs(x) + abs(y) < 1e-9) continue;
        const by = (m + np) % np;
        for (let k = 0, q = 0; k < np; k++, q = (q + by) % np) {
          psi[o + 2 * k] += x * cs[q] - y * sn[q];
          psi[o + 2 * k + 1] += x * sn[q] + y * cs[q];
        }
      }
    }
    return psi;
  }
  /** ψ on the grid of r, up and φ with all levels up to `upTo` in it, and of the next one the share that is left. It is not made to have the length 1. */
  sum(upTo) {
    const { now, levels } = this;
    for (let n = 1; n <= levels; n++) {
      const wanted = clamp(upTo - n + 1, 0, 1);
      const by = wanted - (now.given[n] ?? 0);
      if (!by) continue;
      const part = this.level(n);
      for (let q = 0; q < now.psi.length; q++) now.psi[q] += by * part[q];
      now.given[n] = wanted;
    }
    return now.psi;
  }
  /** The same sum at the time t, in atomic units, as every level turns at its own energy. The phase that all share at the start of the count is that of level `levels`. */
  later(upTo, t) {
    const { levels } = this;
    const psi = new Float32Array(this.now.psi.length);
    for (let n = 1; n <= min(ceil(upTo), levels); n++) {
      const part = this.level(n);
      const angle = -(ATOM.energy(n) - ATOM.energy(levels)) * t;
      const by = clamp(upTo - n + 1, 0, 1);
      const [c, d] = [by * cos(angle), by * sin(angle)];
      for (let q = 0; q < psi.length; q += 2) {
        psi[q] += c * part[q] - d * part[q + 1];
        psi[q + 1] += c * part[q + 1] + d * part[q];
      }
    }
    return psi;
  }
  /** The sum on the points of a box, as [re, im] of each, x first. The box is BOX, or another with as many points. `t` is the time, if the clock runs. */
  boxed(upTo, { box = BOX, t = 0 } = {}) {
    const psi = t ? this.later(upTo, t) : this.sum(upTo);
    const { n: [nr, nt, np] } = this;
    const places = box === BOX ? (this.places ??= this.#places(BOX)) : this.#places(box);
    const { from: ats, part } = places;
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
  #places(box) {
    const { n: [nr, nt, np], size, nucleus: [a, b, c], step } = this;
    const [nx, ny, nz] = BOX.n;
    const from = new Int32Array(nx * ny * nz);
    const part = new Float32Array(3 * nx * ny * nz);
    const [sx, sy, sz] = box.size.map((v, d) => v / (BOX.n[d] - 1));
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
