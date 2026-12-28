// Quantum states as pictures over phase space, for any demo: the Wigner function of an oscillator's density matrix in number states over
// the plane, that of a spin's over the ball, and the pure states to start from. Nothing here knows what made the state.

import { qm } from "../kit/qm.js";
import { phaseColour } from "../kit/colour.js";

// --- an oscillator, over the plane ------------------------------------------------------------------------------------------------
export const MOST = 96; // the most number states
const RINGS = 0.03; // between the radii that a table holds, in x₀

/** The Wigner function of density matrices { n, re, im } in number states, on a square of x and p from −reach to reach, in x₀ and ħ/x₀. */
export class PlaneMap {
  #tables = [];
  constructor({ reach, points }) {
    const step = (2 * reach) / (points - 1);
    this.x = Float64Array.from({ length: points }, (_, i) => i * step - reach);
    this.grid = { x: this.x, y: this.x, dx: step, dy: step, nx: points, ny: points };
    this.rings = Math.ceil((Math.SQRT2 * reach) / RINGS) + 3;
    // One quarter of the square, from which the other three follow: where each point lies among the rings, and its direction.
    const half = Math.ceil(points / 2);
    this.quarter = Array.from({ length: half * half }, (_, q) => {
      const [i, j] = [Math.floor(q / half), q % half];
      const [a, b] = [-this.x[i], -this.x[j]];
      const r = Math.hypot(a, b);
      return { i, j, ring: r / RINGS, c: r ? a / r : 1, s: r ? b / r : 0 };
    });
  }
  /** (−1)ⁱ √(i!/(i+k)!) y^{k/2} e^{−y/2} Lᵢᵏ(y) with y = 2r²: what |i+k⟩⟨i| adds at each radius, by i and then by ring. */
  #table(k) {
    return (this.#tables[k] ??= (() => {
      const { rings } = this;
      const levels = MOST - k;
      const out = new Float64Array(levels * rings);
      let log = 0; // of k!
      for (let i = 2; i <= k; i++) log += Math.log(i);
      for (let q = 0; q < rings; q++) {
        const y = 2 * (q * RINGS) ** 2;
        let before = 0;
        let now = y ? Math.exp((k * Math.log(y) - y - log) / 2) : k ? 0 : 1;
        for (let i = 0; i < levels; i++) {
          out[i * rings + q] = i % 2 ? -now : now;
          [before, now] = [now, ((2 * i + 1 + k - y) * now - Math.sqrt(i * (i + k)) * before) / Math.sqrt((i + 1) * (i + 1 + k))];
        }
      }
      return out;
    })());
  }
  /**
   * πħW, which runs from −1 to 1, by rows of x and then p, once the state has turned by `angle` as time turns an oscillator. Up to MOST levels.
   */
  wigner({ n, re, im }, angle = 0) {
    if (n > MOST) throw new RangeError(`at most ${MOST} number states, got ${n}`);
    const { rings, quarter, grid: { nx } } = this;
    const waves = []; // what turns k times round the middle, by ring
    for (let k = 0; k < n; k++) {
      let most = 0;
      for (let i = 0; i + k < n; i++) most = Math.max(most, Math.hypot(re[(i + k) * n + i], im[(i + k) * n + i]));
      if (most < 1e-7) continue;
      const table = this.#table(k);
      const [a, b] = [new Float64Array(rings), new Float64Array(rings)];
      const twice = k ? 2 : 1;
      const [c, s] = [twice * Math.cos(k * angle), twice * Math.sin(k * angle)];
      for (let i = 0; i + k < n; i++) {
        const q = (i + k) * n + i;
        const [u, v] = [re[q] * c + im[q] * s, im[q] * c - re[q] * s];
        if (Math.abs(u) + Math.abs(v) < 1e-10) continue;
        for (let r = 0, at = i * rings; r < rings; r++, at++) {
          a[r] += u * table[at];
          b[r] += v * table[at];
        }
      }
      waves.push({ k, a, b });
    }
    const out = new Float64Array(nx * nx);
    for (const { i, j, ring, c, s } of quarter) {
      // Lagrange's cubic through four rings.
      const r = Math.max(1, Math.floor(ring));
      const f = ring - r;
      const w0 = (-f * (f - 1) * (f - 2)) / 6;
      const w1 = ((f + 1) * (f - 1) * (f - 2)) / 2;
      const w2 = (-(f + 1) * f * (f - 2)) / 2;
      const w3 = ((f + 1) * f * (f - 1)) / 6;
      // The sums over even and odd k, of the parts that go as cos kφ and as sin kφ, for φ in the first quarter. All plain numbers, because
      // this is the innermost loop of every frame.
      let cos0 = 0, cos1 = 0, sin0 = 0, sin1 = 0;
      let turns = 0, cr = 1, ci = 0; // e^{i · turns · φ}
      for (let q = 0; q < waves.length; q++) {
        const { k, a, b } = waves[q];
        for (; turns < k; turns++) {
          const next = cr * c - ci * s;
          ci = cr * s + ci * c;
          cr = next;
        }
        const u = cr * (w0 * a[r - 1] + w1 * a[r] + w2 * a[r + 1] + w3 * a[r + 2]);
        const v = ci * (w0 * b[r - 1] + w1 * b[r] + w2 * b[r + 1] + w3 * b[r + 2]);
        if (k % 2) {
          cos1 += u;
          sin1 += v;
        } else {
          cos0 += u;
          sin0 += v;
        }
      }
      const [even, odd] = [[cos0 + sin0, cos0 - sin0], [cos1 + sin1, cos1 - sin1]];
      const [m, l] = [nx - 1 - i, nx - 1 - j];
      out[m * nx + l] = even[0] + odd[0];
      out[i * nx + j] = even[0] - odd[0];
      out[m * nx + j] = even[1] + odd[1];
      out[i * nx + l] = even[1] - odd[1];
    }
    return out;
  }
}

/** The number states' amplitudes at x, in x₀: φ₀(x), φ₁(x), …, `n` of them. */
export function levelsAt(x, n) {
  const out = new Float64Array(n);
  let before = 0;
  let now = Math.PI ** -0.25 * Math.exp((-x * x) / 2);
  for (let i = 0; i < n; i++) {
    out[i] = now;
    [before, now] = [now, Math.sqrt(2 / (i + 1)) * x * now - Math.sqrt(i / (i + 1)) * before];
  }
  return out;
}

const scaled = ({ re, im }) => {
  let sum = 0;
  for (let i = 0; i < re.length; i++) sum += re[i] ** 2 + im[i] ** 2;
  const size = Math.sqrt(sum);
  return { re: re.map((v) => v / size), im: im.map((v) => v / size) };
};
/** Amplitudes in number states of √(shares) times these states, added up and brought to norm 1: `[[re, im, state], …]`. */
export function superpose(parts) {
  const n = parts[0][2].re.length;
  const out = { re: new Float64Array(n), im: new Float64Array(n) };
  for (const [a, b, { re, im }] of parts) {
    for (let i = 0; i < n; i++) {
      out.re[i] += a * re[i] - b * im[i];
      out.im[i] += a * im[i] + b * re[i];
    }
  }
  return scaled(out);
}
/** Oscillator states as amplitudes { re, im } of the first `n` number states. What lies above them is left out and not made up for, but by superpose(). */
export const oscillator = Object.freeze({
  fock(n, level) {
    const out = { re: new Float64Array(n), im: new Float64Array(n) };
    out.re[level] = 1;
    return out;
  },
  /** |α⟩, with α = size · e^{i angle} and its middle at x = √2 Re α, p = √2 Im α. */
  coherent(n, size, angle = 0) {
    const out = { re: new Float64Array(n), im: new Float64Array(n) };
    let now = Math.exp((-size * size) / 2);
    for (let i = 0; i < n; i++) {
      out.re[i] = now * Math.cos(i * angle);
      out.im[i] = now * Math.sin(i * angle);
      now *= size / Math.sqrt(i + 1);
    }
    return out;
  },
  /** Coherent light with the noise in x smaller by the factor e^{−r}, and that in p larger by as much, in proportion only: superpose() brings it to norm 1. */
  bright(n, size, r) {
    // What it is an eigenstate of is a·cosh r + a†·sinh r, which gives each amplitude from the two before.
    const out = { re: new Float64Array(n), im: new Float64Array(n) };
    const [cosh, sinh] = [Math.cosh(r), Math.sinh(r)];
    out.re[0] = Math.exp((-size * size * (1 + Math.tanh(r))) / 2);
    for (let i = 0; i + 1 < n; i++) out.re[i + 1] = (size * (cosh + sinh) * out.re[i] - sinh * Math.sqrt(i) * (out.re[i - 1] ?? 0)) / (cosh * Math.sqrt(i + 1));
    return out;
  },
  /** The vacuum with the noise in x smaller by the factor e^{−r}, and that in p larger by as much. */
  squeezed(n, r) {
    const out = { re: new Float64Array(n), im: new Float64Array(n) };
    let now = 1 / Math.sqrt(Math.cosh(r));
    for (let i = 0; i < n; i += 2) {
      out.re[i] = now;
      now *= -Math.tanh(r) * Math.sqrt((i + 1) / (i + 2));
    }
    return out;
  },
});

// --- a spin, over the ball -----------------------------------------------------------------------------------------------------------
const ROWS = 65; // from pole to pole
const COLUMNS = 128; // round the equator

/** The rotation matrices that a map needs, one for each of its rows. The last few sets are kept, because a new `s` needs the same ones. */
const sets = new Map();
function turnsOf(n, rows) {
  const key = `${n} ${rows}`;
  const found = sets.get(key) ?? Array.from({ length: rows }, (_, i) => qm.spin.rotation({ j: n / 2, angle: (Math.PI * i) / (rows - 1) }));
  sets.delete(key);
  sets.set(key, found);
  if (sets.size > 3) sets.delete(sets.keys().next().value);
  return found;
}

/**
 * A picture on the sphere of a spin made of n halves: what does not change while the state does. `s` says which: 0 is the Wigner function,
 * −1 the Husimi function, 1 the P function, and there is one for every number between. Above 0 a map has detail as fine as the n-th
 * multipole in full strength, so take `finely(n)` for its rows and columns.
 */
export class SpinMap {
  constructor(n, { s = 0, rows = ROWS, columns = COLUMNS } = {}) {
    Object.assign(this, { n, s, rows, columns, size: n + 1 });
    const delta = qm.spin.kernel(n / 2, s);
    this.turns = turnsOf(n, rows);
    // ⟨m|R Δ R†|m′⟩ for a tilt by each θ. The turn by φ goes in as a phase later. The southern half is the northern one upside down.
    this.kernels = [];
    for (let i = 0; i < rows; i++) {
      const { size } = this;
      if (2 * i > rows - 1) {
        this.kernels.push(Float64Array.from(this.kernels[rows - 1 - i]).reverse());
        continue;
      }
      const d = this.turns[i];
      const out = new Float64Array(size * size);
      const line = new Float64Array(size);
      for (let a = 0; a < size; a++) {
        for (let k = 0; k < size; k++) line[k] = d[a * size + k] * delta[k];
        for (let b = 0; b <= a; b++) {
          let sum = 0;
          for (let k = 0; k < size; k++) sum += line[k] * d[b * size + k];
          out[a * size + b] = out[b * size + a] = sum;
        }
      }
      this.kernels.push(out);
    }
    this.waves = Array.from({ length: columns }, (_, j) => Float64Array.from({ length: 2 * this.size }, (_, q) => (q % 2 ? Math.sin : Math.cos)(((q >> 1) * 2 * Math.PI * j) / columns)));
  }
  /** The picture at `rows` polar angles and `columns` round the axis, of a pure state's amplitudes or a density matrix, both { re, im } from all up to all down. */
  of({ re, im }) {
    const { size, waves, rows, columns } = this;
    const mixed = re.length === size * size;
    const out = new Float32Array(rows * columns);
    this.kernels.forEach((kernel, i) => {
      const parts = new Float64Array(2 * size); // the share that turns q times round the axis
      for (let q = 0; q < size; q++) {
        // m runs down the list, so the entry q places earlier has m larger by q.
        for (let b = q; b < size; b++) {
          const k = kernel[(b - q) * size + b];
          const r = (b - q) * size + b;
          parts[2 * q] += k * (mixed ? re[r] : re[b - q] * re[b] + im[b - q] * im[b]);
          parts[2 * q + 1] += k * (mixed ? im[r] : im[b - q] * re[b] - re[b - q] * im[b]);
        }
      }
      // Fock and NOON states can leave almost every Fourier coefficient zero.
      const active = [];
      for (let q = 1; q < size; q++) if (parts[2 * q] || parts[2 * q + 1]) active.push(q);
      for (let j = 0; j < columns; j++) {
        const wave = waves[j];
        let sum = parts[0];
        for (let k = 0; k < active.length; k++) {
          const q = 2 * active[k];
          sum += 2 * (parts[q] * wave[q] - parts[q + 1] * wave[q + 1]);
        }
        out[i * columns + j] = sum;
      }
    });
    return out;
  }
  /** The Wigner function, from a map with s = 0. */
  wigner(state) {
    return this.of(state);
  }
  /** The chance to find every atom pointing along each direction. */
  husimi({ re, im }) {
    const { size, waves, rows, columns } = this;
    const out = new Float32Array(rows * columns);
    this.turns.forEach((d, i) => {
      for (let j = 0; j < columns; j++) {
        let [a, b] = [0, 0];
        for (let k = 0; k < size; k++) {
          const v = d[k * size]; // the turned state with all spins up
          const [c, s] = [waves[j][2 * k], waves[j][2 * k + 1]]; // e^{−iφk}, apart from a phase that all share
          a += v * (re[k] * c + im[k] * s);
          b += v * (im[k] * c - re[k] * s);
        }
        out[i * columns + j] = a * a + b * b;
      }
    });
    return out;
  }
}
/** Rows and columns that follow the finest detail a state of n halves can have, eight points to a wave. */
export const finely = (n) => ({ rows: Math.max(ROWS, 4 * n + 1), columns: Math.max(COLUMNS, 8 * n) });
/** How much a map at `s` magnifies the finest detail of a state, against the Wigner function: C(2n + 1, n)^(s/2). */
export function magnified(n, s) {
  let log = 0;
  for (let k = 1; k <= n; k++) log += Math.log((n + 1 + k) / k);
  return Math.exp((s * log) / 2);
}

/** States of n qubits that share everything alike, as amplitudes { re, im } of 0, 1, … n of them in the state 1, which is the pole at the bottom. */
export const spinState = Object.freeze({
  dicke: (n, ones) => oscillator.fock(n + 1, ones),
  /** Every qubit pointing the same way: `theta` from the top, `phi` round the axis from x. */
  coherent(n, theta, phi = 0) {
    const out = { re: new Float64Array(n + 1), im: new Float64Array(n + 1) };
    const [c, s] = [Math.cos(theta / 2), Math.sin(theta / 2)];
    let ways = 1;
    for (let k = 0; k <= n; k++) {
      const size = Math.sqrt(ways) * c ** (n - k) * s ** k;
      out.re[k] = size * Math.cos(k * phi);
      out.im[k] = size * Math.sin(k * phi);
      ways *= (n - k) / (k + 1);
    }
    return out;
  },
  /** A state turned about x by an angle. */
  aboutX({ re, im }, angle) {
    const size = re.length;
    const d = qm.spin.rotation({ j: (size - 1) / 2, angle });
    const quarter = [[1, 0], [0, 1], [-1, 0], [0, -1]]; // iᵏ, which turns y to where −x was
    const turn = (v, sign) => {
      const out = { re: new Float64Array(size), im: new Float64Array(size) };
      for (let k = 0; k < size; k++) {
        const [c, s] = quarter[k % 4];
        out.re[k] = v.re[k] * c - sign * v.im[k] * s;
        out.im[k] = v.im[k] * c + sign * v.re[k] * s;
      }
      return out;
    };
    const from = turn({ re, im }, 1);
    const to = { re: new Float64Array(size), im: new Float64Array(size) };
    for (let a = 0; a < size; a++) {
      for (let b = 0; b < size; b++) {
        to.re[a] += d[a * size + b] * from.re[b];
        to.im[a] += d[a * size + b] * from.im[b];
      }
    }
    return turn(to, -1);
  },
});

/** The mean over the ball of f(W) for a map as above: Clenshaw and Curtis's rule from pole to pole. */
export function meanOver(map, f) {
  let sum = 0;
  for (let i = 1; i < ROWS - 1; i++) {
    const weight = RULE[i];
    for (let j = 0; j < COLUMNS; j++) sum += weight * f(map[i * COLUMNS + j]);
  }
  return sum / (2 * COLUMNS);
}
const RULE = Array.from({ length: ROWS }, (_, i) => {
  const a = (Math.PI * i) / (ROWS - 1);
  let w = 0;
  for (let k = 1; k < ROWS - 1; k += 2) w += Math.sin(k * a) / k;
  return (4 * w * Math.sin(a)) / (ROWS - 1);
});

/** Draws such a map on a Globe, with its `rows` and `columns` if it has others than usual: one hue above zero, the opposite one below, brighter as |W| grows by `gain`, turned round the axis by `turn`. */
export function paint(ball, c, { map, rows = ROWS, columns = COLUMNS, theme, keep, key, gain = 1.1, turn = 0, hues }) {
  const { light, ground } = theme;
  const [plus, minus] = hues ?? [phaseColour(1, 0), phaseColour(-1, 0)];
  ball.skin(c, {
    theme, keep, own: true, most: 340, key,
    colour: (p, lit, d) => {
      const u = (Math.acos(Math.min(Math.max(p[2], -1), 1)) / Math.PI) * (rows - 1);
      const v = ((((Math.atan2(p[1], p[0]) - turn) / (2 * Math.PI)) % 1) + 1) % 1 * columns;
      const [i, j] = [Math.min(Math.floor(u), rows - 2), Math.floor(v) % columns];
      const [a, b] = [u - i, v - Math.floor(v)];
      const at = (r, s) => map[r * columns + (s % columns)];
      const value = (1 - a) * ((1 - b) * at(i, j) + b * at(i, j + 1)) + a * ((1 - b) * at(i + 1, j) + b * at(i + 1, j + 1));
      const glow = 1 - Math.exp(-gain * Math.abs(value));
      const hue = value > 0 ? plus : minus;
      const glass = light ? -(0.06 + 0.1 * (1 - lit) + 0.2 * (1 - d) ** 2) : 0.02 + 0.03 * lit + 0.1 * (1 - d) ** 2;
      return hue.map((q, k) => (ground[k] + glass) * (1 - glow) + (light ? 0.85 * q : q) * glow * (0.88 + 0.3 * lit));
    },
  });
}
