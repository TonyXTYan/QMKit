// The Wigner function of up to a hundred two-mode atoms on the Bloch sphere, by way of its multipoles, so that a new number of atoms costs milliseconds.
//
// A density matrix of a spin j is a sum of ranks k = 0 … 2j. Rank k is a spherical harmonic on the ball, and for the Wigner function each has the same weight:
//     W(θ, φ) = √(4π/(2j + 1)) Σ_kq ρ_kq Y_kq(θ, φ),   ρ_kq = tr(ρ T†_kq).
// demos/parts/phase-space.js gets the same picture from its kernel, which takes N³ sums for every row. The tests hold the two against each other.

/**
 * The part of T_kq on its one diagonal, for every rank k ≥ q: vectors v(i) = ⟨m|T_kq|m − q⟩ with m = j − i, i = 0 … 2j − q. On that diagonal the operator
 * ρ → Σ [J, [J, ρ]] is a real symmetric matrix with three diagonals, and rank k is what it multiplies by k(k + 1). Each vector is found from both ends, where it grows.
 */
function ranks(n, q) {
  const size = n + 1 - q;
  const j = n / 2;
  const up = (m) => Math.sqrt(Math.max(j * (j + 1) - m * (m - 1), 0)); // ⟨m − 1|J₋|m⟩
  const diagonal = Float64Array.from({ length: size }, (_, i) => 2 * j * (j + 1) - 2 * (j - i) * (j - i - q));
  const beside = Float64Array.from({ length: size }, (_, i) => up(j - i) * up(j - i - q)); // to the next one down
  const out = new Float64Array(size * size); // by rank, then along the diagonal
  const middle = size >> 1;
  for (let r = 0; r < size; r++) {
    const value = (q + r) * (q + r + 1);
    const v = out.subarray(r * size, (r + 1) * size);
    // Both ends start at 1 and run to the middle. How the rank goes over when the ball is turned upside down says how they are joined.
    v[0] = 1;
    for (let i = 0; i + 1 <= middle && i + 1 < size; i++) {
      v[i + 1] = ((diagonal[i] - value) * v[i] - (i ? beside[i - 1] * v[i - 1] : 0)) / beside[i];
      if (Math.abs(v[i + 1]) > 1e100) for (let a = 0; a <= i + 1; a++) v[a] *= 1e-100;
    }
    const sign = r % 2 ? -1 : 1;
    for (let i = middle + 1; i < size; i++) v[i] = sign * v[size - 1 - i];
    if (size % 2 === 0) v[middle] = sign * v[middle - 1];
    else if (sign < 0) v[middle] = 0;
    let norm = 0;
    for (let i = 0; i < size; i++) norm += v[i] * v[i];
    norm = 1 / Math.sqrt(norm);
    for (let i = 0; i < size; i++) v[i] *= norm;
  }
  return out;
}

/** How fine a picture shows the finest fringes that n atoms can have, cos(nφ), with four points to each. */
export const fineness = (n) => ({ rows: Math.max(65, 2 * n + 1), columns: Math.max(128, 4 * n) });

const kept = new Map();
/** The tables for n atoms. The last few are kept. */
export function ballOf(n) {
  const found = kept.get(n) ?? new Ball(n);
  kept.delete(n);
  kept.set(n, found);
  if (kept.size > 3) kept.delete(kept.keys().next().value);
  return found;
}

class Ball {
  constructor(n) {
    Object.assign(this, { n, ...fineness(n) });
    const { rows, columns } = this;
    this.ranks = Array.from({ length: n + 1 }, (_, q) => ranks(n, q));
    this.half = (rows + 1) >> 1; // the southern half follows from the northern one
    // √(4π/(2j + 1)) Y_kq(θ, 0) for the northern rows, by the recursion in k that keeps its digits.
    this.waves = Array.from({ length: n + 1 }, (_, q) => {
      const size = n + 1 - q;
      const table = new Float64Array(this.half * size);
      for (let i = 0; i < this.half; i++) {
        const theta = (Math.PI * i) / (rows - 1);
        const [c, s] = [Math.cos(theta), Math.sin(theta)];
        let start = 1 / Math.sqrt(n + 1);
        for (let a = 1; a <= q; a++) start *= -Math.sqrt((2 * a + 1) / (2 * a)) * s;
        let [before, now] = [0, start];
        for (let r = 0; r < size; r++) {
          table[i * size + r] = now;
          const k = q + r + 1;
          const a = Math.sqrt((4 * k * k - 1) / (k * k - q * q));
          const b = Math.sqrt(((k - 1) ** 2 - q * q) / (4 * (k - 1) ** 2 - 1));
          [before, now] = [now, a * (c * now - (r ? b * before : 0))];
        }
      }
      return table;
    });
    this.turns = Float64Array.from({ length: 2 * columns }, (_, i) => (i % 2 ? Math.sin : Math.cos)((2 * Math.PI * (i >> 1)) / columns));
  }
  /** W at `rows` angles from the top and `columns` round the axis, for a density matrix { re, im } from all left (top) to all right. Its mean over the ball is 1/(n + 1). */
  of({ re, im }) {
    const { n, rows, columns, half, turns } = this;
    const size = n + 1;
    const parts = []; // for each q that is there, the real and the imaginary part along the rows
    for (let q = 0; q <= n; q++) {
      const long = size - q;
      const [table, wave] = [this.ranks[q], this.waves[q]];
      let some = 0;
      for (let i = 0; i < long; i++) some += Math.abs(re[i * size + i + q]) + Math.abs(im[i * size + i + q]);
      if (some < 1e-9) continue;
      const [a, b] = [new Float64Array(long), new Float64Array(long)];
      for (let r = 0; r < long; r++) {
        let [u, v] = [0, 0];
        for (let i = 0, at = q; i < long; i++, at += size + 1) {
          const t = table[r * long + i];
          u += t * re[at];
          v += t * im[at];
        }
        a[r] = u;
        b[r] = v;
      }
      const line = new Float64Array(2 * rows);
      for (let i = 0; i < half; i++) {
        let [u0, v0, u1, v1] = [0, 0, 0, 0]; // even and odd ranks, which the southern half has with the other sign
        for (let r = 0; r < long; r++) {
          const w = wave[i * long + r];
          if (r % 2) {
            u1 += w * a[r];
            v1 += w * b[r];
          } else {
            u0 += w * a[r];
            v0 += w * b[r];
          }
        }
        const o = rows - 1 - i;
        line[2 * i] = u0 + u1;
        line[2 * i + 1] = v0 + v1;
        line[2 * o] = u0 - u1;
        line[2 * o + 1] = v0 - v1;
      }
      parts.push([q, line]);
    }
    const out = new Float32Array(rows * columns);
    const row = new Float64Array(columns);
    for (let i = 0; i < rows; i++) {
      row.fill(0);
      for (const [q, line] of parts) {
        const [u, v] = [line[2 * i], line[2 * i + 1]];
        if (!q) {
          for (let c = 0; c < columns; c++) row[c] += u;
          continue;
        }
        if (Math.abs(u) + Math.abs(v) < 1e-7) continue;
        const sign = q % 2 ? -2 : 2;
        for (let c = 0, at = 0; c < columns; c++) {
          row[c] += sign * (u * turns[2 * at] - v * turns[2 * at + 1]);
          at += q;
          if (at >= columns) at -= columns;
        }
      }
      out.set(row, i * columns);
    }
    return out;
  }
}
