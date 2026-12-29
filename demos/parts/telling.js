// How much the next pulse tells about the atoms, in bits, and which pulse tells the most.
//
// Before a reading the split m has the chances P(m), and after a reading q the chances P(m|q). What is missing to know m is the entropy H = −Σ P log₂ P, and a pulse takes
//     I = H(m) − ⟨H(m|q)⟩ = h(q) − Σ P(m) h(q|m)
// off it on average. h(q|m) is the light's own noise, so the pulse that tells the most is the one whose readings are spread the furthest beyond that noise. For Gaussian
// shapes I = −½ log₂(1 − r²), with r the correlation of a reading with m. docs/measurement.md derives this and what follows from it for a run of pulses.

const { PI, abs, ceil, floor, log2, max, min, sin } = Math;
const ROWS = 720; // turns of the light that are worked out
const STEP = 0.1; // of a reading
const FAINT = 1e-7;
/**
 * Of all pulses that tell at least this share of the most, the weakest is taken. The most telling one often folds the phase over, which leaves the atoms in several places, and then
 * no single estimate says where they are. It would save half a pulse or so in a run that takes four or five.
 */
export const ENOUGH = 0.85;

export class Telling {
  constructor(light) {
    this.light = light;
    this.half = ceil((light.radius + 6 * light.soft) / STEP);
    this.long = 2 * this.half + 1;
    this.rows = [];
    this.own = [];
  }
  /** The distribution of x once the light has turned by step i of a whole turn, and its entropy. */
  #row(i) {
    if (this.rows[i]) return this.rows[i];
    const wave = this.light.wave((2 * PI * i) / ROWS);
    const v = [0, 0];
    const row = Float64Array.from({ length: this.long }, (_, k) => {
      wave((k - this.half) * STEP, v);
      return v[0] ** 2 + v[1] ** 2;
    });
    this.own[i] = entropy(row);
    return (this.rows[i] = row);
  }
  /** I in bits for chances P(m), from m = j down to −j, a strength φ, and a detector at the angle ϑ in radians. */
  bits(P, { phase, angle, push = false }) {
    const j = (P.length - 1) / 2;
    if (push) return this.#pushed(P, phase * sin(angle), angle);
    const weight = new Map();
    P.forEach((w, i) => {
      if (w < FAINT) return;
      const at = (((phase * (j - i) - angle) / (2 * PI)) % 1 + 1) * ROWS;
      const [k, part] = [floor(at), at - floor(at)];
      for (const [row, share] of [[k % ROWS, 1 - part], [(k + 1) % ROWS, part]]) weight.set(row, (weight.get(row) ?? 0) + w * share);
    });
    const out = new Float64Array(this.long);
    let own = 0;
    for (const [k, w] of weight) {
      const row = this.#row(k);
      for (let q = 0; q < out.length; q++) out[q] += w * row[q];
      own += w * this.own[k];
    }
    return max(entropy(out) - own, 0);
  }
  #pushed(P, by, angle) {
    const j = (P.length - 1) / 2;
    const row = this.#row((round_(-angle) + ROWS) % ROWS);
    const more = ceil((abs(by) * j) / STEP) + 1;
    const out = new Float64Array(this.long + 2 * more);
    P.forEach((w, i) => {
      if (w < FAINT) return;
      const at = more + (by * (j - i)) / STEP;
      const [k, part] = [floor(at), at - floor(at)];
      for (let q = 0; q < row.length; q++) {
        out[k + q] += w * (1 - part) * row[q];
        out[k + q + 1] += w * part * row[q];
      }
    });
    return max(entropy(out) - this.own[(round_(-angle) + ROWS) % ROWS], 0);
  }
  /** The strength up to `top` and the angle that tell the most, or nearly the most. Null where no pulse of this light tells anything. */
  best(P, { top, push = false }) {
    if (push) return { phase: top, angle: 90, bits: this.bits(P, { phase: top, angle: PI / 2, push }) }; // a push does not fold over: the stronger the better
    const strengths = Array.from({ length: 48 }, (_, i) => top * (0.004 / top) ** (1 - i / 47));
    const tried = strengths.map((phase) => {
      let most = { bits: -1 };
      for (let angle = 0; angle < 180; angle += 15) {
        const bits = this.bits(P, { phase, angle: (angle * PI) / 180 });
        if (bits > most.bits) most = { phase, angle, bits };
      }
      return most;
    });
    const most = max(...tried.map(({ bits }) => bits));
    if (most < 1e-9) return null;
    let found = tried.find(({ bits }) => bits >= ENOUGH * most);
    found = { ...found, phase: min(+found.phase.toPrecision(3), top) };
    for (const off of [-10, -5, 0, 5, 10]) {
      const angle = (found.angle + off + 180) % 180;
      const bits = this.bits(P, { phase: found.phase, angle: (angle * PI) / 180 });
      if (bits > found.bits) found = { ...found, angle, bits };
    }
    return found;
  }
}
const round_ = (angle) => Math.round((angle * ROWS) / (2 * PI));
/** −∫ p log₂ p dq for a density on the grid. */
function entropy(p) {
  let [sum, all] = [0, 0];
  for (const v of p) {
    all += v;
    if (v > 1e-300) sum -= v * log2(v);
  }
  return sum / all + log2(all * STEP);
}
/** The entropy of chances, in bits: how much is missing to know which one it is. */
export const missing = (P) => P.reduce((sum, v) => (v > 1e-300 ? sum - v * log2(v) : sum), 0);
/** The same information from a table of P(m, q) with a row of `long` readings for each m, whatever the light and the detector are. */
export function told(both, long) {
  const size = both.length / long;
  const q = new Float64Array(long);
  const m = new Float64Array(size);
  let all = 0;
  for (let a = 0; a < size; a++) for (let i = 0; i < long; i++) {
    const w = both[a * long + i];
    q[i] += w;
    m[a] += w;
    all += w;
  }
  let sum = 0;
  for (let a = 0; a < size; a++) for (let i = 0; i < long; i++) {
    const w = both[a * long + i];
    if (w > 1e-30) sum += w * log2((w * all) / (m[a] * q[i]));
  }
  return max(sum / all, 0);
}
/** The most that one pulse of coherent light can tell: a mean reading never leaves ±√2 α, so its variance stays below 2α² against a noise of ½. */
export const ceiling = (alpha) => 0.5 * log2(1 + 4 * alpha ** 2);
