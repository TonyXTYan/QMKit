// A few atoms in a trap along a line, whose levels lie one ħω apart: which levels they are in at a temperature, for bosons and for fermions, exactly and with
// the number of atoms fixed. The two have one and the same law. Put N fermions in a row from the lowest level up, and the first cannot be below 0, the second not
// below 1, and so on. Take that staircase away, and any filling is left that N bosons can have. So one draw serves both, and docs/fermi-sea.md proves it.

/**
 * How many quanta each of n atoms has above its step of the staircase, the most first. `luck` is a number from 0 to 1 for each atom, and q = e^{−ħω/kT}. The
 * number of steps down that are k atoms long is drawn by itself, with the chance (1 − qᵏ)·q^{kc} for c of them, so nothing is tried and thrown away.
 */
export function above(luck, q) {
  const n = luck.length;
  const out = new Array(n).fill(0);
  let sum = 0;
  for (let k = n; k >= 1; k--) {
    if (q > 0) sum += Math.floor(Math.log(1 - luck[k - 1]) / (k * Math.log(q)));
    out[k - 1] = sum;
  }
  return out;
}
/** The levels that bosons and fermions are in, from the top down. */
export const bosons = (quanta) => quanta;
export const fermions = (quanta) => quanta.map((m, i) => m + quanta.length - 1 - i);

/** The mean number of atoms in each of the first `levels` levels, `{ bosons, fermions }`. */
export function means(n, q, levels) {
  const out = { bosons: new Float64Array(levels), fermions: new Float64Array(levels) };
  // The chances of what the k-th atom from the top has: a sum of the independent draws for k, k + 1, …, n.
  const chance = new Float64Array(levels);
  chance[0] = 1;
  for (let k = n; k >= 1; k--) {
    const p = q ** k;
    chance[0] *= 1 - p;
    for (let r = 1; r < levels; r++) chance[r] = (1 - p) * chance[r] + p * chance[r - 1];
    for (let r = 0; r < levels; r++) {
      out.bosons[r] += chance[r];
      if (r + n - k < levels) out.fermions[r + n - k] += chance[r];
    }
  }
  return out;
}
/** The mean energy above the lowest that n atoms can have, in ħω. It is the same for both. */
export const heat = (n, q) => Array.from({ length: n }, (_, i) => ((i + 1) * q ** (i + 1)) / (1 - q ** (i + 1))).reduce((a, b) => a + b, 0);
