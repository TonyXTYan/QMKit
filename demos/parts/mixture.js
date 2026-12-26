// Two gases in one trap at absolute zero that push or pull each other: fermions of one spin state, and beside them a condensate, or fermions in another spin state.
// Every place is taken as a gas of its own (the local density approximation), with the energy per volume
//     (3/5)·A·n₁^{5/3} + ½·U₂₂·n₂² + U₁₂·n₁·n₂      or      (3/5)·A·(n₁^{5/3} + n₂^{5/3}) + U₁₂·n₁·n₂,
// where A = ħ²(6π²)^{2/3}/2m, U₂₂ = 4πħ²a₂₂/m₂ and U₁₂ = 2πħ²a₁₂/μ. That is Mølmer's theory (Physical Review Letters 80, 1804, 1998). Both kinds feel the
// same potential, as in a magnetic trap that holds their spins stretched, or for isotopes in light far from resonance. docs/fermi-sea.md has the units and proofs.
//
// Units: the fermions' Fermi energy E, were they alone; their Fermi radius; and the density n° in the middle at which their Fermi energy is E. So a local Fermi
// momentum is k, a density of fermions k³, and what is left is b = U₂₂n°/E and c = U₁₂n°/E, the strengths of the two forces.

const FINE = 125; // shells for each radius of the larger gas
const BEYOND = 1.6; // of these radii, as far as the shells go: further out than either gas is ever pushed

/** The k from 0 to `top` for which k² − (2/3)k³/top is q: the way up of a cubic that turns at `top`, by a formula. Null where the cubic does not reach q. */
export function climb(q, top) {
  const share = (3 * q) / top ** 2;
  if (!(share <= 1)) return null;
  if (share <= 0) return 0;
  if (share > 0.01) return top * (0.5 - Math.sin(Math.asin(1 - 2 * share) / 3));
  let k = Math.sqrt(q); // where the formula would take a small number for the difference of two large ones
  for (let i = 0; i < 5; i++) k -= (k * k - ((2 / 3) * k ** 3) / top - q) / (2 * k - (2 * k * k) / top);
  return k;
}

/** Below which local Fermi momentum fermions and a condensate mix, after Viverit, Pethick and Smith (Physical Review A 61, 053605, 2000). */
export const mixes = (b, c) => (2 * b) / (3 * c * c);
/** Below which two spin states of equal density do. */
export const spinsMix = (c) => 2 / (3 * Math.abs(c));

/**
 * The densities of fermions and condensate where the one has the room `f` left below its chemical potential and the other the room `s`, `[k, n₂]`: the state of
 * least pressure from outside. Null where there is none, since they pull each other together without end.
 */
export function withBosons(f, s, b, c) {
  const top = mixes(b, c);
  let best = null;
  const offer = (k, n) => {
    const w = 0.6 * k ** 5 - f * k ** 3 - (n > 0 ? (b * n * n) / 2 : 0); // the grand potential, with the condensate at its best
    if (!best || w < best[2]) best = [k, n, w];
  };
  const k = c === 0 ? Math.sqrt(Math.max(f, 0)) : climb(f - (c * s) / b, top);
  if (k !== null && s - c * k ** 3 > 0) offer(k, (s - c * k ** 3) / b);
  const alone = Math.sqrt(Math.max(f, 0));
  if (s - c * alone ** 3 <= 0) offer(alone, 0);
  return best;
}

/** Where a rising function `g`, which gives `[value, slope]`, is 0 between lo and hi: Newton's steps, and a halving wherever one would leave what is still in question. */
function root(g, lo, hi) {
  let x = (lo + hi) / 2;
  for (let i = 0; i < 80; i++) {
    const [v, slope] = g(x);
    if (v < 0) lo = x;
    else hi = x;
    let to = x - v / slope;
    if (!(to >= lo && to <= hi)) to = (lo + hi) / 2;
    if (Math.abs(to - x) <= 1e-15 * (hi + 1e-3) || v === 0) return to;
    x = to;
  }
  return x;
}

/** The same for two spin states, `[k₁, n₂]`. */
export function withSpins(f, s, c) {
  const other = (k) => Math.sqrt(Math.max(f - c * k ** 3, 0)); // the first kind's momentum beside the second kind's
  let [lo, hi] = [0, Math.sqrt(Math.max(s, 0))];
  if (c < 0) {
    // The pull lets in more than there would be alone, up to where the two can no longer be still.
    [lo, hi] = [hi, root((k) => {
      const q = other(k);
      return [2.25 * c * c * k * q - 1, 2.25 * c * c * (q + (q > 0 ? (-1.5 * c * k ** 3) / q : 0))];
    }, 0, 2 / (3 * -c) + 1)];
    hi = Math.max(hi, lo);
    if (hi * hi + c * other(hi) ** 3 < s) return null;
  }
  if (lo * lo + c * other(lo) ** 3 >= s) return [other(lo), lo ** 3];
  const k = root((x) => {
    const q = other(x);
    return [x * x + c * q ** 3 - s, 2 * x - 4.5 * c * c * x * x * q];
  }, lo, hi);
  return [other(k), k ** 3];
}

/** What a gas of fermions alone holds in these units: ∫ (1 − r²)^{3/2} 4πr² dr. */
export const ALONE = Math.PI ** 2 / 8;
const ENOUGH = 1e-6; // how well the numbers of atoms have to come out

/** The gas at the chemical potentials `f` and `s`: densities at the places that `space` has, how much each kind holds, and the radii `jumps` at which one of them jumps. */
function lay(f, s, { local, h, shells }) {
  const [first, second, jumps] = [new Float64Array(shells + 1), new Float64Array(shells + 1), []];
  const at = (r) => {
    const here = local(f - r * r, s - r * r);
    return here && [here[0] ** 3, here[1]];
  };
  const kind = ([x, y]) => (x > 0 ? 1 : 0) + (y > 0 ? 2 : 0);
  const held = [0, 0];
  const add = (r0, n0, r1, n1) => {
    for (const i of [0, 1]) held[i] += 2 * Math.PI * (r1 - r0) * (n0[i] * r0 * r0 + n1[i] * r1 * r1);
  };
  let last = null;
  for (let i = 0; i <= shells; i++) {
    const r = i * h;
    const now = at(r);
    if (!now) return null;
    [first[i], second[i]] = now;
    if (last && kind(last) !== kind(now)) {
      let [lo, hi, before, after] = [r - h, r, last, now];
      for (let k = 0; k < 30; k++) {
        const mid = (lo + hi) / 2;
        const here = at(mid);
        if (!here) return null;
        if (kind(here) === kind(before)) [lo, before] = [mid, here];
        else [hi, after] = [mid, here];
      }
      add(r - h, last, lo, before);
      add(hi, after, r, now);
      if (Math.abs(before[0] - after[0]) + Math.abs(before[1] - after[1]) > 1e-3) jumps.push(hi);
    } else if (last) add(r - h, last, r, now);
    last = now;
  }
  return { first, second, held, jumps, mu: [f, s] };
}

/** Newton's method for the two chemical potentials at which the kinds hold what they should, from a start. Null if it finds none. */
function settle(want, space, start) {
  const off = (it) => Math.max(...want.map((n, i) => Math.abs(it.held[i] / n - 1)));
  let it = lay(...start, space);
  for (let round = 0; it && round < 30; round++) {
    if (off(it) < ENOUGH) return it;
    const d = it.mu.map((v) => 1e-5 * Math.max(Math.abs(v), 0.1));
    const [x, y] = [lay(it.mu[0] - d[0], it.mu[1], space), lay(it.mu[0], it.mu[1] - d[1], space)];
    if (!x || !y) return null;
    const [p, q, r, s] = [(it.held[0] - x.held[0]) / d[0], (it.held[0] - y.held[0]) / d[1], (it.held[1] - x.held[1]) / d[0], (it.held[1] - y.held[1]) / d[1]];
    const [u, v] = want.map((n, i) => n - it.held[i]);
    const step = [(s * u - q * v) / (p * s - q * r), (p * v - r * u) / (p * s - q * r)];
    if (!step.every(Number.isFinite)) return null;
    let next = null;
    for (let share = Math.min(1, 0.4 / Math.max(...step.map(Math.abs))); share > 1e-3; share /= 2) {
      next = lay(it.mu[0] + share * step[0], it.mu[1] + share * step[1], space);
      if (next && off(next) < off(it)) break;
      next = null;
    }
    if (!next) return null;
    it = next;
  }
  return it && off(it) < 1e-3 ? it : null;
}

/**
 * The two gases in the trap: `ratio` atoms of the second kind for each of the first, and the forces `b` (null for a second spin state) and `c`. Gives the places
 * `r`, the densities `first` and `second` there, the radii `jumps` where one of them jumps, and the chemical potentials `mu`. If there is no such state, `why` is
 * "collapse" where the two pull each other together, or "strong" where two spin states push as hard as Stoner's limit, k·a = π/2 at the densest place, and `most` is
 * the force up to which there was one.
 *
 * The force is switched on bit by bit, from two gases that do not feel each other or from `from`, another one's `{ c, mu }`, so that a gas is followed for as long as it
 * lasts.
 */
export function trapped({ ratio, b = null, c, from = null }) {
  const want = [ALONE, ALONE * ratio];
  const local = (at) => (b === null ? (f, s) => withSpins(f, s, at) : (f, s) => withBosons(f, s, b, at));
  const alone = b === null ? Math.cbrt(ratio) : ((15 * b * want[1]) / (8 * Math.PI)) ** 0.4; // the second kind's chemical potential by itself
  const widest = Math.sqrt(Math.max(1, alone));
  const shells = Math.min(Math.round(BEYOND * FINE * Math.sqrt(widest)), 600);
  const h = (BEYOND * widest) / shells;
  const near = from && Math.sign(from.c) === Math.sign(c) && Math.abs(from.c) <= Math.abs(c) ? from : { c: 0, mu: [1, alone] };
  let [on, mu, it, step] = [near.c, near.mu, null, c - near.c];
  for (let tries = 0; tries < 200; tries++) {
    const to = Math.abs(c - on) <= Math.abs(step) ? c : on + step;
    const found = settle(want, { local: local(to), h, shells }, mu);
    // Stoner's limit at the densest place, `spins_iff` in Lean: from there on two spin states of one density part, and this theory has long stopped being right.
    const strong = b === null && to > 0 && found !== null && Math.max(...[found.first, found.second].map((v) => v.reduce((m, x) => Math.max(m, x), 0))) >= spinsMix(to) ** 3;
    const now = strong ? null : found;
    if (now) {
      [on, mu, it] = [to, now.mu, now];
      if (on === c) return { r: Float64Array.from({ length: shells + 1 }, (_, i) => i * h), first: it.first, second: it.second, jumps: it.jumps, mu, c };
      step *= 1.5;
    } else {
      step /= 2;
      if (Math.abs(step) < 1e-3 * Math.abs(c)) break;
    }
  }
  return { why: c < 0 ? "collapse" : "strong", most: on };
}

/** A density on shells at any distance from the middle, on the straight line between two shells: `density(x)`. */
export function between({ r }, density) {
  return (x) => {
    const i = x / r[1];
    const j = Math.floor(i);
    return j >= r.length - 1 ? 0 : density[j] + (i - j) * (density[j + 1] - density[j]);
  };
}
/** Atoms in line with the camera at the distance `p` from the middle: `column(p)`. */
export function through({ r }, density) {
  const at = between({ r }, density);
  return (p) => {
    const far = r.at(-1);
    if (p >= far) return 0;
    const end = Math.sqrt(far * far - p * p);
    const n = 90;
    let sum = 0;
    for (let i = 0; i < n; i++) sum += at(Math.hypot(p, ((i + 0.5) / n) * end));
    return (2 * sum * end) / n;
  };
}
