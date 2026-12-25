// A particle meets a wall that stands still, and its wave is added up diagram by diagram: n meetings with the wall, for n = 0, 1, 2 … Lengths are in units of
// ħ/mc, momenta in mc, energies in mc². docs/field-tunnelling.md derives this. After Zielinski, Simenel and McGlynn (2024) for spin 0, and Fleming and Simenel (2026)
// for spin ½.
//
// The wave is a(z) e^{ipz} + b(z) e^{−ipz}, with a = 1 far to the left and b = 0 far to the right. A wall is a list of thin slices, slice j at z_j with the strength g_j.
// One more meeting turns (a, b) into
//     Δa(z) = −(i/p) Σ_{z_j < z} g_j [A a_j + B e^{−2ipz_j} b_j],     Δb(z) = −(i/p) Σ_{z_j > z} g_j [B e^{2ipz_j} a_j + A b_j],
// where a slice counts by half at its own place. For spin 0 the wall adds U to m², g = U dz and A = B = 1/2. For spin 1/2 it adds V to the energy, g = V dz, A = E, B = m.

const { cos, exp, hypot, max, min, sin, sqrt } = Math;

const NEAT = 2 * sqrt(Math.log(2)); // a Gaussian is as wide as its width at half its height
/** The slices of a wall. `strength` is for thin walls, the integral of U; `height` is how far the top lies above a particle at rest, in energy. */
export function slices({ wall, spin = "zero", strength, height, width, gap }, cells = 240) {
  if (wall === "thin") return { z: [0], g: [strength], ends: [0, 0] };
  if (wall === "two") return { z: [-gap / 2, gap / 2], g: [strength / 2, strength / 2], ends: [-gap / 2, gap / 2] };
  const top = topOf({ spin, height });
  const reach = wall === "block" ? width / 2 : 2 * width; // where a Gaussian is 10^−5 of its height
  const dz = (2 * reach) / cells;
  const z = Array.from({ length: cells }, (_, i) => -reach + (i + 0.5) * dz);
  return { z, g: z.map((x) => top * dz * (wall === "block" ? 1 : exp(-(((NEAT * x) / width) ** 2)))), ends: [-reach, reach] };
}
/** The height of a wall as the equation has it: added to m² for spin 0, and to the energy for spin ½. Either way a particle needs the energy m + height to pass over it. */
export const topOf = ({ spin, height }) => (spin === "half" ? height : (1 + height) ** 2 - 1);
/** The momentum above which a classical particle passes over the wall. */
export const over = (height) => sqrt((1 + height) ** 2 - 1);

const kind = (spin, p) => (spin === "half" ? [hypot(1, p), 1] : [0.5, 0.5]);

/**
 * The amplitudes that every number of meetings adds, up to `most`: `T` and `R`, each a list of [re, im], and what the wave is after n meetings at every slice, `a` and `b`,
 * if `waves` is set. T[0] = 1 is the particle that met nothing.
 */
export function series({ z, g }, p, { spin = "zero", most = 24, waves = false } = {}) {
  const [A, B] = kind(spin, p);
  const n = z.length;
  const c = z.map((x) => cos(2 * p * x));
  const s = z.map((x) => sin(2 * p * x));
  const [T, R] = [[[1, 0]], [[0, 0]]];
  let [ar, ai, br, bi] = [new Float64Array(n).fill(1), new Float64Array(n), new Float64Array(n), new Float64Array(n)];
  const all = waves ? { a: [[ar.slice(), ai.slice()]], b: [[br.slice(), bi.slice()]] } : {};
  const [fr, fi, hr, hi] = Array.from({ length: 4 }, () => new Float64Array(n));
  for (let k = 1; k <= most; k++) {
    for (let j = 0; j < n; j++) { // −(i/p) g (…)
      const w = g[j] / p;
      const ur = A * ar[j] + B * (c[j] * br[j] + s[j] * bi[j]);
      const ui = A * ai[j] + B * (c[j] * bi[j] - s[j] * br[j]);
      const vr = B * (c[j] * ar[j] - s[j] * ai[j]) + A * br[j];
      const vi = B * (c[j] * ai[j] + s[j] * ar[j]) + A * bi[j];
      [fr[j], fi[j], hr[j], hi[j]] = [w * ui, -w * ur, w * vi, -w * vr];
    }
    [ar, ai, br, bi] = Array.from({ length: 4 }, () => new Float64Array(n));
    let [x, y] = [0, 0];
    for (let j = 0; j < n; j++) {
      [ar[j], ai[j]] = [x + fr[j] / 2, y + fi[j] / 2];
      x += fr[j];
      y += fi[j];
    }
    T.push([x, y]);
    [x, y] = [0, 0];
    for (let j = n - 1; j >= 0; j--) {
      [br[j], bi[j]] = [x + hr[j] / 2, y + hi[j] / 2];
      x += hr[j];
      y += hi[j];
    }
    R.push([x, y]);
    if (waves) {
      const add = (list, re, im) => list.push([re.map((v, j) => v + list[k - 1][0][j]), im.map((v, j) => v + list[k - 1][1][j])]);
      add(all.a, ar, ai);
      add(all.b, br, bi);
    }
  }
  return { T, R, ...all };
}

/** All diagrams at once: the wave that solves the equation the series was made from, whether or not the series converges. `T`, `R`, and `a`, `b` at every slice. */
export function exact({ z, g }, p, { spin = "zero", waves = false } = {}) {
  const [A, B] = kind(spin, p);
  let [ar, ai, br, bi] = [1, 0, 0, 0]; // to the right of the wall, and so far with T = 1
  const n = z.length;
  const [a, b] = [0, 0].map(() => [new Float64Array(n), new Float64Array(n)]);
  for (let j = n - 1; j >= 0; j--) {
    // (1 + cA) a' + cBē b' = (1 − cA) a − cBē b and −cBe a' + (1 − cA) b' = cBe a + (1 + cA) b, with c = −ig/2p and e = e^{2ipz}. The determinant is 1 − c²(A² − B²).
    const h = -g[j] / (2 * p);
    const [cs, sn] = [cos(2 * p * z[j]), sin(2 * p * z[j])];
    const d = 1 + h * h * (A * A - B * B);
    const u = [ar + h * A * ai + h * B * (cs * bi - sn * br), ai - h * A * ar - h * B * (cs * br + sn * bi)];
    const v = [br - h * A * bi - h * B * (cs * ai + sn * ar), bi + h * A * br + h * B * (cs * ar - sn * ai)];
    // the inverse of [[1 + ihA, ihBē], [−ihBe, 1 − ihA]] is [[1 − ihA, −ihBē], [ihBe, 1 + ihA]] / d
    const x = [u[0] + h * A * u[1] + h * B * (cs * v[1] - sn * v[0]), u[1] - h * A * u[0] - h * B * (cs * v[0] + sn * v[1])].map((q) => q / d);
    const y = [v[0] - h * A * v[1] - h * B * (cs * u[1] + sn * u[0]), v[1] + h * A * v[0] + h * B * (cs * u[0] - sn * u[1])].map((q) => q / d);
    if (waves) [a[0][j], a[1][j], b[0][j], b[1][j]] = [(ar + x[0]) / 2, (ai + x[1]) / 2, (br + y[0]) / 2, (bi + y[1]) / 2];
    [ar, ai, br, bi] = [...x, ...y];
  }
  const size = ar * ar + ai * ai;
  const T = [ar / size, -ai / size];
  const by = ([re, im]) => {
    for (let j = 0; j < re.length; j++) [re[j], im[j]] = [re[j] * T[0] - im[j] * T[1], re[j] * T[1] + im[j] * T[0]];
    return [re, im];
  };
  return { T, R: [br * T[0] - bi * T[1], br * T[1] + bi * T[0]], ...(waves ? { a: by(a), b: by(b) } : {}) };
}

/** How much each further meeting multiplies the wave by, in the long run: the series converges if this is below 1. */
export function growth({ z, g }, p, { spin = "zero", rounds = 60 } = {}) {
  if (z.length === 1) return (g[0] * (kind(spin, p)[0] + kind(spin, p)[1])) / (2 * p);
  if (z.length === 2 && spin === "zero") { // two geometric series, one for waves that are alike at both walls and one for those that are opposite
    const d = p * (z[1] - z[0]);
    return (g[0] / (2 * p)) * max(hypot(1 + cos(d), sin(d)), hypot(1 - cos(d), sin(d)));
  }
  const [A, B] = kind(spin, p);
  const n = z.length;
  const [c, s] = [z.map((x) => cos(2 * p * x)), z.map((x) => sin(2 * p * x))];
  let [ar, ai, br, bi] = [new Float64Array(n).fill(1), new Float64Array(n), new Float64Array(n), new Float64Array(n)];
  const [fr, fi, hr, hi] = Array.from({ length: 4 }, () => new Float64Array(n));
  let log = 0;
  const from = rounds >> 1;
  for (let k = 0; k < rounds; k++) {
    let size = 0;
    for (let j = 0; j < n; j++) {
      const w = g[j] / p;
      const ur = A * ar[j] + B * (c[j] * br[j] + s[j] * bi[j]);
      const ui = A * ai[j] + B * (c[j] * bi[j] - s[j] * br[j]);
      const vr = B * (c[j] * ar[j] - s[j] * ai[j]) + A * br[j];
      const vi = B * (c[j] * ai[j] + s[j] * ar[j]) + A * bi[j];
      fr[j] = w * ui;
      fi[j] = -w * ur;
      hr[j] = w * vi;
      hi[j] = -w * vr;
      size += fr[j] ** 2 + fi[j] ** 2 + hr[j] ** 2 + hi[j] ** 2;
    }
    size = sqrt(size) || 1e-300;
    if (k > from) log += Math.log(size);
    let [x, y] = [0, 0];
    for (let j = 0; j < n; j++) {
      ar[j] = (x + fr[j] / 2) / size;
      ai[j] = (y + fi[j] / 2) / size;
      x += fr[j];
      y += fi[j];
    }
    [x, y] = [0, 0];
    for (let j = n - 1; j >= 0; j--) {
      br[j] = (x + hr[j] / 2) / size;
      bi[j] = (y + hi[j] / 2) / size;
      x += hr[j];
      y += hi[j];
    }
  }
  return exp(log / (rounds - 1 - from));
}

/** The largest momentum at which the series still fails, or 0. */
export function edge(params, { from = 0.02, to = 12 } = {}) {
  const wall = slices(params, 120);
  const fails = (p) => growth(wall, p, { spin: params.spin, rounds: 200 }) > 1;
  let [lo, hi] = [from, to];
  const steps = 60;
  for (let i = steps; i >= 0; i--) {
    const p = from * (to / from) ** (i / steps);
    if (fails(p)) {
      lo = p;
      break;
    }
    hi = p;
    if (i === 0) return 0;
  }
  for (let i = 0; i < 24; i++) {
    const mid = (lo + hi) / 2;
    if (fails(mid)) lo = mid;
    else hi = mid;
  }
  return (lo + hi) / 2;
}

/**
 * What the first terms already say about the whole, whether or not their sum converges: Wynn's epsilon algorithm, which is a Padé approximant in the wall's strength. For a
 * geometric series, a thin wall, it is exact from the third partial sum on.
 */
export function continued(sums) {
  if (sums.length < 3) return null;
  let [last, now] = [sums.map(() => [0, 0]).concat([[0, 0]]), sums.map((v) => [...v])];
  let best = null;
  for (let column = 1; now.length > 1; column++) {
    const next = [];
    for (let i = 0; i + 1 < now.length; i++) {
      const [x, y] = [now[i + 1][0] - now[i][0], now[i + 1][1] - now[i][1]];
      const size = x * x + y * y;
      if (!(size > 1e-26 * (1e-12 + now[i][0] ** 2 + now[i][1] ** 2))) return column % 2 ? now[i + 1] : best ?? sums.at(-1); // nothing left to improve
      next.push([last[i + 1][0] + x / size, last[i + 1][1] - y / size]);
    }
    [last, now] = [now, next];
    if (column % 2 === 0) best = now.at(-1);
  }
  return best;
}

/** The partial sums of a list of terms. */
export function sums(terms) {
  let [x, y] = [0, 0];
  return terms.map(([re, im]) => [x += re, y += im]);
}
export const size2 = ([x, y]) => x * x + y * y;

/** The density of a wave (a, b) at z: |a e^{ipz} + b e^{−ipz}|² for spin 0, and ψ†ψ for spin ½, which is 1 for the arriving wave. */
export function density([ar, ai], [br, bi], p, z, spin) {
  const mix = spin === "half" ? 1 / hypot(1, p) : 1;
  const [c, s] = [cos(2 * p * z), sin(2 * p * z)];
  return ar * ar + ai * ai + br * br + bi * bi + 2 * mix * ((ar * br + ai * bi) * c - (ai * br - ar * bi) * s);
}
/** a and b at any place, from their values at the slices: outside the wall they stay as they are at its edge. */
export function reader({ z }) {
  const n = z.length;
  const step = n > 2 ? z[1] - z[0] : 0;
  return ([ar, ai], [br, bi], T, R) => (x) => {
    if (x <= (step ? z[0] - step / 2 : z[0])) return [[1, 0], R];
    if (x >= (step ? z[n - 1] + step / 2 : z[n - 1])) return [T, [0, 0]];
    if (step) {
      const at = min(max((x - z[0]) / step, 0), n - 1);
      const [i, f] = [min(Math.floor(at), n - 2), at - min(Math.floor(at), n - 2)];
      const mix = (v) => v[i] * (1 - f) + v[i + 1] * f;
      return [[mix(ar), mix(ai)], [mix(br), mix(bi)]];
    }
    return [[2 * ar[0] - 1, 2 * ai[0]], [2 * br[1], 2 * bi[1]]]; // between two thin walls: a slice's own value is halfway between its two sides
  };
}
