// The states of a particle between hard walls, high up as well as low down, for a box that is the same left to right and upside down.
//
// In a flat box a state is a sum of plane waves that all have its own wavenumber k, so only the wall has to be got right: a few waves for every
// wavelength along it, and no grid. The waves that vanish on the wall are found for a whole window of k at once, by Vergini and Saraceno's
// scaling method (Physical Review E 52, 2204, 1995). It rests on this: a state blown up by a hair is still a solution, one of slightly smaller k,
// and is zero on a wall blown up by the same hair. So what a sum has on the wall, F, grows as the square of how far k is from the state's own, and
// dF/dk over F says how far that is.
//
// The symmetry sorts the states into four classes, even or odd each way, so a quarter of the box is enough, with cosines or sines each way.

import { qm } from "../kit/qm.js";

const { PI, abs, ceil, cos, max, min, sin, sqrt } = Math;
const WINDOW = 0.4; // how wide a window of k is, times the box's reach: the error grows as the cube of the way to its edge
const LOOSE = 0.05; // what a state may have on the wall, against its usual size inside. A true one has less than a hundredth
const KEEP = 1e-13; // of the largest eigenvalue of F: below that a sum of waves is next to nothing everywhere, and says nothing
export const CLASSES = [["even", "even"], ["even", "odd"], ["odd", "even"], ["odd", "odd"]]; // left to right, and upside down

/** Places and weights of the Gauss-Legendre rule of `n` points on 0 to 1. */
export function gauss(n) {
  return Array.from({ length: n }, (_, i) => {
    let x = cos((PI * (i + 0.75)) / (n + 0.5));
    let slope = 1;
    for (let turn = 0; turn < 8; turn++) {
      let [p, before] = [1, 0];
      for (let j = 1; j <= n; j++) [p, before] = [((2 * j - 1) * x * p - (j - 1) * before) / j, p];
      slope = (n * (x * p - before)) / (x * x - 1);
      x -= p / slope;
    }
    return [(1 - x) / 2, 1 / ((1 - x * x) * slope * slope)];
  });
}

/** cos or sin of k·s for a wave that is even or odd, and its slope along s. */
const wave = (parity, u) => (parity === "even" ? cos(u) : sin(u));
const slope = (parity, u) => (parity === "even" ? -sin(u) : cos(u));

/**
 * One class of states with k from `k - half` to `k + half`. `wall(n)` gives points on the quarter's outer wall as [x, y, nx, ny, w]: a place, the way
 * out, and a length of wall. Each state is { k, of, c }: its class, and what it has of each wave cos or sin(k x cos θ) · cos or sin(k y sin θ), with
 * the directions θ evenly spread over the quarter, so that it is whole over the whole box.
 */
function near(wall, reach, of, k, half) {
  const [px, py] = of;
  const n = ceil((k * reach) / 2) + 6;
  const points = wall(ceil(0.7 * k * reach) + 20);
  const m = points.length;
  const ways = Array.from({ length: n }, (_, i) => [cos(((i + 0.5) * PI) / (2 * n)), sin(((i + 0.5) * PI) / (2 * n))]);
  // Each wave on the wall, and how it changes there as everything is blown up, both with the weight 1 / (r·n) that makes the states apart from each other.
  const still = ways.map(() => new Float64Array(m));
  const grows = ways.map(() => new Float64Array(m));
  points.forEach(([x, y, nx, ny, w], q) => {
    const root = sqrt(w / (x * nx + y * ny));
    ways.forEach(([a, b], i) => {
      const [u, v] = [k * x * a, k * y * b];
      still[i][q] = root * wave(px, u) * wave(py, v);
      grows[i][q] = (root / k) * (u * slope(px, u) * wave(py, v) + v * wave(px, u) * slope(py, v));
    });
  });
  const dot = (a, b) => {
    let sum = 0;
    for (let q = 0; q < m; q++) sum += a[q] * b[q];
    return sum;
  };
  const F = new Float64Array(n * n);
  for (let i = 0; i < n; i++) for (let j = 0; j <= i; j++) F[i * n + j] = F[j * n + i] = dot(still[i], still[j]);
  const { values, vectors } = qm.matrix.eigh({ n, re: F, im: new Float64Array(n * n) });
  // The sums of waves that count, each made so that it has 1 on the wall, and dF/dk between them.
  const kept = Array.from(values.keys()).filter((i) => values[i] > KEEP * values[n - 1]);
  const mixed = (rows, i) => {
    const out = new Float64Array(m);
    for (let j = 0; j < n; j++) {
      const c = vectors.re[j * n + i] / sqrt(values[i]);
      for (let q = 0; q < m; q++) out[q] += c * rows[j][q];
    }
    return out;
  };
  const [A, B] = [kept.map((i) => mixed(still, i)), kept.map((i) => mixed(grows, i))];
  const s = kept.length;
  const D = new Float64Array(s * s);
  for (let i = 0; i < s; i++) for (let j = 0; j <= i; j++) D[i * s + j] = D[j * s + i] = dot(A[i], B[j]) + dot(B[i], A[j]);
  const found = qm.matrix.eigh({ n: s, re: D, im: new Float64Array(s * s) });
  const states = [];
  for (let l = 0; l < s; l++) {
    const off = -2 / found.values[l];
    if (!(off >= -half && off < half)) continue;
    const own = k + off;
    const c = new Float64Array(n);
    for (let i = 0; i < s; i++) {
      const share = found.vectors.re[i * s + l] / sqrt(values[kept[i]]);
      for (let j = 0; j < n; j++) c[j] += share * vectors.re[j * n + kept[i]];
    }
    // Rellich: ∫|ψ|² over the box is ∮ (r·n) (∂ψ/∂n)² / 2k² round its wall, here four times a quarter.
    let [whole, on, long] = [0, 0, 0];
    for (const [x, y, nx, ny, w] of points) {
      let [d, psi] = [0, 0];
      ways.forEach(([a, b], i) => {
        const [u, v] = [own * x * a, own * y * b];
        psi += c[i] * wave(px, u) * wave(py, v);
        d += c[i] * own * (nx * a * slope(px, u) * wave(py, v) + ny * b * wave(px, u) * slope(py, v));
      });
      whole += (4 * w * (x * nx + y * ny) * d * d) / (2 * own * own);
      on += w * psi * psi;
      long += w;
    }
    // Whichever sign it came with, the first large part is made positive.
    const most = c.reduce((m, v) => max(m, abs(v)), 0);
    const lead = c.find((v) => abs(v) > 0.51 * most);
    states.push({ k: own, of, loose: sqrt(on / long / whole), c: c.map((v) => v / (sqrt(whole) * (lead < 0 ? -1 : 1))) });
  }
  return states;
}

/** Whether two states of one class with nearly the same k are one state, found from two windows: by their values at a few places. */
function same(a, b, spots) {
  let [ab, aa, bb] = [0, 0, 0];
  for (const [x, y] of spots) {
    const [[u], [v]] = [paint(a, [x], [y]), paint(b, [x], [y])];
    ab += u * v;
    aa += u * u;
    bb += v * v;
  }
  return abs(ab) > 0.98 * sqrt(aa * bb);
}
/**
 * The lowest `count` states of the box whose quarter has the wall `wall(n)`, in the order of their k. `area` is the whole box's, and `reach` how far
 * the wall is from the middle at most.
 */
export function levels({ wall, reach, area }, count) {
  const spots = wall(6).map(([x, y], i) => [x * (0.25 + 0.05 * i), y * (0.8 - 0.05 * i)]);
  const out = [];
  let last = []; // those of the window before
  let half = 0;
  // No box has a state below the lowest of a circle with as much room: Faber and Krahn.
  for (let k = 0.99 * 2.404826 * sqrt(PI / area); out.length < count + 8; k += half) {
    half = min(WINDOW / reach, 0.03 * k) / 2;
    k += half;
    // Neighbouring windows overlap, so that a state between two of them is not lost, and is then counted once.
    const now = CLASSES.flatMap((of) => near(wall, reach, of, k, 1.04 * half)).filter(({ loose }) => loose * sqrt(area) < LOOSE);
    out.push(...now.filter((it) => !last.some((was) => was.of === it.of && abs(was.k - it.k) < 0.2 * half && same(was, it, spots))));
    last = now;
    if (k > 4 * sqrt((4 * PI * count) / area) + 4) throw new Error("the box has too few states: its wall must be wrong");
  }
  // Twins, as a circle has, share a k but for rounding, and go by class.
  return out.sort((a, b) => (abs(a.k - b.k) > 1e-7 ? a.k - b.k : CLASSES.indexOf(a.of) - CLASSES.indexOf(b.of))).slice(0, count);
}

/** A state at the places `x` by `y`, as rows along y. */
export function paint({ k, of: [px, py], c }, x, y, out = new Float64Array(x.length * y.length)) {
  const n = c.length;
  const [across, up] = [new Float64Array(x.length * n), new Float64Array(y.length * n)];
  for (let i = 0; i < n; i++) {
    const [a, b] = [cos(((i + 0.5) * PI) / (2 * n)), sin(((i + 0.5) * PI) / (2 * n))];
    for (let q = 0; q < x.length; q++) across[q * n + i] = c[i] * wave(px, k * x[q] * a);
    for (let q = 0; q < y.length; q++) up[q * n + i] = wave(py, k * y[q] * b);
  }
  for (let p = 0, at = 0; p < x.length; p++) {
    for (let q = 0; q < y.length; q++, at++) {
      let sum = 0;
      for (let i = 0; i < n; i++) sum += across[p * n + i] * up[q * n + i];
      out[at] = sum;
    }
  }
  return out;
}
