// A particle that hops on a square lattice in a magnetic field: its bands at each flux, the gaps between them with their Chern numbers, and the
// states of a strip with two edges. Harper's equation, with J = a = ħ = 1 and α the flux through one square, in flux quanta.
//
// The gauge is A = (+By, 0, 0): a hop to the right at height y carries exp(+2πi α y), and a hop up carries nothing. docs/hofstadter.md derives what is used here.

const { PI, abs, cos, hypot, max, min, round, sin, sqrt } = Math;

export const gcd = (a, b) => (b ? gcd(b, a % b) : abs(a));

/**
 * Eigenvalues, ascending, of a symmetric matrix with `d` on its diagonal and `e` beside it (`e[n - 1]` is not looked at). Implicit QL. With `vectors`, also
 * the eigenvectors, one after the other in `z`: component i of number k is z[k n + i].
 */
export function tridiagonal(d, e, vectors = false) {
  const n = d.length;
  [d, e] = [Float64Array.from(d), Float64Array.from(e)];
  e[n - 1] = 0;
  const z = new Float64Array(vectors ? n * n : 0);
  if (vectors) for (let i = 0; i < n; i++) z[i * n + i] = 1;
  for (let l = 0; l < n; l++) {
    for (;;) {
      let m = l;
      while (m < n - 1 && abs(d[m]) + abs(d[m + 1]) + abs(e[m]) !== abs(d[m]) + abs(d[m + 1])) m++;
      if (m === l) break;
      let g = (d[l + 1] - d[l]) / (2 * e[l]);
      let r = hypot(g, 1);
      g = d[m] - d[l] + e[l] / (g + (g >= 0 ? r : -r));
      let [s, c, p] = [1, 1, 0];
      let i = m - 1;
      for (; i >= l; i--) {
        const [f, b] = [s * e[i], c * e[i]];
        e[i + 1] = r = hypot(f, g);
        if (r === 0) {
          d[i + 1] -= p;
          e[m] = 0;
          break;
        }
        s = f / r;
        c = g / r;
        g = d[i + 1] - p;
        r = (d[i] - g) * s + 2 * c * b;
        p = s * r;
        d[i + 1] = g + p;
        g = c * r - b;
        if (vectors) {
          for (let k = i * n, end = k + n; k < end; k++) {
            const up = z[k + n];
            z[k + n] = s * z[k] + c * up;
            z[k] = c * z[k] - s * up;
          }
        }
      }
      if (r === 0 && i >= l) continue;
      d[l] -= p;
      e[l] = g;
      e[m] = 0;
    }
  }
  const order = Array.from(d.keys()).sort((i, j) => d[i] - d[j]);
  const values = Float64Array.from(order, (i) => d[i]);
  if (!vectors) return { values };
  const sorted = new Float64Array(n * n);
  order.forEach((from, to) => sorted.set(z.subarray(from * n, from * n + n), to * n));
  return { values, z: sorted };
}

/** The same matrix as `a`, by rows, but turned until only its diagonal and the entries beside it are left. Householder's reflections. */
function reduce(a, n) {
  const d = new Float64Array(n);
  const e = new Float64Array(n);
  const [v, p] = [new Float64Array(n), new Float64Array(n)];
  for (let k = 0; k < n - 1; k++) {
    d[k] = a[k * n + k];
    let rest = 0;
    for (let i = k + 2; i < n; i++) rest += a[i * n + k] ** 2;
    const lead = a[(k + 1) * n + k];
    e[k] = lead;
    if (rest === 0) continue;
    const length = lead > 0 ? -sqrt(lead * lead + rest) : sqrt(lead * lead + rest);
    e[k] = length;
    for (let i = k + 1; i < n; i++) v[i] = a[i * n + k];
    v[k + 1] -= length;
    const beta = 1 / (length * (length - lead)); // 2 / |v|²
    let along = 0;
    for (let i = k + 1; i < n; i++) {
      let s = 0;
      for (let j = k + 1; j < n; j++) s += a[i * n + j] * v[j];
      p[i] = beta * s;
      along += p[i] * v[i];
    }
    for (let i = k + 1; i < n; i++) p[i] -= 0.5 * beta * along * v[i];
    for (let i = k + 1; i < n; i++) for (let j = k + 1; j < n; j++) a[i * n + j] -= v[i] * p[j] + p[i] * v[j];
  }
  d[n - 1] = a[n * n - 1];
  return [d, e];
}

/**
 * The q bands at flux p/q, from the lowest up, as [lowest, highest]. They need no search through the zone: the momenta enter the characteristic polynomial only as
 * −2 cos(q kx) − 2 cos(q ky), a constant (Chambers, 1965), so each band runs between its energies at the two momenta where that is −4 and +4.
 */
export function bands(p, q) {
  const [a, b] = [[0, 0], [PI / q, PI / q]].map(([kx, ky]) => levels(p, q, kx, ky));
  return Array.from(a, (v, i) => [min(v, b[i]), max(v, b[i])]);
}
/** The q energies at flux p/q, where q ky is 0 or π, so that the matrix is real. */
export function levels(p, q, kx, ky) {
  const a = new Float64Array(q * q);
  for (let m = 0; m < q; m++) {
    const next = (m + 1) % q;
    a[m * q + m] -= 2 * cos(kx - (2 * PI * ((m * p) % q)) / q);
    const hop = next ? 1 : cos(q * ky);
    a[m * q + next] -= hop;
    a[next * q + m] -= hop;
  }
  return q === 1 ? a : tridiagonal(...reduce(a, q)).values;
}

/** The flux p/q that the lab takes for a number: hundredths, but for those beside 1/3 and 1/6, which are meant as such. */
export function fraction(alpha) {
  const size = abs(alpha);
  const way = alpha < 0 ? -1 : 1;
  for (const q of [3, 6]) if (abs(size - 1 / q) < 0.004) return [way, q];
  const p = round(100 * size);
  const g = gcd(p, 100);
  return [(way * p) / g, 100 / g];
}

/**
 * The lower of the two large gaps, as [lowest, highest], for 0 < |α| < 1/2. The states below it number |α| to a site, so at p/q it lies above band |p|. Its Chern number, the
 * change of that number with α, is the sign of α. The upper gap is its mirror image in E = 0, with the other sign.
 */
export function mainGap(p, q) {
  const all = bands(abs(p), q);
  return [all[abs(p) - 1][1], all[abs(p)][0]];
}

/**
 * The states of a strip, open in y with `rows` rows and endless in x, at the momentum kx: real vectors with −2 cos(kx − 2π α y) on the diagonal and −1 beside it.
 */
export function strip(alpha, kx, rows) {
  const d = Float64Array.from({ length: rows }, (_, y) => -2 * cos(kx - 2 * PI * alpha * y));
  const { values, z } = tridiagonal(d, new Float64Array(rows).fill(-1), true);
  return Array.from(values, (E, k) => {
    const wave = z.subarray(k * rows, (k + 1) * rows);
    let height = 0; // where between the two edges it sits, from 0 at the bottom to 1 at the top
    for (let y = 0; y < rows; y++) height += (wave[y] ** 2 * y) / (rows - 1);
    return { E, wave, height };
  });
}

/**
 * The strip at `momenta` values of kx, with its lower large gap: `levels`, a list of { kx, states }, and `edge`, what runs along the top edge in that gap, one state for each kx
 * at which there is one, with its `speed` ∂E/∂kx, which is the mean of 2 sin(kx − 2π α y). Kept for the last fluxes asked for.
 */
export function edges(p, q, rows, momenta = 128) {
  const key = `${p}/${q}`;
  if (edges.kept.has(key)) return edges.kept.get(key);
  const alpha = p / q;
  const gap = 0 < abs(alpha) && abs(alpha) < 0.5 ? mainGap(p, q) : null;
  const levels = Array.from({ length: momenta }, (_, j) => {
    const kx = -PI + (2 * PI * (j + 0.5)) / momenta;
    return { kx, states: strip(alpha, kx, rows) };
  });
  const edge = [];
  for (const { kx, states } of gap ? levels : []) {
    let best = null;
    for (const it of states) if (it.E > gap[0] && it.E < gap[1] && it.height > 0.5 && it.height > (best?.height ?? 0)) best = it;
    if (!best) continue;
    const way = best.wave[rows - 1] < 0 ? -1 : 1; // an eigenvector has no sign of its own, and neighbours in kx have to agree
    const wave = best.wave.map((v) => way * v);
    edge.push({ kx, E: best.E, wave, speed: wave.reduce((s, v, y) => s + 2 * sin(kx - 2 * PI * alpha * y) * v * v, 0) });
  }
  if (edges.kept.size > 7) edges.kept.delete(edges.kept.keys().next().value);
  edges.kept.set(key, { gap, levels, edge });
  return edges.kept.get(key);
}
edges.kept = new Map();

const DENSEST = 40; // the largest denominator of the picture
const KINDS = 16; // and its largest Chern number
/**
 * The butterfly for 0 ≤ α ≤ 1/2, ready to draw: `outline`, [α, lowest, highest energy], and `gaps`, those with a positive Chern number `chern`, each a list of
 * [α, lowest, highest] that starts and ends where it is closed. The rest follows from E → −E and α → −α, which both turn the sign of the Chern number.
 *
 * With n states to a site below it, a gap keeps the whole numbers s and t of n = s + tα for as long as it is open, and t is its Chern number. At p/q that is the gap above band
 * q·n, and it is open there if |t| < q/2. So a gap ends at each fraction with q ≤ 2|t|, on the edge of whatever band is there.
 */
export function butterfly() {
  if (butterfly.made) return butterfly.made;
  const all = [[0, 1, [[-4, 4]]]];
  for (let q = 2; q <= DENSEST; q++) for (let p = 1; 2 * p <= q; p++) if (gcd(p, q) === 1) all.push([p, q, bands(p, q)]);
  all.sort((a, b) => a[0] / a[1] - b[0] / b[1]);
  const outline = all.map(([p, q, b]) => [p / q, b[0][0], b[q - 1][1]]);
  const gaps = [];
  for (let t = 1; t <= KINDS; t++) {
    let now = null;
    for (const [p, q, b] of all) {
      const n = (p * t) % q;
      const at = p / q;
      if (q > 2 * t) now.push([at, b[n - 1][1], b[n][0]]);
      else {
        const top = b[(n || q) - 1][1]; // from the left it closes on the band below it, from the right on the one above
        if (now?.push([at, top, top]) > 2) gaps.push({ chern: t, edge: now });
        now = [[at, b[n][0], b[n][0]]];
      }
    }
  }
  return (butterfly.made = { outline, gaps });
}
butterfly.made = null;

