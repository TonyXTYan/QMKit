// Boxes of any shape for a particle: outlines, what they make when one is added to or cut out of another, and the states that fit inside.
// Lengths are in nanometres and the particle is an electron, with ħ = m = 1, so an energy of 1 is ħ²/(m·nm²) = 76.2 meV.

import { qm } from "../kit/qm.js";

export const MEV = 76.19964; // ħ²/(m·nm²) for an electron
export const LEVELS = 24; // how many states are worked out
const MORE = 12; // and how many above them, which only `squeeze` needs
const POINTS = 4200; // about how many points of the grid lie inside, whatever the size of the box
const MOST = 300; // the most points along one axis
const SMALLEST = 0.25; // a box with less room than this, in nm², is taken for a slip of the hand

const { PI, abs, max, min, hypot, sqrt, ceil, floor } = Math;

/** How far inside a closed outline a place is: negative outside. A loop within a loop counts as inside if both run the same way round, and so does each half of an 8. */
export function depth(points, x, y) {
  let nearest = Infinity;
  let turns = 0;
  for (let i = 0, k = points.length - 1; i < points.length; k = i++) {
    // Written out, because a box asks this a million times.
    const ax = points[k][0];
    const ay = points[k][1];
    const by = points[i][1];
    const ex = points[i][0] - ax;
    const ey = by - ay;
    const px = x - ax;
    const py = y - ay;
    let along = (px * ex + py * ey) / (ex * ex + ey * ey || 1);
    along = along < 0 ? 0 : along > 1 ? 1 : along;
    const u = px - along * ex;
    const v = py - along * ey;
    const far = u * u + v * v;
    if (far < nearest) nearest = far;
    if ((ay > y) !== (by > y) && (ex * py - ey * px > 0) === by > ay) turns += by > ay ? 1 : -1;
  }
  return turns ? sqrt(nearest) : -sqrt(nearest);
}
/** The same for a list of layers, `{ how, points }`: "add" joins an outline to what is there, and "cut" takes it out. */
export const within = (layers, x, y) => layers.reduce((d, { how, points }) => (how === "cut" ? min(d, -depth(points, x, y)) : max(d, depth(points, x, y))), -Infinity);

/** A stroke of the hand as an outline: each point at least `apart` from the one before. The end is joined to the start by itself. */
export function thin(points, apart = 0.08) {
  const out = [];
  for (const [x, y] of points) if (!out.length || hypot(x - out.at(-1)[0], y - out.at(-1)[1]) >= apart) out.push([x, y]);
  return out;
}

/** Where a field on a grid is zero, as line segments x, y, x, y. Only squares of the grid for which `use(q)` holds at all four corners count. */
export function contour(f, { x, y, nx, ny }, use = () => true) {
  const out = [];
  const cross = (q, r, a, b) => {
    const s = f[q] / (f[q] - f[r]);
    return [a[0] + s * (b[0] - a[0]), a[1] + s * (b[1] - a[1])];
  };
  for (let i = 0; i < nx - 1; i++) {
    for (let j = 0; j < ny - 1; j++) {
      const q = i * ny + j;
      const at = [q, q + ny, q + ny + 1, q + 1];
      const up = at.map((k) => f[k] > 0);
      if (up.every((v) => v === up[0]) || !at.every(use)) continue;
      const corner = [[x[i], y[j]], [x[i + 1], y[j]], [x[i + 1], y[j + 1]], [x[i], y[j + 1]]];
      const ends = [];
      for (let k = 0; k < 4; k++) {
        const n = (k + 1) % 4;
        if (up[k] !== up[n]) ends.push(cross(at[k], at[n], corner[k], corner[n]));
      }
      // Four ends are a saddle: the mean of the corners says which two belong together.
      if (ends.length === 4 && (at.reduce((s, k) => s + f[k], 0) > 0) === up[0]) ends.push(ends.shift());
      for (let k = 0; k < ends.length; k += 2) out.push(...ends[k], ...ends[k + 1]);
    }
  }
  return Float32Array.from(out);
}

/**
 * The states of an electron in the box that `layers` make, with the ground `V(x, y)` in it. The grid fits itself to the box, so that a small one or a
 * thin one is as well resolved as a large one. Null if there is no room for a box.
 */
export function hold(layers, V = null, count = LEVELS) {
  const all = layers.filter(({ how }) => how !== "cut").flatMap(({ points }) => points);
  if (all.length < 3) return null;
  const [x0, x1, y0, y1] = [0, 1].flatMap((k) => [min, max].map((f) => all.reduce((v, p) => f(v, p[k]), f === min ? Infinity : -Infinity)));
  const [w, h] = [x1 - x0, y1 - y0];
  const sample = (step) => {
    const n = [w, h].map((v) => ceil(v / step) + 3);
    // Off the middle by a part of a step, so that no wall of a neat shape runs along a row of points.
    const grid = qm.Grid2D.periodic({ n, length: n.map((k) => k * step), center: [(x0 + x1) / 2 + 0.13 * step, (y0 + y1) / 2 + 0.21 * step] });
    const region = new Float64Array(grid.size);
    let area = 0;
    for (let i = 0, q = 0; i < grid.nx; i++) {
      for (let j = 0; j < grid.ny; j++, q++) {
        region[q] = within(layers, grid.x[i], grid.y[j]);
        area += min(max(region[q] / step + 0.5, 0), 1) * step * step;
      }
    }
    return { grid, region, area };
  };
  const rough = sample(max(w, h) / 40);
  if (!(rough.area > SMALLEST)) return null;
  const step = max(sqrt(rough.area / POINTS), max(w, h) / (MOST - 3));
  const { grid, region, area } = sample(step);
  const ground = new Float64Array(grid.size);
  if (V) for (let i = 0, q = 0; i < grid.nx; i++) for (let j = 0; j < grid.ny; j++, q++) ground[q] = V(grid.x[i], grid.y[j]);
  const inside = region.reduce((n, v) => n + (v > 0), 0);
  if (inside < 60) return null;
  const found = qm.solve2d.eigen({ V: ground, grid, region, count: min(count + MORE, floor(inside / 4)) });
  const [energies, states] = [found.energies.slice(0, count), found.states.slice(0, count)];
  const walls = contour(region, grid);
  let edge = 0;
  for (let k = 0; k < walls.length; k += 4) edge += hypot(walls[k + 2] - walls[k], walls[k + 3] - walls[k + 1]);
  return { grid, region, ground, energies, states, walls, area, edge, all: found };
}
/** The parts between the states of a box of the energy of moving along x, by the same links between points that the solver has. */
function along({ grid: { nx, ny, dx, dA, size }, region, all: { states } }) {
  const t = 1 / (2 * dx * dx);
  const n = states.length;
  const T = Array.from({ length: n }, () => new Float64Array(n));
  const inside = (q) => q >= ny && region[q] > 0; // the first row, on which the grid closes, is a wall
  for (let q = ny; q < size; q++) {
    if (!inside(q)) continue;
    const next = (q + ny) % size;
    const [on, back] = [inside(next), inside(q - ny)];
    const wall = (there) => t / max(region[q] / (region[q] - region[there]), 1e-4);
    const still = (on ? 0 : region[next] > 0 ? t : wall(next)) + (back ? 0 : region[q - ny] > 0 ? t : wall(q - ny));
    for (let m = 0; m < n; m++) {
      const [a, step] = [states[m][q], on ? states[m][q] - states[m][next] : 0];
      for (let k = 0; k <= m; k++) T[m][k] += (still * a * states[k][q] + (on ? t * step * (states[k][q] - states[k][next]) : 0)) * dA;
    }
  }
  return T.map((row, m) => row.map((_, k) => (k <= m ? row[k] : T[k][m])));
}
/** The eigenvalues of a small symmetric matrix, given as rows, in rising order, and its eigenvectors as rows: Jacobi's rotations. */
export function turned(rows) {
  const n = rows.length;
  const A = new Float64Array(n * n);
  rows.forEach((row, i) => A.set(row, i * n));
  const U = new Float64Array(n * n);
  for (let i = 0; i < n; i++) U[i * (n + 1)] = 1;
  const scale = A.reduce((s, v) => s + v * v, 0);
  // Written out, because the wheel asks for this sixty times a second.
  for (let sweep = 0, off = Infinity; sweep < 40 && off > 1e-24 * scale; sweep++) {
    off = 0;
    for (let p = 0; p < n; p++) {
      for (let q = p + 1; q < n; q++) {
        const v = A[p * n + q];
        off += v * v;
        if (v * v < 1e-28 * scale) continue;
        const half = (A[q * n + q] - A[p * n + p]) / (2 * v);
        const tan = (half < 0 ? -1 : 1) / (abs(half) + sqrt(half * half + 1));
        const cos = 1 / sqrt(tan * tan + 1);
        const sin = tan * cos;
        for (let k = 0; k < n * n; k += n) {
          const a = A[k + p];
          const b = A[k + q];
          A[k + p] = cos * a - sin * b;
          A[k + q] = sin * a + cos * b;
        }
        for (let k = 0, i = p * n, j = q * n; k < n; k++, i++, j++) {
          const a = A[i];
          const b = A[j];
          A[i] = cos * a - sin * b;
          A[j] = sin * a + cos * b;
          const c = U[i];
          const d = U[j];
          U[i] = cos * c - sin * d;
          U[j] = sin * c + cos * d;
        }
      }
    }
  }
  const order = rows.map((_, i) => i).sort((a, b) => A[a * (n + 1)] - A[b * (n + 1)]);
  return { values: Float64Array.from(order, (i) => A[i * (n + 1)]), vectors: order.map((i) => U.slice(i * n, (i + 1) * n)) };
}
/**
 * The same box made `by` times as long along x, about its middle, with the ground in it carried along. In the coordinates of the old box that only
 * divides the energy of moving along x by by², so the new states are mixtures of the old ones, and need a small matrix and no grid. `before` is what this
 * gave for a box a little longer or shorter: signs are chosen to go on from there.
 */
export function squeeze(box, by, before = null) {
  const { grid, all, walls, energies, area } = box;
  box.along ??= along(box);
  const whole = Array.from(all.energies, (E, m) => box.along[m].map((v, k) => (1 / (by * by) - 1) * v + (k === m ? E : 0)));
  // Seen from the states of a moment ago hardly anything is left to turn, which makes it quick enough for the wheel.
  const dot = (a, b) => {
    let sum = 0;
    for (let k = 0; k < a.length; k++) sum += a[k] * b[k];
    return sum;
  };
  const from = before?.vectors;
  const half = from?.map((u) => whole.map((row) => dot(row, u)));
  const { values, vectors: small } = turned(from ? half.map((row) => Float64Array.from(from, (u) => dot(row, u))) : whole);
  const vectors = from ? small.map((u) => Float64Array.from(whole, (_, k) => u.reduce((sum, c, m) => sum + c * from[m][k], 0))) : small;
  const mix = vectors.slice(0, energies.length).map((row, n) => {
    const was = before?.mix[n];
    const same = was ? row.reduce((s, v, k) => s + v * was[k], 0) : row[n];
    return same < 0 ? row.map((v) => -v) : row;
  });
  const middle = (grid.x[0] + grid.x[grid.nx - 1]) / 2;
  const move = (x) => middle + by * (x - middle);
  const now = walls.map((v, k) => (k % 2 ? v : move(v)));
  let edge = 0;
  for (let k = 0; k < now.length; k += 4) edge += hypot(now[k + 2] - now[k], now[k + 3] - now[k + 1]);
  const made = new Map();
  const state = (n) => {
    if (!made.has(n)) {
      const psi = new Float64Array(grid.size);
      mix[n].forEach((share, k) => {
        const [c, from] = [share / sqrt(by), all.states[k]];
        if (abs(c) > 1e-6) for (let q = 0; q < psi.length; q++) psi[q] += c * from[q];
      });
      made.set(n, psi);
    }
    return made.get(n);
  };
  return {
    by, mix, vectors, state, energies: values.slice(0, energies.length), walls: now, area: area * by, edge,
    grid: { ...grid, nx: grid.nx, ny: grid.ny, size: grid.size, x: grid.x.map(move), y: grid.y, dx: grid.dx * by, dy: grid.dy, dA: grid.dA * by },
    back: (x) => middle + (x - middle) / by,
  };
}
/** The lines on which a state is zero, without the walls. Where a hill leaves next to nothing of it, there is none to see. */
export function nodes(psi, { grid, region }) {
  const least = 1e-4 * psi.reduce((m, v) => max(m, abs(v)), 0);
  return contour(psi, grid, (q) => region[q] > 0 && abs(psi[q]) > least);
}

/**
 * How many states an empty box has below an energy, near enough, from its area and the length of its walls alone: Weyl's law with its next term,
 * A k²/4π − L k/4π with k = √(2E).
 */
export const weyl = (E, { area, edge }) => (E > 0 ? max((area * 2 * E - edge * sqrt(2 * E)) / (4 * PI), 0) : 0);
