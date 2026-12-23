// Boxes of any shape for a particle: outlines, what they make when one is added to or cut out of another, and the states that fit inside.
// Lengths are in nanometres and the particle is an electron, with ħ = m = 1, so an energy of 1 is ħ²/(m·nm²) = 76.2 meV.

import { Grid2D, solve2d } from "../js/qmkit.js";

export const MEV = 76.19964; // ħ²/(m·nm²) for an electron
export const LEVELS = 24; // how many states are worked out
const POINTS = 4200; // about how many points of the grid lie inside, whatever the size of the box
const MOST = 300; // the most points along one axis
const SMALLEST = 0.25; // a box with less room than this, in nm², is taken for a slip of the hand

const { PI, abs, max, min, hypot, sqrt, ceil, floor } = Math;

/** How far inside a closed outline a place is: negative outside. A loop within a loop counts as inside, and so does each half of an 8. */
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

/** A stroke of the hand as an outline: points at least `apart` from each other. The end is joined to the start by itself. */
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
    const grid = Grid2D.periodic({ n, length: n.map((k) => k * step), center: [(x0 + x1) / 2 + 0.13 * step, (y0 + y1) / 2 + 0.21 * step] });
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
  const { energies, states } = solve2d.eigen({ V: ground, grid, region, count: min(count, floor(inside / 4)) });
  const walls = contour(region, grid);
  let edge = 0;
  for (let k = 0; k < walls.length; k += 4) edge += hypot(walls[k + 2] - walls[k], walls[k + 3] - walls[k + 1]);
  return { grid, region, ground, energies, states, walls, area, edge };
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
