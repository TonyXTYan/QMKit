// Seven quantum revolutions in 30 seconds, as one TeXCast component: `time` is the second of the film, and the deck moves it. The numbers are QMKit's, from physics.js.
// What only joins one scene to the next, and is no physics, is marked JOIN.

import { phaseColour } from "../../../demos/kit/colour.js";
import * as physics from "./physics.js";
import { Stage, WIDE } from "./stage.js";

const { PI, abs, atan2, cos, exp, floor, hypot, log10, max, min, round, sin, sqrt } = Math;
const clamp = (v, a = 0, b = 1) => min(max(v, a), b);
const mix = (a, b, s) => a + (b - a) * s;
/** From 0 at a to 1 at b, starting and ending gently. */
const ease = (t, a, b) => {
  const u = clamp((t - a) / (b - a));
  return u * u * u * (u * (6 * u - 15) + 10);
};
/** There from a to d: it comes until b and goes from c. */
const there = (t, a, b, c, d) => ease(t, a, b) * (1 - ease(t, c, d));

/** When each scene begins, and the end. The deck's steps end a little earlier, where a scene has come to rest, so that its PDF shows that. */
export const TIMES = [0, 4.4, 7.9, 11.4, 15.2, 18.4, 23.6, 28, 30];

// --- the camera: one path through the whole film -------------------------------------------------------------------------------------------
// time, yaw, pitch, distance, the point it looks at, how far up the picture that is, and how much of the floor shows
const PATH = [
  [0.0, -0.95, 0.42, 33, 0.5, 0, 0.6, 0.1, 1],
  [2.3, -0.86, 0.48, 34, 1, 0, 0.8, 0.1, 1],
  [3.9, -PI / 2, 0.14, 24.5, 9, 0, 1.6, 0.16, 0.6],
  [4.25, -PI / 2, 0.14, 24.5, 9, 0, 1.6, 0.16, 0.6],
  [5.2, -0.3, 0.8, 27, 0, 0, 0, 0.24, 1],
  [6.4, -0.05, 0.82, 25, 0, 0, 0, 0.22, 1],
  [7.9, 0.12, 0.78, 21, 0, 0, 0, 0.2, 1],
  [9.1, 0.0, 0.98, 134, 0, 0, 0, 0.17, 0.5],
  [11.1, -0.04, 0.98, 148, 0, 0, 0, 0.14, 0.5],
  [12.0, 0, 0.03, 36, 0, 0, 0, 0.46, 0],
  [15.2, 0, 0.03, 36, 0, 0, 0, 0.46, 0],
  [16.1, 0.1, 0.55, 33, 0, 0, 0, 0.2, 0],
  [18.2, 0.26, 0.66, 31, 0, 0, 0, 0.18, 0],
  [20.2, 0.45, 0.82, 22, 0, 0, 0, 0.18, 0],
  [21.2, 0, 1.54, 31, 0, 0, 0, 0.2, 0.25],
  [23.7, 0, 1.54, 32, 0, 0, 0, 0.2, 0.25],
  [27.3, 0, 1.54, 32, 0, 0, 0, 0.2, 0.15],
  [28.5, -0.24, 1.02, 33, 0, 0, 0, 0.34, 0],
  [30.0, 0.16, 0.96, 32, 0, 0, 0, 0.34, 0],
];
/** A smooth way through the points that stands still where two that follow each other are alike, and never overshoots. */
const COURSE = (() => {
  const n = PATH.length;
  const list = PATH.map(([t, a, b, d, ...rest]) => [t, a, b, Math.log(d), ...rest]);
  const slopes = list.map((p, i) => p.map((v, j) => {
    if (!j || !i || i === n - 1) return 0;
    const [l, r] = [(v - list[i - 1][j]) / (p[0] - list[i - 1][0]), (list[i + 1][j] - v) / (list[i + 1][0] - p[0])];
    return l * r <= 0 ? 0 : (2 * l * r) / (l + r);
  }));
  return (t) => {
    const i = clamp(list.findIndex((p) => p[0] > t) - 1, 0, n - 2);
    const at = t >= list[n - 1][0] ? n - 2 : i;
    const h = list[at + 1][0] - list[at][0];
    const u = clamp((t - list[at][0]) / h);
    const [a, b, c, d] = [(1 + 2 * u) * (1 - u) ** 2, u * (1 - u) ** 2 * h, u * u * (3 - 2 * u), u * u * (u - 1) * h];
    return list[at].map((v, j) => a * v + b * slopes[at][j] + c * list[at + 1][j] + d * slopes[at + 1][j]);
  };
})();
const lookAt = (t) => {
  const [, yaw, pitch, distance, x, y, z, up, floor] = COURSE(t);
  return { look: { yaw, pitch, distance: exp(distance), target: [x, y, z], shift: [0, up] }, floor };
};

// --- lines on the canvas in front, in the slide's millimetres ----------------------------------------------------------------------------------
const white = (a) => `rgba(241,239,246,${clamp(a).toFixed(3)})`;
function line(c, points, width, alpha, dash = []) {
  if (points.length < 2 || alpha <= 0.004) return;
  c.beginPath();
  points.forEach(([x, y], i) => c[i ? "lineTo" : "moveTo"](x, y));
  c.setLineDash(dash);
  c.lineWidth = width;
  c.strokeStyle = white(alpha);
  c.stroke();
  c.setLineDash([]);
}
/** The same with light round it. */
function bright(c, points, width, alpha) {
  line(c, points, width * 4.5, 0.08 * alpha);
  line(c, points, width * 2.2, 0.14 * alpha);
  line(c, points, width, alpha);
}
function disc(c, [x, y], r, alpha) {
  if (alpha <= 0.004) return;
  c.beginPath();
  c.arc(x, y, r, 0, 2 * PI);
  c.fillStyle = white(alpha);
  c.fill();
}
function shine(c, [x, y], r, alpha) {
  if (alpha <= 0.004) return;
  const g = c.createRadialGradient(x, y, 0, x, y, r);
  g.addColorStop(0, white(alpha));
  g.addColorStop(0.16, white(0.6 * alpha));
  g.addColorStop(0.45, white(0.12 * alpha));
  g.addColorStop(1, white(0));
  c.fillStyle = g;
  c.fillRect(x - r, y - r, 2 * r, 2 * r);
}
function arrow(c, [x0, y0], [x1, y1], width, alpha) {
  const long = hypot(x1 - x0, y1 - y0);
  if (long < 0.25 || alpha <= 0.004) return;
  const [tx, ty] = [(x1 - x0) / long, (y1 - y0) / long];
  const l = min(1.5, 0.5 * long);
  line(c, [[x0, y0], [x1 - 0.7 * l * tx, y1 - 0.7 * l * ty]], width, alpha);
  c.beginPath();
  c.moveTo(x1, y1);
  c.lineTo(x1 - l * tx - 0.42 * l * ty, y1 - l * ty + 0.42 * l * tx);
  c.lineTo(x1 - l * tx + 0.42 * l * ty, y1 - l * ty - 0.42 * l * tx);
  c.closePath();
  c.fillStyle = white(alpha);
  c.fill();
}

/** The head of an arrow alone, with its middle at a point, towards another. */
function tip(c, [x, y], [x1, y1], size, alpha) {
  const long = hypot(x1 - x, y1 - y) || 1;
  const [tx, ty] = [((x1 - x) * size) / long, ((y1 - y) * size) / long];
  c.beginPath();
  c.moveTo(x + 0.5 * tx, y + 0.5 * ty);
  c.lineTo(x - 0.5 * tx - 0.36 * ty, y - 0.5 * ty + 0.36 * tx);
  c.lineTo(x - 0.5 * tx + 0.36 * ty, y - 0.5 * ty - 0.36 * tx);
  c.closePath();
  c.fillStyle = white(alpha);
  c.fill();
}

/** Everything that a scene has worked out once, when it is first seen. */
const known = new Map();
const once = (name, make) => known.get(name) ?? (known.set(name, make()), known.get(name));
const colourOf = (re, im) => phaseColour(re, im).map((v) => (v <= 0.0031308 ? 12.92 * v : 1.055 * min(v, 1) ** (1 / 2.4) - 0.055));

// --- 1. wave and particle -------------------------------------------------------------------------------------------------------------------------
const HALF = 0.5; // the world to a unit of the lab
const SCREEN_X = 9;
const TALL = 5.6;
const dotPlace = ({ y, up }) => [SCREEN_X, HALF * y, 0.12 + (TALL - 0.24) * up];
function slits(t, scene) {
  if (t > 5.4) return;
  const run = once("slits", () => new physics.Slits().fly());
  const share = clamp((t - 0.1) / 3);
  const wave = run.wave(share);
  const { nx, ny, data, x, y, dx, dy } = wave;
  const all = (run.sheet ??= new Float32Array(4 * nx * ny));
  for (let i = 0, q = 0; i < nx; i++) for (let j = 0; j < ny; j++, q++) { // it fades towards the edges of what is drawn
    const w = ease(i / nx, 0, 0.14) * ease(1 - abs((2 * j) / ny - 1), 0, 0.22);
    [all[4 * q + 1], all[4 * q + 2]] = [w * data[2 * q], w * data[2 * q + 1]];
  }
  scene.sheet = {
    nx, ny, data: all, extent: [HALF * x, HALF * y, HALF * dx * (nx - 1), HALF * dy * (ny - 1)], relief: 2.7, gain: 4.5, light: ease(t, 0, 0.45) * (1 - ease(t, 3, 3.5)),
  };
  // The wall and the screen
  const glass = ease(t, 0, 0.5) * (1 - ease(t, 3, 3.6));
  const [a, b] = [-2.5, -2.1];
  const walls = [];
  let from = -12;
  for (const [lo, hi] of [...run.scene.slits].sort((p, q) => p[0] - q[0])) {
    walls.push([from, HALF * lo]);
    from = HALF * hi;
  }
  walls.push([from, 12]);
  scene.glass = walls.map(([p, q]) => [(a + b) / 2, (p + q) / 2, (b - a) / 2, (q - p) / 2, 2.4, 0, 0, glass]);
  const frame = ease(t, 0, 0.5) * (1 - ease(t, 4.15, 4.6));
  scene.glass.push([SCREEN_X + 0.04, 0, 0.02, 12, TALL, 0, 0, 0.7 * frame]);
  // The dots: the first as the wave lands, then faster and faster, as in a film run on.
  const later = clamp((t - 2.75) / 1.35);
  const many = t < 2.75 ? run.early : round(run.early * (run.count / run.early) ** later);
  const leave = 4.22;
  const lands = once("lands", () => landing(run.count));
  const size = mix(1.5, 0.62, ease(t, 2.2, 4.1));
  for (let i = 0; i < min(many, run.count); i++) {
    const dot = run.dots[i];
    if (dot.own && share < dot.when) continue;
    const p = dotPlace(dot);
    // JOIN: the dots leave the screen and gather where the two rings are about to be.
    const to = lands[i];
    const go = ease(t, leave + 0.35 * to.late, leave + 0.35 * to.late + 0.72);
    const at = go ? [0, 1, 2].map((d) => mix(p[d], to.at[d], go) + (d === 2 ? 5 * go * (1 - go) * (1 + to.late) : 0)) : p;
    const out = 1 - ease(t, 4.95, 5.35);
    if (out <= 0) continue;
    scene.points.push([...at, size, ...to.tint.map((v) => mix(1, v, go)), 0.9 * out]);
  }
  scene.paint.push((c, stage) => {
    const edges = (x0, y0, y1, h, alpha) => line(c, [[x0, y0, 0], [x0, y1, 0], [x0, y1, h], [x0, y0, h], [x0, y0, 0]].map((p) => stage.at(...p)), 0.28, alpha);
    for (const [p, q] of walls) edges(a, p, q, 2.4, 0.5 * glass);
    edges(SCREEN_X, -12, 12, TALL, 0.45 * frame);
  });
}

// --- 2. superposition --------------------------------------------------------------------------------------------------------------------------------
const CELL = 13; // the world to one atom
const RISE = 2.8;
const PACE = (2 * PI) / physics.BEAT / 1.75; // atomic time to a second of the film: the lump goes round once in 1.75 s
const START = [-6.4, 6.4];
const turnOf = (k, t) => -physics.ENERGIES[k] * PACE * (t - TIMES[1]);
/** Fades what is drawn of an atom towards the edge of its cell. */
const windowed = (n) => Float64Array.from({ length: n * n }, (_, q) => {
  const r = hypot((floor(q / n) + 0.5) / n - 0.5, ((q % n) + 0.5) / n - 0.5) * 2;
  return 1 - ease(r, 0.5, 1);
});
const atoms = (n) => once(`atoms ${n}`, () => ({ n, list: physics.rings(n), window: windowed(n) }));
/** Adds z·ψ of a state around a point of a texture, which need not be one of its own points. */
function add(out, [nx, ny], { n, list, window }, k, [ci, cj], [zr, zi]) {
  const { re, im } = list[k];
  const [i0, j0] = [ci - n / 2, cj - n / 2];
  const [fi, fj] = [Math.ceil(i0), Math.ceil(j0)];
  const [u, v] = [fi - i0, fj - j0];
  const w = [(1 - u) * (1 - v), (1 - u) * v, u * (1 - v), u * v];
  for (let a = 0; a < n - 1; a++) {
    const i = fi + a;
    if (i < 0 || i >= nx) continue;
    for (let b = 0; b < n - 1; b++) {
      const j = fj + b;
      if (j < 0 || j >= ny) continue;
      const q = a * n + b;
      const s = window[q];
      if (!s) continue;
      const x = s * (w[0] * re[q] + w[1] * re[q + 1] + w[2] * re[q + n] + w[3] * re[q + n + 1]);
      const y = s * (w[0] * im[q] + w[1] * im[q + 1] + w[2] * im[q + n] + w[3] * im[q + n + 1]);
      const o = 4 * (i * ny + j);
      out[o + 1] += x * zr - y * zi;
      out[o + 2] += x * zi + y * zr;
    }
  }
}
/** JOIN: where each dot of the screen comes down, drawn from |ψ|² of the two rings, on their surface. */
function landing(count) {
  const { n, list } = atoms(96);
  const sums = list.map(({ re, im }) => {
    let s = 0;
    return re.map((v, q) => (s += v * v + im[q] * im[q]));
  });
  let seed = 7;
  const random = () => ((seed = (seed * 48271) % 2147483647) - 1) / 2147483646;
  const t = 5;
  return Array.from({ length: count }, (_, i) => {
    const k = i % 2;
    const u = random() * sums[k].at(-1);
    let [lo, hi] = [0, sums[k].length - 1];
    while (lo < hi) {
      const m = (lo + hi) >> 1;
      if (sums[k][m] < u) lo = m + 1;
      else hi = m;
    }
    const [x, y] = [(floor(lo / n) + random()) / n - 0.5, ((lo % n) + random()) / n - 0.5].map((v) => v * CELL);
    const [re, im] = [list[k].re[lo], list[k].im[lo]];
    const angle = atan2(im, re) + turnOf(k, t);
    return { at: [START[k] + x, y, RISE * hypot(re, im)], tint: colourOf(cos(angle), sin(angle)), late: random() };
  });
}
function together(t, scene) {
  if (t < 4.6 || t >= TIMES[2]) return;
  const [nx, ny] = [264, 132];
  const own = atoms(132 / 1);
  const across = CELL * 2;
  const out = (scene.keep.pair ??= new Float32Array(4 * nx * ny)).fill(0);
  const meet = ease(t, 5.75, 6.65);
  const share = mix(1, 1 / sqrt(2), meet);
  for (const k of [0, 1]) {
    const x = mix(START[k], 0, meet);
    const a = turnOf(k, t);
    add(out, [nx, ny], own, k, [((x + across / 2) / across) * nx, ny / 2], [share * cos(a), share * sin(a)]);
  }
  scene.sheet = { nx, ny, data: out, extent: [-across / 2, -CELL / 2, across, CELL], relief: RISE * ease(t, 4.8, 5.3), gain: 4, light: ease(t, 4.85, 5.35) };
  scene.anchors.plus = [...[0, 0, 0.6], there(t, 5.1, 5.4, 5.75, 6.05)];
  START.forEach((x, k) => (scene.anchors[`ring${k}`] = [mix(x, 0, meet), -CELL / 2 + 0.6, 0, there(t, 5.1, 5.4, 5.8, 6.1)]));
}

// --- 3. measurement ------------------------------------------------------------------------------------------------------------------------------------
const [ROWS, COLUMNS] = [5, 9];
const WIDE3 = 11.4 * CELL;
function measured(t, scene) {
  if (t < TIMES[2] || t > 12.4) return;
  const { cells } = once("copies", () => {
    const found = physics.outcomes(ROWS * COLUMNS);
    const seats = Array.from({ length: ROWS }, () => [0, 0]);
    const [edge, half] = [(COLUMNS - 1) / 2 + 0.55, (ROWS - 1) / 2];
    // In order from the outside in: what was found low goes left in its row, what was found high goes right.
    const cells = found.map((k, i) => ({ k, col: floor(i / ROWS), row: i % ROWS }));
    for (const it of cells) if (!it.k) it.to = -edge + seats[it.row][0]++;
    for (const it of cells.toReversed()) if (it.k) it.to = edge - seats[it.row][1]++;
    return { cells: cells.map(({ k, col, row, to }) => ({ k, from: [(col - (COLUMNS - 1) / 2) * CELL, (row - half) * CELL], to: [to * CELL, (row - half) * CELL] })) };
  });
  const own = atoms(46);
  const [nx, ny] = [round((WIDE3 / CELL) * 46), ROWS * 46];
  const out = (scene.keep.many ??= new Float32Array(4 * nx * ny)).fill(0);
  const sweep = (x) => mix(9.15, 10.1, (x + 4 * CELL) / (8 * CELL)); // when the measurement reaches a column
  const tidy = (at) => ease(t, 10.2 + 0.002 * abs(at), 10.85 + 0.002 * abs(at)); // the copies are only put in order
  const home = 1 - ease(t, 8, 8.7); // the first copy stands alone until the camera has drawn back
  const places = cells.map(({ k, from, to }) => {
    const when = sweep(from[0]);
    const s = tidy(from[0]);
    const [x, y] = [mix(from[0], to[0], s), mix(from[1], to[1], s)];
    const seen = from[0] || from[1] ? 1 - home : 1;
    const at = [((x + WIDE3 / 2) / WIDE3) * nx, ((y + (ROWS * CELL) / 2) / (ROWS * CELL)) * ny];
    if (t < when) for (const it of [0, 1]) {
      const a = turnOf(it, t);
      add(out, [nx, ny], own, it, at, [(seen * cos(a)) / sqrt(2), (seen * sin(a)) / sqrt(2)]);
    } else {
      const a = turnOf(k, t);
      add(out, [nx, ny], own, k, at, [cos(a), sin(a)]);
    }
    const flash = t < when ? 0 : exp(-(t - when) / 0.16);
    if (flash > 0.02) scene.points.push([x, y, 1, 7.5 * sqrt(flash), 1, 1, 1, 0.85 * flash]);
    return [x, y];
  });
  scene.sheet = {
    nx, ny, data: out, extent: [-WIDE3 / 2, (-ROWS * CELL) / 2, WIDE3, ROWS * CELL], relief: RISE * mix(1, 1.6, ease(t, 8, 9)), gain: 4, light: 1 - ease(t, 11.05, 11.5),
  };
  // The measurement itself: a bar that runs over them.
  const bar = mix(-5.2 * CELL, 5.2 * CELL, clamp((t - 9) / 1.25));
  const on = there(t, 8.9, 9.05, 10.15, 10.35);
  scene.paint.push((c, stage) => {
    const ends = [stage.at(bar, -2.6 * CELL, 0), stage.at(bar, 2.6 * CELL, 0)];
    bright(c, ends, 0.45, on);
  });
  // JOIN: a light from each runs to the source of the next scene.
  const go = ease(t, 11.05, 11.95);
  const lit = there(t, 11, 11.25, 11.95, 12.25);
  if (lit > 0) for (const [x, y] of places) scene.points.push([x * (1 - go), y * (1 - go), 0, mix(2.2, 1.1, go), 1, 1, 1, lit]);
  const ink = there(t, 10.55, 10.8, 11.1, 11.4);
  scene.anchors.low = [-3.9 * CELL, 2.75 * CELL, 0, ink];
  scene.anchors.high = [3.9 * CELL, 2.75 * CELL, 0, ink];
}

// --- 4. entanglement --------------------------------------------------------------------------------------------------------------------------------------
const CHART = { left: 34, right: 126, top: 35, bottom: 69, from: 100, to: 10000, low: 1.4, high: 3.8 };
function entangled(t, scene) {
  if (t < 11.4 || t > 16.4) return;
  const run = once("bell", () => physics.bellTest());
  const on = there(t, 11.7, 12.1, 15.15, 15.5);
  const chart = there(t, 12, 12.35, 15, 15.3);
  const { left, right, top, bottom, from, to, low, high } = CHART;
  const x = (n) => mix(left, right, log10(n / from) / log10(to / from));
  const y = (S) => mix(bottom, top, (S - low) / (high - low));
  const FIRST = 12.05;
  const EVERY = 0.27;
  const FLIGHT = 0.5;
  scene.paint.push((c, stage) => {
    const [ax, ay] = stage.at(-15.4, 0, 0);
    const [bx] = stage.at(15.4, 0, 0);
    const [mx] = stage.at(0, 0, 0);
    // JOIN: the beam is the next scene's field, seen from its edge.
    const beam = ease(t, 11.7, 12.1) * (1 - ease(t, 15.35, 15.75));
    line(c, [[mx + (ax - mx) * beam, ay], [mx + (bx - mx) * beam, ay]], 0.28, 0.42 * beam);
    shine(c, [mx, ay], 7, 0.95 * ease(t, 11.7, 12) * (1 - ease(t, 15.4, 15.8)));
    // The latest pair to have landed on each side, and those in flight
    const now = (t - FIRST) / EVERY;
    let last = null;
    run.first.forEach((pair, i) => {
      const u = ((now - i) * EVERY) / FLIGHT;
      if (u >= 1) last = { ...pair, age: (u - 1) * FLIGHT };
      else if (u > 0 && t < 15.1) for (const side of [ax, bx]) {
        const at = mix(mx, side + (side < mx ? 8 : -8), u);
        line(c, [[mix(mx, at, 0.88), ay], [at, ay]], 0.5, 0.5 * on);
        shine(c, [at, ay], 3.2, on);
      }
    });
    // Two dials: which of its two directions each side has picked, and what it finds
    for (const side of [0, 1]) {
      const at = side ? bx : ax;
      const angles = run.angles.slice(2 * side, 2 * side + 2);
      const pick = last ? (side ? last.setting % 2 : floor(last.setting / 2)) : 0;
      const plus = last ? (side ? last.outcome % 2 === 0 : last.outcome < 2) : true;
      const flash = last ? exp(-last.age / 0.12) : 0;
      const R = 8;
      c.fillStyle = `rgba(0,0,0,${on})`;
      c.beginPath();
      c.arc(at, ay, R, 0, 2 * PI);
      c.fill();
      if (flash > 0.02) shine(c, [at, ay], 15, 0.5 * flash * on);
      c.beginPath();
      c.arc(at, ay, R, 0, 2 * PI);
      c.lineWidth = 0.45;
      c.strokeStyle = white(on * mix(0.55, 1, flash));
      c.stroke();
      angles.forEach((degrees, i) => {
        const a = ((90 - degrees) * PI) / 180;
        const s = last && i === pick ? 1 : 0;
        const [dx, dy] = [0.78 * R * cos(a), -0.78 * R * sin(a)];
        line(c, [[at - dx, ay - dy], [at + dx, ay + dy]], s ? 0.75 : 0.3, on * (s ? 0.95 : 0.3));
        if (s) disc(c, plus ? [at + dx, ay + dy] : [at - dx, ay - dy], 1.25, on);
      });
    }
    // S as the pairs are counted
    const n = from * (to / from) ** ease(t, 12.35, 14.75);
    c.fillStyle = `rgba(255,255,255,${0.075 * chart})`;
    c.fillRect(left, y(run.local), right - left, bottom - y(run.local));
    line(c, [[left, y(run.local)], [right, y(run.local)]], 0.4, 0.95 * chart);
    line(c, [[left, y(run.quantum)], [right, y(run.quantum)]], 0.3, 0.6 * chart, [1.6, 1.6]);
    const seen = run.history.filter(([k]) => k >= from && k <= n);
    if (seen.length > 1) {
      c.beginPath();
      seen.forEach(([k, S, e], i) => c[i ? "lineTo" : "moveTo"](x(k), clamp(y(S + e), top - 4, bottom)));
      for (const [k, S, e] of seen.toReversed()) c.lineTo(x(k), clamp(y(S - e), top - 4, bottom));
      c.fillStyle = `rgba(255,255,255,${0.17 * chart})`;
      c.fill();
      const way = seen.map(([k, S]) => [x(k), clamp(y(S), top - 4, bottom)]);
      bright(c, way, 0.75, chart);
      shine(c, way.at(-1), 4.5, chart);
      disc(c, way.at(-1), 0.95, chart);
    }
  });
  scene.flat.local = [right + 2.5, y(run.local), chart];
  scene.flat.quantum = [right + 2.5, y(run.quantum), chart];
  scene.flat.region = [(left + right) / 2, (y(run.local) + bottom) / 2, 0.9 * chart];
}

// --- 5. fields, and 6. what a phase of its own at each place asks for ------------------------------------------------------------------------------------------
const METRE = 1.55; // the world to a metre of the Symmetry lab's bowl
const electronTime = (t) => max((t - 18.5) * 3.1, 0);
const twistAt = (t) => ease(t, 19.15, 20.05);
function fields(t, scene) {
  if (t < 15.2 || t > 21.6) return;
  const field = once("field", () => new physics.Field());
  const { n: [nx, ny], size: [wide, deep] } = field;
  const own = ease(t, 18.25, 18.95); // JOIN: the ripples settle, and one electron's wave rises
  const now = field.at((t - 15.45) * 5);
  const made = ease(t, 15.45, 15.95); // the ripples are switched on. From then on nothing is done to them
  const calm = 1 - own;
  const electron = own > 0 ? once("electron", () => new physics.Electron()) : null;
  const psi = electron?.at(electronTime(t), twistAt(t));
  const gone = 1 - ease(t, 20.35, 21.05);
  const out = (scene.keep.field ??= new Float32Array(4 * nx * ny));
  for (let i = 0, q = 0; i < nx; i++) for (let j = 0; j < ny; j++, q++) {
    const [x, y] = [(i / nx - 0.5) * wide, (j / ny - 0.5) * deep];
    const edge = clamp((1 - abs(2 * i / nx - 1)) / 0.16) * clamp((1 - abs(2 * j / ny - 1)) / 0.2);
    let [re, im] = [now.re[q] * made * calm, now.im[q] * made * calm];
    let high = edge * calm * (now.empty[q] + 2 * now.re[q] * made);
    let glow = edge * (0.17 * calm + 0.9 * hypot(now.re[q], now.im[q]) * made * calm + 0.02 * own * gone);
    if (psi) {
      const [u, v] = [(x / METRE / (2 * electron.half) + 0.5) * electron.n - 0.5, (y / METRE / (2 * electron.half) + 0.5) * electron.n - 0.5];
      if (u >= 0 && v >= 0 && u < electron.n - 1 && v < electron.n - 1) {
        const [a, b] = [floor(u), floor(v)];
        const [f, g] = [u - a, v - b];
        const at = (i, j, d) => psi[2 * (i * electron.n + j) + d];
        const [pr, pi] = [0, 1].map((d) => (1 - f) * ((1 - g) * at(a, b, d) + g * at(a, b + 1, d)) + f * ((1 - g) * at(a + 1, b, d) + g * at(a + 1, b + 1, d)));
        const size = hypot(pr, pi) * own * gone;
        re += pr * own * gone;
        im += pi * own * gone;
        high += 3.2 * size;
        glow += 1.5 * size;
      }
    }
    out[4 * q] = high;
    out[4 * q + 1] = re;
    out[4 * q + 2] = im;
    out[4 * q + 3] = glow;
  }
  scene.sheet = {
    nx, ny, data: out, extent: [-wide / 2, -deep / 2, wide * (1 - 1 / nx), deep * (1 - 1 / ny)], real: true, relief: mix(0.95, 1, own), gain: 2.6, net: 1, grey: mix(0.25, 0.05, own),
    light: ease(t, 15.3, 15.8) * (1 - ease(t, 20.7, 21.2)),
  };
}
const [LEFT, RIGHT] = [-5.6, 5.6];
const OUTER = [[-14.5, 1], [-14.5, -1], [14.5, 1], [14.5, -1]];
/** A line of a force: its shape round a middle that bulges to one side by `off`. */
function strand(kind, u, wave) {
  const pinch = min(1, 7 * u, 7 * (1 - u));
  if (kind === 0) return [0, 0.62 * sin(2 * PI * (7 * u - wave)) * pinch];
  if (kind === 1) {
    const s = (11 * u) % 1;
    return [0, 0.42 * (s < 0.25 ? 4 * s : s < 0.75 ? 2 - 4 * s : 4 * s - 4) * pinch];
  }
  const a = 2 * PI * 13 * u;
  return [0.36 * sin(a) * pinch, 0.36 * (1 - cos(a)) * pinch - 0.36];
}
/** The wires of the 12 qubits, from the top: six for the row of a pixel and six for its column. */
const wireAt = (q) => (5.5 - q) * 0.96 + 0.8 + (q < 6 ? 0.22 : -0.22);
const WIRED = 24.15; // from here on the lines are wires
/** Where the diagrams of each symmetry stand, one for each of its fields: the middle and half the height of each. */
const HALVES = [5.6, 1.5, 0.5];
const STANDS = physics.FIELDS.map(([, n], i) => Array.from({ length: n }, (_, k) => [i === 2 ? (k - 3.5) * 1.6 + 0.8 : i ? (k - 1) * 4.5 + 0.8 : 0, HALVES[i]]));
function forces(t, scene) {
  if (t < 19 || t >= WIRED) return;
  const electron = once("electron", () => new physics.Electron());
  const list = once("arrows", () => electron.arrows(4).filter(([, , a, b]) => hypot(a, b) > 0.12).sort((p, q) => p[0] - q[0]));
  const grow = twistAt(t);
  const gather = ease(t, 20.45, 21.25);
  const wave = (t - 20.4) * 0.55;
  scene.paint.push((c, stage) => {
    const at = (x, y, z = 0) => stage.at(x, y, z);
    // A = ∇χ, the field that the turned phases ask for. JOIN: it then runs together into a ripple of itself, which is what a photon is.
    const seen = grow * (1 - ease(t, 21.2, 21.6));
    if (seen > 0) list.forEach(([x, y, ax, ay], i) => {
      const u = (i + 0.5) / list.length;
      const [px, py] = [mix(METRE * x, mix(LEFT, RIGHT, u), gather), mix(METRE * y, 0, gather)];
      const [, side] = strand(0, u, wave);
      const [vx, vy] = [mix(0.55 * ax * grow, 0, gather), mix(0.55 * ay * grow, side, gather)];
      const lift = 0.05;
      arrow(c, at(px - (vx / 2) * (1 - gather), py - (vy / 2) * (1 - gather), lift), at(px + vx * mix(0.5, 1, gather), py + vy * mix(0.5, 1, gather), lift), 0.34, seen * mix(0.9, 0.45, gather));
    });
    // The diagrams. A symmetry with n fields has n of them, one under the other, and each exchanges one boson: they are kinds, and not n lines of one process
    const wires = ease(t, 23.5, WIRED); // JOIN: the eight gluon lines straighten into the wires of eight of the qubits
    const parts = [ease(t, 22.1, 22.5), ease(t, 22.8, 23.2)]; // one diagram becomes three, and three become eight
    const step = parts[1] > 0 ? 2 : parts[0] > 0 ? 1 : 0;
    const share = step ? parts[step - 1] : 1;
    const rows = STANDS[step];
    rows.forEach(([to, half], k) => {
      const [from, was] = step ? STANDS[step - 1][floor((k * STANDS[step - 1].length) / rows.length)] : [to, half];
      const [middle, high] = [mix(from, to, share), mix(was, half, share) * (1 - wires)];
      const over = mix(step === 1 ? 0.45 : 0.6, 1, share); // copies that still lie on each other are not to shine
      const slim = clamp(high / 5.6 + 0.62, 0, 1);
      for (const [i, [x, up]] of OUTER.entries()) {
        const v = i < 2 ? LEFT : RIGHT;
        const go = i < 2 ? ease(t, 20.75, 21.35) : ease(t, 21.3, 21.85);
        if (go <= 0) continue;
        const level = mix(middle, wireAt(9 - k), wires);
        const [far, near] = [[mix(x, i < 2 ? WIRE0 : WIRE1, wires), level + up * high], [mix(v, i < 2 ? WIRE0 : WIRE1, wires), level]];
        const [a, b] = i < 2 ? [far, near] : [near, far];
        const end = [mix(a[0], b[0], go), mix(a[1], b[1], go)];
        bright(c, [at(...a), at(...end)], 0.6 * slim, (1 - wires) * over * min(1, 4 * go));
        const forward = i === 0 || i === 2; // the arrow of an antiparticle points back in time
        if (go > 0.6) {
          const m = [mix(a[0], b[0], 0.55), mix(a[1], b[1], 0.55)];
          const way = forward ? 1 : -1;
          tip(c, at(...m), at(m[0] + 0.1 * way * (b[0] - a[0]), m[1] + 0.1 * way * (b[1] - a[1])), mix(1.9, 3.4, high / 5.6), (1 - wires) * over * (go - 0.6) * 2.5);
        }
      }
      // Its boson, which changes from one kind into the next
      for (const [kind, alpha] of step ? [[step - 1, 1 - share], [step, share]] : [[0, ease(t, 21, 21.5)]]) {
        if (alpha <= 0.004) continue;
        const steps = kind === 1 ? 44 : 260;
        const points = Array.from({ length: steps + 1 }, (_, i) => {
          const u = i / steps;
          const [along, side] = strand(kind, u, wave);
          return at(mix(mix(LEFT, RIGHT, u) + along, mix(WIRE0, WIRE1, u), wires), mix(middle + side, wireAt(9 - k), wires));
        });
        bright(c, points, mix(kind === 2 ? 0.45 : 0.6, 0.4, wires), alpha * over);
      }
      for (const x of [LEFT, RIGHT]) {
        const a = (x < 0 ? ease(t, 21.1, 21.4) : ease(t, 21.3, 21.6)) * (1 - ease(t, 23.5, 23.75)) * over;
        shine(c, at(mix(x, x < 0 ? WIRE0 : WIRE1, wires), mix(middle, wireAt(9 - k), wires)), mix(1.6, 4.5, high / 5.6), 0.8 * a);
        disc(c, at(mix(x, x < 0 ? WIRE0 : WIRE1, wires), mix(middle, wireAt(9 - k), wires)), mix(0.5, 0.95, high / 5.6), a);
      }
    });
  });
  const names = there(t, 21.4, 21.7, 22.05, 22.2);
  scene.anchors.field = [1.4 * METRE + 3.6, -0.6 * METRE - 1.2, 0.2, there(t, 19.6, 19.9, 20.4, 20.65)];
  scene.anchors.e1 = [-14.9, 5.6, 0, names];
  scene.anchors.e2 = [-14.9, -5.6, 0, names];
  scene.anchors.m1 = [14.9, 5.6, 0, names];
  scene.anchors.m2 = [14.9, -5.6, 0, names];
  scene.anchors.photon = [0, 1.7, 0, names];
  scene.anchors.u1 = [0, -2.6, 0, names];
  scene.anchors.su2 = [0, -6.4, 0, there(t, 22.3, 22.5, 22.75, 22.9)];
  scene.anchors.su3 = [0, -6.4, 0, there(t, 23, 23.2, 23.5, 23.7)];
}

// --- 7. quantum computing ------------------------------------------------------------------------------------------------------------------------------------------
const COLUMN = 0.8;
const gateAt = (k) => -14.6 + COLUMN * k;
const [WIRE0, WIRE1] = [-15.5, 4.9];
const PICTURE = { x: 10.9, y: 0.8, side: 10.4 };
/** How many gates are through. The swaps, which bring the cat out, take longer. */
const through = (t, turns) => (t < 26.3 ? (turns * clamp(t - 24.5, 0, 1.8)) / 1.8 : turns + (3 * clamp(t - 26.3, 0, 0.8)) / 0.8);
function computing(t, scene) {
  if (t < 23.6) return;
  const hidden = once("hidden", () => new physics.Hidden());
  const { gates, turns, qubits, side } = hidden;
  const done = through(t, turns);
  const now = gateAt(done - 0.5);
  const off = 1 - ease(t, 27.3, 27.8);
  const comes = (k) => ease(t, 23.95 + 0.018 * k, 24.2 + 0.018 * k);
  const wake = ease(t, 24.2, 24.5);
  if (off > 0) scene.paint.push((c, stage) => {
    const at = (x, y) => stage.at(x, y);
    for (let q = 0; q < qubits; q++) {
      const y = wireAt(q);
      const joined = q > 1 && q < 10; // these eight were gluon lines
      if (joined && t < WIRED) continue;
      const end = joined ? WIRE1 : mix(WIRE0, WIRE1, ease(t, 23.7, 24.3));
      const head = clamp(now, WIRE0, WIRE1);
      bright(c, [at(WIRE0, y), at(end, y)], 0.4, off * mix(1, 0.32, wake));
      if (t > 24.5) bright(c, [at(WIRE0, y), at(head, y)], 0.4, 0.75 * off);
    }
    gates.forEach(([kind, a, b], k) => {
      const lit = off * comes(k) * mix(0.42, 1, clamp(done - k + 0.3));
      const x = gateAt(k);
      if (lit > 0.004) for (const start of [0, qubits / 2]) {
        const y = wireAt(start + a);
        if (kind === "H") {
          const s = 0.36;
          const corners = [[-1, -1], [1, -1], [1, 1], [-1, 1], [-1, -1]].map(([p, q]) => at(x + s * p, y + s * q));
          c.beginPath();
          corners.forEach(([p, q], i) => c[i ? "lineTo" : "moveTo"](p, q));
          c.fillStyle = `rgba(0,0,0,${comes(k) * off})`;
          c.fill();
          line(c, corners, 0.32, lit);
          continue;
        }
        const y1 = wireAt(start + b);
        line(c, [at(x, y), at(x, y1)], 0.32, lit);
        for (const v of [y, y1]) {
          if (kind === "phase") disc(c, at(x, v), 0.62, lit);
          else for (const s of [-1, 1]) line(c, [at(x - 0.2, v - 0.2 * s), at(x + 0.2, v + 0.2 * s)], 0.42, lit);
        }
      }
    });
    const run = there(t, 24.45, 24.6, 27.05, 27.25);
    if (run > 0) for (let q = 0; q < qubits; q++) shine(c, at(clamp(now, WIRE0, WIRE1), wireAt(q)), 2.6, 0.9 * run);
  });
  gates.forEach(([kind, a], k) => {
    if (kind === "H") for (const start of [0, qubits / 2]) scene.anchors[`h${start + a}`] = [gateAt(k), wireAt(start + a), 0, off * comes(k) * mix(0.5, 1, clamp(done - k + 0.3))];
  });
  // The state, a column for each of its 4,096 amplitudes: as high as |ψ|, and as bright. JOIN: it then goes to the middle, over the name
  const shown = ease(t, 24.15, 24.55);
  const { re, im } = hidden.at(done);
  const go = ease(t, 27.35, 28.35);
  const cell = PICTURE.side / side;
  const [x0, y0] = [mix(PICTURE.x, 0, go) - PICTURE.side / 2, mix(PICTURE.y, 0, go) + PICTURE.side / 2];
  if (shown > 0) for (let i = 0; i < side * side; i++) {
    const size = side * hypot(re[i], im[i]); // 1 if all were alike
    const light = shown * min(size / 1.45, 1.1);
    if (light < 0.03) continue;
    const half = 0.5 * cell * mix(0.9, 1, go);
    scene.boxes.push([x0 + ((i % side) + 0.5) * cell, y0 - (floor(i / side) + 0.5) * cell, half, half, mix(0.35, 0.6, go) * min(size, 1.6), (side * re[i]) / size, (side * im[i]) / size, light]);
  }
  scene.anchors.many = [PICTURE.x, PICTURE.y + PICTURE.side / 2 + 0.6, 0, there(t, 24.3, 24.6, 27.1, 27.4)];
  scene.flat.url = [WIDE / 2, 77, ease(t, 28.65, 29.1)];
}

// --- all of it ----------------------------------------------------------------------------------------------------------------------------------------------------------
const SCENES = [slits, together, measured, entangled, fields, forces, computing];
/** The points that the deck puts its labels on. One that is not there yet is not seen. */
const LABELS = "plus ring0 ring1 low high local quantum region field e1 e2 m1 m2 photon u1 su2 su3 many url h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11".split(" ");
/** What there is to draw at a second of the film. */
export function sceneAt(t, keep = {}) {
  const scene = { keep, points: [], boxes: [], glass: [], paint: [], anchors: {}, flat: {}, sheet: null, ...lookAt(t) };
  for (const name of LABELS) scene.anchors[name] = [0, 0, 0, 0];
  for (const part of SCENES) part(t, scene);
  for (const name of Object.keys(scene.flat)) delete scene.anchors[name];
  return scene;
}

export const component = {
  mount(element, given, box) {
    const stage = new Stage(element);
    const keep = {};
    let scene = null;
    const draw = (values) => {
      scene = sceneAt(clamp(Number(values.time) || 0, 0, TIMES.at(-1)), keep);
      stage.draw({
        ...scene,
        paint(c, at) {
          // A shade under the deck's words, and then the lines of the scenes
          const shade = c.createLinearGradient(0, 70, 0, 84);
          shade.addColorStop(0, "rgba(0,0,0,0)");
          shade.addColorStop(1, "rgba(0,0,0,0.72)");
          c.fillStyle = shade;
          c.fillRect(0, 70, WIDE, 20);
          scene.paint.forEach((f) => f(c, at));
        },
      });
    };
    draw(given);
    let last = given;
    const seen = new IntersectionObserver((entries) => entries.some((e) => e.isIntersecting) && draw(last));
    seen.observe(element);
    return {
      update(values) {
        draw((last = values));
      },
      destroy() {
        seen.disconnect();
        stage.destroy();
      },
      /** Points for LaTeX's own labels, in mm from the lower left corner, and how well each shows. */
      anchors() {
        const k = box.width / WIDE;
        const from = ([x, y], a) => [k * x, box.height - k * y, a];
        return Object.fromEntries([
          ...Object.entries(scene.anchors).map(([name, [x, y, z, a]]) => [name, from(stage.at(x, y, z), a)]),
          ...Object.entries(scene.flat).map(([name, [x, y, a]]) => [name, from([x, y], a)]),
        ]);
      },
    };
  },
};
globalThis.TeXCast?.component("quantum-revolutions", component);
