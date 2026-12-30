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
  [5.3, -0.42, 0.12, 23, 2.3, 0, 6.6, 0.12, 0.6],
  [7.9, 0.32, 0.16, 24.5, 2.3, 0, 6.3, 0.12, 0.7],
  [9.4, 0.5, 0.14, 24.5, 2.3, 0, 6.3, 0.12, 0.6],
  [10.9, -0.25, 0.1, 25, 2.3, 0, 6.3, 0.12, 0.4],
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
  const late = once("late", () => {
    const random = physics.randomFrom(7);
    return Float64Array.from({ length: run.count }, random);
  });
  const size = mix(1.5, 0.62, ease(t, 2.2, 4.1));
  for (let i = 0; i < min(many, run.count); i++) {
    const dot = run.dots[i];
    if (dot.own && share < dot.when) continue;
    const p = dotPlace(dot);
    // JOIN: the dots leave the screen and run together where the nucleus is about to be.
    const go = ease(t, leave + 0.3 * late[i], leave + 0.3 * late[i] + 0.6);
    const at = go ? p.map((v, d) => mix(v, NUCLEUS[d], go) + (d === 2 ? 5 * go * (1 - go) * (1 + late[i]) : 0)) : p;
    const out = 1 - ease(t, 4.8, 5.1);
    if (out <= 0) continue;
    scene.points.push([...at, mix(size, 0.5, go), 1, 1, 1, mix(0.9, 0.12, go) * out]);
  }
  scene.paint.push((c, stage) => {
    const edges = (x0, y0, y1, h, alpha) => line(c, [[x0, y0, 0], [x0, y1, 0], [x0, y1, h], [x0, y0, h], [x0, y0, 0]].map((p) => stage.at(...p)), 0.28, alpha);
    for (const [p, q] of walls) edges(a, p, q, 2.4, 0.5 * glass);
    edges(SCREEN_X, -12, 12, TALL, 0.45 * frame);
  });
}

// --- 2. superposition, and 3. measurement ----------------------------------------------------------------------------------------------------------------
const CAT = 5.9; // the world to a length of 1 of the cat
const SEAT = 6.3; // how high its middle is
const inWorld = ([x, y, z]) => [CAT * (x - 0.12), -CAT * z, SEAT + CAT * y];
const NUCLEUS = inWorld([0, 0.32, 0.22]);
/** How many levels are in the sum: it waits at 5 and at 14, where the labels say so. */
const levelsAt = (t) => 5 * clamp((t - 4.8) / 0.5) + 9 * clamp((t - 5.7) / 0.45) + 10 * clamp((t - 6.5) / 0.5);
/** When the first atoms are looked at, one by one. After that many are, faster and faster. */
const FIRST = [8.15, 8.6, 8.95, 9.2, 9.4];
const looksAt = (t) => (t < FIRST.at(-1) ? FIRST.filter((it) => t >= it).length : round(FIRST.length * (physics.LOOKS / FIRST.length) ** clamp((t - FIRST.at(-1)) / 0.95)));
const atom = () => once("atom", () => new physics.HydrogenCat());
function cloud(t, scene) {
  if (t < 4.7 || t > 10.7) return;
  const it = atom();
  const upTo = levelsAt(t);
  const { keep } = scene;
  if (keep.upTo !== upTo) [keep.upTo, keep.cloud] = [upTo, it.boxed(upTo)];
  const { from, size, n } = physics.BOX;
  const [a, b] = [inWorld(from), inWorld(from.map((v, d) => v + size[d]))];
  // Each look ends the cloud of one atom. The next atom is made in the same state.
  let light = ease(t, 4.8, 5);
  const last = FIRST.findLast((when) => t >= when);
  if (last) light = ease(t, last + 0.12, last + 0.3) * (1 - ease(t, 9.5, 10.15));
  scene.cloud = { n, data: keep.cloud, low: [a[0], b[1], a[2]], high: [b[0], a[1], b[2]], light };
  scene.flat.few = [108, 36, there(t, 5.2, 5.35, 5.65, 5.8)];
  scene.flat.some = [108, 36, there(t, 6.05, 6.2, 6.45, 6.6)];
  scene.flat.all = [108, 36, there(t, 6.9, 7.05, 7.75, 8)];
}
function looks(t, scene) {
  if (t < FIRST[0] || t > 12.3) return;
  const dots = once("looks", () => {
    const it = atom();
    const psi = it.boxed(it.levels);
    const { from, size, n } = physics.BOX;
    const thick = (i, j, k) => psi[2 * ((k * n[1] + j) * n[0] + i)] ** 2 + psi[2 * ((k * n[1] + j) * n[0] + i) + 1] ** 2;
    return it.looks(physics.LOOKS, physics.randomFrom(11)).map((p) => {
      const at = p.map((v, d) => clamp(round(((v - from[d]) / size[d]) * (n[d] - 1)), 2, n[d] - 3));
      const slope = [0, 1, 2].map((d) => { // towards where the cloud is thinner
        const step = [0, 1, 2].map((e) => (e === d ? 2 : 0));
        return thick(...at.map((v, e) => v - step[e])) - thick(...at.map((v, e) => v + step[e]));
      });
      const long = hypot(...slope) || 1;
      return { at: inWorld(p), lit: 0.2 + 0.8 * max((-0.45 * slope[0] + 0.62 * slope[1] + 0.75 * slope[2]) / long / 1.07, 0) };
    });
  });
  const many = looksAt(t);
  const go = (i) => ease(t, 10.95 + 0.000005 * i, 11.8 + 0.000005 * i); // JOIN: the dots run together into the source of the next scene
  const out = 1 - ease(t, 11.85, 12.2);
  const [, yaw, pitch] = COURSE(t);
  const ahead = [-sin(yaw), cos(yaw)]; // away from the eye, as camera() in demos/kit/surface.js has it
  const crowd = ease(log10(max(many, 1)), 1.5, 3.7);
  const shown = [];
  for (let i = 0; i < min(many, dots.length); i++) {
    const { at: p, lit } = dots[i];
    const s = go(i);
    const at = s ? [p[0] * (1 - s), p[1] * (1 - s), mix(p[2], 0, s)] : p;
    const ink = mix(1, lit, crowd * (1 - s));
    shown.push([...at, mix(mix(2, 0.56, crowd), 0.4, s), ink, ink, ink, out * mix(1, 0.25, s)]);
  }
  // From the back to the front, so that the near ones hide the far ones
  const depth = (p) => cos(pitch) * (ahead[0] * p[0] + ahead[1] * p[1]) - sin(pitch) * p[2];
  shown.sort((p, q) => depth(q) - depth(p));
  scene.points.push(...shown);
  for (const [i, when] of FIRST.entries()) {
    const flash = t < when ? 0 : exp(-(t - when) / 0.13);
    if (flash > 0.02) scene.points.push([...dots[i].at, 9 * sqrt(flash), 1, 1, 1, 0.8 * flash]);
  }
  scene.flat.one = [108, 36, there(t, 8.2, 8.35, 9.3, 9.5)];
  scene.flat.looks = [108, 36, there(t, 10.2, 10.4, 10.9, 11.1)];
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
const SCENES = [slits, cloud, looks, entangled, fields, forces, computing];
/** The points that the deck puts its labels on. One that is not there yet is not seen. */
const LABELS = "few some all one looks local quantum region field e1 e2 m1 m2 photon u1 su2 su3 many url h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11".split(" ");
/** What there is to draw at a second of the film. */
export function sceneAt(t, keep = {}) {
  const scene = { keep, points: [], boxes: [], glass: [], paint: [], anchors: {}, flat: {}, sheet: null, cloud: null, ...lookAt(t) };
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
